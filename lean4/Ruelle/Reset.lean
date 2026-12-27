module
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Ruelle

noncomputable def basisOne (n : ℕ) : lp (fun _ : ℕ => ℂ) 1 :=
  lp.single 1 n 1

/-- The two-coordinate face of the type construction, in the actual sequence space. -/
theorem pairNorm (z : ℂ) :
    ‖basisOne 0 + lp.single (E := fun _ : ℕ => ℂ) 1 1 z‖ = 1 + ‖z‖ := by
  have h := lp.norm_sum_single (E := fun _ : ℕ => ℂ) (p := 1) (by simp)
    (fun i => if i = 0 then 1 else z) {0,1}
  simpa [basisOne] using h

/-- The sum functional followed by injection into the uniform line loses
the difference vector. The ambient norm itself violates the parallelogram law. -/
theorem rejectBanachRankOneReset :
    let x := basisOne 0
    let y := basisOne 1
    let u := (1/2 : ℂ) • (x+y)
    let C := fun v : lp (fun _ : ℕ => ℂ) 1 => (v 0 + v 1) • u
    (C x = u ∧ C y = u ∧ C (x-y) = 0 ∧ ‖x-y‖ = 2) ∧
    ¬ Isometry C ∧
    ¬ Nonempty (InnerProductSpace ℂ (lp (fun _ : ℕ => ℂ) 1)) := by
  intro x y u C
  have hp : ‖x+y‖ = 2 := by simpa [x, y, basisOne, one_add_one_eq_two] using pairNorm 1
  have hm : ‖x-y‖ = 2 := by
    simpa [x, y, basisOne, sub_eq_add_neg, lp.single_neg, one_add_one_eq_two] using pairNorm (-1)
  have hx : ‖x‖ = 1 := by simp [x, basisOne, lp.norm_single (by simp : (0 : ENNReal) < 1)]
  have hy : ‖y‖ = 1 := by simp [y, basisOne, lp.norm_single (by simp : (0 : ENNReal) < 1)]
  have hcx : C x = u := by simp [C, x, basisOne, lp.single_apply]
  have hcy : C y = u := by simp [C, y, basisOne, lp.single_apply]
  refine ⟨⟨hcx, hcy, ?_, hm⟩, ?_, ?_⟩
  · simp [C, x, y, basisOne, lp.single_apply]
  · intro h
    have he := h.injective (hcx.trans hcy.symm)
    rw [he, sub_self, norm_zero] at hm
    norm_num at hm
  · rintro ⟨inst⟩
    have h := parallelogram_law_with_norm ℂ x y
    norm_num [hp, hm, hx, hy] at h

end Ruelle
