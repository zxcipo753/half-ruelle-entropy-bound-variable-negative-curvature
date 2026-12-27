module
public import Ruelle.Interpolation
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section
open Finset Filter
open scoped Topology
namespace Ruelle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι : Type} [Fintype ι]

/-- Chronological order. The first letter acts first, on the right. -/
noncomputable def wordOp (B : ι → V →L[ℂ] V) : (n : ℕ) → (Fin n → ι) → V →L[ℂ] V
  | 0, _ => 1
  | n+1, w => wordOp B n (fun j => w j.succ) * B (w 0)

noncomputable def amplitude (B : ι → V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ)
    (n : ℕ) (w : Fin n → ι) : ℂ := L (wordOp B n w v)

theorem wavePower (B : ι → V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ)
    (u : ι → ℂ) (n : ℕ) :
    wave (amplitude B v L n) u = L (((∑ i, u i • B i)^n : V →L[ℂ] V) v) := by
  induction n generalizing v with
  | zero => simp [wave, amplitude, wordOp]
  | succ n ih =>
    rw [wave, ← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp, Fintype.sum_prod_type,
      pow_succ, mul_apply_eq_comp, _root_.sum_apply, map_sum, map_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_apply, map_smul, map_smul, smul_eq_mul, ← ih, wave, mul_sum]
    apply sum_congr rfl
    intro w _
    change amplitude B v L _ (Fin.cons i w) * (∏ j, u ((Fin.cons i w : Fin (n+1) → ι) j)) = _
    rw [Fin.prod_univ_succ]
    simp [amplitude, wordOp, mul_left_comm]

theorem totalAmplitude (B : ι → V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ) (n : ℕ) :
    ∑ w, amplitude B v L n w = L (((∑ i, B i)^n : V →L[ℂ] V) v) := by
  simpa [wave] using wavePower B v L (fun _ => 1) n

theorem coefficientBound (C : V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ)
    (hv : ‖v‖ ≤ 1) (hl : ‖L‖ ≤ 1) : ‖L (C v)‖ ≤ ‖C‖ := by
  exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans
    ((C.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)))

variable [DecidableEq ι]

theorem singleInsertion (B : ι → V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ)
    (i : ι) (n : ℕ) (j : Fin n) :
    (∑ w, if w j = i then amplitude B v L n w else 0) =
    L (((∑ a, B a)^(n-1-j.val) : V →L[ℂ] V)
        (B i (((∑ a, B a)^j.val : V →L[ℂ] V) v))) := by
  induction n generalizing v with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ι)).sum_comp, Fintype.sum_prod_type]
    have eq (a : ι) (w : Fin n → ι) :
        amplitude B v L (n+1) (Fin.cons a w) = amplitude B (B a v) L n w := by
      simp [amplitude, wordOp]
    change (∑ a : ι, ∑ w : Fin n → ι, if (Fin.cons a w : Fin (n+1) → ι) j = i then
      amplitude B v L (n+1) (Fin.cons a w) else 0) = _
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, eq, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
        pow_zero, one_apply_eq_self]
      rw [sum_eq_single i]
      · simpa using totalAmplitude B (B i v) L n
      · intro a _ ha
        simp [ha]
      · simp
    | succ j =>
      simp only [Fin.cons_succ, eq, Fin.val_succ, Nat.add_sub_cancel, ih]
      rw [show n - (j.val+1) = n-1-j.val by omega, pow_succ,
        mul_apply_eq_comp, _root_.sum_apply, map_sum, map_sum,
        map_sum, map_sum]

theorem occupationInsertions (B : ι → V →L[ℂ] V) (v : V) (L : V →L[ℂ] ℂ)
    (i : ι) (n : ℕ) :
    occupation (amplitude B v L n) i =
    (∑ j : Fin n, (L (((∑ a, B a)^(n-1-j.val) : V →L[ℂ] V)
        (B i (((∑ a, B a)^j.val : V →L[ℂ] V) v)))).re) / n := by
  simp_rw [← singleInsertion, Complex.re_sum]
  unfold occupation
  simp_rw [mul_sum]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro j _
  rw [sum_div]
  apply sum_congr rfl
  intro w _
  split <;> simp [div_eq_mul_inv]

end Ruelle
