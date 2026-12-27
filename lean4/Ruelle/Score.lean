module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open Finset Real
namespace Ruelle

/-- A unit exponential moment for fixed scores. -/
def Moment {ι : Type} [Fintype ι] (p c : ι → ℝ) : Prop :=
  (∑ i, p i * exp (c i)) ≤ 1

theorem meanScore {ι : Type} [Fintype ι] {p c : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1) (h : Moment p c) :
    (∑ i, p i * c i) ≤ 0 := by
  have ht := (sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (add_one_le_exp (c i)) (hp i))).trans h
  simp only [mul_add, mul_one, sum_add_distrib, norm] at ht
  linarith

theorem momentSeparation :
    let p := fun _ : Fin 2 => (1:ℝ)/2
    let c := fun i : Fin 2 => if i = 0 then (2:ℝ) else -2
    (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, p i * c i) = 0 ∧ ¬ Moment p c := by
  norm_num [Moment, Fin.sum_univ_two]
  linarith [add_one_le_exp (2:ℝ), exp_pos (-2)]

theorem cancelPrice (J p : ℝ) (hp : 0 < p) :
    exp (J/2 + log p) * exp (-J/2) = p := by
  rw [← exp_add, show J/2 + log p + -J/2 = log p by ring, exp_log hp]

theorem wordMass {m : ℕ} (N : ℕ) (J p : Fin m → ℝ) (hp : ∀ i, 0 < p i) :
    (∑ w : Fin N → Fin m, ∏ j, exp (J (w j)/2 + log (p (w j))) *
      exp (-J (w j)/2)) = (∑ i, p i)^N := by
  simp_rw [cancelPrice _ _ (hp _)]
  simpa using (Fintype.prod_sum (fun (_ : Fin N) (i : Fin m) => p i)).symm

theorem pricedScore {ι : Type} [Fintype ι] (α J p : ι → ℝ)
    (hp : ∀ i, 0 < p i) (budget : ∑ i, p i ≤ 1)
    (ha : ∀ i, 0 ≤ α i) (norm : ∑ i, α i = 1)
    (dispersion : ∀ i, α i ≤ exp (-J i/2)) :
    (∑ i, α i * J i)/2 ≤ ∑ i, α i * (-log (p i)) := by
  have h := meanScore (c := fun i => J i/2 + log (p i)) ha norm (by
    apply le_trans _ budget
    apply sum_le_sum
    intro i _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (dispersion i) (exp_pos _).le).trans_eq
      (cancelPrice _ _ (hp i)))
  simp only [mul_add, div_eq_mul_inv, ← mul_assoc, sum_add_distrib, ← sum_mul] at h
  simp only [mul_neg, sum_neg_distrib]
  linarith

end Ruelle
