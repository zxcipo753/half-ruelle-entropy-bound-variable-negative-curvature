module
public import Ruelle.Score
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
open Finset
namespace Ruelle

/- The first jet of an ordered product applied to a fixed input. -/
def firstJet {V : Type} [AddCommGroup V] (U A : V → V) (u : V) : ℕ → V × V
  | 0 => (u, 0)
  | k+1 =>
    let p := firstJet U A u k
    (U p.1, U p.2 + A p.1)

theorem insertion {V : Type} [AddCommGroup V] (U A : V → V) (u : V)
    (φ : V →+ ℝ) (fixed : U u = u) (left : ∀ v, φ (U v) = φ v) (k : ℕ) :
    (firstJet U A u k).1 = u ∧ φ (firstJet U A u k).2 = k * φ (A u) := by
  induction k with
  | zero => simp [firstJet]
  | succ k ih =>
    constructor
    · simp only [firstJet, ih.1, fixed]
    · simp only [firstJet, ih.1, map_add, left, ih.2, Nat.cast_succ]
      ring

theorem placements (k : ℕ) : k + k*(k-1) = k*k := by
  cases k with
  | zero => rfl
  | succ k => rw [Nat.succ_sub_one]; ring

def entry (a b : Fin 4) : ℚ := if b.val = (a.val + 1) % 4 then -1/8 else 1/8

theorem signedControl :
    entry 0 1 = -1/8 ∧ entry 1 0 = 1/8 ∧
    (∑ a, ∑ b, entry a b) = 1 ∧ (∑ a, ∑ b, |entry a b|) = 2 := by
  norm_num [Fin.sum_univ_succ, entry, abs_of_neg]

theorem phaseLoss {m : ℕ} (p x y : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (unit : ∀ i, x i ^ 2 + y i ^ 2 = 1) :
    let loss := ∑ i, ∑ j, p i * p j * ((x i-x j)^2 + (y i-y j)^2)
    loss = 2*(1 - (∑ i, p i*x i)^2 - (∑ i, p i*y i)^2) ∧ 0 ≤ loss := by
  have term (i j : Fin m) : p i * p j * ((x i-x j)^2 + (y i-y j)^2) =
      2*(p i*p j - (p i*x i)*(p j*x j) - (p i*y i)*(p j*y j)) := by
    have eq : (x i-x j)^2 + (y i-y j)^2 = 2 - 2*x i*x j - 2*y i*y j := by
      linarith [unit i, unit j]
    rw [eq]
    ring
  constructor
  · simp only [term]
    simp only [← mul_sum, sum_sub_distrib, ← sum_mul, norm, sq, mul_one]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp i) (hp j)) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem timeFloor (K L T N r p : ℝ) (hk : 0 < K) (hl : 0 < L) (ht : 0 < T)
    (hn : 0 < N) (lo : N*T ≤ K*L) (hi : K*L < (N+1)*T)
    (hr : 0 ≤ r) (order : 1+K*r/T < p) :
    0 ≤ L/N - T/K ∧ L/N - T/K < T/(K*N) ∧ L < p*L-r*N := by
  have ord := (div_lt_iff₀ ht).mp (show K*r/T < p-1 by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_nonneg, div_le_div_iff₀ hk hn]
    linarith
  · field_simp
    linarith
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith [mul_lt_mul_of_pos_right ord hl, mul_le_mul_of_nonneg_right lo hr]

end Ruelle
