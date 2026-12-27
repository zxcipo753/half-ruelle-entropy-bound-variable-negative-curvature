module
public import Ruelle.Strip

@[expose] public section
open Finset Metric Filter Complex.HadamardThreeLines
open scoped Topology
namespace Ruelle

variable {ι : Type} [Fintype ι] {N : ℕ}

/-- A bounded phase polynomial on the polydisk gives a uniform bound on
the unit disk after scaling time by the word length. -/
theorem polynomialStrip {A : (Fin N → ι) → ℂ} (hN : 0 < N) (b : ι → ℝ)
    {B s : ℝ} (hB : ∀ i, |b i| ≤ B) (hs : 0 < s) (hs' : s < 1)
    (phase : ∀ u : ι → ℂ, (∀ i, ‖u i‖ ≤ 1) → ‖wave A u‖ ≤ 1+s^2)
    (right : ∀ z : ℂ, z.re = N → ‖history A b z‖ ≤ 1) :
    (history A b 0).re + s * (deriv (history A b) 0).re ≤
      1+s^2 + 4*(Real.exp B * 2)*s^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hd : Differentiable ℂ (history A b) := fun z => (historyDeriv A b z).differentiableAt
  have hb : BddAbove ((norm ∘ history A b) '' verticalClosedStrip 0 N) := by
    refine ⟨Real.exp (N*B)*(1+s^2), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply historyBound phase b z
    intro i
    rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm B]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hB i)) hz.1).trans
      (mul_le_mul_of_nonneg_right hz.2 ((abs_nonneg _).trans (hB i)))
  have left (z : ℂ) (hz : z.re = 0) : ‖history A b z‖ ≤ 1+s^2 := by
    simpa using historyBound phase b z 0 (by simp [hz])
  have hz : (s:ℂ) ∈ verticalClosedStrip 0 N := ⟨hs.le, hs'.le.trans hn1⟩
  have hu := norm_le_interp_of_mem_verticalClosedStrip' hn hz hd.diffContOnCl hb left right
  rw [Complex.ofReal_re, sub_zero, sub_zero, Real.one_rpow, mul_one] at hu
  have ballBound (z : ℂ) (hz' : z ∈ ball (0:ℂ) 1) : ‖history A b z‖ ≤ Real.exp B * 2 := by
    rw [mem_ball, dist_zero_right] at hz'
    have eq := historyBound phase b z (B/N) (by
      intro i
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn.le
      calc
        _ ≤ |z.re * b i| := le_abs_self _
        _ ≤ B := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) ((Complex.abs_re_le_norm z).trans
            hz'.le)).trans (hB i))
    rw [mul_div_cancel₀ _ hn.ne'] at eq
    exact eq.trans (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos B).le)
  exact (slopeControl hd ballBound hs hs').trans
    (add_le_add_left (hu.trans (Real.rpow_le_self_of_one_le (by nlinarith)
      (by simp [div_nonneg hs.le hn.le]))) _)

variable [DecidableEq ι]

/-- Real part of the one-letter marginal, averaged over all insertion sites. -/
noncomputable def occupation (A : (Fin N → ι) → ℂ) (i : ι) : ℝ :=
  ∑ w, (A w).re * ∑ j, (if w j = i then (1:ℝ) else 0) / N

theorem insertionMean (A : (Fin N → ι) → ℂ) (b : ι → ℝ) :
    (deriv (history A b) 0).re = ∑ i, occupation A i * b i := by
  rw [(historyDeriv A b 0).deriv, Complex.re_sum]
  simp only [zero_mul, Complex.exp_zero, one_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, occupation, sum_mul]
  rw [sum_comm (s := (univ : Finset ι))]
  apply sum_congr rfl
  intro w _
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul, div_eq_inv_mul]

end Ruelle
