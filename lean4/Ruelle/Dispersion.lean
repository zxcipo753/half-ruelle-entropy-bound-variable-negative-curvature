module
public import Ruelle.Operators

@[expose] public section
open Filter Finset Real
open scoped Topology
namespace Ruelle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} [Fintype ι]

/-- Absorb the additive error uniformly over words, before taking
absolute values in the sum. R and D are logarithmic scales. -/
theorem absorbRemainder (N : ℕ → ℕ) (B : ℕ → ι → V →L[ℂ] V)
    (P : ℕ → V →L[ℂ] V) (J : ι → ℝ) (R D : ℕ → ℝ)
    (lengths : Tendsto N atTop atTop)
    (small : Tendsto (fun k => R k / N k) atTop (𝓝 0))
    (large : Tendsto (fun k => D k / N k) atTop atTop)
    (word : ∀ᶠ k in atTop, ∀ w, ‖wordOp (B k) (N k) w * P k‖ ≤
      exp (R k) * (∏ j, exp (-J (w j)/2)) + exp (-D k)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w, ‖wordOp (B k) (N k) w * P k‖ ≤
      exp ((N k:ℝ)*ε) * ∏ j, exp (-J (w j)/2) := by
  intro ε he
  obtain ⟨C, hc⟩ := Finite.bddAbove_range (fun i => J i/2)
  have hl : Tendsto (fun k => log 2 / (N k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp lengths)
  filter_upwards [word, lengths.eventually (eventually_gt_atTop 0),
    small.eventually (gt_mem_nhds (half_pos he)), hl.eventually (gt_mem_nhds (half_pos he)),
    large.eventually (eventually_ge_atTop C)] with k hw hn hr hl' hd w
  have hN : (0:ℝ) < N k := by exact_mod_cast hn
  have ha := (div_lt_iff₀ hN).mp hr
  have hb := (div_lt_iff₀ hN).mp hl'
  have hD := (le_div_iff₀ hN).mp hd
  let W := ∏ j, exp (-J (w j)/2)
  have hW : exp (-D k) ≤ W := by
    unfold W
    rw [← Real.exp_sum, exp_le_exp]
    have h := sum_le_sum (s := univ) (fun j : Fin (N k) => fun _ =>
      show J (w j)/2 ≤ C from hc (Set.mem_range_self _))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    simp only [neg_div, sum_neg_distrib]
    linarith
  have h0 : 0 ≤ W := (exp_pos _).le.trans hW
  apply (hw w).trans
  calc
    _ ≤ exp ((N k:ℝ)*ε/2) * W + exp ((N k:ℝ)*ε/2) * W :=
      add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) h0)
        (hW.trans (le_mul_of_one_le_left h0 (one_le_exp_iff.mpr (by positivity))))
    _ ≤ exp ((N k:ℝ)*ε) * W := by
      rw [← two_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h0
      calc
        _ = exp (log 2 + (N k:ℝ)*ε/2) := by rw [exp_add, exp_log (by norm_num)]
        _ ≤ _ := exp_le_exp.mpr (by linarith)

end Ruelle
