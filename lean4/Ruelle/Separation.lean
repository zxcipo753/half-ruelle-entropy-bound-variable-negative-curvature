module
public import Ruelle.Example

@[expose] public section
open Filter Finset Real
open scoped Topology
namespace Ruelle

noncomputable def splitCost (i : Fin 2) : ℝ :=
  if i = 0 then 3 * log 2 else log 2

/-- The fair marginal saturates the entropy inequality with these unequal costs. -/
theorem allFairScores (c : Fin 2 → ℝ)
    (budget : ∑ i, exp (c i) * exp (-splitCost i/2) ≤ 1) :
    ∑ i, (1/2 : ℝ) * c i ≤ 0 := by
  let d := fun i => c i - splitCost i / 2 + log 2
  have h : Moment (fun _ => 1/2) d := by
    apply le_trans _ budget
    apply sum_le_sum
    intro i _
    rw [show d i = (c i + -splitCost i/2) + log 2 by unfold d; ring,
      exp_add, exp_log (by norm_num), exp_add]
    linarith
  have a := meanScore (fun _ => by norm_num) (by norm_num [Fin.sum_univ_two]) h
  norm_num [d, splitCost, Fin.sum_univ_two] at a ⊢
  linarith

/-- Constant zero words alone refute the asymptotic, all-word estimate. -/
theorem repeatedFailure (b : Fin 2 → ℂ) (hb : (1:ℝ)/2 ≤ ‖b 0‖) :
    ¬ Disperses id (fun _ i => b i • (1 : ℂ →L[ℂ] ℂ)) (fun _ => 1) splitCost := by
  intro h
  have h2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨k, hk, hw⟩ := ((eventually_gt_atTop (0:ℕ)).and (h (log 2/4) (by positivity))).exists
  specialize hw (fun _ => 0)
  have eq (n : ℕ) : ‖wordOp (fun i => b i • (1 : ℂ →L[ℂ] ℂ)) n (fun _ => 0)‖ =
      ‖b 0‖ ^ n := by
    induction n with
    | zero => simp [wordOp]
    | succ n ih =>
      rw [wordOp, mul_smul_comm, mul_one, norm_smul, ih, pow_succ', mul_comm]
  simp only [id_eq, mul_one, eq, prod_const, card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← exp_add] at hw
  have hle : exp (-log 2) ^ k ≤ ‖b 0‖ ^ k := by
    rw [exp_neg, exp_log (by norm_num)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [← Real.exp_nat_mul] at hle
  have hbad := exp_le_exp.mp (hle.trans hw)
  rw [show splitCost 0 = 3*log 2 from rfl] at hbad
  nlinarith [mul_pos (show (0:ℝ) < k by exact_mod_cast hk) h2]

/-- Both the limiting scalar inequality and the occupation limit hold. -/
theorem fairObservation (B : Fin 2 → ℂ →L[ℂ] ℂ) (hs : ∑ i, B i = 1)
    (hm : ∀ i, (innerSL ℂ (1:ℂ) (B i 1)).re = 1/2) (c : Fin 2 → ℝ)
    (budget : ∑ i, exp (c i) * exp (-splitCost i/2) ≤ 1) :
    (∑ i, (1/2 : ℝ) * c i) ≤ 0 ∧
    Tendsto (fun k => observed B 1 1 k c) atTop (𝓝 (∑ i, (1/2 : ℝ) * c i)) := by
  refine ⟨allFairScores c budget, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  unfold observed
  apply sum_congr rfl
  intro i _
  rw [matrixWord, occupationInsertions]
  simp only [hs, one_pow, one_apply_eq_self, hm, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity : (k:ℝ) ≠ 0)]

/-- Even a valid partition with identity cutoff can fail dispersion at entropy equality. -/
theorem rejectReverseOperatorScore :
    let B : Fin 2 → ℂ →L[ℂ] ℂ := scalarStep 1
    IsPartition B (LinearIsometryEquiv.refl ℂ ℂ ^ 1) ∧
    (∀ i, (innerSL ℂ (1:ℂ) (B i 1)).re = 1/2) ∧
    (∀ c : Fin 2 → ℝ, (∑ i, exp (c i) * exp (-splitCost i/2)) ≤ 1 →
      (∑ i, (1/2 : ℝ) * c i) ≤ 0 ∧
      Tendsto (fun k => observed B 1 1 k c) atTop (𝓝 (∑ i, (1/2 : ℝ) * c i))) ∧
    ¬ Disperses id (fun _ => B) (fun _ => 1) splitCost := by
  intro B
  have price : bitPrice 1 = 1/2 := by
    simp [bitPrice, exp_neg, exp_log, one_div]
  have hm (i : Fin 2) : (innerSL ℂ (1:ℂ) (B i 1)).re = 1/2 := by
    simp [B, scalarStep, price, innerSL_apply_apply, RCLike.inner_apply]
  refine ⟨scalarPartition 1, hm, fairObservation B (scalarSum 1) hm, ?_⟩
  exact repeatedFailure (fun _ => ↑(bitPrice 1)) (by simp [price])

noncomputable def twist (i : Fin 2) : ℂ :=
  if i = 0 then (1 + Complex.I) / 2 else (1 - Complex.I) / 2

/-- The same scores and observed limits do not even imply polydisk contraction.
The twisted letters sum to the identity and preserve total squared norm. -/
theorem rejectReversePolydisk :
    let B := fun i => twist i • (1 : ℂ →L[ℂ] ℂ)
    (∑ i, B i) = 1 ∧ (∀ v, ∑ i, ‖B i v‖^2 = ‖v‖^2) ∧
    (∀ c : Fin 2 → ℝ, (∑ i, exp (c i) * exp (-splitCost i/2)) ≤ 1 →
      (∑ i, (1/2 : ℝ) * c i) ≤ 0 ∧
      Tendsto (fun k => observed B 1 1 k c) atTop (𝓝 (∑ i, (1/2 : ℝ) * c i))) ∧
    ¬ Disperses id (fun _ => B) (fun _ => 1) splitCost ∧
    ¬ (∀ z : Fin 2 → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖∑ i, z i • B i‖ ≤ 1) := by
  intro B
  have hs : ∑ i, B i = 1 := by
    rw [Fin.sum_univ_two]
    unfold B
    apply ContinuousLinearMap.ext
    intro x
    simp only [add_apply, smul_apply, one_apply_eq_self, smul_eq_mul]
    rw [← add_mul, show twist 0 + twist 1 = 1 by norm_num [twist]; ring, one_mul]
  have h0 : ‖twist 0‖^2 = 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [twist]
  have h1 : ‖twist 1‖^2 = 1/2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [twist]
  have hm (i : Fin 2) : (innerSL ℂ (1:ℂ) (B i 1)).re = 1/2 := by
    simp [B, innerSL_apply_apply, RCLike.inner_apply]
    unfold twist
    split <;> norm_num
  refine ⟨hs, ?_, fairObservation B hs hm, repeatedFailure twist (by nlinarith [norm_nonneg (twist 0)]), ?_⟩
  · intro v
    simp only [Fin.sum_univ_two, B, smul_apply, one_apply_eq_self, norm_smul, mul_pow, h0, h1]
    ring
  · intro h
    let z := fun i : Fin 2 => if i = 0 then (1:ℂ) else Complex.I
    have hz (i : Fin 2) : ‖z i‖ ≤ 1 := by unfold z; split <;> simp
    have hu := h z hz
    have hval := ((∑ i, z i • B i).le_opNorm (1:ℂ)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_one (α := ℂ)).le)
    have hu' := hval.trans hu
    simp only [Fin.sum_univ_two, B, add_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul, mul_one] at hu'
    have e : z 0 * twist 0 + z 1 * twist 1 = 1 + Complex.I := by
      norm_num [z, twist]
      linear_combination -Complex.I_mul_I / 2
    rw [e] at hu'
    have hsq : ‖1 + Complex.I‖^2 = 2 := by norm_num [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg (1 + Complex.I)]

end Ruelle
