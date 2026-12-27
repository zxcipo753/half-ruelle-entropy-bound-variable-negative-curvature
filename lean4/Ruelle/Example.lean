module
public import Ruelle.EndToEnd
public import Ruelle.Shift

@[expose] public section
open MeasureTheory Finset Filter Real
open scoped Topology ENNReal
namespace Ruelle

attribute [local instance] bitsProb

noncomputable def coding (T : ℕ) : Fin (2^T) ≃ (Fin T → Fin 2) :=
  Fintype.equivOfCardEq (by simp)

noncomputable def bitPrice (T : ℕ) := exp (-(T * log 2))

noncomputable def bitLetter (T : ℕ) (i : Fin (2^T)) : (ℕ → Fin 2) → ℝ :=
  (atom readBit shift T (coding T i)).indicator (fun _ => 1)

def bitSupport (T : ℕ) (i : Fin (2^T)) : Set ((ℕ → Fin 2) × ℝ) :=
  {y | y.1 ∈ atom readBit shift T (coding T i) ∧ y.2 = 1}

noncomputable def expansion (t : ℝ) (_ : ℕ → Fin 2) := t * (2 * log 2)

theorem bitOrbit (T : ℕ) (x : ℕ → Fin 2) :
    orbit shift (expansion 1) T x = T*(2*log 2) := by
  induction T generalizing x with
  | zero => simp [orbit]
  | succ n ih => simp only [orbit, ih, Nat.cast_succ]; unfold expansion; ring

theorem bitFloor (T : ℕ) (i : Fin (2^T)) :
    floorJ expansion T (bitSupport T) i = T*(2*log 2) := by
  have hm : 0 < mass bits readBit shift T (coding T i) := by rw [bitMass]; positivity
  have hn : (atom readBit shift T (coding T i)).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    simp [mass, he] at hm
  obtain ⟨x, hx⟩ := hn
  have eq : ((fun y : (ℕ → Fin 2) × ℝ => expansion (y.2*T) y.1) '' bitSupport T i) =
      {T*(2*log 2)} := by
    ext a
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [expansion, show y.2 = 1 from hy.2]
    · rintro rfl
      exact ⟨(x,1), ⟨hx,rfl⟩, by simp [expansion]⟩
  rw [floorJ, eq, csInf_singleton]

theorem priceSum (T : ℕ) : (∑ _ : Fin (2^T), bitPrice T) = 1 := by
  have h := massSum bits readMeasurable shiftPreserves.measurable T
  rw [← (coding T).sum_comp] at h
  simpa only [bitMass, bitPrice] using h

noncomputable def scalarStep (T : ℕ) (_ : Fin (2^T)) : ℂ →L[ℂ] ℂ :=
  (bitPrice T : ℂ) • 1

theorem scalarNorm (T : ℕ) (i : Fin (2^T)) : ‖scalarStep T i‖ = bitPrice T := by
  rw [scalarStep, norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (exp_pos _)

theorem scalarSum (T : ℕ) : ∑ i, scalarStep T i = 1 := by
  unfold scalarStep
  rw [← sum_smul, ← Complex.ofReal_sum, priceSum, Complex.ofReal_one, one_smul]

theorem scalarPhase (T : ℕ) (z : Fin (2^T) → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖∑ i, z i • scalarStep T i‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  rw [← priceSum T]
  apply sum_le_sum
  intro i _
  rw [norm_smul, scalarNorm]
  exact mul_le_of_le_one_left (exp_pos _).le (hz i)

theorem scalarDispersion (T n : ℕ) (w : Fin n → Fin (2^T)) :
    ‖wordOp (scalarStep T) n w‖ ≤ ∏ a, exp (-floorJ expansion T (bitSupport T) (w a)/2) := by
  induction n with
  | zero => simp [wordOp]
  | succ n ih =>
    rw [wordOp, Fin.prod_univ_succ]
    apply (norm_mul_le _ _).trans
    rw [scalarNorm, bitFloor, mul_comm]
    have eq : bitPrice T = exp (-(T*(2*log 2))/2) := by unfold bitPrice; congr 1; ring
    rw [eq]
    exact mul_le_mul_of_nonneg_left (ih _) (exp_pos _).le

theorem bitMean (T : ℕ) (i : Fin (2^T)) :
    (∫ x, bitLetter T i x ∂bits) = bitPrice T := by
  rw [bitLetter, integral_indicator_const _
    (atomMeasurable readMeasurable shiftPreserves.measurable T _), smul_eq_mul, mul_one]
  exact bitMass T _

theorem identityBlock (T : ℕ) : stepMap (LinearIsometryEquiv.refl ℂ ℂ ^ T) = 1 := by
  change stepMap ((1 : ℂ ≃ₗᵢ[ℂ] ℂ) ^ T) = 1
  rw [one_pow]
  rfl

theorem scalarPartition (T : ℕ) :
    IsPartition (scalarStep T) (LinearIsometryEquiv.refl ℂ ℂ ^ T) := by
  refine ⟨(scalarSum T).trans (identityBlock T).symm, ?_, scalarPhase T⟩
  intro x
  have h := single_le_sum (f := fun _ : Fin (2^T) => bitPrice T)
    (fun _ _ => (exp_pos _).le) (mem_univ (⟨0, by positivity⟩ : Fin (2^T)))
  calc
    _ ≤ ∑ _ : Fin (2^T), bitPrice T * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      rw [scalarStep, smul_apply, one_apply_eq_self, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (show 0 < bitPrice T from exp_pos _), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_of_le_one (exp_pos _).le (h.trans (priceSum T).le) (by decide))
        (sq_nonneg _)
    _ = _ := by rw [← sum_mul, priceSum, one_mul]

/-- A positive-entropy specialization of the full operator argument. -/
theorem binaryFixedKS : ENNReal.ofReal (log 2) ≤ ks bits shift := by
  have he : (∫ x, expansion 1 x ∂bits) / 2 = log 2 := by simp [expansion]
  rw [← he]
  refine (fixedOperatorKS (V := ℂ) shiftPreserves expansion (integrable_const _)
    (fun _ => 2) (fun _ => readBit) (fun _ _ => readMeasurable)
    (fun _ T => 2^T) (fun _ => bitLetter) (fun _ => bitSupport)
    (fun _ T _ => bitPrice T) (fun _ _ => ∅) (fun _ T => -log (bitPrice T))
    (fun _ _ k => k) (fun _ T _ => scalarStep T) (fun _ => 1)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun _ => 1)
    (fun _ g => Complex.ofReal (∫ x, g x ∂bits) • 1)
    (fun _ _ _ => 0) (fun _ _ k => (k:ℝ)*k) (fun _ => by simp) ?_ ?_ ?_).2
  · intro η T k i
    rw [bitMean T i, identityBlock]
    exact (one_mul _).symm
  · intro η hη
    apply Eventually.of_forall
    intro T
    have hpos : 0 < bitPrice T := exp_pos _
    have h0 : 0 ≤ (T:ℝ)*η := by positivity
    have active (x : ℕ → Fin 2) (i : Fin (2^T)) (hi : 0 < bitLetter T i x) :
        x ∈ atom readBit shift T (coding T i) := by
      by_contra hn
      simp [bitLetter, Set.indicator_of_notMem hn] at hi
    refine ⟨fun i => (integrable_const _).indicator
      (atomMeasurable readMeasurable shiftPreserves.measurable T _), ?_,
      fun _ => hpos, (priceSum T).le, fun _ => le_rfl, MeasurableSet.empty,
      by simpa using h0, ?_, ?_, ?_, ?_⟩
    · apply Eventually.of_forall
      intro x
      constructor
      · rw [sum_eq_single ((coding T).symm (itinerary readBit shift T x))]
        · simp [bitLetter, atom]
        · intro i _ hi
          apply Set.indicator_of_notMem
          intro h
          exact hi ((coding T).eq_symm_apply.mpr (Eq.symm h))
        · simp
      · intro i
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    · exact Eventually.of_forall fun _ _ _ _ => by rw [bitMass]; unfold bitPrice at *; linarith
    · exact Eventually.of_forall fun x i hi => ⟨active x i hi, rfl⟩
    · intro i x _ y _ a _
      simpa [expansion] using hη.le
    · intro i y hy
      rw [bitOrbit, show y.2 = 1 from hy.2]
      simpa [expansion] using h0
  · intro η _
    apply Eventually.of_forall
    intro T
    refine ⟨tendsto_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      simp only [bitMean, identityBlock, one_mul]
      change IsPartition (scalarStep T) _
      exact scalarPartition T
    · intro i
      rw [bitMean]
      simp [scalarStep, innerSL_apply_apply, RCLike.inner_apply]
    · intro r hr
      have eq : (innerSL ℂ (1 : ℂ)).comp (1 : ℂ →L[ℂ] ℂ) = innerSL ℂ 1 := rfl
      exact Eventually.of_forall fun k a _ => by simp [identityBlock, eq, hr.le]
    · simp
    · apply (tendsto_natCast_atTop_atTop (R := ℝ)).congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
      exact (mul_div_cancel_right₀ (k:ℝ) (by positivity : (k:ℝ) ≠ 0)).symm
    · apply Eventually.of_forall
      intro k w
      rw [mul_one, exp_zero, one_mul]
      exact (scalarDispersion T k w).trans (le_add_of_nonneg_right (exp_pos _).le)

end Ruelle
