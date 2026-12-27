module
public import Ruelle.Entropy
public import Mathlib.Probability.ProductMeasure

@[expose] public section
open MeasureTheory Real Filter Finset
namespace Ruelle

noncomputable def fair : Measure (Fin 2) := (2 : ENNReal)⁻¹ • Measure.count

theorem fairProb : IsProbabilityMeasure fair := by
  constructor
  simp [fair, Measure.count_apply_finite, ENNReal.inv_mul_cancel]

attribute [local instance] fairProb

noncomputable def bits : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ => fair

theorem bitsProb : IsProbabilityMeasure bits := by unfold bits; infer_instance

attribute [local instance] bitsProb

def shift (x : ℕ → Fin 2) (i : ℕ) := x (i+1)
def readBit (x : ℕ → Fin 2) := x 0

theorem readMeasurable : Measurable readBit := measurable_pi_apply 0

theorem shiftPreserves : MeasurePreserving shift bits bits := by
  have hm : Measurable shift := Measurable.of_eval fun i => measurable_pi_apply (i+1)
  refine ⟨hm, Measure.eq_infinitePi (fun _ : ℕ => fair) ?_⟩
  intro s t ht
  have eq : shift ⁻¹' (Set.pi (↑s : Set ℕ) t) =
      Set.pi (↑(s.image Nat.succ) : Set ℕ) (fun i => t i.pred) := by
    ext x
    simp [Set.mem_pi, shift]
  rw [Measure.map_apply hm (.pi s.countable_toSet (by exact fun i _ => ht i)), eq,
    bits, Measure.infinitePi_pi _ (fun i _ => ht i.pred), prod_image Nat.succ_injective.injOn]
  simp

theorem readIterate (x : ℕ → Fin 2) (j : ℕ) : readBit (shift^[j] x) = x j := by
  induction j generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih]; rfl

theorem bitMass (T : ℕ) (w : Fin T → Fin 2) :
    mass bits readBit shift T w = exp (-(T * log 2)) := by
  let u := fun i : ℕ => if h : i < T then w ⟨i,h⟩ else 0
  have eq : atom readBit shift T w =
      Set.pi (↑(range T) : Set ℕ) (fun i => {u i}) := by
    ext x
    change itinerary readBit shift T x = w ↔ ∀ i ∈ (↑(range T) : Set ℕ), x i ∈ ({u i} : Set _)
    simp only [funext_iff, itinerary, readIterate, mem_coe, mem_range, Set.mem_singleton_iff]
    constructor
    · intro h i hi
      simpa [u, hi] using h ⟨i, hi⟩
    · intro h i
      simpa [u, i.isLt] using h i i.isLt
  rw [mass, measureReal_def, eq, bits, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [fair, exp_neg, exp_nat_mul, exp_log, ENNReal.toReal_pow]

theorem bitEntropy (T : ℕ) : entropy bits readBit shift T = T * log 2 := by
  have hn := massSum bits readMeasurable shiftPreserves.measurable T
  unfold entropy
  simp_rw [bitMass, log_exp] at *
  rw [← sum_mul, hn, one_mul, neg_neg]

theorem bitRate : rate bits shift readBit = log 2 := by
  have eq : (fun t : ℕ => entropy bits readBit shift t / t) =ᶠ[atTop] fun _ => log 2 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    rw [bitEntropy, mul_comm, mul_div_cancel_right₀ _ (by positivity)]
  exact (liminf_congr eq).trans (liminf_const _)

theorem constantTubes : TubeBounds bits shift readBit (fun _ => 2 * log 2) := by
  intro ε hε
  apply Eventually.of_forall
  intro t
  apply Eventually.of_forall
  intro x
  have he (n : ℕ) (y : ℕ → Fin 2) :
      orbit shift (fun _ => 2 * log 2) n y = n * (2 * log 2) := by
    induction n generalizing y with
    | zero => simp [orbit]
    | succ n ih => simp only [orbit, ih, Nat.cast_succ]; ring
  rw [bitMass, he, exp_le_exp]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hε.le]

def zeros (t : ℕ) := atom readBit shift t (fun _ => 0)

theorem zerosMeasurable (t : ℕ) : MeasurableSet (zeros t) :=
  atomMeasurable readMeasurable shiftPreserves.measurable t _

noncomputable def burst (x : ℕ → Fin 2) :=
  log 2 + (zeros 2).indicator (fun _ => 4 * log 2) x

theorem burstMean : Integrable burst bits ∧ (∫ x, burst x ∂bits) = 2 * log 2 := by
  have hi := (integrable_const (μ := bits) (4 * log 2)).indicator (zerosMeasurable 2)
  refine ⟨(integrable_const _).add hi, ?_⟩
  have h : bits.real (zeros 2) = ((2:ℝ)^2)⁻¹ := by
    change mass bits readBit shift 2 (fun _ => 0) = _
    rw [bitMass, exp_neg, exp_nat_mul, exp_log (by norm_num)]
  unfold burst
  rw [integral_add (integrable_const _) hi, integral_indicator_const _ (zerosMeasurable 2),
    h, smul_eq_mul, integral_const, probReal_univ, one_smul]
  ring

theorem zeroRun (t : ℕ) (x : ℕ → Fin 2) (hx : ∀ j : ℕ, j ≤ t → x j = 0) :
    orbit shift burst t x = t * (5 * log 2) := by
  induction t generalizing x with
  | zero => simp [orbit]
  | succ n ih =>
    have hz : x ∈ zeros 2 := by
      change itinerary readBit shift 2 x = _
      funext j
      rw [itinerary, readIterate]
      exact hx j (by omega)
    have he := ih (shift x) (fun j hj => hx (j+1) (by omega))
    simp only [orbit, he, Nat.cast_succ]
    rw [burst, Set.indicator_of_mem hz]
    ring

theorem burstFailure : ¬ MomentBounds bits shift readBit burst := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  intro h
  obtain ⟨t, ht, hb⟩ := ((eventually_ge_atTop (8:ℕ)).and (h (log 2 / 4) (by positivity))).exists
  let c := exp (((t:ℝ)+2) * log 2)
  have hi := (integrable_const (μ := bits) c).indicator (zerosMeasurable (t+1))
  have lo : (zeros (t+1)).indicator (fun _ => c) ≤
      fun x => exp (score bits shift readBit burst t (t*(log 2/4)) x) := by
    intro x
    by_cases hx : x ∈ zeros (t+1)
    · have he : ∀ j : ℕ, j ≤ t → x j = 0 := by
        intro j hj
        have hx' : itinerary readBit shift (t+1) x = fun _ => 0 := hx
        simpa [itinerary, readIterate] using congrFun hx' ⟨j, by omega⟩
      dsimp only
      rw [Set.indicator_of_mem hx, score, zeroRun t x he, bitMass, log_exp]
      apply exp_le_exp.mpr
      have ht' : (8:ℝ) ≤ t := by exact_mod_cast ht
      linarith [mul_le_mul_of_nonneg_right ht' hl.le]
    · rw [Set.indicator_of_notMem hx]
      exact (exp_pos _).le
  have ha := (integral_mono hi hb.1 lo).trans hb.2
  have hm : bits.real (zeros (t+1)) = exp (-((↑(t+1) : ℝ) * log 2)) :=
    bitMass (t+1) _
  rw [integral_indicator_const _ (zerosMeasurable (t+1)), hm, smul_eq_mul] at ha
  unfold c at ha
  rw [← exp_add, exp_le_one_iff, Nat.cast_succ] at ha
  linarith

theorem positiveSeparation :
    IsProbabilityMeasure bits ∧ MeasurePreserving shift bits bits ∧ Measurable readBit ∧
    Integrable burst bits ∧ (∀ x, 0 < burst x) ∧
    (∀ t, entropy bits readBit shift t = t * log 2) ∧
    (∫ x, burst x ∂bits) / 2 = rate bits shift readBit ∧ 0 < rate bits shift readBit ∧
    ¬ MomentBounds bits shift readBit burst ∧ ¬ TubeBounds bits shift readBit burst := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨bitsProb, shiftPreserves, readMeasurable, burstMean.1, ?_, bitEntropy,
    by rw [burstMean.2, bitRate]; ring, bitRate.symm ▸ hl, burstFailure, ?_⟩
  · intro x
    unfold burst
    by_cases hx : x ∈ zeros 2
    · rw [Set.indicator_of_mem hx]; positivity
    · rw [Set.indicator_of_notMem hx]; positivity
  · intro h
    apply burstFailure
    intro ε hε
    filter_upwards [h ε hε] with t ht using tubeMoment shiftPreserves readMeasurable burstMean.1 ht

end Ruelle
