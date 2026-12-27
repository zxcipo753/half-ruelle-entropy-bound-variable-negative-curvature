module
public import Ruelle.Score
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
open Finset Real MeasureTheory
namespace Ruelle

theorem coreCost {m : ℕ} (p mass core α : Fin m → ℝ) (M : ℝ)
    (hp : ∀ i, 0 < p i) (bp : ∑ i, p i ≤ 1)
    (norm : ∑ i, mass i = 1) (mass0 : ∀ i, 0 ≤ mass i)
    (prices : ∀ i, mass i ≤ 2*p i) (sub : ∀ i, core i ≤ mass i)
    (rest : ∀ i, core i ≤ α i) (cap : ∀ i, -log (p i) ≤ M) :
    ∑ i, α i * (-log (p i)) ≤
      (∑ i, mass i * (-log (mass i))) + log 2 + (∑ i, (α i - core i))*M := by
  have per (i : Fin m) : α i * (-log (p i)) ≤
      mass i * (-log (mass i)) + mass i * log 2 + (α i - core i)*M := by
    have h1 : p i ≤ 1 :=
      (single_le_sum (f := p) (fun j _ => (hp j).le) (mem_univ i)).trans bp
    have h2 := mul_le_mul_of_nonneg_right (sub i) (neg_nonneg.mpr (log_nonpos (hp i).le h1))
    have h3 := mul_le_mul_of_nonneg_left (cap i) (sub_nonneg.mpr (rest i))
    rcases (mass0 i).eq_or_lt with z | pos
    · rw [← z] at h2 ⊢
      linarith
    · have a := log_le_log pos (prices i)
      rw [log_mul (by norm_num) (hp i).ne'] at a
      linarith [mul_le_mul_of_nonneg_left a pos.le]
  have h := sum_le_sum (s := univ) (fun i _ => per i)
  rwa [sum_add_distrib, sum_add_distrib, ← sum_mul, norm, one_mul, ← sum_mul] at h

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

noncomputable def orbit (f : X → X) (J : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | t+1 => fun x => J x + orbit f J t (f x)

theorem invariantIntegral {f : X → X} (hf : MeasurePreserving f μ μ)
    {u : X → ℝ} (hu : Integrable u μ) :
    (∫ x, u (f x) ∂μ) = ∫ x, u x ∂μ := by
  have a : AEStronglyMeasurable u (μ.map f) := hf.map_eq.symm ▸ hu.aestronglyMeasurable
  exact (integral_map hf.measurable.aemeasurable a).symm.trans (by rw [hf.map_eq])

theorem orbitMean {f : X → X} (hf : MeasurePreserving f μ μ)
    {J : X → ℝ} (hj : Integrable J μ) (T : ℕ) :
    Integrable (orbit f J T) μ ∧
    (∫ x, orbit f J T x ∂μ) = (T : ℝ) * ∫ x, J x ∂μ := by
  induction T with
  | zero => simp [orbit]
  | succ t ih =>
    have hi := (hf.integrable_comp ih.1.aestronglyMeasurable).mpr ih.1
    refine ⟨hj.add hi, ?_⟩
    simp only [orbit]
    erw [integral_add hj hi, invariantIntegral hf ih.1, ih.2, Nat.cast_succ]
    ring

theorem changeVolume {f : X → X} (hf : MeasurePreserving f μ μ)
    {J u : X → ℝ} (hj : Integrable J μ) (hu : Integrable u μ) :
    (∫ x, J x + u (f x) - u x ∂μ) = ∫ x, J x ∂μ := by
  have hi := (hf.integrable_comp hu.aestronglyMeasurable).mpr hu
  erw [integral_sub (hj.add hi) hu, integral_add hj hi, invariantIntegral hf hu]
  ring

variable [IsProbabilityMeasure μ]

theorem letterLower {m : ℕ} (q : Fin m → X → ℝ) (L : Fin m → ℝ)
    (a : X → ℝ) (δ : ℝ) (ha : Integrable a μ)
    (hq : ∀ i, Integrable (q i) μ)
    (localData : ∀ᵐ x ∂μ, (∑ i, q i x) = 1 ∧
      ∀ i, 0 ≤ q i x ∧ (0 < q i x → a x - δ ≤ L i)) :
    (∫ x, a x ∂μ) - δ ≤ ∑ i, (∫ x, q i x ∂μ) * L i := by
  have hi := fun i (_ : i ∈ univ) => (hq i).mul_const (L i)
  have h := integral_mono_ae (ha.sub (integrable_const δ)) (integrable_finsetSum univ hi)
    (by
      filter_upwards [localData] with x hx
      change a x - δ ≤ ∑ i, q i x * L i
      calc
        _ = ∑ i, q i x * (a x - δ) := by rw [← sum_mul, hx.1, one_mul]
        _ ≤ _ := by
          apply sum_le_sum
          intro i _
          rcases (hx.2 i).1.eq_or_lt with z | pos
          · simp [← z]
          exact mul_le_mul_of_nonneg_left ((hx.2 i).2 pos) pos.le)
  erw [integral_sub ha (integrable_const δ), integral_finsetSum univ hi] at h
  simpa [integral_mul_const] using h

open Filter

variable {m : ℕ} {P : X → Fin m} {f : X → X}

def itinerary (P : X → Fin m) (f : X → X) (T : ℕ) (x : X) (j : Fin T) : Fin m :=
  P (f^[j.val] x)

def atom (P : X → Fin m) (f : X → X) (T : ℕ) (w : Fin T → Fin m) : Set X :=
  {x | itinerary P f T x = w}

noncomputable def mass (μ : Measure X) (P : X → Fin m) (f : X → X) (T : ℕ)
    (w : Fin T → Fin m) : ℝ := μ.real (atom P f T w)

noncomputable def entropy (μ : Measure X) (P : X → Fin m) (f : X → X) (T : ℕ) : ℝ :=
  -(∑ w, mass μ P f T w * log (mass μ P f T w))

noncomputable def rate (μ : Measure X) (f : X → X) (P : X → Fin m) : ℝ :=
  liminf (fun T : ℕ => entropy μ P f T / T) atTop

theorem atomMeasurable (hp : Measurable P) (hf : Measurable f) (T : ℕ) (w : Fin T → Fin m) :
    MeasurableSet (atom P f T w) := by
  have hi : Measurable (itinerary P f T) :=
    Measurable.of_eval fun j => hp.comp (hf.iterate j.val)
  exact hi (measurableSet_singleton w)

theorem nameIntegral (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : Measurable P) (hf : Measurable f) (T : ℕ) (g : (Fin T → Fin m) → ℝ) :
    Integrable (fun x => g (itinerary P f T x)) μ ∧
    (∫ x, g (itinerary P f T x) ∂μ) = ∑ w, mass μ P f T w * g w := by
  let b := fun w => (atom P f T w).indicator (fun _ => g w)
  have hi : ∀ w, Integrable (b w) μ := fun w =>
    (integrable_const _).indicator (atomMeasurable hp hf T w)
  have eq : (fun x => g (itinerary P f T x)) = fun x => ∑ w, b w x := by
    funext x
    rw [sum_eq_single (itinerary P f T x)]
    · simp [b, atom]
    · intro w _ hw
      exact Set.indicator_of_notMem (show x ∉ atom P f T w from Ne.symm hw) _
    · simp
  rw [eq]
  refine ⟨integrable_finsetSum univ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum univ (fun i _ => hi i)]
  exact sum_congr rfl fun w _ => integral_indicator_const _ (atomMeasurable hp hf T w)

theorem massSum (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : Measurable P) (hf : Measurable f) (T : ℕ) :
    ∑ w, mass μ P f T w = 1 := by
  simpa using (nameIntegral μ hp hf T (fun _ => 1)).2.symm

theorem positiveName (μ : Measure X) [IsProbabilityMeasure μ] (P : X → Fin m)
    (f : X → X) (T : ℕ) : ∀ᵐ x ∂μ, 0 < mass μ P f T (itinerary P f T x) := by
  have h : ∀ᵐ x ∂μ, ∀ w, itinerary P f T x = w → 0 < mass μ P f T w := by
    apply ae_all_iff.mpr
    intro w
    rcases (show 0 ≤ mass μ P f T w from measureReal_nonneg).eq_or_lt with e | e
    · have z : μ (atom P f T w) = 0 := (measureReal_eq_zero_iff).mp e.symm
      exact ae_iff.mpr (measure_mono_null (fun x hx => by
        change ¬ (_ → _) at hx
        exact Classical.byContradiction fun hn => hx (fun he => (hn he).elim)) z)
    exact Eventually.of_forall fun _ _ => e
  filter_upwards [h] with x hx using hx _ rfl

theorem entropyUpper [NeZero m] (μ : Measure X) [IsProbabilityMeasure μ]
    (hp : Measurable P) (hf : Measurable f) (T : ℕ) :
    entropy μ P f T ≤ T * log m := by
  let p := mass μ P f T
  have hn : ∑ w, p w = 1 := massSum μ hp hf T
  have h0 : ∀ w, 0 ≤ p w := fun _ => measureReal_nonneg
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have mom : Moment p (fun w => -log (p w) - T * log m) := by
    calc
      _ ≤ ∑ _w : Fin T → Fin m, ((m : ℝ)^T)⁻¹ := by
        apply sum_le_sum
        intro w _
        rcases (h0 w).eq_or_lt with h | h
        · rw [← h, zero_mul]
          positivity
        rw [exp_sub, exp_neg, exp_log h, exp_nat_mul, exp_log hm, ← mul_div_assoc,
          mul_inv_cancel₀ h.ne', one_div]
      _ = 1 := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow]
        exact mul_inv_cancel₀ (by positivity)
  have h := meanScore h0 hn mom
  simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hn, one_mul] at h
  exact sub_nonpos.mp h

noncomputable def score (μ : Measure X) (f : X → X) (P : X → Fin m) (J : X → ℝ)
    (T : ℕ) (δ : ℝ) (x : X) : ℝ :=
  orbit f J T x / 2 + log (mass μ P f T (itinerary P f T x)) - δ

def BlockMoment (μ : Measure X) (f : X → X) (P : X → Fin m) (J : X → ℝ)
    (T : ℕ) (δ : ℝ) : Prop :=
  Integrable (fun x => exp (score μ f P J T δ x)) μ ∧
    (∫ x, exp (score μ f P J T δ x) ∂μ) ≤ 1

def Tube (μ : Measure X) (f : X → X) (P : X → Fin m) (J : X → ℝ)
    (T : ℕ) (δ : ℝ) : Prop :=
  ∀ᵐ x ∂μ, mass μ P f T (itinerary P f T x) ≤ exp (δ - orbit f J T x / 2)

def TubeBounds (μ : Measure X) (f : X → X) (P : X → Fin m) (J : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, Tube μ f P J T (T * ε)

def MomentBounds (μ : Measure X) (f : X → X) (P : X → Fin m) (J : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℕ in atTop, BlockMoment μ f P J T (T * ε)

variable {J : X → ℝ} {T : ℕ} {δ : ℝ}

theorem scoreIntegral (hf : MeasurePreserving f μ μ) (hp : Measurable P)
    (hj : Integrable J μ) (T : ℕ) (δ : ℝ) :
    Integrable (score μ f P J T δ) μ ∧
    (∫ x, score μ f P J T δ x ∂μ) =
      T * (∫ x, J x ∂μ) / 2 - entropy μ P f T - δ := by
  obtain ⟨hi, he⟩ := orbitMean hf hj T
  obtain ⟨hl, hl'⟩ := nameIntegral μ hp hf.measurable T (fun w => log (mass μ P f T w))
  refine ⟨((hi.div_const 2).add hl).sub (integrable_const δ), ?_⟩
  unfold score
  erw [integral_sub ((hi.div_const 2).add hl) (integrable_const δ),
    integral_add (hi.div_const 2) hl, integral_div, he, hl']
  simp [entropy]

theorem tubeMoment (hf : MeasurePreserving f μ μ) (hp : Measurable P)
    (hj : Integrable J μ) (h : Tube μ f P J T δ) : BlockMoment μ f P J T δ := by
  have le : ∀ᵐ x ∂μ, exp (score μ f P J T δ x) ≤ (1:ℝ) := by
    filter_upwards [h, positiveName μ P f T] with x hx hx'
    rw [exp_le_one_iff]
    unfold score
    linarith [(log_le_iff_le_exp hx').mpr hx]
  have hs := (scoreIntegral hf hp hj T δ).1
  have hi : Integrable (fun x => exp (score μ f P J T δ x)) μ :=
    (integrable_const (1:ℝ)).mono_nonneg
      (continuous_exp.comp_aestronglyMeasurable hs.aestronglyMeasurable)
      (Eventually.of_forall fun _ => (exp_pos _).le) le
  refine ⟨hi, ?_⟩
  simpa using integral_mono_ae hi (integrable_const (1:ℝ)) le

theorem blockBound (hf : MeasurePreserving f μ μ) (hp : Measurable P)
    (hj : Integrable J μ) (h : BlockMoment μ f P J T δ) :
    T * (∫ x, J x ∂μ) / 2 - δ ≤ entropy μ P f T := by
  obtain ⟨hi, he⟩ := scoreIntegral hf hp hj T δ
  have ht := (integral_mono (hi.add (integrable_const 1)) h.1
    (fun x => add_one_le_exp (score μ f P J T δ x))).trans h.2
  erw [integral_add hi (integrable_const 1), he] at ht
  simp only [integral_const, probReal_univ, one_smul] at ht
  linarith

theorem momentRate [NeZero m] (hf : MeasurePreserving f μ μ) (hp : Measurable P)
    (hj : Integrable J μ) (h : MomentBounds μ f P J) :
    (∫ x, J x ∂μ) / 2 ≤ rate μ f P := by
  have ub : IsBoundedUnder (· ≤ ·) atTop (fun t : ℕ => entropy μ P f t / t) := by
    apply isBoundedUnder_of_eventually_le (a := log m)
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    rw [div_le_iff₀ (by exact_mod_cast ht : (0:ℝ) < t), mul_comm]
    exact entropyUpper μ hp hf.measurable t
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le ub.isCoboundedUnder_ge
  filter_upwards [h ε hε, eventually_gt_atTop (0:ℕ)] with t hb ht
  rw [le_div_iff₀ (by exact_mod_cast ht : (0:ℝ) < t)]
  linarith [blockBound hf hp hj hb]

theorem halfRuelle [NeZero m] (hf : MeasurePreserving f μ μ) (hp : Measurable P)
    (hj : Integrable J μ) (h : TubeBounds μ f P J) :
    (∫ x, J x ∂μ) / 2 ≤ rate μ f P := by
  apply momentRate hf hp hj
  intro ε hε
  filter_upwards [h ε hε] with t ht using tubeMoment hf hp hj ht

end Ruelle
