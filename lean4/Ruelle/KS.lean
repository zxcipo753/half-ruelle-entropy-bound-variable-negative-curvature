module
public import Ruelle.Entropy
public import Mathlib.Analysis.Subadditive

@[expose] public section
open Finset Filter MeasureTheory Real
open scoped Topology ENNReal
namespace Ruelle

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → X} {m : ℕ} {P : X → Fin m}

theorem entropyNonneg (μ : Measure X) [IsProbabilityMeasure μ] (P : X → Fin m)
    (f : X → X) (T : ℕ) : 0 ≤ entropy μ P f T := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro w _
  have h : mass μ P f T w ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (log_nonpos measureReal_nonneg h)

/-- Compare the law of the concatenation with the product of the two
marginals. The second marginal uses invariance through exactly a iterates. -/
theorem entropySubadditive (hf : MeasurePreserving f μ μ) (hp : Measurable P) :
    Subadditive (entropy μ P f) := by
  intro a b
  let p := mass μ P f
  let left := fun w : Fin (a+b) → Fin m => fun i : Fin a => w (i.castAdd b)
  let right := fun w : Fin (a+b) → Fin m => fun i : Fin b => w (i.natAdd a)
  let q := fun w => p a (left w) * p b (right w)
  have hq : ∑ w, q w = 1 := by
    rw [← (Fin.appendEquiv a b).sum_comp q, Fintype.sum_prod_type]
    have e (x : Fin a → Fin m) (y : Fin b → Fin m) :
        q (Fin.appendEquiv a b (x,y)) = p a x * p b y := by
      change p a (fun i => Fin.append x y (i.castAdd b)) *
        p b (fun i => Fin.append x y (i.natAdd a)) = _
      simp
    simp_rw [e, ← mul_sum, show ∑ w, p b w = 1 from massSum μ hp hf.measurable b, mul_one]
    exact massSum μ hp hf.measurable a
  let r := fun w => q w / p (a+b) w
  obtain ⟨ir, er⟩ := nameIntegral μ hp hf.measurable (a+b) r
  have hr : (∫ x, r (itinerary P f (a+b) x) ∂μ) ≤ 1 := by
    rw [er, ← hq]
    apply sum_le_sum
    intro w _
    by_cases h : p (a+b) w = 0
    · change p (a+b) w * _ ≤ _
      rw [h, zero_mul]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
    exact (mul_div_cancel₀ (q w) h).le
  let l := fun t w => log (p t w)
  have hi (t : ℕ) := nameIntegral μ hp hf.measurable t (l t)
  have ib := ((hf.iterate a).integrable_comp (hi b).1.aestronglyMeasurable).mpr (hi b).1
  have e (x : X) : right (itinerary P f (a+b) x) = itinerary P f b (f^[a] x) := by
    funext i
    change P (f^[a+i.val] x) = P (f^[i.val] (f^[a] x))
    rw [Nat.add_comm, Function.iterate_add_apply]
  have h := integral_mono_ae ((((hi a).1.add ib).sub (hi (a+b)).1).add (integrable_const 1)) ir
    (by
      filter_upwards [positiveName μ P f a,
        (hf.iterate a).quasiMeasurePreserving.ae (positiveName μ P f b),
        positiveName μ P f (a+b)] with x ha hb hc
      change log (mass μ P f a _) + log (mass μ P f b (itinerary P f b (f^[a] x))) -
        log (mass μ P f (a+b) _) + 1 ≤ q (itinerary P f (a+b) x) / _
      unfold q
      rw [e]
      have ht := log_le_sub_one_of_pos (div_pos (mul_pos ha hb) hc)
      rw [log_div (mul_pos ha hb).ne' hc.ne', log_mul ha.ne' hb.ne'] at ht
      exact (le_sub_iff_add_le.mp ht))
  have H := h.trans hr
  erw [integral_add (((hi a).1.add ib).sub (hi (a+b)).1) (integrable_const 1),
    integral_sub ((hi a).1.add ib) (hi (a+b)).1, integral_add (hi a).1 ib,
    invariantIntegral (hf.iterate a) (hi b).1, (hi a).2, (hi b).2, (hi (a+b)).2] at H
  simp only [integral_const, probReal_univ, one_smul, l, p] at H
  unfold entropy
  linarith

theorem rateLimit (hf : MeasurePreserving f μ μ) (hp : Measurable P) :
    Tendsto (fun T : ℕ => entropy μ P f T / T) atTop (𝓝 (rate μ f P)) := by
  have h := (entropySubadditive hf hp).tendsto_lim (by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact div_nonneg (entropyNonneg μ P f t) (Nat.cast_nonneg _))
  unfold rate
  rw [h.liminf_eq]
  exact h

/-- The finite measurable partition definition in natural units,
allowing infinite entropy. Finite labels include empty atoms. -/
noncomputable def ks (μ : Measure X) (f : X → X) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (P : X → Fin m) (_ : Measurable P), ENNReal.ofReal (rate μ f P)

theorem partitionLeKS (μ : Measure X) (f : X → X) (hp : Measurable P) :
    ENNReal.ofReal (rate μ f P) ≤ ks μ f :=
  le_iSup_of_le m (le_iSup_of_le P (le_iSup_of_le hp le_rfl))

end Ruelle
