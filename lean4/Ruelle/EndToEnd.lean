module
public import Ruelle.Letters
public import Ruelle.Dispersion
public import Ruelle.Hilbert

@[expose] public section
open MeasureTheory Finset Filter Real
open scoped Topology ENNReal
namespace Ruelle

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → X} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- From ordered operators to the supremum over finite partitions. The
partition may change with accuracy but stays fixed as T tends to infinity.
The inner index k is a diagonal sequence for a fixed alphabet. -/
theorem fixedOperatorKS (hf : MeasurePreserving f μ μ) (j : ℝ → X → ℝ)
    (hj : Integrable (j 1) μ)
    (m : ℝ → ℕ) (labels : (η : ℝ) → X → Fin (m η)) (hp : ∀ η > 0, Measurable (labels η))
    (l : ℝ → ℕ → ℕ)
    (q : ∀ η T, Fin (l η T) → X → ℝ) (S : ∀ η T, Fin (l η T) → Set (X × ℝ))
    (p : ∀ η T, Fin (l η T) → ℝ) (E : ℝ → ℕ → Set X) (M : ℝ → ℕ → ℝ)
    (N : ℝ → ℕ → ℕ → ℕ) (B : ∀ η T, ℕ → Fin (l η T) → V →L[ℂ] V)
    (P : ℕ → V →L[ℂ] V) (U : ℕ → V ≃ₗᵢ[ℂ] V) (ψ : ℕ → V)
    (Q : ℕ → (X → ℝ) → V →L[ℂ] V) (R D : ℝ → ℕ → ℕ → ℝ)
    (state : ∀ k, ‖ψ k‖ = 1 ∧ ‖P k‖ ≤ 1)
    (realize : ∀ η T k i, B η T k i = stepMap (U k ^ T) * Q k (q η T i))
    (smoothing : ∀ η > 0, ∀ᶠ T : ℕ in atTop,
      let Q := q η T
      let U := S η T
      let prices := p η T
      (∀ i, Integrable (Q i) μ) ∧
      (∀ᵐ x ∂μ, (∑ i, Q i x) = 1 ∧ ∀ i, 0 ≤ Q i x) ∧
      (∀ i, 0 < prices i) ∧ (∑ i, prices i) ≤ 1 ∧
      (∀ i, -log (prices i) ≤ M η T) ∧ MeasurableSet (E η T) ∧
      μ.real (E η T) * M η T ≤ T*η ∧
      (∀ᵐ x ∂μ, x ∉ E η T → ∀ i, 0 < Q i x →
        mass μ (labels η) f T (itinerary (labels η) f T x) ≤ 2*prices i) ∧
      (∀ᵐ x ∂μ, ∀ i, 0 < Q i x → (x, (1:ℝ)) ∈ U i) ∧
      (∀ i x, (x, (1:ℝ)) ∈ U i → ∀ y ∈ U i, ∀ a : ℕ, a < T →
        |j 1 (f^[a] x) - j 1 (f^[a] y.1)| ≤ η) ∧
      (∀ i, ∀ y ∈ U i, |j (y.2*T) y.1 - orbit f (j 1) T y.1| ≤ T*η))
    (propagation : ∀ η > 0, ∀ᶠ T : ℕ in atTop,
      let n := N η T
      let A := B η T
      let J := floorJ j T (S η T)
      Tendsto n atTop atTop ∧
      (∀ k, IsPartition (fun i => stepMap (U k ^ T) * Q k (q η T i)) (U k ^ T)) ∧
      (∀ i, Tendsto (fun k => (innerSL ℂ (ψ k) (A k i (ψ k))).re)
        atTop (𝓝 (∫ y, q η T i y ∂μ))) ∧
      (∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ∀ a ≤ n k,
        ‖(innerSL ℂ (ψ k)).comp (stepMap (U k ^ T)^a) - innerSL ℂ (ψ k)‖ ≤ r ∧
        ‖(stepMap (U k ^ T)^a) (P k (ψ k)) - ψ k‖ ≤ r) ∧
      Tendsto (fun k => R η T k / n k) atTop (𝓝 0) ∧
      Tendsto (fun k => D η T k / n k) atTop atTop ∧
      (∀ᶠ k in atTop, ∀ w, ‖wordOp (A k) (n k) w * P k‖ ≤
        exp (R η T k) * (∏ a, exp (-J (w a)/2)) + exp (-D η T k))) :
    (∀ η > 0, ∀ᶠ T : ℕ in atTop, ∀ c : Fin (l η T) → ℝ,
      (∑ i, exp (c i) * exp (-floorJ j T (S η T) i/2)) ≤ 1 →
      let a := ∑ i, (∫ y, q η T i y ∂μ) * c i
      a ≤ 0 ∧ Tendsto (fun k => observed (B η T k) (P k) (ψ k) (N η T k) c)
        atTop (𝓝 a)) ∧
    ENNReal.ofReal ((∫ x, j 1 x ∂μ) / 2) ≤ ks μ f := by
  have scores : ∀ η > 0, ∀ᶠ T : ℕ in atTop, ∀ c : Fin (l η T) → ℝ,
      (∑ i, exp (c i) * exp (-floorJ j T (S η T) i/2)) ≤ 1 →
      let a := ∑ i, (∫ y, q η T i y ∂μ) * c i
      a ≤ 0 ∧ Tendsto (fun k => observed (B η T k) (P k) (ψ k) (N η T k) c)
        atTop (𝓝 a) := by
    intro η hη
    filter_upwards [smoothing η hη, propagation η hη] with T hq ha c hb
    obtain ⟨lengths, part, limit, exterior, hr, hd, word⟩ := ha
    have hnorm := partitionMass hq.1 (hq.2.1.mono (fun _ h => h.1))
    have disp := absorbRemainder (N η T) (B η T) P (floorJ j T (S η T)) (R η T) (D η T)
      lengths hr hd word
    refine operatorScore (N η T) (B η T) P (fun k => U k ^ T) ψ _
      (floorJ j T (S η T)) c hnorm hb lengths state ?_ limit exterior disp
    intro k
    rw [show B η T k = _ from funext (realize η T k)]
    exact part k
  refine ⟨scores, ?_⟩
  let d := (∫ x, j 1 x ∂μ) / 2
  have fixed (η : ℝ) (hη : 0 < η) : d - 2*η ≤ rate μ f (labels η) := by
    have hl : Tendsto (fun T : ℕ => log 2 / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht := (rateLimit hf (hp η hη)).add hl
    rw [add_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [smoothing η hη, scores η hη, eventually_gt_atTop 0]
      with T hq ha hT
    obtain ⟨hi, cover, price, budget, cap, he, small, core, support, osc, radial⟩ := hq
    let J := floorJ j T (S η T)
    let α := fun i => ∫ y, q η T i y ∂μ
    let c := fun i => J i / 2 + log (p η T i)
    have hb : ∑ i, exp (c i) * exp (-J i/2) ≤ 1 := by
      simp only [c, cancelPrice _ _ (price _)]
      exact budget
    have mean : ∑ i, α i * c i ≤ 0 := (ha c hb).1
    have cost := smoothCost (hp η hη) hf.measurable T (p η T) (q η T) (E η T) (M η T)
      he hi price cap cover core
    have lower := floorMean hf j hj T η (q η T) (S η T) hi cover support osc radial
    simp only [c, α, J, mul_add, ← mul_div_assoc, sum_add_distrib, ← sum_div] at mean
    simp only [mul_neg, sum_neg_distrib] at cost
    rw [← add_div, le_div_iff₀ (by positivity : (0:ℝ) < T)]
    unfold d
    linarith
  have ht : Tendsto (fun η : ℝ => d - 2*η) (𝓝[>] 0) (𝓝 d) := by
    have h : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := d)).sub (h.const_mul 2)
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (ENNReal.ofReal_le_ofReal (fixed η hη)).trans (partitionLeKS μ f (hp η hη))

end Ruelle
