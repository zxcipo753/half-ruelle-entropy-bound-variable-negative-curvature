module
public import Ruelle.KS
public import Ruelle.Interpolation

@[expose] public section
open MeasureTheory Finset Filter Real
open scoped Topology ENNReal
namespace Ruelle

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → X} {m l : ℕ} {P : X → Fin m}

theorem partitionMass {q : Fin l → X → ℝ} (hi : ∀ i, Integrable (q i) μ)
    (h : ∀ᵐ x ∂μ, ∑ i, q i x = 1) :
    ∑ i, (∫ x, q i x ∂μ) = 1 := by
  rw [← integral_finsetSum _ (fun i _ => hi i), integral_congr_ae h]
  simp

/-- Charge the good set by the observed name, the exceptional set by the
largest cost. No bound on the cardinality of the extra alphabet is needed. -/
theorem smoothCost (hp : Measurable P) (hf : Measurable f) (T : ℕ)
    (p : Fin l → ℝ) (q : Fin l → X → ℝ) (E : Set X) (M : ℝ)
    (he : MeasurableSet E) (hi : ∀ i, Integrable (q i) μ)
    (price : ∀ i, 0 < p i) (cap : ∀ i, -log (p i) ≤ M)
    (cover : ∀ᵐ x ∂μ, (∑ i, q i x) = 1 ∧ ∀ i, 0 ≤ q i x)
    (core : ∀ᵐ x ∂μ, x ∉ E → ∀ i, 0 < q i x →
        mass μ P f T (itinerary P f T x) ≤ 2*p i) :
    ∑ i, (∫ x, q i x ∂μ) * (-log (p i)) ≤ entropy μ P f T + log 2 + μ.real E * M := by
  let cost := fun w => -log (mass μ P f T w)
  obtain ⟨ic, ec⟩ := nameIntegral μ hp hf T cost
  have ib := (integrable_const (μ := μ) M).indicator he
  have iq := fun i (_ : i ∈ univ) => (hi i).mul_const (-log (p i))
  have hh := integral_mono_ae (integrable_finsetSum univ iq)
    ((ic.add (integrable_const (log 2))).add ib) (by
      filter_upwards [cover, core, positiveName μ P f T] with x hx hc hm
      let v := cost (itinerary P f T x) + log 2 + E.indicator (fun _ => M) x
      change ∑ i, q i x * (-log (p i)) ≤ v
      calc
        _ ≤ ∑ i, q i x * v := by
          apply sum_le_sum
          intro i _
          rcases (hx.2 i).eq_or_lt with hz | hpos
          · simp [← hz]
          apply mul_le_mul_of_nonneg_left _ hpos.le
          dsimp only [v, cost]
          by_cases hb : x ∈ E
          · rw [Set.indicator_of_mem hb]
            have h1 : mass μ P f T (itinerary P f T x) ≤ 1 :=
              (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
            linarith [cap i, log_nonpos hm.le h1, log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
          rw [Set.indicator_of_notMem hb]
          have h := log_le_log hm (hc hb i hpos)
          rw [log_mul (by norm_num) (price i).ne'] at h
          linarith
        _ = v := by rw [← sum_mul, hx.1, one_mul])
  erw [integral_finsetSum univ iq, integral_add (ic.add (integrable_const (log 2))) ib,
    integral_add ic (integrable_const (log 2)), ec, integral_indicator_const _ he] at hh
  simp only [integral_mul_const] at hh
  simpa [cost, entropy] using hh

/-- The weight uses the infimum over the whole supplied support in
position and radius, including off-shell points. -/
noncomputable def floorJ (j : ℝ → X → ℝ) (T : ℕ) (S : Fin l → Set (X × ℝ)) (i : Fin l) : ℝ :=
  sInf ((fun y : X × ℝ => j (y.2*T) y.1) '' S i)

omit [MeasurableSpace X] in
theorem orbitOscillation (f : X → X) (J : X → ℝ) (T : ℕ) (x y : X) (η : ℝ)
    (h : ∀ k : ℕ, k < T → |J (f^[k] x) - J (f^[k] y)| ≤ η) :
    orbit f J T x - orbit f J T y ≤ T*η := by
  induction T generalizing x y with
  | zero => simp [orbit]
  | succ t ih =>
    have a : J x - J y ≤ η := (abs_le.mp (h 0 (by omega))).2
    have b := ih (f x) (f y) (fun k hk => by
      simpa only [Function.iterate_succ_apply] using h (k+1) (by omega))
    simp only [orbit, Nat.cast_succ]
    linarith

theorem floorMean (hf : MeasurePreserving f μ μ) (j : ℝ → X → ℝ) (hj : Integrable (j 1) μ)
    (T : ℕ) (η : ℝ) (q : Fin l → X → ℝ) (S : Fin l → Set (X × ℝ))
    (hi : ∀ i, Integrable (q i) μ)
    (cover : ∀ᵐ x ∂μ, (∑ i, q i x) = 1 ∧ ∀ i, 0 ≤ q i x)
    (support : ∀ᵐ x ∂μ, ∀ i, 0 < q i x → (x, (1:ℝ)) ∈ S i)
    (osc : ∀ i x, (x, (1:ℝ)) ∈ S i → ∀ y ∈ S i, ∀ k : ℕ, k < T →
      |j 1 (f^[k] x) - j 1 (f^[k] y.1)| ≤ η)
    (radial : ∀ i, ∀ y ∈ S i, |j (y.2*T) y.1 - orbit f (j 1) T y.1| ≤ T*η) :
    T * (∫ x, j 1 x ∂μ) - 2*T*η ≤ ∑ i, (∫ x, q i x ∂μ) * floorJ j T S i := by
  obtain ⟨ha, eq⟩ := orbitMean hf hj T
  rw [← eq]
  apply letterLower q _ _ _ ha hi
  filter_upwards [cover, support] with x hx hs
  refine ⟨hx.1, fun i => ⟨hx.2 i, fun h => ?_⟩⟩
  apply le_csInf ((Set.nonempty_of_mem (hs i h)).image _)
  rintro _ ⟨y, hy, rfl⟩
  have a := orbitOscillation f (j 1) T x y.1 η (osc i x (hs i h) y hy)
  dsimp only
  linarith [(abs_le.mp (radial i y hy)).1]

end Ruelle
