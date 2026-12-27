module
public import Ruelle.Entropy

@[expose] public section
open MeasureTheory Finset
namespace Ruelle

noncomputable def akn (D B : ℝ) := D - B/2
noncomputable def gain (D B : ℝ) := D/2 - akn D B

theorem gainIdentity (D B : ℝ) : gain D B = (B-D)/2 := by
  unfold gain akn
  ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem deficits {n : ℕ} (χ : Fin n → X → ℝ) (b : ℝ)
    (hi : ∀ i, Integrable (χ i) μ)
    (cap : ∀ᵐ x ∂μ, ∀ i, χ i x ≤ b) :
    let D := ∫ x, ∑ i, χ i x ∂μ
    gain D (n*b) = (∫ x, ∑ i, (b - χ i x) ∂μ)/2 ∧
    D ≤ n*b ∧ (gain D (n*b) = 0 ↔ ∀ᵐ x ∂μ, ∀ i, χ i x = b) := by
  let F := fun x => ∑ i, (b - χ i x)
  have it : Integrable F μ := integrable_finsetSum univ
    (fun i _ => (integrable_const b).sub (hi i))
  have pos : 0 ≤ᵐ[μ] F := by
    filter_upwards [cap] with x hx
    exact sum_nonneg fun i _ => sub_nonneg.mpr (hx i)
  have he : (∫ x, F x ∂μ) = n*b - ∫ x, ∑ i, χ i x ∂μ := by
    simp only [F, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [integral_sub (integrable_const _) (integrable_finsetSum univ (fun i _ => hi i))]
    simp
  have h0 := integral_nonneg_of_ae pos
  rw [he] at h0
  dsimp only
  rw [gainIdentity, ← he]
  refine ⟨rfl, by linarith, ?_⟩
  rw [div_eq_zero_iff, or_iff_left (by norm_num : (2:ℝ) ≠ 0),
    integral_eq_zero_iff_of_nonneg_ae pos it]
  constructor
  · intro z
    filter_upwards [cap, z] with x hx hz
    have eq := (sum_eq_zero_iff_of_nonneg (s := univ)
      (fun i _ => sub_nonneg.mpr (hx i))).mp hz
    exact fun i => (sub_eq_zero.mp (eq i (mem_univ i))).symm
  · intro z
    filter_upwards [z] with x hx
    simp [F, hx]

theorem spectralGain {f : X → X} (hf : MeasurePreserving f μ μ)
    {m : ℕ} [NeZero m] {P : X → Fin m} (hp : Measurable P)
    {J : X → ℝ} (hj : Integrable J μ) (tubes : TubeBounds μ f P J)
    {n : ℕ} (χ : Fin n → X → ℝ) (b : ℝ)
    (hi : ∀ i, Integrable (χ i) μ)
    (cap : ∀ᵐ x ∂μ, ∀ i, χ i x ≤ b)
    (oseledets : (∫ x, J x ∂μ) = ∫ x, ∑ i, χ i x ∂μ)
    (anis : ¬ (∀ᵐ x ∂μ, ∀ i, χ i x = b)) :
    let D := ∫ x, J x ∂μ
    (∫ x, ∑ i, (b - χ i x) ∂μ)/2 ≤ rate μ f P - akn D (n*b) ∧ akn D (n*b) < rate μ f P := by
  have half := halfRuelle hf hp hj tubes
  obtain ⟨he, hu, hz⟩ := deficits χ b hi cap
  have ne := mt hz.mp anis
  rw [gainIdentity] at ne
  unfold gain at he
  dsimp only
  rw [oseledets] at half ⊢
  constructor
  · linarith
  unfold akn
  rcases hu.eq_or_lt with e | e
  · exact (ne (by linarith)).elim
  linarith

/- Apply this with the component sum of exponents, or with a log
Jacobian only when it has its own pointwise upper bound B. -/
theorem varianceGain {Y : X → ℝ} {B : ℝ} (hy : Integrable Y μ)
    (bounds : ∀ᵐ x ∂μ, 0 ≤ Y x ∧ Y x ≤ B)
    (hv : Integrable (fun x => (Y x - ∫ y, Y y ∂μ)^2) μ) :
    let D := ∫ x, Y x ∂μ
    (∫ x, (Y x - D)^2 ∂μ) ≤ 2*D*gain D B := by
  let D := ∫ x, Y x ∂μ
  have hm := integral_mono_ae hv (((hy.const_mul (B-2*D)).add (integrable_const (D^2))))
    (by
      filter_upwards [bounds] with x hx
      change (Y x - D)^2 ≤ (B-2*D)*Y x + D^2
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
  simp only [Pi.add_apply] at hm
  rw [integral_add (hy.const_mul _) (integrable_const _), integral_const_mul] at hm
  simp only [integral_const, probReal_univ, one_smul] at hm
  dsimp only [D] at hm ⊢
  rw [gainIdentity]
  linarith

omit [IsProbabilityMeasure μ] in
theorem decomposition {h D : X → ℝ} (hh : Integrable h μ) (hd : Integrable D μ)
    (H A : ℝ) (aff : H = ∫ x, h x ∂μ) (dis : A = ∫ x, D x ∂μ) :
    (∫ x, D x - 2*h x ∂μ) = A - 2*H := by
  rw [integral_sub hd (hh.const_mul 2), integral_const_mul, aff, dis]

theorem totalDeficit {f : X → X} (hf : MeasurePreserving f μ μ)
    {m : ℕ} [NeZero m] {P : X → Fin m} (hp : Measurable P)
    {J : X → ℝ} (hj : Integrable J μ) (tubes : TubeBounds μ f P J)
    {E : Type} [MeasurableSpace E] {ν : Measure E}
    {h D : E → ℝ} (hh : Integrable h ν) (hd : Integrable D ν)
    (aff : rate μ f P = ∫ x, h x ∂ν) (dis : (∫ x, J x ∂μ) = ∫ x, D x ∂ν) :
    (∫ x, D x - 2*h x ∂ν) ≤ 0 := by
  rw [decomposition hh hd (rate μ f P) _ aff dis]
  linarith [halfRuelle hf hp hj tubes]

theorem pesinMixture {w d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (w*d + (1-w)*e)/2 ≤ w*d + (1-w)*0 ↔ e/(d+e) ≤ w := by
  rw [div_le_iff₀ (by positivity : 0 < d+e)]
  constructor <;> intro a <;> linarith

theorem quarterExample (D : ℝ) (hd : 0 < D) :
    D - 2*D < 0 ∧ (1/4)*(D-2*D) + (3/4)*(D-2*0) = D/2 ∧
    D/2 > 0 ∧ (1/2)*(D-2*D) + (1/2)*(D-2*0) = 0 ∧ 0 < D-2*0 := by
  constructor
  · linarith
  exact ⟨by ring, by linarith, by ring, by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem pesinSaturation {h D : X → ℝ} (hh : Integrable h μ) (hd : Integrable D μ)
    (ruelle : ∀ᵐ x ∂μ, h x ≤ D x) :
    (∫ x, h x ∂μ) = (∫ x, D x ∂μ) ↔ ∀ᵐ x ∂μ, h x = D x := by
  have pos : 0 ≤ᵐ[μ] (fun x => D x - h x) := by
    filter_upwards [ruelle] with x hx
    exact sub_nonneg.mpr hx
  have he := integral_eq_zero_iff_of_nonneg_ae pos (hd.sub hh)
  rw [integral_sub hd hh, sub_eq_zero] at he
  rw [eq_comm, he]
  constructor
  · intro a
    filter_upwards [a] with x hx
    exact (sub_eq_zero.mp hx).symm
  · intro a
    filter_upwards [a] with x hx
    exact sub_eq_zero.mpr hx.symm

omit [IsProbabilityMeasure μ] in
theorem jacobianVariance (J Y : X → ℝ) (D : ℝ)
    (within : Integrable (fun x => (J x-Y x)^2) μ)
    (between : Integrable (fun x => (Y x-D)^2) μ)
    (cross : Integrable (fun x => (J x-Y x)*(Y x-D)) μ)
    (orthogonal : (∫ x, (J x-Y x)*(Y x-D) ∂μ) = 0) :
    (∫ x, (J x-D)^2 ∂μ) =
      (∫ x, (J x-Y x)^2 ∂μ) + ∫ x, (Y x-D)^2 ∂μ := by
  have eq (x : X) : (J x-D)^2 =
      (J x-Y x)^2 + (Y x-D)^2 + 2*((J x-Y x)*(Y x-D)) := by ring
  simp only [eq]
  erw [integral_add (within.add between) (cross.const_mul 2), integral_add within between,
    integral_const_mul, orthogonal, mul_zero, add_zero]

theorem spectralSpread {n : ℕ} (χ : Fin n → ℝ) (b a : ℝ)
    (bounds : ∀ i, 0 ≤ χ i ∧ χ i ≤ b) (mean : ∑ i, χ i = n*a) :
    (∑ i, (χ i-a)^2) ≤ 2*a*gain (∑ i, χ i) (n*b) := by
  have ub : ∑ i, (χ i-a)^2 ≤ ∑ i, ((b-2*a)*χ i + a^2) := by
    apply sum_le_sum
    intro i _
    nlinarith [mul_nonneg (bounds i).1 (sub_nonneg.mpr (bounds i).2)]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mean] at ub
  rw [gainIdentity, mean]
  linarith

end Ruelle
