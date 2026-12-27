module
public import Ruelle.Exterior
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
open Finset Filter Metric
open scoped Topology
namespace Ruelle

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Type} [Fintype ι]

noncomputable def stepMap (U : V ≃ₗᵢ[ℂ] V) : V →L[ℂ] V :=
  U.toLinearIsometry.toContinuousLinearMap

def IsPartition (B : ι → V →L[ℂ] V) (U : V ≃ₗᵢ[ℂ] V) : Prop :=
  (∑ i, B i) = stepMap U ∧
  (∀ v, ∑ i, ‖B i v‖^2 ≤ ‖v‖^2) ∧
  (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → ‖∑ i, z i • B i‖ ≤ 1)

theorem letterBound {B : ι → V →L[ℂ] V} {U : V ≃ₗᵢ[ℂ] V}
    (h : IsPartition B U) (i : ι) : ‖B i‖ ≤ 1 := by
  apply (B i).opNorm_le_bound zero_le_one
  intro v
  rw [one_mul]
  have hsq := (single_le_sum (f := fun j => ‖B j v‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h.2.1 v)
  nlinarith [norm_nonneg v]

noncomputable def matrixWord (B : ι → V →L[ℂ] V) (P : V →L[ℂ] V) (ψ : V)
    (n : ℕ) := amplitude B (P ψ) (innerSL ℂ ψ) n

def Disperses (N : ℕ → ℕ) (B : ℕ → ι → V →L[ℂ] V)
    (P : ℕ → V →L[ℂ] V) (J : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ w, ‖wordOp (B k) (N k) w * P k‖ ≤
    Real.exp ((N k:ℝ)*ε) * ∏ j, Real.exp (-J (w j)/2)

theorem stripEstimate [CompleteSpace V] (B : ι → V →L[ℂ] V) (P : V →L[ℂ] V)
    (U : V ≃ₗᵢ[ℂ] V) (ψ : V) (J c : ι → ℝ) {n : ℕ} (hn : 0 < n)
    (part : IsPartition B U) (unit : ‖ψ‖ = 1) (cut : ‖P‖ ≤ 1)
    (budget : ∑ i, Real.exp (c i) * Real.exp (-J i/2) ≤ 1)
    (ε : ℝ) (word : ∀ w, ‖wordOp B n w * P‖ ≤
      Real.exp ((n:ℝ)*ε) * ∏ j, Real.exp (-J (w j)/2))
    {M s : ℝ} (bound : ∀ i, |c i - ε| ≤ M) (hs : 0 < s) (hs' : s < 1) :
    let F := history (matrixWord B P ψ n) (fun i => c i - ε)
    (F 0).re + s * (deriv F 0).re ≤ 1+s^2 + 4*(Real.exp M * 2)*s^2 := by
  have hl : ‖innerSL ℂ ψ‖ ≤ 1 := by rw [innerSL_apply_norm, unit]
  have hv : ‖P ψ‖ ≤ 1 := (P.le_opNorm _).trans (by rw [unit, mul_one]; exact cut)
  apply polynomialStrip hn _ bound hs hs'
  · intro z hz
    rw [matrixWord, wavePower]
    exact (coefficientBound _ _ _ hv hl).trans ((norm_pow_le' _ hn).trans
      ((pow_le_one₀ (norm_nonneg _) (part.2.2 z hz)).trans (by nlinarith)))
  · apply rightBoundary hn J c ε budget
    intro w
    exact (coefficientBound (wordOp B n w * P) ψ _ unit.le hl).trans (word w)

variable [DecidableEq ι]

/-- A finite-length score for the given state and ordered products. -/
noncomputable def observed (B : ι → V →L[ℂ] V) (P : V →L[ℂ] V) (ψ : V)
    (n : ℕ) (c : ι → ℝ) : ℝ :=
  ∑ i, occupation (matrixWord B P ψ n) i * c i

theorem interpolatedScore [CompleteSpace V] (N : ℕ → ℕ) (B : ℕ → ι → V →L[ℂ] V)
    (P : ℕ → V →L[ℂ] V) (U : ℕ → V ≃ₗᵢ[ℂ] V) (ψ : ℕ → V)
    (α J c : ι → ℝ) (norm : ∑ i, α i = 1)
    (budget : ∑ i, Real.exp (c i) * Real.exp (-J i/2) ≤ 1)
    (lengths : Tendsto N atTop atTop)
    (state : ∀ k, ‖ψ k‖ = 1 ∧ ‖P k‖ ≤ 1)
    (part : ∀ k, IsPartition (B k) (U k))
    (massLimit : Tendsto (fun k => (∑ w, matrixWord (B k) (P k) (ψ k) (N k) w).re)
      atTop (𝓝 1))
    (marginal : ∀ i, Tendsto (fun k => occupation (matrixWord (B k) (P k) (ψ k) (N k)) i)
      atTop (𝓝 (α i)))
    (disp : Disperses N B P J) :
    (∑ i, α i * c i) ≤ 0 ∧
    Tendsto (fun k => observed (B k) (P k) (ψ k) (N k) c) atTop (𝓝 (∑ i, α i * c i)) := by
  let A := fun k => matrixWord (B k) (P k) (ψ k) (N k)
  refine ⟨?_, tendsto_finsetSum _ fun i _ => (marginal i).mul_const _⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let b := fun i => c i - ε
  obtain ⟨M, hb⟩ := Finite.bddAbove_range (fun i => |b i|)
  have hB (i : ι) : |b i| ≤ M := hb (Set.mem_range_self i)
  have ht : Tendsto (fun k => (deriv (history (A k) b) 0).re) atTop
      (𝓝 (∑ i, α i * b i)) := by
    simp_rw [insertionMean]
    exact tendsto_finsetSum _ fun i _ => (marginal i).mul_const _
  have h0 : Tendsto (fun k => (history (A k) b 0).re) atTop (𝓝 1) := by
    simpa [history, wave] using massLimit
  have bound : ∑ i, α i * b i ≤ 0 := by
    have hlim : Tendsto (fun s : ℝ => (1 + 4*(Real.exp M*2))*s) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 1 + 4*(Real.exp M*2))).mul
        (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with s hs hs'
    change 0 < s at hs
    have H : 1 + s * (∑ i, α i * b i) ≤ 1+s^2 + 4*(Real.exp M * 2)*s^2 := by
      apply le_of_tendsto (h0.add (ht.const_mul s))
      filter_upwards [lengths.eventually (eventually_gt_atTop 0), disp ε hε] with k hk hd
      exact stripEstimate (B k) (P k) (U k) (ψ k) J c hk (part k) (state k).1
        (state k).2 budget ε hd hB hs hs'
    exact le_of_mul_le_mul_left (by linarith) hs
  simp only [b, mul_sub, sum_sub_distrib, ← sum_mul, norm, one_mul] at bound
  linarith

theorem operatorScore [CompleteSpace V] (N : ℕ → ℕ) (B : ℕ → ι → V →L[ℂ] V)
    (P : ℕ → V →L[ℂ] V) (U : ℕ → V ≃ₗᵢ[ℂ] V) (ψ : ℕ → V)
    (α J c : ι → ℝ) (norm : ∑ i, α i = 1)
    (budget : ∑ i, Real.exp (c i) * Real.exp (-J i/2) ≤ 1)
    (lengths : Tendsto N atTop atTop)
    (state : ∀ k, ‖ψ k‖ = 1 ∧ ‖P k‖ ≤ 1)
    (part : ∀ k, IsPartition (B k) (U k))
    (limit : ∀ i, Tendsto (fun k => (innerSL ℂ (ψ k) (B k i (ψ k))).re)
      atTop (𝓝 (α i)))
    (exterior : ∀ r : ℝ, 0 < r → ∀ᶠ k in atTop, ∀ a ≤ N k,
      ‖(innerSL ℂ (ψ k)).comp (stepMap (U k)^a) - innerSL ℂ (ψ k)‖ ≤ r ∧
      ‖(stepMap (U k)^a) (P k (ψ k)) - ψ k‖ ≤ r)
    (disp : Disperses N B P J) :
    (∑ i, α i * c i) ≤ 0 ∧
    Tendsto (fun k => observed (B k) (P k) (ψ k) (N k) c) atTop (𝓝 (∑ i, α i * c i)) := by
  let L := fun k => innerSL ℂ (ψ k)
  let v := fun k => P k (ψ k)
  have hl (k : ℕ) : ‖L k‖ ≤ 1 := by unfold L; rw [innerSL_apply_norm, (state k).1]
  have heq (k : ℕ) : L k (ψ k) = 1 := by
    simp [L, innerSL_apply_apply, inner_self_eq_norm_sq_to_K, (state k).1]
  have hn := lengths.eventually (eventually_gt_atTop 0)
  refine interpolatedScore N B P U ψ α J c norm budget lengths state part ?_ ?_ disp
  · apply Metric.tendsto_nhds.mpr
    intro δ hd
    filter_upwards [exterior (δ/2) (by positivity)] with k hk
    rw [matrixWord, totalAmplitude, Real.dist_eq]
    rw [← (part k).1] at hk
    let x := ((∑ i, B k i)^(N k) : V →L[ℂ] V) (v k)
    have h : ‖L k (x - ψ k)‖ ≤ δ/2 := ((L k).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hl k)).trans (hk _ le_rfl).2)
    have he := (Complex.abs_re_le_norm _).trans h
    rw [map_sub, heq k, Complex.sub_re, Complex.one_re] at he
    exact he.trans_lt (by linarith)
  · intro i
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    let r := min (δ/16) 1
    filter_upwards [hn, exterior r (by unfold r; positivity),
      (Metric.tendsto_nhds.mp (limit i)) (δ/2) (by positivity)] with k hN he hi
    simp only [← (part k).1] at he
    have h := occupationError (B k) (ψ k) (v k) (L k) i (N k) hN (min_le_right _ _)
      (state k).1.le (hl k) ((letterBound (part k) i).trans (by norm_num)) (fun a ha => (he a ha).1) (fun a ha => (he a ha).2)
    apply (dist_triangle _ (L k (B k i (ψ k))).re _).trans_lt
    rw [Real.dist_eq]
    have h' : r ≤ δ/16 := min_le_left _ _
    exact (add_lt_add_of_le_of_lt h hi).trans_le (by change 6*r + δ/2 ≤ δ; linarith)

end Ruelle
