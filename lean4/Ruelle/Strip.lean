module
public import Ruelle.Score
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section
open Finset Metric Filter Complex.HadamardThreeLines
open scoped Topology
namespace Ruelle

/-- Two Schwarz estimates give a uniform first-order error without taking
absolute values of Taylor coefficients of individual histories. -/
theorem slopeControl {F : ℂ → ℂ} {M s : ℝ} (hd : Differentiable ℂ F)
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖F z‖ ≤ M) (hs : 0 < s) (hs' : s < 1) :
    (F 0).re + s * (deriv F 0).re ≤ ‖F s‖ + 4*M*s^2 := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have h1 : (s:ℂ) ∈ ball (0:ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact hs'
  have hmap : Set.MapsTo F (ball (0:ℂ) 1) (closedBall (F 0) (2*M)) := by
    intro z hz
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hb z hz, hb 0 h0])
  have hD (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : ‖dslope F 0 z‖ ≤ 2*M := by
    simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hd.differentiableOn hmap hz
  have hm : Set.MapsTo (dslope F 0) (ball (0:ℂ) 1) (closedBall (dslope F 0 0) (4*M)) := by
    intro z hz
    exact (dist_le_norm_add_norm _ _).trans (by linarith [hD z hz, hD 0 h0])
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr hd.differentiableOn) hm h1
  rw [dslope_same, dist_eq_norm_sub, div_one, dist_zero_right, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs] at ht
  have r := (abs_le.mp ((Complex.abs_re_le_norm _).trans ht)).1
  rw [Complex.sub_re] at r
  have e := congrArg Complex.re (sub_smul_dslope F 0 (s:ℂ))
  simp only [sub_zero, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, Complex.sub_re] at e
  linarith [mul_le_mul_of_nonneg_left r hs.le, Complex.re_le_norm (F s)]

variable {ι : Type} [Fintype ι] {N : ℕ}

noncomputable def wave (A : (Fin N → ι) → ℂ) (u : ι → ℂ) : ℂ :=
  ∑ w, A w * ∏ j, u (w j)

noncomputable def history (A : (Fin N → ι) → ℂ) (c : ι → ℝ) (z : ℂ) : ℂ :=
  wave A (fun i => Complex.exp (z * (↑(c i / N) : ℂ)))

theorem historySum (A : (Fin N → ι) → ℂ) (c : ι → ℝ) (z : ℂ) :
    history A c z = ∑ w, A w * Complex.exp (z * ↑(∑ j, c (w j) / (N:ℝ))) := by
  simp only [history, wave, Complex.ofReal_sum, mul_sum, Complex.exp_sum]

theorem historyDeriv (A : (Fin N → ι) → ℂ) (c : ι → ℝ) (z : ℂ) :
    HasDerivAt (history A c) (∑ w, A w * (Complex.exp (z * ↑(∑ j, c (w j) / (N:ℝ))) *
      ↑(∑ j, c (w j) / (N:ℝ)))) z := by
  rw [show history A c = _ from funext (historySum A c)]
  apply HasDerivAt.fun_sum
  intro w _
  simpa only [one_mul] using
    (((hasDerivAt_id' z).mul_const (↑(∑ j, c (w j) / (N:ℝ)) : ℂ)).cexp).const_mul (A w)

theorem historyBound {A : (Fin N → ι) → ℂ} {D : ℝ}
    (h : ∀ u : ι → ℂ, (∀ i, ‖u i‖ ≤ 1) → ‖wave A u‖ ≤ D)
    (c : ι → ℝ) (z : ℂ) (r : ℝ) (hr : ∀ i, z.re * (c i / N) ≤ r) :
    ‖history A c z‖ ≤ Real.exp (N*r) * D := by
  let u := fun i => Complex.exp (z * (↑(c i / N) : ℂ))
  let a : ℂ := ↑(Real.exp r)
  have ha : ‖a‖ = Real.exp r := by
    simp [a]
  have ne : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ (Real.exp_pos r).ne')
  have hv (i : ι) : ‖u i / a‖ ≤ 1 := by
    rw [norm_div, ha, div_le_one (Real.exp_pos _)]
    simpa [u, Complex.norm_exp, Complex.mul_re] using hr i
  have eq : history A c z = a^N * wave A (fun i => u i / a) := by
    change wave A u = _
    rw [wave, wave, mul_sum]
    apply sum_congr rfl
    intro w _
    rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
    field_simp
  rw [eq, norm_mul, norm_pow, ha, Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (h _ hv) (by positivity)

/-- The right boundary retains one common loss for the entire word. -/
theorem rightBoundary {A : (Fin N → ι) → ℂ} (hN : 0 < N) (J c : ι → ℝ) (ε : ℝ)
    (budget : ∑ i, Real.exp (c i) * Real.exp (-J i/2) ≤ 1)
    (disp : ∀ w, ‖A w‖ ≤ Real.exp (N*ε) * ∏ j, Real.exp (-J (w j)/2))
    (z : ℂ) (hz : z.re = N) : ‖history A (fun i => c i - ε) z‖ ≤ 1 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have eq (i : ι) : ‖Complex.exp (z * (↑((c i - ε) / N) : ℂ))‖ =
      Real.exp (c i - ε) := by
    simp [Complex.norm_exp, Complex.mul_re, hz, mul_div_cancel₀ _ hn]
  unfold history wave
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ w : Fin N → ι, ∏ j, Real.exp (c (w j)) * Real.exp (-J (w j)/2) := by
      apply sum_le_sum
      intro w _
      rw [norm_mul, norm_prod]
      refine (mul_le_mul_of_nonneg_right (disp w) (by positivity)).trans_eq ?_
      simp_rw [eq, Real.exp_sub]
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, Real.exp_nat_mul,
        prod_mul_distrib]
      field_simp
    _ = (∑ i, Real.exp (c i) * Real.exp (-J i/2))^N := by
      simpa using (Fintype.prod_sum (fun (_ : Fin N) (i : ι) =>
        Real.exp (c i) * Real.exp (-J i/2))).symm
    _ ≤ 1 := pow_le_one₀ (by positivity) budget

end Ruelle
