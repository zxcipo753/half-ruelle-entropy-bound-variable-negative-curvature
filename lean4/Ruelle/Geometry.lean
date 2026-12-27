module
public import Ruelle.Spectrum
public import Mathlib.Topology.Order.Compact

@[expose] public section
open Finset
namespace Ruelle

theorem rankOne (m r : ℝ) (hm : 0 < m) :
    akn (m+2*r) ((m+r)*2) = r ∧ gain (m+2*r) ((m+r)*2) = m/2 ∧ 0 < m/2 := by
  rw [gainIdentity]
  unfold akn
  exact ⟨by ring, by ring, by linarith⟩

theorem rankTable (l : ℝ) (hl : 2 ≤ l) :
    gain ((2*l-2)+2*1) (((2*l-2)+1)*2) = l-1 ∧
    gain ((4*l-4)+2*3) (((4*l-4)+3)*2) = 2*l-2 ∧
    gain (8+2*7) ((8+7)*2) = 4 ∧ 0 < l-1 ∧ 0 < 2*l-2 := by
  simp only [gainIdentity]
  exact ⟨by ring, by ring, by norm_num, by linarith, by linarith⟩

theorem mixedSpectrum (n b low last t : ℝ) (hn : 1 < n) (hl : low < b)
    (hc : last ≤ b) (ht : t ≤ 1) :
    let D := n*b*t + (1-t)*(last+(n-1)*low)
    gain D (n*b) = (1-t)*(n*b-last-(n-1)*low)/2 ∧
    (0 < gain D (n*b) ↔ t < 1) := by
  dsimp only
  have h : 0 < n*b-last-(n-1)*low := by
    nlinarith [mul_pos (sub_pos.mpr hn) (sub_pos.mpr hl)]
  have he : gain (n*b*t + (1-t)*(last+(n-1)*low)) (n*b) =
      (1-t)*(n*b-last-(n-1)*low)/2 := by rw [gainIdentity]; ring
  rw [he]
  refine ⟨rfl, ?_, fun a => by have := sub_pos.mpr a; positivity⟩
  intro p
  exact ht.lt_of_ne (by intro e; rw [e] at p; norm_num at p)

theorem compactGain {X : Type} [TopologicalSpace X] (S : Set X) (D h : X → ℝ)
    (B : ℝ) (compact : IsCompact S) (cont : ContinuousOn D S)
    (bound : ∀ x ∈ S, D x ≤ B)
    (excl : ∀ x ∈ S, D x = B → h x < B/2)
    (closed : IsClosed {x | D x / 2 ≤ h x}) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, D x / 2 ≤ h x → akn (D x) B + ε ≤ h x := by
  let A := S ∩ {x | D x / 2 ≤ h x}
  by_cases e : A.Nonempty
  · obtain ⟨y, hy, best⟩ := (compact.inter_right closed).exists_isMaxOn e
      (cont.mono Set.inter_subset_left)
    have hh : D y / 2 ≤ h y := hy.2
    have lt : D y < B := (bound y hy.1).lt_of_ne (by
      intro eq
      linarith [excl y hy.1 eq])
    refine ⟨(B-D y)/2, by linarith, ?_⟩
    intro x hx good
    have dx : D x ≤ D y := best (show x ∈ A from ⟨hx,good⟩)
    unfold akn
    linarith
  exact ⟨1, by norm_num, fun x hx good => (e ⟨x,hx,good⟩).elim⟩

theorem continuedOrbit (H D B orbit sup Δ : ℝ) (half : D/2 ≤ H)
    (admissible : D ≤ sup) (sep : Δ/2 < orbit-sup) (cap : orbit ≤ B) :
    akn D B + Δ/4 < H := by unfold akn; linarith

theorem radialBound (u t η v : ℝ) (hu : 0 ≤ u) (ht : t ≤ u)
    (he : 0 ≤ η) (hv : v ≤ 0) :
    (1-2*u*u+2*t*u)*η + u*v ≤ η := by
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hu) he,
    mul_nonpos_of_nonneg_of_nonpos hu hv]

theorem riccati {R : Type} [Ring R] (A B : R) :
    A*A - B*B = A*(A-B) + (A-B)*B := by
  rw [mul_sub, sub_mul, sub_add_sub_cancel]

theorem indexComparison {V : Type} (I J E : V → ℝ) (v w : V)
    (minimum : ∀ z, J w ≤ J z) (excess : ∀ z, J z - I z ≤ E z) :
    J w - I v ≤ E v := by linarith [minimum v, excess v]

theorem traceGain (n τ B old orbit new : ℝ) (hb : 0 < B)
    (near : old - n*τ/(8*B) < orbit)
    (trace : n*τ/2 ≤ 2*B*(new-orbit)) :
    old + n*τ/(8*B) < new := by
  have step : n*τ/(8*B) ≤ (new-orbit)/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 8*B)]
    linarith
  linarith

theorem concentration (old new θ : ℝ) (sep : old < new) (mass : θ ≤ 1)
    (upper : new ≤ (1-θ)*old + θ*new) : θ = 1 := by
  apply mass.eq_of_not_lt
  intro lt
  linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr sep)]

end Ruelle
