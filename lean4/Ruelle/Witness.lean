module
public import Ruelle.Entropy

@[expose] public section
open MeasureTheory Real Filter
namespace Ruelle

theorem oneMass {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X) (P : X → Fin 1) (T : ℕ) (w : Fin T → Fin 1) : mass μ P f T w = 1 := by
  have eq : atom P f T w = Set.univ := Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [mass, eq, probReal_univ]

theorem oneRate {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → X) (P : X → Fin 1) :
    (∀ T, entropy μ P f T = 0) ∧ rate μ f P = 0 := by
  have he (T : ℕ) : entropy μ P f T = 0 := by simp [entropy, oneMass]
  exact ⟨he, by simp [rate, he, liminf_const]⟩

theorem orbitId {X : Type} (J : X → ℝ) (T : ℕ) (x : X) :
    orbit id J T x = T * J x := by
  induction T with
  | zero => simp [orbit]
  | succ t ih =>
    simp only [orbit, id_eq, ih, Nat.cast_succ]
    ring

noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

theorem coinProb : IsProbabilityMeasure coin := by
  constructor
  simp [coin]
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem coinIntegrable (g : Bool → ℝ) : Integrable g coin := by
  have hi (x : Bool) : Integrable g (Measure.dirac x) := integrable_dirac (by finiteness)
  exact ((hi true).add_measure (hi false)).smul_measure (by simp)

theorem coinMean (g : Bool → ℝ) : (∫ x, g x ∂coin) = (g true + g false) / 2 := by
  have hi (x : Bool) : Integrable g (Measure.dirac x) := integrable_dirac (by finiteness)
  rw [coin, integral_smul_measure, integral_add_measure (hi true) (hi false),
    integral_dirac, integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

def binaryJ (x : Bool) : ℝ := if x then 4 else -4
def trivialCode (_ : Bool) : Fin 1 := 0

theorem dynamicalSeparation :
    IsProbabilityMeasure coin ∧ MeasurePreserving id coin coin ∧ Measurable trivialCode ∧
    Integrable binaryJ coin ∧ (∀ T, entropy coin trivialCode id T = 0) ∧
    (∫ x, binaryJ x ∂coin) / 2 = rate coin id trivialCode ∧
    ¬ MomentBounds coin id trivialCode binaryJ ∧ ¬ TubeBounds coin id trivialCode binaryJ := by
  let _ := coinProb
  have hp : Measurable trivialCode := measurable_const
  have hf := MeasurePreserving.id coin
  have hj := coinIntegrable binaryJ
  have neg : ¬ MomentBounds coin id trivialCode binaryJ := by
    intro h
    obtain ⟨t, ht, hb⟩ := ((eventually_gt_atTop (1:ℕ)).and (h 1 one_pos)).exists
    have a := hb.2
    rw [coinMean] at a
    simp only [score, orbitId, oneMass, log_one, add_zero, binaryJ, ite_true,
      Bool.false_eq_true, ite_false, mul_one] at a
    have bt : (1:ℝ) < t := by exact_mod_cast ht
    linarith [add_one_le_exp ((t:ℝ)*4/2-t), exp_pos ((t:ℝ)*(-4)/2-t)]
  obtain ⟨he, hr⟩ := oneRate coin id trivialCode
  refine ⟨coinProb, hf, hp, hj, he, ?_, neg, ?_⟩
  · rw [hr, coinMean]
    norm_num [binaryJ]
  · intro h
    apply neg
    intro ε hε
    filter_upwards [h ε hε] with t ht using tubeMoment hf hp hj ht

end Ruelle
