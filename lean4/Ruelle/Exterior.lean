module
public import Ruelle.Operators

@[expose] public section
open Filter Finset Metric
open scoped Topology
namespace Ruelle

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem exteriorError (B S : V →L[ℂ] V) (u v : V) (L : V →L[ℂ] ℂ)
    (a b : ℕ) {r : ℝ} (hr : r ≤ 1) (hu : ‖u‖ ≤ 1) (hl : ‖L‖ ≤ 1) (hb : ‖B‖ ≤ 2)
    (left : ‖L.comp (S^a) - L‖ ≤ r) (right : ‖(S^b) v - u‖ ≤ r) :
    |(L ((S^a) (B ((S^b) v)))).re - (L (B u)).re| ≤ 6*r := by
  let x := (S^b) v
  have hx : ‖x‖ ≤ 2 := by
    have h : ‖x - u‖ ≤ r := right
    linarith [norm_sub_norm_le x u]
  have h1 : ‖(L.comp (S^a) - L) (B x)‖ ≤ r * 4 := by
    refine ((L.comp (S^a) - L).le_opNorm _).trans ?_
    have hbx := (B.le_opNorm x).trans (mul_le_mul hb hx (norm_nonneg _) (by norm_num))
    exact mul_le_mul left (by linarith) (norm_nonneg _) ((norm_nonneg _).trans left)
  have h2 : ‖L (B (x-u))‖ ≤ 2*r := by
    exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hl).trans
      ((B.le_opNorm _).trans (mul_le_mul hb right (norm_nonneg _) (by norm_num))))
  rw [← Complex.sub_re]
  apply (Complex.abs_re_le_norm _).trans
  change ‖L ((S^a) (B x)) - L (B u)‖ ≤ _
  have he : L ((S^a) (B x)) - L (B u) = (L.comp (S^a) - L) (B x) + L (B (x-u)) := by
    simp [map_sub]
  rw [he]
  exact (norm_add_le _ _).trans (by linarith)

theorem occupationError (B : ι → V →L[ℂ] V) (u v : V) (L : V →L[ℂ] ℂ)
    (i : ι) (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : r ≤ 1) (hu : ‖u‖ ≤ 1) (hl : ‖L‖ ≤ 1)
    (hb : ‖B i‖ ≤ 2)
    (left : ∀ a ≤ n, ‖L.comp ((∑ j, B j)^a) - L‖ ≤ r)
    (right : ∀ b ≤ n, ‖((∑ j, B j)^b : V →L[ℂ] V) v - u‖ ≤ r) :
    |occupation (amplitude B v L n) i - (L (B i u)).re| ≤ 6*r := by
  rw [occupationInsertions, div_sub' (by positivity : (n:ℝ) ≠ 0), abs_div, Nat.abs_cast,
    div_le_iff₀ (by positivity : (0:ℝ) < n)]
  rw [show (n:ℝ)*(L (B i u)).re = ∑ _j : Fin n, (L (B i u)).re by simp, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun j _ =>
    exteriorError (B i) (∑ j, B j) u v L (n-1-j.val) j.val hr hu hl hb
      (left _ (by omega)) (right _ j.isLt.le)
  simpa [mul_comm] using h

end Ruelle
