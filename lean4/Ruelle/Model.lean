module
public import Ruelle.Entropy

@[expose] public section
open MeasureTheory Finset Real
namespace Ruelle

theorem equalRate (m r : ℝ) : (m+2*r)*log 2 = (m+2*r)*log 4/2 := by
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  ring

theorem walshLoss (m r N T k : ℝ) (hm : 0 ≤ m) (hr : 0 ≤ r) :
    (m+2*r)*N*T - (m+r)*k ≤ m*max 0 (N*T-k) + r*max 0 (2*N*T-k) := by
  linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (N*T-k)) hm,
    mul_le_mul_of_nonneg_left (le_max_right 0 (2*N*T-k)) hr]

theorem walshCount (a b : ℕ) :
    ((2:ℕ)^a * 2^b)^2 = 4^a * 4^b := by
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul]
  rfl

end Ruelle
