module

public import OAI.NumberTheory.Transcendence.Arith.Scl.Generate
public import OAI.NumberTheory.Transcendence.Arith.Scl.Search
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

public section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
theorem posLt (p : 0 < d) (h : x < y) : a < b := by rw [← e, ← f]; gcongr
theorem negLe (p : d < 0) (h : x ≤ y) : b ≤ a := by
  rw [← e, ← f]; exact mul_le_mul_of_nonpos_left h p.le
theorem negLt (p : d < 0) (h : x < y) : b < a := by
  rw [← e, ← f]; exact mul_lt_mul_of_neg_left h p
end
end OAI.NumberTheory.Transcendence.Arith.Scl.Project
