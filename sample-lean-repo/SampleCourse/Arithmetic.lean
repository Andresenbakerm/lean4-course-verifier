namespace SampleCourse.Arithmetic

/-- Adding zero on the left and right preserves commutativity for three naturals. -/
theorem add_comm_three (a b c : Nat) : a + b + c = c + b + a := by
  sorry

/-- Multiplying a natural number by two equals adding it to itself. -/
theorem mul_two_eq_add_self (n : Nat) : n * 2 = n + n := by
  sorry

/-- Sum of the first `n` natural numbers: `2 * sumFirst n = n * (n + 1)`. -/
def sumFirst : Nat → Nat
  | 0 => 0
  | n + 1 => sumFirst n + (n + 1)

theorem two_mul_sumFirst (n : Nat) : 2 * sumFirst n = n * (n + 1) := by
  sorry

end SampleCourse.Arithmetic
