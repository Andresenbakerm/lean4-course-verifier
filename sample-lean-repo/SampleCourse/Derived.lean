import SampleCourse.Arithmetic

namespace SampleCourse.Derived

/-- Cross-module regression fixture: references `SampleCourse.Arithmetic.sumFirst`
    so CI and Docker verifier tests always exercise sibling `.olean` resolution. -/
theorem sumFirst_zero_add_one : SampleCourse.Arithmetic.sumFirst 0 + 1 = 1 := by
  sorry

/-- Anonymous `example` regression fixture (common in intro Lean 4 coursework). -/
example (n : Nat) : SampleCourse.Arithmetic.sumFirst 0 + n = n := by
  sorry

end SampleCourse.Derived
