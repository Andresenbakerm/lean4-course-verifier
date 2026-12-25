namespace SampleCourse.Lists

/-- Reversing a list preserves its length. -/
theorem reverse_length_eq {α : Type} (xs : List α) : xs.reverse.length = xs.length := by
  sorry

/-- Appending the empty list on the right returns the original list. -/
theorem append_nil_right {α : Type} (xs : List α) : xs ++ [] = xs := by
  sorry

end SampleCourse.Lists
