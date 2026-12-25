namespace SampleCourse.Logic

/-- Contrapositive implication for propositions. -/
theorem contrapositive_mp {P Q : Prop} (h : P → Q) : ¬Q → ¬P := by
  sorry

/-- One direction of De Morgan's law for conjunctions. -/
theorem not_or_of_not_and_not {P Q : Prop} (h : ¬P ∧ ¬Q) : ¬(P ∨ Q) := by
  sorry

end SampleCourse.Logic
