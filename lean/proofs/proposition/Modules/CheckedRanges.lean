import CertificateData

def verifiedQuotient (i : Nat) : Prop := chi28 i = 0 ∨ verifiedAt (witness / i)

instance (i : Nat) : Decidable (verifiedQuotient i) :=
  inferInstanceAs (Decidable (_ = _ ∨ verifiedAt _))

def checkedBetween (p : Nat → Prop) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → p i

theorem checkedBetween_of_fin (p : Nat → Prop) (start count : Nat)
    (checked : ∀ i : Fin count, p (start + i.val)) :
    checkedBetween p start (start + count) := by
  intro i hlo hhi
  have hj : i - start < count := by omega
  have h := checked ⟨i - start, hj⟩
  simpa only [Nat.add_sub_of_le hlo] using h

theorem checkedBetween_join {p : Nat → Prop} {a b c : Nat}
    (first : checkedBetween p a b) (last : checkedBetween p b c) :
    checkedBetween p a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact first i hlo h
  · exact last i (Nat.le_of_not_gt h) hhi
