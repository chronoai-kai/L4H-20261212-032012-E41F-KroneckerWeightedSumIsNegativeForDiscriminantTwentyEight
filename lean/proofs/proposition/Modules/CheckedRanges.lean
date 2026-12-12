import CertificateData

def checkedBetween (f : Nat → Nat) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → verifiedAt (f i)

theorem checkedBetween_of_fin (f : Nat → Nat) (start count : Nat)
    (checked : ∀ i : Fin count, verifiedAt (f (start + i.val))) :
    checkedBetween f start (start + count) := by
  intro i hlo hhi
  have hj : i - start < count := by omega
  have h := checked ⟨i - start, hj⟩
  simpa only [Nat.add_sub_of_le hlo] using h

theorem checkedBetween_join {f : Nat → Nat} {a b c : Nat}
    (first : checkedBetween f a b) (last : checkedBetween f b c) :
    checkedBetween f a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact first i hlo h
  · exact last i (Nat.le_of_not_gt h) hhi
