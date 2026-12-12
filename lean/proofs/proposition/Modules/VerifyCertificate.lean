import CertificateData

open scoped BigOperators

def inCertificate (n : ℕ) : Prop :=
  n ≤ smallLimit ∨ ∃ d : ℕ, 0 < d ∧ n = witness / d

theorem certificate_div (n d : ℕ) (hn : inCertificate n) (hd : 0 < d) :
    inCertificate (n / d) := by
  rcases hn with hs | ⟨k, hk, rfl⟩
  · exact Or.inl ((Nat.div_le_self n d).trans hs)
  · rw [Nat.div_div_eq_div_mul]
    exact Or.inr ⟨k * d, Nat.mul_pos hk hd, rfl⟩

theorem certificate_bound {n : ℕ} (hn : inCertificate n) : n ≤ witness := by
  rcases hn with hs | ⟨d, _, rfl⟩
  · exact hs.trans (by decide +kernel)
  · exact Nat.div_le_self _ _

theorem certificate_large_index {d : ℕ} (hd : 0 < d) (h : smallLimit < witness / d) :
    d ≤ smallLimit := by
  have h' := (Nat.le_div_iff_mul_le hd).mp (Nat.succ_le_of_lt h)
  have hD := (Nat.le_div_iff_mul_le (Nat.succ_pos smallLimit)).mpr
    (show d * (smallLimit + 1) ≤ witness by simpa [Nat.mul_comm] using h')
  exact hD.trans (by decide +kernel)

theorem signedPrefix_recurrence {n : ℕ} (hn : 0 < n) :
    signedPrefix n + (∑ d ∈ Finset.Ioc 1 n, chi28 d * signedPrefix (n / d)) =
      (coprimeFourteenPrefix n.sqrt : ℤ) := by
  have hsum := signedPrefix_convolution n
  rw [twistedSquares_sum] at hsum
  have hd : Disjoint (Finset.Ioc 0 1) (Finset.Ioc 1 n) := by
    rw [Finset.disjoint_left]
    intro d ht hu
    exact (Finset.mem_Ioc.mp hu).1.not_ge (Finset.mem_Ioc.mp ht).2
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (by decide : 0 ≤ 1) hn, Finset.sum_union hd] at hsum
  have hone : Finset.Ioc (0 : ℕ) 1 = {1} := by decide
  rw [hone, Finset.sum_singleton, Nat.div_one] at hsum
  have hchi : chi28 1 = 1 := by decide +kernel
  simpa only [hchi, one_mul] using hsum

theorem table_correct (verified : ∀ n, 0 < n → inCertificate n → verifiedAt n)
    (n : ℕ) (hn : inCertificate n) : tableValue n = signedPrefix n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [table_zero, signedPrefix]
    have hnpos := Nat.pos_of_ne_zero hn0
    have h1 := verified n hnpos hn
    unfold verifiedAt at h1
    rw [hyperbolaSum_correct n hnpos (certificate_bound hn)] at h1
    have him : (∑ d ∈ Finset.Ioc 1 n, chi28 d * tableValue (n / d)) =
        ∑ d ∈ Finset.Ioc 1 n, chi28 d * signedPrefix (n / d) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos := (Finset.mem_Ioc.mp hd).1
      rw [ih (n / d) (Nat.div_lt_self hnpos hdpos) (certificate_div n d hn (by omega))]
    rw [him] at h1
    linarith [signedPrefix_recurrence hnpos]

theorem witness_sum (verified : ∀ n, 0 < n → inCertificate n → verifiedAt n) :
    signedPrefix witness = 0 := by
  have hv : inCertificate witness := Or.inr ⟨1, by decide, (Nat.div_one _).symm⟩
  rw [← table_correct verified witness hv, table_witness]

def checkedBetween (f : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → verifiedAt (f i)

theorem checkedBetween_of_fin (f : ℕ → ℕ) (start count : ℕ)
    (checked : ∀ i : Fin count, verifiedAt (f (start + i.val))) :
    checkedBetween f start (start + count) := by
  intro i hlo hhi
  have hj : i - start < count := by omega
  have h := checked ⟨i - start, hj⟩
  simpa only [Nat.add_sub_of_le hlo] using h

theorem checkedBetween_join {f : ℕ → ℕ} {a b c : ℕ}
    (first : checkedBetween f a b) (last : checkedBetween f b c) :
    checkedBetween f a c := by
  intro i hlo hhi
  by_cases h : i < b
  · exact first i hlo h
  · exact last i (Nat.le_of_not_gt h) hhi

theorem all_verified_of_intervals
    (small : checkedBetween id 1 1767)
    (large : checkedBetween (fun i => witness / i) 1 1767) :
    ∀ n, 0 < n → inCertificate n → verifiedAt n := by
  intro n hn0 hn
  by_cases hs : n ≤ smallLimit
  · exact small n hn0 (by unfold smallLimit at hs; omega)
  · rcases hn with hh | ⟨d, hd, rfl⟩
    · exact False.elim (hs hh)
    · have hb := certificate_large_index hd (Nat.lt_of_not_ge hs)
      exact large d hd (by unfold smallLimit at hb; omega)
