import Convolution

open scoped BigOperators

def coprimeFourteenPrefix (n : ℕ) : ℕ :=
  (n + 1) / 2 - (n + 7) / 14

theorem chi28_sq (k : ℕ) : chi28 (k ^ 2) = if k % 2 = 1 ∧ k % 7 ≠ 0 then 1 else 0 := by
  have table : ∀ r : Fin 28, chi28 (r.val ^ 2) =
      if r.val % 2 = 1 ∧ r.val % 7 ≠ 0 then 1 else 0 := by decide +kernel
  have h := table ⟨k % 28, Nat.mod_lt _ (by decide)⟩
  change chi28 ((k % 28) ^ 2) =
    (if (k % 28) % 2 = 1 ∧ (k % 28) % 7 ≠ 0 then 1 else 0) at h
  rw [pow_two, chi28_mul, chi28_reduce, ← chi28_mul, ← pow_two,
    Nat.mod_mod_of_dvd k (show 2 ∣ 28 by decide),
    Nat.mod_mod_of_dvd k (show 7 ∣ 28 by decide)] at h
  exact h

theorem coprimeFourteenPrefix_succ (n : ℕ) :
    (coprimeFourteenPrefix (n + 1) : ℤ) = (coprimeFourteenPrefix n : ℤ) + chi28 ((n + 1) ^ 2) := by
  rw [chi28_sq]
  unfold coprimeFourteenPrefix
  have h2 : (n + 1) % 14 % 2 = (n + 1) % 2 :=
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 14)
  have h7 : (n + 1) % 14 % 7 = (n + 1) % 7 :=
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 14)
  rw [← h2, ← h7]
  have hlt : (n + 1) % 14 < 14 := Nat.mod_lt _ (by decide)
  have hdecomp := Nat.mod_add_div (n + 1) 14
  interval_cases (n + 1) % 14 <;> norm_num at * <;> omega

theorem coprimeFourteenPrefix_sum (n : ℕ) : (coprimeFourteenPrefix n : ℤ) =
    ∑ k ∈ Finset.Ioc 0 n, chi28 (k ^ 2) := by
  induction n with
  | zero => simp [coprimeFourteenPrefix]
  | succ n ih =>
    rw [coprimeFourteenPrefix_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem twistedSquares_sum (n : ℕ) :
    (∑ k ∈ Finset.Ioc 0 n, squareIndicator k * chi28 k) = (coprimeFourteenPrefix n.sqrt : ℤ) := by
  classical
  rw [coprimeFourteenPrefix_sum]
  have hset : (Finset.Ioc 0 n).filter IsSquare =
      (Finset.Ioc 0 n.sqrt).image (fun k => k ^ 2) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm0, hmn⟩, k, rfl⟩
      refine ⟨k, ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hm0), ?_⟩, by ring⟩
      exact Nat.le_sqrt.mpr hmn
    · rintro ⟨k, ⟨hk0, hkn⟩, rfl⟩
      exact ⟨⟨pow_pos hk0 _, Nat.le_sqrt'.mp hkn⟩, k, pow_two k⟩
  calc
    _ = ∑ k ∈ Finset.Ioc 0 n with IsSquare k, chi28 k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 := (Finset.mem_Ioc.mp hk).1.ne'
      by_cases hs : IsSquare k <;> simp [squareIndicator, hk0, hs]
    _ = _ := by
      rw [hset, Finset.sum_image (Nat.pow_left_injective (by decide : 2 ≠ 0)).injOn]
