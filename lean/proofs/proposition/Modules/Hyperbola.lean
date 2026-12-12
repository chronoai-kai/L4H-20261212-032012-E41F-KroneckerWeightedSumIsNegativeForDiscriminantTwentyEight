import Convolution

open scoped BigOperators

def balancedSum (term : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, start, count => if count = 0 then 0 else term (start + 1)
  | fuel + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then 0 else term (start + 1)
      else
        let half := count / 2
        balancedSum term fuel start half +
          balancedSum term fuel (start + half) (count - half)

theorem balancedSum_correct (term : ℕ → ℤ) (fuel start count : ℕ) (h : count ≤ 2 ^ fuel) :
    balancedSum term fuel start count = ∑ i ∈ Finset.Ioc start (start + count), term i := by
  have short (start count : ℕ) (hc : count ≤ 1) :
      (if count = 0 then 0 else term (start + 1)) =
        ∑ i ∈ Finset.Ioc start (start + count), term i := by
    interval_cases count
    · simp
    · simp
  induction fuel generalizing start count with
  | zero =>
      exact short start count (by simpa using h)
  | succ fuel ih =>
      rw [balancedSum]
      split
      · apply short
        assumption
      · have hpow : count ≤ 2 * 2 ^ fuel := by simpa [pow_succ, Nat.mul_comm] using h
        change balancedSum term fuel start (count / 2) +
          balancedSum term fuel (start + count / 2) (count - count / 2) = _
        have hleft : count / 2 ≤ 2 ^ fuel := by omega
        have hright : count - count / 2 ≤ 2 ^ fuel := by omega
        rw [ih start (count / 2) hleft, ih (start + count / 2) (count - count / 2) hright]
        have heq : start + count / 2 + (count - count / 2) = start + count := by omega
        rw [heq, ← Finset.Ioc_union_Ioc_eq_Ioc (show start ≤ start + count / 2 by omega)
          (show start + count / 2 ≤ start + count by omega)]
        rw [Finset.sum_union]
        rw [Finset.disjoint_left]
        intro d hleft hright
        exact (Finset.mem_Ioc.mp hright).1.not_ge (Finset.mem_Ioc.mp hleft).2

theorem quotient_fiber {n r q : ℕ} (hq : 0 < q) :
    (Finset.Ioc r n).filter (fun d => n / d = q) =
      Finset.Ioc (max r (n / (q + 1))) (n / q) := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc, max_lt_iff]
  constructor
  · rintro ⟨⟨hrd, hdn⟩, heq⟩
    have hd : 0 < d := by omega
    refine ⟨⟨hrd, ?_⟩, ?_⟩
    · apply Nat.lt_of_not_ge
      intro hle
      have := (Nat.le_div_iff_mul_le (by omega : 0 < q + 1)).mp hle
      have := (Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using this)
      omega
    · rw [Nat.le_div_iff_mul_le hq, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp heq.ge
  · rintro ⟨⟨hrd, hql⟩, hqu⟩
    have hd : 0 < d := by omega
    refine ⟨⟨hrd, hqu.trans (Nat.div_le_self _ _)⟩, le_antisymm ?_ ?_⟩
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0 < q + 1)).mp hql
    · rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le hq).mp hqu

theorem largeDivisor_sum (n r : ℕ) (value : ℕ → ℤ) :
    (∑ d ∈ Finset.Ioc r n, chi28 d * value (n / d)) =
      ∑ q ∈ Finset.Ioc 0 (n / (r + 1)),
        (chiPrefix (n / q) - chiPrefix (max r (n / (q + 1)))) * value q := by
  have hmap (d : ℕ) (hd : d ∈ Finset.Ioc r n) : n / d ∈ Finset.Ioc 0 (n / (r + 1)) := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hd
    refine Finset.mem_Ioc.mpr ⟨Nat.div_pos hhi (by omega), ?_⟩
    exact Nat.div_le_div_left (by omega) (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq0 := (Finset.mem_Ioc.mp hq).1
  calc
    _ = ∑ d ∈ (Finset.Ioc r n).filter (fun d => n / d = q), chi28 d * value q :=
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
    _ = _ := by
      rw [quotient_fiber hq0, ← Finset.sum_mul]
      have hr : r ≤ n / q := by
        rw [Nat.le_div_iff_mul_le hq0]
        have h := (Nat.le_div_iff_mul_le (by omega : 0 < r + 1)).mp (Finset.mem_Ioc.mp hq).2
        exact (Nat.mul_le_mul_right q (show r ≤ r + 1 by omega)).trans (by simpa [Nat.mul_comm] using h)
      have hmono : n / (q + 1) ≤ n / q := Nat.div_le_div_left (by omega) hq0
      rw [chiPrefix_interval (max_le hr hmono)]

def hyperbolaSum (n : ℕ) (value : ℕ → ℤ) : ℤ :=
  let pivot := max 1 n.sqrt
  let small (d : ℕ) := chi28 d * value (n / d)
  let large (q : ℕ) :=
    (chiPrefix (n / q) - chiPrefix (max pivot (n / (q + 1)))) * value q
  balancedSum small 13 1 (pivot - 1) + balancedSum large 13 0 (n / (pivot + 1))

theorem hyperbolaSum_correct (n : ℕ) (hpos : 0 < n) (hbound : n ≤ 3120515)
    (value : ℕ → ℤ) :
    hyperbolaSum n value = ∑ d ∈ Finset.Ioc 1 n, chi28 d * value (n / d) := by
  unfold hyperbolaSum
  let pivot := max 1 n.sqrt
  have hp : 1 ≤ pivot := le_max_left _ _
  have hpn : pivot ≤ n := max_le (by omega) (Nat.sqrt_le_self _)
  have hmax : (3120515 : ℕ).sqrt ≤ 1766 :=
    Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num))
  have hpBig : pivot ≤ 1766 := max_le (by decide) ((Nat.sqrt_le_sqrt hbound).trans hmax)
  have hqBig : n / (pivot + 1) ≤ 1766 := by
    have hlt : n < (pivot + 1) * (pivot + 1) :=
      (Nat.sqrt_lt.mp (by have := le_max_right 1 n.sqrt; omega))
    exact (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < pivot + 1)).mpr hlt)).trans hpBig
  change balancedSum (fun d => chi28 d * value (n / d)) 13 1 (pivot - 1) +
    balancedSum (fun q => (chiPrefix (n / q) - chiPrefix (max pivot (n / (q + 1)))) * value q)
      13 0 (n / (pivot + 1)) = _
  have hsmall : pivot - 1 ≤ 2 ^ 13 := by norm_num; omega
  have hlarge : n / (pivot + 1) ≤ 2 ^ 13 := by norm_num; omega
  rw [balancedSum_correct _ _ _ _ hsmall, balancedSum_correct _ _ _ _ hlarge]
  rw [Nat.zero_add]
  rw [show 1 + (pivot - 1) = pivot by omega, ← largeDivisor_sum]
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hp hpn, Finset.sum_union]
  rw [Finset.disjoint_left]
  intro d hleft hright
  exact (Finset.mem_Ioc.mp hright).1.not_ge (Finset.mem_Ioc.mp hleft).2
