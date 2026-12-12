import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators ArithmeticFunction
open ArithmeticFunction

def chi28 (n : ℕ) : ℤ :=
  let r := n % 28
  if r ∈ ({1, 3, 9, 19, 25, 27} : Finset ℕ) then 1
  else if r ∈ ({5, 11, 13, 15, 17, 23} : Finset ℕ) then -1
  else 0

theorem chi28_reduce (n : ℕ) : chi28 (n % 28) = chi28 n := by
  simp [chi28]

theorem chi28_table : ∀ a b : Fin 28,
    chi28 ((a : ℕ) * (b : ℕ)) = chi28 a * chi28 b := by
  decide +kernel

theorem chi28_mul (a b : ℕ) : chi28 (a * b) = chi28 a * chi28 b := by
  calc
    chi28 (a * b) = chi28 ((a % 28) * (b % 28)) := by
      unfold chi28
      rw [Nat.mul_mod]
    _ = chi28 (a % 28) * chi28 (b % 28) :=
      chi28_table ⟨a % 28, Nat.mod_lt _ (by decide)⟩ ⟨b % 28, Nat.mod_lt _ (by decide)⟩
    _ = chi28 a * chi28 b := by rw [chi28_reduce, chi28_reduce]

theorem chi28_even {n : ℕ} (hn : Even n) : chi28 n = 0 := by
  obtain ⟨k, hk⟩ := hn
  have h : n = 2 * k := by omega
  rw [h, chi28_mul]
  change 0 * chi28 k = 0
  simp

private theorem length_le_product (xs : List ℕ) (h : ∀ p ∈ xs, 2 ≤ p) :
    xs.length + 1 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp := h p (by simp)
    have hxs := ih (fun q hq => h q (by simp [hq]))
    simp only [List.length_cons, List.prod_cons]
    have hm := Nat.mul_le_mul hp hxs
    omega

theorem chi28_target_term (n : ℕ) (hn : n ≠ 0) :
    (-1 : ℤ) ^ (n - n.primeFactorsList.length) * chi28 n =
      -(liouville n * chi28 n) := by
  have hlen : n.primeFactorsList.length + 1 ≤ n := by
    calc
      _ ≤ n.primeFactorsList.prod :=
        length_le_product _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
      _ = n := Nat.prod_primeFactorsList hn
  have heq : n + n.primeFactorsList.length =
      (n - n.primeFactorsList.length) + 2 * n.primeFactorsList.length := by omega
  have hpow (k : ℕ) : (-1 : ℤ) ^ (2 * k) = 1 := by
    rw [pow_mul]
    norm_num
  have hsign : (-1 : ℤ) ^ (n + n.primeFactorsList.length) =
      (-1 : ℤ) ^ (n - n.primeFactorsList.length) := by
    rw [heq, pow_add, hpow, mul_one]
  rw [← hsign]
  by_cases he : Even n
  · simp [chi28_even he]
  · have ho := Nat.not_even_iff_odd.mp he
    rw [liouville_apply hn, cardFactors_apply, pow_add, ho.neg_one_pow]
    ring

noncomputable def squareIndicator : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

private theorem factorization_zero_of_missing {n p : ℕ} (h : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  exact Finsupp.notMem_support_iff.mp (show p ∉ n.factorization.support from h)

private theorem square_mul_iff_of_coprime {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  simp only [Nat.isSquare_iff_even_factorization]
  rw [Nat.factorization_mul ha hb]
  constructor
  · intro h
    have hd := hcop.disjoint_primeFactors
    constructor
    · intro p hp
      have h' := h p hp
      by_cases ha' : p ∈ a.primeFactors
      · have hb' : p ∉ b.primeFactors := fun hb' => Finset.disjoint_left.mp hd ha' hb'
        simpa [factorization_zero_of_missing hb'] using h'
      · simp [factorization_zero_of_missing ha']
    · intro p hp
      have h' := h p hp
      by_cases hb' : p ∈ b.primeFactors
      · have ha' : p ∉ a.primeFactors := fun ha' => Finset.disjoint_left.mp hd ha' hb'
        simpa [factorization_zero_of_missing ha'] using h'
      · simp [factorization_zero_of_missing hb']
  · rintro ⟨ha', hb'⟩ p hp
    simpa using (ha' p hp).add (hb' p hp)

theorem squareIndicator_multiplicative : squareIndicator.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [squareIndicator], ?_⟩
  intro a b ha hb hab
  rw [show squareIndicator (a * b) = (if IsSquare (a * b) then 1 else 0) by
    simp [squareIndicator, mul_ne_zero ha hb]]
  by_cases hsa : IsSquare a <;> by_cases hsb : IsSquare b <;>
    simp [squareIndicator, ha, hb, square_mul_iff_of_coprime ha hb hab, hsa, hsb]

theorem liouville_zeta_eq_squareIndicator :
    (liouville * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = squareIndicator := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast)
    _ squareIndicator_multiplicative).2
  intro p k hp
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  rw [neg_one_geom_sum]
  have hk : IsSquare (p ^ k) ↔ Even k := by
    rw [Nat.isSquare_iff_even_factorization]
    constructor
    · intro h
      simpa [Nat.Prime.factorization_pow hp] using h p hp
    · intro he q hq
      by_cases h : q = p
      · subst q
        simpa [Nat.Prime.factorization_pow hp] using he
      · simp [Nat.Prime.factorization_pow hp, h]
  simp only [squareIndicator, coe_mk, hk]
  by_cases e : Even k
  · simp [e, Nat.even_add_one, hp.ne_zero]
  · simp [e, Nat.even_add_one, hp.ne_zero]

def signedCharacter (n : ℕ) : ℤ := liouville n * chi28 n

theorem signedCharacter_convolution (n : ℕ) :
    (∑ x ∈ n.divisorsAntidiagonal, signedCharacter x.1 * chi28 x.2) =
      squareIndicator n * chi28 n := by
  rw [← liouville_zeta_eq_squareIndicator, ArithmeticFunction.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
  have hx2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
  calc
    signedCharacter x.1 * chi28 x.2 = liouville x.1 * chi28 (x.1 * x.2) := by
      rw [signedCharacter, chi28_mul, mul_assoc]
    _ = _ := by simp [hprod, ArithmeticFunction.zeta_apply_ne hx2]

def signedPrefix (n : ℕ) : ℤ := ∑ k ∈ Finset.Ioc 0 n, signedCharacter k

theorem signedPrefix_convolution (n : ℕ) :
    (∑ d ∈ Finset.Ioc 0 n, chi28 d * signedPrefix (n / d)) =
      ∑ k ∈ Finset.Ioc 0 n, squareIndicator k * chi28 k := by
  let interval := Finset.Ioc 0 n
  let rectangle := interval ×ˢ interval
  let prodOf := fun p : ℕ × ℕ => p.1 * p.2
  let term := fun p : ℕ × ℕ => signedCharacter p.1 * chi28 p.2
  symm
  simp_rw [← signedCharacter_convolution]
  have hf (k : ℕ) (hk : k ∈ interval) :
      k.divisorsAntidiagonal = rectangle.filter (fun p => prodOf p = k) := by
    exact Nat.divisorsAntidiagonal_eq_prod_filter_of_le
      (Finset.mem_Ioc.mp hk).1.ne' (Finset.mem_Ioc.mp hk).2
  change (∑ k ∈ interval, ∑ p ∈ k.divisorsAntidiagonal, term p) = _
  calc
    _ = ∑ k ∈ interval, ∑ p ∈ rectangle with prodOf p = k, term p :=
      Finset.sum_congr rfl (fun k hk => by rw [hf k hk])
    _ = ∑ p ∈ rectangle with prodOf p ∈ interval, term p :=
      Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [Finset.sum_filter]
      change (∑ p ∈ interval ×ˢ interval, if prodOf p ∈ interval then term p else 0) = _
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 := (Finset.mem_Ioc.mp hd).1
      unfold signedPrefix
      rw [Finset.mul_sum]
      have hD : interval.filter (fun k => prodOf (k, d) ∈ interval) = Finset.Ioc 0 (n / d) := by
        ext k
        simp only [interval, Finset.mem_filter, Finset.mem_Ioc, prodOf]
        rw [Nat.le_div_iff_mul_le hd0]
        constructor
        · intro h
          exact ⟨h.1.1, h.2.2⟩
        · intro h
          exact ⟨⟨h.1, (Nat.le_mul_of_pos_right k hd0).trans h.2⟩, Nat.mul_pos h.1 hd0, h.2⟩
      rw [← Finset.sum_filter, hD]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _

def chiPrefix (n : ℕ) : ℤ :=
  let r := n % 28
  if r = 1 ∨ r = 2 ∨ (5 ≤ r ∧ r ≤ 8) ∨ r = 11 ∨ r = 12 then 1
  else if r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 then 2
  else if r = 15 ∨ r = 16 ∨ (19 ≤ r ∧ r ≤ 22) ∨ r = 25 ∨ r = 26 then -1
  else if r = 17 ∨ r = 18 ∨ r = 23 ∨ r = 24 then -2
  else 0

theorem chiPrefix_succ (n : ℕ) : chiPrefix (n + 1) = chiPrefix n + chi28 (n + 1) := by
  have table : ∀ r : Fin 28, chiPrefix (r.val + 1) = chiPrefix r.val + chi28 (r.val + 1) := by
    decide +kernel
  have h := table ⟨n % 28, Nat.mod_lt _ (by decide)⟩
  change chiPrefix (n % 28 + 1) = chiPrefix (n % 28) + chi28 (n % 28 + 1) at h
  have hmod : (n % 28 + 1) % 28 = (n + 1) % 28 := by
    conv_rhs => rw [Nat.add_mod]
  simpa only [chiPrefix, chi28, hmod, Nat.mod_mod] using h

theorem chiPrefix_eq_sum (n : ℕ) : chiPrefix n = ∑ d ∈ Finset.Ioc 0 n, chi28 d := by
  induction n with
  | zero => simp [chiPrefix]
  | succ n ih =>
    rw [chiPrefix_succ, ih, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem chiPrefix_interval {a b : ℕ} (h : a ≤ b) :
    (∑ d ∈ Finset.Ioc a b, chi28 d) = chiPrefix b - chiPrefix a := by
  rw [chiPrefix_eq_sum, chiPrefix_eq_sum]
  have hd : Disjoint (Finset.Ioc 0 a) (Finset.Ioc a b) := by
    rw [Finset.disjoint_left]
    intro d ha hb
    exact ((Finset.mem_Ioc.mp hb).1.not_ge) (Finset.mem_Ioc.mp ha).2
  have hsum := Finset.sum_union (f := chi28) hd
  rw [Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) h] at hsum
  linarith
