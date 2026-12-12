import Mathlib.Init

def chi28 (n : Nat) : Int :=
  let r := n % 28
  if r = 1 ∨ r = 3 ∨ r = 9 ∨ r = 19 ∨ r = 25 ∨ r = 27 then 1
  else if r = 5 ∨ r = 11 ∨ r = 13 ∨ r = 15 ∨ r = 17 ∨ r = 23 then -1
  else 0

def chiPrefix (n : Nat) : Int :=
  let r := n % 28
  if r = 1 ∨ r = 2 ∨ (5 ≤ r ∧ r ≤ 8) ∨ r = 11 ∨ r = 12 then 1
  else if r = 3 ∨ r = 4 ∨ r = 9 ∨ r = 10 then 2
  else if r = 15 ∨ r = 16 ∨ (19 ≤ r ∧ r ≤ 22) ∨ r = 25 ∨ r = 26 then -1
  else if r = 17 ∨ r = 18 ∨ r = 23 ∨ r = 24 then -2
  else 0

def coprimeFourteenPrefix (n : Nat) : Nat :=
  (n + 1) / 2 - (n + 7) / 14

def balancedSum (term : Nat → Int) : Nat → Nat → Nat → Int
  | 0, start, count => if count = 0 then 0 else term (start + 1)
  | fuel + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then 0 else term (start + 1)
      else
        let half := count / 2
        balancedSum term fuel start half +
          balancedSum term fuel (start + half) (count - half)

def hyperbolaSum (n : Nat) (value : Nat → Int) : Int :=
  let pivot := max 1 n.sqrt
  let small (d : Nat) := chi28 d * value (n / d)
  let large (q : Nat) :=
    (chiPrefix (n / q) - chiPrefix (max pivot (n / (q + 1)))) * value q
  balancedSum small 13 1 (pivot - 1) + balancedSum large 13 0 (n / (pivot + 1))
