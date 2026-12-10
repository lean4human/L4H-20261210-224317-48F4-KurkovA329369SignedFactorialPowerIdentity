import Mathlib

open scoped BigOperators

def kurkovA329369Weight (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- The scalar rational A358612 array, with an extra zero column. -/
def kurkovA329369Array (n i : ℕ) : ℚ :=
  if i = 0 then 0 else
  if i = 1 then 1 else
  if n = 0 then (if i = 2 then 1 else 0) else
  (i : ℚ) * kurkovA329369Array (n / 2) i + kurkovA329369Array (n / 2) (i - 1) -
    if n % 2 = 0 then
      (kurkovA329369Array n (i - 1) + kurkovA329369Array (n / 2) (i - 1)) / ((i : ℚ) - 1)
    else 0
termination_by (n, i)
decreasing_by
  all_goals omega

/-- Count permutations on zero-based positions with all strict excedances prescribed. -/
noncomputable def kurkovA329369Count (w n : ℕ) : ℕ :=
  Nat.card {p : Equiv.Perm (Fin (w + 1)) //
    ∀ j : Fin (w + 1), j < p j ↔ j.val < w ∧ n.testBit (w - 1 - j.val) = true}

def wishpool_target_prop : Prop :=
  ∀ m k w : ℕ, 2 ^ m * (2 * k + 1) < 2 ^ w →
    (kurkovA329369Count w (2 ^ m * (2 * k + 1)) : ℚ) =
      ∑ i ∈ Finset.Icc 1 (kurkovA329369Weight k + 2),
        (i.factorial : ℚ) * (i : ℚ) ^ m * kurkovA329369Array k i *
          (-1 : ℚ) ^ ((kurkovA329369Weight k : ℤ) - (i : ℤ))
