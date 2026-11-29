import OMAStatements.S_oeis_a083125
import Mathlib

/-!
# Reduction of OEIS A083125 (Zumkeller)

The sequence `a` is the greedy one: `a 0 = 1`, and `a (n+1)` is the least unused
positive integer whose product with `a n` is a base-ten palindrome.

The conjecture is `Set.range a = {k | 0 < k and 10 does not divide k}`.  This
reduction splits it into its two directions.

* `H1` is the direction `range a` is contained in the non-multiples of ten.  It is
  proved completely below (`h1_proof`): no palindrome is a positive multiple of
  ten, because multiplying by ten appends a trailing zero, and `Nat.digits` never
  produces a leading zero, so the reversed digit list starts with a nonzero digit
  exactly when the original ends with one.
* `H2` is the converse direction, that every positive non-multiple of ten occurs.
  This is the actual open content of the conjecture and is left as a hypothesis.

`main` shows the two directions glue to the stated target.
-/

namespace OMA.R_oeis_a083125_R1

open OMA.S_oeis_a083125

/-- The ten-divisibility direction: a term of the sequence is never a positive
multiple of ten. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), IsA083125 a → ∀ k : ℕ, 10 ∣ k → k ∉ Set.range a

/-- The open direction: every positive non-multiple of ten occurs in the
sequence. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), IsA083125 a → ∀ k : ℕ, 0 < k → ¬ 10 ∣ k → k ∈ Set.range a

/-- No positive multiple of ten is a base-ten palindrome: tens append a trailing
zero, which `Nat.digits` records as a leading zero of the reversed list, while the
last digit of a positive number is never zero. -/
lemma pal_not_dvd_ten (m : ℕ) (hm : 0 < m) : ¬ IsPalindrome (10 * m) := by
  intro hp
  unfold IsPalindrome at hp
  have hne : Nat.digits 10 (10 * m) ≠ [] :=
    Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hmul : Nat.digits 10 (10 * m) = 0 :: Nat.digits 10 m :=
    Nat.digits_base_mul (by norm_num) hm
  have hhead : (Nat.digits 10 (10 * m)).head? = some 0 := by
    rw [hmul]; rfl
  have hlast : (Nat.digits 10 (10 * m)).getLast? =
      some ((Nat.digits 10 (10 * m)).getLast hne) :=
    List.getLast?_eq_some_getLast hne
  have hnz : (Nat.digits 10 (10 * m)).getLast hne ≠ 0 :=
    Nat.getLast_digit_ne_zero 10 (by omega)
  have hrev : (Nat.digits 10 (10 * m)).reverse.head? =
      (Nat.digits 10 (10 * m)).getLast? := List.head?_reverse
  rw [hp, hhead, hlast] at hrev
  exact hnz (by injection hrev with h; exact h.symm)

/-- Every term of the sequence is positive. -/
lemma term_pos (a : ℕ → ℕ) (ha : IsA083125 a) : ∀ n : ℕ, 0 < a n := by
  intro n
  cases n with
  | zero => rw [ha.1]; norm_num
  | succ m => exact ((ha.2 m).1).1

/-- `H1` itself, proved: the sequence never takes a positive multiple of ten as a
value, since the product witness would be a palindrome divisible by ten. -/
theorem h1_proof : H1 := by
  intro a ha k hk hmem
  obtain ⟨n, hn⟩ := hmem
  obtain ⟨t, ht⟩ := hk
  subst hn
  cases n with
  | zero =>
    rw [ha.1] at ht
    omega
  | succ m =>
    have hpal : IsPalindrome (a m * a (m + 1)) := ((ha.2 m).1).2.2
    have htpos : 0 < t := by
      have hp := term_pos a ha (m + 1)
      rw [ht] at hp
      omega
    have hprod : 0 < a m * t := Nat.mul_pos (term_pos a ha m) htpos
    have heq : a m * a (m + 1) = 10 * (a m * t) := by rw [ht]; ring
    rw [heq] at hpal
    exact pal_not_dvd_ten (a m * t) hprod hpal

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083125.main := by
  intro h1 h2 a ha
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨term_pos a ha n, fun hd => h1 a ha (a n) hd ⟨n, rfl⟩⟩
  · rintro ⟨hk, hnd⟩
    exact h2 a ha k hk hnd

end OMA.R_oeis_a083125_R1
