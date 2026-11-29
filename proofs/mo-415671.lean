import OMAStatements.S_mo_415671
import Mathlib

/-!
# Coprime matchability of the divisors of 36 and 54

`OMA.S_mo_415671.Matchable n` says the divisors of `n` can be matched bijectively
with `1, ..., d(n)` so that matched pairs are coprime.  The statement claims

  `¬ Matchable 36` and `Matchable 54`.

## 36 is not matchable

`36` has the nine divisors `1, 2, 3, 4, 6, 9, 12, 18, 36`, so a matching would
be a bijection onto `1, ..., 9`.  The four divisors `6, 12, 18, 36` are all
divisible by `6`, so each of them must be matched with a number coprime to `6`,
and among `1, ..., 9` the numbers coprime to `6` are exactly `1, 5, 7`.  That
leaves only three possible images for four distinct divisors, which contradicts
injectivity.  This is a pigeonhole argument, not a computation.

## 54 is matchable

`54` has the eight divisors `1, 2, 3, 6, 9, 18, 27, 54`.  The explicit
assignment

  `54 -> 1`, `27 -> 2`, `18 -> 5`, `9 -> 4`, `6 -> 7`, `3 -> 8`, `2 -> 3`, `1 -> 6`

is a bijection onto `1, ..., 8`, and every matched pair is coprime; both facts
are checked by the kernel.

The density question of the source - whether matchable integers are more
numerous than non-matchable ones - is not addressed here.
-/

namespace OMA.P415671

/-- The four divisors of `36` that are divisible by `6`. -/
def hardFour : Finset ℕ := {6, 12, 18, 36}

/-- The numbers in `1, ..., 9` coprime to `6`. -/
def coprimeToSix : Finset ℕ := {1, 5, 7}

theorem hardFour_card : hardFour.card = 4 := by decide

theorem coprimeToSix_card : coprimeToSix.card = 3 := by decide

theorem hardFour_subset : hardFour ⊆ (36 : ℕ).divisors := by decide

/-- Among `1, ..., 9` only `1`, `5` and `7` are coprime to `6`. -/
theorem coprime_six_classification :
    ∀ k ∈ Finset.Icc 1 9, Nat.Coprime 6 k → k ∈ coprimeToSix := by decide

/-- `6` divides every element of `hardFour`. -/
theorem six_dvd_hardFour : ∀ d ∈ hardFour, 6 ∣ d := by decide

theorem divisors_card_thirtysix : (36 : ℕ).divisors.card = 9 := by decide

/-- `36` admits no coprime matching with `1, ..., 9`. -/
theorem not_matchable_thirtysix : ¬ OMA.S_mo_415671.Matchable 36 := by
  rintro ⟨f, hbij, hcop⟩
  have hinj : Set.InjOn f ((36 : ℕ).divisors : Set ℕ) := hbij.2.1
  have hmap : Set.MapsTo f ((36 : ℕ).divisors : Set ℕ)
      (Finset.Icc 1 (36 : ℕ).divisors.card : Set ℕ) := hbij.1
  have hkey : ∀ d ∈ hardFour, f d ∈ coprimeToSix := by
    intro d hd
    have hd36 : d ∈ (36 : ℕ).divisors := hardFour_subset hd
    have hmem : f d ∈ Finset.Icc 1 9 := by
      have := hmap hd36
      simpa [divisors_card_thirtysix] using this
    exact coprime_six_classification (f d) hmem
      (Nat.Coprime.coprime_dvd_left (six_dvd_hardFour d hd) (hcop d hd36))
  have himg : hardFour.image f ⊆ coprimeToSix := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hkey x hx
  have hcard : (hardFour.image f).card = 4 := by
    rw [Finset.card_image_of_injOn
      (fun a ha b hb hab => hinj (hardFour_subset ha) (hardFour_subset hb) hab),
      hardFour_card]
  have := Finset.card_le_card himg
  rw [coprimeToSix_card] at this
  omega

/-- The explicit matching for `54`. -/
def match54 (d : ℕ) : ℕ :=
  if d = 54 then 1
  else if d = 27 then 2
  else if d = 18 then 5
  else if d = 9 then 4
  else if d = 6 then 7
  else if d = 3 then 8
  else if d = 2 then 3
  else if d = 1 then 6
  else 0

theorem divisors_card_fiftyfour : (54 : ℕ).divisors.card = 8 := by decide

theorem match54_maps : ∀ d ∈ (54 : ℕ).divisors, match54 d ∈ Finset.Icc 1 8 := by decide

theorem match54_coprime : ∀ d ∈ (54 : ℕ).divisors, Nat.Coprime d (match54 d) := by decide

theorem match54_inj : ∀ a ∈ (54 : ℕ).divisors, ∀ b ∈ (54 : ℕ).divisors,
    match54 a = match54 b → a = b := by decide

theorem match54_surj : ∀ y ∈ Finset.Icc 1 (8 : ℕ), ∃ x ∈ (54 : ℕ).divisors,
    match54 x = y := by decide

/-- `54` does admit a coprime matching with `1, ..., 8`. -/
theorem matchable_fiftyfour : OMA.S_mo_415671.Matchable 54 := by
  refine ⟨match54, ⟨?_, ?_, ?_⟩, match54_coprime⟩
  · intro d hd
    have := match54_maps d hd
    simpa [divisors_card_fiftyfour] using this
  · intro a ha b hb hab
    exact match54_inj a ha b hb hab
  · intro y hy
    have hy' : y ∈ Finset.Icc 1 (8 : ℕ) := by
      simpa [divisors_card_fiftyfour] using hy
    exact match54_surj y hy'

end OMA.P415671

theorem OMA.solution : type_of% @OMA.S_mo_415671.main :=
  ⟨OMA.P415671.not_matchable_thirtysix, OMA.P415671.matchable_fiftyfour⟩
