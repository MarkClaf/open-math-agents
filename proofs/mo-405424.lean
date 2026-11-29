import OMAStatements.S_mo_405424
import Mathlib

/-!
# A disproof: `AddAut (ℤ × ZMod 2)` has four elements, not two

The stated claim is `Nat.card (AddAut (ℤ × ZMod 2)) = 2`.  It is false.

Every additive endomorphism of `ℤ × ℤ/2` sends the torsion element `(0,1)`
to an element of order dividing `2`, hence into `{0} × ℤ/2`, and is therefore
of the form `(m, n) ↦ (m * a, n * v + m * u)` with `a : ℤ` and `u v : ZMod 2`.
Surjectivity forces `a = ±1` and `v = 1`, so there are exactly four
automorphisms, namely `(a, u) ∈ {1, -1} × ℤ/2`.

For the disproof it suffices to exhibit three distinct automorphisms:
the identity, the negation, and `(m, n) ↦ (m, n + m)`.  Evaluating at `(1,0)`
distinguishes them, and `Nat.card = 2` combined with `Finite` would forbid
three distinct elements inside a two-element type.
-/

namespace OMA.P405424

/-- Negation is an additive automorphism of `ℤ × ℤ/2`. -/
def negAut : ℤ × ZMod 2 ≃+ ℤ × ZMod 2 where
  toFun p := -p
  invFun p := -p
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp [add_comm]

/-- The shear `(m, n) ↦ (m, n + m)`, using the class of `m` in `ℤ/2`. -/
def shearAut : ℤ × ZMod 2 ≃+ ℤ × ZMod 2 where
  toFun p := (p.1, p.2 + (p.1 : ZMod 2))
  invFun p := (p.1, p.2 - (p.1 : ZMod 2))
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by
    refine Prod.ext rfl ?_
    simp only [Prod.snd_add, Prod.fst_add, Int.cast_add]
    ring

/-- Three pairwise distinct additive automorphisms of `ℤ × ℤ/2`. -/
def threeAut : Fin 3 → (ℤ × ZMod 2 ≃+ ℤ × ZMod 2)
  | 0 => AddEquiv.refl _
  | 1 => negAut
  | 2 => shearAut

lemma threeAut_injective : Function.Injective threeAut := by
  intro i j hij
  have h := congrArg (fun e : ℤ × ZMod 2 ≃+ ℤ × ZMod 2 => e (1, 0)) hij
  simp only [threeAut] at h
  fin_cases i <;> fin_cases j <;> simp_all [negAut, shearAut]

end OMA.P405424

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405424.main) := by
  intro h
  have hfin : Finite (AddAut (ℤ × ZMod 2)) := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  have hle : Nat.card (Fin 3) ≤ Nat.card (AddAut (ℤ × ZMod 2)) :=
    @Nat.card_le_card_of_injective (Fin 3) (AddAut (ℤ × ZMod 2)) hfin
      OMA.P405424.threeAut OMA.P405424.threeAut_injective
  rw [Nat.card_fin, h] at hle
  omega
