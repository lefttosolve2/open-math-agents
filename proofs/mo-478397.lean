import OMAStatements.S_mo_478397
import Mathlib

/-!
Disproof with `k = 0` and `P = {3, y² + 1}`. Over `ℤ/n` a common zero forces `3 = 0`, so
`n ∈ {1, 3}`; `ℤ/1` has one element and `y² + 1` has no root in `ℤ/3`. So IFP holds over every
`ℤ/n`. In `𝔽₉ = GaloisField 3 2` (with `9 % 4 = 1`) `-1` is a square `i²`, and `i ≠ -i` are two
common zeros, so IFP fails.
-/

open OMA.S_mo_478397

namespace PF12_mo_478397

noncomputable def P0 : Finset (MvPolynomial (Option (Fin 0)) ℤ) :=
  {MvPolynomial.C 3, MvPolynomial.X none ^ 2 + 1}

theorem pf_C {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun (MvPolynomial.C 3) a b = 3 := by
  simp [polyFun]

theorem pf_X {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun (MvPolynomial.X none ^ 2 + 1) a b = b ^ 2 + 1 := by
  simp [polyFun]

end PF12_mo_478397

open PF12_mo_478397

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  intro H
  have hZ : ∀ n : ℕ, 0 < n → HasIFP P0 (ZMod n) := by
    intro n hn a b hb b' _
    have h3 := hb (MvPolynomial.C 3) (by simp [P0])
    have hy := hb _ (by simp [P0] : MvPolynomial.X none ^ 2 + 1 ∈ P0)
    rw [pf_C] at h3
    rw [pf_X] at hy
    have hd : n ∣ 3 := by
      have : ((3 : ℕ) : ZMod n) = 0 := by exact_mod_cast h3
      exact (ZMod.natCast_eq_zero_iff _ _).1 this
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with rfl | rfl
    · exact Subsingleton.elim _ _
    · have key : ∀ c : ZMod 3, c ^ 2 + 1 ≠ 0 := by decide
      exact absurd hy (key b)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hF := H 0 P0 hZ 3 2 (by norm_num)
  letI : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by norm_num)]; norm_num
  obtain ⟨i, hi⟩ := (FiniteField.isSquare_neg_one_iff (F := GaloisField 3 2)).2
    (by rw [hcard]; norm_num)
  have hroot : ∀ b : GaloisField 3 2, b * b = -1 → b ∈ {b | ∀ p ∈ P0, polyFun p (Fin.elim0) b = 0} := by
    intro b hb p hp
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [pf_C]
      have : ((3 : ℕ) : GaloisField 3 2) = 0 := CharP.cast_eq_zero _ 3
      exact_mod_cast this
    · rw [pf_X, sq, hb, neg_add_cancel]
  have h1 := hroot i hi.symm
  have h2 := hroot (-i) (by rw [neg_mul_neg]; exact hi.symm)
  have heq : i = -i := hF Fin.elim0 h1 h2
  have h2i : (2 : GaloisField 3 2) * i = 0 := by rw [two_mul]; nth_rewrite 2 [heq]; exact add_neg_cancel i
  have h20 : (2 : GaloisField 3 2) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : GaloisField 3 2) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (GaloisField 3 2) 3] at this
    norm_num at this
  have hi0 : i = 0 := (mul_eq_zero.1 h2i).resolve_left h20
  rw [hi0, mul_zero] at hi
  exact one_ne_zero (neg_eq_zero.1 hi)
