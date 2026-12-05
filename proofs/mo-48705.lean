import OMAStatements.S_mo_48705
import Mathlib

open Polynomial

lemma OMA.key48705 (d : ℕ) :
    (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]) ∣ X ^ (7 ^ d) - C ((5 : ZMod 7) ^ d) * X := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : (X ^ (7 ^ d) - C ((5 : ZMod 7) ^ d) * X : (ZMod 7)[X]) ^ 7
        = X ^ (7 ^ (d + 1)) - C ((5 : ZMod 7) ^ d) * X ^ 7 := by
      rw [sub_pow_char, mul_pow, ← C_pow, ZMod.pow_card, ← pow_mul, ← pow_succ]
    have e : (C (2 : ZMod 7) : (ZMod 7)[X]) = - C 5 := by
      rw [← C_neg]
      congr 1
    have h2 : (X ^ (7 ^ (d + 1)) - C ((5 : ZMod 7) ^ (d + 1)) * X : (ZMod 7)[X])
        = (X ^ (7 ^ d) - C ((5 : ZMod 7) ^ d) * X) ^ 7
          + C ((5 : ZMod 7) ^ d) * X * (X ^ 6 + C 2) := by
      rw [h1, pow_succ 5 d, C_mul, e]
      ring
    rw [h2]
    exact dvd_add (dvd_pow ih (by norm_num)) (dvd_mul_left _ _)

lemma OMA.five48705 (n : ℕ) (h1 : 0 < n) (h2 : n ≤ 5) : (5 : ZMod 7) ^ n - 1 ≠ 0 := by
  interval_cases n <;> decide

lemma OMA.two48705 : (2 : ZMod 7) ≠ 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by
  intro h
  apply h 0 2
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hP : (X ^ 6 + C (0 : ZMod 7) * X + C 2 : (ZMod 7)[X]) = X ^ 6 + C 2 := by simp
  rw [hP]
  have hdeg : (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]).natDegree = 6 := natDegree_X_pow_add_C
  have hne : (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]) ≠ 0 := by
    intro h0
    rw [h0] at hdeg
    simp at hdeg
  have hnu : ¬ IsUnit (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]) := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg, hgP⟩ := WfDvdMonoid.exists_irreducible_factor hnu hne
  suffices hd : g.natDegree = 6 from
    (associated_of_dvd_of_natDegree_le hgP hne (by rw [hd, hdeg])).irreducible hg
  have hle : g.natDegree ≤ 6 := hdeg ▸ natDegree_le_of_dvd hgP hne
  have hpos : 0 < g.natDegree := hg.natDegree_pos
  have h1 : g ∣ X ^ (Nat.card (ZMod 7)) ^ g.natDegree - X :=
    hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
  rw [Nat.card_zmod] at h1
  have h2 : g ∣ X ^ (7 ^ g.natDegree) - C ((5 : ZMod 7) ^ g.natDegree) * X :=
    hgP.trans (OMA.key48705 _)
  have h3 : g ∣ C ((5 : ZMod 7) ^ g.natDegree - 1) * X := by
    have h := dvd_sub h1 h2
    have e : (X ^ 7 ^ g.natDegree - X : (ZMod 7)[X])
        - (X ^ (7 ^ g.natDegree) - C ((5 : ZMod 7) ^ g.natDegree) * X)
        = C ((5 : ZMod 7) ^ g.natDegree - 1) * X := by
      rw [C_sub, C_1]
      ring
    rwa [e] at h
  by_contra hd
  have hc : (5 : ZMod 7) ^ g.natDegree - 1 ≠ 0 := OMA.five48705 _ hpos (by omega)
  have h4 : g ∣ X := by
    have hu : IsUnit (C ((5 : ZMod 7) ^ g.natDegree - 1) : (ZMod 7)[X]) :=
      isUnit_C.mpr (IsUnit.mk0 _ hc)
    exact (hu.dvd_mul_left).mp h3
  have h6 : g ∣ C (2 : ZMod 7) := by
    have h5 : g ∣ (X ^ 6 + C 2) - X * X ^ 5 := dvd_sub hgP (h4.mul_right _)
    have e : (X ^ 6 + C (2 : ZMod 7) : (ZMod 7)[X]) - X * X ^ 5 = C 2 := by ring
    rwa [e] at h5
  have hu2 : IsUnit (C (2 : ZMod 7) : (ZMod 7)[X]) := isUnit_C.mpr (IsUnit.mk0 _ OMA.two48705)
  exact hg.not_isUnit (isUnit_of_dvd_unit h6 hu2)
