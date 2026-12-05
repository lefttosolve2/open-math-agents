import OMAStatements.S_mo_149945
import Mathlib

open Polynomial

namespace OMA.Aux149945

open OMA.S_mo_149945

theorem iter_zero {R : Type*} [CommRing R] (f : R[X]) : iterate f 0 = X := rfl

theorem iter_succ {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    iterate f (n + 1) = f.comp (iterate f n) := rfl

theorem f_monic {R : Type*} [CommRing R] [IsDomain R] (π : R) {q : ℕ} (hq : 2 ≤ q) :
    (C π * X + X ^ q : R[X]).Monic := by
  rw [add_comm]
  apply monic_X_pow_add
  calc degree (C π * X) ≤ 1 := degree_C_mul_X_le π
    _ < (q : WithBot ℕ) := by exact_mod_cast hq

theorem f_natDegree {R : Type*} [CommRing R] [IsDomain R] (π : R) {q : ℕ} (hq : 2 ≤ q) :
    (C π * X + X ^ q : R[X]).natDegree = q := by
  rw [natDegree_add_eq_right_of_degree_lt]
  · simp
  · rw [degree_X_pow]
    calc degree (C π * X) ≤ 1 := degree_C_mul_X_le π
      _ < (q : WithBot ℕ) := by exact_mod_cast hq

theorem iter_monic {R : Type*} [CommRing R] [IsDomain R] (π : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (iterate (C π * X + X ^ q : R[X]) n).Monic ∧
      (iterate (C π * X + X ^ q : R[X]) n).natDegree = q ^ n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [iter_zero]; exact monic_X
    · rw [iter_zero]; simp
  | succ n ih =>
    have hpos : (iterate (C π * X + X ^ q : R[X]) n).natDegree ≠ 0 := by
      rw [ih.2]
      have : 0 < q ^ n := by positivity
      omega
    refine ⟨?_, ?_⟩
    · rw [iter_succ]; exact (f_monic π hq).comp ih.1 hpos
    · rw [iter_succ, natDegree_comp, f_natDegree π hq, ih.2, pow_succ']

theorem iter_map {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (π : R)
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (q : ℕ) (n : ℕ) :
    (iterate (C π * X + X ^ q : R[X]) n).map (IsLocalRing.residue R) = X ^ (q ^ n) := by
  have hres : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).2 hπ
  induction n with
  | zero => simp [iter_zero]
  | succ n ih =>
    have h1 : (C π * X + X ^ q : R[X]).map (IsLocalRing.residue R) = X ^ q := by
      simp [hres]
    rw [iter_succ, Polynomial.map_comp, ih, h1, X_pow_comp, ← pow_mul, pow_succ]

theorem iter_eval_zero {R : Type*} [CommRing R] (π : R) {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    (iterate (C π * X + X ^ q : R[X]) n).eval 0 = 0 := by
  induction n with
  | zero => simp [iter_zero]
  | succ n ih =>
    have hq0 : q ≠ 0 := by omega
    rw [iter_succ, eval_comp, ih]
    simp [hq0]

theorem factor_aux {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] (π : R)
    (hπ : π ∈ IsLocalRing.maximalIdeal R) (hπ2 : π ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    {q : ℕ} (hq : 2 ≤ q) (N : ℕ) (hN : 0 < N) (P : R[X]) (hPm : P.Monic)
    (hPd : P.natDegree = N) (hPmap : P.map (IsLocalRing.residue R) = X ^ N)
    (hP0 : P.eval 0 = 0) :
    ∃ g : R[X], (C π * X + X ^ q : R[X]).comp P = P * g ∧ g.Monic ∧
      g.natDegree = N * (q - 1) ∧ g.IsEisensteinAt (IsLocalRing.maximalIdeal R) ∧
      Irreducible g := by
  have hq1 : q - 1 + 1 = q := by omega
  have hq10 : q - 1 ≠ 0 := by omega
  have hres : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).2 hπ
  have hPpm : (P ^ (q - 1)).Monic := hPm.pow _
  have hPpd : (P ^ (q - 1)).natDegree = N * (q - 1) := by
    rw [hPm.natDegree_pow, hPd, mul_comm]
  have hNpos : 0 < N * (q - 1) := Nat.mul_pos hN (by omega)
  have hdeg : degree (C π) < degree (P ^ (q - 1)) := by
    apply degree_lt_degree
    rw [natDegree_C, hPpd]; exact hNpos
  have hgm : (C π + P ^ (q - 1)).Monic := hPpm.add_of_right hdeg
  have hgd : (C π + P ^ (q - 1)).natDegree = N * (q - 1) := by
    rw [natDegree_C_add, hPpd]
  have hgmap : (C π + P ^ (q - 1)).map (IsLocalRing.residue R) = X ^ (N * (q - 1)) := by
    rw [Polynomial.map_add, Polynomial.map_pow, hPmap, map_C, hres, C_0, zero_add, ← pow_mul]
  have hE : (C π + P ^ (q - 1)).IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hgm.leadingCoeff]
      exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    · intro k hk
      rw [hgd] at hk
      rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, hgmap, coeff_X_pow, if_neg hk.ne]
    · rw [coeff_zero_eq_eval_zero, eval_add, eval_C, eval_pow, hP0, zero_pow hq10, add_zero]
      exact hπ2
  refine ⟨C π + P ^ (q - 1), ?_, hgm, hgd, hE, ?_⟩
  · rw [add_comp, mul_comp, C_comp, X_comp, X_pow_comp, mul_add, mul_comm P (C π), ← pow_succ',
      hq1]
  · exact hE.irreducible (IsLocalRing.maximalIdeal.isMaximal R).isPrime hgm.isPrimitive
      (by rw [hgd]; exact hNpos)

end OMA.Aux149945

theorem OMA.solution : type_of% @OMA.S_mo_149945.main := by
  intro R _ _ _ _ π hπ hπ2 q f
  have hq : 2 ≤ q := Finite.one_lt_card
  have hres : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).2 hπ
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (X ^ 2 : R[X]) ∣ (C π * X + X ^ q) - C π * X
    rw [add_sub_cancel_left]
    exact pow_dvd_pow X hq
  · show (C π * X + X ^ q : R[X]).map (IsLocalRing.residue R) = X ^ q
    simp [hres]
  · intro n
    exact ⟨(OMA.Aux149945.iter_monic π hq n).1, (OMA.Aux149945.iter_monic π hq n).2,
      OMA.Aux149945.iter_map π hπ q n⟩
  · intro n
    have h := OMA.Aux149945.iter_monic π hq n
    exact OMA.Aux149945.factor_aux π hπ hπ2 hq (q ^ n) (by positivity) _ h.1 h.2
      (OMA.Aux149945.iter_map π hπ q n) (OMA.Aux149945.iter_eval_zero π hq n)
