import OMAStatements.S_mo_330862
import Mathlib

namespace OMA.P330862

open Polynomial

theorem desc3 (m : ℕ) : m.descFactorial 3 = (m - 2) * ((m - 1) * ((m - 0) * 1)) := rfl

theorem sum_count_le {F : Type*} [DecidableEq F] (T : Finset F) (m : Multiset F) :
    ∑ a ∈ T, m.count a ≤ Multiset.card m := by
  calc ∑ a ∈ T, m.count a ≤ ∑ a ∈ T ∪ m.toFinset, m.count a :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = ∑ a ∈ m.toFinset, m.count a := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro x _ hx
        exact Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))
    _ = Multiset.card m := Multiset.toFinset_sum_count_eq m

theorem solution_aux (p : ℕ) (hp : p.Prime) (n : ZMod p) (hn : ¬ IsSquare n) (R : (ZMod p)[X])
    (hs : (X ^ (p - 1) - C n * X ^ (p - 3) + R).Splits) : p ≤ 4 * R.natDegree + 10 := by
  classical
  haveI := Fact.mk hp
  set d := R.natDegree with hd
  by_contra hlt
  have hp11 : 11 ≤ p := by omega
  have hdp : d + 4 ≤ p - 1 := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, by simp⟩
  set Q := X ^ (p - 1) - C n * X ^ (p - 3) + R with hQ
  -- Q is monic of degree p - 1
  have hQ' : Q = X ^ (p - 1) + (R - C n * X ^ (p - 3)) := by
    rw [hQ]
    ring
  have hlow : (R - C n * X ^ (p - 3)).degree < ((X : (ZMod p)[X]) ^ (p - 1)).degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · apply degree_lt_degree
      rw [natDegree_X_pow]
      omega
    · apply degree_lt_degree
      rw [natDegree_X_pow]
      have := natDegree_C_mul_X_pow_le n (p - 3)
      omega
  have hmon : Q.Monic := by
    rw [hQ']
    exact (monic_X_pow _).add_of_left hlow
  have hQ0 : Q ≠ 0 := hmon.ne_zero
  have hQdeg : Q.natDegree = p - 1 := by
    rw [hQ', natDegree_add_eq_left_of_degree_lt hlow, natDegree_X_pow]
  have hcard : Multiset.card Q.roots = p - 1 := by
    rw [← hs.natDegree_eq_card_roots, hQdeg]
  -- distinct roots
  set T := Q.roots.toFinset with hT
  set P : (ZMod p)[X] := X ^ 2 * R + X ^ 2 - C n with hP
  have hP0 : P ≠ 0 := by
    intro h
    have h2 : P.eval 0 = 0 := by rw [h, eval_zero]
    rw [hP] at h2
    simp at h2
    exact hn0 h2
  have hPdeg : P.natDegree ≤ d + 2 := by
    have h1 : (X ^ 2 * R).natDegree ≤ d + 2 := by
      have a1 := natDegree_mul_le (p := (X : (ZMod p)[X]) ^ 2) (q := R)
      have a2 := natDegree_X_pow_le (R := ZMod p) 2
      omega
    have h2 : (X ^ 2 * R + X ^ 2).natDegree ≤ d + 2 := by
      have a1 := natDegree_add_le (X ^ 2 * R) ((X : (ZMod p)[X]) ^ 2)
      have a2 := natDegree_X_pow_le (R := ZMod p) 2
      omega
    have a1 := natDegree_sub_le (X ^ 2 * R + X ^ 2) (C n)
    rw [natDegree_C] at a1
    rw [hP]
    omega
  have hTsub : T ⊆ insert 0 P.roots.toFinset := by
    intro a ha
    rw [hT, Multiset.mem_toFinset, mem_roots hQ0, IsRoot.def] at ha
    by_cases ha0 : a = 0
    · rw [ha0]
      exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
      have h1 : a ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
      have h2 : a ^ (p - 3) * a ^ 2 = 1 := by
        rw [← pow_add, show p - 3 + 2 = p - 1 by omega, h1]
      rw [hQ] at ha
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at ha
      rw [hP]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
      linear_combination a ^ 2 * ha - a ^ 2 * h1 + n * h2
  have hTcard : T.card ≤ d + 3 := by
    have c1 := Finset.card_le_card hTsub
    have c2 := Finset.card_insert_le (0 : ZMod p) P.roots.toFinset
    have c3 := Multiset.toFinset_card_le P.roots
    have c4 := card_roots' P
    omega
  -- the third derivative
  set D := derivative^[3] (R * X ^ 3) with hD
  have hdesc1 : (((p + 2).descFactorial 3 : ℕ) : (ZMod p)[X]) = 0 := by
    apply (CharP.cast_eq_zero_iff ((ZMod p)[X]) p _).mpr
    rw [desc3, show p + 2 - 2 = p by omega]
    exact Dvd.dvd.mul_right (dvd_refl p) _
  have hdesc2 : ((p.descFactorial 3 : ℕ) : (ZMod p)[X]) = 0 := by
    apply (CharP.cast_eq_zero_iff ((ZMod p)[X]) p _).mpr
    rw [desc3]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_right (by simp) _) _) _
  have hE : derivative^[3] (Q * X ^ 3) = D := by
    have e : Q * X ^ 3 = X ^ (p + 2) - C n * X ^ p + R * X ^ 3 := by
      rw [hQ, add_mul, sub_mul, ← pow_add, mul_assoc, ← pow_add,
        show p - 1 + 3 = p + 2 by omega, show p - 3 + 3 = p by omega]
    rw [e, iterate_map_add, iterate_map_sub, iterate_derivative_C_mul,
      iterate_derivative_X_pow_eq_natCast_mul, iterate_derivative_X_pow_eq_natCast_mul,
      hdesc1, hdesc2]
    simp [hD]
  by_cases hD0 : D = 0
  · -- then R = 0 and Q = X^(p-3) (X^2 - n) cannot split
    have hR : R = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : d < j
      · exact coeff_eq_zero_of_natDegree_lt hj
      · have hc : D.coeff j = 0 := by rw [hD0, coeff_zero]
        rw [hD, coeff_iterate_derivative, coeff_mul_X_pow, nsmul_eq_mul] at hc
        have hne : (((j + 3).descFactorial 3 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          rw [CharP.cast_eq_zero_iff (ZMod p) p] at h0
          rw [desc3, show j + 3 - 2 = j + 1 by omega, show j + 3 - 1 = j + 2 by omega,
            Nat.sub_zero, mul_one] at h0
          rcases (Nat.Prime.dvd_mul hp).mp h0 with h | h
          · have := Nat.le_of_dvd (by omega) h
            omega
          · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
            · have := Nat.le_of_dvd (by omega) h'
              omega
            · have := Nat.le_of_dvd (by omega) h'
              omega
        exact (mul_eq_zero.mp hc).resolve_left hne
    have hfac : X ^ 2 - C n ∣ Q := by
      refine ⟨X ^ (p - 3), ?_⟩
      rw [hQ, hR, add_zero, sub_mul, ← pow_add, show 2 + (p - 3) = p - 1 by omega]
    have hsq : (X ^ 2 - C n : (ZMod p)[X]).Splits := hs.of_dvd hQ0 hfac
    have hdeg2 : (X ^ 2 - C n : (ZMod p)[X]).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (by norm_num)]
      norm_num
    obtain ⟨a, ha⟩ := hsq.exists_eval_eq_zero hdeg2
    simp only [eval_sub, eval_pow, eval_X, eval_C] at ha
    exact hn ⟨a, by linear_combination -ha⟩
  · -- multiplicity count
    have hE0 : Q * X ^ 3 ≠ 0 := mul_ne_zero hQ0 (pow_ne_zero _ X_ne_zero)
    have hE3 : derivative (derivative (derivative (Q * X ^ 3))) ≠ 0 := by
      rw [show derivative (derivative (derivative (Q * X ^ 3))) =
        derivative^[3] (Q * X ^ 3) from rfl, hE]
      exact hD0
    have hE2 : derivative (derivative (Q * X ^ 3)) ≠ 0 := by
      intro h
      rw [h, derivative_zero] at hE3
      exact hE3 rfl
    have hE1 : derivative (Q * X ^ 3) ≠ 0 := by
      intro h
      rw [h, derivative_zero] at hE2
      exact hE2 rfl
    have hmult : ∀ a, Q.rootMultiplicity a ≤ D.rootMultiplicity a + 3 := by
      intro a
      have m0 : Q.rootMultiplicity a ≤ (Q * X ^ 3).rootMultiplicity a := by
        rw [rootMultiplicity_mul hE0]
        omega
      have m1 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
        (Q * X ^ 3) a hE1
      have m2 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
        (derivative (Q * X ^ 3)) a hE2
      have m3 := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
        (derivative (derivative (Q * X ^ 3))) a hE3
      have e3 : derivative (derivative (derivative (Q * X ^ 3))) = D := by
        rw [show derivative (derivative (derivative (Q * X ^ 3))) =
          derivative^[3] (Q * X ^ 3) from rfl, hE]
      rw [e3] at m3
      omega
    have hsum : Multiset.card Q.roots = ∑ a ∈ T, Q.rootMultiplicity a := by
      rw [← Multiset.toFinset_sum_count_eq, hT]
      apply Finset.sum_congr rfl
      intro a _
      rw [count_roots]
    have hle : ∑ a ∈ T, Q.rootMultiplicity a ≤ ∑ a ∈ T, D.rootMultiplicity a + 3 * T.card := by
      calc ∑ a ∈ T, Q.rootMultiplicity a ≤ ∑ a ∈ T, (D.rootMultiplicity a + 3) :=
            Finset.sum_le_sum (fun a _ => hmult a)
        _ = ∑ a ∈ T, D.rootMultiplicity a + 3 * T.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hDroots : ∑ a ∈ T, D.rootMultiplicity a ≤ d := by
      have r1 : ∑ a ∈ T, D.rootMultiplicity a = ∑ a ∈ T, D.roots.count a := by
        apply Finset.sum_congr rfl
        intro a _
        rw [count_roots]
      have r2 := sum_count_le T D.roots
      have r3 := card_roots' D
      have r4 := natDegree_iterate_derivative (R * X ^ 3) 3
      have r5 := natDegree_mul_le (p := R) (q := (X : (ZMod p)[X]) ^ 3)
      have r6 := natDegree_X_pow_le (R := ZMod p) 3
      rw [← hD] at r4
      omega
    omega

end OMA.P330862

theorem OMA.solution : type_of% @OMA.S_mo_330862.main := by
  intro p hp n hn R hs
  exact OMA.P330862.solution_aux p hp n hn R hs
