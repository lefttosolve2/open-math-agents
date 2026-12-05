import OMAStatements.S_mo_149945
import Mathlib

open Polynomial OMA.S_mo_149945

theorem OMA.solution : type_of% @OMA.S_mo_149945.main := by
  intro R _ _ _ _ π hπ hπ₂
  let q := Nat.card (IsLocalRing.ResidueField R)
  let f : R[X] := C π * X + X^q
  change (X^2 : R[X]) ∣ f - C π * X ∧ _
  have hq : 1 < q := Finite.one_lt_card
  have hπ₀ : IsLocalRing.residue R π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have hfmap : f.map (IsLocalRing.residue R) = X^q := by simp [f, hπ₀]
  have hdeg : (C π * X : R[X]).degree < (X^q : R[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt (degree_C_mul_X_le π) (by exact_mod_cast hq)
  have hfmonic : f.Monic := by
    rw [show f = X^q + C π * X by simp [f, add_comm]]
    exact (monic_X_pow q).add_of_left hdeg
  have hfdeg : f.natDegree = q := by
    rw [show f = X^q + C π * X by simp [f, add_comm], natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hi : ∀ n : ℕ, (iterate f n).Monic ∧ (iterate f n).natDegree = q^n ∧
      (iterate f n).map (IsLocalRing.residue R) = X^(q^n) ∧ (iterate f n).coeff 0 = 0 := by
    intro n
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      rcases ih with ⟨hm, hd, hr, hz⟩
      have hpos : 0 < q^n := pow_pos (by omega) _
      refine ⟨hfmonic.comp hm (by omega), ?_, ?_, ?_⟩
      · rw [iterate, natDegree_comp, hfdeg, hd, pow_succ, Nat.mul_comm]
      · rw [iterate, map_comp, hfmap, hr, pow_comp, X_comp, ← pow_mul, pow_succ]
      · rw [iterate, coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero, hz]
        simp [f, show q ≠ 0 by omega]
  refine ⟨?_, hfmap, fun n => ⟨(hi n).1, (hi n).2.1, (hi n).2.2.1⟩, ?_⟩
  · simpa [f] using (pow_dvd_pow (X : R[X]) (show 2 ≤ q by omega))
  · intro n
    rcases hi n with ⟨hm, hd, hr, hz⟩
    let A := iterate f n
    let g := A^(q-1) + C π
    have hqd : 0 < q-1 := by omega
    have hnp : 0 < q^n := pow_pos (by omega) _
    have hD : 0 < q^n * (q-1) := Nat.mul_pos hnp hqd
    have hpowdeg : (A^(q-1)).natDegree = q^n * (q-1) := by
      rw [natDegree_pow, show A.natDegree = q^n from hd, Nat.mul_comm]
    have hlt : (C π : R[X]).degree < (A^(q-1)).degree := by
      apply lt_of_le_of_lt degree_C_le
      rw [degree_eq_natDegree (hm.pow (q-1)).ne_zero, hpowdeg]
      exact_mod_cast hD
    have hg : g.Monic := (hm.pow (q-1)).add_of_left hlt
    have hgd : g.natDegree = q^n * (q-1) := by
      change (A^(q-1) + C π).natDegree = _
      rw [natDegree_add_eq_left_of_degree_lt hlt, hpowdeg]
    have hgmap : g.map (IsLocalRing.residue R) = X^(q^n * (q-1)) := by
      change (iterate f n ^ (q-1) + C π).map _ = _
      simp [hr, hπ₀, pow_mul]
    have he : g.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
      constructor
      · rw [hg.leadingCoeff]
        intro h
        have hz' : IsLocalRing.residue R (1 : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
        simp at hz'
      · intro k hk
        rw [hgd] at hk
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change IsLocalRing.residue R (g.coeff k) = 0
        rw [← coeff_map, hgmap, coeff_X_pow]
        simp [ne_of_lt hk]
      · have haz : A.eval 0 = 0 := (coeff_zero_eq_eval_zero A).symm.trans hz
        change (A^(q-1) + C π).coeff 0 ∉ _
        rw [coeff_zero_eq_eval_zero, eval_add, eval_pow, haz, zero_pow (Nat.ne_of_gt hqd), eval_C, zero_add]
        exact hπ₂
    refine ⟨g, ?_, hg, hgd, he, he.irreducible inferInstance hg.isPrimitive (hgd ▸ hD)⟩
    change (C π * X + X^q).comp A = A * (A^(q-1) + C π)
    rw [add_comp, mul_comp, pow_comp, C_comp, X_comp, mul_add, mul_comm A (C π), ← pow_succ', Nat.sub_add_cancel (show 1 ≤ q by omega)]
    exact add_comm _ _
