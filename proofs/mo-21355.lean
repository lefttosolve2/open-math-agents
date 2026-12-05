import OMAStatements.S_mo_21355

open OMA.S_mo_21355 Polynomial Filter

private theorem coeff_zero_constant (p : Polynomial (Polynomial ℤ)) (hp : p ∈ lineRing) :
    ∃ a : ℤ, C a = p.coeff 0 := hp

private theorem coeff_one_product (p q : Polynomial (Polynomial ℤ)) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [mul_coeff_one, add_comm]

private noncomputable def degreeBand (d : ℕ) : Subring (Polynomial (Polynomial ℤ)) where
  carrier := {p | p ∈ lineRing ∧ (p.coeff 1).natDegree ≤ d}
  zero_mem' := ⟨lineRing.zero_mem, by simp⟩
  one_mem' := ⟨lineRing.one_mem, by simp [coeff_one]⟩
  add_mem' := by
    rintro p q ⟨hp, dp⟩ ⟨hq, dq⟩
    refine ⟨lineRing.add_mem hp hq, ?_⟩
    rw [coeff_add]
    exact (natDegree_add_le _ _).trans (max_le dp dq)
  neg_mem' := by
    rintro p ⟨hp, dp⟩
    exact ⟨lineRing.neg_mem hp, by simpa using dp⟩
  mul_mem' := by
    rintro p q ⟨hp, dp⟩ ⟨hq, dq⟩
    refine ⟨lineRing.mul_mem hp hq, ?_⟩
    obtain ⟨a, ha⟩ := coeff_zero_constant p hp
    obtain ⟨b, hb⟩ := coeff_zero_constant q hq
    rw [coeff_one_product, ← ha, ← hb]
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_C_mul_le _ _).trans dq) ((natDegree_mul_C_le _ _).trans dp))

theorem OMA.solution : type_of% @OMA.S_mo_21355.main := by
  constructor
  · intro p
    constructor
    · intro h
      obtain ⟨a, ha⟩ := coeff_zero_constant p h
      exact ⟨|(a : ℝ)|, fun x => by simp [← ha]⟩
    · rintro ⟨M, hM⟩
      let q := (p.coeff 0).map (Int.castRingHom ℝ)
      have hq : q.degree ≤ 0 := (isBoundedUnder_abs_atTop_iff q).mp
        ⟨M, eventually_map.mpr (Eventually.of_forall hM)⟩
      have hp : (p.coeff 0).degree ≤ 0 := by
        have hi : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
        exact (degree_map_eq_of_injective hi (p.coeff 0)).symm ▸ hq
      exact ⟨(p.coeff 0).coeff 0, (eq_C_of_degree_le_zero hp).symm⟩
  · rintro ⟨t, ht⟩
    let d := t.sup (fun p => (p.coeff 1).natDegree)
    have hband : lineRing ≤ degreeBand d := by
      rw [← ht, Subring.closure_le]
      intro p hp
      refine ⟨?_, Finset.le_sup (f := fun p => (p.coeff 1).natDegree) hp⟩
      rw [← ht]
      exact Subring.subset_closure hp
    let p : Polynomial (Polynomial ℤ) := monomial 1 (X ^ (d + 1))
    have hp : p ∈ lineRing := ⟨0, by simp [p]⟩
    have hle : (p.coeff 1).natDegree ≤ d := (hband hp).2
    simp [p] at hle
