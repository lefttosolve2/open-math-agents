import OMAStatements.S_mo_21355
import Mathlib

-- Credit: @Oceanswave

open Polynomial OMA.S_mo_21355

theorem OMA.solution : type_of% @OMA.S_mo_21355.main := by
  have hmem : ∀ p : Polynomial (Polynomial ℤ), p ∈ lineRing ↔ ∃ c : ℤ, C c = p.coeff 0 := by
    intro p
    simp only [lineRing, Subring.mem_comap, RingHom.mem_range, constantCoeff_apply]
  constructor
  · intro p
    rw [hmem]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨|(c : ℝ)|, fun _ => ?_⟩
      rw [← hc, Polynomial.map_C, Polynomial.eval_C, Int.coe_castRingHom]
    · rintro ⟨M, hM⟩
      set q : Polynomial ℝ := (p.coeff 0).map (Int.castRingHom ℝ)
      have hdeg0 : q.natDegree = 0 := by
        by_contra hne
        have hpos : 0 < q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hne)
        have hnorm : Filter.Tendsto (fun x : ℝ => ‖x‖) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono (fun x => ?_) Filter.tendsto_id
          rw [Real.norm_eq_abs]
          exact le_abs_self x
        have ht := q.tendsto_norm_atTop hpos hnorm
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp ht (M + 1))
        have h1 := hN N le_rfl
        rw [Real.norm_eq_abs] at h1
        linarith [hM N]
      have hp0 : (p.coeff 0).natDegree = 0 := by
        rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective] at hdeg0
      exact ⟨(p.coeff 0).coeff 0, (Polynomial.eq_C_of_natDegree_eq_zero hp0).symm⟩
  · rintro ⟨t, ht⟩
    let D : ℕ := t.sup (fun p => (p.coeff 1).natDegree)
    let S : Subring (Polynomial (Polynomial ℤ)) :=
      { carrier := {p | p ∈ lineRing ∧ (p.coeff 1).natDegree ≤ D}
        zero_mem' := ⟨lineRing.zero_mem, by simp⟩
        one_mem' := ⟨lineRing.one_mem, by rw [Polynomial.coeff_one]; simp⟩
        add_mem' := fun {a b} ha hb => ⟨lineRing.add_mem ha.1 hb.1, by
          rw [Polynomial.coeff_add]
          exact (Polynomial.natDegree_add_le _ _).trans (max_le ha.2 hb.2)⟩
        neg_mem' := fun {a} ha => ⟨lineRing.neg_mem ha.1, by
          rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]
          exact ha.2⟩
        mul_mem' := fun {a b} ha hb => ⟨lineRing.mul_mem ha.1 hb.1, by
          obtain ⟨c₁, hc₁⟩ := (hmem a).mp ha.1
          obtain ⟨c₂, hc₂⟩ := (hmem b).mp hb.1
          have h1 : (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
            rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
              Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
          rw [h1, ← hc₁, ← hc₂, mul_comm (a.coeff 1) (C c₂)]
          exact (Polynomial.natDegree_add_le _ _).trans
            (max_le ((Polynomial.natDegree_C_mul_le c₁ _).trans hb.2)
              ((Polynomial.natDegree_C_mul_le c₂ _).trans ha.2))⟩ }
    have hle : lineRing ≤ S := by
      rw [← ht, Subring.closure_le]
      intro p hp
      refine ⟨?_, Finset.le_sup (f := fun q : Polynomial (Polynomial ℤ) => (q.coeff 1).natDegree) hp⟩
      rw [← ht]
      exact Subring.subset_closure hp
    let w : Polynomial (Polynomial ℤ) := X * C (X ^ (D + 1))
    have hw_line : w ∈ lineRing := (hmem w).mpr ⟨0, by
      dsimp only [w]
      rw [map_zero, Polynomial.coeff_X_mul_zero]⟩
    have hw_S : (w.coeff 1).natDegree ≤ D := (hle hw_line).2
    have hw_deg : (w.coeff 1).natDegree = D + 1 := by
      dsimp only [w]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.natDegree_X_pow]
    omega
