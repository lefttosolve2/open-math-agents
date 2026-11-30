import OMAStatements.S_mo_326427

namespace OMA.S_mo_326427

-- Splice inside OMA.S_mo_326427 after importing the owner statement.
open MvPolynomial

theorem finiteAdmissible {n m H : ℕ} :
    Set.Finite {p : MvPolynomial (Fin n) ℤ | Admissible m H p} := by
  classical
  let D := {d : Fin n →₀ ℕ | ∀ i, d i ≤ m}
  haveI : Finite D :=
    ((Set.Finite.pi' fun _ ↦ Set.finite_le_nat _).preimage DFunLike.coe_injective.injOn).to_subtype
  let P := {p : MvPolynomial (Fin n) ℤ | Admissible m H p}
  let encode : P → D → Set.Icc (-(H : ℤ)) (H : ℤ) := fun p d =>
    ⟨p.1.coeff d.1, by
      have hb := p.property.2.2 d.val
      change -(H : ℤ) ≤ p.1.coeff d.val ∧ p.1.coeff d.val ≤ (H : ℤ)
      generalize p.1.coeff d.val = z at hb ⊢
      cases z <;> simp [Int.natAbs] at hb ⊢ <;> omega⟩
  change Set.Finite P
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective encode
  intro p q he
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  by_cases hd : ∀ i, d i ≤ m
  · exact congrArg Subtype.val (congrFun he (⟨d, hd⟩ : D))
  · have hz (s : P) : s.1.coeff d = 0 := by
      by_contra h
      have hs : d ∈ s.1.support := MvPolynomial.mem_support_iff.mpr h
      exact hd (fun i => ((MvPolynomial.monomial_le_degreeOf i hs).trans
        (MvPolynomial.degreeOf_le_totalDegree s.1 i)).trans s.property.2.1)
    exact (hz p).trans (hz q).symm



theorem avoid {n : ℕ} (s : Finset (MvPolynomial (Fin n) ℤ)) (h : ∀ p ∈ s, p ≠ 0) :
    ∃ a : Fin n → ℤ, ∀ p ∈ s, MvPolynomial.eval a p ≠ 0 := by
  classical
  have hP : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h
  by_contra! bad
  apply hP
  apply MvPolynomial.funext
  intro a
  obtain ⟨p, hp, hzero⟩ := bad a
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero hp hzero

private theorem one_value {n m H : ℕ} (hH : 1 ≤ H) (a : Fin n → ℂ) :
    (1 : ℝ) ∈ Values m H a := by
  classical
  refine ⟨1, ⟨one_ne_zero, by simp, ?_⟩, by simp⟩
  intro d
  rw [MvPolynomial.coeff_one]
  split <;> simp_all

end OMA.S_mo_326427

open MvPolynomial OMA.S_mo_326427

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  classical
  intro n m H hH
  have hfin := finiteAdmissible (n := n) (m := m) (H := H)
  obtain ⟨z, hz⟩ := avoid hfin.toFinset (by
    intro p hp
    exact (hfin.mem_toFinset.mp hp).1)
  refine ⟨⟨fun i => (z i : ℂ), one_value hH _, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := hv
    have hn := hz p (hfin.mem_toFinset.mpr hp)
    have he : ((MvPolynomial.eval z p : ℤ) : ℂ) =
        p.eval₂ (Int.castRingHom ℂ) (fun i => (z i : ℂ)) := by
      exact MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℂ) z
    rw [← he, Complex.norm_intCast, ← Int.cast_abs]
    have ha : (1 : ℤ) ≤ |MvPolynomial.eval z p| := by
      have hpos := abs_pos.mpr hn
      omega
    exact_mod_cast ha
  · rintro v ⟨a, ha⟩
    exact ha.2 (one_value hH a)
