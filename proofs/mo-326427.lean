import OMAStatements.S_mo_326427

open Finset Set MvPolynomial OMA.S_mo_326427

namespace OMA.X_mo_326427

private theorem finite_admissible (n m H : ℕ) :
    Finite {p : MvPolynomial (Fin n) ℤ // Admissible m H p} := by
  classical
  let Exponents := Fin n → Fin (m+1)
  let coefficients := Finset.Icc (-(H : ℤ)) H
  let enc (p : {p : MvPolynomial (Fin n) ℤ // Admissible m H p}) :
      Exponents → coefficients := fun d =>
    ⟨p.1.coeff (Finsupp.equivFunOnFinite.symm fun i => (d i).val), by
      apply Finset.mem_Icc.mpr
      apply abs_le.mp
      have h := p.2.2.2 (Finsupp.equivFunOnFinite.symm fun i => (d i).val)
      rw [← Int.natCast_natAbs]
      exact_mod_cast h⟩
  apply Finite.of_injective enc
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro d
  by_cases hd : ∀ i, d i ≤ m
  · let e : Exponents := fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
    have he : (Finsupp.equivFunOnFinite.symm fun i => (e i).val) = d := by
      ext i
      simp [e]
    have hEq := congrArg (fun k : Exponents → coefficients => (k e : ℤ)) h
    change p.1.coeff _ = q.1.coeff _ at hEq
    simpa only [he] using hEq
  · have hz (p : {p : MvPolynomial (Fin n) ℤ // Admissible m H p}) : p.1.coeff d = 0 := by
      by_contra! hne
      have hmem : d ∈ p.1.support := mem_support_iff.mpr hne
      exact hd fun i => (monomial_le_degreeOf i hmem).trans
        ((degreeOf_le_totalDegree p.1 i).trans p.2.2.1)
    rw [hz p, hz q]

end OMA.X_mo_326427

open OMA.X_mo_326427

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  intro n m H hH
  classical
  let A := {p : MvPolynomial (Fin n) ℤ // Admissible m H p}
  haveI : Finite A := finite_admissible n m H
  letI := Fintype.ofFinite A
  let P : MvPolynomial (Fin n) ℤ := ∏ p : A, p.1
  have hp : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => p.2.1
  have hx : ∃ x : Fin n → ℤ, MvPolynomial.eval x P ≠ 0 := by
    by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  obtain ⟨x,hx⟩ := hx
  let a : Fin n → ℂ := fun i => (x i : ℂ)
  have hNZ (p : MvPolynomial (Fin n) ℤ) (h : Admissible m H p) :
      MvPolynomial.eval x p ≠ 0 := by
    intro hb
    unfold P at hx
    rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ (⟨p,h⟩ : A)) hb] at hx
    exact hx rfl
  have hone (z : Fin n → ℂ) : 1 ∈ Values m H z := by
    refine ⟨1, ⟨one_ne_zero, by simp, ?_⟩, by simp⟩
    intro d
    by_cases hd : 0 = d <;> simp [coeff_one, hd, hH]
  refine ⟨⟨a, hone a, ?_⟩, ?_⟩
  · rintro v ⟨p,hp,rfl⟩
    have hcast : (Int.castRingHom ℂ) (MvPolynomial.eval x p) =
        p.eval₂ (Int.castRingHom ℂ) a := by
      change (Int.castRingHom ℂ) (MvPolynomial.eval x p) =
        p.eval₂ (Int.castRingHom ℂ) (fun i => (Int.castRingHom ℂ) (x i))
      simpa only [MvPolynomial.eval₂_id, RingHom.comp_id] using
        p.hom_eval₂ (RingHom.id ℤ) (Int.castRingHom ℂ) x
    rw [← hcast]
    change 1 ≤ ‖((MvPolynomial.eval x p : ℤ) : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (hNZ p hp)
  · rintro v ⟨z,hz⟩
    exact hz.2 (hone z)
