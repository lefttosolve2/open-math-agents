import OMAStatements.S_mo_326427
import Mathlib

namespace OMA.Aux326427

open MvPolynomial

theorem supp_bound {n m : ℕ} (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree ≤ m)
    (d : Fin n →₀ ℕ) (hd : p.coeff d ≠ 0) (i : Fin n) : d i ≤ m := by
  have hmem : d ∈ p.support := MvPolynomial.mem_support_iff.2 hd
  have h1 := MvPolynomial.monomial_le_degreeOf i hmem
  have h2 := MvPolynomial.degreeOf_le_totalDegree p i
  omega

theorem fin_adm (n m H : ℕ) :
    {p : MvPolynomial (Fin n) ℤ | OMA.S_mo_326427.Admissible m H p}.Finite := by
  classical
  have hS : {d : Fin n →₀ ℕ | ∀ i, d i ≤ m}.Finite := by
    have h1 : (Set.pi Set.univ (fun _ : Fin n => Set.Iic m)).Finite :=
      Set.Finite.pi (fun _ => Set.finite_Iic m)
    have h2 := h1.preimage (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).injective.injOn
    refine h2.subset ?_
    intro d hd
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Iic, forall_true_left]
    intro i
    exact hd i
  have : Finite ↥{d : Fin n →₀ ℕ | ∀ i, d i ≤ m} := hS.to_subtype
  have hT : (Set.pi Set.univ
      (fun _ : ↥{d : Fin n →₀ ℕ | ∀ i, d i ≤ m} => Set.Icc (-(H : ℤ)) (H : ℤ))).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  apply Set.Finite.of_finite_image
    (f := fun (p : MvPolynomial (Fin n) ℤ) (d : ↥{d : Fin n →₀ ℕ | ∀ i, d i ≤ m}) => p.coeff d.1)
  · refine hT.subset ?_
    rintro _ ⟨p, hp, rfl⟩
    intro d _
    have := hp.2.2 d.1
    show -(H : ℤ) ≤ p.coeff d.1 ∧ p.coeff d.1 ≤ (H : ℤ)
    omega
  · intro p hp q hq hpq
    ext d
    by_cases hd : ∀ i, d i ≤ m
    · exact congr_fun hpq ⟨d, hd⟩
    · have hp0 : p.coeff d = 0 := by
        by_contra h
        exact hd (supp_bound p hp.2.1 d h)
      have hq0 : q.coeff d = 0 := by
        by_contra h
        exact hd (supp_bound q hq.2.1 d h)
      rw [hp0, hq0]

theorem exists_point (n m H : ℕ) : ∃ x : Fin n → ℤ, ∀ p : MvPolynomial (Fin n) ℤ,
    OMA.S_mo_326427.Admissible m H p → MvPolynomial.eval x p ≠ 0 := by
  classical
  have hfin := fin_adm n m H
  have hQ0 : (∏ p ∈ hfin.toFinset, p) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact ((hfin.mem_toFinset).1 hp).1
  have hex : ∃ x : Fin n → ℤ, MvPolynomial.eval x (∏ p ∈ hfin.toFinset, p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQ0 (MvPolynomial.funext (fun x => by simpa using hcon x))
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, fun p hp h0 => hx ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero ((hfin.mem_toFinset).2 hp) h0

theorem eval_cast (n : ℕ) (x : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ) :
    p.eval₂ (Int.castRingHom ℂ) (fun i => (x i : ℂ)) = ((MvPolynomial.eval x p : ℤ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    exact eq_intCast (Int.castRingHom ℂ) a
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end OMA.Aux326427

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  classical
  intro n m H hH
  have h1mem : ∀ a : Fin n → ℂ, (1 : ℝ) ∈ OMA.S_mo_326427.Values m H a := by
    intro a
    refine ⟨1, ⟨one_ne_zero, by simp, fun d => ?_⟩, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs
    · simpa using hH
    · simp
  constructor
  · obtain ⟨x, hx⟩ := OMA.Aux326427.exists_point n m H
    refine ⟨fun i => (x i : ℂ), h1mem _, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    rw [OMA.Aux326427.eval_cast]
    have hne := hx p hp
    have h1 : (1 : ℤ) ≤ |MvPolynomial.eval x p| := Int.one_le_abs hne
    rw [Complex.norm_intCast]
    exact_mod_cast h1
  · rintro v ⟨a, hv⟩
    exact hv.2 (h1mem a)
