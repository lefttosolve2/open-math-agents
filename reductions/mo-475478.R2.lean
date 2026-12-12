import OMAStatements.S_mo_475478

-- Credit: @DoyeonKim3604

open MvPolynomial

namespace OMA.R_mo_475478_R2

/-- The orbit sum has an integral elementary expansion in one alphabet. -/
def H1 : Prop := by
  classical
  exact ∀ (d : ℕ) (parts : Fin d → ℕ), (∑ i, parts i) = d →
    ∃ P : MvPolynomial (Fin d) ℤ,
      aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P =
        ∑ a ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ),
          monomial (Finsupp.equivFunOnFinite.symm a) 1

/-- Finite matrix question. Row type u has u i labeled rows of sum i+1.
M u a counts zero-one matrices with column sums a. Given any signed row
combination realizing one permutation orbit, show its paired counts are nonnegative. -/
def H2 : Prop := by
  classical
  exact ∀ (d : ℕ) (parts : Fin d → ℕ), (∑ i, parts i) = d →
    ∀ M : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) → ℤ,
    (∀ u a, M u a = ((Finset.univ.filter
      (fun f : (j : Σ i : Fin d, Fin (u i)) →
          ↥(Finset.powersetCard (j.1.val + 1) (Finset.univ : Finset (Fin d))) =>
        (∑ j, ∑ k ∈ (f j).1, Finsupp.single k 1) = a)).card : ℤ)) →
    ∀ (S : Finset (Fin d →₀ ℕ)) (c : (Fin d →₀ ℕ) → ℤ),
    (∀ a, (∑ u ∈ S, c u * M u a) =
      if Finsupp.equivFunOnFinite a ∈
        Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ) then 1 else 0) →
    ∀ a b, 0 ≤ ∑ u ∈ S, c u * (M u a * M u b)

/-- First step, via symmetry of the orbit sum and the fundamental theorem. -/
theorem orbit_expansion : H1 := by
  classical
  intro d parts _
  let S := Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ)
  let F : MvPolynomial (Fin d) ℤ :=
    ∑ a ∈ S, monomial (Finsupp.equivFunOnFinite.symm a) 1
  have hmem (a : Fin d → ℕ) (ha : a ∈ S) (e : Equiv.Perm (Fin d)) : a ∘ e ∈ S := by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨e.trans σ, Finset.mem_univ _, rfl⟩
  have hF : F.IsSymmetric := by
    intro e
    unfold F
    rw [map_sum]
    refine Finset.sum_bij (fun a _ => a ∘ e.symm) (fun a ha => hmem a ha e.symm) ?_ ?_ ?_
    · intro a ha b hb h
      funext i
      simpa using congrFun h (e i)
    · intro a ha
      exact ⟨a ∘ e, hmem a ha e, by ext i; simp⟩
    · intro a ha
      rw [rename_monomial]
      have h : Finsupp.mapDomain e (Finsupp.equivFunOnFinite.symm a) =
          Finsupp.equivFunOnFinite.symm (a ∘ e.symm) := by
        ext i
        obtain ⟨j, rfl⟩ := e.surjective i
        rw [Finsupp.mapDomain_apply e.injective]
        simp
      rw [h]
  obtain ⟨P, hP⟩ := (esymmAlgHom_fin_bijective ℤ d).2
    ⟨F, (mem_symmetricSubalgebra F).mpr hF⟩
  refine ⟨P, ?_⟩
  rw [← esymmAlgHom_apply, hP]

variable {d : ℕ}

theorem prod_cell {J : Type} (s : Finset J) (f : J → Fin d →₀ ℕ) :
    (∏ j ∈ s, monomial (f j) (1 : ℤ)) = monomial (∑ j ∈ s, f j) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, monomial_mul, one_mul]

theorem count_entry (u a : Fin d →₀ ℕ) :
    coeff a (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) =
      ((Finset.univ.filter (fun f : (j : Σ i : Fin d, Fin (u i)) →
          ↥(Finset.powersetCard (j.1.val + 1) (Finset.univ : Finset (Fin d))) =>
        (∑ j, ∑ k ∈ (f j).1, Finsupp.single k 1) = a)).card : ℤ) := by
  classical
  let J := Σ i : Fin d, Fin (u i)
  let T := fun j : J => Finset.powersetCard (j.1.val + 1) (Finset.univ : Finset (Fin d))
  let v := fun j : J => fun t : ↥(T j) => (∑ k ∈ t.1, Finsupp.single k (1 : ℕ))
  have hex : (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) =
      ∏ j : J, ∑ t : ↥(T j), monomial (v j t) 1 := by
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl ?_
    intro i hi
    have hr (l : Fin (u i)) : (∑ t : ↥(T ⟨i,l⟩), monomial (v ⟨i,l⟩ t) (1 : ℤ)) =
        esymm (Fin d) ℤ (i.val + 1) := by
      rw [esymm_eq_sum_monomial]
      exact (Finset.sum_subtype (T ⟨i,l⟩) (fun _ => Iff.rfl)
        (fun t => monomial (∑ k ∈ t, Finsupp.single k 1) (1 : ℤ))).symm
    simp only [hr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hex, Fintype.prod_sum, coeff_sum]
  simp only [prod_cell, coeff_monomial, Finset.sum_boole]
  rfl

theorem split_index (u v : Fin d →₀ ℕ) (w : (Bool × Fin d) →₀ ℕ) :
    Finsupp.mapDomain (Prod.mk false) u + Finsupp.mapDomain (Prod.mk true) v = w ↔
      u = Finsupp.equivFunOnFinite.symm (fun i => w (false, i)) ∧ v = Finsupp.equivFunOnFinite.symm (fun i => w (true, i)) := by
  have hi (b : Bool) : Function.Injective (Prod.mk b : Fin d → Bool × Fin d) :=
    fun _ _ h => congrArg Prod.snd h
  have h0 (i : Fin d) : (Finsupp.mapDomain (Prod.mk false) u +
      Finsupp.mapDomain (Prod.mk true) v) (false, i) = u i := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply (hi false),
      Finsupp.mapDomain_of_notMem_range v _ (by simp), add_zero]
  have h1 (i : Fin d) : (Finsupp.mapDomain (Prod.mk false) u +
      Finsupp.mapDomain (Prod.mk true) v) (true, i) = v i := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply (hi true),
      Finsupp.mapDomain_of_notMem_range u _ (by simp), zero_add]
  constructor
  · rintro rfl
    exact ⟨Finsupp.ext (fun i => (h0 i).symm), Finsupp.ext (fun i => (h1 i).symm)⟩
  · rintro ⟨rfl, rfl⟩
    ext ⟨b, i⟩
    cases b
    · exact h0 i
    · exact h1 i

theorem coeff_external (P Q : MvPolynomial (Fin d) ℤ) (w : (Bool × Fin d) →₀ ℕ) :
    coeff w (rename (Prod.mk false) P * rename (Prod.mk true) Q) =
      coeff (Finsupp.equivFunOnFinite.symm (fun i => w (false, i))) P * coeff (Finsupp.equivFunOnFinite.symm (fun i => w (true, i))) Q := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, coeff_add, hp, hq]
  | monomial u r =>
    induction Q using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, coeff_add, hp, hq]
    | monomial v s =>
      simp only [rename_monomial, monomial_mul, coeff_monomial, split_index]
      split_ifs <;> simp_all

theorem orbit_coeff (parts : Fin d → ℕ) (a : Fin d →₀ ℕ) :
    coeff a (∑ t ∈ Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ),
        monomial (Finsupp.equivFunOnFinite.symm t) (1 : ℤ)) =
      if Finsupp.equivFunOnFinite a ∈
        Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ) then 1 else 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial, Equiv.symm_apply_eq]
  exact Finset.sum_ite_eq' _ _ (fun _ => (1 : ℤ))

theorem coeff_one_alphabet (P : MvPolynomial (Fin d) ℤ) (a : Fin d →₀ ℕ) :
    coeff a (aeval (fun i : Fin d => esymm (Fin d) ℤ (i.val + 1)) P) =
      ∑ u ∈ P.support, coeff u P *
        coeff a (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  simp only [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_pow]

theorem coeff_pair (P : MvPolynomial (Fin d) ℤ) (w : (Bool × Fin d) →₀ ℕ) :
    coeff w (aeval (fun i : Fin d =>
      rename (Prod.mk false) (esymm (Fin d) ℤ (i.val + 1)) *
      rename (Prod.mk true) (esymm (Fin d) ℤ (i.val + 1))) P) =
    ∑ u ∈ P.support, coeff u P *
      (coeff (Finsupp.equivFunOnFinite.symm (fun i => w (false, i)))
        (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) *
       coeff (Finsupp.equivFunOnFinite.symm (fun i => w (true, i)))
        (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i)) := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_pow]
  have hf : (∏ i : Fin d,
      (rename (Prod.mk false) (esymm (Fin d) ℤ (i.val + 1)) *
      rename (Prod.mk true) (esymm (Fin d) ℤ (i.val + 1))) ^ u i) =
      rename (Prod.mk false) (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) *
      rename (Prod.mk true) (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i) := by
    simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  rw [hf, coeff_external]

theorem main : H1 → H2 → type_of% @OMA.S_mo_475478.main := by
  classical
  intro h1 h2 d parts hsum
  obtain ⟨P, hP⟩ := h1 d parts hsum
  refine ⟨P, hP, ?_⟩
  let M := fun u a : Fin d →₀ ℕ =>
    coeff a (∏ i : Fin d, esymm (Fin d) ℤ (i.val + 1) ^ u i)
  have horbit : ∀ a, (∑ u ∈ P.support, coeff u P * M u a) =
      if Finsupp.equivFunOnFinite a ∈
        Finset.univ.image (fun σ : Equiv.Perm (Fin d) => parts ∘ σ) then 1 else 0 := by
    intro a
    exact (coeff_one_alphabet P a).symm.trans
      ((congrArg (coeff a) hP).trans (orbit_coeff parts a))
  intro w
  exact (coeff_pair P w).symm ▸ h2 d parts hsum M count_entry P.support
    (fun u => coeff u P) horbit
    (Finsupp.equivFunOnFinite.symm (fun i => w (false, i)))
    (Finsupp.equivFunOnFinite.symm (fun i => w (true, i)))

end OMA.R_mo_475478_R2
