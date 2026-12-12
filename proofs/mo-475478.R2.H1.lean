import OMAReductions.R_mo_475478_R2

-- Credit: @DoyeonKim3604
open MvPolynomial
open OMA.R_mo_475478_R2

theorem OMA.solution : OMA.R_mo_475478_R2.H1 := by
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
