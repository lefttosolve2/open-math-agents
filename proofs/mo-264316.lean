import OMAStatements.S_mo_264316

-- Problem: 3264 rational conics
-- Upstream: formal-conjectures statements/mo-264316.lean:0 (declaration OMA.S_mo_264316.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_264316

private lemma map_eval_eq_eval₂ {F K σ : Type*} [CommSemiring F] [CommSemiring K]
    (φ : F →+* K) (x : σ → F) (p : MvPolynomial σ F) :
    φ (MvPolynomial.eval x p) = MvPolynomial.eval₂ φ (fun i => φ (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p i ih => simp [map_mul, ih]

theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  classical
  intro F _ _ _ K D hD hgen
  have hex : ∃ x : Fin 5 × Fin 6 → F, MvPolynomial.eval x D ≠ 0 := by
    by_contra hall
    apply hD
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    by_contra hne
    exact hall ⟨x, hne⟩
  obtain ⟨x, hx⟩ := hex
  let v : Fin 5 → C F := fun j i => x (j, i)
  have hval : MvPolynomial.eval₂ (algebraMap F K) (fun z => algebraMap F K (v z.1 z.2)) D ≠ 0 := by
    have heq := map_eval_eq_eval₂ (algebraMap F K) x D
    have hfun : (fun z : Fin 5 × Fin 6 => algebraMap F K (v z.1 z.2)) =
        (fun z : Fin 5 × Fin 6 => algebraMap F K (x z)) := rfl
    rw [hfun, ← heq]
    exact (map_ne_zero (algebraMap F K)).mpr hx
  obtain ⟨s, p, hconf⟩ := hgen (fun j i => algebraMap F K (v j i)) hval
  let S : Set K := Set.range (fun z : Fin 3264 × Fin 6 => s z.1 z.2) ∪
    Set.range (fun z : Fin 3264 × Fin 5 × Fin 3 => p z.1 z.2.1 z.2.2)
  have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  haveI : Finite S := hSfin.to_subtype
  let L : IntermediateField F K := IntermediateField.adjoin F S
  have hfin : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => Algebra.IsIntegral.isIntegral y)
  let sL : Fin 3264 → C L := fun j i =>
    ⟨s j i, IntermediateField.subset_adjoin F S (Or.inl ⟨(j, i), rfl⟩)⟩
  let pL : Fin 3264 → Fin 5 → P L := fun j l i =>
    ⟨p j l i, IntermediateField.subset_adjoin F S (Or.inr ⟨(j, l, i), rfl⟩)⟩
  exact ⟨v, L, hfin, sL, pL, hconf⟩
