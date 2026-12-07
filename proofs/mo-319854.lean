import OMAStatements.S_mo_319854

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  intro R _ ⟨P, hproj, hsep, hcomm⟩
  let I : Ideal R := ⨆ (f : P →ₗ[R] R), LinearMap.range f
  have hI_top : I = ⊤ := by
    by_contra hne
    let Q : ModuleCat R := ModuleCat.of R (R ⧸ I)
    let q : ModuleCat.of R R ⟶ Q := ModuleCat.ofHom I.mkQ
    have hq_ne : q ≠ 0 := by
      intro h0
      have h1 : I.mkQ 1 = 0 := by
        have := congrArg (fun φ : ModuleCat.of R R ⟶ Q => φ 1) h0
        exact this
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact hne ((Ideal.eq_top_iff_one I).mpr h1)
    have hcomp : ∀ h : P ⟶ ModuleCat.of R R, h ≫ q = 0 := by
      intro h
      ext x
      change I.mkQ (h.hom x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_iSup_of_mem h.hom ⟨x, rfl⟩
    exact hq_ne (hsep q 0 fun G hG h => by
      cases hG
      rw [hcomp h, Limits.comp_zero])
  have h1mem : (1 : R) ∈ I := hI_top ▸ Submodule.mem_top
  have hmem_span : (1 : R) ∈ Submodule.span R (⋃ (f : P →ₗ[R] R), (LinearMap.range f : Set R)) := by
    have heq : I = Submodule.span R (⋃ (f : P →ₗ[R] R), (LinearMap.range f : Set R)) := by
      simp [I, Submodule.span_iUnion]
    rwa [← heq]
  rw [Submodule.mem_span_iff_exists_finset_subset] at hmem_span
  rcases hmem_span with ⟨c, s, hs, _, hsum⟩
  have hex : ∀ r : s, ∃ (f : P →ₗ[R] R) (x : P), f x = r.1 := by
    intro ⟨r, hr⟩
    rcases Set.mem_iUnion.mp (hs hr) with ⟨f, x, hx⟩
    exact ⟨f, x, hx⟩
  choose f x₀ hfx₀ using hex
  let x : s → P := fun r => c r.1 • x₀ r
  have hsum1 : ∑ r : s, f r (x r) = 1 := by
    have h1 : ∑ r : s, f r (x r) = ∑ r ∈ s, c r • r := by
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [x, map_smul, hfx₀ r]
    exact h1.trans hsum
  have hspan_top : Submodule.span R (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hkey : ∀ (i j : s),
        (f j (x j) * f i (x i)) • z = (f i (x j) * f j z) • x i := fun i j => by
      let α₁ : Module.End R P := LinearMap.smulRight (f i) z
      let α₂ : Module.End R P := LinearMap.smulRight (f j) (x i)
      have heq := congrArg (fun φ : Module.End R P => φ (x j)) (hcomm α₁ α₂)
      simpa [α₁, α₂, Module.End.mul_apply, mul_smul] using heq
    have hz : z = ∑ i : s, ∑ j : s, (f i (x j) * f j z) • x i := by
      calc z = (1 * 1 : R) • z := by simp
        _ = ((∑ j : s, f j (x j)) * (∑ i : s, f i (x i))) • z := by rw [hsum1]
        _ = (∑ i : s, ∑ j : s, f j (x j) * f i (x i)) • z := by
            rw [Finset.sum_mul_sum, Finset.sum_comm]
        _ = ∑ i : s, ∑ j : s, (f j (x j) * f i (x i)) • z := by
            simp_rw [Finset.sum_smul]
        _ = ∑ i : s, ∑ j : s, (f i (x j) * f j z) • x i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hkey i j
    rw [hz]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin : Module.Finite R P := by
    classical
    rw [Module.finite_def]
    refine ⟨Finset.univ.image x, ?_⟩
    simpa [Finset.coe_image] using hspan_top
  exact ⟨P, hfin, hproj, hsep, hcomm⟩
