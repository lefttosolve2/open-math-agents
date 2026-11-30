import OMAStatements.S_mo_302428

open scoped BigOperators Polynomial
open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma ker_factors_le (T : Module.End K V) (s : Multiset K)
    (hs : Squarefree (s.map (fun μ => X - C μ)).prod) :
    LinearMap.ker (aeval T (s.map (fun μ => X - C μ)).prod) ≤ ⨆ μ : K, T.eigenspace μ := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one]
    change LinearMap.ker (LinearMap.id : V →ₗ[K] V) ≤ _
    rw [LinearMap.ker_id]
    exact bot_le
  | cons μ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at hs ⊢
    obtain ⟨hcoprime, _, hs'⟩ := squarefree_mul_iff.mp hs
    rw [← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcoprime.isCoprime]
    apply sup_le _ (ih hs')
    have heq : LinearMap.ker (aeval T (X - C μ)) = T.eigenspace μ := by
      rw [Module.End.eigenspace_def]
      simp [Algebra.algebraMap_eq_smul_one]
    rw [heq]
    exact le_iSup _ μ

theorem OMA.solution : type_of% @OMA.S_mo_302428.main := by
  classical
  intro K V ι _ _ _ _ T b p hp hvec
  have annihilate (q : K[X]) : (∀ i, p i ∣ q) ↔ aeval T q = 0 := by
    constructor
    · intro h
      apply b.ext
      intro i
      simpa using (hvec i q).mp (h i)
    · intro h i
      exact (hvec i q).mpr (by rw [h]; rfl)
  have hmonic : (minpoly K T).Monic :=
    minpoly.monic ⟨∏ i, p i, monic_prod_of_monic _ _ (fun i _ => hp i),
      (annihilate _).mp (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i))⟩
  have hmin (i : ι) : p i ∣ minpoly K T :=
    (annihilate _).mpr (minpoly.aeval K T) i
  refine ⟨?_, ?_⟩
  · apply dvd_antisymm_of_normalize_eq hmonic.normalize_eq_self Finset.normalize_lcm
    · exact minpoly.dvd K T ((annihilate _).mp fun i => Finset.dvd_lcm (Finset.mem_univ i))
    · exact Finset.lcm_dvd fun i _ => hmin i
  · constructor
    · intro hspan i
      let s : Finset K := (minpoly K T).roots.toFinset
      let q : K[X] := ∏ μ ∈ s, (X - C μ)
      have hsep : q.Separable :=
        separable_prod_X_sub_C_iff'.mpr (fun x _ y _ h => h)
      have hq : aeval T q = 0 := by
        apply LinearMap.ker_eq_top.mp
        apply top_unique
        rw [← hspan]
        apply iSup_le
        intro μ v hv
        rw [LinearMap.mem_ker, Module.End.aeval_apply_of_mem_apply_eq_smul
          (Module.End.mem_eigenspace_iff.mp hv)]
        by_cases hv' : v = 0
        · simp [hv']
        · have hμ : μ ∈ s :=
            Multiset.mem_toFinset.mpr ((mem_roots hmonic.ne_zero).mpr
              (Module.End.isRoot_of_hasEigenvalue
                (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv'⟩)))
          have hroot : q.IsRoot μ := dvd_iff_isRoot.mp
            (Finset.dvd_prod_of_mem (fun ν => X - C ν) hμ)
          change q.eval μ = 0 at hroot
          rw [hroot, zero_smul]
      have hd := (annihilate q).mpr hq i
      exact ⟨(Splits.prod (fun μ _ => Splits.X_sub_C μ)).of_dvd hsep.ne_zero hd,
        hsep.squarefree.squarefree_of_dvd hd⟩
    · intro h
      apply top_unique
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro v ⟨i, rfl⟩
      obtain ⟨hsplit, hsf⟩ := h i
      have heq := hsplit.eq_prod_roots_of_monic (hp i)
      have hker : b i ∈ LinearMap.ker (aeval T (p i)) :=
        LinearMap.mem_ker.mpr ((hvec i (p i)).mp dvd_rfl)
      exact ker_factors_le T (p i).roots (heq ▸ hsf) (heq ▸ hker)
