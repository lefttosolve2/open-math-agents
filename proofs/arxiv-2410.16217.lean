import OMAStatements.S_arxiv_2410_16217

open OMA.S_arxiv_2410_16217

private lemma foldr_apply_eig {n : ℕ} (x : Module.End ℂ (Space n)) (eig : Fin n → ℂ)
    (v : Fin n → Space n) (hv : ∀ j, x (v j) = eig j • v j) (j : Fin n) :
    ∀ L : List (Fin n),
      (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) (v j) =
        (L.map (fun i => eig j - eig i)).prod • v j
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, LinearMap.comp_apply]
    rw [foldr_apply_eig x eig v hv j t]
    rw [map_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hv j]
    rw [← sub_smul, smul_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hv S T
  have hM_eig : ∀ s j : Fin n,
      flagEndomorphism x eig s (v j) =
        ((((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod) • v j :=
    fun s j => foldr_apply_eig x eig v hv j _
  have hM_lt : ∀ s j : Fin n, j < s → flagEndomorphism x eig s (v j) = 0 := by
    intro s j hjs
    rw [hM_eig s j]
    have hmem : (0 : ℂ) ∈ (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)) := by
      rw [List.mem_map]
      refine ⟨j, ?_, sub_self _⟩
      rw [List.mem_filter]
      exact ⟨List.mem_finRange j, decide_eq_true hjs⟩
    rw [List.prod_eq_zero hmem, zero_smul]
  have hM_diag_ne : ∀ s : Fin n,
      ((((List.finRange n).filter (fun i => i < s)).map (fun i => eig s - eig i)).prod) ≠ 0 := by
    intro s hprod
    have h0 : (0 : ℂ) ∈ (((List.finRange n).filter (fun i => i < s)).map (fun i => eig s - eig i)) :=
      List.prod_eq_zero_iff.mp hprod
    rw [List.mem_map] at h0
    rcases h0 with ⟨i, hi, heq⟩
    rw [List.mem_filter] at hi
    have hilt : i < s := of_decide_eq_true hi.2
    have hsi : s = i := hinj (sub_eq_zero.mp heq)
    exact ne_of_lt hilt hsi.symm
  constructor
  · intro hall s hs t ht
    have hv_mem : v s ∈ eigenflag v s :=
      Submodule.subset_span ⟨s, Set.mem_setOf_eq.mpr le_rfl, rfl⟩
    have h0 := hall s hs t ht (v s) hv_mem
    rw [hM_eig s s] at h0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hM_diag_ne s)
  · intro hall s hs t ht z hz
    have hspan : eigenflag v s ≤
        LinearMap.ker ((LinearMap.proj t).comp (flagEndomorphism x eig s)) := by
      unfold eigenflag
      rw [Submodule.span_le]
      rintro _ ⟨j, hjs, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
      rcases lt_or_eq_of_le (Set.mem_setOf_eq.mp hjs) with hlt | rfl
      · rw [hM_lt s j hlt]; rfl
      · rw [hM_eig j j]
        simp only [Pi.smul_apply, smul_eq_mul, hall j hs t ht, mul_zero]
    exact hspan hz
