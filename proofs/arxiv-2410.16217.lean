import OMAStatements.S_arxiv_2410_16217
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hx S T
  have hfold : ∀ (L : List (Fin n)) (j : Fin n),
      (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id
        : Module.End ℂ (Fin n → ℂ)) (v j)
        = (L.map (fun i => eig j - eig i)).prod • v j := by
    intro L j
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.foldr_cons, LinearMap.comp_apply, ih, map_smul, LinearMap.sub_apply, hx j,
        LinearMap.smul_apply, LinearMap.id_apply, List.map_cons, List.prod_cons]
      module
  have hlt : ∀ s j : Fin n, j < s →
      OMA.S_arxiv_2410_16217.flagEndomorphism x eig s (v j) = 0 := by
    intro s j hj
    unfold OMA.S_arxiv_2410_16217.flagEndomorphism
    rw [hfold]
    have h0 : (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod
        = 0 := by
      apply List.prod_eq_zero
      rw [List.mem_map]
      exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hj⟩, sub_self _⟩
    rw [h0, zero_smul]
  have hs : ∀ s : Fin n, ∃ c : ℂ, c ≠ 0 ∧
      OMA.S_arxiv_2410_16217.flagEndomorphism x eig s (v s) = c • v s := by
    intro s
    refine ⟨(((List.finRange n).filter (fun i => i < s)).map (fun i => eig s - eig i)).prod,
      ?_, ?_⟩
    · apply List.prod_ne_zero
      rw [List.mem_map]
      rintro ⟨i, hi, h0⟩
      have hi' : i < s := by simpa using (List.mem_filter.mp hi).2
      exact hi'.ne (hinj (sub_eq_zero.mp h0)).symm
    · unfold OMA.S_arxiv_2410_16217.flagEndomorphism
      exact hfold _ s
  constructor
  · intro h s hs' t ht
    obtain ⟨c, hc, hcs⟩ := hs s
    have h1 := h s hs' t ht (v s) (Submodule.subset_span ⟨s, (show s ≤ s from le_rfl), rfl⟩)
    rw [hcs] at h1
    have h2 : c * v s t = 0 := h1
    exact (mul_eq_zero.mp h2).resolve_left hc
  · intro h s hs' t ht z hz
    unfold OMA.S_arxiv_2410_16217.eigenflag at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      have hj' : j ≤ s := hj
      rcases lt_or_eq_of_le hj' with hlt' | heq
      · rw [hlt s j hlt']
        rfl
      · subst heq
        obtain ⟨c, hc, hcs⟩ := hs j
        rw [hcs]
        show c * v j t = 0
        rw [h j hs' t ht, mul_zero]
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, Pi.add_apply, ha, hb, add_zero]
    | smul c a _ ha =>
      rw [map_smul, Pi.smul_apply, ha, smul_zero]
