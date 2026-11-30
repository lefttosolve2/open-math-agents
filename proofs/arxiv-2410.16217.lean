import OMAStatements.S_arxiv_2410_16217
import Mathlib

open OMA.S_arxiv_2410_16217

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj heig S T
  have hfold : ∀ (L : List (Fin n)) (j : Fin n),
      (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) (v j) =
      (L.map fun i => eig j - eig i).prod • v j := by
    intro L j
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, LinearMap.comp_apply, ih,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, heig j]
      rw [← sub_smul, smul_smul, mul_comm]
  have hflag_eq : ∀ (s j : Fin n),
      flagEndomorphism x eig s (v j) =
      (((List.finRange n).filter (fun i => i < s)).map fun i => eig j - eig i).prod • v j :=
    fun s j => hfold _ j
  have hflag_lt : ∀ {s j : Fin n}, j < s → flagEndomorphism x eig s (v j) = 0 := by
    intro s j hjs
    rw [hflag_eq]
    have hmem : (0 : ℂ) ∈ ((List.finRange n).filter (fun i => i < s)).map fun i => eig j - eig i := by
      refine List.mem_map.mpr ⟨j, ?_, sub_self _⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjs⟩
    rw [List.prod_eq_zero hmem, zero_smul]
  have hprod_ne : ∀ (s : Fin n),
      (((List.finRange n).filter (fun i => i < s)).map fun i => eig s - eig i).prod ≠ 0 := by
    intro s
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨i, hi, hsub⟩ := List.mem_map.mp h0
    have hlt : i < s := of_decide_eq_true (List.mem_filter.mp hi).2
    have heq : eig s = eig i := sub_eq_zero.mp hsub
    exact ne_of_lt hlt (hinj heq).symm
  constructor
  · intro h s hs t ht
    have hmem : v s ∈ eigenflag v s :=
      Submodule.subset_span ⟨s, show s ≤ s from le_rfl, rfl⟩
    have hz := h s hs t ht (v s) hmem
    rw [hflag_eq, Pi.smul_apply, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hprod_ne s)
  · intro h s hs t ht z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨j, hjs, rfl⟩
      rcases lt_or_eq_of_le (show j ≤ s from hjs) with hlt | rfl
      · simp [hflag_lt hlt]
      · rw [hflag_eq, Pi.smul_apply, smul_eq_mul, h j hs t ht, mul_zero]
    · simp
    · intro a b _ _ ha hb
      simp [map_add, ha, hb]
    · intro c a _ ha
      simp [map_smul, ha]
