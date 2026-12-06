import OMAStatements.S_arxiv_2410_16217
import Mathlib

/-!
# Zero locus of the eigenflag section (arXiv:2410.16217)

Proves by induction on the list of indices `< s` that `flagEndomorphism x eig s (v j)`
equals `(∏_{i < s} (eig j - eig i)) • v j`, which vanishes for `j < s` and is a nonzero
scalar multiple of `v s` for `j = s` by injectivity of `eig`.
-/

private lemma foldr_apply {n : ℕ} (x : Module.End ℂ (OMA.S_arxiv_2410_16217.Space n))
    (eig : Fin n → ℂ) (v : Module.Basis (Fin n) ℂ (OMA.S_arxiv_2410_16217.Space n))
    (hx : ∀ j, x (v j) = eig j • v j) (L : List (Fin n)) (j : Fin n) :
    (L.foldr (fun i M => (x - eig i • LinearMap.id).comp M) LinearMap.id) (v j) =
      (L.map (fun i => eig j - eig i)).prod • v j := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, LinearMap.comp_apply, ih, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hx j, ← sub_smul, smul_smul]
    congr 1
    exact mul_comm _ _

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v heig hx S T
  have hflag : ∀ s j : Fin n, OMA.S_arxiv_2410_16217.flagEndomorphism x eig s (v j) =
      (((List.finRange n).filter (fun i => i < s)).map (fun i => eig j - eig i)).prod • v j :=
    fun s j => foldr_apply x eig v hx ((List.finRange n).filter (fun i => i < s)) j
  have hlt : ∀ s j : Fin n, j < s →
      OMA.S_arxiv_2410_16217.flagEndomorphism x eig s (v j) = 0 := by
    intro s j hjs
    rw [hflag]
    have hmem : (0 : ℂ) ∈ ((List.finRange n).filter (fun i => i < s)).map
        (fun i => eig j - eig i) := by
      refine List.mem_map.mpr ⟨j, ?_, sub_self (eig j)⟩
      simp [List.mem_finRange, hjs]
    rw [List.prod_eq_zero hmem, zero_smul]
  have hne : ∀ s : Fin n,
      (((List.finRange n).filter (fun i => i < s)).map (fun i => eig s - eig i)).prod ≠ 0 := by
    intro s
    refine List.prod_ne_zero ?_
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.mem_map.mp hmem
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hi
    exact hi.ne (heig (sub_eq_zero.mp heq).symm)
  constructor
  · intro h s hs t ht
    have hmem : v s ∈ OMA.S_arxiv_2410_16217.eigenflag v s :=
      Submodule.subset_span ⟨s, Set.mem_ofPred.mpr le_rfl, rfl⟩
    have hz := h s hs t ht (v s) hmem
    rw [hflag s s] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hne s)
  · intro h s hs t ht z hz
    dsimp [OMA.S_arxiv_2410_16217.eigenflag] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, hj, rfl⟩ := hw
      rcases lt_or_eq_of_le (Set.mem_ofPred.mp hj) with hjs | hjeq
      · simp [hlt s j hjs]
      · rw [hjeq, hflag s s, Pi.smul_apply, smul_eq_mul, h s hs t ht, mul_zero]
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1, ih2]
    | smul a _ _ ih => simp [map_smul, ih]
