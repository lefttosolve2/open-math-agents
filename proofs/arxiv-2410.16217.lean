import OMAStatements.S_arxiv_2410_16217
import Mathlib

theorem OMA.foldr_apply_basis {n : ℕ} (x : Module.End ℂ (Fin n → ℂ)) (eig : Fin n → ℂ)
    (v : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (hx : ∀ j, x (v j) = eig j • v j)
    (l : List (Fin n)) (j : Fin n) :
    (l.foldr (fun i M => (x - eig i • LinearMap.id).comp M)
      (LinearMap.id : Module.End ℂ (Fin n → ℂ))) (v j)
      = (l.map (fun i => eig j - eig i)).prod • v j := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, ih, List.map_cons, List.prod_cons]
    rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hx j,
      ← sub_smul, smul_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_16217.main := by
  intro n x eig v hinj hx S T
  have hA := OMA.foldr_apply_basis x eig v hx
  have key : ∀ s : Fin n, ∀ z ∈ OMA.S_arxiv_2410_16217.eigenflag v s,
      ∃ c : ℂ, OMA.S_arxiv_2410_16217.flagEndomorphism x eig s z = c • v s := by
    intro s z hz
    unfold OMA.S_arxiv_2410_16217.eigenflag at hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      unfold OMA.S_arxiv_2410_16217.flagEndomorphism
      rw [hA]
      rcases lt_or_eq_of_le (show j ≤ s from hj) with h | h
      · refine ⟨0, ?_⟩
        rw [zero_smul]
        have h0 : ((List.filter (fun i => decide (i < s)) (List.finRange n)).map
            (fun i => eig j - eig i)).prod = 0 := by
          apply List.prod_eq_zero
          rw [List.mem_map]
          exact ⟨j, by simp [h], sub_self _⟩
        rw [h0, zero_smul]
      · subst h
        exact ⟨_, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨c1, h1⟩ := iha
      obtain ⟨c2, h2⟩ := ihb
      exact ⟨c1 + c2, by rw [map_add, h1, h2, add_smul]⟩
    | smul a y _ ih =>
      obtain ⟨c, h⟩ := ih
      exact ⟨a * c, by rw [map_smul, h, smul_smul]⟩
  constructor
  · intro h s hs t ht
    have h1 := h s hs t ht (v s) (Submodule.subset_span ⟨s, le_refl s, rfl⟩)
    unfold OMA.S_arxiv_2410_16217.flagEndomorphism at h1
    rw [hA, Pi.smul_apply, smul_eq_mul] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exfalso
      revert h2
      apply List.prod_ne_zero
      rw [List.mem_map]
      rintro ⟨i, hi, h0⟩
      rw [List.mem_filter] at hi
      have hlt : i < s := by simpa using hi.2
      exact hlt.ne' (hinj (sub_eq_zero.mp h0))
    · exact h2
  · intro h s hs t ht z hz
    obtain ⟨c, hc⟩ := key s z hz
    rw [hc, Pi.smul_apply, smul_eq_mul, h s hs t ht, mul_zero]
