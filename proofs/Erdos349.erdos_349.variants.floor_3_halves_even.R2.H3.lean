import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2
import Mathlib

-- Credit: @wqty123

lemma infinite_nat_set_of_seed_step (s : Set ℕ) (h0 : ∃ p : ℕ, p ∈ s)
    (hstep : ∀ p : ℕ, p ∈ s → ∃ p' : ℕ, p' ∈ s ∧ p < p') : s.Infinite := by
  classical
  obtain ⟨p0, hp0⟩ := h0
  let next : {p : ℕ // p ∈ s} → {p : ℕ // p ∈ s} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hnext_gt (x : {p : ℕ // p ∈ s}) : x.1 < (next x).1 :=
    (Classical.choose_spec (hstep x.1 x.2)).2
  let x0 : {p : ℕ // p ∈ s} := ⟨p0, hp0⟩
  have hlower (n : ℕ) : p0 + n ≤ (next^[n] x0).1 := by
    induction n with
    | zero => simp [x0]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hg := hnext_gt (next^[n] x0)
      omega
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨(next^[a+1] x0).1, (next^[a+1] x0).2, ?_⟩
  have hl := hlower (a+1)
  omega


theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2.H3 := by
  intro h1 h2
  exact infinite_nat_set_of_seed_step _ h1 h2
