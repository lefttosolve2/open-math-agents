import OMAStatements.S_mo_179525
open OMA.S_mo_179525

theorem OMA.solution : type_of% @OMA.S_mo_179525.main := by
  intro X I _ S O D J c prod deriv mult hc recJ
  have add : ∀ n f g, Controlled O D n f → Controlled O D n g →
      Controlled O D n (f+g) := by
    intro n
    induction n with
    | zero => exact fun _ _ hf hg => O.add_mem hf hg
    | succ n ih =>
      intro f g hf hg
      rw [Controlled] at hf hg ⊢
      refine ⟨O.add_mem hf.1 hg.1, fun i => ?_⟩
      rw [map_add]
      exact ih _ _ (hf.2 i) (hg.2 i)
  have sm : ∀ n f g, f ∈ S → Controlled O D n g → Controlled O D n (f*g) := by
    intro n
    induction n with
    | zero => exact mult
    | succ n ih =>
      intro f g hf hg
      have drop : ∀ k a, Controlled O D (k+1) a → Controlled O D k a := by
        intro k
        induction k with
        | zero => exact fun _ h => h.1
        | succ k hk => exact fun _ h => ⟨h.1, fun i => hk _ (h.2 i)⟩
      refine ⟨mult _ _ hf hg.1, fun i => ?_⟩
      rw [prod]
      exact add _ _ _ (ih _ _ (deriv i _ hf) (drop n _ hg)) (ih _ _ hf (hg.2 i))
  refine ⟨⟨?_, ?_⟩, sm⟩
  · intro h n
    suffices ∀ l, Controlled O D n (J l) from this []
    induction n with
    | zero => exact h
    | succ n ih =>
      intro l
      refine ⟨h l, fun i => ?_⟩
      rw [recJ]
      exact add _ _ _ (ih _) (sm _ _ _ (hc i l) (ih l))
  · intro h l
    suffices ∀ n, Controlled O D n (J l) from this 0
    induction l with
    | nil => exact h
    | cons i l ih =>
      intro n
      have a : Controlled O D n (D i (J l)) := (ih (n+1)).2 i
      have b := add _ _ _ a (sm n _ _ (S.neg_mem (hc i l)) (ih n))
      rwa [recJ, neg_mul, add_assoc, add_neg_cancel, add_zero] at b
