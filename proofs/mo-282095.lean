import OMAStatements.S_mo_282095

namespace OMA.S_mo_282095

lemma mex_ne_zero_iff (s : Finset ℕ) : mex s ≠ 0 ↔ 0 ∈ s := by
  unfold mex
  rw [Ne, Nat.find_eq_zero]
  simp

lemma win_iff {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n, ∀ s : Finset V, s.card = n → (Winning G s ↔ nimber G s ≠ 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rw [Winning, nimber, mex_ne_zero_iff]
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    have hlt : ∀ v : s, (afterMove G s v).card < s.card := fun v =>
      lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem v.property)
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h := ih _ (hs ▸ hlt v) _ rfl
      by_contra h'
      exact hv (h.2 h')
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h := ih _ (hs ▸ hlt v) _ rfl
      intro h'
      exact (h.1 h') hv

end OMA.S_mo_282095

open OMA.S_mo_282095 in
theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨?_, fun chosen => win_iff G _ _ rfl⟩
  intro chosen v _
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, forall_eq_or_imp, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h2, h4⟩, h3⟩
  · rintro ⟨⟨h1, h2, h4⟩, h3⟩
    exact ⟨⟨h1, h2⟩, h3, h4⟩
