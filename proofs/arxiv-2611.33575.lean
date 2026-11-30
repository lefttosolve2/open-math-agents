import OMAStatements.S_arxiv_2611_33575

namespace OMA.P_arxiv_2611_33575

open OMA.S_arxiv_2611_33575

private lemma pair_mask {V : Type} [DecidableEq V] (u v : V) (h : u ≠ v) :
    mask u v {u, v} = {s(u, v)} := by
  classical
  have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
  ext e
  simp [mask, hswap, h]
  aesop

private lemma empty_edges {V : Type} [DecidableEq V] (E : Finset (Sym2 V)) :
    (∀ e ∈ E, ¬ e.IsDiag) → ∃ k ≤ E.card, Empties k E := by
  induction E using Finset.eraseInduction with
  | H E ih =>
    intro hE
    by_cases hempty : E = ∅
    · subst E
      exact ⟨0, by simp, Empties.done⟩
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hp : ∃ u v : V, s(u, v) = e := Sym2.ind (fun u v => ⟨u, v, rfl⟩) e
      obtain ⟨u, v, rfl⟩ := hp
      have huv : u ≠ v := fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h)
      have hswap : s(v, u) = s(u, v) := Sym2.eq_swap
      have hadm : Admissible E u v {u, v} := by
        refine ⟨by simp, by simp, he, ?_⟩
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Or.inr (hswap.symm ▸ he)
        · exact Or.inl he
      have hreflect : reflectEdges E u v {u, v} = E.erase s(u, v) := by
        unfold reflectEdges
        rw [pair_mask u v huv, Finset.sdiff_singleton_eq_erase]
        ext e
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        grind
      obtain ⟨k, hk, hsteps⟩ := ih _ he (fun e hm => hE e (Finset.mem_of_mem_erase hm))
      have hcard : k + 1 ≤ E.card := Nat.succ_le_of_lt
        (hk.trans_lt (Finset.card_erase_lt_of_mem he))
      exact ⟨k + 1, hcard, Empties.step hadm (by rw [hreflect]; exact hsteps)⟩

end OMA.P_arxiv_2611_33575

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_33575.main := by
  intro V _ _ G _
  exact OMA.P_arxiv_2611_33575.empty_edges G.edgeFinset
    (fun _ he => G.not_isDiag_of_mem_edgeFinset he)