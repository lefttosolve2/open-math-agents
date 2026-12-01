import OMAStatements.S_arxiv_2212_06563

open OMA.S_arxiv_2212_06563

namespace OMA.X_arxiv_2212_06563

private def C : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun u v : Fin 5 => (u.val + 1) % 5 = v.val

private instance : DecidableRel C.Adj := by unfold C; infer_instance

private lemma mad : MadLt C (4 * (4 : ℚ) / (4 + 2)) := by
  have hc : ∀ S : Finset (Fin 5), ((S ×ˢ S).filter fun p => C.Adj p.1 p.2).card ≤
      2 * S.card := by decide
  intro S hS
  unfold avgDegOn
  have hs : (0 : ℚ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  apply (div_lt_iff₀ hs).mpr
  have h : (((S ×ˢ S).filter fun p => C.Adj p.1 p.2).card : ℚ) ≤ 2 * (S.card : ℚ) := by
    exact_mod_cast hc S
  nlinarith

private lemma neighbor_pair (u v : Fin 5) (hne : u ≠ v) :
    C.Adj u v ∨ ∃ w : Fin 5, C.Adj w u ∧ C.Adj w v ∧ ∀ z, C.Adj w z → z = u ∨ z = v := by
  revert u v
  decide

end OMA.X_arxiv_2212_06563

open OMA.X_arxiv_2212_06563

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro h
  obtain ⟨f, hproper, hodd⟩ := h (Fin 5) C mad
  have hi : Function.Injective f := by
    intro u v huv
    by_contra hn
    rcases neighbor_pair u v hn with h | ⟨w, hw, hw', hall⟩
    · exact hproper u v h huv
    obtain ⟨a, ha⟩ := hodd w ⟨u, hw⟩
    let s := Finset.univ.filter fun z => C.Adj w z ∧ f z = a
    change Odd s.card at ha
    by_cases hu : f u = a
    · have hs : s = {u, v} := by
        ext z
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun hz => hall z hz.1, fun hz => by
          rcases hz with rfl | rfl
          · exact ⟨hw, hu⟩
          · exact ⟨hw', huv.symm.trans hu⟩⟩
      rw [hs, Finset.card_pair hn] at ha
      norm_num at ha
    · have hs : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hz' : C.Adj w z ∧ f z = a := (Finset.mem_filter.mp hz).2
        rcases hall z hz'.1 with rfl | rfl
        · exact hu hz'.2
        · exact hu (huv.trans hz'.2)
      rw [hs, Finset.card_empty] at ha
      norm_num at ha
  have hh := Fintype.card_le_of_injective f hi
  simp at hh
