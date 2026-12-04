import OMAStatements.S_mo_352521
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352521.main := by
  intro V _ _ G _ hcard hex
  obtain ⟨v, hv⟩ := hex
  have hvis : ∀ w, ¬ G.Adj v w := (G.degree_eq_zero v).mp hv
  intro hc
  have heq : ∀ w : V, w = v := by
    intro w
    by_contra hn
    have hr : G.Reachable v w := @hc.preconnected v w
    rcases hr with ⟨p⟩
    have hnil : ¬ p.Nil := by
      intro hp
      have he : v = w := by
        grind
      exact hn he.symm
    exact hvis p.snd (p.adj_snd hnil)
  have hcardone : Fintype.card V = 1 := by
    classical
    exact Fintype.card_eq_one_iff.mpr ⟨v, heq⟩
  omega
