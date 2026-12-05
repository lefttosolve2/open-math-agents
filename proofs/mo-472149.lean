import OMAStatements.S_mo_472149
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  have key : ∀ a b c : Fin n, (M.map π.toEmbedding).Adj a b →
      (M.map π.toEmbedding).Adj a c → b = c := by
    intro a b c hab hac
    rw [SimpleGraph.map_adj] at hab hac
    obtain ⟨u, v, huv, hu, hv⟩ := hab
    obtain ⟨u', v', huv', hu', hv'⟩ := hac
    have huu : u = u' := by
      apply π.toEmbedding.injective
      rw [hu, hu']
    subst huu
    have hvv : v = v' := (hM u).unique huv huv'
    rw [← hv, ← hv', hvv]
  intro v c hc
  apply hc.snd_ne_penultimate
  exact key v _ _ (SimpleGraph.Walk.adj_snd hc.not_nil)
    (SimpleGraph.Walk.adj_penultimate hc.not_nil).symm
