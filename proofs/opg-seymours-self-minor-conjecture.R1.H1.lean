import OMAReductions.R_opg_seymours_self_minor_conjecture_R1
import Mathlib

/-!
# Case 1 of reduction R1 for Seymour's self-minor conjecture

Given countably many pairwise disjoint nonempty connected sets `C i`, pairwise joined by an
edge of `G`, the graph is a proper minor of itself. Two constructions cover the two shapes of
`G`:

* if `G` is complete, `B v = {sigma v}` for an injective non-surjective `sigma : V -> V` (built
  from a bijection `V ~= N`); a vertex outside the image of `sigma` is in no branch set;
* otherwise pick non-adjacent `u0, v0` and set `B v = C (f v)` for an injection `f : V -> N`.
  Branch sets are the connected `C i`, disjoint because `f` is injective, and adjacent because
  the `C i` are pairwise joined; properness is the third clause, the edge between `C (f u0)`
  and `C (f v0)` joining the branch sets of the non-adjacent pair `u0, v0`.
-/

open OMA.S_opg_seymours_self_minor_conjecture

namespace SelfMinorH1

theorem singleton_connected {V : Type*} (G : SimpleGraph V) (a : V) :
    (G.induce ({a} : Set V)).Connected := by
  haveI : Nonempty ↥({a} : Set V) := ⟨⟨a, rfl⟩⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  rw [Subsingleton.elim x y]

theorem solution : ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
    (∃ C : ℕ → Set V,
      (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      (∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y)) →
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  intro V _cV _iV G hC
  obtain ⟨C, hconn, hdisj, hadj⟩ := hC
  by_cases hcomp : ∀ u v : V, u ≠ v → G.Adj u v
  · have emb : Nonempty (V ↪ ℕ) := ⟨⟨_, (Countable.exists_injective_nat V).choose_spec⟩⟩
    obtain ⟨e⟩ : Nonempty (V ≃ ℕ) :=
      Function.Embedding.antisymm emb.some (Infinite.natEmbedding V)
    let σ : V → V := fun v => e.symm (e v + 1)
    have hσ : Function.Injective σ := by
      intro a b h
      have h' : e a + 1 = e b + 1 := e.symm.injective h
      exact e.injective (Nat.succ_injective h')
    refine ⟨fun v => ({σ v} : Set V), ?_, ?_⟩
    · refine ⟨fun v => singleton_connected G (σ v), ?_, ?_⟩
      · intro u v huv
        simp only [Set.disjoint_singleton_left, Set.mem_singleton_iff]
        exact fun h => huv (hσ h)
      · intro u v huv
        exact ⟨σ u, rfl, σ v, rfl, hcomp _ _ (hσ.ne (G.ne_of_adj huv))⟩
    · left
      refine ⟨e.symm 0, fun v hv => ?_⟩
      rw [Set.mem_singleton_iff] at hv
      have h2 : e (σ v) = e (e.symm 0) := by rw [hv]
      simp only [σ, e.apply_symm_apply] at h2
      exact Nat.succ_ne_zero _ h2
  · push_neg at hcomp
    obtain ⟨u₀, v₀, huv₀, hnonadj⟩ := hcomp
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat V
    refine ⟨fun v => C (f v), ?_, ?_⟩
    · refine ⟨fun v => (hconn (f v)).1, ?_, ?_⟩
      · intro u v huv
        exact hdisj (hf.ne huv)
      · intro u v huv
        exact hadj (f u) (f v) (hf.ne (G.ne_of_adj huv))
    · right; right
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj (f u₀) (f v₀) (hf.ne huv₀)
      exact ⟨u₀, v₀, x, y, huv₀, hnonadj, hx, hy, hxy⟩

end SelfMinorH1

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R1.H1 := SelfMinorH1.solution
