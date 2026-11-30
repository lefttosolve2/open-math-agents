import OMAStatements.S_mo_116110
import Mathlib

/-!
Proof for MathOverflow question 116110 (https://mathoverflow.net/questions/116110):
the six-vertex wheel, the wheel with one spoke removed, and the wheel with two
neighbouring spokes removed all have the same Shannon capacity as the five-cycle.

Idea: if `f : V → W` sends every pair of distinct non-adjacent vertices of `G` to a pair
of distinct non-adjacent vertices of `H`, then applying `f` coordinatewise sends an
independent set of the `k`-th strong power of `G` injectively onto an independent set of
the `k`-th strong power of `H`, so the independence numbers compare. The rim inclusion
gives one direction; sending the hub to a rim vertex that is distinct from and
non-adjacent to every rim vertex whose spoke was removed gives the other. Hence the
independence numbers of all strong powers agree, and so do the capacities.

AI-assisted (Claude). Credit @timlantin.
-/

namespace OMA.P116110

open SimpleGraph OMA.S_mo_116110

/-- A map preserving "distinct and non-adjacent" compares independence numbers of
strong powers. -/
theorem indepNum_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ H.Adj (f u) (f v)) (k : ℕ) :
    (strongPower G k).indepNum ≤ (strongPower H k).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (strongPower G k).exists_isNIndepSet_indepNum
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (fun i => f (x i)) ≠ (fun i => f (y i)) ∧
        ¬ (strongPower H k).Adj (fun i => f (x i)) (fun i => f (y i)) := by
    intro x hx y hy hxy
    have hna : ¬ (strongPower G k).Adj x y := hs.1 hx hy hxy
    have : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
      by_contra hcon
      apply hna
      refine ⟨hxy, fun i => ?_⟩
      by_contra hi
      exact hcon ⟨i, fun h => hi (Or.inl h), fun h => hi (Or.inr h)⟩
    obtain ⟨i, hi1, hi2⟩ := this
    obtain ⟨h1, h2⟩ := hf _ _ hi1 hi2
    refine ⟨fun h => h1 (congrFun h i), fun h => ?_⟩
    rcases h.2 i with h3 | h3
    · exact h1 h3
    · exact h2 h3
  have hinj : Set.InjOn (fun (x : Fin k → V) => (fun i => f (x i))) (s : Set (Fin k → V)) := by
    intro x hx y hy hxy
    by_contra hne
    exact (key x hx y hy hne).1 hxy
  have hind : (strongPower H k).IsIndepSet
      ((s.image (fun (x : Fin k → V) => (fun i => f (x i))) : Finset (Fin k → W)) :
        Set (Fin k → W)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_image] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    exact (key x hx y hy hxy).2
  have hcard := hind.card_le_indepNum
  rw [Finset.card_image_of_injOn hinj, hs.2] at hcard
  exact hcard

/-- The rim inclusion. -/
theorem cycle_le (R : Finset (Fin 5)) (k : ℕ) :
    (strongPower (cycleGraph 5) k).indepNum ≤ (strongPower (wheel R) k).indepNum := by
  refine indepNum_le _ _ (fun i => some i) ?_ k
  intro u v huv hna
  exact ⟨fun h => huv (Option.some.inj h), hna⟩

/-- Collapsing the hub onto a suitable rim vertex `c`. -/
theorem wheel_le (R : Finset (Fin 5)) (c : Fin 5)
    (hc : ∀ i ∈ R, c ≠ i ∧ ¬ (cycleGraph 5).Adj c i) (k : ℕ) :
    (strongPower (wheel R) k).indepNum ≤ (strongPower (cycleGraph 5) k).indepNum := by
  refine indepNum_le _ _ (fun o => o.elim c id) ?_ k
  intro u v huv hna
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some i =>
      have hi : i ∈ R := by
        by_contra h
        exact hna h
      exact hc i hi
  | some i =>
    cases v with
    | none =>
      have hi : i ∈ R := by
        by_contra h
        exact hna h
      exact ⟨fun h => (hc i hi).1 h.symm, fun h => (hc i hi).2 h.symm⟩
    | some j =>
      exact ⟨fun h => huv (congrArg some h), hna⟩

theorem cap_eq (R : Finset (Fin 5)) (c : Fin 5)
    (hc : ∀ i ∈ R, c ≠ i ∧ ¬ (cycleGraph 5).Adj c i) :
    shannonCapacity (wheel R) = shannonCapacity (cycleGraph 5) := by
  have h : ∀ k, (strongPower (wheel R) k).indepNum = (strongPower (cycleGraph 5) k).indepNum :=
    fun k => le_antisymm (wheel_le R c hc k) (cycle_le R k)
  unfold shannonCapacity
  simp only [h]

end OMA.P116110

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  refine ⟨OMA.P116110.cap_eq ∅ 0 ?_, OMA.P116110.cap_eq {0} 2 ?_, OMA.P116110.cap_eq {0, 1} 3 ?_⟩
  · intro i hi
    simp at hi
  · intro i hi
    simp only [Finset.mem_singleton] at hi
    subst hi
    simp only [SimpleGraph.cycleGraph_adj]
    decide
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> (simp only [SimpleGraph.cycleGraph_adj]; decide)
