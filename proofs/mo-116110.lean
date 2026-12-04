import OMAStatements.S_mo_116110
import Mathlib

open SimpleGraph OMA.S_mo_116110

theorem OMA.indep_le {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : W → V)
    (hf : ∀ a b, a ≠ b → ¬ H.Adj a b → f a ≠ f b ∧ ¬ G.Adj (f a) (f b)) (k : ℕ) :
    (strongPower H k).indepNum ≤ (strongPower G k).indepNum := by
  obtain ⟨s, hs⟩ := (strongPower H k).exists_isNIndepSet_indepNum
  have key : ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      ∃ i, f (x i) ≠ f (y i) ∧ ¬ G.Adj (f (x i)) (f (y i)) := by
    intro x hx y hy hxy
    have h := hs.isIndepSet hx hy hxy
    simp only [strongPower, not_and, not_forall, not_or] at h
    obtain ⟨i, h1, h2⟩ := h hxy
    exact ⟨i, hf _ _ h1 h2⟩
  have hinj : Set.InjOn (fun x : Fin k → W => fun i => f (x i)) (s : Set (Fin k → W)) := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨i, h1, _⟩ := key x hx y hy hne
    exact h1 (congrFun hxy i)
  have hind : (strongPower G k).IsIndepSet
      ((s.image (fun x : Fin k → W => fun i => f (x i)) : Finset (Fin k → V)) : Set (Fin k → V)) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    have hxy : x ≠ y := by rintro rfl; exact hab rfl
    obtain ⟨i, h1, h2⟩ := key x hx y hy hxy
    rintro ⟨_, h⟩
    rcases h i with h | h
    · exact h1 h
    · exact h2 h
  have := hind.card_le_indepNum
  rw [Finset.card_image_of_injOn hinj, hs.card_eq] at this
  exact this

theorem OMA.cap_eq (R : Finset (Fin 5)) (x : Fin 5)
    (hx : ∀ r ∈ R, x ≠ r ∧ ¬ (cycleGraph 5).Adj x r) :
    shannonCapacity (wheel R) = shannonCapacity (cycleGraph 5) := by
  unfold shannonCapacity
  congr 1
  funext n
  congr 2
  apply le_antisymm
  · apply OMA.indep_le (cycleGraph 5) (wheel R) (fun o => o.elim x id)
    intro a b hab hadj
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j =>
        have hj : j ∈ R := by
          by_contra hj; exact hadj hj
        exact hx j hj
    | some i =>
      cases b with
      | none =>
        have hi : i ∈ R := by
          by_contra hi; exact hadj hi
        obtain ⟨h1, h2⟩ := hx i hi
        exact ⟨Ne.symm h1, fun h => h2 h.symm⟩
      | some j =>
        refine ⟨fun h => hab (by simp only [Option.elim, id] at h; rw [h]), ?_⟩
        exact hadj
  · apply OMA.indep_le (wheel R) (cycleGraph 5) some
    intro a b hab hadj
    exact ⟨fun h => hab (Option.some_injective _ h), hadj⟩

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  refine ⟨OMA.cap_eq ∅ 0 (by simp), OMA.cap_eq {0} 2 (by decide), OMA.cap_eq {0, 1} 3 (by decide)⟩
