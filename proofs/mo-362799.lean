import OMAStatements.S_mo_362799
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨?_, ?_, ?_⟩
  · let g : P → P → ℕ := fun i j => if i = j then 1 else 0
    refine ⟨g, top_unique ?_⟩
    intro a _
    have hs : (∑ i : P, a i • g i) = a := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [g]
      · intro i _ hij
        simp [g, hij]
      · simp
    rw [← hs]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    have hi : g i ∈ Set.range g := ⟨i, rfl⟩
    exact nsmul_mem (AddSubmonoid.subset_closure hi) (a i)
  · intro a b
    constructor
    · intro hab
      refine ⟨fun i => b i - a i, ?_⟩
      funext i
      have hi : a i ≤ b i := hab i
      change b i = a i + (b i - a i)
      omega
    · rintro ⟨c, rfl⟩ i
      change a i ≤ a i + c i
      omega
  · let f : P → P → ℕ := fun a i => if i ≤ a then 1 else 0
    have hf : ∀ {a b : P}, f a ≤ f b ↔ a ≤ b := by
      intro a b
      constructor
      · intro h
        by_contra hab
        simpa [f, hab] using h a
      · intro hab i
        by_cases hi : i ≤ a
        · simp [f, hi, hi.trans hab]
        · simp [f, hi]
    exact ⟨OrderEmbedding.ofMapLEIff f (fun _ _ => hf)⟩
