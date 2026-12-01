import OMAStatements.S_oeis_a236691

-- Problem: A236691: Number of totally symmetric solid partitions which fit in an n X n X n X n box.
-- Upstream: formal-conjectures statements/oeis-a236691.lean:0 (declaration OMA.S_oeis_a236691.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
`a 0 = 1` and `a 1 = 2` are direct finite checks. For `a 2`: in `{0,1}^4`, write `wt x` for the
number of coordinates equal to `1`. A down-closed, `S₄`-symmetric set `S` is exactly the level set
`{x | wt x < j}` with `j = 1 + max_{x ∈ S} wt x` (or `j = 0` if `S = ∅`): if `wt y ≤ wt x` with
`x ∈ S`, some permutation `σ` puts the ones of `y` inside the ones of `x`, so `y ≤ x ∘ σ ∈ S`.
Conversely every level set is down-closed and symmetric. The six level sets `j = 0, …, 5` are
distinct, so `a 2 = 6`.
-/

namespace OMA.A236691Proof

/-- Number of coordinates equal to `1`. -/
def wt (x : Fin 4 → Fin 2) : ℕ := (Finset.univ.filter (fun i => x i = 1)).card

/-- The level sets. -/
def level (j : Fin 6) : Finset (Fin 4 → Fin 2) := Finset.univ.filter (fun x => wt x < j.val)

theorem perm_dom : ∀ x y : Fin 4 → Fin 2, wt y ≤ wt x →
    ∃ σ : Equiv.Perm (Fin 4), ∀ i, y i ≤ x (σ i) := by
  decide +kernel

theorem wt_mono : ∀ x y : Fin 4 → Fin 2, (∀ i, y i ≤ x i) → wt y ≤ wt x := by
  decide +kernel

theorem wt_perm : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → Fin 2),
    wt (fun i => x (σ i)) = wt x := by
  decide +kernel

theorem wt_le : ∀ x : Fin 4 → Fin 2, wt x ≤ 4 := by
  decide +kernel

theorem level_inj : Function.Injective level := by
  decide +kernel

end OMA.A236691Proof

open OMA.A236691Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a236691.main := by
  refine ⟨by decide, by decide +kernel, ?_⟩
  unfold OMA.S_oeis_a236691.a
  have hset : (Finset.univ.filter (fun S : Finset (Fin 4 → Fin 2) =>
      (∀ x ∈ S, ∀ y : Fin 4 → Fin 2, (∀ i, y i ≤ x i) → y ∈ S) ∧
      (∀ σ : Equiv.Perm (Fin 4), ∀ x ∈ S, (fun i => x (σ i)) ∈ S))) =
      Finset.univ.image level := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hdown, hsym⟩
      by_cases hS : S = ∅
      · refine ⟨0, ?_⟩
        rw [hS]
        ext x
        simp [level]
      · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hS
        obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup S hne wt
        refine ⟨⟨S.sup wt + 1, by have := wt_le x₀; omega⟩, ?_⟩
        ext y
        simp only [level, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hy
          have hle : wt y ≤ wt x₀ := by rw [← hmax]; omega
          obtain ⟨σ, hσ⟩ := perm_dom x₀ y hle
          exact hdown _ (hsym σ x₀ hx₀) y hσ
        · intro hy
          exact Nat.lt_succ_of_le (Finset.le_sup (f := wt) hy)
    · rintro ⟨j, rfl⟩
      refine ⟨fun x hx y hy => ?_, fun σ x hx => ?_⟩
      · simp only [level, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact lt_of_le_of_lt (wt_mono x y hy) hx
      · simp only [level, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [wt_perm]; exact hx
  rw [hset, Finset.card_image_of_injective _ level_inj]
  rfl
