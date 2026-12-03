import OMAStatements.S_arxiv_2607_22196

/-!
Proof of `OMA.S_arxiv_2607_22196.main`: recursively extract nonempty disjoint
blocks outside cumulative unions using a pigeonhole argument on `S.powerset`.
-/

open scoped Function

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_22196.main := by
  intro X F
  classical
  have hex : ∀ S : Finset X, ∃ k : ℕ, (F k \ S).Nonempty := by
    intro S
    by_contra h
    have hsub : ∀ k : ℕ, F k ⊆ S := fun k =>
      Finset.sdiff_eq_empty_iff_subset.mp
        (Finset.not_nonempty_iff_eq_empty.mp fun hne => h ⟨k, hne⟩)
    let m : ℕ := S.powerset.card + 1
    have himg : (Finset.range m).image F ⊆ S.powerset :=
      Finset.image_subset_iff.mpr fun k _ => Finset.mem_powerset.mpr (hsub k)
    have hcard : m ≤ S.powerset.card := by
      calc
        m = (Finset.range m).card := (Finset.card_range m).symm
        _ = ((Finset.range m).image F).card :=
          (Finset.card_image_of_injective _ F.injective).symm
        _ ≤ S.powerset.card := Finset.card_le_card himg
    omega
  let step : Finset X → ℕ := fun S => Classical.choose (hex S)
  have hstep : ∀ S : Finset X, (F (step S) \ S).Nonempty :=
    fun S => Classical.choose_spec (hex S)
  let U : ℕ → Finset X := Nat.rec ∅ (fun _ prev => prev ∪ F (step prev))
  let P : ℕ → Finset X := fun n => F (step (U n)) \ U n
  have hU_succ : ∀ n : ℕ, U (n + 1) = U n ∪ F (step (U n)) := fun _ => rfl
  have hU_mono : ∀ {a b : ℕ}, a ≤ b → U a ⊆ U b := by
    intro a b hab
    induction hab with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact Finset.Subset.trans ih (by rw [Nat.succ_eq_add_one, hU_succ]; exact Finset.subset_union_left)
  have hPU : ∀ {m n : ℕ}, m < n → P m ⊆ U n := by
    intro m n hmn
    have hm1 : P m ⊆ U (m + 1) := by
      intro x hx
      rw [hU_succ]
      exact Finset.mem_union_right _ (Finset.sdiff_subset hx)
    exact Finset.Subset.trans hm1 (hU_mono hmn)
  refine ⟨P, fun n => hstep (U n), ?_⟩
  intro i j hij
  rw [Function.onFun, Finset.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · intro x hxi hxj
    exact (Finset.mem_sdiff.mp hxj).2 (hPU hlt hxi)
  · intro x hxi hxj
    exact (Finset.mem_sdiff.mp hxi).2 (hPU hlt hxj)
