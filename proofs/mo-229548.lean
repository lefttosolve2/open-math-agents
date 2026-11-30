import OMAStatements.S_mo_229548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_229548.main := by
  intro n c hc0 hc
  classical
  let L : Finset (Sum (Fin n) (Fin n)) :=
    (Finset.univ : Finset (Fin n)).image Sum.inl
  let R : Finset (Sum (Fin n) (Fin n)) :=
    (Finset.univ : Finset (Fin n)).image Sum.inr
  let S : Finset (Finset (Sum (Fin n) (Fin n))) := L.powerset ∪ R.powerset
  refine ⟨S, ?_, ?_⟩
  · intro A hA
    let P : Sum (Fin n) (Fin n) → Prop := fun x => ∃ i : Fin n, x = Sum.inl i
    let AL := A.filter P
    let AR := A.filter (fun x => ¬ P x)
    have hsum : AL.card + AR.card = A.card := by
      simpa [AL, AR] using A.card_filter_add_card_filter_not P
    have hALsub : AL ⊆ A := Finset.filter_subset _ _
    have hARsub : AR ⊆ A := Finset.filter_subset _ _
    have hALleft : AL ⊆ L := by
      intro x hx
      rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi⟩
      subst x
      simp [L]
    have hARright : AR ⊆ R := by
      intro x hx
      have hxnot := (Finset.mem_filter.mp hx).2
      cases x with
      | inl i => exact False.elim (hxnot ⟨i,rfl⟩)
      | inr i => simp [R]
    have hALmem : AL ∈ S := Finset.mem_union.mpr
      (Or.inl (Finset.mem_powerset.mpr hALleft))
    have hARmem : AR ∈ S := Finset.mem_union.mpr
      (Or.inr (Finset.mem_powerset.mpr hARright))
    have hApos : 0 < (A.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr hA)
    have hsmaller : c * (A.card : ℝ) < (1 / 2 : ℝ) * (A.card : ℝ) :=
      mul_lt_mul_of_pos_right hc hApos
    by_cases hle : AL.card ≤ AR.card
    · refine ⟨AR, hARmem, hARsub, ?_⟩
      have hn : A.card ≤ 2 * AR.card := by omega
      have hr : (A.card : ℝ) ≤ 2 * (AR.card : ℝ) := by exact_mod_cast hn
      linarith
    · refine ⟨AL, hALmem, hALsub, ?_⟩
      have hn : A.card ≤ 2 * AL.card := by omega
      have hr : (A.card : ℝ) ≤ 2 * (AL.card : ℝ) := by exact_mod_cast hn
      linarith
  · have hLcard : L.card = n := by
      dsimp [L]
      rw [Finset.card_image_of_injective (Finset.univ) (by
        intro a b h
        exact Sum.inl.inj h)]
      simp
    have hRcard : R.card = n := by
      dsimp [R]
      rw [Finset.card_image_of_injective (Finset.univ) (by
        intro a b h
        exact Sum.inr.inj h)]
      simp
    calc
      S.card ≤ L.powerset.card + R.powerset.card := Finset.card_union_le _ _
      _ = 2 ^ n + 2 ^ n := by simp [Finset.card_powerset, hLcard, hRcard]
      _ = 2 ^ (n + 1) := by rw [pow_succ]; omega
