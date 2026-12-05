import OMAStatements.S_mo_236501
import Mathlib

theorem OMAaux.count (R : OMA.S_mo_236501.Index → OMA.S_mo_236501.Index → Prop) [DecidableRel R] :
    OMA.S_mo_236501.idealCount R = (Finset.univ.filter (OMA.S_mo_236501.Ideal R)).card := by
  unfold OMA.S_mo_236501.idealCount OMA.S_mo_236501.ideals
  congr!

theorem OMAaux.key (R : OMA.S_mo_236501.W → OMA.S_mo_236501.W → Prop)
    (hR : OMA.S_mo_236501.Intrinsic R) :
    OMA.S_mo_236501.onIndices R = fun a b => a = b := by
  obtain ⟨hr, ht, ha, hcj⟩ := hR
  have hc : ∀ i : OMA.S_mo_236501.Index, OMA.S_mo_236501.conjugate (OMA.S_mo_236501.reflection i)
      = OMA.S_mo_236501.reflection (i + 1) := by decide +kernel
  have hm : ∀ i : OMA.S_mo_236501.Index, OMA.S_mo_236501.reflection i ∈ OMA.S_mo_236501.refls := by
    decide +kernel
  have hinj : ∀ i j : OMA.S_mo_236501.Index,
      OMA.S_mo_236501.reflection i = OMA.S_mo_236501.reflection j → i = j := by decide +kernel
  have h3 : ∀ i : OMA.S_mo_236501.Index, i + 1 + 1 + 1 = i := by decide
  have hne : ∀ i : OMA.S_mo_236501.Index, i ≠ i + 1 := by decide
  have hcase : ∀ i j : OMA.S_mo_236501.Index, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 := by decide
  have step : ∀ i j : OMA.S_mo_236501.Index,
      R (OMA.S_mo_236501.reflection i) (OMA.S_mo_236501.reflection j) →
      R (OMA.S_mo_236501.reflection (i + 1)) (OMA.S_mo_236501.reflection (j + 1)) := by
    intro i j h
    have := hcj _ (hm i) _ (hm j) h
    simp only [hc] at this
    exact this
  have tr : ∀ i j k : OMA.S_mo_236501.Index,
      R (OMA.S_mo_236501.reflection i) (OMA.S_mo_236501.reflection j) →
      R (OMA.S_mo_236501.reflection j) (OMA.S_mo_236501.reflection k) →
      R (OMA.S_mo_236501.reflection i) (OMA.S_mo_236501.reflection k) :=
    fun i j k h1 h2 => ht _ (hm i) _ (hm j) _ (hm k) h1 h2
  have anti : ∀ i j : OMA.S_mo_236501.Index,
      R (OMA.S_mo_236501.reflection i) (OMA.S_mo_236501.reflection j) →
      R (OMA.S_mo_236501.reflection j) (OMA.S_mo_236501.reflection i) → i = j :=
    fun i j h1 h2 => hinj i j (ha _ (hm i) _ (hm j) h1 h2)
  have key : ∀ i j : OMA.S_mo_236501.Index,
      R (OMA.S_mo_236501.reflection i) (OMA.S_mo_236501.reflection j) → i = j := by
    intro i j h
    rcases hcase i j with rfl | rfl | rfl
    · rfl
    · exfalso
      have h1 := step _ _ h
      have h2 := step _ _ h1
      rw [h3] at h2
      exact hne i (anti _ _ h (tr _ _ _ h1 h2))
    · exfalso
      have h1 := step _ _ h
      rw [h3] at h1
      have h2 := step _ _ h1
      exact hne i (anti _ _ (tr _ _ _ h h2) h1)
  funext a b
  exact propext ⟨key a b, fun h => h ▸ hr _ (hm a)⟩

theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel, ?_⟩
  · intro R hR
    rw [OMAaux.key R hR, OMAaux.count]
    decide +kernel
  · rw [OMAaux.count]
    decide +kernel
  · intro h
    exact absurd (h.2.2.2 OMA.S_mo_236501.simple₁ (by decide +kernel) (Equiv.swap 2 0)
      (by decide +kernel) (by decide +kernel)) (by decide +kernel)
