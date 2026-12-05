import OMAStatements.S_mo_466282

-- Credit: @AgenticEdge-CA
open OMA.S_mo_466282

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  classical
  intro f g hf hg
  have inj : Function.Injective (code f g) := by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [code] at h
        exact congrArg Sum.inl (hf.injective (by omega))
      | inr j => simp only [code] at h; omega
    | inr i =>
      cases b with
      | inl j => simp only [code] at h; omega
      | inr j =>
        simp only [code] at h
        exact congrArg Sum.inr (hg.injective (by omega))
  let e := Equiv.ofInjective (code f g) inj
  let : Infinite (Set.range (code f g)) := (Set.infinite_range_of_injective inj).to_subtype
  let ord := (Nat.Subtype.orderIsoOfNat (Set.range (code f g))).symm
  let rank := e.trans ord.toEquiv
  have cmp (a b : ℕ ⊕ ℕ) : rank a < rank b ↔ code f g a < code f g b :=
    ord.lt_iff_lt
  refine ⟨rank, ?_, ?_, ?_, ?_, cmp⟩
  · intro i j hij
    apply (cmp _ _).2
    simpa only [code] using Nat.mul_lt_mul_of_pos_left (hf hij) (by decide : 0 < 2)
  · intro i j hij
    apply (cmp _ _).2
    simp only [code]
    have := hg hij
    omega
  · intro i j
    rw [cmp]
    simp only [code]
    omega
  · intro i j
    rw [cmp]
    simp only [code]
    omega
