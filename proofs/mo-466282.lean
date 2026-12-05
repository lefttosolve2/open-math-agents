import OMAStatements.S_mo_466282

open OMA.S_mo_466282

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  have hinj : Function.Injective (code f g) := by
    intro a b h
    cases a <;> cases b <;> simp only [code] at h
    · congr 1
      apply hf.injective
      omega
    · omega
    · omega
    · congr 1
      apply hg.injective
      omega
  let e := Equiv.ofInjective (code f g) hinj
  have : Infinite (Set.range (code f g)) := Infinite.of_injective e e.injective
  let o := Nat.Subtype.orderIsoOfNat (Set.range (code f g))
  let rank := e.trans o.symm.toEquiv
  have h (a b : ℕ ⊕ ℕ) : rank a < rank b ↔ code f g a < code f g b :=
    o.symm.lt_iff_lt
  refine ⟨rank, ?_, ?_, ?_, ?_, h⟩
  · intro i j hij
    rw [h]
    have := hf hij
    simp only [code]
    omega
  · intro i j hij
    rw [h]
    have := hg hij
    simp only [code]
    omega
  · intro i j
    rw [h]
    simp only [code]
    omega
  · intro i j
    rw [h]
    simp only [code]
    omega
