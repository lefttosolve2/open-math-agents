import OMAStatements.S_mo_466282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  classical
  set c := OMA.S_mo_466282.code f g with hc
  have hinj : Function.Injective c := by
    intro a b h
    rcases a with i | i <;> rcases b with j | j <;> simp [hc, OMA.S_mo_466282.code] at h ⊢
    · exact hf.injective h
    · omega
    · omega
    · exact hg.injective h
  set S := Set.range c
  haveI : Infinite S := by
    have : (Set.range c).Infinite := Set.infinite_range_of_injective hinj
    exact this.to_subtype
  let e : (ℕ ⊕ ℕ) ≃ S := Equiv.ofInjective c hinj
  let o : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := e.trans o.symm.toEquiv
  have key : ∀ a b, rank a < rank b ↔ c a < c b := by
    intro a b
    show o.symm (e a) < o.symm (e b) ↔ c a < c b
    rw [o.symm.lt_iff_lt]
    rfl
  refine ⟨rank, ?_, ?_, ?_, ?_, key⟩
  · intro i j hij
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    have := hf hij
    omega
  · intro i j hij
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    have := hg hij
    omega
  · intro i j
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    omega
  · intro i j
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    omega
