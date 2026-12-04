import OMAStatements.S_mo_466282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  classical
  have hinj : Function.Injective (OMA.S_mo_466282.code f g) := by
    intro a b h
    rcases a with i | j <;> rcases b with i' | j' <;>
      simp only [OMA.S_mo_466282.code] at h
    · have h2 : f i = f i' := by omega
      rw [hf.injective h2]
    · omega
    · omega
    · have h2 : g j = g j' := by omega
      rw [hg.injective h2]
  haveI : Infinite (Set.range (OMA.S_mo_466282.code f g)) :=
    (Set.infinite_range_of_injective hinj).to_subtype
  let e : (ℕ ⊕ ℕ) ≃ ℕ := (Equiv.ofInjective (OMA.S_mo_466282.code f g) hinj).trans
    (Nat.Subtype.orderIsoOfNat (Set.range (OMA.S_mo_466282.code f g))).symm.toEquiv
  have hkey : ∀ a b, e a < e b ↔
      OMA.S_mo_466282.code f g a < OMA.S_mo_466282.code f g b := by
    intro a b
    show (Nat.Subtype.orderIsoOfNat (Set.range (OMA.S_mo_466282.code f g))).symm
          (Equiv.ofInjective (OMA.S_mo_466282.code f g) hinj a) <
        (Nat.Subtype.orderIsoOfNat (Set.range (OMA.S_mo_466282.code f g))).symm
          (Equiv.ofInjective (OMA.S_mo_466282.code f g) hinj b) ↔ _
    rw [OrderIso.lt_iff_lt]
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_, hkey⟩
  · intro i i' h
    exact (hkey _ _).mpr (by simp only [OMA.S_mo_466282.code]; have := hf h; omega)
  · intro j j' h
    exact (hkey _ _).mpr (by simp only [OMA.S_mo_466282.code]; have := hg h; omega)
  · intro i j
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    omega
  · intro i j
    rw [hkey]
    simp only [OMA.S_mo_466282.code]
    omega
