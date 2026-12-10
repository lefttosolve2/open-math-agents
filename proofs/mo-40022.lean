import OMAStatements.S_mo_40022
import Mathlib

/-!
In a dioid the zero is determined by the addition (two neutral elements of a commutative
operation coincide). Hence a dioid is determined by (add, mul, one), and a dioid with max
addition by (the permutation, mul, one). Both maps are injective into finite types whose
cardinalities are the stated bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_40022.main := by
  intro n
  have hZ : ∀ t t' : OMA.S_mo_40022.Tables n, OMA.S_mo_40022.IsDioid t →
      OMA.S_mo_40022.IsDioid t' → t.add = t'.add → t.zero = t'.zero := by
    intro t t' ht ht' hadd
    calc t.zero = t'.add (t'.zero, t.zero) := ((ht'.2.2.1 t.zero).1).symm
      _ = t.add (t'.zero, t.zero) := by rw [hadd]
      _ = t.add (t.zero, t'.zero) := ht.2.1 _ _
      _ = t'.zero := (ht.2.2.1 t'.zero).1
  have hext : ∀ t t' : OMA.S_mo_40022.Tables n, t.add = t'.add → t.mul = t'.mul →
      t.zero = t'.zero → t.one = t'.one → t = t' := by
    intro t t' h1 h2 h3 h4
    cases t
    cases t'
    simp only [OMA.S_mo_40022.Tables.mk.injEq]
    exact ⟨h1, h2, h3, h4⟩
  constructor
  · have hinj : Function.Injective (fun t : {t : OMA.S_mo_40022.Tables n //
        OMA.S_mo_40022.IsDioid t} => (t.1.add, t.1.mul, t.1.one)) := by
      intro t t' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h4⟩ := h
      exact Subtype.ext (hext _ _ h1 h2 (hZ _ _ t.2 t'.2 h1) h4)
    have hle := Nat.card_le_card_of_injective _ hinj
    have hc : Nat.card ((Fin n × Fin n → Fin n) × (Fin n × Fin n → Fin n) × Fin n) =
        (n ^ (n * n)) ^ 2 * n := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      ring
    exact hle.trans hc.le
  · have hinj : Function.Injective (fun t : {t : OMA.S_mo_40022.Tables n //
        OMA.S_mo_40022.IsDioid t ∧ OMA.S_mo_40022.IsMaxAddition t} =>
          (Classical.choose t.2.2, t.1.mul, t.1.one)) := by
      intro t t' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨he, h2, h4⟩ := h
      have h1 : t.1.add = t'.1.add := by
        funext xy
        obtain ⟨x, y⟩ := xy
        rw [Classical.choose_spec t.2.2 x y, he, Classical.choose_spec t'.2.2 x y]
      exact Subtype.ext (hext _ _ h1 h2 (hZ _ _ t.2.1 t'.2.1 h1) h4)
    have hle := Nat.card_le_card_of_injective _ hinj
    have hc : Nat.card (Equiv.Perm (Fin n) × (Fin n × Fin n → Fin n) × Fin n) =
        n.factorial * (n ^ (n * n)) * n := by
      rw [Nat.card_eq_fintype_card]
      simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin]
      ring
    exact hle.trans hc.le
