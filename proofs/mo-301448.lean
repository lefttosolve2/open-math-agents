import OMAStatements.S_mo_301448
import Mathlib

namespace OMA.P301448

theorem comb (p : ℕ) [Fact p.Prime] (w₁ w₂ : ZMod p → ℤ) (h1 : ∃ s t, w₁ s ≠ w₁ t)
    (h2 : ∃ s t, w₂ s ≠ w₂ t) :
    2 * p - 2 ≤ (Finset.univ.filter (fun x : ZMod p × ZMod p => w₁ x.1 + w₂ x.2 ≠ 0)).card := by
  classical
  let n : ZMod p → ℕ := fun u => (Finset.univ.filter (fun v => w₁ u + w₂ v ≠ 0)).card
  have hsum : (Finset.univ.filter (fun x : ZMod p × ZMod p => w₁ x.1 + w₂ x.2 ≠ 0)).card =
      ∑ u, n u := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [n, Finset.card_filter]
  have hpos : ∀ u, 1 ≤ n u := by
    intro u
    obtain ⟨s, t, hst⟩ := h2
    apply Finset.card_pos.mpr
    by_cases hs : w₁ u + w₂ s = 0
    · refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ht => hst ?_⟩⟩
      linarith
    · exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  obtain ⟨u0, u1, hu⟩ := h1
  have hne : u0 ≠ u1 := fun h => hu (h ▸ rfl)
  have hpair : p ≤ n u0 + n u1 := by
    have hunion : Finset.univ.filter (fun v => w₁ u0 + w₂ v ≠ 0) ∪
        Finset.univ.filter (fun v => w₁ u1 + w₂ v ≠ 0) = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h0 : w₁ u0 + w₂ v = 0
      · right
        intro h1'
        apply hu
        linarith
      · left
        exact h0
    have := Finset.card_union_le (Finset.univ.filter (fun v => w₁ u0 + w₂ v ≠ 0))
      (Finset.univ.filter (fun v => w₁ u1 + w₂ v ≠ 0))
    rw [hunion, Finset.card_univ, ZMod.card] at this
    exact this
  have hmem1 : u1 ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hrest : p - 2 ≤ ∑ u ∈ (Finset.univ.erase u0).erase u1, n u := by
    have hc : ((Finset.univ.erase u0).erase u1).card = p - 2 := by
      rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
      omega
    have := Finset.card_nsmul_le_sum ((Finset.univ.erase u0).erase u1) n 1 (fun u _ => hpos u)
    rw [hc, smul_eq_mul, mul_one] at this
    exact this
  have hsplit : ∑ u, n u = n u0 + (n u1 + ∑ u ∈ (Finset.univ.erase u0).erase u1, n u) := by
    rw [Finset.add_sum_erase _ _ hmem1, Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
  rw [hsum, hsplit]
  omega

end OMA.P301448

open OMA.S_mo_301448 in
theorem OMA.solution : type_of% @OMA.S_mo_301448.main := by
  intro p _ _ d₁ d₂ hdet w₁ w₂ h1 h2
  classical
  let Φ : ZMod p × ZMod p → ZMod p × ZMod p := fun x => (lineIdx p d₁ x, lineIdx p d₂ x)
  have hinj : Function.Injective Φ := by
    intro x y hxy
    simp only [Φ, lineIdx, Prod.mk.injEq] at hxy
    obtain ⟨e1, e2⟩ := hxy
    have ha : (x.1 - y.1) * (d₁.1 * d₂.2 - d₁.2 * d₂.1) = 0 := by
      linear_combination d₁.1 * e2 - d₂.1 * e1
    have hb : (x.2 - y.2) * (d₁.1 * d₂.2 - d₁.2 * d₂.1) = 0 := by
      linear_combination d₁.2 * e2 - d₂.2 * e1
    have ha' := (mul_eq_zero.mp ha).resolve_right hdet
    have hb' := (mul_eq_zero.mp hb).resolve_right hdet
    exact Prod.ext (sub_eq_zero.mp ha') (sub_eq_zero.mp hb')
  have hbij : Function.Bijective Φ := ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let e := Equiv.ofBijective Φ hbij
  have hcard : (Finset.univ.filter (fun x : ZMod p × ZMod p =>
      w₁ (lineIdx p d₁ x) + w₂ (lineIdx p d₂ x) ≠ 0)).card =
      (Finset.univ.filter (fun y : ZMod p × ZMod p => w₁ y.1 + w₂ y.2 ≠ 0)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun x => Iff.rfl))
  rw [hcard]
  exact OMA.P301448.comb p w₁ w₂ h1 h2
