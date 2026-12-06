import OMAStatements.S_mo_301448
import Mathlib

/-!
# Proof of mo-301448

Proves the `2p - 2` lower bound on nonzero entries of `w₁(lineIdx p d₁ x) + w₂(lineIdx p d₂ x)`
by pulling back along the invertible linear map `x ↦ (lineIdx p d₁ x, lineIdx p d₂ x)` on
`ZMod p × ZMod p` and bounding the product-complement cover `(A × Bᶜ) ∪ (Aᶜ × B)`.
-/

namespace OMA.P_mo_301448

open OMA.S_mo_301448

private def lineEquiv (p : ℕ) [Fact p.Prime] (d₁ d₂ : ZMod p × ZMod p)
    (hdet : d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun x := (lineIdx p d₁ x, lineIdx p d₂ x)
  invFun y :=
    let Δ := d₁.1 * d₂.2 - d₁.2 * d₂.1
    ((-d₂.1 * y.1 + d₁.1 * y.2) / Δ, (-d₂.2 * y.1 + d₁.2 * y.2) / Δ)
  left_inv x := by
    simp only [lineIdx]
    ext
    · dsimp only
      have hnum : (-d₂.1 * (d₁.2 * x.1 - d₁.1 * x.2) + d₁.1 * (d₂.2 * x.1 - d₂.1 * x.2)) =
          x.1 * (d₁.1 * d₂.2 - d₁.2 * d₂.1) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    · dsimp only
      have hnum : (-d₂.2 * (d₁.2 * x.1 - d₁.1 * x.2) + d₁.2 * (d₂.2 * x.1 - d₂.1 * x.2)) =
          x.2 * (d₁.1 * d₂.2 - d₁.2 * d₂.1) := by ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
  right_inv y := by
    simp only [lineIdx]
    ext
    · dsimp only
      have hnum :
          d₁.2 * ((-d₂.1 * y.1 + d₁.1 * y.2) / (d₁.1 * d₂.2 - d₁.2 * d₂.1)) -
            d₁.1 * ((-d₂.2 * y.1 + d₁.2 * y.2) / (d₁.1 * d₂.2 - d₁.2 * d₂.1)) =
          (y.1 * (d₁.1 * d₂.2 - d₁.2 * d₂.1)) / (d₁.1 * d₂.2 - d₁.2 * d₂.1) := by
        ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]
    · dsimp only
      have hnum :
          d₂.2 * ((-d₂.1 * y.1 + d₁.1 * y.2) / (d₁.1 * d₂.2 - d₁.2 * d₂.1)) -
            d₂.1 * ((-d₂.2 * y.1 + d₁.2 * y.2) / (d₁.1 * d₂.2 - d₁.2 * d₂.1)) =
          (y.2 * (d₁.1 * d₂.2 - d₁.2 * d₂.1)) / (d₁.1 * d₂.2 - d₁.2 * d₂.1) := by
        ring
      rw [hnum, mul_div_cancel_right₀ _ hdet]

private lemma ab_bound (p a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ p - 1)
    (hb1 : 1 ≤ b) (hb2 : b ≤ p - 1) :
    2 * p - 2 ≤ a * (p - b) + (p - a) * b := by
  set a1 := a - 1
  set a2 := p - 1 - a
  set b1 := b - 1
  set b2 := p - 1 - b
  have ha : a = a1 + 1 := by omega
  have hb : b = b1 + 1 := by omega
  have hpa : p - a = a2 + 1 := by omega
  have hpb : p - b = b2 + 1 := by omega
  have hsum : 2 * p - 2 = a1 + a2 + b1 + b2 + 2 := by omega
  rw [hpb, hpa, ha, hb, hsum]
  nlinarith only []

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime], 4 < p →
    ∀ d₁ d₂ : ZMod p × ZMod p, d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 →
    ∀ w₁ w₂ : ZMod p → ℤ, (∃ s t, w₁ s ≠ w₁ t) → (∃ s t, w₂ s ≠ w₂ t) →
      2 * p - 2 ≤ (Finset.univ.filter (fun x : ZMod p × ZMod p =>
        w₁ (lineIdx p d₁ x) + w₂ (lineIdx p d₂ x) ≠ 0)).card := by
  intro p hp hp4 d₁ d₂ hdet w₁ w₂ hw₁ hw₂
  let e := lineEquiv p d₁ d₂ hdet
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun y : ZMod p × ZMod p => w₁ y.1 + w₂ y.2 ≠ 0)
  have hcard :
      (Finset.univ.filter (fun x : ZMod p × ZMod p =>
          w₁ (lineIdx p d₁ x) + w₂ (lineIdx p d₂ x) ≠ 0)).card = S.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ _, hx.2⟩
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply y⟩
      have he : e (e.symm y) = y := e.apply_symm_apply y
      have he1 : lineIdx p d₁ (e.symm y) = y.1 := (Prod.ext_iff.mp he).1
      have he2 : lineIdx p d₂ (e.symm y) = y.2 := (Prod.ext_iff.mp he).2
      rw [he1, he2]
      exact hy.2
  rw [hcard]
  by_cases hzero : ∃ u₀ v₀ : ZMod p, w₁ u₀ + w₂ v₀ = 0
  · rcases hzero with ⟨u₀, v₀, huv⟩
    let c : ℤ := w₁ u₀
    have hv₀ : w₂ v₀ = -c := by linarith
    let A : Finset (ZMod p) := Finset.univ.filter (fun u : ZMod p => w₁ u = c)
    let B : Finset (ZMod p) := Finset.univ.filter (fun v : ZMod p => w₂ v = -c)
    have hu₀A : u₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hv₀B : v₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩
    have hAnemp : 1 ≤ A.card := Finset.card_pos.mpr ⟨u₀, hu₀A⟩
    have hBnemp : 1 ≤ B.card := Finset.card_pos.mpr ⟨v₀, hv₀B⟩
    have hA_ne_univ : ∃ u₁ : ZMod p, u₁ ∉ A := by
      rcases hw₁ with ⟨s, t, hst⟩
      by_cases hs : w₁ s = c
      · refine ⟨t, ?_⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun ht => hst (hs.trans ht.symm)
      · refine ⟨s, ?_⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs
    have hB_ne_univ : ∃ v₁ : ZMod p, v₁ ∉ B := by
      rcases hw₂ with ⟨s, t, hst⟩
      by_cases hs : w₂ s = -c
      · refine ⟨t, ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun ht => hst (hs.trans ht.symm)
      · refine ⟨s, ?_⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hs
    rcases hA_ne_univ with ⟨u₁, hu₁⟩
    rcases hB_ne_univ with ⟨v₁, hv₁⟩
    have hA_lt : A.card < p := by
      have hss : A ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h =>
        hu₁ (h.symm ▸ Finset.mem_univ u₁)
      simpa [ZMod.card p] using Finset.card_lt_card hss
    have hB_lt : B.card < p := by
      have hss : B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h =>
        hv₁ (h.symm ▸ Finset.mem_univ v₁)
      simpa [ZMod.card p] using Finset.card_lt_card hss
    let Ac := Finset.univ \ A
    let Bc := Finset.univ \ B
    have hAc_card : Ac.card = p - A.card := by
      simp [Ac, Finset.card_sdiff, ZMod.card p]
    have hBc_card : Bc.card = p - B.card := by
      simp [Bc, Finset.card_sdiff, ZMod.card p]
    have hsub : A ×ˢ Bc ∪ Ac ×ˢ B ⊆ S := by
      intro y hy
      rw [Finset.mem_union, Finset.mem_product, Finset.mem_product] at hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
      · rw [Finset.mem_filter] at hy1
        rw [Finset.mem_sdiff, Finset.mem_filter] at hy2
        intro h0
        apply hy2.2
        exact ⟨Finset.mem_univ _, by linarith [hy1.2]⟩
      · rw [Finset.mem_sdiff, Finset.mem_filter] at hy1
        rw [Finset.mem_filter] at hy2
        intro h0
        apply hy1.2
        exact ⟨Finset.mem_univ _, by linarith [hy2.2]⟩
    have hdisj : Disjoint (A ×ˢ Bc) (Ac ×ˢ B) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_product] at hy1 hy2
      rw [Finset.mem_sdiff] at hy2
      exact hy2.1.2 hy1.1
    have hunion_card : (A ×ˢ Bc ∪ Ac ×ˢ B).card = A.card * (p - B.card) + (p - A.card) * B.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        hAc_card, hBc_card]
    have hle : (A ×ˢ Bc ∪ Ac ×ˢ B).card ≤ S.card := Finset.card_le_card hsub
    rw [hunion_card] at hle
    have hbound : 2 * p - 2 ≤ A.card * (p - B.card) + (p - A.card) * B.card :=
      ab_bound p A.card B.card hAnemp (Nat.le_sub_one_of_lt hA_lt)
        hBnemp (Nat.le_sub_one_of_lt hB_lt)
    exact hbound.trans hle
  · push Not at hzero
    have hS : S = Finset.univ := by
      ext y
      simp [S, hzero y.1 y.2]
    rw [hS, Finset.card_univ, Fintype.card_prod, ZMod.card p]
    have hsub_le : 2 * p - 2 ≤ 2 * p := Nat.sub_le _ _
    nlinarith only [hp4, hsub_le]

end OMA.P_mo_301448

theorem OMA.solution : type_of% @OMA.S_mo_301448.main := OMA.P_mo_301448.main_proof
