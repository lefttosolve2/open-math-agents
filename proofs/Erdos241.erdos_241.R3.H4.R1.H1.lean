import OMAReductions.R_Erdos241_erdos_241_R3_H4_R1
import Mathlib

/-!
Step Erdos241.erdos_241.R3.H4.R1.H1: the additive-energy profile of a B_3 set.
The reduction (Erdos241.erdos_241.R3.H4.R1) is by jsk1004ha; this file proves its hypothesis H1.

For a B_3 set B with n elements, the number of solutions of a + b - c - d = t in B is
2n^2 - n at t = 0, at most 4n - 4 when t is a nonzero difference of B, and at most 2n - 2
otherwise. The last bound uses that solutions with a fixed first (or last) entry come in
swapped pairs, plus a weighted-sum identity that rules out 2n - 1 and 2n solutions.
-/

open Finset

namespace OMA.Erdos241StepH1

theorem sort3 (B : Finset ℕ) (x y z : ℕ) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    ∃ p q r : ℕ, p ∈ B ∧ q ∈ B ∧ r ∈ B ∧ p ≤ q ∧ q ≤ r ∧
      ((p = x ∧ q = y ∧ r = z) ∨ (p = x ∧ q = z ∧ r = y) ∨ (p = y ∧ q = x ∧ r = z) ∨
       (p = y ∧ q = z ∧ r = x) ∨ (p = z ∧ q = x ∧ r = y) ∨ (p = z ∧ q = y ∧ r = x)) := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact ⟨x, y, z, hx, hy, hz, by omega, by omega, by omega⟩
    | exact ⟨x, z, y, hx, hz, hy, by omega, by omega, by omega⟩
    | exact ⟨y, x, z, hy, hx, hz, by omega, by omega, by omega⟩
    | exact ⟨y, z, x, hy, hz, hx, by omega, by omega, by omega⟩
    | exact ⟨z, x, y, hz, hx, hy, by omega, by omega, by omega⟩
    | exact ⟨z, y, x, hz, hy, hx, by omega, by omega, by omega⟩

theorem u3 (B : Finset ℕ)
    (hB : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)
    {x1 x2 x3 y1 y2 y3 : ℕ} (hx1 : x1 ∈ B) (hx2 : x2 ∈ B) (hx3 : x3 ∈ B)
    (hy1 : y1 ∈ B) (hy2 : y2 ∈ B) (hy3 : y3 ∈ B) (h : x1 + x2 + x3 = y1 + y2 + y3) :
    (x1 = y1 ∧ x2 = y2 ∧ x3 = y3) ∨ (x1 = y1 ∧ x2 = y3 ∧ x3 = y2) ∨
    (x1 = y2 ∧ x2 = y1 ∧ x3 = y3) ∨ (x1 = y2 ∧ x2 = y3 ∧ x3 = y1) ∨
    (x1 = y3 ∧ x2 = y1 ∧ x3 = y2) ∨ (x1 = y3 ∧ x2 = y2 ∧ x3 = y1) := by
  obtain ⟨p, q, r, hp, hq, hr, h1, h2, hx⟩ := sort3 B x1 x2 x3 hx1 hx2 hx3
  obtain ⟨p', q', r', hp', hq', hr', h1', h2', hy⟩ := sort3 B y1 y2 y3 hy1 hy2 hy3
  have hs : p + q + r = p' + q' + r' := by omega
  obtain ⟨e1, e2, e3⟩ := hB p q r p' q' r' hp hq hr hp' hq' hr' h1 h2 h1' h2' hs
  rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hy with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    subst e1 e2 e3 <;> simp

theorem sidon (B : Finset ℕ)
    (hB : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) :
    ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a ha b hb c hc d hd h
  have h' : a + b + a = c + d + a := by omega
  rcases u3 B hB ha hb ha hc hd ha h' with h | h | h | h | h | h <;> omega

theorem partA (B : Finset ℕ)
    (hS : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)).card = 2 * B.card ^ 2 - B.card := by
  set X := (B ×ˢ B).image (fun p : ℕ × ℕ ↦ (p.1, p.2, p.1, p.2)) with hX
  set Y := (B ×ˢ B).image (fun p : ℕ × ℕ ↦ (p.1, p.2, p.2, p.1)) with hY
  have hE : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = 0)) = X ∪ Y := by
    ext ⟨a, b, c, d⟩
    simp only [hX, hY, mem_filter, mem_product, mem_union, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd⟩, h⟩
      rcases hS a ha b hb c hc d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨a, b, ⟨ha, hb⟩, rfl, rfl, rfl, rfl⟩
      · exact Or.inr ⟨a, b, ⟨ha, hb⟩, rfl, rfl, rfl, rfl⟩
    · rintro (⟨x, y, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩ | ⟨x, y, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩)
      · exact ⟨⟨hx, hy, hx, hy⟩, by ring⟩
      · exact ⟨⟨hx, hy, hy, hx⟩, by ring⟩
  have hXY : X ∩ Y = B.image (fun a ↦ (a, a, a, a)) := by
    ext ⟨a, b, c, d⟩
    simp only [hX, hY, mem_inter, mem_image, Prod.mk.injEq, Prod.exists, mem_product]
    constructor
    · rintro ⟨⟨x, y, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩, ⟨x', y', ⟨hx', hy'⟩, h1, h2, h3, h4⟩⟩
      exact ⟨x, hx, rfl, by omega, rfl, by omega⟩
    · rintro ⟨x, hx, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨x, x, ⟨hx, hx⟩, rfl, rfl, rfl, rfl⟩, ⟨x, x, ⟨hx, hx⟩, rfl, rfl, rfl, rfl⟩⟩
  have cX : X.card = B.card * B.card := by
    rw [hX, card_image_of_injective _ (by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1), card_product]
  have cY : Y.card = B.card * B.card := by
    rw [hY, card_image_of_injective _ (by
      intro p q h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.1), card_product]
  have cI : (B.image (fun a ↦ (a, a, a, a))).card = B.card :=
    card_image_of_injective _ (by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact h.1)
  have hu := card_union_add_card_inter X Y
  rw [hXY, cI, cX, cY] at hu
  rw [hE, sq]
  generalize B.card * B.card = s at *
  omega


theorem wsum (B : Finset ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) (key : ℕ × ℕ × ℕ × ℕ → ℕ) (hk : ∀ s ∈ S, key s ∈ B) :
    ∑ s ∈ S, (key s : ℤ) = ∑ x ∈ B, ((S.filter (fun s ↦ key s = x)).card : ℤ) * x := by
  rw [← sum_fiberwise_of_maps_to hk]
  refine sum_congr rfl (fun x _ ↦ ?_)
  calc ∑ q ∈ S.filter (fun s ↦ key s = x), (key q : ℤ) =
        ∑ q ∈ S.filter (fun s ↦ key s = x), (x : ℤ) :=
        sum_congr rfl (fun q hq ↦ by rw [(mem_filter.1 hq).2])
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem partB (B : Finset ℕ)
    (hB : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)
    (t : ℤ) (ht0 : t ≠ 0) (b0 d0 : ℕ) (hb0 : b0 ∈ B) (hd0 : d0 ∈ B) (ht : (b0 : ℤ) - d0 = t) :
    ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card ≤ 4 * B.card - 4 := by
  have hne : b0 ≠ d0 := by
    intro h
    apply ht0
    rw [← ht, h]
    ring
  have m1 : ∀ x ∈ B, (x, b0, x, d0) ∈ ((B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x))) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) ∪ ((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)) := fun x hx ↦
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)))
  have m2 : ∀ x ∈ B, (x, b0, d0, x) ∈ ((B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x))) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) ∪ ((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)) := by
    intro x hx
    by_cases h : x = d0
    · rw [h]; exact m1 d0 hd0
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image_of_mem _ (mem_erase.2 ⟨h, hx⟩))))
  have m3 : ∀ x ∈ B, (b0, x, x, d0) ∈ ((B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x))) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) ∪ ((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)) := by
    intro x hx
    by_cases h : x = b0
    · rw [h]; exact m1 b0 hb0
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_erase.2 ⟨h, hx⟩)))
  have m4 : ∀ x ∈ B, (b0, x, d0, x) ∈ ((B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x))) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) ∪ ((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)) := by
    intro x hx
    by_cases h1 : x = b0
    · rw [h1]; exact m2 b0 hb0
    by_cases h2 : x = d0
    · rw [h2]; exact m3 d0 hd0
    exact mem_union_right _ (mem_image_of_mem _ (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, hx⟩⟩))
  have hsub : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) ⊆ ((B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x))) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) ∪ ((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)) := by
    rintro ⟨a, b, c, d⟩ h
    simp only [mem_filter, mem_product] at h
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := h
    have e : a + b + d0 = c + d + b0 := by omega
    rcases u3 B hB ha hb hd0 hc hd hb0 e with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact absurd h3.symm hne
    · rw [← h1, h2, ← h3]; exact m1 a ha
    · exact absurd h3.symm hne
    · rw [h2, ← h3, ← h1]; exact m2 a ha
    · rw [h1, ← h2, ← h3]; exact m3 b hb
    · rw [h1, ← h2, ← h3]; exact m4 b hb
  have c1 := card_union_le (B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x)) ∪
        (B.erase b0).image (fun x ↦ (b0, x, x, d0))) (((B.erase b0).erase d0).image (fun x ↦ (b0, x, d0, x)))
  have c2 := card_union_le (B.image (fun x ↦ (x, b0, x, d0)) ∪ (B.erase d0).image (fun x ↦ (x, b0, d0, x)))
        ((B.erase b0).image (fun x ↦ (b0, x, x, d0)))
  have c3 := card_union_le (B.image (fun x ↦ (x, b0, x, d0))) ((B.erase d0).image (fun x ↦ (x, b0, d0, x)))
  have i1 := card_image_le (s := B) (f := fun x ↦ (x, b0, x, d0))
  have i2 := card_image_le (s := B.erase d0) (f := fun x ↦ (x, b0, d0, x))
  have i3 := card_image_le (s := B.erase b0) (f := fun x ↦ (b0, x, x, d0))
  have i4 := card_image_le (s := (B.erase b0).erase d0) (f := fun x ↦ (b0, x, d0, x))
  have hd0' : d0 ∈ B.erase b0 := mem_erase.2 ⟨Ne.symm hne, hd0⟩
  have e2 := card_erase_of_mem hd0
  have e3 := card_erase_of_mem hb0
  have e4 := card_erase_of_mem hd0'
  have pos := card_pos.2 ⟨d0, hd0'⟩
  have := card_le_card hsub
  omega

theorem side (B : Finset ℕ) (S : Finset (ℕ × ℕ × ℕ × ℕ)) (key : ℕ × ℕ × ℕ × ℕ → ℕ) (inv : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hk : ∀ s ∈ S, key s ∈ B) (hi : ∀ s ∈ S, inv s ∈ S) (hki : ∀ s, key (inv s) = key s)
    (hii : ∀ s, inv (inv s) = s)
    (hu : ∀ s ∈ S, ∀ s' ∈ S, key s' = key s → s' = s ∨ s' = inv s) :
    S.card + (S.filter (fun s ↦ inv s = s)).card ≤ 2 * B.card ∧
    (∃ k, S.card + (S.filter (fun s ↦ inv s = s)).card = 2 * k) ∧
    (S.card + (S.filter (fun s ↦ inv s = s)).card = 2 * B.card →
      ∑ s ∈ S, (key s : ℤ) + ∑ s ∈ S.filter (fun s ↦ inv s = s), (key s : ℤ) =
        2 * ∑ x ∈ B, (x : ℤ)) := by
  have pt : ∀ x, (S.filter (fun s ↦ key s = x)).card +
      ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card = 0 ∨
      (S.filter (fun s ↦ key s = x)).card +
      ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card = 2 := by
    intro x
    by_cases h : ∃ s ∈ S, key s = x
    · obtain ⟨s, hs, rfl⟩ := h
      have e1 : S.filter (fun q ↦ key q = key s) = {s, inv s} := by
        ext q
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hq, hqk⟩
          exact hu s hs q hq hqk
        · rintro (rfl | rfl)
          · exact ⟨hs, rfl⟩
          · exact ⟨hi s hs, hki s⟩
      by_cases hf : inv s = s
      · have e2 : (S.filter (fun s ↦ inv s = s)).filter (fun q ↦ key q = key s) = {s} := by
          ext q
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨⟨hq, _⟩, hqk⟩
            rcases hu s hs q hq hqk with h | h
            · exact h
            · rw [h, hf]
          · rintro rfl
            exact ⟨⟨hs, hf⟩, rfl⟩
        right
        rw [e1, e2, hf]
        simp
      · have e2 : ((S.filter (fun s ↦ inv s = s)).filter (fun q ↦ key q = key s)).card = 0 := by
          refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
          intro q hq hqk
          have hq' := mem_filter.1 hq
          rcases hu s hs q hq'.1 hqk with rfl | rfl
          · exact hf hq'.2
          · rw [hii] at hq'
            exact hf hq'.2.symm
        right
        rw [e1, e2, card_pair (fun h ↦ hf h.symm)]
    · left
      have z1 : (S.filter (fun s ↦ key s = x)).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 (fun q hq hqk ↦ h ⟨q, hq, hqk⟩))
      have z2 : ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card = 0 :=
        card_eq_zero.2 (filter_eq_empty_iff.2 (fun q hq hqk ↦ h ⟨q, (mem_filter.1 hq).1, hqk⟩))
      rw [z1, z2]
  have hsum : S.card + (S.filter (fun s ↦ inv s = s)).card = ∑ x ∈ B,
      ((S.filter (fun s ↦ key s = x)).card +
        ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card) := by
    rw [sum_add_distrib, card_eq_sum_card_fiberwise (f := key) (t := B) hk,
      card_eq_sum_card_fiberwise (f := key) (t := B) (fun s hs ↦ hk s (mem_filter.1 hs).1)]
  have hle : ∀ x ∈ B, (S.filter (fun s ↦ key s = x)).card +
      ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card ≤ 2 := by
    intro x _
    rcases pt x with h | h <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    calc _ ≤ ∑ x ∈ B, 2 := sum_le_sum hle
      _ = 2 * B.card := by rw [sum_const, smul_eq_mul, mul_comm]
  · refine ⟨∑ x ∈ B, ((S.filter (fun s ↦ key s = x)).card +
        ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card) / 2, ?_⟩
    rw [hsum, mul_sum]
    refine sum_congr rfl (fun x _ ↦ ?_)
    rcases pt x with h | h <;> omega
  · intro heq
    have hall : ∀ x ∈ B, (S.filter (fun s ↦ key s = x)).card +
        ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card = 2 := by
      have h2 : ∑ x ∈ B, ((S.filter (fun s ↦ key s = x)).card +
          ((S.filter (fun s ↦ inv s = s)).filter (fun s ↦ key s = x)).card) = ∑ x ∈ B, 2 := by
        rw [← hsum, heq, sum_const, smul_eq_mul, mul_comm]
      exact (sum_eq_sum_iff_of_le hle).1 h2
    rw [wsum B S key hk, wsum B _ key (fun s hs ↦ hk s (mem_filter.1 hs).1), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl (fun x hx ↦ ?_)
    have := hall x hx
    rw [← add_mul, ← Nat.cast_add, this]
    push_cast
    ring

theorem partC (B : Finset ℕ)
    (hB : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
      a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
      a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
      a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)
    (t : ℤ) (ht0 : t ≠ 0) (htD : ∀ b ∈ B, ∀ d ∈ B, (b : ℤ) - d ≠ t) :
    ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card ≤ 2 * B.card - 2 := by
  have mem : ∀ a b c d : ℕ, (a, b, c, d) ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) ↔
      (a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B) ∧ (a : ℤ) + b - c - d = t := by
    intro a b c d
    simp only [mem_filter, mem_product]
  have ndg : ∀ a b c d : ℕ, (a, b, c, d) ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro a b c d h
    rw [mem] at h
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := h
    have h1 := htD b hb d hd
    have h2 := htD b hb c hc
    have h3 := htD a ha d hd
    have h4 := htD a ha c hc
    omega
  have hσ : ∀ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) := by
    rintro ⟨a, b, c, d⟩ h
    show (b, a, c, d) ∈ _
    rw [mem] at h ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := h
    exact ⟨⟨hb, ha, hc, hd⟩, by omega⟩
  have hτ : ∀ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) := by
    rintro ⟨a, b, c, d⟩ h
    show (a, b, d, c) ∈ _
    rw [mem] at h ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := h
    exact ⟨⟨ha, hb, hd, hc⟩, by omega⟩
  have UA : ∀ s ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), ∀ s' ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), s'.1 = s.1 → s' = s ∨ s' = (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) s := by
    rintro ⟨a, b, c, d⟩ hs ⟨a', b', c', d'⟩ hs' hk
    simp only at hk
    have n1 := ndg _ _ _ _ hs
    have n2 := ndg _ _ _ _ hs'
    rw [mem] at hs hs'
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := hs
    obtain ⟨⟨ha', hb', hc', hd'⟩, he'⟩ := hs'
    have e : b + c' + d' = b' + c + d := by omega
    rcases u3 B hB hb hc' hd' hb' hc hd e with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] <;> omega
  have UD : ∀ s ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), ∀ s' ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), s'.2.2.2 = s.2.2.2 → s' = s ∨ s' = (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) s := by
    rintro ⟨a, b, c, d⟩ hs ⟨a', b', c', d'⟩ hs' hk
    simp only at hk
    have n1 := ndg _ _ _ _ hs
    have n2 := ndg _ _ _ _ hs'
    rw [mem] at hs hs'
    obtain ⟨⟨ha, hb, hc, hd⟩, he⟩ := hs
    obtain ⟨⟨ha', hb', hc', hd'⟩, he'⟩ := hs'
    have e : a' + b' + c = a + b + c' := by omega
    rcases u3 B hB ha' hb' hc ha hb hc' e with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] <;> omega
  obtain ⟨A1, ⟨kA, hkA⟩, A3⟩ := side B ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) (fun q ↦ q.1) (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1))
    (fun s hs ↦ ((mem s.1 s.2.1 s.2.2.1 s.2.2.2).1 hs).1.1) hτ (fun _ ↦ rfl) (fun _ ↦ rfl) UA
  obtain ⟨D1, ⟨kD, hkD⟩, D3⟩ := side B ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)) (fun q ↦ q.2.2.2) (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2))
    (fun s hs ↦ ((mem s.1 s.2.1 s.2.2.1 s.2.2.2).1 hs).1.2.2.2) hσ (fun _ ↦ rfl) (fun _ ↦ rfl) UD
  have hsumt : ∑ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), ((q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2) =
      (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card : ℤ) * t := by
    rw [sum_congr rfl (fun q hq ↦ (mem_filter.1 hq).2), sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib] at hsumt
  have hab : ∑ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (q.2.1 : ℤ) = ∑ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (q.1 : ℤ) :=
    sum_nbij' (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) hσ hσ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hcd : ∑ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (q.2.2.1 : ℤ) = ∑ q ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)), (q.2.2.2 : ℤ) :=
    sum_nbij' (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1, q.2.1, q.2.2.2, q.2.2.1)) hτ hτ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  by_contra hlt
  push Not at hlt
  have e1 : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card + (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s)).card = 2 * B.card := by
    omega
  have e2 : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card + (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.2.1, s.1, s.2.2.1, s.2.2.2) = s)).card = 2 * B.card := by
    omega
  have sA := A3 e1
  have sD := D3 e2
  have key : (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card : ℤ) * t = 2 * (∑ s ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.2.1, s.1, s.2.2.1, s.2.2.2) = s), (s.2.2.2 : ℤ) -
      ∑ s ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s), (s.1 : ℤ)) := by
    linarith
  rcases Nat.lt_or_ge (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s)).card 1 with h0 | h1
  · have z1 : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s) = ∅ := card_eq_zero.1 (by omega)
    have z2 : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.2.1, s.1, s.2.2.1, s.2.2.2) = s) = ∅ := card_eq_zero.1 (by omega)
    rw [z1, z2, sum_empty, sum_empty, sub_zero, mul_zero] at key
    rcases mul_eq_zero.1 key with h | h
    · have : ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card = 0 := by exact_mod_cast h
      omega
    · exact ht0 h
  · obtain ⟨s, hs⟩ := card_eq_one.1 (show (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s)).card = 1 by omega)
    obtain ⟨s', hs'⟩ := card_eq_one.1 (show (((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.2.1, s.1, s.2.2.1, s.2.2.2) = s)).card = 1 by omega)
    have hsF : s ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s) := by rw [hs]; exact mem_singleton_self s
    obtain ⟨a, b, c, d⟩ := s
    have hsF' := mem_filter.1 hsF
    have hcd' : c = d := by
      have := hsF'.2
      simp only [Prod.mk.injEq] at this
      omega
    have hσs : (b, a, c, d) ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.1, s.2.1, s.2.2.2, s.2.2.1) = s) := by
      refine mem_filter.2 ⟨hσ _ hsF'.1, ?_⟩
      simp only [Prod.mk.injEq, true_and]
      omega
    rw [hs, mem_singleton] at hσs
    simp only [Prod.mk.injEq] at hσs
    have hab' : a = b := hσs.1.symm
    have hsS : (a, b, c, d) ∈ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).filter (fun s : ℕ × ℕ × ℕ × ℕ ↦ (s.2.1, s.1, s.2.2.1, s.2.2.2) = s) := by
      refine mem_filter.2 ⟨hsF'.1, ?_⟩
      simp only [Prod.mk.injEq, and_true]
      omega
    rw [hs'] at hsS
    rw [mem_singleton] at hsS
    rw [hs, hs', ← hsS, sum_singleton, sum_singleton] at key
    have he := ((mem a b c d).1 hsF'.1).2
    simp only at key
    have q1 : (a : ℤ) = b := by exact_mod_cast hab'
    have q2 : (c : ℤ) = d := by exact_mod_cast hcd'
    have k2 : t * ((((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card : ℤ) + 1) = 0 := by linarith
    rcases mul_eq_zero.1 k2 with h | h
    · exact ht0 h
    · have : (0 : ℤ) ≤ ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card := Nat.cast_nonneg _
      linarith

end OMA.Erdos241StepH1

open OMA.Erdos241StepH1 in
theorem OMA.solution : OMA.R_Erdos241_erdos_241_R3_H4_R1.H1 := by
  unfold OMA.R_Erdos241_erdos_241_R3_H4_R1.H1
  intro B hB
  refine ⟨partA B (sidon B hB), ?_⟩
  intro S hS0
  rw [← sum_inter_add_sum_sdiff S ((B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p : ℤ × ℤ ↦ p.1 - p.2))]
  apply add_le_add
  · calc _ ≤ (S ∩ ((B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p : ℤ × ℤ ↦ p.1 - p.2))).card • (4 * B.card - 4) := by
          refine sum_le_card_nsmul _ _ _ (fun t ht ↦ ?_)
          obtain ⟨htS, htD⟩ := mem_inter.1 ht
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.1 htD
          obtain ⟨hx, hy⟩ := mem_product.1 hxy
          obtain ⟨b0, hb0, rfl⟩ := mem_image.1 hx
          obtain ⟨d0, hd0, rfl⟩ := mem_image.1 hy
          exact partB B hB _ (fun h ↦ hS0 (h ▸ htS)) b0 d0 hb0 hd0 rfl
      _ = _ := by rw [smul_eq_mul, mul_comm]
  · calc _ ≤ (S \ ((B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p : ℤ × ℤ ↦ p.1 - p.2))).card • (2 * B.card - 2) := by
          refine sum_le_card_nsmul _ _ _ (fun t ht ↦ ?_)
          obtain ⟨htS, htD⟩ := mem_sdiff.1 ht
          refine partC B hB t (fun h ↦ hS0 (h ▸ htS)) (fun b hb d hd h ↦ htD ?_)
          exact mem_image.2 ⟨((b : ℤ), (d : ℤ)), mem_product.2 ⟨mem_image_of_mem _ hb,
            mem_image_of_mem _ hd⟩, h⟩
      _ = _ := by rw [smul_eq_mul, mul_comm]
