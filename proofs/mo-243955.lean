import OMAStatements.S_mo_243955
import Mathlib

namespace OMA.X_mo_243955

open Finset Classical

/-- If the degree bound is attained, the non-neighbours of a matched left vertex are exactly
the other right endpoints of its matching. -/
theorem nonnbr {n k m : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (E : Fin n → Fin n → Prop) (a b : Fin m → Fin k ↪ Fin n)
    (hinj : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (hE : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hbig : n * (n + 1 - k) ≤ m * k) :
    ∀ i j y, ¬ E (a i j) y → ∃ l, y = b i l := by
  -- the set of forced non-neighbours
  have hNcard : ∀ i (j : Fin k), (((univ.erase j).image (b i))ᶜ : Finset (Fin n)).card
      = n + 1 - k := by
    intro i j
    rw [card_compl, card_image_of_injective _ (b i).injective, card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Fintype.card_fin]
    omega
  have hsub : ∀ i (j : Fin k), (univ.filter (fun y => E (a i j) y))
      ⊆ ((univ.erase j).image (b i))ᶜ := by
    intro i j y hy
    rw [mem_filter] at hy
    rw [mem_compl, mem_image]
    rintro ⟨l, hl, rfl⟩
    rw [mem_erase] at hl
    exact hl.1 ((hind i j l).1 hy.2).symm
  have hdeg : ∀ x : Fin n, (univ.filter (fun y => E x y)).card ≤ n + 1 - k := by
    intro x
    by_cases h : ∃ y, E x y
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, j, hij⟩ := (hE x y).1 hy
      have hx : a i j = x := (Prod.ext_iff.1 hij).1
      rw [← hx, ← hNcard i j]
      exact card_le_card (hsub i j)
    · have : (univ.filter (fun y => E x y)) = ∅ := by
        apply filter_eq_empty_iff.2
        intro y _ hy
        exact h ⟨y, hy⟩
      rw [this]; simp
  -- count edges
  have hcount : ∑ x : Fin n, (univ.filter (fun y => E x y)).card = m * k := by
    have h1 : (univ.filter (fun p : Fin n × Fin n => E p.1 p.2))
        = univ.image (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.exists]
      exact hE x y
    have h2 : (univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card = m * k := by
      rw [h1, card_image_of_injective _ hinj]
      simp
    rw [← h2, card_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [card_filter]
  have hall : ∀ x : Fin n, (univ.filter (fun y => E x y)).card = n + 1 - k := by
    have hsum : ∑ x : Fin n, (univ.filter (fun y => E x y)).card
        = ∑ _x : Fin n, (n + 1 - k) := by
      apply le_antisymm (sum_le_sum fun x _ => hdeg x)
      rw [hcount]; simpa using hbig
    intro x
    exact (sum_eq_sum_iff_of_le (fun x _ => hdeg x)).1 hsum x (mem_univ x)
  intro i j y hy
  have heq : (univ.filter (fun y => E (a i j) y)) = ((univ.erase j).image (b i))ᶜ :=
    eq_of_subset_of_card_le (hsub i j) (by rw [hNcard, hall])
  have hy' : y ∉ ((univ.erase j).image (b i))ᶜ := by
    rw [← heq, mem_filter]
    exact fun h => hy h.2
  rw [mem_compl, not_not, mem_image] at hy'
  obtain ⟨l, _, hl⟩ := hy'
  exact ⟨l, hl.symm⟩

end OMA.X_mo_243955

open OMA.X_mo_243955 in
theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  intro n k m hk3 hkn _ E a b hinj hE hind
  by_contra hlt
  have hbig : n * (n + 1 - k) ≤ m * k := not_lt.1 hlt
  have L := nonnbr (by omega) hkn.le E a b hinj hE hind hbig
  have L' := nonnbr (by omega) hkn.le (fun x y => E y x) b a
    (by
      intro p q hpq
      apply hinj
      simp only [Prod.mk.injEq] at hpq ⊢
      exact ⟨hpq.2, hpq.1⟩)
    (by
      intro x y
      rw [hE y x]
      constructor
      · rintro ⟨i, j, h⟩
        exact ⟨i, j, by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩
      · rintro ⟨i, j, h⟩
        exact ⟨i, j, by simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩⟩)
    (by
      intro i j l
      rw [hind i l j]
      exact eq_comm)
    hbig
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      have : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin k := ⟨0, by omega⟩
  have hy : ∃ y, ∀ l, y ≠ b i0 l := by
    by_contra h
    simp only [not_exists, not_forall, not_not] at h
    have hsurj : Function.Surjective (b i0) := fun y => by
      obtain ⟨l, hl⟩ := h y
      exact ⟨l, hl.symm⟩
    have := Fintype.card_le_of_surjective _ hsurj
    simp at this <;> omega
  obtain ⟨y, hy⟩ := hy
  have hxy : E (a i0 j0) y := by
    by_contra h
    obtain ⟨l, hl⟩ := L i0 j0 y h
    exact hy l hl
  obtain ⟨i', j', hij⟩ := (hE _ _).1 hxy
  have hax : a i' j' = a i0 j0 := (Prod.ext_iff.1 hij).1
  have hby : b i' j' = y := (Prod.ext_iff.1 hij).2
  have hpick : ∃ l l'' : Fin k, l ≠ j' ∧ l'' ≠ j' ∧ l ≠ l'' := by
    by_cases h0 : j'.val = 0
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
        · intro h
          have := congrArg Fin.val h
          simp at this <;> omega
    · by_cases h1 : j'.val = 1
      · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩ <;>
          · intro h
            have := congrArg Fin.val h
            simp at this <;> omega
      · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩ <;>
          · intro h
            have := congrArg Fin.val h
            simp at this <;> omega
  obtain ⟨l, l'', hl, hl'', hll⟩ := hpick
  -- the vertex a i' l lies outside the first matching
  have hA : ∀ t, a i' l ≠ a i0 t := by
    intro t ht
    have h1 : E (a i0 t) y := by
      by_contra h
      obtain ⟨s, hs⟩ := L i0 t y h
      exact hy s hs
    rw [← ht, ← hby] at h1
    exact hl ((hind i' l j').1 h1)
  have h2 : ¬ E (a i0 j0) (b i' l'') := by
    rw [← hax]
    intro h
    exact hl'' ((hind i' j' l'').1 h).symm
  obtain ⟨s, hs⟩ := L i0 j0 _ h2
  have h3 : ¬ E (a i' l) (b i0 s) := by
    rw [← hs]
    intro h
    exact hll ((hind i' l l'').1 h)
  obtain ⟨t, ht⟩ := L' i0 s (a i' l) h3
  exact hA t ht
