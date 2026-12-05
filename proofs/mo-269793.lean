import OMAStatements.S_mo_269793
import Mathlib

/-!
View `(a, l)` as the cyclic interval `a, a+1, ..., a+l-1`. Cutting the circle just before the socle of
a summand of maximal length turns all summands into intervals of a linear window of size `k`, none of
full length, and the absence of extensions becomes a linear condition. A strong induction on the
window size (split around an interval of maximal length) bounds the number of such intervals by `k - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269793.main := by
  have B : ∀ n : ℕ, ∀ (c : ℕ) (T : Finset (ℕ × ℕ)),
      (∀ X ∈ T, 1 ≤ X.2 ∧ c ≤ X.1 ∧ X.1 + X.2 ≤ c + n ∧ X.2 < n) →
      (∀ X ∈ T, ∀ Y ∈ T, Y.1 + Y.2 + 1 ≤ X.1 ∨ X.1 + min X.2 Y.2 ≤ Y.1 + Y.2) →
      T.card ≤ n - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro c T hT hC
    rcases T.eq_empty_or_nonempty with h | hne
    · rw [h, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨X₀, hX₀, hmax⟩ := Finset.exists_max_image T (fun X => X.2) hne
    obtain ⟨h1, h2, h3, h4⟩ := hT X₀ hX₀
    obtain ⟨TL, hTL⟩ : ∃ s, s = T.filter (fun Y => Y.1 + Y.2 + 1 ≤ X₀.1) := ⟨_, rfl⟩
    obtain ⟨TR, hTR⟩ : ∃ s, s = T.filter (fun Y => X₀.1 + X₀.2 + 1 ≤ Y.1) := ⟨_, rfl⟩
    obtain ⟨TI, hTI⟩ : ∃ s, s = (T.filter
        (fun Y => X₀.1 ≤ Y.1 ∧ Y.1 + Y.2 ≤ X₀.1 + X₀.2)).erase X₀ := ⟨_, rfl⟩
    have hL : TL.card ≤ X₀.1 - c - 1 := by
      apply ih (X₀.1 - c) (by omega) c
      · intro Y hY
        rw [hTL, Finset.mem_filter] at hY
        obtain ⟨a1, a2, a3, a4⟩ := hT Y hY.1
        have := hY.2
        refine ⟨a1, a2, ?_, ?_⟩ <;> omega
      · intro X hX Y hY
        rw [hTL, Finset.mem_filter] at hX hY
        exact hC X hX.1 Y hY.1
    have hR : TR.card ≤ c + n - (X₀.1 + X₀.2) - 1 := by
      apply ih (c + n - (X₀.1 + X₀.2)) (by omega) (X₀.1 + X₀.2)
      · intro Y hY
        rw [hTR, Finset.mem_filter] at hY
        obtain ⟨a1, a2, a3, a4⟩ := hT Y hY.1
        have := hY.2
        refine ⟨a1, ?_, ?_, ?_⟩ <;> omega
      · intro X hX Y hY
        rw [hTR, Finset.mem_filter] at hX hY
        exact hC X hX.1 Y hY.1
    have hI : TI.card ≤ X₀.2 - 1 := by
      apply ih X₀.2 h4 X₀.1
      · intro Y hY
        rw [hTI, Finset.mem_erase, Finset.mem_filter] at hY
        obtain ⟨hne', hYT, b1, b2⟩ := hY
        obtain ⟨a1, a2, a3, a4⟩ := hT Y hYT
        have hm : Y.2 ≤ X₀.2 := hmax Y hYT
        have hlt : Y.2 < X₀.2 := by
          rcases Nat.lt_or_ge Y.2 X₀.2 with h | h
          · exact h
          · exact absurd (Prod.ext (by omega) (by omega)) hne'
        refine ⟨a1, b1, ?_, hlt⟩
        omega
      · intro X hX Y hY
        rw [hTI, Finset.mem_erase, Finset.mem_filter] at hX hY
        exact hC X hX.2.1 Y hY.2.1
    have hsub : T ⊆ (TL ∪ insert X₀ TI) ∪ TR := by
      intro Y hY
      have c1 := hC X₀ hX₀ Y hY
      have c2 := hC Y hY X₀ hX₀
      have hm : Y.2 ≤ X₀.2 := hmax Y hY
      have key : (Y.1 + Y.2 + 1 ≤ X₀.1) ∨ (X₀.1 + X₀.2 + 1 ≤ Y.1) ∨
          (X₀.1 ≤ Y.1 ∧ Y.1 + Y.2 ≤ X₀.1 + X₀.2) := by omega
      rcases key with k | k | k
      · rw [hTL]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hY, k⟩))
      · rw [hTR]
        exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hY, k⟩)
      · by_cases hYX : Y = X₀
        · rw [hYX]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
        · rw [hTI]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_erase.2 ⟨hYX, Finset.mem_filter.2 ⟨hY, k⟩⟩)))
    have e1 := Finset.card_le_card hsub
    have e2 := Finset.card_union_le (TL ∪ insert X₀ TI) TR
    have e3 := Finset.card_union_le TL (insert X₀ TI)
    have e4 := Finset.card_insert_le X₀ TI
    omega
  intro k hk S hS
  have hk' : NeZero k := ⟨by omega⟩
  rcases S.eq_empty_or_nonempty with h | hne
  · rw [h, Finset.card_empty]
    exact hk
  obtain ⟨X₀, hX₀, hmax⟩ := Finset.exists_max_image S (fun X => (X.2 : ℕ)) hne
  have hext : ∀ X ∈ S, ∀ Y ∈ S, ∀ r : ℕ, 0 < r → r ≤ (Y.2 : ℕ) → r ≤ (X.2 : ℕ) →
      Y.1 + ((Y.2 : ℕ) : ZMod k) - (r : ZMod k) = X.1 - 1 → False := by
    intro X hX Y hY r r1 r2 r3 r4
    exact hS X hX Y hY (by
      unfold OMA.S_mo_269793.HasExt OMA.S_mo_269793.HasHom OMA.S_mo_269793.tau
      exact ⟨r, r1, r2, r3, r4⟩)
  obtain ⟨p, hp⟩ : ∃ p : ZMod k, p = X₀.1 - 1 := ⟨_, rfl⟩
  have hcl : ∀ Y ∈ S, (Y.2 : ℕ) ≤ (p - Y.1).val := by
    intro Y hY
    by_contra hlt
    rw [not_le] at hlt
    have hm : (Y.2 : ℕ) ≤ X₀.2 := hmax Y hY
    apply hext X₀ hX₀ Y hY ((Y.2 : ℕ) - (p - Y.1).val) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le, ZMod.natCast_zmod_val, hp]
    ring
  have hcast : ∀ Y : OMA.S_mo_269793.Tube k, ((k - (p - Y.1).val : ℕ) : ZMod k) = Y.1 - p := by
    intro Y
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  have hinj : Set.InjOn (fun Y : OMA.S_mo_269793.Tube k => (k - (p - Y.1).val, (Y.2 : ℕ))) ↑S := by
    intro X _ Y _ hXY
    simp only [Prod.mk.injEq] at hXY
    obtain ⟨e1, e2⟩ := hXY
    have d1 := ZMod.val_lt (p - X.1)
    have d2 := ZMod.val_lt (p - Y.1)
    have e3 : (p - X.1).val = (p - Y.1).val := by omega
    have e4 := ZMod.val_injective k e3
    exact Prod.ext (by linear_combination (-1 : ZMod k) * e4) (PNat.coe_injective e2)
  obtain ⟨T, hT⟩ : ∃ T, T = S.image (fun Y : OMA.S_mo_269793.Tube k =>
      (k - (p - Y.1).val, (Y.2 : ℕ))) := ⟨_, rfl⟩
  have h1 : ∀ X ∈ T, 1 ≤ X.2 ∧ 0 ≤ X.1 ∧ X.1 + X.2 ≤ 0 + k ∧ X.2 < k := by
    intro X hX
    rw [hT] at hX
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hX
    have c1 := hcl Y hY
    have c2 := ZMod.val_lt (p - Y.1)
    have c3 := Y.2.pos
    show 1 ≤ (Y.2 : ℕ) ∧ 0 ≤ k - (p - Y.1).val ∧ k - (p - Y.1).val + (Y.2 : ℕ) ≤ 0 + k ∧
      (Y.2 : ℕ) < k
    omega
  have h2 : ∀ X ∈ T, ∀ Y ∈ T, Y.1 + Y.2 + 1 ≤ X.1 ∨ X.1 + min X.2 Y.2 ≤ Y.1 + Y.2 := by
    intro X hX Y hY
    rw [hT] at hX hY
    obtain ⟨X', hX', rfl⟩ := Finset.mem_image.1 hX
    obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 hY
    show k - (p - Y'.1).val + (Y'.2 : ℕ) + 1 ≤ k - (p - X'.1).val ∨
      k - (p - X'.1).val + min (X'.2 : ℕ) (Y'.2 : ℕ) ≤ k - (p - Y'.1).val + (Y'.2 : ℕ)
    have kX := hcast X'
    have kY := hcast Y'
    generalize k - (p - X'.1).val = u at kX ⊢
    generalize k - (p - Y'.1).val = v at kY ⊢
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    apply hext X' hX' Y' hY' (v + (Y'.2 : ℕ) + 1 - u) (by omega) (by omega) (by omega)
    rw [Nat.cast_sub (by omega : u ≤ v + (Y'.2 : ℕ) + 1)]
    push_cast
    linear_combination kX - kY
  have hb := B k 0 T h1 h2
  rw [hT, Finset.card_image_of_injOn hinj] at hb
  omega
