import OMAStatements.S_mo_224710

open Finset OMA.S_mo_224710

theorem OMA.solution : type_of% @OMA.S_mo_224710.main := by
  classical
  intro a b m ha hb hab _ _ hm
  let X := range (min (min a b) (m / a) + 1)
  let Y (x : ℕ) := range (min (min a b) ((m - a * x) / b) + 1)
  let pairs := X.sigma Y
  let value (p : Sigma fun _ : ℕ ↦ ℕ) := a * p.1 + b * p.2
  have mem_pairs (x y : ℕ) :
      Sigma.mk x y ∈ pairs ↔ x ≤ min a b ∧ y ≤ min a b ∧ a * x + b * y ≤ m := by
    simp only [pairs, X, Y, mem_sigma, mem_range, Nat.lt_succ_iff, le_min_iff,
      Nat.le_div_iff_mul_le ha, Nat.le_div_iff_mul_le hb]
    rw [mul_comm x a, mul_comm y b]
    omega
  have image_eq : pairs.image value = insert 0 (represented a b m) := by
    ext t
    simp only [mem_image, mem_insert]
    constructor
    · rintro ⟨⟨x, y⟩, hp, rfl⟩
      obtain ⟨hx, hy, hh⟩ := (mem_pairs x y).mp hp
      by_cases hz : a * x + b * y = 0
      · exact Or.inl hz
      · have ht : a * x + b * y ∈ Icc 1 m := mem_Icc.mpr ⟨by omega, hh⟩
        exact Or.inr (mem_filter.mpr ⟨ht, x, y, hx, hy, rfl⟩)
    · rintro (rfl | ht)
      · exact ⟨⟨0, 0⟩, (mem_pairs 0 0).mpr (by simp), by simp [value]⟩
      · obtain ⟨ht, x, y, hx, hy, rfl⟩ := mem_filter.mp ht
        exact ⟨⟨x, y⟩, (mem_pairs x y).mpr ⟨hx, hy, (mem_Icc.mp ht).2⟩, rfl⟩
  have bound (x y : ℕ) (h : a * x + b * y ≤ m) : x < b := by
    by_contra! hx
    have := Nat.mul_le_mul_left a hx
    omega
  have le_of_value (x y z w : ℕ) (hx : x < b) (hzx : z ≤ x)
      (h : a * x + b * y = a * z + b * w) : x = z := by
    have hh : a * (x - z) + b * y = b * w := by
      rw [Nat.mul_sub_left_distrib]
      have := Nat.mul_le_mul_left a hzx
      omega
    have hd : b ∣ a * (x - z) := by
      rw [show a * (x - z) = b * w - b * y by omega, ← Nat.mul_sub_left_distrib]
      exact dvd_mul_right _ _
    have hdiv := hab.symm.dvd_of_dvd_mul_left hd
    by_contra hne
    have := Nat.le_of_dvd (show 0 < x - z by omega) hdiv
    omega
  have inj : Set.InjOn value pairs := by
    rintro ⟨x,y⟩ hx ⟨z,w⟩ hz h
    change a * x + b * y = a * z + b * w at h
    have he : x = z := by
      rcases le_total z x with hzx | hxz
      · exact le_of_value x y z w (bound x y ((mem_pairs x y).mp hx).2.2) hzx h
      · exact (le_of_value z w x y (bound z w ((mem_pairs z w).mp hz).2.2) hxz h.symm).symm
    subst z
    have hyw : y = w := Nat.eq_of_mul_eq_mul_left hb (by omega)
    subst w
    rfl
  have hnot : 0 ∉ represented a b m := by simp [represented]
  rw [← card_insert_of_notMem hnot, ← image_eq, card_image_of_injOn inj]
  simp [pairs, X, Y]
