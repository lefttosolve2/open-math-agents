import OMAReductions.R_oeis_a254677_R1

open OMA.S_oeis_a254677

open Finset

private def tri (x : ℕ) : ℕ := x * (x + 1) / 2

private theorem eight_tri (x : ℕ) : 8 * tri x + 1 = (2 * x + 1) ^ 2 := by
  have hmod : x * (x + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h | h
    · simp [h]
    · have : (x + 1) % 2 = 0 := by omega
      simp [this]
  have hmul : 2 * tri x = x * (x + 1) := by
    unfold tri
    omega
  nlinarith

private theorem tri_injective : Function.Injective tri := by
  intro x y h
  have hsq : (2 * x + 1) ^ 2 = (2 * y + 1) ^ 2 := by
    rw [← eight_tri, h, eight_tri]
  have heq := Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hsq
  omega

private theorem le_tri (x : ℕ) : x ≤ tri x := by
  rcases x with _ | x
  · decide
  unfold tri
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have h := Nat.mul_le_mul_left (x + 1) (show 2 ≤ x + 1 + 1 by omega)
  simpa only [Nat.succ_eq_add_one] using h

private def hasTri (v : ℕ) : Prop := (Nat.sqrt (8 * v + 1)) ^ 2 = 8 * v + 1
private instance (v : ℕ) : Decidable (hasTri v) := inferInstanceAs (Decidable (_ = _))

private theorem hasTri_of_eq (x v : ℕ) (h : tri x = v) : hasTri v := by
  unfold hasTri
  rw [← h, eight_tri, Nat.sqrt_eq']

private theorem tri_of_hasTri {v : ℕ} (h : hasTri v) : ∃ x, tri x = v := by
  let q := Nat.sqrt (8 * v + 1)
  change q ^ 2 = 8 * v + 1 at h
  have hmod : q % 2 = 1 := by
    by_contra hq
    have hq0 : q % 2 = 0 := by omega
    have hh := congrArg (fun n : ℕ => n % 2) h
    change q ^ 2 % 2 = (8 * v + 1) % 2 at hh
    rw [Nat.pow_mod, hq0] at hh
    omega
  let x := q / 2
  have hq : 2 * x + 1 = q := by dsimp [x]; omega
  refine ⟨x, ?_⟩
  have he := eight_tri x
  rw [hq, h] at he
  omega


private def evenSquare (y : ℕ) : ℕ := (2 * y) ^ 2

private def pent (z : ℕ) : ℕ := z * (3 * z - 1) / 2

private theorem sq_le_evenSquare (y : ℕ) : y ^ 2 ≤ evenSquare y := by
  unfold evenSquare
  nlinarith

private theorem sq_le_pent (z : ℕ) : z ^ 2 ≤ pent z := by
  by_cases hz : z = 0
  · subst z
    decide
  unfold pent
  apply (Nat.le_div_iff_mul_le (by decide)).2
  have hz' : 2 * z ≤ 3 * z - 1 := by omega
  nlinarith [Nat.mul_le_mul_left z hz']

private def countRepresentations (m : ℕ) : ℕ :=
  (((range (m.sqrt + 1)) ×ˢ (range (m.sqrt + 1))).filter fun p =>
    evenSquare p.1 + pent p.2 ≤ m ∧ hasTri (m - (evenSquare p.1 + pent p.2))).card

private theorem mem_original {m x y z : ℕ} :
    (x, y, z) ∈ ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter
      (fun p => p.1 * (p.1 + 1) / 2 + (2 * p.2.1) ^ 2 + p.2.2 * (3 * p.2.2 - 1) / 2 = m)) ↔
        (x ≤ m ∧ y ≤ m ∧ z ≤ m) ∧ tri x + evenSquare y + pent z = m := by
  simp [mem_filter, mem_product, mem_range, tri, evenSquare, pent]

private theorem count_eq (m : ℕ) : r m = countRepresentations m := by
  unfold r countRepresentations
  refine card_bij (fun p _ => (p.2.1, p.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hm
    have hsum := (mem_original.mp hm).2
    have hy : y ≤ m.sqrt := Nat.le_sqrt'.mpr (by have := sq_le_evenSquare y; omega)
    have hz : z ≤ m.sqrt := Nat.le_sqrt'.mpr (by have := sq_le_pent z; omega)
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨⟨hy, hz⟩, by omega, hasTri_of_eq x _ (by omega)⟩
  · rintro ⟨x, y, z⟩ hxyz ⟨x', y', z'⟩ hxyz' hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hx := (mem_original.mp hxyz).2
    have hx' := (mem_original.mp hxyz').2
    change tri x + evenSquare y + pent z = m at hx
    change tri x' + evenSquare y + pent z = m at hx'
    have heq : tri x = tri x' := by omega
    rw [tri_injective heq]
  · rintro ⟨y, z⟩ hyz
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff] at hyz
    obtain ⟨⟨hy, hz⟩, hle, htri⟩ := hyz
    obtain ⟨x, hx⟩ := tri_of_hasTri htri
    have hxm := le_tri x
    refine ⟨(x, y, z), mem_original.mpr ⟨⟨by omega, hy.trans (Nat.sqrt_le_self m),
      hz.trans (Nat.sqrt_le_self m)⟩, by omega⟩, rfl⟩

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a254677_R1.H1 := by
  intro n hn hp
  interval_cases n
  · refine ⟨2, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨19, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨15, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨22, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨37, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨92, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨71, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨156, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨136, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨222, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨206, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨211, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨257, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨292, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨506, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨402, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨577, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨521, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨632, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨789, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨682, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨796, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨742, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1006, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1046, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1192, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1346, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1482, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1312, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1507, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2021, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1522, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2172, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1977, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1962, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2007, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2161, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2479, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2502, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3047, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2761, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2326, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3097, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2876, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3316, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3216, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3421, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3386, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3902, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3652, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4406, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4356, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4587, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4492, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4342, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4917, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4811, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5472, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5406, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5966, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5812, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5329, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5346, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6212, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6947, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6681, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5757, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨7946, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6792, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨7177, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6641, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨7297, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8661, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8871, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8321, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8332, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8937, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨7607, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨8507, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10146, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨9336, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨9662, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨11756, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨9816, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10271, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨11027, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨9376, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10687, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨13162, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨13002, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨11237, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10652, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10887, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨14117, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨12512, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨14691, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨13057, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨11737, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
