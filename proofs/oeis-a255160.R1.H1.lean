import OMAReductions.R_oeis_a255160_R1

open OMA.S_oeis_a255160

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

private def countRepresentations (m : ℕ) : ℕ :=
  (((range (m.sqrt + 1)) ×ˢ (range (m.sqrt + 1))).filter fun p =>
    p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < m ∧ hasTri (m - (p.1 ^ 2 + p.2 ^ 2))).card

private theorem mem_original {m x y z : ℕ} :
    (x, y, z) ∈ ((range (m + 1) ×ˢ range (m + 1) ×ˢ range (m + 1)).filter
      (fun p => p.1 ≤ p.2.1 ∧ 0 < p.2.2 ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 * (p.2.2 + 1) / 2 = m)) ↔
        (x ≤ m ∧ y ≤ m ∧ z ≤ m) ∧ x ≤ y ∧ 0 < z ∧ x ^ 2 + y ^ 2 + tri z = m := by
  simp [mem_filter, mem_product, mem_range, tri]

private theorem count_eq (m : ℕ) : r m = countRepresentations m := by
  unfold r countRepresentations
  refine card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ hm
    obtain ⟨_, hxy, hz, hsum⟩ := mem_original.mp hm
    have hx : x ≤ m.sqrt := Nat.le_sqrt'.mpr (by omega)
    have hy : y ≤ m.sqrt := Nat.le_sqrt'.mpr (by omega)
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff]
    exact ⟨⟨hx, hy⟩, hxy, by have := le_tri z; omega, hasTri_of_eq z _ (by omega)⟩
  · rintro ⟨x, y, z⟩ hxyz ⟨x', y', z'⟩ hxyz' hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hz := (mem_original.mp hxyz).2.2.2
    have hz' := (mem_original.mp hxyz').2.2.2
    change x ^ 2 + y ^ 2 + tri z = m at hz
    change x ^ 2 + y ^ 2 + tri z' = m at hz'
    have heq : tri z = tri z' := by omega
    rw [tri_injective heq]
  · rintro ⟨x, y⟩ hxy
    simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff] at hxy
    obtain ⟨⟨hx, hy⟩, hxy, hlt, htri⟩ := hxy
    obtain ⟨z, hz⟩ := tri_of_hasTri htri
    have hzm := le_tri z
    have hzp : 0 < z := by
      by_contra! hz0
      have hz0' : z = 0 := by omega
      subst z
      norm_num [tri] at hz
      omega
    refine ⟨(x, y, z), mem_original.mpr ⟨⟨hx.trans (Nat.sqrt_le_self m),
      hy.trans (Nat.sqrt_le_self m), by omega⟩, hxy, hzp, by omega⟩, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a255160_R1.H1 := by
  intro n hn hp
  interval_cases n
  · refine ⟨1, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨10, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨11, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨19, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨35, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨55, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨46, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨71, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨136, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨86, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨131, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨200, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨170, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨221, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨275, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨271, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨235, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨236, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨401, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨341, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨326, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨491, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨478, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨586, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨431, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨731, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨716, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨536, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨635, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨775, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨851, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨821, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨695, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1040, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨950, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1241, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1171, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1160, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1031, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1306, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1115, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1801, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1460, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1706, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1391, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1531, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1685, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1790, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1670, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2081, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1745, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2161, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2021, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨1976, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2330, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2350, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2216, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2645, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2615, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2480, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3056, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2966, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2510, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2935, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3491, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2840, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3740, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2636, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4121, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨2900, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3551, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4328, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3890, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3791, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨3071, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4856, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4006, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5531, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4706, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4265, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4625, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4001, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5045, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4331, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5240, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4226, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5681, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4526, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨4811, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5315, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5780, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6806, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5735, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5021, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6176, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6815, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨5255, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6866, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
  · refine ⟨6305, by decide, ?_⟩
    rw [count_eq]
    decide +kernel
