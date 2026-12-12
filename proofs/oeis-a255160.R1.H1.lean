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

private theorem witnessed (m : ℕ) {n : ℕ} (positive : 0 < m := by decide)
    (count : countRepresentations m = n := by decide +kernel) :
    ∃ m : ℕ, 0 < m ∧ r m = n :=
  ⟨m, positive, (count_eq m).trans count⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a255160_R1.H1 := by
  intro n hn hp
  interval_cases n
  · exact witnessed 1
  · exact witnessed 3
  · exact witnessed 10
  · exact witnessed 11
  · exact witnessed 19
  · exact witnessed 35
  · exact witnessed 55
  · exact witnessed 46
  · exact witnessed 71
  · exact witnessed 136
  · exact witnessed 86
  · exact witnessed 131
  · exact witnessed 200
  · exact witnessed 170
  · exact witnessed 221
  · exact witnessed 275
  · exact witnessed 271
  · exact witnessed 235
  · exact witnessed 236
  · exact witnessed 401
  · exact witnessed 341
  · exact witnessed 326
  · exact witnessed 491
  · exact witnessed 478
  · exact witnessed 586
  · exact witnessed 431
  · exact witnessed 731
  · exact witnessed 716
  · exact witnessed 536
  · exact witnessed 635
  · exact witnessed 775
  · exact witnessed 851
  · exact witnessed 821
  · exact witnessed 695
  · exact witnessed 1040
  · exact witnessed 950
  · exact witnessed 1241
  · exact witnessed 1171
  · exact witnessed 1160
  · exact witnessed 1031
  · exact witnessed 1306
  · exact witnessed 1115
  · exact witnessed 1801
  · exact witnessed 1460
  · exact witnessed 1706
  · exact witnessed 1391
  · exact witnessed 1531
  · exact witnessed 1685
  · exact witnessed 1790
  · exact witnessed 1670
  · exact witnessed 2081
  · exact witnessed 1745
  · exact witnessed 2161
  · exact witnessed 2021
  · exact witnessed 1976
  · exact witnessed 2330
  · exact witnessed 2350
  · exact witnessed 2216
  · exact witnessed 2645
  · exact witnessed 2615
  · exact witnessed 2480
  · exact witnessed 3056
  · exact witnessed 2966
  · exact witnessed 2510
  · exact witnessed 2935
  · exact witnessed 3491
  · exact witnessed 2840
  · exact witnessed 3740
  · exact witnessed 2636
  · exact witnessed 4121
  · exact witnessed 2900
  · exact witnessed 3551
  · exact witnessed 4328
  · exact witnessed 3890
  · exact witnessed 3791
  · exact witnessed 3071
  · exact witnessed 4856
  · exact witnessed 4006
  · exact witnessed 5531
  · exact witnessed 4706
  · exact witnessed 4265
  · exact witnessed 4625
  · exact witnessed 4001
  · exact witnessed 5045
  · exact witnessed 4331
  · exact witnessed 5240
  · exact witnessed 4226
  · exact witnessed 5681
  · exact witnessed 4526
  · exact witnessed 4811
  · exact witnessed 5315
  · exact witnessed 5780
  · exact witnessed 6806
  · exact witnessed 5735
  · exact witnessed 5021
  · exact witnessed 6176
  · exact witnessed 6815
  · exact witnessed 5255
  · exact witnessed 6866
  · exact witnessed 6305
