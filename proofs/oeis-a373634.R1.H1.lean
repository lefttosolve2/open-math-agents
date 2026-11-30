import OMAReductions.R_oeis_a373634_R1

/-!
# Step oeis-a373634.R1.H1

The proposed greatest term of A373634, 9314, is not a practical number plus a 17-gonal number.

Proof. A 17-gonal number at most 9314 is `polygonal k` with `k <= 35` (the 36th is 9486), so a putative
decomposition `p + polygonal k = 9314` leaves 36 cases for `p`. Each is refuted by one witness `m`: a number
at most `p` that is no sum of distinct divisors of `p`, which is exactly the failure of the defining property
of a practical number. Every witness here is at most 121, so the divisors of `p` that are at most `m` form a
short literal list `D`, and the two facts the kernel has to touch, that every divisor of `p` below `m` lies in
`D` and that no sublist of `D` sums to `m`, are arithmetic on numerals. `exists_sublist_sum_eq` is what moves
a sum over a finset of divisors into a sum over a sublist.
-/

namespace OMA.P_oeis_a373634_R1_H1

open OMA.S_oeis_a373634 Finset List

/-- A sum over a finset whose members lie in a list is a sum over a sublist of that list. -/
theorem exists_sublist_sum_eq (D : List ℕ) : ∀ (t : Finset ℕ),
    t ⊆ D.toFinset → ∃ l ∈ D.sublists, (∑ i ∈ t, i) = l.sum := by
  induction D with
  | nil =>
      intro t ht
      exact ⟨[], (by decide : ([] : List ℕ) ∈ ([] : List ℕ).sublists),
        by rw [Finset.sum_eq_zero (fun a ha => absurd (by simpa using ht ha) (Finset.notMem_empty a)),
          List.sum_nil]⟩
  | cons d D ih =>
      intro t ht
      have ht' : t ⊆ insert d D.toFinset := by simpa using ht
      have h1 : t.erase d ⊆ D.toFinset := by
        intro a ha
        have hmem := Finset.mem_erase.mp ha
        exact (Finset.mem_insert.mp (ht' hmem.2)).elim (fun e => absurd e hmem.1) id
      obtain ⟨l, hl, hsum⟩ := ih (t.erase d) h1
      have hsubl : l <+ D := List.mem_sublists.mp hl
      by_cases hd : d ∈ t
      · refine ⟨d :: l, List.mem_sublists.mpr (List.Sublist.append (List.Sublist.refl [d]) hsubl), ?_⟩
        · rw [List.sum_cons, ← hsum]
          exact ((Finset.sum_erase_add t (fun x => x) hd).symm.trans (add_comm _ _))
      · have hte : t.erase d = t := by simp [hd]
        exact ⟨l, List.mem_sublists.mpr (List.Sublist.cons d hsubl), hte ▸ hsum⟩

/-- `p` is not practical: `m` is at most `p`, and no sum of distinct divisors of `p` reaches it. -/
theorem not_practical (p m : ℕ) (D : List ℕ) (hm : m ≤ p)
    (hD : ∀ d ∈ List.range (m + 1), d ∣ p → d ∈ D)
    (hsum : ¬ ∃ l ∈ D.sublists, l.sum = m) :
    ¬ IsPractical p := by
  intro ⟨_, hrep⟩
  obtain ⟨s, hs, hfs⟩ := hrep m hm
  have hsub : s ⊆ D.toFinset := by
    intro a ha
    have hmem := Nat.mem_divisors.mp (hs ha)
    have hle : a ≤ m := (Finset.single_le_sum (fun i _ => Nat.zero_le i) ha).trans (Nat.le_of_eq hfs)
    have hpos : 0 < a := Nat.pos_of_dvd_of_pos hmem.1 (Nat.pos_of_ne_zero hmem.2)
    exact List.mem_toFinset.mpr (hD a (List.mem_range.mpr (Nat.lt_succ_of_le hle)) hmem.1)
  obtain ⟨l, hl, hls⟩ := exists_sublist_sum_eq D s hsub
  exact hsum ⟨l, hl, hls.symm.trans hfs⟩

set_option maxRecDepth 2000000 in
/-- `9314 = 9314 - polygonal 0` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f0 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 0 = 9314) : False := by
  have hc : polygonal 0 = 0 := by decide
  have ep : p = 9314 := by omega
  exact absurd (ep ▸ hp) (not_practical 9314 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9313 = 9314 - polygonal 1` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f1 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 1 = 9314) : False := by
  have hc : polygonal 1 = 1 := by decide
  have ep : p = 9313 := by omega
  exact absurd (ep ▸ hp) (not_practical 9313 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9297 = 9314 - polygonal 2` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f2 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 2 = 9314) : False := by
  have hc : polygonal 2 = 17 := by decide
  have ep : p = 9297 := by omega
  exact absurd (ep ▸ hp) (not_practical 9297 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9266 = 9314 - polygonal 3` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f3 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 3 = 9314) : False := by
  have hc : polygonal 3 = 48 := by decide
  have ep : p = 9266 := by omega
  exact absurd (ep ▸ hp) (not_practical 9266 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9220 = 9314 - polygonal 4` is not practical: `43` is no sum of distinct divisors of it. -/
private theorem f4 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 4 = 9314) : False := by
  have hc : polygonal 4 = 94 := by decide
  have ep : p = 9220 := by omega
  exact absurd (ep ▸ hp) (not_practical 9220 43 [1, 2, 4, 5, 10, 20] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9159 = 9314 - polygonal 5` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f5 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 5 = 9314) : False := by
  have hc : polygonal 5 = 155 := by decide
  have ep : p = 9159 := by omega
  exact absurd (ep ▸ hp) (not_practical 9159 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `9083 = 9314 - polygonal 6` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f6 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 6 = 9314) : False := by
  have hc : polygonal 6 = 231 := by decide
  have ep : p = 9083 := by omega
  exact absurd (ep ▸ hp) (not_practical 9083 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8992 = 9314 - polygonal 7` is not practical: `64` is no sum of distinct divisors of it. -/
private theorem f7 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 7 = 9314) : False := by
  have hc : polygonal 7 = 322 := by decide
  have ep : p = 8992 := by omega
  exact absurd (ep ▸ hp) (not_practical 8992 64 [1, 2, 4, 8, 16, 32] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8886 = 9314 - polygonal 8` is not practical: `13` is no sum of distinct divisors of it. -/
private theorem f8 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 8 = 9314) : False := by
  have hc : polygonal 8 = 428 := by decide
  have ep : p = 8886 := by omega
  exact absurd (ep ▸ hp) (not_practical 8886 13 [1, 2, 3, 6] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8765 = 9314 - polygonal 9` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f9 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 9 = 9314) : False := by
  have hc : polygonal 9 = 549 := by decide
  have ep : p = 8765 := by omega
  exact absurd (ep ▸ hp) (not_practical 8765 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8629 = 9314 - polygonal 10` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f10 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 10 = 9314) : False := by
  have hc : polygonal 10 = 685 := by decide
  have ep : p = 8629 := by omega
  exact absurd (ep ▸ hp) (not_practical 8629 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8478 = 9314 - polygonal 11` is not practical: `121` is no sum of distinct divisors of it. -/
private theorem f11 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 11 = 9314) : False := by
  have hc : polygonal 11 = 836 := by decide
  have ep : p = 8478 := by omega
  exact absurd (ep ▸ hp) (not_practical 8478 121 [1, 2, 3, 6, 9, 18, 27, 54] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8312 = 9314 - polygonal 12` is not practical: `16` is no sum of distinct divisors of it. -/
private theorem f12 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 12 = 9314) : False := by
  have hc : polygonal 12 = 1002 := by decide
  have ep : p = 8312 := by omega
  exact absurd (ep ▸ hp) (not_practical 8312 16 [1, 2, 4, 8] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `8131 = 9314 - polygonal 13` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f13 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 13 = 9314) : False := by
  have hc : polygonal 13 = 1183 := by decide
  have ep : p = 8131 := by omega
  exact absurd (ep ▸ hp) (not_practical 8131 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `7935 = 9314 - polygonal 14` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f14 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 14 = 9314) : False := by
  have hc : polygonal 14 = 1379 := by decide
  have ep : p = 7935 := by omega
  exact absurd (ep ▸ hp) (not_practical 7935 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `7724 = 9314 - polygonal 15` is not practical: `8` is no sum of distinct divisors of it. -/
private theorem f15 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 15 = 9314) : False := by
  have hc : polygonal 15 = 1590 := by decide
  have ep : p = 7724 := by omega
  exact absurd (ep ▸ hp) (not_practical 7724 8 [1, 2, 4] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `7498 = 9314 - polygonal 16` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f16 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 16 = 9314) : False := by
  have hc : polygonal 16 = 1816 := by decide
  have ep : p = 7498 := by omega
  exact absurd (ep ▸ hp) (not_practical 7498 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `7257 = 9314 - polygonal 17` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f17 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 17 = 9314) : False := by
  have hc : polygonal 17 = 2057 := by decide
  have ep : p = 7257 := by omega
  exact absurd (ep ▸ hp) (not_practical 7257 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `7001 = 9314 - polygonal 18` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f18 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 18 = 9314) : False := by
  have hc : polygonal 18 = 2313 := by decide
  have ep : p = 7001 := by omega
  exact absurd (ep ▸ hp) (not_practical 7001 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `6730 = 9314 - polygonal 19` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f19 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 19 = 9314) : False := by
  have hc : polygonal 19 = 2584 := by decide
  have ep : p = 6730 := by omega
  exact absurd (ep ▸ hp) (not_practical 6730 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `6444 = 9314 - polygonal 20` is not practical: `92` is no sum of distinct divisors of it. -/
private theorem f20 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 20 = 9314) : False := by
  have hc : polygonal 20 = 2870 := by decide
  have ep : p = 6444 := by omega
  exact absurd (ep ▸ hp) (not_practical 6444 92 [1, 2, 3, 4, 6, 9, 12, 18, 36] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `6143 = 9314 - polygonal 21` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f21 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 21 = 9314) : False := by
  have hc : polygonal 21 = 3171 := by decide
  have ep : p = 6143 := by omega
  exact absurd (ep ▸ hp) (not_practical 6143 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `5827 = 9314 - polygonal 22` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f22 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 22 = 9314) : False := by
  have hc : polygonal 22 = 3487 := by decide
  have ep : p = 5827 := by omega
  exact absurd (ep ▸ hp) (not_practical 5827 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `5496 = 9314 - polygonal 23` is not practical: `61` is no sum of distinct divisors of it. -/
private theorem f23 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 23 = 9314) : False := by
  have hc : polygonal 23 = 3818 := by decide
  have ep : p = 5496 := by omega
  exact absurd (ep ▸ hp) (not_practical 5496 61 [1, 2, 3, 4, 6, 8, 12, 24] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `5150 = 9314 - polygonal 24` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f24 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 24 = 9314) : False := by
  have hc : polygonal 24 = 4164 := by decide
  have ep : p = 5150 := by omega
  exact absurd (ep ▸ hp) (not_practical 5150 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `4789 = 9314 - polygonal 25` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f25 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 25 = 9314) : False := by
  have hc : polygonal 25 = 4525 := by decide
  have ep : p = 4789 := by omega
  exact absurd (ep ▸ hp) (not_practical 4789 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `4413 = 9314 - polygonal 26` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f26 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 26 = 9314) : False := by
  have hc : polygonal 26 = 4901 := by decide
  have ep : p = 4413 := by omega
  exact absurd (ep ▸ hp) (not_practical 4413 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `4022 = 9314 - polygonal 27` is not practical: `4` is no sum of distinct divisors of it. -/
private theorem f27 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 27 = 9314) : False := by
  have hc : polygonal 27 = 5292 := by decide
  have ep : p = 4022 := by omega
  exact absurd (ep ▸ hp) (not_practical 4022 4 [1, 2] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `3616 = 9314 - polygonal 28` is not practical: `64` is no sum of distinct divisors of it. -/
private theorem f28 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 28 = 9314) : False := by
  have hc : polygonal 28 = 5698 := by decide
  have ep : p = 3616 := by omega
  exact absurd (ep ▸ hp) (not_practical 3616 64 [1, 2, 4, 8, 16, 32] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `3195 = 9314 - polygonal 29` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f29 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 29 = 9314) : False := by
  have hc : polygonal 29 = 6119 := by decide
  have ep : p = 3195 := by omega
  exact absurd (ep ▸ hp) (not_practical 3195 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `2759 = 9314 - polygonal 30` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f30 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 30 = 9314) : False := by
  have hc : polygonal 30 = 6555 := by decide
  have ep : p = 2759 := by omega
  exact absurd (ep ▸ hp) (not_practical 2759 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `2308 = 9314 - polygonal 31` is not practical: `8` is no sum of distinct divisors of it. -/
private theorem f31 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 31 = 9314) : False := by
  have hc : polygonal 31 = 7006 := by decide
  have ep : p = 2308 := by omega
  exact absurd (ep ▸ hp) (not_practical 2308 8 [1, 2, 4] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `1842 = 9314 - polygonal 32` is not practical: `13` is no sum of distinct divisors of it. -/
private theorem f32 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 32 = 9314) : False := by
  have hc : polygonal 32 = 7472 := by decide
  have ep : p = 1842 := by omega
  exact absurd (ep ▸ hp) (not_practical 1842 13 [1, 2, 3, 6] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `1361 = 9314 - polygonal 33` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f33 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 33 = 9314) : False := by
  have hc : polygonal 33 = 7953 := by decide
  have ep : p = 1361 := by omega
  exact absurd (ep ▸ hp) (not_practical 1361 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `865 = 9314 - polygonal 34` is not practical: `2` is no sum of distinct divisors of it. -/
private theorem f34 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 34 = 9314) : False := by
  have hc : polygonal 34 = 8449 := by decide
  have ep : p = 865 := by omega
  exact absurd (ep ▸ hp) (not_practical 865 2 [1] (by omega) (by decide) (by decide))

set_option maxRecDepth 2000000 in
/-- `354 = 9314 - polygonal 35` is not practical: `13` is no sum of distinct divisors of it. -/
private theorem f35 (p : ℕ) (hp : IsPractical p) (heq : p + polygonal 35 = 9314) : False := by
  have hc : polygonal 35 = 8960 := by decide
  have ep : p = 354 := by omega
  exact absurd (ep ▸ hp) (not_practical 354 13 [1, 2, 3, 6] (by omega) (by decide) (by decide))

theorem step_proof : OMA.R_oeis_a373634_R1.H1 := by
  refine ⟨by decide, fun h => ?_⟩
  obtain ⟨p, k, hp, heq⟩ := h
  have hk : k ≤ 35 := by
    by_contra h2
    have h1 : 36 ≤ k := by omega
    have h3 : 527 ≤ 15 * k - 13 := by omega
    have h4 : 18972 ≤ k * (15 * k - 13) := Nat.mul_le_mul h1 h3
    have h5 : 9486 ≤ polygonal k := by
      show 9486 ≤ k * (15 * k - 13) / 2
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have key : ∀ x ∈ List.range 36,
      ∀ (p k : ℕ) (hp : IsPractical p) (heq : p + polygonal x = 9314), False := by
    intro x hx
    have hb : x < 36 := List.mem_range.mp hx
    interval_cases x
    · intro p k hp heq
      exact f0 p hp heq
    · intro p k hp heq
      exact f1 p hp heq
    · intro p k hp heq
      exact f2 p hp heq
    · intro p k hp heq
      exact f3 p hp heq
    · intro p k hp heq
      exact f4 p hp heq
    · intro p k hp heq
      exact f5 p hp heq
    · intro p k hp heq
      exact f6 p hp heq
    · intro p k hp heq
      exact f7 p hp heq
    · intro p k hp heq
      exact f8 p hp heq
    · intro p k hp heq
      exact f9 p hp heq
    · intro p k hp heq
      exact f10 p hp heq
    · intro p k hp heq
      exact f11 p hp heq
    · intro p k hp heq
      exact f12 p hp heq
    · intro p k hp heq
      exact f13 p hp heq
    · intro p k hp heq
      exact f14 p hp heq
    · intro p k hp heq
      exact f15 p hp heq
    · intro p k hp heq
      exact f16 p hp heq
    · intro p k hp heq
      exact f17 p hp heq
    · intro p k hp heq
      exact f18 p hp heq
    · intro p k hp heq
      exact f19 p hp heq
    · intro p k hp heq
      exact f20 p hp heq
    · intro p k hp heq
      exact f21 p hp heq
    · intro p k hp heq
      exact f22 p hp heq
    · intro p k hp heq
      exact f23 p hp heq
    · intro p k hp heq
      exact f24 p hp heq
    · intro p k hp heq
      exact f25 p hp heq
    · intro p k hp heq
      exact f26 p hp heq
    · intro p k hp heq
      exact f27 p hp heq
    · intro p k hp heq
      exact f28 p hp heq
    · intro p k hp heq
      exact f29 p hp heq
    · intro p k hp heq
      exact f30 p hp heq
    · intro p k hp heq
      exact f31 p hp heq
    · intro p k hp heq
      exact f32 p hp heq
    · intro p k hp heq
      exact f33 p hp heq
    · intro p k hp heq
      exact f34 p hp heq
    · intro p k hp heq
      exact f35 p hp heq
  exact key k (List.mem_range.mpr (by omega)) p k hp heq

end OMA.P_oeis_a373634_R1_H1

theorem OMA.solution : OMA.R_oeis_a373634_R1.H1 := OMA.P_oeis_a373634_R1_H1.step_proof
