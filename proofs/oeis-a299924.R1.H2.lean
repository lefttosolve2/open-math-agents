import OMAReductions.R_oeis_a299924_R1

-- Step oeis-a299924.R1.H2. Credit: @SML1988.
-- @sashaMSU independently found the witnesses and the four-power search
-- in project team note 2264752. The sequence is due to Zhi-Wei Sun.

namespace A299924BaseCases

open OMA.S_oeis_a299924

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- Seven binary digits suffice for the square roots that can occur here. -/
private def smallRoot (v : ℕ) : ℕ :=
  [64, 32, 16, 8, 4, 2, 1].foldl (fun r k =>
    if (r + k) ^ 2 ≤ v then r + k else r) 0

private theorem smallRoot_square (w : ℕ) (h : w ≤ 68) : smallRoot (w ^ 2) = w := by
  interval_cases w <;> decide

/-- Search on each plane x + 2y + 3z = p. Once y and z are fixed,
    the nonnegative fourth coordinate can only be the integer square root. -/
private def check (n : ℕ) (wanted : Quad) : Bool :=
  [1, 4, 16, 64].all fun p =>
    (List.range (p / 3 + 1)).all fun z =>
      (List.range ((p - 3 * z) / 2 + 1)).all fun y =>
        let x := p - (2 * y + 3 * z)
        let s := x ^ 2 + y ^ 2 + z ^ 2
        let w := smallRoot (n ^ 2 - s)
        decide (s + w ^ 2 = n ^ 2 → (x, y, z, w) = wanted)

private theorem power_mem {n x y z w : ℕ} (hn : n ≤ 68)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (hp : IsPow4 (x + 2 * y + 3 * z)) :
    x + 2 * y + 3 * z ∈ ([1, 4, 16, 64] : List ℕ) := by
  have bound : (x + 2 * y + 3 * z) ^ 2 ≤
      14 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
    zify
    nlinarith [sq_nonneg (2 * (x : ℤ) - y), sq_nonneg (3 * (x : ℤ) - z),
      sq_nonneg (3 * (y : ℤ) - 2 * z), sq_nonneg (w : ℤ)]
  rw [hs] at bound
  have small : x + 2 * y + 3 * z < 256 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left h 2
    have h2 := Nat.pow_le_pow_left hn 2
    omega
  obtain ⟨j, hj⟩ := hp
  have hjlt : j < 4 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 4) h
    rw [hj] at small
    omega
  rw [hj]
  interval_cases j <;> decide

private theorem unique {n x y z w : ℕ} {wanted : Quad} (hn : n ≤ 68) (hw68 : w ≤ 68)
    (hc : check n wanted = true)
    (hs : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2)
    (hp : IsPow4 (x + 2 * y + 3 * z)) : (x, y, z, w) = wanted := by
  let p := x + 2 * y + 3 * z
  obtain hc₁ := List.all_eq_true.mp hc p (power_mem hn hs hp)
  have hz : z ∈ List.range (p / 3 + 1) := by
    apply List.mem_range.mpr
    dsimp [p]
    omega
  have hy : y ∈ List.range ((p - 3 * z) / 2 + 1) := by
    apply List.mem_range.mpr
    dsimp [p]
    omega
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hc₁ z hz) y hy)
  have hx : p - (2 * y + 3 * z) = x := by dsimp [p]; omega
  have hw : n ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) = w ^ 2 := by omega
  simp only [hx, hw, smallRoot_square w hw68] at h
  exact h hs

private theorem one {n : ℕ} (X Y Z W j : ℕ) (hn : n ≤ 68)
    (hw : X ≤ n ∧ Y ≤ n ∧ Z ≤ n ∧ W ≤ n)
    (hs : X ^ 2 + Y ^ 2 + Z ^ 2 + W ^ 2 = n ^ 2)
    (hp : X + 2 * Y + 3 * Z = 4 ^ j)
    (hc : check n (X, Y, Z, W) = true) : a n = 1 := by
  classical
  unfold a
  apply Finset.card_eq_one.mpr
  refine ⟨(X, Y, Z, W), Finset.ext ?_⟩
  rintro ⟨x, y, z, w⟩
  rw [Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨bounds, he, hp'⟩ := Finset.mem_filter.mp h
    simp only [Finset.mem_product, Finset.mem_range] at bounds
    exact unique hn (by omega) hc he hp'
  · intro ht
    simp only [Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    apply Finset.mem_filter.mpr
    refine ⟨?_, hs, j, hp⟩
    simp only [Finset.mem_product, Finset.mem_range]
    omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem baseCases : OMA.R_oeis_a299924_R1.H2 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply one 1 0 0 0 0 <;> decide +kernel
  · apply one 0 2 0 0 1 <;> decide +kernel
  · apply one 2 1 0 2 1 <;> decide +kernel
  · apply one 4 0 0 0 1 <;> decide +kernel
  · apply one 2 4 2 5 2 <;> decide +kernel
  · apply one 2 1 4 10 2 <;> decide +kernel
  · apply one 8 1 2 10 2 <;> decide +kernel
  · apply one 4 6 0 12 2 <;> decide +kernel
  · apply one 0 8 0 15 2 <;> decide +kernel
  · apply one 8 4 16 40 3 <;> decide +kernel
  · apply one 22 3 12 42 3 <;> decide +kernel
  · apply one 6 20 6 57 3 <;> decide +kernel
  · apply one 0 32 0 60 3 <;> decide +kernel

end A299924BaseCases

theorem OMA.solution : OMA.R_oeis_a299924_R1.H2 := A299924BaseCases.baseCases
