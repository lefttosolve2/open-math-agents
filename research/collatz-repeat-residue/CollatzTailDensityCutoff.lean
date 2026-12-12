import CollatzTailDensity

namespace CollatzTailDensity

open Function

/-- The product bound is valid while the prefix avoids the finite cutoff. -/
theorem product_above_cutoff (t x : ℕ)
    (h : ∀ i < t, 256 ≤ shortcut^[i] x) :
    (2 ^ t * 256 ^ oddCount t x) * shortcut^[t] x ≤ 769 ^ oddCount t x * x := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    let y := shortcut x
    have hx : 256 ≤ x := by simpa using h 0 (by omega)
    have htail : ∀ i < t, 256 ≤ shortcut^[i] y := by
      intro i hi
      simpa only [Function.iterate_succ_apply, y] using h (i + 1) (by omega)
    have hp := ih y htail
    let o := oddCount t y
    let z := shortcut^[t] y
    change (2 ^ t * 256 ^ o) * z ≤ 769 ^ o * y at hp
    rw [Function.iterate_succ_apply]
    change (2 ^ (t + 1) * 256 ^ oddCount (t + 1) x) * z ≤
      769 ^ oddCount (t + 1) x * x
    by_cases he : x % 2 = 0
    · have hcount : oddCount (t + 1) x = o := by simp [oddCount, he, o, y]
      have hy : 2 * y ≤ x := by dsimp [y, shortcut]; rw [if_pos he]; omega
      rw [hcount, Nat.pow_succ]
      calc
        (2 ^ t * 2 * 256 ^ o) * z = 2 * ((2 ^ t * 256 ^ o) * z) := by ac_rfl
        _ ≤ 2 * (769 ^ o * y) := Nat.mul_le_mul_left _ hp
        _ = 769 ^ o * (2 * y) := by ac_rfl
        _ ≤ 769 ^ o * x := Nat.mul_le_mul_left _ hy
    · have hcount : oddCount (t + 1) x = o + 1 := by
        simp [oddCount, he, o, y, Nat.add_comm]
      have hy : 512 * y ≤ 769 * x := by
        dsimp [y, shortcut]
        rw [if_neg he]
        omega
      rw [hcount, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      calc
        (2 ^ t * 2 * (256 ^ o * 256)) * z =
            (2 * 256) * ((2 ^ t * 256 ^ o) * z) := by ac_rfl
        _ ≤ 512 * (769 ^ o * y) := Nat.mul_le_mul_left _ hp
        _ = 769 ^ o * (512 * y) := by ac_rfl
        _ ≤ 769 ^ o * (769 * x) := Nat.mul_le_mul_left _ hy
        _ = 769 ^ o * 769 * x := by ac_rfl

theorem densitySlack_hits_cutoff (x : ℕ) (hs : DensitySlack x) :
    ∃ t, shortcut^[t] x < 256 := by
  by_cases found : ∃ t, shortcut^[t] x < 256
  · exact found
  exfalso
  have h (t : ℕ) : 256 ≤ shortcut^[t] x :=
    Nat.le_of_not_gt (fun ht => found ⟨t, ht⟩)
  obtain ⟨b, hb, hslack⟩ := hs
  let D := x ^ 17
  obtain ⟨t, ht, hscaled⟩ := hslack (b * D)
  let o := oddCount t x
  let y := shortcut^[t] x
  have hm : b * (27 * o + D) ≤ b * (17 * t) := by
    rw [Nat.mul_add]
    change b * (27 * o) + t ≤ b * (17 * t) at hscaled
    omega
  have htime : 27 * o + D ≤ 17 * t := Nat.le_of_mul_le_mul_left hm hb
  have hy : 1 ≤ y := by have := h t; dsimp [y]; omega
  have hp : (2 ^ t * 256 ^ o) * y ≤ 769 ^ o * x :=
    product_above_cutoff t x (fun i _ => h i)
  have hpow := Nat.pow_le_pow_left hp 17
  simp only [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hconstant : 769 ^ 17 ≤ 2 ^ 27 * 256 ^ 17 := by decide
  have hbound : 769 ^ (o * 17) ≤ 2 ^ (27 * o) * 256 ^ (o * 17) := by
    have hh := Nat.pow_le_pow_left hconstant o
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 17 o] using hh
  have hscale : 2 ^ (27 * o + D) ≤ 2 ^ (t * 17) :=
    Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hlower : 2 ^ (27 * o + D) * 256 ^ (o * 17) ≤
      (2 ^ (t * 17) * 256 ^ (o * 17)) * y ^ 17 := by
    calc
      _ ≤ 2 ^ (t * 17) * 256 ^ (o * 17) := Nat.mul_le_mul_right _ hscale
      _ ≤ _ := by
        have hyy : 1 ≤ y ^ 17 := Nat.pow_pos hy
        simpa using Nat.mul_le_mul_left (2 ^ (t * 17) * 256 ^ (o * 17)) hyy
  have combined : (2 ^ (27 * o) * 256 ^ (o * 17)) * 2 ^ D ≤
      (2 ^ (27 * o) * 256 ^ (o * 17)) * D := by
    rw [← show 2 ^ (27 * o + D) * 256 ^ (o * 17) =
      (2 ^ (27 * o) * 256 ^ (o * 17)) * 2 ^ D by
        simp only [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm]]
    exact hlower.trans (hpow.trans (Nat.mul_le_mul_right _ hbound))
  have hf : 0 < 2 ^ (27 * o) * 256 ^ (o * 17) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hcontra : 2 ^ D ≤ D := Nat.le_of_mul_le_mul_left combined hf
  exact (Nat.not_le_of_gt (Nat.lt_two_pow_self)) hcontra

theorem shortcut_pos (x : ℕ) (hx : 0 < x) : 0 < shortcut x := by
  unfold shortcut
  split <;> omega

theorem shortcut_iterate_pos (x t : ℕ) (hx : 0 < x) : 0 < shortcut^[t] x := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (shortcut x) (shortcut_pos x hx)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem short_orbit_table :
    (List.range 255).all (fun i => decide
      (shortcut^[150] (i + 1) = 1 ∨ shortcut^[150] (i + 1) = 2)) = true := by
  decide

theorem small_seed_hits_one (x : ℕ) (hx : 0 < x) (hsmall : x < 256) :
    ∃ t, shortcut^[t] x = 1 := by
  have hmem : x - 1 ∈ List.range 255 := List.mem_range.mpr (by omega)
  have hcase := of_decide_eq_true (List.all_eq_true.mp short_orbit_table _ hmem)
  rw [show x - 1 + 1 = x by omega] at hcase
  rcases hcase with h1 | h2
  · exact ⟨150, h1⟩
  · refine ⟨151, ?_⟩
    rw [show 151 = 1 + 150 by decide, Function.iterate_add_apply, h2]
    decide

theorem densitySlack_hits_one (x : ℕ) (hx : 0 < x) (hs : DensitySlack x) :
    ∃ t, shortcut^[t] x = 1 := by
  obtain ⟨i, hi⟩ := densitySlack_hits_cutoff x hs
  obtain ⟨j, hj⟩ := small_seed_hits_one (shortcut^[i] x) (shortcut_iterate_pos x i hx) hi
  exact ⟨j + i, by rw [Function.iterate_add_apply, hj]⟩

theorem oddCount_add (a b x : ℕ) :
    oddCount (a + b) x = oddCount a x + oddCount b (shortcut^[a] x) := by
  induction a generalizing x with
  | zero => simp [oddCount]
  | succ a ih =>
    rw [Nat.succ_add, oddCount, oddCount, Function.iterate_succ_apply, ih]
    omega

theorem oddCount_le (t x : ℕ) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    have ht := ih (shortcut x)
    rw [oddCount]
    split <;> omega

theorem oddCount_one_cycle (s : ℕ) : oddCount (2 * s) 1 = s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 + 2 * s by omega, oddCount_add,
      show shortcut^[2] 1 = 1 by decide, show oddCount 2 1 = 1 by decide, ih]
    omega

theorem hits_one_densitySlack (x i : ℕ) (hi : shortcut^[i] x = 1) :
    DensitySlack x := by
  refine ⟨1, by decide, fun N => ⟨i + 2 * (N + 11 * i), by omega, ?_⟩⟩
  rw [oddCount_add, hi, oddCount_one_cycle]
  have h := oddCount_le i x
  omega

theorem densitySlack_iff_hits_one (x : ℕ) (hx : 0 < x) :
    DensitySlack x ↔ ∃ t, shortcut^[t] x = 1 := by
  exact ⟨densitySlack_hits_one x hx, fun ⟨i, hi⟩ => hits_one_densitySlack x i hi⟩

theorem small_tail_densitySlack (v : ℕ) (hv : 0 < v) (hsmall : v < 256) :
    DensitySlack v :=
  (densitySlack_iff_hits_one v hv).mpr (small_seed_hits_one v hv hsmall)

theorem small_tail_residual (v k e : ℕ) (hv : 0 < v) (hsmall : v < 256) :
    ∃ m, 27 * m + 39 + 10 * k ≤ 44 * evenCount m v + 17 * e :=
  residue27_residual v k e (small_tail_densitySlack v hv hsmall)

-- q = 9 gives the eligible seed 36,891, with k = 0, e = 2 and positive debt 5.
set_option maxRecDepth 10000 in
theorem residue27_q9_densitySlack : DensitySlack 44321 :=
  hits_one_densitySlack 44321 49 (by decide)

end CollatzTailDensity

#print axioms CollatzTailDensity.product_above_cutoff
#print axioms CollatzTailDensity.densitySlack_hits_cutoff
#print axioms CollatzTailDensity.small_seed_hits_one
#print axioms CollatzTailDensity.densitySlack_iff_hits_one
#print axioms CollatzTailDensity.small_tail_residual
#print axioms CollatzTailDensity.residue27_q9_densitySlack
