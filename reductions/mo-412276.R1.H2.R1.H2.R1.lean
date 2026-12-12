import OMAReductions.R_mo_412276_R1_H2_R1

-- Reduction mo-412276.R1.H2.R1.H2.R1 of step mo-412276.R1.H2.R1.H2
-- Credit: @para1lel

/-!
The kernel checks the trajectories for exponents 81 through 256. Beyond that
window, the even and odd exponents give two families with denominator eight.
In each family the displayed iterate follows from `9^k ≡ 1 (mod 8)`.
-/

namespace OMA.R_mo_412276_R1_H2_R1_H2_R1

open OMA.S_mo_412276 Function

private theorem nine_mod_eight (k : ℕ) : 9 ^ k % 8 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem even_prefix (k : ℕ) :
    T^[2] ((3 * 9 ^ k + 1) / 4) = (9 ^ (k + 1) + 7) / 8 := by
  let q := 9 ^ k / 8
  have h : 9 ^ k = 8 * q + 1 := by
    dsimp [q]
    have := nine_mod_eight k
    omega
  have hstart : (3 * 9 ^ k + 1) / 4 = 6 * q + 1 := by omega
  have hone : T (6 * q + 1) = 18 * q + 4 := by
    simp only [T, if_neg (by omega : (6 * q + 1) % 2 ≠ 0)]
    omega
  have htwo : T (18 * q + 4) = 9 * q + 2 := by
    simp only [T, if_pos (by omega : (18 * q + 4) % 2 = 0)]
    omega
  change T (T ((3 * 9 ^ k + 1) / 4)) = _
  rw [hstart, hone, htwo, pow_succ, h]
  omega

private theorem odd_prefix (k : ℕ) :
    T^[3] ((9 ^ (k + 1) + 1) / 2) = (3 * 9 ^ (k + 1) + 5) / 8 := by
  let q := 9 ^ (k + 1) / 8
  have h : 9 ^ (k + 1) = 8 * q + 1 := by
    dsimp [q]
    have := nine_mod_eight (k + 1)
    omega
  have hstart : (9 ^ (k + 1) + 1) / 2 = 4 * q + 1 := by omega
  have hone : T (4 * q + 1) = 12 * q + 4 := by
    simp only [T, if_neg (by omega : (4 * q + 1) % 2 ≠ 0)]
    omega
  have htwo : T (12 * q + 4) = 6 * q + 2 := by
    simp only [T, if_pos (by omega : (12 * q + 4) % 2 = 0)]
    omega
  have hthree : T (6 * q + 2) = 3 * q + 1 := by
    simp only [T, if_pos (by omega : (6 * q + 2) % 2 = 0)]
    omega
  change T (T (T ((9 ^ (k + 1) + 1) / 2))) = _
  rw [hstart, hone, htwo, hthree, h]
  omega

private theorem iterate_rec (j n : ℕ) :
    Nat.rec n (fun _ m => T m) j = T^[j] n := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply']
    exact congrArg T ih

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem finite_block (block : Fin 11) :
    (List.range 16).all (fun i =>
      let x := 81 + 16 * block.val + i
      let seed := if x % 2 = 0 then (3 ^ (x + 1) + 1) / 4 else (3 ^ (x + 1) + 1) / 2
      let m := Nat.rec seed (fun _ n => T n) 2600
      m == 1 || m == 2 || m == 4) = true := by
  fin_cases block <;> decide +kernel

private theorem finite_window {x : ℕ} (lo : 80 < x) (hi : x ≤ 256) :
    ∃ j : ℕ, T^[j] (if x % 2 = 0 then (3 ^ (x + 1) + 1) / 4 else (3 ^ (x + 1) + 1) / 2) = 1 := by
  let t := x - 81
  let block : Fin 11 := ⟨t / 16, by dsimp [t]; omega⟩
  have hx : 81 + 16 * block.val + t % 16 = x := by dsimp [block, t]; omega
  have h := List.all_eq_true.mp (finite_block block) (t % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  dsimp only at h
  rw [hx, iterate_rec] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact ⟨2600, h⟩
  · exact ⟨1 + 2600, by rw [iterate_add_apply, h]; decide⟩
  · exact ⟨2 + 2600, by rw [iterate_add_apply, h]; decide⟩

/-- The normalized seed for even exponents strictly beyond the checked window. -/
def H1 : Prop := ∀ k : ℕ, 129 ≤ k → ∃ j : ℕ, T^[j] ((9 ^ (k + 1) + 7) / 8) = 1

/-- The normalized seed for odd exponents strictly beyond the checked window. -/
def H2 : Prop := ∀ k : ℕ, 128 ≤ k → ∃ j : ℕ, T^[j] ((3 * 9 ^ (k + 1) + 5) / 8) = 1

theorem main : H1 → H2 → OMA.R_mo_412276_R1_H2_R1.H2 := by
  intro evenTail oddTail x hx
  by_cases hfin : x ≤ 256
  · exact finite_window hx hfin
  let k := x / 2
  by_cases heven : x % 2 = 0
  · have hexp : x + 1 = 2 * k + 1 := by dsimp [k]; omega
    have hpow : 3 ^ (x + 1) = 3 * 9 ^ k := by
      rw [hexp, pow_succ, pow_mul]
      ring
    obtain ⟨j, hj⟩ := evenTail k (by dsimp [k]; omega)
    exact ⟨j + 2, by rw [if_pos heven, hpow, iterate_add_apply, even_prefix]; exact hj⟩
  · have hexp : x + 1 = 2 * (k + 1) := by dsimp [k]; omega
    have hpow : 3 ^ (x + 1) = 9 ^ (k + 1) := by rw [hexp, pow_mul]; rfl
    obtain ⟨j, hj⟩ := oddTail k (by dsimp [k]; omega)
    exact ⟨j + 3, by rw [if_neg heven, hpow, iterate_add_apply, odd_prefix]; exact hj⟩

end OMA.R_mo_412276_R1_H2_R1_H2_R1
