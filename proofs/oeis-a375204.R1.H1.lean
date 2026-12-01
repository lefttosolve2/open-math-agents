import OMAReductions.R_oeis_a375204_R1
import Mathlib

/-!
# Powers of two are record values of A375202 (OEIS A375204)

For every `k : ℕ`, we show that `m = 3 * 4 ^ k` witnesses `IsRecord (2 ^ k)`:
1. `3 * 4 ^ k = (2 ^ k)^2 + (2 ^ k)^2 + (2 ^ k)^2`, so `a (3 * 4 ^ k) ≤ 2 ^ k`.
2. By induction on `k`, any representation `3 * 4 ^ k = x^2 + y^2 + z^2` has `2 ^ k ≤ x`:
   for `k = 0`, `y^2 + z^2 ≠ 3` in `ℤ` so `x ≥ 1`; for `k + 1`, reducing modulo 4 forces
   `x, y, z` to all be even, reducing to `k`. Thus `a (3 * 4 ^ k) = 2 ^ k`.
3. For any `j < 3 * 4 ^ k`, either `a j = -1 < 2 ^ k`, or `j = x^2 + y^2 + z^2` for some
   `x : ℕ, y z : ℤ`, in which case `w = min x (min y.natAbs z.natAbs)` satisfies
   `3 * w^2 ≤ j < 3 * (2 ^ k)^2` and also represents `j` as a first square, giving
   `a j ≤ w < 2 ^ k`.
-/

open OMA.S_oeis_a375204
open scoped Classical

private lemma three_mul_four_pow_lower :
    ∀ (k : ℕ) (x : ℕ) (y z : ℤ),
      ((3 * 4 ^ k : ℕ) : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 → 2 ^ k ≤ x := by
  intro k
  induction k with
  | zero =>
    intro x y z h
    by_contra hlt
    have hx0 : x = 0 := by omega
    subst hx0
    simp only [pow_zero, mul_one, Nat.cast_ofNat, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add] at h
    have hy4 : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
      have : y % 2 = 0 ∨ y % 2 = 1 := Int.emod_two_eq_zero_or_one y
      rcases this with h0 | h1
      · left; obtain ⟨q, rfl⟩ : ∃ q, y = 2 * q := ⟨y / 2, by omega⟩; ring_nf; omega
      · right; obtain ⟨q, rfl⟩ : ∃ q, y = 2 * q + 1 := ⟨y / 2, by omega⟩; ring_nf; omega
    have hz4 : z ^ 2 % 4 = 0 ∨ z ^ 2 % 4 = 1 := by
      have : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z
      rcases this with h0 | h1
      · left; obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩; ring_nf; omega
      · right; obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q + 1 := ⟨z / 2, by omega⟩; ring_nf; omega
    omega
  | succ k ih =>
    intro x y z h
    have h4 : ((3 * 4 ^ (k + 1) : ℕ) : ℤ) = 4 * ((3 * 4 ^ k : ℕ) : ℤ) := by
      push_cast; ring
    rw [h4] at h
    have sq_mod4 : ∀ u : ℤ, u ^ 2 % 4 = 0 ∨ u ^ 2 % 4 = 1 := by
      intro u
      rcases Int.emod_two_eq_zero_or_one u with h0 | h1
      · left; obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q := ⟨u / 2, by omega⟩; ring_nf; omega
      · right; obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩; ring_nf; omega
    have hx4 := sq_mod4 (x : ℤ)
    have hy4 := sq_mod4 y
    have hz4 := sq_mod4 z
    have hxm : (x : ℤ) ^ 2 % 4 = 0 := by omega
    have hym : y ^ 2 % 4 = 0 := by omega
    have hzm : z ^ 2 % 4 = 0 := by omega
    have even_of_sq : ∀ u : ℤ, u ^ 2 % 4 = 0 → ∃ v : ℤ, u = 2 * v := by
      intro u hu
      rcases Int.emod_two_eq_zero_or_one u with h0 | h1
      · exact ⟨u / 2, by omega⟩
      · exfalso
        obtain ⟨q, rfl⟩ : ∃ q, u = 2 * q + 1 := ⟨u / 2, by omega⟩
        ring_nf at hu
        omega
    obtain ⟨x', hx'⟩ := even_of_sq (x : ℤ) hxm
    obtain ⟨y', hy'⟩ := even_of_sq y hym
    obtain ⟨z', hz'⟩ := even_of_sq z hzm
    have hx'_nn : 0 ≤ x' := by omega
    let xn : ℕ := x'.toNat
    have hxn_eq : (xn : ℤ) = x' := Int.toNat_of_nonneg hx'_nn
    have hx_eq : x = 2 * xn := by omega
    have hsub : ((3 * 4 ^ k : ℕ) : ℤ) = (xn : ℤ) ^ 2 + y' ^ 2 + z' ^ 2 := by
      rw [hx', hy', hz', ← hxn_eq] at h
      linarith
    have hle := ih xn y' z' hsub
    rw [pow_succ', hx_eq]
    omega

theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 := by
  intro k
  refine ⟨3 * 4 ^ k, ?_, ?_⟩
  · have hex : ∃ x : ℕ, ∃ y z : ℤ, ((3 * 4 ^ k : ℕ) : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := by
      refine ⟨2 ^ k, (2 ^ k : ℤ), (2 ^ k : ℤ), ?_⟩
      have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast
      rw [h4]
      ring
    rw [a, dif_pos hex]
    have hle : Nat.find hex ≤ 2 ^ k := by
      refine Nat.find_min' hex ⟨(2 ^ k : ℤ), (2 ^ k : ℤ), ?_⟩
      have h4 : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast
      rw [h4]
      ring
    have hge : 2 ^ k ≤ Nat.find hex := by
      obtain ⟨y, z, hyz⟩ := Nat.find_spec hex
      exact three_mul_four_pow_lower k (Nat.find hex) y z hyz
    have heq : Nat.find hex = 2 ^ k := le_antisymm hle hge
    rw [heq]
    push_cast
    rfl
  · intro j hj
    rw [a]
    split_ifs with h
    · obtain ⟨x, y, z, hxyz⟩ := h
      have h' : ∃ x : ℕ, ∃ y z : ℤ, (j : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := ⟨x, y, z, hxyz⟩
      let yn : ℕ := y.natAbs
      let zn : ℕ := z.natAbs
      have hy2 : y ^ 2 = (yn : ℤ) ^ 2 := by simp [yn]
      have hz2 : z ^ 2 = (zn : ℤ) ^ 2 := by simp [zn]
      let w : ℕ := min x (min yn zn)
      have hw_rep : ∃ u v : ℤ, (j : ℤ) = (w : ℤ) ^ 2 + u ^ 2 + v ^ 2 := by
        by_cases h1 : x ≤ min yn zn
        · have hw : w = x := min_eq_left h1
          exact ⟨y, z, by rw [hw]; exact hxyz⟩
        · have h2 : min yn zn ≤ x := le_of_not_ge h1
          have hw : w = min yn zn := min_eq_right h2
          by_cases h3 : yn ≤ zn
          · have hw' : w = yn := by rw [hw, min_eq_left h3]
            refine ⟨(x : ℤ), z, ?_⟩
            rw [hw', ← hy2]
            linarith
          · have hw' : w = zn := by rw [hw, min_eq_right (le_of_not_ge h3)]
            refine ⟨(x : ℤ), y, ?_⟩
            rw [hw', ← hz2]
            linarith
      have hfind_le : Nat.find h' ≤ w := Nat.find_min' h' hw_rep
      have hw_le_x : w ≤ x := min_le_left _ _
      have hw_le_y : w ≤ yn := (min_le_right _ _).trans (min_le_left _ _)
      have hw_le_z : w ≤ zn := (min_le_right _ _).trans (min_le_right _ _)
      have h3w : 3 * w ^ 2 < 3 * (2 ^ k) ^ 2 := by
        have hjz : (j : ℤ) = (x : ℤ) ^ 2 + (yn : ℤ) ^ 2 + (zn : ℤ) ^ 2 := by
          rw [← hy2, ← hz2]; exact hxyz
        have hj_nat : j = x ^ 2 + yn ^ 2 + zn ^ 2 := by exact_mod_cast hjz
        have h4 : 4 ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4] at hj
        have hwx : w ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hw_le_x 2
        have hwy : w ^ 2 ≤ yn ^ 2 := Nat.pow_le_pow_left hw_le_y 2
        have hwz : w ^ 2 ≤ zn ^ 2 := Nat.pow_le_pow_left hw_le_z 2
        omega
      have hw_lt : w < 2 ^ k := by
        by_contra hge
        have : (2 ^ k) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hlt : Nat.find h' < 2 ^ k := lt_of_le_of_lt hfind_le hw_lt
      exact_mod_cast hlt
    · have hpos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
      omega
