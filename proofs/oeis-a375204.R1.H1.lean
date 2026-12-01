import OMAReductions.R_oeis_a375204_R1

namespace OMAProof.A375204

open OMA.S_oeis_a375204

private theorem squareModFour (x : ℤ) :
    x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rw [pow_two, Int.mul_emod]
  rcases h with h | h | h | h <;> rw [h]
  all_goals
    first
    | have h2 : x % 2 = 0 := by omega
      norm_num [h2]
    | have h2 : x % 2 = 1 := by omega
      norm_num [h2]

private theorem evenCoordinates (x y z : ℤ)
    (h : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0) :
    x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 := by
  have hsum : (x ^ 2 % 4 + y ^ 2 % 4 + z ^ 2 % 4) % 4 = 0 := by omega
  rw [squareModFour, squareModFour, squareModFour] at hsum
  split_ifs at hsum <;> omega

private theorem coordinateBound (k : ℕ) (x y z : ℤ) (hx : 0 ≤ x)
    (h : (3 : ℤ) * 4 ^ k = x ^ 2 + y ^ 2 + z ^ 2) : (2 : ℤ) ^ k ≤ x := by
  induction k generalizing x y z with
  | zero =>
    norm_num at h ⊢
    by_contra! hlt
    have hx0 : x = 0 := by omega
    subst x
    have hmod : (y ^ 2 % 4 + z ^ 2 % 4) % 4 = 3 := by norm_num at h; omega
    rw [squareModFour, squareModFour] at hmod
    split_ifs at hmod <;> omega
  | succ k ih =>
    have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by
      rw [← h, pow_succ]
      have hfactor : 3 * (4 ^ k * 4 : ℤ) = 4 * (3 * 4 ^ k) := by ring
      rw [hfactor]
      simp
    obtain ⟨hx2, hy2, hz2⟩ := evenCoordinates x y z hmod
    have xhalf : 2 * (x / 2) = x := by omega
    have yhalf : 2 * (y / 2) = y := by omega
    have zhalf : 2 * (z / 2) = z := by omega
    have hscaled : (3 : ℤ) * 4 ^ k =
        (x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 := by
      calc
        3 * 4 ^ k = (3 * 4 ^ (k + 1)) / 4 := by rw [pow_succ]; omega
        _ = ((2 * (x / 2)) ^ 2 + (2 * (y / 2)) ^ 2 + (2 * (z / 2)) ^ 2) / 4 := by
          rw [h, xhalf, yhalf, zhalf]
        _ = _ := by
          have hf : (2 * (x / 2)) ^ 2 + (2 * (y / 2)) ^ 2 + (2 * (z / 2)) ^ 2 =
              4 * ((x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2) := by ring
          rw [hf]
          simp
    have hsmall := ih (x / 2) (y / 2) (z / 2) (by omega) hscaled
    rw [pow_succ]
    omega

private theorem squareAbs (z : ℤ) : (z.natAbs : ℤ) ^ 2 = z ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

/-- The first occurrence of the record 2^k is at 3 * 4^k. -/
theorem powerOfTwoRecord (k : ℕ) : IsRecord ((2 : ℤ) ^ k) := by
  classical
  let m : ℕ := 3 * 4 ^ k
  have hpower : (4 : ℤ) ^ k = ((2 : ℤ) ^ k) ^ 2 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm 2 k, pow_mul]
  have hm : (m : ℤ) = 3 * ((2 : ℤ) ^ k) ^ 2 := by
    dsimp [m]
    rw [hpower]
  have hD : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by norm_cast
  have hwitness : (m : ℤ) = ((2 ^ k : ℕ) : ℤ) ^ 2 +
      ((2 : ℤ) ^ k) ^ 2 + ((2 : ℤ) ^ k) ^ 2 := by rw [hm, hD]; ring
  let hmrep : ∃ x : ℕ, ∃ y z : ℤ, (m : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 :=
    ⟨2 ^ k, (2 : ℤ) ^ k, (2 : ℤ) ^ k, hwitness⟩
  refine ⟨m, ?_, ?_⟩
  · rw [a, dif_pos hmrep]
    apply le_antisymm
    · have hle := Nat.find_min' hmrep ⟨(2 : ℤ) ^ k, (2 : ℤ) ^ k, hwitness⟩
      exact_mod_cast hle
    · obtain ⟨y, z, heq⟩ := Nat.find_spec hmrep
      exact coordinateBound k (Nat.find hmrep) y z (by positivity)
        (by rw [hpower]; exact hm.symm.trans heq)
  · intro j hj
    by_cases hjrep : ∃ x : ℕ, ∃ y z : ℤ, (j : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2
    · rw [a, dif_pos hjrep]
      have hrep := hjrep
      obtain ⟨x, y, z, hxyz⟩ := hrep
      have hpos : 0 ≤ (2 : ℤ) ^ k := by positivity
      let t : ℕ := Nat.find hjrep
      have hx : t ≤ x := Nat.find_min' hjrep ⟨y, z, hxyz⟩
      have hy : t ≤ y.natAbs := Nat.find_min' hjrep
        ⟨(x : ℤ), z, by rw [squareAbs]; linarith⟩
      have hz : t ≤ z.natAbs := Nat.find_min' hjrep
        ⟨(x : ℤ), y, by rw [squareAbs]; linarith⟩
      by_contra! hbad
      have hx' : (2 : ℤ) ^ k ≤ (x : ℤ) := hbad.trans (by exact_mod_cast hx)
      have hy' : (2 : ℤ) ^ k ≤ (y.natAbs : ℤ) := hbad.trans (by exact_mod_cast hy)
      have hz' : (2 : ℤ) ^ k ≤ (z.natAbs : ℤ) := hbad.trans (by exact_mod_cast hz)
      have hx2 := pow_le_pow_left₀ hpos hx' 2
      have hy2 := pow_le_pow_left₀ hpos hy' 2
      have hz2 := pow_le_pow_left₀ hpos hz' 2
      rw [squareAbs] at hy2 hz2
      have hj' : (j : ℤ) < (m : ℤ) := by exact_mod_cast hj
      linarith
    · rw [a, dif_neg hjrep]
      have hpos : 0 < (2 : ℤ) ^ k := by positivity
      omega

end OMAProof.A375204

theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 :=
  OMAProof.A375204.powerOfTwoRecord
