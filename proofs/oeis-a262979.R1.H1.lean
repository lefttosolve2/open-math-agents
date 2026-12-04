import OMAReductions.R_oeis_a262979_R1

-- Source of the representation predicate: statements/oeis-a262979.lean (Apache-2.0).
open OMA.S_oeis_a262979

private theorem phi_sq {y : ℕ} (hy : 0 < y) : (y ^ 2).totient = y * y.totient := by
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self, ← pow_two, Nat.mul_assoc, Nat.mul_comm y.totient y] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hy) h

private def pent (z : ℤ) : ℤ := z * (3 * z - 1) / 2

private theorem pent_bounds (z : ℤ) : z ≤ pent z ∧ -z ≤ pent z := by
  unfold pent
  have square_bound (z : ℤ) : z * z ≥ z := by
    rcases le_or_gt z 0 with hz | hz
    · nlinarith [sq_nonneg z]
    · nlinarith [mul_nonneg (show 0 ≤ z - 1 by omega) hz.le]
  have hpos : 2*z ≤ z * (3*z-1) := by nlinarith [square_bound z]
  have hneg : -(2*z) ≤ z * (3*z-1) := by nlinarith [square_bound (-z), sq_nonneg z]
  constructor <;> omega

private theorem finite_reps (n : ℕ) : {t : ℕ × ℕ × ℤ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    (Set.finite_Icc (-(n : ℤ)) (n : ℤ)))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hy, he⟩
  change 0 < y at hy
  change (x : ℤ)^4 + ((y^2).totient : ℤ) + pent z = n at he
  have hz := pent_bounds z
  have hp : 0 ≤ pent z := by omega
  have hx : x ≤ x ^ 4 := Nat.le_self_pow (by decide) x
  have hxy : x ^ 4 + (y^2).totient ≤ n := by exact_mod_cast (show
    (x : ℤ)^4 + ((y^2).totient : ℤ) ≤ n by omega)
  have hyt : y ≤ (y^2).totient := by
    rw [phi_sq hy]
    exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hy)
  change x ≤ n ∧ y ≤ n ∧ - (n : ℤ) ≤ z ∧ z ≤ n
  have hx0 : 0 ≤ (x : ℤ)^4 := by positivity
  exact ⟨by omega, by omega, by omega, by omega⟩

-- A set bit at m contributes a set bit at m + f i for each i < k.
private def shifts (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (bits <<< f k) ||| shifts f bits k

private theorem shifts_sound {f : ℕ → ℕ} {bits k n : ℕ}
    (h : (shifts f bits k).testBit n = true) :
    ∃ i m, bits.testBit m = true ∧ f i + m = n := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    simp only [shifts, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hle, hb⟩ | h
    · exact ⟨k, n - f k, hb, by omega⟩
    · exact ih h

private def totTerm (i : ℕ) := (i+1) * (i+1).totient
private def penTerm (i : ℕ) := (pent ((i : ℤ) - 44)).toNat
-- The search box uses x = 0..7, y = 1..41, and z = -44..44.
private def bits := shifts (fun x => x ^ 4) (shifts totTerm (shifts penTerm 1 89) 41) 8

set_option maxRecDepth 4096 in
private theorem covered : ((bits ||| 1) % 2^3001) = 2^3001 - 1 := by decide +kernel

private theorem bit_set {n : ℕ} (hn : 0 < n) (hmax : n ≤ 3000) : bits.testBit n = true := by
  have h := congrArg (fun v : ℕ => v.testBit n) covered
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    show n < 3001 by omega, decide_true, Bool.true_and] at h
  have h1 : (1 : ℕ).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
    omega
  simpa [h1] using h

theorem OMA.solution : OMA.R_oeis_a262979_R1.H1 := by
  intro n hn hmax
  obtain ⟨x, m, hm, hx⟩ := shifts_sound (bit_set hn hmax)
  obtain ⟨i, k, hk, hi⟩ := shifts_sound hm
  obtain ⟨j, r, hr, hj⟩ := shifts_sound hk
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
  let z : ℤ := (j : ℤ) - 44
  have hp := pent_bounds z
  have hz : 0 ≤ pent z := by omega
  apply (Set.ncard_pos (finite_reps n)).mpr
  refine ⟨⟨x, i + 1, z⟩, Nat.succ_pos _, ?_⟩
  change (x : ℤ)^4 + (((i + 1)^2).totient : ℤ) + pent z = n
  rw [phi_sq (Nat.succ_pos i), ← Int.toNat_of_nonneg hz]
  exact_mod_cast (show x^4 + totTerm i + penTerm j = n by omega)
