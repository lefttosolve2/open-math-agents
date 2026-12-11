import OMAReductions.R_OeisA108129_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-! Primality of the sixteen witnesses by the Lucas–Lehmer–Riesel test. -/

/-- Iterate the trace doubling map modulo `N`, starting from `a`. -/
private def traceMod (N : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | r + 1, a => traceMod N r ((a * a + (N - 2)) % N)

/-- Adjacent Lucas traces modulo `N` with initial values 2 and 3.
For an index with at most `bits` binary digits, the recursion uses
`V_{2j} = V_j² - 2` and `V_{2j+1} = V_j V_{j+1} - 3`. -/
private def lucasPair (N : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (2, 3)
  | bits + 1, k =>
    let (a, b) := lucasPair N bits (k / 2)
    let oddTrace := (a * b + (N - 3)) % N
    if k % 2 = 0 then ((a * a + (N - 2)) % N, oddTrace)
    else (oddTrace, (b * b + (N - 2)) % N)

private theorem traceMod_cast {F : Type*} [CommRing F] {N : ℕ} (hN : 2 ≤ N)
    (f : ZMod N →+* F) (r a : ℕ) (x y : F) (hxy : x * y = 1) (ha : (a : F) = x + y) :
    (traceMod N r a : F) = x ^ (2 ^ r) + y ^ (2 ^ r) := by
  have hmod (b : ℕ) : ((b % N : ℕ) : F) = b := by
    simpa only [map_natCast] using congrArg f (ZMod.natCast_mod b N)
  have hzero : (N : F) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg f (ZMod.natCast_self N)
  induction r generalizing a x y with
  | zero => simpa [traceMod] using ha
  | succ r ih =>
    have hstep : (((a * a + (N - 2)) % N : ℕ) : F) = x ^ 2 + y ^ 2 := by
      rw [hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hN, hzero, Nat.cast_ofNat, ha]
      linear_combination 2 * hxy
    have hprod : x ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hxy, one_pow]
    rw [traceMod, ih _ _ _ hprod hstep]
    simp only [pow_succ' (2 : ℕ) r, pow_mul]

/-- A zero trace forces exact order `2^(r+2)`. Frobenius fixes the sum and
product of the two roots, so it fixes or interchanges them. -/
private theorem trace_order_bound {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : 2 < p) {a x y : F} (ha : a ^ p = a) (hs : x + y = a) (hxy : x * y = 1)
    {r : ℕ} (hz : x ^ (2 ^ r) + y ^ (2 ^ r) = 0) :
    2 ^ (r + 2) ≤ p + 1 := by
  have : Fact (2 < p) := ⟨hp⟩
  have hprod : x ^ (2 ^ r) * y ^ (2 ^ r) = 1 := by rw [← mul_pow, hxy, one_pow]
  have hneg : x ^ (2 ^ (r + 1)) = -1 := by
    rw [pow_succ (2 : ℕ) r, pow_mul]
    linear_combination x ^ (2 ^ r) * hz - hprod
  have horder : orderOf x = 2 ^ (r + 2) := by
    apply orderOf_eq_prime_pow (p := 2) (n := r + 1)
    · rw [hneg]
      exact CharP.neg_one_ne_one F p
    · rw [pow_succ (2 : ℕ) (r + 1), pow_mul, hneg]
      norm_num
  have hfrobSum : x ^ p + y ^ p = x + y := by rw [← add_pow_char, hs, ha]
  have hfrobProd : x ^ p * y ^ p = 1 := by rw [← mul_pow, hxy, one_pow]
  have hfrob : (x ^ p - x) * (x ^ p - y) = 0 := by
    linear_combination x ^ p * hfrobSum - hfrobProd + hxy
  rcases mul_eq_zero.mp hfrob with hx | hx
  · have hx0 : x ≠ 0 := by
      intro h
      simp [h] at hxy
    have hxpow : x ^ (p - 1) = 1 := by
      apply mul_right_cancel₀ hx0
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), sub_eq_zero.mp hx, one_mul]
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hxpow
    rw [horder] at hdiv
    exact (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  · have hxpow : x ^ (p + 1) = 1 := by rw [pow_succ, sub_eq_zero.mp hx, mul_comm, hxy]
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hxpow
    rw [horder] at hdiv
    exact Nat.le_of_dvd (by omega) hdiv

/-- A composite modulus has a prime factor at most its square root, whereas
a zero Lucas trace requires every prime factor to be at least `2^(r+2) - 1`. -/
private theorem prime_of_trace {N r a : ℕ} (hN : 2 ≤ N) (hOdd : ¬ 2 ∣ N)
    (hSize : N < (2 ^ (r + 2) - 1) ^ 2) (htrace : traceMod N r a = 0) : N.Prime := by
  by_contra hprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hp2 : 2 < p := hp.two_le.lt_of_ne' fun h => hOdd (h ▸ hpN)
  have : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* F := algebraMap (ZMod p) F
  have : CharP F p := charP_of_injective_ringHom ι.injective p
  have htwo : (2 : F) ≠ 0 := by
    change (↑(2 : ℕ) : F) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp2
      ((CharP.cast_eq_zero_iff F p 2).mp h)
  have hfixed : (a : F) ^ p = (a : F) := by
    rw [← map_natCast ι a, ← map_pow, ZMod.pow_card]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((a : F) ^ 2 - 4) (by decide : 0 < 2)
  let x : F := ((a : F) + d) * (2 : F)⁻¹
  let y : F := ((a : F) - d) * (2 : F)⁻¹
  have hinv : (2 : F) * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ htwo
  have hsum : x + y = (a : F) := by
    calc
      _ = (a : F) * (2 * (2 : F)⁻¹) := by dsimp [x, y]; ring
      _ = _ := by rw [hinv, mul_one]
  have hprod : x * y = 1 := by
    calc
      _ = ((a : F) ^ 2 - d ^ 2) * ((2 : F)⁻¹) ^ 2 := by dsimp [x, y]; ring
      _ = (2 * (2 : F)⁻¹) ^ 2 := by rw [hd]; ring
      _ = _ := by rw [hinv, one_pow]
  have hz := traceMod_cast hN (ZMod.castHom hpN F) r a x y hprod hsum.symm
  rw [htrace, Nat.cast_zero] at hz
  have hbound := trace_order_bound hp2 hfixed hsum hprod hz.symm
  have hle : 2 ^ (r + 2) - 1 ≤ p := by omega
  have hsq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hprime
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hsq)) hSize

private theorem witness (k m : ℕ) (hk : 0 < k) (hkSmall : k < 2 ^ 19) (hm : 512 < m)
    (htrace : let N := k * 2 ^ m - 1; traceMod N (m - 2) (lucasPair N 19 k).1 = 0) :
    ∃ m : ℕ, 512 < m ∧ (k * 2 ^ m - 1).Prime := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = r + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at htrace
  have hkPow := hkSmall.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 19 ≤ r))
  have hpow : 2 ^ (r + 2) = 4 * 2 ^ r := by rw [pow_add]; ring
  have ht : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hn : 4 ≤ k * 2 ^ (r + 2) :=
    (show 4 ≤ 2 ^ (r + 2) by omega).trans (Nat.le_mul_of_pos_left _ hk)
  have hmul : k * 2 ^ (r + 2) ≤ (2 * 2 ^ r) ^ 2 := by
    calc
      _ ≤ 2 ^ r * 2 ^ (r + 2) := Nat.mul_le_mul_right _ hkPow
      _ = _ := by rw [hpow]; ring
  have hle : 2 * 2 ^ r ≤ 2 ^ (r + 2) - 1 := by omega
  refine ⟨r + 2, hm, prime_of_trace (by omega) ?_ ?_ htrace⟩
  · rw [hpow, show k * (4 * 2 ^ r) = 2 * (k * (2 * 2 ^ r)) by ring]
    exact Nat.two_not_dvd_two_mul_sub_one (by positivity)
  · exact lt_of_lt_of_le (by omega) (hmul.trans (Nat.pow_le_pow_left hle 2))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA108129_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness 8681 8458 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 44669 8560 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 74519 7260 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 122879 8812 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 179047 5593 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 204397 8673 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 234329 4476 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 266459 8852 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 285793 7115 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 326047 8801 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 342209 4312 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 413347 5013 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 450553 4883 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 464309 4184 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 477611 4598 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact witness 492277 5209 (by decide) (by decide) (by decide) (by decide +kernel)
