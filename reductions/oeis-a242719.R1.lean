import OMAStatements.S_oeis_a242719

/-!
The lower endpoint is p²+1, and primality of p²−2 attains it.
For the finite range a certified q ≥ p gives k = p*q+1.
The remaining semiprime constructions use q ≡ p modulo 3.
-/

namespace OMA.R_oeis_a242719_R1

open OMA.S_oeis_a242719 (pr)

private def gcdTest (b blocker n : ℕ) : Bool :=
  decide (b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1)

private theorem gcdTest_spec {b blocker n : ℕ} (hb : 1 ≤ b)
    (hdiv : ∀ d : ℕ, 1 ≤ d → d ≤ b → d ∣ blocker) (hfac : blocker ∣ b.factorial)
    (hlo : b < n) (hhi : n < (b + 1)^2) : gcdTest b blocker n = true ↔ n.Prime := by
  constructor
  · intro hh
    have hcop := (of_decide_eq_true hh : b < n ∧ n < (b + 1)^2 ∧ n.gcd blocker = 1).2.2
    by_contra hn
    have hmin := Nat.minFac_prime (by omega : n ≠ 1)
    have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have hb' : n.minFac ≤ b := by
      by_contra! h
      nlinarith only [hle, hhi, Nat.pow_le_pow_left (show b + 1 ≤ n.minFac by omega) 2]
    have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (hdiv _ hmin.pos hb')
    rw [hcop] at hd
    exact hmin.not_dvd_one hd
  · intro hn
    exact decide_eq_true ⟨hlo, hhi, (hn.coprime_factorial_of_lt hlo).coprime_dvd_right hfac⟩

private def blocker64 : ℕ := 1182266884102822267511361600

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_checked :
    ((List.range 64).all fun j => decide ((j + 1) ∣ blocker64)) = true := by decide

private theorem div_blocker64 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 64) : d ∣ blocker64 := by
  have h := List.all_eq_true.mp blocker64_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker64_dvd : blocker64 ∣ (64 : ℕ).factorial := by decide

private def blocker256 : ℕ := 16674490806895842671659008751776385350270324508909651849955453691538889375930032935391666564679008085339616000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_checked :
    ((List.range 256).all fun j => decide ((j + 1) ∣ blocker256)) = true := by decide

private theorem div_blocker256 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 256) : d ∣ blocker256 := by
  have h := List.all_eq_true.mp blocker256_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker256_dvd : blocker256 ∣ (256 : ℕ).factorial := by decide

private def blocker548 : ℕ := 69552652756972395182576996161304600859822737286384445079765648512170655409754252841606135201119447868582283313653110524836608402323377312621401538221797049062544963932024053725046446588699545604298063804445306211789241249707316248896000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem blocker548_checked :
    ((List.range 548).all fun j => decide ((j + 1) ∣ blocker548)) = true := by decide

private theorem div_blocker548 (d : ℕ) (hd : 1 ≤ d) (hb : d ≤ 548) : d ∣ blocker548 := by
  have h := List.all_eq_true.mp blocker548_checked (d - 1) (List.mem_range.mpr (by omega))
  have he : d - 1 + 1 = d := by omega
  rw [he] at h
  exact of_decide_eq_true h
set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem blocker548_dvd : blocker548 ∣ (548 : ℕ).factorial := by decide


private def primeTest (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime
  else if n ≤ 4096 then gcdTest 64 blocker64 n
  else if n ≤ 65536 then gcdTest 256 blocker256 n
  else gcdTest 548 blocker548 n

private theorem primeTest_spec {n : ℕ} (hn : n ≤ 300000) : primeTest n = true ↔ n.Prime := by
  unfold primeTest
  split_ifs with h64 h4096 h65536
  · exact decide_eq_true_iff
  · exact gcdTest_spec (by decide) div_blocker64 blocker64_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker256 blocker256_dvd (by omega) (by omega)
  · exact gcdTest_spec (by decide) div_blocker548 blocker548_dvd (by omega) (by omega)

private def Witness (p k : ℕ) : Prop := Even k ∧ k ≤ p ^ 4 ∧
  (k - 1).minFac < (k - 3).minFac ∧ p ≤ (k - 1).minFac

/-- The smallest possible witness is at least one more than the square of the threshold. -/
theorem lower_bound {p k : ℕ} (hp : 3 ≤ p)
    (hlt : (k - 1).minFac < (k - 3).minFac) (hmin : p ≤ (k - 1).minFac) :
    p ^ 2 + 1 ≤ k := by
  have hk : 3 < k := by
    by_contra! hb
    interval_cases k <;> norm_num [Nat.minFac] at hmin <;> omega
  have hn : ¬ (k - 1).Prime := by
    intro h
    rw [h.minFac_eq] at hlt
    have hv := Nat.minFac_le (show 0 < k - 3 by omega)
    omega
  have h := (Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  omega

private theorem minFac_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hle : p ≤ q) :
    (p * q).minFac = p := by
  have hm := Nat.minFac_prime (show p * q ≠ 1 by
    have h := Nat.mul_le_mul_left p hq.two_le
    rw [mul_comm p 2] at h
    have := hp.two_le
    omega)
  have hl : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p * q)) with h | h
  · exact ((hp.dvd_iff_eq hm.ne_one).mp h).symm
  · have he := (hq.dvd_iff_eq hm.ne_one).mp h
    omega

private theorem build {p q : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hq : q.Prime)
    (hlo : p ≤ q) (hhi : q < p ^ 3) (hr : (p * q - 2).Prime) : Witness p (p * q + 1) := by
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hmul : p * 3 ≤ p * q := Nat.mul_le_mul_left p (by omega)
  rw [mul_comm p 3] at hmul
  have hk : p * q + 1 ≤ p ^ 4 := by
    have h := (Nat.mul_lt_mul_of_pos_left hhi hp.pos).trans_eq (show p * p ^ 3 = p ^ 4 by ring)
    omega
  refine ⟨Nat.even_iff.mpr ?_, hk, ?_, ?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, hpodd, hqodd]
  · rw [show p * q + 1 - 1 = p * q by omega,
      show p * q + 1 - 3 = p * q - 2 by omega, minFac_product hp hq hlo, hr.minFac_eq]
    omega
  · rw [show p * q + 1 - 1 = p * q by omega, minFac_product hp hq hlo]

private def rows : Array ℕ := #[0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 23, 0, 13, 0, 0, 0, 23, 0, 19, 0, 0, 0, 41, 0, 0, 0, 0, 0, 29, 0, 61, 0,
  0, 0, 0, 0, 37, 0, 0, 0, 59, 0, 43, 0, 0, 0, 47, 0, 0, 0, 0, 0, 71, 0, 0, 0, 0, 0, 107, 0, 61, 0, 0, 0,
  0, 0, 73, 0, 0, 0, 71, 0, 97, 0, 0, 0, 0, 0, 109, 0, 0, 0, 113, 0, 0, 0, 0, 0, 89, 0, 0, 0, 0, 0, 0, 0,
  157, 0, 0, 0, 113, 0, 103, 0, 0, 0, 107, 0, 127, 0, 0, 0, 167, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 127, 0,
  0, 0, 131, 0, 0, 0, 0, 0, 149, 0, 139, 0, 0, 0, 0, 0, 0, 0, 0, 0, 179, 0, 163, 0, 0, 0, 0, 0, 163, 0, 0, 0,
  0, 0, 181, 0, 0, 0, 227, 0, 0, 0, 0, 0, 173, 0, 0, 0, 0, 0, 251, 0, 199, 0, 0, 0, 0, 0, 0, 0, 0, 0, 191, 0,
  223, 0, 0, 0, 257, 0, 229, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 211, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 223, 0,
  0, 0, 233, 0, 271, 0, 0, 0, 233, 0, 0, 0, 0, 0, 239, 0, 271, 0, 0, 0, 0, 0, 0, 0, 0, 0, 281, 0, 0, 0, 0, 0,
  257, 0, 0, 0, 0, 0, 443, 0, 0, 0, 0, 0, 389, 0, 373, 0, 0, 0, 0, 0, 307, 0, 0, 0, 353, 0, 337, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 293, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 337, 0, 0, 0, 389, 0, 313, 0, 0, 0, 389, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 439, 0, 0, 0, 0, 0, 337, 0, 0, 0, 0, 0, 0, 0, 0, 0, 353, 0, 457, 0, 0, 0,
  383, 0, 0, 0, 0, 0, 359, 0, 0, 0, 0, 0, 0, 0, 373, 0, 0, 0, 0, 0, 397, 0, 0, 0, 0, 0, 409, 0, 0, 0, 443, 0,
  0, 0, 0, 0, 419, 0, 0, 0, 0, 0, 0, 0, 439, 0, 0, 0, 431, 0, 0, 0, 0, 0, 0, 0, 439, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 479, 0, 421, 0, 0, 0, 0, 0, 0, 0, 0, 0, 461, 0, 487, 0, 0, 0, 0, 0, 487, 0, 0, 0, 443, 0, 0, 0, 0, 0,
  449, 0, 0, 0, 0, 0, 0, 0, 487, 0, 0, 0, 599, 0, 487, 0, 0, 0, 467, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 509, 0,
  0, 0, 0, 0, 0, 0, 499, 0, 0, 0, 491, 0, 0, 0, 0, 0, 0, 0, 571, 0, 0, 0, 587, 0, 0, 0, 0, 0, 557, 0, 0, 0]

private def checkAt (p q : ℕ) : Bool :=
  !primeTest p || p < 3 || (decide (p ≤ q ∧ q < p ^ 3 ∧ q ≤ 300000 ∧ p * q - 2 ≤ 300000) &&
    primeTest q && primeTest (p * q - 2))

private def checkBlock (j : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let p := 32 * j + i + 1
    checkAt p rows[p - 1]!

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : checkBlock 0 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : checkBlock 1 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : checkBlock 2 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : checkBlock 3 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : checkBlock 4 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : checkBlock 5 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : checkBlock 6 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : checkBlock 7 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : checkBlock 8 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : checkBlock 9 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : checkBlock 10 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : checkBlock 11 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block12 : checkBlock 12 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block13 : checkBlock 13 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block14 : checkBlock 14 = true := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem block15 : checkBlock 15 = true := by decide

private theorem checked (j : ℕ) (hj : j < 16) : checkBlock j = true := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

/-- The table certifies a witness for every odd prime through 512. -/
theorem finite_witness {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hb : p ≤ 512) :
    ∃ k, Witness p k := by
  let j := (p - 1) / 32
  let i := (p - 1) % 32
  have hj : j < 16 := by dsimp [j]; omega
  have hi : i < 32 := Nat.mod_lt _ (by decide)
  have ht := List.all_eq_true.mp (checked j hj) i (List.mem_range.mpr hi)
  have he : 32 * j + i + 1 = p := by dsimp [i, j]; omega
  change checkAt (32 * j + i + 1) rows[32 * j + i + 1 - 1]! = true at ht
  rw [he] at ht
  simp only [checkAt, (primeTest_spec (by omega : p ≤ 300000)).mpr hp, Bool.not_true,
    Bool.false_or, show ¬ p < 3 by omega, decide_false, Bool.and_eq_true_iff,
    decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hlo, hhi, hqu, hru⟩, hq⟩, hr⟩ := ht
  exact ⟨_, build hp hl ((primeTest_spec hqu).mp hq) hlo hhi ((primeTest_spec hru).mp hr)⟩

/-- The first possible witness works whenever p²−2 is prime. -/
theorem square_witness {p : ℕ} (hp : p.Prime) (hl : 3 ≤ p) (hr : (p ^ 2 - 2).Prime) :
    Witness p (p ^ 2 + 1) := by
  have hsq : p < p ^ 2 := by nlinarith only [hl, Nat.mul_le_mul_left p hl]
  have hcu : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by decide)
  simpa only [pow_two] using build hp hl hp le_rfl (hsq.trans hcu) (by simpa [pow_two] using hr)

private def Shift (p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q < p ^ 3 ∧ q % 3 = p % 3 ∧ (p * q - 2).Prime

/-- The first residue class after the square construction fails. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 512 < p → p % 3 = 1 → ¬ (p ^ 2 - 2).Prime → Shift p

/-- The second residue class after the square construction fails. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 512 < p → p % 3 = 2 → ¬ (p ^ 2 - 2).Prime → Shift p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242719.main := by
  intro h1 h2 n hn
  let p := pr n
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hl : 3 ≤ p := by
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < n - 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at h
    change 2 < p at h
    omega
  change ∃ k, Witness p k
  by_cases hb : p ≤ 512
  · exact finite_witness hp hl hb
  by_cases hr : (p ^ 2 - 2).Prime
  · exact ⟨_, square_witness hp hl hr⟩
  have hnd : ¬ 3 ∣ p := fun hd => hb (by
    have he := (hp.dvd_iff_eq (by decide : (3 : ℕ) ≠ 1)).mp hd
    omega)
  have hmod : p % 3 ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
  have hshift := if hm : p % 3 = 1 then h1 p hp (by omega) hm hr
    else h2 p hp (by omega) (by omega) hr
  obtain ⟨q, hq, hlt, hhi, _, hprime⟩ := hshift
  exact ⟨_, build hp hl hq hlt.le hhi hprime⟩

end OMA.R_oeis_a242719_R1
