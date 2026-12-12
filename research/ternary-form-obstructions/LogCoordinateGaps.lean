import Mathlib.NumberTheory.Chebyshev
import SmallCoordinateCount

namespace TernaryObstructions.LogCoordinateGaps

/-- The part of lcm(1,...,K) supported on primes congruent to 3 modulo 4. -/
def inertPart (K : ℕ) : ℕ :=
  let L := Nat.lcmUpto K
  ∏ p ∈ L.primeFactors.filter (fun p => p % 4 = 3), p ^ (L.factorization p)

/-- Only primes congruent to 3 modulo 4 enter the modulus. Each contributes
the largest exponent with p^e at most K. -/
theorem inertPart_eq_prod (K : ℕ) : inertPart K =
    ∏ p ∈ (Nat.primesLE K).filter (fun p => p % 4 = 3), p ^ (p.log K) := by
  dsimp only [inertPart]
  rw [Nat.primeFactors_lcmUpto]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_lcmUpto K (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)]

theorem log_inertPart (K : ℕ) : Real.log (inertPart K) =
    ∑ p ∈ (Nat.primesLE K).filter (fun p => p % 4 = 3), (p.log K : ℝ) * Real.log p := by
  rw [inertPart_eq_prod, Nat.cast_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).ne_zero

private def oddModulus (K : ℕ) := (inertPart K) ^ 2

private theorem modulus_data (K : ℕ) :
    0 < oddModulus K ∧ Nat.Coprime 2 (oddModulus K) ∧ Nat.Coprime 5 (oddModulus K) ∧
    oddModulus K ≤ (Nat.lcmUpto K) ^ 2 := by
  let L := Nat.lcmUpto K
  have nz : L ≠ 0 := Nat.lcmUpto_ne_zero K
  have divides : inertPart K ∣ L := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization nz]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)
  have cop {q : ℕ} (pq : q.Prime) (res : q % 4 ≠ 3) : q.Coprime (inertPart K) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨mem, three⟩ := Finset.mem_filter.mp hp
    exact ((Nat.coprime_primes pq (Nat.prime_of_mem_primeFactors mem)).mpr
      (fun same => res (same ▸ three))).pow_right _
  have positive := Nat.pos_of_dvd_of_pos divides (Nat.lcmUpto_pos K)
  exact ⟨pow_pos positive 2, (cop Nat.prime_two (by decide)).pow_right 2,
    (cop (by decide : Nat.Prime 5) (by decide)).pow_right 2,
    Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.lcmUpto_pos K) divides) 2⟩

/-- An even reference coordinate above the search interval factors the obstructed
residual into two positive integers bounded by a+B. -/
private theorem block {a B n : ℕ} (even : a % 2 = 0)
    (cop : ∀ p : ℕ, p.Prime → p % 4 = 3 → p.Coprime a) (large : B < a) (seven : n % 8 = 7)
    (cong : n ≡ 125 * a ^ 2 [MOD oddModulus (a + B)]) :
    ∀ z ≤ B, ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  rintro z hz ⟨x, y, eq⟩
  have odd := Nat.odd_iff.mp (CoordinateCount.all_odd seven eq).2.2
  let r := 125 * ((a - z) * (a + z))
  have az : z < a := hz.trans_lt large
  have sumpos : 0 < a + z := by omega
  have frac : (a - z) * (a + z) + z ^ 2 = a ^ 2 := by
    have add := Nat.sub_add_cancel az.le
    nlinarith only [congrArg (fun t : ℕ => t * (a + z)) add]
  have add : r + 125 * z ^ 2 = 125 * a ^ 2 := by dsimp [r]; nlinarith only [frac]
  have res : x ^ 2 + y ^ 2 ≡ r [MOD oddModulus (a + B)] :=
    Nat.ModEq.add_right_cancel' (125 * z ^ 2) (eq ▸ add ▸ cong)
  have mod4 : r % 4 = 3 := by
    have eq4 := congrArg (fun t : ℕ => t % 4) add
    change (r + 125 * z ^ 2) % 4 = (125 * a ^ 2) % 4 at eq4
    rw [Nat.add_mod r, Nat.mul_mod 125 (z ^ 2), Nat.mul_mod 125 (a ^ 2), CoordinateCount.odd_square_mod_four z, CoordinateCount.odd_square_mod_four a, odd, even] at eq4
    omega
  have bad : ¬ ∃ u v : ℕ, r = u ^ 2 + v ^ 2 := by
    rintro ⟨u, v, h⟩
    rw [h, Nat.add_mod, CoordinateCount.odd_square_mod_four, CoordinateCount.odd_square_mod_four] at mod4
    omega
  rw [Nat.eq_sq_add_sq_iff] at bad
  push Not at bad
  obtain ⟨p, hm, p3, noeven⟩ := bad
  have pp := Nat.prime_of_mem_primeFactors hm
  have nz := (Nat.mem_primeFactors.mp hm).2.2
  let v := r.factorization p
  have one : 1 ≤ v := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hm)
  have cp2 : p.Coprime 2 := (Nat.coprime_primes pp Nat.prime_two).mpr (by omega)
  have cp5 : p.Coprime 5 := (Nat.coprime_primes pp (by decide)).mpr (by omega)
  have divides : p ^ v ∣ r := (pp.pow_dvd_iff_le_factorization nz).mpr le_rfl
  have de : p ^ v ∣ (a - z) * (a + z) :=
    (show (p ^ v).Coprime 125 from (cp5.pow_left v).pow_right 3).dvd_of_dvd_mul_left divides
  let L := Nat.lcmUpto (a + B)
  have left : a - z ∣ L := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have right : a + z ∣ L := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨sumpos, by omega⟩)
  have single : p ^ v ∣ L := by
    by_cases dl : p ∣ a - z
    · have nd : ¬p ∣ a + z := by
        intro dr
        have total := Nat.dvd_add dl dr
        rw [show (a - z) + (a + z) = 2 * a by omega] at total
        exact (pp.coprime_iff_not_dvd.mp (cop p pp p3)) (cp2.dvd_of_dvd_mul_left total)
      exact ((pp.coprime_iff_not_dvd.mpr nd).pow_left v |>.dvd_of_dvd_mul_right de).trans left
    · exact ((pp.coprime_iff_not_dvd.mpr dl).pow_left v |>.dvd_of_dvd_mul_left de).trans right
  have inL := Nat.mem_primeFactors.mpr ⟨pp, (dvd_pow_self p (by omega : v ≠ 0)).trans single,
    Nat.lcmUpto_ne_zero (a + B)⟩
  have chosen : p ^ v ∣ inertPart (a + B) := (pow_dvd_pow p
    ((pp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _)).mp single)).trans
    (Finset.dvd_prod_of_mem (fun t => t ^ (L.factorization t)) (Finset.mem_filter.mpr ⟨inL, p3⟩))
  have keep : p ^ (v + 1) ∣ oddModulus (a + B) := by
    change p ^ (v + 1) ∣ (inertPart (a + B)) ^ 2
    rw [pow_succ, sq]
    exact Nat.mul_dvd_mul chosen ((dvd_pow_self p (by omega : v ≠ 0)).trans chosen)
  have maxv : ¬p ^ (v + 1) ∣ r := fun h => Nat.not_succ_le_self v ((pp.pow_dvd_iff_le_factorization nz).mp h)
  have notNext : ¬p ^ (v + 1) ∣ x ^ 2 + y ^ 2 := fun h => maxv ((res.dvd_iff keep).mp h)
  have sumNZ : x ^ 2 + y ^ 2 ≠ 0 := fun h => notNext (h ▸ dvd_zero _)
  have baseDv : p ^ v ∣ x ^ 2 + y ^ 2 := (res.dvd_iff ((pow_dvd_pow p (Nat.le_succ v)).trans keep)).mpr divides
  have exactv : (x ^ 2 + y ^ 2).factorization p = v := by
    have lower := (pp.pow_dvd_iff_le_factorization sumNZ).mp baseDv
    have upper : ¬v + 1 ≤ (x ^ 2 + y ^ 2).factorization p := fun h => notNext ((pp.pow_dvd_iff_le_factorization sumNZ).mpr h)
    omega
  have ep := Nat.eq_sq_add_sq_iff.mp ⟨x, y, rfl⟩ p
    (Nat.mem_primeFactors.mpr ⟨pp, (dvd_pow_self p (by omega : v ≠ 0)).trans baseDv, sumNZ⟩) p3
  rw [←Nat.factorization_def _ pp, exactv] at ep
  exact noeven ((Nat.factorization_def r pp) ▸ ep)

/-- The first power of two strictly above a positive cutoff. -/
def reference (B : ℕ) := 2 ^ (Nat.log 2 B + 1)

private theorem reference_properties {B : ℕ} (pos : 0 < B) :
    B < reference B ∧ reference B ≤ 2 * B ∧ reference B % 2 = 0 := by
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _, ?_, ?_⟩
  · have h := Nat.pow_log_le_self 2 pos.ne'
    simpa [reference, pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 h
  · simp [reference, pow_succ]

theorem reference_at_power_sub_one (k : ℕ) : reference (2 ^ (k + 1) - 1) = 2 ^ (k + 1) := by
  unfold reference
  have pos : 0 < 2 ^ k := pow_pos (by decide) k
  have eq : Nat.log 2 (2 ^ (k + 1) - 1) = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow <;> rw [pow_succ] <;> omega
  rw [eq]

private theorem reference_coprime (B p : ℕ) (pp : p.Prime) (p3 : p % 4 = 3) : p.Coprime (reference B) :=
  ((Nat.coprime_primes pp Nat.prime_two).mpr (by omega)).pow_right _

private theorem modulus_log {B : ℕ} (pos : 0 < B) :
    Real.log (oddModulus (reference B + B)) ≤ 36 * (B:ℝ) := by
  let K := reference B + B
  obtain ⟨dpos, _, _, size⟩ := modulus_data K
  have compare := Real.log_le_log (Nat.cast_pos.mpr dpos) (Nat.cast_le.mpr size : (oddModulus K:ℝ) ≤ _)
  rw [Nat.cast_pow, Real.log_pow] at compare
  rw [←Chebyshev.psi_eq_log_lcmUpto] at compare
  have psi := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ K by positivity)
  have four : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num1
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have Kbound : (K:ℝ) ≤ 3 * (B:ℝ) := by exact_mod_cast (show K ≤ 3 * B by
    have := (reference_properties pos).2.1; dsimp [K]; omega)
  have c : (Real.log 4 + 4) * (K:ℝ) ≤ 6 * (K:ℝ) := by gcongr; linarith
  change Real.log (oddModulus K) ≤ _
  norm_num1 at compare
  linarith

private theorem log_128 : Real.log 128 ≤ 7 := by
  rw [show (128:ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
  norm_num1
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

/-- A reduced progression excluding the first B coordinates has this modulus. -/
def progressionModulus (B : ℕ) : ℕ :=
  128 * (reference B) ^ 2 * (inertPart (reference B + B)) ^ 2

/-- A represented integer whose least third coordinate exceeds B. -/
def representedExample (B : ℕ) : ℕ :=
  let a := reference B
  let D := (inertPart (a + B)) ^ 2
  2 * D ^ 2 + 125 * (a + D) ^ 2

/-- Each positive search cutoff is missed on an entire reduced progression.
All its members are above the trivial size cutoff, and the logarithm of its
modulus is at most 47 times the search cutoff. -/
theorem reduced_progression (B : ℕ) (pos : 0 < B) :
    let m := progressionModulus B
    0 < m ∧ Real.log m ≤ 47 * (B:ℝ) ∧ ∃ r : ℕ, r.Coprime m ∧
      ∀ n, n ≡ r [MOD m] → 125 * B ^ 2 < n ∧ n % 8 = 7 ∧
        ∀ z ≤ B, ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  let a := reference B
  let D := oddModulus (a + B)
  let K := 128 * a ^ 2
  obtain ⟨ab, upper, ae⟩ := reference_properties pos
  obtain ⟨dpos, unit2, unit5, _⟩ := modulus_data (a + B)
  have ap : 0 < a := pos.trans ab
  have kp : 0 < K := by dsimp [K]; positivity
  have unitA : a.Coprime D := unit2.pow_left _
  have ku : K.Coprime D := (show (128:ℕ).Coprime D from unit2.pow_left 7).mul_left (unitA.pow_left 2)
  obtain ⟨r, rK, rD⟩ := Nat.chineseRemainder ku (K - 1) (125 * a ^ 2)
  have rku : r.Coprime K := rK.gcd_eq.trans ((Nat.coprime_self_sub_left (by omega : 1 ≤ K)).mpr (Nat.coprime_one_left K))
  have rdu : r.Coprime D := rD.gcd_eq.trans ((show (125:ℕ).Coprime D from unit5.pow_left 3).mul_left (unitA.pow_left 2))
  refine ⟨Nat.mul_pos kp dpos, ?_, r, Nat.coprime_mul_iff_right.mpr ⟨rku, rdu⟩, ?_⟩
  · have logD := modulus_log pos
    change Real.log D ≤ _ at logD
    have key : Real.log ((K * D:ℕ):ℝ) = Real.log 128 + 2 * Real.log (a:ℝ) + Real.log (D:ℝ) := by
      dsimp only [K]
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    change Real.log ((K * D:ℕ):ℝ) ≤ _
    rw [key]
    have au : (a:ℝ) ≤ 2 * (B:ℝ) := by exact_mod_cast upper
    have bp : (1:ℝ) ≤ B := by exact_mod_cast pos
    linarith [log_128, Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr ap)]
  · intro n hn
    have hk := (hn.of_dvd (dvd_mul_right K D)).trans rK
    have hd := (hn.of_dvd (dvd_mul_left D K)).trans rD
    have nr : K - 1 ≤ n := by
      have e := hk
      change n % K = (K - 1) % K at e
      rw [Nat.mod_eq_of_lt (show K - 1 < K by omega)] at e
      exact e ▸ Nat.mod_le n K
    have km : K % 8 = 0 := by simp [K, Nat.mul_mod]
    have n8 : n % 8 = 7 := by
      have := hk.of_dvd (Nat.dvd_of_mod_eq_zero km)
      change n % 8 = (K - 1) % 8 at this
      omega
    refine ⟨?_, n8, block ae (reference_coprime B) ab n8 hd⟩
    have squares : B ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ab.le 2
    change 128 * a ^ 2 - 1 ≤ n at nr
    have positive := pow_pos ap 2
    omega

/-- The explicit represented witness is 2D²+125(a+D)². Every representation
requires z>B even though its logarithm is at most 83 B. -/
theorem represented_witness (B : ℕ) (pos : 0 < B) :
    let n := representedExample B
    125 * B ^ 2 < n ∧ n % 8 = 7 ∧ Real.log n ≤ 83 * (B:ℝ) ∧
      (∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2) ∧ ∀ z ≤ B, ¬ ∃ x y : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  let a := reference B
  let D := oddModulus (a + B)
  let n := 2 * D ^ 2 + 125 * (a + D) ^ 2
  obtain ⟨ab, upper, ae⟩ := reference_properties pos
  obtain ⟨dpos, unit2, _, _⟩ := modulus_data (a + B)
  have ap : 0 < a := pos.trans ab
  have parity : D % 2 = 1 := by
    have odd := Nat.prime_two.coprime_iff_not_dvd.mp unit2
    change ¬2 ∣ D at odd
    omega
  have oddSq {k : ℕ} (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt k (by decide : 0 < 8)
    rw [←Nat.mod_mod_of_dvd k (by decide : 2 ∣ 8)] at hk
    have h : k % 8 = 1 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have both : (a + D) % 2 = 1 := by rw [Nat.add_mod, ae, parity]
  have n8 : n % 8 = 7 := by
    dsimp only [n]; rw [Nat.add_mod, Nat.mul_mod 2, Nat.mul_mod 125, oddSq parity, oddSq both]
  have congr : n ≡ 125 * a ^ 2 [MOD D] := by
    have dd : D ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl D)
    simpa [n] using ((dd.pow 2).mul_left 2).add (((Nat.ModEq.refl a).add dd).pow 2 |>.mul_left 125)
  change 125 * B ^ 2 < n ∧ n % 8 = 7 ∧ Real.log n ≤ _ ∧ _ ∧ _
  refine ⟨?_, n8, ?_, ⟨D, D, a + D, ?_⟩, block ae (reference_coprime B) ab n8 congr⟩
  · have sq := Nat.pow_le_pow_left (show B ≤ a + D by omega) 2
    dsimp [n]; nlinarith [pow_pos dpos 2]
  · have ub : n ≤ 128 * (a + 1) ^ 2 * D ^ 2 := by
      have d1 : 1 ≤ D := dpos
      have h : a + D ≤ (a + 1) * D := by nlinarith [Nat.mul_le_mul_left a d1]
      have hs := Nat.pow_le_pow_left h 2
      have ha : D ^ 2 ≤ (a + 1) ^ 2 * D ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      dsimp only [n]; nlinarith only [hs, ha]
    have np : 0 < n := by dsimp [n]; positivity
    have bound := Real.log_le_log (Nat.cast_pos.mpr np) (Nat.cast_le.mpr ub : (n:ℝ) ≤ _)
    push_cast at bound
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow] at bound
    have au : (a:ℝ) ≤ 2 * (B:ℝ) := by exact_mod_cast upper
    have bp : (1:ℝ) ≤ B := by exact_mod_cast pos
    have logD := modulus_log pos
    change Real.log D ≤ _ at logD
    norm_num1 at bound
    linarith [log_128, Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < a + 1)]
  · change 2 * D ^ 2 + 125 * (a + D) ^ 2 = D ^ 2 + D ^ 2 + 125 * (a + D) ^ 2
    ring

/-- Arbitrarily large represented inputs have every third coordinate greater
than one eighty-third of their natural logarithm. -/
theorem arbitrarily_large_represented (N : ℕ) :
    ∃ n > N, n % 8 = 7 ∧ (∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2) ∧
      ∀ x y z : ℕ, n = x ^ 2 + y ^ 2 + 125 * z ^ 2 → Real.log n < 83 * (z:ℝ) := by
  let B := N + 1
  obtain ⟨large, seven, size, rep, avoid⟩ := represented_witness B (by omega)
  have beyond : N < 125 * B ^ 2 := by dsimp [B]; nlinarith
  refine ⟨_, beyond.trans large, seven, rep, ?_⟩
  intro x y z h
  have more : B < z := by
    by_contra! le
    exact avoid z le ⟨x, y, h⟩
  have realMore : (B:ℝ) < z := by exact_mod_cast more
  linarith

/-- A logarithmic least-prime bound in reduced progressions transfers to the
same logarithmic scale for the least possible third coordinate at prime inputs. -/
theorem prime_witness_of_least_prime_bound {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (least : ∀ m r : ℕ, 0 < m → r.Coprime m →
      ∃ p : ℕ, p.Prime ∧ p ≡ r [MOD m] ∧ Real.log p ≤ C + L * Real.log m)
    (B : ℕ) (pos : 0 < B) :
    ∃ p : ℕ, p.Prime ∧ 125 * B ^ 2 < p ∧ p % 8 = 7 ∧ Real.log p ≤ (C + 47 * L) * B ∧
      ∀ z ≤ B, ¬ ∃ x y : ℕ, p = x ^ 2 + y ^ 2 + 125 * z ^ 2 := by
  obtain ⟨hm, size, r, hr, block⟩ := reduced_progression B pos
  obtain ⟨p, prime, cong, small⟩ := least (progressionModulus B) r hm hr
  obtain ⟨large, seven, avoid⟩ := block p cong
  refine ⟨p, prime, large, seven, ?_, avoid⟩
  have bp : (1:ℝ) ≤ B := by exact_mod_cast pos
  nlinarith only [small, mul_le_mul_of_nonneg_left size hL,
    mul_le_mul_of_nonneg_left bp hC]

end TernaryObstructions.LogCoordinateGaps
