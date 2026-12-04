import OMAReductions.R_Green43_green_43_R2

/-!
# Green43.green_43.R2.H1  —  incidence supply of the `R2` reduction, unconditionally

Target: `OMA.R_Green43_green_43_R2.H1` (step `Green43.green_43.R2.H1` of
Ben Green's Open Problem 43; reduction `R2` by @perturbedmuffin, `R1` by @dogaozden).

The proof has two independent ingredients:

* First moment (namespace `OMA.Green43R2H1`): double counting
  `∑_n r(n) = ∑_{p∈band} #(class of p in [1,N])` plus `#(class) ≥ N/p - 1` for every residue
  choice shows `∑_n r(n) ≥ N·∑_{p∈band} 1/p - #band`.  The adversary only chooses *which* classes;
  it cannot lower the per-class length, so `R2.H1` is purely a prime-supply statement.
* Dyadic prime supply (namespace `Green43PS`): Erdos's refinement of the central-binomial argument gives
  `#{p prime : x ≤ p ≤ ⌊2x⌋} ≥ c·x/log x` with `c = log4/24` for `x ≥ 10^12`
  (Mathlib's Chebyshev bounds cannot do this: `ψ(2x) - ψ(x) ≥ 2x log2 - log4 x = 0` exactly).

Mathlib only; no sorry, no axiom, no native_decide.
-/

-- Step Green43.green_43.R2.H1: hypothesis H1 of reduction Green43.green_43.R2.


/-
# Prime supply in a dyadic band  (Green's Problem 43, input for `R2.H1`)

`#{p prime : x ≤ p ≤ 2x} ≥ c * x / log x` for large `x`, with an explicit (non-sharp) `c`.

This is the only number-theoretic input needed for `Green43.green_43.R2.H1`; it is NOT a consequence
of Mathlib's Chebyshev bounds (`psi (2x) - psi x ≥ 2x log 2 - log 4 * x` cancels exactly), but it
follows from Erdos's refinement of the central-binomial argument used for Bertrand's postulate
(`Nat.four_pow_lt_mul_centralBinom` plus the prime-factor decomposition
`Nat.prod_pow_factorization_centralBinom`): the primes in `(n, 2n]` are the least harmful place to
put the mass of `C(2n,n)`, so their product must be exponentially large.
-/

open Finset

namespace Green43PS

/-- The primes `p` with `n < p ≤ 2 * n`. -/
def bandP (n : ℕ) : Finset ℕ := (Finset.Ico (n + 1) (2 * n + 1)).filter Nat.Prime

/-- The product of the primes `p` with `n < p ≤ 2 * n`. -/
def bandProd (n : ℕ) : ℕ := ∏ p ∈ bandP n, p

/-- The number of primes `p` with `n < p ≤ 2 * n`. -/
def bandK (n : ℕ) : ℕ := (bandP n).card

theorem bandProd_pos (n : ℕ) : 0 < bandProd n :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

/-- **Erdos's decomposition.** `C(2n,n)` is at most `(2n)^(√(2n)) * 4^(2n/3)` times the product of
the primes in `(n, 2n]`.

This is `Nat.centralBinom_le_of_no_bertrand_prime` with the "there is no prime in `(n,2n]`"
hypothesis removed: the mass of that range is kept as an explicit factor instead of being
assumed absent. -/
theorem centralBinom_le_band (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * bandProd n := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := mul_pos (by norm_num) n_pos
  set f : ℕ → ℕ := fun x => x ^ (n.centralBinom).factorization x with hf
  -- the decomposition of `C(2n,n)` into prime powers, split at `2n/3 + 1`
  have hC : (∏ p ∈ Finset.range (2 * n + 1), f p) = n.centralBinom :=
    Nat.prod_pow_factorization_centralBinom n
  have hsplit : (∏ p ∈ Finset.range (2 * n + 1), f p)
      = (∏ p ∈ Finset.range (2 * n / 3 + 1), f p)
        * (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f p) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.prod_Ico_consecutive f (by omega) (by omega)).symm
  -- (1) the part below `2n/3` is bounded as in Mathlib's Bertrand proof
  have hfirst : (∏ p ∈ Finset.range (2 * n / 3 + 1), f p)
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
    let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have hS : ∏ p ∈ S, f p = ∏ p ∈ Finset.range (2 * n / 3 + 1), f p := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h
      dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, _root_.pow_zero]
    rw [← hS, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos (by norm_num) n_pos)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.1 h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  -- (2) the part above `2n/3` is (up to factors `1`) the product of the primes in `(n, 2n]`
  have hmidone : (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (n + 1), f p) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hge, hpn⟩ := Finset.mem_Ico.1 hp
    by_cases hpr : Nat.Prime p
    · have h3 : 2 * n < 3 * p := by
        have hdm := Nat.div_add_mod (2 * n) 3
        have hm : 2 * n % 3 < 3 := Nat.mod_lt _ (by norm_num)
        omega
      have hpn' : p ≤ n := by omega
      dsimp only [f]
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn' h3,
        _root_.pow_zero]
    · dsimp only [f]
      rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hpr, _root_.pow_zero]
  have htails : (∏ p ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f p)
      = ∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p := by
    rw [← Finset.prod_Ico_consecutive f (m := 2 * n / 3 + 1) (n := n + 1) (k := 2 * n + 1)
      (by omega) (by omega), hmidone, one_mul]
  have hE : (∏ p ∈ Finset.Ico (n + 1) (2 * n + 1), f p) = ∏ p ∈ bandP n, f p := by
    refine (Finset.prod_filter_of_ne ?_).symm
    intro p hp h
    by_contra hnp
    dsimp only [f] at h
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hnp, _root_.pow_zero] at h
    exact h rfl
  have htail_le : (∏ p ∈ bandP n, f p) ≤ bandProd n := by
    refine Finset.prod_le_prod' fun p hp => ?_
    have hp2 : 2 * n < p ^ 2 := by
      obtain ⟨h1, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hge, -⟩ := Finset.mem_Ico.1 h1
      have hsq : 2 * n < (n + 1) ^ 2 := by nlinarith
      exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left hge 2)
    dsimp only [f]
    calc p ^ (n.centralBinom).factorization p
        = p ^ ((2 * n).choose n).factorization p := by rw [Nat.centralBinom_eq_two_mul_choose]
      _ ≤ p ^ 1 := pow_le_pow_right₀ (Finset.mem_filter.mp hp).2.one_lt.le
            (Nat.factorization_choose_le_one (n := 2 * n) (k := n) hp2)
      _ = p := pow_one p
  rw [← hC, hsplit, htails, hE]
  exact Nat.mul_le_mul hfirst htail_le

/-- `bandProd n ≤ (2n) ^ bandK n`: each of the `bandK n` prime factors is at most `2n`. -/
theorem bandProd_le_pow (n : ℕ) : bandProd n ≤ (2 * n) ^ bandK n := by
  rw [bandProd, bandK]
  calc ∏ p ∈ bandP n, p ≤ ∏ p ∈ bandP n, (2 * n) :=
        Finset.prod_le_prod' fun p hp => by
          have h := (Finset.mem_Ico.1 (Finset.mem_filter.1 hp).1).2
          omega
    _ = (2 * n) ^ (bandP n).card := Finset.prod_const _

/-- **Prime supply.** For `n ≥ 10^9`, the number of primes in `(n, 2n]` is at least
`n·log 4 / (12·log n)`. -/
theorem bandK_lower (n : ℕ) (hn : 10 ^ 9 ≤ n) :
    (n : ℝ) * Real.log 4 / (12 * Real.log (n : ℝ)) ≤ (bandK n : ℝ) := by
  have hn2 : 2 < n := by norm_num at hn ⊢; omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn9 : (10 ^ 9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2nR : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have h2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  set X : ℝ := ((2 * n : ℕ) : ℝ) ^ (Nat.sqrt (2 * n)) with hX
  set Y : ℝ := (4 : ℝ) ^ (2 * n / 3) with hY
  set Z : ℝ := (bandProd n : ℝ) with hZ
  have hXpos : 0 < X := by rw [hX]; exact pow_pos h2nR _
  have hYpos : 0 < Y := by rw [hY]; exact pow_pos (by norm_num) _
  have hZpos : 0 < Z := by rw [hZ]; exact_mod_cast bandProd_pos n
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  have hupper : (n.centralBinom : ℝ) ≤ X * Y * Z := by
    have h := centralBinom_le_band n hn2
    rw [hX, hY, hZ]
    exact_mod_cast h
  have hlower : (4 : ℝ) ^ n < (n : ℝ) * (n.centralBinom : ℝ) := by
    have h := Nat.four_pow_lt_mul_centralBinom n (by omega)
    exact_mod_cast h
  have hbig : (4 : ℝ) ^ n < (n : ℝ) * (X * Y * Z) :=
    lt_of_lt_of_le hlower (mul_le_mul_of_nonneg_left hupper hnR.le)
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ n) hbig
  rw [Real.log_pow, Real.log_mul hnR.ne' (by positivity : (0 : ℝ) < X * Y * Z).ne',
      Real.log_mul (by positivity : (0 : ℝ) < X * Y).ne' hZpos.ne',
      Real.log_mul hXpos.ne' hYpos.ne'] at hlog
  have hXlog : Real.log X = (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    rw [hX, Real.log_pow]
  have hYlog : Real.log Y = ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 := by
    rw [hY, Real.log_pow]
  have hZlog : Real.log Z ≤ (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    have hp : Z ≤ ((2 * n : ℕ) : ℝ) ^ (bandK n) := by
      rw [hZ]; exact_mod_cast bandProd_le_pow n
    calc Real.log Z ≤ Real.log (((2 * n : ℕ) : ℝ) ^ (bandK n)) := Real.log_le_log hZpos hp
      _ = (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := Real.log_pow _ _
  rw [hXlog, hYlog] at hlog
  have hkey : (n : ℝ) * Real.log 4 < Real.log (n : ℝ)
      + (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ)
      + ((2 * n / 3 : ℕ) : ℝ) * Real.log 4
      + (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    linarith [hZlog]
  have hYle : ((2 * n / 3 : ℕ) : ℝ) * Real.log 4 ≤ (2 * (n : ℝ) / 3) * Real.log 4 := by
    have h : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
      have h' : ((2 * n / 3 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) / 3 := Nat.cast_div_le
      rw [h2] at h'
      linarith
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hdom1 : Real.log (n : ℝ) ≤ (n : ℝ) * Real.log 4 / 24 := by
    have hlog_sqrt : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h := Real.log_le_rpow_div (x := (n : ℝ)) hnR.le (ε := 1 / 2) (by norm_num)
      calc Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) := h
        _ = 2 * Real.sqrt (n : ℝ) := by rw [Real.sqrt_eq_rpow]; ring
    have hs : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 1000 := by
      rw [Real.sqrt_le_iff]
      constructor
      · positivity
      · nlinarith [hn9, hnR]
    have h4 : (24 : ℝ) ≤ 500 * Real.log 4 := by linarith
    have hfin : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) * Real.log 4 / 24 := by
      have h2' : 2 * ((n : ℝ) / 1000) ≤ (n : ℝ) * Real.log 4 / 24 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 24)]
        nlinarith [h4, hnR]
      linarith
    linarith
  have hdom2 : (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) ≤ (n : ℝ) * Real.log 4 / 24 := by
    have hlogq : Real.log ((2 * n : ℕ) : ℝ) ≤ 4 * (((2 * n : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div (x := ((2 * n : ℕ) : ℝ)) h2nR.le (ε := 1 / 4) (by norm_num)
      calc Real.log ((2 * n : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := h
        _ = 4 * (((2 * n : ℕ) : ℝ)) ^ (1 / 4 : ℝ) := by ring
    have hs : (Nat.sqrt (2 * n) : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      have h := Real.nat_sqrt_le_real_sqrt (a := 2 * n)
      rwa [Real.sqrt_eq_rpow] at h
    have hadd : ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)
        = ((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add h2nR]; norm_num
    have hprod : (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ)
        ≤ 4 * (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by
      have h1 : (0 : ℝ) ≤ (Nat.sqrt (2 * n) : ℝ) := by positivity
      have h3 : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by positivity
      calc (Nat.sqrt (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ)
          ≤ ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (4 * (((2 * n : ℕ) : ℝ)) ^ (1 / 4 : ℝ)) := by
            apply mul_le_mul hs hlogq
            · have : (1:ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
              exact Real.log_nonneg this
            · positivity
        _ = 4 * (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) := by
            have e : ((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (4 * (((2 * n : ℕ) : ℝ)) ^ (1 / 4 : ℝ))
                = 4 * (((2 * n : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((2 * n : ℕ) : ℝ) ^ (1 / 4 : ℝ)) := by ring
            rw [e, hadd]
    have h6 : (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ≤ (n : ℝ) / 100 := by
      have hiff := pow_le_pow_iff_left₀
        (a := ((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) (b := (n : ℝ) / 100)
        (n := 4) (by positivity) (by positivity) (by norm_num)
      rw [← hiff]
      have e1 : (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = ((2 * n : ℕ) : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul h2nR.le]
        norm_num
      rw [e1, h2]
      have h8 : (8 * 10 ^ 8 : ℝ) ≤ (n : ℝ) := by linarith
      have h9 : (8 * 10 ^ 8 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        calc (8 * 10 ^ 8 : ℝ) * (n : ℝ) ^ 3 ≤ (n : ℝ) * (n : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (n : ℝ) ^ 4 := by ring
      have h10 : (2 * (n : ℝ)) ^ 3 = 8 * (n : ℝ) ^ 3 := by ring
      have h11 : ((n : ℝ) / 100) ^ 4 = (n : ℝ) ^ 4 / 10 ^ 8 := by ring
      rw [h10, h11, le_div_iff₀ (by norm_num : (0:ℝ) < 10 ^ 8)]
      linarith [h9]
    have hfin : 4 * (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ≤ (n : ℝ) * Real.log 4 / 24 := by
      have h1 : (4:ℝ) * ((n : ℝ) / 100) = (n : ℝ) / 25 := by ring
      have h2' : (n : ℝ) / 25 ≤ (n : ℝ) * Real.log 4 / 24 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 24)]
        nlinarith [hlog4, hnR]
      calc 4 * (((2 * n : ℕ) : ℝ) ^ (3 / 4 : ℝ)) ≤ 4 * ((n : ℝ) / 100) :=
            mul_le_mul_of_nonneg_left h6 (by norm_num : (0:ℝ) ≤ 4)
        _ = (n : ℝ) / 25 := h1
        _ ≤ (n : ℝ) * Real.log 4 / 24 := h2'
    linarith
  have hmid : (n : ℝ) * Real.log 4 / 4 < (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    have h3 : (n : ℝ) * Real.log 4 - (2 * (n : ℝ) / 3) * Real.log 4 - (n : ℝ) * Real.log 4 / 24
        - (n : ℝ) * Real.log 4 / 24 < (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
      linarith
    linarith
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [h2, Real.log_mul (by norm_num) hnR.ne']
    have hle : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
    linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hres : (n : ℝ) * Real.log 4 / 4 ≤ (bandK n : ℝ) * (2 * Real.log (n : ℝ)) := by
    calc (n : ℝ) * Real.log 4 / 4 ≤ (bandK n : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := hmid.le
      _ ≤ (bandK n : ℝ) * (2 * Real.log (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlog2n (by positivity)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 12 * Real.log (n : ℝ))]
  nlinarith [hres]

/-- **Prime supply, real form** (the hypothesis `R2.H1` needs): the number of primes
`p` with `x ≤ p ≤ ⌊2x⌋` is at least `(log 4 / 24)·x / log x` for large `x`.

The key point is that with `n = ⌊x⌋` every prime `p` of `(n, 2n]` satisfies `x < p` and
`p ≤ 2⌊x⌋ ≤ ⌊2x⌋`, so the band is contained in the required set with no loss. -/
theorem prime_supply_band :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      c * x / Real.log x ≤
        ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card := by
  have hlog4pos : (0 : ℝ) < Real.log 4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  refine ⟨Real.log 4 / 24, by positivity, 10 ^ 12, ?_⟩
  intro x hx
  have hxpos : (0 : ℝ) < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hn9 : 10 ^ 9 ≤ ⌊x⌋₊ := by
    refine Nat.le_floor ?_
    have : ((10 ^ 9 : ℕ) : ℝ) ≤ x := by push_cast; linarith
    exact this
  set n := ⌊x⌋₊ with hn
  have hsub : bandP n ⊆ (Finset.range (⌊2 * x⌋₊ + 1)).filter
      (fun p => Nat.Prime p ∧ x ≤ (p : ℝ)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨hge, hlt⟩ := Finset.mem_Ico.1 h1
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h2, ?_⟩
    · -- `p ≤ 2 * ⌊x⌋ ≤ ⌊2x⌋`
      have hle : p ≤ 2 * n := by omega
      have h2n : 2 * n ≤ ⌊2 * x⌋₊ := by
        refine Nat.le_floor ?_
        have hfl : (n : ℝ) ≤ x := by rw [hn]; exact Nat.floor_le (by linarith)
        have : (2 : ℝ) * (n : ℝ) ≤ 2 * x := by linarith
        calc (2 * n : ℕ) = 2 * (n : ℝ) := by push_cast; ring
          _ ≤ 2 * x := this
      omega
    · -- `x < ⌊x⌋ + 1 ≤ p`
      have hxlt : x < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one x
      have : (n : ℝ) + 1 ≤ (p : ℝ) := by
        have : n + 1 ≤ p := by omega
        exact_mod_cast this
      linarith
  have hcard : (n : ℝ) * Real.log 4 / (12 * Real.log (n : ℝ)) ≤
      (((Finset.range (⌊2 * x⌋₊ + 1)).filter
        fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card : ℝ) := by
    refine le_trans (bandK_lower n hn9) ?_
    have : (bandK n : ℝ) ≤ (((Finset.range (⌊2 * x⌋₊ + 1)).filter
        fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card : ℝ) := by
      have h := Finset.card_le_card hsub
      rw [bandK]
      exact_mod_cast h
    exact this
  -- compare `n/log n` with `x/log x`
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hnx : (n : ℝ) ≤ x := by rw [hn]; exact Nat.floor_le (by linarith)
  have hnx2 : x ≤ 2 * (n : ℝ) := by
    have hxlt : x < (n : ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one x
    linarith
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogle : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log hnpos hnx
  have hcross : x * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * Real.log x := by
    have h := mul_le_mul hnx2 hlogle hlogn.le (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    calc x * Real.log (n : ℝ) ≤ (2 * (n : ℝ)) * Real.log x := h
      _ = 2 * (n : ℝ) * Real.log x := by ring
  have hfin : Real.log 4 / 24 * x / Real.log x
      ≤ (n : ℝ) * Real.log 4 / (12 * Real.log (n : ℝ)) := by
    have hx' : x / Real.log x ≤ 2 * (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ hlogx hlogn]
      exact hcross
    have e1 : Real.log 4 / 24 * x / Real.log x = (Real.log 4 / 24) * (x / Real.log x) := by ring
    have e2 : (n : ℝ) * Real.log 4 / (12 * Real.log (n : ℝ))
        = (Real.log 4 / 12) * (2 * (n : ℝ) / Real.log (n : ℝ)) / 2 := by ring
    rw [e1, e2]
    calc (Real.log 4 / 24) * (x / Real.log x)
        ≤ (Real.log 4 / 24) * (2 * (n : ℝ) / Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = (Real.log 4 / 12) * (2 * (n : ℝ) / Real.log (n : ℝ)) / 2 := by ring
  calc Real.log 4 / 24 * x / Real.log x ≤ (n : ℝ) * Real.log 4 / (12 * Real.log (n : ℝ)) := hfin
    _ ≤ _ := hcard

end Green43PS

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# Green43.green_43.R2.H1: incidence supply from prime supply

This file proves the first-moment (incidence supply) hypothesis `H1` of the reduction
`Green43.green_43.R2`, taking as an explicit *hypothesis* the prime supply in the dyadic band

  `#{p : x ≤ p < 2x, p prime} ≫ x / log x`

(proved separately).  Steps:

1. **Double counting**: `∑_{n ∈ [1,N]} r n = ∑_{p ∈ band} #(class of p in [1,N])`.
2. **Class length**: for a prime `p ≤ N`, a residue class modulo `p` meets `[1,N]` in at least
   `N/p` elements, hence `N/p - 1 ≤ #(class)`.
3. **Assembly**: `∑ r n ≥ N·∑_{p ∈ band} 1/p - #band ≥ cN/(2 log x) - O(x)` and
   `N^{1-δ} ≤ cN/(4 log N)` eventually, since `log N ≤ N^ε`.
-/




open Filter Finset
open scoped BigOperators

namespace OMA.Green43R2H1

/- ## Definitions -/

/-- The residue class of `a p` modulo `p` inside `[1,N]`. -/
noncomputable def classFinset (N : ℕ) (a : ℕ → ℤ) (p : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (N : ℤ)).filter fun n => (p : ℤ) ∣ (n - a p)

/-- The sieving band: primes `p` with `x ≤ p < 2x`, restricted to `p ≤ N`. -/
noncomputable def band (N : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x

/-- Multiplicity of `n` among the band classes. -/
noncomputable def mult (N : ℕ) (a : ℕ → ℤ) (x : ℝ) (n : ℤ) : ℕ :=
  ((band N x).filter fun p : ℕ => (p : ℤ) ∣ (n - a p)).card

/-- Multiplicity of `n`, written with the exact shape of the `r` in `Green43.green_43.R2.H1`. -/
noncomputable def rf (N : ℕ) (a : ℕ → ℤ) (x : ℝ) (n : ℤ) : ℕ :=
  ((Finset.range (N + 1)).filter fun p : ℕ =>
    Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card

theorem mult_eq_rf (N : ℕ) (a : ℕ → ℤ) (x : ℝ) (n : ℤ) : mult N a x n = rf N a x n := by
  classical
  rw [mult, rf, band, Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  tauto

/- ## Step 1: double counting -/

/-- **Double counting**: the total multiplicity over `[1,N]` equals the sum of the class sizes. -/
theorem sum_mult_eq (N : ℕ) (a : ℕ → ℤ) (x : ℝ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), mult N a x n
      = ∑ p ∈ band N x, (classFinset N a p).card := by
  classical
  have hstep : ∀ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
      mult N a x n = ∑ p ∈ band N x, (if (p : ℤ) ∣ (n - a p) then 1 else 0) := by
    intro n _
    rw [mult, Finset.card_eq_sum_ones, Finset.sum_filter]
  calc ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), mult N a x n
      = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          ∑ p ∈ band N x, (if (p : ℤ) ∣ (n - a p) then 1 else 0) :=
        Finset.sum_congr rfl hstep
    _ = ∑ p ∈ band N x,
          ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (if (p : ℤ) ∣ (n - a p) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ band N x, (classFinset N a p).card := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [classFinset, Finset.card_filter]

/- ## Step 2: class length -/

/-- **Class length**: for a prime `p ≤ N`, a residue class mod `p` has at least `N/p`
elements of `[1,N]`. -/
theorem div_le_card_classFinset (N : ℕ) (a : ℕ → ℤ) {p : ℕ} (hp : Nat.Prime p) (_hpN : p ≤ N) :
    N / p ≤ (classFinset N a p).card := by
  classical
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  set m : ℤ := a p % (p : ℤ) with hm
  have hm0 : 0 ≤ m := Int.emod_nonneg _ (by positivity)
  have hmlt : m < (p : ℤ) := Int.emod_lt_of_pos _ hp0
  have hdvd : (p : ℤ) ∣ (m - a p) := by
    rw [hm, Int.emod_def]
    exact ⟨-(a p / (p : ℤ)), by ring⟩
  -- a representative `t` of the class with `1 ≤ t ≤ p`
  set t : ℤ := if m = 0 then (p : ℤ) else m with ht
  have ht1 : 1 ≤ t := by
    rw [ht]
    split
    · omega
    · omega
  have htp : t ≤ (p : ℤ) := by
    rw [ht]
    split <;> omega
  have htdvd : (p : ℤ) ∣ (t - a p) := by
    rw [ht]
    split
    · rename_i h
      have hpa : (p : ℤ) ∣ a p := by
        have h' := hdvd
        rw [h] at h'
        simpa using h'
      exact dvd_sub (dvd_refl _) hpa
    · exact hdvd
  set J : ℕ := N / p with hJ
  -- the arithmetic progression `t, t+p, …, t+(J-1)p`
  have hTsub : ((Finset.range J).image fun j : ℕ => t + (j : ℤ) * (p : ℤ)) ⊆
      classFinset N a p := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hjl : j < J := Finset.mem_range.mp hj
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    have hjle : (j : ℤ) ≤ (J : ℤ) - 1 := by
      have h1 : j + 1 ≤ J := by omega
      have h2 : ((j + 1 : ℕ) : ℤ) ≤ (J : ℤ) := by exact_mod_cast h1
      push_cast at h2
      linarith
    have hJp : (J : ℤ) * (p : ℤ) ≤ (N : ℤ) := by
      have h := Nat.div_mul_le_self N p
      rw [← hJ] at h
      exact_mod_cast h
    have hjp : (j : ℤ) * (p : ℤ) ≤ ((J : ℤ) - 1) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right hjle hp0.le
    simp only [classFinset, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · nlinarith
    · nlinarith
    · have hsplit : t + (j : ℤ) * (p : ℤ) - a p = (t - a p) + (j : ℤ) * (p : ℤ) := by ring
      rw [hsplit]
      exact dvd_add htdvd (dvd_mul_of_dvd_right (dvd_refl (p : ℤ)) (j : ℤ))
  have hinj : Function.Injective (fun j : ℕ => t + (j : ℤ) * (p : ℤ)) := by
    intro j1 j2 h
    simp only at h
    have hpz : (p : ℤ) ≠ 0 := ne_of_gt hp0
    have h1 : (j1 : ℤ) * (p : ℤ) = (j2 : ℤ) * (p : ℤ) := by linarith
    have h2 : (j1 : ℤ) = (j2 : ℤ) := mul_right_cancel₀ hpz h1
    exact_mod_cast h2
  have hcard : ((Finset.range J).image fun j : ℕ => t + (j : ℤ) * (p : ℤ)).card = J := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hle := Finset.card_le_card hTsub
  rw [hcard] at hle
  exact hle

/-- **Class length, in `ℝ`**: `N/p - 1 ≤ #(class)`. -/
theorem classFinset_card_ge (N : ℕ) (a : ℕ → ℤ) {p : ℕ} (hp : Nat.Prime p) (_hpN : p ≤ N) :
    (N : ℝ) / (p : ℝ) - 1 ≤ ((classFinset N a p).card : ℝ) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hfloor : (N : ℝ) / (p : ℝ) ≤ (N / p : ℕ) + 1 := by
    rw [div_le_iff₀ hp0]
    have h2 : N ≤ (N / p + 1) * p :=
      ((Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_self (N / p))).le
    have h3 : ((N : ℝ)) ≤ (((N / p : ℕ) : ℝ) + 1) * (p : ℝ) := by
      have h4 : ((N : ℝ)) ≤ (((N / p + 1) * p : ℕ) : ℝ) := by exact_mod_cast h2
      simpa using h4
    linarith
  have h2 : ((N / p : ℕ) : ℝ) ≤ ((classFinset N a p).card : ℝ) := by
    have h := div_le_card_classFinset N a hp _hpN
    exact_mod_cast h
  linarith


/- ## Step 3: bounds on the band -/

/-- Every band prime lies in `[x, 2x)`, so there are at most `3x` of them (for `x ≥ 1`). -/
theorem card_band_le (N : ℕ) (x : ℝ) (hx1 : 1 ≤ x) :
    ((band N x).card : ℝ) ≤ 3 * x := by
  classical
  have hx0 : (0 : ℝ) ≤ x := le_trans zero_le_one hx1
  have hsub : band N x ⊆ Finset.range (⌊2 * x⌋₊ + 1) := by
    intro p hp
    obtain ⟨-, -, -, hp2x⟩ := Finset.mem_filter.mp hp
    have h1 : p ≤ ⌊2 * x⌋₊ := Nat.le_floor hp2x.le
    simp only [Finset.mem_range]
    omega
  have hcard : (band N x).card ≤ ⌊2 * x⌋₊ + 1 := by
    calc (band N x).card ≤ (Finset.range (⌊2 * x⌋₊ + 1)).card := Finset.card_le_card hsub
      _ = ⌊2 * x⌋₊ + 1 := Finset.card_range _
  have hfl : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hcast : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) = (⌊2 * x⌋₊ : ℝ) + 1 := by push_cast; ring
  have h2 : ((band N x).card : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) + 1 := by
    rw [← hcast]
    exact_mod_cast hcard
  linarith

/-- The prime-supply count of the dyadic band is at most our band count plus one
(the extra term is the possible prime `p = 2x`, which the supply statement does not exclude). -/
theorem card_ps_le (N : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (h2xN : 2 * x ≤ (N : ℝ)) :
    ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card
      ≤ (band N x).card + 1 := by
  classical
  have hsub : ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ))
      ⊆ insert ⌊2 * x⌋₊ (band N x) := by
    intro p hp
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have hple : p ≤ ⌊2 * x⌋₊ := by
      have := Finset.mem_range.mp hp1
      omega
    rcases eq_or_lt_of_le hple with h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      have hlt : (p : ℝ) < 2 * x := by
        have h1 : (p : ℝ) < (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h
        have h2 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
        linarith
      have hpN : p < N + 1 := by
        have : (p : ℝ) < (N : ℝ) + 1 := by linarith
        exact_mod_cast this
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hp2, hp3, hlt⟩
  calc ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card
      ≤ (insert ⌊2 * x⌋₊ (band N x)).card := Finset.card_le_card hsub
    _ ≤ (band N x).card + 1 := Finset.card_insert_le _ _

/- ## Step 4: `log N` is eventually dominated by any power `N^ρ` (`ρ > 0`) -/

theorem eventually_log_le_mul_rpow {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, Real.log N ≤ c * (N : ℝ) ^ ρ := by
  have hρ2 : 0 < ρ / 2 := by linarith
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (ρ / 2)) atTop atTop :=
    (tendsto_rpow_atTop hρ2).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2 / (ρ * c)), eventually_ge_atTop 2] with N hN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0:ℕ) < N := by omega
    exact_mod_cast this
  have h1 : Real.log (N : ℝ) ≤ (N : ℝ) ^ (ρ / 2) / (ρ / 2) :=
    Real.log_le_rpow_div hNpos.le hρ2
  have h2 : (N : ℝ) ^ (ρ / 2) / (ρ / 2) = 2 * (N : ℝ) ^ (ρ / 2) / ρ := by
    field_simp
  have h3 : 2 / ρ ≤ c * (N : ℝ) ^ (ρ / 2) := by
    have hρc : 0 < ρ * c := mul_pos hρ hc
    have ha : 2 / (ρ * c) ≤ (N : ℝ) ^ (ρ / 2) := hN
    rw [div_le_iff₀ hρc] at ha
    rw [div_le_iff₀ hρ]
    nlinarith [ha]
  have h4 : c * (N : ℝ) ^ (ρ / 2) * (N : ℝ) ^ (ρ / 2) = c * (N : ℝ) ^ ρ := by
    have h5 : (N : ℝ) ^ (ρ / 2) * (N : ℝ) ^ (ρ / 2) = (N : ℝ) ^ ρ := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    rw [mul_assoc, h5]
  calc Real.log (N : ℝ) ≤ 2 * (N : ℝ) ^ (ρ / 2) / ρ := by rw [← h2]; exact h1
    _ = (2 / ρ) * (N : ℝ) ^ (ρ / 2) := by ring
    _ ≤ c * (N : ℝ) ^ (ρ / 2) * (N : ℝ) ^ (ρ / 2) := by
        refine mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hNpos.le _)
    _ = c * (N : ℝ) ^ ρ := h4


/- ## Step 5: assembly of `R2.H1` from prime supply -/

open Classical in
/-- The statement `H1` of the reduction `Green43.green_43.R2` (copied verbatim). -/
def H1Statement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
    let x := (N : ℝ) ^ (0.51 : ℝ)
    let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
      Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
    (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ)

/-- **Incidence supply `R2.H1`, given prime supply in the dyadic band.** -/
theorem H1Statement_of_primeSupply
    (hPS : ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      c * x / Real.log x ≤
        ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card) :
    H1Statement := by
  obtain ⟨c, hc, X0, hPS⟩ := hPS
  intro δ hδ
  have htend51 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.51 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have htend49 : Tendsto (fun N : ℕ => (N : ℝ) ^ (0.49 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_le_mul_rpow (c := c / 8) (ρ := δ) (by linarith) hδ,
    eventually_log_le_mul_rpow (c := c / 16) (ρ := 2 / 5) (by linarith) (by norm_num),
    htend49.eventually_ge_atTop 2, htend51.eventually_ge_atTop (max X0 1),
    eventually_ge_atTop 3] with N hlog1 hlog2 h49 hX0le hN3
  intro a
  dsimp only
  set x : ℝ := (N : ℝ) ^ (0.51 : ℝ) with hx
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have h : (0 : ℕ) < N := by omega
    exact_mod_cast h
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have h : (1 : ℕ) ≤ N := by omega
    exact_mod_cast h
  have hxg : (max X0 1) ≤ x := by rw [hx]; exact hX0le
  have hxX0 : X0 ≤ x := le_trans (le_max_left _ _) hxg
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxg
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h2xN : 2 * x ≤ (N : ℝ) := by
    have hstep : (N : ℝ) ^ (0.49 : ℝ) * (N : ℝ) ^ (0.51 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      have h : (0.49 : ℝ) + 0.51 = 1 := by norm_num
      rw [h, Real.rpow_one]
    calc 2 * x = 2 * (N : ℝ) ^ (0.51 : ℝ) := by rw [hx]
      _ ≤ (N : ℝ) ^ (0.49 : ℝ) * (N : ℝ) ^ (0.51 : ℝ) :=
          mul_le_mul_of_nonneg_right h49 (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := hstep
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogx_eq : Real.log x = (0.51 : ℝ) * Real.log (N : ℝ) := by
    rw [hx]; exact Real.log_rpow hNpos _
  have hlogx_pos : 0 < Real.log x := by rw [hlogx_eq]; nlinarith
  have hlogx_le : Real.log x ≤ Real.log (N : ℝ) := by rw [hlogx_eq]; nlinarith
  -- (A) `N^(1-δ) ≤ c*N/(4 log N)`
  have hA : (N : ℝ) ^ (1 - δ) ≤ c * (N : ℝ) / (4 * Real.log (N : ℝ)) := by
    have h1 : 4 * Real.log (N : ℝ) ≤ c * (N : ℝ) ^ δ := by nlinarith [hlog1]
    have key : (N : ℝ) ^ (1 - δ) * (4 * Real.log (N : ℝ)) ≤ c * (N : ℝ) := by
      calc (N : ℝ) ^ (1 - δ) * (4 * Real.log (N : ℝ))
          ≤ (N : ℝ) ^ (1 - δ) * (c * (N : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
        _ = c * ((N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ) := by ring
        _ = c * (N : ℝ) := by
            have h2 : (N : ℝ) ^ (1 - δ) * (N : ℝ) ^ δ = (N : ℝ) := by
              rw [← Real.rpow_add hNpos]
              have h3 : 1 - δ + δ = 1 := by ring
              rw [h3, Real.rpow_one]
            rw [h2]
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- (B) `N/(2x) + 3x ≤ c*N/(4 log N)`
  have hB : (N : ℝ) / (2 * x) + 3 * x ≤ c * (N : ℝ) / (4 * Real.log (N : ℝ)) := by
    have hxp : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ x := by
      rw [hx]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hxle : x ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [hx]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hN3pos : (0 : ℝ) < (N : ℝ) ^ ((3 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
    have h1 : (N : ℝ) / (2 * x) ≤ (N : ℝ) ^ ((3 : ℝ) / 5) / 2 := by
      have hinv : x⁻¹ ≤ ((N : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hNpos _) hxp
      have hNr : (N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5))⁻¹ = (N : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [show ((3 : ℝ) / 5) = 1 - 2 / 5 by norm_num, Real.rpow_sub hNpos, Real.rpow_one]
        simp [div_eq_mul_inv]
      have hxne : x ≠ 0 := ne_of_gt hxpos
      calc (N : ℝ) / (2 * x) = ((N : ℝ) * x⁻¹) / 2 := by field_simp
        _ ≤ ((N : ℝ) * ((N : ℝ) ^ ((2 : ℝ) / 5))⁻¹) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hNpos.le) (by norm_num)
        _ = (N : ℝ) ^ ((3 : ℝ) / 5) / 2 := by rw [hNr]
    have hsum : (N : ℝ) / (2 * x) + 3 * x ≤ 4 * (N : ℝ) ^ ((3 : ℝ) / 5) := by
      nlinarith [h1, hxle, hN3pos]
    have h3 : 4 * (N : ℝ) ^ ((3 : ℝ) / 5) ≤ c * (N : ℝ) / (4 * Real.log (N : ℝ)) := by
      have h16 : 16 * Real.log (N : ℝ) ≤ c * (N : ℝ) ^ ((2 : ℝ) / 5) := by nlinarith [hlog2]
      have key : 16 * (N : ℝ) ^ ((3 : ℝ) / 5) * Real.log (N : ℝ) ≤ c * (N : ℝ) := by
        calc 16 * (N : ℝ) ^ ((3 : ℝ) / 5) * Real.log (N : ℝ)
            = (N : ℝ) ^ ((3 : ℝ) / 5) * (16 * Real.log (N : ℝ)) := by ring
          _ ≤ (N : ℝ) ^ ((3 : ℝ) / 5) * (c * (N : ℝ) ^ ((2 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left h16 (Real.rpow_nonneg hNpos.le _)
          _ = c * ((N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5)) := by ring
          _ = c * (N : ℝ) := by
              have h : (N : ℝ) ^ ((3 : ℝ) / 5) * (N : ℝ) ^ ((2 : ℝ) / 5) = (N : ℝ) := by
                rw [← Real.rpow_add hNpos]
                have h2 : (3 : ℝ) / 5 + 2 / 5 = 1 := by norm_num
                rw [h2, Real.rpow_one]
              rw [h]
      rw [le_div_iff₀ (by positivity)]
      have e : 4 * (N : ℝ) ^ ((3 : ℝ) / 5) * (4 * Real.log (N : ℝ))
          = 16 * (N : ℝ) ^ ((3 : ℝ) / 5) * Real.log (N : ℝ) := by ring
      rw [e]
      exact key
    linarith
  -- (C) double counting + class lengths
  have hdc : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (mult N a x n : ℝ)
      = ∑ p ∈ band N x, ((classFinset N a p).card : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_mult_eq]
  have hcl : ∑ p ∈ band N x, ((N : ℝ) / (p : ℝ) - 1)
      ≤ ∑ p ∈ band N x, ((classFinset N a p).card : ℝ) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨-, hpprime, -, hp2x⟩ := Finset.mem_filter.mp hp
    have hpN : p ≤ N := by
      have h1 : (p : ℝ) ≤ (N : ℝ) := by linarith
      exact_mod_cast h1
    exact classFinset_card_ge N a hpprime hpN
  have hsplit : ∑ p ∈ band N x, ((N : ℝ) / (p : ℝ) - 1)
      = (N : ℝ) * (∑ p ∈ band N x, ((p : ℝ))⁻¹) - ((band N x).card : ℝ) := by
    have h1 : ∑ p ∈ band N x, (N : ℝ) / (p : ℝ)
        = (N : ℝ) * ∑ p ∈ band N x, ((p : ℝ))⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [div_eq_mul_inv]
    rw [Finset.sum_sub_distrib, h1]
    congr 1
    simp
  have hrec : ((band N x).card : ℝ) * (2 * x)⁻¹ ≤ ∑ p ∈ band N x, ((p : ℝ))⁻¹ := by
    calc ((band N x).card : ℝ) * (2 * x)⁻¹ = ∑ _p ∈ band N x, (2 * x)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ band N x, ((p : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨-, hpprime, -, hp2x⟩ := Finset.mem_filter.mp hp
          have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpprime.pos
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le hp0 hp2x.le
  have hKlo : c * x / Real.log x - 1 ≤ ((band N x).card : ℝ) := by
    have h1 : c * x / Real.log x ≤
        (((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p =>
          Nat.Prime p ∧ x ≤ (p : ℝ)).card : ℝ) := hPS x hxX0
    have h2 : (((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p =>
          Nat.Prime p ∧ x ≤ (p : ℝ)).card : ℝ) ≤ ((band N x).card : ℝ) + 1 := by
      have h3 := card_ps_le N x hxpos.le h2xN
      exact_mod_cast h3
    linarith
  have hKhi : ((band N x).card : ℝ) ≤ 3 * x := card_band_le N x hx1
  have hkey : c * (N : ℝ) / (2 * Real.log x) - ((N : ℝ) / (2 * x) + 3 * x)
      ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (mult N a x n : ℝ) := by
    rw [hdc]
    have hxne : x ≠ 0 := ne_of_gt hxpos
    have hLne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
    have halg : (N : ℝ) * (c * x / Real.log x - 1) * (2 * x)⁻¹ - ((band N x).card : ℝ)
        = c * (N : ℝ) / (2 * Real.log x) - (N : ℝ) / (2 * x) - ((band N x).card : ℝ) := by
      field_simp
      try ring
    have hstep1 : (N : ℝ) * (c * x / Real.log x - 1) * (2 * x)⁻¹ ≤
        (N : ℝ) * ((band N x).card : ℝ) * (2 * x)⁻¹ := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hKlo (by positivity : (0 : ℝ) ≤ (2 * x)⁻¹)) hNpos.le
    have hstep2 : (N : ℝ) * ((band N x).card : ℝ) * (2 * x)⁻¹
        ≤ (N : ℝ) * (∑ p ∈ band N x, ((p : ℝ))⁻¹) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hrec hNpos.le
    have hstep3 : (N : ℝ) * (∑ p ∈ band N x, ((p : ℝ))⁻¹) - ((band N x).card : ℝ)
        ≤ ∑ p ∈ band N x, ((classFinset N a p).card : ℝ) := by
      rw [← hsplit]
      exact hcl
    have h3 : (N : ℝ) * (c * x / Real.log x - 1) * (2 * x)⁻¹ - ((band N x).card : ℝ)
        ≤ ∑ p ∈ band N x, ((classFinset N a p).card : ℝ) := by linarith
    have h4 : c * (N : ℝ) / (2 * Real.log x) - ((N : ℝ) / (2 * x) + 3 * x)
        ≤ (N : ℝ) * (c * x / Real.log x - 1) * (2 * x)⁻¹ - ((band N x).card : ℝ) := by
      linarith [halg, hKhi]
    linarith
  have hmid : c * (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ c * (N : ℝ) / (2 * Real.log x) := by
    have hinv : 1 / Real.log (N : ℝ) ≤ 1 / Real.log x :=
      one_div_le_one_div_of_le hlogx_pos hlogx_le
    have hc2 : (0 : ℝ) ≤ c * (N : ℝ) / 2 := by positivity
    have hLne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlogN
    have hLxne : Real.log x ≠ 0 := ne_of_gt hlogx_pos
    calc c * (N : ℝ) / (2 * Real.log (N : ℝ))
        = (c * (N : ℝ) / 2) * (1 / Real.log (N : ℝ)) := by field_simp
      _ ≤ (c * (N : ℝ) / 2) * (1 / Real.log x) := mul_le_mul_of_nonneg_left hinv hc2
      _ = c * (N : ℝ) / (2 * Real.log x) := by field_simp
  have hmid2 : c * (N : ℝ) / (4 * Real.log (N : ℝ)) + c * (N : ℝ) / (4 * Real.log (N : ℝ))
      ≤ c * (N : ℝ) / (2 * Real.log x) := by
    have e : c * (N : ℝ) / (4 * Real.log (N : ℝ)) + c * (N : ℝ) / (4 * Real.log (N : ℝ))
        = c * (N : ℝ) / (2 * Real.log (N : ℝ)) := by
      field_simp
      ring
    rw [e]
    exact hmid
  have hfinal : (N : ℝ) ^ (1 - δ)
      ≤ c * (N : ℝ) / (2 * Real.log x) - ((N : ℝ) / (2 * x) + 3 * x) := by
    linarith [hA, hB, hmid2]
  have hsum_rf : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (mult N a x n : ℝ)
      = ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (rf N a x n : ℝ) :=
    Finset.sum_congr rfl fun n _ => by rw [mult_eq_rf]
  show (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), (rf N a x n : ℝ)
  rw [← hsum_rf]
  linarith [hfinal, hkey]

/-- The same statement as `H1Statement`, spelled out (so that it can be matched against
`OMA.R_Green43_green_43_R2.H1` verbatim). -/
theorem H1_of_primeSupply
    (hPS : ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      c * x / Real.log x ≤
        ((Finset.range (⌊2 * x⌋₊ + 1)).filter fun p => Nat.Prime p ∧ x ≤ (p : ℝ)).card) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℤ,
      let x := (N : ℝ) ^ (0.51 : ℝ)
      let r := fun n : ℤ => ((Finset.range (N + 1)).filter fun p =>
        Nat.Prime p ∧ x ≤ (p : ℝ) ∧ (p : ℝ) < 2 * x ∧ (p : ℤ) ∣ (n - a p)).card
      (N : ℝ) ^ (1 - δ) ≤ ∑ n ∈ Finset.Icc (1 : ℤ) N, (r n : ℝ) :=
  H1Statement_of_primeSupply hPS

end OMA.Green43R2H1


/- ## Assembly -/

theorem OMA.solution : OMA.R_Green43_green_43_R2.H1 :=
  OMA.Green43R2H1.H1_of_primeSupply Green43PS.prime_supply_band

