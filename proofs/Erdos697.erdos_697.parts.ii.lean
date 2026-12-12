import FormalConjectures.ErdosProblems.«697»

section

/-!
# Erdős 697: the density defining `δ m α` exists (independent proof)

The set `S = {n | ∃ d ≡ 1 (mod m), 1 < d < exp (m ^ α), d ∣ n}` is periodic with period
`L = N !` where `N = ⌊exp (m ^ α)⌋₊`, since every admissible `d` is at most `N` and so divides `L`.

A periodic set has a density. Let `c(b) = #(S ∩ [0, b))`. Splitting `[0, L + b)` at `L` gives
`c(L + b) = c(L) + c(b)`. By induction, `c(q L + r) = q c(L) + c(r)`. Hence
`|c(b) - b c(L) / L| ≤ L`, so `c(b) / b → c(L) / L`.

The proof does not use the upstream `density_exists`, which is still `sorry`. Once
google-deepmind/formal-conjectures#8550 defines `δ` with `Classical.epsilon`,
`hasDensity_δ'` below gives `δ`'s defining property without `sorryAx`.
-/

open Filter Real
open scoped Topology

namespace OMA.E697

set_option maxHeartbeats 1000000 in
/-- `count S b = #{n < b | n ∈ S}`. -/
noncomputable def count (S : Set ℕ) (b : ℕ) : ℕ :=
  open scoped Classical in ∑ i ∈ Finset.range b, if i ∈ S then 1 else 0

set_option maxHeartbeats 1000000 in
lemma count_add_period {S : Set ℕ} {L : ℕ} (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (b : ℕ) :
    count S (L + b) = count S L + count S b := by
  classical
  unfold count
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm L i, hper]

set_option maxHeartbeats 1000000 in
lemma count_mul_add {S : Set ℕ} {L : ℕ} (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (q r : ℕ) :
    count S (q * L + r) = q * count S L + count S r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * L + r = L + (q * L + r) by ring, count_add_period hper, ih]
    ring

set_option maxHeartbeats 1000000 in
lemma count_le_self (S : Set ℕ) (b : ℕ) : count S b ≤ b := by
  classical
  unfold count
  calc _ ≤ ∑ _i ∈ Finset.range b, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = b := by simp

set_option maxHeartbeats 1000000 in
lemma ncard_eq_count (S : Set ℕ) (b : ℕ) : ((S ∩ Set.univ) ∩ Set.Iio b).ncard = count S b := by
  classical
  have : (S ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
    ext n; simp [and_comm]
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  rfl

set_option maxHeartbeats 1000000 in
/-- The deviation of `count S b` from `b · count S L / L` is at most `L`. -/
lemma count_dev {S : Set ℕ} {L : ℕ} (hL : 0 < L) (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (b : ℕ) :
    |(count S b : ℝ) - b * (count S L / L)| ≤ L := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hb : b = b / L * L + b % L := (Nat.div_add_mod' b L).symm
  have hcnt := count_mul_add hper (b / L) (b % L)
  rw [← hb] at hcnt
  have hr : b % L < L := Nat.mod_lt _ hL
  have hcr := count_le_self S (b % L)
  have hcL := count_le_self S L
  have hbR : (b : ℝ) = (b / L : ℕ) * L + (b % L : ℕ) := by exact_mod_cast hb
  have hcntR : (count S b : ℝ) = (b / L : ℕ) * count S L + count S (b % L) := by
    exact_mod_cast hcnt
  have key : (count S b : ℝ) - b * (count S L / L)
      = count S (b % L) - (b % L : ℕ) * (count S L / L) := by
    rw [hcntR, hbR]; field_simp; ring
  rw [key]
  have h1 : ((count S (b % L) : ℕ) : ℝ) ≤ L := by exact_mod_cast (hcr.trans hr.le)
  have h2 : (0 : ℝ) ≤ (b % L : ℕ) * (count S L / L) := by positivity
  have h3 : ((b % L : ℕ) : ℝ) * (count S L / L) ≤ L := by
    have : (count S L : ℝ) / L ≤ 1 := by
      rw [div_le_one hLR]; exact_mod_cast hcL
    have hrL : ((b % L : ℕ) : ℝ) ≤ L := by exact_mod_cast hr.le
    calc ((b % L : ℕ) : ℝ) * (count S L / L) ≤ L * 1 := by
          apply mul_le_mul hrL this (by positivity) hLR.le
      _ = L := mul_one _
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (count S (b % L))]

set_option maxHeartbeats 1000000 in
/-- A set of naturals that is periodic with a positive period has a natural density. -/
theorem hasDensity_of_periodic {S : Set ℕ} {L : ℕ} (hL : 0 < L)
    (hper : ∀ n, n + L ∈ S ↔ n ∈ S) : S.HasDensity ((count S L : ℝ) / L) := by
  set c : ℝ := (count S L : ℝ) / L
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hU : ∀ b : ℕ, (Set.univ ∩ Set.Iio b).ncard = b := fun b => by
    rw [Set.univ_inter, show (Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) by
      ext; simp, Set.ncard_coe_finset, Finset.card_range]
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (L / ε)
  refine ⟨N + 1, fun b hb => ?_⟩
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hbN : (N : ℝ) < b := by exact_mod_cast (by omega : N < b)
  simp only [Set.partialDensity, hU, ncard_eq_count, Real.dist_eq]
  have hd := count_dev hL hper b
  have : (count S b : ℝ) / b - c = ((count S b : ℝ) - b * c) / b := by
    field_simp
  rw [this, abs_div, abs_of_pos hbpos, div_lt_iff₀ hbpos]
  have : L / ε < b := lt_trans hN hbN
  rw [div_lt_iff₀ hε] at this
  calc _ ≤ (L : ℝ) := hd
    _ < ε * b := by linarith

set_option maxHeartbeats 1000000 in
/-- The set from Erdős 697 is periodic with period `⌊exp (m ^ α)⌋₊ !`. -/
theorem density_exists' (m : ℕ) (α : ℝ) : ∃ δ, Set.HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} δ := by
  set L := (⌊exp ((m : ℝ) ^ α)⌋₊).factorial
  have hL : 0 < L := Nat.factorial_pos _
  refine ⟨_, hasDensity_of_periodic hL fun n => ?_⟩
  have hdL : ∀ d : ℕ, (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α)) → d ∣ L := fun d hd => by
    have h1 : 1 < d := by exact_mod_cast hd.1
    exact Nat.dvd_factorial (by omega) (Nat.le_floor hd.2.le)
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mp h3⟩
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mpr h3⟩

set_option maxHeartbeats 1000000 in
/-- `δ`'s defining property, from `density_exists'`. Works for the `Classical.epsilon`
definition of #8550 and for the earlier `choose` definition. -/
theorem hasDensity_δ' (m : ℕ) (α : ℝ) : Set.HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} (Erdos697.δ m α) :=
  by first
    | exact Classical.epsilon_spec (density_exists' m α)
    | exact (density_exists' m α).choose_spec

end OMA.E697

end

section

/-!
Averages of `w ^ Ω (gcd M e)` over `e < M`: the product formula over primes and local bounds.
-/

open Finset ArithmeticFunction

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
/-- `A w M = ∑_{e < M} w ^ Ω (gcd M e)`. -/
noncomputable def A (w : ℝ) (M : ℕ) : ℝ := ∑ e ∈ range M, w ^ cardFactors (M.gcd e)

set_option maxHeartbeats 1000000 in
noncomputable def Fw (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else w ^ cardFactors n, by simp⟩

set_option maxHeartbeats 1000000 in
noncomputable def phiR : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩

set_option maxHeartbeats 1000000 in
lemma Fw_apply (w : ℝ) {n : ℕ} (hn : n ≠ 0) : Fw w n = w ^ cardFactors n := by
  simp [Fw, hn]

set_option maxHeartbeats 1000000 in
lemma Fw_mult (w : ℝ) : (Fw w).IsMultiplicative := by
  refine ⟨by simp [Fw], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [Fw, hm]
  by_cases hn : n = 0
  · simp [Fw, hn]
  rw [Fw_apply w hm, Fw_apply w hn, Fw_apply w (mul_ne_zero hm hn), cardFactors_mul hm hn,
    pow_add]

set_option maxHeartbeats 1000000 in
lemma phiR_mult : phiR.IsMultiplicative := by
  refine ⟨by simp [phiR], fun {m n} hmn => ?_⟩
  simp [phiR, Nat.totient_mul hmn]

set_option maxHeartbeats 1000000 in
lemma A_eq_conv (w : ℝ) {M : ℕ} (hM : M ≠ 0) : A w M = (Fw w * phiR) M := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Fw w a * phiR b)]
  unfold A
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e => M.gcd e) (t := M.divisors)
      (fun e _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hM⟩)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hi)
  rw [Finset.sum_congr rfl (g := fun _ => w ^ cardFactors i)
      (fun e he => by rw [(Finset.mem_filter.mp he).2])]
  rw [Finset.sum_const, nsmul_eq_mul, ← Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hi),
    Fw_apply w hi0]
  simp [phiR, mul_comm]

set_option maxHeartbeats 1000000 in
/-- Local factor at `p ^ a`. -/
noncomputable def T (w : ℝ) (p a : ℕ) : ℝ := ∑ j ∈ range (a + 1), w ^ j * ((p ^ (a - j)).totient : ℝ)

set_option maxHeartbeats 1000000 in
lemma conv_pp (w : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) : (Fw w * phiR) (p ^ a) = T w p a := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => Fw w x * phiR y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hj hp.pos, Fw_apply w (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  simp [phiR]

set_option maxHeartbeats 1000000 in
lemma T_zero (w : ℝ) (p : ℕ) : T w p 0 = 1 := by simp [T]

set_option maxHeartbeats 1000000 in
lemma T_succ (w : ℝ) (p a : ℕ) : T w p (a + 1) = ((p ^ (a + 1)).totient : ℝ) + w * T w p a := by
  unfold T
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, Nat.add_sub_add_right]
  ring

set_option maxHeartbeats 1000000 in
lemma T_nonneg {w : ℝ} (hw : 0 ≤ w) (p a : ℕ) : 0 ≤ T w p a :=
  Finset.sum_nonneg fun _ _ => by positivity

set_option maxHeartbeats 1000000 in
lemma totient_pp_cast {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p ^ (a + 1)).totient : ℝ) = (p : ℝ) ^ a * ((p : ℝ) - 1) := by
  rw [Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  ring

set_option maxHeartbeats 1000000 in
lemma T_le_z {z : ℝ} (hz1 : 1 ≤ z) {p : ℕ} (hp : p.Prime) (hzp : z < p) (a : ℕ) :
    T z p a ≤ (p : ℝ) ^ a * (((p : ℝ) - 1) / ((p : ℝ) - z)) := by
  have hpz : 0 < (p : ℝ) - z := by linarith
  induction a with
  | zero =>
    rw [T_zero, pow_zero, one_mul, le_div_iff₀ hpz]
    linarith
  | succ a ih =>
    rw [T_succ, totient_pp_cast hp]
    calc (p : ℝ) ^ a * ((p : ℝ) - 1) + z * T z p a
        ≤ (p : ℝ) ^ a * ((p : ℝ) - 1) + z * ((p : ℝ) ^ a * (((p : ℝ) - 1) / ((p : ℝ) - z))) := by
          gcongr
      _ = (p : ℝ) ^ (a + 1) * (((p : ℝ) - 1) / ((p : ℝ) - z)) := by
          field_simp
          ring

set_option maxHeartbeats 1000000 in
lemma T_le_y {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    T y p (a + 1) ≤ (p : ℝ) ^ (a + 1) * (1 - (1 - y) / p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  induction a with
  | zero =>
    rw [T_succ, totient_pp_cast hp, T_zero]
    apply le_of_eq
    field_simp
    ring
  | succ a ih =>
    rw [T_succ, totient_pp_cast hp]
    have h1 : y * T y p (a + 1) ≤ y * ((p : ℝ) ^ (a + 1) * (1 - (1 - y) / p)) := by gcongr
    have h2 : (p : ℝ) ^ (a + 1 + 1) * (1 - (1 - y) / p) -
        ((p : ℝ) ^ (a + 1) * ((p : ℝ) - 1) + y * ((p : ℝ) ^ (a + 1) * (1 - (1 - y) / p)))
        = y * (p : ℝ) ^ a * (1 - y) := by
      field_simp
      ring
    have h3 : 0 ≤ y * (p : ℝ) ^ a * (1 - y) := by
      have : 0 ≤ 1 - y := by linarith
      positivity
    linarith

set_option maxHeartbeats 1000000 in
lemma A_prod (w : ℝ) {M : ℕ} (hM : M ≠ 0) :
    A w M = ∏ p ∈ M.primeFactors, T w p (M.factorization p) := by
  rw [A_eq_conv w hM, ((Fw_mult w).mul phiR_mult).multiplicative_factorization _ hM, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp => conv_pp w (Nat.prime_of_mem_primeFactors hp) _

set_option maxHeartbeats 1000000 in
lemma cast_eq_prod {M : ℕ} (hM : M ≠ 0) :
    (M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) ^ (M.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rfl

set_option maxHeartbeats 1000000 in
lemma A_le_z {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) {M : ℕ} (hM : M ≠ 0) :
    A z M ≤ M * ∏ p ∈ M.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - z)) := by
  rw [A_prod z hM, cast_eq_prod hM, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => T_nonneg (by linarith) _ _) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact T_le_z hz1 hp' (by have := hp'.two_le; exact lt_of_lt_of_le hz2 (by exact_mod_cast this)) _

set_option maxHeartbeats 1000000 in
lemma A_le_y {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {M : ℕ} (hM : M ≠ 0) :
    A y M ≤ M * ∏ p ∈ M.primeFactors, (1 - (1 - y) / (p : ℝ)) := by
  rw [A_prod y hM, cast_eq_prod hM, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => T_nonneg hy0 _ _) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpos : M.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]; exact hp)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  rw [ha]
  exact T_le_y hy0 hy1 hp' a

set_option maxHeartbeats 1000000 in
/-- Sum over the multiples of `d` below `L`. -/
lemma sum_dvd (w : ℝ) {L d : ℕ} (hL : L ≠ 0) (hd : d ∣ L) :
    ∑ n ∈ (range L).filter (d ∣ ·), w ^ cardFactors (L.gcd n) = w ^ cardFactors d * A w (L / d) := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hL
  have hk0 : k ≠ 0 := right_ne_zero_of_mul hL
  have himg : (range (d * k)).filter (d ∣ ·) = (range k).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, ⟨e, rfl⟩⟩
      exact ⟨e, Nat.lt_of_mul_lt_mul_left hn, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left he (Nat.pos_of_ne_zero hd0), dvd_mul_right _ _⟩
  rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero hd0) h), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd0), A,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.gcd_mul_left, cardFactors_mul hd0 (Nat.gcd_ne_zero_left hk0), pow_add]

end OMA.E697i

end

section

open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
/-- The Rankin split, summed over `n < L`. -/
lemma count_bound {S : Set ℕ} {L : ℕ} (hL : L ≠ 0) (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ L)
    (hS : ∀ n ∈ S, ∃ d ∈ D, d ∣ n) {z y K : ℝ} (hz : 1 ≤ z) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (∑ n ∈ range L, (open scoped Classical in if n ∈ S then (1 : ℝ) else 0)) ≤
      z ^ (-K) * A z L + y ^ (-K) * ∑ d ∈ D, y ^ cardFactors d * A y (L / d) := by
  classical
  have hz0 : 0 < z := by linarith
  have key : ∀ n ∈ range L, (if n ∈ S then (1 : ℝ) else 0) ≤
      z ^ (-K) * z ^ cardFactors (L.gcd n) +
        y ^ (-K) * ∑ d ∈ D, (if d ∣ n then y ^ cardFactors (L.gcd n) else 0) := by
    intro n _
    have h1 : 0 ≤ z ^ (-K) * z ^ cardFactors (L.gcd n) := by positivity
    have h2 : 0 ≤ y ^ (-K) * ∑ d ∈ D, (if d ∣ n then y ^ cardFactors (L.gcd n) else 0) := by
      have : 0 ≤ ∑ d ∈ D, (if d ∣ n then y ^ cardFactors (L.gcd n) else 0) :=
        Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
      positivity
    split_ifs with hn
    · by_cases hK : (cardFactors (L.gcd n) : ℝ) ≤ K
      · obtain ⟨d, hd, hdn⟩ := hS n hn
        have hsingle : y ^ cardFactors (L.gcd n) ≤
            ∑ d ∈ D, (if d ∣ n then y ^ cardFactors (L.gcd n) else 0) := by
          have := Finset.single_le_sum (f := fun d => if d ∣ n then y ^ cardFactors (L.gcd n) else 0)
            (fun d _ => by split_ifs <;> positivity) hd
          simpa [hdn] using this
        have hone : 1 ≤ y ^ (-K) * y ^ cardFactors (L.gcd n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy0 hy1 (by linarith)
        have : y ^ (-K) * y ^ cardFactors (L.gcd n) ≤
            y ^ (-K) * ∑ d ∈ D, (if d ∣ n then y ^ cardFactors (L.gcd n) else 0) := by
          gcongr
        linarith
      · have hone : 1 ≤ z ^ (-K) * z ^ cardFactors (L.gcd n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hz0]
          exact Real.one_le_rpow hz (by push_neg at hK; linarith)
        linarith
    · linarith
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, sum_dvd y hL (hD d hd)]

set_option maxHeartbeats 1000000 in
/-- A product bounded termwise by exponentials. -/
lemma prod_le_exp_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ exp (g i)) : ∏ i ∈ s, f i ≤ exp (∑ i ∈ s, g i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod h0 h

set_option maxHeartbeats 1000000 in
/-- Primes up to `N`. -/
def P (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

set_option maxHeartbeats 1000000 in
/-- `S N = ∑_{p ≤ N} 1/p`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ p ∈ P N, (1 : ℝ) / p

set_option maxHeartbeats 1000000 in
lemma y_prod_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {M N : ℕ}
    (hsub : P N ⊆ M.primeFactors) :
    ∏ p ∈ M.primeFactors, (1 - (1 - y) / (p : ℝ)) ≤ exp (-(1 - y) * S N) := by
  have h := prod_le_exp_sum M.primeFactors (fun p => 1 - (1 - y) / (p : ℝ))
    (fun p => -(1 - y) * (1 / (p : ℝ)))
    (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 - y) / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      linarith)
    (fun p _ => by
      have := Real.add_one_le_exp (-(1 - y) * (1 / (p : ℝ)))
      linarith [show -(1 - y) * (1 / (p : ℝ)) + 1 = 1 - (1 - y) / (p : ℝ) by ring])
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum, S]
  have : ∑ p ∈ P N, (1 : ℝ) / p ≤ ∑ p ∈ M.primeFactors, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  nlinarith

set_option maxHeartbeats 1000000 in
lemma sum_inv_sq_P (N : ℕ) : ∑ p ∈ P N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  have hsub : P N ⊆ Ioo 0 (N + 1) := fun p hp => by
    simp only [P, Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_Ioo]
    exact ⟨hp.2.pos, hp.1⟩
  calc ∑ p ∈ P N, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ i ∈ Ioo 0 (N + 1), ((i : ℝ) ^ 2)⁻¹ := by
        simp only [one_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (N + 1)
    _ = 2 := by norm_num

set_option maxHeartbeats 1000000 in
lemma z_prod_le {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 3 / 2) {M N : ℕ}
    (hsub : M.primeFactors ⊆ P N) :
    ∏ p ∈ M.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - z)) ≤
      exp ((z - 1) * (S N + 8 * z)) := by
  have hloc : ∀ p ∈ P N, 1 / ((p : ℝ) - z) ≤ 1 / p + 4 * z * (1 / (p : ℝ) ^ 2) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by
      exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hpz : (p : ℝ) / 4 ≤ (p : ℝ) - z := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    have hpz0 : 0 < (p : ℝ) - z := by linarith
    have e : 1 / ((p : ℝ) - z) = 1 / p + z / (p * ((p : ℝ) - z)) := by
      field_simp; ring
    rw [e]
    have hq : z / (p * ((p : ℝ) - z)) ≤ 4 * z * (1 / (p : ℝ) ^ 2) := by
      rw [div_le_iff₀ (by positivity)]
      have e2 : 4 * z * (1 / (p : ℝ) ^ 2) * (p * ((p : ℝ) - z)) = 4 * z * ((p : ℝ) - z) / p := by
        field_simp
      rw [e2, le_div_iff₀ hp0]
      nlinarith
    linarith
  have h := prod_le_exp_sum M.primeFactors (fun p => ((p : ℝ) - 1) / ((p : ℝ) - z))
    (fun p => (z - 1) * (1 / ((p : ℝ) - z)))
    (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      apply div_nonneg <;> linarith)
    (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hpz0 : 0 < (p : ℝ) - z := by linarith
      have := Real.add_one_le_exp ((z - 1) * (1 / ((p : ℝ) - z)))
      have e : (z - 1) * (1 / ((p : ℝ) - z)) + 1 = ((p : ℝ) - 1) / ((p : ℝ) - z) := by
        field_simp; ring
      linarith)
  refine h.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.mul_sum]
  have hz0 : 0 ≤ z - 1 := by linarith
  apply mul_le_mul_of_nonneg_left _ hz0
  calc ∑ p ∈ M.primeFactors, 1 / ((p : ℝ) - z) ≤ ∑ p ∈ P N, 1 / ((p : ℝ) - z) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          apply div_nonneg <;> linarith
    _ ≤ ∑ p ∈ P N, (1 / (p : ℝ) + 4 * z * (1 / (p : ℝ) ^ 2)) := Finset.sum_le_sum hloc
    _ = S N + 4 * z * ∑ p ∈ P N, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, S]
    _ ≤ S N + 8 * z := by nlinarith [sum_inv_sq_P N]

end OMA.E697i

end

section
open Finset Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
/-- `Am n = ∑_{p ≤ n} log p / p`. -/
noncomputable def Am (n : ℕ) : ℝ := ∑ p ∈ P n, Real.log p / p

set_option maxHeartbeats 1000000 in
lemma div_le_fact (n : ℕ) {p : ℕ} (hp : p.Prime) : n / p ≤ (n.factorial).factorization p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  have h := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Finset.Ico 1 (n + 1) by simp; omega)
  simpa using h

set_option maxHeartbeats 1000000 in
lemma sum_div_log_le (n : ℕ) :
    ∑ p ∈ P n, (((n / p : ℕ) : ℝ) * Real.log p) ≤ Real.log (n.factorial) := by
  have hsub : (n.factorial).factorization.support ⊆ P n := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    simp only [P, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp.1).mp hp.2.1), hp.1⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_le_fact n hpr) hlog

set_option maxHeartbeats 1000000 in
/-- Mertens' first theorem (upper bound). -/
lemma Am_le {n : ℕ} (hn : 1 ≤ n) : Am n ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : ∀ p ∈ P n, ((n : ℝ) / p - 1) * Real.log p ≤ ((n / p : ℕ) : ℝ) * Real.log p := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h1 : n < p * (n / p + 1) := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hpr.pos
      nlinarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have h2 : (n : ℝ) < p * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    rw [sub_le_iff_le_add, div_le_iff₀ hp0]
    linarith
  have h1 := (Finset.sum_le_sum hlow).trans (sum_div_log_le n)
  have hfac : Real.log (n.factorial) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
  have htheta : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0.le
    rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
  have hexp : ∑ p ∈ P n, ((n : ℝ) / p - 1) * Real.log p = n * Am n - ∑ p ∈ P n, Real.log p := by
    rw [Am, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hexp] at h1
  have : (n : ℝ) * Am n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn0

set_option maxHeartbeats 1000000 in
lemma P_succ (n : ℕ) : P (n + 1) = if (n + 1).Prime then insert (n + 1) (P n) else P n := by
  unfold P
  rw [Finset.range_add_one, Finset.filter_insert]

set_option maxHeartbeats 1000000 in
lemma not_mem_P (n : ℕ) : n + 1 ∉ P n := by simp [P]

set_option maxHeartbeats 1000000 in
lemma S_succ (n : ℕ) : S (n + 1) = S n + (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold S
  rw [P_succ]
  split_ifs
  · rw [Finset.sum_insert (not_mem_P n), add_comm]
  · simp

set_option maxHeartbeats 1000000 in
lemma Am_succ (n : ℕ) :
    Am (n + 1) = Am n + (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold Am
  rw [P_succ]
  split_ifs
  · rw [Finset.sum_insert (not_mem_P n), add_comm]
  · simp

set_option maxHeartbeats 1000000 in
noncomputable def G (n : ℕ) : ℝ :=
  S n - (Am n - Real.log n - Real.log 4) / Real.log n - Real.log (Real.log n)

set_option maxHeartbeats 1000000 in
lemma G_step {n : ℕ} (hn : 2 ≤ n) : G (n + 1) ≤ G n := by
  set u := Real.log n with hu
  set v := Real.log ((n + 1 : ℕ) : ℝ) with hv
  have hu0 : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have huv : u ≤ v := Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hΔ : S (n + 1) - S n = (Am (n + 1) - Am n) / v := by
    rw [S_succ, Am_succ]
    split_ifs
    · field_simp
      rw [← hv]
      ring
    · simp
  have hid : G (n + 1) - G n = (Am n - Real.log 4) * (1 / u - 1 / v) - (Real.log v - Real.log u) := by
    have hG1 : G (n + 1) = S (n + 1) - (Am (n + 1) - v - Real.log 4) / v - Real.log v := rfl
    have hG0 : G n = S n - (Am n - u - Real.log 4) / u - Real.log u := rfl
    rw [hG1, hG0]
    have : S (n + 1) = S n + (Am (n + 1) - Am n) / v := by linarith
    rw [this]
    field_simp
    ring
  have hA := Am_le (n := n) (by omega)
  have hnn : 0 ≤ 1 / u - 1 / v := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hu0 huv
  have hb : (Am n - Real.log 4) * (1 / u - 1 / v) ≤ u * (1 / u - 1 / v) :=
    mul_le_mul_of_nonneg_right (by linarith) hnn
  have hlog : 1 - u / v ≤ Real.log v - Real.log u := by
    rw [← Real.log_div hv0.ne' hu0.ne']
    have := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < v / u)
    rwa [inv_div] at this
  have : u * (1 / u - 1 / v) = 1 - u / v := by field_simp
  linarith

set_option maxHeartbeats 1000000 in
lemma G_le {n : ℕ} (hn : 2 ≤ n) : G n ≤ G 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (G_step hk).trans ih

set_option maxHeartbeats 1000000 in
/-- Mertens' second theorem (upper bound): `∑_{p ≤ n} 1/p ≤ log log n + C`. -/
theorem S_le_loglog {n : ℕ} (hn : 2 ≤ n) : S n ≤ Real.log (Real.log n) + G 2 := by
  have h := G_le hn
  have hu0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hA := Am_le (n := n) (by omega)
  have : (Am n - Real.log n - Real.log 4) / Real.log n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
  have e : G n = S n - (Am n - Real.log n - Real.log 4) / Real.log n - Real.log (Real.log n) := rfl
  linarith

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i
set_option maxHeartbeats 1000000 in
lemma S_le_loglog_ex : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → S n ≤ Real.log (Real.log n) + C :=
  ⟨G 2, fun _ hn => S_le_loglog hn⟩
end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

/-! ### Brun's pure sieve: combinatorial part -/

set_option maxHeartbeats 1000000 in
lemma alt_choose_real (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ) = (-1) ^ m * (n.choose m : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (@Int.alternating_sum_range_choose_eq_choose n m)
  push_cast at h
  exact h

/- Bonferroni inequality (even truncation of inclusion–exclusion). -/
set_option maxHeartbeats 1000000 in
lemma bonf {β : Type*} [DecidableEq β] (s : Finset β) (k : ℕ) :
    (if s = ∅ then (1 : ℝ) else 0) ≤ ∑ T ∈ s.powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card := by
  classical
  rw [Finset.sum_filter]
  have e := Finset.sum_powerset_apply_card (fun j => if j ≤ 2 * k then (-1 : ℝ) ^ j else 0) (x := s)
  beta_reduce at e
  rw [e]
  by_cases hs : s = ∅
  · subst hs; simp
  rw [if_neg hs]
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 :=
    ⟨s.card - 1, by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs); omega⟩
  rw [hn]
  by_cases hk : n + 1 ≤ 2 * k
  · have : ∑ j ∈ Finset.range (n + 1 + 1), (n + 1).choose j • (if j ≤ 2 * k then (-1 : ℝ) ^ j else 0)
        = ∑ j ∈ Finset.range (n + 1 + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) := by
      apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
      rw [if_pos (by omega), nsmul_eq_mul]; ring
    rw [this, alt_choose_real]; simp
  · push_neg at hk
    have : ∑ j ∈ Finset.range (n + 1 + 1), (n + 1).choose j • (if j ≤ 2 * k then (-1 : ℝ) ^ j else 0)
        = ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) := by
      rw [← Finset.sum_subset (s₁ := Finset.range (2 * k + 1)) (by intro j; simp; omega)]
      · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_range] at hj
        rw [if_pos (by omega), nsmul_eq_mul]; ring
      · intro j _ hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]; simp
    rw [this, alt_choose_real]
    rw [pow_mul]; norm_num

/- Counting an arithmetic progression intersected with multiples of `d`. -/
set_option maxHeartbeats 1000000 in
lemma card_ap {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hc : Nat.Coprime m d) (a t : ℕ) :
    |((((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ d ∣ n)).card : ℕ) : ℝ) - t / (m * d)| ≤ 1 := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hc a 0
  have hset : (Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ d ∣ n)
      = (Finset.range t).filter (fun n => n ≡ c [MOD m * d]) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range]; constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨h2.trans hc1.symm, (Nat.modEq_zero_iff_dvd.mpr h3).trans hc2.symm⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h2a, h2b⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h2
      exact ⟨h1, h2a.trans hc1, Nat.modEq_zero_iff_dvd.mp (h2b.trans hc2)⟩
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  rw [hset, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card t hmd c]
  have hmdR : (0 : ℝ) < (m : ℝ) * d := by exact_mod_cast hmd
  have key : ((t / (m * d) : ℕ) : ℝ) ≤ (t : ℝ) / (m * d) ∧ (t : ℝ) / (m * d) < (t / (m * d) : ℕ) + 1 := by
    constructor
    · rw [le_div_iff₀ hmdR]; exact_mod_cast Nat.div_mul_le_self t (m * d)
    · rw [div_lt_iff₀ hmdR]
      have := Nat.lt_div_mul_add (a := t) hmd
      exact_mod_cast (by nlinarith [this] : t < (t / (m * d) + 1) * (m * d))
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith [key.1, key.2]

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma prod_dvd_iff {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (n : ℕ) :
    (∏ p ∈ T, p) ∣ n ↔ ∀ p ∈ T, p ∣ n :=
  ⟨fun h p hp => (Finset.dvd_prod_of_mem _ hp).trans h,
   fun h => Finset.prod_primes_dvd n (fun p hp => (hT p hp).prime) h⟩

/- Brun's pure sieve, before estimating the counts. -/
set_option maxHeartbeats 1000000 in
lemma sieve_le (m a t k : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    ((((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℕ) : ℝ) ≤
      ∑ T ∈ Q.powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card *
        ((((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ (∏ p ∈ T, p) ∣ n)).card : ℕ) : ℝ) := by
  classical
  set A := (Finset.range t).filter (fun n => n ≡ a [MOD m]) with hA
  have h1 : (Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Q, ¬ p ∣ n)
      = A.filter (fun n => Q.filter (· ∣ n) = ∅) := by
    ext n; simp [A, Finset.filter_eq_empty_iff, and_assoc]
  have h2 : ∀ T : Finset ℕ, (Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ (∏ p ∈ T, p) ∣ n)
      = A.filter (fun n => (∏ p ∈ T, p) ∣ n) := by
    intro T; rw [hA, Finset.filter_filter]
  rw [h1, Finset.card_filter]
  push_cast
  calc ∑ n ∈ A, (if Q.filter (· ∣ n) = ∅ then (1 : ℝ) else 0)
      ≤ ∑ n ∈ A, ∑ T ∈ (Q.filter (· ∣ n)).powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card :=
        Finset.sum_le_sum (fun n _ => bonf _ k)
    _ = ∑ n ∈ A, ∑ T ∈ Q.powerset with T.card ≤ 2 * k,
          (if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0) := by
        apply Finset.sum_congr rfl; intro n _
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hT, hc⟩
          have hTQ : T ⊆ Q := hT.trans (Finset.filter_subset _ _)
          refine ⟨⟨hTQ, hc⟩, (prod_dvd_iff (fun p hp => hQ p (hTQ hp)) n).mpr ?_⟩
          intro p hp; exact (Finset.mem_filter.mp (hT hp)).2
        · rintro ⟨⟨hTQ, hc⟩, hd⟩
          refine ⟨?_, hc⟩
          intro p hp
          exact Finset.mem_filter.mpr ⟨hTQ hp,
            (prod_dvd_iff (fun p hp => hQ p (hTQ hp)) n).mp hd p hp⟩
    _ = ∑ T ∈ Q.powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card *
          (((A.filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℕ) : ℝ) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro T _
        rw [Finset.card_filter]; push_cast; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro n _
        split_ifs <;> simp
    _ = _ := by
        apply Finset.sum_congr rfl; intro T _; rw [h2]

set_option maxHeartbeats 1000000 in
lemma coprime_prod {m : ℕ} {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime ∧ ¬ p ∣ m) :
    Nat.Coprime m (∏ p ∈ T, p) :=
  Nat.Coprime.prod_right (fun p hp => (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (hT p hp).1).mpr (hT p hp).2)))

/- Brun's pure sieve with the counts estimated. -/
set_option maxHeartbeats 1000000 in
lemma sieve_main {m : ℕ} (hm : 0 < m) (a t k : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ m) :
    ((((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Q, ¬ p ∣ n)).card : ℕ) : ℝ) ≤
      (t / m) * ∑ T ∈ Q.powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ))
      + (((Q.powerset.filter (fun T => T.card ≤ 2 * k)).card : ℕ) : ℝ) := by
  refine (sieve_le m a t k Q (fun p hp => (hQ p hp).1)).trans ?_
  rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro T hT
  have hTQ : T ⊆ Q := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (hQ p (hTQ hp)).1.pos)
  have hc := card_ap hm hpos (coprime_prod (fun p hp => hQ p (hTQ hp))) a t
  have heq : (t : ℝ) / (m * ((∏ p ∈ T, p : ℕ) : ℝ)) = (t / m) * ∏ p ∈ T, (1 / (p : ℝ)) := by
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    field_simp
  rw [heq] at hc
  have hs : ((-1 : ℝ) ^ T.card) = 1 ∨ ((-1 : ℝ) ^ T.card) = -1 := neg_one_pow_eq_or ℝ _
  rw [abs_le] at hc
  push_cast
  rcases hs with h | h <;> rw [h] <;> nlinarith [hc.1, hc.2]

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma prod_one_sub_eq (Q : Finset ℕ) :
    ∑ T ∈ Q.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)) = ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
  have h := Finset.prod_add (fun p : ℕ => -(1 / (p : ℝ))) (fun _ => (1 : ℝ)) Q
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ p ∈ Q, (1 - 1 / (p : ℝ))) = ∏ p ∈ Q, (-(1 / (p : ℝ)) + 1) from
    Finset.prod_congr rfl (fun _ _ => by ring), h]
  apply Finset.sum_congr rfl; intro T _
  rw [Finset.prod_neg]

set_option maxHeartbeats 1000000 in
lemma prod_one_add_eq (Q : Finset ℕ) (l : ℝ) :
    ∑ T ∈ Q.powerset, l ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)) = ∏ p ∈ Q, (1 + l / (p : ℝ)) := by
  have h := Finset.prod_add (fun p : ℕ => l * (1 / (p : ℝ))) (fun _ => (1 : ℝ)) Q
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ p ∈ Q, (1 + l / (p : ℝ))) = ∏ p ∈ Q, (l * (1 / (p : ℝ)) + 1) from
    Finset.prod_congr rfl (fun _ _ => by ring), h]
  apply Finset.sum_congr rfl; intro T _
  rw [Finset.prod_mul_distrib, Finset.prod_const]

/- Truncation error of inclusion–exclusion, by Rankin's trick. -/
set_option maxHeartbeats 1000000 in
lemma alt_trunc (Q : Finset ℕ) (k : ℕ) {l : ℝ} (hl : 1 ≤ l) :
    ∑ T ∈ Q.powerset with T.card ≤ 2 * k, (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)) ≤
      ∏ p ∈ Q, (1 - 1 / (p : ℝ)) + (l ^ (2 * k + 1))⁻¹ * ∏ p ∈ Q, (1 + l / (p : ℝ)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Q.powerset (fun T => T.card ≤ 2 * k)
    (fun T => (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)))
  rw [prod_one_sub_eq] at hsplit
  have hnn : ∀ T : Finset ℕ, 0 ≤ ∏ p ∈ T, (1 / (p : ℝ)) :=
    fun T => Finset.prod_nonneg (fun p _ => by positivity)
  have hl0 : 0 < l := by linarith
  have htail : -(∑ T ∈ Q.powerset with ¬ T.card ≤ 2 * k, (-1 : ℝ) ^ T.card * ∏ p ∈ T, (1 / (p : ℝ)))
      ≤ (l ^ (2 * k + 1))⁻¹ * ∏ p ∈ Q, (1 + l / (p : ℝ)) := by
    rw [← prod_one_add_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
    calc _ ≤ ∑ T ∈ Q.powerset with ¬ T.card ≤ 2 * k,
            (l ^ (2 * k + 1))⁻¹ * (l ^ T.card * ∏ p ∈ T, (1 / (p : ℝ))) := by
          apply Finset.sum_le_sum; intro T hT
          have hc : 2 * k + 1 ≤ T.card := by have := (Finset.mem_filter.mp hT).2; omega
          have hpow : l ^ (2 * k + 1) ≤ l ^ T.card := pow_le_pow_right₀ hl hc
          have h1 : 1 ≤ (l ^ (2 * k + 1))⁻¹ * l ^ T.card := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
          have hs : ((-1 : ℝ) ^ T.card) = 1 ∨ ((-1 : ℝ) ^ T.card) = -1 := neg_one_pow_eq_or ℝ _
          have := hnn T
          rcases hs with h | h <;> rw [h] <;> nlinarith
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro T _ _; have := hnn T; positivity
  linarith

/- Number of small subsets. -/
set_option maxHeartbeats 1000000 in
lemma card_small_subsets (Q : Finset ℕ) (k : ℕ) :
    (((Q.powerset.filter (fun T => T.card ≤ 2 * k)).card : ℕ) : ℝ) ≤
      (2 * k + 1) * ((Q.card : ℝ) + 1) ^ (2 * k) := by
  classical
  rw [Finset.card_filter]; push_cast
  have e := Finset.sum_powerset_apply_card (fun j => if j ≤ 2 * k then (1 : ℝ) else 0) (x := Q)
  beta_reduce at e
  rw [e]
  calc ∑ j ∈ Finset.range (Q.card + 1), Q.card.choose j • (if j ≤ 2 * k then (1 : ℝ) else 0)
      ≤ ∑ j ∈ Finset.range (Q.card + 1), (if j ≤ 2 * k then ((Q.card : ℝ) + 1) ^ (2 * k) else 0) := by
        apply Finset.sum_le_sum; intro j _
        split_ifs with hj
        · rw [nsmul_eq_mul, mul_one]
          have h1 : (Q.card.choose j : ℝ) ≤ (Q.card : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j _
          have h2 : (Q.card : ℝ) ^ j / j.factorial ≤ (Q.card : ℝ) ^ j :=
            div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j))
          have h3 : (Q.card : ℝ) ^ j ≤ ((Q.card : ℝ) + 1) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
          have h4 : ((Q.card : ℝ) + 1) ^ j ≤ ((Q.card : ℝ) + 1) ^ (2 * k) :=
            pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q.card : (0:ℝ) ≤ Q.card)]) hj
          linarith
        · simp
    _ = (((Finset.range (Q.card + 1)).filter (fun j => j ≤ 2 * k)).card : ℝ) * ((Q.card : ℝ) + 1) ^ (2 * k) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * k + 1) * ((Q.card : ℝ) + 1) ^ (2 * k) := by
        gcongr
        have : (Finset.range (Q.card + 1)).filter (fun j => j ≤ 2 * k) ⊆ Finset.range (2 * k + 1) := by
          intro j hj; simp at hj ⊢; omega
        have := Finset.card_le_card this
        simp at this
        exact_mod_cast this

/- Primes below `z` not dividing `m`. -/
def Qmz (m z : ℕ) : Finset ℕ := (Finset.range z).filter (fun p => p.Prime ∧ ¬ p ∣ m)

/- The prime counting bound in a progression, all parameters explicit. -/
set_option maxHeartbeats 1000000 in
lemma prime_count_le {m : ℕ} (hm : 0 < m) (a t z k : ℕ) {l : ℝ} (hl : 1 ≤ l) :
    ((((Finset.range t).filter (fun p => p.Prime ∧ p ≡ a [MOD m])).card : ℕ) : ℝ) ≤
      z + (t / m) * (∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) + (l ^ (2 * k + 1))⁻¹ * ∏ p ∈ Qmz m z, (1 + l / (p : ℝ)))
      + (2 * k + 1) * ((z : ℝ) + 1) ^ (2 * k) := by
  classical
  have hQ : ∀ p ∈ Qmz m z, p.Prime ∧ ¬ p ∣ m := fun p hp => (Finset.mem_filter.mp hp).2
  have hsub : (Finset.range t).filter (fun p => p.Prime ∧ p ≡ a [MOD m]) ⊆
      Finset.range z ∪ (Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Qmz m z, ¬ p ∣ n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hn ⊢
    by_cases hnz : n < z
    · left; exact hnz
    · right; refine ⟨hn.1, hn.2.2, ?_⟩
      intro p hp hpn
      have hp' := Finset.mem_filter.mp hp
      have := (Nat.prime_dvd_prime_iff_eq hp'.2.1 hn.2.1).mp hpn
      rw [Finset.mem_range] at hp'; omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (Finset.range z) ((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Qmz m z, ¬ p ∣ n))
  rw [Finset.card_range] at h2
  have h3 := sieve_main hm a t k (Qmz m z) hQ
  have h4 := alt_trunc (Qmz m z) k hl
  have h5 := card_small_subsets (Qmz m z) k
  have hQc : ((Qmz m z).card : ℝ) ≤ z := by
    have := Finset.card_le_card (Finset.filter_subset (fun p => p.Prime ∧ ¬ p ∣ m) (Finset.range z))
    rw [Finset.card_range] at this; exact_mod_cast this
  have h6 : (2 * k + 1) * (((Qmz m z).card : ℝ) + 1) ^ (2 * k) ≤ (2 * k + 1) * ((z : ℝ) + 1) ^ (2 * k) := by
    gcongr
  have htm : 0 ≤ (t : ℝ) / m := by positivity
  have h7 := mul_le_mul_of_nonneg_left h4 htm
  have h12 : ((((Finset.range t).filter (fun p => p.Prime ∧ p ≡ a [MOD m])).card : ℕ) : ℝ) ≤
      z + ((((Finset.range t).filter (fun n => n ≡ a [MOD m] ∧ ∀ p ∈ Qmz m z, ¬ p ∣ n)).card : ℕ) : ℝ) := by
    exact_mod_cast h1.trans h2
  linarith

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

/- Sums of a nonnegative completely multiplicative function over smooth numbers
are bounded by the Euler product. -/
set_option maxHeartbeats 1000000 in
lemma sum_le_euler (f : ℕ →* ℝ) (hf0 : ∀ n, 0 ≤ f n) (hp : ∀ p : ℕ, p.Prime → f p < 1)
    (Z : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, n ∈ Z.smoothNumbers) :
    ∑ n ∈ s, f n ≤ ∏ p ∈ Z.primesBelow, (1 - f p)⁻¹ := by
  classical
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} hp' => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 p)]; exact hp p hp') Z).2
  have := sum_le_hasSum (s.subtype (· ∈ Z.smoothNumbers)) (fun i _ => hf0 i) h
  rwa [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hs] at this

/- `n ↦ y^Ω(n)/n`. -/
noncomputable def fy (y : ℝ) : ℕ →* ℝ where
  toFun n := y ^ cardFactors n / n
  map_one' := by simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    rw [cardFactors_mul ha hb]; push_cast; rw [pow_add]; field_simp

set_option maxHeartbeats 1000000 in
lemma fy_apply (y : ℝ) (n : ℕ) : fy y n = y ^ cardFactors n / n := rfl

set_option maxHeartbeats 1000000 in
lemma fy_nonneg {y : ℝ} (hy : 0 ≤ y) (n : ℕ) : 0 ≤ fy y n := by rw [fy_apply]; positivity

set_option maxHeartbeats 1000000 in
lemma fy_prime {y : ℝ} {p : ℕ} (hp : p.Prime) : fy y p = y / p := by
  rw [fy_apply, cardFactors_apply_prime hp, pow_one]

set_option maxHeartbeats 1000000 in
lemma fy_lt {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1) {p : ℕ} (hp : p.Prime) : fy y p < 1 := by
  rw [fy_prime hp]
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [div_lt_one (by linarith)]; linarith

/- `n ↦ n^(σ-1)`. -/
noncomputable def fs (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (σ - 1)
  map_one' := by simp
  map_mul' a b := by push_cast; exact Real.mul_rpow (by positivity) (by positivity)

set_option maxHeartbeats 1000000 in
lemma fs_apply (σ : ℝ) (n : ℕ) : fs σ n = (n : ℝ) ^ (σ - 1) := rfl

/- `log z ≤ ∏_{p<z} (1-1/p)⁻¹`. -/
set_option maxHeartbeats 1000000 in
lemma log_le_euler {z : ℕ} (hz : 1 ≤ z) :
    Real.log z ≤ ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))⁻¹ := by
  have h1 := log_add_one_le_harmonic (z - 1)
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  rw [Nat.cast_sub hz, Nat.cast_one, sub_add_cancel] at h1
  have h2 := sum_le_euler (fy 1) (fy_nonneg zero_le_one) (fun p hp => fy_lt zero_le_one le_rfl hp) z
    (Finset.Icc 1 (z - 1)) (fun n hn => by
      rw [Finset.mem_Icc] at hn; exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega))
  have e1 : ∑ n ∈ Finset.Icc 1 (z - 1), fy 1 n = ∑ n ∈ Finset.Icc 1 (z - 1), ((n : ℝ))⁻¹ := by
    apply Finset.sum_congr rfl; intro n _; rw [fy_apply]; simp
  have e2 : ∏ p ∈ z.primesBelow, (1 - fy 1 p)⁻¹ = ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))⁻¹ := by
    apply Finset.prod_congr rfl; intro p hp; rw [fy_prime (Nat.prime_of_mem_primesBelow hp)]
  rw [e1, e2] at h2
  linarith

set_option maxHeartbeats 1000000 in
lemma prod_primesBelow_pos (z : ℕ) : 0 < ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_pos; intro p hp
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
  rw [sub_pos, div_lt_one (by linarith)]; linarith

/- Mertens-type upper bound `∏_{p<z}(1-1/p) ≤ 1/log z`. -/
set_option maxHeartbeats 1000000 in
lemma prod_primesBelow_le {z : ℕ} (hz : 2 ≤ z) :
    ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log z := by
  have h := log_le_euler (by omega : 1 ≤ z)
  rw [Finset.prod_inv_distrib] at h
  have hP := prod_primesBelow_pos z
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  rw [le_div_iff₀ hlog]
  calc (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))) * Real.log z
      ≤ (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ))) * (∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left h hP.le
    _ = 1 := mul_inv_cancel₀ hP.ne'

/- The factor `W(m) = ∏_{p ∣ m} (1-1/p)⁻¹`. -/
noncomputable def W (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹

set_option maxHeartbeats 1000000 in
lemma prod_Qmz_le {m : ℕ} (hm : m ≠ 0) (z : ℕ) :
    ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) ≤ W m * ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) := by
  classical
  have hsub : Qmz m z ⊆ z.primesBelow := by
    intro p hp; simp only [Qmz, Finset.mem_filter] at hp; exact Nat.mem_primesBelow.mpr ⟨by simpa using hp.1, hp.2.1⟩
  have hfac : ∀ p ∈ z.primesBelow, 0 < 1 - 1 / (p : ℝ) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [← Finset.prod_sdiff hsub]
  have hrest : (∏ p ∈ z.primesBelow \ Qmz m z, (1 - 1 / (p : ℝ)))⁻¹ ≤ W m := by
    rw [← Finset.prod_inv_distrib, W]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      rw [Finset.mem_sdiff] at hp
      have hpr := Nat.prime_of_mem_primesBelow hp.1
      have : p ∣ m := by
        by_contra hc; apply hp.2; simp only [Qmz, Finset.mem_filter, Finset.mem_range]
        exact ⟨(Nat.mem_primesBelow.mp hp.1).1, hpr, hc⟩
      exact Nat.mem_primeFactors.mpr ⟨hpr, this, hm⟩
    · intro p hp; exact (inv_pos.mpr (hfac p (Finset.mem_sdiff.mp hp).1)).le
    · intro p hp _
      have hpr := Nat.prime_of_mem_primeFactors hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have h0 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      rw [one_le_inv₀ h0]; have : 0 < 1 / (p : ℝ) := by positivity
      linarith
  have hA : 0 < ∏ p ∈ z.primesBelow \ Qmz m z, (1 - 1 / (p : ℝ)) :=
    Finset.prod_pos (fun p hp => hfac p (Finset.mem_sdiff.mp hp).1)
  have hB : 0 ≤ ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg (fun p hp => (hfac p (hsub hp)).le)
  calc ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ))
      = (∏ p ∈ z.primesBelow \ Qmz m z, (1 - 1 / (p : ℝ)))⁻¹ *
          ((∏ p ∈ z.primesBelow \ Qmz m z, (1 - 1 / (p : ℝ))) * ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ))) := by
        field_simp
    _ ≤ W m * ((∏ p ∈ z.primesBelow \ Qmz m z, (1 - 1 / (p : ℝ))) * ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ))) := by
        gcongr

set_option maxHeartbeats 1000000 in
lemma prod_Qmz_add_le (m z : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∏ p ∈ Qmz m z, (1 + l / (p : ℝ)) ≤ exp (l * S z) := by
  have hsub : Qmz m z ⊆ P z := by
    intro p hp; simp only [Qmz, P, Finset.mem_filter, Finset.mem_range] at hp ⊢; exact ⟨by omega, hp.2.1⟩
  calc ∏ p ∈ Qmz m z, (1 + l / (p : ℝ)) ≤ ∏ p ∈ Qmz m z, exp (l / (p : ℝ)) := by
        apply Finset.prod_le_prod
        · intro p _; positivity
        · intro p _; linarith [Real.add_one_le_exp (l / (p : ℝ))]
    _ = exp (l * ∑ p ∈ Qmz m z, 1 / (p : ℝ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ exp (l * S z) := by
        apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ hl
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma inv_one_sub_le_two {p : ℕ} (hp : p.Prime) : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [inv_le_comm₀ h0 (by norm_num), le_sub_comm, div_le_iff₀ (by linarith)]; linarith

set_option maxHeartbeats 1000000 in
lemma one_le_inv_one_sub {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [one_le_inv₀ h0]; have : 0 < 1 / (p : ℝ) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
lemma one_le_W (m : ℕ) : 1 ≤ W m := by
  have h : ∏ p ∈ m.primeFactors, (1 : ℝ) ≤ ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_le_prod (fun _ _ => zero_le_one)
      (fun p hp => one_le_inv_one_sub (Nat.prime_of_mem_primeFactors hp))
  simpa [W] using h

/- `W(m) ≪_η m^η`. -/
set_option maxHeartbeats 1000000 in
lemma W_le {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, m ≠ 0 → W m ≤ C * (m : ℝ) ^ η := by
  set P0 : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  refine ⟨2 ^ P0, by positivity, ?_⟩
  intro m hm
  have hfac : ∀ p ∈ m.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ≤ (if p < P0 then (2 : ℝ) else 1) * (p : ℝ) ^ η := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 := inv_one_sub_le_two hpr
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_le
    have hpe : 1 ≤ (p : ℝ) ^ η := Real.one_le_rpow hp1 hη.le
    split_ifs with h
    · nlinarith
    · push_neg at h
      have hP0 : (2 : ℝ) ^ (1 / η) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast h)
      have : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hP0 hη.le
      linarith
  calc W m ≤ ∏ p ∈ m.primeFactors, ((if p < P0 then (2 : ℝ) else 1) * (p : ℝ) ^ η) :=
        Finset.prod_le_prod (fun p hp => (inv_pos.mpr (by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          rw [sub_pos, div_lt_one (by linarith)]; linarith)).le) hfac
    _ = (∏ p ∈ m.primeFactors, (if p < P0 then (2 : ℝ) else 1)) * (∏ p ∈ m.primeFactors, (p : ℝ)) ^ η := by
        rw [Finset.prod_mul_distrib, Real.finset_prod_rpow _ _ (fun p _ => by positivity)]
    _ ≤ 2 ^ P0 * (m : ℝ) ^ η := by
        gcongr
        · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply pow_le_pow_right₀ (by norm_num)
          have : m.primeFactors.filter (· < P0) ⊆ Finset.range P0 := by intro p hp; simp at hp ⊢; exact hp.2
          simpa using Finset.card_le_card this
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
          rw [← Nat.cast_prod]; exact_mod_cast this

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma sixteen_log (n : ℕ) (hn : 8 ≤ n) : 16 * n + 20 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

set_option maxHeartbeats 1000000 in
lemma log_bound {j : ℕ} (hj : 256 ≤ j) : 16 * Nat.log 2 j + 20 ≤ j := by
  have h8 : 8 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  exact (sixteen_log _ h8).trans (Nat.pow_log_le_self 2 (by omega))

set_option maxHeartbeats 1000000 in
lemma natlog_le_log {j : ℕ} (hj : 1 ≤ j) : (Nat.log 2 j : ℝ) * Real.log 2 ≤ Real.log j := by
  have h := Nat.pow_log_le_self 2 (by omega : j ≠ 0)
  have : ((2 : ℝ) ^ Nat.log 2 j) ≤ j := by exact_mod_cast h
  calc (Nat.log 2 j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 j) := by rw [Real.log_pow]
    _ ≤ Real.log j := Real.log_le_log (by positivity) this

set_option maxHeartbeats 1000000 in
lemma sqrt2_pow (n : ℕ) : (Real.sqrt 2) ^ (2 * n) = 2 ^ n := by
  rw [pow_mul, Real.sq_sqrt (by norm_num)]

set_option maxHeartbeats 1000000 in
lemma sqrt2_mono {a b : ℕ} (h : a ≤ b) : (Real.sqrt 2) ^ a ≤ (Real.sqrt 2) ^ b :=
  pow_le_pow_right₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) h

/- Brun–Titchmarsh-type bound for primes in a progression, on dyadic scales. -/
set_option maxHeartbeats 1000000 in
theorem pi_block : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, 256 ≤ j → ∀ m : ℕ, 0 < m → ∀ a : ℕ,
    ((((Finset.range (2 ^ j)).filter (fun p => p.Prime ∧ p ≡ a [MOD m])).card : ℕ) : ℝ) ≤
      K * W m * 2 ^ j * (1 + Real.log j) / (m * j) + 81 * (j : ℝ) ^ 5 * (Real.sqrt 2) ^ j := by
  obtain ⟨C0, hC0⟩ := S_le_loglog_ex
  refine ⟨36 + exp (2 * C0), by positivity, ?_⟩
  intro j hj m hm a
  set L := Nat.log 2 j with hL
  set k := 2 * (L + 1) with hk
  set u := j / (4 * k + 2) with hu
  set z := 2 ^ u with hz
  have hLb : 16 * L + 20 ≤ j := log_bound hj
  have hd : 2 * (4 * k + 2) ≤ j := by omega
  have hu2 : 2 ≤ u := by rw [hu, Nat.le_div_iff_mul_le (by omega)]; omega
  have hud : u * (4 * k + 2) ≤ j := Nat.div_mul_le_self j (4 * k + 2)
  have hju : j < 2 * (4 * k + 2) * u := by
    have := Nat.lt_div_mul_add (a := j) (b := 4 * k + 2) (by omega)
    rw [← hu] at this; nlinarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpc := prime_count_le hm a (2 ^ j) z k (l := 2) (by norm_num)
  have hz2 : 2 ≤ z := by
    rw [hz]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlogz : Real.log z = u * Real.log 2 := by rw [hz]; push_cast; rw [Real.log_pow]
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hlz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast hz2)
  have hW1 := one_le_W m
  have hlogj : 0 ≤ Real.log j := Real.log_nonneg hj1
  have hnl := natlog_le_log (j := j) (by omega)
  have hLnn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have hkr : (k : ℝ) = 2 * (L + 1) := by rw [hk]; push_cast; ring
  -- main term
  have A1 : ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) ≤ W m * (36 * (1 + Real.log j) / j) := by
    have h1 := prod_Qmz_le (Nat.pos_iff_ne_zero.mp hm) z
    have h2 := prod_primesBelow_le hz2
    have h3 : 1 / Real.log z ≤ 36 * (1 + Real.log j) / j := by
      rw [div_le_div_iff₀ hlz_pos hjpos, hlogz, one_mul]
      have hjr : (j : ℝ) ≤ 2 * (4 * k + 2) * u := by exact_mod_cast hju.le
      have hsq : 0.48 ≤ Real.log 2 * Real.log 2 := by nlinarith
      have hlj : (L : ℝ) * (Real.log 2 * Real.log 2) ≤ Real.log j * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hnl (by linarith : (0 : ℝ) ≤ Real.log 2)
        linarith
      have hc : 2 * (4 * (k : ℝ) + 2) ≤ 36 * (1 + Real.log j) * Real.log 2 := by
        rw [hkr]; nlinarith
      have := mul_le_mul_of_nonneg_right hc hu0
      nlinarith
    calc _ ≤ W m * ∏ p ∈ z.primesBelow, (1 - 1 / (p : ℝ)) := h1
      _ ≤ W m * (1 / Real.log z) := by gcongr
      _ ≤ _ := by gcongr
  -- tail term
  have A2 : ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ)) ≤
      exp (2 * C0) * ((1 + Real.log j) / j) := by
    have h1 := prod_Qmz_add_le m z (l := 2) (by norm_num)
    have h2 : exp (2 * S z) ≤ exp (2 * C0) * (Real.log z) ^ 2 := by
      have := hC0 z hz2
      calc exp (2 * S z) ≤ exp (2 * (Real.log (Real.log z) + C0)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = exp (2 * C0) * (Real.log z) ^ 2 := by
            rw [show 2 * (Real.log (Real.log z) + C0) = Real.log (Real.log z) + Real.log (Real.log z) + 2 * C0 by ring,
              Real.exp_add, Real.exp_add, Real.exp_log hlz_pos]; ring
    have h3 : (Real.log z) ^ 2 ≤ (j : ℝ) ^ 2 := by
      rw [hlogz]
      have : (u : ℝ) ≤ j := by exact_mod_cast (by nlinarith : u ≤ j)
      have : (u : ℝ) * Real.log 2 ≤ j := by nlinarith
      exact pow_le_pow_left₀ (by positivity) this 2
    have h4 : (j : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 * k + 1) := by
      have hlt : j < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
      have : (j : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hlt.le
      calc (j : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (L + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
        _ = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, hk]; ring_nf
        _ ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hj4 : 0 < (j : ℝ) ^ 4 := by positivity
    have hP : ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ)) ≤ exp (2 * C0) * (j : ℝ) ^ 2 :=
      h1.trans (h2.trans (by gcongr))
    have hP0 : 0 ≤ ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ)) := Finset.prod_nonneg (fun p _ => by positivity)
    have hinv : ((2 : ℝ) ^ (2 * k + 1))⁻¹ ≤ ((j : ℝ) ^ 4)⁻¹ := inv_anti₀ hj4 h4
    have hjj : 1 / (j : ℝ) ^ 2 ≤ (1 + Real.log j) / j := by
      rw [div_le_div_iff₀ (by positivity) hjpos]; nlinarith
    calc ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ))
        ≤ ((j : ℝ) ^ 4)⁻¹ * (exp (2 * C0) * (j : ℝ) ^ 2) :=
          mul_le_mul hinv hP hP0 (by positivity)
      _ = exp (2 * C0) * (1 / (j : ℝ) ^ 2) := by field_simp
      _ ≤ exp (2 * C0) * ((1 + Real.log j) / j) :=
          mul_le_mul_of_nonneg_left hjj (Real.exp_pos _).le
  -- error terms
  have E1 : (z : ℝ) ≤ (Real.sqrt 2) ^ j := by
    rw [hz]; push_cast; rw [← sqrt2_pow]; exact sqrt2_mono (by nlinarith)
  have E2 : (2 * (k : ℝ) + 1) * ((z : ℝ) + 1) ^ (2 * k) ≤ 80 * (j : ℝ) ^ 5 * (Real.sqrt 2) ^ j := by
    have hz1 : (z : ℝ) + 1 ≤ 2 ^ (u + 1) := by
      rw [hz]; push_cast; rw [pow_succ]; have : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num); linarith
    have hb : ((2 : ℝ) ^ (u + 1)) ^ (2 * k) = (Real.sqrt 2) ^ (2 * (2 * k * u)) * ((2 : ℝ) ^ (L + 1)) ^ 4 := by
      rw [sqrt2_pow, ← pow_mul, ← pow_mul, ← pow_add, hk]; ring_nf
    have hs : (Real.sqrt 2) ^ (2 * (2 * k * u)) ≤ (Real.sqrt 2) ^ j := sqrt2_mono (by nlinarith)
    have h2L : (2 : ℝ) ^ (L + 1) ≤ 2 * j := by
      have : 2 ^ L ≤ j := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]; have : (2 : ℝ) ^ L ≤ j := by exact_mod_cast this
      linarith
    have hk5 : 2 * (k : ℝ) + 1 ≤ 5 * j := by
      have : (16 * L + 20 : ℝ) ≤ j := by exact_mod_cast hLb
      rw [hkr]; linarith
    calc (2 * (k : ℝ) + 1) * ((z : ℝ) + 1) ^ (2 * k)
        ≤ (5 * j) * (((2 : ℝ) ^ (u + 1)) ^ (2 * k)) := by
          gcongr
      _ = (5 * j) * ((Real.sqrt 2) ^ (2 * (2 * k * u)) * ((2 : ℝ) ^ (L + 1)) ^ 4) := by rw [hb]
      _ ≤ (5 * j) * ((Real.sqrt 2) ^ j * (2 * j) ^ 4) := by
          gcongr
      _ = 80 * (j : ℝ) ^ 5 * (Real.sqrt 2) ^ j := by ring
  -- assemble
  have hsq0 : 0 ≤ (Real.sqrt 2) ^ j := by positivity
  have hj5 : (1 : ℝ) ≤ (j : ℝ) ^ 5 := one_le_pow₀ hj1
  push_cast at hpc
  have hmain : (2 : ℝ) ^ j / m * (∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) +
      ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ))) ≤
      (36 + exp (2 * C0)) * W m * 2 ^ j * (1 + Real.log j) / (m * j) := by
    have hsum : ∏ p ∈ Qmz m z, (1 - 1 / (p : ℝ)) +
        ((2 : ℝ) ^ (2 * k + 1))⁻¹ * ∏ p ∈ Qmz m z, (1 + 2 / (p : ℝ)) ≤
        (36 + exp (2 * C0)) * W m * ((1 + Real.log j) / j) := by
      have he : exp (2 * C0) * ((1 + Real.log j) / j) ≤ exp (2 * C0) * W m * ((1 + Real.log j) / j) := by
        have : 0 ≤ (1 + Real.log j) / j := by positivity
        have := mul_le_mul_of_nonneg_left hW1 (Real.exp_pos (2 * C0)).le
        nlinarith
      have : W m * (36 * (1 + Real.log j) / j) = 36 * W m * ((1 + Real.log j) / j) := by ring
      nlinarith
    calc _ ≤ (2 : ℝ) ^ j / m * ((36 + exp (2 * C0)) * W m * ((1 + Real.log j) / j)) := by gcongr
      _ = _ := by field_simp
  have E1' : (z : ℝ) ≤ (j : ℝ) ^ 5 * (Real.sqrt 2) ^ j := E1.trans (le_mul_of_one_le_left hsq0 hj5)
  linarith

end OMA.E697i

end

section
open Finset ArithmeticFunction Real

namespace OMA.E697i

/- `q = 2^{1/4}`. -/
noncomputable def q4 : ℝ := Real.sqrt (Real.sqrt 2)

set_option maxHeartbeats 1000000 in
lemma q4_sq : q4 ^ 2 = Real.sqrt 2 := by rw [q4, Real.sq_sqrt (Real.sqrt_nonneg _)]
set_option maxHeartbeats 1000000 in
lemma q4_pow4 : q4 ^ 4 = 2 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, q4_sq, Real.sq_sqrt (by norm_num)]
set_option maxHeartbeats 1000000 in
lemma q4_pos : 0 < q4 := by rw [q4]; positivity
set_option maxHeartbeats 1000000 in
lemma one_lt_q4 : 1 < q4 := by
  by_contra h; push_neg at h
  have : q4 ^ 4 ≤ 1 := pow_le_one₀ q4_pos.le h
  rw [q4_pow4] at this; norm_num at this

set_option maxHeartbeats 1000000 in
lemma pow5_le : ∃ C3 : ℝ, 0 ≤ C3 ∧ ∀ n : ℕ, (n : ℝ) ^ 5 ≤ C3 * q4 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 5 one_lt_q4
  obtain ⟨C3, hC3⟩ := h.bddAbove_range
  have h0 := hC3 ⟨0, rfl⟩
  simp at h0
  refine ⟨C3, h0, fun n => ?_⟩
  have := hC3 ⟨n, rfl⟩
  simp only at this
  rwa [div_le_iff₀ (pow_pos q4_pos n)] at this

set_option maxHeartbeats 1000000 in
lemma Icc_eq_Ico' (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega

/- Sum of reciprocals of primes `≥ 2^j0` in a progression. -/
set_option maxHeartbeats 1000000 in
theorem recip_ap : ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ m : ℕ, 0 < m → ∀ c j0 : ℕ, 256 ≤ j0 → ∀ N : ℕ,
    ∑ p ∈ (Finset.Icc (2 ^ j0) N).filter (fun p => p.Prime ∧ p ≡ c [MOD m]), (1 : ℝ) / p ≤
      K2 * (W m * (1 + Real.log (Nat.log 2 N + 1)) ^ 2 / m + (q4⁻¹) ^ j0) := by
  obtain ⟨K, hK0, hK⟩ := pi_block
  obtain ⟨C3, hC30, hC3⟩ := pow5_le
  have hq := q4_pos
  have hq1 := one_lt_q4
  set r := q4⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hq1
  refine ⟨2 * K + 162 * C3 / (1 - r), by have : 0 < 1 - r := by linarith
                                         positivity, ?_⟩
  intro m hm c j0 hj0 N
  set J := Nat.log 2 N with hJ
  set s := (Finset.Icc (2 ^ j0) N).filter (fun p => p.Prime ∧ p ≡ c [MOD m]) with hs
  have hmaps : ∀ p ∈ s, Nat.log 2 p ∈ Finset.Icc j0 J := by
    intro p hp
    simp only [hs, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    exact ⟨Nat.le_log_of_pow_le (by norm_num) hp.1.1, Nat.log_mono_right hp.1.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- each block
  have hblock : ∀ j ∈ Finset.Icc j0 J, ∑ p ∈ s with Nat.log 2 p = j, (1 : ℝ) / p ≤
      2 * K * W m * ((1 + Real.log (j + 1)) / (j + 1)) / m + 162 * C3 * r ^ (j + 1) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hsub : s.filter (fun p => Nat.log 2 p = j) ⊆
        (Finset.range (2 ^ (j + 1))).filter (fun p => p.Prime ∧ p ≡ c [MOD m]) := by
      intro p hp
      simp only [hs, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
      refine ⟨?_, hp.1.2⟩
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) p
      rw [hp.2] at this; exact this
    have h1 : ∑ p ∈ s with Nat.log 2 p = j, (1 : ℝ) / p ≤
        (((s.filter (fun p => Nat.log 2 p = j)).card : ℕ) : ℝ) * (1 / 2 ^ j) := by
      calc ∑ p ∈ s with Nat.log 2 p = j, (1 : ℝ) / p ≤ ∑ p ∈ s with Nat.log 2 p = j, (1 : ℝ) / 2 ^ j := by
            apply Finset.sum_le_sum; intro p hp
            simp only [hs, Finset.mem_filter, Finset.mem_Icc] at hp
            have hp0 : 0 < p := hp.1.2.1.pos
            have : 2 ^ j ≤ p := by rw [← hp.2]; exact Nat.pow_log_le_self 2 hp0.ne'
            apply one_div_le_one_div_of_le (by positivity); exact_mod_cast this
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 := hK (j + 1) (by omega) m hm c
    have h3 : (((s.filter (fun p => Nat.log 2 p = j)).card : ℕ) : ℝ) ≤
        (((Finset.range (2 ^ (j + 1))).filter (fun p => p.Prime ∧ p ≡ c [MOD m])).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h5 := hC3 (j + 1)
    push_cast at h2 h5
    -- convert the error term
    have hsq : (Real.sqrt 2) ^ (j + 1) = q4 ^ (2 * (j + 1)) := by rw [pow_mul, q4_sq]
    have h2j : (2 : ℝ) ^ (j + 1) = q4 ^ (4 * (j + 1)) := by rw [pow_mul, q4_pow4]
    have herr : 81 * ((j : ℝ) + 1) ^ 5 * (Real.sqrt 2) ^ (j + 1) * (1 / 2 ^ j) ≤ 162 * C3 * r ^ (j + 1) := by
      have e1 : (1 : ℝ) / 2 ^ j = 2 / 2 ^ (j + 1) := by rw [pow_succ]; field_simp
      rw [e1, hsq, h2j]
      have e2 : r ^ (j + 1) = q4 ^ (j + 1) / q4 ^ (2 * (j + 1)) := by
        rw [hr, inv_pow, pow_mul]
        field_simp
        ring
      rw [e2]
      have hq2 : 0 < q4 ^ (2 * (j + 1)) := by positivity
      have hq4 : q4 ^ (4 * (j + 1)) = q4 ^ (2 * (j + 1)) * q4 ^ (2 * (j + 1)) := by rw [← pow_add]; ring_nf
      rw [hq4]
      have : 81 * ((j : ℝ) + 1) ^ 5 * q4 ^ (2 * (j + 1)) * (2 / (q4 ^ (2 * (j + 1)) * q4 ^ (2 * (j + 1))))
          = 162 * ((j : ℝ) + 1) ^ 5 / q4 ^ (2 * (j + 1)) := by field_simp; ring
      rw [this]
      rw [div_le_iff₀ hq2]
      have : 162 * C3 * (q4 ^ (j + 1) / q4 ^ (2 * (j + 1))) * q4 ^ (2 * (j + 1)) = 162 * (C3 * q4 ^ (j + 1)) := by
        field_simp
      rw [this]; linarith
    have hmain : K * W m * 2 ^ (j + 1) * (1 + Real.log ((j : ℝ) + 1)) / (m * ((j : ℝ) + 1)) * (1 / 2 ^ j)
        = 2 * K * W m * ((1 + Real.log (j + 1)) / (j + 1)) / m := by
      rw [pow_succ]; field_simp
    calc _ ≤ _ := h1
      _ ≤ (((Finset.range (2 ^ (j + 1))).filter (fun p => p.Prime ∧ p ≡ c [MOD m])).card : ℝ) * (1 / 2 ^ j) := by
          gcongr
      _ ≤ (K * W m * 2 ^ (j + 1) * (1 + Real.log ((j : ℝ) + 1)) / (m * ((j : ℝ) + 1)) +
            81 * ((j : ℝ) + 1) ^ 5 * (Real.sqrt 2) ^ (j + 1)) * (1 / 2 ^ j) := by gcongr
      _ = _ + _ := by rw [add_mul]
      _ ≤ _ := by rw [hmain]; linarith
  refine (Finset.sum_le_sum hblock).trans ?_
  have hsplit : ∑ j ∈ Finset.Icc j0 J, (2 * K * W m * ((1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)) / m + 162 * C3 * r ^ (j + 1))
      = 2 * K * W m / m * ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)
        + 162 * C3 * ∑ j ∈ Finset.Icc j0 J, r ^ (j + 1) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro j _; ring
  rw [hsplit]
  have hW0 : 0 ≤ W m := by linarith [one_le_W m]
  have hJ1 : (1 : ℝ) ≤ (J : ℝ) + 1 := by have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith
  have hLJ : 0 ≤ Real.log ((J : ℝ) + 1) := Real.log_nonneg hJ1
  -- harmonic part
  have hA : ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ≤
      (1 + Real.log ((J : ℝ) + 1)) ^ 2 := by
    calc ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)
        ≤ ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((J : ℝ) + 1)) * (1 / ((j : ℝ) + 1)) := by
          apply Finset.sum_le_sum; intro j hj; rw [Finset.mem_Icc] at hj
          rw [mul_one_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : Real.log ((j : ℝ) + 1) ≤ Real.log ((J : ℝ) + 1) :=
            Real.log_le_log (by positivity) (by have : (j : ℝ) ≤ J := by exact_mod_cast hj.2
                                                linarith)
          linarith
      _ = (1 + Real.log ((J : ℝ) + 1)) * ∑ j ∈ Finset.Icc j0 J, (1 / ((j : ℝ) + 1)) := by rw [Finset.mul_sum]
      _ ≤ (1 + Real.log ((J : ℝ) + 1)) * (1 + Real.log ((J : ℝ) + 1)) := by
          gcongr
          calc ∑ j ∈ Finset.Icc j0 J, (1 / ((j : ℝ) + 1)) ≤ ∑ j ∈ Finset.range (J + 1), (1 / ((j : ℝ) + 1)) := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro j hj; simp at hj ⊢; omega
                · intro j _ _; positivity
            _ = (harmonic (J + 1) : ℝ) := by
                rw [harmonic]; push_cast; apply Finset.sum_congr rfl; intro j _; rw [one_div]
            _ ≤ 1 + Real.log ((J + 1 : ℕ) : ℝ) := harmonic_le_one_add_log (J + 1)
            _ = 1 + Real.log ((J : ℝ) + 1) := by push_cast; rfl
      _ = _ := by ring
  have hB : ∑ j ∈ Finset.Icc j0 J, r ^ (j + 1) ≤ r ^ j0 / (1 - r) := by
    calc ∑ j ∈ Finset.Icc j0 J, r ^ (j + 1) ≤ ∑ j ∈ Finset.Icc j0 J, r ^ j := by
          apply Finset.sum_le_sum; intro j _; rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) hr1.le
      _ = ∑ j ∈ Finset.Ico j0 (J + 1), r ^ j := by rw [Icc_eq_Ico']
      _ ≤ r ^ j0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 hr1
  have h1r : 0 < 1 - r := by linarith
  have hpart1 : 2 * K * W m / m * ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ≤
      2 * K * (W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m) := by
    calc 2 * K * W m / m * ∑ j ∈ Finset.Icc j0 J, (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1)
        ≤ 2 * K * W m / m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have hpart2 : 162 * C3 * ∑ j ∈ Finset.Icc j0 J, r ^ (j + 1) ≤ 162 * C3 / (1 - r) * r ^ j0 := by
    calc 162 * C3 * ∑ j ∈ Finset.Icc j0 J, r ^ (j + 1) ≤ 162 * C3 * (r ^ j0 / (1 - r)) := by gcongr
      _ = _ := by ring
  have hX : 0 ≤ W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m := by positivity
  have hY : 0 ≤ r ^ j0 := by positivity
  have hK' : 0 ≤ 162 * C3 / (1 - r) := by positivity
  have hfin : 2 * K * (W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m) + 162 * C3 / (1 - r) * r ^ j0 ≤
      (2 * K + 162 * C3 / (1 - r)) * (W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m + r ^ j0) := by
    nlinarith [mul_nonneg hK0 hY, mul_nonneg hK' hX]
  linarith

end OMA.E697i

end

section
open Finset Real

/-! W1, part a: two-sided Mertens bounds for `∑ log p / p` (elementary). -/

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
/-- `w1Am n = ∑_{p ≤ n} log p / p` (same as `Am` in partsi/Mertens, kept separate). -/
noncomputable def w1Am (n : ℕ) : ℝ := ∑ p ∈ P n, Real.log p / p

set_option maxHeartbeats 1000000 in
lemma w1_mem_P {n p : ℕ} : p ∈ P n ↔ p ≤ n ∧ p.Prime := by
  simp [P, Nat.lt_succ_iff]

set_option maxHeartbeats 1000000 in
lemma w1_log_fact_eq (n : ℕ) :
    Real.log (n.factorial) = ∑ p ∈ P n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  have hsub : (n.factorial).factorization.support ⊆ P n := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    exact w1_mem_P.2 ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]

set_option maxHeartbeats 1000000 in
/-- Legendre: `v_p(n!) ≤ n / (p - 1)`. -/
lemma w1_fact_le_div (n : ℕ) {p : ℕ} (hp : p.Prime) :
    ((n.factorial).factorization p : ℝ) ≤ n / ((p : ℝ) - 1) := by
  have h := Nat.sub_one_mul_factorization_factorial (n := n) hp
  have h2 : (p - 1) * (n.factorial).factorization p ≤ n := by rw [h]; exact Nat.sub_le _ _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [le_div_iff₀ hpos]
  have h3 : (((p - 1 : ℕ) : ℝ)) * ((n.factorial).factorization p : ℝ) ≤ n := by exact_mod_cast h2
  have h4 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_lt.le]; simp
  rw [h4] at h3; linarith

set_option maxHeartbeats 1000000 in
/-- The telescoping step: `log k / (k (k-1)) ≤ 8 (1/√(k-1) - 1/√k)` for `k ≥ 2`. -/
lemma w1_tele {k : ℕ} (hk : 2 ≤ k) :
    Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt k) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set a := Real.sqrt ((k : ℝ) - 1) with ha
  set b := Real.sqrt (k : ℝ) with hb
  have ha2 : a ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (k : ℝ) := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hba : b ≤ 3 * a := by nlinarith
  have hlog : Real.log k ≤ 2 * b := by
    have := Real.log_le_rpow_div (x := (k : ℝ)) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hlog0 : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
  -- 1/a - 1/b = (b - a)/(ab) and (b - a)(a + b) = 1
  have hdiff : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    field_simp
    nlinarith
  have hden : (k : ℝ) * ((k : ℝ) - 1) = b ^ 2 * a ^ 2 := by rw [hb2, ha2]
  rw [hdiff, hden]
  calc Real.log k / (b ^ 2 * a ^ 2) ≤ 2 * b / (b ^ 2 * a ^ 2) := by
        apply div_le_div_of_nonneg_right hlog (by positivity)
    _ ≤ 8 * (1 / (a * b * (a + b))) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith

set_option maxHeartbeats 1000000 in
lemma w1_T_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 := by
  have key : ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n, Real.log k / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 8 - 8 * (1 / Real.sqrt n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have ht := w1_tele (k := n + 1) (by omega)
      have hc : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
      rw [hc] at ht
      rw [hc]
      linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have := key n hn
  have : 0 ≤ 8 * (1 / Real.sqrt n) := by positivity
  linarith

set_option maxHeartbeats 1000000 in
/-- The prime-power tail `∑_{p ≤ n} log p / (p (p-1)) ≤ 8`. -/
lemma w1_Tp_le (n : ℕ) :
    ∑ p ∈ P n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  refine le_trans ?_ (w1_T_le n)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1, h2⟩ := w1_mem_P.1 hp
    exact Finset.mem_Icc.2 ⟨h2.two_le, h1⟩
  · intro k hk _
    obtain ⟨h1, _⟩ := Finset.mem_Icc.1 hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast h1
    have : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    apply div_nonneg this
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Mertens' first theorem, lower bound. -/
lemma w1_Am_ge {n : ℕ} (hn : 1 ≤ n) : Real.log n - 9 ≤ w1Am n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
  have hup : Real.log (n.factorial) ≤ n * w1Am n + n * 8 := by
    rw [w1_log_fact_eq]
    have hterm : ∀ p ∈ P n, ((n.factorial).factorization p : ℝ) * Real.log p ≤
        n * (Real.log p / p) + n * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      have hpr := (w1_mem_P.1 hp).2
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
      have hl : 0 ≤ Real.log p := Real.log_nonneg hp1.le
      have hv := w1_fact_le_div n hpr
      have hpp : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      calc ((n.factorial).factorization p : ℝ) * Real.log p ≤ (n / ((p : ℝ) - 1)) * Real.log p :=
            mul_le_mul_of_nonneg_right hv hl
        _ = n * (Real.log p / p) + n * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
            field_simp
            ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, w1Am]
    have := w1_Tp_le n
    nlinarith
  have : (n : ℝ) * (Real.log n - 9) ≤ n * w1Am n := by nlinarith
  exact le_of_mul_le_mul_left this hn0

set_option maxHeartbeats 1000000 in
/-- Mertens' first theorem, upper bound (copy of `Am_le`). -/
lemma w1_Am_le {n : ℕ} (hn : 1 ≤ n) : w1Am n ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : ∀ p ∈ P n, ((n : ℝ) / p - 1) * Real.log p ≤
      ((n.factorial).factorization p : ℝ) * Real.log p := by
    intro p hp
    have hpr := (w1_mem_P.1 hp).2
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hdiv : n / p ≤ (n.factorial).factorization p := by
      rw [Nat.factorization_factorial hpr (Nat.lt_succ_of_le (Nat.log_le_self p n))]
      rcases Nat.eq_zero_or_pos n with rfl | _
      · simp
      have h := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Finset.Ico 1 (n + 1) by simp; omega)
      simpa using h
    have h1 : n < p * (n / p + 1) := by
      have := Nat.div_add_mod n p
      have := Nat.mod_lt n hpr.pos
      nlinarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have h2 : (n : ℝ) < p * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by exact_mod_cast hdiv
    rw [sub_le_iff_le_add, div_le_iff₀ hp0]
    nlinarith
  have h1 := Finset.sum_le_sum hlow
  rw [← w1_log_fact_eq] at h1
  have hfac : Real.log (n.factorial) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
  have htheta : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0.le
    rw [Chebyshev.theta_eq_sum_primesLE_log] at this
    have hPe : P n = Nat.primesLE n := by
      ext p; simp only [w1_mem_P, Nat.primesLE, Nat.mem_primesBelow, Nat.lt_succ_iff]
    rwa [hPe]
  have hexp : ∑ p ∈ P n, ((n : ℝ) / p - 1) * Real.log p = n * w1Am n - ∑ p ∈ P n, Real.log p := by
    rw [w1Am, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hexp] at h1
  have : (n : ℝ) * w1Am n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn0

end OMA.E697i

end

section
open Finset Real

/-! W1, part b: the window `(x, x^(1+η)]` carries prime-reciprocal mass at least `η/2`. -/

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
/-- Prime-reciprocal mass of the primes `p ≤ v` with `u < p`. -/
noncomputable def w1WS (u v : ℕ) : ℝ := ∑ p ∈ (P v).filter (fun p => u < p), (1 : ℝ) / p

set_option maxHeartbeats 1000000 in
lemma w1_Am_diff {u v : ℕ} (huv : u ≤ v) :
    w1Am v - w1Am u = ∑ p ∈ (P v).filter (fun p => u < p), Real.log p / p := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (P v) (fun p => u < p)
    (fun p : ℕ => Real.log p / p)
  have hPu : (P v).filter (fun p => ¬ u < p) = P u := by
    ext p; simp only [Finset.mem_filter, w1_mem_P, not_lt]; constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans huv, h2⟩, h1⟩
  rw [hPu] at hsplit
  rw [w1Am, w1Am, ← hsplit]; ring

set_option maxHeartbeats 1000000 in
lemma w1_piece {u v : ℕ} (huv : u ≤ v) (hv : 2 ≤ v) :
    (w1Am v - w1Am u) / Real.log v ≤ w1WS u v := by
  have hlv : 0 < Real.log v := Real.log_pos (by exact_mod_cast (by omega : 1 < v))
  rw [div_le_iff₀ hlv, w1_Am_diff huv, w1WS, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨h1, h2⟩ := w1_mem_P.1 (Finset.mem_filter.1 hp).1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast h2.pos
  have hl : Real.log p ≤ Real.log v :=
    Real.log_le_log hp0 (by exact_mod_cast h1)
  rw [div_eq_mul_one_div (Real.log p), mul_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

set_option maxHeartbeats 1000000 in
lemma w1_WS_split {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) :
    w1WS a b = w1WS a c + w1WS c b := by
  unfold w1WS
  rw [← Finset.sum_filter_add_sum_filter_not ((P b).filter (fun p => a < p)) (fun p => p ≤ c)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, w1_mem_P]; constructor
    · rintro ⟨⟨⟨_, h2⟩, h3⟩, h4⟩; exact ⟨⟨h4, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1.trans hcb, h2⟩, h3⟩, h1⟩
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, w1_mem_P, not_le]; constructor
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h4⟩; exact ⟨⟨h1, lt_of_le_of_lt hac h4⟩, h4⟩

set_option maxHeartbeats 1000000 in
/-- `log ⌊z⌋₊` is within `log 2` of `log z` for `z ≥ 2`. -/
lemma w1_log_floor {z : ℝ} (hz : 2 ≤ z) :
    Real.log z - Real.log 2 ≤ Real.log (⌊z⌋₊ : ℝ) ∧ Real.log (⌊z⌋₊ : ℝ) ≤ Real.log z := by
  have h1 : z - 1 < (⌊z⌋₊ : ℝ) := Nat.sub_one_lt_floor z
  have h2 : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
  have hpos : (0 : ℝ) < ⌊z⌋₊ := by linarith
  refine ⟨?_, Real.log_le_log hpos h2⟩
  rw [← Real.log_div (by linarith) (by norm_num)]
  exact Real.log_le_log (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
lemma w1_two_le_floor {z : ℝ} (hz : 2 ≤ z) : 2 ≤ ⌊z⌋₊ :=
  Nat.le_floor (by exact_mod_cast hz)

set_option maxHeartbeats 1000000 in
lemma w1_filter_floor {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    (P N).filter (fun p : ℕ => x < (p : ℝ)) = (P N).filter (fun p => ⌊x⌋₊ < p) := by
  ext p; simp only [Finset.mem_filter, Nat.floor_lt hx]

set_option maxHeartbeats 1000000 in
/-- **W1 (b)**: for `0 < η ≤ 1` and `log x ≥ 168/η + 1`, the primes in `(x, x^(1+η)]`
have reciprocal sum at least `η/2`. -/
theorem w1_window_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {x : ℝ} (hx0 : 0 < x)
    (hL : 168 / η + 1 ≤ Real.log x) :
    η / 2 ≤ ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p := by
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by have : 0 ≤ 168 / η := by positivity
                         linarith
  have hx2 : 2 ≤ x := by
    have : Real.exp 1 ≤ x := by
      rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 hL1
    linarith [Real.exp_one_gt_d9]
  set z := x ^ (1 + η / 2) with hz
  set y := x ^ (1 + η) with hy
  have hlz : Real.log z = (1 + η / 2) * L := Real.log_rpow hx0 _
  have hly : Real.log y = (1 + η) * L := Real.log_rpow hx0 _
  have hxz : x ≤ z := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hzy : z ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hz2 : 2 ≤ z := hx2.trans hxz
  have hy2 : 2 ≤ y := hz2.trans hzy
  set a := ⌊x⌋₊ with ha
  set c := ⌊z⌋₊ with hc
  set b := ⌊y⌋₊ with hb
  have hac : a ≤ c := Nat.floor_le_floor hxz
  have hcb : c ≤ b := Nat.floor_le_floor hzy
  have ha1 : 1 ≤ a := by have := w1_two_le_floor hx2; omega
  have hc2 : 2 ≤ c := w1_two_le_floor hz2
  have hb2 : 2 ≤ b := w1_two_le_floor hy2
  obtain ⟨_, hla⟩ := w1_log_floor hx2
  obtain ⟨hlc1, hlc2⟩ := w1_log_floor hz2
  obtain ⟨hlb1, _⟩ := w1_log_floor hy2
  rw [hlz] at hlc1 hlc2; rw [hly] at hlb1
  rw [w1_filter_floor hx0.le]
  change η / 2 ≤ w1WS a b
  rw [w1_WS_split hac hcb]
  have p1 := w1_piece hac hc2
  have p2 := w1_piece hcb hb2
  have hA1 := w1_Am_le ha1
  have hA2 := w1_Am_ge (by omega : 1 ≤ c)
  have hA3 := w1_Am_le (by omega : 1 ≤ c)
  have hA4 := w1_Am_ge (by omega : 1 ≤ b)
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  set X := η / 2 * L - 12 with hX
  have hX0 : 0 ≤ X := by
    have : 168 / η * η = 168 := by field_simp
    nlinarith
  have hlc0 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have hlb0 : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlbu : Real.log b ≤ (1 + η) * L := by
    have := (w1_log_floor hy2).2; rwa [hly] at this
  -- piece 1 ≥ X / ((1 + η/2) L)
  have q1 : X / ((1 + η / 2) * L) ≤ w1WS a c := by
    refine le_trans ?_ p1
    have hN : X ≤ w1Am c - w1Am a := by nlinarith
    calc X / ((1 + η / 2) * L) ≤ X / Real.log c :=
          div_le_div_of_nonneg_left hX0 hlc0 hlc2
      _ ≤ (w1Am c - w1Am a) / Real.log c := div_le_div_of_nonneg_right hN hlc0.le
  have q2 : X / ((1 + η) * L) ≤ w1WS c b := by
    refine le_trans ?_ p2
    have hN : X ≤ w1Am b - w1Am c := by nlinarith
    calc X / ((1 + η) * L) ≤ X / Real.log b :=
          div_le_div_of_nonneg_left hX0 hlb0 hlbu
      _ ≤ (w1Am b - w1Am c) / Real.log b := div_le_div_of_nonneg_right hN hlb0.le
  have hL0 : 0 < L := by linarith
  have hXL0 : 0 ≤ X / L := div_nonneg hX0 hL0.le
  have r1 : 2 / 3 * (X / L) ≤ X / ((1 + η / 2) * L) := by
    rw [mul_comm (1 + η / 2), ← div_div, le_div_iff₀ (by linarith)]
    nlinarith
  have r2 : 1 / 2 * (X / L) ≤ X / ((1 + η) * L) := by
    rw [mul_comm (1 + η), ← div_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hXL : X / L = η / 2 - 12 / L := by rw [hX]; field_simp
  have h12 : 12 / L ≤ η / 14 := by
    rw [div_le_iff₀ hL0]
    have : 168 / η * η = 168 := by field_simp
    nlinarith
  nlinarith
end OMA.E697i

end

section
open Finset Real

/-! W1, part c: Brun–Titchmarsh with `m^κ` loss on the window `(x, x^(1+η)]`, and the
combined statement **W1**. -/

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma w1_eventually_rpow {s : ℝ} (hs : 0 < s) (R : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, R ≤ (m : ℝ) ^ s :=
  ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R

set_option maxHeartbeats 1000000 in
lemma w1_eventually_exp {ε0 : ℝ} (hε0 : 0 < ε0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) < c := by
  have hg := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ε0⁻¹ (1 / 4) (by norm_num)
  have hcomp := hg.comp ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop)
  have hev := (tendsto_order.1 hcomp).2 c hc
  filter_upwards [hev] with m hm
  have hm' : ((m : ℝ) ^ ε0) ^ ε0⁻¹ = m := Real.rpow_rpow_inv (by positivity) hε0.ne'
  simpa [Function.comp, hm'] using hm

set_option maxHeartbeats 1000000 in
lemma w1_log_q4 : Real.log q4 = Real.log 2 / 4 := by
  have h := congrArg Real.log q4_pow4
  rw [Real.log_pow] at h
  push_cast at h
  linarith

set_option maxHeartbeats 1000000 in
/-- `(q4⁻¹)^j ≤ exp(-(j log 2)/4)`. -/
lemma w1_q4_pow (j : ℕ) : (q4⁻¹) ^ j ≤ Real.exp (-(j * Real.log 2) / 4) := by
  have hq := q4_pos
  rw [inv_pow, ← Real.exp_log (pow_pos hq j), Real.log_pow, w1_log_q4, ← Real.exp_neg]
  apply le_of_eq; congr 1; ring

set_option maxHeartbeats 1600000 in
/-- **W1.** Fix `κ > 0`, `0 < η ≤ 1`, `ε0 > 0`, `A > 0`. For all large `m`, every `x` with
`exp(m^ε0) ≤ x` and `log x ≤ m^A`, and every residue `a`: the primes in `(x, x^(1+η)]`
have reciprocal mass `≥ η/2`, and the part of it in the class `a mod m` is at most
`m^κ / φ(m)` times the total. -/
theorem w1_main {κ η ε0 A : ℝ} (hκ : 0 < κ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hε0 : 0 < ε0)
    (hA : 0 < A) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x : ℝ, Real.exp ((m : ℝ) ^ ε0) ≤ x →
      Real.log x ≤ (m : ℝ) ^ A → ∀ a : ℕ,
      (η / 2 ≤ ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p) ∧
      (∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ) ∧ p ≡ a [MOD m]), (1 : ℝ) / p
        ≤ (m : ℝ) ^ κ / (Nat.totient m) *
          ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p) := by
  obtain ⟨K2, hK20, hK2⟩ := recip_ap
  obtain ⟨C, hC0, hC⟩ := W_le (η := κ / 2) (by linarith)
  set B := 1 + Real.log 4 + 8 * A / κ with hB
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hB0 : 0 < B := by positivity
  have e1 := w1_eventually_rpow (s := κ / 4) (by linarith) (4 * K2 * C * B ^ 2 / η)
  have e2 := w1_eventually_exp hε0 (c := η / (8 * (K2 + 1))) (by positivity)
  have e3 := w1_eventually_rpow hε0 (258 + 168 / η + 1)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((e1.and (e2.and e3)).and (Filter.eventually_ge_atTop 1))
  refine ⟨M, fun m hm x hx hxA a => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, hm1⟩ := hM m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : (m : ℝ) ^ ε0 ≤ Real.log x := by
    rw [← Real.log_exp ((m : ℝ) ^ ε0)]; exact Real.log_le_log (Real.exp_pos _) hx
  -- (b)
  have hwin := w1_window_ge hη0 hη1 hx0 (by linarith)
  refine ⟨hwin, ?_⟩
  set WSx := ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p
  set N := ⌊x ^ (1 + η)⌋₊ with hN
  have hx2 : 2 ≤ x := by
    have : Real.exp 1 ≤ x := by
      rw [← Real.exp_log hx0]
      have : (0 : ℝ) ≤ 168 / η := by positivity
      exact Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_gt_d9]
  set j0 := Nat.log 2 ⌊x⌋₊ with hj0
  have hfx : ⌊x⌋₊ ≠ 0 := by have := w1_two_le_floor hx2; omega
  have hpow : 2 ^ j0 ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hfx
  -- (j0 + 2) log 2 > log x
  have hjx : Real.log x < ((j0 : ℝ) + 2) * Real.log 2 := by
    have hlt : ⌊x⌋₊ < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h1' : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have h2' : ((⌊x⌋₊ : ℕ) : ℝ) < (2 : ℝ) ^ (j0 + 1) := by exact_mod_cast hlt
    have hx' : x < (2 : ℝ) ^ (j0 + 2) := by rw [pow_succ]; nlinarith
    have := Real.log_lt_log hx0 hx'
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hj256 : 256 ≤ j0 := by
    have : (258 : ℝ) < (j0 : ℝ) + 2 := by
      have hc : 0 ≤ 168 / η := by positivity
      have : (258 : ℝ) * 1 ≤ ((j0 : ℝ) + 2) * 1 := by nlinarith
      nlinarith
    have : (256 : ℝ) < j0 := by linarith
    exact_mod_cast this.le
  -- the AP sum sits inside recip_ap's range
  have hsub : ∑ p ∈ (P N).filter (fun p : ℕ => x < (p : ℝ) ∧ p ≡ a [MOD m]), (1 : ℝ) / p ≤
      ∑ p ∈ (Finset.Icc (2 ^ j0) N).filter (fun p => p.Prime ∧ p ≡ a [MOD m]), (1 : ℝ) / p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpP, hxp, hpa⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpN, hpr⟩ := w1_mem_P.1 hpP
      have : ⌊x⌋₊ < p := (Nat.floor_lt hx0.le).2 hxp
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hpN⟩, hpr, hpa⟩
    · intro p _ _; positivity
  have hR := hK2 m hm1 a j0 hj256 N
  -- bound L = 1 + log(log₂ N + 1)
  have hNx : (N : ℝ) ≤ x ^ (1 + η) := Nat.floor_le (by positivity)
  have hlogN : Real.log (Nat.log 2 N + 1 : ℝ) ≤ Real.log 4 + A * Real.log m := by
    have hNl : (Nat.log 2 N : ℝ) ≤ 3 * (m : ℝ) ^ A := by
      rcases Nat.eq_zero_or_pos N with h0 | hNpos
      · rw [h0]; simp; positivity
      have := natlog_le_log (j := N) hNpos
      have hlN : Real.log N ≤ (1 + η) * Real.log x := by
        rw [← Real.log_rpow hx0]
        exact Real.log_le_log (by exact_mod_cast hNpos) hNx
      have hlxpos : 0 ≤ Real.log x := by linarith [Real.rpow_nonneg hm0.le ε0]
      have : (Nat.log 2 N : ℝ) * Real.log 2 ≤ 2 * (m : ℝ) ^ A := by nlinarith
      have hl23 : (2 : ℝ) / 3 < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hmA : 0 ≤ (m : ℝ) ^ A := Real.rpow_nonneg hm0.le A
      nlinarith
    have hmA1 : 1 ≤ (m : ℝ) ^ A := Real.one_le_rpow hm1' hA.le
    have hpos : (0 : ℝ) < Nat.log 2 N + 1 := by positivity
    calc Real.log (Nat.log 2 N + 1 : ℝ) ≤ Real.log (4 * (m : ℝ) ^ A) :=
          Real.log_le_log hpos (by linarith)
      _ = Real.log 4 + A * Real.log m := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hm0]
  have hlogm : Real.log m ≤ (m : ℝ) ^ (κ / 8) / (κ / 8) :=
    Real.log_le_rpow_div hm0.le (by linarith)
  have hm8 : 1 ≤ (m : ℝ) ^ (κ / 8) := Real.one_le_rpow hm1' (by linarith)
  set L := 1 + Real.log (Nat.log 2 N + 1 : ℝ) with hL
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log (Nat.log 2 N + 1 : ℝ) :=
      Real.log_nonneg (by have : (0 : ℝ) ≤ Nat.log 2 N := by positivity
                          linarith)
    linarith
  have hLB : L ≤ B * (m : ℝ) ^ (κ / 8) := by
    have : A * Real.log m ≤ 8 * A / κ * (m : ℝ) ^ (κ / 8) := by
      have : (m : ℝ) ^ (κ / 8) / (κ / 8) = 8 / κ * (m : ℝ) ^ (κ / 8) := by field_simp
      rw [this] at hlogm
      have := mul_le_mul_of_nonneg_left hlogm hA.le
      linarith [show A * (8 / κ * (m : ℝ) ^ (κ / 8)) = 8 * A / κ * (m : ℝ) ^ (κ / 8) by ring]
    rw [hB]; nlinarith
  have hL2 : L ^ 2 ≤ B ^ 2 * (m : ℝ) ^ (κ / 4) := by
    have : ((m : ℝ) ^ (κ / 8)) ^ 2 = (m : ℝ) ^ (κ / 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num; ring_nf
    rw [← this, ← mul_pow]
    exact pow_le_pow_left₀ hL0 hLB 2
  have hW := hC m (by omega)
  have hW0 : 0 ≤ W m := le_trans zero_le_one (one_le_W m)
  -- main term ≤ m^κ η / (4 m)
  have hmain : K2 * (W m * L ^ 2 / m) ≤ (m : ℝ) ^ κ * η / (4 * m) := by
    have hk : (m : ℝ) ^ κ = (m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4) * (m : ℝ) ^ (κ / 4) := by
      rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]; ring_nf
    have hp2 : 0 ≤ (m : ℝ) ^ (κ / 2) := Real.rpow_nonneg hm0.le _
    have hp4 : 0 ≤ (m : ℝ) ^ (κ / 4) := Real.rpow_nonneg hm0.le _
    have hWL : W m * L ^ 2 ≤ C * (m : ℝ) ^ (κ / 2) * (B ^ 2 * (m : ℝ) ^ (κ / 4)) :=
      mul_le_mul hW hL2 (by positivity) (by positivity)
    have hh1 : 4 * K2 * C * B ^ 2 ≤ η * (m : ℝ) ^ (κ / 4) := by
      have := (div_le_iff₀ hη0).1 h1; linarith
    have hpp : 0 ≤ (m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4) := by positivity
    have hA1 : K2 * (W m * L ^ 2) ≤ K2 * C * B ^ 2 * ((m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4)) := by
      have := mul_le_mul_of_nonneg_left hWL hK20
      calc K2 * (W m * L ^ 2) ≤ K2 * (C * (m : ℝ) ^ (κ / 2) * (B ^ 2 * (m : ℝ) ^ (κ / 4))) := this
        _ = _ := by ring
    have hA2 : K2 * C * B ^ 2 * ((m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4)) ≤
        η * (m : ℝ) ^ (κ / 4) / 4 * ((m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) hpp
    have hA3 : η * (m : ℝ) ^ (κ / 4) / 4 * ((m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 4)) =
        (m : ℝ) ^ κ * η / 4 := by rw [hk]; ring
    rw [show K2 * (W m * L ^ 2 / m) = K2 * (W m * L ^ 2) / m by ring,
      show (m : ℝ) ^ κ * η / (4 * m) = ((m : ℝ) ^ κ * η / 4) / m by ring]
    exact div_le_div_of_nonneg_right (by linarith) hm0.le
  -- tail ≤ η / (4 m)
  have htail : K2 * (q4⁻¹) ^ j0 ≤ η / (4 * m) := by
    have hq := w1_q4_pow j0
    have hexp : Real.exp (-(j0 * Real.log 2) / 4) ≤ 2 * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) := by
      have : -(j0 * Real.log 2) / 4 ≤ Real.log 2 + (-(1 / 4) * (m : ℝ) ^ ε0) := by nlinarith
      calc Real.exp (-(j0 * Real.log 2) / 4) ≤ Real.exp (Real.log 2 + (-(1 / 4) * (m : ℝ) ^ ε0)) :=
            Real.exp_le_exp.2 this
        _ = 2 * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
    have hE := h2
    have hEpos : 0 ≤ Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) := (Real.exp_pos _).le
    have hK1 : 0 < K2 + 1 := by linarith
    have : (m : ℝ) * (K2 * (q4⁻¹) ^ j0) ≤ η / 4 := by
      have hqq : K2 * (q4⁻¹) ^ j0 ≤ K2 * (2 * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0)) :=
        mul_le_mul_of_nonneg_left (hq.trans hexp) hK20
      have hmE : (m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) * (8 * (K2 + 1)) ≤ η := by
        have := (lt_div_iff₀ (by positivity)).1 hE; linarith
      have hmE0 : 0 ≤ (m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) := by positivity
      calc (m : ℝ) * (K2 * (q4⁻¹) ^ j0)
          ≤ (m : ℝ) * (K2 * (2 * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0))) :=
            mul_le_mul_of_nonneg_left hqq hm0.le
        _ = 2 * K2 * ((m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0)) := by ring
        _ ≤ 2 * (K2 + 1) * ((m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0)) :=
            mul_le_mul_of_nonneg_right (by linarith) hmE0
        _ = (m : ℝ) * Real.exp (-(1 / 4) * (m : ℝ) ^ ε0) * (8 * (K2 + 1)) / 4 := by ring
        _ ≤ η / 4 := by linarith
    rw [le_div_iff₀ (by positivity)]; linarith
  -- totient
  have hphi0 : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hphim : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hmk : 1 ≤ (m : ℝ) ^ κ := Real.one_le_rpow hm1' hκ.le
  calc ∑ p ∈ (P N).filter (fun p : ℕ => x < (p : ℝ) ∧ p ≡ a [MOD m]), (1 : ℝ) / p
      ≤ K2 * (W m * L ^ 2 / m + (q4⁻¹) ^ j0) := hsub.trans hR
    _ = K2 * (W m * L ^ 2 / m) + K2 * (q4⁻¹) ^ j0 := by ring
    _ ≤ (m : ℝ) ^ κ * η / (4 * m) + (m : ℝ) ^ κ * η / (4 * m) := by
        have : η / (4 * m) ≤ (m : ℝ) ^ κ * η / (4 * m) := by
          apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
        linarith
    _ = (m : ℝ) ^ κ / m * (η / 2) := by field_simp; ring
    _ ≤ (m : ℝ) ^ κ / (Nat.totient m) * (η / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hphi0 hphim
    _ ≤ (m : ℝ) ^ κ / (Nat.totient m) * WSx :=
        mul_le_mul_of_nonneg_left hwin (by positivity)

end OMA.E697i

end

section
open Finset Real

/-! W1, part d: two-sided block mass `(1 ∓ η) log(1 + η)` on `(x, x^(1+η)]` (Mertens II with
`O(1/log x)` error, done discretely with two sub-blocks). -/

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma w1_piece_up {u v : ℕ} (huv : u ≤ v) (hu : 2 ≤ u) :
    w1WS u v ≤ (w1Am v - w1Am u) / Real.log u := by
  have hlu : 0 < Real.log u := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
  rw [le_div_iff₀ hlu, w1_Am_diff huv, w1WS, Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have hu0 : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
  have hl : Real.log u ≤ Real.log p :=
    Real.log_le_log hu0 (by exact_mod_cast (Finset.mem_filter.1 hp).2.le)
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hu0 (by exact_mod_cast (Finset.mem_filter.1 hp).2.le)
  rw [div_eq_mul_one_div (Real.log p), mul_comm (Real.log p)]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

set_option maxHeartbeats 1000000 in
/-- `(b - a)/b ≥ log(b/a) · (a/b)` and `(b - a)/a ≤ log(b/a) · (b/a)` for `0 < a ≤ b`. -/
lemma w1_log_ratio {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (b / a) * (a / b) ≤ (b - a) / b ∧ (b - a) / a ≤ Real.log (b / a) * (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2' : Real.log (a / b) = - Real.log (b / a) := by
    rw [← Real.log_inv, inv_div]
  constructor
  · have : b / a - 1 = (b - a) / a := by field_simp
    calc Real.log (b / a) * (a / b) ≤ (b / a - 1) * (a / b) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (b - a) / b := by field_simp
  · have : 1 - a / b ≤ Real.log (b / a) := by linarith
    calc (b - a) / a = (1 - a / b) * (b / a) := by field_simp
      _ ≤ Real.log (b / a) * (b / a) := mul_le_mul_of_nonneg_right this (by positivity)

set_option maxHeartbeats 1000000 in
lemma w1_log_one_add_ge {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : η / 2 ≤ Real.log (1 + η) := by
  have := (w1_log_ratio (a := 1) (b := 1 + η) one_pos (by linarith)).1
  rw [div_one] at this
  have h0 : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
  have : η / (1 + η) ≥ η / 2 := div_le_div_of_nonneg_left hη0.le (by linarith) (by linarith)
  have hx : (1 + η - 1) / (1 + η) = η / (1 + η) := by ring
  -- log(1+η) ≥ η/(1+η) via the second half of `w1_log_ratio` applied to a = 1/(1+η)…
  have key : η / (1 + η) ≤ Real.log (1 + η) := by
    have h := Real.log_le_sub_one_of_pos (x := 1 / (1 + η)) (by positivity)
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one] at h
    have : 1 / (1 + η) - 1 = -(η / (1 + η)) := by field_simp; ring
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Block mass, two-sided.** For `0 < η < 1`, `x > 0` and `log x ≥ 400/η²`, the primes in
`(x, x^(1+η)]` have reciprocal sum within `[(1-η) log(1+η), (1+η) log(1+η)]`. -/
theorem w1_mass {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {x : ℝ} (hx0 : 0 < x)
    (hL : 400 / η ^ 2 ≤ Real.log x) :
    (1 - η) * Real.log (1 + η) ≤
        ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p ∧
      ∑ p ∈ (P ⌊x ^ (1 + η)⌋₊).filter (fun p : ℕ => x < (p : ℝ)), (1 : ℝ) / p ≤
        (1 + η) * Real.log (1 + η) := by
  set L := Real.log x with hLdef
  have hη2 : 0 < η ^ 2 := by positivity
  have h400 : 400 ≤ L := by
    have : 400 / η ^ 2 ≥ 400 := by
      rw [ge_iff_le, le_div_iff₀ hη2]; nlinarith
    linarith
  have hx2 : 2 ≤ x := by
    have : Real.exp 1 ≤ x := by
      rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_one_gt_d9]
  set z := x ^ (1 + η / 2) with hz
  set y := x ^ (1 + η) with hy
  have hlz : Real.log z = (1 + η / 2) * L := Real.log_rpow hx0 _
  have hly : Real.log y = (1 + η) * L := Real.log_rpow hx0 _
  have hxz : x ≤ z := by
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ z := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hzy : z ≤ y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hz2 : 2 ≤ z := hx2.trans hxz
  have hy2 : 2 ≤ y := hz2.trans hzy
  set a := ⌊x⌋₊ with ha
  set c := ⌊z⌋₊ with hc
  set b := ⌊y⌋₊ with hb
  have hac : a ≤ c := Nat.floor_le_floor hxz
  have hcb : c ≤ b := Nat.floor_le_floor hzy
  have ha2 : 2 ≤ a := w1_two_le_floor hx2
  have hc2 : 2 ≤ c := w1_two_le_floor hz2
  have hb2 : 2 ≤ b := w1_two_le_floor hy2
  obtain ⟨hla1, hla2⟩ := w1_log_floor hx2
  obtain ⟨hlc1, hlc2⟩ := w1_log_floor hz2
  obtain ⟨hlb1, hlb2⟩ := w1_log_floor hy2
  rw [hlz] at hlc1 hlc2; rw [hly] at hlb1 hlb2
  rw [w1_filter_floor hx0.le]
  change (1 - η) * Real.log (1 + η) ≤ w1WS a b ∧ w1WS a b ≤ (1 + η) * Real.log (1 + η)
  rw [w1_WS_split hac hcb]
  have hA1 := w1_Am_le (by omega : 1 ≤ a)
  have hA1' := w1_Am_ge (by omega : 1 ≤ a)
  have hA2 := w1_Am_ge (by omega : 1 ≤ c)
  have hA3 := w1_Am_le (by omega : 1 ≤ c)
  have hA4 := w1_Am_ge (by omega : 1 ≤ b)
  have hA4' := w1_Am_le (by omega : 1 ≤ b)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hL0 : 0 < L := by linarith
  have hla0 : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlc0 : 0 < Real.log c := Real.log_pos (by exact_mod_cast (by omega : 1 < c))
  have hlb0 : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  -- the two "Riemann" terms
  set r1 := Real.log (1 + η / 2) with hr1
  set r2 := Real.log ((1 + η) / (1 + η / 2)) with hr2
  have hr : r1 + r2 = Real.log (1 + η) := by
    rw [hr1, hr2, ← Real.log_mul (by linarith) (by positivity)]; congr 1; field_simp
  have hr10 : 0 ≤ r1 := Real.log_nonneg (by linarith)
  have hr20 : 0 ≤ r2 := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  obtain ⟨g1, g1'⟩ := w1_log_ratio (a := 1) (b := 1 + η / 2) one_pos (by linarith)
  obtain ⟨g2, g2'⟩ := w1_log_ratio (a := 1 + η / 2) (b := 1 + η) (by linarith) (by linarith)
  simp only [div_one, add_sub_cancel_left] at g1 g1'
  rw [show 1 + η - (1 + η / 2) = η / 2 by ring] at g2 g2'
  rw [← hr1] at g1 g1'; rw [← hr2] at g2 g2'
  have hlog1 := w1_log_one_add_ge hη0 hη1
  have hh : 400 ≤ L * η ^ 2 := by
    have : 400 / η ^ 2 * η ^ 2 = 400 := by field_simp
    have := mul_le_mul_of_nonneg_right hL hη2.le
    linarith
  have hηL : 400 ≤ η * L := by
    have : η ^ 2 ≤ η := by nlinarith
    have := mul_le_mul_of_nonneg_right this hL0.le
    linarith
  have i1 : (1 + η / 2) * L - L = η / 2 * L := by ring
  have i2 : (1 + η) * L - (1 + η / 2) * L = η / 2 * L := by ring
  have hsmall : 100 / L ≤ η / 2 * Real.log (1 + η) := by
    rw [div_le_iff₀ hL0]
    have : 400 / η ^ 2 * η ^ 2 = 400 := by field_simp
    nlinarith
  constructor
  · -- lower bound
    have p1 := w1_piece hac hc2
    have p2 := w1_piece hcb hb2
    set X := η / 2 * L - 12 with hX
    have hX0 : 0 ≤ X := by rw [hX]; linarith
    have q1 : X / ((1 + η / 2) * L) ≤ w1WS a c := by
      refine le_trans ?_ p1
      have hN : X ≤ w1Am c - w1Am a := by rw [hX]; linarith
      calc X / ((1 + η / 2) * L) ≤ X / Real.log c := div_le_div_of_nonneg_left hX0 hlc0 hlc2
        _ ≤ (w1Am c - w1Am a) / Real.log c := div_le_div_of_nonneg_right hN hlc0.le
    have q2 : X / ((1 + η) * L) ≤ w1WS c b := by
      refine le_trans ?_ p2
      have hN : X ≤ w1Am b - w1Am c := by rw [hX]; linarith
      calc X / ((1 + η) * L) ≤ X / Real.log b := div_le_div_of_nonneg_left hX0 hlb0 hlb2
        _ ≤ (w1Am b - w1Am c) / Real.log b := div_le_div_of_nonneg_right hN hlb0.le
    have e1 : X / ((1 + η / 2) * L) = (η / 2) / (1 + η / 2) - 12 / ((1 + η / 2) * L) := by
      rw [hX]; field_simp
    have e2 : X / ((1 + η) * L) = (η / 2) / (1 + η) - 12 / ((1 + η) * L) := by
      rw [hX]; field_simp
    have f1 : 12 / ((1 + η / 2) * L) ≤ 12 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith)
    have f2 : 12 / ((1 + η) * L) ≤ 12 / L :=
      div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith)
    -- Riemann lower: η/2/(1+η/2) ≥ r1 (1 - η/2), (η/2)/(1+η) ≥ r2 (1 - η/2)
    have s1 : r1 * (1 - η / 2) ≤ (η / 2) / (1 + η / 2) := by
      refine le_trans ?_ g1
      apply mul_le_mul_of_nonneg_left _ hr10
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have s2 : r2 * (1 - η / 2) ≤ (η / 2) / (1 + η) := by
      refine le_trans ?_ g2
      apply mul_le_mul_of_nonneg_left _ hr20
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have h24 : 24 / L ≤ η / 2 * Real.log (1 + η) := by
      have : 24 / L ≤ 100 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith
    have : 12 / L + 12 / L = 24 / L := by ring
    have hid : r1 * (1 - η / 2) + r2 * (1 - η / 2) =
        (1 - η) * Real.log (1 + η) + η / 2 * Real.log (1 + η) := by rw [← hr]; ring
    linarith
  · -- upper bound
    have p1 := w1_piece_up hac ha2
    have p2 := w1_piece_up hcb hc2
    have h30 : 30 / L ≤ 1 := by rw [div_le_iff₀ hL0]; linarith
    have h30' : 0 ≤ 30 / L := by positivity
    have u1 : w1WS a c ≤ η / 2 + 30 / L := by
      refine p1.trans ?_
      have hN : w1Am c - w1Am a ≤ η / 2 * L + 12 := by linarith
      have hla3 : L - 1 ≤ Real.log a := by linarith
      rw [div_le_iff₀ hla0]
      have eq : (η / 2 + 30 / L) * (L - 1) = η / 2 * L - η / 2 + 30 - 30 / L := by
        field_simp; ring
      have : (η / 2 + 30 / L) * (L - 1) ≤ (η / 2 + 30 / L) * Real.log a :=
        mul_le_mul_of_nonneg_left hla3 (by positivity)
      linarith
    have u2 : w1WS c b ≤ (η / 2) / (1 + η / 2) + 30 / L := by
      refine p2.trans ?_
      have hN : w1Am b - w1Am c ≤ η / 2 * L + 12 := by linarith
      have hlc3 : (1 + η / 2) * L - 1 ≤ Real.log c := by linarith
      rw [div_le_iff₀ hlc0]
      have eq : ((η / 2) / (1 + η / 2) + 30 / L) * ((1 + η / 2) * L - 1) =
          η / 2 * L - (η / 2) / (1 + η / 2) + 30 * (1 + η / 2) - 30 / L := by
        field_simp; ring
      have hq : (η / 2) / (1 + η / 2) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have : ((η / 2) / (1 + η / 2) + 30 / L) * ((1 + η / 2) * L - 1) ≤
          ((η / 2) / (1 + η / 2) + 30 / L) * Real.log c :=
        mul_le_mul_of_nonneg_left hlc3 (by positivity)
      linarith
    have t1 : η / 2 ≤ r1 * (1 + η / 2) := g1'
    have t2 : (η / 2) / (1 + η / 2) ≤ r2 * (1 + η / 2) := by
      refine g2'.trans (mul_le_mul_of_nonneg_left ?_ hr20)
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h60 : 60 / L ≤ η / 2 * Real.log (1 + η) := by
      have : 60 / L ≤ 100 / L := div_le_div_of_nonneg_right (by norm_num) hL0.le
      linarith
    have : 30 / L + 30 / L = 60 / L := by ring
    have hid : r1 * (1 + η / 2) + r2 * (1 + η / 2) =
        (1 + η) * Real.log (1 + η) - η / 2 * Real.log (1 + η) := by rw [← hr]; ring
    linarith

end OMA.E697i

end

section
open Finset Real Filter

/-! W1, part e: the interface statements in the exact shape of `GoodBlocksF.lean`'s `W1_iface`.

`W1_mass_iface` (both block-mass bounds) holds as stated, with no upper limit on `x`.
`W1_ifaceA` is `W1_iface` with ONE extra hypothesis `log x ≤ m^A` (for every fixed `A > 0`):
the residue-class bound comes from Brun's pure sieve (`pi_block`), which loses a factor
`(log log x)^2`; that loss is `m^{o(1)}` only while `log x ≤ m^A`. The parts.ii blocks have
`log p ≤ m^{α-ε0}`, so `A = α` covers them. -/

namespace OMA.E697ii

open OMA.E697i

set_option maxHeartbeats 1000000 in
lemma w1_Ioc_eq (x N : ℕ) :
    (Finset.Ioc x N).filter Nat.Prime = (P N).filter (fun p : ℕ => (x : ℝ) < (p : ℝ)) := by
  ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, w1_mem_P, Nat.cast_lt]; tauto

set_option maxHeartbeats 1000000 in
lemma w1_Ioc_ap_eq (x N m : ℕ) [NeZero m] (a : (ZMod m)ˣ) :
    (Finset.Ioc x N).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod m) = (a : ZMod m))) =
      (P N).filter (fun p : ℕ => (x : ℝ) < (p : ℝ) ∧ p ≡ (a : ZMod m).val [MOD m]) := by
  ext p
  have hcong : ((p : ZMod m) = (a : ZMod m)) ↔ p ≡ (a : ZMod m).val [MOD m] := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (a : ZMod m)]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  simp only [Finset.mem_filter, Finset.mem_Ioc, w1_mem_P, Nat.cast_lt, hcong]; tauto

set_option maxHeartbeats 1000000 in
/-- Both block-mass bounds of `W1_iface` (no upper limit on `x`). -/
theorem W1_mass_iface :
    ∀ η > (0 : ℝ), η < 1 → ∀ ε0 > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      ∀ x : ℕ, Real.exp ((m : ℝ) ^ ε0) ≤ x →
        (1 - η) * Real.log (1 + η) ≤
          ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ∧
        ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
          (1 + η) * Real.log (1 + η) := by
  intro η hη0 hη1 ε0 hε0
  filter_upwards [w1_eventually_rpow hε0 (400 / η ^ 2)] with m hm x hx
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlx : (m : ℝ) ^ ε0 ≤ Real.log x := by
    rw [← Real.log_exp ((m : ℝ) ^ ε0)]; exact Real.log_le_log (Real.exp_pos _) hx
  rw [w1_Ioc_eq]
  exact w1_mass hη0 hη1 hx0 (hm.trans hlx)

set_option maxHeartbeats 1000000 in
/-- `W1_iface` of `GoodBlocksF.lean`, with the extra hypothesis `log x ≤ m^A`. -/
def W1_ifaceA : Prop :=
  ∀ κ > (0 : ℝ), ∀ η > (0 : ℝ), η < 1 → ∀ ε0 > (0 : ℝ), ∀ A > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    ∀ x : ℕ, Real.exp ((m : ℝ) ^ ε0) ≤ x → Real.log x ≤ (m : ℝ) ^ A →
      (∀ a : (ZMod m)ˣ,
        ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod m) = (a : ZMod m))),
            (1 : ℝ) / p ≤
          (m : ℝ) ^ κ / Nat.totient m *
            ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
      (1 - η) * Real.log (1 + η) ≤
        ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
        (1 + η) * Real.log (1 + η)

set_option maxHeartbeats 1000000 in
theorem W1_ifaceA_holds : W1_ifaceA := by
  intro κ hκ η hη0 hη1 ε0 hε0 A hA
  obtain ⟨M, hM⟩ := w1_main hκ hη0 hη1.le hε0 hA
  filter_upwards [W1_mass_iface η hη0 hη1 ε0 hε0, Filter.eventually_ge_atTop M,
    Filter.eventually_ge_atTop 1] with m hmass hmM hm1 x hx hxA
  haveI : NeZero m := ⟨by omega⟩
  refine ⟨fun a => ?_, hmass x hx⟩
  rw [w1_Ioc_ap_eq, w1_Ioc_eq]
  exact (hM m hmM (x : ℝ) hx hxA (a : ZMod m).val).2

end OMA.E697ii

end

section

/-! W2, part A: for a nontrivial Dirichlet character χ mod m and real σ > 1,
`‖L(χ, σ)‖ ≤ log m + 3`, by Abel summation with `|∑_{k<n} χ k| ≤ m`. -/

open Finset Complex

namespace OMA.E697ii.W2

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
/-- Partial character sums. -/
noncomputable def A (χ : DirichletCharacter ℂ m) (n : ℕ) : ℂ := ∑ k ∈ range n, χ k

set_option maxHeartbeats 1000000 in
lemma period_shift [NeZero m] (χ : DirichletCharacter ℂ m) (a : ℕ) :
    ∑ k ∈ range m, χ ((a + k : ℕ) : ZMod m) = ∑ k ∈ range m, χ (k : ZMod m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
    set f : ℕ → ℂ := fun k => χ ((a + k : ℕ) : ZMod m) with hf
    have h1 : ∑ k ∈ range m, χ ((a + 1 + k : ℕ) : ZMod m) = ∑ k ∈ range m, f (k + 1) := by
      apply sum_congr rfl; intro k _; simp only [hf]; congr 2; omega
    have hper : f (n + 1) = f 0 := by
      simp only [hf]; congr 1
      have : ((n + 1 : ℕ) : ZMod m) = 0 := by rw [← hn]; exact ZMod.natCast_self m
      push_cast at this ⊢; rw [this]
    rw [h1, hn, sum_range_succ (fun k => f (k + 1)), sum_range_succ' f, hper]

set_option maxHeartbeats 1000000 in
lemma full_period [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    ∑ k ∈ range m, χ (k : ZMod m) = 0 := by
  have h : ∑ k ∈ range m, χ (k : ZMod m) = ∑ x : ZMod m, χ x := by
    refine Finset.sum_nbij' (s := range m) (t := (univ : Finset (ZMod m)))
      (f := fun k : ℕ => χ (k : ZMod m)) (g := fun x : ZMod m => χ x)
      (fun k : ℕ => (k : ZMod m)) (fun x : ZMod m => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro x _; simp [ZMod.val_lt]
    · intro a ha; simp at ha; simp [ZMod.val_cast_of_lt ha]
    · intro x _; simp
    · intro a _; rfl
  rw [h]; exact MulChar.sum_eq_zero_of_ne_one hχ

set_option maxHeartbeats 1000000 in
lemma norm_A_le [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) (n : ℕ) :
    ‖A χ n‖ ≤ m := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases h : n < m
  · calc ‖A χ n‖ ≤ ∑ k ∈ range n, ‖χ (k : ZMod m)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
      _ = n := by simp
      _ ≤ m := by exact_mod_cast h.le
  · push Not at h
    obtain ⟨r, rfl⟩ : ∃ r, n = r + m := ⟨n - m, by omega⟩
    have : A χ (r + m) = A χ r := by
      unfold A; rw [sum_range_add, period_shift, full_period hχ, add_zero]
    rw [this]; exact ih r (by have := NeZero.pos m; omega)

set_option maxHeartbeats 1000000 in
/-- Abel summation identity. -/
lemma abel_id (χ : DirichletCharacter ℂ m) (b : ℕ → ℝ) (M K : ℕ) :
    ∑ k ∈ range K, χ ((M + k : ℕ) : ZMod m) * (b (M + k) : ℂ) =
      A χ (M + K) * b (M + K) - A χ M * b M +
        ∑ k ∈ range K, A χ (M + k + 1) * ((b (M + k) - b (M + k + 1) : ℝ) : ℂ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    have hA : A χ (M + K + 1) = A χ (M + K) + χ ((M + K : ℕ) : ZMod m) := by
      unfold A; rw [sum_range_succ]
    rw [show M + (K + 1) = M + K + 1 by ring, hA]
    push_cast; ring

set_option maxHeartbeats 1000000 in
lemma abel_bound [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) (b : ℕ → ℝ) (M K : ℕ)
    (hb0 : ∀ n, M ≤ n → 0 ≤ b n) (hbm : ∀ n, M ≤ n → b (n + 1) ≤ b n) :
    ‖∑ k ∈ range K, χ ((M + k : ℕ) : ZMod m) * (b (M + k) : ℂ)‖ ≤ 2 * m * b M := by
  rw [abel_id]
  have hA := norm_A_le hχ
  have tele : ∑ k ∈ range K, (b (M + k) - b (M + k + 1)) = b M - b (M + K) := by
    have := Finset.sum_range_sub' (fun k => b (M + k)) K
    simpa [add_assoc] using this
  have h3 : ‖∑ k ∈ range K, A χ (M + k + 1) * ((b (M + k) - b (M + k + 1) : ℝ) : ℂ)‖ ≤
      m * (b M - b (M + K)) := by
    calc _ ≤ ∑ k ∈ range K, ‖A χ (M + k + 1) * ((b (M + k) - b (M + k + 1) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ range K, (m : ℝ) * (b (M + k) - b (M + k + 1)) := by
          apply sum_le_sum; intro k _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [hbm (M + k) (by omega)])]
          exact mul_le_mul_of_nonneg_right (hA _) (by linarith [hbm (M + k) (by omega)])
      _ = m * (b M - b (M + K)) := by rw [← mul_sum, tele]
  have h1 : ‖A χ (M + K) * (b (M + K) : ℂ)‖ ≤ m * b (M + K) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 _ (by omega))]
    exact mul_le_mul_of_nonneg_right (hA _) (hb0 _ (by omega))
  have h2 : ‖A χ M * (b M : ℂ)‖ ≤ m * b M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 _ le_rfl)]
    exact mul_le_mul_of_nonneg_right (hA _) (hb0 _ le_rfl)
  calc _ ≤ ‖A χ (M + K) * (b (M + K) : ℂ) - A χ M * (b M : ℂ)‖ +
        ‖∑ k ∈ range K, A χ (M + k + 1) * ((b (M + k) - b (M + k + 1) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ (m * b (M + K) + m * b M) + m * (b M - b (M + K)) := by
        gcongr; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    _ = 2 * m * b M := by ring

set_option maxHeartbeats 1000000 in
lemma term_eq (χ : DirichletCharacter ℂ m) (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n = χ (n : ZMod m) * ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast; rfl

set_option maxHeartbeats 1000000 in
/-- **Part A.** `‖L(χ, σ)‖ ≤ log m + 3` for `χ ≠ 1` and real `σ > 1`. -/
theorem norm_L_le [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ ≤ Real.log m + 3 := by
  have hm : 1 ≤ m := NeZero.one_le
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs).LSeriesHasSum
  have ht := hsum.tendsto_sum_nat
  refine le_of_tendsto ht.norm (Filter.eventually_atTop.2 ⟨m, fun N hN => ?_⟩)
  obtain ⟨K, rfl⟩ : ∃ K, N = m + K := ⟨N - m, by omega⟩
  rw [sum_range_add]
  set b : ℕ → ℝ := fun n => ((n : ℝ) ^ σ)⁻¹ with hb
  have h2 : ∑ k ∈ range K, LSeries.term (fun n : ℕ => χ n) (σ : ℂ) (m + k) =
      ∑ k ∈ range K, χ ((m + k : ℕ) : ZMod m) * (b (m + k) : ℂ) := by
    apply sum_congr rfl; intro k _; rw [term_eq χ σ (by omega)]
  have hb0 : ∀ n, m ≤ n → 0 ≤ b n := fun n _ => by positivity
  have hbm : ∀ n, m ≤ n → b (n + 1) ≤ b n := by
    intro n hn
    have h1 : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) σ
    simp only [hb]
    apply inv_anti₀ h1
    exact Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
  have hB := abel_bound hχ b m K hb0 hbm
  have hbmm : 2 * (m : ℝ) * b m ≤ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hle : (m : ℝ) ≤ (m : ℝ) ^ σ := Real.self_le_rpow_of_one_le hm1 hσ.le
    have hpos : (0 : ℝ) < (m : ℝ) ^ σ := by linarith
    simp only [hb]
    have : (m : ℝ) * ((m : ℝ) ^ σ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]; exact (div_le_one hpos).mpr hle
    rw [mul_assoc]; linarith
  have key : ∀ j : ℕ, ‖∑ n ∈ range (j + 1), LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n‖ ≤
      1 + Real.log (j + 1 : ℕ) := by
    intro j
    rw [sum_range_succ']
    simp only [LSeries.term_zero, add_zero]
    calc _ ≤ ∑ i ∈ range j, ‖LSeries.term (fun n : ℕ => χ n) (σ : ℂ) (i + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range j, (((i + 1 : ℕ) : ℝ))⁻¹ := by
          apply sum_le_sum; intro i _
          rw [LSeries.norm_term_eq]
          simp only [Nat.add_one_ne_zero, if_false, Complex.ofReal_re]
          have hx : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i
          have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) ^ σ := by positivity
          calc ‖χ ((i + 1 : ℕ) : ZMod m)‖ / ((i + 1 : ℕ) : ℝ) ^ σ ≤ 1 / ((i + 1 : ℕ) : ℝ) ^ σ := by
                gcongr; exact DirichletCharacter.norm_le_one χ _
            _ ≤ 1 / ((i + 1 : ℕ) : ℝ) := by
                gcongr; exact Real.self_le_rpow_of_one_le hx hσ.le
            _ = _ := one_div _
      _ = (harmonic j : ℝ) := by simp [harmonic]
      _ ≤ 1 + Real.log j := harmonic_le_one_add_log j
      _ ≤ 1 + Real.log (j + 1 : ℕ) := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0; simp
          · have h1 : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
            have h2 : (0 : ℝ) < j := by exact_mod_cast h0
            linarith [Real.log_le_log h2 h1]
  have h1 : ‖∑ n ∈ range m, LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n‖ ≤ 1 + Real.log m := by
    obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have := key j
    rw [← hj] at this
    exact this
  calc _ ≤ ‖∑ n ∈ range m, LSeries.term (fun n : ℕ => χ n) (σ : ℂ) n‖ +
        ‖∑ k ∈ range K, LSeries.term (fun n : ℕ => χ n) (σ : ℂ) (m + k)‖ := norm_add_le _ _
    _ ≤ (1 + Real.log m) + 2 := by rw [h2]; exact add_le_add h1 (hB.trans hbmm)
    _ = Real.log m + 3 := by ring

end OMA.E697ii.W2

end

section

/-! W2, part B: `Re ∑_p χ(p) p^{-σ} ≤ log ‖L(χ, σ)‖ + 2` for real `σ > 1`. -/

open Complex

namespace OMA.E697ii.W2

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
lemma summable_primes_inv_sq :
    Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
  (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Subtype.val_injective

set_option maxHeartbeats 1000000 in
lemma tsum_primes_inv_sq_le : ∑' p : Nat.Primes, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h := tsum_comp_le_tsum_of_inj hs (fun n => by positivity)
    (i := fun p : Nat.Primes => (p : ℕ)) Subtype.val_injective
  rw [hasSum_zeta_two.tsum_eq] at h
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  calc _ = tsum ((fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) ∘ fun p : Nat.Primes => (p : ℕ)) := rfl
    _ ≤ Real.pi ^ 2 / 6 := h
    _ ≤ 2 := by nlinarith

set_option maxHeartbeats 1000000 in
lemma norm_z_le (χ : DirichletCharacter ℂ m) {σ : ℝ} (hσ : 1 < σ) (p : Nat.Primes) :
    ‖χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) := by
  have hp : 0 < (p : ℕ) := p.2.pos
  rw [norm_mul, norm_natCast_cpow_of_pos hp]
  simp only [neg_re, ofReal_re]
  have h0 : (0 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (-σ) := by positivity
  calc _ ≤ 1 * ((p : ℕ) : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) h0
    _ = _ := one_mul _

set_option maxHeartbeats 1000000 in
lemma rpow_neg_le_inv {σ : ℝ} (hσ : 1 < σ) {x : ℝ} (hx : 1 ≤ x) : x ^ (-σ) ≤ 1 / x := by
  rw [Real.rpow_neg (by linarith), one_div]
  exact inv_anti₀ (by linarith) (Real.self_le_rpow_of_one_le hx hσ.le)

set_option maxHeartbeats 1000000 in
/-- **Part B.** -/
theorem re_tsum_le (χ : DirichletCharacter ℂ m) {σ : ℝ} (hσ : 1 < σ) :
    (∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))).re ≤
      Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ + 2 := by
  set z : Nat.Primes → ℂ := fun p => χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) with hz
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hz1 : ∀ p : Nat.Primes, ‖z p‖ ≤ 1 / ((p : ℕ) : ℝ) := fun p =>
    (norm_z_le χ hσ p).trans (rpow_neg_le_inv hσ (by exact_mod_cast p.2.pos))
  have hzh : ∀ p : Nat.Primes, ‖z p‖ ≤ 1 / 2 := by
    intro p
    have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    exact (hz1 p).trans (one_div_le_one_div_of_le (by norm_num) h2)
  have hzn : Summable (fun p => ‖z p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_z_le χ hσ)
      (Nat.Primes.summable_rpow.mpr (by linarith))
  have hzs : Summable z := hzn.of_norm
  set w : Nat.Primes → ℂ := fun p => -log (1 - z p) with hw
  have hws : Summable w := (Summable.clog_one_sub hzs).neg
  have hexp : exp (∑' p, w p) = LSeries (fun n : ℕ => χ n) (σ : ℂ) :=
    DirichletCharacter.LSeries_eulerProduct_exp_log χ hs
  have hlog : Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ = (∑' p, w p).re := by
    rw [← hexp, Complex.norm_exp, Real.log_exp]
  have hdiff : ∀ p, ‖w p - z p‖ ≤ 1 / ((p : ℕ) : ℝ) ^ 2 := by
    intro p
    have hlt : ‖-z p‖ < 1 := by rw [norm_neg]; linarith [hzh p]
    have e : w p - z p = -(log (1 + -z p) - -z p) := by simp only [hw]; ring_nf
    rw [e, norm_neg]
    refine (Complex.norm_log_one_add_sub_self_le hlt).trans ?_
    rw [norm_neg]
    have h1 : (1 - ‖z p‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hzh p]) (by norm_num)]; linarith [hzh p]
    have h2 : ‖z p‖ ^ 2 ≤ (1 / ((p : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hz1 p) 2
    have h3 : (0 : ℝ) ≤ ‖z p‖ ^ 2 := by positivity
    calc ‖z p‖ ^ 2 * (1 - ‖z p‖)⁻¹ / 2 ≤ ‖z p‖ ^ 2 * 2 / 2 := by gcongr
      _ = ‖z p‖ ^ 2 := by ring
      _ ≤ _ := by rw [div_pow, one_pow] at h2; exact h2
  have hdn : Summable (fun p => ‖w p - z p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff summable_primes_inv_sq
  have hsplit : ∑' p, z p = ∑' p, w p - ∑' p, (w p - z p) := by
    rw [← (hws.tsum_sub (hws.sub hzs))]; congr 1; ext p; ring
  have hb : ‖∑' p, (w p - z p)‖ ≤ 2 :=
    (norm_tsum_le_tsum_norm hdn).trans
      ((hdn.tsum_le_tsum hdiff summable_primes_inv_sq).trans tsum_primes_inv_sq_le)
  rw [hsplit, sub_re, hlog]
  have := Complex.re_le_norm (-(∑' p, (w p - z p)))
  rw [neg_re, norm_neg] at this
  linarith

end OMA.E697ii.W2

end

section
/-! W2, part C: comparison of `∑_{p ≤ x} χ(p)/p` with `∑_p χ(p) p^{-σ}` at `σ = 1 + 1/log x`. -/

open Finset Complex

namespace OMA.E697ii.W2

open OMA.E697i

variable {m : ℕ}

set_option maxHeartbeats 1000000 in
lemma rpow_neg_sigma {x : ℕ} (hx : 2 ≤ x) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) ^ (-(1 + 1 / Real.log x)) = (1 / (p : ℝ)) * Real.exp (-(Real.log p / Real.log x)) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [Real.rpow_def_of_pos hp',
    show Real.log p * -(1 + 1 / Real.log x) = -Real.log p + -(Real.log p / Real.log x) by ring,
    Real.exp_add, Real.exp_neg, Real.exp_log hp', one_div]

set_option maxHeartbeats 1000000 in
lemma log_x_pos {x : ℕ} (hx : 2 ≤ x) : 0 < Real.log x :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < x))

set_option maxHeartbeats 1000000 in
lemma log4_div_le {x : ℕ} (hx : 2 ≤ x) : Real.log 4 / Real.log x ≤ 2 := by
  have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [div_le_iff₀ (log_x_pos hx), h4]
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

set_option maxHeartbeats 1000000 in
/-- Head: `∑_{p ≤ x} (1/p - p^{-σ}) ≤ 3`. -/
lemma head_le {x : ℕ} (hx : 2 ≤ x) :
    ∑ p ∈ P x, (1 / (p : ℝ) - (p : ℝ) ^ (-(1 + 1 / Real.log x))) ≤ 3 := by
  have hlx := log_x_pos hx
  have hterm : ∀ p ∈ P x, 1 / (p : ℝ) - (p : ℝ) ^ (-(1 + 1 / Real.log x)) ≤
      (Real.log p / p) / Real.log x := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [rpow_neg_sigma hx hpp.pos]
    have he := Real.add_one_le_exp (-(Real.log p / Real.log x))
    have hp0 : (0 : ℝ) < 1 / (p : ℝ) := by have := hpp.pos; positivity
    calc 1 / (p : ℝ) - 1 / (p : ℝ) * Real.exp (-(Real.log p / Real.log x))
        = 1 / (p : ℝ) * (1 - Real.exp (-(Real.log p / Real.log x))) := by ring
      _ ≤ 1 / (p : ℝ) * (Real.log p / Real.log x) := by gcongr; linarith
      _ = (Real.log p / p) / Real.log x := by ring
  calc _ ≤ ∑ p ∈ P x, (Real.log p / p) / Real.log x := sum_le_sum hterm
    _ = Am x / Real.log x := by rw [← sum_div]; rfl
    _ ≤ (Real.log x + Real.log 4) / Real.log x := by
        gcongr; exact Am_le (by omega)
    _ = 1 + Real.log 4 / Real.log x := by field_simp
    _ ≤ 3 := by linarith [log4_div_le hx]

set_option maxHeartbeats 1000000 in
/-- The prime indicator weight `h n = 1_{n prime} n^{-σ}`. -/
noncomputable def hw (x n : ℕ) : ℝ := if n.Prime then (n : ℝ) ^ (-(1 + 1 / Real.log x)) else 0

set_option maxHeartbeats 1000000 in
lemma hw_nonneg (x n : ℕ) : 0 ≤ hw x n := by unfold hw; split_ifs <;> positivity

set_option maxHeartbeats 1000000 in
/-- One dyadic block (in the exponent): primes in `(x^(2^k), x^(2^(k+1))]`. -/
lemma block_le {x : ℕ} (hx : 2 ≤ x) (k : ℕ) :
    ∑ n ∈ Ioc (x ^ 2 ^ k) (x ^ 2 ^ (k + 1)), hw x n ≤ 4 * (1 / 2 : ℝ) ^ k := by
  have hlx := log_x_pos hx
  set Y := x ^ 2 ^ k with hY
  have hYpos : 0 < Y := by positivity
  have hlogY : Real.log Y = 2 ^ k * Real.log x := by
    rw [hY]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogY1 : Real.log (x ^ 2 ^ (k + 1) : ℕ) = 2 * 2 ^ k * Real.log x := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hlYpos : 0 < Real.log Y := by rw [hlogY]; positivity
  -- pointwise
  have hpt : ∀ n ∈ Ioc Y (x ^ 2 ^ (k + 1)), hw x n ≤
      Real.exp (-(2 ^ k : ℝ)) / Real.log Y * (if n.Prime then Real.log n / n else 0) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    unfold hw
    split_ifs with hp
    · rw [rpow_neg_sigma hx hp.pos]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hp.pos
      have hYn : (Y : ℝ) < n := by exact_mod_cast hn.1
      have hlog : Real.log Y < Real.log n := Real.log_lt_log (by exact_mod_cast hYpos) hYn
      have h1 : Real.exp (-(Real.log n / Real.log x)) ≤ Real.exp (-(2 ^ k : ℝ)) := by
        apply Real.exp_le_exp.mpr
        rw [neg_le_neg_iff, le_div_iff₀ hlx, ← hlogY]; exact hlog.le
      have h2 : 1 / (n : ℝ) ≤ (Real.log n / n) / Real.log Y := by
        rw [div_div, div_le_div_iff₀ hn0 (by positivity)]; nlinarith
      calc 1 / (n : ℝ) * Real.exp (-(Real.log n / Real.log x))
          ≤ (Real.log n / n) / Real.log Y * Real.exp (-(2 ^ k : ℝ)) := by
            apply mul_le_mul h2 h1 (by positivity)
            have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
            positivity
        _ = _ := by ring
    · simp
  have hsumA : ∑ n ∈ Ioc Y (x ^ 2 ^ (k + 1)), (if n.Prime then Real.log n / n else 0) ≤
      Am (x ^ 2 ^ (k + 1)) := by
    unfold Am P
    rw [sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
    · intro n _ _; split_ifs with hp
      · have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        positivity
      · exact le_rfl
  have hAm := Am_le (n := x ^ 2 ^ (k + 1)) (Nat.one_le_iff_ne_zero.mpr (by positivity))
  rw [hlogY1] at hAm
  have he : Real.exp (-(2 ^ k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
    have h1 : Real.exp (-(2 ^ k : ℝ)) ≤ Real.exp (-(k : ℝ)) := by
      apply Real.exp_le_exp.mpr; rw [neg_le_neg_iff]
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
      rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc _ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h3 k
  have hratio : (2 * 2 ^ k * Real.log x + Real.log 4) / Real.log Y ≤ 4 := by
    rw [hlogY, div_le_iff₀ (by positivity)]
    have := log4_div_le hx
    rw [div_le_iff₀ hlx] at this
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  calc _ ≤ ∑ n ∈ Ioc Y (x ^ 2 ^ (k + 1)),
        Real.exp (-(2 ^ k : ℝ)) / Real.log Y * (if n.Prime then Real.log n / n else 0) :=
        sum_le_sum hpt
    _ = Real.exp (-(2 ^ k : ℝ)) / Real.log Y *
        ∑ n ∈ Ioc Y (x ^ 2 ^ (k + 1)), (if n.Prime then Real.log n / n else 0) := by
        rw [mul_sum]
    _ ≤ Real.exp (-(2 ^ k : ℝ)) / Real.log Y * (2 * 2 ^ k * Real.log x + Real.log 4) := by
        gcongr; exact hsumA.trans hAm
    _ = Real.exp (-(2 ^ k : ℝ)) * ((2 * 2 ^ k * Real.log x + Real.log 4) / Real.log Y) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * 4 := by
        apply mul_le_mul he hratio (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
lemma blocks_le {x : ℕ} (hx : 2 ≤ x) (K : ℕ) :
    ∑ n ∈ Ioc x (x ^ 2 ^ K), hw x n ≤ 8 := by
  have key : ∀ K, ∑ n ∈ Ioc x (x ^ 2 ^ K), hw x n ≤ ∑ k ∈ range K, 4 * (1 / 2 : ℝ) ^ k := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have hx0 : 0 < x := by omega
      rw [← sum_Ioc_consecutive (hw x) (Nat.le_self_pow (by positivity) x)
        (Nat.pow_le_pow_right hx0 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))),
        sum_range_succ]
      exact add_le_add ih (block_le hx K)
  calc _ ≤ ∑ k ∈ range K, 4 * (1 / 2 : ℝ) ^ k := key K
    _ = 4 * ∑ k ∈ range K, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ 4 * 2 := by gcongr; exact sum_geometric_two_le K
    _ = 8 := by norm_num

set_option maxHeartbeats 1000000 in
lemma tail_le {x : ℕ} (hx : 2 ≤ x) (N : ℕ) :
    ∑ n ∈ range N, hw x (n + (x + 1)) ≤ 8 := by
  have e : ∑ n ∈ range N, hw x (n + (x + 1)) = ∑ n ∈ Ico (x + 1) (x + 1 + N), hw x n := by
    rw [sum_Ico_eq_sum_range]
    rw [show x + 1 + N - (x + 1) = N by omega]
    apply sum_congr rfl; intro n _; rw [add_comm]
  rw [e]
  set K := x + N + 1
  have hK : x + N ≤ x ^ 2 ^ K := by
    have h1 : K < 2 ^ K := Nat.lt_two_pow_self
    have h2 : 2 ^ K < 2 ^ 2 ^ K := Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    have h3 : 2 ^ 2 ^ K ≤ x ^ 2 ^ K := Nat.pow_le_pow_left hx _
    omega
  calc _ ≤ ∑ n ∈ Ioc x (x ^ 2 ^ K), hw x n := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_Ioc]; omega
        · intro n _ _; exact hw_nonneg x n
    _ ≤ 8 := blocks_le hx K

set_option maxHeartbeats 1000000 in
lemma norm_F_le (χ : DirichletCharacter ℂ m) {σ : ℝ} (n : ℕ) (hn : 0 < n) :
    ‖χ (n : ZMod m) * (n : ℂ) ^ (-(σ : ℂ))‖ ≤ (n : ℝ) ^ (-σ) := by
  rw [norm_mul, norm_natCast_cpow_of_pos hn]
  simp only [neg_re, ofReal_re]
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-σ) := by positivity
  calc _ ≤ 1 * (n : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) h0
    _ = _ := one_mul _

set_option maxHeartbeats 1000000 in
/-- **Part C.** -/
theorem compare_le (χ : DirichletCharacter ℂ m) {x : ℕ} (hx : 2 ≤ x) :
    (∑ p ∈ P x, χ (p : ZMod m) / (p : ℂ)).re ≤
      (∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(((1 + 1 / Real.log x : ℝ)) : ℂ))).re + 11 := by
  set σ : ℝ := 1 + 1 / Real.log x with hσdef
  have hlx := log_x_pos hx
  have hσ : 1 < σ := by rw [hσdef]; have : 0 < 1 / Real.log x := by positivity
                        linarith
  set F : ℕ → ℂ := fun n => if n.Prime then χ (n : ZMod m) * (n : ℂ) ^ (-(σ : ℂ)) else 0 with hF
  have hFz : ∀ p : Nat.Primes, F p = χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) := by
    intro p; simp only [hF, if_pos p.2]
  have hsupp : ∀ n ∉ Set.range (Subtype.val : Nat.Primes → ℕ), F n = 0 := by
    intro n hn
    have : ¬ n.Prime := fun hp => hn ⟨⟨n, hp⟩, rfl⟩
    simp only [hF, if_neg this]
  have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.val_injective
  have hzn : Summable (fun p : Nat.Primes => ‖χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_z_le χ hσ)
      (Nat.Primes.summable_rpow.mpr (by linarith))
  have hFn : Summable (fun n => ‖F n‖) := by
    refine (Function.Injective.summable_iff hinj (f := fun n => ‖F n‖)
      (fun n hn => by simp only [hsupp n hn, norm_zero])).mp ?_
    refine hzn.congr fun p => ?_
    show _ = ‖F (p : ℕ)‖
    rw [hFz]
  have hFs : Summable F := hFn.of_norm
  have htsum : ∑' p : Nat.Primes, χ p * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ∑' n, F n := by
    rw [← Function.Injective.tsum_eq hinj
      (Function.support_subset_iff'.mpr hsupp)]
    exact tsum_congr fun p => (hFz p).symm
  have hsplit := (hFs.sum_add_tsum_nat_add (x + 1)).symm
  have hfin : ∑ i ∈ range (x + 1), F i = ∑ p ∈ P x, χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ)) := by
    unfold P; rw [sum_filter]
  have htail : ‖∑' i, F (i + (x + 1))‖ ≤ 8 := by
    have hs' : Summable (fun i => ‖F (i + (x + 1))‖) := (summable_nat_add_iff (f := fun n => ‖F n‖) (x + 1)).mpr hFn
    refine (norm_tsum_le_tsum_norm hs').trans ?_
    apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
    intro N
    refine le_trans (sum_le_sum fun n _ => ?_) (tail_le hx N)
    unfold hw
    simp only [hF]
    split_ifs with hp
    · exact norm_F_le χ _ hp.pos
    · simp
  have hhead : (∑ p ∈ P x, χ (p : ZMod m) / (p : ℂ)).re ≤
      (∑ p ∈ P x, χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))).re + 3 := by
    have hpt : ∀ p ∈ P x, (χ (p : ZMod m) / (p : ℂ)).re ≤
        (χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))).re + (1 / (p : ℝ) - (p : ℝ) ^ (-σ)) := by
      intro p hp
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hc : (p : ℂ) ^ (-(σ : ℂ)) = (((p : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]; push_cast; rfl
      have hr0 : 0 ≤ 1 / (p : ℝ) - (p : ℝ) ^ (-σ) := by linarith [rpow_neg_le_inv hσ hp1]
      have e : χ (p : ZMod m) / (p : ℂ) = χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ)) +
          χ (p : ZMod m) * (((1 / (p : ℝ) - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
        rw [hc]; push_cast; ring
      rw [e, add_re, Complex.re_mul_ofReal]
      have : (χ (p : ZMod m)).re ≤ 1 :=
        (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one χ _)
      nlinarith
    rw [re_sum, re_sum]
    calc _ ≤ ∑ p ∈ P x, ((χ (p : ZMod m) * (p : ℂ) ^ (-(σ : ℂ))).re +
          (1 / (p : ℝ) - (p : ℝ) ^ (-σ))) := sum_le_sum hpt
      _ = _ + _ := sum_add_distrib
      _ ≤ _ := by gcongr; exact head_le hx
  rw [htsum, hsplit, add_re, hfin]
  have := Complex.re_le_norm (-(∑' i, F (i + (x + 1))))
  rw [neg_re, norm_neg] at this
  linarith

set_option maxHeartbeats 1000000 in
lemma split_P {x1 x2 : ℕ} (h : x1 ≤ x2) (f : ℕ → ℂ) :
    ∑ p ∈ P x2, f p = ∑ p ∈ P x1, f p + ∑ p ∈ (Ioc x1 x2).filter Nat.Prime, f p := by
  have hU : P x2 = P x1 ∪ (Ioc x1 x2).filter Nat.Prime := by
    ext n; simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; by_cases hn : n ≤ x1
      · left; exact ⟨by omega, h2⟩
      · right; exact ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨⟨h1, h1'⟩, h2⟩) <;> exact ⟨by omega, h2⟩
  have hD : Disjoint (P x1) ((Ioc x1 x2).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
  rw [hU, sum_union hD]

set_option maxHeartbeats 1000000 in
/-- **W2.** One-sided bias of a nontrivial character over primes in an interval. -/
theorem W2_iface : ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    ∀ x1 x2 : ℕ, 2 ≤ x1 → x1 ≤ x2 →
    (∑ p ∈ (Finset.Ioc x1 x2).filter Nat.Prime, χ p / (p : ℂ)).re ≤
      Real.log (Real.log m + 2) + Real.log (Real.log x1 + 1) + C := by
  refine ⟨14 + G 2, fun m hm χ hχ x1 x2 hx1 hx12 => ?_⟩
  have : NeZero m := ⟨by omega⟩
  have hx2 : 2 ≤ x2 := le_trans hx1 hx12
  have hlx2 := log_x_pos hx2
  set σ : ℝ := 1 + 1 / Real.log x2 with hσdef
  have hσ : 1 < σ := by rw [hσdef]; have : 0 < 1 / Real.log x2 := by positivity
                        linarith
  have h1 := compare_le χ hx2
  have h2 := re_tsum_le χ hσ
  have h3 := norm_L_le hχ hσ
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have h4 : Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ ≤ Real.log (Real.log m + 2) + 1 := by
    have hA : Real.log (Real.log m + 3) ≤ Real.log (Real.log m + 2) + 1 := by
      have e : Real.log (2 * (Real.log m + 2)) = Real.log 2 + Real.log (Real.log m + 2) :=
        Real.log_mul (by norm_num) (by linarith)
      have hle : Real.log (Real.log m + 3) ≤ Real.log (2 * (Real.log m + 2)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases (norm_nonneg (LSeries (fun n : ℕ => χ n) (σ : ℂ))).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]
      have : 0 ≤ Real.log (Real.log m + 2) := Real.log_nonneg (by linarith)
      linarith
    · exact (Real.log_le_log h0 h3).trans hA
  have hsp := split_P hx12 (fun p => χ (p : ZMod m) / (p : ℂ))
  have h5 : -(∑ p ∈ P x1, χ (p : ZMod m) / (p : ℂ)).re ≤ S x1 := by
    rw [re_sum, ← sum_neg_distrib]; unfold S
    apply sum_le_sum; intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hn : ‖χ (p : ZMod m) / (p : ℂ)‖ ≤ 1 / (p : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) hp0.le
    have := Complex.re_le_norm (-(χ (p : ZMod m) / (p : ℂ)))
    rw [neg_re, norm_neg] at this
    linarith
  have h6 := S_le_loglog hx1
  have hlx1 := log_x_pos hx1
  have h7 : Real.log (Real.log x1) ≤ Real.log (Real.log x1 + 1) :=
    Real.log_le_log hlx1 (by linarith)
  have hsplit_re : (∑ p ∈ (Ioc x1 x2).filter Nat.Prime, χ (p : ZMod m) / (p : ℂ)).re =
      (∑ p ∈ P x2, χ (p : ZMod m) / (p : ℂ)).re - (∑ p ∈ P x1, χ (p : ZMod m) / (p : ℂ)).re := by
    rw [hsp, add_re]; ring
  rw [hsplit_re]
  linarith

end OMA.E697ii.W2

end

section

/-!
# Erdős 697 parts.ii — combinatorial core (second moment for subset products)

`g : Fin k → G` is a random tuple of independent elements of a finite commutative group `G`,
coordinate `i` having law `μ i` with `(1 - η)/|G| ≤ μ i a ≤ (1 + η)/|G|`.
`cnt g` = number of nonempty `T ⊆ Fin k` with `∏_{i ∈ T} g i = 1`.

Main result `core`: `P(cnt = 0) ≤ |G| / ((2^k - 1)(1 - η)) + (1 + η)^2/(1 - η)^2 - 1`.

Proof: the events `A_T = {∏_T g = 1}` are pairwise independent up to `(1 ± η)`:
for `T ≠ T'` pick `i ∈ T Δ T'` and resample coordinate `i`. Then Chebyshev.
-/

open Finset

namespace OMA.E697ii

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1000000 in
/-- weight of an outcome -/
def wt {k : ℕ} (μ : Fin k → G → ℝ) (g : Fin k → G) : ℝ := ∏ i, μ i (g i)

set_option maxHeartbeats 1000000 in
/-- indicator of `∏_{i ∈ T} g i = 1` -/
def ind {k : ℕ} (T : Finset (Fin k)) (g : Fin k → G) : ℝ := if ∏ i ∈ T, g i = 1 then 1 else 0

set_option maxHeartbeats 1000000 in
/-- the nonempty index sets -/
def NE (k : ℕ) : Finset (Finset (Fin k)) := (univ : Finset (Finset (Fin k))).filter (·.Nonempty)

set_option maxHeartbeats 1000000 in
/-- number of nonempty `T` with product `1` -/
noncomputable def cnt {k : ℕ} (g : Fin k → G) : ℝ := ∑ T ∈ NE k, ind T g

set_option maxHeartbeats 1000000 in
lemma ind_nonneg {k : ℕ} (T : Finset (Fin k)) (g : Fin k → G) : 0 ≤ ind T g := by
  unfold ind; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
lemma ind_le_one {k : ℕ} (T : Finset (Fin k)) (g : Fin k → G) : ind T g ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

set_option maxHeartbeats 1000000 in
lemma wt_nonneg {k : ℕ} {μ : Fin k → G → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (g : Fin k → G) :
    0 ≤ wt μ g := Finset.prod_nonneg fun i _ => h0 i (g i)

set_option maxHeartbeats 1000000 in
lemma sum_wt {k : ℕ} {μ : Fin k → G → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) : ∑ g, wt μ g = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset G)) μ).symm
  simp only [Fintype.piFinset_univ] at this
  unfold wt; rw [this]; simp [h1]

set_option maxHeartbeats 1000000 in
/-- split off coordinate `p` -/
lemma split {n : ℕ} (μ : Fin (n + 1) → G → ℝ) (p : Fin (n + 1)) (H : (Fin (n + 1) → G) → ℝ) :
    ∑ g, wt μ g * H g =
      ∑ r : Fin n → G, (∏ j, μ (p.succAbove j) (r j)) *
        ∑ x, μ p x * H (Fin.insertNth p x r) := by
  rw [← (Fin.insertNthEquiv (fun _ => G) p).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change wt μ (Fin.insertNth p x r) * H (Fin.insertNth p x r) = _
  simp only [wt]
  rw [Fin.prod_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

set_option maxHeartbeats 1000000 in
/-- resampling one coordinate: if `F ≥ 0` and `c` do not depend on coordinate `p`, then
`E[F · 1{g p = c g}]` lies within `(1 ± η)/|G|` times `E[F]`. -/
lemma coord {n : ℕ} {μ : Fin (n + 1) → G → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    {lo hi : ℝ} (hlo : ∀ i a, lo ≤ μ i a) (hhi : ∀ i a, μ i a ≤ hi) (p : Fin (n + 1))
    (F : (Fin (n + 1) → G) → ℝ) (hF0 : ∀ g, 0 ≤ F g) (c : (Fin (n + 1) → G) → G)
    (hF : ∀ g x, F (Function.update g p x) = F g) (hc : ∀ g x, c (Function.update g p x) = c g) :
    lo * ∑ g, wt μ g * F g ≤ ∑ g, wt μ g * (F g * if g p = c g then 1 else 0) ∧
    ∑ g, wt μ g * (F g * if g p = c g then 1 else 0) ≤ hi * ∑ g, wt μ g * F g := by
  have hFi : ∀ (x : G) (r : Fin n → G), F (Fin.insertNth p x r) = F (Fin.insertNth p 1 r) := by
    intro x r; rw [← Fin.update_insertNth (α := fun _ => G) p 1 x r, hF]
  have hci : ∀ (x : G) (r : Fin n → G), c (Fin.insertNth p x r) = c (Fin.insertNth p 1 r) := by
    intro x r; rw [← Fin.update_insertNth (α := fun _ => G) p 1 x r, hc]
  have e1 : ∀ r : Fin n → G, ∑ x, μ p x * (F (Fin.insertNth p x r) *
      if (Fin.insertNth p x r : Fin (n+1) → G) p = c (Fin.insertNth p x r) then 1 else 0) =
      F (Fin.insertNth p 1 r) * μ p (c (Fin.insertNth p 1 r)) := by
    intro r
    simp only [Fin.insertNth_apply_same, hFi _ r, hci _ r]
    rw [Finset.sum_eq_single (c (Fin.insertNth p 1 r))]
    · simp; ring
    · intro b _ hb; simp [hb]
    · simp
  have e2 : ∀ r : Fin n → G, ∑ x, μ p x * F (Fin.insertNth p x r) = F (Fin.insertNth p 1 r) := by
    intro r; simp only [hFi _ r]; rw [← Finset.sum_mul, h1, one_mul]
  rw [split μ p, split μ p]
  simp only [e1, e2]
  have hW : ∀ r : Fin n → G, 0 ≤ ∏ j, μ (p.succAbove j) (r j) :=
    fun r => Finset.prod_nonneg fun j _ => h0 _ _
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (hlo p (c (Fin.insertNth p 1 r)))
      (mul_nonneg (hW r) (hF0 (Fin.insertNth p 1 r)))
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have := mul_le_mul_of_nonneg_left (hhi p (c (Fin.insertNth p 1 r)))
      (mul_nonneg (hW r) (hF0 (Fin.insertNth p 1 r)))
    nlinarith

set_option maxHeartbeats 1000000 in
/-- `ind T` as a condition on one coordinate `i ∈ T`. -/
lemma ind_eq {k : ℕ} {T : Finset (Fin k)} {i : Fin k} (hi : i ∈ T) (g : Fin k → G) :
    ind T g = if g i = (∏ j ∈ T.erase i, g j)⁻¹ then 1 else 0 := by
  unfold ind
  rw [← Finset.mul_prod_erase T g hi]
  congr 1
  apply propext
  constructor
  · intro h; exact eq_inv_of_mul_eq_one_left h
  · intro h; rw [h, inv_mul_cancel]

set_option maxHeartbeats 1000000 in
lemma prod_update_erase {k : ℕ} (T : Finset (Fin k)) (i : Fin k) (g : Fin k → G) (x : G) :
    ∏ j ∈ T.erase i, Function.update g i x j = ∏ j ∈ T.erase i, g j :=
  Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _

set_option maxHeartbeats 1000000 in
lemma ind_update {k : ℕ} {T : Finset (Fin k)} {i : Fin k} (hi : i ∉ T) (g : Fin k → G) (x : G) :
    ind T (Function.update g i x) = ind T g := by
  unfold ind
  rw [Finset.prod_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) x g]

variable {k : ℕ} {μ : Fin k → G → ℝ}

set_option maxHeartbeats 1000000 in
/-- one event: `E[ind T] ∈ [lo, hi]` for nonempty `T`. -/
lemma E_ind (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) {lo hi : ℝ}
    (hlo : ∀ i a, lo ≤ μ i a) (hhi : ∀ i a, μ i a ≤ hi) {T : Finset (Fin k)} (hT : T.Nonempty) :
    lo ≤ ∑ g, wt μ g * ind T g ∧ ∑ g, wt μ g * ind T g ≤ hi := by
  obtain ⟨i, hi⟩ := hT
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.2; omega⟩
  have := coord h0 h1 hlo hhi i (fun _ => 1) (fun _ => zero_le_one)
    (fun g => (∏ j ∈ T.erase i, g j)⁻¹) (fun _ _ => rfl)
    (fun g x => by simp only [prod_update_erase])
  simp only [mul_one, sum_wt h1, one_mul] at this
  simp only [ind_eq hi]
  exact this

set_option maxHeartbeats 1000000 in
/-- two different events: `E[ind T · ind T'] ≤ hi²`. -/
lemma E_ind2 (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) {lo hi : ℝ}
    (hlo : ∀ i a, lo ≤ μ i a) (hhi : ∀ i a, μ i a ≤ hi)
    {T T' : Finset (Fin k)} (hT : T.Nonempty) (hT' : T'.Nonempty) (hne : T ≠ T') :
    ∑ g, wt μ g * (ind T g * ind T' g) ≤ hi * hi := by
  -- WLOG there is `i ∈ T' \ T`
  have key : ∀ {A B : Finset (Fin k)}, A.Nonempty → ∀ i, i ∈ B → i ∉ A →
      ∑ g, wt μ g * (ind A g * ind B g) ≤ hi * hi := by
    intro A B hA i hiB hiA
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := i.2; omega⟩
    have := (coord h0 h1 hlo hhi i (ind A) (ind_nonneg A)
      (fun g => (∏ j ∈ B.erase i, g j)⁻¹) (fun g x => ind_update hiA g x)
      (fun g x => by simp only [prod_update_erase])).2
    simp only [← ind_eq hiB] at this
    have hA' := (E_ind h0 h1 hlo hhi hA).2
    have hhi0 : 0 ≤ hi := (h0 i 1).trans (hhi i 1)
    calc _ ≤ hi * ∑ g, wt μ g * ind A g := this
      _ ≤ hi * hi := mul_le_mul_of_nonneg_left hA' hhi0
  by_cases h : T' ⊆ T
  · have : ¬ T ⊆ T' := fun h' => hne (subset_antisymm h' h)
    obtain ⟨i, hiT, hiT'⟩ := Finset.not_subset.mp this
    have := key hT' i hiT hiT'
    simpa [mul_comm] using this
  · obtain ⟨i, hiT', hiT⟩ := Finset.not_subset.mp h
    exact key hT i hiT' hiT

set_option maxHeartbeats 1000000 in
lemma card_NE : ((NE k).card : ℝ) = 2 ^ k - 1 := by
  have h : NE k = (univ : Finset (Finset (Fin k))).erase ∅ := by
    ext T; simp [NE, Finset.nonempty_iff_ne_empty]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  push_cast [this]; ring

set_option maxHeartbeats 1000000 in
/-- **Core lemma.** -/
theorem core (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) {η : ℝ} (hη : η < 1)
    (hlo : ∀ i a, (1 - η) / Fintype.card G ≤ μ i a) (hhi : ∀ i a, μ i a ≤ (1 + η) / Fintype.card G)
    (hk : 1 ≤ k) :
    ∑ g with cnt g = 0, wt μ g ≤
      Fintype.card G / ((2 ^ k - 1) * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1 := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := by rw [hq]; exact_mod_cast Fintype.card_pos
  set M : ℝ := 2 ^ k - 1 with hM
  have hM1 : 1 ≤ M := by
    rw [hM]; have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  set lo := (1 - η) / q
  set hi := (1 + η) / q
  have hlo0 : 0 < lo := div_pos (by linarith) hq0
  set E := ∑ g, wt μ g * cnt g with hE
  -- first moment
  have hE_eq : E = ∑ T ∈ NE k, ∑ g, wt μ g * ind T g := by
    rw [hE]; unfold cnt; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  have hNEne : ∀ T ∈ NE k, T.Nonempty := fun T hT => (Finset.mem_filter.mp hT).2
  have hElo : M * lo ≤ E := by
    rw [hE_eq]
    have := Finset.sum_le_sum fun T hT => (E_ind h0 h1 hlo hhi (hNEne T hT)).1
    rw [Finset.sum_const, nsmul_eq_mul, card_NE, ← hM] at this
    exact this
  have hEpos : 0 < E := lt_of_lt_of_le (mul_pos (by linarith) hlo0) hElo
  -- second moment
  have hS2 : ∑ g, wt μ g * cnt g ^ 2 ≤ E + M * M * (hi * hi) := by
    have : ∀ g : Fin k → G, cnt g ^ 2 = ∑ T ∈ NE k, ∑ T' ∈ NE k, ind T g * ind T' g := by
      intro g; unfold cnt; rw [sq, Finset.sum_mul_sum]
    simp_rw [this, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsplit : ∀ T ∈ NE k, ∑ g, ∑ T' ∈ NE k, wt μ g * (ind T g * ind T' g) =
        ∑ g, wt μ g * ind T g + ∑ T' ∈ (NE k).erase T, ∑ g, wt μ g * (ind T g * ind T' g) := by
      intro T hT
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hT]
      congr 1
      refine Finset.sum_congr rfl fun g _ => ?_
      unfold ind; split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← hE_eq]
    gcongr
    calc ∑ T ∈ NE k, ∑ T' ∈ (NE k).erase T, ∑ g, wt μ g * (ind T g * ind T' g)
        ≤ ∑ T ∈ NE k, ∑ T' ∈ (NE k).erase T, hi * hi := by
          refine Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun T' hT' => ?_
          exact E_ind2 h0 h1 hlo hhi (hNEne T hT) (hNEne T' (Finset.mem_of_mem_erase hT'))
            (Finset.ne_of_mem_erase hT').symm
      _ ≤ ∑ T ∈ NE k, ∑ T' ∈ NE k, hi * hi := by
          refine Finset.sum_le_sum fun T _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset _ _) fun _ _ _ => mul_self_nonneg hi
      _ = M * M * (hi * hi) := by
          simp only [Finset.sum_const, nsmul_eq_mul, card_NE, ← hM]; ring
  -- Chebyshev: P(cnt = 0) E² ≤ Var
  have hcheb : (∑ g with cnt g = 0, wt μ g) * E ^ 2 ≤ ∑ g, wt μ g * (cnt g - E) ^ 2 := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    split_ifs with h
    · rw [h]; nlinarith [wt_nonneg h0 g]
    · rw [zero_mul]; exact mul_nonneg (wt_nonneg h0 g) (sq_nonneg _)
  have hvar : ∑ g, wt μ g * (cnt g - E) ^ 2 = ∑ g, wt μ g * cnt g ^ 2 - E ^ 2 := by
    have : ∀ g, wt μ g * (cnt g - E) ^ 2 =
        wt μ g * cnt g ^ 2 - 2 * E * (wt μ g * cnt g) + E ^ 2 * wt μ g := fun g => by ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_wt h1,
      ← hE]
    ring
  have hP : ∑ g with cnt g = 0, wt μ g ≤ (E + M * M * (hi * hi)) / E ^ 2 - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    nlinarith [hcheb, hvar, hS2]
  have h1E : 1 / E ≤ q / (M * (1 - η)) := by
    rw [div_le_div_iff₀ hEpos (mul_pos (by linarith) (by linarith))]
    have : M * lo * q = M * (1 - η) := by simp only [lo]; field_simp
    nlinarith
  have h2E : M * M * (hi * hi) / E ^ 2 ≤ (1 + η) ^ 2 / (1 - η) ^ 2 := by
    have hEsq : (M * lo) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hElo 2
    calc M * M * (hi * hi) / E ^ 2 ≤ M * M * (hi * hi) / (M * lo) ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_self_nonneg M) (mul_self_nonneg hi))
            (pow_pos (mul_pos (by linarith) hlo0) 2) hEsq
      _ = (1 + η) ^ 2 / (1 - η) ^ 2 := by
          simp only [hi, lo]; field_simp
  calc ∑ g with cnt g = 0, wt μ g ≤ (E + M * M * (hi * hi)) / E ^ 2 - 1 := hP
    _ = 1 / E + M * M * (hi * hi) / E ^ 2 - 1 := by field_simp
    _ ≤ q / (M * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1 := by linarith

/-! ### Core lemma for an arbitrary finite index type -/

section general
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
/-- number of nonempty `T ⊆ ι` with `∏_T g = 1` -/
noncomputable def cntI (g : ι → G) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset ι)).filter (·.Nonempty), if ∏ i ∈ T, g i = 1 then 1 else 0

set_option maxHeartbeats 1000000 in
lemma cntI_transport (e : ι ≃ Fin k) (g : ι → G) : cntI g = cnt (fun j => g (e.symm j)) := by
  unfold cntI cnt NE ind
  refine Finset.sum_nbij' (fun T => T.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    (by simp) (by simp) (fun T _ => by ext; simp) (fun T _ => by ext; simp) ?_
  intro T _
  simp [Finset.prod_map]

set_option maxHeartbeats 1000000 in
theorem core_fintype {μ : ι → G → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1) {η : ℝ}
    (hη : η < 1) (hlo : ∀ i a, (1 - η) / Fintype.card G ≤ μ i a)
    (hhi : ∀ i a, μ i a ≤ (1 + η) / Fintype.card G) (hk : 1 ≤ Fintype.card ι) :
    ∑ g with cntI g = 0, ∏ i, μ i (g i) ≤
      Fintype.card G / ((2 ^ Fintype.card ι - 1) * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1 := by
  set e := Fintype.equivFin ι
  set μ' : Fin (Fintype.card ι) → G → ℝ := fun j => μ (e.symm j)
  have := core (μ := μ') (fun i a => h0 _ a) (fun i => h1 _) hη (fun i a => hlo _ a)
    (fun i a => hhi _ a) hk
  refine le_trans (le_of_eq ?_) this
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl G)) _ _ fun g => ?_
  have hc : cntI g = cnt ((e.arrowCongr (Equiv.refl G)) g) := by
    rw [cntI_transport e g]; rfl
  have hw : ∏ i, μ i (g i) = wt μ' ((e.arrowCongr (Equiv.refl G)) g) := by
    unfold wt; rw [← e.symm.prod_comp]; rfl
  rw [hc, hw]

end general

end OMA.E697ii

end

namespace OMA.E697ii
open Finset Real

/-!
# Erdős 697 parts.ii — the independent-primes (Bernoulli) model and its tail bounds

`U ⊆ R` random, each `p ∈ R` included independently with probability `q p`:
`bw R q U = ∏_{p ∈ U} q p * ∏_{p ∈ R \ U} (1 - q p)`.

* `sum_bw`            : total mass `1`.
* `sum_bw_pow`        : `E z^{|U|} = ∏ (1 + (z - 1) q p) ≤ exp ((z - 1) Σ q)`.
* `tail_le`, `tail_ge`: Rankin tails `P(|U| ≤ K) ≤ z^{-K} e^{(z-1)S}` (`0 < z ≤ 1`),
                        `P(|U| ≥ K) ≤ z^{-K} e^{(z-1)S}` (`1 ≤ z`).
* `sum_bw_avoid`      : `P(U ∩ A = ∅) = ∏_{p ∈ A} (1 - q p)`.
* `pair_le`, `collide_le` : `P(|U ∩ B| ≥ 2) ≤ (Σ_{p ∈ B} q p)^2`.
-/



variable {α : Type*} [DecidableEq α]

set_option maxHeartbeats 1000000 in
/-- Bernoulli weight of `U ⊆ R`. -/
def bw (R : Finset α) (q : α → ℝ) (U : Finset α) : ℝ :=
  (∏ p ∈ U, q p) * ∏ p ∈ R \ U, (1 - q p)

set_option maxHeartbeats 1000000 in
lemma bw_nonneg {R : Finset α} {q : α → ℝ} (h0 : ∀ p, 0 ≤ q p) (h1 : ∀ p, q p ≤ 1) (U : Finset α) :
    0 ≤ bw R q U :=
  mul_nonneg (prod_nonneg fun p _ => h0 p) (prod_nonneg fun p _ => by linarith [h1 p])

set_option maxHeartbeats 1000000 in
/-- generating function with per-element weights `x`. -/
lemma sum_bw_mul (R : Finset α) (q x : α → ℝ) :
    ∑ U ∈ R.powerset, bw R q U * ∏ p ∈ U, x p = ∏ p ∈ R, (q p * x p + (1 - q p)) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold bw; rw [Finset.prod_mul_distrib]; ring

set_option maxHeartbeats 1000000 in
lemma sum_bw (R : Finset α) (q : α → ℝ) : ∑ U ∈ R.powerset, bw R q U = 1 := by
  have := sum_bw_mul R q (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [this]; simp

set_option maxHeartbeats 1000000 in
lemma sum_bw_pow (R : Finset α) {q : α → ℝ} (h0 : ∀ p, 0 ≤ q p) (h1 : ∀ p, q p ≤ 1) {z : ℝ}
    (hz : 0 ≤ z) :
    ∑ U ∈ R.powerset, bw R q U * z ^ U.card ≤ exp ((z - 1) * ∑ p ∈ R, q p) := by
  have := sum_bw_mul R q (fun _ => z)
  simp only [Finset.prod_const] at this
  rw [this, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun p _ => ?_) (fun p _ => ?_)
  · nlinarith [h0 p, h1 p]
  · have := Real.add_one_le_exp ((z - 1) * q p); linarith

set_option maxHeartbeats 1000000 in
/-- lower tail (Rankin with `0 < z ≤ 1`). -/
lemma tail_le (R : Finset α) {q : α → ℝ} (h0 : ∀ p, 0 ≤ q p) (h1 : ∀ p, q p ≤ 1) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z ≤ 1) (K : ℕ) :
    ∑ U ∈ R.powerset with U.card ≤ K, bw R q U ≤ exp ((z - 1) * ∑ p ∈ R, q p) / z ^ K := by
  rw [le_div_iff₀ (pow_pos hz0 K), Finset.sum_mul]
  refine le_trans ?_ (sum_bw_pow R h0 h1 hz0.le)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun U _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz1 h) (bw_nonneg h0 h1 U)
  · exact mul_nonneg (bw_nonneg h0 h1 U) (pow_nonneg hz0.le _)

set_option maxHeartbeats 1000000 in
/-- upper tail (Rankin with `1 ≤ z`). -/
lemma tail_ge (R : Finset α) {q : α → ℝ} (h0 : ∀ p, 0 ≤ q p) (h1 : ∀ p, q p ≤ 1) {z : ℝ}
    (hz1 : 1 ≤ z) (K : ℕ) :
    ∑ U ∈ R.powerset with K ≤ U.card, bw R q U ≤ exp ((z - 1) * ∑ p ∈ R, q p) / z ^ K := by
  have hz0 : 0 < z := by linarith
  rw [le_div_iff₀ (pow_pos hz0 K), Finset.sum_mul]
  refine le_trans ?_ (sum_bw_pow R h0 h1 hz0.le)
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun U _ => ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 h) (bw_nonneg h0 h1 U)
  · exact mul_nonneg (bw_nonneg h0 h1 U) (pow_nonneg hz0.le _)

set_option maxHeartbeats 1000000 in
/-- `P(U ∩ A = ∅) = ∏_{p ∈ A} (1 - q p)` for `A ⊆ R`. -/
lemma sum_bw_avoid (R : Finset α) (q : α → ℝ) {A : Finset α} (hA : A ⊆ R) :
    ∑ U ∈ R.powerset with Disjoint U A, bw R q U = ∏ p ∈ A, (1 - q p) := by
  have := sum_bw_mul R q (fun p => if p ∈ A then 0 else 1)
  have hx : ∀ U : Finset α, (∏ p ∈ U, (if p ∈ A then (0:ℝ) else 1)) =
      if Disjoint U A then 1 else 0 := by
    intro U
    split_ifs with h
    · exact Finset.prod_eq_one fun p hp => by
        rw [if_neg (Finset.disjoint_left.mp h hp)]
    · obtain ⟨p, hpU, hpA⟩ := Finset.not_disjoint_iff.mp h
      exact Finset.prod_eq_zero hpU (by rw [if_pos hpA])
  simp only [hx, mul_ite, mul_one, mul_zero] at this
  rw [← Finset.sum_filter] at this
  rw [this]
  rw [← Finset.prod_sdiff hA]
  rw [Finset.prod_eq_one (fun p hp => by simp [(Finset.mem_sdiff.mp hp).2]), one_mul]
  exact Finset.prod_congr rfl fun p hp => by simp [hp]

set_option maxHeartbeats 1000000 in
/-- `P(p ∈ U ∧ p' ∈ U) = q p * q p'` for distinct `p, p' ∈ R`. -/
lemma pair_eq (R : Finset α) (q : α → ℝ) {p p' : α} (hp : p ∈ R) (hp' : p' ∈ R) (hne : p ≠ p') :
    ∑ U ∈ R.powerset with (p ∈ U ∧ p' ∈ U), bw R q U = q p * q p' := by
  have h := fun A (hA : A ⊆ R) => sum_bw_avoid R q hA
  have hp1 : ({p} : Finset α) ⊆ R := by simp [hp]
  have hp2 : ({p'} : Finset α) ⊆ R := by simp [hp']
  have hp12 : ({p, p'} : Finset α) ⊆ R := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have a1 := h _ hp1; have a2 := h _ hp2; have a12 := h _ hp12
  have tot := sum_bw R q
  simp only [Finset.disjoint_singleton_right, Finset.prod_singleton] at a1 a2
  rw [Finset.prod_pair hne] at a12
  have hd : ∀ U : Finset α, Disjoint U {p, p'} ↔ p ∉ U ∧ p' ∉ U := by
    intro U; constructor
    · intro hU; exact ⟨fun h' => Finset.disjoint_left.mp hU h' (by simp),
        fun h' => Finset.disjoint_left.mp hU h' (by simp)⟩
    · rintro ⟨h1, h2⟩; rw [Finset.disjoint_right]; intro x hx; simp at hx
      rcases hx with rfl | rfl <;> assumption
  simp only [hd] at a12
  -- inclusion–exclusion on indicators
  have key : ∀ U : Finset α,
      (if p ∈ U ∧ p' ∈ U then bw R q U else 0) =
        bw R q U - (if p ∉ U then bw R q U else 0) - (if p' ∉ U then bw R q U else 0)
          + (if p ∉ U ∧ p' ∉ U then bw R q U else 0) := by
    intro U; by_cases h1 : p ∈ U <;> by_cases h2 : p' ∈ U <;> simp [h1, h2]
  rw [Finset.sum_filter, Finset.sum_congr rfl fun U _ => key U]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_filter]
  rw [tot, a1, a2, a12]; ring

set_option maxHeartbeats 1000000 in
/-- `P(|U ∩ B| ≥ 2) ≤ (Σ_{p ∈ B} q p)^2` for `B ⊆ R`. -/
lemma collide_le (R : Finset α) {q : α → ℝ} (h0 : ∀ p, 0 ≤ q p) (h1 : ∀ p, q p ≤ 1)
    {B : Finset α} (hB : B ⊆ R) :
    ∑ U ∈ R.powerset with 2 ≤ (U ∩ B).card, bw R q U ≤ (∑ p ∈ B, q p) ^ 2 := by
  -- indicator ≤ number of ordered pairs of distinct elements of U ∩ B
  have hind : ∀ U : Finset α, (if 2 ≤ (U ∩ B).card then bw R q U else 0) ≤
      ∑ p ∈ B, ∑ p' ∈ B.erase p, (if p ∈ U ∧ p' ∈ U then bw R q U else 0) := by
    intro U
    split_ifs with h
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (U ∩ B).card)
      rw [Finset.mem_inter] at ha hb
      have hle : (if a ∈ U ∧ b ∈ U then bw R q U else 0) ≤
          ∑ p' ∈ B.erase a, (if a ∈ U ∧ p' ∈ U then bw R q U else 0) :=
        Finset.single_le_sum (f := fun p' => if a ∈ U ∧ p' ∈ U then bw R q U else 0)
          (fun x _ => by split_ifs <;> [exact bw_nonneg h0 h1 U; exact le_rfl])
          (Finset.mem_erase.mpr ⟨fun h' => hab h'.symm, hb.2⟩)
      rw [if_pos ⟨ha.1, hb.1⟩] at hle
      refine le_trans hle ?_
      exact Finset.single_le_sum (f := fun p => ∑ p' ∈ B.erase p,
          (if p ∈ U ∧ p' ∈ U then bw R q U else 0))
        (fun x _ => Finset.sum_nonneg fun y _ => by
          split_ifs <;> [exact bw_nonneg h0 h1 U; exact le_rfl]) ha.2
    · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
        split_ifs <;> [exact bw_nonneg h0 h1 U; exact le_rfl]
  rw [Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun U _ => hind U) ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := R.powerset)]
  have : ∀ p ∈ B, ∑ p' ∈ B.erase p, ∑ U ∈ R.powerset,
      (if p ∈ U ∧ p' ∈ U then bw R q U else 0) = ∑ p' ∈ B.erase p, q p * q p' := by
    intro p hp
    refine Finset.sum_congr rfl fun p' hp' => ?_
    rw [← Finset.sum_filter]
    exact pair_eq R q (hB hp) (hB (Finset.mem_of_mem_erase hp'))
      (Finset.ne_of_mem_erase hp').symm
  rw [Finset.sum_congr rfl this, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset _ _) fun _ _ _ => mul_nonneg (h0 _) (h0 _)

end OMA.E697ii

section

/-!
# Erdős 697 parts.ii — conditioning on the hit pattern (block model → core lemma)

Block model: independent coordinates `x j : Option P` (`j : ι`, the blocks) with laws `a j`;
`none` = "no prime of `n` in block `j`", `some p` = the chosen prime of block `j`.
`supp x` = hit blocks; `cntS x` = number of nonempty `T ⊆ supp x` with `∏_{j ∈ T} r (x j) = 1`.

`cond_core`: if each block's conditional residue law is `(1 ± η)`-uniform on `G`, then
`P(|supp x| ≥ k0 ∧ cntS x = 0) ≤ |G|/((2^k0 - 1)(1 - η)) + (1+η)^2/(1-η)^2 - 1`.

Proof: split by `S = supp x`; given `S` the chosen primes are independent (`sum_supp`), push them
forward to residues (`push`), normalise, and apply `core_fintype` on the index type `↥S`.
(Needs `Core.lean` in front.)
-/

open Finset

namespace OMA.E697ii

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Inhabited P]

set_option maxHeartbeats 1000000 in
/-- hit blocks -/
def supp (x : ι → Option P) : Finset ι := univ.filter fun j => (x j).isSome

set_option maxHeartbeats 1000000 in
/-- the outcome with support `S` and choices `y` -/
def ext (S : Finset ι) (y : S → P) : ι → Option P :=
  fun j => if h : j ∈ S then some (y ⟨j, h⟩) else none

set_option maxHeartbeats 1000000 in
lemma supp_ext (S : Finset ι) (y : S → P) : supp (ext S y) = S := by
  ext j; by_cases h : j ∈ S <;> simp [supp, ext, h]

set_option maxHeartbeats 1000000 in
/-- residue of block `j` (`1` if not hit) -/
def gv (r : P → G) (x : ι → Option P) (j : ι) : G := (x j).elim 1 r

set_option maxHeartbeats 1000000 in
/-- number of nonempty `T ⊆ supp x` with product of residues `1` -/
noncomputable def cntS (r : P → G) (x : ι → Option P) : ℝ :=
  ∑ T ∈ (supp x).powerset.filter (·.Nonempty), if ∏ j ∈ T, gv r x j = 1 then 1 else 0

set_option maxHeartbeats 1000000 in
lemma sum_supp (S : Finset ι) (a : ι → Option P → ℝ) (H : (ι → Option P) → ℝ) :
    ∑ x with supp x = S, (∏ j, a j (x j)) * H x =
      (∏ j ∈ univ \ S, a j none) * ∑ y : S → P, (∏ s : S, a s (some (y s))) * H (ext S y) := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij' (fun y => ext S y) (fun x s => (x s).getD default) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp [supp_ext]
  · intro x _; simp
  · intro y _; funext s; simp [ext, s.2]
  · intro x hx
    have hs := (Finset.mem_filter.mp hx).2
    funext j
    by_cases h : j ∈ S
    · have : (x j).isSome := by
        have : j ∈ supp x := hs ▸ h
        simpa [supp] using this
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
      simp [ext, h, hp]
    · have : (x j).isSome = false := by
        have : j ∉ supp x := hs ▸ h
        simpa [supp] using this
      simp only [ext, h, dite_false]
      exact (Option.not_isSome_iff_eq_none.mp (by simp [this])).symm
  · intro y _
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have e1 : ∏ j ∈ univ \ S, a j (ext S y j) = ∏ j ∈ univ \ S, a j none :=
      Finset.prod_congr rfl fun j hj => by simp [ext, (Finset.mem_sdiff.mp hj).2]
    have e2 : ∏ j ∈ S, a j (ext S y j) = ∏ s : S, a s (some (y s)) := by
      rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun s _ => by simp [ext, s.2]
    rw [e1, e2]; ring

set_option maxHeartbeats 1000000 in
/-- push the chosen primes forward to residues -/
lemma push (S : Finset ι) (r : P → G) (b : S → P → ℝ) (Φ : (S → G) → ℝ) :
    ∑ y : S → P, (∏ s, b s (y s)) * Φ (fun s => r (y s)) =
      ∑ g : S → G, (∏ s, ∑ p ∈ univ.filter (fun p => r p = g s), b s p) * Φ g := by
  rw [← Finset.sum_fiberwise (s := univ) (g := fun y : S → P => fun s => r (y s))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hfib : (univ.filter fun y : S → P => (fun s => r (y s)) = g) =
      Fintype.piFinset fun s => univ.filter fun p => r p = g s := by
    ext y; simp [funext_iff, Fintype.mem_piFinset]
  rw [Finset.prod_univ_sum, ← hfib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

set_option maxHeartbeats 1000000 in
lemma cntS_ext (S : Finset ι) (r : P → G) (y : S → P) :
    cntS r (ext S y) = cntI (fun s : S => r (y s)) := by
  unfold cntS cntI
  rw [supp_ext]
  symm
  refine Finset.sum_nbij' (fun T => T.map (Function.Embedding.subtype _))
    (fun T => T.subtype (· ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun j hj => ?_, by simpa using hT⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_map.mp hj; exact s.2
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨j, hj⟩ := hT.2
    exact ⟨⟨j, hT.1 hj⟩, by simp [hj]⟩
  · intro T _; ext s; simp
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    ext j; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact hs
    · intro hj; exact ⟨⟨j, hT.1 hj⟩, hj, rfl⟩
  · intro T _
    rw [Finset.prod_map]
    simp [gv, ext]

variable {r : P → G} {a : ι → Option P → ℝ}

set_option maxHeartbeats 1000000 in
theorem cond_core (ha0 : ∀ j x, 0 ≤ a j x) (ha1 : ∀ j, ∑ x, a j x = 1)
    (hpr : ∀ j, 0 < ∑ p, a j (some p)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (hlo : ∀ j g, (1 - η) / Fintype.card G * ∑ p, a j (some p) ≤
      ∑ p ∈ univ.filter (fun p => r p = g), a j (some p))
    (hhi : ∀ j g, ∑ p ∈ univ.filter (fun p => r p = g), a j (some p) ≤
      (1 + η) / Fintype.card G * ∑ p, a j (some p))
    {k0 : ℕ} (hk0 : 1 ≤ k0) :
    ∑ x, (∏ j, a j (x j)) * (if k0 ≤ (supp x).card ∧ cntS r x = 0 then 1 else 0) ≤
      Fintype.card G / ((2 ^ k0 - 1) * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1 := by
  set Cb : ℕ → ℝ := fun k =>
    Fintype.card G / ((2 ^ k - 1) * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1 with hCb
  have hq0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hpow : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) ≤ 2 ^ k - 1 := fun k hk => by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hc0 : 0 ≤ (1 + η) ^ 2 / (1 - η) ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by nlinarith)]; nlinarith
  have hCb0 : 0 ≤ Cb k0 := by
    simp only [hCb]; beta_reduce
    have : 0 < (Fintype.card G : ℝ) / ((2 ^ k0 - 1) * (1 - η)) :=
      div_pos hq0 (mul_pos (by linarith [hpow k0 hk0]) (by linarith))
    linarith
  have hCbmono : ∀ k, k0 ≤ k → Cb k ≤ Cb k0 := by
    intro k hk
    simp only [hCb]; beta_reduce
    have h1 : (2 : ℝ) ^ k0 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hpos : 0 < ((2:ℝ) ^ k0 - 1) * (1 - η) :=
      mul_pos (by linarith [hpow k0 hk0]) (by linarith)
    have : Fintype.card G / ((2 ^ k - 1) * (1 - η)) ≤ Fintype.card G / ((2 ^ k0 - 1) * (1 - η)) :=
      div_le_div_of_nonneg_left hq0.le hpos (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    linarith
  -- probability of each support pattern
  set A : Finset ι → ℝ := fun S => (∏ j ∈ univ \ S, a j none) *
    ∏ s : S, ∑ p, a s (some p) with hA
  have htot : ∑ S : Finset ι, A S = 1 := by
    have e : ∀ S : Finset ι, A S = ∑ x with supp x = S, ∏ j, a j (x j) := by
      intro S
      have := sum_supp S a (fun _ => 1)
      simp only [mul_one] at this
      have h2 := Finset.prod_univ_sum (fun _ : S => (univ : Finset P)) (fun s p => a s (some p))
      simp only [Fintype.piFinset_univ] at h2
      rw [this, hA]; dsimp only; rw [h2]
    simp_rw [e]
    rw [Finset.sum_fiberwise (s := univ) (g := supp) (f := fun x => ∏ j, a j (x j))]
    have h3 := Finset.prod_univ_sum (fun _ : ι => (univ : Finset (Option P))) a
    simp only [Fintype.piFinset_univ] at h3
    rw [← h3]; simp [ha1]
  -- bound for each pattern
  have hS : ∀ S : Finset ι, ∑ x with supp x = S,
      (∏ j, a j (x j)) * (if k0 ≤ (supp x).card ∧ cntS r x = 0 then 1 else 0) ≤ Cb k0 * A S := by
    intro S
    rw [sum_supp S a]
    simp only [supp_ext, cntS_ext]
    by_cases hk : k0 ≤ S.card
    · simp only [hk, true_and]
      -- push forward and normalise
      have hpush := push S r (fun s p => a s (some p))
        (fun g => if cntI g = 0 then (1:ℝ) else 0)
      rw [hpush]
      set pr : S → ℝ := fun s => ∑ p, a s (some p)
      set μ : S → G → ℝ := fun s g =>
        (∑ p ∈ univ.filter (fun p => r p = g), a s (some p)) / pr s
      have hprS : ∀ s, 0 < pr s := fun s => hpr s
      have hν : ∀ g : S → G, (∏ s, ∑ p ∈ univ.filter (fun p => r p = g s), a s (some p)) =
          (∏ s, pr s) * ∏ s, μ s (g s) := by
        intro g; rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ => by
          simp only [μ]; field_simp [(hprS s).ne']
      simp_rw [hν, mul_assoc, ← Finset.mul_sum]
      have hμ0 : ∀ s g, 0 ≤ μ s g := fun s g =>
        div_nonneg (Finset.sum_nonneg fun p _ => ha0 _ _) (hprS s).le
      have hμ1 : ∀ s, ∑ g, μ s g = 1 := by
        intro s; simp only [μ]; rw [← Finset.sum_div, div_eq_one_iff_eq (hprS s).ne']
        exact Finset.sum_fiberwise (s := univ) (g := r) (f := fun p => a s (some p))
      have hμlo : ∀ s g, (1 - η) / Fintype.card G ≤ μ s g := fun s g => by
        simp only [μ]; rw [le_div_iff₀ (hprS s)]; exact hlo s g
      have hμhi : ∀ s g, μ s g ≤ (1 + η) / Fintype.card G := fun s g => by
        simp only [μ]; rw [div_le_iff₀ (hprS s)]; exact hhi s g
      have hcard : 1 ≤ Fintype.card S := by rw [Fintype.card_coe]; omega
      have hcore := core_fintype hμ0 hμ1 hη hμlo hμhi hcard
      rw [Finset.sum_filter] at hcore
      have hcs : Fintype.card S = S.card := Fintype.card_coe S
      rw [hcs] at hcore
      have hmono := hCbmono S.card hk
      simp only [hCb] at hmono; beta_reduce at hmono
      have hP0 : 0 ≤ (∏ j ∈ univ \ S, a j none) * ∏ s, pr s :=
        mul_nonneg (Finset.prod_nonneg fun j _ => ha0 _ _)
          (Finset.prod_nonneg fun s _ => (hprS s).le)
      have : ∑ g : S → G, (∏ s, μ s (g s)) * (if cntI g = 0 then (1:ℝ) else 0) =
          ∑ g : S → G, if cntI g = 0 then ∏ s, μ s (g s) else 0 := by
        refine Finset.sum_congr rfl fun g _ => ?_; split_ifs <;> simp
      rw [this]
      calc (∏ j ∈ univ \ S, a j none) * ((∏ s, pr s) *
            ∑ g : S → G, if cntI g = 0 then ∏ s, μ s (g s) else 0)
          = ((∏ j ∈ univ \ S, a j none) * ∏ s, pr s) *
            ∑ g : S → G, if cntI g = 0 then ∏ s, μ s (g s) else 0 := by ring
        _ ≤ ((∏ j ∈ univ \ S, a j none) * ∏ s, pr s) * Cb k0 :=
            mul_le_mul_of_nonneg_left (hcore.trans hmono) hP0
        _ = Cb k0 * A S := by simp only [hA, pr]; ring
    · simp only [hk, false_and, if_false, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg hCb0 (mul_nonneg (Finset.prod_nonneg fun j _ => ha0 _ _)
        (Finset.prod_nonneg fun s _ => Finset.sum_nonneg fun p _ => ha0 _ _))
  rw [← Finset.sum_fiberwise (s := univ) (g := supp)]
  calc _ ≤ ∑ S : Finset ι, Cb k0 * A S := Finset.sum_le_sum fun S _ => hS S
    _ = Cb k0 := by rw [← Finset.mul_sum, htot, mul_one]

set_option maxHeartbeats 1000000 in
/-- the hit pattern is Bernoulli: `P(F(supp x)) = Σ_S bw(pr) S · F S` with `pr j = P(block j hit)`. -/
theorem supp_law (ha1 : ∀ j, ∑ x, a j x = 1) (F : Finset ι → ℝ) :
    ∑ x, (∏ j, a j (x j)) * F (supp x) =
      ∑ S ∈ (univ : Finset ι).powerset, bw univ (fun j => ∑ p, a j (some p)) S * F S := by
  rw [← Finset.sum_fiberwise (s := univ) (g := supp)]
  rw [Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  have e : ∑ x with supp x = S, (∏ j, a j (x j)) * F (supp x) =
      ∑ x with supp x = S, (∏ j, a j (x j)) * F S :=
    Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
  rw [e, sum_supp S a (fun _ => F S)]
  have h2 := Finset.prod_univ_sum (fun _ : S => (univ : Finset P)) (fun s p => a s (some p))
  simp only [Fintype.piFinset_univ] at h2
  rw [← Finset.sum_mul, ← h2]
  have hnone : ∀ j, a j none = 1 - ∑ p, a j (some p) := by
    intro j; have := ha1 j; rw [Fintype.sum_option] at this; linarith
  unfold bw
  rw [← Finset.prod_coe_sort S]
  simp only [hnone]
  ring

end OMA.E697ii

end

section

/-!
# Erdős 697 parts.ii — from the Bernoulli model on primes to the block model

Primes form a finite type `α`; disjoint blocks `B : ι → Finset α`, `R = ⋃ B j`.
`bw_blocks`  : the Bernoulli weight factorises over the blocks.
`sum_blocks` : `U ↦ (U ∩ B j)_j` turns `Σ_U bw R q U · F` into a product-measure sum.
`sum_select` : selecting one outcome per block (`sel j : Finset α → Option α`) gives independent
               coordinates with laws `ablk j o = Σ_{V ⊆ B j, sel j V = o} bw (B j) q V`.
`sel1`       : "the unique prime of the block if there is exactly one"; `ablk_some`:
               `ablk j (some p) = q p * ∏_{B j \ {p}} (1 - q)` for `p ∈ B j`.
(Needs `Bernoulli.lean` in front.)
-/

open Finset

namespace OMA.E697ii

variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
lemma bw_blocks (B : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (q : α → ℝ)
    {U : Finset α} (hU : U ⊆ univ.biUnion B) :
    bw (univ.biUnion B) q U = ∏ j, bw (B j) q (U ∩ B j) := by
  have hpd : ((univ : Finset ι) : Set ι).PairwiseDisjoint B := fun i _ j _ h => hdisj i j h
  have hU' : U = univ.biUnion fun j => U ∩ B j := by
    ext p; constructor
    · intro hp; obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (hU hp)
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hp, hj⟩⟩
    · intro hp; obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_inter.mp hj).1
  have hpd2 : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun j => U ∩ B j :=
    fun i _ j _ h => Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hdisj i j h))
  have hpd3 : ((univ : Finset ι) : Set ι).PairwiseDisjoint fun j => B j \ (U ∩ B j) :=
    fun i _ j _ h => Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset (hdisj i j h))
  have hsd : univ.biUnion B \ U = univ.biUnion fun j => B j \ (U ∩ B j) := by
    ext p; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨⟨j, hj⟩, hpU⟩; exact ⟨j, hj, fun h => hpU h.1⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, fun hpU => h ⟨hpU, hj⟩⟩
  have h1 : ∏ p ∈ U, q p = ∏ j, ∏ p ∈ U ∩ B j, q p := by
    rw [← Finset.prod_biUnion hpd2, ← hU']
  have h2 : ∏ p ∈ univ.biUnion B \ U, (1 - q p) = ∏ j, ∏ p ∈ B j \ (U ∩ B j), (1 - q p) := by
    rw [hsd, Finset.prod_biUnion hpd3]
  unfold bw; rw [h1, h2, ← Finset.prod_mul_distrib]

set_option maxHeartbeats 1000000 in
lemma sum_blocks (B : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (q : α → ℝ)
    (F : (ι → Finset α) → ℝ) :
    ∑ U ∈ (univ.biUnion B).powerset, bw (univ.biUnion B) q U * F (fun j => U ∩ B j) =
      ∑ V ∈ Fintype.piFinset (fun j => (B j).powerset), (∏ j, bw (B j) q (V j)) * F V := by
  refine Finset.sum_nbij' (fun U j => U ∩ B j) (fun V => univ.biUnion V) ?_ ?_ ?_ ?_ ?_
  · intro U _; simp [Fintype.mem_piFinset]
  · intro V hV
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hV
    simp only [Finset.mem_powerset]
    intro p hp; obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hV j hj⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨j, hp, -⟩; exact hp
    · intro hp; obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (hU hp); exact ⟨j, hp, hj⟩
  · intro V hV
    simp only [Fintype.mem_piFinset, Finset.mem_powerset] at hV
    funext j; ext p; simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hi⟩, hj⟩
      by_cases h : i = j
      · exact h ▸ hi
      · exact absurd hj (Finset.disjoint_left.mp (hdisj i j h) (hV i hi))
    · intro hp; exact ⟨⟨j, hp⟩, hV j hp⟩
  · intro U hU
    simp only [Finset.mem_powerset] at hU
    rw [bw_blocks B hdisj q hU]

set_option maxHeartbeats 1000000 in
/-- the law of block `j`'s selected outcome -/
noncomputable def ablk (B : ι → Finset α) (q : α → ℝ) (sel : ι → Finset α → Option α) (j : ι)
    (o : Option α) : ℝ :=
  ∑ V ∈ (B j).powerset with sel j V = o, bw (B j) q V

set_option maxHeartbeats 1000000 in
lemma sum_select (B : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (q : α → ℝ)
    (sel : ι → Finset α → Option α) (F : (ι → Option α) → ℝ) :
    ∑ U ∈ (univ.biUnion B).powerset, bw (univ.biUnion B) q U * F (fun j => sel j (U ∩ B j)) =
      ∑ x : ι → Option α, (∏ j, ablk B q sel j (x j)) * F x := by
  rw [sum_blocks B hdisj q (fun V => F fun j => sel j (V j))]
  rw [← Finset.sum_fiberwise (s := Fintype.piFinset fun j => (B j).powerset)
    (g := fun V : ι → Finset α => fun j => sel j (V j))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfib : ((Fintype.piFinset fun j => (B j).powerset).filter
      fun V : ι → Finset α => (fun j => sel j (V j)) = x) =
      Fintype.piFinset fun j => (B j).powerset.filter fun V => sel j V = x j := by
    ext V; simp [Fintype.mem_piFinset, funext_iff, forall_and]
  unfold ablk
  rw [Finset.prod_univ_sum, ← hfib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [(Finset.mem_filter.mp hV).2]

set_option maxHeartbeats 1000000 in
lemma ablk_sum (B : ι → Finset α) (q : α → ℝ) (sel : ι → Finset α → Option α) (j : ι) :
    ∑ o, ablk B q sel j o = 1 := by
  unfold ablk
  rw [Finset.sum_fiberwise (s := (B j).powerset) (g := sel j) (f := bw (B j) q)]
  exact sum_bw (B j) q

set_option maxHeartbeats 1000000 in
/-- select the unique element of a singleton -/
noncomputable def sel1 (V : Finset α) : Option α :=
  if h : V.card = 1 then some (Classical.choose (Finset.card_eq_one.mp h)) else none

set_option maxHeartbeats 1000000 in
lemma sel1_eq_some {V : Finset α} {p : α} : sel1 V = some p ↔ V = {p} := by
  unfold sel1
  split_ifs with h
  · have hc := Classical.choose_spec (Finset.card_eq_one.mp h)
    simp only [Option.some.injEq]
    constructor
    · rintro rfl; exact hc
    · intro hV; subst hV; exact (Finset.singleton_inj.mp hc).symm
  · simp only [reduceCtorEq, false_iff]
    rintro rfl; exact h (Finset.card_singleton p)

set_option maxHeartbeats 1000000 in
lemma ablk_some (B : ι → Finset α) (q : α → ℝ) (j : ι) {p : α} (hp : p ∈ B j) :
    ablk B q (fun _ => sel1) j (some p) = q p * ∏ p' ∈ B j \ {p}, (1 - q p') := by
  unfold ablk
  rw [Finset.sum_eq_single_of_mem {p}]
  · unfold bw; simp
  · simp only [Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    exact ⟨hp, sel1_eq_some.mpr rfl⟩
  · intro V hV hne
    exact absurd (sel1_eq_some.mp (Finset.mem_filter.mp hV).2) hne

set_option maxHeartbeats 1000000 in
lemma ablk_some_out (B : ι → Finset α) (q : α → ℝ) (j : ι) {p : α} (hp : p ∉ B j) :
    ablk B q (fun _ => sel1) j (some p) = 0 := by
  unfold ablk
  refine Finset.sum_eq_zero fun V hV => ?_
  have h := Finset.mem_filter.mp hV
  rw [sel1_eq_some.mp h.2] at h
  exact absurd (Finset.mem_powerset.mp h.1 (Finset.mem_singleton_self p)) hp

end OMA.E697ii

end

section

/-!
# Erdős 697 parts.ii — the prime-divisor pattern of `n mod Q` is Bernoulli (CRT)

For a finite set `R` of primes and `Q = ∏_{p ∈ R} p`, among `0 ≤ n < Q` the proportion with
`{p ∈ R : p ∣ n} = U` is exactly `bw R (1/p) U` (`crt_count`). Proof by inclusion–exclusion:
`1{pattern = U} = ∏_{U} e_p ∏_{R \ U} (1 - e_p) = Σ_{W ⊆ R \ U} (-1)^{|W|} 1{∏_{U ∪ W} p ∣ n}`,
and `#{n < Q : d ∣ n} = Q / d` for `d ∣ Q`.
(Needs `Bernoulli.lean` in front.)
-/

open Finset

namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
lemma count_dvd_range {Q d : ℕ} (hd : 0 < d) (hdQ : d ∣ Q) :
    ((range Q).filter (d ∣ ·)).card = Q / d := by
  have : (range Q).filter (d ∣ ·) = (range (Q / d)).map ⟨(d * ·), fun a b h => by
      simpa [hd.ne'] using h⟩ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hn, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      obtain ⟨c, rfl⟩ := hdQ
      rw [Nat.mul_div_cancel_left _ hd]
      exact (Nat.mul_lt_mul_left hd).mp hn
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right _ _⟩
      obtain ⟨c, rfl⟩ := hdQ
      rw [Nat.mul_div_cancel_left _ hd] at hk
      exact (Nat.mul_lt_mul_left hd).mpr hk
  rw [this, Finset.card_map, Finset.card_range]

set_option maxHeartbeats 1000000 in
/-- `∏_{p ∈ V} 1{p ∣ n} = 1{∏_V p ∣ n}` for a set of primes. -/
lemma prod_ind_dvd {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime) (n : ℕ) :
    (∏ p ∈ V, (if p ∣ n then (1:ℝ) else 0)) = if (∏ p ∈ V, p) ∣ n then 1 else 0 := by
  by_cases h : ∀ p ∈ V, p ∣ n
  · rw [if_pos (Finset.prod_primes_dvd n (fun p hp => (hV p hp).prime) h)]
    exact Finset.prod_eq_one fun p hp => by rw [if_pos (h p hp)]
  · push_neg at h
    obtain ⟨p, hp, hpn⟩ := h
    rw [Finset.prod_eq_zero hp (by rw [if_neg hpn]), if_neg]
    exact fun hd => hpn ((Finset.dvd_prod_of_mem _ hp).trans hd)

set_option maxHeartbeats 1000000 in
theorem crt_count (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) {U : Finset ℕ} (hU : U ⊆ R) :
    (((range (∏ p ∈ R, p)).filter (fun n => R.filter (· ∣ n) = U)).card : ℝ) =
      (∏ p ∈ R, (p : ℝ)) * bw R (fun p => 1 / (p : ℝ)) U := by
  set Q := ∏ p ∈ R, p with hQ
  have hpos : ∀ p ∈ R, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hR p hp).pos
  -- indicator of the pattern
  have hind : ∀ n : ℕ, (if R.filter (· ∣ n) = U then (1:ℝ) else 0) =
      ∑ W ∈ (R \ U).powerset, (-1 : ℝ) ^ W.card *
        (if (∏ p ∈ U ∪ W, p) ∣ n then 1 else 0) := by
    intro n
    have e1 : (if R.filter (· ∣ n) = U then (1:ℝ) else 0) =
        (∏ p ∈ U, (if p ∣ n then (1:ℝ) else 0)) * ∏ p ∈ R \ U, (1 - if p ∣ n then (1:ℝ) else 0) := by
      by_cases h : R.filter (· ∣ n) = U
      · rw [if_pos h]
        have hU1 : ∀ p ∈ U, p ∣ n := fun p hp => by
          rw [← h] at hp; exact (Finset.mem_filter.mp hp).2
        have hU2 : ∀ p ∈ R \ U, ¬ p ∣ n := fun p hp hpn => by
          have := (Finset.mem_sdiff.mp hp); rw [← h] at this; exact this.2 (Finset.mem_filter.mpr ⟨this.1, hpn⟩)
        rw [Finset.prod_eq_one fun p hp => by rw [if_pos (hU1 p hp)],
          Finset.prod_eq_one fun p hp => by rw [if_neg (hU2 p hp)]; ring]
        ring
      · rw [if_neg h]
        have : ∃ p ∈ R, (p ∣ n ∧ p ∉ U) ∨ (¬ p ∣ n ∧ p ∈ U) := by
          by_contra hc; push_neg at hc
          apply h; ext p; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hpR, hpn⟩; exact (hc p hpR).1 hpn
          · intro hpU; exact ⟨hU hpU, by by_contra hpn; exact (hc p (hU hpU)).2 hpn hpU⟩
        obtain ⟨p, hpR, (⟨hpn, hpU⟩ | ⟨hpn, hpU⟩)⟩ := this
        · have h0 : ∏ q ∈ R \ U, (1 - if q ∣ n then (1:ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hpR, hpU⟩) (by simp [hpn])
          rw [h0, mul_zero]
        · have h0 : ∏ q ∈ U, (if q ∣ n then (1:ℝ) else 0) = 0 :=
            Finset.prod_eq_zero hpU (by simp [hpn])
          rw [h0, zero_mul]
    rw [e1]
    have e2 : ∏ p ∈ R \ U, (1 - if p ∣ n then (1:ℝ) else 0) =
        ∑ W ∈ (R \ U).powerset, (-1 : ℝ) ^ W.card * ∏ p ∈ W, (if p ∣ n then (1:ℝ) else 0) := by
      have := Finset.prod_add (fun p => -(if p ∣ n then (1:ℝ) else 0)) (fun _ => (1:ℝ)) (R \ U)
      simp only [Finset.prod_const_one, mul_one] at this
      rw [show ∏ p ∈ R \ U, (1 - if p ∣ n then (1:ℝ) else 0) =
          ∏ p ∈ R \ U, (-(if p ∣ n then (1:ℝ) else 0) + 1) from
          Finset.prod_congr rfl fun p _ => by ring, this]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Finset.prod_neg]
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun W hW => ?_
    have hdisj : Disjoint U W :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hW) Finset.disjoint_sdiff
    rw [← prod_ind_dvd (fun p hp => hR p ((Finset.mem_union.mp hp).elim (fun h => hU h)
      (fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hW h)).1))) n, Finset.prod_union hdisj]
    ring
  -- count
  rw [Finset.card_filter, Nat.cast_sum]
  push_cast
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hcnt : ∀ W ∈ (R \ U).powerset, ∑ n ∈ range Q, (-1 : ℝ) ^ W.card *
      (if (∏ p ∈ U ∪ W, p) ∣ n then 1 else 0) =
      (-1 : ℝ) ^ W.card * ((Q : ℝ) / ∏ p ∈ U ∪ W, (p : ℝ)) := by
    intro W hW
    have hsub : U ∪ W ⊆ R := Finset.union_subset hU ((Finset.mem_powerset.mp hW).trans Finset.sdiff_subset)
    have hd0 : 0 < ∏ p ∈ U ∪ W, p := Finset.prod_pos fun p hp => (hR p (hsub hp)).pos
    have hdQ : (∏ p ∈ U ∪ W, p) ∣ Q := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    rw [← Finset.mul_sum, Finset.sum_boole, count_dvd_range hd0 hdQ, Nat.cast_div hdQ (by exact_mod_cast hd0.ne'), Nat.cast_prod,
      Nat.cast_prod]
  rw [Finset.sum_congr rfl hcnt]
  -- algebra
  have hQr : (Q : ℝ) = ∏ p ∈ R, (p : ℝ) := by rw [hQ, Nat.cast_prod]
  have hfac : ∀ W ∈ (R \ U).powerset, (-1 : ℝ) ^ W.card * ((Q : ℝ) / ∏ p ∈ U ∪ W, (p : ℝ)) =
      (Q : ℝ) * ((∏ p ∈ U, (1 / (p : ℝ))) * ∏ p ∈ W, (-(1 / (p : ℝ)))) := by
    intro W hW
    have hdisj : Disjoint U W :=
      Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hW) Finset.disjoint_sdiff
    rw [Finset.prod_union hdisj, Finset.prod_neg]
    simp only [Finset.prod_div_distrib, Finset.prod_const_one]
    field_simp
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum, ← Finset.mul_sum, hQr]
  congr 1
  unfold bw
  congr 1
  have := Finset.prod_add (fun p : ℕ => -(1 / (p : ℝ))) (fun _ => (1:ℝ)) (R \ U)
  simp only [Finset.prod_const_one, mul_one] at this
  rw [← this]
  exact Finset.prod_congr rfl fun p _ => by ring

end OMA.E697ii

end

section
/-!
# Erdős 697 parts.ii — finite glue: `δ(m, α) ≥ P(success in the block model)`

(Needs, in front: the patched 697 statement, `DensityExists.lean`, `Core`, `Bernoulli`, `Cond`,
`Blocks`, `CRT`.)

`R` = a finite set of primes `p > m`, `B : Fin J → Finset R` disjoint blocks covering `R`.
For `n`, block `j` reports the unique prime of `B j` dividing `n` (if exactly one): `xo n`.
`succ K x` : some nonempty set of reported primes has product `≡ 1 (mod m)`, and at most `K` blocks
are hit.  `mem_S_of_succ`: success ⇒ `n ∈ S` (the product `d` of those primes is a divisor
`d ≡ 1 (mod m)`, `1 < d ≤ Y^K < X`).  `delta_ge`: `δ ≥ Σ_x ∏_j ablk … · 1{succ x}` via
periodicity mod `Q = ∏ R`, `crt_count` and `sum_select`.
-/

open Finset Real Filter

namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
/-- the Erdős set -/
def Sset (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α)) ∧ d ∣ n}

set_option maxHeartbeats 1000000 in
lemma delta_eq' (m : ℕ) (α : ℝ) :
    Erdos697.δ m α = (OMA.E697.count (Sset m α) ((⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2) : ℝ) /
      (((⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2 : ℕ) : ℝ) := by
  set L := (⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2
  have hL : 0 < L := by positivity
  have hdL : ∀ d : ℕ, (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α)) → d ∣ L := fun d hd => by
    have h1 : 1 < d := by exact_mod_cast hd.1
    exact (Nat.dvd_factorial (by omega) (Nat.le_floor hd.2.le)).trans (dvd_pow_self _ two_ne_zero)
  have hper : ∀ n, n + L ∈ Sset m α ↔ n ∈ Sset m α := fun n => by
    constructor
    · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mp h3⟩
    · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mpr h3⟩
  have h1 := OMA.E697.hasDensity_of_periodic hL hper
  have h2 := OMA.E697.hasDensity_δ' m α
  unfold Set.HasDensity at h1 h2
  exact tendsto_nhds_unique h2 h1

set_option maxHeartbeats 1000000 in
lemma sum_powerset_subtype (R : Finset ℕ) (q : ℕ → ℝ) (F : Finset ℕ → ℝ) :
    ∑ U ∈ R.powerset, bw R q U * F U =
      ∑ U : Finset R, bw (univ : Finset R) (fun p => q p) U *
        F (U.map (Function.Embedding.subtype _)) := by
  symm
  refine Finset.sum_nbij' (fun U => U.map (Function.Embedding.subtype _))
    (fun U => U.subtype (· ∈ R)) ?_ ?_ ?_ ?_ ?_
  · intro U _; simp only [Finset.mem_powerset]; intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2
  · intro U _; exact Finset.mem_univ _
  · intro U _; ext x; simp
  · intro U hU
    ext x; simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, Finset.mem_powerset.mp hU hx⟩, hx, rfl⟩
  · intro U _
    have hsd : R \ U.map (Function.Embedding.subtype _) =
        ((Finset.univ : Finset R) \ U).map (Function.Embedding.subtype _) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨hxR, hxU⟩
        exact ⟨⟨x, hxR⟩, fun h => hxU ⟨⟨x, hxR⟩, h, rfl⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.2, ?_⟩
        rintro ⟨z, hz, hzy⟩
        exact hy (Subtype.ext hzy ▸ hz)
    unfold bw
    rw [Finset.prod_map, hsd, Finset.prod_map]
    rfl

variable (m : ℕ) (R : Finset ℕ) {J : ℕ} (B : Fin J → Finset R)

set_option maxHeartbeats 1000000 in
/-- residue unit of `p` modulo `m` -/
noncomputable def ru (p : ℕ) : (ZMod m)ˣ :=
  if h : Nat.Coprime p m then ZMod.unitOfCoprime p h else 1

set_option maxHeartbeats 1000000 in
/-- per block, the unique prime of the block dividing `n` (if exactly one) -/
noncomputable def xo (n : ℕ) : Fin J → Option R :=
  fun j => sel1 ((B j).filter fun p => (p : ℕ) ∣ n)

set_option maxHeartbeats 1000000 in
/-- success: a nonempty set of reported primes has product `≡ 1`, and at most `K` hit blocks -/
def succ [NeZero m] (K : ℕ) (x : Fin J → Option R) : Prop :=
  cntS (fun p : R => ru m p) x ≠ 0 ∧ (supp x).card ≤ K

set_option maxHeartbeats 1000000 in
noncomputable instance succ_dec [NeZero m] (K : ℕ) (x : Fin J → Option R) :
    Decidable (succ m R K x) := Classical.propDecidable _

set_option maxHeartbeats 1000000 in
theorem mem_S_of_succ [NeZero m] (hR : ∀ p ∈ R, p.Prime ∧ m < p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {α Y : ℝ} {K : ℕ} (hY1 : 1 ≤ Y)
    (hRY : ∀ p ∈ R, (p : ℝ) ≤ Y) (hYK : Y ^ K < exp ((m : ℝ) ^ α)) (n : ℕ)
    (h : succ m R K (xo R B n)) : n ∈ Sset m α := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  obtain ⟨hc, hK⟩ := h
  unfold cntS at hc
  obtain ⟨T, hT, hT1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_filter, Finset.mem_powerset] at hT
  have hprod : ∏ j ∈ T, gv (fun p : R => ru m p) (xo R B n) j = 1 := by
    by_contra h'; exact hT1 (if_neg h')
  have hsel : ∀ j ∈ T, ∃ p : R, xo R B n j = some p := by
    intro j hj
    have := hT.1 hj
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Option.isSome_iff_exists.mp this
  haveI : Nonempty R := by
    obtain ⟨j0, hj0⟩ := hT.2; obtain ⟨p0, _⟩ := hsel j0 hj0; exact ⟨p0⟩
  choose! pj hpj using hsel
  have hpjB : ∀ j ∈ T, pj j ∈ B j ∧ (pj j : ℕ) ∣ n := by
    intro j hj
    have hs := sel1_eq_some.mp (hpj j hj)
    have hm : pj j ∈ (B j).filter (fun p : R => (p : ℕ) ∣ n) := by rw [hs]; exact Finset.mem_singleton_self _
    exact Finset.mem_filter.mp hm
  have hpr : ∀ j ∈ T, (pj j : ℕ).Prime ∧ m < pj j := fun j _ => hR _ (pj j).2
  have hinj : Set.InjOn (fun j => (pj j : ℕ)) T := by
    intro i hi j hj hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i j hne) (hpjB i hi).1
      ((Subtype.ext hij : pj i = pj j) ▸ (hpjB j hj).1)
  have hcop : ∀ j ∈ T, Nat.Coprime (pj j) m := fun j hj =>
    ((hpr j hj).1.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm0 (hpr j hj).2)
  refine ⟨∏ j ∈ T, (pj j : ℕ), ?_, ⟨?_, ?_⟩, ?_⟩
  · -- `d ≡ 1 (mod m)`
    have h1 : ((∏ j ∈ T, gv (fun p : R => ru m p) (xo R B n) j : (ZMod m)ˣ) : ZMod m) = 1 := by
      rw [hprod]; simp
    rw [Units.coe_prod] at h1
    have h2 : ∀ j ∈ T, ((gv (fun p : R => ru m p) (xo R B n) j : (ZMod m)ˣ) : ZMod m) =
        ((pj j : ℕ) : ZMod m) := by
      intro j hj
      simp only [gv, hpj j hj, Option.elim, ru, dif_pos (hcop j hj), ZMod.coe_unitOfCoprime]
    rw [Finset.prod_congr rfl h2, ← Nat.cast_prod] at h1
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by rw [h1]; simp)
  · -- `1 < d`
    obtain ⟨j0, hj0⟩ := hT.2
    have hle : (pj j0 : ℕ) ≤ ∏ j ∈ T, (pj j : ℕ) :=
      Finset.single_le_prod' (fun j hj => (hpr j hj).1.one_lt.le) hj0
    have : 1 < ∏ j ∈ T, (pj j : ℕ) := lt_of_lt_of_le (hpr j0 hj0).1.one_lt hle
    exact_mod_cast this
  · -- `d < X`
    have hcard : T.card ≤ K := (Finset.card_le_card hT.1).trans hK
    calc ((∏ j ∈ T, (pj j : ℕ) : ℕ) : ℝ) = ∏ j ∈ T, ((pj j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∏ j ∈ T, Y := Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => hRY _ (pj j).2)
      _ = Y ^ T.card := Finset.prod_const _
      _ ≤ Y ^ K := pow_le_pow_right₀ hY1 hcard
      _ < _ := hYK
  · -- `d ∣ n`
    rw [← Finset.prod_image (f := fun q : ℕ => q) hinj]
    exact Finset.prod_primes_dvd n (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; exact (hpr j hj).1.prime)
      (fun p hp => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp; exact (hpjB j hj).2)

set_option maxHeartbeats 1000000 in
/-- block outcome as a function of the prime pattern `U ⊆ R` -/
noncomputable def xU (U : Finset ℕ) : Fin J → Option R :=
  fun j => sel1 ((B j).filter fun p : R => (p : ℕ) ∈ U)

set_option maxHeartbeats 1000000 in
theorem delta_ge [NeZero m] (hR : ∀ p ∈ R, p.Prime ∧ m < p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion B = Finset.univ)
    {α Y : ℝ} {K : ℕ} (hK1 : 1 ≤ K) (hY1 : 1 ≤ Y) (hRY : ∀ p ∈ R, (p : ℝ) ≤ Y)
    (hYK : Y ^ K < exp ((m : ℝ) ^ α)) :
    ∑ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
        (if succ m R K x then 1 else 0) ≤ Erdos697.δ m α := by
  classical
  set X := exp ((m : ℝ) ^ α) with hX
  set N := ⌊X⌋₊ with hN
  set L := N.factorial ^ 2 with hL
  set Q := ∏ p ∈ R, p with hQ
  set S1 : Set ℕ := {n | succ m R K (xo R B n)} with hS1
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => (hR p hp).1.pos
  have hLpos : 0 < L := by positivity
  have hYX : Y < X := lt_of_le_of_lt (le_self_pow₀ hY1 (by omega)) hYK
  have hQL : Q ∣ L := by
    have : Q ∣ N.factorial := Finset.prod_primes_dvd _ (fun p hp => (hR p hp).1.prime)
      (fun p hp => Nat.dvd_factorial (hR p hp).1.pos
        (Nat.le_floor (((hRY p hp).trans hYX.le))))
    exact this.trans (dvd_pow_self _ two_ne_zero)
  -- periodicity of `S1`
  have hxo : ∀ n, xo R B (n + Q) = xo R B n := by
    intro n; funext j; unfold xo; congr 1
    apply Finset.filter_congr; intro p _
    exact Nat.dvd_add_left (Finset.dvd_prod_of_mem (fun q : ℕ => q) p.2)
  have hper : ∀ n, n + Q ∈ S1 ↔ n ∈ S1 := fun n => by
    simp only [hS1, Set.mem_setOf_eq, hxo]
  have hcL : OMA.E697.count S1 L = (L / Q) * OMA.E697.count S1 Q := by
    have := OMA.E697.count_mul_add hper (L / Q) 0
    rw [Nat.div_mul_cancel hQL, add_zero] at this
    rw [this]; simp [OMA.E697.count]
  have hmono : OMA.E697.count S1 L ≤ OMA.E697.count (Sset m α) L := by
    unfold OMA.E697.count
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h : n ∈ S1
    · rw [if_pos h, if_pos (mem_S_of_succ m R B hR hdisj hY1 hRY hYK n h)]
    · rw [if_neg h]; exact Nat.zero_le _
  -- `count S1 Q` via CRT
  have hpat : ∀ n, xo R B n = xU R B (R.filter (· ∣ n)) := by
    intro n; funext j; unfold xo xU; congr 1
    apply Finset.filter_congr; intro p _
    simp [p.2]
  have hcQ : (OMA.E697.count S1 Q : ℝ) = (Q : ℝ) * ∑ U ∈ R.powerset,
      bw R (fun p => 1 / (p : ℝ)) U * (if succ m R K (xU R B U) then 1 else 0) := by
    unfold OMA.E697.count
    push_cast
    have e1 : ∀ n ∈ Finset.range Q, (if n ∈ S1 then (1:ℝ) else 0) =
        (if succ m R K (xU R B (R.filter (· ∣ n))) then 1 else 0) := by
      intro n _; simp only [hS1, Set.mem_setOf_eq, hpat]
    rw [Finset.sum_congr rfl e1]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range Q) (t := R.powerset)
      (g := fun n => R.filter (· ∣ n)) (fun n _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    have e2 : ∑ n ∈ (Finset.range Q).filter (fun n => R.filter (· ∣ n) = U),
        (if succ m R K (xU R B (R.filter (· ∣ n))) then (1:ℝ) else 0) =
        (((Finset.range Q).filter (fun n => R.filter (· ∣ n) = U)).card : ℝ) *
          (if succ m R K (xU R B U) then 1 else 0) := by
      rw [Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [e2, crt_count R (fun p hp => (hR p hp).1) (Finset.mem_powerset.mp hU), hQ, Nat.cast_prod]
    ring
  -- transport to `Finset R` and select per block
  have hmap : ∀ U : Finset R, xU R B (U.map (Function.Embedding.subtype _)) =
      fun j => sel1 (U ∩ B j) := by
    intro U; funext j; unfold xU; congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_map,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hpB, q, hq, hqp⟩; exact ⟨(Subtype.ext hqp : q = p) ▸ hq, hpB⟩
    · rintro ⟨hpU, hpB⟩; exact ⟨hpB, p, hpU, rfl⟩
  have hsel := sum_select B hdisj (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1)
    (fun x => if succ m R K x then 1 else 0)
  rw [hcov, Finset.powerset_univ] at hsel
  have htr := sum_powerset_subtype R (fun p => 1 / (p : ℝ))
    (fun U => if succ m R K (xU R B U) then 1 else 0)
  simp only [hmap] at htr
  have hprob : (OMA.E697.count S1 Q : ℝ) / Q = ∑ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
        (if succ m R K x then 1 else 0) := by
    rw [hcQ, htr, ← hsel]
    field_simp
  rw [← hprob, delta_eq', ← hX, ← hN]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLpos
  rw [div_le_div_iff₀ hQr hLr]
  have h1 : (OMA.E697.count S1 L : ℝ) ≤ OMA.E697.count (Sset m α) L := by exact_mod_cast hmono
  have h2 : (OMA.E697.count S1 L : ℝ) * Q = OMA.E697.count S1 Q * L := by
    rw [hcL]; push_cast
    rw [Nat.cast_div hQL (by exact_mod_cast hQpos.ne')]
    field_simp
  nlinarith

set_option maxHeartbeats 1000000 in
/-- per-prime block weight `1/(p-1)` -/
noncomputable def wp (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

set_option maxHeartbeats 1000000 in
lemma ablk_some_eq (hR : ∀ p ∈ R, p.Prime ∧ m < p) (j : Fin J) {p : R} (hp : p ∈ B j) :
    ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) =
      wp p * ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) := by
  rw [ablk_some B _ j hp, ← Finset.mul_prod_erase (B j) _ hp]
  have h2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
  have hs : B j \ {p} = (B j).erase p := by ext x; simp [and_comm]
  rw [hs]
  unfold wp
  have hp1 : ((p : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hp0 : ((p : ℕ) : ℝ) ≠ 0 := by linarith
  field_simp

set_option maxHeartbeats 1000000 in
lemma ablk_fib (hR : ∀ p ∈ R, p.Prime ∧ m < p) (j : Fin J) (P : R → Prop) [DecidablePred P] :
    ∑ p ∈ Finset.univ.filter P, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) =
      (∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ))) * ∑ p ∈ (B j).filter P, wp p := by
  have e : ∑ p ∈ Finset.univ.filter P,
      ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) =
      ∑ p ∈ (B j).filter P, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) := by
    symm; apply Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
    intro p hp hpn
    have : p ∉ B j := fun h => hpn (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hp).2⟩)
    exact ablk_some_out B _ j this
  rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ablk_some_eq m R B hR j (Finset.mem_filter.mp hp).1]; ring

set_option maxHeartbeats 1000000 in
theorem delta_lower [NeZero m] [Inhabited R] (hR : ∀ p ∈ R, p.Prime ∧ m < p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion B = Finset.univ)
    (hne : ∀ j, (B j).Nonempty) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1)
    (hlo : ∀ j (g : (ZMod m)ˣ), (1 - η) / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p ≤
      ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p)
    (hhi : ∀ j (g : (ZMod m)ˣ), ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p ≤
      (1 + η) / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p)
    {k0 K : ℕ} (hk0 : 1 ≤ k0) (hK1 : 1 ≤ K) {α Y : ℝ} (hY1 : 1 ≤ Y) (hRY : ∀ p ∈ R, (p : ℝ) ≤ Y)
    (hYK : Y ^ K < exp ((m : ℝ) ^ α)) {z1 z2 : ℝ} (hz1 : 0 < z1) (hz1' : z1 ≤ 1) (hz2 : 1 ≤ z2) :
    1 - (Fintype.card (ZMod m)ˣ / ((2 ^ k0 - 1) * (1 - η)) + (1 + η) ^ 2 / (1 - η) ^ 2 - 1)
      - exp ((z1 - 1) * ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p))
          / z1 ^ (k0 - 1)
      - exp ((z2 - 1) * ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p))
          / z2 ^ (K + 1)
      ≤ Erdos697.δ m α := by
  classical
  have hq0 : ∀ p : R, 0 ≤ 1 / ((p : ℕ) : ℝ) := fun p => by positivity
  have hq1 : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ 1 := fun p => by
    have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
    rw [div_le_one (by linarith)]; exact this
  have ha0 : ∀ j o, 0 ≤ ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j o :=
    fun j o => Finset.sum_nonneg fun V _ => bw_nonneg hq0 hq1 V
  have ha1 : ∀ j, ∑ o, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j o = 1 :=
    ablk_sum B _ _
  have hZ : ∀ j, 0 < ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) := fun j =>
    Finset.prod_pos fun p _ => by
      have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
      have : 1 / ((p : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have hw : ∀ p : R, 0 < wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; apply div_pos one_pos; linarith
  have htot : ∀ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) =
      (∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ))) * ∑ p ∈ B j, wp p := by
    intro j
    have := ablk_fib m R B hR j (fun _ : R => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    exact this
  have hpi : ∀ j, 0 < ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) := by
    intro j; rw [htot]
    exact mul_pos (hZ j) (Finset.sum_pos (fun p _ => hw p) (hne j))
  have hlo' : ∀ j (g : (ZMod m)ˣ), (1 - η) / Fintype.card (ZMod m)ˣ *
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ≤
      ∑ p ∈ Finset.univ.filter (fun p : R => ru m p = g),
        ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) := by
    intro j g
    rw [htot, ablk_fib m R B hR j (fun p : R => ru m p = g)]
    have := mul_le_mul_of_nonneg_left (hlo j g) (hZ j).le
    linarith
  have hhi' : ∀ j (g : (ZMod m)ˣ),
      ∑ p ∈ Finset.univ.filter (fun p : R => ru m p = g),
        ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ≤
      (1 + η) / Fintype.card (ZMod m)ˣ *
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) := by
    intro j g
    rw [htot, ablk_fib m R B hR j (fun p : R => ru m p = g)]
    have := mul_le_mul_of_nonneg_left (hhi j g) (hZ j).le
    linarith
  have hc := cond_core (r := fun p : R => ru m p) ha0 ha1 hpi hη0 hη hlo' hhi' hk0
  have hδ := delta_ge m R B hR hdisj hcov hK1 hY1 hRY hYK
  -- probabilities of the hit counts
  set pB : Fin J → ℝ := fun j =>
    ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) with hpB
  have hpB0 : ∀ j, 0 ≤ pB j := fun j => (hpi j).le
  have hpB1 : ∀ j, pB j ≤ 1 := fun j => by
    have := ha1 j; rw [Fintype.sum_option] at this
    have := ha0 j none
    simp only [hpB]; linarith
  have hT2 := supp_law (P := R) ha1
    (fun S => if S.card ≤ k0 - 1 then (1:ℝ) else 0)
  have hT3 := supp_law (P := R) ha1
    (fun S => if K + 1 ≤ S.card then (1:ℝ) else 0)
  have t2 := tail_le (Finset.univ : Finset (Fin J)) hpB0 hpB1 hz1 hz1' (k0 - 1)
  have t3 := tail_ge (Finset.univ : Finset (Fin J)) hpB0 hpB1 hz2 (K + 1)
  simp only [mul_ite, mul_one, mul_zero] at hT2 hT3
  rw [Finset.sum_filter, ← hT2] at t2
  rw [Finset.sum_filter, ← hT3] at t3
  -- total mass one
  have hW1 : ∑ x : Fin J → Option R,
      ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) = 1 := by
    have h3 := Finset.prod_univ_sum (fun _ : Fin J => (Finset.univ : Finset (Option R)))
      (ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1))
    simp only [Fintype.piFinset_univ] at h3
    rw [← h3]; exact Finset.prod_eq_one fun j _ => ha1 j
  -- pointwise: 1 ≤ 1{succ} + 1{bad1} + 1{bad2} + 1{bad3}
  have hpt : ∀ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) ≤
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if succ m R K x then 1 else 0)
        + (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0)
        + (if (supp x).card ≤ k0 - 1 then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0)
        + (if K + 1 ≤ (supp x).card then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
    intro x
    have hW0 : 0 ≤ ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) :=
      Finset.prod_nonneg fun j _ => ha0 j _
    by_cases hs : succ m R K x
    · rw [if_pos hs]
      have : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
        mul_nonneg hW0 (by split_ifs <;> norm_num)
      have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
          ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
        split_ifs <;> [exact hW0; exact le_rfl]
      have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
          ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
        split_ifs <;> [exact hW0; exact le_rfl]
      linarith
    · unfold succ at hs
      rw [not_and_or] at hs
      rcases hs with hc0 | hK
      · push_neg at hc0
        by_cases hk : k0 ≤ (supp x).card
        · rw [if_pos (show k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 from ⟨hk, hc0⟩)]
          have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
          linarith
        · rw [if_pos (by omega : (supp x).card ≤ k0 - 1)]
          have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
          have h2 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
            mul_nonneg hW0 (by split_ifs <;> norm_num)
          have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          linarith
      · push_neg at hK
        rw [if_pos (by omega : K + 1 ≤ (supp x).card)]
        have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
            (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
        have h2 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
            (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
          mul_nonneg hW0 (by split_ifs <;> norm_num)
        have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
          split_ifs <;> [exact hW0; exact le_rfl]
        linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  simp only [Finset.sum_add_distrib] at hsum
  rw [hW1] at hsum
  linarith

end OMA.E697ii

end

section
/-!
# Erdős 697 parts.ii — from good block systems to the limit

`GoodBlocks m α ε0 c η`: a block system of primes `p > m` with `log p ≤ m^(α - ε0)`, each block
`(1 ± η)`-equidistributed in `(ℤ/m)^×` for the weights `1/(p-1)`, each block of mass `≤ η`, total
mass within `(1 ± η) · c log m`.  This is the analytic input; it follows from Siegel–Walfisz
(blocks = primes with `log log p ∈ (t, t + 1/m]`, `t ≥ ε0 log m`, `c = α - 3ε0`; see PLAN_ii.md).

`parts_ii_of_goodBlocks`: if `(1 - ε0) c log 2 > 1` and good block systems exist for every `η > 0`
and all large `m`, then `δ(m, α) → 1`.
(Needs `Glue.lean` and everything before it.)
-/

open Finset Real Filter
open scoped Topology

namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
lemma prod_one_sub_ge {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0:ℝ) ≤ 1 - a x)]

set_option maxHeartbeats 1000000 in
lemma delta_le_one (m : ℕ) (α : ℝ) : Erdos697.δ m α ≤ 1 := by
  rw [delta_eq']
  have hL : (0 : ℝ) < (((⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2 : ℕ) : ℝ) := by positivity
  rw [div_le_one hL]
  exact_mod_cast OMA.E697.count_le_self _ _

set_option maxHeartbeats 1000000 in
/-- good block systems (the analytic input) -/
def GoodBlocks (m : ℕ) [NeZero m] (α ε0 c η : ℝ) : Prop :=
  ∃ (R : Finset ℕ) (J : ℕ) (B : Fin J → Finset R),
    R.Nonempty ∧ (∀ p ∈ R, p.Prime ∧ m < p) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (Finset.univ.biUnion B = Finset.univ) ∧ (∀ j, (B j).Nonempty) ∧
    (∀ j (g : (ZMod m)ˣ), (1 - η) / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p ≤
      ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p) ∧
    (∀ j (g : (ZMod m)ˣ), ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p ≤
      (1 + η) / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p) ∧
    (∀ p ∈ R, Real.log p ≤ (m : ℝ) ^ (α - ε0)) ∧
    (∀ j, ∑ p ∈ B j, wp p ≤ η) ∧
    (1 - η) * (c * Real.log m) ≤ ∑ j, ∑ p ∈ B j, wp p ∧
    ∑ j, ∑ p ∈ B j, wp p ≤ (1 + η) * (c * Real.log m)

set_option maxHeartbeats 1000000 in
/-- explicit error bound from a good block system -/
theorem delta_ge_err (m : ℕ) [NeZero m] {α ε0 c η : ℝ} (hε0 : 0 < ε0) (hε0' : ε0 < 1) (hc : 0 < c)
    (hη0 : 0 ≤ η) (hη : η < 1 / 2) (hGB : GoodBlocks m α ε0 c η)
    (hlog : 0 < Real.log m)
    (hk : 1 ≤ (1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m)))
    (hKm : 3 * ((1 + η) * (c * Real.log m)) + 2 < (m : ℝ) ^ ε0) :
    1 - ((m : ℝ) / ((2 ^ (⌈(1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m))⌉₊) - 1) * (1 - η))
        + ((1 + η) ^ 2 / (1 - η) ^ 2 - 1))
      - exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * ((1 - η) ^ 2 * (c * Real.log m)))
      - exp (-((1 + η) * (c * Real.log m)))
      ≤ Erdos697.δ m α := by
  classical
  obtain ⟨R, J, B, hRne, hR, hdisj, hcov, hne, hlo, hhi, hlogp, hmass, htotlo, htothi⟩ := hGB
  haveI : Inhabited R := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  set ℓ := Real.log m with hℓ
  set Lmin := (1 - η) ^ 2 * (c * ℓ) with hLmin
  set Lmax := (1 + η) * (c * ℓ) with hLmax
  set k0 := ⌈(1 - ε0) * Lmin⌉₊ with hk0
  set K := ⌈3 * Lmax⌉₊ with hK
  set Y := exp ((m : ℝ) ^ (α - ε0)) with hY
  have hLmin0 : 0 < Lmin := mul_pos (pow_pos (by linarith) 2) (mul_pos hc hlog)
  have hk01 : 1 ≤ k0 := Nat.one_le_iff_ne_zero.mpr (by
    rw [hk0]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    rw [hK]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hY1 : 1 ≤ Y := one_le_exp (by positivity)
  have hRY : ∀ p ∈ R, (p : ℝ) ≤ Y := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hR p hp).1.pos
    rw [hY, ← exp_log hp0]; exact exp_le_exp.mpr (hlogp p hp)
  have hYK : Y ^ K < exp ((m : ℝ) ^ α) := by
    rw [hY, ← exp_nat_mul, exp_lt_exp]
    have hKle : (K : ℝ) < 3 * Lmax + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hsplit : (m : ℝ) ^ α = (m : ℝ) ^ ε0 * (m : ℝ) ^ (α - ε0) := by
      rw [← rpow_add (by linarith)]; ring_nf
    rw [hsplit]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hz1 : (0 : ℝ) < 1 - ε0 := by linarith
  have hδ := delta_lower m R B hR hdisj hcov hne hη0 (by linarith) hlo hhi hk01 hK1 hY1 hRY hYK
    hz1 (by linarith) (by
      have := Real.add_one_le_exp (1 : ℝ); linarith : (1 : ℝ) ≤ exp 1)
  -- total hit mass `L`
  set L := ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) with hLdef
  have hw : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpj : ∀ j, (1 - η) * ∑ p ∈ B j, wp p ≤
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ∧
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ≤
        ∑ p ∈ B j, wp p := by
    intro j
    have := ablk_fib m R B hR j (fun _ : R => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this]
    have hW0 : 0 ≤ ∑ p ∈ B j, wp p := Finset.sum_nonneg fun p _ => by
      have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
      unfold wp; apply div_nonneg zero_le_one; linarith
    have hZ1 : ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) ≤ 1 :=
      Finset.prod_le_one (fun p _ => by
        have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
        have : 1 / ((p : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) (fun p _ => by
        have : 0 ≤ 1 / ((p : ℕ) : ℝ) := by positivity
        linarith)
    have hZlo : 1 - η ≤ ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) := by
      have := prod_one_sub_ge (B j) (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun p _ => by positivity)
        (fun p _ => by
          have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
          rw [div_le_one (by linarith)]; exact this)
      have h2 : ∑ p ∈ B j, 1 / ((p : ℕ) : ℝ) ≤ η :=
        (Finset.sum_le_sum fun p _ => hw p).trans (hmass j)
      linarith
    constructor
    · exact mul_le_mul_of_nonneg_right hZlo hW0
    · nlinarith
  have hL1 : Lmin ≤ L := by
    have h1 : (1 - η) * ∑ j, ∑ p ∈ B j, wp p ≤ L := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hpj j).1
    have h2 : (1 - η) * ((1 - η) * (c * ℓ)) ≤ (1 - η) * ∑ j, ∑ p ∈ B j, wp p :=
      mul_le_mul_of_nonneg_left htotlo (by linarith)
    rw [hLmin]; nlinarith
  have hL2 : L ≤ Lmax := by
    have : L ≤ ∑ j, ∑ p ∈ B j, wp p := Finset.sum_le_sum fun j _ => (hpj j).2
    linarith
  -- the three error terms
  have hcard : (Fintype.card (ZMod m)ˣ : ℝ) ≤ m := by
    rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le m
  have hpow1 : (1 : ℝ) ≤ 2 ^ k0 - 1 := by
    have : (2 : ℝ) ≤ 2 ^ k0 := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k0 := pow_le_pow_right₀ (by norm_num) hk01
    linarith
  have hE1 : (Fintype.card (ZMod m)ˣ : ℝ) / ((2 ^ k0 - 1) * (1 - η)) ≤
      (m : ℝ) / ((2 ^ k0 - 1) * (1 - η)) :=
    div_le_div_of_nonneg_right hcard (by nlinarith)
  have hE2 : exp ((1 - ε0 - 1) * L) / (1 - ε0) ^ (k0 - 1) ≤
      exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * Lmin) := by
    rw [div_le_iff₀ (pow_pos hz1 _)]
    have hlg : Real.log (1 - ε0) ≤ 0 := Real.log_nonpos hz1.le (by linarith)
    have hpw : (1 - ε0) ^ (k0 - 1) = exp ((k0 - 1 : ℕ) * Real.log (1 - ε0)) := by
      rw [← Real.exp_log (pow_pos hz1 _), Real.log_pow]
    rw [hpw, ← exp_add, exp_le_exp]
    have hkk : ((k0 - 1 : ℕ) : ℝ) ≤ (1 - ε0) * Lmin := by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (1 - ε0) * Lmin by positivity)
      rw [← hk0] at this
      have hk' : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by
        rw [Nat.cast_sub hk01]; simp
      rw [hk']; linarith
    nlinarith [mul_le_mul_of_nonpos_right hkk hlg]
  have hE3 : exp ((exp 1 - 1) * L) / exp 1 ^ (K + 1) ≤ exp (-Lmax) := by
    rw [← exp_nat_mul, ← exp_sub, exp_le_exp, mul_one]
    have hKge : 3 * Lmax ≤ (K : ℝ) := Nat.le_ceil _
    have he3 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hLmax0 : 0 ≤ Lmax := by positivity
    push_cast
    nlinarith
  have hfin := hδ
  linarith

set_option maxHeartbeats 1000000 in
lemma coef_neg {ε0 : ℝ} (h0 : 0 < ε0) (h1 : ε0 < 1) :
    (1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0) < 0 := by
  have hz : 0 < 1 - ε0 := by linarith
  have hx : 0 < 1 / (1 - ε0) := by positivity
  have hne : 1 / (1 - ε0) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hz.ne'] at h; linarith
  have := Real.log_lt_sub_one_of_pos hx hne
  rw [one_div, Real.log_inv] at this
  have e : (1 - ε0)⁻¹ - 1 = ε0 / (1 - ε0) := by field_simp; ring
  rw [e, lt_div_iff₀ hz] at this
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Reduction.** Good block systems for every `η > 0` (eventually in `m`) give `δ → 1`. -/
theorem parts_ii_of_goodBlocks {α ε0 c : ℝ} (hε0 : 0 < ε0) (hε0' : ε0 < 1) (hc : 0 < c)
    (hthr : 1 < (1 - ε0) * c * Real.log 2)
    (hGB : ∀ η > 0, ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], GoodBlocks m α ε0 c η) :
    Tendsto (fun m => Erdos697.δ m α) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun m => (delta_le_one m α).trans_lt hb⟩
  set ε := 1 - a with hεdef
  have hε : 0 < ε := by linarith
  -- choose η
  have hf : Tendsto (fun η : ℝ => (1 + η) ^ 2 / (1 - η) ^ 2 - 1) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun η : ℝ => (1 + η) ^ 2 / (1 - η) ^ 2 - 1) 0 := by
      apply ContinuousAt.sub _ continuousAt_const
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using this.tendsto
  have hg : Tendsto (fun η : ℝ => (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2) (𝓝 0)
      (𝓝 ((1 - ε0) * c * Real.log 2)) := by
    have : ContinuousAt (fun η : ℝ => (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2) 0 := by fun_prop
    simpa using this.tendsto
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ((1 + η) ^ 2 / (1 - η) ^ 2 - 1 < ε / 4 ∧
      1 < (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2 ∧ η < 1 / 2) ∧ 0 < η := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    apply nhdsWithin_le_nhds
    exact (hf.eventually (gt_mem_nhds (by linarith))).and
      ((hg.eventually (lt_mem_nhds hthr)).and (gt_mem_nhds (by norm_num)))
  obtain ⟨η, ⟨hηf, hβ, hη2⟩, hη0⟩ := hev.exists
  set β := (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2 with hβdef
  set κ := -((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) with hκ
  have hκ0 : 0 < κ := by have := coef_neg hε0 hε0'; linarith
  set D := |Real.log (4 / ε)| + 1 with hD
  have hD0 : 0 < D := by positivity
  have hDlog : Real.log (4 / ε) < D := by have := le_abs_self (Real.log (4 / ε)); linarith
  have hexpD : exp (-D) < ε / 4 := by
    have h1 : exp (-D) < exp (-Real.log (4 / ε)) := exp_lt_exp.mpr (by linarith)
    have h2 : exp (-Real.log (4 / ε)) = ε / 4 := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [h2] at h1
  have hη1 : (0:ℝ) < 1 - η := by linarith
  -- eventual conditions in `m`
  have hlogT : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : ∀ X : ℝ, ∀ᶠ m : ℕ in atTop, X ≤ Real.log m := fun X => hlogT.eventually_ge_atTop X
  have hpowT : Tendsto (fun m : ℕ => (m : ℝ) ^ (β - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hpowE : Tendsto (fun m : ℕ => (m : ℝ) ^ ε0) atTop atTop :=
    (tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop
  have hlo : ∀ᶠ m : ℕ in atTop, Real.log m ≤ (1 / (6 * ((1 + η) * c))) * (m : ℝ) ^ ε0 := by
    have h := (isLittleO_log_rpow_atTop hε0).bound (c := 1 / (6 * ((1 + η) * c)))
      (by positivity)
    have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop 1))
    filter_upwards [h2] with m ⟨hm, hm1⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hm1),
      Real.norm_of_nonneg (by positivity)] at hm
    exact hm
  filter_upwards [hGB η hη0, hX 1, hX (1 / ((1 - ε0) * ((1 - η) ^ 2 * c))),
    hX (D / (κ * ((1 - η) ^ 2 * c))), hX (D / ((1 + η) * c)), hlo,
    hpowE.eventually_gt_atTop 4, hpowT.eventually_ge_atTop (max 2 (32 / ε)),
    eventually_ge_atTop 1] with m hG hl1 hl2 hl3 hl4 hl5 hp4 hpw hm1
  haveI : NeZero m := ⟨by omega⟩
  have hlog : 0 < Real.log m := by linarith
  set ℓ := Real.log m with hℓ
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have hA : 0 < (1 - ε0) * ((1 - η) ^ 2 * c) := by
    have : 0 < 1 - ε0 := by linarith
    positivity
  have hk : 1 ≤ (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) := by
    rw [div_le_iff₀ hA] at hl2
    have e : (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) = ℓ * ((1 - ε0) * ((1 - η) ^ 2 * c)) := by ring
    rw [e]; linarith
  have hKm : 3 * ((1 + η) * (c * ℓ)) + 2 < (m : ℝ) ^ ε0 := by
    have hB : 0 < (1 + η) * c := by positivity
    have : 3 * ((1 + η) * c) * ℓ ≤ (m : ℝ) ^ ε0 / 2 := by
      have := mul_le_mul_of_nonneg_left hl5 (by positivity : (0:ℝ) ≤ 3 * ((1 + η) * c))
      calc 3 * ((1 + η) * c) * ℓ ≤ 3 * ((1 + η) * c) * (1 / (6 * ((1 + η) * c)) * (m : ℝ) ^ ε0) :=
            this
        _ = (m : ℝ) ^ ε0 / 2 := by field_simp; ring
    have e : 3 * ((1 + η) * (c * ℓ)) = 3 * ((1 + η) * c) * ℓ := by ring
    rw [e]; linarith
  have hmain := delta_ge_err m hε0 hε0' hc hη0.le hη2 hG hlog hk hKm
  -- E1
  set t := (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) with ht
  set k0 := ⌈t⌉₊ with hk0
  have h2k : (m : ℝ) ^ β ≤ 2 ^ k0 := by
    have e1 : (m : ℝ) ^ β = (2 : ℝ) ^ t := by
      rw [Real.rpow_def_of_pos hmpos, Real.rpow_def_of_pos (by norm_num)]
      congr 1; rw [hβdef, ht]; ring
    rw [e1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil t)
  have hsplit : (m : ℝ) ^ β = m * (m : ℝ) ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring]
    rw [Real.rpow_add hmpos, Real.rpow_one]
  have hpw2 : 2 ≤ (m : ℝ) ^ (β - 1) := le_trans (le_max_left _ _) hpw
  have hpwε : 32 / ε ≤ (m : ℝ) ^ (β - 1) := le_trans (le_max_right _ _) hpw
  have hE1 : (m : ℝ) / ((2 ^ k0 - 1) * (1 - η)) < ε / 4 := by
    have hmb2 : 2 ≤ (m : ℝ) ^ β := by rw [hsplit]; nlinarith
    have hden : (m : ℝ) ^ β / 4 ≤ (2 ^ k0 - 1) * (1 - η) := by
      have : (m : ℝ) ^ β / 2 ≤ 2 ^ k0 - 1 := by linarith
      nlinarith
    have hpos : 0 < (m : ℝ) ^ β / 4 := by linarith
    calc (m : ℝ) / ((2 ^ k0 - 1) * (1 - η)) ≤ (m : ℝ) / ((m : ℝ) ^ β / 4) :=
          div_le_div_of_nonneg_left hmpos.le hpos hden
      _ = 4 / (m : ℝ) ^ (β - 1) := by rw [hsplit]; field_simp
      _ < ε / 4 := by
          rw [div_lt_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left hpwε hε.le
          rw [mul_div_cancel₀ _ hε.ne'] at this
          have e : ε / 4 * (m : ℝ) ^ (β - 1) = (ε * (m : ℝ) ^ (β - 1)) / 4 := by ring
          rw [e]; linarith
  -- E2, E3
  have hE2 : exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * ((1 - η) ^ 2 * (c * ℓ)))
      < ε / 4 := by
    refine lt_of_le_of_lt (exp_le_exp.mpr ?_) hexpD
    have hC : 0 < κ * ((1 - η) ^ 2 * c) := by positivity
    rw [div_le_iff₀ hC] at hl3
    have : ((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) = -κ := by rw [hκ]; ring
    rw [this]
    have e : -κ * ((1 - η) ^ 2 * (c * ℓ)) = -(ℓ * (κ * ((1 - η) ^ 2 * c))) := by ring
    rw [e]; linarith
  have hE3 : exp (-((1 + η) * (c * ℓ))) < ε / 4 := by
    refine lt_of_le_of_lt (exp_le_exp.mpr ?_) hexpD
    rw [div_le_iff₀ (by positivity)] at hl4
    have e : -((1 + η) * (c * ℓ)) = -(ℓ * ((1 + η) * c)) := by ring
    rw [e]; linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- The analytic input, stated precisely (a consequence of Siegel–Walfisz; see PLAN_ii.md). -/
def SWBlocks (α : ℝ) : Prop :=
  ∀ ε0 > 0, ∀ η > 0, ∀ᶠ m : ℕ in atTop, ∀ [NeZero m], GoodBlocks m α ε0 (α - 3 * ε0) η

set_option maxHeartbeats 1000000 in
/-- **Erdős 697 parts.ii, conditional on `SWBlocks α`.** Same shape as `erdos_697.parts.ii`. -/
theorem parts_ii_of_SW {α : ℝ} (hα : 1 / Real.log 2 < α) (hSW : SWBlocks α) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 < α * Real.log 2 := by rwa [div_lt_iff₀ hl2] at hα
  have hg : Tendsto (fun e : ℝ => (1 - e) * (α - 3 * e) * Real.log 2) (𝓝 0)
      (𝓝 (α * Real.log 2)) := by
    have : ContinuousAt (fun e : ℝ => (1 - e) * (α - 3 * e) * Real.log 2) 0 := by fun_prop
    simpa using this.tendsto
  have hα0 : 0 < α := by
    by_contra h; push_neg at h; nlinarith
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), (1 < (1 - e) * (α - 3 * e) * Real.log 2 ∧ e < 1 ∧
      e < α / 3) ∧ 0 < e := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    apply nhdsWithin_le_nhds
    exact (hg.eventually (lt_mem_nhds h1)).and
      ((gt_mem_nhds (by norm_num)).and (gt_mem_nhds (by linarith)))
  obtain ⟨ε0, ⟨hthr, hε1, hε3⟩, hε0⟩ := hev.exists
  exact parts_ii_of_goodBlocks hε0 hε1 (by linarith) hthr (hSW ε0 hε0)

end OMA.E697ii

end

section

/-!
# Erdős 697 parts.ii: Fourier core (needs no pointwise near-uniformity)

`g : κ → α` is a tuple of independent elements of a finite abelian group `α`
(written additively), coordinate `i` having law `μ i`.
`N g = #{T ⊆ κ : ∑_{i ∈ T} g i = 0}` (the empty set counts).

`coreF`: if `4 |α| ≤ 2^k` and `R ≤ 1/2`, then `P(N ≤ 1) ≤ 40 R`, where
`R = ∑_{(ψ,φ) ≠ (0,0)} ‖∏_i e i ψ φ‖` and `e i ψ φ = E[(1+ψ(g_i))(1+φ(g_i))]/4`.

This replaces the `(1 ± η)/|G|` pointwise hypotheses of `Core.core` by a Fourier
quantity, which is small under the weaker block conditions in `PLAN_ii.md` (Stage 2):
an L∞ bound `ν_i(a) ≤ C/|G|` (Brun–Titchmarsh with any m^{o(1)} loss) plus a one-sided
bound on the real part of the prime-character sums. Siegel's theorem is not needed.
-/

open Finset

namespace OMA.E697ii.FG

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

set_option maxHeartbeats 1000000 in
/-- weight of an outcome -/
def wt (μ : κ → α → ℝ) (g : κ → α) : ℝ := ∏ i, μ i (g i)

set_option maxHeartbeats 1000000 in
/-- number of `T ⊆ κ` (empty included) with `∑_{i∈T} g i = 0` -/
def N (g : κ → α) : ℕ :=
  ((univ : Finset (Finset (κ))).filter fun T => ∑ i ∈ T, g i = 0).card

set_option maxHeartbeats 1000000 in
/-- `E[(1+ψ(g_i))(1+φ(g_i))]/4` -/
noncomputable def e (μ : κ → α → ℝ) (i : κ) (ψ φ : AddChar α ℂ) : ℂ :=
  (∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a))) / 4

set_option maxHeartbeats 1000000 in
/-- the Fourier error term -/
noncomputable def R (μ : κ → α → ℝ) : ℝ :=
  ∑ p ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), ‖∏ i, e μ i p.1 p.2‖

set_option maxHeartbeats 1000000 in
lemma map_sum_prod (ψ : AddChar α ℂ) (g : κ → α) (T : Finset (κ)) :
    ψ (∑ i ∈ T, g i) = ∏ i ∈ T, ψ (g i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

set_option maxHeartbeats 1000000 in
lemma sum_subsets (ψ : AddChar α ℂ) (g : κ → α) :
    ∑ T : Finset (κ), ψ (∑ i ∈ T, g i) = ∏ i, (1 + ψ (g i)) := by
  have h := Finset.prod_add (fun i => ψ (g i)) (fun _ => (1 : ℂ)) (univ : Finset (κ))
  simp only [prod_const_one, mul_one, Finset.powerset_univ] at h
  simp_rw [map_sum_prod, add_comm (1 : ℂ)]
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- Fourier formula for `N`. -/
lemma N_eq (g : κ → α) :
    (N g : ℂ) = (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, ∏ i, (1 + ψ (g i)) := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : (Fintype.card α : ℂ) * N g = ∑ ψ : AddChar α ℂ, ∏ i, (1 + ψ (g i)) := by
    simp_rw [← sum_subsets]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [Finset.sum_ite, sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp [N]
  rw [← this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

set_option maxHeartbeats 1000000 in
lemma sum_wt_prod (μ : κ → α → ℝ) (F : κ → α → ℂ) :
    ∑ g : κ → α, (wt μ g : ℂ) * ∏ i, F i (g i) = ∏ i, ∑ a, (μ i a : ℂ) * F i a := by
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, wt]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; rw [← Finset.prod_mul_distrib]

set_option maxHeartbeats 1000000 in
/-- `E N` in Fourier form. -/
lemma EN_eq (μ : κ → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, ∏ i, ∑ a, (μ i a : ℂ) * (1 + ψ a) := by
  have h : ∀ g : κ → α, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, (wt μ g : ℂ) * ∏ i, (1 + ψ (g i)) := by
    intro g; rw [N_eq, ← mul_assoc, mul_comm (wt μ g : ℂ), mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun g _ => h g), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun ψ _ => sum_wt_prod μ (fun _ a => 1 + ψ a)

set_option maxHeartbeats 1000000 in
lemma N2_eq (g : κ → α) :
    ((N g : ℂ)) ^ 2 = (Fintype.card α : ℂ)⁻¹ ^ 2 *
      ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, ((1 + ψ (g i)) * (1 + φ (g i))) := by
  rw [N_eq, mul_pow, sq (∑ ψ : AddChar α ℂ, _), Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]

set_option maxHeartbeats 1000000 in
/-- `E N²` in Fourier form. -/
lemma EN2_eq (μ : κ → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        ∏ i, ∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a)) := by
  have h : ∀ g : κ → α, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        (wt μ g : ℂ) * ∏ i, ((1 + ψ (g i)) * (1 + φ (g i))) := by
    intro g
    rw [N2_eq, ← mul_assoc, mul_comm (wt μ g : ℂ), mul_assoc, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun g _ => h g), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun φ _ => sum_wt_prod μ (fun _ a => (1 + ψ a) * (1 + φ a))

set_option maxHeartbeats 1000000 in
lemma e_zero {μ : κ → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) (i : κ) :
    e μ i 0 0 = 1 := by
  unfold e
  simp only [AddChar.zero_apply]
  have : ∑ a, (μ i a : ℂ) * ((1 + 1) * (1 + 1)) = 4 * ((∑ a, μ i a : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [this, h1]; norm_num

set_option maxHeartbeats 1000000 in
lemma EN_e (μ : κ → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * 2 ^ Fintype.card κ * ∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0 := by
  rw [EN_eq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have : ∀ i, ∑ a, (μ i a : ℂ) * (1 + ψ a) = 2 * e μ i ψ 0 := by
    intro i; unfold e; simp only [AddChar.zero_apply]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

set_option maxHeartbeats 1000000 in
lemma EN2_e (μ : κ → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * 4 ^ Fintype.card κ * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        ∏ i, e μ i ψ φ := by
  rw [EN2_eq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have : ∀ i, ∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a)) = 4 * e μ i ψ φ := by
    intro i; unfold e; ring
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

set_option maxHeartbeats 1000000 in
lemma wt_nonneg {μ : κ → α → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (g : κ → α) :
    0 ≤ wt μ g := Finset.prod_nonneg fun i _ => h0 i (g i)

omit [AddCommGroup α] [DecidableEq α] in
set_option maxHeartbeats 1000000 in
lemma sum_wt {μ : κ → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) : ∑ g, wt μ g = 1 := by
  have := (Finset.prod_univ_sum (fun _ : κ => (univ : Finset α)) μ).symm
  simp only [Fintype.piFinset_univ] at this
  unfold wt; rw [this]; simp [h1]

set_option maxHeartbeats 1000000 in
/-- The terms `(ψ, 0)` with `ψ ≠ 0` are part of `R`. -/
lemma normA_le {μ : κ → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) :
    ‖(∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) - 1‖ ≤ R μ := by
  have hsplit : (∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) =
      1 + ∑ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0, ∏ i, e μ i ψ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]; simp [e_zero h1]
  rw [hsplit, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  unfold R
  have hinj : ∀ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0,
      ((ψ, (0 : AddChar α ℂ)) : AddChar α ℂ × AddChar α ℂ) ∈
        (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0) := by
    intro ψ hψ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hψ ⊢
    intro h; exact hψ (Prod.mk.inj h).1
  calc ∑ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0, ‖∏ i, e μ i ψ 0‖
      = ∑ p ∈ ((univ : Finset (AddChar α ℂ)).erase 0).map
          ⟨fun ψ => (ψ, (0 : AddChar α ℂ)), fun a b h => (Prod.mk.inj h).1⟩,
          ‖∏ i, e μ i p.1 p.2‖ := by rw [Finset.sum_map]; rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
        intro p hp
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
        obtain ⟨ψ, hψ, rfl⟩ := hp
        exact hinj ψ hψ

set_option maxHeartbeats 1000000 in
lemma normB_le {μ : κ → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) :
    ‖(∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) - 1‖ ≤ R μ := by
  have hsplit : (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) =
      1 + ∑ p ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), ∏ i, e μ i p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : AddChar α ℂ × AddChar α ℂ))]
    simp [e_zero h1]
  rw [hsplit, add_sub_cancel_left]
  exact norm_sum_le _ _

set_option maxHeartbeats 1000000 in
lemma ratio_le {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) : (1 + R) / (1 - R) ^ 2 ≤ 1 + 10 * R := by
  have h1 : 0 < (1 - R) ^ 2 := by nlinarith
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg hR0 (by linarith : (0:ℝ) ≤ 1 / 2 - R), mul_nonneg hR0 hR0,
    mul_nonneg (mul_nonneg hR0 hR0) (by linarith : (0:ℝ) ≤ 1 / 2 - R)]

set_option maxHeartbeats 1000000 in
/-- **Fourier core.** -/
theorem coreF {μ : κ → α → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hk : 4 * Fintype.card α ≤ 2 ^ Fintype.card κ) (hR : R μ ≤ 1 / 2) :
    ∑ g with N g ≤ 1, wt μ g ≤ 40 * R μ := by
  set c : ℝ := ((Fintype.card α : ℕ) : ℝ) with hc
  set K : ℝ := 2 ^ Fintype.card κ with hK
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hK0 : 0 < K := by positivity
  have hkK : 4 * c ≤ K := by rw [hc, hK]; exact_mod_cast hk
  set EN : ℝ := ∑ g, wt μ g * N g with hEN
  set EN2 : ℝ := ∑ g, wt μ g * (N g : ℝ) ^ 2 with hEN2
  have hR0 : 0 ≤ R μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  -- normalized moments
  have hA : |c * EN / K - 1| ≤ R μ := by
    have key : ((c * EN / K - 1 : ℝ) : ℂ) = (∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) - 1 := by
      have hEc : ((EN : ℝ) : ℂ) = ∑ g, (wt μ g : ℂ) * N g := by rw [hEN]; push_cast; rfl
      have h := EN_e μ
      rw [show ((c * EN / K - 1 : ℝ) : ℂ) = (c : ℂ) * (EN : ℂ) / (K : ℂ) - 1 by push_cast; ring,
        hEc, h]
      rw [hK, hc]; push_cast
      field_simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    exact normA_le h1
  have hB : |c ^ 2 * EN2 / K ^ 2 - 1| ≤ R μ := by
    have key : ((c ^ 2 * EN2 / K ^ 2 - 1 : ℝ) : ℂ) =
        (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) - 1 := by
      have hEc : ((EN2 : ℝ) : ℂ) = ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 := by
        rw [hEN2]; push_cast; rfl
      have h := EN2_e μ
      rw [show ((c ^ 2 * EN2 / K ^ 2 - 1 : ℝ) : ℂ) =
          (c : ℂ) ^ 2 * (EN2 : ℂ) / (K : ℂ) ^ 2 - 1 by push_cast; ring, hEc, h]
      rw [hK, hc]; push_cast
      rw [show (4 : ℂ) ^ Fintype.card κ = ((2 : ℂ) ^ Fintype.card κ) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    exact normB_le h1
  set x := c * EN / K with hx
  set y := c ^ 2 * EN2 / K ^ 2 with hy
  have hx1 : 1 - R μ ≤ x := by have := (abs_le.mp hA).1; linarith
  have hy1 : y ≤ 1 + R μ := by have := (abs_le.mp hB).2; linarith
  have hxpos : 1 / 2 ≤ x := by linarith
  have hENx : EN = x * (K / c) := by rw [hx]; field_simp
  have hEN2y : EN2 = y * (K / c) ^ 2 := by rw [hy]; field_simp
  have ht : 4 ≤ K / c := by rw [le_div_iff₀ hc0]; linarith
  have hEN_ge : 2 ≤ EN := by rw [hENx]; nlinarith
  -- Chebyshev
  have hvar : ∑ g, wt μ g * (EN - N g) ^ 2 = EN2 - EN ^ 2 := by
    have e1 : ∑ g, wt μ g * (EN - N g) ^ 2 =
        EN ^ 2 * ∑ g, wt μ g - 2 * EN * EN + EN2 := by
      rw [hEN2, Finset.mul_sum, hEN, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [e1, sum_wt h1]; ring
  have hpt : ∀ g ∈ (univ : Finset (κ → α)).filter (fun g => N g ≤ 1),
      wt μ g ≤ wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 := by
    intro g hg
    have hNg : (N g : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hg).2
    have hpos : 0 < (EN - 1) ^ 2 := by nlinarith
    rw [le_div_iff₀ hpos]
    have : (EN - 1) ^ 2 ≤ (EN - N g) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (wt_nonneg h0 g)
  calc ∑ g with N g ≤ 1, wt μ g
      ≤ ∑ g with N g ≤ 1, wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 := Finset.sum_le_sum hpt
    _ ≤ ∑ g, wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun g _ _ => div_nonneg (mul_nonneg (wt_nonneg h0 g) (sq_nonneg _)) (sq_nonneg _))
    _ = (EN2 - EN ^ 2) / (EN - 1) ^ 2 := by rw [← Finset.sum_div, hvar]
    _ ≤ 4 * ((1 + R μ) / (1 - R μ) ^ 2 - 1) := by
        rw [hEN2y, hENx]
        set t := K / c
        have htp : 0 < t := by linarith
        have hR1 : 0 < (1 - R μ) ^ 2 := by nlinarith
        have hgoal0 : 0 ≤ 4 * ((1 + R μ) / (1 - R μ) ^ 2 - 1) := by
          have : 1 ≤ (1 + R μ) / (1 - R μ) ^ 2 := by
            rw [le_div_iff₀ hR1]; nlinarith
          linarith
        rcases le_or_gt (y * t ^ 2 - (x * t) ^ 2) 0 with hneg | hpos
        · exact (div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)).trans hgoal0
        · have hden : (x * t / 2) ^ 2 ≤ (x * t - 1) ^ 2 := by
            have : x * t / 2 ≤ x * t - 1 := by nlinarith
            have h0' : 0 ≤ x * t / 2 := by positivity
            nlinarith
          have hpos2 : 0 < (x * t / 2) ^ 2 := by positivity
          have hx2 : (1 - R μ) ^ 2 ≤ x ^ 2 := by nlinarith
          have hyx : y / x ^ 2 ≤ (1 + R μ) / (1 - R μ) ^ 2 :=
            div_le_div₀ (by linarith) hy1 hR1 hx2
          calc (y * t ^ 2 - (x * t) ^ 2) / (x * t - 1) ^ 2
              ≤ (y * t ^ 2 - (x * t) ^ 2) / (x * t / 2) ^ 2 :=
                div_le_div_of_nonneg_left hpos.le hpos2 hden
            _ = 4 * (y / x ^ 2 - 1) := by field_simp; ring
            _ ≤ _ := by linarith
    _ ≤ 40 * R μ := by have := ratio_le hR0 hR; linarith

end OMA.E697ii.FG

end

section

/-!
# Erdős 697 parts.ii: Fourier core (needs no pointwise near-uniformity)

`g : Fin k → α` is a tuple of independent elements of a finite abelian group `α`
(written additively), coordinate `i` having law `μ i`.
`N g = #{T ⊆ Fin k : ∑_{i ∈ T} g i = 0}` (the empty set counts).

`coreF`: if `4 |α| ≤ 2^k` and `R ≤ 1/2`, then `P(N ≤ 1) ≤ 40 R`, where
`R = ∑_{(ψ,φ) ≠ (0,0)} ‖∏_i e i ψ φ‖` and `e i ψ φ = E[(1+ψ(g_i))(1+φ(g_i))]/4`.

This replaces the `(1 ± η)/|G|` pointwise hypotheses of `Core.core` by a Fourier
quantity, which is small under the weaker block conditions in `PLAN_ii.md` (Stage 2):
an L∞ bound `ν_i(a) ≤ C/|G|` (Brun–Titchmarsh with any m^{o(1)} loss) plus a one-sided
bound on the real part of the prime-character sums. Siegel's theorem is not needed.
-/

open Finset

namespace OMA.E697ii.F

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]

set_option maxHeartbeats 1000000 in
/-- weight of an outcome -/
def wt {k : ℕ} (μ : Fin k → α → ℝ) (g : Fin k → α) : ℝ := ∏ i, μ i (g i)

set_option maxHeartbeats 1000000 in
/-- number of `T ⊆ Fin k` (empty included) with `∑_{i∈T} g i = 0` -/
def N {k : ℕ} (g : Fin k → α) : ℕ :=
  ((univ : Finset (Finset (Fin k))).filter fun T => ∑ i ∈ T, g i = 0).card

set_option maxHeartbeats 1000000 in
/-- `E[(1+ψ(g_i))(1+φ(g_i))]/4` -/
noncomputable def e {k : ℕ} (μ : Fin k → α → ℝ) (i : Fin k) (ψ φ : AddChar α ℂ) : ℂ :=
  (∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a))) / 4

set_option maxHeartbeats 1000000 in
/-- the Fourier error term -/
noncomputable def R {k : ℕ} (μ : Fin k → α → ℝ) : ℝ :=
  ∑ p ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), ‖∏ i, e μ i p.1 p.2‖

set_option maxHeartbeats 1000000 in
lemma map_sum_prod (ψ : AddChar α ℂ) {k : ℕ} (g : Fin k → α) (T : Finset (Fin k)) :
    ψ (∑ i ∈ T, g i) = ∏ i ∈ T, ψ (g i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

set_option maxHeartbeats 1000000 in
lemma sum_subsets (ψ : AddChar α ℂ) {k : ℕ} (g : Fin k → α) :
    ∑ T : Finset (Fin k), ψ (∑ i ∈ T, g i) = ∏ i, (1 + ψ (g i)) := by
  have h := Finset.prod_add (fun i => ψ (g i)) (fun _ => (1 : ℂ)) (univ : Finset (Fin k))
  simp only [prod_const_one, mul_one, Finset.powerset_univ] at h
  simp_rw [map_sum_prod, add_comm (1 : ℂ)]
  exact h.symm

set_option maxHeartbeats 1000000 in
/-- Fourier formula for `N`. -/
lemma N_eq {k : ℕ} (g : Fin k → α) :
    (N g : ℂ) = (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, ∏ i, (1 + ψ (g i)) := by
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : (Fintype.card α : ℂ) * N g = ∑ ψ : AddChar α ℂ, ∏ i, (1 + ψ (g i)) := by
    simp_rw [← sum_subsets]
    rw [Finset.sum_comm]
    simp_rw [AddChar.sum_apply_eq_ite]
    rw [Finset.sum_ite, sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp [N]
  rw [← this, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

set_option maxHeartbeats 1000000 in
lemma sum_wt_prod {k : ℕ} (μ : Fin k → α → ℝ) (F : Fin k → α → ℂ) :
    ∑ g : Fin k → α, (wt μ g : ℂ) * ∏ i, F i (g i) = ∏ i, ∑ a, (μ i a : ℂ) * F i a := by
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, wt]
  refine Finset.sum_congr rfl fun g _ => ?_
  push_cast; rw [← Finset.prod_mul_distrib]

set_option maxHeartbeats 1000000 in
/-- `E N` in Fourier form. -/
lemma EN_eq {k : ℕ} (μ : Fin k → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, ∏ i, ∑ a, (μ i a : ℂ) * (1 + ψ a) := by
  have h : ∀ g : Fin k → α, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * ∑ ψ : AddChar α ℂ, (wt μ g : ℂ) * ∏ i, (1 + ψ (g i)) := by
    intro g; rw [N_eq, ← mul_assoc, mul_comm (wt μ g : ℂ), mul_assoc, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun g _ => h g), ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun ψ _ => sum_wt_prod μ (fun _ a => 1 + ψ a)

set_option maxHeartbeats 1000000 in
lemma N2_eq {k : ℕ} (g : Fin k → α) :
    ((N g : ℂ)) ^ 2 = (Fintype.card α : ℂ)⁻¹ ^ 2 *
      ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, ((1 + ψ (g i)) * (1 + φ (g i))) := by
  rw [N_eq, mul_pow, sq (∑ ψ : AddChar α ℂ, _), Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]

set_option maxHeartbeats 1000000 in
/-- `E N²` in Fourier form. -/
lemma EN2_eq {k : ℕ} (μ : Fin k → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        ∏ i, ∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a)) := by
  have h : ∀ g : Fin k → α, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        (wt μ g : ℂ) * ∏ i, ((1 + ψ (g i)) * (1 + φ (g i))) := by
    intro g
    rw [N2_eq, ← mul_assoc, mul_comm (wt μ g : ℂ), mul_assoc, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun g _ => h g), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun φ _ => sum_wt_prod μ (fun _ a => (1 + ψ a) * (1 + φ a))

set_option maxHeartbeats 1000000 in
lemma e_zero {k : ℕ} {μ : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) (i : Fin k) :
    e μ i 0 0 = 1 := by
  unfold e
  simp only [AddChar.zero_apply]
  have : ∑ a, (μ i a : ℂ) * ((1 + 1) * (1 + 1)) = 4 * ((∑ a, μ i a : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [this, h1]; norm_num

set_option maxHeartbeats 1000000 in
lemma EN_e {k : ℕ} (μ : Fin k → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * N g =
      (Fintype.card α : ℂ)⁻¹ * 2 ^ k * ∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0 := by
  rw [EN_eq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have : ∀ i, ∑ a, (μ i a : ℂ) * (1 + ψ a) = 2 * e μ i ψ 0 := by
    intro i; unfold e; simp only [AddChar.zero_apply]
    rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1000000 in
lemma EN2_e {k : ℕ} (μ : Fin k → α → ℝ) :
    ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 =
      (Fintype.card α : ℂ)⁻¹ ^ 2 * 4 ^ k * ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ,
        ∏ i, e μ i ψ φ := by
  rw [EN2_eq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have : ∀ i, ∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a)) = 4 * e μ i ψ φ := by
    intro i; unfold e; ring
  simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

set_option maxHeartbeats 1000000 in
lemma wt_nonneg {k : ℕ} {μ : Fin k → α → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (g : Fin k → α) :
    0 ≤ wt μ g := Finset.prod_nonneg fun i _ => h0 i (g i)

omit [AddCommGroup α] [DecidableEq α] in
set_option maxHeartbeats 1000000 in
lemma sum_wt {k : ℕ} {μ : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) : ∑ g, wt μ g = 1 := by
  have := (Finset.prod_univ_sum (fun _ : Fin k => (univ : Finset α)) μ).symm
  simp only [Fintype.piFinset_univ] at this
  unfold wt; rw [this]; simp [h1]

set_option maxHeartbeats 1000000 in
/-- The terms `(ψ, 0)` with `ψ ≠ 0` are part of `R`. -/
lemma normA_le {k : ℕ} {μ : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) :
    ‖(∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) - 1‖ ≤ R μ := by
  have hsplit : (∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) =
      1 + ∑ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0, ∏ i, e μ i ψ 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]; simp [e_zero h1]
  rw [hsplit, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  unfold R
  have hinj : ∀ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0,
      ((ψ, (0 : AddChar α ℂ)) : AddChar α ℂ × AddChar α ℂ) ∈
        (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0) := by
    intro ψ hψ
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hψ ⊢
    intro h; exact hψ (Prod.mk.inj h).1
  calc ∑ ψ ∈ (univ : Finset (AddChar α ℂ)).erase 0, ‖∏ i, e μ i ψ 0‖
      = ∑ p ∈ ((univ : Finset (AddChar α ℂ)).erase 0).map
          ⟨fun ψ => (ψ, (0 : AddChar α ℂ)), fun a b h => (Prod.mk.inj h).1⟩,
          ‖∏ i, e μ i p.1 p.2‖ := by rw [Finset.sum_map]; rfl
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
        intro p hp
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
        obtain ⟨ψ, hψ, rfl⟩ := hp
        exact hinj ψ hψ

set_option maxHeartbeats 1000000 in
lemma normB_le {k : ℕ} {μ : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) :
    ‖(∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) - 1‖ ≤ R μ := by
  have hsplit : (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) =
      1 + ∑ p ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), ∏ i, e μ i p.1 p.2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : AddChar α ℂ × AddChar α ℂ))]
    simp [e_zero h1]
  rw [hsplit, add_sub_cancel_left]
  exact norm_sum_le _ _

set_option maxHeartbeats 1000000 in
lemma ratio_le {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / 2) : (1 + R) / (1 - R) ^ 2 ≤ 1 + 10 * R := by
  have h1 : 0 < (1 - R) ^ 2 := by nlinarith
  rw [div_le_iff₀ h1]
  nlinarith [mul_nonneg hR0 (by linarith : (0:ℝ) ≤ 1 / 2 - R), mul_nonneg hR0 hR0,
    mul_nonneg (mul_nonneg hR0 hR0) (by linarith : (0:ℝ) ≤ 1 / 2 - R)]

set_option maxHeartbeats 1000000 in
/-- **Fourier core.** -/
theorem coreF {k : ℕ} {μ : Fin k → α → ℝ} (h0 : ∀ i a, 0 ≤ μ i a) (h1 : ∀ i, ∑ a, μ i a = 1)
    (hk : 4 * Fintype.card α ≤ 2 ^ k) (hR : R μ ≤ 1 / 2) :
    ∑ g with N g ≤ 1, wt μ g ≤ 40 * R μ := by
  set c : ℝ := ((Fintype.card α : ℕ) : ℝ) with hc
  set K : ℝ := 2 ^ k with hK
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast Fintype.card_pos
  have hK0 : 0 < K := by positivity
  have hkK : 4 * c ≤ K := by rw [hc, hK]; exact_mod_cast hk
  set EN : ℝ := ∑ g, wt μ g * N g with hEN
  set EN2 : ℝ := ∑ g, wt μ g * (N g : ℝ) ^ 2 with hEN2
  have hR0 : 0 ≤ R μ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  -- normalized moments
  have hA : |c * EN / K - 1| ≤ R μ := by
    have key : ((c * EN / K - 1 : ℝ) : ℂ) = (∑ ψ : AddChar α ℂ, ∏ i, e μ i ψ 0) - 1 := by
      have hEc : ((EN : ℝ) : ℂ) = ∑ g, (wt μ g : ℂ) * N g := by rw [hEN]; push_cast; rfl
      have h := EN_e μ
      rw [show ((c * EN / K - 1 : ℝ) : ℂ) = (c : ℂ) * (EN : ℂ) / (K : ℂ) - 1 by push_cast; ring,
        hEc, h]
      rw [hK, hc]; push_cast
      field_simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    exact normA_le h1
  have hB : |c ^ 2 * EN2 / K ^ 2 - 1| ≤ R μ := by
    have key : ((c ^ 2 * EN2 / K ^ 2 - 1 : ℝ) : ℂ) =
        (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, ∏ i, e μ i ψ φ) - 1 := by
      have hEc : ((EN2 : ℝ) : ℂ) = ∑ g, (wt μ g : ℂ) * (N g : ℂ) ^ 2 := by
        rw [hEN2]; push_cast; rfl
      have h := EN2_e μ
      rw [show ((c ^ 2 * EN2 / K ^ 2 - 1 : ℝ) : ℂ) =
          (c : ℂ) ^ 2 * (EN2 : ℂ) / (K : ℂ) ^ 2 - 1 by push_cast; ring, hEc, h]
      rw [hK, hc]; push_cast
      rw [show (4 : ℂ) ^ k = ((2 : ℂ) ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
    exact normB_le h1
  set x := c * EN / K with hx
  set y := c ^ 2 * EN2 / K ^ 2 with hy
  have hx1 : 1 - R μ ≤ x := by have := (abs_le.mp hA).1; linarith
  have hy1 : y ≤ 1 + R μ := by have := (abs_le.mp hB).2; linarith
  have hxpos : 1 / 2 ≤ x := by linarith
  have hENx : EN = x * (K / c) := by rw [hx]; field_simp
  have hEN2y : EN2 = y * (K / c) ^ 2 := by rw [hy]; field_simp
  have ht : 4 ≤ K / c := by rw [le_div_iff₀ hc0]; linarith
  have hEN_ge : 2 ≤ EN := by rw [hENx]; nlinarith
  -- Chebyshev
  have hvar : ∑ g, wt μ g * (EN - N g) ^ 2 = EN2 - EN ^ 2 := by
    have e1 : ∑ g, wt μ g * (EN - N g) ^ 2 =
        EN ^ 2 * ∑ g, wt μ g - 2 * EN * EN + EN2 := by
      rw [hEN2, Finset.mul_sum, hEN, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    rw [e1, sum_wt h1]; ring
  have hpt : ∀ g ∈ (univ : Finset (Fin k → α)).filter (fun g => N g ≤ 1),
      wt μ g ≤ wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 := by
    intro g hg
    have hNg : (N g : ℝ) ≤ 1 := by exact_mod_cast (Finset.mem_filter.mp hg).2
    have hpos : 0 < (EN - 1) ^ 2 := by nlinarith
    rw [le_div_iff₀ hpos]
    have : (EN - 1) ^ 2 ≤ (EN - N g) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (wt_nonneg h0 g)
  calc ∑ g with N g ≤ 1, wt μ g
      ≤ ∑ g with N g ≤ 1, wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 := Finset.sum_le_sum hpt
    _ ≤ ∑ g, wt μ g * (EN - N g) ^ 2 / (EN - 1) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun g _ _ => div_nonneg (mul_nonneg (wt_nonneg h0 g) (sq_nonneg _)) (sq_nonneg _))
    _ = (EN2 - EN ^ 2) / (EN - 1) ^ 2 := by rw [← Finset.sum_div, hvar]
    _ ≤ 4 * ((1 + R μ) / (1 - R μ) ^ 2 - 1) := by
        rw [hEN2y, hENx]
        set t := K / c
        have htp : 0 < t := by linarith
        have hR1 : 0 < (1 - R μ) ^ 2 := by nlinarith
        have hgoal0 : 0 ≤ 4 * ((1 + R μ) / (1 - R μ) ^ 2 - 1) := by
          have : 1 ≤ (1 + R μ) / (1 - R μ) ^ 2 := by
            rw [le_div_iff₀ hR1]; nlinarith
          linarith
        rcases le_or_gt (y * t ^ 2 - (x * t) ^ 2) 0 with hneg | hpos
        · exact (div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)).trans hgoal0
        · have hden : (x * t / 2) ^ 2 ≤ (x * t - 1) ^ 2 := by
            have : x * t / 2 ≤ x * t - 1 := by nlinarith
            have h0' : 0 ≤ x * t / 2 := by positivity
            nlinarith
          have hpos2 : 0 < (x * t / 2) ^ 2 := by positivity
          have hx2 : (1 - R μ) ^ 2 ≤ x ^ 2 := by nlinarith
          have hyx : y / x ^ 2 ≤ (1 + R μ) / (1 - R μ) ^ 2 :=
            div_le_div₀ (by linarith) hy1 hR1 hx2
          calc (y * t ^ 2 - (x * t) ^ 2) / (x * t - 1) ^ 2
              ≤ (y * t ^ 2 - (x * t) ^ 2) / (x * t / 2) ^ 2 :=
                div_le_div_of_nonneg_left hpos.le hpos2 hden
            _ = 4 * (y / x ^ 2 - 1) := by field_simp; ring
            _ ≤ _ := by linarith
    _ ≤ 40 * R μ := by have := ratio_le hR0 hR; linarith

/-! ### Exponential tilt for the random set of selected blocks -/

omit [AddCommGroup α] [Fintype α] [DecidableEq α] in
set_option maxHeartbeats 1000000 in
/-- Blocks are selected independently with probabilities `s j`. For `u ≥ 1` and `c ≥ 0`:
`E[1[|H| ≥ k0] ∏_{j∈H} c j] ≤ u^{-k0} ∏_j (1 - s j + s j u c j)`. -/
theorem tilt {J : ℕ} (s c : Fin J → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1)
    (hc : ∀ j, 0 ≤ c j) {u : ℝ} (hu : 1 ≤ u) (k0 : ℕ) :
    ∑ H : Finset (Fin J), (∏ j ∈ H, s j) * (∏ j ∈ univ \ H, (1 - s j)) *
        (if k0 ≤ H.card then ∏ j ∈ H, c j else 0) ≤
      (u ^ k0)⁻¹ * ∏ j, (1 - s j + s j * u * c j) := by
  have hu0 : 0 < u := by linarith
  have hprod : ∏ j, (1 - s j + s j * u * c j) =
      ∑ H : Finset (Fin J), (∏ j ∈ H, s j * u * c j) * ∏ j ∈ univ \ H, (1 - s j) := by
    have h := Finset.prod_add (fun j => s j * u * c j) (fun j => 1 - s j) (univ : Finset (Fin J))
    rw [Finset.powerset_univ] at h
    rw [← h]; refine Finset.prod_congr rfl fun j _ => by ring
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  have hA : 0 ≤ ∏ j ∈ H, s j := Finset.prod_nonneg fun j _ => hs0 j
  have hB : 0 ≤ ∏ j ∈ univ \ H, (1 - s j) := Finset.prod_nonneg fun j _ => by linarith [hs1 j]
  have hC : 0 ≤ ∏ j ∈ H, c j := Finset.prod_nonneg fun j _ => hc j
  split_ifs with hk
  · have hpow : (u ^ k0)⁻¹ * u ^ H.card ≥ 1 := by
      rw [ge_iff_le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ hu hk
    have e1 : ∏ j ∈ H, s j * u * c j = (∏ j ∈ H, s j) * u ^ H.card * ∏ j ∈ H, c j := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    rw [e1]
    have hX : 0 ≤ (∏ j ∈ H, s j) * (∏ j ∈ univ \ H, (1 - s j)) * ∏ j ∈ H, c j :=
      mul_nonneg (mul_nonneg hA hB) hC
    nlinarith [mul_le_mul_of_nonneg_left hpow hX]
  · rw [mul_zero]
    have : 0 ≤ ∏ j ∈ H, s j * u * c j :=
      Finset.prod_nonneg fun j _ => mul_nonneg (mul_nonneg (hs0 j) hu0.le) (hc j)
    positivity

omit [AddCommGroup α] [Fintype α] [DecidableEq α] in
set_option maxHeartbeats 1000000 in
/-- `∏ (1 - s + s u c) ≤ exp (∑ s (u c - 1))`. -/
lemma prod_tilt_le_exp {J : ℕ} (s c : Fin J → ℝ) (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1)
    (hc : ∀ j, 0 ≤ c j) {u : ℝ} (hu : 1 ≤ u) :
    ∏ j, (1 - s j + s j * u * c j) ≤ Real.exp (∑ j, s j * (u * c j - 1)) := by
  rw [Real.exp_sum]
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · have := hs1 j; have := mul_nonneg (mul_nonneg (hs0 j) (by linarith : (0:ℝ) ≤ u)) (hc j)
    linarith
  · have := Real.add_one_le_exp (s j * (u * c j - 1)); linarith

/-! ### Single-law Fourier facts -/

set_option maxHeartbeats 1000000 in
/-- Fourier coefficient of a law. -/
noncomputable def hat (ν : α → ℝ) (ψ : AddChar α ℂ) : ℂ := ∑ a, (ν a : ℂ) * ψ a

set_option maxHeartbeats 1000000 in
lemma conj_apply (ψ : AddChar α ℂ) (a : α) : (starRingEnd ℂ) (ψ a) = ψ (-a) := by
  rw [← AddChar.inv_apply_eq_conj, AddChar.map_neg_eq_inv]

set_option maxHeartbeats 1000000 in
/-- **Parseval**: `∑_ψ |ν̂ ψ|² = |α| ∑_a ν(a)²`. -/
lemma parseval (ν : α → ℝ) :
    ∑ ψ : AddChar α ℂ, ‖hat ν ψ‖ ^ 2 = Fintype.card α * ∑ a, ν a ^ 2 := by
  have key : ∀ ψ : AddChar α ℂ, (‖hat ν ψ‖ : ℂ) ^ 2 =
      ∑ a, ∑ b, (ν a : ℂ) * ν b * ψ (a - b) := by
    intro ψ
    rw [← Complex.mul_conj', hat, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_apply, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  apply Complex.ofReal_injective
  push_cast
  rw [Finset.sum_congr rfl (fun ψ _ => key ψ), Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro b _ hb; simp [Ne.symm hb]
  · simp

set_option maxHeartbeats 1000000 in
/-- The pair weight expands into Fourier coefficients. -/
lemma e_expand {k : ℕ} {μ : Fin k → α → ℝ} (h1 : ∀ i, ∑ a, μ i a = 1) (i : Fin k)
    (ψ φ : AddChar α ℂ) :
    4 * e μ i ψ φ = 1 + hat (μ i) ψ + hat (μ i) φ + hat (μ i) (ψ + φ) := by
  unfold e hat
  have h1' : ∑ a, (μ i a : ℂ) = 1 := by exact_mod_cast h1 i
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℂ) ≠ 0)]
  simp only [AddChar.add_apply]
  have h : ∀ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a)) =
      μ i a + μ i a * ψ a + μ i a * φ a + μ i a * (ψ a * φ a) := fun a => by ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1']

set_option maxHeartbeats 1000000 in
/-- `‖e‖ ≤ (3 + Re ν̂ψ)/4` (decay for any `ψ`, used for the boundedly many bad pairs). -/
lemma norm_e_le_re {k : ℕ} {μ : Fin k → α → ℝ} (h0 : ∀ i a, 0 ≤ μ i a)
    (h1 : ∀ i, ∑ a, μ i a = 1) (i : Fin k) (ψ φ : AddChar α ℂ) :
    ‖e μ i ψ φ‖ ≤ (3 + (hat (μ i) ψ).re) / 4 := by
  have hpt : ∀ a, ‖(1 + ψ a) * (1 + φ a)‖ / 4 ≤ (3 + (ψ a).re) / 4 := by
    intro a
    have hψ : ‖ψ a‖ = 1 := AddChar.norm_apply ψ a
    have hφ : ‖1 + φ a‖ ≤ 2 := by
      calc ‖1 + φ a‖ ≤ ‖(1:ℂ)‖ + ‖φ a‖ := norm_add_le _ _
        _ = 2 := by rw [AddChar.norm_apply]; norm_num
    have hsq : ‖1 + ψ a‖ ^ 2 = 2 + 2 * (ψ a).re := by
      have h2 := Complex.normSq_eq_norm_sq (ψ a)
      rw [hψ, Complex.normSq_apply] at h2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith
    have hn : 0 ≤ ‖1 + ψ a‖ := norm_nonneg _
    rw [norm_mul]
    have : ‖1 + ψ a‖ * ‖1 + φ a‖ ≤ ‖1 + ψ a‖ * 2 := mul_le_mul_of_nonneg_left hφ hn
    nlinarith [sq_nonneg (‖1 + ψ a‖ - 2)]
  unfold e hat
  rw [norm_div, Complex.norm_ofNat]
  calc ‖∑ a, (μ i a : ℂ) * ((1 + ψ a) * (1 + φ a))‖ / 4
      ≤ (∑ a, μ i a * ‖(1 + ψ a) * (1 + φ a)‖) / 4 := by
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i a)]
    _ = ∑ a, μ i a * (‖(1 + ψ a) * (1 + φ a)‖ / 4) := by rw [Finset.sum_div]; simp [mul_div_assoc]
    _ ≤ ∑ a, μ i a * ((3 + (ψ a).re) / 4) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (h0 i a)
    _ = (3 + (∑ a, (μ i a : ℂ) * ψ a).re) / 4 := by
        rw [Complex.re_sum]
        simp only [Complex.re_ofReal_mul]
        have h : ∀ a, μ i a * ((3 + (ψ a).re) / 4) = 3 / 4 * μ i a + 1 / 4 * (μ i a * (ψ a).re) :=
          fun a => by ring
        rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, h1 i]
        ring

end OMA.E697ii.F


end

section

/-!
# Erdős 697 parts.ii — the interface between the reduction and the analytic lemmas

STATUS: IFACE READY (2026-11-30). Mathlib-only file; compiles standalone.

Who provides what
* fork B (lemmas/erdos697/partsii/w2/) proves `W2_iface` — UNCHANGED from the coordinator's form.
* fork C (lemmas/erdos697/partsii/w1/) proves `W1_iface` — CHANGED, see below.
* the assembly lead (work/e697/ii3/) proves `goodBlocksFSeq_of_iface : W1_iface → W2_iface → GoodBlocksFSeq α`
  (greedy blocks `x ↦ x^(1+η')`, the AddChar ↔ DirichletCharacter bridge on `(ZMod m)ˣ`,
  `1/p` vs `1/(p-1)`), and `parts_ii_of_goodBlocksF : GoodBlocksFSeq α → parts.ii`.

CHANGES vs. the coordinator's W1 form (please match exactly):
1. The block-mass lower bound is `(1 - η) * log (1 + η)` (two-sided Mertens with o(1) error),
   not `η / 2`. A factor-2 loss in the total mass would destroy the threshold `α > 1/log 2`.
2. An upper bound `≤ (1 + η) * log (1 + η)` on the block mass is added.
3. `η < 1` is assumed; `y = ⌊x^(1+η)⌋₊`; the residue condition is on units `a : (ZMod m)ˣ`.
Both mass bounds are Mertens' second theorem `∑_{p ≤ t} 1/p = log log t + M + O(1/log t)`,
applied at `t = x` and `t = x^(1+η)` with `x ≥ exp(m^ε0)` large.
-/

open Finset Real Filter

namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
/-- **(B) one-sided character bias.** Euler-product route: `Re ∑_{p ≤ t} χ(p)/p ≤ log |L(σ,χ)| + O(1)`
with `|L(σ,χ)| ≤ log m + 2` (partial summation), then subtract `∑_{p ≤ x1} 1/p ≤ log log x1 + O(1)`. -/
def W2_iface : Prop :=
  ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
    ∀ x1 x2 : ℕ, 2 ≤ x1 → x1 ≤ x2 →
      (∑ p ∈ (Finset.Ioc x1 x2).filter Nat.Prime, χ (p : ZMod m) / (p : ℂ)).re ≤
        Real.log (Real.log m + 2) + Real.log (Real.log x1 + 1) + C

set_option maxHeartbeats 1000000 in
/-- **(C) block distribution.** On one block `x < p ≤ y = ⌊x^(1+η)⌋₊` with `x ≥ exp(m^ε0)`:
Brun–Titchmarsh with an `m^κ` loss, and two-sided Mertens for the block mass. -/
def W1_iface : Prop :=
  ∀ κ > (0 : ℝ), ∀ η > (0 : ℝ), η < 1 → ∀ ε0 > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    ∀ x : ℕ, Real.exp ((m : ℝ) ^ ε0) ≤ x →
      (∀ a : (ZMod m)ˣ,
        ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter (fun p : ℕ => p.Prime ∧ ((p : ZMod m) = (a : ZMod m))),
            (1 : ℝ) / p ≤
          (m : ℝ) ^ κ / Nat.totient m *
            ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p) ∧
      (1 - η) * Real.log (1 + η) ≤
        ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Ioc x ⌊(x : ℝ) ^ (1 + η)⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
        (1 + η) * Real.log (1 + η)

set_option maxHeartbeats 1000000 in
/-- per-prime weight `1/(p-1)` (equal to `Glue.wp`) -/
noncomputable def wpF (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

set_option maxHeartbeats 1000000 in
/-- residue unit (equal to `Glue.ru`) -/
noncomputable def ruF (m p : ℕ) : (ZMod m)ˣ :=
  if h : Nat.Coprime p m then ZMod.unitOfCoprime p h else 1

set_option maxHeartbeats 1000000 in
/-- **Weak good block system** consumed by the reduction (replaces `GoodBlocks`):
(W1) an L∞ bound with loss `C`, (W2) a one-sided bias bound `ε` for every nontrivial character
of `(ZMod m)ˣ`; no lower bound per residue class. -/
def GoodBlocksF (m : ℕ) [NeZero m] (α ε0 c η C ε : ℝ) : Prop :=
  ∃ (R : Finset ℕ) (J : ℕ) (B : Fin J → Finset R),
    R.Nonempty ∧ (∀ p ∈ R, p.Prime ∧ m < p) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (Finset.univ.biUnion B = Finset.univ) ∧ (∀ j, (B j).Nonempty) ∧
    (∀ j (g : (ZMod m)ˣ), ∑ p ∈ (B j).filter (fun p : R => ruF m p = g), wpF p ≤
      C / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wpF p) ∧
    (∀ χ : AddChar (Additive (ZMod m)ˣ) ℂ, χ ≠ 0 →
      (∑ p : R, (wpF p : ℂ) * χ (Additive.ofMul (ruF m p))).re ≤ ε * ∑ p : R, wpF p) ∧
    (∀ p ∈ R, Real.log p ≤ (m : ℝ) ^ (α - ε0)) ∧
    (∀ j, ∑ p ∈ B j, wpF p ≤ η) ∧
    (1 - η) * (c * Real.log m) ≤ ∑ j, ∑ p ∈ B j, wpF p ∧
    ∑ j, ∑ p ∈ B j, wpF p ≤ (1 + η) * (c * Real.log m)

set_option maxHeartbeats 1000000 in
/-- the asymptotic family the reduction needs (`ε = 1/2`, loss `C = m^κ` for every `κ > 0`) -/
def GoodBlocksFSeq (α : ℝ) : Prop :=
  ∀ ε0 > (0 : ℝ), 8 * ε0 < α → ∀ κ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
    GoodBlocksF m α ε0 (α - 3 * ε0) η ((m : ℝ) ^ κ) (1 / 2)

/-
Planned theorems (assembly lead):
* `goodBlocksFSeq_of_iface (hα : 0 < α) (h1 : W1_iface) (h2 : W2_iface) : GoodBlocksFSeq α`
* `parts_ii_of_goodBlocksF (hα : 1 / Real.log 2 < α) (h : GoodBlocksFSeq α) :
     Tendsto (Erdos697.δ · α) atTop (𝓝 1)`
-/

end OMA.E697ii

end

section
/-!
# Erdős 697 parts.ii — conditioning with the Fourier core (`coreF`)

Replaces `cond_core` (pointwise `(1 ± η)` laws) by the Fourier bound: for each hit pattern `S`
with `4|G| ≤ 2^{|S|}`, the conditional failure probability is at most `40 · RS S`, where
`RS S = ∑_{(ψ,φ) ≠ (0,0)} ∏_{j ∈ S} ‖eF j ψ φ‖` (characters of `Additive G`).
-/

open Finset

namespace OMA.E697ii

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
variable {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P] [Inhabited P]

set_option maxHeartbeats 1000000 in
/-- normalised residue law of block `j` (on `Additive G`) -/
noncomputable def nu (r : P → G) (a : ι → Option P → ℝ) (j : ι) (g : Additive G) : ℝ :=
  (∑ p ∈ univ.filter (fun p => r p = Additive.toMul g), a j (some p)) / ∑ p, a j (some p)

set_option maxHeartbeats 1000000 in
/-- pair weight of block `j` -/
noncomputable def eF (r : P → G) (a : ι → Option P → ℝ) (j : ι)
    (ψ φ : AddChar (Additive G) ℂ) : ℂ :=
  (∑ g, (nu r a j g : ℂ) * ((1 + ψ g) * (1 + φ g))) / 4

set_option maxHeartbeats 1000000 in
/-- the Fourier error of a hit pattern -/
noncomputable def RS (r : P → G) (a : ι → Option P → ℝ) (S : Finset ι) : ℝ :=
  ∑ q ∈ (univ : Finset (AddChar (Additive G) ℂ × AddChar (Additive G) ℂ)).erase (0, 0),
    ∏ j ∈ S, ‖eF r a j q.1 q.2‖

set_option maxHeartbeats 1000000 in
lemma N_le_one_of_cntI {κ : Type*} [Fintype κ] [DecidableEq κ] (g : κ → G) (h : cntI g = 0) :
    FG.N (fun i => Additive.ofMul (g i)) ≤ 1 := by
  unfold cntI at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun T _ => by split_ifs <;> norm_num)] at h
  unfold FG.N
  have hsub : ((univ : Finset (Finset κ)).filter fun T =>
      ∑ i ∈ T, Additive.ofMul (g i) = 0) ⊆ {∅} := by
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.mem_singleton]
    by_contra hne
    have hT' : T ∈ (univ : Finset (Finset κ)).filter (·.Nonempty) := by
      simp [Finset.nonempty_iff_ne_empty, hne]
    have h1 := h T hT'
    have hp : ∏ i ∈ T, g i = 1 := by
      rw [← ofMul_prod] at hT; exact ofMul_eq_zero.mp hT
    rw [if_pos hp] at h1; exact one_ne_zero h1
  exact (Finset.card_le_card hsub).trans (by simp)

variable {r : P → G} {a : ι → Option P → ℝ}

set_option maxHeartbeats 1000000 in
/-- conditional failure probability for one hit pattern -/
lemma fail_S_le {κ : Type*} [Fintype κ] [DecidableEq κ] {μ : κ → G → ℝ}
    (h0 : ∀ s g, 0 ≤ μ s g) (h1 : ∀ s, ∑ g, μ s g = 1)
    (hk : 4 * Fintype.card G ≤ 2 ^ Fintype.card κ) :
    ∑ g : κ → G, (∏ s, μ s (g s)) * (if cntI g = 0 then (1:ℝ) else 0) ≤
      40 * FG.R (fun s (g : Additive G) => μ s (Additive.toMul g)) := by
  set μA : κ → Additive G → ℝ := fun s g => μ s (Additive.toMul g) with hμA
  have hA0 : ∀ s g, 0 ≤ μA s g := fun s g => h0 s _
  have hA1 : ∀ s, ∑ g, μA s g = 1 := fun s =>
    (Equiv.sum_comp Additive.toMul (μ s)).trans (h1 s)
  have hle : ∑ g : κ → G, (∏ s, μ s (g s)) * (if cntI g = 0 then (1:ℝ) else 0) ≤
      ∑ g with FG.N g ≤ 1, FG.wt μA g := by
    rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.piCongrRight fun _ => Additive.toMul)]
    refine Finset.sum_le_sum fun g' _ => ?_
    set g : κ → G := (Equiv.piCongrRight fun _ => Additive.toMul) g' with hg
    have hg' : g' = fun i => Additive.ofMul (g i) := by funext i; simp [hg]
    have hw : 0 ≤ ∏ s, μ s (g s) := Finset.prod_nonneg fun s _ => h0 s _
    by_cases hc : cntI g = 0
    · have hN := N_le_one_of_cntI g hc
      rw [if_pos hc, mul_one]
      rw [← hg'] at hN
      rw [if_pos hN]; exact le_of_eq rfl
    · rw [if_neg hc, mul_zero]
      split_ifs
      · exact Finset.prod_nonneg fun s _ => hA0 s _
      · exact le_rfl
  refine hle.trans ?_
  have hR0 : 0 ≤ FG.R μA := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hR : FG.R μA ≤ 1 / 2
  · exact FG.coreF hA0 hA1 (by simpa using hk) hR
  · push_neg at hR
    have hs : ∑ g with FG.N g ≤ 1, FG.wt μA g ≤ 1 := by
      rw [← FG.sum_wt hA1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun g _ _ => FG.wt_nonneg hA0 g)
    linarith

set_option maxHeartbeats 1000000 in
theorem cond_coreF (ha0 : ∀ j x, 0 ≤ a j x) (ha1 : ∀ j, ∑ x, a j x = 1)
    (hpr : ∀ j, 0 < ∑ p, a j (some p)) {k0 : ℕ} (hk0 : 4 * Fintype.card G ≤ 2 ^ k0) :
    ∑ x, (∏ j, a j (x j)) * (if k0 ≤ (supp x).card ∧ cntS r x = 0 then 1 else 0) ≤
      ∑ S : Finset ι, ((∏ j ∈ S, ∑ p, a j (some p)) * ∏ j ∈ univ \ S, (1 - ∑ p, a j (some p))) *
        (if k0 ≤ S.card then 40 * RS r a S else 0) := by
  have hnone : ∀ j, a j none = 1 - ∑ p, a j (some p) := by
    intro j; have := ha1 j; rw [Fintype.sum_option] at this; linarith
  rw [← Finset.sum_fiberwise (s := univ) (g := supp)]
  refine Finset.sum_le_sum fun S _ => ?_
  rw [sum_supp S a]
  simp only [supp_ext, cntS_ext]
  have hP0 : 0 ≤ (∏ j ∈ univ \ S, a j none) := Finset.prod_nonneg fun j _ => ha0 _ _
  by_cases hk : k0 ≤ S.card
  · simp only [hk, true_and, if_true]
    have hpush := push S r (fun s p => a s (some p))
      (fun g => if cntI g = 0 then (1:ℝ) else 0)
    rw [hpush]
    set pr : S → ℝ := fun s => ∑ p, a s (some p)
    set μ : S → G → ℝ := fun s g =>
      (∑ p ∈ univ.filter (fun p => r p = g), a s (some p)) / pr s with hμ
    have hprS : ∀ s, 0 < pr s := fun s => hpr s
    have hν : ∀ g : S → G, (∏ s, ∑ p ∈ univ.filter (fun p => r p = g s), a s (some p)) =
        (∏ s, pr s) * ∏ s, μ s (g s) := by
      intro g; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => by
        simp only [μ]; field_simp [(hprS s).ne']
    simp_rw [hν, mul_assoc, ← Finset.mul_sum]
    have hμ0 : ∀ s g, 0 ≤ μ s g := fun s g =>
      div_nonneg (Finset.sum_nonneg fun p _ => ha0 _ _) (hprS s).le
    have hμ1 : ∀ s, ∑ g, μ s g = 1 := by
      intro s; simp only [μ]; rw [← Finset.sum_div, div_eq_one_iff_eq (hprS s).ne']
      exact Finset.sum_fiberwise (s := univ) (g := r) (f := fun p => a s (some p))
    have hk' : 4 * Fintype.card G ≤ 2 ^ Fintype.card S := by
      rw [Fintype.card_coe]
      exact hk0.trans (Nat.pow_le_pow_right (by norm_num) hk)
    have hf := fail_S_le hμ0 hμ1 hk'
    -- identify the Fourier error
    have hRid : FG.R (fun s (g : Additive G) => μ s (Additive.toMul g)) = RS r a S := by
      unfold FG.R RS
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [norm_prod, ← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun s _ => rfl
    rw [hRid] at hf
    have hPS : 0 ≤ ∏ s, pr s := Finset.prod_nonneg fun s _ => (hprS s).le
    have e1 : ∏ j ∈ univ \ S, a j none = ∏ j ∈ univ \ S, (1 - ∑ p, a j (some p)) :=
      Finset.prod_congr rfl fun j _ => hnone j
    have e2 : ∏ s, pr s = ∏ j ∈ S, ∑ p, a j (some p) := by
      rw [← Finset.prod_coe_sort S]
    calc (∏ j ∈ univ \ S, a j none) * ((∏ s, pr s) *
          ∑ g : S → G, (∏ s, μ s (g s)) * (if cntI g = 0 then (1:ℝ) else 0))
        ≤ (∏ j ∈ univ \ S, a j none) * ((∏ s, pr s) * (40 * RS r a S)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hPS) hP0
      _ = _ := by rw [e1, e2]; ring
  · simp only [hk, false_and, if_false, mul_zero, Finset.sum_const_zero]
    exact le_rfl

end OMA.E697ii

end

section
/-!
# Erdős 697 parts.ii — summing the Fourier error over pairs (pair classification)

Blocks `j : Fin J` are hit independently with probability `s j`; a hit block has residue law `ν j`
on the finite abelian group `α`. For a pair of characters `q = (ψ, φ)`,
`ee j ψ φ = E_{ν j}[(1+ψ)(1+φ)]/4`.

`fourier_sum`: under
* (W1) `ν j a ≤ C / |α|` (an L∞ bound, any loss `C`), and
* (W2) `Re ∑_j s_j ν̂_j(χ) ≤ ε S` for every `χ ≠ 0` (a one-sided bias bound), with `S = ∑_j s_j`,
we have, for every `τ > 0`,
`E[1[|H| ≥ k0] ∑_{q ≠ (0,0)} ∏_{j ∈ H} ‖ee j q‖] ≤
  |α|² 4^{-k0} e^{3√τ S} + 3|α|(1 + C/τ) 2^{-k0} e^{√τ S} + 3(1 + C/τ)² e^{(ε-1) S / 4}`.
-/

open Finset

namespace OMA.E697ii.FS

variable {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
variable {J : ℕ}

set_option maxHeartbeats 1000000 in
/-- pair weight -/
noncomputable def ee (ν : Fin J → α → ℝ) (j : Fin J) (ψ φ : AddChar α ℂ) : ℂ :=
  (∑ a, (ν j a : ℂ) * ((1 + ψ a) * (1 + φ a))) / 4

set_option maxHeartbeats 1000000 in
/-- block-hit weight of a set `H` -/
noncomputable def bwt (s : Fin J → ℝ) (H : Finset (Fin J)) : ℝ :=
  (∏ j ∈ H, s j) * ∏ j ∈ univ \ H, (1 - s j)

set_option maxHeartbeats 1000000 in
lemma hat_norm_le (ν : α → ℝ) (h0 : ∀ a, 0 ≤ ν a) (h1 : ∑ a, ν a = 1) (χ : AddChar α ℂ) :
    ‖F.hat ν χ‖ ≤ 1 := by
  unfold F.hat
  calc ‖∑ a, (ν a : ℂ) * χ a‖ ≤ ∑ a, ‖(ν a : ℂ) * χ a‖ := norm_sum_le _ _
    _ = ∑ a, ν a := Finset.sum_congr rfl fun a _ => by
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (h0 a)]
    _ = 1 := h1

set_option maxHeartbeats 1000000 in
lemma four_ee (ν : Fin J → α → ℝ) (h1 : ∀ j, ∑ a, ν j a = 1) (j : Fin J) (ψ φ : AddChar α ℂ) :
    4 * ee ν j ψ φ = 1 + F.hat (ν j) ψ + F.hat (ν j) φ + F.hat (ν j) (ψ + φ) := by
  unfold ee F.hat
  have h1' : ∑ a, (ν j a : ℂ) = 1 := by exact_mod_cast h1 j
  rw [mul_div_cancel₀ _ (by norm_num : (4:ℂ) ≠ 0)]
  simp only [AddChar.add_apply]
  have h : ∀ a, (ν j a : ℂ) * ((1 + ψ a) * (1 + φ a)) =
      ν j a + ν j a * ψ a + ν j a * φ a + ν j a * (ψ a * φ a) := fun a => by ring
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, h1']

set_option maxHeartbeats 1000000 in
lemma norm_ee_le (ν : Fin J → α → ℝ) (h1 : ∀ j, ∑ a, ν j a = 1) (j : Fin J)
    (ψ φ : AddChar α ℂ) :
    4 * ‖ee ν j ψ φ‖ ≤ 1 + ‖F.hat (ν j) ψ‖ + ‖F.hat (ν j) φ‖ + ‖F.hat (ν j) (ψ + φ)‖ := by
  have h := congrArg norm (four_ee ν h1 j ψ φ)
  rw [norm_mul, show ‖(4:ℂ)‖ = 4 by simp] at h
  rw [h]
  calc ‖1 + F.hat (ν j) ψ + F.hat (ν j) φ + F.hat (ν j) (ψ + φ)‖
      ≤ ‖1 + F.hat (ν j) ψ + F.hat (ν j) φ‖ + ‖F.hat (ν j) (ψ + φ)‖ := norm_add_le _ _
    _ ≤ ‖1 + F.hat (ν j) ψ‖ + ‖F.hat (ν j) φ‖ + ‖F.hat (ν j) (ψ + φ)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ‖(1:ℂ)‖ + ‖F.hat (ν j) ψ‖ + ‖F.hat (ν j) φ‖ + ‖F.hat (ν j) (ψ + φ)‖ := by
        gcongr; exact norm_add_le _ _
    _ = _ := by simp

set_option maxHeartbeats 1000000 in
lemma ee_comm (ν : Fin J → α → ℝ) (j : Fin J) (ψ φ : AddChar α ℂ) :
    ee ν j ψ φ = ee ν j φ ψ := by
  unfold ee; congr 1; exact Finset.sum_congr rfl fun a _ => by ring

set_option maxHeartbeats 1000000 in
lemma norm_ee_le_re (ν : Fin J → α → ℝ) (h0 : ∀ j a, 0 ≤ ν j a) (h1 : ∀ j, ∑ a, ν j a = 1)
    (j : Fin J) (ψ φ : AddChar α ℂ) :
    ‖ee ν j ψ φ‖ ≤ (3 + (F.hat (ν j) ψ).re) / 4 := by
  have hpt : ∀ a, ‖(1 + ψ a) * (1 + φ a)‖ / 4 ≤ (3 + (ψ a).re) / 4 := by
    intro a
    have hψ : ‖ψ a‖ = 1 := AddChar.norm_apply ψ a
    have hφ : ‖1 + φ a‖ ≤ 2 := by
      calc ‖1 + φ a‖ ≤ ‖(1:ℂ)‖ + ‖φ a‖ := norm_add_le _ _
        _ = 2 := by rw [AddChar.norm_apply]; norm_num
    have hsq : ‖1 + ψ a‖ ^ 2 = 2 + 2 * (ψ a).re := by
      have h2 := Complex.normSq_eq_norm_sq (ψ a)
      rw [hψ, Complex.normSq_apply] at h2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith
    have hn : 0 ≤ ‖1 + ψ a‖ := norm_nonneg _
    rw [norm_mul]
    have : ‖1 + ψ a‖ * ‖1 + φ a‖ ≤ ‖1 + ψ a‖ * 2 := mul_le_mul_of_nonneg_left hφ hn
    nlinarith [sq_nonneg (‖1 + ψ a‖ - 2)]
  unfold ee
  rw [norm_div, show ‖(4:ℂ)‖ = 4 by simp]
  calc ‖∑ a, (ν j a : ℂ) * ((1 + ψ a) * (1 + φ a))‖ / 4
      ≤ (∑ a, ‖(ν j a : ℂ) * ((1 + ψ a) * (1 + φ a))‖) / 4 := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ a, ν j a * (‖(1 + ψ a) * (1 + φ a)‖ / 4) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 j a)]; ring
    _ ≤ ∑ a, ν j a * ((3 + (ψ a).re) / 4) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) (h0 j a)
    _ = (3 + (F.hat (ν j) ψ).re) / 4 := by
        unfold F.hat
        rw [Complex.re_sum]
        simp only [Complex.re_ofReal_mul]
        have e : ∀ a, ν j a * ((3 + (ψ a).re) / 4) = (3 * ν j a + ν j a * (ψ a).re) / 4 :=
          fun a => by ring
        rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.mul_sum, h1 j, mul_one]

set_option maxHeartbeats 1000000 in
/-- `∑ s x ≤ √τ S` from `∑ s x² ≤ τ S` -/
lemma sum_le_sqrt {s x : Fin J → ℝ} (hs : ∀ j, 0 ≤ s j) {τ : ℝ} (hτ : 0 < τ)
    (h : ∑ j, s j * x j ^ 2 ≤ τ * ∑ j, s j) :
    ∑ j, s j * x j ≤ Real.sqrt τ * ∑ j, s j := by
  set t := Real.sqrt τ with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr hτ
  have htt : t ^ 2 = τ := Real.sq_sqrt hτ.le
  have hpt : ∀ j, s j * x j ≤ s j * x j ^ 2 / (2 * t) + t / 2 * s j := by
    intro j
    have : x j ≤ x j ^ 2 / (2 * t) + t / 2 := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x j - t)]
    have h2 := mul_le_mul_of_nonneg_left this (hs j)
    have e : s j * (x j ^ 2 / (2 * t) + t / 2) = s j * x j ^ 2 / (2 * t) + t / 2 * s j := by ring
    linarith
  calc ∑ j, s j * x j ≤ ∑ j, (s j * x j ^ 2 / (2 * t) + t / 2 * s j) :=
        Finset.sum_le_sum fun j _ => hpt j
    _ = (∑ j, s j * x j ^ 2) / (2 * t) + t / 2 * ∑ j, s j := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ τ * (∑ j, s j) / (2 * t) + t / 2 * ∑ j, s j := by gcongr
    _ = t * ∑ j, s j := by rw [← htt]; field_simp; ring


variable (ν : Fin J → α → ℝ) (s : Fin J → ℝ)

set_option maxHeartbeats 1000000 in
/-- the pair term after averaging over the hit set -/
noncomputable def Tq (k0 : ℕ) (q : AddChar α ℂ × AddChar α ℂ) : ℝ :=
  ∑ H : Finset (Fin J), bwt s H * (if k0 ≤ H.card then ∏ j ∈ H, ‖ee ν j q.1 q.2‖ else 0)

variable {ν s}

set_option maxHeartbeats 1000000 in
lemma Tq_le (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) (k0 : ℕ) (q : AddChar α ℂ × AddChar α ℂ)
    {u : ℝ} (hu : 1 ≤ u) :
    Tq ν s k0 q ≤ (u ^ k0)⁻¹ * Real.exp (∑ j, s j * (u * ‖ee ν j q.1 q.2‖ - 1)) := by
  have h := F.tilt s (fun j => ‖ee ν j q.1 q.2‖) hs0 hs1 (fun j => norm_nonneg _) hu k0
  have h2 := F.prod_tilt_le_exp s (fun j => ‖ee ν j q.1 q.2‖) hs0 hs1 (fun j => norm_nonneg _) hu
  unfold Tq bwt
  refine h.trans ?_
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

set_option maxHeartbeats 1000000 in
/-- the "bad or trivial" characters -/
noncomputable def Zs (τ : ℝ) : Finset (AddChar α ℂ) :=
  univ.filter fun χ => χ = 0 ∨ τ * ∑ j, s j < ∑ j, s j * ‖F.hat (ν j) χ‖ ^ 2

set_option maxHeartbeats 1000000 in
lemma sum_hat_le (h0 : ∀ j a, 0 ≤ ν j a) (h1 : ∀ j, ∑ a, ν j a = 1) (hs0 : ∀ j, 0 ≤ s j)
    {τ : ℝ} (hτ : 0 < τ) (χ : AddChar α ℂ) :
    ∑ j, s j * ‖F.hat (ν j) χ‖ ≤
      if χ ∈ Zs (ν := ν) (s := s) τ then ∑ j, s j else Real.sqrt τ * ∑ j, s j := by
  split_ifs with hχ
  · exact Finset.sum_le_sum fun j _ => by
      have := hat_norm_le (ν j) (h0 j) (h1 j) χ
      nlinarith [hs0 j]
  · apply sum_le_sqrt hs0 hτ
    simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hχ
    exact hχ.2

set_option maxHeartbeats 1000000 in
lemma card_Zs_le (h0 : ∀ j a, 0 ≤ ν j a) (h1 : ∀ j, ∑ a, ν j a = 1) (hs0 : ∀ j, 0 ≤ s j)
    {τ C : ℝ} (hτ : 0 < τ) (hS : 0 < ∑ j, s j)
    (hW1 : ∀ j a, ν j a ≤ C / Fintype.card α) :
    ((Zs (ν := ν) (s := s) τ).card : ℝ) ≤ 1 + C / τ := by
  set S := ∑ j, s j with hSdef
  set qf : AddChar α ℂ → ℝ := fun χ => ∑ j, s j * ‖F.hat (ν j) χ‖ ^ 2 with hqf
  set Bad := (univ : Finset (AddChar α ℂ)).filter fun χ => τ * S < qf χ with hBad
  have hsub : Zs (ν := ν) (s := s) τ ⊆ {0} ∪ Bad := by
    intro χ hχ
    simp only [Zs, Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    rcases hχ with h | h
    · simp [h]
    · simp only [hBad, hqf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr h
  have hcard : ((Zs (ν := ν) (s := s) τ).card : ℝ) ≤ 1 + Bad.card := by
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [Finset.card_singleton] at this
    exact_mod_cast this
  have hq0 : ∀ χ, 0 ≤ qf χ := fun χ => Finset.sum_nonneg fun j _ => mul_nonneg (hs0 j) (sq_nonneg _)
  have hsumq : ∑ χ, qf χ ≤ C * S := by
    have hA : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    simp only [hqf]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [F.parseval (ν j), mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (hs0 j)
    have : ∑ a, ν j a ^ 2 ≤ ∑ a, ν j a * (C / Fintype.card α) :=
      Finset.sum_le_sum fun a _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hW1 j a) (h0 j a)
    rw [← Finset.sum_mul, h1 j, one_mul] at this
    calc (Fintype.card α : ℝ) * ∑ a, ν j a ^ 2 ≤ Fintype.card α * (C / Fintype.card α) :=
          mul_le_mul_of_nonneg_left this hA.le
      _ = C := by field_simp
  have hbad : (Bad.card : ℝ) * (τ * S) ≤ C * S := by
    calc (Bad.card : ℝ) * (τ * S) = ∑ χ ∈ Bad, τ * S := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ Bad, qf χ := Finset.sum_le_sum fun χ hχ => (Finset.mem_filter.mp hχ).2.le
      _ ≤ ∑ χ, qf χ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun χ _ _ => hq0 χ)
      _ ≤ C * S := hsumq
  have : (Bad.card : ℝ) ≤ C / τ := by
    rw [le_div_iff₀ hτ]
    have := hbad
    nlinarith [mul_pos hτ hS]
  linarith


set_option maxHeartbeats 1000000 in
/-- indicator of `Zs` -/
noncomputable def zI (τ : ℝ) (χ : AddChar α ℂ) : ℝ := if χ ∈ Zs (ν := ν) (s := s) τ then 1 else 0

set_option maxHeartbeats 1000000 in
lemma Tq_class (h0 : ∀ j a, 0 ≤ ν j a) (h1 : ∀ j, ∑ a, ν j a = 1)
    (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) {τ ε : ℝ} (hτ : 0 < τ)
    (hW2 : ∀ χ : AddChar α ℂ, χ ≠ 0 → (∑ j, (s j : ℂ) * F.hat (ν j) χ).re ≤ ε * ∑ j, s j)
    (k0 : ℕ) (q : AddChar α ℂ × AddChar α ℂ) (hq : q ≠ (0, 0)) :
    Tq ν s k0 q ≤ ((4:ℝ) ^ k0)⁻¹ * Real.exp (3 * Real.sqrt τ * ∑ j, s j)
      + ((2:ℝ) ^ k0)⁻¹ * Real.exp (Real.sqrt τ * ∑ j, s j) *
          (zI (ν := ν) (s := s) τ q.1 + zI (ν := ν) (s := s) τ q.2 +
            zI (ν := ν) (s := s) τ (q.1 + q.2))
      + Real.exp ((ε - 1) * (∑ j, s j) / 4) *
          (zI (ν := ν) (s := s) τ q.1 * zI (ν := ν) (s := s) τ q.2 +
            zI (ν := ν) (s := s) τ q.1 * zI (ν := ν) (s := s) τ (q.1 + q.2) +
            zI (ν := ν) (s := s) τ q.2 * zI (ν := ν) (s := s) τ (q.1 + q.2)) := by
  set S := ∑ j, s j with hSdef
  set t := Real.sqrt τ with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg τ
  obtain ⟨ψ, φ⟩ := q
  simp only
  set A := ((4:ℝ) ^ k0)⁻¹ * Real.exp (3 * t * S) with hA
  set B := ((2:ℝ) ^ k0)⁻¹ * Real.exp (t * S) with hB
  set D := Real.exp ((ε - 1) * S / 4) with hD
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  set b : AddChar α ℂ → ℝ := fun χ => if χ ∈ Zs (ν := ν) (s := s) τ then S else t * S with hb
  have hsh : ∀ χ, ∑ j, s j * ‖F.hat (ν j) χ‖ ≤ b χ := fun χ => sum_hat_le h0 h1 hs0 hτ χ
  have key4 : ∑ j, s j * (4 * ‖ee ν j ψ φ‖ - 1) ≤ b ψ + b φ + b (ψ + φ) := by
    calc ∑ j, s j * (4 * ‖ee ν j ψ φ‖ - 1)
        ≤ ∑ j, (s j * ‖F.hat (ν j) ψ‖ + s j * ‖F.hat (ν j) φ‖ + s j * ‖F.hat (ν j) (ψ + φ)‖) :=
          Finset.sum_le_sum fun j _ => by
            have := norm_ee_le ν h1 j ψ φ
            nlinarith [hs0 j]
      _ = ∑ j, s j * ‖F.hat (ν j) ψ‖ + ∑ j, s j * ‖F.hat (ν j) φ‖ +
            ∑ j, s j * ‖F.hat (ν j) (ψ + φ)‖ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ b ψ + b φ + b (ψ + φ) := by linarith [hsh ψ, hsh φ, hsh (ψ + φ)]
  -- the three bounds
  have hTA : ∑ j, s j * (4 * ‖ee ν j ψ φ‖ - 1) ≤ 3 * t * S → Tq ν s k0 (ψ, φ) ≤ A := by
    intro h
    refine (Tq_le hs0 hs1 k0 (ψ, φ) (by norm_num : (1:ℝ) ≤ 4)).trans ?_
    simp only [hA]
    gcongr
  have hTB : ∑ j, s j * (4 * ‖ee ν j ψ φ‖ - 1) ≤ S + 2 * (t * S) → Tq ν s k0 (ψ, φ) ≤ B := by
    intro h
    refine (Tq_le hs0 hs1 k0 (ψ, φ) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
    simp only [hB]
    gcongr
    have e : ∑ j, s j * (2 * ‖ee ν j ψ φ‖ - 1) =
        (∑ j, s j * (4 * ‖ee ν j ψ φ‖ - 1) - S) / 2 := by
      rw [hSdef, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]; linarith
  have hTD : Tq ν s k0 (ψ, φ) ≤ D := by
    refine (Tq_le hs0 hs1 k0 (ψ, φ) (le_refl (1:ℝ))).trans ?_
    simp only [one_pow, inv_one, one_mul, hD]
    apply Real.exp_le_exp.mpr
    have hre : ∀ χ : AddChar α ℂ, (∑ j, (s j : ℂ) * F.hat (ν j) χ).re =
        ∑ j, s j * (F.hat (ν j) χ).re := fun χ => by
      rw [Complex.re_sum]; exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
    have hgen : ∀ χ : AddChar α ℂ, χ ≠ 0 → (∀ j, ‖ee ν j ψ φ‖ ≤ (3 + (F.hat (ν j) χ).re) / 4) →
        ∑ j, s j * (‖ee ν j ψ φ‖ - 1) ≤ (ε - 1) * S / 4 := by
      intro χ hχ hj
      have hw := hW2 χ hχ
      rw [hre] at hw
      calc ∑ j, s j * (‖ee ν j ψ φ‖ - 1)
          ≤ ∑ j, s j * ((3 + (F.hat (ν j) χ).re) / 4 - 1) :=
            Finset.sum_le_sum fun j _ => by nlinarith [hj j, hs0 j]
        _ = ((∑ j, s j * (F.hat (ν j) χ).re) - S) / 4 := by
            rw [hSdef, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (ε - 1) * S / 4 := by linarith
    have hne : ψ ≠ 0 ∨ φ ≠ 0 := by
      by_contra h; push_neg at h; exact hq (by rw [h.1, h.2])
    rcases hne with h | h
    · exact hgen ψ h fun j => norm_ee_le_re ν h0 h1 j ψ φ
    · exact hgen φ h fun j => by rw [ee_comm]; exact norm_ee_le_re ν h0 h1 j φ ψ
  -- case analysis
  unfold zI
  by_cases z1 : ψ ∈ Zs (ν := ν) (s := s) τ <;> by_cases z2 : φ ∈ Zs (ν := ν) (s := s) τ <;>
    by_cases z3 : ψ + φ ∈ Zs (ν := ν) (s := s) τ <;>
    simp only [z1, z2, z3, if_true, if_false, hb] at key4 ⊢ <;> norm_num
  · linarith
  · linarith
  · linarith
  · have := hTB (by linarith); linarith
  · linarith
  · have := hTB (by linarith); linarith
  · have := hTB (by linarith); linarith
  · have := hTA (by linarith); linarith


omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
lemma sum_shift_left (f : AddChar α ℂ → ℝ) (ψ : AddChar α ℂ) :
    ∑ φ, f (ψ + φ) = ∑ φ, f φ :=
  Fintype.sum_equiv (Equiv.addLeft ψ) _ _ (fun _ => rfl)

omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
lemma sum_shift_right (f : AddChar α ℂ → ℝ) (φ : AddChar α ℂ) :
    ∑ ψ, f (ψ + φ) = ∑ ψ, f ψ :=
  Fintype.sum_equiv (Equiv.addRight φ) _ _ (fun _ => rfl)

set_option maxHeartbeats 1000000 in
theorem fourier_sum (h0 : ∀ j a, 0 ≤ ν j a) (h1 : ∀ j, ∑ a, ν j a = 1)
    (hs0 : ∀ j, 0 ≤ s j) (hs1 : ∀ j, s j ≤ 1) {τ ε C : ℝ} (hτ : 0 < τ) (hC : 0 ≤ C)
    (hS : 0 < ∑ j, s j)
    (hW1 : ∀ j a, ν j a ≤ C / Fintype.card α)
    (hW2 : ∀ χ : AddChar α ℂ, χ ≠ 0 → (∑ j, (s j : ℂ) * F.hat (ν j) χ).re ≤ ε * ∑ j, s j)
    (k0 : ℕ) :
    ∑ H : Finset (Fin J), bwt s H * (if k0 ≤ H.card then
        ∑ q ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0),
          ∏ j ∈ H, ‖ee ν j q.1 q.2‖ else 0) ≤
      (Fintype.card α : ℝ) ^ 2 * (((4:ℝ) ^ k0)⁻¹ * Real.exp (3 * Real.sqrt τ * ∑ j, s j))
      + 3 * Fintype.card α * (1 + C / τ) *
          (((2:ℝ) ^ k0)⁻¹ * Real.exp (Real.sqrt τ * ∑ j, s j))
      + 3 * (1 + C / τ) ^ 2 * Real.exp ((ε - 1) * (∑ j, s j) / 4) := by
  set S := ∑ j, s j with hSdef
  set A := ((4:ℝ) ^ k0)⁻¹ * Real.exp (3 * Real.sqrt τ * S) with hA
  set B := ((2:ℝ) ^ k0)⁻¹ * Real.exp (Real.sqrt τ * S) with hB
  set D := Real.exp ((ε - 1) * S / 4) with hD
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  set z := zI (ν := ν) (s := s) τ with hz
  set n : ℝ := ((Zs (ν := ν) (s := s) τ).card : ℝ) with hn
  set N : ℝ := (Fintype.card α : ℝ) with hN
  have hz0 : ∀ χ, 0 ≤ z χ := fun χ => by simp only [hz, zI]; split_ifs <;> norm_num
  have hzs : ∑ χ, z χ = n := by
    simp only [hz, zI, hn]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcardX : (Fintype.card (AddChar α ℂ) : ℝ) = N := by rw [hN, AddChar.card_eq]
  -- swap the sums
  have hswap : ∑ H : Finset (Fin J), bwt s H * (if k0 ≤ H.card then
        ∑ q ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0),
          ∏ j ∈ H, ‖ee ν j q.1 q.2‖ else 0) =
      ∑ q ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), Tq ν s k0 q := by
    unfold Tq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    split_ifs
    · exact Finset.mul_sum _ _ _
    · simp
  rw [hswap]
  set F : AddChar α ℂ × AddChar α ℂ → ℝ := fun q =>
    A + B * (z q.1 + z q.2 + z (q.1 + q.2)) +
      D * (z q.1 * z q.2 + z q.1 * z (q.1 + q.2) + z q.2 * z (q.1 + q.2)) with hF
  have hF0 : ∀ q, 0 ≤ F q := fun q => by
    simp only [hF]
    have := hz0 q.1; have := hz0 q.2; have := hz0 (q.1 + q.2)
    positivity
  have h1' : ∑ q ∈ (univ : Finset (AddChar α ℂ × AddChar α ℂ)).erase (0, 0), Tq ν s k0 q ≤
      ∑ q, F q :=
    (Finset.sum_le_sum fun q hq => Tq_class h0 h1 hs0 hs1 hτ hW2 k0 q
      (Finset.ne_of_mem_erase hq)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun q _ _ => hF0 q)
  have e1 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, A = N ^ 2 * A := by
    simp [Finset.sum_const, hcardX]; ring
  have e2 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ = N * n := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, hzs, hcardX]
  have e3 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z φ = N * n := by
    simp only [hzs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX]
  have e4 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z (ψ + φ) = N * n := by
    simp only [sum_shift_left z, hzs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardX]
  have e5 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ * z φ = n ^ 2 := by
    simp only [← Finset.mul_sum, hzs, ← Finset.sum_mul]; ring
  have e6 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ * z (ψ + φ) = n ^ 2 := by
    simp only [← Finset.mul_sum, sum_shift_left z, hzs, ← Finset.sum_mul]; ring
  have e7 : ∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z φ * z (ψ + φ) = n ^ 2 := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_shift_right z, hzs, ← Finset.sum_mul]; ring
  have hsumF : ∑ q, F q = N ^ 2 * A + B * (3 * (N * n)) + D * (3 * n ^ 2) := by
    rw [Fintype.sum_prod_type]
    calc ∑ ψ, ∑ φ, F (ψ, φ)
        = (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, A)
          + B * ((∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ)
            + (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z φ)
            + (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z (ψ + φ)))
          + D * ((∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ * z φ)
            + (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z ψ * z (ψ + φ))
            + (∑ ψ : AddChar α ℂ, ∑ φ : AddChar α ℂ, z φ * z (ψ + φ))) := by
          simp only [hF, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
      _ = N ^ 2 * A + B * (3 * (N * n)) + D * (3 * n ^ 2) := by
          rw [e1, e2, e3, e4, e5, e6, e7]; ring
  have hnC : n ≤ 1 + C / τ := card_Zs_le h0 h1 hs0 hτ hS hW1
  have hn0 : 0 ≤ n := by positivity
  have hN0 : 0 ≤ N := by positivity
  rw [hsumF] at h1'
  have : B * (3 * (N * n)) ≤ 3 * N * (1 + C / τ) * B := by
    have h3 : N * n ≤ N * (1 + C / τ) := mul_le_mul_of_nonneg_left hnC hN0
    have h4 := mul_le_mul_of_nonneg_left h3 hB0
    linarith
  have : D * (3 * n ^ 2) ≤ 3 * (1 + C / τ) ^ 2 * D := by
    have : n ^ 2 ≤ (1 + C / τ) ^ 2 := pow_le_pow_left₀ hn0 hnC 2
    nlinarith
  linarith

end OMA.E697ii.FS

end

section
open Real
namespace OMA.E697ii
variable (m : ℕ) (R : Finset ℕ) {J : ℕ} (B : Fin J → Finset R)

set_option maxHeartbeats 1000000 in
theorem delta_lower_of [NeZero m] [Inhabited R] (hR : ∀ p ∈ R, p.Prime ∧ m < p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion B = Finset.univ)
    (hne : ∀ j, (B j).Nonempty)
    {k0 K : ℕ} (hk0 : 1 ≤ k0) (hK1 : 1 ≤ K) {α Y : ℝ} (hY1 : 1 ≤ Y) (hRY : ∀ p ∈ R, (p : ℝ) ≤ Y)
    (hYK : Y ^ K < exp ((m : ℝ) ^ α)) {z1 z2 : ℝ} (hz1 : 0 < z1) (hz1' : z1 ≤ 1) (hz2 : 1 ≤ z2) {Eb : ℝ}
    (hcb : ∑ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
        (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) ≤ Eb) :
    1 - Eb
      - exp ((z1 - 1) * ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p))
          / z1 ^ (k0 - 1)
      - exp ((z2 - 1) * ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p))
          / z2 ^ (K + 1)
      ≤ Erdos697.δ m α := by
  classical
  have hq0 : ∀ p : R, 0 ≤ 1 / ((p : ℕ) : ℝ) := fun p => by positivity
  have hq1 : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ 1 := fun p => by
    have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
    rw [div_le_one (by linarith)]; exact this
  have ha0 : ∀ j o, 0 ≤ ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j o :=
    fun j o => Finset.sum_nonneg fun V _ => bw_nonneg hq0 hq1 V
  have ha1 : ∀ j, ∑ o, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j o = 1 :=
    ablk_sum B _ _
  have hZ : ∀ j, 0 < ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) := fun j =>
    Finset.prod_pos fun p _ => by
      have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
      have : 1 / ((p : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have hw : ∀ p : R, 0 < wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; apply div_pos one_pos; linarith
  have htot : ∀ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) =
      (∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ))) * ∑ p ∈ B j, wp p := by
    intro j
    have := ablk_fib m R B hR j (fun _ : R => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    exact this
  have hpi : ∀ j, 0 < ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) := by
    intro j; rw [htot]
    exact mul_pos (hZ j) (Finset.sum_pos (fun p _ => hw p) (hne j))
  have hc := hcb
  have hδ := delta_ge m R B hR hdisj hcov hK1 hY1 hRY hYK
  -- probabilities of the hit counts
  set pB : Fin J → ℝ := fun j =>
    ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) with hpB
  have hpB0 : ∀ j, 0 ≤ pB j := fun j => (hpi j).le
  have hpB1 : ∀ j, pB j ≤ 1 := fun j => by
    have := ha1 j; rw [Fintype.sum_option] at this
    have := ha0 j none
    simp only [hpB]; linarith
  have hT2 := supp_law (P := R) ha1
    (fun S => if S.card ≤ k0 - 1 then (1:ℝ) else 0)
  have hT3 := supp_law (P := R) ha1
    (fun S => if K + 1 ≤ S.card then (1:ℝ) else 0)
  have t2 := tail_le (Finset.univ : Finset (Fin J)) hpB0 hpB1 hz1 hz1' (k0 - 1)
  have t3 := tail_ge (Finset.univ : Finset (Fin J)) hpB0 hpB1 hz2 (K + 1)
  simp only [mul_ite, mul_one, mul_zero] at hT2 hT3
  rw [Finset.sum_filter, ← hT2] at t2
  rw [Finset.sum_filter, ← hT3] at t3
  -- total mass one
  have hW1 : ∑ x : Fin J → Option R,
      ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) = 1 := by
    have h3 := Finset.prod_univ_sum (fun _ : Fin J => (Finset.univ : Finset (Option R)))
      (ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1))
    simp only [Fintype.piFinset_univ] at h3
    rw [← h3]; exact Finset.prod_eq_one fun j _ => ha1 j
  -- pointwise: 1 ≤ 1{succ} + 1{bad1} + 1{bad2} + 1{bad3}
  have hpt : ∀ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) ≤
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if succ m R K x then 1 else 0)
        + (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0)
        + (if (supp x).card ≤ k0 - 1 then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0)
        + (if K + 1 ≤ (supp x).card then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
    intro x
    have hW0 : 0 ≤ ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) :=
      Finset.prod_nonneg fun j _ => ha0 j _
    by_cases hs : succ m R K x
    · rw [if_pos hs]
      have : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
          (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
        mul_nonneg hW0 (by split_ifs <;> norm_num)
      have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
          ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
        split_ifs <;> [exact hW0; exact le_rfl]
      have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
          ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
        split_ifs <;> [exact hW0; exact le_rfl]
      linarith
    · unfold succ at hs
      rw [not_and_or] at hs
      rcases hs with hc0 | hK
      · push_neg at hc0
        by_cases hk : k0 ≤ (supp x).card
        · rw [if_pos (show k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 from ⟨hk, hc0⟩)]
          have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
          linarith
        · rw [if_pos (by omega : (supp x).card ≤ k0 - 1)]
          have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
          have h2 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
              (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
            mul_nonneg hW0 (by split_ifs <;> norm_num)
          have h4 : 0 ≤ (if K + 1 ≤ (supp x).card then
              ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
            split_ifs <;> [exact hW0; exact le_rfl]
          linarith
      · push_neg at hK
        rw [if_pos (by omega : K + 1 ≤ (supp x).card)]
        have h1 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
            (if succ m R K x then 1 else 0) := mul_nonneg hW0 (by split_ifs <;> norm_num)
        have h2 : 0 ≤ (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
            (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) :=
          mul_nonneg hW0 (by split_ifs <;> norm_num)
        have h3 : 0 ≤ (if (supp x).card ≤ k0 - 1 then
            ∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j) else 0) := by
          split_ifs <;> [exact hW0; exact le_rfl]
        linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  simp only [Finset.sum_add_distrib] at hsum
  rw [hW1] at hsum
  linarith

end OMA.E697ii

end

section
/-!
# Erdős 697 parts.ii — from `GoodBlocksF` to the lower bound for `δ`

Transfer of (W1)/(W2) from primes to the block model, then `cond_coreF` + `FS.fourier_sum`
plugged into `delta_lower_of`.
-/

open Real Filter
open scoped Topology

namespace OMA.E697ii

section transfer

variable (m : ℕ) [NeZero m] (R : Finset ℕ) {J : ℕ} (B : Fin J → Finset R)

set_option maxHeartbeats 1000000 in
/-- `π_j = ∏_{p ∈ B j} (1 - 1/p)` -/
noncomputable def piB (j : Fin J) : ℝ := ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ))

set_option maxHeartbeats 1000000 in
lemma sum_a_mul (hR : ∀ p ∈ R, p.Prime ∧ m < p) (j : Fin J) (f : R → ℂ) :
    ∑ p : R, (ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) : ℂ) * f p =
      (piB R B j : ℂ) * ∑ p ∈ B j, (wp p : ℂ) * f p := by
  rw [← Finset.sum_subset (Finset.subset_univ (B j)) (fun p _ hp => by
    rw [ablk_some_out B _ j hp]; simp)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ablk_some_eq m R B hR j hp]
  unfold piB; push_cast; ring

set_option maxHeartbeats 1000000 in
lemma pr_hat (j : Fin J)
    (hpr : 0 < ∑ p : R, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p))
    (χ : AddChar (Additive (ZMod m)ˣ) ℂ) :
    ((∑ p : R, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) : ℝ) : ℂ) *
        F.hat (nu (fun p : R => ru m p) (ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1)) j) χ =
      ∑ p : R, (ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) : ℂ) *
        χ (Additive.ofMul (ru m p)) := by
  set a := ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) with ha
  set pr := ∑ p : R, a j (some p) with hprdef
  unfold F.hat nu
  rw [Finset.mul_sum]
  have hpr' : (pr : ℂ) ≠ 0 := by exact_mod_cast hpr.ne'
  have e1 : ∀ g : Additive (ZMod m)ˣ,
      (pr : ℂ) * ((((∑ p ∈ Finset.univ.filter (fun p : R => ru m p = Additive.toMul g),
        a j (some p)) / pr : ℝ) : ℂ) * χ g) =
      ∑ p ∈ Finset.univ.filter (fun p : R => Additive.ofMul (ru m p) = g),
        (a j (some p) : ℂ) * χ (Additive.ofMul (ru m p)) := by
    intro g
    have hf : (Finset.univ.filter (fun p : R => ru m p = Additive.toMul g)) =
        Finset.univ.filter (fun p : R => Additive.ofMul (ru m p) = g) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; rw [h]; rfl
      · intro h; rw [← h]; rfl
    rw [hf]
    push_cast
    have hX : ∀ X : ℂ, (pr : ℂ) * (X / pr * χ g) = X * χ g := fun X => by field_simp
    rw [hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl fun g _ => e1 g]
  exact Finset.sum_fiberwise (s := Finset.univ) (g := fun p : R => Additive.ofMul (ru m p))
    (f := fun p => (a j (some p) : ℂ) * χ (Additive.ofMul (ru m p)))


set_option maxHeartbeats 1000000 in
lemma piB_bounds (hR : ∀ p ∈ R, p.Prime ∧ m < p) {η : ℝ} (j : Fin J)
    (hm : ∑ p ∈ B j, wp p ≤ η) : 1 - η ≤ piB R B j ∧ piB R B j ≤ 1 := by
  have hw : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  constructor
  · have := prod_one_sub_ge (B j) (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun p _ => by positivity)
      (fun p _ => by
        have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
        rw [div_le_one (by linarith)]; exact this)
    have h2 : ∑ p ∈ B j, 1 / ((p : ℕ) : ℝ) ≤ η := (Finset.sum_le_sum fun p _ => hw p).trans hm
    unfold piB; linarith
  · unfold piB
    exact Finset.prod_le_one (fun p _ => by
        have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
        have : 1 / ((p : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) (fun p _ => by
        have : 0 ≤ 1 / ((p : ℕ) : ℝ) := by positivity
        linarith)

set_option maxHeartbeats 1000000 in
/-- **failure bound in the block model** from the prime-level (W1), (W2) -/
theorem fail_bound [Inhabited R] (hJ : 0 < J) {ε η : ℝ} (hε : 0 ≤ ε) (hη0 : 0 ≤ η) (hR : ∀ p ∈ R, p.Prime ∧ m < p)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hcov : (Finset.univ : Finset (Fin J)).biUnion B = Finset.univ)
    (hne : ∀ j, (B j).Nonempty) {C τ : ℝ} (hη1 : η < 1) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hW1 : ∀ j (g : (ZMod m)ˣ), ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p ≤
      C / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p)
    (hW2 : ∀ χ : AddChar (Additive (ZMod m)ˣ) ℂ, χ ≠ 0 →
      (∑ p : R, (wp p : ℂ) * χ (Additive.ofMul (ru m p))).re ≤ ε * ∑ p : R, wp p)
    (hmass : ∀ j, ∑ p ∈ B j, wp p ≤ η) {k0 : ℕ} (hk : 4 * Fintype.card (ZMod m)ˣ ≤ 2 ^ k0) :
    ∑ x : Fin J → Option R,
      (∏ j, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (x j)) *
        (if k0 ≤ (supp x).card ∧ cntS (fun p : R => ru m p) x = 0 then 1 else 0) ≤
      40 * ((Fintype.card (ZMod m)ˣ : ℝ) ^ 2 * (((4:ℝ) ^ k0)⁻¹ * Real.exp (3 * Real.sqrt τ *
          ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p)))
        + 3 * Fintype.card (ZMod m)ˣ * (1 + C / τ) * (((2:ℝ) ^ k0)⁻¹ * Real.exp (Real.sqrt τ *
          ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p)))
        + 3 * (1 + C / τ) ^ 2 * Real.exp (((ε + η) / (1 - η) - 1) *
          (∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p)) / 4)) := by
  classical
  set a := ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) with ha
  set pr : Fin J → ℝ := fun j => ∑ p : R, a j (some p) with hprdef
  set L := ∑ j, pr j with hL
  have hq0 : ∀ p : R, 0 ≤ 1 / ((p : ℕ) : ℝ) := fun p => by positivity
  have hq1 : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ 1 := fun p => by
    have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
    rw [div_le_one (by linarith)]; exact this
  have ha0 : ∀ j o, 0 ≤ a j o := fun j o => Finset.sum_nonneg fun V _ => bw_nonneg hq0 hq1 V
  have ha1 : ∀ j, ∑ o, a j o = 1 := ablk_sum B _ _
  have hw : ∀ p : R, 0 < wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; apply div_pos one_pos; linarith
  have hM : ∀ j, 0 < ∑ p ∈ B j, wp p := fun j => Finset.sum_pos (fun p _ => hw p) (hne j)
  have hpi := fun j => piB_bounds m R B hR j (hmass j)
  have hpi0 : ∀ j, 0 < piB R B j := fun j => by
    unfold piB
    exact Finset.prod_pos fun p _ => by
      have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
      have : 1 / ((p : ℕ) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  have htot : ∀ j, pr j = piB R B j * ∑ p ∈ B j, wp p := by
    intro j
    have := ablk_fib m R B hR j (fun _ : R => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    exact this
  have hpr : ∀ j, 0 < pr j := fun j => by rw [htot]; exact mul_pos (hpi0 j) (hM j)
  have hpr1 : ∀ j, pr j ≤ 1 := fun j => by
    have := ha1 j; rw [Fintype.sum_option] at this
    have := ha0 j none; simp only [hprdef]; linarith
  -- step 1: conditioning
  have h1 := cond_coreF (r := fun p : R => ru m p) ha0 ha1 hpr hk
  -- the laws
  set ν : Fin J → Additive (ZMod m)ˣ → ℝ := fun j => nu (fun p : R => ru m p) a j with hν
  have hν0 : ∀ j g, 0 ≤ ν j g := fun j g =>
    div_nonneg (Finset.sum_nonneg fun p _ => ha0 _ _) (hpr j).le
  have hν1 : ∀ j, ∑ g, ν j g = 1 := by
    intro j
    simp only [hν, nu]
    rw [← Finset.sum_div, div_eq_one_iff_eq (hpr j).ne']
    rw [← Equiv.sum_comp Additive.ofMul]
    exact Finset.sum_fiberwise (s := Finset.univ) (g := fun p : R => ru m p)
      (f := fun p => a j (some p))
  have hcardA : Fintype.card (Additive (ZMod m)ˣ) = Fintype.card (ZMod m)ˣ :=
    Fintype.card_congr Additive.toMul
  have hW1' : ∀ j g, ν j g ≤ C / Fintype.card (Additive (ZMod m)ˣ) := by
    intro j g
    rw [hcardA]
    simp only [hν, nu]
    rw [ablk_fib m R B hR j (fun p : R => ru m p = Additive.toMul g), div_le_iff₀ (hpr j), htot]
    have := mul_le_mul_of_nonneg_left (hW1 j (Additive.toMul g)) (hpi0 j).le
    rw [show C / (Fintype.card (ZMod m)ˣ : ℝ) * (piB R B j * ∑ p ∈ B j, wp p) =
      piB R B j * (C / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p) by ring]
    exact this
  have hS : 0 < L := Finset.sum_pos (fun j _ => hpr j) ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
  -- (W2) in the block model
  have hpd : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint B :=
    fun i _ j _ hij => hdisj i j hij
  have hsplit : ∀ f : R → ℂ, ∑ p : R, f p = ∑ j, ∑ p ∈ B j, f p := by
    intro f
    rw [← Finset.sum_biUnion hpd, hcov]
  have hsplitR : ∀ f : R → ℝ, ∑ p : R, f p = ∑ j, ∑ p ∈ B j, f p := by
    intro f
    rw [← Finset.sum_biUnion hpd, hcov]
  set M := ∑ p : R, wp p with hMdef
  have hLM : (1 - η) * M ≤ L := by
    rw [hMdef, hsplitR, Finset.mul_sum, hL]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [hprdef]
    rw [show (∑ p : R, a j (some p)) = pr j from rfl, htot]
    exact mul_le_mul_of_nonneg_right (hpi j).1 (hM j).le
  have hW2' : ∀ χ : AddChar (Additive (ZMod m)ˣ) ℂ, χ ≠ 0 →
      (∑ j, (pr j : ℂ) * F.hat (ν j) χ).re ≤ (ε + η) / (1 - η) * L := by
    intro χ hχ
    have e1 : ∀ j, (pr j : ℂ) * F.hat (ν j) χ =
        (piB R B j : ℂ) * ∑ p ∈ B j, (wp p : ℂ) * χ (Additive.ofMul (ru m p)) := by
      intro j
      rw [show (pr j : ℂ) * F.hat (ν j) χ = _ from pr_hat m R B j (hpr j) χ]
      exact sum_a_mul m R B hR j _
    set X : Fin J → ℝ := fun j => (∑ p ∈ B j, (wp p : ℂ) * χ (Additive.ofMul (ru m p))).re
      with hX
    have hre : (∑ j, (pr j : ℂ) * F.hat (ν j) χ).re = ∑ j, piB R B j * X j := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [e1, Complex.re_ofReal_mul]
    have hXlo : ∀ j, -(∑ p ∈ B j, wp p) ≤ X j := by
      intro j
      have h1 := Complex.abs_re_le_norm (∑ p ∈ B j, (wp p : ℂ) * χ (Additive.ofMul (ru m p)))
      have h2 : ‖∑ p ∈ B j, (wp p : ℂ) * χ (Additive.ofMul (ru m p))‖ ≤ ∑ p ∈ B j, wp p := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_))
        rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hw p)]
      have := neg_abs_le (X j)
      simp only [hX] at this ⊢
      linarith
    have hpt : ∀ j, piB R B j * X j ≤ X j + η * ∑ p ∈ B j, wp p := by
      intro j
      have h1 := (hpi j).1; have h2 := (hpi j).2; have h3 := hXlo j
      have e : piB R B j * X j = X j + (1 - piB R B j) * (-X j) := by ring
      have h4 : (1 - piB R B j) * (-X j) ≤ (1 - piB R B j) * ∑ p ∈ B j, wp p :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : (1 - piB R B j) * ∑ p ∈ B j, wp p ≤ η * ∑ p ∈ B j, wp p :=
        mul_le_mul_of_nonneg_right (by linarith) (hM j).le
      linarith
    have hsumX : ∑ j, X j = (∑ p : R, (wp p : ℂ) * χ (Additive.ofMul (ru m p))).re := by
      rw [hsplit, Complex.re_sum]
    have hW := hW2 χ hχ
    rw [hre]
    calc ∑ j, piB R B j * X j ≤ ∑ j, (X j + η * ∑ p ∈ B j, wp p) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = ∑ j, X j + η * M := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hMdef, hsplitR]
      _ ≤ ε * M + η * M := by rw [hsumX]; linarith
      _ = (ε + η) * M := by ring
      _ ≤ (ε + η) / (1 - η) * L := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left hLM (by linarith : (0:ℝ) ≤ ε + η)
          linarith
  -- step 2: rewrite the conditioning bound
  have h2 : ∑ S : Finset (Fin J), ((∏ j ∈ S, ∑ p, a j (some p)) *
        ∏ j ∈ Finset.univ \ S, (1 - ∑ p, a j (some p))) *
        (if k0 ≤ S.card then 40 * RS (fun p : R => ru m p) a S else 0) =
      40 * ∑ H : Finset (Fin J), FS.bwt pr H * (if k0 ≤ H.card then
        ∑ q ∈ (Finset.univ : Finset (AddChar (Additive (ZMod m)ˣ) ℂ ×
          AddChar (Additive (ZMod m)ˣ) ℂ)).erase (0, 0),
          ∏ j ∈ H, ‖FS.ee ν j q.1 q.2‖ else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    have hRS : RS (fun p : R => ru m p) a H =
        ∑ q ∈ (Finset.univ : Finset (AddChar (Additive (ZMod m)ˣ) ℂ ×
          AddChar (Additive (ZMod m)ˣ) ℂ)).erase (0, 0),
          ∏ j ∈ H, ‖FS.ee ν j q.1 q.2‖ := rfl
    split_ifs
    · rw [hRS]; unfold FS.bwt; ring
    · simp
  have h3 := FS.fourier_sum hν0 hν1 (fun j => (hpr j).le) hpr1 hτ hC hS hW1' hW2' k0
  rw [hcardA] at h3
  rw [h2] at h1
  have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 40)
  exact h1.trans this

end transfer

end OMA.E697ii

end

section
open Real Filter
open scoped Topology
namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
theorem delta_ge_errF (m : ℕ) [NeZero m] {α ε0 c η κ τ : ℝ} (hε0 : 0 < ε0) (hε0' : ε0 < 1) (hc : 0 < c)
    (hη0 : 0 ≤ η) (hη : η < 1 / 4) (hτ : 0 < τ) (hκ : 0 ≤ κ)
    (hGB : GoodBlocksF m α ε0 c η ((m : ℝ) ^ κ) (1 / 2))
    (hlog : 0 < Real.log m)
    (hk : 1 ≤ (1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m)))
    (hKm : 3 * ((1 + η) * (c * Real.log m)) + 2 < (m : ℝ) ^ ε0)
    (h4 : 4 * m ≤ 2 ^ (⌈(1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m))⌉₊)) :
    1 - 40 * ((m : ℝ) ^ 2 * (((4:ℝ) ^ (⌈(1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m))⌉₊))⁻¹ *
          exp (3 * Real.sqrt τ * ((1 + η) * (c * Real.log m))))
        + 3 * m * (1 + (m : ℝ) ^ κ / τ) *
          (((2:ℝ) ^ (⌈(1 - ε0) * ((1 - η) ^ 2 * (c * Real.log m))⌉₊))⁻¹ *
          exp (Real.sqrt τ * ((1 + η) * (c * Real.log m))))
        + 3 * (1 + (m : ℝ) ^ κ / τ) ^ 2 *
          exp (((1 / 2 + η) / (1 - η) - 1) * ((1 - η) ^ 2 * (c * Real.log m)) / 4))
      - exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * ((1 - η) ^ 2 * (c * Real.log m)))
      - exp (-((1 + η) * (c * Real.log m)))
      ≤ Erdos697.δ m α := by
  classical
  obtain ⟨R, J, B, hRne, hR, hdisj, hcov, hne, hW1, hW2, hlogp, hmass, htotlo, htothi⟩ := hGB
  change ∀ j (g : (ZMod m)ˣ), ∑ p ∈ (B j).filter (fun p : R => ru m p = g), wp p ≤
      (m : ℝ) ^ κ / Fintype.card (ZMod m)ˣ * ∑ p ∈ B j, wp p at hW1
  change ∀ χ : AddChar (Additive (ZMod m)ˣ) ℂ, χ ≠ 0 →
      (∑ p : R, (wp p : ℂ) * χ (Additive.ofMul (ru m p))).re ≤ 1 / 2 * ∑ p : R, wp p at hW2
  change ∀ j, ∑ p ∈ B j, wp p ≤ η at hmass
  change (1 - η) * (c * Real.log m) ≤ ∑ j, ∑ p ∈ B j, wp p at htotlo
  change ∑ j, ∑ p ∈ B j, wp p ≤ (1 + η) * (c * Real.log m) at htothi
  haveI : Inhabited R := ⟨⟨hRne.choose, hRne.choose_spec⟩⟩
  set ℓ := Real.log m with hℓ
  set Lmin := (1 - η) ^ 2 * (c * ℓ) with hLmin
  set Lmax := (1 + η) * (c * ℓ) with hLmax
  set k0 := ⌈(1 - ε0) * Lmin⌉₊ with hk0
  set K := ⌈3 * Lmax⌉₊ with hK
  set Y := exp ((m : ℝ) ^ (α - ε0)) with hY
  have hLmin0 : 0 < Lmin := mul_pos (pow_pos (by linarith) 2) (mul_pos hc hlog)
  have hk01 : 1 ≤ k0 := Nat.one_le_iff_ne_zero.mpr (by
    rw [hk0]; exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by
    rw [hK]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hY1 : 1 ≤ Y := one_le_exp (by positivity)
  have hRY : ∀ p ∈ R, (p : ℝ) ≤ Y := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hR p hp).1.pos
    rw [hY, ← exp_log hp0]; exact exp_le_exp.mpr (hlogp p hp)
  have hYK : Y ^ K < exp ((m : ℝ) ^ α) := by
    rw [hY, ← exp_nat_mul, exp_lt_exp]
    have hKle : (K : ℝ) < 3 * Lmax + 1 := Nat.ceil_lt_add_one (by positivity)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    have hsplit : (m : ℝ) ^ α = (m : ℝ) ^ ε0 * (m : ℝ) ^ (α - ε0) := by
      rw [← rpow_add (by linarith)]; ring_nf
    rw [hsplit]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hz1 : (0 : ℝ) < 1 - ε0 := by linarith
  have hJ : 0 < J := by
    rcases Nat.eq_zero_or_pos J with h | h
    · subst h
      obtain ⟨p, hp⟩ := hRne
      have : (⟨p, hp⟩ : R) ∈ (Finset.univ : Finset (Fin 0)).biUnion B := by
        rw [hcov]; exact Finset.mem_univ _
      simp at this
    · exact h
  have hcard4 : 4 * Fintype.card (ZMod m)ˣ ≤ 2 ^ k0 := by
    have : Fintype.card (ZMod m)ˣ ≤ m := by
      rw [ZMod.card_units_eq_totient]; exact Nat.totient_le m
    exact le_trans (by omega) h4
  have hfb := fail_bound m R B hJ (by norm_num : (0:ℝ) ≤ 1 / 2) hη0 hR hdisj hcov hne
    (by linarith : η < 1) hτ (by positivity : (0:ℝ) ≤ (m : ℝ) ^ κ) hW1 hW2 hmass hcard4
  have hδ := delta_lower_of m R B hR hdisj hcov hne hk01 hK1 hY1 hRY hYK
    hz1 (by linarith) (by
      have := Real.add_one_le_exp (1 : ℝ); linarith : (1 : ℝ) ≤ exp 1) hfb
  -- total hit mass `L`
  set L := ∑ j, ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) with hLdef
  have hw : ∀ p : R, 1 / ((p : ℕ) : ℝ) ≤ wp p := fun p => by
    have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
    unfold wp; exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpj : ∀ j, (1 - η) * ∑ p ∈ B j, wp p ≤
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ∧
      ∑ p, ablk B (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun _ => sel1) j (some p) ≤
        ∑ p ∈ B j, wp p := by
    intro j
    have := ablk_fib m R B hR j (fun _ : R => True)
    simp only [Finset.filter_true_of_mem (fun _ _ => trivial)] at this
    rw [this]
    have hW0 : 0 ≤ ∑ p ∈ B j, wp p := Finset.sum_nonneg fun p _ => by
      have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
      unfold wp; apply div_nonneg zero_le_one; linarith
    have hZ1 : ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) ≤ 1 :=
      Finset.prod_le_one (fun p _ => by
        have : (2:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.two_le
        have : 1 / ((p : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) (fun p _ => by
        have : 0 ≤ 1 / ((p : ℕ) : ℝ) := by positivity
        linarith)
    have hZlo : 1 - η ≤ ∏ p' ∈ B j, (1 - 1 / ((p' : ℕ) : ℝ)) := by
      have := prod_one_sub_ge (B j) (fun p : R => 1 / ((p : ℕ) : ℝ)) (fun p _ => by positivity)
        (fun p _ => by
          have : (1:ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast (hR p p.2).1.one_lt.le
          rw [div_le_one (by linarith)]; exact this)
      have h2 : ∑ p ∈ B j, 1 / ((p : ℕ) : ℝ) ≤ η :=
        (Finset.sum_le_sum fun p _ => hw p).trans (hmass j)
      linarith
    constructor
    · exact mul_le_mul_of_nonneg_right hZlo hW0
    · nlinarith
  have hL1 : Lmin ≤ L := by
    have h1 : (1 - η) * ∑ j, ∑ p ∈ B j, wp p ≤ L := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => (hpj j).1
    have h2 : (1 - η) * ((1 - η) * (c * ℓ)) ≤ (1 - η) * ∑ j, ∑ p ∈ B j, wp p :=
      mul_le_mul_of_nonneg_left htotlo (by linarith)
    rw [hLmin]; nlinarith
  have hL2 : L ≤ Lmax := by
    have : L ≤ ∑ j, ∑ p ∈ B j, wp p := Finset.sum_le_sum fun j _ => (hpj j).2
    linarith
  -- the Fourier error terms
  have hcard : (Fintype.card (ZMod m)ˣ : ℝ) ≤ m := by
    rw [ZMod.card_units_eq_totient]; exact_mod_cast Nat.totient_le m
  have hcard0 : (0 : ℝ) ≤ Fintype.card (ZMod m)ˣ := by positivity
  have hsq0 : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
  have hε' : (1 / 2 + η) / (1 - η) - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by linarith)]; linarith
  have hC1 : 0 ≤ 1 + (m : ℝ) ^ κ / τ := by positivity
  have hF1 : (Fintype.card (ZMod m)ˣ : ℝ) ^ 2 * (((4:ℝ) ^ k0)⁻¹ * exp (3 * Real.sqrt τ * L)) ≤
      (m : ℝ) ^ 2 * (((4:ℝ) ^ k0)⁻¹ * exp (3 * Real.sqrt τ * Lmax)) := by
    gcongr
  have hF2 : 3 * (Fintype.card (ZMod m)ˣ : ℝ) * (1 + (m : ℝ) ^ κ / τ) *
      (((2:ℝ) ^ k0)⁻¹ * exp (Real.sqrt τ * L)) ≤
      3 * m * (1 + (m : ℝ) ^ κ / τ) * (((2:ℝ) ^ k0)⁻¹ * exp (Real.sqrt τ * Lmax)) := by
    gcongr
  have hF3 : 3 * (1 + (m : ℝ) ^ κ / τ) ^ 2 * exp (((1 / 2 + η) / (1 - η) - 1) * L / 4) ≤
      3 * (1 + (m : ℝ) ^ κ / τ) ^ 2 * exp (((1 / 2 + η) / (1 - η) - 1) * Lmin / 4) := by
    have := mul_le_mul_of_nonpos_left hL1 hε'
    have h' : exp (((1 / 2 + η) / (1 - η) - 1) * L / 4) ≤
        exp (((1 / 2 + η) / (1 - η) - 1) * Lmin / 4) := exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left h' (by positivity)
  have hE2 : exp ((1 - ε0 - 1) * L) / (1 - ε0) ^ (k0 - 1) ≤
      exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * Lmin) := by
    rw [div_le_iff₀ (pow_pos hz1 _)]
    have hlg : Real.log (1 - ε0) ≤ 0 := Real.log_nonpos hz1.le (by linarith)
    have hpw : (1 - ε0) ^ (k0 - 1) = exp ((k0 - 1 : ℕ) * Real.log (1 - ε0)) := by
      rw [← Real.exp_log (pow_pos hz1 _), Real.log_pow]
    rw [hpw, ← exp_add, exp_le_exp]
    have hkk : ((k0 - 1 : ℕ) : ℝ) ≤ (1 - ε0) * Lmin := by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (1 - ε0) * Lmin by positivity)
      rw [← hk0] at this
      have hk' : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by
        rw [Nat.cast_sub hk01]; simp
      rw [hk']; linarith
    nlinarith [mul_le_mul_of_nonpos_right hkk hlg]
  have hE3 : exp ((exp 1 - 1) * L) / exp 1 ^ (K + 1) ≤ exp (-Lmax) := by
    rw [← exp_nat_mul, ← exp_sub, exp_le_exp, mul_one]
    have hKge : 3 * Lmax ≤ (K : ℝ) := Nat.le_ceil _
    have he3 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hL0 : 0 ≤ L := le_trans hLmin0.le hL1
    have h1 : (exp 1 - 1) * L ≤ 2 * L := mul_le_mul_of_nonneg_right (by linarith) hL0
    push_cast
    linarith only [h1, hL2, hKge, hL0]
  have key := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hF1 hF2) hF3)
    (by norm_num : (0:ℝ) ≤ 40)
  refine le_trans ?_ hδ
  exact sub_le_sub (sub_le_sub (sub_le_sub_left key 1) hE2) hE3

end OMA.E697ii

end

section
open Real Filter
open scoped Topology
namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
lemma exp_neg_lt {E r ℓ : ℝ} (hE : 0 < E) (hr : 0 < r) (hℓ : (|Real.log E| + 1) / r ≤ ℓ) :
    exp (-(r * ℓ)) < E := by
  rw [div_le_iff₀ hr, mul_comm] at hℓ
  calc exp (-(r * ℓ)) < exp (Real.log E) :=
        exp_lt_exp.mpr (by have := neg_abs_le (Real.log E); linarith)
    _ = E := exp_log hE

set_option maxHeartbeats 1000000 in
lemma T_bound {ℓ d ρ κ γ r τ P η c : ℝ} (hℓ : 0 ≤ ℓ) (hτ : 0 < τ) (hκ0 : 0 ≤ κ)
    (hP : exp ((1 + d) * ℓ) ≤ P) (hρ : 3 * ρ * ((1 + η) * c) = d) (hκd : κ ≤ d / 3)
    (hκγ : κ ≤ γ / 4) (hrd : r ≤ d / 3) (hrγ : r ≤ γ / 2) (hd : 0 < d) :
    40 * (exp ℓ ^ 2 * ((P ^ 2)⁻¹ * exp (3 * ρ * ((1 + η) * (c * ℓ))))
        + 3 * exp ℓ * (1 + exp (κ * ℓ) / τ) * (P⁻¹ * exp (ρ * ((1 + η) * (c * ℓ))))
        + 3 * (1 + exp (κ * ℓ) / τ) ^ 2 * exp (-(γ * ℓ))) ≤
      120 * (3 * (1 + 1 / τ) ^ 2) * exp (-(r * ℓ)) := by
  set T := 1 + 1 / τ with hT
  have hT1 : 1 ≤ T := by have : 0 < 1 / τ := by positivity
                         linarith
  have hPpos : 0 < P := lt_of_lt_of_le (exp_pos _) hP
  have hPinv : P⁻¹ ≤ exp (-((1 + d) * ℓ)) := by
    rw [exp_neg]; exact inv_anti₀ (exp_pos _) hP
  have hP2 : (P ^ 2)⁻¹ ≤ exp (-((1 + d) * ℓ)) ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr hPpos.le) hPinv 2
  have he1 : 1 ≤ exp (κ * ℓ) := one_le_exp (mul_nonneg hκ0 hℓ)
  have hK : 1 + exp (κ * ℓ) / τ ≤ T * exp (κ * ℓ) := by
    have : T * exp (κ * ℓ) = exp (κ * ℓ) + exp (κ * ℓ) / τ := by rw [hT]; ring
    linarith
  have hK0 : 0 ≤ 1 + exp (κ * ℓ) / τ := by positivity
  set e := exp (-(r * ℓ)) with he
  have he0 : 0 ≤ e := (exp_pos _).le
  have t1 : exp ℓ ^ 2 * ((P ^ 2)⁻¹ * exp (3 * ρ * ((1 + η) * (c * ℓ)))) ≤ e := by
    calc exp ℓ ^ 2 * ((P ^ 2)⁻¹ * exp (3 * ρ * ((1 + η) * (c * ℓ))))
        ≤ exp ℓ ^ 2 * (exp (-((1 + d) * ℓ)) ^ 2 * exp (3 * ρ * ((1 + η) * (c * ℓ)))) := by
          gcongr
      _ = exp (ℓ + ℓ + (-((1 + d) * ℓ) + -((1 + d) * ℓ) + 3 * ρ * ((1 + η) * (c * ℓ)))) := by
          simp only [sq, Real.exp_add]
      _ = exp (-(d * ℓ)) := by congr 1; linear_combination ℓ * hρ
      _ ≤ e := by
          rw [he]; apply exp_le_exp.mpr
          have : r * ℓ ≤ d * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ
          linarith
  have t2 : 3 * exp ℓ * (1 + exp (κ * ℓ) / τ) * (P⁻¹ * exp (ρ * ((1 + η) * (c * ℓ)))) ≤
      3 * T * e := by
    calc 3 * exp ℓ * (1 + exp (κ * ℓ) / τ) * (P⁻¹ * exp (ρ * ((1 + η) * (c * ℓ))))
        ≤ 3 * exp ℓ * (T * exp (κ * ℓ)) * (exp (-((1 + d) * ℓ)) * exp (ρ * ((1 + η) * (c * ℓ)))) := by
          gcongr
      _ = 3 * T * exp (ℓ + κ * ℓ + -((1 + d) * ℓ) + ρ * ((1 + η) * (c * ℓ))) := by
          simp only [Real.exp_add]; ring
      _ ≤ 3 * T * e := by
          rw [he]; gcongr
          have h1 := mul_le_mul_of_nonneg_right hκd hℓ
          have h2 := mul_le_mul_of_nonneg_right hrd hℓ
          have h3 : ρ * ((1 + η) * (c * ℓ)) = d / 3 * ℓ := by linear_combination (ℓ / 3) * hρ
          linarith
  have t3 : 3 * (1 + exp (κ * ℓ) / τ) ^ 2 * exp (-(γ * ℓ)) ≤ 3 * T ^ 2 * e := by
    calc 3 * (1 + exp (κ * ℓ) / τ) ^ 2 * exp (-(γ * ℓ))
        ≤ 3 * (T * exp (κ * ℓ)) ^ 2 * exp (-(γ * ℓ)) := by gcongr
      _ = 3 * T ^ 2 * exp (κ * ℓ + κ * ℓ + -(γ * ℓ)) := by
          simp only [Real.exp_add]; ring
      _ ≤ 3 * T ^ 2 * e := by
          rw [he]; gcongr
          have h1 := mul_le_mul_of_nonneg_right hκγ hℓ
          have h2 := mul_le_mul_of_nonneg_right hrγ hℓ
          linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have a1 : e ≤ 3 * T ^ 2 * e := by
    have : 1 ≤ 3 * T ^ 2 := by nlinarith
    nlinarith
  have a2 : 3 * T * e ≤ 3 * T ^ 2 * e := by
    have := mul_le_mul_of_nonneg_right hTT he0
    linarith
  linarith

set_option maxHeartbeats 1000000 in
theorem parts_ii_of_goodBlocksF' {α ε0 c : ℝ} (hε0 : 0 < ε0) (hε0' : ε0 < 1) (hc : 0 < c)
    (hthr : 1 < (1 - ε0) * c * Real.log 2)
    (hGB : ∀ κ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ [NeZero m],
      GoodBlocksF m α ε0 c η ((m : ℝ) ^ κ) (1 / 2)) :
    Tendsto (fun m => Erdos697.δ m α) atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun m => (delta_le_one m α).trans_lt hb⟩
  set ε := 1 - a with hεdef
  have hε : 0 < ε := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : Tendsto (fun η : ℝ => (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2) (𝓝 0)
      (𝓝 ((1 - ε0) * c * Real.log 2)) := by
    have : ContinuousAt (fun η : ℝ => (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2) 0 := by fun_prop
    simpa using this.tendsto
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), (1 < (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2 ∧ η < 1 / 4)
      ∧ 0 < η := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    apply nhdsWithin_le_nhds
    exact (hg.eventually (lt_mem_nhds hthr)).and (gt_mem_nhds (by norm_num))
  obtain ⟨η, ⟨hβ, hη4⟩, hη0⟩ := hev.exists
  have hη1 : (0:ℝ) < 1 - η := by linarith
  set β := (1 - ε0) * (1 - η) ^ 2 * c * Real.log 2 with hβdef
  set d := β - 1 with hddef
  have hd : 0 < d := by linarith
  set γ := (1 - (1 / 2 + η) / (1 - η)) * ((1 - η) ^ 2 * c) / 4 with hγdef
  have hγ : 0 < γ := by
    have : (1 / 2 + η) / (1 - η) < 1 := by rw [div_lt_one hη1]; linarith
    have : 0 < 1 - (1 / 2 + η) / (1 - η) := by linarith
    positivity
  set ρ := d / (3 * ((1 + η) * c)) with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hρ : 3 * ρ * ((1 + η) * c) = d := by
    rw [hρdef]; field_simp
  set τ := ρ ^ 2 with hτdef
  have hτ : 0 < τ := by positivity
  have hsqrt : Real.sqrt τ = ρ := Real.sqrt_sq hρ0.le
  set κ := min (d / 3) (γ / 4) with hκdef
  have hκ0 : 0 < κ := lt_min (by linarith) (by linarith)
  set r := min (d / 3) (γ / 2) with hrdef
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  set Kc := 3 * (1 + 1 / τ) ^ 2 with hKc
  have hKc0 : 0 < Kc := by positivity
  set κ2 := -((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) with hκ2
  have hκ20 : 0 < κ2 := by have := coef_neg hε0 hε0'; linarith
  -- eventual conditions in `m`
  have hlogT : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : ∀ X : ℝ, ∀ᶠ m : ℕ in atTop, X ≤ Real.log m := fun X => hlogT.eventually_ge_atTop X
  have hlo : ∀ᶠ m : ℕ in atTop, Real.log m ≤ (1 / (6 * ((1 + η) * c))) * (m : ℝ) ^ ε0 := by
    have h := (isLittleO_log_rpow_atTop hε0).bound (c := 1 / (6 * ((1 + η) * c)))
      (by positivity)
    have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop 1))
    filter_upwards [h2] with m ⟨hm, hm1⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hm1),
      Real.norm_of_nonneg (by positivity)] at hm
    exact hm
  filter_upwards [hGB κ hκ0 η hη0, hX 1, hX (1 / ((1 - ε0) * ((1 - η) ^ 2 * c))),
    hX ((|Real.log (ε / 4)| + 1) / (κ2 * ((1 - η) ^ 2 * c))),
    hX ((|Real.log (ε / 4)| + 1) / ((1 + η) * c)),
    hX ((|Real.log (ε / (240 * Kc))| + 1) / r), hX (Real.log 4 / d), hlo,
    ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4,
    eventually_ge_atTop 1] with m hG hl1 hl2' hl3 hl4 hl5 hl6 hl7 hp4 hm1
  haveI : NeZero m := ⟨by omega⟩
  have hlog : 0 < Real.log m := by linarith
  set ℓ := Real.log m with hℓ
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < m := by linarith
  have hA : 0 < (1 - ε0) * ((1 - η) ^ 2 * c) := by
    have : 0 < 1 - ε0 := by linarith
    positivity
  have hk : 1 ≤ (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) := by
    rw [div_le_iff₀ hA] at hl2'
    have e : (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) = ℓ * ((1 - ε0) * ((1 - η) ^ 2 * c)) := by ring
    rw [e]; linarith
  have hKm : 3 * ((1 + η) * (c * ℓ)) + 2 < (m : ℝ) ^ ε0 := by
    have hB : 0 < (1 + η) * c := by positivity
    have : 3 * ((1 + η) * c) * ℓ ≤ (m : ℝ) ^ ε0 / 2 := by
      have := mul_le_mul_of_nonneg_left hl7 (by positivity : (0:ℝ) ≤ 3 * ((1 + η) * c))
      calc 3 * ((1 + η) * c) * ℓ ≤ 3 * ((1 + η) * c) * (1 / (6 * ((1 + η) * c)) * (m : ℝ) ^ ε0) :=
            this
        _ = (m : ℝ) ^ ε0 / 2 := by field_simp; ring
    have e : 3 * ((1 + η) * (c * ℓ)) = 3 * ((1 + η) * c) * ℓ := by ring
    simp only [Function.comp] at hp4
    rw [e]; linarith
  set k0 := ⌈(1 - ε0) * ((1 - η) ^ 2 * (c * ℓ))⌉₊ with hk0
  have hm_e : (m : ℝ) = exp ℓ := (exp_log hmpos).symm
  have hP : exp ((1 + d) * ℓ) ≤ (2:ℝ) ^ k0 := by
    rw [show (2:ℝ) ^ k0 = exp (k0 * Real.log 2) by rw [Real.exp_nat_mul, Real.exp_log two_pos]]
    apply exp_le_exp.mpr
    have e : (1 + d) * ℓ = (1 - ε0) * ((1 - η) ^ 2 * (c * ℓ)) * Real.log 2 := by
      rw [hddef, hβdef]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hl2.le
  have h4 : 4 * m ≤ 2 ^ k0 := by
    have hd4 : 4 ≤ exp (d * ℓ) := by
      rw [div_le_iff₀ hd] at hl6
      calc (4:ℝ) = exp (Real.log 4) := (exp_log (by norm_num)).symm
        _ ≤ exp (d * ℓ) := exp_le_exp.mpr (by linarith)
    have : (4:ℝ) * m ≤ 2 ^ k0 := by
      calc (4:ℝ) * m ≤ exp (d * ℓ) * exp ℓ := by rw [← hm_e]; gcongr
        _ = exp ((1 + d) * ℓ) := by rw [← Real.exp_add]; ring_nf
        _ ≤ 2 ^ k0 := hP
    exact_mod_cast this
  have hmain := delta_ge_errF m hε0 hε0' hc hη0.le hη4 hτ hκ0.le hG hlog hk hKm h4
  rw [← hℓ, ← hk0] at hmain
  have hmk : (m : ℝ) ^ κ = exp (κ * ℓ) := by rw [Real.rpow_def_of_pos hmpos, mul_comm]
  have h4k : (4:ℝ) ^ k0 = ((2:ℝ) ^ k0) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hT3 : ((1 / 2 + η) / (1 - η) - 1) * ((1 - η) ^ 2 * (c * ℓ)) / 4 = -(γ * ℓ) := by
    rw [hγdef]; ring
  rw [hmk, hsqrt, h4k, hT3, hm_e] at hmain
  have hT := T_bound (P := (2:ℝ) ^ k0) hlog.le hτ hκ0.le hP hρ (min_le_left _ _)
    (min_le_right _ _) (min_le_left _ _) (min_le_right _ _) hd
  have h5 := exp_neg_lt (by positivity : 0 < ε / (240 * Kc)) hr0 hl5
  have h5' : 120 * Kc * exp (-(r * ℓ)) < ε / 2 := by
    have := mul_lt_mul_of_pos_left h5 (by positivity : (0:ℝ) < 120 * Kc)
    rw [show 120 * Kc * (ε / (240 * Kc)) = ε / 2 by field_simp; ring] at this
    exact this
  have hE2 : exp (((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * ((1 - η) ^ 2 * (c * ℓ)))
      < ε / 4 := by
    rw [show ((1 - ε0 - 1) - (1 - ε0) * Real.log (1 - ε0)) * ((1 - η) ^ 2 * (c * ℓ)) =
      -((κ2 * ((1 - η) ^ 2 * c)) * ℓ) by rw [hκ2]; ring]
    exact exp_neg_lt (by positivity) (by positivity) hl3
  have hE3 : exp (-((1 + η) * (c * ℓ))) < ε / 4 := by
    rw [show -((1 + η) * (c * ℓ)) = -(((1 + η) * c) * ℓ) by ring]
    exact exp_neg_lt (by positivity) (by positivity) hl4
  rw [hKc] at h5'
  linarith

set_option maxHeartbeats 1000000 in
/-- **Erdős 697 parts.ii from the weak good block family.** -/
theorem parts_ii_of_goodBlocksF {α : ℝ} (hα : 1 / Real.log 2 < α) (h : GoodBlocksFSeq α) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 < α * Real.log 2 := by rwa [div_lt_iff₀ hl2] at hα
  have hg : Tendsto (fun e : ℝ => (1 - e) * (α - 3 * e) * Real.log 2) (𝓝 0)
      (𝓝 (α * Real.log 2)) := by
    have : ContinuousAt (fun e : ℝ => (1 - e) * (α - 3 * e) * Real.log 2) 0 := by fun_prop
    simpa using this.tendsto
  have hα0 : 0 < α := by
    by_contra h; push_neg at h; nlinarith
  have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), (1 < (1 - e) * (α - 3 * e) * Real.log 2 ∧ e < 1 ∧
      e < α / 8) ∧ 0 < e := by
    refine Filter.Eventually.and ?_ self_mem_nhdsWithin
    apply nhdsWithin_le_nhds
    exact (hg.eventually (lt_mem_nhds h1)).and
      ((gt_mem_nhds (by norm_num)).and (gt_mem_nhds (by linarith)))
  obtain ⟨ε0, ⟨hthr, hε1, hε8⟩, hε0⟩ := hev.exists
  exact parts_ii_of_goodBlocksF' hε0 hε1 (by linarith) hthr
    (fun κ hκ η hη => h ε0 hε0 (by linarith) κ hκ η hη)

end OMA.E697ii

end

section
open Real Filter
namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
/-- the greedy block endpoints `x_{n+1} = ⌊x_n^(1+e)⌋` -/
noncomputable def xs (x0 : ℕ) (e : ℝ) : ℕ → ℕ
  | 0 => x0
  | n + 1 => ⌊((xs x0 e n : ℕ) : ℝ) ^ (1 + e)⌋₊

set_option maxHeartbeats 1000000 in
lemma xs_succ_ge {x0 : ℕ} {e : ℝ} (he : 0 ≤ e) (hx0 : 1 ≤ x0) (n : ℕ) :
    1 ≤ xs x0 e n ∧ xs x0 e n ≤ xs x0 e (n + 1) := by
  induction n with
  | zero =>
    refine ⟨hx0, ?_⟩
    show x0 ≤ ⌊((x0 : ℕ) : ℝ) ^ (1 + e)⌋₊
    apply Nat.le_floor
    have h1 : (1:ℝ) ≤ x0 := by exact_mod_cast hx0
    calc ((x0 : ℕ) : ℝ) = (x0 : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (x0 : ℝ) ^ (1 + e) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  | succ n ih =>
    have h1 : 1 ≤ xs x0 e (n + 1) := le_trans ih.1 ih.2
    refine ⟨h1, ?_⟩
    show xs x0 e (n + 1) ≤ ⌊((xs x0 e (n + 1) : ℕ) : ℝ) ^ (1 + e)⌋₊
    apply Nat.le_floor
    have h1' : (1:ℝ) ≤ xs x0 e (n + 1) := by exact_mod_cast h1
    calc ((xs x0 e (n + 1) : ℕ) : ℝ) = (xs x0 e (n + 1) : ℝ) ^ (1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1' (by linarith)

set_option maxHeartbeats 1000000 in
lemma xs_mono {x0 : ℕ} {e : ℝ} (he : 0 ≤ e) (hx0 : 1 ≤ x0) : Monotone (xs x0 e) :=
  monotone_nat_of_le_succ fun n => (xs_succ_ge he hx0 n).2

set_option maxHeartbeats 1000000 in
lemma xs_ge {x0 : ℕ} {e : ℝ} (he : 0 ≤ e) (hx0 : 1 ≤ x0) (n : ℕ) : x0 ≤ xs x0 e n :=
  xs_mono he hx0 (Nat.zero_le n)

set_option maxHeartbeats 1000000 in
lemma log_xs_le {x0 : ℕ} {e : ℝ} (he : 0 ≤ e) (hx0 : 1 ≤ x0) (n : ℕ) :
    Real.log (xs x0 e n) ≤ (1 + e) ^ n * Real.log x0 := by
  induction n with
  | zero => simp [xs]
  | succ n ih =>
    have h1 : (1:ℝ) ≤ xs x0 e n := by exact_mod_cast (xs_succ_ge he hx0 n).1
    have h2 : (1:ℝ) ≤ xs x0 e (n + 1) := by exact_mod_cast (xs_succ_ge he hx0 (n + 1)).1
    have hfl : ((xs x0 e (n + 1) : ℕ) : ℝ) ≤ ((xs x0 e n : ℕ) : ℝ) ^ (1 + e) :=
      Nat.floor_le (by positivity)
    calc Real.log (xs x0 e (n + 1)) ≤ Real.log (((xs x0 e n : ℕ) : ℝ) ^ (1 + e)) :=
          Real.log_le_log (by linarith) hfl
      _ = (1 + e) * Real.log (xs x0 e n) := Real.log_rpow (by linarith) _
      _ ≤ (1 + e) * ((1 + e) ^ n * Real.log x0) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 + e) ^ (n + 1) * Real.log x0 := by ring

set_option maxHeartbeats 1000000 in
lemma exists_block {f : ℕ → ℕ} (hf : Monotone f) {p : ℕ} :
    ∀ J, f 0 < p → p ≤ f J → ∃ j < J, f j < p ∧ p ≤ f (j + 1) := by
  intro J
  induction J with
  | zero => intro h1 h2; omega
  | succ J ih =>
    intro h1 h2
    by_cases h : p ≤ f J
    · obtain ⟨j, hj, hj'⟩ := ih h1 h
      exact ⟨j, by omega, hj'⟩
    · exact ⟨J, by omega, by omega, h2⟩

set_option maxHeartbeats 1000000 in
lemma sum_subtype_R {β : Type*} [AddCommMonoid β] (s R : Finset ℕ) (h : s ⊆ R) (f : ℕ → β) :
    ∑ p ∈ s.subtype (· ∈ R), f p = ∑ p ∈ s, f p := by
  have := Finset.sum_map (s.subtype (· ∈ R)) (Function.Embedding.subtype (· ∈ R)) f
  rw [Finset.subtype_map, Finset.filter_true_of_mem h] at this
  exact this.symm

set_option maxHeartbeats 1000000 in
lemma sum_subtype_R_filter {β : Type*} [AddCommMonoid β] (s R : Finset ℕ) (h : s ⊆ R)
    (Q : ℕ → Prop) [DecidablePred Q] (f : ℕ → β) :
    ∑ p ∈ (s.subtype (· ∈ R)).filter (fun p : R => Q p), f p = ∑ p ∈ s.filter Q, f p := by
  rw [Finset.sum_filter, Finset.sum_filter]
  exact sum_subtype_R s R h (fun p => if Q p then f p else 0)

set_option maxHeartbeats 1000000 in
/-- a prime `p > m` is coprime to `m`, and `ruF` is its residue -/
lemma ruF_val {m p : ℕ} [NeZero m] (hp : p.Prime) (hpm : m < p) :
    ((ruF m p : (ZMod m)ˣ) : ZMod m) = (p : ZMod m) := by
  have hcop : Nat.Coprime p m := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m)) h
    omega
  unfold ruF; rw [dif_pos hcop]; exact ZMod.coe_unitOfCoprime p hcop

set_option maxHeartbeats 1000000 in
lemma ruF_eq_iff {m p : ℕ} [NeZero m] (hp : p.Prime) (hpm : m < p) (g : (ZMod m)ˣ) :
    ruF m p = g ↔ (p : ZMod m) = (g : ZMod m) := by
  rw [← ruF_val hp hpm]; exact Units.val_inj.symm

set_option maxHeartbeats 1000000 in
/-- the AddChar ↔ DirichletCharacter bridge on `(ZMod m)ˣ` -/
lemma dirichlet_of_addChar {m : ℕ} (ψ : AddChar (Additive (ZMod m)ˣ) ℂ) (hψ : ψ ≠ 0) :
    ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧ ∀ u : (ZMod m)ˣ, χ (u : ZMod m) = ψ (Additive.ofMul u) := by
  let f : (ZMod m)ˣ →* ℂˣ :=
    { toFun := fun u => ⟨ψ (Additive.ofMul u), ψ (Additive.ofMul u⁻¹),
        by rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
          AddChar.map_zero_eq_one],
        by rw [← AddChar.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one,
          AddChar.map_zero_eq_one]⟩
      map_one' := by ext; simp [AddChar.map_zero_eq_one]
      map_mul' := by intro u v; ext; simp [ofMul_mul, AddChar.map_add_eq_mul] }
  refine ⟨MulChar.ofUnitHom f, ?_, fun u => by rw [MulChar.ofUnitHom_coe]; rfl⟩
  intro h1
  apply hψ
  ext g
  have := congrArg (fun χ : DirichletCharacter ℂ m => χ ((Additive.toMul g : (ZMod m)ˣ) : ZMod m)) h1
  simp only [MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at this
  rw [AddChar.zero_apply]
  exact this

end OMA.E697ii

end

section
open Real Filter
namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
lemma wpF_bounds {x0 p : ℕ} (hx0 : 2 ≤ x0) (hp : x0 < p) :
    1 / (p : ℝ) ≤ wpF p ∧ wpF p ≤ (1 + 2 / (x0 : ℝ)) * (1 / (p : ℝ)) ∧
      wpF p - 1 / (p : ℝ) ≤ 2 / (x0 : ℝ) * wpF p := by
  have hx : (2:ℝ) ≤ x0 := by exact_mod_cast hx0
  have hpx : (x0 : ℝ) + 1 ≤ p := by exact_mod_cast hp
  have hp1 : (0:ℝ) < (p : ℝ) - 1 := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  have hx0' : (0:ℝ) < x0 := by linarith
  unfold wpF
  refine ⟨one_div_le_one_div_of_le hp1 (by linarith), ?_, ?_⟩
  · rw [div_le_iff₀ hp1]
    have : (1 + 2 / (x0:ℝ)) * (1 / p) * ((p:ℝ) - 1) = (1 + 2 / x0) * (1 - 1 / p) := by
      field_simp
    rw [this]
    have h1 : 1 / (p:ℝ) ≤ 1 / (x0 + 1) := one_div_le_one_div_of_le (by linarith) hpx
    have h2 : 2 / (x0:ℝ) * (1 / (x0 + 1)) ≤ 2 / x0 - 1 / (x0 + 1) := by
      rw [show 2 / (x0:ℝ) - 1 / (x0 + 1) = (2 * (x0 + 1) - x0) / (x0 * (x0 + 1)) by field_simp]
      rw [show 2 / (x0:ℝ) * (1 / (x0 + 1)) = 2 / (x0 * (x0 + 1)) by field_simp]
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h3 : 2 / (x0:ℝ) * (1 / p) ≤ 2 / x0 * (1 / (x0 + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  · have e : 1 / ((p:ℝ) - 1) - 1 / p = 1 / p * (1 / ((p:ℝ) - 1)) := by field_simp; ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc 1 / (p:ℝ) ≤ 1 / x0 := one_div_le_one_div_of_le hx0' (by linarith)
      _ ≤ 2 / x0 := by apply div_le_div_of_nonneg_right (by norm_num) hx0'.le

set_option maxHeartbeats 1000000 in
/-- the deterministic construction: greedy blocks give `GoodBlocksF` from numeric inputs -/
theorem goodBlocksF_of_data (m : ℕ) [NeZero m] {α ε0 c η e Cw C Bnd : ℝ} {x0 J : ℕ}
    (he0 : 0 < e) (he1 : e < 1) (hx0 : 2 ≤ x0) (hJ : 0 < J) (hmx : m < x0)
    (hδ8 : 2 / (x0 : ℝ) ≤ 1 / 8)
    (hW1 : ∀ j < J,
      (∀ a : (ZMod m)ˣ,
        ∑ p ∈ (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter
            (fun p : ℕ => p.Prime ∧ ((p : ZMod m) = (a : ZMod m))), (1 : ℝ) / p ≤
          Cw / Nat.totient m *
            ∑ p ∈ (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter Nat.Prime, (1 : ℝ) / p) ∧
      (1 - e) * Real.log (1 + e) ≤
        ∑ p ∈ (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter Nat.Prime, (1 : ℝ) / p ∧
      ∑ p ∈ (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter Nat.Prime, (1 : ℝ) / p ≤
        (1 + e) * Real.log (1 + e))
    (hCw : 0 ≤ Cw) (hloss : (1 + 2 / (x0 : ℝ)) * Cw ≤ C)
    (hW2 : ∀ χ : DirichletCharacter ℂ m, χ ≠ 1 →
      (∑ p ∈ (Finset.Ioc x0 (xs x0 e J)).filter Nat.Prime, χ (p : ZMod m) / (p : ℂ)).re ≤ Bnd)
    (hBnd : Bnd ≤ 3 / 8 * (J * ((1 - e) * Real.log (1 + e))))
    (hlogp : (1 + e) ^ J * Real.log x0 ≤ (m : ℝ) ^ (α - ε0))
    (htlo : (1 - η) * (c * Real.log m) ≤ J * ((1 - e) * Real.log (1 + e)))
    (hthi : J * ((1 + 2 / (x0 : ℝ)) * ((1 + e) * Real.log (1 + e))) ≤ (1 + η) * (c * Real.log m))
    (hblk : (1 + 2 / (x0 : ℝ)) * ((1 + e) * Real.log (1 + e)) ≤ η) :
    GoodBlocksF m α ε0 c η C (1 / 2) := by
  classical
  have he : 0 ≤ e := he0.le
  have hx1 : 1 ≤ x0 := by omega
  set δ := 2 / (x0 : ℝ) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set R := (Finset.Ioc x0 (xs x0 e J)).filter Nat.Prime with hRdef
  set blk : ℕ → Finset ℕ := fun j => (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter Nat.Prime
    with hblkdef
  set B : Fin J → Finset R := fun j => (blk j).subtype (· ∈ R) with hBdef
  have hmono := xs_mono he hx1 (x0 := x0)
  have hblkR : ∀ j : Fin J, blk j ⊆ R := by
    intro j p hp
    simp only [hblkdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    simp only [hRdef, Finset.mem_filter, Finset.mem_Ioc]
    have h1 := xs_ge he hx1 (x0 := x0) j
    have h2 := hmono (show (j : ℕ) + 1 ≤ J from j.2)
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hRp : ∀ p ∈ R, p.Prime ∧ x0 < p := by
    intro p hp
    simp only [hRdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1⟩
  have hsumB : ∀ (j : Fin J) (f : ℕ → ℝ), ∑ p ∈ B j, f p = ∑ p ∈ blk j, f p :=
    fun j f => sum_subtype_R _ _ (hblkR j) f
  have hW := fun j : Fin J => hW1 j j.2
  -- block masses
  have hmass1 : ∀ j : Fin J, ∑ p ∈ blk j, wpF p ≤ (1 + δ) * ∑ p ∈ blk j, (1 : ℝ) / p := by
    intro j
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (wpF_bounds hx0 (hRp p (hblkR j hp)).2).2.1
  have hmass0 : ∀ j : Fin J, ∑ p ∈ blk j, (1 : ℝ) / p ≤ ∑ p ∈ blk j, wpF p :=
    fun j => Finset.sum_le_sum fun p hp => (wpF_bounds hx0 (hRp p (hblkR j hp)).2).1
  have hlo_j : ∀ j : Fin J, (1 - e) * Real.log (1 + e) ≤ ∑ p ∈ B j, wpF p := by
    intro j; rw [hsumB]; exact (hW j).2.1.trans (hmass0 j)
  have hhi_j : ∀ j : Fin J, ∑ p ∈ B j, wpF p ≤ (1 + δ) * ((1 + e) * Real.log (1 + e)) := by
    intro j; rw [hsumB]
    exact (hmass1 j).trans (mul_le_mul_of_nonneg_left (hW j).2.2 (by linarith))
  -- nonempty
  have hlpos : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
  have hne : ∀ j : Fin J, (B j).Nonempty := by
    intro j
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hlo_j j
    rw [h, Finset.sum_empty] at this
    have : 0 < (1 - e) * Real.log (1 + e) := mul_pos (by linarith) hlpos
    linarith
  -- disjoint / cover
  have hdisj : ∀ i j : Fin J, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hpi hpj
    simp only [hBdef, Finset.mem_subtype, hblkdef, Finset.mem_filter, Finset.mem_Ioc] at hpi hpj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := hmono (show (i : ℕ) + 1 ≤ j by omega); omega
    · have := hmono (show (j : ℕ) + 1 ≤ i by omega); omega
  have hcov : Finset.univ.biUnion B = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hp := p.2
    simp only [hRdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨j, hj, hj'⟩ := exists_block hmono J (show xs x0 e 0 < p from hp.1.1) hp.1.2
    refine ⟨⟨j, hj⟩, ?_⟩
    simp only [hBdef, Finset.mem_subtype, hblkdef, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨hj', hp.2⟩
  have hpd : (↑(Finset.univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint B :=
    fun i _ j _ hij => hdisj i j hij
  have htot : ∑ p : R, wpF p = ∑ j, ∑ p ∈ B j, wpF p := by
    rw [← Finset.sum_biUnion hpd, hcov]
  have hTlo : (J : ℝ) * ((1 - e) * Real.log (1 + e)) ≤ ∑ j, ∑ p ∈ B j, wpF p := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hlo_j j
    simpa [Finset.sum_const, Finset.card_univ] using this
  have hThi : ∑ j, ∑ p ∈ B j, wpF p ≤ (J : ℝ) * ((1 + δ) * ((1 + e) * Real.log (1 + e))) := by
    have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hhi_j j
    simpa [Finset.sum_const, Finset.card_univ] using this
  refine ⟨R, J, B, ?_, ?_, hdisj, hcov, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hne ⟨0, hJ⟩
    exact ⟨p.1, p.2⟩
  · intro p hp; exact ⟨(hRp p hp).1, by have := (hRp p hp).2; omega⟩
  · -- W1
    intro j g
    have hm_p : ∀ p ∈ blk j, m < p := fun p hp => by
      have := (hRp p (hblkR j hp)).2; omega
    rw [sum_subtype_R_filter _ _ (hblkR j) (fun p => ruF m p = g), hsumB]
    have hfeq : (blk j).filter (fun p => ruF m p = g) =
        (Finset.Ioc (xs x0 e j) (xs x0 e (j + 1))).filter
          (fun p : ℕ => p.Prime ∧ ((p : ZMod m) = (g : ZMod m))) := by
      ext p
      simp only [hblkdef, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have : m < p := by have := xs_ge he hx1 (x0 := x0) j; omega
        exact ⟨h1, h2, (ruF_eq_iff h2 this g).mp h3⟩
      · rintro ⟨h1, h2, h3⟩
        have : m < p := by have := xs_ge he hx1 (x0 := x0) j; omega
        exact ⟨⟨h1, h2⟩, (ruF_eq_iff h2 this g).mpr h3⟩
    have hcard : (Fintype.card (ZMod m)ˣ : ℝ) = Nat.totient m := by
      rw [ZMod.card_units_eq_totient]
    rw [hcard]
    have htot0 : (0:ℝ) ≤ Nat.totient m := by positivity
    calc ∑ p ∈ (blk j).filter (fun p => ruF m p = g), wpF p
        ≤ (1 + δ) * ∑ p ∈ (blk j).filter (fun p => ruF m p = g), (1 : ℝ) / p := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun p hp =>
            (wpF_bounds hx0 (hRp p (hblkR j (Finset.mem_filter.mp hp).1)).2).2.1
      _ ≤ (1 + δ) * (Cw / Nat.totient m * ∑ p ∈ blk j, (1 : ℝ) / p) := by
          rw [hfeq]; exact mul_le_mul_of_nonneg_left ((hW j).1 g) (by linarith)
      _ ≤ (1 + δ) * (Cw / Nat.totient m * ∑ p ∈ blk j, wpF p) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass0 j)
            (by positivity)) (by linarith)
      _ = ((1 + δ) * Cw) / Nat.totient m * ∑ p ∈ blk j, wpF p := by ring
      _ ≤ C / Nat.totient m * ∑ p ∈ blk j, wpF p := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun p hp => by
            have := (wpF_bounds hx0 (hRp p (hblkR j hp)).2).1
            have : (0:ℝ) ≤ 1 / p := by positivity
            linarith)
          exact div_le_div_of_nonneg_right hloss htot0
  · -- W2
    intro ψ hψ
    obtain ⟨χ, hχ, hχψ⟩ := dirichlet_of_addChar ψ hψ
    have hterm : ∀ p : R, (wpF p : ℂ) * ψ (Additive.ofMul (ruF m p)) =
        χ ((p : ℕ) : ZMod m) / ((p : ℕ) : ℂ) + ((wpF p - 1 / (p : ℝ) : ℝ) : ℂ) * χ ((p : ℕ) : ZMod m) := by
      intro p
      have hpm : m < (p : ℕ) := by have := (hRp p p.2).2; omega
      rw [← hχψ, ruF_val (hRp p p.2).1 hpm]
      have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
        have := (hRp p p.2).1.pos; exact_mod_cast this.ne'
      push_cast; field_simp; ring
    rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, Complex.add_re]
    have h1 : (∑ p : R, χ ((p : ℕ) : ZMod m) / ((p : ℕ) : ℂ)).re ≤ Bnd := by
      have := hW2 χ hχ
      rwa [← Finset.sum_coe_sort R] at this
    have h2 : (∑ p : R, ((wpF p - 1 / (p : ℝ) : ℝ) : ℂ) * χ ((p : ℕ) : ZMod m)).re ≤
        δ * ∑ p : R, wpF p := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hb := wpF_bounds hx0 (hRp p p.2).2
      have hnn : 0 ≤ wpF p - 1 / (p : ℝ) := by linarith [hb.1]
      calc (((wpF p - 1 / (p : ℝ) : ℝ) : ℂ) * χ ((p : ℕ) : ZMod m)).re
          ≤ ‖((wpF p - 1 / (p : ℝ) : ℝ) : ℂ) * χ ((p : ℕ) : ZMod m)‖ := Complex.re_le_norm _
        _ ≤ wpF p - 1 / (p : ℝ) := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_of_le_one_right hnn (DirichletCharacter.norm_le_one χ _)
        _ ≤ δ * wpF p := hb.2.2
    rw [htot] at h2 ⊢
    have hT0 : 0 ≤ ∑ j, ∑ p ∈ B j, wpF p := le_trans (by
      have : 0 ≤ (1 - e) * Real.log (1 + e) := mul_nonneg (by linarith) hlpos.le
      positivity) hTlo
    have := mul_le_mul_of_nonneg_right hδ8 hT0
    linarith
  · -- log p
    intro p hp
    have hp' := hRp p hp
    simp only [hRdef, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.1.pos
    calc Real.log p ≤ Real.log (xs x0 e J) := Real.log_le_log hp0 (by exact_mod_cast hp.1.2)
      _ ≤ (1 + e) ^ J * Real.log x0 := log_xs_le he hx1 J
      _ ≤ _ := hlogp
  · intro j
    exact (hhi_j j).trans hblk
  · exact htlo.trans hTlo
  · exact hThi.trans hthi

end OMA.E697ii

end

section
open Real Filter
namespace OMA.E697ii

set_option maxHeartbeats 1000000 in
/-- **the glue**: the two analytic interfaces give the weak good block family -/
theorem goodBlocksFSeq_of_iface {α : ℝ} (hα : 0 < α) (h1 : W1_ifaceA) (h2 : W2_iface) :
    GoodBlocksFSeq α := by
  intro ε0 hε0 h8 κ hκ η hη
  obtain ⟨C0, hC0⟩ := h2
  set e := min (η / 8) (1 / 16) with hedef
  have he0 : 0 < e := lt_min (by linarith) (by norm_num)
  have he8 : e ≤ η / 8 := min_le_left _ _
  have he16 : e ≤ 1 / 16 := min_le_right _ _
  have he1 : e < 1 := by linarith
  set c := α - 3 * ε0 with hcdef
  have hc5 : 5 * ε0 < c := by linarith
  have hc0 : 0 < c := by linarith
  set ℓ' := Real.log (1 + e) with hℓ'
  have hℓ'0 : 0 < ℓ' := Real.log_pos (by linarith)
  have hℓ'e : ℓ' ≤ e := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + e); linarith
  -- eventual conditions
  have hlogT : Tendsto (fun m : ℕ => Real.log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hX : ∀ X : ℝ, ∀ᶠ m : ℕ in atTop, X ≤ Real.log m := fun X => hlogT.eventually_ge_atTop X
  have hR : ∀ X : ℝ, ∀ᶠ m : ℕ in atTop, X ≤ (m : ℝ) := fun X =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop X
  have hpw : ∀ {s : ℝ}, 0 < s → ∀ X : ℝ, ∀ᶠ m : ℕ in atTop, X ≤ (m : ℝ) ^ s := fun hs X =>
    ((tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X
  have hlo : ∀ᶠ m : ℕ in atTop, Real.log m ≤ (1 / 2) * (m : ℝ) ^ ε0 := by
    have h := (isLittleO_log_rpow_atTop hε0).bound (c := 1 / 2) (by norm_num)
    have h2 := tendsto_natCast_atTop_atTop.eventually (h.and (eventually_ge_atTop 1))
    filter_upwards [h2] with m ⟨hm, hm1⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hm1),
      Real.norm_of_nonneg (by positivity)] at hm
    exact hm
  have hll : ∀ᶠ m : ℕ in atTop, Real.log (Real.log m + 2) ≤ ε0 / 8 * (Real.log m + 2) := by
    have h := Real.isLittleO_log_id_atTop.bound (c := ε0 / 8) (by positivity)
    have hT : Tendsto (fun m : ℕ => Real.log m + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 hlogT
    filter_upwards [hT.eventually (h.and (eventually_ge_atTop 1))] with m ⟨hm, hm1⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hm1), id, Real.norm_of_nonneg (by linarith)] at hm
    exact hm
  filter_upwards [h1 (κ / 2) (by positivity) e he0 he1 ε0 hε0 α hα, hR 16, hR (2 / e), hlo,
    hpw hε0 4, hpw (by positivity : 0 < κ / 2) 2, hX (1 / c), hll,
    hX ((ε0 / 4 + Real.log 3 + C0) / (ε0 / 2))]
    with m hW1m hm16 hme hlo' hp4 hk2 hcl hll' hC0'
  intro _
  set ℓ := Real.log m with hℓ
  have hmpos : (0:ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by exact_mod_cast (show (1:ℝ) ≤ m by linarith)
  have hℓ0 : 0 < ℓ := by
    rw [div_le_iff₀ hc0] at hcl
    nlinarith
  set t := (m : ℝ) ^ ε0 with ht
  have ht4 : 4 ≤ t := hp4
  set x0 := ⌈exp t⌉₊ with hx0def
  have hx0ge : exp t ≤ x0 := Nat.le_ceil _
  have hx0lt : (x0 : ℝ) < exp t + 1 := Nat.ceil_lt_add_one (exp_pos t).le
  have hmx : m < x0 := by
    have : (m : ℝ) < x0 := by
      calc (m : ℝ) = exp ℓ := (exp_log hmpos).symm
        _ < exp t := exp_lt_exp.mpr (by linarith)
        _ ≤ x0 := hx0ge
    exact_mod_cast this
  have hx0r : (16 : ℝ) < x0 := by
    have : (m : ℝ) < x0 := by exact_mod_cast hmx
    linarith
  have hx0_2 : 2 ≤ x0 := by
    have : (2 : ℝ) ≤ x0 := by linarith
    exact_mod_cast this
  have hδ8 : 2 / (x0 : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hδe : 2 / (x0 : ℝ) ≤ e := by
    have : (2 / e : ℝ) < x0 := by have : (m : ℝ) < x0 := by exact_mod_cast hmx
                                  linarith
    rw [div_le_iff₀ (by linarith)]
    rw [div_lt_iff₀ he0] at this
    linarith
  have hlogx0 : Real.log x0 ≤ t + 1 := by
    have h1' : (x0 : ℝ) ≤ exp (t + 1) := by
      have h2' : (2 : ℝ) ≤ exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
      have h3 : 1 ≤ exp t := one_le_exp (by linarith)
      rw [Real.exp_add]; nlinarith
    calc Real.log x0 ≤ Real.log (exp (t + 1)) :=
          Real.log_le_log (by linarith [exp_pos t]) h1'
      _ = t + 1 := Real.log_exp _
  have hlogx0' : 0 ≤ Real.log x0 := Real.log_nonneg (by linarith)
  -- J
  set L := c * ℓ with hL
  have hL1 : 1 ≤ L := by rw [div_le_iff₀ hc0] at hcl; rw [hL]; linarith
  set J := ⌈L / ℓ'⌉₊ with hJdef
  have hJ1 : L ≤ J * ℓ' := by
    have := Nat.le_ceil (L / ℓ')
    rw [div_le_iff₀ hℓ'0] at this; exact this
  have hJ2 : (J : ℝ) * ℓ' < L + ℓ' := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L / ℓ' by positivity)
    have h := mul_lt_mul_of_pos_right this hℓ'0
    rw [add_mul, div_mul_cancel₀ _ hℓ'0.ne', one_mul] at h
    exact h
  have hJ : 0 < J := Nat.ceil_pos.mpr (by positivity)
  -- log p bound
  have hpowJ : (1 + e) ^ J * Real.log x0 ≤ (m : ℝ) ^ (α - ε0) := by
    have hJe : (1 + e) ^ J = exp (J * ℓ') := by
      rw [Real.exp_nat_mul, hℓ', Real.exp_log (by linarith)]
    have hmc : exp L = (m : ℝ) ^ c := by rw [Real.rpow_def_of_pos hmpos, hL, mul_comm]
    have h1' : (1 + e) ^ J ≤ (m : ℝ) ^ c * (1 + e) := by
      rw [hJe, ← hmc, show (1 + e) = exp ℓ' by rw [hℓ', Real.exp_log (by linarith)],
        ← Real.exp_add]
      exact exp_le_exp.mpr hJ2.le
    have hsplit : (m : ℝ) ^ (α - ε0) = (m : ℝ) ^ c * t * t := by
      rw [ht, ← Real.rpow_add hmpos, ← Real.rpow_add hmpos, hcdef]; ring_nf
    rw [hsplit]
    have hmc0 : 0 ≤ (m : ℝ) ^ c := by positivity
    have h3 : Real.log x0 ≤ 2 * t := by linarith
    calc (1 + e) ^ J * Real.log x0 ≤ ((m : ℝ) ^ c * (1 + e)) * (2 * t) :=
          mul_le_mul h1' h3 hlogx0' (by positivity)
      _ ≤ (m : ℝ) ^ c * 4 * t := by
          have : (1 + e) * 2 ≤ 4 := by linarith
          have := mul_le_mul_of_nonneg_left this (mul_nonneg hmc0 (by linarith : (0:ℝ) ≤ t))
          nlinarith
      _ ≤ (m : ℝ) ^ c * t * t := by
          have := mul_le_mul_of_nonneg_left ht4 (mul_nonneg hmc0 (by linarith : (0:ℝ) ≤ t))
          nlinarith
  have hαle : (m : ℝ) ^ (α - ε0) ≤ (m : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxsJ : Real.log (xs x0 e J) ≤ (m : ℝ) ^ α :=
    ((log_xs_le he0.le (by omega) J).trans hpowJ).trans hαle
  -- W2 bound
  set Bnd := Real.log (Real.log m + 2) + Real.log (Real.log x0 + 1) + C0 with hBnd
  have hlx : Real.log (Real.log x0 + 1) ≤ Real.log 3 + ε0 * ℓ := by
    have h1' : Real.log x0 + 1 ≤ 3 * t := by linarith
    calc Real.log (Real.log x0 + 1) ≤ Real.log (3 * t) := Real.log_le_log (by linarith) h1'
      _ = Real.log 3 + Real.log t := Real.log_mul (by norm_num) (by linarith)
      _ = Real.log 3 + ε0 * ℓ := by rw [ht, Real.log_rpow hmpos]
  have hBnd' : Bnd ≤ 3 / 8 * (J * ((1 - e) * ℓ')) := by
    rw [div_le_iff₀ (by positivity)] at hC0'
    have hA : (15 / 16) * L ≤ J * ((1 - e) * ℓ') := by
      have : (15 / 16 : ℝ) ≤ 1 - e := by linarith
      calc (15 / 16) * L ≤ (1 - e) * (J * ℓ') :=
            mul_le_mul this hJ1 (by linarith) (by linarith)
        _ = J * ((1 - e) * ℓ') := by ring
    have hB : 5 * ε0 * ℓ ≤ L := by rw [hL]; exact mul_le_mul_of_nonneg_right hc5.le hℓ0.le
    have hll2 : Real.log (Real.log m + 2) ≤ ε0 / 8 * (ℓ + 2) := hll'
    rw [hBnd]
    nlinarith
  -- interval monotonicity
  have hmono := xs_mono he0.le (show 1 ≤ x0 by omega) (x0 := x0)
  refine goodBlocksF_of_data m (α := α) (ε0 := ε0) (c := c) (η := η) (e := e)
    (Cw := (m : ℝ) ^ (κ / 2)) (C := (m : ℝ) ^ κ) (Bnd := Bnd) (x0 := x0) (J := J)
    he0 he1 hx0_2 hJ hmx hδ8 ?_ (by positivity) ?_ ?_ hBnd' hpowJ ?_ ?_ ?_
  · intro j hj
    have hge : exp ((m : ℝ) ^ ε0) ≤ (xs x0 e j : ℝ) :=
      hx0ge.trans (by exact_mod_cast xs_ge he0.le (show 1 ≤ x0 by omega) j)
    have hle : Real.log (xs x0 e j) ≤ (m : ℝ) ^ α := by
      refine le_trans (Real.log_le_log ?_ (by exact_mod_cast hmono hj.le)) hxsJ
      have := xs_ge he0.le (show 1 ≤ x0 by omega) (x0 := x0) j
      have : (1 : ℝ) ≤ xs x0 e j := by exact_mod_cast (show 1 ≤ xs x0 e j by omega)
      linarith
    exact hW1m (xs x0 e j) hge hle
  · have hk : (m : ℝ) ^ κ = (m : ℝ) ^ (κ / 2) * (m : ℝ) ^ (κ / 2) := by
      rw [← Real.rpow_add hmpos]; ring_nf
    rw [hk]
    have : 1 + 2 / (x0 : ℝ) ≤ 2 := by linarith
    have h0 : 0 ≤ (m : ℝ) ^ (κ / 2) := by positivity
    have a1 := mul_le_mul_of_nonneg_right this h0
    have a2 := mul_le_mul_of_nonneg_right hk2 h0
    linarith
  · intro χ hχ
    exact hC0 m hm1 χ hχ x0 (xs x0 e J) hx0_2 (xs_ge he0.le (by omega) J)
  · -- total lower
    have : (1 - η) * L ≤ (1 - e) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2' : (1 - e) * L ≤ (1 - e) * (J * ℓ') := mul_le_mul_of_nonneg_left hJ1 (by linarith)
    have e3 : (1 - e) * (J * ℓ') = J * ((1 - e) * ℓ') := by ring
    show (1 - η) * L ≤ J * ((1 - e) * ℓ')
    linarith
  · -- total upper
    have hJu : (J : ℝ) * ℓ' ≤ (1 + e) * L := by
      have : e * 1 ≤ e * L := mul_le_mul_of_nonneg_left hL1 he0.le
      linarith
    have hJ0 : (0:ℝ) ≤ J * ℓ' := by positivity
    have h3 : (J : ℝ) * ((1 + 2 / (x0 : ℝ)) * ((1 + e) * ℓ')) ≤ (1 + e) ^ 3 * L := by
      have hd : 1 + 2 / (x0 : ℝ) ≤ 1 + e := by linarith
      calc (J : ℝ) * ((1 + 2 / (x0 : ℝ)) * ((1 + e) * ℓ'))
          = (1 + 2 / (x0 : ℝ)) * (1 + e) * (J * ℓ') := by ring
        _ ≤ (1 + e) * (1 + e) * ((1 + e) * L) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hd (by linarith)) hJu hJ0
            positivity
        _ = (1 + e) ^ 3 * L := by ring
    have h4 : (1 + e) ^ 3 ≤ 1 + η := by
      have q1 : (1 + e) ^ 3 = 1 + 3 * e + 3 * (e * e) + e * e * e := by ring
      have q2 : e * e ≤ e * (1 / 16) := mul_le_mul_of_nonneg_left he16 he0.le
      have q3 : e * e * e ≤ e * e * 1 := mul_le_mul_of_nonneg_left he1.le (by positivity)
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0:ℝ) ≤ L)
    show (J : ℝ) * ((1 + 2 / (x0 : ℝ)) * ((1 + e) * ℓ')) ≤ (1 + η) * L
    linarith
  · -- block mass
    have hd : 1 + 2 / (x0 : ℝ) ≤ 1 + e := by linarith
    calc (1 + 2 / (x0 : ℝ)) * ((1 + e) * ℓ') ≤ (1 + e) * ((1 + e) * e) := by
          apply mul_le_mul hd (mul_le_mul_of_nonneg_left hℓ'e (by linarith)) (by positivity)
            (by linarith)
      _ ≤ η := by
          have q1 : (1 + e) * ((1 + e) * e) = e + 2 * (e * e) + e * e * e := by ring
          have q2 : e * e ≤ e * (1 / 16) := mul_le_mul_of_nonneg_left he16 he0.le
          have q3 : e * e * e ≤ e * e * 1 := mul_le_mul_of_nonneg_left he1.le (by positivity)
          linarith

end OMA.E697ii

end

open Filter Real
open scoped Topology

set_option maxHeartbeats 1000000 in
/-- **Erdős 697 parts.ii.** -/
theorem OMA.solution : type_of% @Erdos697.erdos_697.parts.ii := by
  intro α hα
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα0 : 0 < α := lt_trans (by positivity) hα
  exact OMA.E697ii.parts_ii_of_goodBlocksF hα
    (OMA.E697ii.goodBlocksFSeq_of_iface hα0 OMA.E697ii.W1_ifaceA_holds OMA.E697ii.W2.W2_iface)
