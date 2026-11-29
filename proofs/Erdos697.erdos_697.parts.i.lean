import FormalConjectures.ErdosProblems.«697»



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

/-- `count S b = #{n < b | n ∈ S}`. -/
noncomputable def count (S : Set ℕ) (b : ℕ) : ℕ :=
  open scoped Classical in ∑ i ∈ Finset.range b, if i ∈ S then 1 else 0

lemma count_add_period {S : Set ℕ} {L : ℕ} (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (b : ℕ) :
    count S (L + b) = count S L + count S b := by
  classical
  unfold count
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm L i, hper]

lemma count_mul_add {S : Set ℕ} {L : ℕ} (hper : ∀ n, n + L ∈ S ↔ n ∈ S) (q r : ℕ) :
    count S (q * L + r) = q * count S L + count S r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * L + r = L + (q * L + r) by ring, count_add_period hper, ih]
    ring

lemma count_le_self (S : Set ℕ) (b : ℕ) : count S b ≤ b := by
  classical
  unfold count
  calc _ ≤ ∑ _i ∈ Finset.range b, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    _ = b := by simp

lemma ncard_eq_count (S : Set ℕ) (b : ℕ) : ((S ∩ Set.univ) ∩ Set.Iio b).ncard = count S b := by
  classical
  have : (S ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
    ext n; simp [and_comm]
  rw [this, Set.ncard_coe_finset, Finset.card_filter]
  rfl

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

/-- `δ`'s defining property, from `density_exists'` (needs the `Classical.epsilon`
definition of #8550). -/
theorem hasDensity_δ' (m : ℕ) (α : ℝ) : Set.HasDensity
    {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} (Erdos697.δ m α) :=
  (Erdos697.density_exists m α).choose_spec

end OMA.E697


/-!
Averages of `w ^ Ω (gcd M e)` over `e < M`: the product formula over primes and local bounds.
-/

open Finset ArithmeticFunction

namespace OMA.E697i

/-- `A w M = ∑_{e < M} w ^ Ω (gcd M e)`. -/
noncomputable def A (w : ℝ) (M : ℕ) : ℝ := ∑ e ∈ range M, w ^ cardFactors (M.gcd e)

noncomputable def Fw (w : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else w ^ cardFactors n, by simp⟩

noncomputable def phiR : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩

lemma Fw_apply (w : ℝ) {n : ℕ} (hn : n ≠ 0) : Fw w n = w ^ cardFactors n := by
  simp [Fw, hn]

lemma Fw_mult (w : ℝ) : (Fw w).IsMultiplicative := by
  refine ⟨by simp [Fw], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [Fw, hm]
  by_cases hn : n = 0
  · simp [Fw, hn]
  rw [Fw_apply w hm, Fw_apply w hn, Fw_apply w (mul_ne_zero hm hn), cardFactors_mul hm hn,
    pow_add]

lemma phiR_mult : phiR.IsMultiplicative := by
  refine ⟨by simp [phiR], fun {m n} hmn => ?_⟩
  simp [phiR, Nat.totient_mul hmn]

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

/-- Local factor at `p ^ a`. -/
noncomputable def T (w : ℝ) (p a : ℕ) : ℝ := ∑ j ∈ range (a + 1), w ^ j * ((p ^ (a - j)).totient : ℝ)

lemma conv_pp (w : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) : (Fw w * phiR) (p ^ a) = T w p a := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => Fw w x * phiR y),
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.pow_div hj hp.pos, Fw_apply w (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]
  simp [phiR]

lemma T_zero (w : ℝ) (p : ℕ) : T w p 0 = 1 := by simp [T]

lemma T_succ (w : ℝ) (p a : ℕ) : T w p (a + 1) = ((p ^ (a + 1)).totient : ℝ) + w * T w p a := by
  unfold T
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, Nat.add_sub_add_right]
  ring

lemma T_nonneg {w : ℝ} (hw : 0 ≤ w) (p a : ℕ) : 0 ≤ T w p a :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma totient_pp_cast {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((p ^ (a + 1)).totient : ℝ) = (p : ℝ) ^ a * ((p : ℝ) - 1) := by
  rw [Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  ring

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

lemma A_prod (w : ℝ) {M : ℕ} (hM : M ≠ 0) :
    A w M = ∏ p ∈ M.primeFactors, T w p (M.factorization p) := by
  rw [A_eq_conv w hM, ((Fw_mult w).mul phiR_mult).multiplicative_factorization _ hM, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun p hp => conv_pp w (Nat.prime_of_mem_primeFactors hp) _

lemma cast_eq_prod {M : ℕ} (hM : M ≠ 0) :
    (M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) ^ (M.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hM]
  rw [Finsupp.prod, Nat.support_factorization]
  push_cast
  rfl

lemma A_le_z {z : ℝ} (hz1 : 1 ≤ z) (hz2 : z < 2) {M : ℕ} (hM : M ≠ 0) :
    A z M ≤ M * ∏ p ∈ M.primeFactors, (((p : ℝ) - 1) / ((p : ℝ) - z)) := by
  rw [A_prod z hM, cast_eq_prod hM, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun p _ => T_nonneg (by linarith) _ _) fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact T_le_z hz1 hp' (by have := hp'.two_le; exact lt_of_lt_of_le hz2 (by exact_mod_cast this)) _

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


open Finset ArithmeticFunction Real

namespace OMA.E697i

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

/-- A product bounded termwise by exponentials. -/
lemma prod_le_exp_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h : ∀ i ∈ s, f i ≤ exp (g i)) : ∏ i ∈ s, f i ≤ exp (∑ i ∈ s, g i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod h0 h

/-- Primes up to `N`. -/
def P (N : ℕ) : Finset ℕ := (range (N + 1)).filter Nat.Prime

/-- `S N = ∑_{p ≤ N} 1/p`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ p ∈ P N, (1 : ℝ) / p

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

open Finset Real

namespace OMA.E697i

/-- `Am n = ∑_{p ≤ n} log p / p`. -/
noncomputable def Am (n : ℕ) : ℝ := ∑ p ∈ P n, Real.log p / p

lemma div_le_fact (n : ℕ) {p : ℕ} (hp : p.Prime) : n / p ≤ (n.factorial).factorization p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  have h := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Finset.Ico 1 (n + 1) by simp; omega)
  simpa using h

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

lemma P_succ (n : ℕ) : P (n + 1) = if (n + 1).Prime then insert (n + 1) (P n) else P n := by
  unfold P
  rw [Finset.range_add_one, Finset.filter_insert]

lemma not_mem_P (n : ℕ) : n + 1 ∉ P n := by simp [P]

lemma S_succ (n : ℕ) : S (n + 1) = S n + (if (n + 1).Prime then 1 / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold S
  rw [P_succ]
  split_ifs
  · rw [Finset.sum_insert (not_mem_P n), add_comm]
  · simp

lemma Am_succ (n : ℕ) :
    Am (n + 1) = Am n + (if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) else 0) := by
  unfold Am
  rw [P_succ]
  split_ifs
  · rw [Finset.sum_insert (not_mem_P n), add_comm]
  · simp

noncomputable def G (n : ℕ) : ℝ :=
  S n - (Am n - Real.log n - Real.log 4) / Real.log n - Real.log (Real.log n)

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

lemma G_le {n : ℕ} (hn : 2 ≤ n) : G n ≤ G 2 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (G_step hk).trans ih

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

open Finset ArithmeticFunction Real Filter
open scoped Topology

namespace OMA.E697i

/-- The divisors `1 < d < X`, `d ≡ 1 (mod m)`. -/
noncomputable def D (m : ℕ) (X : ℝ) : Finset ℕ :=
  open scoped Classical in (Finset.Icc 2 ⌊X⌋₊).filter (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) < X)

/-- The set from Erdős 697. -/
def Sset (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α)) ∧ d ∣ n}

lemma dvd_L {N d : ℕ} (h2 : 2 ≤ d) (hN : d ≤ N) : d ∣ N.factorial ^ 2 :=
  (Nat.dvd_factorial (by omega) hN).trans (dvd_pow_self _ two_ne_zero)

lemma delta_eq (m : ℕ) (α : ℝ) :
    Erdos697.δ m α = (OMA.E697.count (Sset m α) ((⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2) : ℝ) /
      (((⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2 : ℕ) : ℝ) := by
  set L := (⌊exp ((m : ℝ) ^ α)⌋₊).factorial ^ 2
  have hL : 0 < L := by positivity
  have hdL : ∀ d : ℕ, (d : ℝ) ∈ Set.Ioo 1 (exp ((m : ℝ) ^ α)) → d ∣ L := fun d hd => by
    have h1 : 1 < d := by exact_mod_cast hd.1
    exact dvd_L (by omega) (Nat.le_floor hd.2.le)
  have hper : ∀ n, n + L ∈ Sset m α ↔ n ∈ Sset m α := fun n => by
    constructor
    · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mp h3⟩
    · rintro ⟨d, h1, h2, h3⟩; exact ⟨d, h1, h2, (Nat.dvd_add_left (hdL d h2)).mpr h3⟩
  have h1 := OMA.E697.hasDensity_of_periodic hL hper
  have h2 := OMA.E697.hasDensity_δ' m α
  unfold Set.HasDensity at h1 h2
  exact tendsto_nhds_unique h2 h1

lemma pf_L_sub (N : ℕ) : (N.factorial ^ 2).primeFactors ⊆ P N := by
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ N.factorial := hpr.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
  simp only [P, Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hpr).mp hdvd), hpr⟩

lemma P_sub_pf {N d : ℕ} (hd : d ∣ N.factorial) : P N ⊆ (N.factorial ^ 2 / d).primeFactors := by
  intro p hp
  simp only [P, Finset.mem_filter, Finset.mem_range] at hp
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd; exact Nat.factorial_ne_zero N hd
  have heq : N.factorial ^ 2 / d = N.factorial * (N.factorial / d) := by
    rw [pow_two, Nat.mul_div_assoc _ hd]
  have hq : N.factorial / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos N) hd) (Nat.pos_of_ne_zero hd0)
    omega
  rw [heq, Nat.mem_primeFactors]
  refine ⟨hp.2, ((Nat.Prime.dvd_factorial hp.2).mpr (Nat.lt_succ_iff.mp hp.1)).trans
    (dvd_mul_right _ _), mul_ne_zero (Nat.factorial_ne_zero N) hq⟩

/-- The Rankin bound for `δ`. -/
theorem delta_le (m : ℕ) (α : ℝ) {z y K : ℝ} (hz1 : 1 ≤ z) (hz2 : z ≤ 3 / 2)
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Erdos697.δ m α ≤ z ^ (-K) * exp ((z - 1) * (S ⌊exp ((m : ℝ) ^ α)⌋₊ + 8 * z)) +
      y ^ (-K) * exp (-(1 - y) * S ⌊exp ((m : ℝ) ^ α)⌋₊) *
        ∑ d ∈ D m (exp ((m : ℝ) ^ α)), y ^ cardFactors d / (d : ℝ) := by
  classical
  set X := exp ((m : ℝ) ^ α)
  set N := ⌊X⌋₊
  set L := N.factorial ^ 2
  have hL : L ≠ 0 := by positivity
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hmemD : ∀ d ∈ D m X, 2 ≤ d ∧ d ≤ N := fun d hd => by
    simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
    exact hd.1
  have hD : ∀ d ∈ D m X, d ∣ L := fun d hd => dvd_L (hmemD d hd).1 (hmemD d hd).2
  have hS : ∀ n ∈ Sset m α, ∃ d ∈ D m X, d ∣ n := by
    rintro n ⟨d, hmod, hd, hdn⟩
    have h1 : 1 < d := by exact_mod_cast hd.1
    refine ⟨d, ?_, hdn⟩
    simp only [D, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, Nat.le_floor hd.2.le⟩, hmod, hd.2⟩
  have hc := count_bound hL (D m X) hD hS (K := K) hz1 hy0 hy1
  have hcount : (OMA.E697.count (Sset m α) L : ℝ) =
      ∑ n ∈ range L, (if n ∈ Sset m α then (1 : ℝ) else 0) := by
    simp [OMA.E697.count]
  rw [delta_eq]
  change (OMA.E697.count (Sset m α) L : ℝ) / ((L : ℕ) : ℝ) ≤ _
  rw [hcount, div_le_iff₀ hLR]
  refine hc.trans ?_
  have hzA : A z L ≤ L * exp ((z - 1) * (S N + 8 * z)) :=
    (A_le_z hz1 (by linarith) hL).trans (by
      gcongr
      exact z_prod_le hz1 hz2 (pf_L_sub N))
  have hyA : ∀ d ∈ D m X, y ^ cardFactors d * A y (L / d) ≤
      y ^ cardFactors d / (d : ℝ) * exp (-(1 - y) * S N) * L := fun d hd => by
    have hd2 := hmemD d hd
    have hdN : d ∣ N.factorial := Nat.dvd_factorial (by omega) hd2.2
    have hLd : L / d ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) (hD d hd)) (by omega)
      omega
    have hcast : ((L / d : ℕ) : ℝ) = (L : ℝ) / d := Nat.cast_div (hD d hd) (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd2.1
      linarith)
    have h := A_le_y hy0.le hy1 hLd
    have h' : A y (L / d) ≤ ((L : ℝ) / d) * exp (-(1 - y) * S N) := by
      rw [← hcast]
      exact h.trans (by gcongr; exact y_prod_le hy0.le hy1 (P_sub_pf hdN))
    calc y ^ cardFactors d * A y (L / d) ≤ y ^ cardFactors d * (((L : ℝ) / d) * exp (-(1 - y) * S N)) := by
          gcongr
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hyA
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hzK : 0 ≤ z ^ (-K) := by positivity
  have hyK : 0 ≤ y ^ (-K) := by positivity
  calc z ^ (-K) * A z L + y ^ (-K) * ∑ d ∈ D m X, y ^ cardFactors d * A y (L / d)
      ≤ z ^ (-K) * (L * exp ((z - 1) * (S N + 8 * z))) +
        y ^ (-K) * ((∑ d ∈ D m X, y ^ cardFactors d / (d : ℝ)) * exp (-(1 - y) * S N) * L) := by
        gcongr
    _ = _ := by ring

end OMA.E697i


open Filter Real
open scoped Topology

namespace OMA.E697

open scoped Classical in
/-- Indices `k ≥ 1` with `k * m + 1 < X` (bounded by `⌊X / m⌋`). -/
noncomputable def F (m : ℕ) (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X / m⌋₊).filter (fun k => ((k * m + 1 : ℕ) : ℝ) < X)

lemma mem_cover {m : ℕ} (hm : 0 < m) {X : ℝ} {n : ℕ}
    (hn : ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 X ∧ d ∣ n) :
    ∃ k ∈ F m X, (k * m + 1) ∣ n := by
  obtain ⟨d, hmod, ⟨h1, h2⟩, hdn⟩ := hn
  have hd1 : 1 < d := by exact_mod_cast h1
  have hdvd : m ∣ d - 1 := (Nat.modEq_iff_dvd' hd1.le).mp hmod.symm
  have hle : m ≤ d - 1 := Nat.le_of_dvd (by omega) hdvd
  have hk : (d - 1) / m * m + 1 = d := by rw [Nat.div_mul_cancel hdvd]; omega
  refine ⟨(d - 1) / m, ?_, by rw [hk]; exact hdn⟩
  classical
  simp only [F, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨Nat.div_pos hle hm, ?_⟩, by rw [hk]; exact h2⟩
  apply Nat.le_floor
  rw [le_div_iff₀ (by exact_mod_cast hm)]
  have : (((d - 1) / m * m : ℕ) : ℝ) < d := by exact_mod_cast (by omega : (d - 1) / m * m < d)
  push_cast at this
  linarith

lemma count_le {m : ℕ} (hm : 0 < m) (X : ℝ) (S : Set ℕ)
    (hS : ∀ n ∈ S, ∃ k ∈ F m X, (k * m + 1) ∣ n) (b : ℕ) :
    ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ 1 + ∑ k ∈ F m X, b / (k * m + 1) := by
  classical
  let T : Finset ℕ := {0} ∪ (F m X).biUnion fun k => (Finset.Ioc 0 b).filter ((k * m + 1) ∣ ·)
  have hsub : (S ∩ Set.univ) ∩ Set.Iio b ⊆ (T : Set ℕ) := by
    rintro n ⟨⟨hnS, -⟩, hnb⟩
    simp only [Set.mem_Iio] at hnb
    obtain ⟨k, hk, hkd⟩ := hS n hnS
    by_cases h0 : n = 0
    · simp [T, h0]
    · simp only [T, Finset.coe_union, Finset.coe_singleton, Finset.coe_biUnion, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
      exact Or.inr ⟨k, hk, ⟨by omega, by omega⟩, hkd⟩
  calc ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (T : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = T.card := Set.ncard_coe_finset _
    _ ≤ ({0} : Finset ℕ).card + ((F m X).biUnion fun k => (Finset.Ioc 0 b).filter ((k * m + 1) ∣ ·)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ k ∈ F m X, ((Finset.Ioc 0 b).filter ((k * m + 1) ∣ ·)).card := by
        simp only [Finset.card_singleton]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ = 1 + ∑ k ∈ F m X, b / (k * m + 1) := by
        simp only [Nat.Ioc_filter_dvd_card_eq_div]

lemma pd_le {m : ℕ} (hm : 0 < m) (X : ℝ) (S : Set ℕ)
    (hS : ∀ n ∈ S, ∃ k ∈ F m X, (k * m + 1) ∣ n) (b : ℕ) :
    S.partialDensity Set.univ b ≤ 1 / (b : ℝ) + ∑ k ∈ F m X, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
  have hC : 0 ≤ ∑ k ∈ F m X, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hU : (Set.univ ∩ Set.Iio b).ncard = b := by
    rw [Set.univ_inter, show (Set.Iio b : Set ℕ) = ((Finset.range b : Finset ℕ) : Set ℕ) by
      ext; simp, Set.ncard_coe_finset, Finset.card_range]
  simp only [Set.partialDensity, hU]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero, div_zero, zero_add]; exact hC
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 := count_le hm X S hS b
  have h2 : ((((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℕ) : ℝ) ≤ 1 + ∑ k ∈ F m X, ((b / (k * m + 1) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h3 : ∀ k ∈ F m X, ((b / (k * m + 1) : ℕ) : ℝ) ≤ (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) * b := by
    intro k _
    rw [one_div_mul_eq_div]
    exact Nat.cast_div_le
  have h4 := Finset.sum_le_sum h3
  rw [← Finset.sum_mul] at h4
  have : (1 / (b : ℝ) + ∑ k ∈ F m X, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)) * b
      = 1 + (∑ k ∈ F m X, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)) * b := by
    field_simp
  rw [this]; linarith

lemma sum_lt {m : ℕ} (hm : 0 < m) (α : ℝ) :
    ∑ k ∈ F m (exp ((m : ℝ) ^ α)), (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) < ((m : ℝ) ^ α + 1) / m := by
  set X := exp ((m : ℝ) ^ α) with hX
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmR α
  rcases (F m X).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  set K := ⌊X / m⌋₊ with hK
  have hsub : F m X ⊆ Finset.Icc 1 K := by
    classical
    intro k hk; simp only [F, Finset.mem_filter] at hk; exact hk.1
  have hK1 : 1 ≤ K := by
    obtain ⟨k, hk⟩ := hne; have := Finset.mem_Icc.mp (hsub hk); omega
  calc ∑ k ∈ F m X, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)
      < ∑ k ∈ F m X, (1 / (m : ℝ)) * (1 / (k : ℝ)) := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (hsub hk)).1
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        rw [div_mul_div_comm, one_mul]
        push_cast
        apply one_div_lt_one_div_of_lt (by positivity)
        nlinarith
    _ = (1 / (m : ℝ)) * ∑ k ∈ F m X, (1 / (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / (m : ℝ)) * (harmonic K : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
    _ ≤ (1 / (m : ℝ)) * (1 + Real.log K) := by
        apply mul_le_mul_of_nonneg_left (harmonic_le_one_add_log K) (by positivity)
    _ ≤ (1 / (m : ℝ)) * (1 + (m : ℝ) ^ α) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        have hKX : (K : ℝ) ≤ X / m := Nat.floor_le (by positivity)
        have hlog : Real.log K ≤ Real.log (X / m) := Real.log_le_log (by linarith) hKX
        rw [Real.log_div (by positivity) hmR.ne', hX, Real.log_exp] at hlog
        have : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
        linarith
    _ = ((m : ℝ) ^ α + 1) / m := by ring

theorem main (m : ℕ) (α : ℝ) (hm : 0 < m) : Erdos697.δ m α < (m ^ α + 1) / m := by
  have hspec := hasDensity_δ' m α
  set S : Set ℕ := {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n}
  have hS : ∀ n ∈ S, ∃ k ∈ F m (exp ((m : ℝ) ^ α)), (k * m + 1) ∣ n := fun n hn => mem_cover hm hn
  set C := ∑ k ∈ F m (exp ((m : ℝ) ^ α)), (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ)
  have hlim : Tendsto (fun b : ℕ => 1 / (b : ℝ) + C) atTop (𝓝 (0 + C)) :=
    tendsto_one_div_atTop_nhds_zero_nat.add tendsto_const_nhds
  have hle : Erdos697.δ m α ≤ 0 + C :=
    le_of_tendsto_of_tendsto' hspec hlim (fun b => pd_le hm _ S hS b)
  rw [zero_add] at hle
  exact lt_of_le_of_lt hle (sum_lt hm α)

end OMA.E697


open Finset ArithmeticFunction Real Filter
open scoped Topology

namespace OMA.E697i

/-- **Analytic input (Shiu-type bound in a residue class).** For `0 < y ≤ 1`, `η > 0`, `A > 0`
there is `C` with `∑_{1<d<X, d ≡ 1 (m)} y^{Ω(d)}/d ≤ C m^{η-1} exp(y ∑_{p≤X} 1/p)`
whenever `log X ≤ m^A`. It follows from Shiu's theorem (1980) together with `φ(m) ≫ m^{1-η}`
and Mertens' estimates. -/
def HAP : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 1 → ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
    ∀ X : ℝ, 1 ≤ X → Real.log X ≤ (m : ℝ) ^ A →
      ∑ d ∈ D m X, y ^ cardFactors d / (d : ℝ) ≤ C * (m : ℝ) ^ (η - 1) * exp (y * S ⌊X⌋₊)

lemma S_tendsto : Tendsto S atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n))
    (fun n => by unfold Set.indicator; split_ifs <;> positivity)).mp not_summable_one_div_on_primes
  have e : S = fun N => ∑ i ∈ range (N + 1), Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i := by
    funext N
    simp [S, P, Finset.sum_filter, Set.indicator_apply]
  rw [e]
  exact h.comp (tendsto_add_atTop_nat 1)

lemma exists_kappa {α : ℝ} (hα : α * Real.log 2 < 1) :
    ∃ κ : ℝ, 1 < κ ∧ κ ≤ 3 / 2 ∧ α * (κ - 1 - κ * Real.log (κ / 2)) < 1 := by
  set f : ℝ → ℝ := fun κ => α * (κ - 1 - κ * Real.log (κ / 2))
  have hc : ContinuousAt f 1 := by
    apply ContinuousAt.mul continuousAt_const
    apply ContinuousAt.sub (by fun_prop)
    exact ContinuousAt.mul continuousAt_id ((continuousAt_id.div_const 2).log (by norm_num))
  have h1 : f 1 < 1 := by
    have : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
    simp only [f, this]
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (gt_mem_nhds h1))
  have hmin : 0 < min (ε / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  refine ⟨1 + min (ε / 2) (1 / 2), by linarith, by linarith [min_le_right (ε / 2) (1 / 2)], ?_⟩
  apply hball
  rw [Real.dist_eq, show 1 + min (ε / 2) (1 / 2) - 1 = min (ε / 2) (1 / 2) by ring,
    abs_of_pos hmin]
  linarith [min_le_left (ε / 2) (1 / 2)]

lemma delta_nonneg (m : ℕ) (α : ℝ) : 0 ≤ Erdos697.δ m α := by
  rw [delta_eq]; positivity

/-- **Reduction.** Erdős 697 (i) from the Shiu-type input `HAP`. -/
theorem parts_i_of (hAP : HAP) {α : ℝ} (hα : α < 1 / Real.log 2) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαl : α * Real.log 2 < 1 := by rwa [lt_div_iff₀ hl2] at hα
  have hcast : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases lt_or_ge α 1 with hα1 | hα1
  · -- `α < 1`: from `δ < (m^α + 1)/m`.
    have hup : Tendsto (fun m : ℕ => (m : ℝ) ^ (-(1 - α)) + 1 / (m : ℝ)) atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp hcast
      have h2 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun m => delta_nonneg m α) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    refine (OMA.E697.main m α (by omega)).le.trans (le_of_eq ?_)
    rw [add_div, Real.rpow_neg hm0.le, Real.rpow_sub hm0, Real.rpow_one, one_div]
    simp [div_eq_mul_inv]
  · -- `1 ≤ α`.
    obtain ⟨κ, hκ1, hκ2, hκβ⟩ := exists_kappa hαl
    set β := κ - 1 - κ * Real.log (κ / 2) with hβdef
    set γ := κ - 1 - κ * Real.log κ with hγdef
    have hlogκ : Real.log κ ≤ κ - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hβ0 : 0 ≤ β := by
      have : Real.log (κ / 2) = Real.log κ - Real.log 2 := Real.log_div (by linarith) (by norm_num)
      rw [hβdef, this]
      have := Real.log_two_gt_d9
      nlinarith
    have hγ : γ < 0 := by
      have h := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / κ) (by
        rw [Ne, div_eq_one_iff_eq (by linarith)]; linarith)
      rw [one_div, Real.log_inv] at h
      have : κ * (1 - κ⁻¹) = κ - 1 := by field_simp
      rw [hγdef]
      nlinarith [mul_lt_mul_of_pos_left h (by linarith : (0 : ℝ) < κ)]
    set y := κ / 2
    have hy0 : 0 < y := by positivity
    have hy1 : y ≤ 1 := by simp only [y]; linarith
    set η := (1 - α * β) / 2 with hηdef
    have hη : 0 < η := by simp only [hηdef]; linarith
    obtain ⟨C, hC⟩ := hAP y hy0 hy1 η hη α (by linarith)
    set N : ℕ → ℕ := fun m => ⌊exp ((m : ℝ) ^ α)⌋₊
    have hN : ∀ m : ℕ, 1 ≤ m → m ≤ N m := fun m hm => by
      apply Nat.le_floor
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (m : ℝ) ≤ (m : ℝ) ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_le hm1 hα1
      linarith [Real.add_one_le_exp ((m : ℝ) ^ α)]
    have hNt : Tendsto N atTop atTop :=
      tendsto_atTop_mono' atTop (eventually_atTop.2 ⟨1, hN⟩) tendsto_id
    -- the two bounds
    set T1 : ℕ → ℝ := fun m => exp (γ * S (N m) + 8 * κ * (κ - 1))
    set T2 : ℕ → ℝ := fun m => C * exp (β * G 2) * (m : ℝ) ^ (-((1 - α * β) / 2))
    have hT1 : Tendsto T1 atTop (𝓝 0) := by
      have h := (S_tendsto.comp hNt).const_mul_atTop_of_neg hγ
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _ h)
    have hT2 : Tendsto T2 atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by linarith : 0 < (1 - α * β) / 2)).comp hcast).const_mul
        (C * exp (β * G 2))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hT1.add hT2)
      (Eventually.of_forall fun m => delta_nonneg m α) ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm0 : (0 : ℝ) < m := by linarith
    have hN3 : 3 ≤ N m := le_trans hm (hN m (by omega))
    set X := exp ((m : ℝ) ^ α)
    have hX1 : 1 ≤ X := Real.one_le_exp (by positivity)
    have hD := delta_le m α (K := κ * S (N m)) hκ1.le hκ2 hy0 hy1
    have hSum := hC m (by omega) X hX1 (by simp [X])
    -- first term
    have e1 : κ ^ (-(κ * S (N m))) * exp ((κ - 1) * (S (N m) + 8 * κ)) = T1 m := by
      simp only [T1]
      rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
      congr 1
      rw [hγdef]; ring
    -- second term
    have hSN : S (N m) ≤ Real.log ((m : ℝ) ^ α) + G 2 := by
      refine (S_le_loglog (by omega : 2 ≤ N m)).trans ?_
      have hNpos : (0 : ℝ) < N m := by exact_mod_cast (by omega : 0 < N m)
      have hlogN : Real.log (N m) ≤ (m : ℝ) ^ α := by
        have : ((N m : ℕ) : ℝ) ≤ X := Nat.floor_le (by positivity)
        calc Real.log (N m) ≤ Real.log X := Real.log_le_log hNpos this
          _ = (m : ℝ) ^ α := Real.log_exp _
      have hlogNpos : 0 < Real.log (N m) := Real.log_pos (by exact_mod_cast (by omega : 1 < N m))
      linarith [Real.log_le_log hlogNpos hlogN]
    have e2 : y ^ (-(κ * S (N m))) * exp (-(1 - y) * S (N m)) * exp (y * S (N m)) =
        exp (β * S (N m)) := by
      rw [Real.rpow_def_of_pos hy0, ← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [y, hβdef]; ring
    have hexp : exp (β * S (N m)) ≤ exp (β * G 2) * (m : ℝ) ^ (α * β) := by
      calc exp (β * S (N m)) ≤ exp (β * (Real.log ((m : ℝ) ^ α) + G 2)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hSN hβ0)
        _ = exp (β * G 2) * ((m : ℝ) ^ α) ^ β := by
            rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ α) β, ← Real.exp_add]
            congr 1; ring
        _ = exp (β * G 2) * (m : ℝ) ^ (α * β) := by
            rw [← Real.rpow_mul hm0.le]
    have hfac : 0 ≤ y ^ (-(κ * S (N m))) * exp (-(1 - y) * S (N m)) := by positivity
    have hT2le : y ^ (-(κ * S (N m))) * exp (-(1 - y) * S (N m)) *
        ∑ d ∈ D m X, y ^ cardFactors d / (d : ℝ) ≤ T2 m := by
      have hCnn : 0 ≤ C * (m : ℝ) ^ (η - 1) * exp (y * S (N m)) :=
        (Finset.sum_nonneg (fun d _ => by positivity)).trans hSum
      have hC0 : 0 ≤ C := by
        have h1 : 0 < (m : ℝ) ^ (η - 1) * exp (y * S (N m)) := by positivity
        by_contra hneg
        push_neg at hneg
        have : C * (m : ℝ) ^ (η - 1) * exp (y * S (N m)) < 0 := by
          rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg h1
        linarith
      calc y ^ (-(κ * S (N m))) * exp (-(1 - y) * S (N m)) * ∑ d ∈ D m X, y ^ cardFactors d / (d : ℝ)
          ≤ y ^ (-(κ * S (N m))) * exp (-(1 - y) * S (N m)) *
              (C * (m : ℝ) ^ (η - 1) * exp (y * S (N m))) := mul_le_mul_of_nonneg_left hSum hfac
        _ = C * (m : ℝ) ^ (η - 1) * exp (β * S (N m)) := by rw [← e2]; ring
        _ ≤ C * (m : ℝ) ^ (η - 1) * (exp (β * G 2) * (m : ℝ) ^ (α * β)) := by gcongr
        _ = T2 m := by
            simp only [T2]
            rw [show C * (m : ℝ) ^ (η - 1) * (exp (β * G 2) * (m : ℝ) ^ (α * β)) =
              C * exp (β * G 2) * ((m : ℝ) ^ (η - 1) * (m : ℝ) ^ (α * β)) by ring,
              ← Real.rpow_add hm0]
            congr 2
            simp only [hηdef]; ring
    calc Erdos697.δ m α ≤ _ := hD
      _ ≤ T1 m + T2 m := by rw [e1]; linarith

end OMA.E697i

open Finset ArithmeticFunction Real

namespace OMA.E697i
lemma S_le_loglog_ex : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → S n ≤ Real.log (Real.log n) + C :=
  ⟨G 2, fun _ hn => S_le_loglog hn⟩
end OMA.E697i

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

open Finset ArithmeticFunction Real

namespace OMA.E697i

/- Polylogarithms are `O(m^η)`. -/
set_option maxHeartbeats 1000000 in
lemma polylog_le {η : ℝ} (hη : 0 < η) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (1 + Real.log m) ^ k ≤ C * (m : ℝ) ^ η := by
  set ε := η / (k + 1) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨(1 + 1 / ε) ^ k, by positivity, ?_⟩
  intro m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hme : 1 ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 hε0.le
  have h1 : 1 + Real.log m ≤ (1 + 1 / ε) * (m : ℝ) ^ ε := by
    have := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ m) hε0
    have : (m : ℝ) ^ ε / ε = (1 / ε) * (m : ℝ) ^ ε := by ring
    nlinarith
  have hl0 : 0 ≤ 1 + Real.log m := by have := Real.log_nonneg hm1; linarith
  calc (1 + Real.log m) ^ k ≤ ((1 + 1 / ε) * (m : ℝ) ^ ε) ^ k := pow_le_pow_left₀ hl0 h1 k
    _ = (1 + 1 / ε) ^ k * (m : ℝ) ^ (ε * k) := by
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ε), ← Real.rpow_mul (by positivity)]
    _ ≤ (1 + 1 / ε) ^ k * (m : ℝ) ^ η := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le hm1
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

open scoped Classical in
/- (i) small `d`: harmonic sum in the progression `1 mod m`. -/
set_option maxHeartbeats 1000000 in
lemma sum_small {m : ℕ} (hm : 1 ≤ m) (X : ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ d ∈ (D m X).filter (fun d : ℕ => (d : ℝ) ≤ Y), (1 : ℝ) / d ≤ (1 + Real.log Y) / m := by
  classical
  set s := (D m X).filter (fun d : ℕ => (d : ℝ) ≤ Y)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmem : ∀ d ∈ s, 2 ≤ d ∧ m ∣ d - 1 ∧ (d : ℝ) ≤ Y := by
    intro d hd
    simp only [s, D, Finset.mem_filter, Finset.mem_Icc] at hd
    exact ⟨hd.1.1.1, (Nat.modEq_iff_dvd' (by omega)).mp hd.1.2.1.symm, hd.2⟩
  set g : ℕ → ℕ := fun d => (d - 1) / m
  have hginj : Set.InjOn g s := by
    intro d1 h1 d2 h2 he
    have a1 := hmem d1 h1; have a2 := hmem d2 h2
    have e1 := Nat.div_mul_cancel a1.2.1; have e2 := Nat.div_mul_cancel a2.2.1
    simp only [g] at he
    have : d1 - 1 = d2 - 1 := by rw [← e1, ← e2, he]
    omega
  have hterm : ∀ d ∈ s, (1 : ℝ) / d ≤ 1 / m * (1 / (g d : ℝ)) := by
    intro d hd
    have a := hmem d hd
    have e := Nat.div_mul_cancel a.2.1
    have hg1 : 1 ≤ g d := by
      simp only [g]; rw [Nat.le_div_iff_mul_le (by omega)]; have := Nat.le_of_dvd (by omega) a.2.1; omega
    have hlt : m * g d < d := by simp only [g]; rw [mul_comm, e]; omega
    rw [one_div_mul_one_div]
    have hg1R : (1 : ℝ) ≤ g d := by exact_mod_cast hg1
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hlt.le
  have himg : s.image g ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro k hk
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
    have a := hmem d hd
    have e := Nat.div_mul_cancel a.2.1
    rw [Finset.mem_Icc]; constructor
    · simp only [g]; rw [Nat.le_div_iff_mul_le (by omega)]; have := Nat.le_of_dvd (by omega) a.2.1; omega
    · apply Nat.le_floor
      have : g d ≤ d := by simp only [g]; exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have : (g d : ℝ) ≤ d := by exact_mod_cast this
      linarith [a.2.2]
  calc ∑ d ∈ s, (1 : ℝ) / d ≤ ∑ d ∈ s, 1 / m * (1 / (g d : ℝ)) := Finset.sum_le_sum hterm
    _ = 1 / m * ∑ k ∈ s.image g, (1 / (k : ℝ)) := by rw [Finset.sum_image hginj, Finset.mul_sum]
    _ ≤ 1 / m * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 / (k : ℝ)) := by
        gcongr
    _ = 1 / m * (harmonic ⌊Y⌋₊ : ℝ) := by
        rw [harmonic_eq_sum_Icc]; push_cast; simp only [one_div]
    _ ≤ 1 / m * (1 + Real.log ⌊Y⌋₊) := by gcongr; exact harmonic_le_one_add_log _
    _ ≤ 1 / m * (1 + Real.log Y) := by
        gcongr
        · exact_mod_cast Nat.floor_pos.mpr hY
        · exact Nat.floor_le (by linarith)
    _ = (1 + Real.log Y) / m := by ring

set_option maxHeartbeats 1000000 in
lemma exp_quarter_lt : exp (1 / 4 : ℝ) < 4 / 3 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 4) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_le] at h; nlinarith [h.2]

/- (ii) Rankin's trick for smooth numbers. -/
set_option maxHeartbeats 1000000 in
lemma sum_smooth {Zn : ℕ} (hZ : 2 ≤ Zn) {Y : ℝ} (hY : 0 < Y) (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ∈ Zn.smoothNumbers ∧ Y ≤ d) :
    ∑ d ∈ s, (1 : ℝ) / d ≤ exp (- (Real.log Y / (4 * Real.log Zn))) * exp (4 * S Zn) := by
  have hlZ : 0 < Real.log Zn := Real.log_pos (by exact_mod_cast hZ)
  set σ := 1 / (4 * Real.log Zn) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one (by positivity)]
    have : Real.log 2 ≤ Real.log Zn := Real.log_le_log (by norm_num) (by exact_mod_cast hZ)
    have := Real.log_two_gt_d9; linarith
  have hYs : Y ^ σ = exp (Real.log Y / (4 * Real.log Zn)) := by
    rw [Real.rpow_def_of_pos hY, hσ]; ring_nf
  -- pointwise Rankin
  have hpt : ∀ d ∈ s, (1 : ℝ) / d ≤ (Y ^ σ)⁻¹ * fs σ d := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by
      have := (hs d hd).2; linarith
    rw [fs_apply, Real.rpow_sub_one hd0.ne']
    have hYd : Y ^ σ ≤ (d : ℝ) ^ σ := Real.rpow_le_rpow hY.le (hs d hd).2 hσ0.le
    have hYp : 0 < Y ^ σ := Real.rpow_pos_of_pos hY σ
    rw [inv_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    rw [← mul_assoc, one_div_mul_cancel hd0.ne', one_mul]; exact hYd
  have hE := sum_le_euler (fs σ) (fun n => by rw [fs_apply]; positivity) (fun p hp => by
      rw [fs_apply]
      have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)) Zn s (fun d hd => (hs d hd).1)
  -- Euler factor bound
  have hfac : ∀ p ∈ Zn.primesBelow, (1 - fs σ p)⁻¹ ≤ exp (4 * (1 / (p : ℝ))) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primesBelow hp
    have hpZ := (Nat.mem_primesBelow.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hps : (p : ℝ) ^ σ ≤ 4 / 3 := by
      rw [Real.rpow_def_of_pos hp0]
      have : Real.log p * σ ≤ 1 / 4 := by
        rw [hσ]
        have : Real.log p ≤ Real.log Zn := Real.log_le_log hp0 (by exact_mod_cast hpZ.le)
        rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      exact (Real.exp_le_exp.mpr this).trans exp_quarter_lt.le
    have hu : fs σ p = (p : ℝ) ^ σ / p := by rw [fs_apply, Real.rpow_sub_one hp0.ne']
    set u := fs σ p
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hu1 : u ≤ (4 / 3) * (1 / (p : ℝ)) := by rw [hu, div_eq_mul_one_div]; gcongr
    have hu23 : u ≤ 2 / 3 := by
      have : (4 / 3) * (1 / (p : ℝ)) ≤ 2 / 3 := by rw [mul_one_div, div_le_iff₀ hp0]; linarith
      linarith
    have h1u : 0 < 1 - u := by linarith
    calc (1 - u)⁻¹ ≤ 1 + 3 * u := by
          rw [inv_le_iff_one_le_mul₀ h1u]; nlinarith
      _ ≤ exp (3 * u) := by linarith [Real.add_one_le_exp (3 * u)]
      _ ≤ exp (4 * (1 / (p : ℝ))) := by apply Real.exp_le_exp.mpr; linarith
  have hprod : ∏ p ∈ Zn.primesBelow, (1 - fs σ p)⁻¹ ≤ exp (4 * S Zn) := by
    calc ∏ p ∈ Zn.primesBelow, (1 - fs σ p)⁻¹ ≤ ∏ p ∈ Zn.primesBelow, exp (4 * (1 / (p : ℝ))) :=
          Finset.prod_le_prod (fun p hp => by
            have hpr := Nat.prime_of_mem_primesBelow hp
            have : fs σ p < 1 := by
              rw [fs_apply]; exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
            exact (inv_pos.mpr (by linarith)).le) hfac
      _ = exp (4 * ∑ p ∈ Zn.primesBelow, 1 / (p : ℝ)) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ exp (4 * S Zn) := by
          apply Real.exp_le_exp.mpr; apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp; simp only [P, Finset.mem_filter, Finset.mem_range]
            exact ⟨by have := (Nat.mem_primesBelow.mp hp).1; omega, Nat.prime_of_mem_primesBelow hp⟩
          · intro _ _ _; positivity
  calc ∑ d ∈ s, (1 : ℝ) / d ≤ ∑ d ∈ s, (Y ^ σ)⁻¹ * fs σ d := Finset.sum_le_sum hpt
    _ = (Y ^ σ)⁻¹ * ∑ d ∈ s, fs σ d := by rw [Finset.mul_sum]
    _ ≤ (Y ^ σ)⁻¹ * exp (4 * S Zn) := by
        gcongr; exact hE.trans hprod
    _ = _ := by rw [hYs, Real.exp_neg]

/- (iii) Euler product for `y^Ω/n`. -/
set_option maxHeartbeats 1000000 in
lemma sum_fy_le {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (N : ℕ) :
    ∑ r ∈ Finset.Icc 1 N, fy y r ≤ exp (y * S N + 4) := by
  have hE := sum_le_euler (fy y) (fy_nonneg hy0.le) (fun p hp => fy_lt hy0.le hy1 hp) (N + 1) (Finset.Icc 1 N)
    (fun r hr => by rw [Finset.mem_Icc] at hr; exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega))
  have hPB : (N + 1).primesBelow = P N := rfl
  have hfac : ∀ p ∈ P N, (1 - fy y p)⁻¹ ≤ exp (y * (1 / (p : ℝ)) + 2 * (1 / (p : ℝ) ^ 2)) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    rw [fy_prime hpr]
    set u := y / (p : ℝ)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 / 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h1u : 0 < 1 - u := by linarith
    have hu2 : u ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
      rw [div_pow]; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    calc (1 - u)⁻¹ ≤ 1 + (u + 2 * u ^ 2) := by
          rw [inv_le_iff_one_le_mul₀ h1u]; nlinarith
      _ ≤ exp (u + 2 * u ^ 2) := by linarith [Real.add_one_le_exp (u + 2 * u ^ 2)]
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have : u = y * (1 / (p : ℝ)) := by ring
          linarith
  calc ∑ r ∈ Finset.Icc 1 N, fy y r ≤ ∏ p ∈ (N + 1).primesBelow, (1 - fy y p)⁻¹ := hE
    _ ≤ ∏ p ∈ P N, exp (y * (1 / (p : ℝ)) + 2 * (1 / (p : ℝ) ^ 2)) := by
        rw [hPB]
        exact Finset.prod_le_prod (fun p hp => (inv_pos.mpr (by
          have := fy_lt hy0.le hy1 (Finset.mem_filter.mp hp).2; linarith)).le) hfac
    _ = exp (y * S N + 2 * ∑ p ∈ P N, 1 / (p : ℝ) ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
    _ ≤ exp (y * S N + 4) := by
        apply Real.exp_le_exp.mpr; have := sum_inv_sq_P N; linarith

end OMA.E697i

open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 1000000 in
lemma fy_le_inv {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (d : ℕ) : fy y d ≤ 1 / d := by
  rw [fy_apply]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
  exact pow_le_one₀ hy0 hy1

open scoped Classical in
/- (iii) large prime factor: reduction to primes in a progression. -/
set_option maxHeartbeats 1000000 in
lemma sum_large {m : ℕ} (hm : 1 ≤ m) (X : ℝ) (Zn : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ c : ℕ, ∑ p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ c [MOD m]), (1 : ℝ) / p ≤ B) :
    ∑ d ∈ D m X, ∑ p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d), fy y d ≤
      y * B * exp (y * S ⌊X⌋₊ + 4) := by
  set N := ⌊X⌋₊ with hN
  set PZ := (Finset.Icc Zn N).filter Nat.Prime with hPZ
  have e1 : ∀ d, ∑ p ∈ (Finset.Icc Zn N).filter (fun p => p.Prime ∧ p ∣ d), fy y d =
      ∑ p ∈ PZ, if p ∣ d then fy y d else 0 := by
    intro d; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hPZ, Finset.filter_filter]
  simp_rw [e1]
  rw [Finset.sum_comm]
  -- for each prime: rewrite multiples of p in D
  have hD : ∀ d ∈ D m X, 2 ≤ d ∧ d ≤ N ∧ d ≡ 1 [MOD m] := by
    intro d hd; simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd; exact ⟨hd.1.1, hd.1.2, hd.2.1⟩
  have hp_sum : ∀ p ∈ PZ, ∑ d ∈ D m X, (if p ∣ d then fy y d else 0) =
      ∑ r ∈ Finset.Icc 1 N, (if p * r ∈ D m X then y * ((1 / (p : ℝ)) * fy y r) else 0) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have himg : (D m X).filter (fun d => p ∣ d) = ((Finset.Icc 1 N).filter (fun r => p * r ∈ D m X)).image (p * ·) := by
      ext d; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]; constructor
      · rintro ⟨hd, k, rfl⟩
        have a := hD _ hd
        refine ⟨k, ⟨⟨?_, ?_⟩, hd⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos k with h | h
          · subst h; simp at a
          · exact h
        · have : k ≤ p * k := Nat.le_mul_of_pos_left k hpr.pos
          omega
      · rintro ⟨r, ⟨_, hr⟩, rfl⟩; exact ⟨hr, dvd_mul_right p r⟩
    rw [himg, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h)]
    apply Finset.sum_congr rfl; intro r _
    rw [map_mul, fy_prime hpr]; ring
  rw [Finset.sum_congr rfl hp_sum, Finset.sum_comm]
  have hpull : ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ PZ, (if p * r ∈ D m X then y * ((1 / (p : ℝ)) * fy y r) else 0)
      = y * ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ PZ, (if p * r ∈ D m X then (1 / (p : ℝ)) * fy y r else 0) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
    split_ifs <;> simp
  rw [hpull]
  -- for each r: primes p with p r ∈ D lie in one residue class
  have hr_sum : ∀ r ∈ Finset.Icc 1 N, ∑ p ∈ PZ, (if p * r ∈ D m X then (1 / (p : ℝ)) * fy y r else 0) ≤ B * fy y r := by
    intro r _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    by_cases hne : (PZ.filter (fun p => p * r ∈ D m X)).Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0' := Finset.mem_filter.mp hp0
      have h0 := (hD _ hp0'.2).2.2
      have hcop : Nat.gcd m r = 1 := by
        have := Nat.ModEq.gcd_eq h0
        rw [Nat.gcd_one_left] at this
        have hc : Nat.Coprime (p0 * r) m := this
        exact (Nat.Coprime.coprime_mul_left hc).symm
      have hsub : PZ.filter (fun p => p * r ∈ D m X) ⊆ (Finset.Icc Zn N).filter (fun p => p.Prime ∧ p ≡ p0 [MOD m]) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpz := Finset.mem_filter.mp hp'.1
        refine Finset.mem_filter.mpr ⟨hpz.1, hpz.2, ?_⟩
        have h1 := (hD _ hp'.2).2.2
        have : r * p ≡ r * p0 [MOD m] := by
          rw [mul_comm r p, mul_comm r p0]; exact h1.trans h0.symm
        exact Nat.ModEq.cancel_left_of_coprime hcop this
      have := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (hB p0)
      exact mul_le_mul_of_nonneg_right this (fy_nonneg hy0.le r)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_mul]
      exact mul_nonneg hB0 (fy_nonneg hy0.le r)
  calc y * ∑ r ∈ Finset.Icc 1 N, ∑ p ∈ PZ, (if p * r ∈ D m X then (1 / (p : ℝ)) * fy y r else 0)
      ≤ y * ∑ r ∈ Finset.Icc 1 N, B * fy y r := by gcongr with r hr; exact hr_sum r hr
    _ = y * B * ∑ r ∈ Finset.Icc 1 N, fy y r := by rw [← Finset.mul_sum]; ring
    _ ≤ y * B * exp (y * S N + 4) := by gcongr; exact sum_fy_le hy0 hy1 N

open scoped Classical in
/- Pointwise three-way split. -/
set_option maxHeartbeats 1000000 in
lemma split_le {m : ℕ} (X Y : ℝ) (Zn : ℕ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∑ d ∈ D m X, fy y d ≤
      ∑ d ∈ (D m X).filter (fun d : ℕ => (d : ℝ) ≤ Y), (1 : ℝ) / d +
      ∑ d ∈ (D m X).filter (fun d : ℕ => Y < d ∧ d ∈ Zn.smoothNumbers), (1 : ℝ) / d +
      ∑ d ∈ D m X, ∑ p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d), fy y d := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hdD : 2 ≤ d ∧ d ≤ ⌊X⌋₊ := by simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd; exact ⟨hd.1.1, hd.1.2⟩
  have h1 := fy_le_inv hy0.le hy1 d
  have hnn : ∀ p, 0 ≤ (if p then (1 : ℝ) / d else 0) := fun _ => by split_ifs <;> positivity
  by_cases hY : (d : ℝ) ≤ Y
  · rw [if_pos hY]
    have := Finset.sum_nonneg (fun p (_ : p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d)) => fy_nonneg hy0.le d)
    have hd0 : (0 : ℝ) ≤ 1 / d := by positivity
    split_ifs <;> linarith
  rw [if_neg hY]; push_neg at hY
  by_cases hs : d ∈ Zn.smoothNumbers
  · rw [if_pos ⟨hY, hs⟩]
    have := Finset.sum_nonneg (fun p (_ : p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d)) => fy_nonneg hy0.le d)
    linarith
  · rw [if_neg (fun h => hs h.2)]
    rw [Nat.mem_smoothNumbers'] at hs; push_neg at hs
    obtain ⟨p, hp, hpd, hpZ⟩ := hs
    have hpmem : p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpZ, ?_⟩, hp, hpd⟩
      exact (Nat.le_of_dvd (by omega) hpd).trans hdD.2
    have := Finset.single_le_sum (fun p (_ : p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ∣ d)) => fy_nonneg hy0.le d) hpmem
    linarith

end OMA.E697i

open Finset ArithmeticFunction Real

namespace OMA.E697i

set_option maxHeartbeats 4000000 in
theorem hap_holds : HAP := by
  intro y hy0 hy1 η hη A hA
  obtain ⟨K2, hK2, hrec⟩ := recip_ap
  obtain ⟨C0, hC0⟩ := S_le_loglog_ex
  obtain ⟨CW, hCW, hW⟩ := W_le (η := η / 2) (by positivity)
  obtain ⟨CL2, hCL2, hL2⟩ := polylog_le (η := η / 2) (by positivity) 2
  obtain ⟨CL4, hCL4, hL4⟩ := polylog_le hη 4
  refine ⟨(2113 + exp (4 * C0) * 264 ^ 4) * CL4 + exp 4 * K2 * (CW * (3 + A) ^ 2 * CL2 + 1), ?_⟩
  intro m hm X hX hlogX
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Nat.log 2 m + 1 := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = 4 * ℓ + 256 := ⟨_, rfl⟩
  obtain ⟨Zn, hZn⟩ : ∃ Zn : ℕ, Zn = 2 ^ j0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = exp (4 * ℓ * Real.log Zn) := ⟨_, rfl⟩
  subst hN
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlogm : 0 ≤ Real.log m := Real.log_nonneg hmR
  set Lm := 1 + Real.log m with hLm
  have hLm1 : 1 ≤ Lm := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  -- parameter bounds
  have hℓm : (m : ℝ) < 2 ^ ℓ := by rw [hℓ]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) m
  have hℓL : (ℓ : ℝ) ≤ 2 * Lm := by
    have h := natlog_le_log (j := m) hm
    have : (Nat.log 2 m : ℝ) ≤ 2 * Real.log m := by nlinarith
    rw [hℓ]; push_cast; linarith
  have hj0L : (j0 : ℝ) ≤ 264 * Lm := by rw [hj0]; push_cast; nlinarith
  have hZn2 : 2 ≤ Zn := by
    rw [hZn]; calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ j0 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlogZn : Real.log Zn = j0 * Real.log 2 := by rw [hZn]; push_cast; rw [Real.log_pow]
  have hlZpos : 0 < Real.log Zn := Real.log_pos (by exact_mod_cast hZn2)
  have hlZle : Real.log Zn ≤ 264 * Lm := by
    rw [hlogZn]; have : (0 : ℝ) ≤ j0 := Nat.cast_nonneg _
    nlinarith
  have hLm4 : Lm ^ 2 ≤ Lm ^ 4 := pow_le_pow_right₀ hLm1 (by norm_num)
  have hL4m := hL4 m hm
  have hL2m := hL2 m hm
  have hmeta : (m : ℝ) ^ (η - 1) = (m : ℝ) ^ η / m := Real.rpow_sub_one hm0.ne' η
  have hmη : 1 ≤ (m : ℝ) ^ η := Real.one_le_rpow hmR hη.le
  have hS0 : 0 ≤ S ⌊X⌋₊ := Finset.sum_nonneg (fun p _ => by positivity)
  have hE1 : 1 ≤ exp (y * S ⌊X⌋₊) := Real.one_le_exp (by positivity)
  -- (i)
  have hY1 : 1 ≤ Y := by rw [hY]; exact Real.one_le_exp (by positivity)
  have hi := sum_small hm X hY1
  have hlogY : Real.log Y = 4 * ℓ * Real.log Zn := by rw [hY]; exact Real.log_exp _
  have hi' : (1 + Real.log Y) / m ≤ 2113 * Lm ^ 4 / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    rw [hlogY]
    have : (ℓ : ℝ) * Real.log Zn ≤ 2 * Lm * (264 * Lm) :=
      mul_le_mul hℓL hlZle hlZpos.le (by positivity)
    nlinarith
  -- (ii)
  have hii := sum_smooth hZn2 (Y := Y) (by rw [hY]; exact Real.exp_pos _)
    ((D m X).filter (fun d : ℕ => Y < d ∧ d ∈ Zn.smoothNumbers))
    (fun d hd => ⟨(Finset.mem_filter.mp hd).2.2, (Finset.mem_filter.mp hd).2.1.le⟩)
  have hii' : exp (-(Real.log Y / (4 * Real.log Zn))) * exp (4 * S Zn) ≤
      exp (4 * C0) * 264 ^ 4 * Lm ^ 4 / m := by
    have e1 : Real.log Y / (4 * Real.log Zn) = ℓ := by rw [hlogY]; field_simp
    rw [e1]
    have h1 : exp (-(ℓ : ℝ)) ≤ 1 / m := by
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ hm0
      have : (2 : ℝ) ^ ℓ ≤ exp ℓ := by
        rw [← Real.exp_one_pow]  -- exp 1 ^ ℓ
        · exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) ℓ
      linarith
    have h2 : exp (4 * S Zn) ≤ exp (4 * C0) * (264 * Lm) ^ 4 := by
      have := hC0 Zn hZn2
      calc exp (4 * S Zn) ≤ exp (4 * (Real.log (Real.log Zn) + C0)) := by
            apply Real.exp_le_exp.mpr; linarith
        _ = exp (4 * C0) * (Real.log Zn) ^ 4 := by
            rw [show 4 * (Real.log (Real.log Zn) + C0) = 4 * Real.log (Real.log Zn) + 4 * C0 by ring,
              Real.exp_add, show 4 * Real.log (Real.log Zn) = ((4 : ℕ) : ℝ) * Real.log (Real.log Zn) by norm_num,
              Real.exp_nat_mul, Real.exp_log hlZpos]; ring
        _ ≤ exp (4 * C0) * (264 * Lm) ^ 4 := by gcongr
    calc exp (-(ℓ : ℝ)) * exp (4 * S Zn) ≤ 1 / m * (exp (4 * C0) * (264 * Lm) ^ 4) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  -- (iii)
  obtain ⟨J, hJ⟩ : ∃ J, J = Nat.log 2 ⌊X⌋₊ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K2 * (W m * (1 + Real.log (J + 1)) ^ 2 / m + (q4⁻¹) ^ j0) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W m := by linarith [one_le_W m]
  have hq := q4_pos
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hBc : ∀ c : ℕ, ∑ p ∈ (Finset.Icc Zn ⌊X⌋₊).filter (fun p => p.Prime ∧ p ≡ c [MOD m]), (1 : ℝ) / p ≤ B := by
    intro c; rw [hB, hJ, hZn]; exact hrec m hm c j0 (by omega) _
  have hiii := sum_large hm X Zn hy0 hy1 hB0 hBc
  have hN1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  have hJlog : 1 + Real.log ((J : ℝ) + 1) ≤ (3 + A) * Lm := by
    have h1 := natlog_le_log (j := ⌊X⌋₊) hN1
    rw [← hJ] at h1
    have h2 : Real.log ⌊X⌋₊ ≤ Real.log X := Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
    have hmA : 1 ≤ (m : ℝ) ^ A := Real.one_le_rpow hmR hA.le
    have hJr : (J : ℝ) ≤ 2 * (m : ℝ) ^ A := by nlinarith
    have h3 : (J : ℝ) + 1 ≤ 3 * (m : ℝ) ^ A := by linarith
    have h4 : Real.log ((J : ℝ) + 1) ≤ Real.log 3 + A * Real.log m := by
      calc Real.log ((J : ℝ) + 1) ≤ Real.log (3 * (m : ℝ) ^ A) :=
            Real.log_le_log (by positivity) h3
        _ = Real.log 3 + A * Real.log m := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hm0]
    have h5 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    nlinarith
  have hB' : B ≤ K2 * (CW * (3 + A) ^ 2 * CL2 + 1) * ((m : ℝ) ^ η / m) := by
    have hWm := hW m (by omega)
    have hpoly : (1 + Real.log ((J : ℝ) + 1)) ^ 2 ≤ (3 + A) ^ 2 * (CL2 * (m : ℝ) ^ (η / 2)) := by
      have h0 : 0 ≤ 1 + Real.log ((J : ℝ) + 1) := by
        have := Real.log_nonneg (by have := (Nat.cast_nonneg J : (0 : ℝ) ≤ J); linarith : (1 : ℝ) ≤ J + 1)
        linarith
      calc (1 + Real.log ((J : ℝ) + 1)) ^ 2 ≤ ((3 + A) * Lm) ^ 2 := pow_le_pow_left₀ h0 hJlog 2
        _ = (3 + A) ^ 2 * Lm ^ 2 := by ring
        _ ≤ (3 + A) ^ 2 * (CL2 * (m : ℝ) ^ (η / 2)) := by gcongr
    have hsplit : (m : ℝ) ^ (η / 2) * (m : ℝ) ^ (η / 2) = (m : ℝ) ^ η := by
      rw [← Real.rpow_add hm0]; ring_nf
    have hA1 : W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m ≤ CW * (3 + A) ^ 2 * CL2 * ((m : ℝ) ^ η / m) := by
      have hle : W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 ≤ (CW * (m : ℝ) ^ (η / 2)) * ((3 + A) ^ 2 * (CL2 * (m : ℝ) ^ (η / 2))) :=
            mul_le_mul hWm hpoly (by positivity) (by positivity)
      have he : (CW * (m : ℝ) ^ (η / 2)) * ((3 + A) ^ 2 * (CL2 * (m : ℝ) ^ (η / 2))) = CW * (3 + A) ^ 2 * CL2 * (m : ℝ) ^ η := by
        rw [← hsplit]; ring
      rw [he] at hle
      calc W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m ≤ CW * (3 + A) ^ 2 * CL2 * (m : ℝ) ^ η / m :=
            div_le_div_of_nonneg_right hle hm0.le
        _ = _ := by ring
    have hA2 : (q4⁻¹) ^ j0 ≤ (m : ℝ) ^ η / m := by
      have hr1 : q4⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_q4.le
      have : (q4⁻¹) ^ j0 ≤ (q4⁻¹) ^ (4 * ℓ) := pow_le_pow_of_le_one (by positivity) hr1 (by omega)
      have e : (q4⁻¹) ^ (4 * ℓ) = ((2 : ℝ) ^ ℓ)⁻¹ := by
        rw [inv_pow, pow_mul, q4_pow4]
      have : ((2 : ℝ) ^ ℓ)⁻¹ ≤ 1 / m := by rw [one_div]; exact inv_anti₀ hm0 hℓm.le
      have : 1 / (m : ℝ) ≤ (m : ℝ) ^ η / m := div_le_div_of_nonneg_right hmη hm0.le
      linarith
    rw [hB]
    have := add_le_add hA1 hA2
    calc K2 * (W m * (1 + Real.log ((J : ℝ) + 1)) ^ 2 / m + q4⁻¹ ^ j0)
        ≤ K2 * (CW * (3 + A) ^ 2 * CL2 * ((m : ℝ) ^ η / m) + (m : ℝ) ^ η / m) := by gcongr
      _ = _ := by ring
  -- combine
  have hsplit := split_le (m := m) X Y Zn hy0 hy1
  have hfy : ∑ d ∈ D m X, y ^ cardFactors d / (d : ℝ) = ∑ d ∈ D m X, fy y d := rfl
  rw [hfy]
  have hmq : 0 ≤ (m : ℝ) ^ η / m := by positivity
  have hfin : 2113 * Lm ^ 4 / m + exp (4 * C0) * 264 ^ 4 * Lm ^ 4 / m ≤
      (2113 + exp (4 * C0) * 264 ^ 4) * CL4 * ((m : ℝ) ^ η / m) := by
    rw [← add_div]
    rw [show (2113 + exp (4 * C0) * 264 ^ 4) * CL4 * ((m : ℝ) ^ η / m) =
      ((2113 + exp (4 * C0) * 264 ^ 4) * (CL4 * (m : ℝ) ^ η)) / m by ring]
    apply div_le_div_of_nonneg_right _ hm0.le
    have : 2113 * Lm ^ 4 + exp (4 * C0) * 264 ^ 4 * Lm ^ 4 = (2113 + exp (4 * C0) * 264 ^ 4) * Lm ^ 4 := by ring
    rw [this]; gcongr
  have hiii' : y * B * exp (y * S ⌊X⌋₊ + 4) ≤ exp 4 * K2 * (CW * (3 + A) ^ 2 * CL2 + 1) * ((m : ℝ) ^ η / m) * exp (y * S ⌊X⌋₊) := by
    rw [Real.exp_add]
    have : y * B ≤ B := mul_le_of_le_one_left hB0 hy1
    have hEE : 0 ≤ exp (y * S ⌊X⌋₊) * exp 4 := by positivity
    calc y * B * (exp (y * S ⌊X⌋₊) * exp 4) ≤ B * (exp (y * S ⌊X⌋₊) * exp 4) :=
          mul_le_mul_of_nonneg_right this hEE
      _ ≤ (K2 * (CW * (3 + A) ^ 2 * CL2 + 1) * ((m : ℝ) ^ η / m)) * (exp (y * S ⌊X⌋₊) * exp 4) :=
          mul_le_mul_of_nonneg_right hB' hEE
      _ = _ := by ring
  rw [hmeta]
  have hpos1 : 0 ≤ (2113 + exp (4 * C0) * 264 ^ 4) * CL4 * ((m : ℝ) ^ η / m) := by positivity
  calc ∑ d ∈ D m X, fy y d ≤ _ := hsplit
    _ ≤ 2113 * Lm ^ 4 / m + exp (4 * C0) * 264 ^ 4 * Lm ^ 4 / m + y * B * exp (y * S ⌊X⌋₊ + 4) := by
        exact add_le_add (add_le_add (hi.trans hi') (hii.trans hii')) hiii
    _ ≤ (2113 + exp (4 * C0) * 264 ^ 4) * CL4 * ((m : ℝ) ^ η / m) * exp (y * S ⌊X⌋₊) +
        exp 4 * K2 * (CW * (3 + A) ^ 2 * CL2 + 1) * ((m : ℝ) ^ η / m) * exp (y * S ⌊X⌋₊) := by
        have := mul_le_mul_of_nonneg_left hE1 hpos1
        linarith
    _ = _ := by ring

end OMA.E697i

open Filter
open scoped Topology

theorem OMA.solution : type_of% @Erdos697.erdos_697.parts.i := by
  intro α hα
  exact OMA.E697i.parts_i_of OMA.E697i.hap_holds hα

