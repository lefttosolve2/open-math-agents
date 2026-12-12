import OMAReductions.R_OeisA212496_conjecture_6_R1
import Mathlib

-- Reduction OeisA212496.conjecture_6.R1.H2.R3 of step OeisA212496.conjecture_6.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R3

/- Two discrete integrations by parts for Sun's lower bound.
Set S(n)=a(1)+...+a(n), where a is the unweighted integer sum.
The corrected expression b(n)-(n*a(n)+S(n))/(n*(n+1)) has increments
2*S(n)/(n*(n+1)*(n+2)). Thus H1 gives a monotone barrier, and H2
supplies the local lower bound. Neither hypothesis contains b or
requires an analytic limit theorem. In particular the terminal inequality
is proved using a finite divisor identity and an elementary peak bound. -/
open Finset ArithmeticFunction Real
open scoped ArithmeticFunction.Omega Classical

/-- Size of the first summatory function of a. -/
def H1 : Prop := ∀ n : ℕ,
  |∑ j ∈ Icc 1 n, (OeisA212496.a j : ℝ)| ≤ 7/6 * n * √n

/-- A pointwise estimate on integer sums, with a decreasing logarithmic threshold. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n →
  (14/3 - Real.log (Real.log (n:ℝ))) * (n+1) * √n <
    (n:ℝ) * OeisA212496.a n + ∑ j ∈ Icc 1 n, (OeisA212496.a j : ℝ)

-- The following block through 'crosses' is reused from the merged
-- reductions/OeisA212496.conjecture_6.R2.lean, lines 40-408
-- (including its divisor-square proof adapted from MSE 1940934).
-- Only its unconditional lemmas are used. No local-minimum estimate is needed.
/-- Resolve the signed coefficients, their increments, and their weighted partial sums. -/
theorem dyadic_identity :
    let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
    let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
    (∀ k : ℕ, k ≠ 0 → sign k = if k % 2 = 0 then liouville k else -liouville k) ∧
    (∀ n : ℕ, OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1)) ∧
    (∀ n : ℕ, OeisA212496.b n = -W n - W (n/2)) := by
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  have sign_eq (k : ℕ) (hk : k ≠ 0) :
      sign k = if k % 2 = 0 then liouville k else -liouville k := by
    rw [liouville_apply hk, neg_one_pow_eq_ite]
    simp only [sign,Nat.even_iff]
    split_ifs <;> first | rfl | omega
  have two_value : liouville 2 = -1 := by
    rw [liouville_apply (by decide),cardFactors_apply_prime Nat.prime_two,pow_one]
  have even_value (k : ℕ) (e : k % 2 = 0) : liouville k = -liouville (k/2) := by
    calc liouville k = liouville (2*(k/2)) := congrArg liouville (by omega)
      _ = _ := by rw [liouville_apply_mul, two_value]; ring
  have step_b (n : ℕ) : OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1) := by
    rw [OeisA212496.b,sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    simp [OeisA212496.b,sign,Int.cast_ite]
  have step_W (n : ℕ) : W (n+1) = W n + (liouville (n+1):ℚ)/(n+1) := by
    simp [W,sum_Icc_succ_top]
  have dyadic_b (n : ℕ) : OeisA212496.b n = - W n - W (n/2) := by
    induction n with
    | zero => simp [OeisA212496.b,W]
    | succ n ih =>
      rw [step_b,step_W,ih,sign_eq _ (by omega)]
      by_cases he : (n+1)%2 = 0
      · have nh : (n+1)/2 = n/2 + 1 := by omega
        rw [if_pos he,nh,step_W]
        have ev := even_value (n+1) he
        rw [nh] at ev
        rw [ev]
        push_cast
        have num : (n : ℚ)+1 = 2*((n/2 : ℕ)+1 : ℚ) := by
          exact_mod_cast (show n+1 = 2*(n/2+1) by omega)
        rw [num]
        have nz : ((n/2 : ℕ):ℚ) + 1 ≠ 0 := by positivity
        field_simp [nz]
        ring
      · rw [if_neg he,show (n+1)/2 = n/2 by omega]
        push_cast
        ring
  exact ⟨sign_eq,step_b,dyadic_b⟩

/-- The divisor sum of the ordinary Liouville function detects squares. -/
theorem divisor_square_sum (m : ℕ) (hm : m ≠ 0) :
    (∑ k ∈ m.divisors, (liouville k : ℚ)) = if IsSquare m then 1 else 0 := by
  classical
  let sqInd : ArithmeticFunction ℤ := {
    toFun := fun n => if n = 0 then 0 else if IsSquare n then 1 else 0
    map_zero' := by simp }
  have isSquare_iff_even_factorization {n : ℕ} (hn : n ≠ 0) :
      IsSquare n ↔ ∀ p, Even (n.factorization p) := by
    constructor
    · rintro ⟨r, rfl⟩ p
      have hr : r ≠ 0 := fun h => hn (by simp [h])
      rw [Nat.factorization_mul hr hr, Finsupp.add_apply]
      exact ⟨r.factorization p, by ring⟩
    · intro h
      refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← pow_add]
      congr 1
      obtain ⟨k, hk⟩ := h p
      omega
  have sqInd_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
      sqInd (a * b) = sqInd a * sqInd b := by
    have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
    have hiff : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      rw [isSquare_iff_even_factorization hab0, isSquare_iff_even_factorization ha,
        isSquare_iff_even_factorization hb]
      constructor
      · intro h
        refine ⟨fun p => ?_, fun p => ?_⟩
        · specialize h p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at h
          by_cases hpa : a.factorization p = 0
          · simp [hpa]
          · have hpb : b.factorization p = 0 := by
              by_contra hpb
              have hdvd : p ∣ Nat.gcd a b :=
                Nat.dvd_gcd (Nat.dvd_of_factorization_pos hpa)
                  (Nat.dvd_of_factorization_pos hpb)
              rw [hab.gcd_eq_one] at hdvd
              have hp := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpa)
              exact hp.not_dvd_one hdvd
            simpa [hpb] using h
        · specialize h p
          rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at h
          by_cases hpb : b.factorization p = 0
          · simp [hpb]
          · have hpa : a.factorization p = 0 := by
              by_contra hpa
              have hdvd : p ∣ Nat.gcd a b :=
                Nat.dvd_gcd (Nat.dvd_of_factorization_pos hpa)
                  (Nat.dvd_of_factorization_pos hpb)
              rw [hab.gcd_eq_one] at hdvd
              have hp := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpa)
              exact hp.not_dvd_one hdvd
            simpa [hpa] using h
      · rintro ⟨h1, h2⟩ p
        rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
        exact (h1 p).add (h2 p)
    simp only [sqInd, ArithmeticFunction.coe_mk, hab0, ha, hb, ite_false]
    by_cases h1 : IsSquare a <;> by_cases h2 : IsSquare b
    · simp [h1, h2, hiff.mpr ⟨h1, h2⟩]
    · have h12 : ¬ IsSquare (a * b) := fun h => h2 (hiff.mp h).2
      simp [h1, h2, h12]
    · have h12 : ¬ IsSquare (a * b) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, h12]
    · have h12 : ¬ IsSquare (a * b) := fun h => h1 (hiff.mp h).1
      simp [h1, h2, h12]
  have sum_neg_one_pow_range (k : ℕ) :
      ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hk1 : ¬ Even (k + 1) := by
          obtain ⟨m, hm⟩ := hk; rintro ⟨r, hr⟩; omega
        rw [if_pos hk, if_neg hk1, pow_succ, hk.neg_one_pow]; ring
      · have hk1 : Even (k + 1) := by
          rcases Nat.even_or_odd k with h | ⟨m, hm⟩
          · exact absurd h hk
          · exact ⟨m + 1, by omega⟩
        have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [if_neg hk, if_pos hk1, pow_succ, hodd.neg_one_pow]; ring
  have liouville_mul_zeta_eq_sqInd :
      (liouville * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) = sqInd := by
    ext n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => simp [sqInd]
    | one => simp [sqInd, liouville_apply_one]
    | prime_pow p k hp hk =>
      rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
      have hsum : ∑ i ∈ Finset.range (k + 1), liouville (p ^ i) =
          ∑ i ∈ Finset.range (k + 1), (-1 : ℤ) ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [liouville_apply (pow_ne_zero i hp.ne_zero), cardFactors_pow, cardFactors_apply_prime hp,
          mul_one]
      rw [hsum, sum_neg_one_pow_range]
      have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
      have hsq : IsSquare (p ^ k) ↔ Even k := by
        rw [isSquare_iff_even_factorization hpk0]
        constructor
        · intro h
          have hp' := h p
          rwa [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same] at hp'
        · intro h q
          rw [Nat.Prime.factorization_pow hp, Finsupp.single_apply]
          split_ifs
          · exact h
          · exact ⟨0, rfl⟩
      simp only [sqInd, ArithmeticFunction.coe_mk, hpk0, ite_false, hsq]
    | coprime a b ha hb hab ha' hb' =>
      rw [IsMultiplicative.map_mul_of_coprime
          (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast) hab,
        ha', hb', sqInd_mul_of_coprime (zero_lt_one.trans ha).ne' (zero_lt_one.trans hb).ne' hab]
  have raw := congrArg (fun h : ArithmeticFunction ℤ => h m) liouville_mul_zeta_eq_sqInd
  rw [coe_mul_zeta_apply] at raw
  change _ = (if m = 0 then 0 else if IsSquare m then 1 else 0) at raw
  rw [if_neg hm] at raw
  exact_mod_cast raw

/-- Regroup the positive lattice points below a hyperbola by their product. -/
theorem harmonic_hyperbola (f : ℕ → ℚ) (N : ℕ) :
    (∑ d ∈ Icc 1 N, (∑ k ∈ Icc 1 (N/d), f k / k) / d) =
    ∑ m ∈ Icc 1 N, (∑ k ∈ m.divisors, f k) / m := by
  simp_rw [sum_div]
  rw [sum_sigma',sum_sigma']
  apply sum_nbij' (fun z : Σ _ : ℕ, ℕ => ⟨z.1*z.2,z.2⟩)
    (fun z : Σ _ : ℕ, ℕ => ⟨z.1/z.2,z.2⟩)
  · rintro ⟨d,k⟩ hz
    obtain ⟨hd,hk⟩ := mem_sigma.mp hz
    obtain ⟨hd1,hdN⟩ := mem_Icc.mp hd
    obtain ⟨hk1,hkN⟩ := mem_Icc.mp hk
    have prod : d*k ≤ N := by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd1).mp hkN
    have nonzero : 0 < d*k := Nat.mul_pos hd1 hk1
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨nonzero,prod⟩,Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,nonzero.ne'⟩⟩
  · rintro ⟨m,k⟩ hz
    obtain ⟨hm,hk⟩ := mem_sigma.mp hz
    obtain ⟨hm1,hmN⟩ := mem_Icc.mp hm
    have kp := Nat.pos_of_mem_divisors hk
    have div := (Nat.mem_divisors.mp hk).1
    have dpos := (Nat.one_le_div_iff kp).mpr (Nat.le_of_dvd hm1 div)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨dpos,(Nat.div_le_self _ _).trans hmN⟩,
      mem_Icc.mpr ⟨kp,(Nat.le_div_iff_mul_le dpos).mpr (by rw [Nat.mul_comm k (m/k),Nat.div_mul_cancel div]; exact hmN)⟩⟩
  · rintro ⟨d,k⟩ hz
    have kp := (mem_Icc.mp (mem_sigma.mp hz).2).1
    simp [Nat.mul_div_cancel _ kp]
  · rintro ⟨m,k⟩ hz
    have dvd := (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
    simp [Nat.div_mul_cancel dvd]
  · rintro ⟨d,k⟩ _
    push_cast
    ring

/-- Exact harmonic average of the signed sums at floor quotients. -/
theorem floor_quotient_identity (N : ℕ) :
    let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
    (∑ d ∈ Icc 1 N, OeisA212496.b (N/d) / d) =
      -sqMass (Nat.sqrt N) - sqMass (Nat.sqrt (N/2)) := by
  let W (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (liouville k : ℚ) / k
  let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
  have dyadic_b : ∀ n : ℕ, OeisA212496.b n = -W n - W (n/2) := dyadic_identity.2.2
  have harmonic_W (N : ℕ) : (∑ d ∈ Icc 1 N, W (N/d) / d) = sqMass (Nat.sqrt N) := by
    classical
    rw [show (∑ d ∈ Icc 1 N, W (N/d) / d) = _ from harmonic_hyperbola (fun k => (liouville k : ℚ)) N]
    have values (m : ℕ) (hm : m ∈ Icc 1 N) :
        (∑ k ∈ m.divisors, (liouville k : ℚ)) = if IsSquare m then 1 else 0 := by
      exact divisor_square_sum m (Nat.ne_of_gt (mem_Icc.mp hm).1)
    calc (∑ m ∈ Icc 1 N, (∑ k ∈ m.divisors, (liouville k : ℚ)) / m) =
        ∑ m ∈ (Icc 1 N).filter IsSquare, (1 : ℚ)/m := by
          rw [sum_filter]
          apply sum_congr rfl
          intro m hm
          rw [values m hm]
          split_ifs <;> simp
      _ = sqMass (Nat.sqrt N) := by
        symm
        apply sum_bij (fun k _ => k*k)
        · intro k hk
          obtain ⟨lo,hi⟩ := mem_Icc.mp hk
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos lo lo,Nat.le_sqrt.mp hi⟩,⟨k,rfl⟩⟩
        · intro a _ b _ eq
          nlinarith
        · intro m hm
          obtain ⟨hN,k,rfl⟩ := mem_filter.mp hm
          obtain ⟨lo,hi⟩ := mem_Icc.mp hN
          exact ⟨k, mem_Icc.mpr ⟨by by_contra! h; simp [show k=0 by omega] at lo,
            Nat.le_sqrt.mpr hi⟩, rfl⟩
        · intro k _
          push_cast
          ring
  have harmonic_b (N : ℕ) :
      (∑ d ∈ Icc 1 N, OeisA212496.b (N/d) / d) =
        -sqMass (Nat.sqrt N) - sqMass (Nat.sqrt (N/2)) := by
    have shrink : (∑ d ∈ Icc 1 N, W ((N/d)/2)/d) = sqMass (Nat.sqrt (N/2)) := by
      simp_rw [Nat.div_div_eq_div_mul, Nat.mul_comm _ 2, ← Nat.div_div_eq_div_mul]
      rw [← harmonic_W]
      symm
      apply sum_subset (Icc_subset_Icc_right (Nat.div_le_self N 2))
      intro d hd outside
      have dp := (mem_Icc.mp hd).1
      have large : N/2 < d := by simpa [mem_Icc,dp] using outside
      simp [Nat.div_eq_of_lt large,W]
    simp_rw [dyadic_b,sub_div,neg_div]
    rw [sum_sub_distrib,sum_neg_distrib,harmonic_W,shrink]
  exact harmonic_b N

theorem floor_bounds (n : ℕ) :
    -(4:ℝ) ≤ ∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d ∧
    (∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d) ≤ 0 := by
  let sqMass (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / k^2
  have sq_mass_control (n : ℕ) : 0 ≤ sqMass n ∧ sqMass n ≤ 2 := by
    have pos : 0 ≤ sqMass n := sum_nonneg fun _ _ => by positivity
    refine ⟨pos,?_⟩
    cases n with
    | zero => simp [sqMass]
    | succ n =>
      have upper (m : ℕ) : sqMass (m+1) ≤ 2 - 1/(m+1:ℚ) := by
        induction m with
        | zero => norm_num [sqMass]
        | succ m ih =>
          have delta : (1:ℚ)/(m+2)^2 ≤ 1/(m+1:ℚ) - 1/(m+2:ℚ) := by
            have h₁ : 0 < (m:ℚ)+1 := by positivity
            have h₂ : 0 < (m:ℚ)+2 := by positivity
            field_simp
            nlinarith
          unfold sqMass at ih ⊢
          rw [sum_Icc_succ_top (by omega : 1 ≤ m+1+1)]
          push_cast
          rw [show (m:ℚ)+1+1 = m+2 by ring]
          linarith
      exact (upper n).trans (sub_le_self _ (by positivity))
  have id := floor_quotient_identity n
  have eq : (∑ d ∈ Icc 1 n, (OeisA212496.b (n/d) : ℝ) / d) =
      -(sqMass (Nat.sqrt n) : ℝ) - (sqMass (Nat.sqrt (n/2)) : ℝ) := by exact_mod_cast id
  have a := sq_mass_control (Nat.sqrt n)
  have b := sq_mass_control (Nat.sqrt (n/2))
  rw [eq]
  have ha : 0 ≤ (sqMass n.sqrt : ℝ) ∧ (sqMass n.sqrt : ℝ) ≤ 2 := by exact_mod_cast a
  have hb : 0 ≤ (sqMass (n/2).sqrt : ℝ) ∧ (sqMass (n/2).sqrt : ℝ) ≤ 2 := by exact_mod_cast b
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

theorem b_bounds (n : ℕ) : |(OeisA212496.b n : ℝ)| ≤ n := by
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  have step_b : ∀ n : ℕ, OeisA212496.b (n+1) = OeisA212496.b n + (sign (n+1) : ℚ)/(n+1) :=
    dyadic_identity.2.1
  induction n with
  | zero => simp [OeisA212496.b]
  | succ n ih =>
    rw [step_b]
    push_cast
    have val : |(sign (n+1) : ℝ)| = 1 := by
      unfold sign
      split_ifs <;> norm_num
    calc |(OeisA212496.b n : ℝ) + (sign (n+1) : ℝ) / (n+1)| ≤
        |(OeisA212496.b n : ℝ)| + |(sign (n+1) : ℝ) / (n+1)| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_div,val,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
        have term : (1:ℝ)/(n+1) ≤ 1 := by apply (div_le_iff₀ (by positivity)).2; norm_num
        linarith

theorem harmonic_unbounded (t : ℝ) : ∃ X : ℕ, 1 ≤ X ∧ t < ∑ d ∈ Icc 1 X, (1:ℝ)/d := by
  obtain ⟨X,h⟩ := exists_nat_gt (max 1 (Real.exp t))
  have Xpos : 1 ≤ X := by exact_mod_cast (le_max_left (1:ℝ) (Real.exp t)).trans h.le
  have hX : Real.exp t < (X:ℝ)+1 := by linarith [(le_max_right (1:ℝ) (Real.exp t)).trans_lt h]
  have logs : t < Real.log ((X:ℝ)+1) := by rwa [← Real.exp_lt_exp,Real.exp_log (by positivity)]
  refine ⟨X,Xpos,logs.trans_le ?_⟩
  simpa [harmonic_eq_sum_Icc,one_div] using log_add_one_le_harmonic X

/-- A bounded floor-quotient mean precludes an eventual fixed negative upper bound. -/
theorem crosses (f : ℕ → ℝ) (growth : ∀ n, f n ≤ n)
    (mean : ∀ N, -(4:ℝ) ≤ ∑ d ∈ Icc 1 N, f (N/d)/d) (cutoff : ℕ) (eps : ℝ) (ep : 0 < eps) :
    ∃ n ≥ cutoff, -eps < f n := by
  by_contra! neg
  let C := cutoff+1
  obtain ⟨X,Xpos,Xbig⟩ := harmonic_unbounded (((C:ℝ)^2+4)/eps)
  let N := C*X
  have xc : X ≤ N := by dsimp [N,C]; nlinarith
  have sub : Icc 1 X ⊆ Icc 1 N := Icc_subset_Icc_right xc
  have early : ∑ d ∈ Icc 1 X, f (N/d)/d ≤ -eps * (∑ d ∈ Icc 1 X, (1:ℝ)/d) := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    obtain ⟨dp,dx⟩ := mem_Icc.mp hd
    have enough : cutoff ≤ N/d := (Nat.le_div_iff_mul_le dp).2 (by
      dsimp [N,C]
      exact (Nat.mul_le_mul_left cutoff dx).trans (Nat.mul_le_mul_right X (Nat.le_succ _)))
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (neg _ enough) (Nat.cast_nonneg d)
  let B := Icc 1 N \ Icc 1 X
  have count : B.card ≤ N := by
    have h := card_le_card (sdiff_subset (s := Icc 1 N) (t := Icc 1 X))
    simpa [B,Nat.card_Icc] using h
  have late : ∑ d ∈ B, f (N/d)/d ≤ C^2 := by
    calc ∑ d ∈ B, f (N/d)/d ≤ ∑ _d ∈ B, (C:ℝ)/X := by
          apply sum_le_sum
          intro d hd
          obtain ⟨dn,dx⟩ := mem_sdiff.mp hd
          have dp := (mem_Icc.mp dn).1
          have xd : X ≤ d := by simp [mem_Icc,dp] at dx; omega
          have quot : N/d ≤ C := by
            apply (Nat.div_le_iff_le_mul_add_pred dp).2
            dsimp [N]
            have h := Nat.mul_le_mul_left C xd
            rw [Nat.mul_comm d C]
            omega
          have fd : f (N/d) ≤ C := (growth _).trans (by exact_mod_cast quot)
          exact (div_le_div_of_nonneg_right fd (Nat.cast_nonneg _)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast Xpos) (by exact_mod_cast xd))
      _ ≤ (N:ℝ)*((C:ℝ)/X) := by
          simp only [sum_const,nsmul_eq_mul]
          gcongr
      _ = _ := by
          have nz : (X:ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
          dsimp [N]
          push_cast
          field_simp
  have splitSum := sum_sdiff sub (f := fun d => f (N/d)/d)
  change (∑ d ∈ B, f (N/d)/d) + _ = _ at splitSum
  have too := (div_lt_iff₀ ep).mp Xbig
  linarith [mean N]

-- New estimates and telescoping argument.

private lemma sqstep (x y : ℝ) (hy : 0 < y) (hs : y ≤ x+1) :
    (max y 0)^2 ≤ (max x 0)^2 + 2*y := by
  rw [max_eq_left hy.le]
  have hx := le_max_left x 0
  have h0 := le_max_right x 0
  by_cases h : max x 0 ≤ y
  · nlinarith [mul_nonneg (show 0 ≤ max x 0 + 1 - y by linarith)
      (show 0 ≤ max x 0 + y by linarith)]
  · nlinarith

private lemma bound_peak (a S : ℕ → ℝ) (ha : a 0 = 0) (hz : S 0 = 0)
    (step : ∀ n, S (n+1) = S n + a (n+1))
    (up : ∀ n, a (n+1) ≤ a n + 1)
    (h : ∀ n : ℕ, |S n| ≤ 7/6 * n * √n) (n : ℕ) :
    (max (a n) 0)^2 ≤ 8 * n * √n := by
  have aux (k : ℕ) : (max (a k) 0)^2 ≤ 2 * S k + 4 * k * √k := by
    induction k with
    | zero => simp [ha,hz]
    | succ k ih =>
      have h0 : 0 ≤ (k:ℝ)*√k := by positivity
      by_cases pos : 0 < a (k+1)
      · have m : 4 * (k:ℝ) * √k ≤ 4 * (↑(k+1:ℕ):ℝ) * √(↑(k+1:ℕ):ℝ) := by gcongr; all_goals omega
        linarith [sqstep (a k) (a (k+1)) pos (up k),step k]
      · rw [max_eq_right (le_of_not_gt pos),zero_pow (by decide : 2 ≠ 0)]
        have z : 0 ≤ (↑(k+1:ℕ):ℝ) * √(↑(k+1:ℕ):ℝ) := by positivity
        linarith [(abs_le.mp (h (k+1))).1]
  have nn : 0 ≤ (n:ℝ)*√n := by positivity
  linarith [aux n,(abs_le.mp (h n)).2]

private lemma error_bound (x y s ε : ℝ) (hx : 0 < x) (he : 0 < ε)
    (large : 8/ε^2 < √x) (large' : 2/ε < √x)
    (hy : (max y 0)^2 ≤ 8*x*√x) (hs : |s| ≤ 7/6*x*√x) :
    (x*y+s)/(x*(x+1)) < 2*ε := by
  have h0 := Real.sqrt_pos.mpr hx
  have q : √x * √x = x := Real.mul_self_sqrt hx.le
  have ya : (max y 0)^2 < (ε*x)^2 := by
    apply hy.trans_lt
    calc
      8*x*√x < (√x*ε^2)*x*√x := by
        gcongr
        exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp large
      _ = (ε*x)^2 := by linear_combination ε^2*x*q
  have yb : y < ε*x := by nlinarith [le_max_left y 0,le_max_right y 0,mul_pos he hx]
  have sa : s < ε*x*x := by
    have h1 := (div_lt_iff₀ he).mp large'
    have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hx h0)
    have h3 : √x*ε*(x*√x) = ε*x*x := by linear_combination ε*x*q
    linarith [(abs_le.mp hs).2,mul_pos hx h0]
  apply (div_lt_iff₀ (by positivity : 0 < x*(x+1))).mpr
  linarith [mul_lt_mul_of_pos_left yb hx,mul_pos he hx]

private lemma drop_bound (x s : ℝ) (hx : 0 < x) (hs : |s| ≤ 7/6*x*√x) :
    2*s/(x*(x+1)*(x+2)) ≤ (14/3)/√x - (14/3)/√(x+1) := by
  have hp : 0 < √x := by positivity
  have hq : 0 < √(x+1) := by positivity
  have q := Real.sq_sqrt hx.le
  have r := Real.sq_sqrt (show 0 ≤ x+1 by positivity)
  have hh : √x ≤ √(x+1) := Real.sqrt_le_sqrt (by linarith)
  have dif : (14/3)/√x - (14/3)/√(x+1) =
      (14/3)/(√x*√(x+1)*(√x+√(x+1))) := by
    field_simp
    nlinarith
  rw [dif]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ (7/3*x*√x) * (√x*√(x+1)*(√x+√(x+1))) :=
      mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hs).2]) (by positivity)
    _ ≤ (7/3*x*√x) * (√x*√(x+1)*(√(x+1)+√(x+1))) := by gcongr
    _ = (14/3)*x*x*(x+1) := by
      linear_combination (14/3)*x*(√(x+1))^2*q + (14/3)*x*x*r
    _ ≤ _ := by nlinarith [mul_pos hx (show 0 < x+1 by positivity)]
/-- A second discrete summation by parts. The coefficient of a disappears. -/
private lemma advance (x a a' b b' s s' : ℝ) (hx : 0 < x)
    (hs : s' = s+a') (hb : b' = b+(a'-a)/(x+1)) :
    b' - ((x+1)*a'+s')/((x+1)*(x+1+1)) =
      b - (x*a+s)/(x*(x+1)) + 2*s/(x*(x+1)*(x+2)) := by
  rw [hs,hb]
  have h : x + 1 + 1 = x + 2 := by ring
  rw [h]
  field_simp
  ring

/-- The bound for the first Cesaro sum and a one-sided recurrence at infinity
give a lower bound with the actual first two sums retained. -/
theorem second_abel (a b S : ℕ → ℝ) (ha : a 0 = 0) (hz : S 0 = 0)
    (step : ∀ n, S (n+1) = S n + a (n+1))
    (up : ∀ n, a (n+1) ≤ a n + 1)
    (weight : ∀ n : ℕ, b (n+1) = b n + (a (n+1)-a n)/(n+1))
    (h : ∀ n : ℕ, |S n| ≤ 7/6 * n * √n)
    (late : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k ≥ N, -ε < b k)
    (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)*a n+S n)/(n*(n+1)) - (14/3)/√n ≤ b n := by
  let F (k : ℕ) := b k - ((k:ℝ)*a k+S k)/(k*(k+1)) + (14/3)/√k
  have dec (k : ℕ) (hk : 0 < k) : F (k+1) ≤ F k := by
    have hp : 0 < (k:ℝ) := by exact_mod_cast hk
    unfold F
    push_cast
    rw [advance _ _ _ _ _ _ _ hp (step k) (weight k)]
    linarith [drop_bound _ _ hp (h k)]
  have down (k : ℕ) (hk : n ≤ k) : F k ≤ F n := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (dec k (hn.trans_le hk)).trans ih
  suffices 0 ≤ F n by unfold F at this; linarith
  by_contra! neg
  let ε := -F n/4
  have ep : 0 < ε := by dsimp [ε]; linarith
  let T := max (8/ε^2) (2/ε)
  obtain ⟨M,hM⟩ := exists_nat_gt (T^2)
  obtain ⟨k,hk,hb⟩ := late (max n M) ε ep
  have kn := (le_max_left _ _).trans hk
  have kp : 0 < (k:ℝ) := by exact_mod_cast hn.trans_le kn
  have gt : T < √k := by
    have hh : T^2 < (k:ℝ) := hM.trans_le (by exact_mod_cast (le_max_right _ _).trans hk)
    nlinarith [Real.sq_sqrt kp.le,Real.sqrt_nonneg (k:ℝ)]
  have small := error_bound _ _ _ ε kp ep ((le_max_left _ _).trans_lt gt)
      ((le_max_right _ _).trans_lt gt) (bound_peak a S ha hz step up h k) (h k)
  have near : -(3*ε) < F k := by
    unfold F
    linarith [show 0 < (14/3)/√(k:ℝ) by positivity]
  have imp := near.trans_le (down k kn)
  unfold ε at imp
  linarith

private lemma barrier (x a s b L : ℝ) (hx : 0 < x)
    (h : (14/3-L)*(x+1)*√x < x*a+s)
    (p : (x*a+s)/(x*(x+1)) - (14/3)/√x ≤ b) :
    -L/√x < b := by
  have h0 : 0 < √x := by positivity
  have r : (14/3-L)/√x < (x*a+s)/(x*(x+1)) := by
    apply (div_lt_div_iff₀ h0 (by positivity)).mpr
    calc
      _ = ((14/3-L)*(x+1)*√x)*√x := by
        rw [mul_assoc _ (√x),Real.mul_self_sqrt hx.le]
        ring
      _ < _ := mul_lt_mul_of_pos_right h h0
  rw [sub_div] at r
  rw [neg_div]
  linarith
theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_6_R1.H2 := by
  intro h1 h2 n hn
  let a (k : ℕ) := (OeisA212496.a k : ℝ)
  let b (k : ℕ) := (OeisA212496.b k : ℝ)
  let S (k : ℕ) := ∑ j ∈ Icc 1 k, a j
  let sign (k : ℕ) : ℤ := if (k + Ω k) % 2 = 0 then 1 else -1
  have step (k : ℕ) : S (k+1) = S k + a (k+1) := by
    exact sum_Icc_succ_top (by omega : 1 ≤ k+1) _
  have inc (k : ℕ) : a (k+1) = a k + sign (k+1) := by
    have h : OeisA212496.a (k+1) = OeisA212496.a k + sign (k+1) := by
      rw [OeisA212496.a,sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      rfl
    unfold a
    exact_mod_cast h
  have up (k : ℕ) : a (k+1) ≤ a k+1 := by
    rw [inc]
    unfold sign
    split_ifs <;> norm_num
  have weight (k : ℕ) : b (k+1) = b k + (a (k+1)-a k)/(k+1) := by
    have h : OeisA212496.b (k+1) = OeisA212496.b k + (sign (k+1):ℚ)/(k+1) :=
      dyadic_identity.2.1 k
    rw [inc,add_sub_cancel_left]
    unfold b
    rw [h]
    push_cast
    rfl
  have late : ∀ N : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k ≥ N, -ε < b k :=
    crosses b (fun k => (le_abs_self _).trans (b_bounds k)) (fun k => (floor_bounds k).1)
  have bound := second_abel a b S (by simp [a,OeisA212496.a]) (by simp [S])
    step up weight h1 late n (by omega)
  exact barrier _ _ _ _ _ (by exact_mod_cast (show 0 < n by omega)) (h2 n hn) bound

end OMA.R_OeisA212496_conjecture_6_R1_H2_R3

