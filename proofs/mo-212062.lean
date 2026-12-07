import OMAStatements.S_mo_212062
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic

open Filter

namespace OMA.S_mo_212062_Proof

private def a (n : ℕ) : ℕ :=
  n + ∑ k ∈ Finset.Icc 1 n, k.factorial * (n / k ^ 2) ^ k

private lemma term_eq_zero_of_gt (n k : ℕ) (hk : n < k) :
    k.factorial * (n / k ^ 2) ^ k = 0 := by
  have hlt : n < k ^ 2 := by nlinarith
  have hdiv : n / k ^ 2 = 0 := Nat.div_eq_of_lt hlt
  have hkpos : 0 < k := by omega
  rw [hdiv, zero_pow (Nat.pos_iff_ne_zero.mp hkpos), mul_zero]

private lemma a_eq_sum_upto (n M : ℕ) (hM : n ≤ M) :
    a n = n + ∑ k ∈ Finset.Icc 1 M, k.factorial * (n / k ^ 2) ^ k := by
  unfold a
  congr 1
  apply Finset.sum_subset (Finset.Icc_subset_Icc_right hM)
  intro k hk hnot
  simp only [Finset.mem_Icc] at hk hnot
  have hgt : n < k := by omega
  exact term_eq_zero_of_gt n k hgt

private lemma a_strictMono : StrictMono a := by
  intro m n hmn
  rw [a_eq_sum_upto m n (le_of_lt hmn)]
  unfold a
  have hsum : ∑ k ∈ Finset.Icc 1 n, k.factorial * (m / k ^ 2) ^ k ≤
      ∑ k ∈ Finset.Icc 1 n, k.factorial * (n / k ^ 2) ^ k := by
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.div_le_div_right (le_of_lt hmn)) k)
  omega

private lemma a_superpoly (d : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ d < a n := by
  let k : ℕ := d + 1
  let B : ℕ := (2 * k ^ 2) ^ k + 1
  rw [eventually_atTop]
  refine ⟨max k B, fun n hn => ?_⟩
  have hnk : k ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B ≤ n := le_trans (le_max_right _ _) hn
  have hmem : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hnk⟩
  have hterm : k.factorial * (n / k ^ 2) ^ k ≤ a n := by
    unfold a
    have hle := Finset.single_le_sum (f := fun j => j.factorial * (n / j ^ 2) ^ j)
      (fun _ _ => Nat.zero_le _) hmem
    omega
  have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
  have hk2_pos : 0 < k ^ 2 := by positivity
  have hk2_le_n : k ^ 2 ≤ n := by
    have h1 : k ^ 2 ≤ 2 * k ^ 2 := by omega
    have h2 : 2 * k ^ 2 ≤ (2 * k ^ 2) ^ k := Nat.le_self_pow (by omega) (2 * k ^ 2)
    omega
  have hdiv_ge : n ≤ 2 * k ^ 2 * (n / k ^ 2) := by
    have hle := Nat.div_add_mod n (k ^ 2)
    have hmod : n % k ^ 2 < k ^ 2 := Nat.mod_lt n hk2_pos
    have hq1 : 1 ≤ n / k ^ 2 := (Nat.le_div_iff_mul_le hk2_pos).mpr (by omega)
    nlinarith
  have hpow1 : n ^ k ≤ (2 * k ^ 2) ^ k * (n / k ^ 2) ^ k := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hdiv_ge k
  have hlt_pow : (2 * k ^ 2) ^ k * n ^ d < n ^ k := by
    have hpos : 0 < n ^ d := pow_pos (by omega) d
    have hB_lt : (2 * k ^ 2) ^ k < n := by omega
    have := Nat.mul_lt_mul_of_pos_right hB_lt hpos
    simpa [k, pow_succ'] using this
  have hnd_lt : n ^ d < (n / k ^ 2) ^ k := by
    have hmul_lt : (2 * k ^ 2) ^ k * n ^ d < (2 * k ^ 2) ^ k * (n / k ^ 2) ^ k :=
      lt_of_lt_of_le hlt_pow hpow1
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hle_fac : (n / k ^ 2) ^ k ≤ k.factorial * (n / k ^ 2) ^ k :=
    Nat.le_mul_of_pos_left _ hfac
  exact lt_of_lt_of_le hnd_lt (le_trans hle_fac hterm)

private lemma a_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n := by
  -- For every n >= 1, a n <= n + n * n ^ (Nat.sqrt n) <= 2 * n ^ (Nat.sqrt n + 1)
  have hbound : ∀ n : ℕ, 1 ≤ n → a n ≤ 2 * n ^ (Nat.sqrt n + 1) := by
    intro n hn
    have hsum : ∑ k ∈ Finset.Icc 1 n, k.factorial * (n / k ^ 2) ^ k ≤
        n * n ^ Nat.sqrt n := by
      calc ∑ k ∈ Finset.Icc 1 n, k.factorial * (n / k ^ 2) ^ k
          ≤ ∑ _k ∈ Finset.Icc 1 n, n ^ Nat.sqrt n := by
            apply Finset.sum_le_sum
            intro k hk
            simp only [Finset.mem_Icc] at hk
            by_cases hksq : k ^ 2 ≤ n
            · have hk_le : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
              have hfac : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
              have hmul : k.factorial * (n / k ^ 2) ^ k ≤ (k * (n / k ^ 2)) ^ k := by
                rw [mul_pow]
                exact Nat.mul_le_mul_right _ hfac
              have hbase : k * (n / k ^ 2) ≤ n := by
                have h1 : k * (n / k ^ 2) ≤ k ^ 2 * (n / k ^ 2) :=
                  Nat.mul_le_mul_right _ (by nlinarith)
                exact le_trans h1 (Nat.mul_div_le n (k ^ 2))
              exact le_trans hmul (le_trans (Nat.pow_le_pow_left hbase k)
                (Nat.pow_le_pow_right hn hk_le))
            · have hdiv : n / k ^ 2 = 0 := Nat.div_eq_of_lt (by omega)
              rw [hdiv, zero_pow (by omega), mul_zero]
              exact Nat.zero_le _
        _ = (Finset.Icc 1 n).card * n ^ Nat.sqrt n := by simp
        _ = n * n ^ Nat.sqrt n := by simp [Nat.card_Icc]
    unfold a
    have h1 : n ≤ n * n ^ Nat.sqrt n := Nat.le_mul_of_pos_right n (pow_pos hn _)
    rw [pow_succ']
    omega
  -- Now show 2 * (n : ℝ) ^ (Nat.sqrt n + 1) < (1 + ε) ^ n eventually!
  -- Using Real.log: we need log 2 + (√n + 1) * log n < n * log(1 + ε),
  -- or purely algebraically: pick M with (1 + ε)^M >= 2, and use (1 + ε)^n = ((1+ε)^(n/M))^M ...
  -- Even simpler: (1 + ε)^n >= (n.choose ...) or Real.exp(c * n) with c = log(1 + ε) > 0!
  let c : ℝ := Real.log (1 + ε)
  have hc : 0 < c := Real.log_pos (by linarith)
  -- For any real x > 0, log x <= x^(1/4) * 4 (since log t <= t - 1 for t = x^(1/4))!
  -- Even simpler: for n >= 1, log n <= 4 * n^(1/4)? No, just use:
  -- For all real u > 0, log u <= u (Real.log_le_sub_one_of_pos)!
  -- Apply to u = (n : ℝ) / K? No: log (n^(1/4)) <= n^(1/4) => (1/4) log n <= n^(1/4) => log n <= 4 * n^(1/4)!
  -- Wait: √n * n^(1/4) = n^(3/4), and n^(3/4) / n = n^(-1/4) -> 0!
  -- Even simpler without rpow: use Real.sqrt (Real.sqrt n)!
  -- For n >= 1, set s = Real.sqrt (Real.sqrt n) >= 1, so n = s^4!
  -- log n = 4 * log s <= 4 * s!
  -- And Nat.sqrt n <= s^2!
  -- So log 2 + (Nat.sqrt n + 1) * log n <= 2 + (s^2 + 1) * (4 * s) <= 10 * s^3!
  -- Meanwhile c * n = c * s^4!
  -- For s > 10 / c (i.e. n > (10 / c)^4), 10 * s^3 < c * s^4 = c * n!
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((10 / c) ^ 4))
  rw [eventually_atTop]
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1 : (a n : ℝ) ≤ 2 * (n : ℝ) ^ (Nat.sqrt n + 1) := by
    exact_mod_cast hbound n hn1
  set s : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have hs_ge1 : 1 ≤ s := by
    have h1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h2' : 1 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]; linarith
    rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]; linarith
  have hs4 : s ^ 4 = (n : ℝ) := by
    have hsq : s ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [hsq]
      _ = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hs_gt : 10 / c < s := by
    have hlt : (10 / c) ^ 4 < s ^ 4 := by
      rw [hs4]
      have hN' : (10 / c) ^ 4 < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      linarith
    by_contra hle
    push Not at hle
    have : s ^ 4 ≤ (10 / c) ^ 4 := pow_le_pow_left₀ (le_of_lt hs_pos) hle 4
    linarith
  have hlog_n : Real.log (n : ℝ) ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    have hls : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs_pos]
    push_cast
    linarith
  have hnsqrt : (Nat.sqrt n : ℝ) ≤ s ^ 2 := by
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [Real.le_sqrt (Nat.cast_nonneg _) (le_of_lt hn_pos), sq]
    exact_mod_cast Nat.sqrt_le n
  have hlog2 : Real.log 2 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_lt : Real.log (2 * (n : ℝ) ^ (Nat.sqrt n + 1)) < c * (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hn_pos _)), Real.log_pow]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hterm : ((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (s ^ 2 + 1) * (4 * s) := by
      push_cast
      exact mul_le_mul (by linarith) hlog_n hlog_nonneg (by positivity)
    have hs2 : 1 ≤ s ^ 2 := by nlinarith
    have hs3 : 1 ≤ s ^ 3 := by nlinarith
    have h10 : 10 < c * s := by linarith [(div_lt_iff₀ hc).mp hs_gt]
    have hcs4 : 10 * s ^ 3 < c * s ^ 4 := by
      have : 10 * s ^ 3 < (c * s) * s ^ 3 := mul_lt_mul_of_pos_right h10 (pow_pos hs_pos 3)
      linarith
    calc Real.log 2 + ((Nat.sqrt n + 1 : ℕ) : ℝ) * Real.log (n : ℝ)
        ≤ 2 + (s ^ 2 + 1) * (4 * s) := add_le_add hlog2 hterm
      _ ≤ 10 * s ^ 3 := by nlinarith
      _ < c * s ^ 4 := hcs4
      _ = c * (n : ℝ) := by rw [hs4]
  have hexp_lt : 2 * (n : ℝ) ^ (Nat.sqrt n + 1) < (1 + ε) ^ n := by
    have hpos_lhs : 0 < 2 * (n : ℝ) ^ (Nat.sqrt n + 1) := by positivity
    rw [← Real.exp_log hpos_lhs]
    have hrhs : (1 + ε) ^ n = Real.exp (c * (n : ℝ)) := by
      dsimp only [c]
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
    rw [hrhs]
    exact Real.exp_lt_exp.mpr hlog_lt
  exact lt_of_le_of_lt h1 hexp_lt

private lemma sum_modEq {ι : Type*} (s : Finset ι) {f g : ι → ℕ} {m : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma a_periodic (p : ℕ) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, a (n + t) ≡ a n [MOD p] := by
  let t : ℕ := p * (p.factorial) ^ 2
  have ht_pos : 0 < t := mul_pos hp.pos (pow_pos (Nat.factorial_pos p) 2)
  refine ⟨t, ht_pos, fun n => ?_⟩
  rw [a_eq_sum_upto (n + t) (n + t) le_rfl, a_eq_sum_upto n (n + t) (Nat.le_add_right n t)]
  apply Nat.ModEq.add
  · have hdvd : p ∣ t := dvd_mul_right p _
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right n t)).mpr (by simpa using hdvd)).symm
  · apply sum_modEq
    intro k hk
    simp only [Finset.mem_Icc] at hk
    by_cases hkp : p ≤ k
    · have hdvd : p ∣ k.factorial := Nat.dvd_factorial hp.pos hkp
      have h1 : k.factorial * ((n + t) / k ^ 2) ^ k ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd _)
      have h2 : k.factorial * (n / k ^ 2) ^ k ≡ 0 [MOD p] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdvd _)
      exact h1.trans h2.symm
    · have hklt : k ≤ p := by omega
      have hkdvd : k ∣ p.factorial := Nat.dvd_factorial hk.1 hklt
      have hk2dvd : k ^ 2 ∣ p.factorial ^ 2 := pow_dvd_pow_of_dvd hkdvd 2
      obtain ⟨q, hq⟩ := hk2dvd
      have ht_eq : t = k ^ 2 * (p * q) := by
        dsimp only [t]
        rw [hq]
        ring
      have hdiv : (n + t) / k ^ 2 = n / k ^ 2 + p * q := by
        rw [ht_eq, Nat.add_mul_div_left _ _ (pow_pos hk.1 2)]
      have hmod : (n + t) / k ^ 2 ≡ n / k ^ 2 [MOD p] := by
        rw [hdiv]
        exact ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
          (by rw [add_tsub_cancel_left]; exact dvd_mul_right p q)).symm
      exact Nat.ModEq.mul_left k.factorial (hmod.pow k)

private lemma main_proof :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      (∀ k : ℕ, ∀ᶠ n : ℕ in atTop, n ^ k < a n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) < (1 + ε) ^ n) ∧
      ∃ bound : ℕ, ∀ p : ℕ, bound ≤ p → p.Prime →
        ∃ t : ℕ, 0 < t ∧ ∀ n : ℕ, a (n + t) ≡ a n [MOD p] :=
  ⟨a, a_strictMono, a_superpoly, a_subexp, 2, fun p _ hp => a_periodic p hp⟩

end OMA.S_mo_212062_Proof

theorem OMA.solution : type_of% @OMA.S_mo_212062.main :=
  OMA.S_mo_212062_Proof.main_proof
