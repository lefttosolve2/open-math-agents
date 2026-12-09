import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1
import Mathlib.Analysis.MeanInequalities

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H2:
-- hypothesis H2 (v3(n) = 19, 7 ∣ n) of reduction
--   Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, Fang 2022);
-- defining reduction R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1 by @AndrewRegnier
--   (PR #229026, blob 380506d9f77d03d90495a3dd0a3722b90a63d56e);
-- adapted from @bdolan02's verified v3 = 21 AM–GM and divisor-sum contradiction
--   (canonical e = 21 merged separately as PR #228958), upgraded to exponent 4 (81 * 7 * P ∣ n / 3).

/-!
# Valuation-19 (`v3 = 19`, `7 ∣ n`) Leaf for Erdős #470 (`odd_weird_10_pow_21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1.H2`
by contradiction:

1. Let `S := (n.primeFactors.erase 3).erase 7` (`S.card = 7`) and `P := ∏ p ∈ S, p`. Since
   `n.factorization 3 = 19`, `7 ∣ n`, `P ∣ n`, and `3 ^ 19`, `7`, `P` are pairwise coprime, we have
   `3 ^ 19 * 7 * P ∣ n < 10 ^ 21 < 3 ^ 19 * 7 * 39 ^ 7`, so `P < 39 ^ 7`.
2. Applying `Real.geom_mean_le_arith_mean_weighted` with weights `1 / 7` to `p ↦ 39 / (p : ℝ)` on
   `S` yields `7 / 39 ≤ ∑ p ∈ S, (1 : ℝ) / p`.
3. The positive proper divisor `x := n / 3` is deficient and satisfies `81 * 7 * P ∣ x` (since
   `3 ^ 5 ∣ 3 ^ 19`).
4. The `80` divisors `x / (3 ^ j * 7 ^ k * d)` for `j ∈ Finset.range 5`, `k ∈ Finset.range 2`, and
   `d ∈ insert 1 S` are pairwise distinct (checked via `3`-adic and `7`-adic valuations), giving
   `∑ m ∈ x.divisors, (m : ℝ) ≥ x * (121 / 81) * (8 / 7) * (46 / 39) = x * (44528 / 22113) > 2 * x`,
   contradicting `x.Deficient`.
-/

namespace Erdos470Val3Eq19Seven

private lemma prod_lt_39_pow_7 {n P : ℕ} (hn : n < 10 ^ 21) (hpos : 0 < n)
    (hdvd : 3 ^ 19 * 7 * P ∣ n) : P < 39 ^ 7 := by
  have hle : 3 ^ 19 * 7 * P ≤ n := Nat.le_of_dvd hpos hdvd
  by_contra hge
  have hge' : 39 ^ 7 ≤ P := Nat.le_of_not_lt hge
  have hmul : 3 ^ 19 * 7 * 39 ^ 7 ≤ 3 ^ 19 * 7 * P := Nat.mul_le_mul_left _ hge'
  have hnum : 10 ^ 21 < 3 ^ 19 * 7 * 39 ^ 7 := by norm_num
  exact Nat.lt_asymm hn (lt_of_lt_of_le hnum (le_trans hmul hle))

private lemma amgm_seven_inv_sum (S : Finset ℕ) (hScard : S.card = 7)
    (hS_pos : ∀ p ∈ S, 0 < p) (hP_lt : ∏ p ∈ S, p < 39 ^ 7) :
    (7 : ℝ) / 39 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
  let P : ℕ := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos hS_pos
  have hP_cast_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hP_cast_lt : (P : ℝ) < (39 : ℝ) ^ 7 := by exact_mod_cast hP_lt
  have hamgm :
      ∏ p ∈ S, ((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) ≤
        ∑ p ∈ S, ((1 : ℝ) / 7) * ((39 : ℝ) / (p : ℝ)) := by
    apply Real.geom_mean_le_arith_mean_weighted S (fun _ => (1 : ℝ) / 7) (fun p => (39 : ℝ) / p)
    · intro _ _; positivity
    · rw [Finset.sum_const, hScard, nsmul_eq_mul]; norm_num
    · intro p hp; positivity
  have hgeom_nonneg : 0 ≤ ∏ p ∈ S, ((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) :=
    Finset.prod_nonneg (fun p hp => by positivity)
  have hgeom_pow7 :
      (∏ p ∈ S, ((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ 7 = (39 : ℝ) ^ 7 / (P : ℝ) := by
    rw [← Finset.prod_pow]
    have hterm : ∀ p ∈ S, (((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ 7 = (39 : ℝ) / (p : ℝ) := by
      intro p hp
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (39 : ℝ) / (p : ℝ))]
      norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const, hScard]
    simp [P]
  have hgeom_ge_one : (1 : ℝ) ≤ ∏ p ∈ S, ((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7) := by
    have hpow_ge : (1 : ℝ) ^ 7 ≤ (∏ p ∈ S, ((39 : ℝ) / (p : ℝ)) ^ ((1 : ℝ) / 7)) ^ 7 := by
      rw [one_pow, hgeom_pow7, le_div_iff₀ hP_cast_pos, one_mul]
      exact le_of_lt hP_cast_lt
    exact le_of_pow_le_pow_left₀ (by norm_num : 7 ≠ 0) hgeom_nonneg hpow_ge
  have harith_eq :
      ∑ p ∈ S, ((1 : ℝ) / 7) * ((39 : ℝ) / (p : ℝ)) =
        ((39 : ℝ) / 7) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have h1 : (1 : ℝ) ≤ ((39 : ℝ) / 7) * ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    linarith [hgeom_ge_one, hamgm, harith_eq]
  linarith

private lemma divisor_sum_contradiction (x : ℕ) (S : Finset ℕ) (hx_pos : 0 < x)
    (hx_def : x.Deficient)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ne3 : ∀ p ∈ S, p ≠ 3) (hS_ne7 : ∀ p ∈ S, p ≠ 7)
    (h81_7P_dvd : 81 * 7 * (∏ p ∈ S, p) ∣ x)
    (hsum_inv : (7 : ℝ) / 39 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) : False := by
  have hx0 : x ≠ 0 := hx_pos.ne'
  have h3prime : Nat.Prime 3 := by decide
  have h7prime : Nat.Prime 7 := by decide
  let P : ℕ := ∏ p ∈ S, p
  let J : Finset ℕ := Finset.range 5
  let K : Finset ℕ := Finset.range 2
  let D : Finset ℕ := insert 1 S
  have h1_notMem_S : 1 ∉ S := fun h1 => (hS_prime 1 h1).ne_one rfl
  have hD_dvd_P : ∀ d ∈ D, d ∣ P := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdS
    · exact one_dvd P
    · exact Finset.dvd_prod_of_mem _ hdS
  have hD_pos : ∀ d ∈ D, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdS
    · decide
    · exact (hS_prime d hdS).pos
  have hD_cop3 : ∀ d ∈ D, Nat.Coprime 3 d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdS
    · exact Nat.coprime_one_right 3
    · exact (Nat.coprime_primes h3prime (hS_prime d hdS)).mpr (hS_ne3 d hdS).symm
  have hD_cop7 : ∀ d ∈ D, Nat.Coprime 7 d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hdS
    · exact Nat.coprime_one_right 7
    · exact (Nat.coprime_primes h7prime (hS_prime d hdS)).mpr (hS_ne7 d hdS).symm
  have hD_val3 : ∀ d ∈ D, d.factorization 3 = 0 := by
    intro d hd
    exact Nat.factorization_eq_zero_of_not_dvd (fun h3d => by
      have hg : Nat.gcd 3 d = 1 := hD_cop3 d hd
      have h31 : 3 ∣ 1 := hg ▸ Nat.dvd_gcd (dvd_refl 3) h3d
      omega)
  have hD_val7 : ∀ d ∈ D, d.factorization 7 = 0 := by
    intro d hd
    exact Nat.factorization_eq_zero_of_not_dvd (fun h7d => by
      have hg : Nat.gcd 7 d = 1 := hD_cop7 d hd
      have h71 : 7 ∣ 1 := hg ▸ Nat.dvd_gcd (dvd_refl 7) h7d
      omega)
  have hjkd_dvd_x : ∀ t ∈ (J ×ˢ K) ×ˢ D, 3 ^ t.1.1 * 7 ^ t.1.2 * t.2 ∣ x := by
    intro t ht
    rw [Finset.mem_product, Finset.mem_product] at ht
    have hj : t.1.1 < 5 := Finset.mem_range.mp ht.1.1
    have hk : t.1.2 < 2 := Finset.mem_range.mp ht.1.2
    have h3j : 3 ^ t.1.1 ∣ 81 := by
      have : 3 ^ t.1.1 ∣ 3 ^ 4 := Nat.pow_dvd_pow 3 (by omega)
      simpa using this
    have h7k : 7 ^ t.1.2 ∣ 7 := by
      have : 7 ^ t.1.2 ∣ 7 ^ 1 := Nat.pow_dvd_pow 7 (by omega)
      simpa using this
    exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul h3j h7k) (hD_dvd_P t.2 ht.2)) h81_7P_dvd
  let f : (ℕ × ℕ) × ℕ → ℕ := fun t => x / (3 ^ t.1.1 * 7 ^ t.1.2 * t.2)
  have hf_mem : ∀ t ∈ (J ×ˢ K) ×ˢ D, f t ∈ x.divisors := by
    intro t ht
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hjkd_dvd_x t ht), hx0⟩
  have hf_inj : Set.InjOn f ↑((J ×ˢ K) ×ˢ D) := by
    intro a ha b hb hab
    have ha' : a ∈ (J ×ˢ K) ×ˢ D := ha
    have hb' : b ∈ (J ×ˢ K) ×ˢ D := hb
    have hda : 3 ^ a.1.1 * 7 ^ a.1.2 * a.2 ∣ x := hjkd_dvd_x a ha'
    have hdb : 3 ^ b.1.1 * 7 ^ b.1.2 * b.2 ∣ x := hjkd_dvd_x b hb'
    have hfa_ne : f a ≠ 0 := by
      intro h0
      have := Nat.mul_div_cancel' hda
      dsimp [f] at h0
      rw [h0, mul_zero] at this
      exact hx0 this.symm
    have hmul_eq : 3 ^ a.1.1 * 7 ^ a.1.2 * a.2 = 3 ^ b.1.1 * 7 ^ b.1.2 * b.2 := by
      have h1 : (3 ^ a.1.1 * 7 ^ a.1.2 * a.2) * f a = x := Nat.mul_div_cancel' hda
      have h2 : (3 ^ b.1.1 * 7 ^ b.1.2 * b.2) * f b = x := Nat.mul_div_cancel' hdb
      rw [← hab] at h2
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hfa_ne) (h1.trans h2.symm)
    have haD : a.2 ∈ D := (Finset.mem_product.mp ha').2
    have hbD : b.2 ∈ D := (Finset.mem_product.mp hb').2
    have hval3 : ∀ (j k d : ℕ), d ∈ D → (3 ^ j * 7 ^ k * d).factorization 3 = j := by
      intro j k d hd
      rw [Nat.factorization_mul (by positivity) (hD_pos d hd).ne',
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        h3prime.factorization_pow, Finsupp.single_eq_same,
        h7prime.factorization_pow, Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 7),
        hD_val3 d hd, add_zero, add_zero]
    have hval7 : ∀ (j k d : ℕ), d ∈ D → (3 ^ j * 7 ^ k * d).factorization 7 = k := by
      intro j k d hd
      rw [Nat.factorization_mul (by positivity) (hD_pos d hd).ne',
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply,
        h3prime.factorization_pow, Finsupp.single_eq_of_ne (by decide : (7 : ℕ) ≠ 3),
        h7prime.factorization_pow, Finsupp.single_eq_same,
        hD_val7 d hd, zero_add, add_zero]
    have hj_eq : a.1.1 = b.1.1 := by
      rw [← hval3 a.1.1 a.1.2 a.2 haD, ← hval3 b.1.1 b.1.2 b.2 hbD, hmul_eq]
    have hk_eq : a.1.2 = b.1.2 := by
      rw [← hval7 a.1.1 a.1.2 a.2 haD, ← hval7 b.1.1 b.1.2 b.2 hbD, hmul_eq]
    have hd_eq : a.2 = b.2 := by
      rw [hj_eq, hk_eq] at hmul_eq
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ b.1.1 * 7 ^ b.1.2) hmul_eq
    exact Prod.ext (Prod.ext hj_eq hk_eq) hd_eq
  have hsub : ((J ×ˢ K) ×ˢ D).image f ⊆ x.divisors := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hm
    exact hf_mem t ht
  have hsum_le : ∑ m ∈ ((J ×ˢ K) ×ˢ D).image f, (m : ℝ) ≤ ∑ m ∈ x.divisors, (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
  have hsum_img :
      ∑ m ∈ ((J ×ˢ K) ×ˢ D).image f, (m : ℝ) =
        (x : ℝ) * (∑ j ∈ J, (1 : ℝ) / (3 : ℝ) ^ j) *
          (∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k) * (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
    rw [Finset.sum_image hf_inj, Finset.sum_product, Finset.sum_product]
    have hinner : ∀ j ∈ J, ∀ k ∈ K, ∀ d ∈ D,
        ((f ((j, k), d) : ℕ) : ℝ) =
          (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k) * ((1 : ℝ) / (d : ℝ)) := by
      intro j hj k hk d hd
      have hdvd : 3 ^ j * 7 ^ k * d ∣ x :=
        hjkd_dvd_x ((j, k), d) (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hj, hk⟩, hd⟩)
      have hne : ((3 ^ j * 7 ^ k * d : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (mul_pos (mul_pos (by positivity : 0 < 3 ^ j) (by positivity : 0 < 7 ^ k))
          (hD_pos d hd)).ne'
      dsimp [f]
      rw [Nat.cast_div hdvd hne]
      push_cast
      ring
    calc
      ∑ j ∈ J, ∑ k ∈ K, ∑ d ∈ D, ((f ((j, k), d) : ℕ) : ℝ)
          = ∑ j ∈ J, ∑ k ∈ K, ∑ d ∈ D,
              (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k) * ((1 : ℝ) / (d : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j hj
            apply Finset.sum_congr rfl
            intro k hk
            exact Finset.sum_congr rfl (fun d hd => hinner j hj k hk d hd)
      _ = ∑ j ∈ J, ∑ k ∈ K,
            ((x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k)) *
              (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro k _
            rw [← Finset.mul_sum]
      _ = ∑ j ∈ J, (∑ k ∈ K, (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k)) *
            (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [← Finset.sum_mul]
      _ = (∑ j ∈ J, ∑ k ∈ K, (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k)) *
            (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
            rw [← Finset.sum_mul]
      _ = (x : ℝ) * (∑ j ∈ J, (1 : ℝ) / (3 : ℝ) ^ j) *
            (∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k) * (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
            congr 1
            calc
              ∑ j ∈ J, ∑ k ∈ K, (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j) * ((1 : ℝ) / (7 : ℝ) ^ k)
                  = ∑ j ∈ J, ((x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j)) *
                      (∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k) := by
                    apply Finset.sum_congr rfl
                    intro j _
                    rw [← Finset.mul_sum]
              _ = (∑ j ∈ J, (x : ℝ) * ((1 : ℝ) / (3 : ℝ) ^ j)) *
                    (∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k) := by
                    rw [← Finset.sum_mul]
              _ = (x : ℝ) * (∑ j ∈ J, (1 : ℝ) / (3 : ℝ) ^ j) *
                    (∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k) := by
                    rw [← Finset.mul_sum]
  have hJ_sum : ∑ j ∈ J, (1 : ℝ) / (3 : ℝ) ^ j = 121 / 81 := by
    simp [J, Finset.sum_range_succ]
    norm_num
  have hK_sum : ∑ k ∈ K, (1 : ℝ) / (7 : ℝ) ^ k = 8 / 7 := by
    simp [K, Finset.sum_range_succ]
    norm_num
  have hD_sum : (46 : ℝ) / 39 ≤ ∑ d ∈ D, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.sum_insert h1_notMem_S, Nat.cast_one, div_one]
    linarith
  have hx_cast_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
  have hdiv_gt : 2 * (x : ℝ) < ∑ m ∈ x.divisors, (m : ℝ) := by
    have hprod :
        (x : ℝ) * (121 / 81) * (8 / 7) * (46 / 39) ≤ ∑ m ∈ x.divisors, (m : ℝ) := by
      calc
        (x : ℝ) * (121 / 81) * (8 / 7) * (46 / 39)
            ≤ (x : ℝ) * (121 / 81) * (8 / 7) * (∑ d ∈ D, (1 : ℝ) / (d : ℝ)) := by
              have hfac : (0 : ℝ) ≤ (x : ℝ) * (121 / 81) * (8 / 7) := by positivity
              exact mul_le_mul_of_nonneg_left hD_sum hfac
        _ = ∑ m ∈ ((J ×ˢ K) ×ˢ D).image f, (m : ℝ) := by rw [hsum_img, hJ_sum, hK_sum]
        _ ≤ ∑ m ∈ x.divisors, (m : ℝ) := hsum_le
    nlinarith
  have hdiv_lt : ∑ m ∈ x.divisors, m < 2 * x := by
    have hsplit : ∑ m ∈ x.divisors, m = (∑ m ∈ x.properDivisors, m) + x := by
      rw [← Nat.insert_self_properDivisors hx0, Finset.sum_insert Nat.self_notMem_properDivisors]
      omega
    have hdef_lt : ∑ m ∈ x.properDivisors, m < x := hx_def
    omega
  have hdiv_lt_real : ∑ m ∈ x.divisors, (m : ℝ) < 2 * (x : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hdiv_lt
  linarith

private theorem val3_19_seven_impossible
    (n : ℕ) (hn : n < 10 ^ 21) (hodd : Odd n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (h7 : 7 ∣ n) (h19 : n.factorization 3 = 19) :
    False := by
  have hnpos : 0 < n := hodd.pos
  have hn0 : n ≠ 0 := hnpos.ne'
  have h3prime : Nat.Prime 3 := by decide
  have h7prime : Nat.Prime 7 := by decide
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h3prime, h3, hn0⟩
  have h7mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h7prime, h7, hn0⟩
  have h7mem' : 7 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h7mem⟩
  let S : Finset ℕ := (n.primeFactors.erase 3).erase 7
  have hScard : S.card = 7 := by
    rw [Finset.card_erase_of_mem h7mem', Finset.card_erase_of_mem h3mem, hcard]
  have hS_ne7 : ∀ p ∈ S, p ≠ 7 := fun p hp => Finset.ne_of_mem_erase hp
  have hS_ne3 : ∀ p ∈ S, p ≠ 3 := fun p hp => Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hS_dvd : ∀ p ∈ S, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  let P : ℕ := ∏ p ∈ S, p
  have hP_dvd : P ∣ n := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ n) → (∏ p ∈ T, p) ∣ n := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha' := hT a (Finset.mem_insert_self a s)
        have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ n := fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right (fun p hp =>
            (Nat.coprime_primes ha'.1 (hs' p hp).1).mpr (fun h => ha (h ▸ hp)))
        exact hcop.mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')
    exact haux S (fun p hp => ⟨hS_prime p hp, hS_dvd p hp⟩)
  have h319_dvd : 3 ^ 19 ∣ n := h19 ▸ Nat.ordProj_dvd n 3
  have hcop37 : Nat.Coprime (3 ^ 19) 7 := Nat.Coprime.pow_left 19 (by decide)
  have h319_7_dvd : 3 ^ 19 * 7 ∣ n := hcop37.mul_dvd_of_dvd_of_dvd h319_dvd h7
  have hcop3P : Nat.Coprime (3 ^ 19) P := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes h3prime (hS_prime p hp)).mpr (hS_ne3 p hp).symm)
  have hcop7P : Nat.Coprime 7 P :=
    Nat.Coprime.prod_right (fun p hp =>
      (Nat.coprime_primes h7prime (hS_prime p hp)).mpr (hS_ne7 p hp).symm)
  have h319_7P_dvd : 3 ^ 19 * 7 * P ∣ n :=
    (hcop3P.mul_left hcop7P).mul_dvd_of_dvd_of_dvd h319_7_dvd hP_dvd
  have hP_lt : P < 39 ^ 7 := prod_lt_39_pow_7 hn hnpos h319_7P_dvd
  have hsum_inv : (7 : ℝ) / 39 ≤ ∑ p ∈ S, (1 : ℝ) / (p : ℝ) :=
    amgm_seven_inv_sum S hScard (fun p hp => (hS_prime p hp).pos) hP_lt
  let x : ℕ := n / 3
  have h3x : 3 * x = n := Nat.mul_div_cancel' h3
  have hx_pos : 0 < x := Nat.pos_of_mul_pos_left (h3x.symm ▸ hnpos)
  have hx_lt : x < n := by
    have : x < 3 * x := lt_mul_of_one_lt_left hx_pos (by decide : 1 < 3)
    exact h3x ▸ this
  have hx_dvd_n : x ∣ n := ⟨3, by rw [mul_comm]; exact h3x.symm⟩
  have hx_def : x.Deficient := hdef x (Nat.mem_properDivisors.mpr ⟨hx_dvd_n, hx_lt⟩)
  have h81_7P_dvd : 81 * 7 * P ∣ x := by
    have h35 : 3 ^ 5 ∣ 3 ^ 19 := Nat.pow_dvd_pow 3 (by decide)
    have hmul : 3 * (81 * 7 * P) ∣ n := by
      have h1 : 3 * (81 * 7 * P) = 3 ^ 5 * 7 * P := by ring
      rw [h1]
      exact dvd_trans (Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right h35 7) P) h319_7P_dvd
    rw [← h3x] at hmul
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hmul
  exact divisor_sum_contradiction x S hx_pos hx_def hS_prime hS_ne3 hS_ne7 h81_7P_dvd hsum_inv

end Erdos470Val3Eq19Seven

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1.H2 := by
  intro n hn hodd _hab hdef h3 hcard _h5 h7 h19
  exact False.elim (Erdos470Val3Eq19Seven.val3_19_seven_impossible n hn hodd hdef h3 hcard h7 h19)
