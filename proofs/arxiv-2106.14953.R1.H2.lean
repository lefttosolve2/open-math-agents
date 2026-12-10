import OMAReductions.R_arxiv_2106_14953_R1
import Mathlib

/-!
# Powerfree sums of proper divisors for every exponent at least four

This proves Theorem 1.2 of Paul Pollack and Akash Singha Roy,
*Powerfree sums of proper divisors* (arXiv:2106.14953), in the original density convention.
For bounded primes, almost all divisor sums are divisible by any specified modulus.
For growing primes we use a sieve in prime-power progressions and count the complementary
factor of a squarefree unitary divisor. Once the exceptional density is prescribed, all
scale ratios and the cutoff for the square part can be fixed.
The two smaller exponents form a separate hypothesis of the public reduction.

The progression-divergence and second-moment arguments adapt the Apache-2.0 OMA
proofs `mo-198866` (@kent234535) and `oeis-a065255` (@Dugongue). The upper-bound
Brun–Hooley sieve comes from the Erdős 675 proof (@ppleskov, with the source credits
to @dk8827 and @LordMike). The factorial estimate for the prime logarithm sum comes
from the Erdős 1141 Mertens proof (@Vigants). The source blobs are recorded below.
-/

section
open Finset
namespace PowerfreeAliquot

private def num (S : Finset ℕ) := ∏ p ∈ S, (p+1)
private def den (S : Finset ℕ) := ∏ p ∈ S, p

private theorem small {S T : Finset ℕ} (hS : S ⊆ {2,3}) (hT : T ⊆ {2,3})
    (h : num S * den T = num T * den S) : S = T := by
  have hsmall : ∀ s ∈ ({2,3} : Finset ℕ).powerset,
      ∀ t ∈ ({2,3} : Finset ℕ).powerset, num s * den t = num t * den s → s = t := by decide
  exact hsmall _ (mem_powerset.mpr hS) _ (mem_powerset.mpr hT) h

private theorem max_mem (S T : Finset ℕ) {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hSp : ∀ q ∈ S, q.Prime ∧ q ≤ p) (hTp : ∀ q ∈ T, q.Prime)
    (hpS : p ∈ S) (h : num S * den T = num T * den S) : p ∈ T := by
  have hpn : ¬ p ∣ num S := by
    intro hd
    obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp hd
    obtain ⟨hqP,hqp⟩ := hSp q hq
    obtain ⟨c,hc⟩ := hpq
    have hc1 : c = 1 := by
      rcases c with _ | c
      · simp at hc
      · cases c with
        | zero => rfl
        | succ c => nlinarith [Nat.zero_le c]
    rw [hc1,mul_one] at hc
    rcases hqP.eq_two_or_odd with hq2 | hqo <;> rcases hp.eq_two_or_odd with hp2 | hpo <;> omega
  have hd : p ∣ den S := Finset.dvd_prod_of_mem _ hpS
  have he : p ∣ num S * den T := h ▸ dvd_mul_of_dvd_right hd _
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp ((hp.dvd_mul.mp he).resolve_left hpn)
  have hqp : q = p := ((hTp q hq).eq_one_or_self_of_dvd _ hpq).resolve_left hp.ne_one |>.symm
  simpa [← hqp] using hq

private theorem factors_unique (S T : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hT : ∀ q ∈ T, q.Prime) (h : num S * den T = num T * den S) : S = T := by
  classical
  by_cases hu : (S ∪ T).Nonempty
  · let p := (S ∪ T).max' hu
    have hmem : p ∈ S ∨ p ∈ T := Finset.mem_union.mp (Finset.max'_mem _ hu)
    have hmaxS : ∀ q ∈ S, q ≤ p := fun q hq => Finset.le_max' _ _ (Finset.mem_union_left T hq)
    have hmaxT : ∀ q ∈ T, q ≤ p := fun q hq => Finset.le_max' _ _ (Finset.mem_union_right S hq)
    by_cases h3 : 3 < p
    · have hp : p.Prime := hmem.elim (hS p) (hT p)
      have hm : p ∈ S ∧ p ∈ T := by
        rcases hmem with hs | ht
        · exact ⟨hs, max_mem S T hp h3 (fun q hq => ⟨hS q hq,hmaxS q hq⟩) hT hs h⟩
        · exact ⟨max_mem T S hp h3 (fun q hq => ⟨hT q hq,hmaxT q hq⟩) hS ht h.symm,ht⟩
      have hd (U : Finset ℕ) (hm : p ∈ U) : den U = p * den (U.erase p) := by
        exact (Finset.mul_prod_erase U _ hm).symm
      have hn (U : Finset ℕ) (hm : p ∈ U) : num U = (p+1) * num (U.erase p) := by
        exact (Finset.mul_prod_erase U _ hm).symm
      rw [hd S hm.1, hd T hm.2, hn S hm.1, hn T hm.2] at h
      have he : num (S.erase p) * den (T.erase p) = num (T.erase p) * den (S.erase p) := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < (p+1)*p from Nat.mul_pos (by omega) (by omega))
        convert h using 1 <;> ring
      have heq := factors_unique (S.erase p) (T.erase p)
        (fun q hq => hS q (mem_of_mem_erase hq)) (fun q hq => hT q (mem_of_mem_erase hq)) he
      simpa [hm.1,hm.2] using congrArg (insert p) heq
    · apply small _ _ h
      all_goals
        intro q hq
        first | have h1 := (hS q hq).two_le; have h2 := hmaxS q hq
              | have h1 := (hT q hq).two_le; have h2 := hmaxT q hq
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
  · have he : S = ∅ ∧ T = ∅ := by simpa using Finset.not_nonempty_iff_eq_empty.mp hu
    exact he.1.trans he.2.symm
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hm.1

private def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

private theorem sigma_eq_num {n : ℕ} (hn : Squarefree n) : sigma n = num n.primeFactors := by
  rw [sigma, Nat.sum_divisors hn.ne_zero, num]
  apply Finset.prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hn (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]
  simp [Finset.sum_range_succ, Nat.add_comm]

theorem squarefree_ratio_unique {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (h : sigma a * b = sigma b * a) : a = b := by
  have hd (n : ℕ) (hn : Squarefree n) : den n.primeFactors = n := Nat.prod_primeFactors_of_squarefree hn
  have he := factors_unique a.primeFactors b.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (by simpa only [← sigma_eq_num ha, ← sigma_eq_num hb, hd a ha, hd b hb] using h)
  simpa only [hd a ha, hd b hb] using congrArg den he

private theorem modEq_of_aliquot_dvd {a b d : ℕ} (hab : a.Coprime b)
    (hd : d ∣ OMA.S_arxiv_2106_14953.s (a*b)) : sigma a * sigma b ≡ a*b [MOD d] := by
  change (∑ i ∈ a.divisors, i) * (∑ i ∈ b.divisors, i) ≡ a*b [MOD d]
  rw [← hab.sum_divisors_mul, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  simpa only [OMA.S_arxiv_2106_14953.s, zero_add] using
    (Nat.modEq_zero_iff_dvd.mpr hd).add_right (a*b)

/-- For a fixed complementary factor, small cross products turn the divisibility
condition on actual aliquot sums into exact equality of squarefree factors. -/
theorem unique_factor_of_aliquot_dvd {a c b d : ℕ} (ha : Squarefree a) (hc : Squarefree c)
    (hab : a.Coprime b) (hcb : c.Coprime b) (hunit : d.Coprime (sigma b))
    (had : d ∣ OMA.S_arxiv_2106_14953.s (a*b)) (hcd : d ∣ OMA.S_arxiv_2106_14953.s (c*b))
    (hac : sigma a * c < d) (hca : sigma c * a < d) : a = c := by
  have h₁ := (modEq_of_aliquot_dvd hab had).mul_right c
  have h₂ := (modEq_of_aliquot_dvd hcb hcd).mul_right a
  have h₃ : (sigma a * c) * sigma b ≡ (sigma c * a) * sigma b [MOD d] := by
    calc
      _ ≡ (a*b)*c [MOD d] := by simpa only [mul_right_comm (sigma a) c] using h₁
      _ = (c*b)*a := by ring
      _ ≡ _ [MOD d] := by simpa only [mul_right_comm (sigma c) a] using h₂.symm
  exact squarefree_ratio_unique ha hc ((Nat.ModEq.cancel_right_of_coprime hunit h₃).eq_of_lt_of_lt hac hca)

open OMA.S_arxiv_2106_14953

private theorem aliquot_mul_prime {m p : ℕ} (hp : p.Prime) (hmp : m.Coprime p) :
    s (m*p) = s m * p + sigma m := by
  have hs (n : ℕ) : sigma n = s n + n := Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hf : sigma (m*p) = sigma m * (1+p) := by
    rw [sigma, hmp.sum_divisors_mul, hp.divisors, Finset.sum_pair hp.one_lt.ne]
    rfl
  rw [hs (m*p),hs m] at hf
  rw [hs m]
  nlinarith only [hf]

/-- When the coefficient of the largest prime is a nonunit, its common
factor with the modulus must already divide the complementary factor. -/
theorem gcd_dvd_complement {m p d : ℕ} (hp : p.Prime) (hmp : m.Coprime p)
    (h : d ∣ s (m*p)) : d.gcd (s m) ∣ m := by
  have hs : d.gcd (s m) ∣ s m := Nat.gcd_dvd_right _ _
  have hd := (Nat.gcd_dvd_left d (s m)).trans h
  rw [aliquot_mul_prime hp hmp] at hd
  have hd' := (Nat.dvd_add_iff_right (Dvd.dvd.mul_right hs p)).mpr hd
  change d.gcd (s m) ∣ sigma m at hd'
  have he : sigma m = s m + m := Nat.sum_divisors_eq_sum_properDivisors_add_self
  rw [he] at hd'
  exact (Nat.dvd_add_iff_right hs).mpr hd'

theorem prime_fibre_modEq {m p q d : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : q.Prime)
    (hmp : m.Coprime p) (hmq : m.Coprime q) (h1 : d ∣ s (m*p)) (h2 : d ∣ s (m*q)) :
    p ≡ q [MOD d / d.gcd (s m)] := by
  have h := (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr h2).symm
  rw [aliquot_mul_prime hp hmp,aliquot_mul_prime hq hmq] at h
  exact (h.add_right_cancel' (sigma m)).cancel_left_div_gcd hd

end PowerfreeAliquot
end

section
/-!
Alaoglu–Erdős fixed-modulus divisor-sum divisibility for the Pollack–Singha Roy argument.
The finite-prime and second-moment lemmas are adapted from the Apache-2.0 Open Math Agents
proofs `mo-198866` and `oeis-a065255` at 005535de84a661cf5b114c7877e5cf4eb3c07058.
-/
namespace PowerfreeLocal
open Finset Filter Topology

private theorem not_summable_inv_primes_eq {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0) := by
  intro hf
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0
  rcases ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound hb with ⟨C₀, hC₀⟩
  have hφpos : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (q.totient : ℝ)⁻¹ / 2
  have hε : 0 < ε := by positivity
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hf.hasSum.tendsto_sum_nat ε hε
  let N := max N0 2
  have htail_lt : ∑' k : ℕ, f (k + N) < ε := by
    have hsplit := hf.sum_add_tsum_nat_add N
    have hdist := hN0 N (le_max_left N0 2)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let np_base : ℕ → ℝ :=
    fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / n
  have hnp_base_sum : Summable np_base :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div b
  let C_np : ℝ := ∑' n, np_base n
  let C_head : ℝ :=
    ∑ n ∈ Finset.range N, (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / n
  have hbound : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      (q.totient : ℝ)⁻¹ / δ - C₀ ≤ C_head + C_np + (1 / δ) * ε := by
    intro δ hδ0 hδ1
    let x : ℝ := 1 + δ
    have hx : x ∈ Set.Ioc 1 2 := ⟨by linarith, by linarith⟩
    have hlower := hC₀ hx
    have hx1 : (x - 1) = δ := by ring
    rw [hx1] at hlower
    have hsum_all :
        Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) ^ x) := by
      apply LSeries.summable_real_of_abscissaOfAbsConv_lt
      refine lt_of_le_of_lt (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one b) ?_
      change ((1 : ℝ) : EReal) < (x : EReal)
      exact EReal.coe_lt_coe_iff.mpr hx.1
    let pr : ℕ → ℝ :=
      fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) / (n : ℝ) ^ x
    let np : ℕ → ℝ :=
      fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) / (n : ℝ) ^ x
    have hsum_pr : Summable pr := by
      refine Summable.of_nonneg_of_le (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        positivity) (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        by_cases hn : n.Prime
        · simp [pr, hn]
        · simp only [pr, hn, ↓reduceIte, zero_div]
          positivity) hsum_all
    have hsum_np : Summable np := by
      refine Summable.of_nonneg_of_le (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        positivity) (fun n => by
        have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
        by_cases hn : n.Prime
        · simp only [np, hn, ↓reduceIte, zero_div]
          positivity
        · simp [np, hn]) hsum_all
    have hsplit_all :
        ∑' n, ArithmeticFunction.vonMangoldt.residueClass b n / (n : ℝ) ^ x =
          (∑' n, pr n) + (∑' n, np n) := by
      rw [← hsum_pr.tsum_add hsum_np]
      congr 1
      ext n
      by_cases hn : n.Prime <;> simp [pr, np, hn]
    have hnp_le : ∑' n, np n ≤ C_np := by
      refine hsum_np.tsum_le_tsum (fun n => ?_) hnp_base_sum
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [np, np_base]
      · have hnonneg : 0 ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass b n) := by
          have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
          split_ifs <;> linarith
        have hrpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
        exact div_le_div_of_nonneg_left hnonneg (by positivity) hrpow
    have hpr_split := (hsum_pr.sum_add_tsum_nat_add N).symm
    have hhead_le : ∑ n ∈ Finset.range N, pr n ≤ C_head := by
      refine Finset.sum_le_sum fun n _ => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [pr]
      · have hnonneg : 0 ≤ (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass b n else 0) := by
          have := ArithmeticFunction.vonMangoldt.residueClass_nonneg b n
          split_ifs <;> linarith
        have hrpow : (n : ℝ) ≤ (n : ℝ) ^ x := by
          simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
        exact div_le_div_of_nonneg_left hnonneg (by positivity) hrpow
    have htail_le : ∑' k, pr (k + N) ≤ (1 / δ) * ε := by
      have hsum_fN : Summable (fun k : ℕ => f (k + N)) :=
        hf.comp_injective (add_left_injective N)
      have hsum_prN : Summable (fun k : ℕ => pr (k + N)) :=
        hsum_pr.comp_injective (add_left_injective N)
      have hterm : ∀ k : ℕ, pr (k + N) ≤ (1 / δ) * f (k + N) := by
        intro k
        set n := k + N
        have hn_pos : 0 < n := by omega
        by_cases hcond : n.Prime ∧ (n : ZMod q) = b
        · have hres : ArithmeticFunction.vonMangoldt.residueClass b n = Real.log n := by
            dsimp [ArithmeticFunction.vonMangoldt.residueClass]
            rw [Set.indicator_of_mem (show n ∈ {m : ℕ | (m : ZMod q) = b} from hcond.2),
              ArithmeticFunction.vonMangoldt_apply_prime hcond.1]
          have hlog_bd : δ * Real.log n ≤ (n : ℝ) ^ δ := by
            have hn_ge1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
            have hrpow_pos : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn_ge1 δ
            have hlog := Real.log_le_sub_one_of_pos hrpow_pos
            rw [Real.log_rpow hn_ge1] at hlog
            linarith
          have hlog_div : Real.log n ≤ (n : ℝ) ^ δ / δ := (le_div_iff₀ hδ0).mpr (by linarith)
          have hrpow_x : (n : ℝ) ^ x = (n : ℝ) * (n : ℝ) ^ δ := by
            have hn_ge1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
            simpa [x, Real.rpow_one] using Real.rpow_add hn_ge1 1 δ
          simp only [pr, f, hcond.1, hcond, ↓reduceIte, and_self, hres, hrpow_x]
          have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
          have hrpow0 : 0 < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hn0 δ
          calc
            Real.log ↑n / (↑n * ↑n ^ δ) ≤ ((↑n ^ δ / δ) / (↑n * ↑n ^ δ)) :=
              div_le_div_of_nonneg_right hlog_div (by positivity)
            _ = 1 / δ * (1 / ↑n) := by field_simp
        · have hpr0 : pr n = 0 := by
            by_cases hp : n.Prime
            · have hb_ne : (n : ZMod q) ≠ b := fun h => hcond ⟨hp, h⟩
              dsimp [pr, ArithmeticFunction.vonMangoldt.residueClass]
              rw [if_pos hp, Set.indicator_of_notMem (show n ∉ {m : ℕ | (m : ZMod q) = b} from hb_ne),
                zero_div]
            · simp [pr, hp]
          rw [hpr0]
          have : 0 ≤ f n := by
            dsimp [f]
            by_cases hfn : n.Prime ∧ (n : ZMod q) = b
            · rw [if_pos hfn]; positivity
            · rw [if_neg hfn]
          positivity
      calc
        ∑' k, pr (k + N) ≤ ∑' k, (1 / δ) * f (k + N) :=
          hsum_prN.tsum_le_tsum hterm (hsum_fN.const_smul (1 / δ))
        _ = (1 / δ) * ∑' k, f (k + N) := tsum_mul_left
        _ ≤ (1 / δ) * ε := by exact mul_le_mul_of_nonneg_left htail_lt.le (by positivity)
    linarith
  let M : ℝ := max (C₀ + C_head + C_np) 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 ((q.totient : ℝ)⁻¹ / (4 * M))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ (q.totient : ℝ)⁻¹ / (4 * M) := min_le_right _ _
  have hineq := hbound hδ0 hδ1
  have hmain_ineq : (q.totient : ℝ)⁻¹ / (2 * δ) ≤ M := by
    have : (q.totient : ℝ)⁻¹ / δ - (1 / δ) * ε = (q.totient : ℝ)⁻¹ / (2 * δ) := by
      dsimp [ε]
      ring
    have hCM : C₀ + C_head + C_np ≤ M := le_max_left _ _
    linarith
  rw [div_le_iff₀ (by positivity)] at hmain_ineq
  have hδM : δ * M ≤ (q.totient : ℝ)⁻¹ / 4 := by
    calc
      δ * M ≤ ((q.totient : ℝ)⁻¹ / (4 * M)) * M := mul_le_mul_of_nonneg_right hδ2 hM.le
      _ = (q.totient : ℝ)⁻¹ / 4 := by field_simp
  have hmul_comm : M * (2 * δ) = 2 * (δ * M) := by ring
  have hφinv : (0 : ℝ) < (q.totient : ℝ)⁻¹ := inv_pos.mpr hφpos
  linarith

private theorem exists_finset_primes_sum_gt {q : ℕ} [NeZero q] {b : ZMod q} (hb : IsUnit b)
    (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ZMod q) = b) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  by_contra hno
  push Not at hno
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = b then (1 : ℝ) / n else 0
  have hsum : Summable f := by
    refine summable_of_sum_range_le (c := B)
      (fun n => by dsimp [f]; split_ifs <;> positivity) fun N => ?_
    let S : Finset ℕ := (Finset.range N).filter (fun (p : ℕ) => p.Prime ∧ (p : ZMod q) = b)
    have hS : ∀ p ∈ S, p.Prime ∧ (p : ZMod q) = b := fun p hp => (Finset.mem_filter.mp hp).2
    have hle := hno S hS
    have hsum_eq : ∑ n ∈ Finset.range N, f n = ∑ p ∈ S, (1 : ℝ) / p := by
      dsimp [f, S]
      rw [← Finset.sum_filter]
    linarith
  exact not_summable_inv_primes_eq hb hsum

/-- Indicator of `p` dividing `m` exactly once. -/
noncomputable def e (p m : ℕ) : ℝ := if p ∣ m ∧ ¬ p ^ 2 ∣ m then 1 else 0

lemma sum_dvd (x d : ℕ) :
    ∑ m ∈ Ioc 0 x, (if d ∣ m then (1 : ℝ) else 0) = ((x / d : ℕ) : ℝ) := by
  rw [Finset.sum_boole, Nat.Ioc_filter_dvd_card_eq_div]

lemma cast_div_ge (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d - 1 ≤ ((x / d : ℕ) : ℝ) := by
  have h : x < d * (x / d + 1) := Nat.lt_mul_div_succ x hd
  have h' : (x : ℝ) < d * (((x / d : ℕ) : ℝ) + 1) := by exact_mod_cast h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sub_le_iff_le_add, div_le_iff₀ hd']
  linarith

lemma first_moment (x p : ℕ) (hp : 0 < p) :
    (x : ℝ) / p - 1 - (x : ℝ) / (p : ℝ) ^ 2 ≤ ∑ m ∈ Ioc 0 x, e p m := by
  have h : ∀ m, (if p ∣ m then (1 : ℝ) else 0) - (if p ^ 2 ∣ m then (1 : ℝ) else 0) ≤ e p m := by
    intro m
    unfold e
    by_cases h1 : p ∣ m <;> by_cases h2 : p ^ 2 ∣ m <;> simp [h1, h2]
  have h1 := cast_div_ge x p hp
  have h2 : ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) ^ 2 := by
    have h3 : ((x / p ^ 2 : ℕ) : ℝ) ≤ (x : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
    push_cast at h3
    exact h3
  calc (x : ℝ) / p - 1 - (x : ℝ) / (p : ℝ) ^ 2
      ≤ ((x / p : ℕ) : ℝ) - ((x / p ^ 2 : ℕ) : ℝ) := by linarith
    _ = ∑ m ∈ Ioc 0 x,
          ((if p ∣ m then (1 : ℝ) else 0) - (if p ^ 2 ∣ m then (1 : ℝ) else 0)) := by
        rw [Finset.sum_sub_distrib, sum_dvd, sum_dvd]
    _ ≤ ∑ m ∈ Ioc 0 x, e p m := Finset.sum_le_sum fun m _ => h m

lemma second_moment (x p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ m ∈ Ioc 0 x, e p m * e q m ≤
      (x : ℝ) / ((p : ℝ) * q) + (if p = q then (x : ℝ) / p else 0) := by
  by_cases hpq : p = q
  · subst hpq
    rw [if_pos rfl]
    have h : ∀ m, e p m * e p m ≤ (if p ∣ m then (1 : ℝ) else 0) := by
      intro m; unfold e
      by_cases h1 : p ∣ m <;> by_cases h2 : p ^ 2 ∣ m <;> simp [h1, h2]
    calc ∑ m ∈ Ioc 0 x, e p m * e p m
        ≤ ∑ m ∈ Ioc 0 x, (if p ∣ m then (1 : ℝ) else 0) := Finset.sum_le_sum fun m _ => h m
      _ = ((x / p : ℕ) : ℝ) := sum_dvd x p
      _ ≤ (x : ℝ) / p := Nat.cast_div_le
      _ ≤ (x : ℝ) / ((p : ℝ) * p) + (x : ℝ) / p := le_add_of_nonneg_left (by positivity)
  · rw [if_neg hpq, add_zero]
    have hco : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have h : ∀ m, e p m * e q m ≤ (if p * q ∣ m then (1 : ℝ) else 0) := by
      intro m; unfold e
      by_cases h1 : p ∣ m
      · by_cases h2 : q ∣ m
        · rw [if_pos (hco.mul_dvd_of_dvd_of_dvd h1 h2)]
          split_ifs <;> norm_num
        · rw [if_neg (fun h : q ∣ m ∧ ¬ q ^ 2 ∣ m => h2 h.1), mul_zero]; split_ifs <;> norm_num
      · rw [if_neg (fun h : p ∣ m ∧ ¬ p ^ 2 ∣ m => h1 h.1), zero_mul]; split_ifs <;> norm_num
    calc ∑ m ∈ Ioc 0 x, e p m * e q m
        ≤ ∑ m ∈ Ioc 0 x, (if p * q ∣ m then (1 : ℝ) else 0) := Finset.sum_le_sum fun m _ => h m
      _ = ((x / (p * q) : ℕ) : ℝ) := sum_dvd x (p * q)
      _ ≤ (x : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
      _ = (x : ℝ) / ((p : ℝ) * q) := by push_cast; rfl

theorem sieve (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (x : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∑ p ∈ S, 1 / (p : ℝ) ^ 2 ≤ C) (hA : 1 ≤ ∑ p ∈ S, 1 / (p : ℝ)) :
    (((Ioc 0 x).filter fun m => ¬ ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m).card : ℝ) *
        ∑ p ∈ S, 1 / (p : ℝ)
      ≤ x * (1 + 2 * C) + 2 * S.card * ∑ p ∈ S, 1 / (p : ℝ) := by
  set A := ∑ p ∈ S, 1 / (p : ℝ) with hAdef
  set B := ∑ p ∈ S, 1 / (p : ℝ) ^ 2 with hBdef
  set G := (Ioc 0 x).filter fun m => ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m with hG
  have hE0 : ∀ m, 0 ≤ ∑ p ∈ S, e p m := fun m =>
    Finset.sum_nonneg fun p _ => by unfold e; split_ifs <;> norm_num
  have hEG : ∀ m ∈ Ioc 0 x, m ∉ G → ∑ p ∈ S, e p m = 0 := by
    intro m hm hmG
    refine Finset.sum_eq_zero fun p hp => ?_
    unfold e
    rw [if_neg]
    intro h
    exact hmG (Finset.mem_filter.mpr ⟨hm, p, hp, h⟩)
  have hM1 : (x : ℝ) * A - S.card - x * B ≤ ∑ m ∈ Ioc 0 x, ∑ p ∈ S, e p m := by
    rw [Finset.sum_comm]
    have h : (x : ℝ) * A - S.card - x * B =
        ∑ p ∈ S, ((x : ℝ) / p - 1 - (x : ℝ) / (p : ℝ) ^ 2) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hAdef, hBdef, Finset.mul_sum,
        Finset.mul_sum]
      simp [div_eq_mul_inv]
    rw [h]
    exact Finset.sum_le_sum fun p hp => first_moment x p (hS p hp).pos
  have hM2 : ∑ m ∈ Ioc 0 x, (∑ p ∈ S, e p m) ^ 2 ≤ x * (A ^ 2 + A) := by
    have h1 : ∀ m, (∑ p ∈ S, e p m) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, e p m * e q m := by
      intro m; rw [sq, Finset.sum_mul_sum]
    have e1 : ∀ p ∈ S,
        ∑ q ∈ S, ((x : ℝ) / ((p : ℝ) * q) + (if p = q then (x : ℝ) / p else 0)) =
          x * (1 / (p : ℝ)) * A + x * (1 / (p : ℝ)) := by
      intro p hp
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, hAdef, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun q _ => by ring
      · ring
    calc ∑ m ∈ Ioc 0 x, (∑ p ∈ S, e p m) ^ 2
        = ∑ p ∈ S, ∑ q ∈ S, ∑ m ∈ Ioc 0 x, e p m * e q m := by
          simp_rw [h1]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ p ∈ S, ∑ q ∈ S,
            ((x : ℝ) / ((p : ℝ) * q) + (if p = q then (x : ℝ) / p else 0)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
            second_moment x p q (hS p hp) (hS q hq)
      _ = x * (A ^ 2 + A) := by
          rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
          ring
  have hCS : (∑ m ∈ Ioc 0 x, ∑ p ∈ S, e p m) ^ 2 ≤ (G.card : ℝ) * (x * (A ^ 2 + A)) := by
    have hsub : G ⊆ Ioc 0 x := Finset.filter_subset _ _
    have h1 : ∑ m ∈ Ioc 0 x, ∑ p ∈ S, e p m = ∑ m ∈ G, ∑ p ∈ S, e p m :=
      (Finset.sum_subset hsub hEG).symm
    have h2 : ∑ m ∈ G, (∑ p ∈ S, e p m) ^ 2 ≤ ∑ m ∈ Ioc 0 x, (∑ p ∈ S, e p m) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => sq_nonneg _
    rw [h1]
    calc (∑ m ∈ G, ∑ p ∈ S, e p m) ^ 2
        ≤ (G.card : ℝ) * ∑ m ∈ G, (∑ p ∈ S, e p m) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (G.card : ℝ) * (x * (A ^ 2 + A)) :=
          mul_le_mul_of_nonneg_left (h2.trans hM2) (Nat.cast_nonneg _)
  have hcard : (((Ioc 0 x).filter fun m => ¬ ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m).card : ℝ) +
      G.card = x := by
    rw [hG, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
    have h : ∀ m ∈ Ioc 0 x,
        ((if ¬ ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m then (1 : ℝ) else 0) +
          (if ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m then (1 : ℝ) else 0)) = 1 := by
      intro m _
      by_cases hm : ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m <;> simp [hm]
    rw [Finset.sum_congr rfl h]
    simp
  have hM10 : 0 ≤ ∑ m ∈ Ioc 0 x, ∑ p ∈ S, e p m := Finset.sum_nonneg fun m _ => hE0 m
  generalize ∑ m ∈ Ioc 0 x, ∑ p ∈ S, e p m = M1 at hM1 hCS hM10
  generalize (((Ioc 0 x).filter fun m => ¬ ∃ p ∈ S, p ∣ m ∧ ¬ p ^ 2 ∣ m).card : ℝ) = bad
    at hcard ⊢
  have hg0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
  generalize (G.card : ℝ) = gg at hcard hCS hg0
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  generalize (S.card : ℝ) = s at hM1 hs0 ⊢
  have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  generalize (x : ℝ) = X at hM1 hCS hcard hX0 ⊢
  have hL : X * (A - C) - s ≤ M1 := by
    have := mul_le_mul_of_nonneg_left hB hX0
    linarith
  have hbad : bad = X - gg := by linarith
  rw [hbad]
  by_contra hcon
  rw [not_le] at hcon
  have hgA : 0 ≤ gg * A := mul_nonneg hg0 (by linarith)
  have hXC : 0 ≤ X * C := mul_nonneg hX0 hC
  have hsA : 0 ≤ s * (A - 1) := mul_nonneg hs0 (by linarith)
  rcases le_or_gt (X * (A - C) - s) 0 with hL0 | hL0
  · linarith
  · have h3 : (X * (A - C) - s) ^ 2 ≤ gg * (X * (A ^ 2 + A)) :=
      (pow_le_pow_left₀ hL0.le hL 2).trans hCS
    have hXpos : 0 < X := by
      by_contra hX
      have hX' : X = 0 := le_antisymm (not_lt.mp hX) hX0
      rw [hX'] at hL0
      linarith
    have h4 : gg * A * (X * (A + 1)) < (X * A - X * (1 + 2 * C) - 2 * s * A) * (X * (A + 1)) :=
      mul_lt_mul_of_pos_right (by linarith) (mul_pos hXpos (by linarith))
    have h5 : (X * (A - C) - s) ^ 2 - (X * A - X * (1 + 2 * C) - 2 * s * A) * (X * (A + 1)) =
        X ^ 2 * (C + 1) ^ 2 + s ^ 2 + 2 * s * X * (A ^ 2 + C) := by ring
    have h6 : 0 ≤ X ^ 2 * (C + 1) ^ 2 + s ^ 2 + 2 * s * X * (A ^ 2 + C) :=
      add_nonneg (add_nonneg (by positivity) (by positivity))
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs0) hX0) (add_nonneg (sq_nonneg A) hC))
    have h7 : gg * A * (X * (A + 1)) = gg * (X * (A ^ 2 + A)) := by ring
    linarith

private lemma dvd_full_sigma {p m d : ℕ} [NeZero d] (hp : p.Prime) (hres : (p : ZMod d) = -1)
    (h1 : p ∣ m) (h2 : ¬ p^2 ∣ m) : d ∣ ∑ a ∈ m.divisors, a := by
  obtain ⟨t, rfl⟩ := h1
  have ht : ¬ p ∣ t := fun h => h2 (by rw [sq]; exact Nat.mul_dvd_mul_left p h)
  have hcop := hp.coprime_iff_not_dvd.mpr ht
  rw [hcop.sum_divisors_mul, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  apply Dvd.dvd.mul_right
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [hres]

theorem sigma_exception {d : ℕ} [NeZero d] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      (((Ioc 0 N).filter fun n => ¬ d ∣ ∑ a ∈ n.divisors, a).card : ℝ) ≤ ε * N + K := by
  classical
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ)^2 := Real.summable_one_div_nat_pow.mpr (by norm_num)
  let C := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hC : 0 ≤ C := tsum_nonneg (fun n => by positivity)
  obtain ⟨S,hS,hA⟩ := exists_finset_primes_sum_gt (q := d) (b := -1) (by simp) (max 1 ((1+2*C)/ε))
  let A := ∑ p ∈ S, 1 / (p : ℝ)
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA.le
  have hA2 : 1 + 2*C ≤ ε*A := (div_le_iff₀' hε).mp ((le_max_right _ _).trans hA.le)
  refine ⟨2*S.card, by positivity, fun N => ?_⟩
  have hB := hsum.sum_le_tsum S (fun n _ => by positivity)
  have hest := sieve S (fun p hp => (hS p hp).1) N C hC hB hA1
  have hsub : ((Ioc 0 N).filter fun n => ¬ d ∣ ∑ a ∈ n.divisors, a) ⊆
      ((Ioc 0 N).filter fun n => ¬ ∃ p ∈ S, p ∣ n ∧ ¬ p^2 ∣ n) := by
    intro n hn
    obtain ⟨hr,hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hr, ?_⟩
    rintro ⟨p,hp,hp1,hp2⟩
    exact hbad (dvd_full_sigma (hS p hp).1 (hS p hp).2 hp1 hp2)
  have hcount : ((((Ioc 0 N).filter fun n => ¬ d ∣ ∑ a ∈ n.divisors, a).card) : ℝ) ≤
      (((Ioc 0 N).filter fun n => ¬ ∃ p ∈ S, p ∣ n ∧ ¬ p^2 ∣ n).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  apply hcount.trans
  apply (le_of_mul_le_mul_right · (show 0 < A by linarith))
  calc
    _ ≤ (N : ℝ)*(1+2*C) + 2*S.card*A := hest
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hA2 (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end PowerfreeLocal
end

section
open Finset Filter Topology OMA.S_arxiv_2106_14953
namespace PowerfreeTransfer
open scoped Classical

private theorem large_powers {k T N : ℕ} (hk : 2 ≤ k) :
    (((Ioc 0 N).filter fun n => ∃ p, p.Prime ∧ T < p ∧ p^k ∣ n).card : ℝ)
      ≤ (N : ℝ) * ∑ p ∈ Ioc T N, 1 / (p : ℝ)^2 := by
  let f := fun p : ℕ => (Ioc 0 N).filter (p^k ∣ ·)
  have hsub : ((Ioc 0 N).filter fun n => ∃ p, p.Prime ∧ T < p ∧ p^k ∣ n) ⊆
      (Ioc T N).biUnion f := by
    intro n hn
    obtain ⟨hnr,p,hp,hpT,hd⟩ := mem_filter.mp hn
    have hpN := (Nat.le_of_dvd (mem_Ioc.mp hnr).1 ((dvd_pow_self p (by omega : k ≠ 0)).trans hd)).trans (mem_Ioc.mp hnr).2
    exact mem_biUnion.mpr ⟨p,mem_Ioc.mpr ⟨hpT,hpN⟩,mem_filter.mpr ⟨hnr,hd⟩⟩
  have hle := (card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ p ∈ Ioc T N, ((N / p^k : ℕ) : ℝ) := by
      simpa [f, Nat.Ioc_filter_dvd_card_eq_div] using
        (show ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) from Nat.cast_le.mpr hle)
    _ ≤ ∑ p ∈ Ioc T N, (N : ℝ) / (p:ℝ)^2 := by
      apply sum_le_sum
      intro p hp
      have hp1 : 1 ≤ p := by have := (mem_Ioc.mp hp).1; omega
      have hpow : (p : ℝ)^2 ≤ (p : ℝ)^k := pow_le_pow_right₀ (by exact_mod_cast hp1) hk
      calc
        _ ≤ (N : ℝ) / (p^k : ℕ) := Nat.cast_div_le
        _ ≤ _ := by push_cast; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by rw [Finset.mul_sum]; simp only [div_eq_mul_inv,one_mul]

private theorem small_iff {k T n p : ℕ} (hp : p.Prime) (hpT : p ≤ T)
    (hd : T.factorial ^ k ∣ ∑ a ∈ n.divisors, a) : p^k ∣ n ↔ p^k ∣ s n := by
  have hm := (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpT) k).trans hd
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hm
  change p^k ∣ n ↔ p^k ∣ ∑ a ∈ n.properDivisors, a
  exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hm, fun h => (Nat.dvd_add_iff_right h).mpr hm⟩

theorem loss_bound {k T N : ℕ} (hk : 2 ≤ k) :
    (((Ioc 0 N).filter fun n => ¬ Powerfree k n ∧ Powerfree k (s n)).card : ℝ)
    ≤ (((Ioc 0 N).filter fun n => ¬ T.factorial ^ k ∣ ∑ a ∈ n.divisors, a).card : ℝ)
      + (N : ℝ) * ∑ p ∈ Ioc T N, 1 / (p : ℝ)^2 := by
  let L := ((Ioc 0 N).filter fun n => ¬ Powerfree k n ∧ Powerfree k (s n))
  let B := ((Ioc 0 N).filter fun n => ¬ T.factorial ^ k ∣ ∑ a ∈ n.divisors, a)
  let E := ((Ioc 0 N).filter fun n => ∃ p, p.Prime ∧ T < p ∧ p^k ∣ n)
  have hsub : L ⊆ B ∪ E := by
    intro n hn
    obtain ⟨hr,hf,hg⟩ := mem_filter.mp hn
    by_cases h : T.factorial ^ k ∣ ∑ a ∈ n.divisors, a
    · apply mem_union_right
      apply mem_filter.mpr ⟨hr, ?_⟩
      have he : ¬ ∀ p : ℕ, p.Prime → ¬ p^k ∣ n := fun hl => hf ⟨(mem_Ioc.mp hr).1.ne',hl⟩
      push Not at he
      obtain ⟨p,hp,hd⟩ := he
      refine ⟨p,hp,?_,hd⟩
      by_contra! hpT
      exact hg.2 p hp ((small_iff hp hpT h).mp hd)
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
  have h1 : (L.card : ℝ) ≤ B.card + (E.card:ℝ) := by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  exact h1.trans (add_le_add_right (large_powers hk) _)

private theorem small_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, ∑ p ∈ Ioc T N, 1 / (p : ℝ)^2 ≤ ε := by
  let w := fun n : ℕ => 1 / (n:ℝ)^2
  have hw : Summable w := Real.summable_one_div_nat_pow.mpr (by norm_num)
  obtain ⟨T,hT⟩ := Metric.tendsto_atTop.mp hw.hasSum.tendsto_sum_nat ε hε
  refine ⟨T, fun N => ?_⟩
  have hd : Disjoint (range T) (Ioc T N) := by
    rw [Finset.disjoint_left]
    exact fun p hp hp' => (mem_range.mp hp).not_ge (mem_Ioc.mp hp').1.le
  have hb := hw.sum_le_tsum ((range T) ∪ Ioc T N) (fun n _ => by dsimp [w]; positivity)
  rw [sum_union hd] at hb
  have hdist := hT T le_rfl
  rw [Real.dist_eq, abs_lt] at hdist
  change ∑ p ∈ Ioc T N, w p ≤ ε
  linarith [hdist.1]

/-- Failure in the direction from nonpowerfree input to nonpowerfree aliquot
sum has density zero, including at exponents two and three. -/
theorem loss_density_zero {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => (((Ioc 0 N).filter fun n => ¬ Powerfree k n ∧ Powerfree k (s n)).card : ℝ) / N)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T,hT⟩ := small_tail (show 0 < ε/4 by positivity)
  let d := T.factorial^k
  haveI : NeZero d := ⟨pow_ne_zero _ (Nat.factorial_ne_zero _)⟩
  obtain ⟨K,hK,hB⟩ := PowerfreeLocal.sigma_exception (d := d) (show 0 < ε/4 by positivity)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (2*K/ε + 1)
  refine ⟨N₀,fun N hN => ?_⟩
  have hl : 2*K/ε+1 < (N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hNpos : (0:ℝ) < N := (by positivity : (0:ℝ) < 2*K/ε+1).trans hl
  have hK' : 2*K < (N:ℝ)*ε := (div_lt_iff₀ hε).mp (by linarith)
  have hlarge := mul_le_mul_of_nonneg_left (hT N) (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hle := loss_bound (k := k) (T := T) (N := N) hk
  have hsmall := hB N
  dsimp [d] at hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ hNpos]
  linarith

/-- Uniform large fourth-power divisors of the aliquot sum. Quantifiers allow a
fixed additive error for each requested exceptional density. -/
def LargeFourthPowersRare : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
    (((Ioc 0 N).filter fun n => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^4 ∣ s n).card : ℝ)
      ≤ ε * N + K

private theorem aliquot_pos {n : ℕ} (hn : 1 < n) : 0 < s n := by
  have hs : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
  exact lt_of_lt_of_le Nat.zero_lt_one (Finset.single_le_sum (f := id) (fun i _ => Nat.zero_le i) hs)

private theorem mismatch_cover {k T N : ℕ} (hk : 4 ≤ k) :
    ((range N).filter fun n => ¬ (Powerfree k n ↔ Powerfree k (s n))) ⊆
      range 2 ∪ (((Ioc 0 N).filter fun n => ¬ T.factorial^k ∣ ∑ a ∈ n.divisors, a) ∪
        (((Ioc 0 N).filter fun n => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^k ∣ n) ∪
         ((Ioc 0 N).filter fun n => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^4 ∣ s n))) := by
  intro n hn
  obtain ⟨hr,hbad⟩ := mem_filter.mp hn
  by_cases hn2 : n < 2
  · exact mem_union_left _ (mem_range.mpr hn2)
  apply mem_union_right
  have hr' : n ∈ Ioc 0 N := mem_Ioc.mpr ⟨by omega,(mem_range.mp hr).le⟩
  by_cases hsig : T.factorial^k ∣ ∑ a ∈ n.divisors, a
  · apply mem_union_right
    by_contra! he
    apply hbad
    have h₁ := (Finset.notMem_union.mp he).1
    have h₂ := (Finset.notMem_union.mp he).2
    constructor
    · intro h
      refine ⟨(aliquot_pos (by omega)).ne', fun p hp hd => ?_⟩
      by_cases hT : p ≤ T
      · exact h.2 p hp ((small_iff hp hT hsig).mpr hd)
      · exact h₂ (mem_filter.mpr ⟨hr',p,hp,by omega,(pow_dvd_pow p hk).trans hd⟩)
    · intro h
      refine ⟨by omega,fun p hp hd => ?_⟩
      by_cases hT : p ≤ T
      · exact h.2 p hp ((small_iff hp hT hsig).mp hd)
      · exact h₁ (mem_filter.mpr ⟨hr',p,hp,by omega,hd⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hr',hsig⟩)

private theorem mismatch_count {k : ℕ} (hk : 4 ≤ k) (h : LargeFourthPowersRare)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
    (((range N).filter fun n => ¬ (Powerfree k n ↔ Powerfree k (s n))).card : ℝ) ≤ ε*N+K := by
  obtain ⟨T₁,h₁⟩ := small_tail (show 0 < ε/3 by positivity)
  obtain ⟨T₂,K₂,hK₂,h₂⟩ := h (ε/3) (by positivity)
  let T := max T₁ T₂
  let d := T.factorial^k
  have : NeZero d := ⟨pow_ne_zero _ (Nat.factorial_ne_zero _)⟩
  obtain ⟨K₀,hK₀,h₀⟩ := PowerfreeLocal.sigma_exception (d := d) (show 0 < ε/3 by positivity)
  refine ⟨2+K₀+K₂, by positivity,fun N => ?_⟩
  let B := (Ioc 0 N).filter fun n => ¬ T.factorial^k ∣ ∑ a ∈ n.divisors, a
  let E := (Ioc 0 N).filter fun n => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^k ∣ n
  let G := (Ioc 0 N).filter fun n => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^4 ∣ s n
  let F := (range N).filter fun n => ¬ (Powerfree k n ↔ Powerfree k (s n))
  have hsub : F ⊆ range 2 ∪ (B ∪ (E ∪ G)) := mismatch_cover hk
  have hc : F.card ≤ 2+B.card+E.card+G.card := by
    have hcov := Finset.card_le_card hsub
    have e1 := Finset.card_union_le (range 2) (B ∪ (E ∪ G))
    have e2 := Finset.card_union_le B (E ∪ G)
    have e3 := Finset.card_union_le E G
    simp only [Finset.card_range] at e1
    omega
  have hf : (F.card : ℝ) ≤ 2+B.card+E.card+G.card := by exact_mod_cast hc
  have hb : (B.card : ℝ) ≤ ε/3*N+K₀ := h₀ N
  have he : (E.card : ℝ) ≤ ε/3*N := by
    have ht : Ioc T N ⊆ Ioc T₁ N := fun p hp => mem_Ioc.mpr
      ⟨(le_max_left T₁ T₂).trans_lt (mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2⟩
    have hs := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1 / (p:ℝ)^2) ht (by intros; positivity)
    have hbnd := (large_powers (k := k) (T := T) (N := N) (by omega)).trans
      (mul_le_mul_of_nonneg_left (hs.trans (h₁ N)) (Nat.cast_nonneg N))
    simpa [E,mul_comm] using hbnd
  have hg : (G.card : ℝ) ≤ ε/3*N+K₂ := by
    apply le_trans _ (h₂ N)
    exact_mod_cast card_le_card (Finset.monotone_filter_right _ (fun n _ => by
      rintro ⟨p,hp,hpT,hd⟩
      exact ⟨p,hp,(le_max_right T₁ T₂).trans_lt hpT,hd⟩))
  change (F.card:ℝ) ≤ _
  linarith

/-- Proposition 3.1's large-prime tail suffices for exactly the existing OMA H2. -/
theorem h2_of_rare (h : LargeFourthPowersRare) : OMA.R_arxiv_2106_14953_R1.H2 := by
  intro k hk
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK,hb⟩ := mismatch_count hk h (show 0 < ε/2 by positivity)
  obtain ⟨N₀,hN₀⟩ := exists_nat_gt (2*K/ε+1)
  refine ⟨N₀,fun N hN => ?_⟩
  let P := fun n : ℕ => Powerfree k n ↔ Powerfree k (s n)
  have hn : 2*K/ε+1 < (N:ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hp : (0:ℝ)<N := (by positivity : (0:ℝ)<2*K/ε+1).trans hn
  have hkl : 2*K < (N:ℝ)*ε := (div_lt_iff₀ hε).mp (by linarith)
  have hct := Finset.card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at hct
  have hcr : (((range N).filter P).card : ℝ) + (((range N).filter fun i => ¬ P i).card : ℝ) = N := by
    exact_mod_cast hct
  have hset : {n : ℕ | n < N ∧ P n} = ↑((range N).filter P) := by ext n; simp
  change dist (({n : ℕ | n < N ∧ P n}.ncard : ℝ)/N) 1 < ε
  rw [hset, Set.ncard_coe_finset,Real.dist_eq, abs_lt]
  have hb' : (((range N).filter fun i => ¬ P i).card : ℝ) ≤ ε/2*N+K := hb N
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]
    nlinarith [mul_pos hε hp,(Nat.cast_nonneg (((range N).filter fun i => ¬ P i).card) : (0:ℝ) ≤ _)]

end PowerfreeTransfer
end

section
/-! Shifted upper-bound Brun–Hooley sieve from the Open Math Agents proof of Erdős 675,
blob 0e4609a2b18728b6cbf320c497b09daf2304930c, Apache-2.0, @ppleskov. -/

namespace PowerfreeUpperSieve

open Finset Asymptotics Filter
open scoped Classical

/- ## Part 1: Shifted upper-bound Brun-Hooley sieve on `range L` -/

/-- `W` is an admissible set of moduli: pairwise coprime, larger than `N`, coprime to `M'`. -/
def Adm (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) : Prop :=
  A ⊆ Icc 1 N ∧ (W : Set ℕ).Pairwise Nat.Coprime ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M' b

/-- Indicator that every modulus in `S` divides some `a + s + M' * k` with `a ∈ A`. -/
noncomputable def ind (A : Finset ℕ) (s M' : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
  if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k then 1 else 0

/-- Weight of a block `P`; the coefficient of `S ⊆ P` is `c S.card`. -/
noncomputable def phi (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ind A s M' S k

/-- Density of a block weight. -/
noncomputable def dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))

/-- Mass of a block weight (bounds the remainder). -/
noncomputable def mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, |c S.card| * g ^ S.card

/-- Number of moduli in `P` that divide some `a + s + M' * k` with `a ∈ A`. -/
def nu (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
  (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).card

/-- Coefficients of the inclusion-exclusion sum truncated at order `m`. -/
noncomputable def cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0

/-- Coefficients of the first omitted term of order `m + 1`. -/
noncomputable def cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0

/-- Elementary symmetric sum of degree `i` of the numbers `t b`, `b ∈ P`. -/
noncomputable def esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
  ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b

/-- Lower end (exclusive) of block `j`. -/
def lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j

/-- Upper end (inclusive) of block `j`. -/
def hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)

/-- Block `j` of the moduli: those in `(lo j, hi j]`. -/
def blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)

/-- Truncation order of block `j` when there are `n` blocks. Always even. -/
def mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))

/-- The integers `k ∈ range L` such that no modulus in `W` divides any `a + s + M' * k`. -/
def siftR (A : Finset ℕ) (s M' : ℕ) (W : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (range L).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k)

theorem adm_card_lt (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) :
    ∀ b ∈ W, A.card < b := by
  intro b hb
  have h1 : A.card ≤ N := by
    have := Finset.card_le_card hadm.1
    simpa using this
  have h2 := (hadm.2.2 b hb).1
  omega

theorem hit_mod_s (b a s M' k : ℕ) : b ∣ a + s + M' * (k % b) ↔ b ∣ a + s + M' * k :=
  Nat.ModEq.dvd_iff (((Nat.mod_modEq k b).mul_left M').add_left (a + s)) dvd_rfl

theorem hit_mod_of_dvd_s (b d a s M' k : ℕ) (hbd : b ∣ d) :
    b ∣ a + s + M' * (k % d) ↔ b ∣ a + s + M' * k :=
  Nat.ModEq.dvd_iff ((((Nat.mod_modEq k d).of_dvd hbd).mul_left M').add_left (a + s)) dvd_rfl

theorem hit_unique_s (A : Finset ℕ) (N s M' b k a a' : ℕ) (hA : A ⊆ Icc 1 N) (hb : N < b)
    (ha : a ∈ A) (ha' : a' ∈ A) (h : b ∣ a + s + M' * k) (h' : b ∣ a' + s + M' * k) : a = a' := by
  have hA1 := Finset.mem_Icc.mp (hA ha)
  have hA2 := Finset.mem_Icc.mp (hA ha')
  rcases le_total a a' with hle | hle
  · have key : b ∣ (a' + s + M' * k) - (a + s + M' * k) := Nat.dvd_sub h' h
    have e : (a' + s + M' * k) - (a + s + M' * k) = a' - a := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega
  · have key : b ∣ (a + s + M' * k) - (a' + s + M' * k) := Nat.dvd_sub h h'
    have e : (a + s + M' * k) - (a' + s + M' * k) = a - a' := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega

theorem hit_exists_s (s M' b a : ℕ) (hb : 0 < b) (hc : Nat.Coprime M' b) :
    ∃ r, r < b ∧ b ∣ a + s + M' * r := by
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨(-((a + s : ℕ) : ZMod b) * ((ZMod.unitOfCoprime M' hc)⁻¹ : (ZMod b)ˣ)).val,
    ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M' hc,
    mul_comm (-((a : ZMod b) + (s : ZMod b))) _, Units.mul_inv_cancel_left]
  exact add_neg_cancel _

theorem hit_inj_s (s M' b a r r' : ℕ) (hc : Nat.Coprime M' b) (hr : r < b) (hr' : r' < b)
    (h : b ∣ a + s + M' * r) (h' : b ∣ a + s + M' * r') : r = r' := by
  rcases le_total r r' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + s + M' * (r + d) = (a + s + M' * r) + M' * d := by ring
    rw [e] at h'
    have h2 : b ∣ M' * d := (Nat.dvd_add_right h).mp h'
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + s + M' * (r' + d) = (a + s + M' * r') + M' * d := by ring
    rw [e] at h
    have h2 : b ∣ M' * d := (Nat.dvd_add_right h').mp h
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega

theorem res_card_s (A : Finset ℕ) (N s M' b : ℕ) (hA : A ⊆ Icc 1 N) (hb : N < b)
    (hc : Nat.Coprime M' b) :
    ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)).card = A.card := by
  choose f hf using fun a => hit_exists_s s M' b a (by omega) hc
  have himg : (range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r) = A.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, a, ha, hdvd⟩
      exact ⟨a, ha, (hit_inj_s s M' b a r (f a) hc hr (hf a).1 hdvd (hf a).2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hf a).1, a, ha, (hf a).2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro a ha a' ha' heq
  have h1 := (hf a).2
  rw [heq] at h1
  exact hit_unique_s A N s M' b (f a') a a' hA hb ha ha' h1 (hf a').2

theorem crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

theorem period_card_s (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (S : Finset ℕ) (hS : S ⊆ W) :
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)).card =
      A.card ^ S.card := by
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc : Nat.Coprime M' b := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, y ∣ a + s + M' * k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + s + M' * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, b ∣ a + s + M' * k) ↔ (∃ a ∈ A, b ∣ a + s + M' * (k % b)) := by
        simp only [hit_mod_s]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * k) ↔
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd_s y _ a s M' k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd_s y _ a s M' k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + s + M' * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, b ∣ a + s + M' * r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + s + M' * r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      res_card_s A N s M' b hadm.1 hbN hc, ih']

theorem periodic_count_ico (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

theorem periodic_count_mul_zero (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 0 (q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : (q + 1) * d = q * d + d := by ring
    rw [e, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_ico P d hper (q * d)]
    ring

theorem periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_ico P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

theorem periodic_count_range_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (L : ℕ) :
    L / d * ((range d).filter P).card ≤ ((range L).filter P).card ∧
      ((range L).filter P).card ≤
        L / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : range L = Ico 0 (L / d * d) ∪ Ico (L / d * d) (L / d * d + L % d) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' L d
    omega
  have hsplit : (range L).filter P = (Ico 0 (L / d * d)).filter P ∪
      (Ico (L / d * d) (L / d * d + L % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul_zero P d hper (L / d)
  have hB := periodic_window P d hper (L / d * d) (L % d) (Nat.mod_lt L hd).le
  have hU := Finset.card_union_le ((Ico 0 (L / d * d)).filter P)
    ((Ico (L / d * d) (L / d * d + L % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 0 (L / d * d)).filter P)
    (s₂ := (Ico (L / d * d) (L / d * d + L % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

theorem periodic_count_range (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (L : ℕ) :
    |(((range L).filter P).card : ℝ) - L * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_range_nat P d hd hper L
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hq := Nat.div_add_mod' L d
  have hr := Nat.mod_lt L hd
  have h1R : ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((range L).filter P).card : ℝ) := by exact_mod_cast h1
  have h2R : (((range L).filter P).card : ℝ) ≤
      ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hLR : (L : ℝ) = ((L / d : ℕ) : ℝ) * d + ((L % d : ℕ) : ℝ) := by exact_mod_cast hq.symm
  have hrd : ((L % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((L % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (L : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((L / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((L % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hLR]
    linear_combination ((L / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

theorem cnt_bound_range (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (S : Finset ℕ) (hS : S ⊆ W) (L : ℕ) :
    |∑ k ∈ range L, ind A s M' S k - L * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, b ∣ a + s + M' * (k + ∏ c ∈ S, c) ↔ b ∣ a + s + M' * k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd_s b (∏ c ∈ S, c) a s M' (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd_s b (∏ c ∈ S, c) a s M' k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count_range (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)
    (∏ c ∈ S, c) hdpos hper L
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + s + M' * k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [period_card_s A N s M' W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

theorem ind_union (A : Finset ℕ) (s M' : ℕ) (R S : Finset ℕ) (k : ℕ) :
    ind A s M' (R ∪ S) k = ind A s M' R k * ind A s M' S k := by
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

theorem block_lhs (A : Finset ℕ) (s M' : ℕ) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (L : ℕ) :
    ∑ k ∈ range L, ind A s M' R k * (F k * phi A s M' P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ range L, ind A s M' (R ∪ S) k * F k := by
  have h : ∀ k, ind A s M' R k * (F k * phi A s M' P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A s M' (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

theorem block_rhs (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ) :
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

theorem block_err (g : ℝ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ) :
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

theorem block_step (A : Finset ℕ) (s M' : ℕ) (R P : Finset ℕ) (hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (L : ℕ)
    (h : ∀ S, S ⊆ P → |∑ k ∈ range L, ind A s M' (R ∪ S) k * F k
        - L * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E) :
    |∑ k ∈ range L, ind A s M' R k * (F k * phi A s M' P c k)
        - L * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

theorem prod_main (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (L n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)) :
    |∑ k ∈ range L, ind A s M' R k * ∏ j ∈ range n, phi A s M' (P j) (c j) k
        - L * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact cnt_bound_range A N s M' W hadm R hR L
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A s M' R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A s M' (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) L
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))

theorem sum_prod_phi (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (L n : ℕ) :
    |∑ k ∈ range L, ∏ j ∈ range n, phi A s M' (P j) (c j) k
        - L * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  have h := prod_main A N s M' W hadm P hPW hdisj c L n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h

theorem phi_eq_sum (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) :
    phi A s M' P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).powerset, c S.card := by
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

theorem phi_eq_choose (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A s M' P k ≤ L) :
    phi A s M' P c k = ∑ i ∈ range (L + 1), c i * ((nu A s M' P k).choose i : ℝ) := by
  have hc : (P.filter (fun b => ∃ a ∈ A, b ∣ a + s + M' * k)).card = nu A s M' P k := rfl
  have hsub : Finset.range (nu A s M' P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A s M' P k < i by omega), zero_smul]

theorem phiU_eq (A : Finset ℕ) (s M' : ℕ) (P : Finset ℕ) (m k : ℕ) :
    phi A s M' P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A s M' P k).choose i : ℝ) := by
  have hL : nu A s M' P k ≤ nu A s M' P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A s M' P (cU m) k (nu A s M' P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A s M' P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by rw [Finset.mem_range] at hi; omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by rw [Finset.mem_range, not_lt] at hi; omega
    simp only [cU, if_neg hi', zero_mul]

theorem alt_choose_ge (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]; simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, if_neg (by omega : ¬ (n + 1 = 0))]
    exact Nat.cast_nonneg _

theorem ind_sift (A : Finset ℕ) (s M' : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (hPW : ∀ j, P j ⊆ W) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ) :
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A s M' (P j) k = 0 then (1 : ℝ) else 0) := by
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k) ↔ (∀ j ∈ range n, nu A s M' (P j) k = 0) := by
    constructor
    · intro h j _
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A s M' (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

theorem sieve_upper (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : ℕ → Finset ℕ) (n : ℕ) (hPW : ∀ j, P j ⊆ W)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (hm : ∀ j, Even (m j)) (L : ℕ) :
    ((siftR A s M' W L).card : ℝ) ≤
      (L : ℝ) * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        + ∏ j ∈ range n, mass A.card (P j) (cU (m j)) := by
  have hpt : ∀ k ∈ range L,
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + s + M' * k then (1 : ℝ) else 0) ≤
        ∏ j ∈ range n, phi A s M' (P j) (cU (m j)) k := by
    intro k _
    rw [ind_sift A s M' W P n hPW hcov k]
    apply Finset.prod_le_prod
    · intro j _; split_ifs <;> norm_num
    · intro j _
      rw [phiU_eq]
      exact alt_choose_ge (m j) _ (hm j)
  have hsum : ((siftR A s M' W L).card : ℝ) ≤
      ∑ k ∈ range L, ∏ j ∈ range n, phi A s M' (P j) (cU (m j)) k := by
    unfold siftR
    rw [Finset.natCast_card_filter]
    exact Finset.sum_le_sum hpt
  have hphi := sum_prod_phi A N s M' W hadm P hPW hdisj (fun j => cU (m j)) L n
  linarith [(abs_le.mp hphi).2]

/- ## Remainder and main term bounds (adapted from H1) -/

theorem mass_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ) : 0 ≤ mass g P c := by
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

theorem mass_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

theorem choose_sum_le (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 2), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ (m + 1) := by
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 (m + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m + 1 := by rw [Finset.mem_range] at hi; omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ ((m + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

theorem mass_cU_le (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ) (m : ℕ) :
    mass g P (cU m) ≤ (1 + g * P.card) ^ (m + 1) := by
  have hterm : ∀ i, (P.card.choose i : ℝ) * (|cU m i| * g ^ i) =
      if i ≤ m then (P.card.choose i : ℝ) * g ^ i else 0 := by
    intro i
    unfold cU
    by_cases h1 : i ≤ m <;> simp [h1, abs_pow]
  rw [mass_eq]
  calc ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|cU m i| * g ^ i)
      = ∑ i ∈ range (P.card + 1), (if i ≤ m then (P.card.choose i : ℝ) * g ^ i else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m), (P.card.choose i : ℝ) * g ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 2), (P.card.choose i : ℝ) * g ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _)
    _ ≤ (1 + g * (P.card : ℝ)) ^ (m + 1) := choose_sum_le P.card m g hg

theorem one_add_le (g Z : ℕ) (hZ : 2 ≤ Z) : 1 + g * Z ≤ Z ^ (g + 1) := by
  induction g with
  | zero => simp <;> omega
  | succ g ih =>
    have h1 : Z ≤ Z ^ (g + 1) := le_self_pow (by omega) (by omega)
    have h3 : 2 * Z ^ (g + 1) ≤ Z * Z ^ (g + 1) := Nat.mul_le_mul_right _ hZ
    have h4 : Z ^ (g + 1 + 1) = Z * Z ^ (g + 1) := by ring
    rw [h4]
    nlinarith [ih, h1, h3]

theorem wsum_le (c n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j)) ≤ 2 ^ (n + 1) * (c + 4) := by
  have key : ∀ n : ℕ, (∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j))) + 2 * c + 4 * n + 8
      = 2 ^ (n + 1) * (c + 4) := by
    intro n
    induction n with
    | zero => simp <;> ring
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have h : ∀ j ∈ range n, 2 ^ (j + 1 + 1) * (c + 2 * (n + 1 - (j + 1)))
          = 2 * (2 ^ (j + 1) * (c + 2 * (n - j))) := by
        intro j _
        have hj : n + 1 - (j + 1) = n - j := by omega
        rw [hj]; ring
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [pow_succ 2 (n + 1)]
      nlinarith [ih]
  linarith [key n]

theorem mm_even (a n j : ℕ) : Even (mm a n j) := by
  unfold mm; exact even_two_mul _

theorem rem_factor (g a n j : ℕ) (P : Finset ℕ) (hP : P.card ≤ hi j) :
    (1 + (g : ℝ) * P.card) ^ (mm a n j + 1) ≤
      (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
  have h2 : 2 ≤ hi j := by
    unfold hi
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hn : 1 + g * P.card ≤ (hi j) ^ (g + 1) :=
    le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left g hP) 1) (one_add_le g (hi j) h2)
  have hR : (1 + (g : ℝ) * P.card) ≤ ((hi j : ℕ) : ℝ) ^ (g + 1) := by exact_mod_cast hn
  have hmm : mm a n j + 1 = (2 * a + 1) + 2 * (n - j) := by unfold mm; omega
  have hhi : ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by unfold hi; norm_num
  calc (1 + (g : ℝ) * P.card) ^ (mm a n j + 1)
      ≤ (((hi j : ℕ) : ℝ) ^ (g + 1)) ^ (mm a n j + 1) :=
        pow_le_pow_left₀ (by positivity) hR _
    _ = (2 : ℝ) ^ (2 ^ (j + 1) * ((g + 1) * (mm a n j + 1))) := by
        rw [hhi, ← pow_mul, ← pow_mul]
    _ ≤ (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← hmm]; apply le_of_eq; ring

theorem rem_bound (g a n : ℕ) (P : ℕ → Finset ℕ) (hP : ∀ j, (P j).card ≤ hi j) :
    ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1) ≤
      ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by
  have hE : ∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))
      ≤ 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by
    rw [← Finset.mul_sum]
    calc (g + 1) * ∑ j ∈ range n, 2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j))
        ≤ (g + 1) * (2 ^ (n + 1) * (2 * a + 1 + 4)) :=
          Nat.mul_le_mul_left _ (wsum_le (2 * a + 1) n)
      _ = 2 ^ n * (2 * (g + 1) * (2 * a + 5)) := by ring
  calc ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1)
      ≤ ∏ j ∈ range n, (2 : ℝ) ^ ((g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) :=
        Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => rem_factor g a n j (P j) (hP j))
    _ = (2 : ℝ) ^ (∑ j ∈ range n, (g + 1) * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ n * (2 * (g + 1) * (2 * a + 5))) :=
        pow_le_pow_right₀ (by norm_num) hE
    _ = ((2 : ℝ) ^ 2 ^ n) ^ (2 * (g + 1) * (2 * a + 5)) := by rw [← pow_mul]

theorem esym_zero (t : ℕ → ℝ) (P : Finset ℕ) : esym t P 0 = 1 := by
  unfold esym; simp

theorem esym_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ) :
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

theorem esym_nonneg (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    0 ≤ esym t P i := by
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

theorem dens_eq (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) :
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

theorem dens_cU (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x _ hx; simp only [Finset.mem_range, not_lt] at hx; rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
        · intro x _ hx; simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by simp only [Finset.mem_range] at hx; omega
        simp [cU, hx']

theorem dens_cE (g : ℝ) (P : Finset ℕ) (m : ℕ) :
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi; simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by simp only [Finset.mem_range, not_lt] at hn; omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

theorem altsum_insert (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (m : ℕ) :
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

theorem bonf_aux1 (t : ℕ → ℝ) (i : ℕ) : esym t ∅ (i + 1) = 0 := by
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

theorem bonf_aux2 (t : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

theorem bonf (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ) :
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

theorem pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

theorem esym_le (t : ℕ → ℝ) (P : Finset ℕ) (ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ) :
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k => rw [bonf_aux1]; simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]; field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

theorem one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

theorem block_V (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (P : Finset ℕ)
    (hP : P ⊆ W) (m : ℕ) (hm : Even m) :
    0 < ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ∧
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤ dens A.card P (cU m) := by
  have hbd : ∀ b ∈ P, (A.card : ℝ) < (b : ℝ) ∧ 0 < (b : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    exact ⟨h2, lt_of_le_of_lt (Nat.cast_nonneg _) h2⟩
  constructor
  · apply Finset.prod_pos
    intro b hb
    have h3 : (A.card : ℝ) / (b : ℝ) < 1 := (div_lt_one (hbd b hb).2).mpr (hbd b hb).1
    linarith
  · rw [dens_cU]
    exact (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P
      (fun b hb => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (hbd b hb).2).mpr (hbd b hb).1.le⟩) m).1 hm

theorem block_dens_upper (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : Finset ℕ) (hP : P ⊆ W) (m' : ℕ) (hm' : Odd m') :
    dens A.card P (cU (m' + 1)) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) + dens A.card P (cE m') := by
  have hbd : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧ (A.card : ℝ) / (b : ℝ) ≤ 1 := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h2
    exact ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, (div_le_one hb0).mpr h2.le⟩
  rw [dens_cU, dens_cE, Finset.sum_range_succ]
  have hev : Even (m' + 1) := hm'.add_one
  rw [hev.neg_one_pow, one_mul]
  have hbonf := (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P hbd m').2 hm'
  linarith

theorem block_eps_num (g : ℝ) (hg : 0 ≤ g) (P : Finset ℕ)
    (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens g P (cE m) ∧
      dens g P (cE m) ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hnn : ∀ b ∈ P, 0 ≤ g / (b : ℝ) := fun b _ => div_nonneg hg (Nat.cast_nonneg _)
  rw [dens_cE]
  refine ⟨esym_nonneg _ P hnn (m + 1), ?_⟩
  have e : ∑ b ∈ P, g / (b : ℝ) = g * ∑ b ∈ P, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
  have hs : ∑ b ∈ P, g / (b : ℝ) ≤ 18 * g := by
    rw [e]; have := mul_le_mul_of_nonneg_left hsum hg; linarith
  have hs0 : 0 ≤ ∑ b ∈ P, g / (b : ℝ) := Finset.sum_nonneg hnn
  calc esym (fun b => g / (b : ℝ)) P (m + 1)
      ≤ (∑ b ∈ P, g / (b : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := esym_le _ P hnn (m + 1)
    _ ≤ (18 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by gcongr

theorem block_V_exp (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (P : Finset ℕ) (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) :
    Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hcond : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧
      (A.card : ℝ) / (b : ℝ) * ((A.card : ℝ) + 1) ≤ (A.card : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M' W hadm b (hP hb)
    have h3 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have h2 : (A.card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h3
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hV := V_ge_exp (A.card : ℝ) (Nat.cast_nonneg _) (fun b => (A.card : ℝ) / (b : ℝ)) P hcond
  have hsum' : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) ≤ 18 * (A.card : ℝ) := by
    have e : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) = (A.card : ℝ) * ∑ b ∈ P, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hle : Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) ≤
      Real.exp (-(((A.card : ℝ) + 1) * ∑ b ∈ P, (A.card : ℝ) / (b : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ) ≤ (A.card : ℝ) + 1)
    linarith
  exact le_trans hle hV

theorem block_eps (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (P : Finset ℕ)
    (hP : P ⊆ W) (hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 18) (m : ℕ) :
    0 ≤ dens A.card P (cE m) ∧
      dens A.card P (cE m) / ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤
        (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
  obtain ⟨h0, hle⟩ := block_eps_num (A.card : ℝ) (Nat.cast_nonneg _) P hsum m
  have hV := block_V A N M' W hadm P hP 0 ⟨0, rfl⟩
  have hVe := block_V_exp A N M' W hadm P hP hsum
  refine ⟨h0, ?_⟩
  have h1 : Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      Real.exp (-(((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 ≤ Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hVe (Real.exp_pos (((A.card : ℝ) + 1) * (18 * (A.card : ℝ)))).le
    linarith
  have hQ : 0 ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hV.1]
  calc dens (A.card : ℝ) P (cE m)
      ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := hle
    _ ≤ (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          (Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ))) := le_mul_of_one_le_right hQ h2
    _ = (18 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by ring

/- ## Sparsity of pairwise coprime moduli (adapted from H1) -/

theorem lcmUpto_le (n : ℕ) : (Nat.lcmUpto n : ℝ) ≤ Real.exp (6 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (Nat.lcmUpto n : ℝ) := by exact_mod_cast Nat.lcmUpto_pos n
  rw [← Real.exp_log hpos]
  apply Real.exp_le_exp.mpr
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h4 : Real.log 4 + 4 ≤ 6 := by
    have : (0.6931471808 : ℝ) < 1 := by norm_num
    linarith
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith [mul_le_mul_of_nonneg_right h4 hn]

theorem prod_dvd_lcmUpto (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (n : ℕ)
    (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ n) : (∏ b ∈ W, b) ∣ Nat.lcmUpto n := by
  have hrel : (W : Set ℕ).Pairwise (fun a b : ℕ => IsRelPrime a b) := fun a ha b hb hab =>
    Nat.coprime_iff_isRelPrime.mp (hco ha hb hab)
  have hdvd : ∀ b ∈ W, (fun b : ℕ => b) b ∣ Nat.lcmUpto n := by
    intro b hb
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr (hW b hb))
  exact Finset.prod_dvd_of_isRelPrime hrel hdvd

theorem dyadic_card (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : (W.card : ℝ) * i ≤ 18 * 2 ^ i := by
  have hW' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ (i + 1) := fun b hb =>
    ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hW b hb).1), (hW b hb).2⟩
  have hnat : (2 ^ i) ^ W.card ≤ Nat.lcmUpto (2 ^ (i + 1)) := by
    calc (2 ^ i) ^ W.card ≤ ∏ b ∈ W, b :=
          Finset.pow_card_le_prod W (fun b => b) (2 ^ i) (fun b hb => (hW b hb).1.le)
      _ ≤ Nat.lcmUpto (2 ^ (i + 1)) :=
          Nat.le_of_dvd (Nat.lcmUpto_pos _) (prod_dvd_lcmUpto W hco _ hW')
  have hreal : ((2 : ℝ) ^ i) ^ W.card ≤ Real.exp (6 * (2 : ℝ) ^ (i + 1)) := by
    have h2 : (((2 ^ i) ^ W.card : ℕ) : ℝ) ≤ (Nat.lcmUpto (2 ^ (i + 1)) : ℝ) := by
      exact_mod_cast hnat
    have h3 := lcmUpto_le (2 ^ (i + 1))
    push_cast at h2 h3
    exact le_trans h2 h3
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_pow, Real.log_exp, Real.log_pow] at hlog
  have e : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by ring
  rw [e] at hlog
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hc : 0 ≤ (W.card : ℝ) * i := by positivity
  have h3 : (W.card : ℝ) * i * (2 / 3) ≤ (W.card : ℝ) * i * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le hc
  nlinarith

theorem dyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (i : ℕ) (hi : 1 ≤ i)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 / i := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hc := dyadic_card W hco i hW
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hle : ∀ b ∈ W, 1 / (b : ℝ) ≤ 1 / (2 : ℝ) ^ i := by
    intro b hb
    have h1 : (2 : ℝ) ^ i < b := by exact_mod_cast (hW b hb).1
    exact one_div_le_one_div_of_le hpos h1.le
  have hsum := Finset.sum_le_card_nsmul W (fun b => 1 / (b : ℝ)) (1 / (2 : ℝ) ^ i) hle
  rw [nsmul_eq_mul] at hsum
  have hfin : (W.card : ℝ) * (1 / (2 : ℝ) ^ i) ≤ 18 / i := by
    rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]
    linarith
  exact le_trans hsum hfin

theorem dyadic_cover (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) :
    ∃ i, i ∈ Ico (2 ^ j) (2 ^ (j + 1)) ∧ 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) := by
  have hp1 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  have hx1 : 2 ^ 2 ^ j ≤ b - 1 := by omega
  have hx0 : b - 1 ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 (b - 1) ≤ b - 1 := Nat.pow_log_le_self 2 hx0
  have hB : b - 1 < 2 ^ (Nat.log 2 (b - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi1 : 2 ^ j < Nat.log 2 (b - 1) + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (lt_of_le_of_lt hx1 hB)
  have hi2 : Nat.log 2 (b - 1) < 2 ^ (j + 1) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp
      (lt_of_le_of_lt hA (lt_of_lt_of_le (by omega) h2))
  exact ⟨Nat.log 2 (b - 1), Finset.mem_Ico.mpr ⟨by omega, hi2⟩, by omega, by omega⟩

theorem dyadic_split (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) (f : ℝ)
    (hf : 0 ≤ f) :
    f ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by
  obtain ⟨i, hI, hlt, hle⟩ := dyadic_cover j b h1 h2
  calc f = (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by rw [if_pos ⟨hlt, hle⟩]
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) :=
      Finset.single_le_sum (f := fun i => if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0)
        (fun k _ => by split_ifs <;> linarith) hI

theorem superdyadic_sum (W : Finset ℕ) (hco : (W : Set ℕ).Pairwise Nat.Coprime) (j : ℕ)
    (hW : ∀ b ∈ W, 2 ^ 2 ^ j < b ∧ b ≤ 2 ^ 2 ^ (j + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 18 := by
  have hstep : ∀ b ∈ W, (1 / (b : ℝ)) ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := by
    intro b hb
    exact dyadic_split j b (hW b hb).1 (hW b hb).2 _ (by positivity)
  have hsum : ∑ b ∈ W, (1 / (b : ℝ)) ≤ ∑ b ∈ W, ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_comm] at hsum
  have hblock : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      ∑ b ∈ W, (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) ≤ 18 / 2 ^ j := by
    intro i hI
    have hI' : 2 ^ j ≤ i := (Finset.mem_Ico.mp hI).1
    have hpos : 1 ≤ i := le_trans Nat.one_le_two_pow hI'
    have hd := dyadic_sum (W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)))
      (Set.Pairwise.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hco) i hpos
      (fun b hb => (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter]
    have hcast : (2 : ℝ) ^ j ≤ (i : ℝ) := by exact_mod_cast hI'
    calc ∑ b ∈ W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)), (1 / (b : ℝ))
        ≤ 18 / (i : ℝ) := hd
      _ ≤ 18 / 2 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  have hc : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  calc ∑ b ∈ W, (1 / (b : ℝ))
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ b ∈ W,
          (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := hsum
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (18 / 2 ^ j : ℝ) := Finset.sum_le_sum hblock
    _ = 18 := by
      rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
      push_cast; field_simp

theorem blk_sum (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W) (j : ℕ) :
    ∑ b ∈ blk W j, (1 / (b : ℝ)) ≤ 18 := by
  have hsub : blk W j ⊆ W := Finset.filter_subset _ _
  have hco : (blk W j : Set ℕ).Pairwise Nat.Coprime :=
    Set.Pairwise.mono (Finset.coe_subset.mpr hsub) hadm.2.1
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hlo0 : lo 0 = 0 := by unfold lo; rw [if_pos rfl]
    have hhi0 : hi 0 = 4 := by unfold hi; norm_num
    have hI : blk W 0 ⊆ Icc 1 4 := by
      intro b hb
      unfold blk at hb
      obtain ⟨hbW, hb1, hb2⟩ := Finset.mem_filter.mp hb
      rw [hlo0] at hb1; rw [hhi0] at hb2
      have hN := (hadm.2.2 b hbW).1
      exact Finset.mem_Icc.mpr ⟨by omega, hb2⟩
    have hcard : (blk W 0).card ≤ 4 := by
      have h := Finset.card_le_card hI
      rw [Nat.card_Icc] at h; omega
    have hle1 : ∀ b ∈ blk W 0, 1 / (b : ℝ) ≤ 1 := by
      intro b hb
      have hbW := hsub hb
      have hN := (hadm.2.2 b hbW).1
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      rw [div_le_iff₀ (by linarith)]; linarith
    have h := Finset.sum_le_card_nsmul (blk W 0) (fun b => 1 / (b : ℝ)) 1 hle1
    rw [nsmul_eq_mul, mul_one] at h
    have hc : ((blk W 0).card : ℝ) ≤ 4 := by exact_mod_cast hcard
    linarith
  · have hlo : lo j = 2 ^ 2 ^ j := by unfold lo; rw [if_neg (by omega)]
    refine superdyadic_sum (blk W j) hco j (fun b hb => ?_)
    unfold blk at hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [hlo] at hb1
    exact ⟨hb1, hb2⟩

theorem blk_sub (W : Finset ℕ) (j : ℕ) : blk W j ⊆ W := Finset.filter_subset _ _

theorem blk_disj (W : Finset ℕ) (i j : ℕ) (hij : i ≠ j) : Disjoint (blk W i) (blk W j) := by
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    unfold blk at hbp hbq
    have h1 := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have hq : q ≠ 0 := by omega
    have hlo : lo q = 2 ^ 2 ^ q := by unfold lo; rw [if_neg hq]
    have hle : hi p ≤ lo q := by
      rw [hlo]; unfold hi
      have h3 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_le_pow_right (by norm_num) h3
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

theorem blk_cover_aux1 (b : ℕ) (hb : 1 ≤ b) (m : ℕ) :
    b ≤ 2 ^ 2 ^ (m + 1) → ∃ j, j < m + 1 ∧ lo j < b ∧ b ≤ hi j := by
  induction m with
  | zero =>
    intro hm
    refine ⟨0, by norm_num, ?_, hm⟩
    show (if (0 : ℕ) = 0 then 0 else 2 ^ 2 ^ 0) < b
    rw [if_pos rfl]; omega
  | succ m ih =>
    intro hm
    by_cases h : b ≤ 2 ^ 2 ^ (m + 1)
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨m + 1, by omega, ?_, hm⟩
      unfold lo; rw [if_neg (by omega)]; omega

theorem blk_cover (W : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) (hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n) :
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, h1, h2⟩ := blk_cover_aux1 b (hW b hb).1 m (hW b hb).2
  exact ⟨j, hj, by unfold blk; exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩

theorem blk_card (W : Finset ℕ) (j : ℕ) : (blk W j).card ≤ hi j := by
  have hsub : blk W j ⊆ Ioc (lo j) (hi j) := by
    intro b hb
    unfold blk at hb
    rw [Finset.mem_filter] at hb
    exact Finset.mem_Ioc.mpr hb.2
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at h1
  omega

theorem prod_blk (W : Finset ℕ) (n : ℕ) (hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ) : ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

theorem pow_fact_le (s : ℝ) (hs : 0 ≤ s) (q0 q : ℕ) (h0 : 2 * s ≤ q0) (hq : q0 ≤ q) :
    s ^ q / (q.factorial : ℝ) ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Real.pow_div_factorial_le_exp s hs q0
    have e : Real.exp s * 2 ^ q0 / 2 ^ q0 = Real.exp s := by field_simp
    rw [e]; exact h
  | succ q hq ih =>
    have hfac : s ^ (q + 1) / ((q + 1).factorial : ℝ) = s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1)) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hqR : (q0 : ℝ) ≤ q := by exact_mod_cast hq
    have hratio : s / ((q : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hnn : 0 ≤ s / ((q : ℝ) + 1) := by positivity
    have hE : 0 ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by positivity
    rw [hfac]
    calc s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1))
        ≤ (Real.exp s * 2 ^ q0 / 2 ^ q) * (1 / 2) := mul_le_mul ih hratio hnn hE
      _ = Real.exp s * 2 ^ q0 / 2 ^ (q + 1) := by rw [pow_succ]; field_simp

theorem geom_tail (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ (n + 1 - j)
        = 1 / 4 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) + 1 / 4 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]; ring
      · simp
    rw [key]; linarith

theorem exists_params (g : ℕ) :
    ∃ q0 a : ℕ, 2 * (18 * (g : ℝ)) ≤ q0 ∧ q0 ≤ 2 * a + 1 ∧
      Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a) := by
  obtain ⟨a0, ha0⟩ := pow_unbounded_of_one_lt
    (Real.exp (((g : ℝ) + 2) * (18 * (g : ℝ))) * 2 ^ (36 * g)) (by norm_num : (1 : ℝ) < 4)
  refine ⟨36 * g, a0 + 36 * g, ?_, by omega, ?_⟩
  · push_cast; linarith
  · have h4 : (4 : ℝ) ^ a0 ≤ 4 ^ (a0 + 36 * g) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (2 : ℝ) ^ (2 * (a0 + 36 * g)) = 4 ^ (a0 + 36 * g) := by rw [pow_mul]; norm_num
    rw [e]; linarith

theorem ratio_term_upper (s G : ℝ) (hs : 0 ≤ s) (q0 a n j : ℕ) (h0 : 2 * s ≤ q0)
    (ha1 : q0 ≤ 2 * a + 1) (ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    s ^ (2 * (a + (n - j)) + 2) / ((2 * (a + (n - j)) + 2).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
  have hq : q0 ≤ 2 * (a + (n - j)) + 2 := by omega
  have h1 := pow_fact_le s hs q0 (2 * (a + (n - j)) + 2) h0 hq
  have hE : Real.exp s * Real.exp ((G + 1) * s) = Real.exp ((G + 2) * s) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 ≤ Real.exp ((G + 1) * s) := (Real.exp_pos _).le
  have h4 : (4 : ℝ) ^ (n - j) = 2 ^ (2 * (n - j)) := by rw [pow_mul]; norm_num
  have hpow : (2 : ℝ) ^ (2 * (a + (n - j)) + 2) = 2 ^ (2 * a) * 4 * 4 ^ (n - j) := by
    rw [h4]; ring
  calc s ^ (2 * (a + (n - j)) + 2) / ((2 * (a + (n - j)) + 2).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ (Real.exp s * 2 ^ q0 / 2 ^ (2 * (a + (n - j)) + 2)) * Real.exp ((G + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = Real.exp ((G + 2) * s) * 2 ^ q0 / 2 ^ (2 * (a + (n - j)) + 2) := by
        rw [← hE]; ring
    _ ≤ 2 ^ (2 * a) / 2 ^ (2 * (a + (n - j)) + 2) := by gcongr
    _ = 1 / 4 * (1 / 4 : ℝ) ^ (n - j) := by rw [hpow, one_div_pow]; field_simp
    _ ≤ 1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
        have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (n - j) := by positivity
        linarith

theorem exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

theorem dens_prod_upper (A : Finset ℕ) (N M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (n q0 a : ℕ) (hn : 1 ≤ n) (hWn : ∀ b ∈ W, b ≤ 2 ^ 2 ^ n)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)) :
    ∏ j ∈ range n, dens A.card (blk W j) (cU (mm (a + 1) n j)) ≤
      2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWn b hb⟩
  have hcov := blk_cover W n hn hn'
  have hWeq : ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) =
      ∏ j ∈ range n, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) :=
    (prod_blk W n hcov _).symm
  let Vj : ℕ → ℝ := fun j => ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ))
  let ej : ℕ → ℝ := fun j => dens A.card (blk W j) (cE (2 * (a + (n - j)) + 1))
  have hVpos : ∀ j, 0 < Vj j := fun j =>
    (block_V A N M' W hadm (blk W j) (blk_sub W j) 0 ⟨0, rfl⟩).1
  have hfactor : ∀ j, dens A.card (blk W j) (cU (mm (a + 1) n j)) ≤
      Vj j * Real.exp (ej j / Vj j) := by
    intro j
    have hm_eq : mm (a + 1) n j = (2 * (a + (n - j)) + 1) + 1 := by unfold mm; omega
    have hodd : Odd (2 * (a + (n - j)) + 1) := ⟨a + (n - j), by ring⟩
    have hdu := block_dens_upper A N M' W hadm (blk W j) (blk_sub W j) _ hodd
    rw [← hm_eq] at hdu
    have hexp : 1 + ej j / Vj j ≤ Real.exp (ej j / Vj j) := by
      linarith [Real.add_one_le_exp (ej j / Vj j)]
    have hmul : Vj j * (1 + ej j / Vj j) = Vj j + ej j := by
      have hne : Vj j ≠ 0 := (hVpos j).ne'
      field_simp
    calc dens A.card (blk W j) (cU (mm (a + 1) n j))
        ≤ Vj j + ej j := hdu
      _ = Vj j * (1 + ej j / Vj j) := hmul.symm
      _ ≤ Vj j * Real.exp (ej j / Vj j) := mul_le_mul_of_nonneg_left hexp (hVpos j).le
  have hdens_nn : ∀ j, 0 ≤ dens A.card (blk W j) (cU (mm (a + 1) n j)) := fun j =>
    le_trans (hVpos j).le
      (block_V A N M' W hadm (blk W j) (blk_sub W j) (mm (a + 1) n j) (mm_even (a + 1) n j)).2
  have hsum_eps : ∑ j ∈ range n, ej j / Vj j ≤ 1 / 2 := by
    calc ∑ j ∈ range n, ej j / Vj j
        ≤ ∑ j ∈ range n, (18 * (A.card : ℝ)) ^ (2 * (a + (n - j)) + 2) /
            ((2 * (a + (n - j)) + 2).factorial : ℝ) *
              Real.exp (((A.card : ℝ) + 1) * (18 * (A.card : ℝ))) := by
          apply Finset.sum_le_sum
          intro j _
          exact (block_eps A N M' W hadm (blk W j) (blk_sub W j) (blk_sum A N M' W hadm j)
            (2 * (a + (n - j)) + 1)).2
      _ ≤ ∑ j ∈ range n, 1 / 2 * (1 / 4 : ℝ) ^ (n - j) :=
          Finset.sum_le_sum fun j _ =>
            ratio_term_upper (18 * (A.card : ℝ)) (A.card : ℝ) (by positivity) q0 a n j h0 ha1 ha2
      _ = 1 / 2 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) := by rw [Finset.mul_sum]
      _ ≤ 1 / 2 * (1 / 3) := mul_le_mul_of_nonneg_left (geom_tail n) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hVprod_nn : 0 ≤ ∏ j ∈ range n, Vj j := Finset.prod_nonneg (fun j _ => (hVpos j).le)
  calc ∏ j ∈ range n, dens A.card (blk W j) (cU (mm (a + 1) n j))
      ≤ ∏ j ∈ range n, (Vj j * Real.exp (ej j / Vj j)) :=
        Finset.prod_le_prod (fun j _ => hdens_nn j) (fun j _ => hfactor j)
    _ = (∏ j ∈ range n, Vj j) * Real.exp (∑ j ∈ range n, ej j / Vj j) := by
        rw [Finset.prod_mul_distrib, Real.exp_sum]
    _ ≤ (∏ j ∈ range n, Vj j) * Real.exp (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_eps) hVprod_nn
    _ ≤ (∏ j ∈ range n, Vj j) * 2 := mul_le_mul_of_nonneg_left exp_half_le_two hVprod_nn
    _ = 2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by rw [← hWeq]; ring

theorem prod_Ioc_choose (g y : ℕ) (hgy : g ≤ y) :
    (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) = 1 := by
  induction y, hgy using Nat.le_induction with
  | base => simp
  | succ y hgy ih =>
    have hyne : (y : ℝ) + 1 ≠ 0 := by positivity
    have hc : (y.choose g : ℝ) * ((y : ℝ) + 1) = ((y + 1).choose g : ℝ) * ((y : ℝ) + 1 - g) := by
      have h := Nat.choose_mul_succ_eq y g
      have h' : ((y.choose g * (y + 1) : ℕ) : ℝ) = (((y + 1).choose g * (y + 1 - g) : ℕ) : ℝ) := by
        rw [h]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : g ≤ y + 1)] at h'
      push_cast at h'
      linear_combination h'
    rw [Finset.prod_Ioc_succ_top hgy]
    have key : (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ) = (y.choose g : ℝ) := by
      push_cast
      rw [one_sub_div hyne, div_mul_eq_mul_div, div_eq_iff hyne]
      linear_combination (-1 : ℝ) * hc
    calc (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ))
          * ((y + 1).choose g : ℝ)
        = (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) *
            ((1 - (g : ℝ) / ((y + 1 : ℕ) : ℝ)) * ((y + 1).choose g : ℝ)) := by ring
      _ = 1 := by rw [key]; exact ih

theorem V_ge (g y : ℕ) (hy : 1 ≤ y) (W : Finset ℕ) (hW : ∀ b ∈ W, g < b ∧ b ≤ y) :
    1 ≤ (y : ℝ) ^ g * ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
  by_cases hgy : g ≤ y
  · have hsub : W ⊆ Ioc g y := fun b hb => Finset.mem_Ioc.mpr (hW b hb)
    have hfac : ∀ b : ℕ, g < b → 0 ≤ 1 - (g : ℝ) / (b : ℝ) := by
      intro b hb
      have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
      have hgb : (g : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.le
      have : (g : ℝ) / (b : ℝ) ≤ 1 := (div_le_one hbpos).mpr hgb
      linarith
    have hprod : ∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ)) ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) := by
      apply Finset.prod_le_prod_of_subset_of_le_one hsub
      · intro b hb; exact hfac b (Finset.mem_Ioc.mp hb).1
      · intro b _ _
        have : (0 : ℝ) ≤ (g : ℝ) / (b : ℝ) := by positivity
        linarith
    have hPW0 : 0 ≤ ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) :=
      Finset.prod_nonneg fun b hb => hfac b (hW b hb).1
    have hC := prod_Ioc_choose g y hgy
    have hCle : ((y.choose g : ℕ) : ℝ) ≤ (y : ℝ) ^ g := by exact_mod_cast Nat.choose_le_pow y g
    have hC0 : (0 : ℝ) ≤ (y.choose g : ℝ) := Nat.cast_nonneg _
    have h1 : (∏ b ∈ Ioc g y, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) :=
      mul_le_mul_of_nonneg_right hprod hC0
    have h2 : (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y.choose g : ℝ) ≤
        (∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ))) * (y : ℝ) ^ g :=
      mul_le_mul_of_nonneg_left hCle hPW0
    rw [hC] at h1
    linarith
  · have hempty : ∏ b ∈ W, (1 - (g : ℝ) / (b : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro b hb; exfalso; have := hW b hb; omega
    rw [hempty, mul_one]
    exact one_le_pow₀ (by exact_mod_cast hy)

/-- Packaged upper-bound sieve on `range L` with double-exponential cutoff `2 ^ 2 ^ k`. -/
theorem upper_sieve_core (A : Finset ℕ) (N s M' : ℕ) (W : Finset ℕ) (hadm : Adm A N M' W)
    (k q0 a L : ℕ) (hk : 1 ≤ k) (hWk : ∀ b ∈ W, b ≤ 2 ^ 2 ^ k)
    (h0 : 2 * (18 * (A.card : ℝ)) ≤ q0) (ha1 : q0 ≤ 2 * a + 1)
    (ha2 : Real.exp (((A.card : ℝ) + 2) * (18 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a))
    (hL : (2 ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) ≤ L) :
    ((siftR A s M' W L).card : ℝ) ≤
      3 * (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
  have hk' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ k := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWk b hb⟩
  have hcov := blk_cover W k hk hk'
  have hup := sieve_upper A N s M' W hadm (blk W) k (blk_sub W) (blk_disj W) hcov
    (fun j => mm (a + 1) k j) (fun j => mm_even (a + 1) k j) L
  have hdens := dens_prod_upper A N M' W hadm k q0 a hk hWk h0 ha1 ha2
  have hmass : ∏ j ∈ range k, mass A.card (blk W j) (cU (mm (a + 1) k j)) ≤
      ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) := by
    have h1 : ∏ j ∈ range k, mass A.card (blk W j) (cU (mm (a + 1) k j)) ≤
        ∏ j ∈ range k, (1 + (A.card : ℝ) * ((blk W j).card : ℝ)) ^ (mm (a + 1) k j + 1) :=
      Finset.prod_le_prod (fun j _ => mass_nonneg _ (Nat.cast_nonneg _) _ _)
        (fun j _ => mass_cU_le _ (Nat.cast_nonneg _) _ _)
    have h2 := rem_bound A.card (a + 1) k (blk W) (blk_card W)
    have heq : 2 * (A.card + 1) * (2 * (a + 1) + 5) = 2 * (A.card + 1) * (2 * a + 7) := by ring
    rw [heq] at h2
    exact le_trans h1 h2
  have hV := V_ge A.card (2 ^ 2 ^ k) Nat.one_le_two_pow W
    (fun b hb => ⟨adm_card_lt A N M' W hadm b hb, hWk b hb⟩)
  have hLR : ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hrem_le : ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) ≤
      (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have hV0 : 0 ≤ ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
      apply Finset.prod_nonneg
      intro b hb
      have h1 : A.card < b := adm_card_lt A N M' W hadm b hb
      have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
      have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h2
      linarith [(div_le_one hb0).mpr h2.le]
    have hpow0 : (0 : ℝ) ≤ ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) := by positivity
    calc ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7))
        ≤ ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7)) *
            (((2 ^ 2 ^ k : ℕ) : ℝ) ^ A.card * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ))) :=
          le_mul_of_one_le_right hpow0 hV
      _ = ((2 : ℝ) ^ 2 ^ k) ^ (2 * (A.card + 1) * (2 * a + 7) + A.card) *
            ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) := by
          push_cast; rw [pow_add]; ring
      _ ≤ (L : ℝ) * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) :=
          mul_le_mul_of_nonneg_right hLR hV0
  have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hmain := mul_le_mul_of_nonneg_left hdens hLnn
  linarith


end PowerfreeUpperSieve
end

section
open Finset Real
open scoped Classical
namespace PowerfreeProgressions

private theorem harmonic_product (z : ℕ) :
    Real.log ((z+1:ℕ):ℝ) * (∏ q ∈ (z+1).primesBelow, (1 - (q:ℝ)⁻¹)) ≤ 1 := by
  let f := fun n : ℕ => (n:ℝ)⁻¹
  have hv {p : ℕ} (hp : p.Prime) : |(p:ℝ)⁻¹| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h (p : ℕ) (hp : p.Prime) : Summable (fun n : ℕ => ‖f (p^n)‖) := by
    apply Summable.norm
    simpa [f, inv_pow] using summable_geometric_of_abs_lt_one (hv hp)
  obtain ⟨_,hs⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := f) (by simp [f]) (fun _ => by simp [f,mul_comm]) (fun hp => h _ hp) (z+1)
  have hgeom (p : ℕ) (hp : p.Prime) : ∑' n : ℕ, f (p^n) = (1-(p:ℝ)⁻¹)⁻¹ := by
    simpa [f,inv_pow] using (hasSum_geometric_of_abs_lt_one (hv hp)).tsum_eq
  let S := (Icc 1 z).subtype (· ∈ (z+1).smoothNumbers)
  have hh := hs.summable.sum_le_tsum S (fun n _ => by dsimp [f]; positivity)
  rw [hs.tsum_eq] at hh
  change ∑ q ∈ (Icc 1 z).subtype (· ∈ (z+1).smoothNumbers), f q ≤ _ at hh
  rw [Finset.sum_subtype_of_mem f (fun n hn => Nat.mem_smoothNumbers_of_lt (mem_Icc.mp hn).1
    (Nat.lt_succ_of_le (mem_Icc.mp hn).2))] at hh
  have he : (∏ p ∈ (z+1).primesBelow, ∑' n : ℕ, f (p^n)) =
      (∏ p ∈ (z+1).primesBelow, (1 - (p:ℝ)⁻¹))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact prod_congr rfl (fun p hp => hgeom p (Nat.prime_of_mem_primesBelow hp))
  rw [he] at hh
  have hharm : Real.log ((z+1:ℕ):ℝ) ≤ ∑ q ∈ Icc 1 z, f q := by
    simpa [harmonic_eq_sum_Icc, f] using log_add_one_le_harmonic z
  have hpos : 0 < ∏ p ∈ (z+1).primesBelow, (1 - (p:ℝ)⁻¹) := by
    exact prod_pos fun p hp => sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (hv (Nat.prime_of_mem_primesBelow hp)))
  exact (le_div_iff₀ hpos).mp (by simpa only [one_div] using hharm.trans hh)

private theorem euler_erase (z p : ℕ) (hp : p.Prime) :
    Real.log ((z+1:ℕ):ℝ) * (∏ q ∈ (z+1).primesBelow.erase p, (1-(q:ℝ)⁻¹)) ≤ 2 := by
  by_cases hm : p ∈ (z+1).primesBelow
  · have h := harmonic_product z
    rw [← Finset.prod_erase_mul _ _ hm] at h
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hi : (p:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr
    have hex : 0 ≤ (∏ q ∈ (z+1).primesBelow.erase p, (1-(q:ℝ)⁻¹)) := by
      apply prod_nonneg
      intro q hq
      have hq2 := (Nat.prime_of_mem_primesBelow (Finset.mem_of_mem_erase hq)).two_le
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q)))
    have hlog : 0 ≤ Real.log ((z+1:ℕ):ℝ) := Real.log_nonneg (by norm_cast; omega)
    nlinarith [mul_nonneg (mul_nonneg hlog hex) (sub_nonneg.mpr hi)]
  · rw [erase_eq_of_notMem hm]
    linarith [harmonic_product z]

/-- A uniform progression estimate for prime-power moduli. The lower cutoff
is the largest sieving prime, and the period may vary with the interval. -/
theorem ap_sift {p j a k L : ℕ} (hp : p.Prime) (ha : 0 < a) (hk : 1 ≤ k)
    (hL : (2 ^ 2 ^ k : ℕ)^829 ≤ L) :
    (((range L).filter fun i => 2 ^ 2 ^ k < a+p^j*i ∧ (a+p^j*i).Prime).card : ℝ)
      * Real.log (((2 ^ 2 ^ k:ℕ)+1:ℕ):ℝ) ≤ 6*L := by
  let z : ℕ := 2^2^k
  let W := (z+1).primesBelow.erase p
  let A : Finset ℕ := {1}
  have hw (b : ℕ) (hb : b ∈ W) : b.Prime ∧ b ≤ z ∧ b ≠ p := by
    have hm := Finset.mem_of_mem_erase hb
    exact ⟨Nat.prime_of_mem_primesBelow hm, Nat.le_of_lt_succ (Nat.lt_of_mem_primesBelow hm),
      Finset.ne_of_mem_erase hb⟩
  have hadm : PowerfreeUpperSieve.Adm A 1 (p^j) W := by
    refine ⟨by simp [A],?_,?_⟩
    · intro b hb c hc hbc
      exact (Nat.coprime_primes (hw b hb).1 (hw c hc).1).mpr hbc
    · intro b hb
      exact ⟨(hw b hb).1.one_lt, ((Nat.coprime_primes hp (hw b hb).1).mpr (hw b hb).2.2.symm).pow_left j⟩
  have he54 : Real.exp (54:ℝ) ≤ 3^54 := by
    rw [show (54:ℝ) = (54:ℕ)*1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hconst : Real.exp (54:ℝ) * 2^36 ≤ 2^200 :=
    (mul_le_mul_of_nonneg_right he54 (by positivity)).trans (by norm_num)
  have est := PowerfreeUpperSieve.upper_sieve_core A 1 (a-1) (p^j) W hadm k 36 100 L hk
    (fun b hb => (hw b hb).2.1) (by norm_num [A]) (by norm_num)
    (by norm_num [A] at hconst ⊢; exact hconst) (by simpa [A] using hL)
  have hsub : ((range L).filter fun i => z < a+p^j*i ∧ (a+p^j*i).Prime) ⊆
      PowerfreeUpperSieve.siftR A (a-1) (p^j) W L := by
    intro i hi
    obtain ⟨hr,hgt,hprime⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hr,fun b hb u hu hdiv => ?_⟩
    have hu1 : u=1 := mem_singleton.mp hu
    have he : u+(a-1) = a := by omega
    rw [he] at hdiv
    have he' := (hprime.eq_one_or_self_of_dvd _ hdiv).resolve_left (hw b hb).1.ne_one
    have := (hw b hb).2.1
    omega
  have hbound := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub)
  have hLOG : 0 ≤ Real.log ((z+1:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 z)
  have e := mul_le_mul_of_nonneg_right (hbound.trans est) hLOG
  have heuler := euler_erase z p hp
  simp only [A,card_singleton,Nat.cast_one,one_div] at e
  change _ * Real.log ((z+1:ℕ):ℝ) ≤ _
  dsimp [W] at e
  nlinarith [mul_le_mul_of_nonneg_left heuler (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

end PowerfreeProgressions
end

section
open Finset Real OMA.S_arxiv_2106_14953
namespace PowerfreeMedium
open scoped Classical

def fibre (X z m p : ℕ) : Finset ℕ :=
  (Icc 1 (X/m)).filter fun q => q.Prime ∧ z^1000 < q ∧ m.Coprime q ∧ p^4 ∣ s (m*q)

private theorem fibre_properties {X z m p q : ℕ} (hq : q ∈ fibre X z m p) :
    q.Prime ∧ z^1000 < q ∧ m.Coprime q ∧ p^4 ∣ s (m*q) := (mem_filter.mp hq).2

theorem fibre_upper {p j t k X : ℕ} (hp : p.Prime) (hj : j < 4) (ht : 0 < t)
    (hk : 1 ≤ k) (hpz : p ≤ (2:ℕ)^2^k)
    (hg : (p^4).gcd (s (p^j*t)) = p^j) :
    ((fibre X (2^2^k) (p^j*t) p).card : ℝ) * Real.log (((2^2^k:ℕ)+1:ℕ):ℝ)
      ≤ 12*(X:ℝ)/((t:ℝ)*(p:ℝ)^4) := by
  let z : ℕ := 2^2^k
  let m := p^j*t
  let D := p^(4-j)
  let L := X/(t*p^4)+1
  let F := fibre X z m p
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) ht
  have hD : 0 < D := pow_pos hp.pos _
  have hpow : p^j*D=p^4 := by rw [← pow_add, Nat.add_sub_of_le hj.le]
  have hDX : m*D=t*p^4 := by dsimp [m]; rw [mul_right_comm, hpow, mul_comm]
  have hzt : 1 ≤ z := Nat.one_le_two_pow
  by_cases hn : F.Nonempty
  · obtain ⟨q₀,hq₀⟩ := hn
    let a := q₀ % D
    have hq₀p := fibre_properties hq₀
    have hpD : p ∣ D := dvd_pow_self _ (by dsimp; omega)
    have hpq₀ : p < q₀ := (hpz.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) _)).trans_lt hq₀p.2.1
    have ha : 0 < a := by
      by_contra! he
      have hdiv := hpD.trans (Nat.dvd_of_mod_eq_zero (by simpa [a] using he))
      exact hpq₀.ne ((hq₀p.1.eq_one_or_self_of_dvd _ hdiv).resolve_left hp.ne_one)
    have hmq₀ : m*q₀ ≤ X := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hm).mp (mem_Icc.mp (mem_filter.mp hq₀).1).2
    have hzD : D ≤ z^4 := (Nat.pow_le_pow_left hpz _).trans (Nat.pow_le_pow_right hzt (Nat.sub_le _ _))
    have hzL : z^829 ≤ X/(t*p^4) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos ht (pow_pos hp.pos _))).mpr
      rw [← hDX, ← mul_assoc, mul_right_comm, mul_comm (z^829*D)]
      apply (Nat.mul_le_mul_left m _).trans hmq₀
      calc
        z^829*D ≤ z^829*z^4 := Nat.mul_le_mul_left _ hzD
        _ = z^833 := (pow_add z 829 4).symm
        _ ≤ z^1000 := Nat.pow_le_pow_right hzt (by decide)
        _ ≤ q₀ := hq₀p.2.1.le
    let I := (range L).filter fun i => z < a+D*i ∧ (a+D*i).Prime
    have hrepr (q : ℕ) (hq : q ∈ F) : a + D*(q/D) = q := by
      obtain ⟨hqp,_,hmq,hqd⟩ := fibre_properties hq
      have hmod := PowerfreeAliquot.prime_fibre_modEq (pow_pos hp.pos 4) hqp hq₀p.1 hmq hq₀p.2.2.1 hqd hq₀p.2.2.2
      rw [hg,show p^4 / p^j = D by rw [← hpow,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]] at hmod
      change q % D = q₀ % D at hmod
      change q₀ % D + D*(q/D) = q
      rw [← hmod, Nat.mod_add_div]
    have hmap (q : ℕ) (hq : q ∈ F) : q/D ∈ I := by
      dsimp only [I]
      rw [mem_filter, hrepr q hq]
      have hqX := (mem_Icc.mp (mem_filter.mp hq).1).2
      have hi := Nat.div_le_div_right (c := D) hqX
      rw [Nat.div_div_eq_div_mul, hDX] at hi
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le hi), ?_,(fibre_properties hq).1⟩
      exact (Nat.le_self_pow (by decide : 1000 ≠ 0) z).trans_lt (fibre_properties hq).2.1
    have hcard := Finset.card_le_card_of_injOn (fun q => q / D) hmap (by
      intro u hu v hv huv
      change u/D = v/D at huv
      exact (hrepr u hu).symm.trans ((congrArg (fun i => a+D*i) huv).trans (hrepr v hv)))
    have hmult := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hcard)
      (Real.log_nonneg (show (1:ℝ) ≤ ((z+1:ℕ):ℝ) by exact_mod_cast Nat.le_add_left 1 z))
    have hs := PowerfreeProgressions.ap_sift (j := 4-j) hp ha hk (L := L) (Nat.le_succ_of_le hzL)
    have hpos : 0 < t*p^4 := Nat.mul_pos ht (pow_pos hp.pos _)
    have htX : t*p^4 ≤ X := (Nat.one_le_div_iff hpos).mp ((Nat.one_le_pow _ _ hzt).trans hzL)
    have htr : (0:ℝ) < t * (p:ℝ)^4 := by exact_mod_cast hpos
    have hfrac : (1:ℝ) ≤ X/((t:ℝ)*p^4) := (one_le_div htr).mpr (by exact_mod_cast htX)
    have hLreal : (L:ℝ) ≤ (X:ℝ)/((t:ℝ)*p^4)+1 := by
      dsimp [L]; push_cast
      apply add_le_add_left
      calc
        _ ≤ (X:ℝ)/((t*p^4:ℕ):ℝ) := Nat.cast_div_le
        _ = _ := by push_cast; rfl
    change (F.card:ℝ)*Real.log ((z+1:ℕ):ℝ) ≤ _
    have hb : (F.card:ℝ)*Real.log ((z+1:ℕ):ℝ) ≤ 6*L := hmult.trans hs
    rw [mul_div_assoc]
    linarith
  · have hFE := Finset.not_nonempty_iff_eq_empty.mp hn
    change (F.card:ℝ)*_ ≤ _
    rw [hFE]; simp; positivity
def hasLargeUnitaryPrime (z n : ℕ) : Prop :=
  ∃ m q : ℕ, n=m*q ∧ q.Prime ∧ z^1000 < q ∧ m.Coprime q

noncomputable def slice (X z p : ℕ) : Finset ℕ := (Ioc 0 X).filter fun n =>
  hasLargeUnitaryPrime z n ∧ p^4 ∣ s n ∧ ¬p^4 ∣ n

theorem slice_bound {p k X : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hpz : p ≤ (2:ℕ)^2^k) :
    ((slice X (2^2^k) p).card : ℝ)*Real.log (((2^2^k:ℕ)+1:ℕ):ℝ)
      ≤ 48*(X:ℝ)/(p:ℝ)^4 * (harmonic X : ℝ) := by
  let z : ℕ := 2^2^k
  let F (j t : ℕ) : Finset ℕ := if (p^4).gcd (s (p^j*t)) = p^j then
    (fibre X z (p^j*t) p).image ((p^j*t)*·) else ∅
  let I := Icc 1 X
  have hcover : slice X z p ⊆ (range 4).biUnion fun j => I.biUnion (F j) := by
    intro n hn
    obtain ⟨hr,⟨m,q,hen,hq,hz,hco⟩,hd,hnd⟩ := mem_filter.mp hn
    have hmn : 0 < m := by
      have := (mem_Ioc.mp hr).1; rw [hen] at this; exact Nat.pos_of_mul_pos_right this
    rw [hen] at hd hnd
    obtain ⟨j,hj,hg⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^4) (s m))
    have hdvd := PowerfreeAliquot.gcd_dvd_complement hq hco hd
    rw [hg] at hdvd
    have hj' : j < 4 := by
      apply lt_of_le_of_ne hj
      rintro rfl; exact hnd (dvd_mul_of_dvd_left hdvd _)
    obtain ⟨t,ht⟩ := hdvd
    subst m
    have hpos := Nat.pos_of_mul_pos_left hmn
    have hqX : p^j*t*q ≤ X := hen ▸ (mem_Ioc.mp hr).2
    have htX : t ≤ X := by
      have e₁ : t ∣ p^j*t*q := dvd_mul_of_dvd_left (dvd_mul_left t _) _
      exact (Nat.le_of_dvd (Nat.mul_pos hmn hq.pos) e₁).trans hqX
    refine mem_biUnion.mpr ⟨j,mem_range.mpr hj',mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨hpos,htX⟩,?_⟩⟩
    dsimp only [F]; rw [if_pos hg]
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.pos,?_⟩, hq,hz,hco,hd⟩,hen.symm⟩
    exact (Nat.le_div_iff_mul_le hmn).mpr (by simpa [mul_comm] using hqX)
  have hc : (slice X z p).card ≤ ∑ j ∈ range 4, ∑ t ∈ I, (F j t).card :=
    (card_le_card hcover).trans (card_biUnion_le.trans (sum_le_sum fun j _ => card_biUnion_le))
  let l := Real.log ((z+1:ℕ):ℝ)
  have hl : 0 ≤ l := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 z)
  have hsingle (j : ℕ) (hj : j ∈ range 4) (t : ℕ) (ht : t ∈ I) :
      ((F j t).card:ℝ)*l ≤ 12*X/((t:ℝ)*(p:ℝ)^4) := by
    dsimp only [F]
    split_ifs with hg
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr card_image_le) hl).trans
        (fibre_upper hp (mem_range.mp hj) (mem_Icc.mp ht).1 hk hpz hg)
    · simp; positivity
  have hct : ((slice X z p).card:ℝ) ≤ ∑ j ∈ range 4, ∑ t ∈ I, ((F j t).card:ℝ) := by exact_mod_cast hc
  have hh : (∑ t ∈ I, (t:ℝ)⁻¹) = (harmonic X : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; rfl
  calc
    _ ≤ (∑ j ∈ range 4, ∑ t ∈ I, ((F j t).card:ℝ))*l := mul_le_mul_of_nonneg_right hct hl
    _ = ∑ j ∈ range 4, ∑ t ∈ I, ((F j t).card:ℝ)*l := by simp_rw [sum_mul]
    _ ≤ ∑ _j ∈ range 4, ∑ t ∈ I, 12*X/((t:ℝ)*(p:ℝ)^4) := by
      exact sum_le_sum fun j hj => sum_le_sum fun t ht => hsingle j hj t ht
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      have e (t : ℕ) : 12*X/((t:ℝ)*(p:ℝ)^4) = (12*X/(p:ℝ)^4) * (t:ℝ)⁻¹ := by ring
      simp_rw [e]
      rw [← mul_sum,hh]
      push_cast
      ring

end PowerfreeMedium
end

section
/-! The factorial lower bound for the prime log sum is adapted from Open Math Agents,
Erdős 1141 Mertens, blob 9175fb32868e173d0c894e633a04c34fabca8050. -/

namespace PowerfreeSmooth
open Finset Real
open scoped Classical

lemma sum_div_log_le (t : ℕ) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * log p ≤ log (t.factorial) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
  · apply sum_le_sum
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
    have h1 : 1 ∈ Ico 1 (t+1) := by
      simp only [mem_Ico]; have := hpp.two_le; omega
    have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simp only [pow_one] at this
    exact_mod_cast this
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
    rw [Nat.support_factorization, Nat.mem_primeFactors]
    exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
  · intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

theorem log_prime_mass {t : ℕ} (ht : 0 < t) :
    ∑ p ∈ (range (t+1)).filter Nat.Prime, log p / p ≤ 2 * log t := by
  have hl := sum_div_log_le t
  have hfac : log (t.factorial) ≤ (t:ℝ)*log t := by
    have hcast : (t.factorial : ℝ) ≤ (t:ℝ)^t := by exact_mod_cast Nat.factorial_le_pow t
    simpa [Real.log_pow] using Real.log_le_log (by positivity : (0:ℝ) < t.factorial) hcast
  have hx : (t:ℝ) * ∑ p ∈ (range (t+1)).filter Nat.Prime, log p / p ≤
      2 * ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ)*log p := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    have hpT : p ≤ t := by simpa using mem_range.mp hm
    have hd1 : 1 ≤ t / p := (Nat.le_div_iff_mul_le hp'.pos).mpr (by simpa using hpT)
    have hmul : t ≤ 2 * (t/p) * p := by
      have h := Nat.lt_mul_div_succ t hp'.pos
      nlinarith [Nat.mul_le_mul_right p hd1]
    have hR : (t:ℝ) ≤ 2 * ((t/p : ℕ):ℝ) * p := by exact_mod_cast hmul
    have hpr : (0:ℝ)<p := by exact_mod_cast hp'.pos
    rw [← mul_div_assoc,div_le_iff₀ hpr]
    nlinarith [mul_le_mul_of_nonneg_right hR (Real.log_natCast_nonneg p)]
  apply le_of_mul_le_mul_left (a := (t:ℝ)) _ (by exact_mod_cast ht)
  linarith [hl.trans hfac]

theorem smooth_log_mass (X Y : ℕ) (hY : 0 < Y) :
    ∑ n ∈ (Icc 1 X).filter (· ∈ (Y+1).smoothNumbers), log n ≤
      4 * (X:ℝ) * log Y := by
  let P := (range (Y+1)).filter Nat.Prime
  let S := (Icc 1 X).filter (· ∈ (Y+1).smoothNumbers)
  have hsum (n : ℕ) (hn : n ∈ S) : log n = ∑ p ∈ P, (n.factorization p:ℝ)*log p := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    apply Finset.sum_subset_zero_on_sdiff
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors from hp)
      have hd := Nat.dvd_of_mem_primeFactors (show p ∈ n.primeFactors from hp)
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mem_smoothNumbers'.mp (mem_filter.mp hn).2 p hpp hd),hpp⟩
    · intro p hp
      have ht := (mem_sdiff.mp hp).2
      simp [Finsupp.notMem_support_iff.mp ht]
    · simp
  have hval (p : ℕ) : (∑ n ∈ Icc 1 X, n.factorization p) = X.factorial.factorization p := by
    rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.prod_Ico_id_eq_factorial X]
    exact (Nat.factorization_prod_apply (p := p) (S := Ico 1 (X+1)) (g := id)
      (fun n hn => (show 0 < n from (mem_Ico.mp hn).1).ne')).symm
  have hbound (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ S, (n.factorization p : ℝ)) ≤ 2*(X:ℝ)/p := by
    have hq := (mem_filter.mp hp).2
    have h1 := Finset.sum_le_sum_of_subset (f := fun n : ℕ => n.factorization p) (filter_subset _ _ : S ⊆ Icc 1 X)
    rw [hval p] at h1
    have h2 := h1.trans (Nat.factorization_factorial_le_div_pred hq X)
    have h3 : (∑ n ∈ S, (n.factorization p:ℝ)) ≤ ((X/(p-1):ℕ):ℝ) := by exact_mod_cast h2
    have hpos : 0 < p-1 := by have := hq.two_le; omega
    have hR : (0:ℝ)<p := by exact_mod_cast hq.pos
    have hcut : (p:ℝ) ≤ 2*(p-1:ℕ) := by exact_mod_cast (by omega : p ≤ 2*(p-1))
    have hX := (Nat.cast_div_le (α := ℝ) (m := X) (n := p-1))
    apply h3.trans (hX.trans ?_)
    rw [div_le_div_iff₀ (by exact_mod_cast hpos) hR]
    nlinarith [mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  change ∑ n ∈ S, _ ≤ _
  rw [sum_congr rfl hsum, sum_comm]
  calc
    _ ≤ ∑ p ∈ P, 2*(X:ℝ) * (log p/p) := by
      apply sum_le_sum
      intro p hp
      rw [← sum_mul]
      convert mul_le_mul_of_nonneg_right (hbound p hp) (Real.log_natCast_nonneg p) using 1 <;> ring
    _ = 2*(X:ℝ)*∑ p ∈ P, log p /p := by rw [mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (log_prime_mass hY) (Nat.cast_nonneg X : (0:ℝ) ≤ X)]


theorem prime_reciprocal_band {X z : ℕ} (hX : 0 < X) (hz : 1 < z) :
    (∑ p ∈ (Ioc z X).filter Nat.Prime, (p:ℝ)⁻¹)*log z ≤ 2*log X := by
  let S := (Ioc z X).filter Nat.Prime
  have hsub : S ⊆ (range (X+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hr,hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hr).2),hq⟩
  rw [sum_mul]
  apply le_trans _ (log_prime_mass hX)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p / p) hsub
    (fun p _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro p hp
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < z))
    (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1.le)) (by positivity)

end PowerfreeSmooth
end

section
open Finset Real OMA.S_arxiv_2106_14953
namespace PowerfreeFactors
open scoped Classical

def sigma (n : ℕ) := ∑ a ∈ n.divisors, a

private theorem sigma_ratio {n : ℕ} (hn : 0 < n) :
    (sigma n : ℝ)/n = ∑ a ∈ n.divisors, 1 / (a:ℝ) := by
  rw [sigma,Nat.cast_sum,Finset.sum_div,← Nat.sum_div_divisors n (fun a : ℕ => 1/(a:ℝ))]
  apply sum_congr rfl
  intro a ha
  have hd := Nat.dvd_of_mem_divisors ha
  have ha0 := Nat.pos_of_mem_divisors ha
  have he : ((n/a:ℕ):ℝ) * (a:ℝ) = n := by exact_mod_cast Nat.div_mul_cancel hd
  have hapos : (0:ℝ) < a := by exact_mod_cast ha0
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hqpos : (0:ℝ) < ((n/a:ℕ):ℝ) := by nlinarith
  apply (div_eq_div_iff hnpos.ne' hqpos.ne').mpr
  linarith

theorem sigma_ratio_sum (X : ℕ) :
    ∑ n ∈ Ioc 0 X, (sigma n:ℝ)/n ≤ X * ∑' d : ℕ, 1/(d:ℝ)^2 := by
  have hx (n : ℕ) (hn : n ∈ Ioc 0 X) :
      (sigma n:ℝ)/n = ∑ d ∈ Ioc 0 X, (if d ∣ n then (1:ℝ) else 0) / d := by
    rw [sigma_ratio (mem_Ioc.mp hn).1]
    simp_rw [ite_div,zero_div]
    rw [← Finset.sum_filter]
    have he : ((Ioc 0 X).filter (· ∣ n)) = n.divisors := by
      ext d
      rw [mem_filter, mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨_,hd⟩; exact ⟨hd,(mem_Ioc.mp hn).1.ne'⟩
      · rintro ⟨hd,_⟩
        have hd' := Nat.pos_of_dvd_of_pos hd (mem_Ioc.mp hn).1
        exact ⟨⟨hd',(Nat.le_of_dvd (mem_Ioc.mp hn).1 hd).trans (mem_Ioc.mp hn).2⟩,hd⟩
    rw [he]
  rw [Finset.sum_congr rfl hx, Finset.sum_comm]
  calc
    _ ≤ ∑ d ∈ Ioc 0 X, X * (1/(d:ℝ)^2) := by
      apply sum_le_sum
      intro d hd
      rw [← sum_div, PowerfreeLocal.sum_dvd]
      have hd0 : (0:ℝ) < d := by exact_mod_cast (mem_Ioc.mp hd).1
      calc
        _ ≤ ((X:ℝ)/d)/d := div_le_div_of_nonneg_right Nat.cast_div_le hd0.le
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg X)
      exact (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).sum_le_tsum _ (fun n _ => by positivity)

/-- A fixed exceptional density permits a fixed abundancy cutoff. -/
theorem count_large_sigma (X C : ℕ) :
    (C:ℝ) * (((Ioc 0 X).filter fun n => C*n < sigma n).card : ℝ) ≤ X * ∑' d : ℕ, 1/(d:ℝ)^2 := by
  let S := (Ioc 0 X).filter fun n => C*n < sigma n
  have hle : ∑ _ ∈ S, (C:ℝ) ≤ ∑ n ∈ S, (sigma n:ℝ)/n := by
    apply sum_le_sum
    intro n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1
    apply (le_div_iff₀ hn0).mpr
    exact_mod_cast (mem_filter.mp hn).2.le
  have hmono : ∑ n ∈ S, (sigma n:ℝ)/n ≤ ∑ n ∈ Ioc 0 X, (sigma n:ℝ)/n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  simpa [S,mul_comm] using hle.trans (hmono.trans (sigma_ratio_sum X))

/-- Select squarefree factors until the product first crosses the lower cutoff. -/
theorem select_product (S : Finset ℕ) {L H : ℕ} (hL : 1 ≤ L) (hH : 1 ≤ H)
    (hlarge : H ≤ ∏ p ∈ S, p) (hsmall : ∀ p ∈ S, p ≤ L) :
    ∃ U ⊆ S, H ≤ ∏ p ∈ U, p ∧ (∏ p ∈ U, p) ≤ H*L := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp,by simpa using hlarge,?_⟩
    rw [prod_empty]
    calc 1 = 1*1 := rfl
         _ ≤ H*L := Nat.mul_le_mul hH hL
  | @insert q S hq ih =>
    by_cases he : H ≤ ∏ p ∈ S, p
    · obtain ⟨U,hU,hl,hu⟩ := ih he (fun p hp => hsmall p (mem_insert_of_mem hp))
      exact ⟨U,hU.trans (subset_insert _ _),hl,hu⟩
    · refine ⟨insert q S,Subset.rfl,hlarge,?_⟩
      rw [prod_insert hq, mul_comm]
      exact Nat.mul_le_mul (by omega) (hsmall q (mem_insert_self _ _))

private theorem unit_of_fourth {a b p : ℕ} (hp : p.Prime) (hab : a.Coprime b)
    (hnd : ¬ p ∣ a*b) (h4 : p^4 ∣ s (a*b)) : (p^4).Coprime (sigma b) := by
  apply Nat.Coprime.pow_left
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hs : p ∣ s (a*b) := (dvd_pow_self p (by decide : 4 ≠ 0)).trans h4
  have hd : p ∣ sigma (a*b) := by
    rw [sigma,hab.sum_divisors_mul]; exact dvd_mul_of_dvd_right h _
  change p ∣ ∑ i ∈ (a*b).divisors, i at hd
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hd
  exact hnd ((Nat.dvd_add_iff_right hs).mpr hd)

/-- Once a squarefree unitary factor with small divisor sum is found, the
number of admissible products is at most the number of complementary factors. -/
theorem count_factorable (E : Finset ℕ) {p K X : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hE : ∀ n ∈ E, 0 < n ∧ n ≤ X ∧ ¬p ∣ n ∧ p^4 ∣ s n ∧
      ∃ a b : ℕ, n=a*b ∧ a.Coprime b ∧ Squarefree a ∧ K*p ≤ a ∧ a < p^2 ∧ sigma a < p^2) :
    E.card ≤ X / (K*p) := by
  classical
  choose a b he using fun n (hn : n ∈ E) => (hE n hn).2.2.2.2
  have hmap (n : ℕ) (hn : n ∈ E) : b n hn ∈ Ioc 0 (X/(K*p)) := by
    obtain ⟨heq,_,_,hbig,_,_⟩ := he n hn
    obtain ⟨hnpos,hnX,_⟩ := hE n hn
    rw [heq] at hnpos hnX
    apply mem_Ioc.mpr
    refine ⟨Nat.pos_of_mul_pos_left hnpos, (Nat.le_div_iff_mul_le (Nat.mul_pos hK hp.pos)).mpr ?_⟩
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hbig).trans hnX
  have hinj (n : ℕ) (hn : n ∈ E) (m : ℕ) (hm : m ∈ E) (h : b n hn=b m hm) : n=m := by
    obtain ⟨en,hcn,hsn,_,han,hσn⟩ := he n hn
    obtain ⟨em,hcm,hsm,_,ham,hσm⟩ := he m hm
    obtain ⟨_,_,hpn,h4n,_⟩ := hE n hn
    obtain ⟨_,_,hpm,h4m,_⟩ := hE m hm
    rw [en] at hpn h4n
    rw [em,← h] at hpm h4m
    rw [← h] at hcm
    have hx : sigma (a n hn) * a m hm < p^4 := by
      simpa [← pow_add] using Nat.mul_lt_mul_of_lt_of_le hσn ham.le (pow_pos hp.pos 2)
    have hy : sigma (a m hm) * a n hn < p^4 := by
      simpa [← pow_add] using Nat.mul_lt_mul_of_lt_of_le hσm han.le (pow_pos hp.pos 2)
    have ha := PowerfreeAliquot.unique_factor_of_aliquot_dvd hsn hsm hcn hcm
      (unit_of_fourth hp hcn hpn h4n) h4n h4m hx hy
    rw [en,em,ha,h]
  have hcard := Finset.card_le_card_of_injOn (s := E.attach) (t := Ioc 0 (X/(K*p)))
    (fun n => b n.val n.property) (fun n _ => hmap n.val n.property)
    (fun n _ m _ h => Subtype.ext (hinj _ n.property _ m.property h))
  simpa using hcard

/-- Bounding the square roots of all square divisors leaves a bounded
factor and a coprime squarefree factor. -/
theorem squarefree_split {n B : ℕ} (hn : 0 < n) (hd : ∀ b : ℕ, b^2 ∣ n → b ≤ B) :
    ∃ r u : ℕ, n=r*u ∧ r ≤ B^3 ∧ r.Coprime u ∧ Squarefree u := by
  obtain ⟨a,t,het,hs⟩ := Nat.sq_mul_squarefree n
  have ht : t ≠ 0 := fun h => by subst t; simp at het; omega
  have htB : t ≤ B := hd t (het ▸ dvd_mul_right (t^2) a)
  let g := a.gcd t
  let u := a/g
  have hau : u*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a t)
  have hsu : Squarefree (u*g) := hau ▸ hs
  obtain ⟨hc, hsq,_⟩ := Nat.squarefree_mul_iff.mp hsu
  have hct : u.Coprime t := Nat.coprime_div_gcd_of_squarefree hs ht
  have hg : g ≤ B := (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.gcd_dvd_right a t)).trans htB
  refine ⟨t^2*g,u,?_,?_,((hct.pow_right 2).mul_right hc).symm,hsq⟩
  · calc n = t^2*(u*g) := by rw [hau,het]
         _ = _ := by ring
  · exact (Nat.mul_le_mul (Nat.pow_le_pow_left htB 2) hg).trans_eq (pow_succ B 2).symm

/-- The squarefree unitary component contains a factor at the scale required
for the reconstruction modulo the fourth power. -/
theorem choose_factor {n v w H L C p : ℕ} (hn : 0 < n) (hen : n=v*w)
    (hvu : v.Coprime w) (hs : Squarefree v) (hH : 0 < H) (hL : 0 < L)
    (hC : 0 < C) (hl : H ≤ v) (hsmall : ∀ q ∈ v.primeFactors, q ≤ L)
    (hsize : C*(H*L) < p^2) (hsigma : sigma n ≤ C*n) :
    ∃ a b : ℕ, n=a*b ∧ a.Coprime b ∧ Squarefree a ∧ H ≤ a ∧ a < p^2 ∧ sigma a < p^2 := by
  have hv : (∏ q ∈ v.primeFactors, q) = v := Nat.prod_primeFactors_of_squarefree hs
  obtain ⟨U,hU,hbig,hupper⟩ := select_product v.primeFactors hL hH (hv.symm ▸ hl) hsmall
  let a := ∏ q ∈ U, q
  let c := v/a
  have hd : a ∣ v := hv ▸ Finset.prod_dvd_prod_of_subset U v.primeFactors id hU
  have he : a*c=v := Nat.mul_div_cancel' hd
  have hs' : Squarefree (a*c) := he ▸ hs
  obtain ⟨hac,hsa,_⟩ := Nat.squarefree_mul_iff.mp hs'
  have haw : a.Coprime w := hvu.coprime_dvd_left hd
  have hab : a.Coprime (c*w) := hac.mul_right haw
  have hen' : n=a*(c*w) := by rw [← mul_assoc,he,hen]
  have hb : 0 < c*w := Nat.pos_of_mul_pos_left (hen' ▸ hn)
  have hbs : c*w ≤ sigma (c*w) := by
    rw [sigma, Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have hsigab : sigma n = sigma a * sigma (c*w) := by rw [hen']; exact hab.sum_divisors_mul
  have hsaC : sigma a ≤ C*a := by
    apply Nat.le_of_mul_le_mul_right (c := c*w) _ hb
    calc
      _ ≤ sigma a * sigma (c*w) := Nat.mul_le_mul_left _ hbs
      _ = sigma n := hsigab.symm
      _ ≤ C*n := hsigma
      _ = _ := by rw [hen']; ring
  have hCa : C*a < p^2 := (Nat.mul_le_mul_left C hupper).trans_lt hsize
  have ha : a ≤ C*a := by simpa using (Nat.mul_le_mul_right a hC)
  exact ⟨a,c*w,hen',hab,hsa,hbig,ha.trans_lt hCa,hsaC.trans_lt hCa⟩

end PowerfreeFactors
end

section
open Finset OMA.S_arxiv_2106_14953
namespace PowerfreeLargePrime
open scoped Classical

/-- Count all products whose complementary prime is at least Kp. -/
theorem large_factor (E : Finset ℕ) {X K p : ℕ} (hp : p.Prime) (hK : 0 < K)
    (hE : ∀ n ∈ E, 0 < n ∧ n ≤ X ∧ ¬p ∣ n ∧ p^4 ∣ s n ∧
      ∃ m q : ℕ, n=m*q ∧ q.Prime ∧ m.Coprime q ∧ K*p ≤ q) :
    (E.card:ℝ) ≤ X/(K*(p:ℝ)) + (X:ℝ)/(p:ℝ)^4 * (harmonic X:ℝ) := by
  let D := p^4
  let I := Icc 1 (X/(K*p))
  let F (m : ℕ) := ((Icc 1 (X/m)).filter fun q => q.Prime ∧ m.Coprime q ∧
      ¬p ∣ m*q ∧ D ∣ s (m*q))
  have hsub : E ⊆ I.biUnion fun m => (F m).image (m*·) := by
    intro n hn
    obtain ⟨hn0,hnX,hpn,hd,m,q,he,hq,hco,hKq⟩ := hE n hn
    subst n
    have hm := Nat.pos_of_mul_pos_right hn0
    refine mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,?_⟩,mem_image.mpr ⟨q,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hq.pos,?_⟩,hq,hco,hpn,hd⟩,rfl⟩⟩
    · exact (Nat.le_div_iff_mul_le (Nat.mul_pos hK hp.pos)).mpr ((Nat.mul_le_mul_left m hKq).trans hnX)
    · exact (Nat.le_div_iff_mul_le hm).mpr (by simpa [mul_comm] using hnX)
  have hcard : E.card ≤ ∑ m ∈ I, (F m).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun m _ => card_image_le))
  have hF (m : ℕ) : (F m).card ≤ X/(m*D)+1 := by
    apply le_trans (Finset.card_le_card_of_injOn (s := F m) (t := range (X/(m*D)+1)) (fun q => q/D) ?_ ?_)
    · simp
    · intro q hq
      have hb := Nat.div_le_div_right (c := D) (mem_Icc.mp (mem_filter.mp hq).1).2
      rw [Nat.div_div_eq_div_mul] at hb
      exact mem_range.mpr (Nat.lt_succ_of_le hb)
    · intro q hq r hr hqr
      obtain ⟨hqP,hco,hnd,hd⟩ := (mem_filter.mp hq).2
      obtain ⟨hrP,hcr,_,hrd⟩ := (mem_filter.mp hr).2
      have hgc := PowerfreeAliquot.gcd_dvd_complement hqP hco hd
      have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr (fun h => hnd (dvd_mul_of_dvd_left h q))
      have hg : D.gcd (s m) = 1 := Nat.eq_one_of_dvd_one
        (show D.gcd (s m) ∣ 1 from (hpm.pow_left 4).gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left D (s m)) hgc)
      have he := PowerfreeAliquot.prime_fibre_modEq (pow_pos hp.pos 4) hqP hrP hco hcr hd hrd
      rw [hg,Nat.div_one] at he
      change q % D = r % D at he
      calc q = q % D + D*(q/D) := (Nat.mod_add_div q D).symm
           _ = r % D + D*(r/D) := by rw [he,show q/D=r/D from hqr]
           _ = r := Nat.mod_add_div r D
  have hIR : ∑ m ∈ I, (m:ℝ)⁻¹ ≤ (harmonic X:ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast
    exact sum_le_sum_of_subset_of_nonneg
      (fun m hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩)
      (by intros; positivity)
  have hCR : (E.card:ℝ) ≤ ∑ m ∈ I, (((X/(m*D):ℕ):ℝ)+1) := by
    exact_mod_cast hcard.trans (sum_le_sum (fun m _ => hF m))
  calc
    _ ≤ _ := hCR
    _ ≤ ∑ m ∈ I, ((X:ℝ)/(p:ℝ)^4 * (m:ℝ)⁻¹ + 1) := by
      apply sum_le_sum
      intro m _
      apply add_le_add_left
      calc _ ≤ (X:ℝ)/(m*D:ℕ) := Nat.cast_div_le
           _ = _ := by dsimp [D]; push_cast; ring
    _ = (I.card:ℝ) + (X:ℝ)/(p:ℝ)^4 * ∑ m ∈ I, (m:ℝ)⁻¹ := by
      rw [sum_add_distrib,← mul_sum]; simp [add_comm]
    _ ≤ _ := by
      apply add_le_add _ (mul_le_mul_of_nonneg_left hIR (by positivity))
      simp only [I,Nat.card_Icc]; simp
      convert Nat.cast_div_le (α := ℝ) (m := X) (n := K*p) using 1 <;> push_cast <;> rfl

end PowerfreeLargePrime
end

section
open Finset Real Filter
namespace PowerfreePairs
open scoped Classical

theorem cover {ι : Type*} [DecidableEq ι] (E : Finset ℕ) (I : Finset ι) (F : ι → Finset ℕ)
    (hcover : ∀ n ∈ E, ∃ i ∈ I, n ∈ F i) :
    (E.card : ℝ) ≤ ∑ i ∈ I, ((F i).card : ℝ) := by
  have hsub : E ⊆ I.biUnion F := fun n hn => mem_biUnion.mpr (hcover n hn)
  exact_mod_cast (card_le_card hsub).trans card_biUnion_le

theorem multiples (X d : ℕ) : (((Ioc 0 X).filter (d ∣ ·)).card : ℝ) ≤ X/(d:ℝ) := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]; exact Nat.cast_div_le

theorem prime_density {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : ℕ, ∀ q ≥ y, (q.primeCounting:ℝ) ≤ δ*q := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show 0 < (1:ℝ) by norm_num))
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop ((log 4+1)/δ))
  apply eventually_atTop.1
  filter_upwards [hc,hl,eventually_ge_atTop 2] with q hq he hq2
  rw [Nat.floor_natCast] at hq
  apply hq.trans
  have hlog : 0 < log (q:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  rw [div_le_iff₀ hlog]
  change (log 4+1)/δ ≤ log (q:ℝ) at he
  have hb := (div_le_iff₀ hδ).mp he
  nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg q : (0:ℝ) ≤ q)]

/-- A fixed multiplicative separation has vanishing cost on a prime band
of bounded reciprocal mass. The count includes every multiple of a pair. -/
theorem close_pairs (E : Finset ℕ) {X z A : ℕ} {δ : ℝ}
    (hπ : ∀ Q > z, (Q.primeCounting:ℝ) ≤ δ*Q)
    (hE : ∀ n ∈ E, n ∈ Ioc 0 X ∧ ∃ Q q : ℕ, Q.Prime ∧ z < Q ∧
      q.Prime ∧ q ≤ Q ∧ Q ≤ A*q ∧ Q*q ∣ n) :
    (E.card:ℝ) ≤ X*(δ*A) * ∑ Q ∈ (Ioc z X).filter Nat.Prime, (Q:ℝ)⁻¹ := by
  let P := (Ioc z X).filter Nat.Prime
  let F (Q : ℕ) := Q.primesLE.filter fun q => Q ≤ A*q
  let G (Q q : ℕ) := (Ioc 0 X).filter (Q*q ∣ ·)
  have hcov (n : ℕ) (hn : n ∈ E) : ∃ Q ∈ P, n ∈ (F Q).biUnion (G Q) := by
    obtain ⟨hr,Q,q,hQ,hz,hq,hqQ,hA,hd⟩ := hE n hn
    have hQX := (Nat.le_of_dvd (mem_Ioc.mp hr).1 ((dvd_mul_right Q q).trans hd)).trans (mem_Ioc.mp hr).2
    exact ⟨Q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz,hQX⟩,hQ⟩,
      mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqQ,hq⟩,hA⟩,mem_filter.mpr ⟨hr,hd⟩⟩⟩
  rw [mul_sum]
  apply (cover E P _ hcov).trans
  apply sum_le_sum
  intro Q hQ
  have hQp := (mem_filter.mp hQ).2
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQp.pos
  have hc : (((F Q).biUnion (G Q)).card : ℝ) ≤ ∑ q ∈ F Q, ((G Q q).card:ℝ) := by
    exact_mod_cast (card_biUnion_le : ((F Q).biUnion (G Q)).card ≤ ∑ q ∈ F Q, (G Q q).card)
  have hf : ((F Q).card:ℝ) ≤ δ*Q := by
    have hh := card_le_card (filter_subset (fun q => Q ≤ A*q) Q.primesLE)
    rw [Nat.primesLE_card_eq_primeCounting] at hh
    exact (Nat.cast_le.mpr hh).trans (hπ Q (mem_Ioc.mp (mem_filter.mp hQ).1).1)
  apply hc.trans
  calc
    _ ≤ ∑ _q ∈ F Q, (X:ℝ)*A/(Q:ℝ)^2 := by
      apply sum_le_sum
      intro q hq
      have hqr : 0 < (q:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos
      have hA : (Q:ℝ) ≤ A*(q:ℝ) := by exact_mod_cast (mem_filter.mp hq).2
      apply (multiples X (Q*q)).trans
      push_cast
      rw [div_le_div_iff₀ (mul_pos hQr hqr) (sq_pos_of_pos hQr)]
      nlinarith [mul_le_mul_of_nonneg_left hA (mul_nonneg (Nat.cast_nonneg X) hQr.le)]
    _ = ((F Q).card:ℝ)*((X:ℝ)*A/(Q:ℝ)^2) := by simp
    _ ≤ (δ*Q)*((X:ℝ)*A/(Q:ℝ)^2) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ = _ := by field_simp

/-- A quantitative tail for the square-divisor sieve; the comparison
telescopes over the original integers. -/
theorem inverse_square_tail {z X : ℕ} (hz : 0 < z) :
    (∑ p ∈ Ioc z X, 1/(p:ℝ)^2) ≤ 1/(z:ℝ) := by
  induction X with
  | zero => simp
  | succ X ih =>
    by_cases h : z ≤ X
    · have aux : ∀ y : ℕ, z ≤ y → (∑ p ∈ Ioc z y, 1/(p:ℝ)^2) ≤ 1/(z:ℝ)-1/(y:ℝ) := by
        intro y hy
        induction y,hy using Nat.le_induction with
        | base => simp
        | succ y hy hrec =>
          rw [Finset.sum_Ioc_succ_top hy]
          have hy' : (0:ℝ) < y := by exact_mod_cast hz.trans_le hy
          push_cast
          have hdiff : 1/((y:ℝ)+1)^2 ≤ 1/(y:ℝ)-1/(y+1) := by
            field_simp
            nlinarith
          linarith
      exact (aux (X+1) (by omega)).trans (sub_le_self _ (by positivity))
    · have he : Ioc z (X+1) = ∅ := Finset.Ioc_eq_empty_of_le (by omega)
      rw [he, sum_empty]; positivity


/-- Large primes dividing both the input and its divisor sum lead to
divisor pairs p,q with q+1 a multiple of p. -/
theorem linked_pairs (E : Finset ℕ) {X z : ℕ} (hz : 0 < z)
    (hE : ∀ n ∈ E, n ∈ Ioc 0 X ∧ ∃ p q : ℕ, p.Prime ∧ z < p ∧ q.Prime ∧
      p ∣ q+1 ∧ p*q ∣ n) : (E.card:ℝ) ≤ 2*X*(harmonic (X+1):ℝ)/z := by
  let P := (Ioc z X).filter Nat.Prime
  let T := Icc 1 (X+1)
  let G (p t : ℕ) := (Ioc 0 X).filter (p*(p*t-1) ∣ ·)
  have hc (n : ℕ) (hn : n ∈ E) : ∃ p ∈ P, n ∈ T.biUnion (G p) := by
    obtain ⟨hr,p,q,hp,hz',hq,⟨t,ht⟩,hd⟩ := hE n hn
    have hpX := (Nat.le_of_dvd (mem_Ioc.mp hr).1 ((dvd_mul_right p q).trans hd)).trans (mem_Ioc.mp hr).2
    have hqX := (Nat.le_of_dvd (mem_Ioc.mp hr).1 ((dvd_mul_left q p).trans hd)).trans (mem_Ioc.mp hr).2
    have ht0 : 0 < t := by by_contra! he; simp [show t=0 by omega] at ht
    have htX : t ≤ X+1 := by
      have hdq : t ∣ q+1 := ht ▸ dvd_mul_left t p
      exact (Nat.le_of_dvd (by omega) hdq).trans (by omega)
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz',hpX⟩,hp⟩,
      mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht0,htX⟩,mem_filter.mpr ⟨hr,by simpa [← ht] using hd⟩⟩⟩
  have h1 (p : ℕ) (hpP : p ∈ P) : ((T.biUnion (G p)).card:ℝ) ≤
      (2*X*(harmonic (X+1):ℝ)) * (1/(p:ℝ)^2) := by
    have hp := (mem_filter.mp hpP).2
    have hb : ((T.biUnion (G p)).card:ℝ) ≤ ∑ t ∈ T, ((G p t).card:ℝ) := by
      exact_mod_cast (card_biUnion_le : (T.biUnion (G p)).card ≤ ∑ t ∈ T, (G p t).card)
    apply hb.trans
    calc
      _ ≤ ∑ t ∈ T, (2*X/(p:ℝ)^2) * (t:ℝ)⁻¹ := by
        apply sum_le_sum
        intro t ht
        have ht0 := (mem_Icc.mp ht).1
        have hpt : 2 ≤ p*t := (Nat.mul_le_mul hp.two_le ht0 : 2*1 ≤ p*t)
        have hpt' : 0 < p*t-1 := by omega
        have he : p*t ≤ 2*(p*t-1) := by omega
        have heR : (p:ℝ)*t ≤ 2*(p*t-1:ℕ) := by exact_mod_cast he
        have hpr : 0 < (p:ℝ) := by exact_mod_cast hp.pos
        have htr : 0 < (t:ℝ) := by exact_mod_cast ht0
        apply (multiples X (p*(p*t-1))).trans
        rw [← div_eq_mul_inv,div_div, Nat.cast_mul,
          div_le_div_iff₀ (mul_pos hpr (by exact_mod_cast hpt')) (mul_pos (sq_pos_of_pos hpr) htr)]
        nlinarith [mul_le_mul_of_nonneg_left heR (mul_nonneg (Nat.cast_nonneg X) hpr.le)]
      _ = _ := by
        rw [← mul_sum,harmonic_eq_sum_Icc]; push_cast; dsimp [T]; ring
  apply (cover E P _ hc).trans ((sum_le_sum h1).trans ?_)
  have hH : (0:ℝ) ≤ (harmonic (X+1):ℝ) := by exact_mod_cast (harmonic_pos (Nat.succ_ne_zero X)).le
  rw [← mul_sum,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _ : P ⊆ Ioc z X) (by intros; positivity))
  simpa using inverse_square_tail (X := X) hz

end PowerfreePairs
end

section
open Finset OMA.S_arxiv_2106_14953
namespace PowerfreeClassification
open PowerfreeFactors
open scoped Classical

def Linked (z n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ z < p ∧ q.Prime ∧ p ∣ q+1 ∧ p*q ∣ n
def Close (z A n : ℕ) : Prop := ∃ Q q : ℕ, Q.Prime ∧ z < Q ∧ q.Prime ∧ q ≤ Q ∧ Q ≤ A*q ∧ Q*q ∣ n
def Large (K p n : ℕ) : Prop := ∃ m q : ℕ, n=m*q ∧ q.Prime ∧ m.Coprime q ∧ K*p ≤ q
def Factorable (K p n : ℕ) : Prop := ∃ a b : ℕ, n=a*b ∧ a.Coprime b ∧ Squarefree a ∧
  K*p ≤ a ∧ a < p^2 ∧ sigma a < p^2

theorem sigma_le_sq (n : ℕ) : sigma n ≤ n^2 := by
  calc
    _ ≤ ∑ _d ∈ n.divisors, n := sum_le_sum fun d hd => Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)
    _ = n.divisors.card*n := by simp
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

theorem s_le_sigma (n : ℕ) : s n ≤ sigma n := by
  rw [sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self]; exact Nat.le_add_right _ _

theorem s_pos {n : ℕ} (hn : 1 < n) : 0 < s n := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨1,(Nat.one_mem_properDivisors_iff_one_lt).mpr hn,by decide⟩

theorem index_le {p n : ℕ} (hp : p.Prime) (hn : 1 < n) (hd : p^4 ∣ s n) : p ≤ n := by
  have h := (Nat.le_of_dvd (s_pos hn) hd).trans ((s_le_sigma n).trans (sigma_le_sq n))
  by_contra! hlt
  have hlt' := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  exact hlt'.not_ge ((Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4)).trans h)

theorem linked_of_common {p r u n z : ℕ} (hp : p.Prime) (hz : z < p) (hr : r^2 ≤ z)
    (hn : 0 < n) (hen : n=r*u) (hco : r.Coprime u) (hsq : Squarefree u) (hpn : p ∣ n)
    (hd : p^4 ∣ s n) : Linked z n := by
  have hpσ : p ∣ sigma n := by
    rw [sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact dvd_add ((dvd_pow_self p (by decide : 4 ≠ 0)).trans hd) hpn
  have hr0 : 0 < r := Nat.pos_of_mul_pos_right (hen ▸ hn)
  have hrσ : ¬ p ∣ sigma r := by
    have h1 : 0 < sigma r := by
      rw [sigma,Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    exact fun h => hz.not_ge ((Nat.le_of_dvd h1 h).trans ((sigma_le_sq _).trans hr))
  have huσ : p ∣ sigma u := by
    rw [hen,show sigma (r*u) = sigma r * sigma u from hco.sum_divisors_mul] at hpσ
    exact (hp.dvd_mul.mp hpσ).resolve_left hrσ
  have hsprod : sigma u = ∏ q ∈ u.primeFactors, (q+1) := by
    rw [sigma,Nat.sum_divisors hsq.ne_zero]
    apply Finset.prod_congr rfl
    intro q hq
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)]
    simp [Finset.sum_range_succ,Nat.add_comm]
  rw [hsprod] at huσ
  obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q+1)).mp huσ
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqu := Nat.dvd_of_mem_primeFactors hq
  have hnq : p ≠ q := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hdiv)
  exact ⟨p,q,hp,hz,hqP,hdiv,(Nat.coprime_primes hp hqP).mpr hnq |>.mul_dvd_of_dvd_of_dvd hpn
    (hen ▸ dvd_mul_of_dvd_right hqu r)⟩

theorem classify {p n z B C K : ℕ} (hp : p.Prime) (hpz : z < p) (hn : 1 < n)
    (hC : 0 < C) (hK : 0 < K) (hzB : B^6 ≤ z)
    (hzL : 2*C*K ≤ z) (hzV : C*B^3*K^2 ≤ z)
    (hsq : ∀ b : ℕ, b^2 ∣ n → b ≤ B) (hσ : sigma n ≤ C*n)
    (hd : p^4 ∣ s n) (hbig : PowerfreeMedium.hasLargeUnitaryPrime z n) :
    Linked z n ∨ Close z (2*C*K^2) n ∨ (¬p ∣ n ∧ (Large K p n ∨ Factorable K p n)) := by
  obtain ⟨r,u,hen,hrb,hru,hsu⟩ := squarefree_split (by omega : 0 < n) hsq
  have hr0 : 0 < r := Nat.pos_of_mul_pos_right (hen ▸ (by omega : 0 < n))
  have hrz : r^2 ≤ z := (Nat.pow_le_pow_left hrb 2).trans (by simpa [← pow_mul] using hzB)
  by_cases hpn : p ∣ n
  · exact Or.inl (linked_of_common hp hpz hrz (by omega) hen hru hsu hpn hd)
  by_cases hc : Close z (2*C*K^2) n
  · exact Or.inr (Or.inl hc)
  right; right; refine ⟨hpn,?_⟩
  obtain ⟨m,t,het,ht,hzt,_⟩ := hbig
  have hzt' : z < t := (Nat.le_self_pow (by decide : 1000 ≠ 0) z).trans_lt hzt
  have htr : ¬t ∣ r := fun h => hzt'.not_ge ((Nat.le_of_dvd hr0 h).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) r).trans hrz))
  have htu : t ∣ u := (ht.dvd_mul.mp (show t ∣ r*u from hen ▸ het ▸ dvd_mul_left t m)).resolve_left htr
  have htf : t ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨ht,htu,hsu.ne_zero⟩
  let Q := u.primeFactors.max' ⟨t,htf⟩
  have hQf : Q ∈ u.primeFactors := max'_mem _ _
  have hQ := Nat.prime_of_mem_primeFactors hQf
  have hQz : z < Q := hzt'.trans_le (le_max' _ _ htf)
  obtain ⟨v,hev⟩ := Nat.dvd_of_mem_primeFactors hQf
  have hsv : Squarefree (Q*v) := hev ▸ hsu
  obtain ⟨hQv,_,hsv'⟩ := Nat.squarefree_mul_iff.mp hsv
  have hn' : n=(r*v)*Q := by rw [hen,hev]; ring
  have hrQ : r.Coprime Q := hru.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hQf)
  have hrV : r.Coprime v := hru.coprime_dvd_right (hev ▸ dvd_mul_left v Q)
  by_cases hQbig : K*p ≤ Q
  · left; exact ⟨r*v,Q,hn',hQ,hrQ.mul_left hQv.symm,hQbig⟩
  right
  let L := p/(2*C*K)
  have hden : 0 < 2*C*K := by positivity
  have hL : 0 < L := (Nat.one_le_div_iff hden).mpr (by omega)
  have hsmall (q : ℕ) (hq : q ∈ v.primeFactors) : q ≤ L := by
    by_contra! hbad
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hqv := Nat.dvd_of_mem_primeFactors hq
    have hqu : q ∣ u := hev ▸ dvd_mul_of_dvd_right hqv Q
    have hqQ := le_max' _ _ (Nat.mem_primeFactors.mpr ⟨hqP,hqu,hsu.ne_zero⟩)
    have hscale : p < q*(2*C*K) := (Nat.div_lt_iff_lt_mul hden).mp hbad
    have hQQ : Q ≤ (2*C*K^2)*q := by
      calc Q ≤ K*p := by omega
           _ ≤ K*(q*(2*C*K)) := Nat.mul_le_mul_left K hscale.le
           _ = _ := by ring
    apply hc
    refine ⟨Q,q,hQ,hQz,hqP,hqQ,hQQ,?_⟩
    rw [hen,hev]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left Q hqv) r
  have hvbig : K*p ≤ v := by
    by_contra! he
    have hl := (Nat.le_of_dvd (s_pos hn) hd).trans ((s_le_sigma n).trans hσ)
    rw [hn'] at hl
    have hupper : C*(r*v*Q) ≤ (C*B^3*K^2)*p^2 := by
      calc _ ≤ C*(B^3*(K*p)*(K*p)) :=
             Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hrb he.le) (by omega))
           _ = _ := by ring
    have hlower : C*B^3*K^2 < p^2 :=
      (hzV.trans_lt hpz).trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) p)
    have hcontra := Nat.mul_lt_mul_of_pos_right hlower (pow_pos hp.pos 2)
    rw [show p^2*p^2=p^4 by ring] at hcontra
    omega
  have hsize : C*((K*p)*L) < p^2 := by
    have hbound := Nat.div_mul_le_self p (2*C*K)
    have hhalf : 2*(C*((K*p)*L)) ≤ p^2 := by
      calc _ = p*(p/(2*C*K)*(2*C*K)) := by dsimp [L]; ring
           _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_left p hbound
    have hpos := pow_pos hp.pos 2
    omega
  have hn'' : n=v*(r*Q) := by rw [hn']; ring
  exact choose_factor (by omega) hn'' (hrV.symm.mul_right hQv.symm) hsv'
    (Nat.mul_pos hK hp.pos) hL hC hvbig hsmall hsize hσ

end PowerfreeClassification
end

section
open Finset Real OMA.S_arxiv_2106_14953
namespace PowerfreeBandCounts
open PowerfreeClassification PowerfreePairs
open scoped Classical

noncomputable def count (X : ℕ) (P : ℕ → Prop) : ℝ := (((Ioc 0 X).filter P).card:ℝ)

theorem mono {X : ℕ} {P Q : ℕ → Prop} (h : ∀ n ∈ Ioc 0 X, P n → Q n) :
    count X P ≤ count X Q := by
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1,h n (mem_filter.mp hn).1 (mem_filter.mp hn).2⟩

theorem count_or (X : ℕ) (P Q : ℕ → Prop) :
    count X (fun n => P n ∨ Q n) ≤ count X P + count X Q := by
  have h := card_union_le ((Ioc 0 X).filter P) ((Ioc 0 X).filter Q)
  apply le_trans _ (show (((Ioc 0 X).filter P ∪ (Ioc 0 X).filter Q).card:ℝ) ≤ count X P + count X Q by unfold count; exact_mod_cast h)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro n hn
  simp only [Finset.mem_filter] at hn
  obtain ⟨hr,hp|hq⟩ := hn
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,hp⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,hq⟩)

theorem square_divisors {X B : ℕ} (hB : 0 < B) :
    count X (fun n => ∃ b : ℕ, B < b ∧ b^2 ∣ n) ≤ X/(B:ℝ) := by
  let I := Ioc B X
  let E := (Ioc 0 X).filter fun n => ∃ b : ℕ, B < b ∧ b^2 ∣ n
  let F b := (Ioc 0 X).filter (b^2 ∣ ·)
  have hc (n : ℕ) (hn : n ∈ E) : ∃ b ∈ I, n ∈ F b := by
    obtain ⟨hr,b,hb,hd⟩ := mem_filter.mp hn
    have h := Nat.le_of_dvd (mem_Ioc.mp hr).1 ((dvd_pow_self b (by decide : 2 ≠ 0)).trans hd)
    exact ⟨b,mem_Ioc.mpr ⟨hb,h.trans (mem_Ioc.mp hr).2⟩,mem_filter.mpr ⟨hr,hd⟩⟩
  apply (cover E I F hc).trans
  calc
    _ ≤ ∑ b ∈ I, (X:ℝ)*(1/(b:ℝ)^2) := by
      apply sum_le_sum; intro b _
      have hh := multiples X (b^2)
      push_cast at hh
      simpa [F, div_eq_mul_inv] using hh
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa using inverse_square_tail (X := X) hB) (Nat.cast_nonneg X)

theorem fourth_sum {z X : ℕ} (hz : 0 < z) :
    ∑ p ∈ (Ioc z X).filter Nat.Prime, 1/(p:ℝ)^4 ≤ 1/(z:ℝ) := by
  apply le_trans _ (inverse_square_tail (X := X) hz)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)^2) (filter_subset _ _ : (Ioc z X).filter Nat.Prime ⊆ Ioc z X) (by intros; positivity))
  apply sum_le_sum
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have hpos : (0:ℝ) < p := by exact_mod_cast hp'.pos
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by exact_mod_cast hp'.pos) (by decide))

def Medium (z T n : ℕ) : Prop := ∃ p, p.Prime ∧ T < p ∧ p ≤ z ∧
  PowerfreeMedium.hasLargeUnitaryPrime z n ∧ p^4 ∣ s n ∧ ¬p^4 ∣ n

theorem medium_sum {X k T : ℕ} {D : ℝ} (hk : 1 ≤ k) (hT : 0 < T)
    (hH : (harmonic X:ℝ) ≤ D*log (((2^2^k:ℕ)+1:ℕ):ℝ)) :
    count X (Medium (2^2^k) T) ≤ 48*X*D/T := by
  let z : ℕ := 2^2^k
  let P := (Ioc T z).filter Nat.Prime
  let E := (Ioc 0 X).filter (Medium z T)
  have hcov (n : ℕ) (hn : n ∈ E) : ∃ p ∈ P, n ∈ PowerfreeMedium.slice X z p := by
    obtain ⟨hr,p,hp,hT,hz,hs,hd,hnd⟩ := mem_filter.mp hn
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hT,hz⟩,hp⟩,mem_filter.mpr ⟨hr,hs,hd,hnd⟩⟩
  let l := log ((z+1:ℕ):ℝ)
  have hl : 0 < l := log_pos (by exact_mod_cast (show 1 < z+1 from Nat.succ_lt_succ (pow_pos (by decide) _)))
  have hHr : 0 ≤ (harmonic X:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; positivity
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left (hHr.trans hH) hl
  apply (cover E P _ hcov).trans
  calc
    _ ≤ ∑ p ∈ P, (48*X*D)*(1/(p:ℝ)^4) := by
      apply sum_le_sum
      intro p hp
      apply le_of_mul_le_mul_right (a := l) _ hl
      apply (PowerfreeMedium.slice_bound (mem_filter.mp hp).2 hk (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
      calc
        _ ≤ (48*X/(p:ℝ)^4)*(D*l) := mul_le_mul_of_nonneg_left hH (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [P] using fourth_sum (X := z) hT) (by positivity)

def Recovered (z K n : ℕ) : Prop := ∃ p, p.Prime ∧ z < p ∧ p ≤ n ∧ ¬p ∣ n ∧ p^4 ∣ s n ∧
  (Large K p n ∨ Factorable K p n)

theorem recovered_sum {X K z : ℕ} {U : ℝ} (hK : 0 < K) (hz : 0 < z)
    (hU : (∑ p ∈ (Ioc z X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ U) :
    count X (Recovered z K) ≤ (2*X/K)*U + X*(harmonic X:ℝ)/z := by
  let I := (Ioc z X).filter Nat.Prime
  let E := (Ioc 0 X).filter (Recovered z K)
  let L p := (Ioc 0 X).filter (fun n => ¬p ∣ n ∧ p^4 ∣ s n ∧ Large K p n)
  let F p := (Ioc 0 X).filter (fun n => ¬p ∣ n ∧ p^4 ∣ s n ∧ Factorable K p n)
  have hc (n : ℕ) (hn : n ∈ E) : ∃ p ∈ I, n ∈ L p ∪ F p := by
    obtain ⟨hr,p,hp,hz',hnp,hnd,hd,hf⟩ := mem_filter.mp hn
    refine ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hz',hnp.trans (mem_Ioc.mp hr).2⟩,hp⟩,?_⟩
    rcases hf with hl|hf
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,hnd,hd,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,hnd,hd,hf⟩)
  have hHr : 0 ≤ (harmonic X:ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; positivity
  apply (cover E I _ hc).trans
  calc
    _ ≤ ∑ p ∈ I, ((2*X/K)*(p:ℝ)⁻¹ + (X*(harmonic X:ℝ))*(1/(p:ℝ)^4)) := by
      apply sum_le_sum
      intro p hpI
      have hp := (mem_filter.mp hpI).2
      have hl := PowerfreeLargePrime.large_factor (L p) hp hK (fun n hn =>
        ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,(mem_Ioc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
      have hf := PowerfreeFactors.count_factorable (F p) hp hK (fun n hn =>
        ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,(mem_Ioc.mp (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
      have hfr : ((F p).card:ℝ) ≤ X/((K:ℝ)*p) := by
        apply (Nat.cast_le (α := ℝ).mpr hf).trans
        simpa only [Nat.cast_mul] using Nat.cast_div_le (α := ℝ) (m := X) (n := K*p)
      have hlf : (((L p ∪ F p).card:ℕ):ℝ) ≤ (L p).card+((F p).card:ℝ) := by exact_mod_cast card_union_le (L p) (F p)
      apply hlf.trans ((add_le_add hl hfr).trans_eq ?_)
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,div_eq_mul_inv (↑X*(harmonic X:ℝ))]
      apply add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
      exact mul_le_mul_of_nonneg_left (by simpa [I] using fourth_sum (X := X) hz) (by positivity)

end PowerfreeBandCounts
end

section
open Finset Real Filter
namespace PowerfreeScales
open scoped Classical

def tower (k : ℕ) := (2:ℕ)^2^k

theorem scales {m : ℕ} (hm : 0 < m) (Z : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ Z ≤ tower k ∧
      (tower k)^(2*m) ≤ X ∧ X ≤ (tower k)^(4*m) := by
  let P (j : ℕ) := (tower j)^(2*m)
  have hgt (j : ℕ) : j < P j := by
    apply (j.lt_two_pow_self).trans_le
    apply ((2^j:ℕ).lt_two_pow_self).le.trans
    exact Nat.le_self_pow (by omega : 2*m ≠ 0) _
  have hZ (j : ℕ) : j ≤ tower j :=
    ((j.lt_two_pow_self).trans ((2^j:ℕ).lt_two_pow_self)).le
  filter_upwards [eventually_ge_atTop (P (Z+1))] with X hX
  let k := Nat.findGreatest (fun j => P j ≤ X) X
  have hZX := (hgt (Z+1)).le.trans hX
  have hK : Z+1 ≤ k := Nat.le_findGreatest hZX hX
  have hgood : P k ≤ X := Nat.findGreatest_spec (P := fun j => P j ≤ X) hZX hX
  have hkX := (hgt k).trans_le hgood
  have hbad : ¬P (k+1) ≤ X := Nat.findGreatest_is_greatest (P := fun j => P j ≤ X) (n := X) (k := k+1) (Nat.lt_succ_self k) hkX
  refine ⟨k,by omega,(by omega : Z ≤ k).trans (hZ k),hgood,(lt_of_not_ge hbad).le.trans_eq ?_⟩
  have e : tower (k+1) = (tower k)^2 := by simp [tower,pow_succ (2:ℕ) k, pow_mul]
  dsimp only [P]
  rw [e,← pow_mul]; congr 1; omega

theorem band_bounds {X z m : ℕ} (hz : 4 ≤ z) (hX : 0 < X) (hupper : X ≤ z^(4*m)) :
    (∑ p ∈ (Ioc z X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 8*m ∧
    (harmonic X:ℝ) ≤ (4*m+1)*log ((z+1:ℕ):ℝ) ∧
    (harmonic (X+1):ℝ) ≤ 2+(4*m)*log z := by
  have hz0 : (0:ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hlog : 1 ≤ log (z:ℝ) := by
    have h4 : (1:ℝ) ≤ log 4 := by rw [Real.log_four_eq]; linarith [Real.log_two_gt_d9]
    exact h4.trans (log_le_log (by norm_num) (by exact_mod_cast hz))
  have hlogX : log (X:ℝ) ≤ (4*m)*log z := by
    have h := Real.log_le_log (by exact_mod_cast hX : (0:ℝ)<X)
      (show (X:ℝ) ≤ (z:ℝ)^(4*m) by exact_mod_cast hupper)
    simpa [Real.log_pow] using h
  have h1 := PowerfreeSmooth.prime_reciprocal_band hX (by omega : 1 < z)
  have hz1 : log (z:ℝ) ≤ log ((z+1:ℕ):ℝ) := log_le_log hz0 (by exact_mod_cast Nat.le_succ z)
  have hXR : 0 < (X:ℝ) := by exact_mod_cast hX
  refine ⟨(le_of_mul_le_mul_right (a := log (z:ℝ)) ?_ (by linarith)),?_,?_⟩
  · nlinarith
  · apply (harmonic_le_one_add_log X).trans
    nlinarith [mul_le_mul_of_nonneg_left hz1 (show (0:ℝ) ≤ 4*m by positivity)]
  · apply (harmonic_le_one_add_log (X+1)).trans
    have h2 : (X:ℝ)+1 ≤ 2*X := by
      have : (1:ℝ) ≤ X := by exact_mod_cast hX
      linarith
    have ht := log_le_log (by positivity : 0<(X:ℝ)+1) h2
    rw [Real.log_mul (by norm_num) hXR.ne'] at ht
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem small_inputs {X z m : ℕ} (hz : 0 < z) (hm : 0 < m) (hX : z^(2*m) ≤ X) :
    ((z^m:ℕ):ℝ) ≤ X/(z:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hz)).mpr
  exact_mod_cast (show z^m*z ≤ X from (by
    rw [← pow_succ]; exact (Nat.pow_le_pow_right hz (by omega : m+1 ≤ 2*m)).trans hX))

theorem smooth_inputs (E : Finset ℕ) {X z m : ℕ} (hz : 1 < z) (hm : 0 < m)
    (hE : ∀ n ∈ E, n ∈ Icc 1 X ∧ z^m < n ∧ n ∈ (z^1000+1).smoothNumbers) :
    (E.card:ℝ) ≤ 4000*X/(m:ℝ) := by
  let S := (Icc 1 X).filter (· ∈ (z^1000+1).smoothNumbers)
  have hs : E ⊆ S := fun n hn => mem_filter.mpr ⟨(hE n hn).1,(hE n hn).2.2⟩
  have hzlog := Real.log_pos (by exact_mod_cast hz : (1:ℝ)<z)
  have hle (n : ℕ) (hn : n ∈ E) : (m:ℝ)*log z ≤ log n := by
    have hz0 : 0 < (z:ℝ)^m := by positivity
    simpa [Real.log_pow] using Real.log_le_log hz0 (show (z:ℝ)^m ≤ n by exact_mod_cast (hE n hn).2.1.le)
  have hl : ∑ _ ∈ E, (m:ℝ)*log z ≤ ∑ n ∈ S, log n :=
    (sum_le_sum hle).trans (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => Real.log_natCast_nonneg n))
  have hu := PowerfreeSmooth.smooth_log_mass X (z^1000) (pow_pos (by omega) _)
  change ∑ n ∈ S, _ ≤ _ at hu
  rw [Nat.cast_pow, Real.log_pow] at hu
  simp only [sum_const,nsmul_eq_mul] at hl
  apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
  apply le_of_mul_le_mul_right (a := log (z:ℝ)) _ hzlog
  push_cast at hl hu
  nlinarith only [hl.trans hu]

theorem unitary_or_smooth {n z B : ℕ} (hz : B ≤ z^1000)
    (hs : ∀ b : ℕ, b^2 ∣ n → b ≤ B) :
    PowerfreeMedium.hasLargeUnitaryPrime z n ∨ n ∈ (z^1000+1).smoothNumbers := by
  by_cases h : n ∈ (z^1000+1).smoothNumbers
  · exact Or.inr h
  left
  have he : ∃ p, p.Prime ∧ p ∣ n ∧ z^1000 < p := by
    by_contra! he
    apply h
    apply Nat.mem_smoothNumbers'.mpr
    exact fun p hp hd => Nat.lt_succ_of_le (he p hp hd)
  obtain ⟨p,hp,⟨r,hr⟩,hbig⟩ := he
  have hco : p.Coprime r := hp.coprime_iff_not_dvd.mpr (fun hd => by
    have he : p^2 ∣ n := by rw [hr,pow_two]; exact Nat.mul_dvd_mul_left p hd
    exact hbig.not_ge ((hs p he).trans hz))
  exact ⟨r,p,by rw [hr,mul_comm],hp,hbig,hco.symm⟩


theorem cutoff (a : ℝ) {η : ℝ} (hη : 0 < η) : ∃ b : ℕ, 0 < b ∧ a ≤ η*b := by
  obtain ⟨b,hb⟩ := exists_nat_gt (max (a/η) 0)
  have hb0 := (le_max_right (a/η) 0).trans_lt hb
  refine ⟨b,by exact_mod_cast hb0,?_⟩
  simpa [mul_comm] using (div_le_iff₀ hη).mp ((le_max_left _ _).trans hb.le)

theorem eventual_harmonic_ratio (m : ℕ) (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∃ Z : ℕ, ∀ z ≥ Z, 2+4*(m:ℝ)*log z ≤ η*z := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hb := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.bound (show 0 < η/(8*m) by positivity))
  obtain ⟨b,_,hb'⟩ := cutoff 4 hη
  apply eventually_atTop.1
  filter_upwards [hb,eventually_ge_atTop b] with z hz hzb
  change ‖log (z:ℝ)‖ ≤ _ * ‖(z:ℝ)‖ at hz
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _),Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)] at hz
  have hz' : 8*(m:ℝ)*log z ≤ η*z := by
    have h := mul_le_mul_of_nonneg_left hz (show (0:ℝ) ≤ 8*m by positivity)
    calc _ ≤ 8*(m:ℝ)*(η/(8*m)*z) := h
         _ = _ := by field_simp
  have hz4 := hb'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hzb) hη.le)
  linarith

end PowerfreeScales
end

section
open Finset Real Filter OMA.S_arxiv_2106_14953
namespace PowerfreeTail
open PowerfreePairs PowerfreeScales PowerfreeBandCounts PowerfreeClassification PowerfreeFactors
open scoped Classical

def Bad (T n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ T < p ∧ p^4 ∣ s n

private theorem count_eq_filter (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    count X P = (((Ioc 0 X).filter P).card:ℝ) :=
  congrArg (fun F : Finset ℕ => (F.card:ℝ))
    (filter_congr_decidable (Ioc 0 X) P (fun n => Classical.propDecidable (P n)))

set_option maxHeartbeats 700000 in
theorem aggregate {X k m T B C K : ℕ} {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ) (hm : 0 < m) (hB : 0 < B) (hC : 0 < C)
    (hK : 0 < K) (hk : 1 ≤ k) (hBT : B ≤ T)
    (hz4 : 4 ≤ tower k) (hBz : B ≤ tower k) (hzB : B^6 ≤ tower k)
    (hzL : 2*C*K ≤ tower k) (hzV : C*B^3*K^2 ≤ tower k)
    (hXLo : (tower k)^(2*m) ≤ X) (hXHi : X ≤ (tower k)^(4*m))
    (hcutB : 1 ≤ η*B) (hcutC : (∑' d : ℕ, 1/(d:ℝ)^2) ≤ η*C)
    (hcutM : 4000 ≤ η*m) (hcutT : 48*(4*(m:ℝ)+1) ≤ η*T)
    (hcutK : 16*(m:ℝ) ≤ η*K) (hcutD : δ*(2*C*K^2)*(8*m) ≤ η)
    (hπ : ∀ Q > tower k, (Q.primeCounting:ℝ) ≤ δ*Q)
    (hslow : 2+4*(m:ℝ)*log (tower k) ≤ η*(tower k)) :
    count X (Bad T) ≤ 10*η*X := by
  let z := tower k
  let A := 2*C*K^2
  have hz : 1 < z := by dsimp [z]; omega
  have hzR : (0:ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hX : 0 < X := (pow_pos (by omega : 0 < z) _).trans_le hXLo
  have hxR : (0:ℝ) ≤ X := Nat.cast_nonneg _
  obtain ⟨hU,hH,hH'⟩ := band_bounds hz4 hX hXHi
  have hHplus : (harmonic X:ℝ) ≤ (harmonic (X+1):ℝ) := by
    rw [harmonic_succ]; push_cast; linarith [show (0:ℝ) ≤ ((X:ℝ)+1)⁻¹ by positivity]
  have hHz : (harmonic (X+1):ℝ) ≤ η*z := hH'.trans hslow
  let S (n : ℕ) := n ≤ z^m
  let B₁ (n : ℕ) := ∃ b : ℕ, B < b ∧ b^2 ∣ n
  let C₁ (n : ℕ) := C*n < sigma n
  let Y (n : ℕ) := z^m < n ∧ n ∈ (z^1000+1).smoothNumbers
  let M := Medium z T
  let D := Linked z
  let J := Close z A
  let R := Recovered z K
  have hc : count X (Bad T) ≤ count X (fun n => S n ∨ B₁ n ∨ C₁ n ∨ Y n ∨ M n ∨ D n ∨ J n ∨ R n) := by
    apply mono
    intro n hr hb
    by_cases hs : S n
    · exact Or.inl hs
    right
    by_cases hsq : B₁ n
    · exact Or.inl hsq
    right
    by_cases hσ : C₁ n
    · exact Or.inl hσ
    right
    have h': ∀ b : ℕ, b^2 ∣ n → b ≤ B := fun b hd => le_of_not_gt (fun h => hsq ⟨b,h,hd⟩)
    have hn : z^m < n := lt_of_not_ge hs
    have hn1 : 1 < n := (Nat.one_le_pow m z hz.le).trans_lt hn
    have hBq := hBz.trans (Nat.le_self_pow (by decide : 1000 ≠ 0) z)
    rcases unitary_or_smooth hBq h' with hbig|hsm
    · right
      obtain ⟨p,hp,hpT,hd⟩ := hb
      by_cases hpm : p ≤ z
      · left
        refine ⟨p,hp,hpT,hpm,hbig,hd,fun hd' => ?_⟩
        exact hpT.not_ge ((h' p ((pow_dvd_pow p (by decide : 2 ≤ 4)).trans hd')).trans hBT)
      right
      obtain hl|hc|⟨hnd,hf⟩ := classify hp (lt_of_not_ge hpm) hn1 hC hK hzB hzL hzV h'
        (le_of_not_gt hσ) hd hbig
      · exact Or.inl hl
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr ⟨p,hp,lt_of_not_ge hpm,index_le hp hn1 hd,hnd,hd,hf⟩)
    · exact Or.inl ⟨hn,hsm⟩
  have hcard : count X (Bad T) ≤ count X S + (count X B₁ + (count X C₁ + (count X Y +
      (count X M + (count X D + (count X J + count X R)))))) := by
    apply hc.trans
    repeat' first | exact count_or X _ _ | apply (count_or X _ _).trans (add_le_add le_rfl ?_)
  have hS : count X S ≤ η*X := by
    have hc' : ((Ioc 0 X).filter S).card ≤ (Ioc 0 (z^m)).card := card_le_card (fun n hn =>
      mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
    have hnat : ((Ioc 0 X).filter S).card ≤ z^m := by simpa using hc'
    rw [count_eq_filter]
    apply (Nat.cast_le (α := ℝ).mpr hnat).trans ((small_inputs (by omega : 0 < z) hm hXLo).trans ?_)
    apply (div_le_iff₀ hzR).mpr
    have he := hcutB.trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr hBz) hη.le)
    nlinarith only [mul_le_mul_of_nonneg_right he hxR]
  have hBa : count X B₁ ≤ η*X := by
    apply (square_divisors (X := X) hB).trans
    rw [div_le_iff₀ (by exact_mod_cast hB)]
    nlinarith only [mul_le_mul_of_nonneg_right hcutB hxR]
  have hCa : count X C₁ ≤ η*X := by
    apply le_of_mul_le_mul_left (a := (C:ℝ)) _ (by exact_mod_cast hC)
    have he : (C:ℝ)*count X C₁ ≤ X * ∑' d : ℕ, 1/(d:ℝ)^2 := by
      rw [count_eq_filter]; exact count_large_sigma X C
    apply he.trans
    nlinarith only [mul_le_mul_of_nonneg_right hcutC hxR]
  have hY : count X Y ≤ η*X := by
    rw [count_eq_filter]
    apply (smooth_inputs ((Ioc 0 X).filter Y) hz hm (fun n hn =>
      ⟨mem_Icc.mpr (mem_Ioc.mp (mem_filter.mp hn).1),(mem_filter.mp hn).2⟩)).trans
    rw [div_le_iff₀ (by exact_mod_cast hm)]; nlinarith only [mul_le_mul_of_nonneg_right hcutM hxR]
  have hM : count X M ≤ η*X := by
    have ht : 0 < T := hB.trans_le hBT
    apply (medium_sum hk ht hH).trans
    rw [div_le_iff₀ (by exact_mod_cast ht)]; nlinarith only [mul_le_mul_of_nonneg_right hcutT hxR]
  have hD : count X D ≤ 2*η*X := by
    apply (linked_pairs ((Ioc 0 X).filter D) (by omega : 0 < z) (fun n hn => mem_filter.mp hn)).trans
    rw [div_le_iff₀ hzR]
    nlinarith only [mul_le_mul_of_nonneg_right hHz hxR]
  have hJ : count X J ≤ η*X := by
    apply (close_pairs ((Ioc 0 X).filter J) hπ (fun n hn => mem_filter.mp hn)).trans
    apply (mul_le_mul_of_nonneg_left hU (by positivity)).trans
    dsimp [A]; push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcutD hxR]
  have hR : count X R ≤ 2*η*X := by
    apply (recovered_sum hK (by omega : 0 < z) hU).trans
    have hkr : 0 < (K:ℝ) := by exact_mod_cast hK
    have h₁ : (2*X/K)*(8*(m:ℝ)) ≤ η*X := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hkr]
      nlinarith only [mul_le_mul_of_nonneg_right hcutK hxR]
    have h₂ : (X:ℝ)*(harmonic X:ℝ)/z ≤ η*X := by
      rw [div_le_iff₀ hzR]; nlinarith only [mul_le_mul_of_nonneg_right (hHplus.trans hHz) hxR]
    linarith only [h₁,h₂]
  linarith only [hcard,hS,hBa,hCa,hY,hM,hD,hJ,hR]

theorem rare : PowerfreeTransfer.LargeFourthPowersRare := by
  intro ε hε
  let η := ε/12
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨m,hm,hcutM⟩ := cutoff 4000 hη
  obtain ⟨B,hB,hcutB⟩ := cutoff 1 hη
  obtain ⟨C,hC,hcutC⟩ := cutoff (∑' d : ℕ, 1/(d:ℝ)^2) hη
  obtain ⟨K,hK,hcutK⟩ := cutoff (16*(m:ℝ)) hη
  obtain ⟨T₀,_,hcutT'⟩ := cutoff (48*(4*(m:ℝ)+1)) hη
  let T := B+T₀
  have hcutT : 48*(4*(m:ℝ)+1) ≤ η*T := hcutT'.trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left T₀ B) hη.le)
  let δ := η/((2*C*K^2:ℝ)*(8*m))
  have hden : 0 < ((2*C*K^2:ℝ)*(8*m)) := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hcutD : δ*(2*C*K^2)*(8*m) ≤ η := by
    rw [mul_assoc]; exact (div_mul_cancel₀ η hden.ne').le
  obtain ⟨Y,hY⟩ := prime_density hδ
  obtain ⟨Z₀,hZ₀⟩ := eventual_harmonic_ratio m hm hη
  let Z := 4+B+Y+Z₀+B^6+2*C*K+C*B^3*K^2
  have hev : ∀ᶠ X : ℕ in atTop, count X (Bad T) ≤ ε*X := by
    filter_upwards [scales hm Z] with X hX
    obtain ⟨k,hk,hZ,hlo,hhi⟩ := hX
    dsimp [Z] at hZ
    have ha := aggregate (X := X) (k := k) hη hδ hm hB hC hK hk (by dsimp [T]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hlo hhi hcutB hcutC hcutM hcutT hcutK hcutD
      (fun q hq => hY q (by omega)) (hZ₀ (tower k) (by omega))
    apply ha.trans
    exact mul_le_mul_of_nonneg_right (by dsimp [η]; linarith : 10*η ≤ ε) (Nat.cast_nonneg X)
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 hev
  refine ⟨T,X₀,Nat.cast_nonneg _,fun X => ?_⟩
  change count X (Bad T) ≤ ε*X + X₀
  by_cases hx : X₀ ≤ X
  · exact (hX₀ _ hx).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  · have hc : count X (Bad T) ≤ X := by
      have hf := card_le_card (filter_subset (Bad T) (Ioc 0 X))
      simpa [count] using (Nat.cast_le (α := ℝ).mpr hf)
    have hX : (X:ℝ) ≤ X₀ := by exact_mod_cast (by omega : X ≤ X₀)
    linarith [mul_nonneg hε.le (Nat.cast_nonneg X)]

end PowerfreeTail

theorem powerfree_aliquot_k_ge_four : OMA.R_arxiv_2106_14953_R1.H2 :=
  PowerfreeTransfer.h2_of_rare PowerfreeTail.rare
end

theorem OMA.solution : OMA.R_arxiv_2106_14953_R1.H2 := powerfree_aliquot_k_ge_four
