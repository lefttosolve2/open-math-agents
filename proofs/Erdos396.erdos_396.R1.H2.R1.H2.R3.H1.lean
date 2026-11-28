import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H2.R3.H1`

We bound the number of `n < N` (`18 ≤ n`) for which some prime `p` with `p^d ≤ N` violates
`v_p(descFactorial n 18) ≤ v_p(centralBinom n)`, splitting at `T = 100 * d`:
1. `p > T` with `p^2 ∣ n - i`: bounded by `18 * (N / T)` via `square_cover`.
2. `p ≤ T` (finitely many primes): for each prime `p ≤ T`, `p^{R_p} ∤ n - i` bounds
   `v_p(descFactorial n 18) < 18 * R_p`, and an exponential-moment bound on base-`p` digits
   via Kummer's theorem (`Nat.factorization_choose'`) makes `v_p(centralBinom n) < 18 * R_p`
   occupy density `≤ 1 / (10 * d * T)` for all sufficiently large `N ≥ L(d)`.
3. `p > T` with `p^d ≤ N` and `v_p(descFactorial n 18) = 1`, `v_p(centralBinom n) = 0`:
   every base-`p` digit of `n` is `< p / 2` and `n % p ∈ [0, 17]`, giving count
   `≤ 36 * (N / p) * (2 / 3) ^ (Nat.log p N - 1)`. Grouping by `K = Nat.log p N ≥ d` and
   applying a dyadic Chebyshev bound `∏_{p ∈ (2^j, 2^(j+1)]} p ∣ centralBinom (2^j) ≤ 2^(2^(j+1))`
   gives `∑_{Nat.log p N = K, p ≥ 4} 1 / p ≤ 4`, hence total count `≤ 432 * (2 / 3)^(d - 1) * N`.
-/

namespace Erdos396SmallPrimeDensity

open Finset

/-- DescFactorial as a product of shifted factors. -/
private lemma descFactorial_eq_prod (n w : ℕ) :
    n.descFactorial w = ∏ i ∈ range w, (n - i) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

/-- Factorization of `descFactorial n w` as a sum over `i < w`. -/
private lemma factorization_descFactorial (n w p : ℕ) (hn : w ≤ n) :
    (n.descFactorial w).factorization p = ∑ i ∈ range w, (n - i).factorization p := by
  rw [descFactorial_eq_prod, Nat.factorization_prod]
  · simp [Finsupp.finsetSum_apply]
  · intro i hi
    have := mem_range.mp hi
    omega

/-- Kummer base-`p` digit lower bound: every base-`p` digit `a_k(n) ≥ ⌈p / 2⌉` (i.e. `p ≤ 2 * a_k(n)`)
produces a carry at position `k + 1`, so contributes at least `1` to `v_p(centralBinom n)`. -/
private lemma digit_carries_le_centralBinom {p : ℕ} (hp : p.Prime) (n K : ℕ) :
    ((range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p))).card ≤ n.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
  let f : ℕ → ℕ := fun k => k + 1
  have hinj : Set.InjOn f ((range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p)) : Set ℕ) :=
    fun _ _ _ _ h => Nat.succ.inj h
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
  have hdig : p ≤ 2 * ((n / p ^ k) % p) := (mem_filter.mp hk).2
  have hppos : 0 < p := hp.pos
  have hpk_pos : 0 < p ^ k := pow_pos hppos k
  have hdig_le : (n / p ^ k) % p ≤ n / p ^ k := Nat.mod_le _ _
  have hpow_le : p ^ (k + 1) ≤ n + n := by
    calc p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
      _ ≤ (2 * ((n / p ^ k) % p)) * p ^ k := Nat.mul_le_mul_right _ hdig
      _ ≤ (2 * (n / p ^ k)) * p ^ k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdig_le)
      _ = 2 * ((n / p ^ k) * p ^ k) := by ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ k))
      _ = n + n := by ring
  have hlog : k + 1 ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hpow_le
  dsimp only [f]
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
  -- Show ((n / p^k) % p) * p^k ≤ n % p^(k+1)
  have hrem : ((n / p ^ k) % p) * p ^ k ≤ n % p ^ (k + 1) := by
    have hdiv_mod : n = (n / p ^ (k + 1)) * p ^ (k + 1) + n % p ^ (k + 1) := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod n (p ^ (k + 1))).symm
    have hdiv_k : n / p ^ k = (n / p ^ (k + 1)) * p + (n % p ^ (k + 1)) / p ^ k := by
      have hrewrite : n = p ^ k * ((n / p ^ (k + 1)) * p) + n % p ^ (k + 1) := by
        have h1 : p ^ (k + 1) = p ^ k * p := pow_succ p k
        calc n = (n / p ^ (k + 1)) * p ^ (k + 1) + n % p ^ (k + 1) := hdiv_mod
          _ = (n / p ^ (k + 1)) * (p ^ k * p) + n % p ^ (k + 1) := by rw [h1]
          _ = p ^ k * ((n / p ^ (k + 1)) * p) + n % p ^ (k + 1) := by ring
      conv_lhs => rw [hrewrite]
      rw [Nat.mul_add_div hpk_pos]
    have hmod_lt : (n % p ^ (k + 1)) / p ^ k < p := by
      rw [Nat.div_lt_iff_lt_mul hpk_pos, ← pow_succ']
      exact Nat.mod_lt n (pow_pos hppos (k + 1))
    have hmod_eq : (n / p ^ k) % p = (n % p ^ (k + 1)) / p ^ k := by
      rw [hdiv_k, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod_lt]
    rw [hmod_eq]
    exact Nat.div_mul_le_self (n % p ^ (k + 1)) (p ^ k)
  calc p ^ (k + 1) = p * p ^ k := by rw [pow_succ']
    _ ≤ (2 * ((n / p ^ k) % p)) * p ^ k := Nat.mul_le_mul_right _ hdig
    _ = 2 * (((n / p ^ k) % p) * p ^ k) := by ring
    _ ≤ 2 * (n % p ^ (k + 1)) := Nat.mul_le_mul_left 2 hrem
    _ = n % p ^ (k + 1) + n % p ^ (k + 1) := by ring

/-- Base-`p` digit invariance modulo `p ^ K` for `k < K`. -/
private lemma digit_mod_pow {p K k : ℕ} (hk : k < K) (n : ℕ) :
    ((n % p ^ K) / p ^ k) % p = (n / p ^ k) % p := by
  by_cases hp : p = 0
  · subst hp
    have hK : K ≠ 0 := by omega
    simp [zero_pow hK]
  have hppos : 0 < p := Nat.pos_of_ne_zero hp
  have hpk : 0 < p ^ k := pow_pos hppos k
  have hsplit : p ^ K = p ^ (K - k - 1) * p * p ^ k := by
    rw [← pow_succ, ← pow_add]
    congr 1; omega
  have hdiv_mod : n = (n / p ^ K) * p ^ K + n % p ^ K := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n (p ^ K)).symm
  have hdiv : n / p ^ k = (n / p ^ K) * p ^ (K - k - 1) * p + (n % p ^ K) / p ^ k := by
    have hrewrite : n = p ^ k * ((n / p ^ K) * p ^ (K - k - 1) * p) + n % p ^ K := by
      calc n = (n / p ^ K) * p ^ K + n % p ^ K := hdiv_mod
        _ = (n / p ^ K) * (p ^ (K - k - 1) * p * p ^ k) + n % p ^ K := by rw [hsplit]
        _ = p ^ k * ((n / p ^ K) * p ^ (K - k - 1) * p) + n % p ^ K := by ring
    conv_lhs => rw [hrewrite]
    rw [Nat.mul_add_div hpk]
  rw [hdiv, Nat.mul_add_mod_self_right]

/-- Subcase 2 per-prime zero-carry count on `range (p ^ K)` with fixed lowest digit `i`. -/
private lemma zero_carry_fixed_mod_pow {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    ∀ K : ℕ, 1 ≤ K →
      ((range (p ^ K)).filter (fun r => r % p = i ∧ ∀ k < K, 2 * ((r / p ^ k) % p) < p)).card ≤
      ((p + 1) / 2) ^ (K - 1)
  | 0, h => by omega
  | 1, _ => by
      have hsub : (range (p ^ 1)).filter (fun r => r % p = i ∧ ∀ k < 1, 2 * ((r / p ^ k) % p) < p) ⊆ {i} := by
        intro r hr
        obtain ⟨hrlt, hmod, _⟩ := mem_filter.mp hr
        have hlt : r < p := by simpa using mem_range.mp hrlt
        rw [Nat.mod_eq_of_lt hlt] at hmod
        exact mem_singleton.mpr hmod
      exact (card_le_card hsub).trans (by simp)
  | K + 2, _ => by
      let Sprev := (range (p ^ (K + 1))).filter
        (fun s => s % p = i ∧ ∀ k < K + 1, 2 * ((s / p ^ k) % p) < p)
      let Scur := (range (p ^ (K + 2))).filter
        (fun r => r % p = i ∧ ∀ k < K + 2, 2 * ((r / p ^ k) % p) < p)
      let f : ℕ → ℕ × ℕ := fun r => (r / p ^ (K + 1), r % p ^ (K + 1))
      have hinj : Set.InjOn f (Scur : Set ℕ) := by
        intro r₁ _ r₂ _ heq
        have h1 : r₁ / p ^ (K + 1) = r₂ / p ^ (K + 1) := congrArg Prod.fst heq
        have h2 : r₁ % p ^ (K + 1) = r₂ % p ^ (K + 1) := congrArg Prod.snd heq
        have e1 := Nat.div_add_mod r₁ (p ^ (K + 1))
        have e2 := Nat.div_add_mod r₂ (p ^ (K + 1))
        rw [h1, h2] at e1
        exact e1.symm.trans e2
      have hmaps : Scur.image f ⊆ (range ((p + 1) / 2)) ×ˢ Sprev := by
        intro q hq
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
        obtain ⟨hrlt, hrmod, hrdig⟩ := mem_filter.mp hr
        have hlt : r < p ^ (K + 2) := mem_range.mp hrlt
        have hppos : 0 < p := by omega
        have hpk : 0 < p ^ (K + 1) := pow_pos hppos (K + 1)
        have hqlt : r / p ^ (K + 1) < p := by
          rw [Nat.div_lt_iff_lt_mul hpk, ← pow_succ']
          exact hlt
        have hqdig : 2 * (r / p ^ (K + 1)) < p := by
          have := hrdig (K + 1) (by omega)
          rwa [Nat.mod_eq_of_lt hqlt] at this
        refine mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega), mem_filter.mpr
          ⟨mem_range.mpr (Nat.mod_lt r hpk), ?_, ?_⟩⟩
        · have h0 := digit_mod_pow (p := p) (K := K + 1) (k := 0) (by omega) r
          simp only [pow_zero, Nat.div_one] at h0
          exact h0.trans hrmod
        · intro k hk
          rw [digit_mod_pow hk r]
          exact hrdig k (by omega)
      have ih : Sprev.card ≤ ((p + 1) / 2) ^ K := zero_carry_fixed_mod_pow hp i (K + 1) (by omega)
      calc Scur.card = (Scur.image f).card := (card_image_of_injOn hinj).symm
        _ ≤ ((range ((p + 1) / 2)) ×ˢ Sprev).card := card_le_card hmaps
        _ = ((p + 1) / 2) * Sprev.card := by simp
        _ ≤ ((p + 1) / 2) * ((p + 1) / 2) ^ K := Nat.mul_le_mul_left _ ih
        _ = ((p + 1) / 2) ^ (K + 1) := by rw [pow_succ']

/-- Subcase 2 per-prime count on `range N`: for `p ≥ 3`, `K = Nat.log p N ≥ 1`, `i < p`. -/
private lemma zero_carry_fixed_mod_N {p N K i : ℕ} (hp : 3 ≤ p) (hK : 1 ≤ K) (hpK : p ^ K ≤ N) :
    (((range N).filter (fun n => n % p = i ∧ ∀ k < K, 2 * ((n / p ^ k) % p) < p)).card : ℝ) ≤
    (2 * (N : ℝ) / (p : ℝ)) * (2 / 3 : ℝ) ^ (K - 1) := by
  let S := (range N).filter (fun n => n % p = i ∧ ∀ k < K, 2 * ((n / p ^ k) % p) < p)
  let Rset := (range (p ^ K)).filter (fun r => r % p = i ∧ ∀ k < K, 2 * ((r / p ^ k) % p) < p)
  let f : ℕ → ℕ × ℕ := fun n => (n / p ^ K, n % p ^ K)
  have hpk : 0 < p ^ K := pow_pos (by omega) K
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n₁ _ n₂ _ heq
    have h1 : n₁ / p ^ K = n₂ / p ^ K := congrArg Prod.fst heq
    have h2 : n₁ % p ^ K = n₂ % p ^ K := congrArg Prod.snd heq
    have e1 := Nat.div_add_mod n₁ (p ^ K)
    have e2 := Nat.div_add_mod n₂ (p ^ K)
    rw [h1, h2] at e1; exact e1.symm.trans e2
  have hmaps : S.image f ⊆ (range (N / p ^ K + 1)) ×ˢ Rset := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    obtain ⟨hnlt, hnmod, hndig⟩ := mem_filter.mp hn
    have hdiv_le : n / p ^ K ≤ N / p ^ K := Nat.div_le_div_right (mem_range.mp hnlt).le
    dsimp only [f]
    refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hpk), ?_, ?_⟩⟩
    · have h0 := digit_mod_pow (p := p) (K := K) (k := 0) hK n
      simp only [pow_zero, Nat.div_one] at h0
      exact h0.trans hnmod
    · intro k hk
      rw [digit_mod_pow hk n]
      exact hndig k hk
  have hcard_nat : S.card ≤ (N / p ^ K + 1) * ((p + 1) / 2) ^ (K - 1) := by
    calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ ((range (N / p ^ K + 1)) ×ˢ Rset).card := card_le_card hmaps
      _ = (N / p ^ K + 1) * Rset.card := by simp
      _ ≤ (N / p ^ K + 1) * ((p + 1) / 2) ^ (K - 1) :=
          Nat.mul_le_mul_left _ (zero_carry_fixed_mod_pow (by omega) i K hK)
  have hq1 : 1 ≤ N / p ^ K := (Nat.le_div_iff_mul_le hpk).mpr (by simpa using hpK)
  have hq2 : N / p ^ K + 1 ≤ 2 * (N / p ^ K) := by omega
  have h3m : ((p + 1) / 2) * 3 ≤ 2 * p := by omega
  have hratio : (((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ) ≤ 2 / 3 := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    rw [div_le_div_iff₀ hpR (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast h3m
  have hdiv_real : ((N / p ^ K : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ K := by
    have hpkR : (0 : ℝ) < (p : ℝ) ^ K := by positivity
    rw [le_div_iff₀ hpkR]
    exact_mod_cast Nat.div_mul_le_self N (p ^ K)
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpK_split : (p : ℝ) ^ K = (p : ℝ) * (p : ℝ) ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc (S.card : ℝ) ≤ ((N / p ^ K + 1 : ℕ) : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ (K - 1) := by
        exact_mod_cast hcard_nat
    _ ≤ (2 * ((N / p ^ K : ℕ) : ℝ)) * (((p + 1) / 2 : ℕ) : ℝ) ^ (K - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hq2
    _ ≤ (2 * ((N : ℝ) / (p : ℝ) ^ K)) * (((p + 1) / 2 : ℕ) : ℝ) ^ (K - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = (2 * (N : ℝ) / (p : ℝ)) * ((((p + 1) / 2 : ℕ) : ℝ) / (p : ℝ)) ^ (K - 1) := by
        rw [hpK_split, div_pow]
        field_simp [hpR.ne', (pow_pos hpR (K - 1)).ne']
    _ ≤ (2 * (N : ℝ) / (p : ℝ)) * (2 / 3 : ℝ) ^ (K - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hratio (K - 1)

/-- Subcase 1 exponential-moment bound on `range (p ^ K)`:
`∑_{r < p^K} (1 / 2) ^ carries(r, K) ≤ (p * (5 / 6)) ^ K`. -/
private lemma exp_moment_digits {p : ℕ} (hp : 2 ≤ p) :
    ∀ K : ℕ,
      ∑ r ∈ range (p ^ K), (1 / 2 : ℝ) ^ (((range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card) ≤
      ((p : ℝ) * (5 / 6 : ℝ)) ^ K
  | 0 => by simp
  | K + 1 => by
      have hppos : 0 < p := by omega
      have hpk : 0 < p ^ K := pow_pos hppos K
      let g (r : ℕ) : ℝ := (1 / 2 : ℝ) ^ (((range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card)
      let step (q : ℕ) : ℝ := if p ≤ 2 * q then (1 / 2 : ℝ) else 1
      have hfactor : ∑ r ∈ range (p ^ (K + 1)),
          (1 / 2 : ℝ) ^ (((range (K + 1)).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card) =
          (∑ q ∈ range p, step q) * (∑ s ∈ range (p ^ K), g s) := by
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun r _ => (r / p ^ K, r % p ^ K)) ?_ ?_ ?_ ?_
        · intro r hr
          have hrlt : r < p ^ (K + 1) := mem_range.mp hr
          refine mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt r hpk)⟩
          rw [Nat.div_lt_iff_lt_mul hpk, ← pow_succ']
          exact hrlt
        · intro r₁ _ r₂ _ heq
          have h1 : r₁ / p ^ K = r₂ / p ^ K := congrArg Prod.fst heq
          have h2 : r₁ % p ^ K = r₂ % p ^ K := congrArg Prod.snd heq
          have e1 := Nat.div_add_mod r₁ (p ^ K)
          have e2 := Nat.div_add_mod r₂ (p ^ K)
          rw [h1, h2] at e1; exact e1.symm.trans e2
        · intro qs hqs
          obtain ⟨hq, hs⟩ := mem_product.mp hqs
          have hqlt := mem_range.mp hq
          have hslt := mem_range.mp hs
          refine ⟨qs.1 * p ^ K + qs.2, mem_range.mpr ?_, ?_⟩
          · calc qs.1 * p ^ K + qs.2 < qs.1 * p ^ K + p ^ K := by omega
              _ = (qs.1 + 1) * p ^ K := by ring
              _ ≤ p * p ^ K := Nat.mul_le_mul_right _ (by omega)
              _ = p ^ (K + 1) := by rw [pow_succ']
          · ext
            · dsimp
              rw [Nat.mul_comm qs.1 (p ^ K), Nat.mul_add_div hpk, Nat.div_eq_of_lt hslt, add_zero]
            · dsimp
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hslt]
        · intro r hr
          have hrlt : r < p ^ (K + 1) := mem_range.mp hr
          have hqlt : r / p ^ K < p := by
            rw [Nat.div_lt_iff_lt_mul hpk, ← pow_succ']
            exact hrlt
          have hfilt_split : ((range (K + 1)).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card =
              ((range K).filter (fun k => p ≤ 2 * (((r % p ^ K) / p ^ k) % p))).card +
              (if p ≤ 2 * (r / p ^ K) then 1 else 0) := by
            rw [Finset.range_add_one, Finset.filter_insert]
            have hcongr : (range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p)) =
                (range K).filter (fun k => p ≤ 2 * (((r % p ^ K) / p ^ k) % p)) := by
              refine Finset.filter_congr fun k hk => ?_
              rw [digit_mod_pow (mem_range.mp hk) r]
            rw [hcongr, Nat.mod_eq_of_lt hqlt]
            split_ifs with h
            · rw [Finset.card_insert_of_notMem (by simp)]
            · simp
          rw [hfilt_split, pow_add]
          dsimp only [step, g]
          split_ifs <;> ring
      -- Bound ∑ q ∈ range p, step q ≤ p * (5 / 6)
      have hstep_sum : ∑ q ∈ range p, step q ≤ (p : ℝ) * (5 / 6 : ℝ) := by
        let m := (p + 1) / 2
        have hm_le : m ≤ p := by omega
        have h3m : 3 * m ≤ 2 * p := by omega
        have hsum_eq : ∑ q ∈ range p, step q = (m : ℝ) + ((p - m : ℕ) : ℝ) * (1 / 2 : ℝ) := by
          have hpart : range p = range m ∪ Ico m p := by
            ext q; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdisj : Disjoint (range m) (Ico m p) := by
            refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
            have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
          rw [hpart, Finset.sum_union hdisj]
          have h1 : ∑ q ∈ range m, step q = (m : ℝ) := by
            calc ∑ q ∈ range m, step q = ∑ _q ∈ range m, (1 : ℝ) := by
                  refine Finset.sum_congr rfl fun q hq => ?_
                  have hlt := mem_range.mp hq
                  dsimp [step]; rw [if_neg (by dsimp [m] at hlt; omega)]
              _ = (m : ℝ) := by simp
          have h2 : ∑ q ∈ Ico m p, step q = ((p - m : ℕ) : ℝ) * (1 / 2 : ℝ) := by
            calc ∑ q ∈ Ico m p, step q = ∑ _q ∈ Ico m p, (1 / 2 : ℝ) := by
                  refine Finset.sum_congr rfl fun q hq => ?_
                  have hge := (mem_Ico.mp hq).1
                  dsimp [step]; rw [if_pos (by dsimp [m] at hge; omega)]
              _ = ((p - m : ℕ) : ℝ) * (1 / 2 : ℝ) := by simp [Nat.card_Ico]
          rw [h1, h2]
        rw [hsum_eq]
        have hsubR : ((p - m : ℕ) : ℝ) = (p : ℝ) - (m : ℝ) := Nat.cast_sub hm_le
        have h3mR : 3 * (m : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h3m
        linarith
      rw [hfactor]
      have hih := exp_moment_digits hp K
      have hsum_nn : 0 ≤ ∑ s ∈ range (p ^ K), g s := Finset.sum_nonneg fun _ _ => by positivity
      calc (∑ q ∈ range p, step q) * (∑ s ∈ range (p ^ K), g s)
          ≤ ((p : ℝ) * (5 / 6 : ℝ)) * (((p : ℝ) * (5 / 6 : ℝ)) ^ K) :=
            mul_le_mul hstep_sum hih hsum_nn (by positivity)
        _ = ((p : ℝ) * (5 / 6 : ℝ)) ^ (K + 1) := by rw [pow_succ']

/-- Markov corollary on `range N`: for any prime `p`, threshold `B`, and `K` with `p ^ K ≤ N`:
`#{n < N | carries(n, K) < B} ≤ 2 ^ (B + 1) * (5 / 6) ^ K * N`. -/
private lemma few_carries_le {p N K B : ℕ} (hp : 2 ≤ p) (_hK : 1 ≤ K) (hpK : p ^ K ≤ N) :
    (((range N).filter (fun n =>
      ((range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p))).card < B)).card : ℝ) ≤
    (2 : ℝ) ^ (B + 1) * (5 / 6 : ℝ) ^ K * (N : ℝ) := by
  let S := (range N).filter (fun n => ((range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p))).card < B)
  let Rset := (range (p ^ K)).filter (fun r => ((range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card < B)
  have hpk : 0 < p ^ K := pow_pos (by omega) K
  let f : ℕ → ℕ × ℕ := fun n => (n / p ^ K, n % p ^ K)
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro n₁ _ n₂ _ heq
    have h1 : n₁ / p ^ K = n₂ / p ^ K := congrArg Prod.fst heq
    have h2 : n₁ % p ^ K = n₂ % p ^ K := congrArg Prod.snd heq
    have e1 := Nat.div_add_mod n₁ (p ^ K); have e2 := Nat.div_add_mod n₂ (p ^ K)
    rw [h1, h2] at e1; exact e1.symm.trans e2
  have hmaps : S.image f ⊆ (range (N / p ^ K + 1)) ×ˢ Rset := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    obtain ⟨hnlt, hnc⟩ := mem_filter.mp hn
    have hdiv_le : n / p ^ K ≤ N / p ^ K := Nat.div_le_div_right (mem_range.mp hnlt).le
    dsimp only [f]
    refine mem_product.mpr ⟨mem_range.mpr (by omega), mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hpk), ?_⟩⟩
    have hcongr : (range K).filter (fun k => p ≤ 2 * (((n % p ^ K) / p ^ k) % p)) =
        (range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p)) :=
      Finset.filter_congr fun k hk => by rw [digit_mod_pow (mem_range.mp hk) n]
    rwa [hcongr]
  have hScard : S.card ≤ (N / p ^ K + 1) * Rset.card := by
    calc S.card = (S.image f).card := (card_image_of_injOn hinj).symm
      _ ≤ ((range (N / p ^ K + 1)) ×ˢ Rset).card := card_le_card hmaps
      _ = (N / p ^ K + 1) * Rset.card := by simp
  -- Markov on Rset
  have hRmarkov : (1 / 2 : ℝ) ^ B * (Rset.card : ℝ) ≤ ((p : ℝ) * (5 / 6 : ℝ)) ^ K := by
    calc (1 / 2 : ℝ) ^ B * (Rset.card : ℝ)
        = ∑ _r ∈ Rset, (1 / 2 : ℝ) ^ B := by simp [mul_comm]
      _ ≤ ∑ r ∈ Rset, (1 / 2 : ℝ) ^ (((range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hlt := (mem_filter.mp hr).2
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
      _ ≤ ∑ r ∈ range (p ^ K), (1 / 2 : ℝ) ^ (((range K).filter (fun k => p ≤ 2 * ((r / p ^ k) % p))).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ ((p : ℝ) * (5 / 6 : ℝ)) ^ K := exp_moment_digits hp K
  have hRbound : (Rset.card : ℝ) ≤ (2 : ℝ) ^ B * (p : ℝ) ^ K * (5 / 6 : ℝ) ^ K := by
    have hmul := mul_le_mul_of_nonneg_left hRmarkov (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B)
    have hcan : (2 : ℝ) ^ B * ((1 / 2 : ℝ) ^ B * (Rset.card : ℝ)) = (Rset.card : ℝ) := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [hcan, mul_pow] at hmul
    linarith
  have hq1 : 1 ≤ N / p ^ K := (Nat.le_div_iff_mul_le hpk).mpr (by simpa using hpK)
  have hq2 : N / p ^ K + 1 ≤ 2 * (N / p ^ K) := by omega
  have hdiv_real : ((N / p ^ K : ℕ) : ℝ) * (p : ℝ) ^ K ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N (p ^ K)
  calc (S.card : ℝ) ≤ ((N / p ^ K + 1 : ℕ) : ℝ) * (Rset.card : ℝ) := by exact_mod_cast hScard
    _ ≤ (2 * ((N / p ^ K : ℕ) : ℝ)) * ((2 : ℝ) ^ B * (p : ℝ) ^ K * (5 / 6 : ℝ) ^ K) :=
        mul_le_mul (by exact_mod_cast hq2) hRbound (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (B + 1) * (5 / 6 : ℝ) ^ K * (((N / p ^ K : ℕ) : ℝ) * (p : ℝ) ^ K) := by
        rw [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ (B + 1) * (5 / 6 : ℝ) ^ K * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv_real (by positivity)

/-- Elementary dyadic Chebyshev bound: `∑_{p ∈ (2^j, 2^(j+1)] prime} (1 / p) ≤ 2 / j`. -/
private lemma dyadic_prime_inv_sum (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 / (j : ℝ) := by
  let m := 2 ^ j
  let P := (Ioc m (2 * m)).filter Nat.Prime
  have hPeq : (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime = P := by
    congr 1; rw [pow_succ']
  rw [hPeq]
  -- Every p ∈ P divides centralBinom m
  have hdvd_each : ∀ p ∈ P, p ∣ m.centralBinom := by
    intro p hp
    obtain ⟨hIoc, hpP⟩ := mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := mem_Ioc.mp hIoc
    have hfac : p ∣ (2 * m).factorial := hpP.dvd_factorial.mpr hle
    have hnot : ¬ p ∣ m.factorial := by
      rw [hpP.dvd_factorial]; omega
    have hcb : m.centralBinom * (m.factorial * m.factorial) = (2 * m).factorial := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      rw [show 2 * m - m = m by omega] at h
      simpa [mul_assoc] using h
    rw [← hcb] at hfac
    rcases hpP.dvd_mul.mp hfac with h1 | h2
    · exact h1
    · exfalso
      rcases hpP.dvd_mul.mp h2 with h3 | h3 <;> exact hnot h3
  have hprod_dvd : ∏ p ∈ P, p ∣ m.centralBinom :=
    Finset.prod_primes_dvd m.centralBinom (fun p hp => (mem_filter.mp hp).2.prime) hdvd_each
  have hprod_le : ∏ p ∈ P, p ≤ m.centralBinom :=
    Nat.le_of_dvd (Nat.centralBinom_pos m) hprod_dvd
  have hcb_le : m.centralBinom ≤ 2 ^ (2 * m) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_two_pow (2 * m) m
  have hprod_ge : 2 ^ (j * P.card) ≤ ∏ p ∈ P, p := by
    calc 2 ^ (j * P.card) = (2 ^ j) ^ P.card := by rw [pow_mul]
      _ = ∏ _p ∈ P, m := by simp [m]
      _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hexp_le : j * P.card ≤ 2 * m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hprod_ge.trans (hprod_le.trans hcb_le))
  have hcard_bound : (P.card : ℝ) / (m : ℝ) ≤ 2 / (j : ℝ) := by
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by positivity)
    rw [div_le_div_iff₀ hmR hjR]
    have h1 : (j : ℝ) * (P.card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hexp_le
    linarith
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ P, (1 : ℝ) / (m : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hgt := (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by positivity)
        exact one_div_le_one_div_of_le hmR (by exact_mod_cast hgt.le)
    _ = (P.card : ℝ) / (m : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ 2 / (j : ℝ) := hcard_bound

/-- Grouping by `Nat.log p N = K`: for any `N ≥ 2` and `K ≥ 2`,
`∑_{p ∈ range (N + 1), p.Prime ∧ 4 ≤ p ∧ Nat.log p N = K} (1 / p) ≤ 4`. -/
private lemma prime_inv_sum_at_log {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    ∑ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ 4 ≤ p ∧ Nat.log p N = K),
      (1 : ℝ) / (p : ℝ) ≤ 4 := by
  let L2 := Nat.log 2 N
  let jmin := max 2 (L2 / (K + 1))
  let jmax := L2 / K
  let S := (range (N + 1)).filter (fun p => p.Prime ∧ 4 ≤ p ∧ Nat.log p N = K)
  have hcover : S ⊆ (Icc jmin jmax).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨_, hpP, hp4, hlogK⟩ := mem_filter.mp hp
    -- Choose j = Nat.log 2 (p - 1), so 2^j < p ≤ 2^(j+1)
    let j := Nat.log 2 (p - 1)
    have h2j_lt : 2 ^ j < p := by
      have h := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
      dsimp only [j]; omega
    have hp_le_2j1 : p ≤ 2 ^ (j + 1) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
      dsimp only [j]; omega
    have hj2 : 2 ≤ j := by
      have hp5 : 5 ≤ p := by
        have hne4 : p ≠ 4 := by intro h; subst h; norm_num at hpP
        omega
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    have hpk_le : p ^ K ≤ N := hlogK ▸ Nat.pow_log_le_self p (by omega)
    have hN_lt_pk1 : N < p ^ (K + 1) := hlogK ▸ Nat.lt_pow_succ_log_self hpP.one_lt N
    have h2L2_le : 2 ^ L2 ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hN_lt_2L2 : N < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hj_hi : j ≤ jmax := by
      have h1 : 2 ^ (j * K) < 2 ^ (L2 + 1) := by
        calc 2 ^ (j * K) = (2 ^ j) ^ K := by rw [pow_mul]
          _ < p ^ K := Nat.pow_lt_pow_left h2j_lt (by omega)
          _ ≤ N := hpk_le
          _ < 2 ^ (L2 + 1) := hN_lt_2L2
      have h2 : j * K < L2 + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
      exact (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr (by omega)
    have hj_lo : L2 / (K + 1) ≤ j := by
      have h1 : 2 ^ L2 < 2 ^ ((j + 1) * (K + 1)) := by
        calc 2 ^ L2 ≤ N := h2L2_le
          _ < p ^ (K + 1) := hN_lt_pk1
          _ ≤ (2 ^ (j + 1)) ^ (K + 1) := Nat.pow_le_pow_left hp_le_2j1 (K + 1)
          _ = 2 ^ ((j + 1) * (K + 1)) := by rw [pow_mul]
      have h2 : L2 < (j + 1) * (K + 1) := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
      have h3 : L2 / (K + 1) * (K + 1) ≤ L2 := Nat.div_mul_le_self L2 (K + 1)
      have h4 : L2 / (K + 1) < j + 1 := by
        by_contra hge
        have : (j + 1) * (K + 1) ≤ L2 / (K + 1) * (K + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨max_le hj2 hj_lo, hj_hi⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨h2j_lt, hp_le_2j1⟩, hpP⟩⟩
  have hsum_biUnion : ∀ s : Finset ℕ,
      ∑ p ∈ s.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) ≤
      ∑ j ∈ s, ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have h1 : ∑ p ∈ ((Ioc (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime ∪
          s.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)), (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ (Ioc (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
          (∑ p ∈ s.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ)) := by
        have hui := Finset.sum_union_inter
          (s₁ := (Ioc (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime)
          (s₂ := s.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime))
          (f := fun p => (1 : ℝ) / (p : ℝ))
        have hnn : (0 : ℝ) ≤ ∑ p ∈ ((Ioc (2 ^ a) (2 ^ (a + 1))).filter Nat.Prime ∩
            s.biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime)), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        linarith
      linarith
  have hsum1 : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ ∑ j ∈ Icc jmin jmax, (2 : ℝ) / (j : ℝ) := by
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Icc jmin jmax).biUnion (fun j => (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Icc jmin jmax, ∑ p ∈ (Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
          hsum_biUnion (Icc jmin jmax)
      _ ≤ ∑ j ∈ Icc jmin jmax, (2 : ℝ) / (j : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := by have := (mem_Icc.mp hj).1; dsimp [jmin] at this; omega
          exact dyadic_prime_inv_sum j hj1
  have hjmin2 : 2 ≤ jmin := le_max_left 2 _
  have hsum2 : ∑ j ∈ Icc jmin jmax, (2 : ℝ) / (j : ℝ) ≤ 4 := by
    by_cases hle : jmin ≤ jmax
    · have hjminR : (0 : ℝ) < (jmin : ℝ) := by exact_mod_cast (show 0 < jmin by omega)
      have hcnt : jmax - jmin + 1 ≤ 2 * jmin := by
        by_cases hsmall : L2 / (K + 1) < 2
        · have hL2 : L2 < 2 * (K + 1) := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < K + 1)).mp hsmall
            omega
          have hjmax3 : jmax ≤ 3 := by
            dsimp [jmax]
            have : L2 < 4 * K := by omega
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < K)).mpr this
            omega
          dsimp [jmin]; omega
        · have hjmin_eq : jmin = L2 / (K + 1) := by dsimp [jmin]; omega
          have hL2 : L2 < (jmin + 1) * (K + 1) := by
            have h1 := Nat.lt_mul_div_succ L2 (by omega : 0 < K + 1)
            rw [← hjmin_eq] at h1
            nlinarith
          have hjmax_mul : jmax * K ≤ L2 := Nat.div_mul_le_self L2 K
          have hdiv2 : jmin ≤ 2 * (jmin / 2) + 1 := by omega
          have hbound : jmax ≤ jmin + jmin / 2 + 2 := by
            nlinarith
          omega
      calc ∑ j ∈ Icc jmin jmax, (2 : ℝ) / (j : ℝ)
          ≤ ∑ _j ∈ Icc jmin jmax, (2 : ℝ) / (jmin : ℝ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hge := (mem_Icc.mp hj).1
            exact div_le_div_of_nonneg_left (by norm_num) hjminR (by exact_mod_cast hge)
        _ = ((jmax + 1 - jmin : ℕ) : ℝ) * (2 / (jmin : ℝ)) := by simp [Nat.card_Icc]
        _ ≤ (2 * (jmin : ℝ)) * (2 / (jmin : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast (show jmax + 1 - jmin ≤ 2 * jmin by omega)
        _ = 4 := by field_simp [hjminR.ne']; norm_num
    · have hemp : Icc jmin jmax = ∅ := Finset.Icc_eq_empty hle
      rw [hemp]; norm_num
  exact hsum1.trans hsum2

/-- Geometric tail bound: `∀ d ≥ 40, 864 * (d : ℝ) * (2 / 3 : ℝ) ^ (d - 1) ≤ 1 / 5`. -/
private lemma geom_tail_small (d : ℕ) (hd : 40 ≤ d) :
    864 * (d : ℝ) * (2 / 3 : ℝ) ^ (d - 1) ≤ 1 / 5 := by
  have hstep : ∀ k : ℕ, 40 ≤ k →
      864 * ((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ k ≤ 864 * (k : ℝ) * (2 / 3 : ℝ) ^ (k - 1) := by
    intro k hk
    have hpow : (2 / 3 : ℝ) ^ k = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow]
    have hlin : ((k + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ≤ (k : ℝ) := by
      have hkR : (40 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; linarith
    have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hbase : 864 * (40 : ℝ) * (2 / 3 : ℝ) ^ 39 ≤ 1 / 5 := by norm_num
  have hind : ∀ n : ℕ, 864 * ((40 + n : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (40 + n - 1) ≤ 1 / 5 := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have heq : 40 + (n + 1) - 1 = 40 + n := by omega
      rw [heq]
      exact (hstep (40 + n) (by omega)).trans ih
  have hd_eq : d = 40 + (d - 40) := by omega
  conv_lhs => rw [hd_eq]
  exact hind (d - 40)

end Erdos396SmallPrimeDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.H1 := by
  classical
  refine ⟨40, fun d hd => ?_⟩
  let T : ℕ := 100 * d
  have hT_pos : 0 < T := by dsimp [T]; omega
  have hT18 : 18 < T := by dsimp [T]; omega
  -- For each small prime p ≤ T, choose R_p = 360 * d * T and threshold L_p
  let Rp : ℕ := 360 * d * T
  let Bp : ℕ := 18 * Rp
  -- Find a single K₀ so 2 ^ (Bp + 1) * (5 / 6) ^ K₀ ≤ 1 / (10 * d * T)
  have hlim : Filter.Tendsto (fun K : ℕ => (2 : ℝ) ^ (Bp + 1) * (5 / 6 : ℝ) ^ K)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun K : ℕ => (5 / 6 : ℝ) ^ K) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using h0.const_mul ((2 : ℝ) ^ (Bp + 1))
  have hε : (0 : ℝ) < 1 / (10 * (d : ℝ) * (T : ℝ)) := by positivity
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.1 hlim).2 _ hε)
  let Kmin := max K₀ 1
  let L : ℕ := max (max 2 (T ^ Rp)) (T ^ Kmin)
  refine ⟨L, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans ((le_max_left _ _).trans hN)
  have hN_Rp : T ^ Rp ≤ N := (le_max_right 2 _).trans ((le_max_left _ _).trans hN)
  have hN_Kmin : T ^ Kmin ≤ N := (le_max_right _ _).trans hN
  let B := (Finset.range N).filter (fun n => 18 ≤ n ∧
    ∃ p : ℕ, p.Prime ∧ p ^ d ≤ N ∧
      n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  -- Subcase 0: square_cover for p > T
  obtain ⟨Esq, hEsq_card, hEsq_cov⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.square_cover N T 18 hT_pos
  -- Subcase 1: small primes p ≤ T
  let smallPrimes := (Finset.Icc 1 T).filter Nat.Prime
  let Bsmall := smallPrimes.biUnion fun p =>
    (Finset.range N).filter (fun n => 18 ≤ n ∧
      n.centralBinom.factorization p < (n.descFactorial 18).factorization p)
  -- Subcase 2: large primes p > T with p^d ≤ N, p ∣ descFactorial n 18, and v_p(centralBinom n) = 0
  let largePrimes := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ T < p ∧ p ^ d ≤ N)
  let Blarge := largePrimes.biUnion fun p =>
    (Finset.range 18).biUnion fun i =>
      (Finset.range N).filter (fun n =>
        n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)
  -- Show B ⊆ Esq ∪ Bsmall ∪ Blarge
  have hBsub : B ⊆ Esq ∪ Bsmall ∪ Blarge := by
    intro n hn
    obtain ⟨hnlt, h18, p, hp, hpd, hltv⟩ := Finset.mem_filter.mp hn
    have hNlt := Finset.mem_range.mp hnlt
    by_cases hpT : p ≤ T
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hpT⟩, hp⟩,
        Finset.mem_filter.mpr ⟨hnlt, h18, hltv⟩⟩
    · have hp_gt : T < p := by omega
      have hnz : n.descFactorial 18 ≠ 0 := (Nat.descFactorial_pos.mpr h18).ne'
      by_cases hv2 : 2 ≤ (n.descFactorial 18).factorization p
      · have hsq : p ^ 2 ∣ n.descFactorial 18 := (hp.pow_dvd_iff_le_factorization hnz).mpr hv2
        obtain ⟨i, hi, hdv⟩ :=
          OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.square_offset hp 18 h18 (by omega) hsq
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (hEsq_cov n hNlt h18 i hi p hp_gt hdv))
      · have hv1 : (n.descFactorial 18).factorization p = 1 := by omega
        have hcb0 : n.centralBinom.factorization p = 0 := by omega
        have hdvd1 : p ∣ n.descFactorial 18 := Nat.dvd_of_factorization_pos (by omega)
        obtain ⟨i, hi, hdi⟩ := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3.divisor_offset hp 18 hdvd1
        have hmod : n % p = i := by
          obtain ⟨q, hq⟩ := hdi
          have hnq : n = q * p + i := by
            have hq' : n - i = q * p := by rw [hq, Nat.mul_comm]
            omega
          rw [hnq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hdigits : ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p := by
          intro k hk
          by_contra hge
          have h1 : 1 ≤ ((Finset.range (Nat.log p N)).filter
              (fun j => p ≤ 2 * ((n / p ^ j) % p))).card :=
            Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by omega⟩⟩
          have h2 := Erdos396SmallPrimeDensity.digit_carries_le_centralBinom hp n (Nat.log p N)
          omega
        have hp_le_N : p ≤ N := le_trans (Nat.le_self_pow (by omega) p) hpd
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp_gt, hpd⟩,
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
            Finset.mem_filter.mpr ⟨hnlt, hmod, hdigits⟩⟩⟩)
  -- Bound 1: (Esq.card : ℝ) ≤ (18 / 100) * (N / d)
  have hEsq_R : (Esq.card : ℝ) ≤ (18 / 100 : ℝ) * ((N : ℝ) / (d : ℝ)) := by
    have h1 : (Esq.card : ℝ) ≤ 18 * ((N / T : ℕ) : ℝ) := by exact_mod_cast hEsq_card
    have h2 : ((N / T : ℕ) : ℝ) ≤ (N : ℝ) / (T : ℝ) := by
      have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
      rw [le_div_iff₀ hTR]; exact_mod_cast Nat.div_mul_le_self N T
    have hT_eq : (T : ℝ) = 100 * (d : ℝ) := by exact_mod_cast rfl
    rw [hT_eq] at h2
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    calc (Esq.card : ℝ) ≤ 18 * ((N / T : ℕ) : ℝ) := h1
      _ ≤ 18 * ((N : ℝ) / (100 * (d : ℝ))) := by linarith
      _ = (18 / 100 : ℝ) * ((N : ℝ) / (d : ℝ)) := by ring
  -- Bound 2: (Bsmall.card : ℝ) ≤ (1 / 5) * (N / d)
  have hBsmall_R : (Bsmall.card : ℝ) ≤ (1 / 5 : ℝ) * ((N : ℝ) / (d : ℝ)) := by
    have hper_p : ∀ p ∈ smallPrimes,
        (((Finset.range N).filter (fun n => 18 ≤ n ∧
          n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card : ℝ) ≤
        (1 / 5 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) := by
      intro p hpS
      obtain ⟨hpIcc, hpP⟩ := Finset.mem_filter.mp hpS
      have hp_le_T : p ≤ T := (Finset.mem_Icc.mp hpIcc).2
      let S1 := (Finset.range 18).biUnion fun i =>
        (Finset.range N).filter (fun n => 18 ≤ n ∧ p ^ Rp ∣ n - i)
      let K := Nat.log p N
      let S2 := (Finset.range N).filter (fun n =>
        ((Finset.range K).filter (fun k => p ≤ 2 * ((n / p ^ k) % p))).card < Bp)
      have hsub12 : (Finset.range N).filter (fun n => 18 ≤ n ∧
          n.centralBinom.factorization p < (n.descFactorial 18).factorization p) ⊆ S1 ∪ S2 := by
        intro n hn
        obtain ⟨hnlt, h18, hltv⟩ := Finset.mem_filter.mp hn
        by_cases hex : ∃ i < 18, p ^ Rp ∣ n - i
        · obtain ⟨i, hi, hdvd⟩ := hex
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
            Finset.mem_filter.mpr ⟨hnlt, h18, hdvd⟩⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnlt, ?_⟩)
          have hdesc_lt : (n.descFactorial 18).factorization p < Bp := by
            rw [Erdos396SmallPrimeDensity.factorization_descFactorial n 18 p h18]
            have hterm : ∀ i ∈ Finset.range 18, (n - i).factorization p < Rp := by
              intro i hi
              have hi18 := Finset.mem_range.mp hi
              have hnot : ¬ p ^ Rp ∣ n - i := fun h => hex ⟨i, hi18, h⟩
              by_contra hge
              exact hnot ((hpP.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
            have hsum_lt : ∑ i ∈ Finset.range 18, (n - i).factorization p < ∑ _i ∈ Finset.range 18, Rp :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ hterm
            simpa [Bp] using hsum_lt
          have hcar := Erdos396SmallPrimeDensity.digit_carries_le_centralBinom hpP n K
          omega
      -- Bound S1.card ≤ 18 * (N / p^Rp + 1) ≤ (1 / 10) * (N / (d * T))
      have hS1_R : (S1.card : ℝ) ≤ (1 / 10 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) := by
        have hS1_nat : S1.card ≤ 18 * (N / p ^ Rp + 1) := by
          calc S1.card ≤ ∑ i ∈ Finset.range 18,
                ((Finset.range N).filter (fun n => 18 ≤ n ∧ p ^ Rp ∣ n - i)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _i ∈ Finset.range 18, (N / p ^ Rp + 1) := by
                refine Finset.sum_le_sum fun i hi => ?_
                have hi18 : i < 18 := Finset.mem_range.mp hi
                let A := (Finset.range N).filter (fun n => 18 ≤ n ∧ p ^ Rp ∣ n - i)
                have hinj : Set.InjOn (fun n => (n - i) / p ^ Rp) (A : Set ℕ) := by
                  intro n₁ h1 n₂ h2 heq
                  obtain ⟨_, h18_1, hd1⟩ := Finset.mem_filter.mp h1
                  obtain ⟨_, h18_2, hd2⟩ := Finset.mem_filter.mp h2
                  have e1 := Nat.div_mul_cancel hd1
                  have e2 := Nat.div_mul_cancel hd2
                  dsimp only at heq
                  rw [heq] at e1
                  have : n₁ - i = n₂ - i := e1.symm.trans e2
                  omega
                have hsubA : A.image (fun n => (n - i) / p ^ Rp) ⊆ Finset.range (N / p ^ Rp + 1) := by
                  intro q hq
                  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
                  have hnlt := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
                  have hle : (n - i) / p ^ Rp ≤ N / p ^ Rp := Nat.div_le_div_right (by omega)
                  exact Finset.mem_range.mpr (by omega)
                calc A.card = (A.image (fun n => (n - i) / p ^ Rp)).card := (Finset.card_image_of_injOn hinj).symm
                  _ ≤ (Finset.range (N / p ^ Rp + 1)).card := Finset.card_le_card hsubA
                  _ = N / p ^ Rp + 1 := Finset.card_range _
            _ = 18 * (N / p ^ Rp + 1) := by simp
        have hpRp_le : p ^ Rp ≤ N := (Nat.pow_le_pow_left hp_le_T Rp).trans hN_Rp
        have hpRp_pos : 0 < p ^ Rp := pow_pos hpP.pos Rp
        have hq1 : 1 ≤ N / p ^ Rp := (Nat.le_div_iff_mul_le hpRp_pos).mpr (by simpa using hpRp_le)
        have hq2 : N / p ^ Rp + 1 ≤ 2 * (N / p ^ Rp) := by omega
        have hpRp_ge : 360 * d * T ≤ p ^ Rp := by
          have h2 : Rp < 2 ^ Rp := Nat.lt_pow_self (by decide : 1 < 2)
          have hpow : 2 ^ Rp ≤ p ^ Rp := Nat.pow_le_pow_left hpP.two_le Rp
          exact (le_of_lt h2).trans hpow
        have hdivR : ((N / p ^ Rp : ℕ) : ℝ) ≤ (N : ℝ) / ((360 * d * T : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < ((360 * d * T : ℕ) : ℝ) := by positivity
          rw [le_div_iff₀ hpos]
          have h1 : (N / p ^ Rp) * (360 * d * T) ≤ N :=
            (Nat.mul_le_mul_left _ hpRp_ge).trans (Nat.div_mul_le_self N (p ^ Rp))
          exact_mod_cast h1
        have hS1_R' : (S1.card : ℝ) ≤ 36 * ((N / p ^ Rp : ℕ) : ℝ) := by
          have : S1.card ≤ 36 * (N / p ^ Rp) := by omega
          exact_mod_cast this
        have hcast : ((360 * d * T : ℕ) : ℝ) = 360 * (d : ℝ) * (T : ℝ) := by push_cast; ring
        rw [hcast] at hdivR
        have h36 : 36 * ((N : ℝ) / (360 * (d : ℝ) * (T : ℝ))) =
            (1 / 10 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) := by ring
        linarith
      -- Bound S2.card ≤ (1 / 10) * (N / (d * T)) via few_carries_le
      have hS2_R : (S2.card : ℝ) ≤ (1 / 10 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) := by
        have hpKmin : p ^ Kmin ≤ N := (Nat.pow_le_pow_left hp_le_T Kmin).trans hN_Kmin
        have hK_ge : Kmin ≤ K := Nat.le_log_of_pow_le hpP.one_lt hpKmin
        have hK1 : 1 ≤ K := (le_max_right K₀ 1).trans hK_ge
        have hK0 : K₀ ≤ K := (le_max_left K₀ 1).trans hK_ge
        have hpK : p ^ K ≤ N := Nat.pow_log_le_self p (by omega)
        have hfew := Erdos396SmallPrimeDensity.few_carries_le (B := Bp) hpP.two_le hK1 hpK
        have hsmall := (hK₀ K hK0).le
        calc (S2.card : ℝ) ≤ (2 : ℝ) ^ (Bp + 1) * (5 / 6 : ℝ) ^ K * (N : ℝ) := hfew
          _ ≤ (1 / (10 * (d : ℝ) * (T : ℝ))) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg N)
          _ = (1 / 10 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) := by ring
      have hcard_u : ((Finset.range N).filter (fun n => 18 ≤ n ∧
          n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card ≤
          S1.card + S2.card := (Finset.card_le_card hsub12).trans (Finset.card_union_le _ _)
      have hcard_uR : (((Finset.range N).filter (fun n => 18 ≤ n ∧
          n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card : ℝ) ≤
          (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hcard_u
      linarith
    have hsp_card : smallPrimes.card ≤ T :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hbi : (Bsmall.card : ℝ) ≤ ∑ p ∈ smallPrimes,
        (((Finset.range N).filter (fun n => 18 ≤ n ∧
          n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := smallPrimes))
    calc (Bsmall.card : ℝ)
        ≤ ∑ p ∈ smallPrimes, (((Finset.range N).filter (fun n => 18 ≤ n ∧
            n.centralBinom.factorization p < (n.descFactorial 18).factorization p)).card : ℝ) := hbi
      _ ≤ ∑ _p ∈ smallPrimes, (1 / 5 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ))) :=
          Finset.sum_le_sum hper_p
      _ = (smallPrimes.card : ℝ) * ((1 / 5 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ)))) := by simp
      _ ≤ (T : ℝ) * ((1 / 5 : ℝ) * ((N : ℝ) / ((d : ℝ) * (T : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hsp_card) (by positivity)
      _ = (1 / 5 : ℝ) * ((N : ℝ) / (d : ℝ)) := by
          have hTR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_pos
          field_simp [hTR.ne']
  -- Bound 3: (Blarge.card : ℝ) ≤ 432 * (2 / 3) ^ (d - 1) * N
  have hBlarge_R : (Blarge.card : ℝ) ≤ 432 * (2 / 3 : ℝ) ^ (d - 1) * (N : ℝ) := by
    have hper_p : ∀ p ∈ largePrimes,
        (((Finset.range 18).biUnion fun i =>
          (Finset.range N).filter (fun n =>
            n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)).card : ℝ) ≤
        36 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * ((1 : ℝ) / (p : ℝ)) := by
      intro p hpL
      obtain ⟨_, hpP, hpT, hpd⟩ := Finset.mem_filter.mp hpL
      have hK_ge_d : d ≤ Nat.log p N := Nat.le_log_of_pow_le hpP.one_lt hpd
      have hK1 : 1 ≤ Nat.log p N := by omega
      have hpK : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
      have hbi : (((Finset.range 18).biUnion fun i =>
          (Finset.range N).filter (fun n =>
            n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)).card : ℝ) ≤
          ∑ i ∈ Finset.range 18,
            (((Finset.range N).filter (fun n =>
              n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := Finset.range 18))
      calc _ ≤ ∑ i ∈ Finset.range 18,
              (((Finset.range N).filter (fun n =>
                n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)).card : ℝ) := hbi
        _ ≤ ∑ _i ∈ Finset.range 18, (2 * (N : ℝ) / (p : ℝ)) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) :=
            Finset.sum_le_sum fun i _ =>
              Erdos396SmallPrimeDensity.zero_carry_fixed_mod_N (by omega) hK1 hpK
        _ = 36 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * ((1 : ℝ) / (p : ℝ)) := by
            simp; ring
    -- Partition largePrimes by K = Nat.log p N ∈ Icc d (Nat.log 2 N)
    let L2 := Nat.log 2 N
    have hmaps : Set.MapsTo (fun p => Nat.log p N) (largePrimes : Set ℕ) (Finset.Icc d L2 : Set ℕ) := by
      intro p hp
      obtain ⟨_, hpP, _, hpd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le hpP.one_lt hpd, ?_⟩)
      exact Nat.log_anti_left (by decide : 1 < 2) hpP.two_le
    have hbi_large : (Blarge.card : ℝ) ≤
        ∑ p ∈ largePrimes, 36 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * ((1 : ℝ) / (p : ℝ)) := by
      have h1 : (Blarge.card : ℝ) ≤ ∑ p ∈ largePrimes,
          (((Finset.range 18).biUnion fun i =>
            (Finset.range N).filter (fun n =>
              n % p = i ∧ ∀ k < Nat.log p N, 2 * ((n / p ^ k) % p) < p)).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := largePrimes))
      exact h1.trans (Finset.sum_le_sum hper_p)
    have hpart := (Finset.sum_fiberwise_of_maps_to (fun p hp => hmaps hp)
      (fun p => 36 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * ((1 : ℝ) / (p : ℝ)))).symm
    rw [hpart] at hbi_large
    have hgeom_sum : ∑ K ∈ Finset.Icc d L2, (2 / 3 : ℝ) ^ (K - 1) ≤ 3 * (2 / 3 : ℝ) ^ (d - 1) := by
      by_cases hdL : d ≤ L2
      · have hbij : ∑ K ∈ Finset.Icc d L2, (2 / 3 : ℝ) ^ (K - 1) =
            (2 / 3 : ℝ) ^ (d - 1) * ∑ j ∈ Finset.range (L2 - d + 1), (2 / 3 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun K _ => K - d) ?_ ?_ ?_ ?_
          · intro K hK; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hK; exact Finset.mem_range.mpr (by omega)
          · intro K₁ h1 K₂ h2 heq
            have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
          · intro j hj
            have hjlt := Finset.mem_range.mp hj
            exact ⟨d + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro K hK
            have h1 := (Finset.mem_Icc.mp hK).1
            rw [← pow_add]; congr 1; omega
        rw [hbij]
        have hgp : ∑ j ∈ Finset.range (L2 - d + 1), (2 / 3 : ℝ) ^ j ≤ 3 := by
          have h := geom_sum_eq (by norm_num : (2 / 3 : ℝ) ≠ 1) (L2 - d + 1)
          rw [h]
          have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (L2 - d + 1) := by positivity
          have heq : ((2 / 3 : ℝ) ^ (L2 - d + 1) - 1) / (2 / 3 - 1) =
              3 * (1 - (2 / 3 : ℝ) ^ (L2 - d + 1)) := by ring
          rw [heq]
          linarith
        have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (d - 1) := by positivity
        nlinarith
      · rw [Finset.Icc_eq_empty hdL, Finset.sum_empty]
        positivity
    calc (Blarge.card : ℝ)
        ≤ ∑ K ∈ Finset.Icc d L2, ∑ p ∈ largePrimes.filter (fun p => Nat.log p N = K),
            36 * (N : ℝ) * (2 / 3 : ℝ) ^ (Nat.log p N - 1) * ((1 : ℝ) / (p : ℝ)) := hbi_large
      _ = ∑ K ∈ Finset.Icc d L2,
            36 * (N : ℝ) * (2 / 3 : ℝ) ^ (K - 1) *
              ∑ p ∈ largePrimes.filter (fun p => Nat.log p N = K), (1 : ℝ) / (p : ℝ) := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ K ∈ Finset.Icc d L2, 36 * (N : ℝ) * (2 / 3 : ℝ) ^ (K - 1) * 4 := by
          refine Finset.sum_le_sum fun K hK => ?_
          have hK2 : 2 ≤ K := by have := (Finset.mem_Icc.mp hK).1; omega
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsubK : largePrimes.filter (fun p => Nat.log p N = K) ⊆
              (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 4 ≤ p ∧ Nat.log p N = K) := by
            intro p hp
            obtain ⟨hpL, hlogK⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpr, hpP, hpT, _⟩ := Finset.mem_filter.mp hpL
            exact Finset.mem_filter.mpr ⟨hpr, hpP, by omega, hlogK⟩
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsubK fun _ _ _ => by positivity).trans
            (Erdos396SmallPrimeDensity.prime_inv_sum_at_log hN2 hK2)
      _ = 144 * (N : ℝ) * ∑ K ∈ Finset.Icc d L2, (2 / 3 : ℝ) ^ (K - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 144 * (N : ℝ) * (3 * (2 / 3 : ℝ) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = 432 * (2 / 3 : ℝ) ^ (d - 1) * (N : ℝ) := by ring
  -- Combine all 3 bounds!
  have hBcard : (B.card : ℝ) ≤ (Esq.card : ℝ) + (Bsmall.card : ℝ) + (Blarge.card : ℝ) := by
    have hnat : B.card ≤ Esq.card + Bsmall.card + Blarge.card :=
      (Finset.card_le_card hBsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  have htail := Erdos396SmallPrimeDensity.geom_tail_small d hd
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hfinalR : (2 * (d : ℝ)) * (B.card : ℝ) ≤ (N : ℝ) := by
    have h1 : (2 * (d : ℝ)) * (B.card : ℝ) ≤
        (2 * (d : ℝ)) * ((18 / 100 : ℝ) * ((N : ℝ) / (d : ℝ)) +
          (1 / 5 : ℝ) * ((N : ℝ) / (d : ℝ)) + 432 * (2 / 3 : ℝ) ^ (d - 1) * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * (d : ℝ)) * ((18 / 100 : ℝ) * ((N : ℝ) / (d : ℝ)) +
          (1 / 5 : ℝ) * ((N : ℝ) / (d : ℝ)) + 432 * (2 / 3 : ℝ) ^ (d - 1) * (N : ℝ)) =
        ((76 / 100 : ℝ) + 864 * (d : ℝ) * (2 / 3 : ℝ) ^ (d - 1)) * (N : ℝ) := by
      field_simp [hdR.ne']; ring
    rw [h2] at h1
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  exact_mod_cast hfinalR
