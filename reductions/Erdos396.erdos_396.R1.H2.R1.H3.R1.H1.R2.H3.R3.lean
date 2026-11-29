import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Kummer Valuation Identity, Squarefree Sieve, and Medium-Prime Cofactor Carries

Reduce `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3` along squared-factorial progressions
`a + (k + 2) + 1 = M * (u + 1)` with `M = B.factorial ^ 2` (`B ≥ 8 * C₀ * (k + 2)`):
1. Prove the exact Kummer valuation identity (`centralBinom_factorization_eq_carry_card`)
   by combining Legendre's factorial formula on `Icc 1 (Nat.«log» p (2 * n))` with the given
   upper bound and per-carry lower bound (`carry_term_eq_one`), and lift cofactor carries
   `p ^ s ≤ 2 * ((n / p) % p ^ s)` (`1 ≤ s`) into the logarithmic carry filter at `s + 1`
   (`cofactor_carry_mem_log_filter`).
2. Eliminate all primes `k + 2 < p ≤ B` algebraically, since `p ∣ B.factorial ^ 2 ∣ a + (k + 2) + 1`
   prevents `p` from dividing `a + j` (`1 ≤ j ≤ k + 2`).
3. Eliminate all square prime factors `p ^ 2 ∣ M * (u + 1) - 1 - i` for `p > B` via
   telescoping reciprocal-square and square-root bounds (`square_primes_bad_card_le`),
   reducing `(a + j).factorization p ≤ (a + j).centralBinom.factorization p` to `1 ≤ carry_card`.
4. Eliminate all fixed primes `B < p ≤ M` via modular base-`p` low-digit sieving
   (`fixed_primes_bad_card_le`) and all ultra-large primes `M * T < B * p` via cofactor
   `biUnion` counting (`bad_large_prime_card_le`), leaving medium-prime cofactor carries (`H1`)
   and the unconditional sublinear prime-counting bound `π(X) = o(X)` (`H2`).
-/

-- Credit: @LiJiaHua1024
-- Uses: #269315, #343861, #406343

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R3

open Finset
open scoped Classical

section

private lemma carry_term_eq_one {n p j : ℕ} (hp : p.Prime)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  set M := p ^ j
  set q := n / M
  set r := n % M
  have hdivmod : M * q + r = n := Nat.div_add_mod n M
  have hr_lt : r < M := Nat.«mod_lt» n hpj_pos
  have h2n_eq : 2 * n = (2 * r - M) + M * (2 * q + 1) := by
    have hmul : M * (2 * q + 1) = 2 * (M * q) + M := by ring
    omega
  have h2r_lt : 2 * r - M < M := by omega
  have hdiv2 : (2 * n) / M = 2 * q + 1 := by
    rw [h2n_eq, Nat.add_mul_div_left _ _ hpj_pos, Nat.div_eq_of_lt h2r_lt, zero_add]
  omega

private lemma legendre_sum_eq_centralBinom_factorization {n p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p =
      ∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Fact p.Prime := ⟨hp⟩
    have hcb_mul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have hsub : 2 * n - n = n := by omega
      rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at h1
      exact h1
    have hcb_ne : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
    have hfac_ne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
    have hval_eq :
        n.centralBinom.factorization p + 2 * n.factorial.factorization p =
        (2 * n).factorial.factorization p := by
      have h := congrArg (fun x => x.factorization p) hcb_mul
      rw [Nat.factorization_mul (mul_ne_zero hcb_ne hfac_ne) hfac_ne,
        Nat.factorization_mul hcb_ne hfac_ne, Finsupp.add_apply, Finsupp.add_apply] at h
      omega
    let b := Nat.«log» p (2 * n) + 1
    have hlog_2n : Nat.«log» p (2 * n) < b := by dsimp [b]; omega
    have hlog_n : Nat.«log» p n < b := by
      have hmono : Nat.«log» p n ≤ Nat.«log» p (2 * n) := Nat.«log_mono_right» (by omega)
      dsimp [b]; omega
    rw [Nat.factorization_def n.factorial hp, Nat.factorization_def (2 * n).factorial hp,
      padicValNat_factorial hlog_n, padicValNat_factorial hlog_2n] at hval_eq
    have hIco : Ico 1 b = Icc 1 (Nat.«log» p (2 * n)) := by
      ext j
      simp only [mem_Ico, mem_Icc, b]
      omega
    rw [hIco] at hval_eq
    have hsum_eq :
        ∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), (2 * n) / p ^ j =
        2 * (∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), n / p ^ j) +
        ∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      have hle : 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
        have hpos : 0 < p ^ j := pow_pos hp.pos j
        rw [Nat.«le_div_iff_mul_le» hpos]
        have := Nat.div_mul_le_self n (p ^ j)
        linarith
      omega
    omega

private lemma centralBinom_factorization_eq_carry_card {n p : ℕ} (hp : p.Prime)
    (h_upper : ∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Icc 1 (Nat.«log» p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) :
    n.centralBinom.factorization p =
      ((Icc 1 (Nat.«log» p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [legendre_sum_eq_centralBinom_factorization hp]
  apply le_antisymm h_upper
  let F := (Icc 1 (Nat.«log» p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))
  calc F.card
      = ∑ j ∈ F, 1 := by simp
    _ = ∑ j ∈ F, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
        apply sum_congr rfl
        intro j hj
        exact (carry_term_eq_one hp (mem_filter.«mp» hj).2).symm
    _ ≤ ∑ j ∈ Icc 1 (Nat.«log» p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) :=
        sum_le_sum_of_subset (filter_subset _ _)

private lemma cofactor_carry_mem_log_filter {n p s : ℕ} (hp : p.Prime)
    (hdvd : p ∣ n) (hs : 1 ≤ s) (hcarry : p ^ s ≤ 2 * ((n / p) % p ^ s)) :
    s + 1 ∈ (Icc 1 (Nat.«log» p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
  let q := n / p
  have hnq : n = p * q := (Nat.mul_div_cancel' hdvd).symm
  have hps_pos : 0 < p ^ s := pow_pos hp.pos s
  have hq_mod_le : q % p ^ s ≤ q := Nat.«mod_le» q (p ^ s)
  have hpow_le_2n : p ^ (s + 1) ≤ 2 * n := by
    calc p ^ (s + 1)
        = p * p ^ s := pow_succ' p s
      _ ≤ p * (2 * (q % p ^ s)) := Nat.mul_le_mul_left p hcarry
      _ ≤ p * (2 * q) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left 2 hq_mod_le)
      _ = 2 * (p * q) := by ring
      _ = 2 * n := by rw [← hnq]
  have hlog : s + 1 ≤ Nat.«log» p (2 * n) := Nat.«le_log_of_pow_le» hp.«one_lt» hpow_le_2n
  have hq_div : p ^ s * (q / p ^ s) + q % p ^ s = q := Nat.div_add_mod q (p ^ s)
  have hn_decomp : n = p * (q % p ^ s) + p ^ (s + 1) * (q / p ^ s) := by
    calc n = p * q := hnq
      _ = p * (p ^ s * (q / p ^ s) + q % p ^ s) := by rw [hq_div]
      _ = p * (q % p ^ s) + (p * p ^ s) * (q / p ^ s) := by ring
      _ = p * (q % p ^ s) + p ^ (s + 1) * (q / p ^ s) := by rw [pow_succ']
  have hrem_lt : p * (q % p ^ s) < p ^ (s + 1) := by
    have hlt : q % p ^ s < p ^ s := Nat.«mod_lt» q hps_pos
    calc p * (q % p ^ s)
        < p * p ^ s := (Nat.mul_lt_mul_left hp.pos).mpr hlt
      _ = p ^ (s + 1) := (pow_succ' p s).symm
  have hn_mod : n % p ^ (s + 1) = p * (q % p ^ s) := by
    rw [hn_decomp, Nat.add_mul_mod_self_left, Nat.«mod_eq_of_lt» hrem_lt]
  have hcarry_next : p ^ (s + 1) ≤ 2 * (n % p ^ (s + 1)) := by
    rw [hn_mod, pow_succ']
    have hmul : p * p ^ s ≤ p * (2 * (q % p ^ s)) := Nat.mul_le_mul_left p hcarry
    linarith
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlog⟩, hcarry_next⟩

private lemma exp_dominates : ∀ m : ℕ, m * 2 ^ m ≤ 3 ^ m
  | 0 => by simp
  | 1 => by norm_num
  | 2 => by norm_num
  | n + 3 => by
    have ih := exp_dominates (n + 2)
    have hstep : 2 * (n + 3) ≤ 3 * (n + 2) := by omega
    calc (n + 3) * 2 ^ (n + 3)
        = (2 * (n + 3)) * 2 ^ (n + 2) := by rw [pow_succ]; ring
      _ ≤ (3 * (n + 2)) * 2 ^ (n + 2) := Nat.mul_le_mul_right _ hstep
      _ = 3 * ((n + 2) * 2 ^ (n + 2)) := by ring
      _ ≤ 3 * 3 ^ (n + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (n + 3) := by rw [pow_succ]; ring

private lemma three_pow_mul_half_pow_le {p : ℕ} (hp3 : 3 ≤ p) (m : ℕ) :
    3 ^ m * ((p + 1) / 2) ^ m ≤ 2 ^ m * p ^ m := by
  have hbase : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  calc 3 ^ m * ((p + 1) / 2) ^ m
      = (3 * ((p + 1) / 2)) ^ m := (Nat.mul_pow 3 ((p + 1) / 2) m).symm
    _ ≤ (2 * p) ^ m := Nat.pow_le_pow_left hbase m
    _ = 2 ^ m * p ^ m := Nat.mul_pow 2 p m

private lemma digit_mul_pow_le_mod (u p s : ℕ) (hp : 0 < p) :
    ((u / p ^ s) % p) * p ^ s ≤ u % p ^ (s + 1) := by
  have hps : 0 < p ^ s := pow_pos hp s
  have hmod1 : u % p ^ s < p ^ s := Nat.«mod_lt» u hps
  have hmod2 : (u / p ^ s) % p < p := Nat.«mod_lt» (u / p ^ s) hp
  have hlt : ((u / p ^ s) % p) * p ^ s + u % p ^ s < p ^ (s + 1) := by
    have hle : ((u / p ^ s) % p + 1) * p ^ s ≤ p * p ^ s :=
      Nat.mul_le_mul_right (p ^ s) (by omega)
    have hps1 : p * p ^ s = p ^ (s + 1) := by rw [pow_succ]; ring
    nlinarith
  have hu : u = p ^ (s + 1) * ((u / p ^ s) / p) +
      (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
    have h1 := (Nat.div_add_mod u (p ^ s)).symm
    have h2 := (Nat.div_add_mod (u / p ^ s) p).symm
    calc u = p ^ s * (u / p ^ s) + u % p ^ s := h1
      _ = p ^ s * (p * ((u / p ^ s) / p) + (u / p ^ s) % p) + u % p ^ s := by
        nth_rw 1 [h2]
      _ = p ^ (s + 1) * ((u / p ^ s) / p) + (((u / p ^ s) % p) * p ^ s + u % p ^ s) := by
        rw [pow_succ]; ring
  have hmod_eq : u % p ^ (s + 1) = ((u / p ^ s) % p) * p ^ s + u % p ^ s := by
    conv_lhs => rw [hu]
    rw [Nat.mul_add_mod, Nat.«mod_eq_of_lt» hlt]
  rw [hmod_eq]
  exact Nat.«le_add_right» _ _

private lemma low_digits_card_le {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ m : ℕ, ((range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)).card ≤
      ((p + 1) / 2) ^ m
  | 0 => by
    simpa only [pow_zero, card_range] using
      card_filter_le (range 1) (fun u => ∀ s < 0, 2 * ((u / p ^ s) % p) < p)
  | m + 1 => by
    let prev := (range (p ^ m)).filter (fun u => ∀ s < m, 2 * ((u / p ^ s) % p) < p)
    have hbound :
        ((range (p ^ (m + 1))).filter (fun u => ∀ s < m + 1, 2 * ((u / p ^ s) % p) < p)).card ≤
          (prev ×ˢ range ((p + 1) / 2)).card := by
      apply card_le_card_of_injOn (fun u : ℕ => (u / p, u % p))
      · intro u hu
        obtain ⟨hr, hdig⟩ := mem_filter.«mp» hu
        have hult : u < p ^ (m + 1) := mem_range.«mp» hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
          simpa only [pow_succ] using hult
        · intro s hs
          have h1 := hdig (s + 1) (by omega)
          have heq : (u / p) / p ^ s = u / p ^ (s + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm (p ^ s) p]
          rwa [heq]
        · have h0 := hdig 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h0
          change u % p < (p + 1) / 2
          omega
      · intro a _ b _ hab
        have hdiv : a / p = b / p := congrArg Prod.«fst» hab
        have hmod : a % p = b % p := congrArg Prod.snd hab
        rw [← Nat.«mod_add_div» a p, hdiv, hmod, Nat.«mod_add_div»]
    rw [card_product, card_range] at hbound
    exact hbound.trans (by
      simpa only [pow_succ] using Nat.mul_le_mul_right ((p + 1) / 2) (low_digits_card_le hp2 m))

private lemma coprime_congruence_card_le (M a d T : ℕ) (hd : d.Coprime M) :
    ((range T).filter (fun u => M * (u + 1) ≡ a [MOD d])).card ≤ T / d + 1 := by
  rw [← card_range (T / d + 1)]
  apply card_le_card_of_injOn (fun u => u / d)
  · intro u hu
    have huT := mem_range.«mp» (mem_filter.«mp» hu).1
    exact mem_range.mpr (Nat.«lt_succ_of_le» (Nat.div_le_div_right (by omega)))
  · intro u hu v hv heq
    have h := ((mem_filter.«mp» hu).2.trans (mem_filter.«mp» hv).2.symm).cancel_left_of_coprime hd
    have hmod : u % d = v % d := Nat.ModEq.add_right_cancel' 1 h
    have hsum := Nat.«mod_add_div» u d
    change u / d = v / d at heq
    simpa only [heq, hmod, Nat.«mod_add_div»] using hsum.symm

private lemma sum_div_sq_aux (B N : ℕ) (hB : 0 < B) :
    ∀ d : ℕ, (B + d) * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2) ≤ d * N
  | 0 => by simp
  | d + 1 => by
    rw [sum_range_succ, Nat.mul_add, Nat.mul_add]
    have ih := sum_div_sq_aux B N hB d
    let M := B + d + 1
    have h1 : (B + d) * (M * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2)) ≤ M * (d * N) := by
      calc (B + d) * (M * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2))
          = M * ((B + d) * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2)) := by ring
        _ ≤ M * (d * N) := Nat.mul_le_mul_left M ih
    have h2 : (B + d) * (M * (B * (N / M ^ 2))) ≤ B * N := by
      have hdiv : M ^ 2 * (N / M ^ 2) ≤ N := Nat.mul_div_le N (M ^ 2)
      have hleM : B + d ≤ M := by dsimp [M]; omega
      have hstep : (B + d) * M * (N / M ^ 2) ≤ M ^ 2 * (N / M ^ 2) := by
        calc (B + d) * M * (N / M ^ 2)
            ≤ M * M * (N / M ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M hleM)
          _ = M ^ 2 * (N / M ^ 2) := by rw [sq]
      calc (B + d) * (M * (B * (N / M ^ 2)))
          = B * ((B + d) * M * (N / M ^ 2)) := by ring
        _ ≤ B * (M ^ 2 * (N / M ^ 2)) := Nat.mul_le_mul_left B hstep
        _ ≤ B * N := Nat.mul_le_mul_left B hdiv
    have hsum : (B + d) * (M * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2) +
        M * (B * (N / M ^ 2))) ≤ (B + d) * ((d + 1) * N) := by
      rw [Nat.mul_add]
      calc (B + d) * (M * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2)) +
            (B + d) * (M * (B * (N / M ^ 2)))
          ≤ M * (d * N) + B * N := Nat.add_le_add h1 h2
        _ = (B + d) * ((d + 1) * N) := by dsimp [M]; ring
    exact Nat.«le_of_mul_le_mul_left» hsum (by omega : 0 < B + d)

private lemma sum_Ioc_div_sq_le (B K N : ℕ) (hB : 0 < B) :
    B * ∑ m ∈ Ioc B K, N / m ^ 2 ≤ N := by
  by_cases hBK : B ≤ K
  · let d := K - B
    have hsub : Ioc B K ⊆ (range d).image (fun s => B + s + 1) := by
      intro m hm
      obtain ⟨hBm, hmK⟩ := mem_Ioc.«mp» hm
      refine mem_image.mpr ⟨m - B - 1, mem_range.mpr (by dsimp [d]; omega), by omega⟩
    have hinj : Set.InjOn (fun s : ℕ => B + s + 1) (range d) := by
      intro a _ b _ heq
      dsimp only at heq
      omega
    have hle_sum : ∑ m ∈ Ioc B K, N / m ^ 2 ≤ ∑ s ∈ range d, N / (B + s + 1) ^ 2 := by
      calc ∑ m ∈ Ioc B K, N / m ^ 2
          ≤ ∑ m ∈ (range d).image (fun s => B + s + 1), N / m ^ 2 :=
            sum_le_sum_of_subset hsub
        _ = ∑ s ∈ range d, N / (B + s + 1) ^ 2 := sum_image hinj
    have haux := sum_div_sq_aux B N hB d
    have hmul : (B + d) * (B * ∑ m ∈ Ioc B K, N / m ^ 2) ≤ (B + d) * N := by
      calc (B + d) * (B * ∑ m ∈ Ioc B K, N / m ^ 2)
          ≤ (B + d) * (B * ∑ s ∈ range d, N / (B + s + 1) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left B hle_sum)
        _ ≤ d * N := haux
        _ ≤ (B + d) * N := Nat.mul_le_mul_right N (by omega)
    exact Nat.«le_of_mul_le_mul_left» hmul (by omega : 0 < B + d)
  · have hemp : Ioc B K = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro m hm
      have := mem_Ioc.«mp» hm
      omega
    simp [hemp]

private lemma square_primes_bad_card_le {K C₀ B M T : ℕ}
    (_hC₀ : 2 ≤ C₀) (hB_lin : 8 * C₀ * (K + 1) ≤ B) (hM : K + 2 ≤ M)
    (hcop_all : ∀ p : ℕ, p.Prime → B < p → p.Coprime M)
    (hT_sq : M * B ^ 2 ≤ T) :
    4 * C₀ * ((range T).filter (fun u =>
      ∃ i ≤ K, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)).card ≤ T := by
  have hB_pos : 0 < B := by
    have : 1 ≤ 8 * C₀ * (K + 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  let S_rt := Nat.«sqrt» (M * T)
  let PrSq := (Ioc B S_rt).filter Nat.Prime
  let HitSq (i p : ℕ) := (range T).filter (fun u => M * (u + 1) ≡ 1 + i [MOD p ^ 2])
  let SquareBad := (range T).filter (fun u =>
    ∃ i ≤ K, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)
  change 4 * C₀ * SquareBad.card ≤ T
  have hsub : SquareBad ⊆ (range (K + 1)).«biUnion» (fun i => PrSq.«biUnion» (HitSq i)) := by
    intro u hu
    obtain ⟨huT, i, hiK, p, hp, hBp, hp2dvd⟩ := mem_filter.«mp» hu
    have hu_lt : u < T := mem_range.«mp» huT
    obtain ⟨q, hq⟩ := hp2dvd
    have hMu_ge : K + 2 ≤ M * (u + 1) := le_trans hM (Nat.«le_mul_of_pos_right» M (by omega))
    have hMu_le : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hX_pos : 0 < M * (u + 1) - 1 - i := by omega
    have hq_pos : 1 ≤ q := by
      by_contra hq0
      have hq_eq : q = 0 := by omega
      rw [hq_eq, mul_zero] at hq
      omega
    have hp2_le : p * p ≤ M * T := by
      have hp2q : p ^ 2 ≤ p ^ 2 * q := Nat.«le_mul_of_pos_right» (p ^ 2) hq_pos
      have hp2_eq : p * p = p ^ 2 := (sq p).symm
      omega
    have hp_sqrt : p ≤ S_rt := Nat.«le_sqrt».mpr hp2_le
    have hMu_eq : M * (u + 1) = p ^ 2 * q + (1 + i) := by omega
    have hcong : M * (u + 1) ≡ 1 + i [MOD p ^ 2] := by
      change (M * (u + 1)) % p ^ 2 = (1 + i) % p ^ 2
      rw [hMu_eq, Nat.mul_add_mod]
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hp_sqrt⟩, hp⟩,
      mem_filter.mpr ⟨huT, hcong⟩⟩
  have hp_bound : ∀ i ∈ range (K + 1), ∀ p ∈ PrSq, (HitSq i p).card ≤ T / p ^ 2 + 1 := by
    intro i _ p hpPr
    obtain ⟨hpIoc, hp⟩ := mem_filter.«mp» hpPr
    have hBp : B < p := (mem_Ioc.«mp» hpIoc).1
    exact coprime_congruence_card_le M (1 + i) (p ^ 2) T ((hcop_all p hp hBp).pow_left 2)
  have hBS_le : B * S_rt ≤ T := by
    have hsqrt_sq : S_rt * S_rt ≤ M * T := Nat.«sqrt_le» (M * T)
    have hBS_sq : (B * S_rt) * (B * S_rt) ≤ T * T := by
      calc (B * S_rt) * (B * S_rt)
          = B ^ 2 * (S_rt * S_rt) := by ring
        _ ≤ B ^ 2 * (M * T) := Nat.mul_le_mul_left (B ^ 2) hsqrt_sq
        _ = (M * B ^ 2) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right T hT_sq
    nlinarith
  have hrow : ∀ i ∈ range (K + 1), B * (PrSq.«biUnion» (HitSq i)).card ≤ 2 * T := by
    intro i hi
    have hsum1 : (PrSq.«biUnion» (HitSq i)).card ≤
        (∑ m ∈ Ioc B S_rt, T / m ^ 2) + (Ioc B S_rt).card := by
      calc (PrSq.«biUnion» (HitSq i)).card
          ≤ ∑ p ∈ PrSq, (HitSq i p).card := card_biUnion_le
        _ ≤ ∑ p ∈ PrSq, (T / p ^ 2 + 1) := sum_le_sum (fun p hp => hp_bound i hi p hp)
        _ ≤ ∑ m ∈ Ioc B S_rt, (T / m ^ 2 + 1) := sum_le_sum_of_subset (filter_subset _ _)
        _ = (∑ m ∈ Ioc B S_rt, T / m ^ 2) + (Ioc B S_rt).card := by
            rw [sum_add_distrib]
            simp
    have hsq_sum : B * ∑ m ∈ Ioc B S_rt, T / m ^ 2 ≤ T := sum_Ioc_div_sq_le B S_rt T hB_pos
    have hcard_Ioc : B * (Ioc B S_rt).card ≤ T := by
      rw [Nat.card_Ioc]
      exact (Nat.mul_le_mul_left B (Nat.«sub_le» S_rt B)).trans hBS_le
    calc B * (PrSq.«biUnion» (HitSq i)).card
        ≤ B * ((∑ m ∈ Ioc B S_rt, T / m ^ 2) + (Ioc B S_rt).card) :=
          Nat.mul_le_mul_left B hsum1
      _ = B * (∑ m ∈ Ioc B S_rt, T / m ^ 2) + B * (Ioc B S_rt).card := Nat.mul_add _ _ _
      _ ≤ T + T := Nat.add_le_add hsq_sum hcard_Ioc
      _ = 2 * T := by ring
  have hB_tot : B * SquareBad.card ≤ (K + 1) * (2 * T) := by
    calc B * SquareBad.card
        ≤ B * ((range (K + 1)).«biUnion» (fun i => PrSq.«biUnion» (HitSq i))).card :=
          Nat.mul_le_mul_left B (card_le_card hsub)
      _ ≤ B * ∑ i ∈ range (K + 1), (PrSq.«biUnion» (HitSq i)).card :=
          Nat.mul_le_mul_left B card_biUnion_le
      _ = ∑ i ∈ range (K + 1), B * (PrSq.«biUnion» (HitSq i)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range (K + 1), 2 * T := sum_le_sum hrow
      _ = (K + 1) * (2 * T) := by simp
  have hmul : (2 * (K + 1)) * (4 * C₀ * SquareBad.card) ≤ (2 * (K + 1)) * T := by
    calc (2 * (K + 1)) * (4 * C₀ * SquareBad.card)
        = (8 * C₀ * (K + 1)) * SquareBad.card := by ring
      _ ≤ B * SquareBad.card := Nat.mul_le_mul_right _ hB_lin
      _ ≤ (K + 1) * (2 * T) := hB_tot
      _ = (2 * (K + 1)) * T := by ring
  exact Nat.«le_of_mul_le_mul_left» hmul (by omega : 0 < 2 * (K + 1))

private lemma carry_fail_mod_card_le {k M i p m T : ℕ}
    (hM : k + 1 < M) (hik : i ≤ k) (hp : p.Prime) (hcop : p.Coprime M) :
    ((range T).filter (fun u =>
      p ∣ M * (u + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 * (((M * (u + 1) - 1 - i) / p) % p ^ j) < p ^ j)).card ≤
      ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1) := by
  let Low := (range (p ^ m)).filter (fun r => ∀ s < m, 2 * ((r / p ^ s) % p) < p)
  let Hit (r : ℕ) := (range T).filter (fun u => M * (u + 1) ≡ p * r + 1 + i [MOD p ^ (m + 1)])
  have hsub : ((range T).filter (fun u =>
      p ∣ M * (u + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → 2 * (((M * (u + 1) - 1 - i) / p) % p ^ j) < p ^ j)) ⊆
      Low.«biUnion» Hit := by
    intro u hu
    obtain ⟨huT, hpdvd, hlow⟩ := mem_filter.«mp» hu
    let X := M * (u + 1) - 1 - i
    let q := X / p
    let r := q % p ^ m
    have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
    have hr_lt : r < p ^ m := Nat.«mod_lt» q hpm_pos
    have hr_low : r ∈ Low := by
      refine mem_filter.mpr ⟨mem_range.mpr hr_lt, ?_⟩
      intro s hs
      have hj : 2 * (q % p ^ (s + 1)) < p ^ (s + 1) := hlow (s + 1) (by omega) (by omega)
      have hrmod : r % p ^ (s + 1) = q % p ^ (s + 1) :=
        Nat.«mod_mod_of_dvd» q (pow_dvd_pow p (by omega : s + 1 ≤ m))
      have hdig := digit_mul_pow_le_mod r p s hp.pos
      rw [hrmod] at hdig
      have hmul : (2 * ((r / p ^ s) % p)) * p ^ s < p * p ^ s := by
        calc (2 * ((r / p ^ s) % p)) * p ^ s
            = 2 * (((r / p ^ s) % p) * p ^ s) := by ring
          _ ≤ 2 * (q % p ^ (s + 1)) := Nat.mul_le_mul_left 2 hdig
          _ < p ^ (s + 1) := hj
          _ = p * p ^ s := by rw [pow_succ]; ring
      exact Nat.«lt_of_mul_lt_mul_right» hmul
    have hMu_ge : 1 + i < M * (u + 1) := by
      have : M ≤ M * (u + 1) := Nat.«le_mul_of_pos_right» M (by omega)
      omega
    have hpq : p * q = X := Nat.mul_div_cancel' hpdvd
    have hMu_eq : M * (u + 1) = p ^ (m + 1) * (q / p ^ m) + (p * r + 1 + i) := by
      have hq_div := (Nat.div_add_mod q (p ^ m)).symm
      have hX_eq : M * (u + 1) = p * q + 1 + i := by omega
      calc M * (u + 1) = p * q + 1 + i := hX_eq
        _ = p * (p ^ m * (q / p ^ m) + r) + 1 + i := by nth_rw 1 [hq_div]
        _ = p ^ (m + 1) * (q / p ^ m) + (p * r + 1 + i) := by rw [pow_succ]; ring
    have hcong : M * (u + 1) ≡ p * r + 1 + i [MOD p ^ (m + 1)] := by
      change (M * (u + 1)) % p ^ (m + 1) = (p * r + 1 + i) % p ^ (m + 1)
      rw [hMu_eq, Nat.mul_add_mod]
    exact mem_biUnion.mpr ⟨r, hr_low, mem_filter.mpr ⟨huT, hcong⟩⟩
  calc _ ≤ (Low.«biUnion» Hit).card := card_le_card hsub
    _ ≤ ∑ r ∈ Low, (Hit r).card := card_biUnion_le
    _ ≤ ∑ _r ∈ Low, (T / p ^ (m + 1) + 1) :=
        sum_le_sum (fun r _ => coprime_congruence_card_le M (p * r + 1 + i) (p ^ (m + 1)) T
          (hcop.pow_left (m + 1)))
    _ = Low.card * (T / p ^ (m + 1) + 1) := by simp
    _ ≤ ((p + 1) / 2) ^ m * (T / p ^ (m + 1) + 1) :=
        Nat.mul_le_mul_right _ (low_digits_card_le hp.two_le m)

private lemma fixed_primes_bad_card_le {k C₀ B M T : ℕ} (_hC₀ : 2 ≤ C₀) (hB : 2 ≤ B)
    (hM : k + 1 < M) (hcop_all : ∀ p : ℕ, p.Prime → B < p → p.Coprime M)
    (hT : 16 * C₀ * (k + 1) * (M + 1) * (2 * (M + 1)) ^ (16 * C₀ * (k + 1) * (M + 1)) ≤ T) :
    8 * C₀ * ((range T).filter (fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ M ∧
        p ∣ M * (u + 1) - 1 - i ∧
        ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (u + 1) - 1 - i) / p) % p ^ j))).card ≤ T := by
  let R₁ := 16 * C₀ * (k + 1) * (M + 1)
  let Pr := (range (M + 1)).filter (fun p => p.Prime ∧ B < p)
  let FailMod (i p : ℕ) := (range T).filter (fun u =>
    p ∣ M * (u + 1) - 1 - i ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ R₁ → 2 * (((M * (u + 1) - 1 - i) / p) % p ^ j) < p ^ j)
  let FixedBad := (range T).filter (fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ M ∧
      p ∣ M * (u + 1) - 1 - i ∧
      ¬ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (u + 1) - 1 - i) / p) % p ^ j))
  change 8 * C₀ * FixedBad.card ≤ T
  have hsub : FixedBad ⊆ (range (k + 1)).«biUnion» (fun i => Pr.«biUnion» (FailMod i)) := by
    intro u hu
    obtain ⟨huT, i, hik, p, hp, hBp, hpM, hpdvd, hno⟩ := mem_filter.«mp» hu
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hBp⟩, ?_⟩
    refine mem_filter.mpr ⟨huT, hpdvd, ?_⟩
    intro j hj1 _
    by_contra hge
    exact hno ⟨j, hj1, by omega⟩
  have hp_bound : ∀ i ∈ range (k + 1), ∀ p ∈ Pr,
      3 ^ R₁ * (FailMod i p).card ≤ 2 ^ R₁ * T + (2 * (M + 1)) ^ R₁ := by
    intro i hi p hpPr
    have hik : i ≤ k := by have := mem_range.«mp» hi; omega
    obtain ⟨hpM1, hp, hBp⟩ := mem_filter.«mp» hpPr
    have hp_le_M1 : p ≤ M + 1 := Nat.«le_of_lt» (mem_range.«mp» hpM1)
    have hcop : p.Coprime M := hcop_all p hp hBp
    have hp3 : 3 ≤ p := by omega
    have hcard : (FailMod i p).card ≤ ((p + 1) / 2) ^ R₁ * (T / p ^ (R₁ + 1) + 1) :=
      carry_fail_mod_card_le (m := R₁) (T := T) hM hik hp hcop
    have h3pow := three_pow_mul_half_pow_le hp3 R₁
    have hdiv : p ^ R₁ * (T / p ^ (R₁ + 1)) ≤ T := by
      have hp_pow : p ^ R₁ ≤ p ^ (R₁ + 1) := Nat.pow_le_pow_right hp.pos (by omega)
      calc p ^ R₁ * (T / p ^ (R₁ + 1))
          ≤ p ^ (R₁ + 1) * (T / p ^ (R₁ + 1)) := Nat.mul_le_mul_right _ hp_pow
        _ ≤ T := Nat.mul_div_le T (p ^ (R₁ + 1))
    have hpowM : 2 ^ R₁ * p ^ R₁ ≤ (2 * (M + 1)) ^ R₁ := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by omega) R₁
    calc 3 ^ R₁ * (FailMod i p).card
        ≤ 3 ^ R₁ * (((p + 1) / 2) ^ R₁ * (T / p ^ (R₁ + 1) + 1)) :=
          Nat.mul_le_mul_left (3 ^ R₁) hcard
      _ = (3 ^ R₁ * ((p + 1) / 2) ^ R₁) * (T / p ^ (R₁ + 1) + 1) := by ring
      _ ≤ (2 ^ R₁ * p ^ R₁) * (T / p ^ (R₁ + 1) + 1) := Nat.mul_le_mul_right _ h3pow
      _ = 2 ^ R₁ * (p ^ R₁ * (T / p ^ (R₁ + 1))) + 2 ^ R₁ * p ^ R₁ := by ring
      _ ≤ 2 ^ R₁ * T + (2 * (M + 1)) ^ R₁ :=
          Nat.add_le_add (Nat.mul_le_mul_left (2 ^ R₁) hdiv) hpowM
  have hrow : ∀ i ∈ range (k + 1),
      3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card ≤
        (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by
    intro i hi
    have hPr_card : Pr.card ≤ M + 1 := by
      simpa only [card_range] using card_filter_le (range (M + 1)) (fun p => p.Prime ∧ B < p)
    calc 3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card
        ≤ 3 ^ R₁ * ∑ p ∈ Pr, (FailMod i p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ Pr, 3 ^ R₁ * (FailMod i p).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ Pr, (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) :=
          sum_le_sum (fun p hp => hp_bound i hi p hp)
      _ = Pr.card * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by simp
      _ ≤ (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := Nat.mul_le_mul_right _ hPr_card
  have htot : 3 ^ R₁ * FixedBad.card ≤
      (k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by
    calc 3 ^ R₁ * FixedBad.card
        ≤ 3 ^ R₁ * ((range (k + 1)).«biUnion» (fun i => Pr.«biUnion» (FailMod i))).card :=
          Nat.mul_le_mul_left _ (card_le_card hsub)
      _ ≤ 3 ^ R₁ * ∑ i ∈ range (k + 1), (Pr.«biUnion» (FailMod i)).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ range (k + 1), 3 ^ R₁ * (Pr.«biUnion» (FailMod i)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _i ∈ range (k + 1), (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) :=
          sum_le_sum hrow
      _ = (k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁) := by simp [Nat.mul_assoc]
  have hexp : R₁ * 2 ^ R₁ ≤ 3 ^ R₁ := exp_dominates R₁
  have h1_3pow : 1 ≤ 3 ^ R₁ := Nat.«one_le_pow» R₁ 3 (by decide)
  have h2mul : (2 * 3 ^ R₁) * (8 * C₀ * FixedBad.card) ≤ (2 * 3 ^ R₁) * T := by
    have hscale := Nat.mul_le_mul_left (16 * C₀) htot
    have hrew1 : 16 * C₀ * (3 ^ R₁ * FixedBad.card) =
        (2 * 3 ^ R₁) * (8 * C₀ * FixedBad.card) := by ring
    have hrew2 : 16 * C₀ * ((k + 1) * (M + 1) * (2 ^ R₁ * T + (2 * (M + 1)) ^ R₁)) =
        (R₁ * 2 ^ R₁) * T + R₁ * (2 * (M + 1)) ^ R₁ := by
      dsimp [R₁]; ring
    rw [hrew1, hrew2] at hscale
    have ht1 : (R₁ * 2 ^ R₁) * T ≤ 3 ^ R₁ * T := Nat.mul_le_mul_right T hexp
    have ht2 : R₁ * (2 * (M + 1)) ^ R₁ ≤ 3 ^ R₁ * T := by
      have hT' : R₁ * (2 * (M + 1)) ^ R₁ ≤ T := hT
      calc R₁ * (2 * (M + 1)) ^ R₁ ≤ T := hT'
        _ = 1 * T := (one_mul T).symm
        _ ≤ 3 ^ R₁ * T := Nat.mul_le_mul_right T h1_3pow
    nlinarith
  exact Nat.«le_of_mul_le_mul_left» h2mul (by positivity)

private lemma bad_large_prime_card_le {k M B T : ℕ} (hM : k + 2 ≤ M) :
    ((range T).filter (fun u =>
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < B * p ∧ p ∣ M * (u + 1) - 1 - i)).card ≤
    B * (k + 1) * ((range (M * T)).filter Nat.Prime).card := by
  let Bad := (range T).filter (fun u =>
    ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ M * T < B * p ∧ p ∣ M * (u + 1) - 1 - i)
  let Pr := (range (M * T)).filter Nat.Prime
  have hsub : Bad ⊆ Pr.«biUnion» (fun p => (Icc 1 B).«biUnion»
      (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))) := by
    intro u hu
    simp only [Bad, mem_filter, mem_range] at hu
    rcases hu with ⟨huT, i, hik, p, hp, hBp, hpdvd⟩
    obtain ⟨q, hq⟩ := hpdvd
    have hMpos : 0 < M := by omega
    have hMT_ge : M * (u + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
    have hMu1 : k + 2 ≤ M * (u + 1) := le_trans hM (Nat.«le_mul_of_pos_right» M (by omega))
    have hpos : 0 < M * (u + 1) - 1 - i := by omega
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero] at hq
      omega
    have hqB : q ≤ B := by
      have hlt : p * q < B * p := by omega
      have : p * q < p * B := by rwa [Nat.mul_comm B p] at hlt
      have := (Nat.mul_lt_mul_left hp.pos).«mp» this
      omega
    have hpMT : p < M * T := by
      have : p ≤ p * q := Nat.«le_mul_of_pos_right» p (by omega)
      omega
    have heq_u : (p * q + 1 + i) / M - 1 = u := by
      have heq : p * q + 1 + i = M * (u + 1) := by omega
      rw [heq, Nat.mul_div_cancel_left (u + 1) hMpos]
      omega
    rw [mem_biUnion]
    refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hpMT, hp⟩, ?_⟩
    rw [mem_biUnion]
    refine ⟨q, mem_Icc.mpr ⟨hq1, hqB⟩, ?_⟩
    rw [mem_image]
    exact ⟨i, mem_range.mpr (by omega), heq_u⟩
  calc Bad.card
      ≤ (Pr.«biUnion» (fun p => (Icc 1 B).«biUnion»
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)))).card :=
        card_le_card hsub
    _ ≤ ∑ p ∈ Pr, ((Icc 1 B).«biUnion»
          (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card :=
        card_biUnion_le
    _ ≤ ∑ _p ∈ Pr, B * (k + 1) := by
        apply sum_le_sum
        intro p _
        calc ((Icc 1 B).«biUnion»
              (fun q => (range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1))).card
            ≤ ∑ q ∈ Icc 1 B, ((range (k + 1)).image (fun i => (p * q + 1 + i) / M - 1)).card :=
              card_biUnion_le
          _ ≤ ∑ _q ∈ Icc 1 B, (k + 1) := by
              apply sum_le_sum
              intro q _
              exact le_trans card_image_le (by simp)
          _ = B * (k + 1) := by simp [Nat.card_Icc]
    _ = B * (k + 1) * Pr.card := by simp [Nat.mul_comm]

end

/-- Positive-density medium-prime cofactor carries along squared-factorial progressions. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ C₀ : ℕ, 2 ≤ C₀ ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 2),
      let M := B.factorial ^ 2
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
        S ⊆ range T ∧ T < C₀ * S.card ∧
        ∀ u ∈ S, ∀ p : ℕ, p.Prime → M < p → B * p ≤ M * T →
          ∀ i ≤ k + 1, p ∣ M * (u + 1) - 1 - i →
            ∃ s : ℕ, 1 ≤ s ∧ p ^ s ≤ 2 * (((M * (u + 1) - 1 - i) / p) % p ^ s)

/-- Sublinear prime-counting bound `π(X) = o(X)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ X₀ : ℕ, ∀ X ≥ X₀, m * ((range X).filter Nat.Prime).card ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 _h_prefix h_upper k hk _hw
  obtain ⟨C₀, hC₀, hB⟩ := h1 k hk
  let K := k + 1
  obtain ⟨B, hBge, hT⟩ := hB (8 * C₀ * (K + 1))
  have hB_lin : 8 * C₀ * (K + 1) ≤ B := le_trans (le_max_left _ _) hBge
  have hBk : k + 2 ≤ B := le_trans (le_max_right _ _) hBge
  have hB2 : 2 ≤ B := by omega
  let M := B.factorial ^ 2
  have hM_ge : K + 2 ≤ M := by
    have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
    dsimp [M, K]
    nlinarith
  have hcop_all : ∀ p : ℕ, p.Prime → B < p → p.Coprime M := by
    intro p hp hBp
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hpfac : p ∣ B.factorial := hp.dvd_of_dvd_pow hdvd
    have hp_le : p ≤ B := hp.dvd_factorial.«mp» hpfac
    omega
  have hm_pos : 1 ≤ 8 * C₀ * B * (K + 1) * M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
      (by dsimp [K]; omega)) (by omega)
  obtain ⟨X₀, hX₀⟩ := h2 (8 * C₀ * B * (K + 1) * M) hm_pos
  let R₁ := 16 * C₀ * (K + 1) * (M + 1)
  let T_fixed := R₁ * (2 * (M + 1)) ^ R₁
  let T_sq := M * B ^ 2
  let T₁ := max (max T_fixed T_sq) (X₀ + 1)
  obtain ⟨T, hTge, S₁, hS₁_sub, hS₁_card, hS₁_prop⟩ := hT T₁
  have hT_fix : T_fixed ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTge
  have hT_sq : T_sq ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTge
  have hMT_X0 : X₀ ≤ M * T := by
    have hT_X0 : X₀ + 1 ≤ T := le_trans (le_max_right _ _) hTge
    have hM1 : 1 ≤ M := by omega
    nlinarith
  let SquareBad := (range T).filter (fun u =>
    ∃ i ≤ K, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ M * (u + 1) - 1 - i)
  let FixedBad := (range T).filter (fun u =>
    ∃ i ≤ K, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≤ M ∧
      p ∣ M * (u + 1) - 1 - i ∧
      ¬ ∃ s : ℕ, 1 ≤ s ∧ p ^ s ≤ 2 * (((M * (u + 1) - 1 - i) / p) % p ^ s))
  let LargeBad := (range T).filter (fun u =>
    ∃ i ≤ K, ∃ p : ℕ, p.Prime ∧ M * T < B * p ∧ p ∣ M * (u + 1) - 1 - i)
  let S := ((S₁ \ SquareBad) \ FixedBad) \ LargeBad
  have hSquare_bound : 8 * C₀ * SquareBad.card ≤ 2 * T := by
    have h4 : 4 * C₀ * SquareBad.card ≤ T :=
      square_primes_bad_card_le hC₀ hB_lin hM_ge hcop_all hT_sq
    have hrew : 8 * C₀ * SquareBad.card = 2 * (4 * C₀ * SquareBad.card) := by ring
    omega
  have hFixed_bound : 8 * C₀ * FixedBad.card ≤ T :=
    fixed_primes_bad_card_le hC₀ hB2 (by omega) hcop_all hT_fix
  have hLarge_bound : 8 * C₀ * LargeBad.card ≤ T := by
    have hb1 := bad_large_prime_card_le (k := K) (B := B) (T := T) hM_ge
    have hb2 := hX₀ (M * T) hMT_X0
    have hmul : M * (8 * C₀ * LargeBad.card) ≤ M * T := by
      calc M * (8 * C₀ * LargeBad.card)
          ≤ M * (8 * C₀ * (B * (K + 1) * ((range (M * T)).filter Nat.Prime).card)) :=
            Nat.mul_le_mul_left M (Nat.mul_le_mul_left (8 * C₀) hb1)
        _ = 8 * C₀ * B * (K + 1) * M * ((range (M * T)).filter Nat.Prime).card := by ring
        _ ≤ M * T := hb2
    exact Nat.«le_of_mul_le_mul_left» hmul (by omega : 0 < M)
  have hS₁_split : S₁.card ≤ S.card + LargeBad.card + FixedBad.card + SquareBad.card := by
    have hu : S₁ ⊆ ((S ∪ LargeBad) ∪ FixedBad) ∪ SquareBad := by
      intro x hx
      by_cases hxs : x ∈ SquareBad
      · exact mem_union_right _ hxs
      · apply mem_union_left
        by_cases hxf : x ∈ FixedBad
        · exact mem_union_right _ hxf
        · apply mem_union_left
          by_cases hxl : x ∈ LargeBad
          · exact mem_union_right _ hxl
          · exact mem_union_left _
              (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, hxs⟩, hxf⟩, hxl⟩)
    have hc1 := (card_le_card hu).trans (card_union_le _ _)
    have hc2 := card_union_le (S ∪ LargeBad) FixedBad
    have hc3 := card_union_le S LargeBad
    omega
  have hS_pos : 0 < S.card := by
    have h8S₁ : 8 * T + 8 ≤ 8 * C₀ * S₁.card := by
      have ht1 : T + 1 ≤ C₀ * S₁.card := by omega
      have hmul := Nat.mul_le_mul_left 8 ht1
      linarith
    have h8split : 8 * C₀ * S₁.card ≤
        8 * C₀ * S.card + 8 * C₀ * LargeBad.card +
        8 * C₀ * FixedBad.card + 8 * C₀ * SquareBad.card := by
      have := Nat.mul_le_mul_left (8 * C₀) hS₁_split
      linarith
    have h8S_pos : 0 < 8 * C₀ * S.card := by omega
    exact Nat.«pos_of_mul_pos_left» h8S_pos
  obtain ⟨u, huS⟩ := Finset.card_pos.«mp» hS_pos
  have hu2 : u ∈ (S₁ \ SquareBad) \ FixedBad := (mem_sdiff.«mp» huS).1
  have hu_not_large : u ∉ LargeBad := (mem_sdiff.«mp» huS).2
  have hu1 : u ∈ S₁ \ SquareBad := (mem_sdiff.«mp» hu2).1
  have hu_not_fixed : u ∉ FixedBad := (mem_sdiff.«mp» hu2).2
  have huS₁ : u ∈ S₁ := (mem_sdiff.«mp» hu1).1
  have hu_not_sq : u ∉ SquareBad := (mem_sdiff.«mp» hu1).2
  have hu_range : u ∈ range T := hS₁_sub huS₁
  have hMu_ge : k + 3 ≤ M * (u + 1) := by
    have h1 : k + 3 ≤ M := by dsimp [K] at hM_ge; omega
    exact le_trans h1 (Nat.«le_mul_of_pos_right» M (by omega))
  let a := M * (u + 1) - (k + 2) - 1
  refine ⟨a, ?_, ?_⟩
  · have ha_eq : a + (k + 2) + 1 = M * (u + 1) := by dsimp [a]; omega
    rw [ha_eq]
    have hfac_dvd : (k + 2).factorial ∣ B.factorial := Nat.factorial_dvd_factorial hBk
    have hsq_dvd : (k + 2).factorial ^ 2 ∣ M := pow_dvd_pow_of_dvd hfac_dvd 2
    exact dvd_trans hsq_dvd (dvd_mul_right M (u + 1))
  · intro j hj0 hjk p hp hpk
    let i := k + 2 - j
    have hiK : i ≤ K := by dsimp [i, K]; omega
    have haj_eq : a + j = M * (u + 1) - 1 - i := by dsimp [a, i]; omega
    have haj_pos : 0 < a + j := by omega
    by_cases hpB : p ≤ B
    · have hnot_dvd : ¬ p ∣ a + j := by
        intro hdvd
        have hp_fac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
        have hp_M : p ∣ M := dvd_trans hp_fac (dvd_pow_self B.factorial (by omega : 2 ≠ 0))
        have hp_Mu : p ∣ M * (u + 1) := dvd_trans hp_M (dvd_mul_right M (u + 1))
        have hsum_eq : (a + j) + (i + 1) = M * (u + 1) := by omega
        rw [← hsum_eq] at hp_Mu
        have hp_i1 : p ∣ i + 1 := (Nat.dvd_add_right hdvd).«mp» hp_Mu
        have hp_le : p ≤ i + 1 := Nat.«le_of_dvd» (by omega) hp_i1
        dsimp [i] at hp_le
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd]
      exact Nat.«zero_le» _
    · by_cases hpdvd : p ∣ a + j
      · have hnot_sq : ¬ p ^ 2 ∣ a + j := by
          intro hsq
          apply hu_not_sq
          rw [haj_eq] at hsq
          exact mem_filter.mpr ⟨hu_range, i, hiK, p, hp, by omega, hsq⟩
        have hval_le_one : (a + j).factorization p ≤ 1 := by
          by_contra hgt
          have hge2 : 2 ≤ (a + j).factorization p := by omega
          exact hnot_sq ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
        have hex_carry : ∃ s : ℕ, 1 ≤ s ∧ p ^ s ≤ 2 * (((a + j) / p) % p ^ s) := by
          rw [haj_eq]
          rw [haj_eq] at hpdvd
          by_cases hpM : p ≤ M
          · by_contra hno
            apply hu_not_fixed
            exact mem_filter.mpr ⟨hu_range, i, hiK, p, hp, by omega, hpM, hpdvd, hno⟩
          · have hBp_le : B * p ≤ M * T := by
              by_contra hgt
              apply hu_not_large
              exact mem_filter.mpr ⟨hu_range, i, hiK, p, hp, by omega, hpdvd⟩
            exact hS₁_prop u huS₁ p hp (by omega) hBp_le i hiK hpdvd
        obtain ⟨s, hs1, hcarry⟩ := hex_carry
        have hmem := cofactor_carry_mem_log_filter hp hpdvd hs1 hcarry
        have hcard_pos : 1 ≤ ((Icc 1 (Nat.«log» p (2 * (a + j)))).filter
            (fun m => p ^ m ≤ 2 * ((a + j) % p ^ m))).card :=
          Finset.card_pos.mpr ⟨s + 1, hmem⟩
        rw [centralBinom_factorization_eq_carry_card hp (h_upper p (a + j) hp)]
        exact le_trans hval_le_one hcard_pos
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact Nat.«zero_le» _

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2_H3_R3
