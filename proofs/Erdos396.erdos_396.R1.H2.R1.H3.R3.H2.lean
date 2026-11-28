import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3
import Mathlib

/-!
# Pre-verified proof of PR #42437 H2 (`Erdos396.erdos_396.R1.H2.R1.H3.R3.H2`)
For each fixed window length `L`, the set of starting indices `a` with a small-prime
obstruction `v_p(C(2(a+L), a+L)) < v_p((a+L).descFactorial L)` for some prime `p ≤ L`
has asymptotic density zero.
Credit: @DPS0340
-/

namespace Scratch42437H2

open Finset
open scoped Classical

private lemma card_filter_mod_eq_le (N c Q r : ℕ) (hQ : 0 < Q) :
    ((range N).filter (fun a => (a + c) % Q = r)).card ≤ N / Q + 2 := by
  let S := (range N).filter (fun a => (a + c) % Q = r)
  let f : ℕ → ℕ := fun a => (a + c) / Q - c / Q
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb hfab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hle_a : c / Q ≤ (a + c) / Q := Nat.div_le_div_right (Nat.le_add_left c a)
    have hle_b : c / Q ≤ (b + c) / Q := Nat.div_le_div_right (Nat.le_add_left c b)
    have hdiv : (a + c) / Q = (b + c) / Q := by dsimp [f] at hfab; omega
    have hda := Nat.div_add_mod (a + c) Q
    have hdb := Nat.div_add_mod (b + c) Q
    rw [hdiv] at hda
    omega
  have himg : S.image f ⊆ range (N / Q + 2) := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have haN : a < N := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hq_c : Q * (c / Q) + c % Q = c := Nat.div_add_mod c Q
    have hmod_lt : c % Q < Q := Nat.mod_lt c hQ
    have hq_ac : Q * ((a + c) / Q) ≤ a + c := Nat.mul_div_le (a + c) Q
    have hle_a : c / Q ≤ (a + c) / Q := Nat.div_le_div_right (Nat.le_add_left c a)
    have hmul_lt : Q * ((a + c) / Q - c / Q) < N + Q := by
      have : Q * ((a + c) / Q - c / Q) + Q * (c / Q) = Q * ((a + c) / Q) := by
        rw [← mul_add, Nat.sub_add_cancel hle_a]
      omega
    have hlt_div : (a + c) / Q - c / Q < N / Q + 2 := by
      by_contra hge
      have hge' : N / Q + 2 ≤ (a + c) / Q - c / Q := by omega
      have h1 : Q * (N / Q + 2) ≤ Q * ((a + c) / Q - c / Q) := Nat.mul_le_mul_left Q hge'
      have h2 : Q * (N / Q) + N % Q = N := Nat.div_add_mod N Q
      have h3 : N % Q < Q := Nat.mod_lt N hQ
      nlinarith
    exact Finset.mem_range.mpr hlt_div
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (range (N / Q + 2)).card := Finset.card_le_card himg
    _ = N / Q + 2 := Finset.card_range _

private lemma centralBinom_factorization_ge_digit_count {p m R : ℕ} (hp : p.Prime) :
    ((range R).filter (fun j => (m / p ^ j) % p = p - 1)).card ≤
      m.centralBinom.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  set b := max (R + 1) (2 * m + 1)
  have h2m_lt : 2 * m < p ^ b := by
    have h1 : 2 * m < 2 ^ (2 * m) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * m) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ b ≤ p ^ b := Nat.pow_le_pow_left hp2 b
    omega
  have hm_lt : m < p ^ b := by omega
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have hfac_pos : 0 < m.factorial := Nat.factorial_pos m
  have hrel : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at h
    exact h
  have hpad : padicValNat p (2 * m).factorial =
      padicValNat p m.centralBinom + 2 * padicValNat p m.factorial := by
    have h1 := padicValNat.mul (p := p) (Nat.mul_pos hcb_pos hfac_pos).ne' hfac_pos.ne'
    have h2 := padicValNat.mul (p := p) hcb_pos.ne' hfac_pos.ne'
    rw [hrel] at h1
    omega
  have hlog2m : Nat.log p (2 * m) < b := by
    by_cases hm0 : 2 * m = 0
    · rw [hm0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0).mpr h2m_lt
  have hlogm : Nat.log p m < b := by
    by_cases hm0 : m = 0
    · rw [hm0, Nat.log_zero_right]; omega
    · exact (Nat.log_lt_iff_lt_pow hp.one_lt hm0).mpr hm_lt
  have hleg2m : padicValNat p (2 * m).factorial = ∑ i ∈ Ico 1 b, (2 * m) / p ^ i :=
    padicValNat_factorial hlog2m
  have hlegm : padicValNat p m.factorial = ∑ i ∈ Ico 1 b, m / p ^ i :=
    padicValNat_factorial hlogm
  have hterm_le : ∀ i, 2 * (m / p ^ i) ≤ (2 * m) / p ^ i := by
    intro i
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    exact (Nat.le_div_iff_mul_le hpi).mpr (by
      have := Nat.div_mul_le_self m (p ^ i)
      nlinarith)
  have hpad_sum : padicValNat p m.centralBinom =
      ∑ i ∈ Ico 1 b, ((2 * m) / p ^ i - 2 * (m / p ^ i)) := by
    have hadd : (∑ i ∈ Ico 1 b, ((2 * m) / p ^ i - 2 * (m / p ^ i))) +
        2 * (∑ i ∈ Ico 1 b, m / p ^ i) = ∑ i ∈ Ico 1 b, (2 * m) / p ^ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hterm_le i
      omega
    omega
  have hfac_eq : m.centralBinom.factorization p = padicValNat p m.centralBinom :=
    Nat.factorization_def m.centralBinom hp
  rw [hfac_eq, hpad_sum]
  let S := (range R).filter (fun j => (m / p ^ j) % p = p - 1)
  let S1 := S.image (fun j => j + 1)
  have hS1_sub : S1 ⊆ Ico 1 b := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hjR : j < R := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hS1_card : S1.card = S.card :=
    Finset.card_image_of_injective S Nat.succ_injective
  calc S.card = ∑ _i ∈ S1, 1 := by simp [hS1_card]
    _ ≤ ∑ i ∈ S1, ((2 * m) / p ^ i - 2 * (m / p ^ i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        have hdig : (m / p ^ j) % p = p - 1 := (Finset.mem_filter.mp hj).2
        have hq : m / p ^ (j + 1) = (m / p ^ j) / p := by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        set q := m / p ^ (j + 1)
        have hmj : m / p ^ j = p * q + (p - 1) := by
          have := Nat.div_add_mod (m / p ^ j) p
          rw [← hq, hdig] at this
          omega
        have hm_ge : (p * q + (p - 1)) * p ^ j ≤ m := by
          rw [← hmj]
          exact Nat.div_mul_le_self m (p ^ j)
        have h2m_ge : (2 * q + 1) * p ^ (j + 1) ≤ 2 * m := by
          have hpj : 0 < p ^ j := pow_pos hp.pos j
          have h2p : p ≤ 2 * (p - 1) := by omega
          calc (2 * q + 1) * p ^ (j + 1)
              = 2 * p * q * p ^ j + p * p ^ j := by rw [pow_succ]; ring
            _ ≤ 2 * p * q * p ^ j + 2 * (p - 1) * p ^ j :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ h2p) _
            _ = 2 * ((p * q + (p - 1)) * p ^ j) := by ring
            _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm_ge
        have hdiv_ge : 2 * q + 1 ≤ (2 * m) / p ^ (j + 1) :=
          (Nat.le_div_iff_mul_le (pow_pos hp.pos (j + 1))).mpr h2m_ge
        omega
    _ ≤ ∑ i ∈ Ico 1 b, ((2 * m) / p ^ i - 2 * (m / p ^ i)) :=
        Finset.sum_le_sum_of_subset hS1_sub

private lemma digit_mod_pow {p m R j : ℕ} (hp : 0 < p) (hj : j < R) :
    (m / p ^ j) % p = ((m % p ^ R) / p ^ j) % p := by
  have hpj : 0 < p ^ j := pow_pos hp j
  set r := m % p ^ R
  set q := m / p ^ R
  have hsplit : m = r + p ^ R * q := (Nat.mod_add_div m (p ^ R)).symm
  have hpow : p ^ R = p ^ j * (p * p ^ (R - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  conv_lhs => rw [hsplit, hpow, mul_assoc]
  rw [Nat.add_mul_div_left _ _ hpj, mul_assoc, Nat.add_mul_mod_self_left]

private lemma card_avoid_digit_le (p : ℕ) (hp : 2 ≤ p) :
    ∀ (n : ℕ) (s : Finset ℕ), s ⊆ range n →
      ((range (p ^ n)).filter (fun r => ∀ j ∈ s, (r / p ^ j) % p ≠ p - 1)).card ≤
        (p - 1) ^ s.card * p ^ (n - s.card) := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = ∅ := Finset.subset_empty.mp (by simpa using hs)
    subst hs0
    simp
  | succ n ih =>
    intro s hs
    let s' : Finset ℕ := (s.erase 0).image (fun j => j - 1)
    have hs'_sub : s' ⊆ range n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjn : j < n + 1 := Finset.mem_range.mp (hs (Finset.mem_erase.mp hj).2)
      exact Finset.mem_range.mpr (by omega)
    have hs'_card : s'.card = (s.erase 0).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      dsimp only at hab
      omega
    have hA_card := ih s' hs'_sub
    let G := (range (p ^ n)).filter (fun q => ∀ k ∈ s', (q / p ^ k) % p ≠ p - 1)
    let F := (range (p ^ (n + 1))).filter (fun r => ∀ j ∈ s, (r / p ^ j) % p ≠ p - 1)
    have hdiv_mem : ∀ r ∈ F, r / p ∈ G := by
      intro r hr
      have hr_lt : r < p ^ (n + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_dig := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · rw [pow_succ'] at hr_lt
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [mul_comm] using hr_lt)
      · intro k hk
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have hjs : j ∈ s := (Finset.mem_erase.mp hj).2
        have hpow_j : p * p ^ (j - 1) = p ^ j := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [Nat.div_div_eq_div_mul, hpow_j]
        exact hr_dig j hjs
    have hinj : Set.InjOn (fun r => (r % p, r / p)) (F : Set ℕ) := by
      intro a _ b _ hab
      have h1 : a % p = b % p := congrArg Prod.fst hab
      have h2 : a / p = b / p := congrArg Prod.snd hab
      have ha := Nat.div_add_mod a p
      have hb := Nat.div_add_mod b p
      rw [h1, h2] at ha
      omega
    by_cases h0 : 0 ∈ s
    · have hscard : s.card = s'.card + 1 := by
        rw [hs'_card]
        exact (Finset.card_erase_add_one h0).symm
      have himg : F.image (fun r => (r % p, r / p)) ⊆ range (p - 1) ×ˢ G := by
        intro xy hxy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxy
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, hdiv_mem r hr⟩
        have hmod : r % p < p := Nat.mod_lt r (by omega)
        have hne : r % p ≠ p - 1 := by simpa using (Finset.mem_filter.mp hr).2 0 h0
        omega
      calc F.card = (F.image (fun r => (r % p, r / p))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (range (p - 1) ×ˢ G).card := Finset.card_le_card himg
        _ = (p - 1) * G.card := by simp
        _ ≤ (p - 1) * ((p - 1) ^ s'.card * p ^ (n - s'.card)) := Nat.mul_le_mul_left _ hA_card
        _ = (p - 1) ^ s.card * p ^ (n + 1 - s.card) := by
            rw [hscard, show n + 1 - (s'.card + 1) = n - s'.card by omega, pow_succ', mul_assoc]
    · have hscard : s.card = s'.card := by
        rw [hs'_card, Finset.erase_eq_of_notMem h0]
      have hs_le_n : s'.card ≤ n := by
        calc s'.card ≤ (range n).card := Finset.card_le_card hs'_sub
          _ = n := Finset.card_range n
      have himg : F.image (fun r => (r % p, r / p)) ⊆ range p ×ˢ G := by
        intro xy hxy
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hxy
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r (by omega)), hdiv_mem r hr⟩
      calc F.card = (F.image (fun r => (r % p, r / p))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (range p ×ˢ G).card := Finset.card_le_card himg
        _ = p * G.card := by simp
        _ ≤ p * ((p - 1) ^ s'.card * p ^ (n - s'.card)) := Nat.mul_le_mul_left _ hA_card
        _ = (p - 1) ^ s.card * p ^ (n + 1 - s.card) := by
            rw [hscard, show n + 1 - s'.card = (n - s'.card) + 1 by omega, pow_succ']
            ring

private lemma per_prime_density_zero {p L D : ℕ} (hp : p.Prime) (hL : 1 ≤ L) (hD : 0 < D) :
    ∃ M : ℕ, ∀ N ≥ M,
      D * ((range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N := by
  have hp2 : 2 ≤ p := hp.two_le
  set K : ℕ := 4 * D * L + 1
  have hK_bound : 4 * D * L < p ^ K := by
    have h1 : 4 * D * L < 2 ^ (4 * D * L) := Nat.lt_two_pow_self
    have h2 : 2 ^ (4 * D * L) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ K ≤ p ^ K := Nat.pow_le_pow_left hp2 K
    omega
  set T : ℕ := L * K
  have hT_pos : 0 < T := Nat.mul_pos hL (by omega)
  have hB_ex : ∃ B : ℕ, 1 ≤ B ∧ 4 * D * T * (p - 1) ^ B ≤ p ^ B := by
    have hr_nonneg : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) := by positivity
    have hr_lt_one : ((p - 1 : ℕ) : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp.pos)]
      exact_mod_cast (show p - 1 < p by omega)
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
    have heps : (0 : ℝ) < 1 / (4 * D * T + 1 : ℝ) := by positivity
    obtain ⟨B0, hB0⟩ := (Metric.tendsto_atTop.mp htend) (1 / (4 * D * T + 1 : ℝ)) heps
    refine ⟨max B0 1, le_max_right _ _, ?_⟩
    set B := max B0 1
    have hdist := hB0 B (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hr_nonneg B)] at hdist
    rw [div_pow] at hdist
    have hpB_pos : (0 : ℝ) < (p : ℝ) ^ B := by positivity
    have hreal : (4 * D * T : ℝ) * ((p - 1 : ℕ) : ℝ) ^ B ≤ (p : ℝ) ^ B := by
      have hmul := (div_lt_iff₀ hpB_pos).mp hdist
      have h1 : (4 * D * T : ℝ) ≤ (4 * D * T + 1 : ℝ) := by linarith
      have h2 : (4 * D * T + 1 : ℝ) * ((p - 1 : ℕ) : ℝ) ^ B < (p : ℝ) ^ B := by
        have hpos' : (0 : ℝ) < 4 * D * T + 1 := by positivity
        have := mul_lt_mul_of_pos_left hmul hpos'
        field_simp [hpos'.ne'] at this
        linarith
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (p - 1)) B]
    exact_mod_cast hreal
  obtain ⟨B, hB1, hB_bound⟩ := hB_ex
  set R : ℕ := T * B
  set Q : ℕ := p ^ R
  have hQ_pos : 0 < Q := pow_pos hp.pos R
  have hpK_pos : 0 < p ^ K := pow_pos hp.pos K
  refine ⟨8 * D * L + 2 * Q + 1, fun N hNM => ?_⟩
  let Bad := (range N).filter (fun a =>
    (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)
  let E1 := (range N).filter (fun a => ∃ i ∈ range L, p ^ K ∣ a + L - i)
  let E2 := (range N).filter (fun a =>
    ∃ b ∈ range T, ∀ u ∈ range B, ((a + L) / p ^ (b * B + u)) % p ≠ p - 1)
  have hBad_sub : Bad ⊆ E1 ∪ E2 := by
    intro a ha
    rw [Finset.mem_union]
    by_cases h1 : a ∈ E1
    · exact Or.inl h1
    · right
      have haN : a < N := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hlt : (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p :=
        (Finset.mem_filter.mp ha).2
      have hdesc_lt : ((a + L).descFactorial L).factorization p < T := by
        have hdesc_sum : ((a + L).descFactorial L).factorization p =
            ∑ i ∈ range L, (a + L - i).factorization p := by
          rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
          · simp only [Finsupp.finsetSum_apply]
          · intro i hi
            have := Finset.mem_range.mp hi
            omega
        rw [hdesc_sum]
        have hstrict : ∑ i ∈ range L, (a + L - i).factorization p < ∑ _i ∈ range L, K := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          intro i hi
          have hiL : i < L := Finset.mem_range.mp hi
          have hndvd : ¬ p ^ K ∣ a + L - i := by
            intro hdvd
            exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haN, ⟨i, hi, hdvd⟩⟩)
          by_contra hge
          exact hndvd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
        simpa [T] using hstrict
      have hdig_lt : ((range R).filter (fun j => ((a + L) / p ^ j) % p = p - 1)).card < T :=
        lt_of_le_of_lt (centralBinom_factorization_ge_digit_count hp) (lt_trans hlt hdesc_lt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr haN, ?_⟩
      by_contra hno
      push Not at hno
      choose u hu_mem hu_dig using hno
      let emb : ℕ → ℕ := fun b => if hb : b ∈ range T then b * B + u b hb else 0
      have himg : (range T).image emb ⊆
          (range R).filter (fun j => ((a + L) / p ^ j) % p = p - 1) := by
        intro j hj
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
        have hbT : b < T := Finset.mem_range.mp hb
        have huB : u b hb < B := Finset.mem_range.mp (hu_mem b hb)
        simp only [emb, hb, dite_true]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hu_dig b hb⟩
        have : b * B + u b hb < (b + 1) * B := by nlinarith
        have : (b + 1) * B ≤ T * B := Nat.mul_le_mul_right B (by omega)
        omega
      have hinj : Set.InjOn emb (range T : Set ℕ) := by
        intro b1 hb1 b2 hb2 heq
        have hb1' : b1 ∈ range T := hb1
        have hb2' : b2 ∈ range T := hb2
        simp only [emb, hb1', hb2', dite_true] at heq
        have hu1 : u b1 hb1' < B := Finset.mem_range.mp (hu_mem b1 hb1')
        have hu2 : u b2 hb2' < B := Finset.mem_range.mp (hu_mem b2 hb2')
        have hq1 : (b1 * B + u b1 hb1') / B = b1 := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu1, add_zero]
        have hq2 : (b2 * B + u b2 hb2') / B = b2 := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu2, add_zero]
        rw [← hq1, ← hq2, heq]
      have hcard_ge : T ≤ ((range R).filter (fun j => ((a + L) / p ^ j) % p = p - 1)).card := by
        calc T = (range T).card := (Finset.card_range T).symm
          _ = ((range T).image emb).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ _ := Finset.card_le_card himg
      omega
  have hE1_card : E1.card ≤ L * (N / p ^ K + 2) := by
    have hsub : E1 ⊆ (range L).biUnion (fun i =>
        (range N).filter (fun a => (a + (L - i)) % p ^ K = 0)) := by
      intro a ha
      obtain ⟨haN, i, hi, hdvd⟩ := Finset.mem_filter.mp ha
      have hiL : i < L := Finset.mem_range.mp hi
      refine Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨haN, ?_⟩⟩
      rw [show a + (L - i) = a + L - i by omega]
      exact Nat.mod_eq_zero_of_dvd hdvd
    calc E1.card ≤ ((range L).biUnion (fun i =>
            (range N).filter (fun a => (a + (L - i)) % p ^ K = 0))).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ range L, ((range N).filter (fun a => (a + (L - i)) % p ^ K = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ range L, (N / p ^ K + 2) :=
          Finset.sum_le_sum fun i _ => card_filter_mod_eq_le N (L - i) (p ^ K) 0 hpK_pos
      _ = L * (N / p ^ K + 2) := by simp
  have hE2_card : E2.card ≤ T * ((p - 1) ^ B * p ^ (R - B)) * (N / Q + 2) := by
    let BadRes (b : ℕ) := (range Q).filter (fun r =>
      ∀ u ∈ range B, (r / p ^ (b * B + u)) % p ≠ p - 1)
    have hsub : E2 ⊆ (range T).biUnion (fun b =>
        (BadRes b).biUnion (fun r => (range N).filter (fun a => (a + L) % Q = r))) := by
      intro a ha
      obtain ⟨haN, b, hb, hdig⟩ := Finset.mem_filter.mp ha
      have hbT : b < T := Finset.mem_range.mp hb
      refine Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_biUnion.mpr ⟨(a + L) % Q, ?_,
        Finset.mem_filter.mpr ⟨haN, rfl⟩⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ_pos), fun u hu => ?_⟩
      have huB : u < B := Finset.mem_range.mp hu
      have hj_lt : b * B + u < R := by
        have : b * B + u < (b + 1) * B := by nlinarith
        have : (b + 1) * B ≤ T * B := Nat.mul_le_mul_right B (by omega)
        omega
      rw [← digit_mod_pow hp.pos hj_lt]
      exact hdig u hu
    have hBadRes_card : ∀ b ∈ range T, (BadRes b).card ≤ (p - 1) ^ B * p ^ (R - B) := by
      intro b hb
      have hbT : b < T := Finset.mem_range.mp hb
      let s := (range B).image (fun u => b * B + u)
      have hs_sub : s ⊆ range R := by
        intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hj
        have huB : u < B := Finset.mem_range.mp hu
        have : b * B + u < (b + 1) * B := by nlinarith
        have : (b + 1) * B ≤ T * B := Nat.mul_le_mul_right B (by omega)
        exact Finset.mem_range.mpr (by omega)
      have hs_card : s.card = B := by
        rw [Finset.card_image_of_injective _ (fun u1 u2 h => by omega), Finset.card_range]
      have hEq : BadRes b = (range (p ^ R)).filter (fun r => ∀ j ∈ s, (r / p ^ j) % p ≠ p - 1) := by
        ext r
        simp only [BadRes, Q, Finset.mem_filter, Finset.mem_range, s, Finset.mem_image]
        constructor
        · rintro ⟨hr, h⟩
          exact ⟨hr, fun j ⟨u, hu, hju⟩ => hju ▸ h u hu⟩
        · rintro ⟨hr, h⟩
          exact ⟨hr, fun u hu => h (b * B + u) ⟨u, hu, rfl⟩⟩
      rw [hEq]
      simpa [hs_card] using card_avoid_digit_le p hp2 R s hs_sub
    calc E2.card ≤ ((range T).biUnion (fun b =>
            (BadRes b).biUnion (fun r => (range N).filter (fun a => (a + L) % Q = r)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ b ∈ range T, ((BadRes b).biUnion (fun r =>
            (range N).filter (fun a => (a + L) % Q = r))).card := Finset.card_biUnion_le
      _ ≤ ∑ b ∈ range T, ∑ r ∈ BadRes b,
            ((range N).filter (fun a => (a + L) % Q = r)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
      _ ≤ ∑ b ∈ range T, ∑ _r ∈ BadRes b, (N / Q + 2) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun r _ =>
            card_filter_mod_eq_le N L Q r hQ_pos
      _ = ∑ b ∈ range T, (BadRes b).card * (N / Q + 2) := by simp
      _ ≤ ∑ _b ∈ range T, ((p - 1) ^ B * p ^ (R - B)) * (N / Q + 2) :=
          Finset.sum_le_sum fun b hb => Nat.mul_le_mul_right _ (hBadRes_card b hb)
      _ = T * ((p - 1) ^ B * p ^ (R - B)) * (N / Q + 2) := by simp [mul_assoc]
  have h4E1 : 4 * D * E1.card ≤ N + 8 * D * L := by
    have h1 : 4 * D * E1.card ≤ 4 * D * L * (N / p ^ K) + 8 * D * L := by
      have := Nat.mul_le_mul_left (4 * D) hE1_card
      linarith
    have h2 : 4 * D * L * (N / p ^ K) ≤ N := by
      calc 4 * D * L * (N / p ^ K) ≤ p ^ K * (N / p ^ K) := Nat.mul_le_mul_right _ hK_bound.le
        _ ≤ N := Nat.mul_div_le N (p ^ K)
    omega
  have h4E2 : 4 * D * E2.card ≤ N + 2 * Q := by
    have hcoeff : 4 * D * T * ((p - 1) ^ B * p ^ (R - B)) ≤ Q := by
      have hB_le_R : B ≤ R := by
        dsimp only [R]
        calc B = 1 * B := (one_mul B).symm
          _ ≤ T * B := Nat.mul_le_mul_right B hT_pos
      calc 4 * D * T * ((p - 1) ^ B * p ^ (R - B))
          = (4 * D * T * (p - 1) ^ B) * p ^ (R - B) := by ring
        _ ≤ p ^ B * p ^ (R - B) := Nat.mul_le_mul_right _ hB_bound
        _ = p ^ (B + (R - B)) := (pow_add p B (R - B)).symm
        _ = Q := by rw [Nat.add_sub_cancel' hB_le_R]
    have h1 : 4 * D * E2.card ≤ Q * (N / Q + 2) := by
      calc 4 * D * E2.card
          ≤ 4 * D * (T * ((p - 1) ^ B * p ^ (R - B)) * (N / Q + 2)) :=
            Nat.mul_le_mul_left (4 * D) hE2_card
        _ = (4 * D * T * ((p - 1) ^ B * p ^ (R - B))) * (N / Q + 2) := by ring
        _ ≤ Q * (N / Q + 2) := Nat.mul_le_mul_right _ hcoeff
    have h2 : Q * (N / Q) ≤ N := Nat.mul_div_le N Q
    nlinarith
  have hBad_le : Bad.card ≤ E1.card + E2.card :=
    le_trans (Finset.card_le_card hBad_sub) (Finset.card_union_le E1 E2)
  have h4Bad : 4 * D * Bad.card ≤ 2 * N + 8 * D * L + 2 * Q := by
    have h1 : 4 * D * Bad.card ≤ 4 * D * (E1.card + E2.card) :=
      Nat.mul_le_mul_left (4 * D) hBad_le
    linarith
  change D * Bad.card < N
  linarith

private lemma h2_aux (L d : ℕ) (hd : 0 < d)
    (inst : DecidablePred fun a => ∃ p ∈ Finset.range (L + 1), p.Prime ∧
      (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p) :
    ∃ M : ℕ, ∀ N ≥ M,
      d * (@Finset.filter _ _ inst (Finset.range N)).card < N := by
  by_cases hL0 : L = 0
  · subst hL0
    refine ⟨1, fun N hN => ?_⟩
    have hemp : @Finset.filter _ _ inst (Finset.range N) = ∅ := by
      ext a
      simp
    rw [hemp]
    simp
    omega
  · let P := (Finset.range (L + 1)).filter Nat.Prime
    by_cases hPemp : P = ∅
    · refine ⟨1, fun N hN => ?_⟩
      have hemp : @Finset.filter _ _ inst (Finset.range N) = ∅ := by
        ext a
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ ⟨p, hpR, hpPr, _⟩
        have hmem : p ∈ P := Finset.mem_filter.mpr ⟨hpR, hpPr⟩
        rw [hPemp] at hmem
        exact Finset.notMem_empty p hmem
      rw [hemp]
      simp
      omega
    · have hPne : P.Nonempty := Finset.nonempty_iff_ne_empty.mpr hPemp
      have hPpos : 0 < P.card := Finset.Nonempty.card_pos hPne
      have hDpos : 0 < d * P.card := Nat.mul_pos hd hPpos
      have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hMp : ∀ p : ℕ, ∃ M : ℕ, p.Prime → ∀ N ≥ M,
          (d * P.card) * ((range N).filter (fun a =>
            (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N := by
        intro p
        by_cases hp : p.Prime
        · obtain ⟨M, hM⟩ := per_prime_density_zero hp hL1 hDpos
          exact ⟨M, fun _ => hM⟩
        · exact ⟨0, fun h => absurd h hp⟩
      choose Mf hMf using hMp
      refine ⟨max 1 (P.sup Mf), fun N hN => ?_⟩
      let Tot := @Finset.filter _ _ inst (range N)
      let BadP (p : ℕ) := (range N).filter fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p
      have hsub : Tot ⊆ P.biUnion BadP := by
        intro a ha
        obtain ⟨haN, p, hpR, hpPr, hlt⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpR, hpPr⟩,
          Finset.mem_filter.mpr ⟨haN, hlt⟩⟩
      have hcard_le : Tot.card ≤ ∑ p ∈ P, (BadP p).card :=
        le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
      have hstrict : ∑ p ∈ P, (d * P.card) * (BadP p).card < ∑ _p ∈ P, N := by
        apply Finset.sum_lt_sum_of_nonempty hPne
        intro p hp
        have hpPr : p.Prime := (Finset.mem_filter.mp hp).2
        have hNMp : Mf p ≤ N := le_trans (Finset.le_sup hp) (le_trans (le_max_right _ _) hN)
        exact hMf p hpPr N hNMp
      have hmul_lt : P.card * (d * Tot.card) < P.card * N := by
        calc P.card * (d * Tot.card)
            = (d * P.card) * Tot.card := by ring
          _ ≤ (d * P.card) * ∑ p ∈ P, (BadP p).card := Nat.mul_le_mul_left _ hcard_le
          _ = ∑ p ∈ P, (d * P.card) * (BadP p).card := Finset.mul_sum _ _ _
          _ < ∑ _p ∈ P, N := hstrict
          _ = P.card * N := by simp
      exact Nat.lt_of_mul_lt_mul_left hmul_lt

theorem h2 :
    ∀ L d : ℕ, 0 < d → ∃ M : ℕ, ∀ N ≥ M,
      d * ((Finset.range N).filter fun a => ∃ p ∈ Finset.range (L + 1), p.Prime ∧
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p).card < N :=
  fun L d hd => h2_aux L d hd _

end Scratch42437H2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H2 := Scratch42437H2.h2
