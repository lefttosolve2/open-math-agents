import OMAStatements.S_mo_42084
import Mathlib

open OMA.S_mo_42084

namespace OMA.P_mo_42084

-- ============================================================================
-- Section 1: p-adic valuation & Fintype helpers
-- ============================================================================

private lemma padicValNat_le_of_dvd (p : ℕ) [Fact p.Prime] {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b :=
  (padicValNat_dvd_iff_le hb).mp (dvd_trans pow_padicValNat_dvd h)

private lemma padicValNat_factorial_of_lt {p n b : ℕ} [hp : Fact p.Prime] (hb : 0 < b) (h : n < p ^ b) :
    padicValNat p n.factorial = ∑ i ∈ Finset.Ico 1 b, n / p ^ i := by
  apply padicValNat_factorial
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hb
  · exact Nat.log_lt_of_lt_pow (by omega) h

private lemma card_subgroup_dvd_card_fintype {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] : Fintype.card H ∣ Fintype.card G := by
  have h := Subgroup.card_subgroup_dvd_card H
  simpa only [Nat.card_eq_fintype_card] using h

private lemma card_eq_ker_mul_range {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) [Fintype f.ker] [Fintype f.range] :
    Fintype.card G = Fintype.card f.ker * Fintype.card f.range := by
  classical
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h2 : Fintype.card (G ⧸ f.ker) = Fintype.card f.range :=
    Fintype.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  simp only [Nat.card_eq_fintype_card] at h1
  rw [h1, h2, mul_comm]

private lemma padicValNat_factorial_pow_mul_sub_one (p : ℕ) [hp : Fact p.Prime] (a : ℕ) :
    (p - 1) * padicValNat p (p ^ a).factorial = p ^ a - 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hlt : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self a)
  rw [padicValNat_factorial_of_lt (Nat.succ_pos a) hlt]
  have hsum : ∑ i ∈ Finset.Ico 1 (a + 1), p ^ a / p ^ i = ∑ j ∈ Finset.range a, p ^ j := by
    have h1 : ∑ i ∈ Finset.Ico 1 (a + 1), p ^ a / p ^ i =
        ∑ i ∈ Finset.Ico 1 (a + 1), p ^ (a - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      rw [Nat.pow_div hi1 (by omega)]
    rw [h1]
    refine Finset.sum_bij (fun i _ => a - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨a - j, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i _; rfl
  rw [hsum, mul_comm]
  clear hsum hlt
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
    have hmul : p ^ a * (p - 1) = p ^ (a + 1) - p ^ a := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← Nat.pow_succ]
    rw [hmul]
    have hle : p ^ a ≤ p ^ (a + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ a)
    omega

private lemma padicValNat_factorial_pow_split (p : ℕ) [hp : Fact p.Prime] {d e : ℕ} (hde : d ≤ e) :
    p ^ d * padicValNat p (p ^ (e - d)).factorial + padicValNat p (p ^ d).factorial =
      padicValNat p (p ^ e).factorial := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [mul_add, ← mul_assoc, mul_comm (p - 1) (p ^ d), mul_assoc,
    padicValNat_factorial_pow_mul_sub_one p (e - d),
    padicValNat_factorial_pow_mul_sub_one p d,
    padicValNat_factorial_pow_mul_sub_one p e]
  have h1 : 1 ≤ p ^ (e - d) := Nat.one_le_pow _ p (by omega)
  have h2 : 1 ≤ p ^ d := Nat.one_le_pow _ p (by omega)
  have hmul : p ^ d * (p ^ (e - d) - 1) = p ^ e - p ^ d := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hde]
  rw [hmul]
  have hle : p ^ d ≤ p ^ e := Nat.pow_le_pow_right (by omega) hde
  omega

private lemma padicValNat_factorial_two_mul_four (m : ℕ) (hm : 1 ≤ m) :
    padicValNat 2 (4 ^ m * m.factorial) + 1 ≤ padicValNat 2 (4 * m).factorial := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have hpos1 : 4 ^ m ≠ 0 := by positivity
  have hpos2 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  rw [padicValNat.mul hpos1 hpos2, padicValNat.pow 4 m]
  have hv4 : padicValNat 2 4 = 2 := by rw [h4, padicValNat.prime_pow]
  rw [hv4]
  obtain ⟨b, hb_pos, hb⟩ : ∃ b, 0 < b ∧ 4 * m < 2 ^ b := ⟨4 * m + 1, by omega, by
    have := Nat.lt_two_pow_self (n := 4 * m)
    exact lt_trans this (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))⟩
  have hb2 : m < 2 ^ b := by omega
  have hb3 : 4 * m < 2 ^ (b + 2) := lt_trans hb (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [padicValNat_factorial_of_lt (by omega) hb3, padicValNat_factorial_of_lt hb_pos hb2]
  have hsplit : ∑ i ∈ Finset.Ico 1 (b + 2), 4 * m / 2 ^ i =
      (4 * m / 2 ^ 1 + 4 * m / 2 ^ 2) + ∑ i ∈ Finset.Ico 3 (b + 2), 4 * m / 2 ^ i := by
    have h1 : Finset.Ico 1 (b + 2) = insert 1 (insert 2 (Finset.Ico 3 (b + 2))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_assoc]
  rw [hsplit]
  have hdiv1 : 4 * m / 2 ^ 1 = 2 * m := by omega
  have hdiv2 : 4 * m / 2 ^ 2 = m := by omega
  have hshift : ∑ i ∈ Finset.Ico 3 (b + 2), 4 * m / 2 ^ i =
      ∑ j ∈ Finset.Ico 1 b, m / 2 ^ j := by
    refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j + 2, by simp; omega, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have heq : 2 ^ i = 4 * 2 ^ (i - 2) := by
        have : i = (i - 2) + 2 := by omega
        conv_lhs => rw [this, pow_add]
        ring
      rw [heq, Nat.mul_div_mul_left _ _ (by norm_num : 0 < 4)]
  rw [hdiv1, hdiv2, hshift]
  omega

private lemma two_pow_ge_two_mul_add_two {e : ℕ} (he : 3 ≤ e) : 2 * e + 2 ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

private lemma pow_ge_mul_add_one {p e : ℕ} (hp : 3 ≤ p) (he : 2 ≤ e) (h32 : ¬ (p = 3 ∧ e = 2)) :
    (p - 1) * (2 * e + 1) + 1 ≤ p ^ e := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases he2 : e = 2
  · subst he2
    have hq3 : 3 ≤ q := by omega
    have : (q + 1) ^ 2 = (q + 1) * (q + 1) := by ring
    rw [this]; nlinarith
  · have hq2 : 2 ≤ q := by omega
    have he3 : 3 ≤ e := by omega
    clear he h32 he2 hp
    induction e, he3 using Nat.le_induction with
    | base =>
      have : (q + 1) ^ 3 = (q + 1) * (q + 1) * (q + 1) := by ring
      rw [this]; nlinarith
    | succ n hn ih =>
      rw [pow_succ]
      have h1 : (q * (2 * n + 1) + 1) * (q + 1) ≤ (q + 1) ^ n * (q + 1) :=
        Nat.mul_le_mul_right (q + 1) ih
      have h2 : q * (2 * (n + 1) + 1) + 1 ≤ (q * (2 * n + 1) + 1) * (q + 1) := by
        have : 1 ≤ q * (2 * n + 1) := by nlinarith
        nlinarith
      exact le_trans h2 h1

private lemma padicValNat_pow_mul_factorial_le (p : ℕ) [hp : Fact p.Prime]
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) (hkp : k ≠ p) (hk4 : ¬ (p = 2 ∧ k = 4)) :
    padicValNat p (k ^ m * m.factorial) ≤ padicValNat p (k * m - 1).factorial := by
  have hp1 : 1 < p := hp.out.one_lt
  have hpos1 : k ^ m ≠ 0 := by positivity
  have hpos2 : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  rw [padicValNat.mul hpos1 hpos2, padicValNat.pow k m]
  have hdvd_orig : p ^ padicValNat p k ∣ k := pow_padicValNat_dvd
  generalize padicValNat p k = e at hdvd_orig ⊢
  by_cases he0 : e = 0
  · rw [he0, mul_zero, zero_add]
    have hle : m ≤ k * m - 1 := by
      have : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk
      omega
    exact padicValNat_le_of_dvd p (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial hle)
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    obtain ⟨r, hr⟩ := hdvd_orig
    have hr_pos : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      · simp at hr; omega
      · exact h
    obtain ⟨b, hb_pos, hb⟩ : ∃ b, 0 < b ∧ k * m < p ^ b := ⟨k * m + 1, by omega, by
      have : k * m < 2 ^ (k * m) := Nat.lt_two_pow_self
      have : 2 ^ (k * m) ≤ p ^ (k * m) := Nat.pow_le_pow_left (by omega) _
      have : p ^ (k * m) < p ^ (k * m + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self _)
      omega⟩
    have hb_km1 : k * m - 1 < p ^ (b + e) := by
      have : p ^ b ≤ p ^ (b + e) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hb_m : m < p ^ b := by
      have : m ≤ k * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    rw [padicValNat_factorial_of_lt (by omega) hb_km1, padicValNat_factorial_of_lt hb_pos hb_m]
    have hsplit : ∑ i ∈ Finset.Ico 1 (b + e), (k * m - 1) / p ^ i =
        (∑ i ∈ Finset.Ico 1 (e + 1), (k * m - 1) / p ^ i) +
        (∑ i ∈ Finset.Ico (e + 1) (b + e), (k * m - 1) / p ^ i) := by
      rw [Finset.sum_Ico_consecutive _ (by omega : 1 ≤ e + 1) (by omega : e + 1 ≤ b + e)]
    rw [hsplit]
    have hpart1 : ∀ i ∈ Finset.Ico 1 (e + 1),
        (k * m - 1) / p ^ i = p ^ (e - i) * r * m - 1 := by
      intro i hi
      simp only [Finset.mem_Ico] at hi
      have hpe : p ^ e = p ^ i * p ^ (e - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hkm : k * m = p ^ i * (p ^ (e - i) * r * m) := by rw [hr, hpe]; ring
      rw [hkm]
      have hpos : 1 ≤ p ^ (e - i) * r * m := by
        have h1 : 1 ≤ p ^ (e - i) := Nat.one_le_pow _ p (by omega)
        have h2 : 1 ≤ p ^ (e - i) * r := Nat.one_le_iff_ne_zero.mpr (by positivity)
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hpi : 0 < p ^ i := by positivity
      have hsub : p ^ i * (p ^ (e - i) * r * m) - 1 =
          p ^ i * (p ^ (e - i) * r * m - 1) + (p ^ i - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        have hle1 : p ^ i ≤ p ^ i * (p ^ (e - i) * r * m) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hsub, Nat.mul_add_div hpi, Nat.div_eq_of_lt (by omega), add_zero]
    have hpart2 : ∑ i ∈ Finset.Ico (e + 1) (b + e), (k * m - 1) / p ^ i =
        ∑ j ∈ Finset.Ico 1 b, (r * m - 1) / p ^ j := by
      refine Finset.sum_bij (fun i _ => i - e) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ h; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j + e, by simp; omega, by omega⟩
      · intro i hi
        simp only [Finset.mem_Ico] at hi
        have heq : p ^ i = p ^ e * p ^ (i - e) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [heq, ← Nat.div_div_eq_div_mul]
        have hkm : (k * m - 1) / p ^ e = r * m - 1 := by
          rw [hr, mul_assoc]
          have hpe : 0 < p ^ e := by positivity
          have hrm : 1 ≤ r * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have hsub : p ^ e * (r * m) - 1 = p ^ e * (r * m - 1) + (p ^ e - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
            have hle1 : p ^ e ≤ p ^ e * (r * m) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          rw [hsub, Nat.mul_add_div hpe, Nat.div_eq_of_lt (by omega), add_zero]
        rw [hkm]
    rw [hpart2]
    by_cases hr2 : 2 ≤ r
    · have h1 : m * e ≤ ∑ i ∈ Finset.Ico 1 (e + 1), (k * m - 1) / p ^ i := by
        calc m * e = ∑ _i ∈ Finset.Ico 1 (e + 1), m := by simp [mul_comm]
          _ ≤ ∑ i ∈ Finset.Ico 1 (e + 1), (k * m - 1) / p ^ i := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [hpart1 i hi]
            have h1 : 1 ≤ p ^ (e - i) := Nat.one_le_pow _ p (by omega)
            have h2 : 2 ≤ p ^ (e - i) * r := by nlinarith
            have h3 : 2 * m ≤ p ^ (e - i) * r * m := Nat.mul_le_mul_right m h2
            omega
      have h2 : ∑ j ∈ Finset.Ico 1 b, m / p ^ j ≤ ∑ j ∈ Finset.Ico 1 b, (r * m - 1) / p ^ j := by
        refine Finset.sum_le_sum fun j _ => Nat.div_le_div_right (by
          have : 2 * m ≤ r * m := Nat.mul_le_mul_right m hr2
          omega)
      omega
    · have hr1 : r = 1 := by omega
      subst hr1
      simp only [mul_one, one_mul] at hr hpart1 ⊢
      have he2 : 2 ≤ e := by
        by_contra h
        have heq1 : e = 1 := by omega
        subst heq1; simp at hr; exact hkp hr
      have hpe_bound : 2 * e + 1 ≤ ∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i) ∨
          (p = 3 ∧ e = 2) := by
        have hgeom : ∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i) = padicValNat p (p ^ e).factorial := by
          rw [padicValNat_factorial_of_lt (Nat.succ_pos e) (Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self e))]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2) (by omega)]
        by_cases hp2 : p = 2
        · subst hp2
          have he3 : 3 ≤ e := by
            by_contra h
            have heq2 : e = 2 := by omega
            subst heq2; norm_num at hr; exact hk4 ⟨rfl, hr⟩
          left
          have hval : ∑ i ∈ Finset.Ico 1 (e + 1), 2 ^ (e - i) = 2 ^ e - 1 := by
            rw [hgeom]
            have := padicValNat_factorial_pow_mul_sub_one 2 e
            omega
          rw [hval]
          have hpow := two_pow_ge_two_mul_add_two he3
          omega
        · have hp3 : 3 ≤ p := by omega
          by_cases h32 : p = 3 ∧ e = 2
          · right; exact h32
          · left
            have hval := padicValNat_factorial_pow_mul_sub_one p e
            rw [← hgeom] at hval
            have hpow := pow_ge_mul_add_one hp3 he2 h32
            have hmul_le : (p - 1) * (2 * e + 1) ≤ (p - 1) * ∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i) := by
              omega
            exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
      have hpart2_eq : ∑ j ∈ Finset.Ico 1 b, (m - 1) / p ^ j + padicValNat p m =
          ∑ j ∈ Finset.Ico 1 b, m / p ^ j := by
        have hb_m1 : m - 1 < p ^ b := by omega
        rw [← padicValNat_factorial_of_lt hb_pos hb_m1, ← padicValNat_factorial_of_lt hb_pos hb_m]
        have hm_fact : m.factorial = m * (m - 1).factorial := by
          cases m with | zero => omega | succ m' => simp [Nat.factorial_succ]
        rw [hm_fact, padicValNat.mul (by omega) (Nat.factorial_ne_zero _), add_comm]
      have hv_m_lt : padicValNat p m ≤ m - 1 := by
        by_contra h
        push_neg at h
        have hdvd : p ^ m ∣ m := by
          have : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
          exact dvd_trans (Nat.pow_dvd_pow p (by omega)) this
        have hle : p ^ m ≤ m := Nat.le_of_dvd (by omega) hdvd
        have hlt : m < 2 ^ m := Nat.lt_two_pow_self
        have h2p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left (by omega) m
        omega
      have hpart1_sum : ∑ i ∈ Finset.Ico 1 (e + 1), (k * m - 1) / p ^ i =
          m * (∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i)) - e := by
        have hcongr : ∑ i ∈ Finset.Ico 1 (e + 1), (k * m - 1) / p ^ i =
            ∑ i ∈ Finset.Ico 1 (e + 1), (p ^ (e - i) * m - 1) :=
          Finset.sum_congr rfl fun i hi => hpart1 i hi
        rw [hcongr]
        have hadd : (∑ i ∈ Finset.Ico 1 (e + 1), (p ^ (e - i) * m - 1)) + e =
            m * ∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i) := by
          have he_sum : e = ∑ _i ∈ Finset.Ico 1 (e + 1), 1 := by simp
          conv_lhs => rhs; rw [he_sum]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have h1 : 1 ≤ p ^ (e - i) := Nat.one_le_pow _ p (by omega)
          have h2 : 1 ≤ p ^ (e - i) * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
          rw [mul_comm (m : ℕ) (p ^ (e - i))]; exact Nat.sub_add_cancel h2
        exact Nat.eq_sub_of_add_eq hadd
      rw [hpart1_sum]
      rcases hpe_bound with hbig | ⟨hp3, he2'⟩
      · have hmul_le : m * (2 * e + 1) ≤ m * ∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i) :=
          Nat.mul_le_mul_left m hbig
        have hsub_ge : m * (2 * e + 1) - e ≤ m * (∑ i ∈ Finset.Ico 1 (e + 1), p ^ (e - i)) - e :=
          Nat.sub_le_sub_right hmul_le e
        have hgoal1 : m * e + padicValNat p m + e ≤ m * (2 * e + 1) := by
          have : m * (2 * e + 1) = 2 * (m * e) + m := by ring
          have : e ≤ m * e := Nat.le_mul_of_pos_left e (by omega)
          omega
        omega
      · subst hp3 he2'
        have hsum_val : ∑ i ∈ Finset.Ico 1 3, 3 ^ (2 - i) = 4 := by decide
        rw [hsum_val]
        by_cases hm1 : m = 1
        · subst hm1
          have h0 : padicValNat 3 1 = 0 := by simp
          omega
        · omega

-- ============================================================================
-- Section 2: Cycle/minimalPeriod helpers & Conjunct 2
-- ============================================================================

private lemma minimalPeriod_eq_of_isPeriodicPt_iff {α : Type*} {f g : α → α} {x y : α}
    (h : ∀ t : ℕ, Function.IsPeriodicPt f t x ↔ Function.IsPeriodicPt g t y) :
    Function.minimalPeriod f x = Function.minimalPeriod g y := by
  classical
  simp only [Function.minimalPeriod]
  have h1 : x ∈ Function.periodicPts f ↔ y ∈ Function.periodicPts g :=
    exists_congr fun n => and_congr_right fun _ => h n
  by_cases hx : x ∈ Function.periodicPts f
  · have hy : y ∈ Function.periodicPts g := h1.mp hx
    rw [dif_pos hx, dif_pos hy]
    apply le_antisymm
    · exact Nat.find_min' hx (let ⟨hpos, hp⟩ := Nat.find_spec hy; ⟨hpos, (h _).mpr hp⟩)
    · exact Nat.find_min' hy (let ⟨hpos, hp⟩ := Nat.find_spec hx; ⟨hpos, (h _).mp hp⟩)
  · have hy : y ∉ Function.periodicPts g := fun hy => hx (h1.mpr hy)
    rw [dif_neg hx, dif_neg hy]

private lemma isCycle_minimalPeriod_eq_card_support {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {x : α} (hx : x ∈ c.support) :
    Function.minimalPeriod c x = c.support.card := by
  have hord : orderOf c = c.support.card := hc.orderOf
  rw [← hord]
  have hpos : 0 < orderOf c := orderOf_pos c
  have hper : Function.IsPeriodicPt c (orderOf c) x := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
  apply le_antisymm
  · exact hper.minimalPeriod_le hpos
  · have hmpos : 0 < Function.minimalPeriod c x :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨orderOf c, hpos, hper⟩
    apply orderOf_le_of_pow_eq_one hmpos
    ext y
    by_cases hy : y ∈ c.support
    · obtain ⟨z, hz⟩ := hc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
      rw [← hz, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
        Equiv.Perm.mul_apply, zpow_natCast, ← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]
      simp
    · rw [Equiv.Perm.notMem_support] at hy
      have hfix : ∀ t : ℕ, (c ^ t) y = y := by
        intro t; induction t with
        | zero => simp
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hy]
      simp [hfix]

private lemma minimalPeriod_eq_of_mem_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {k : ℕ} (hk : k ∈ σ.cycleType) :
    ∃ x : α, Function.minimalPeriod σ x = k := by
  rw [Equiv.Perm.mem_cycleType_iff] at hk
  obtain ⟨c, τ, rfl, hdisj, hc, hcard⟩ := hk
  have ⟨x, hx_ne, _⟩ := hc
  have hx : x ∈ c.support := Equiv.Perm.mem_support.mpr hx_ne
  refine ⟨x, ?_⟩
  have hiter : ∀ t : ℕ, (c * τ)^[t] x = c^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Equiv.Perm.mul_apply]
      have hmem : c^[t] x ∈ c.support := by
        rw [Equiv.Perm.mem_support, Equiv.Perm.iterate_eq_pow]
        intro hfix
        apply hx_ne
        apply (c ^ t).injective
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
      have hτfix : τ (c^[t] x) = c^[t] x := by
        rcases hdisj (c^[t] x) with hc0 | hτ0
        · exact absurd hc0 (Equiv.Perm.mem_support.mp hmem)
        · exact hτ0
      rw [hτfix]
  have hper_eq : Function.minimalPeriod (c * τ) x = Function.minimalPeriod c x :=
    minimalPeriod_eq_of_isPeriodicPt_iff fun t => by simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter t]
  rw [hper_eq, isCycle_minimalPeriod_eq_card_support hc hx, hcard]

private lemma minimalPeriod_mem_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {x : α} (hx : σ x ≠ x) :
    Function.minimalPeriod σ x ∈ σ.cycleType := by
  classical
  have hxsupp : x ∈ σ.support := Equiv.Perm.mem_support.mpr hx
  have hcf : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hxsupp
  have hc : (σ.cycleOf x).IsCycle := Equiv.Perm.isCycle_cycleOf σ hx
  have hx_c : x ∈ (σ.cycleOf x).support := by
    rw [Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]; exact hx
  have hiter : ∀ t : ℕ, σ^[t] x = (σ.cycleOf x)^[t] x := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hsc : σ.SameCycle x ((σ.cycleOf x)^[t] x) := by
        rw [← ih]; exact ⟨t, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]⟩
      rw [hsc.cycleOf_apply]
  have hper_eq : Function.minimalPeriod σ x = (σ.cycleOf x).support.card := by
    have : Function.minimalPeriod σ x = Function.minimalPeriod (σ.cycleOf x) x :=
      minimalPeriod_eq_of_isPeriodicPt_iff fun t => by simp [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    rw [this, isCycle_minimalPeriod_eq_card_support hc hx_c]
  rw [hper_eq, Equiv.Perm.cycleType_def]
  exact Multiset.mem_map.mpr ⟨σ.cycleOf x, hcf, rfl⟩

private def centralizerSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {τ | τ * σ = σ * τ}
  mul_mem' {a b} ha hb := by
    change a * b * σ = σ * (a * b)
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  one_mem' := by simp
  inv_mem' {a} ha := by
    change a⁻¹ * σ = σ * a⁻¹
    calc a⁻¹ * σ = a⁻¹ * (σ * a) * a⁻¹ := by simp [mul_assoc]
      _ = a⁻¹ * (a * σ) * a⁻¹ := by rw [ha]
      _ = σ * a⁻¹ := by simp

private instance {n : ℕ} (σ : Equiv.Perm (Fin n)) : DecidablePred (· ∈ centralizerSubgroup σ) :=
  fun τ => inferInstanceAs (Decidable (τ * σ = σ * τ))

private lemma centralizerCard_eq_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ = Fintype.card (centralizerSubgroup σ) := rfl

private lemma centralizerCard_dvd_factorial {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    centralizerCard σ ∣ n.factorial := by
  rw [centralizerCard_eq_card]
  have h := card_subgroup_dvd_card_fintype (centralizerSubgroup σ)
  simpa [Fintype.card_perm, Fintype.card_fin] using h

private lemma minimalPeriod_eq_of_comm {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : τ * σ = σ * τ)
    (x : Fin n) : Function.minimalPeriod σ (τ x) = Function.minimalPeriod σ x := by
  have hiter : ∀ t : ℕ, σ^[t] (τ x) = τ (σ^[t] x) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact (Equiv.Perm.ext_iff.mp h (σ^[t] x)).symm
  have hper : ∀ t : ℕ, Function.IsPeriodicPt σ t (τ x) ↔ Function.IsPeriodicPt σ t x := by
    intro t
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hiter]
    exact τ.injective.eq_iff
  exact minimalPeriod_eq_of_isPeriodicPt_iff hper

private def permRestrictProd {α : Type*} [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (H : Subgroup (Equiv.Perm α)) (hH : ∀ g ∈ H, ∀ x, P (g x) ↔ P x) :
    H →* Equiv.Perm {x // P x} × Equiv.Perm {x // ¬ P x} where
  toFun g :=
    (Equiv.Perm.subtypePerm g.1 (hH g.1 g.2),
     Equiv.Perm.subtypePerm g.1 (fun x => not_congr (hH g.1 g.2 x)))
  map_one' := by ext ⟨x, hx⟩ <;> rfl
  map_mul' a b := by ext ⟨x, hx⟩ <;> rfl

private lemma permRestrictProd_injective {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (H : Subgroup (Equiv.Perm α)) (hH : ∀ g ∈ H, ∀ x, P (g x) ↔ P x) :
    Function.Injective (permRestrictProd P H hH) := by
  intro a b hab
  apply Subtype.ext; apply Equiv.ext; intro x
  by_cases hx : P x
  · exact congrArg (fun p => (p.1 ⟨x, hx⟩).1) hab
  · exact congrArg (fun p => (p.2 ⟨x, hx⟩).1) hab

private lemma zpow_fix_of_fix {α : Type*} (g : Equiv.Perm α) (x : α) (h : g x = x) (t : ℤ) :
    (g ^ t) x = x := by
  have hinv : g⁻¹ x = x := by
    apply g.injective; simp [h]
  induction t using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, h]
  | pred k ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih, hinv]

private lemma centralizerCard_dvd_split {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : 2 ≤ k) :
    ∃ m : ℕ, (k ∈ σ.cycleType → 1 ≤ m) ∧ k * m ≤ n ∧
      centralizerCard σ ∣ (n - k * m).factorial * (k ^ m * m.factorial) := by
  classical
  let P : Fin n → Prop := fun x => Function.minimalPeriod σ x = k
  let S := {x : Fin n // P x}
  let Sc := {x : Fin n // ¬ P x}
  have hσP : ∀ x, P (σ x) ↔ P x := fun x => by
    simp only [P, minimalPeriod_eq_of_comm (rfl : σ * σ = σ * σ) x]
  have hHP : ∀ τ ∈ centralizerSubgroup σ, ∀ x, P (τ x) ↔ P x := fun τ hτ x => by
    simp only [P, minimalPeriod_eq_of_comm hτ x]
  let R : Setoid S := {
    r := fun x y => σ.SameCycle x.1 y.1
    iseqv := ⟨fun x => Equiv.Perm.SameCycle.refl σ x.1,
              fun h => h.symm,
              fun h₁ h₂ => h₁.trans h₂⟩
  }
  let Q := Quotient R
  let m := Fintype.card Q
  have hclass_card : ∀ q : Q, Fintype.card {x : S // Quotient.mk R x = q} = k := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    have hper : Function.minimalPeriod σ x₀.1 = k := x₀.2
    let f : Fin k → {x : S // Quotient.mk R x = Quotient.mk R x₀} := fun j =>
      ⟨⟨σ^[j.1] x₀.1, by
        have : ∀ t, P (σ^[t] x₀.1) := by
          intro t; induction t with
          | zero => exact x₀.2
          | succ t ih => rw [Function.iterate_succ_apply']; exact (hσP _).mpr ih
        exact this j.1⟩,
       Quotient.sound ⟨-(j.1 : ℤ), by simp [zpow_neg, Equiv.Perm.iterate_eq_pow]⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · intro j₁ j₂ h
        have hval : σ^[j₁.1] x₀.1 = σ^[j₂.1] x₀.1 := congrArg (fun u => u.1.1) h
        have h1 : j₁.1 < Function.minimalPeriod σ x₀.1 := by omega
        have h2 : j₂.1 < Function.minimalPeriod σ x₀.1 := by omega
        exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod h1 h2 hval)
      · rintro ⟨x, hx⟩
        have hsc : σ.SameCycle x.1 x₀.1 := Quotient.exact hx
        obtain ⟨z, hz⟩ := hsc.symm
        let j : ℕ := (z % (k : ℤ)).toNat
        have hjlt : j < k := by
          have h1 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (by omega)
          have h2 : z % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos z (by omega)
          omega
        refine ⟨⟨j, hjlt⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        change σ^[j] x₀.1 = x.1
        have hpow_k : (σ ^ (k : ℤ)) x₀.1 = x₀.1 := by
          rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← hper]
          exact Function.iterate_minimalPeriod
        have hz_eq : z = (j : ℤ) + (k : ℤ) * (z / (k : ℤ)) := by
          have h1 : 0 ≤ z % (k : ℤ) := Int.emod_nonneg z (by omega)
          have hj_cast : (j : ℤ) = z % (k : ℤ) := Int.toNat_of_nonneg h1
          rw [hj_cast, add_comm, Int.mul_ediv_add_emod]
        rw [← hz, hz_eq, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
          zpow_fix_of_fix (σ ^ (k : ℤ)) x₀.1 hpow_k (z / (k : ℤ)),
          zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    exact (Fintype.card_of_bijective hf_bij).symm.trans (Fintype.card_fin k)
  have hScard : Fintype.card S = k * m := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk R) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    have hsum : ∀ q : Q, (Finset.univ.filter (fun x : S => Quotient.mk R x = q)).card = k := by
      intro q
      rw [← Fintype.card_subtype]
      exact hclass_card q
    rw [Finset.sum_congr rfl (fun q _ => hsum q), Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hkm_le : k * m ≤ n := by
    rw [← hScard]
    calc Fintype.card S ≤ Fintype.card (Fin n) := Fintype.card_subtype_le P
      _ = n := Fintype.card_fin n
  have hSccard : Fintype.card Sc = n - k * m := by
    have hsum := Fintype.card_subtype_compl P
    rw [Fintype.card_fin, hScard] at hsum
    omega
  have hm_pos : k ∈ σ.cycleType → 1 ≤ m := by
    intro hmem
    obtain ⟨x, hx⟩ := minimalPeriod_eq_of_mem_cycleType hmem
    have hSpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
    rw [hScard] at hSpos
    nlinarith
  refine ⟨m, hm_pos, hkm_le, ?_⟩
  let fstHom : centralizerSubgroup σ →* Equiv.Perm S :=
    (MonoidHom.fst _ _).comp (permRestrictProd P (centralizerSubgroup σ) hHP)
  let H_S : Subgroup (Equiv.Perm S) := fstHom.range
  have hdvd1 : centralizerCard σ ∣ Fintype.card H_S * (n - k * m).factorial := by
    rw [centralizerCard_eq_card]
    let φ : centralizerSubgroup σ →* H_S × Equiv.Perm Sc :=
      MonoidHom.prod fstHom.rangeRestrict
        ((MonoidHom.snd _ _).comp (permRestrictProd P (centralizerSubgroup σ) hHP))
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      apply permRestrictProd_injective P (centralizerSubgroup σ) hHP
      ext1
      · exact congrArg (fun p => p.1.1) hab
      · exact congrArg (fun p => p.2) hab
    have hdvd_range : Fintype.card (centralizerSubgroup σ) ∣ Fintype.card (H_S × Equiv.Perm Sc) := by
      have hcard_eq : Fintype.card (centralizerSubgroup σ) = Fintype.card φ.range :=
        Fintype.card_congr (Equiv.ofInjective φ hφ_inj)
      rw [hcard_eq]
      exact card_subgroup_dvd_card_fintype φ.range
    rw [Fintype.card_prod, Fintype.card_perm, hSccard] at hdvd_range
    exact hdvd_range
  let σ_S : Equiv.Perm S := Equiv.Perm.subtypePerm σ hσP
  have hHS_comm : ∀ g : H_S, g.1 * σ_S = σ_S * g.1 := by
    rintro ⟨g, τ, rfl⟩
    apply Equiv.ext; intro x; apply Subtype.ext
    exact Equiv.Perm.ext_iff.mp τ.2 x.1
  have hσS_zpow : ∀ (x : S) (t : ℤ), ((σ_S ^ t) x).1 = (σ ^ t) x.1 := by
    intro x t
    induction t using Int.induction_on with
    | zero => simp
    | succ a ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact congrArg (fun u => σ u) ih
    | pred a ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact congrArg (fun u => σ⁻¹ u) ih
  have hHS_sameCycle : ∀ g : H_S, ∀ x y : S, R.r x y → R.r (g.1 x) (g.1 y) := by
    intro g x y ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hcz : g.1 * σ_S ^ z = σ_S ^ z * g.1 := Commute.zpow_right (hHS_comm g) z
    have h1 : (g.1 ((σ_S ^ z) x)).1 = ((σ_S ^ z) (g.1 x)).1 :=
      congrArg Subtype.val (Equiv.Perm.ext_iff.mp hcz x)
    have h2 : (σ_S ^ z) x = y := Subtype.ext ((hσS_zpow x z).trans hz)
    rw [h2, hσS_zpow (g.1 x) z] at h1
    exact h1.symm
  let ψ : H_S →* Equiv.Perm Q := {
    toFun := fun g => {
      toFun := Quotient.map' g.1 (fun x y h => hHS_sameCycle g x y h)
      invFun := Quotient.map' g⁻¹.1 (fun x y h => hHS_sameCycle g⁻¹ x y h)
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Quotient.mk R (g⁻¹.1 (g.1 x)) = Quotient.mk R x
        simp
      right_inv := fun q => by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        change Quotient.mk R (g.1 (g⁻¹.1 x)) = Quotient.mk R x
        simp
    }
    map_one' := by
      ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
    map_mul' := fun a b => by
      ext q; obtain ⟨x, rfl⟩ := Quotient.exists_rep q; rfl
  }
  have hcard_HS : Fintype.card H_S = Fintype.card ψ.ker * Fintype.card ψ.range :=
    card_eq_ker_mul_range ψ
  have hdvd_range : Fintype.card ψ.range ∣ m.factorial := by
    have h := card_subgroup_dvd_card_fintype ψ.range
    simpa [Fintype.card_perm, m] using h
  let fiber (q : Q) := {x : S // Quotient.mk R x = q}
  let σ_fib (q : Q) : Equiv.Perm (fiber q) := {
    toFun := fun x => ⟨σ_S x.1, by
      have h1 : Quotient.mk R (σ_S x.1) = Quotient.mk R x.1 :=
        Quotient.sound ⟨-1, by change (σ ^ (-1 : ℤ)) (σ x.1.1) = x.1.1; simp⟩
      exact h1.trans x.2⟩
    invFun := fun x => ⟨σ_S⁻¹ x.1, by
      have h1 : Quotient.mk R (σ_S⁻¹ x.1) = Quotient.mk R x.1 :=
        Quotient.sound ⟨1, by change (σ ^ (1 : ℤ)) (σ⁻¹ x.1.1) = x.1.1; simp⟩
      exact h1.trans x.2⟩
    left_inv := fun x => by apply Subtype.ext; simp
    right_inv := fun x => by apply Subtype.ext; simp
  }
  let C_fib (q : Q) : Subgroup (Equiv.Perm (fiber q)) := {
    carrier := {τ | τ * σ_fib q = σ_fib q * τ}
    mul_mem' := fun {a b} ha hb => by change a * b * _ = _ * (a * b); rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    one_mem' := by simp
    inv_mem' := fun {a} ha => by
      change a⁻¹ * _ = _ * a⁻¹
      calc a⁻¹ * σ_fib q = a⁻¹ * (σ_fib q * a) * a⁻¹ := by simp [mul_assoc]
        _ = a⁻¹ * (a * σ_fib q) * a⁻¹ := by rw [ha]
        _ = σ_fib q * a⁻¹ := by simp
  }
  have hCfib_card : ∀ q : Q, Fintype.card (C_fib q) ∣ k := by
    intro q
    obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep q
    let r₀ : fiber q := ⟨x₀, hx₀⟩
    let ev : C_fib q → fiber q := fun τ => τ.1 r₀
    have hval_fib : ∀ t : ℤ, (((σ_fib q) ^ t) r₀).1.1 = (σ ^ t) r₀.1.1 := by
      intro t
      induction t using Int.induction_on with
      | zero => simp
      | succ a ih =>
        rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, zpow_add, zpow_one, Equiv.Perm.mul_apply]
        exact congrArg (fun u => σ u) ih
      | pred a ih =>
        rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
          zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
        exact congrArg (fun u => σ⁻¹ u) ih
    have hev_inj : Function.Injective ev := by
      intro a b hab
      apply Subtype.ext; apply Equiv.ext; intro x
      have hsc : σ.SameCycle x.1.1 r₀.1.1 := Quotient.exact (x.2.trans r₀.2.symm)
      obtain ⟨z, hz⟩ := hsc.symm
      have hpow_eq : ((σ_fib q) ^ z) r₀ = x := by
        apply Subtype.ext; apply Subtype.ext; rw [hval_fib z, hz]
      have hcomm_z : ∀ (c : C_fib q) (t : ℤ), c.1 (((σ_fib q) ^ t) r₀) = ((σ_fib q) ^ t) (c.1 r₀) := by
        intro c t
        have hcz : c.1 * (σ_fib q) ^ t = (σ_fib q) ^ t * c.1 := Commute.zpow_right c.2 t
        exact Equiv.Perm.ext_iff.mp hcz r₀
      rw [← hpow_eq, hcomm_z a z, hcomm_z b z]
      exact congrArg ((σ_fib q) ^ z) hab
    have hev_surj : Function.Surjective ev := by
      intro y
      have hsc : σ.SameCycle y.1.1 r₀.1.1 := Quotient.exact (y.2.trans r₀.2.symm)
      obtain ⟨z, hz⟩ := hsc.symm
      refine ⟨⟨(σ_fib q) ^ z, ?_⟩, ?_⟩
      · change (σ_fib q) ^ z * σ_fib q = σ_fib q * (σ_fib q) ^ z
        rw [← zpow_add_one, ← zpow_one_add, add_comm]
      · apply Subtype.ext; apply Subtype.ext; rw [hval_fib z, hz]
    have hcard_eq : Fintype.card (C_fib q) = k := by
      rw [Fintype.card_of_bijective ⟨hev_inj, hev_surj⟩, hclass_card q]
    rw [hcard_eq]
  let embedKer : ψ.ker →* (∀ q : Q, C_fib q) := {
    toFun := fun g q => ⟨{
      toFun := fun x => ⟨g.1.1 x.1, by
        have hg : ψ g.1 = 1 := g.2
        have hq := Equiv.Perm.ext_iff.mp hg (Quotient.mk R x.1)
        exact hq.trans x.2⟩
      invFun := fun x => ⟨g.1⁻¹.1 x.1, by
        have hg : ψ g.1⁻¹ = 1 := by rw [map_inv, g.2, inv_one]
        have hq := Equiv.Perm.ext_iff.mp hg (Quotient.mk R x.1)
        exact hq.trans x.2⟩
      left_inv := fun x => by apply Subtype.ext; simp
      right_inv := fun x => by apply Subtype.ext; simp
    }, by
      apply Equiv.ext; intro x; apply Subtype.ext
      exact Equiv.Perm.ext_iff.mp (hHS_comm g.1) x.1⟩
    map_one' := by ext q x; rfl
    map_mul' := fun a b => by ext q x; rfl
  }
  have hembed_inj : Function.Injective embedKer := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
    have h1 := congrArg (fun f => (f (Quotient.mk R x)).1 ⟨x, rfl⟩) hab
    exact congrArg Subtype.val h1
  have hdvd_ker : Fintype.card ψ.ker ∣ k ^ m := by
    have hcard_eq : Fintype.card ψ.ker = Fintype.card embedKer.range :=
      Fintype.card_congr (Equiv.ofInjective embedKer hembed_inj)
    rw [hcard_eq]
    have h1 := card_subgroup_dvd_card_fintype embedKer.range
    rw [Fintype.card_pi] at h1
    have h2 : ∏ q : Q, Fintype.card (C_fib q) ∣ ∏ _q : Q, k :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q _ => hCfib_card q
    simp only [Finset.prod_const, Finset.card_univ] at h2
    exact dvd_trans h1 h2
  have hdvd_HS : Fintype.card H_S ∣ k ^ m * m.factorial := by
    rw [hcard_HS]
    exact mul_dvd_mul hdvd_ker hdvd_range
  calc centralizerCard σ ∣ Fintype.card H_S * (n - k * m).factorial := hdvd1
    _ = (n - k * m).factorial * Fintype.card H_S := mul_comm _ _
    _ ∣ (n - k * m).factorial * (k ^ m * m.factorial) := mul_dvd_mul_left _ hdvd_HS

private lemma conjunct2 (n : ℕ) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hndvd : ¬ centralizerCard σ ∣ (n - 1).factorial) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  have hpos_cent : 0 < centralizerCard σ := by
    rw [centralizerCard_eq_card]; exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hpos_fact : 0 < (n - 1).factorial := Nat.factorial_pos _
  have hex_p : ∃ p : ℕ, p.Prime ∧
      padicValNat p (n - 1).factorial < padicValNat p (centralizerCard σ) := by
    by_contra hall
    push_neg at hall
    apply hndvd
    rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      exact hall p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨p, hp, hlt⟩ := hex_p
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := by
    have hdvd_n : centralizerCard σ ∣ n.factorial := centralizerCard_dvd_factorial σ
    have hle_n : padicValNat p (centralizerCard σ) ≤ padicValNat p n.factorial :=
      padicValNat_le_of_dvd p (Nat.factorial_ne_zero _) hdvd_n
    have hnfact : n.factorial = n * (n - 1).factorial := by
      cases n with | zero => omega | succ n' => simp [Nat.factorial_succ]
    rw [hnfact, padicValNat.mul (by omega) (by omega)] at hle_n
    have hvpos : 1 ≤ padicValNat p n := by omega
    have h1 : p ^ 1 ∣ p ^ padicValNat p n := Nat.pow_dvd_pow p hvpos
    rw [pow_one] at h1
    exact dvd_trans h1 pow_padicValNat_dvd
  have hcyc : ∀ k ∈ σ.cycleType, k = p ∨ (p = 2 ∧ k = 4) := by
    intro k hk
    by_contra hbad
    have hkp : k ≠ p := fun h => hbad (Or.inl h)
    have hk4 : ¬ (p = 2 ∧ k = 4) := fun h => hbad (Or.inr h)
    have hk2 : 2 ≤ k := Equiv.Perm.two_le_of_mem_cycleType hk
    obtain ⟨m, hm_pos, hkm_le, hdvd_split⟩ := centralizerCard_dvd_split σ k hk2
    have hm1 : 1 ≤ m := hm_pos hk
    have hle1 : padicValNat p (centralizerCard σ) ≤
        padicValNat p ((n - k * m).factorial * (k ^ m * m.factorial)) :=
      padicValNat_le_of_dvd p (by positivity) hdvd_split
    rw [padicValNat.mul (Nat.factorial_ne_zero _) (by positivity)] at hle1
    have hle2 : padicValNat p (k ^ m * m.factorial) ≤ padicValNat p (k * m - 1).factorial :=
      padicValNat_pow_mul_factorial_le p hk2 hm1 hkp hk4
    have hbinom : (n - k * m).factorial * (k * m - 1).factorial ∣ (n - 1).factorial := by
      have hsum : (n - k * m) + (k * m - 1) = n - 1 := by
        have : 1 ≤ k * m := by nlinarith
        omega
      have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (n - k * m) (k * m - 1)
      rwa [hsum] at h1
    have hle3 : padicValNat p (n - k * m).factorial + padicValNat p (k * m - 1).factorial ≤
        padicValNat p (n - 1).factorial := by
      rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      exact padicValNat_le_of_dvd p (by omega) hbinom
    omega
  by_cases hall_p : ∀ k ∈ σ.cycleType, k = p
  · exact Or.inl ⟨p, hp, hpn, hall_p⟩
  · push_neg at hall_p
    obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hall_p
    have hp2k4 : p = 2 ∧ k₀ = 4 := (hcyc k₀ hk₀_mem).resolve_left hk₀_ne
    have hp2 : p = 2 := hp2k4.1
    subst hp2
    right
    refine ⟨?_, fun k hk => by
      rcases hcyc k hk with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl⟩
    by_contra h4n
    have hvn : padicValNat 2 n = 1 := by
      have hge : 1 ≤ padicValNat 2 n := by
        rw [← Nat.factorization_def _ Nat.prime_two]
        exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) hpn
      have hle : padicValNat 2 n < 2 := by
        by_contra h
        push_neg at h
        have : 2 ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 2 h) pow_padicValNat_dvd
        exact h4n (by simpa using this)
      omega
    obtain ⟨m, hm_pos, hkm_le, hdvd_split⟩ := centralizerCard_dvd_split σ 4 (by norm_num)
    have hm1 : 1 ≤ m := hm_pos (hp2k4.2 ▸ hk₀_mem)
    have hle1 : padicValNat 2 (centralizerCard σ) ≤
        padicValNat 2 (n - 4 * m).factorial + padicValNat 2 (4 ^ m * m.factorial) := by
      rw [← padicValNat.mul (Nat.factorial_ne_zero _) (by positivity)]
      exact padicValNat_le_of_dvd 2 (by positivity) hdvd_split
    have hle2 := padicValNat_factorial_two_mul_four m hm1
    have hbinom : (n - 4 * m).factorial * (4 * m).factorial ∣ n.factorial := by
      have hsum : (n - 4 * m) + (4 * m) = n := by omega
      have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (n - 4 * m) (4 * m)
      rwa [hsum] at h1
    have hle3 : padicValNat 2 (n - 4 * m).factorial + padicValNat 2 (4 * m).factorial ≤
        padicValNat 2 n.factorial := by
      rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
      exact padicValNat_le_of_dvd 2 (Nat.factorial_ne_zero _) hbinom
    have hnfact : n.factorial = n * (n - 1).factorial := by
      cases n with | zero => omega | succ n' => simp [Nat.factorial_succ]
    rw [hnfact, padicValNat.mul (by omega) (by omega), hvn] at hle3
    omega

-- ============================================================================
-- Section 3: Conjunct 1 — n ∣ cp n
-- ============================================================================

private def autSubgroup {n : ℕ} (f : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | (σ : Fin n → Fin n) ∘ f = f ∘ σ}
  mul_mem' {a b} ha hb := by
    funext x
    simp only [Function.comp_apply, Equiv.Perm.coe_mul]
    have hb' : b (f x) = f (b x) := congrFun hb x
    have ha' : a (f (b x)) = f (a (b x)) := congrFun ha (b x)
    rw [hb', ha']
  one_mem' := rfl
  inv_mem' {a} ha := by
    funext x
    simp only [Function.comp_apply]
    apply a.injective
    have h1 : a (a⁻¹ (f x)) = f x := by simp
    have h2 : a (f (a⁻¹ x)) = f (a (a⁻¹ x)) := congrFun ha (a⁻¹ x)
    have h3 : a (a⁻¹ x) = x := by simp
    rw [h1, h2, h3]

private instance {n : ℕ} (f : Fin n → Fin n) : DecidablePred (· ∈ autSubgroup f) :=
  fun σ => inferInstanceAs (Decidable ((σ : Fin n → Fin n) ∘ f = f ∘ σ))

private lemma autCard_dvd_factorial_pred {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n)
    (hnb : ¬ Function.Bijective f) :
    Fintype.card (autSubgroup f) ∣ (n - 1).factorial := by
  classical
  have hni : ¬ Function.Injective f := fun hi =>
    hnb ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨x, y, hfxy, hxy⟩ := hni
  rw [← Nat.factorization_le_iff_dvd (Fintype.card_ne_zero) (Nat.factorial_ne_zero _)]
  intro p
  by_cases hp : p.Prime
  · haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := autSubgroup f)
    have hP_card : Fintype.card P = p ^ (Nat.factorization (Fintype.card (autSubgroup f)) p) := by
      have h := P.card_eq_multiplicity
      simpa only [Nat.card_eq_fintype_card] using h
    have hP_val : padicValNat p (Fintype.card P) = padicValNat p (Fintype.card (autSubgroup f)) := by
      rw [hP_card, padicValNat.prime_pow, Nat.factorization_def _ hp]
    rw [← hP_val]
    let actP : MulAction P (Fin n) := MulAction.compHom (Fin n) ((autSubgroup f).subtype.comp P.toSubgroup.subtype)
    letI := actP
    let orb (u : Fin n) : Set (Fin n) := MulAction.orbit P u
    have hfeq : ∀ (g : P) (u : Fin n), f (g • u) = g • (f u) := by
      intro g u
      exact (congrFun g.1.2 u).symm
    have hf_orb : ∀ u : Fin n, f '' orb u = orb (f u) := by
      intro u
      ext w
      constructor
      · rintro ⟨v, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, (hfeq g u).symm⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g • u, ⟨g, rfl⟩, hfeq g u⟩
    have hex_u : ∃ u : Fin n, orb u ≠ orb (f u) := by
      by_cases h1 : orb x = orb (f x)
      · by_cases h2 : orb y = orb (f y)
        · have hxy_orb : y ∈ orb x := by rw [h1, hfxy, ← h2]; exact MulAction.mem_orbit_self y
          have hcard_lt : Fintype.card (orb (f x)) < Fintype.card (orb x) := by
            have hsurj : Function.Surjective (fun v : orb x => (⟨f v.1, by
                rw [← hf_orb x]; exact ⟨v.1, v.2, rfl⟩⟩ : orb (f x))) := by
              rintro ⟨w, hw⟩
              rw [← hf_orb x] at hw
              obtain ⟨v, hv, rfl⟩ := hw
              exact ⟨⟨v, hv⟩, rfl⟩
            have hnotinj : ¬ Function.Injective (fun v : orb x => (⟨f v.1, by
                rw [← hf_orb x]; exact ⟨v.1, v.2, rfl⟩⟩ : orb (f x))) := by
              intro hinj
              have := hinj (a₁ := ⟨x, MulAction.mem_orbit_self x⟩) (a₂ := ⟨y, hxy_orb⟩) (by
                apply Subtype.ext; exact hfxy)
              exact hxy (congrArg Subtype.val this)
            have hle := Fintype.card_le_of_surjective _ hsurj
            have hne : Fintype.card (orb (f x)) ≠ Fintype.card (orb x) := fun heq =>
              hnotinj ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, heq.symm⟩).1
            exact lt_of_le_of_ne hle hne
          rw [h1] at hcard_lt
          exact absurd hcard_lt (lt_irrefl _)
        · exact ⟨y, h2⟩
      · exact ⟨x, h1⟩
    obtain ⟨u, hu_ne⟩ := hex_u
    let Ou := orb u
    let Oz := orb (f u)
    have hdisj : Disjoint Ou Oz := by
      refine Set.disjoint_left.mpr fun w hw1 hw2 => hu_ne ?_
      obtain ⟨g₁, hg₁⟩ := hw1
      obtain ⟨g₂, hg₂⟩ := hw2
      dsimp only at hg₁ hg₂
      ext v
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨g * (g₁⁻¹ * g₂), by dsimp only; rw [mul_smul, mul_smul, hg₂, ← hg₁, inv_smul_smul]⟩
      · rintro ⟨g, rfl⟩
        exact ⟨g * (g₂⁻¹ * g₁), by dsimp only; rw [mul_smul, mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩
    have hOu_pow : ∃ e, Fintype.card Ou = p ^ e := by
      have hdvd : Fintype.card Ou ∣ Fintype.card P := by
        have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P u
        exact ⟨_, h.symm⟩
      rw [hP_card] at hdvd
      obtain ⟨e, _, he⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨e, he⟩
    have hOz_pow : ∃ d, Fintype.card Oz = p ^ d := by
      have hdvd : Fintype.card Oz ∣ Fintype.card P := by
        have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group P (f u)
        exact ⟨_, h.symm⟩
      rw [hP_card] at hdvd
      obtain ⟨d, _, hd⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      exact ⟨d, hd⟩
    obtain ⟨e, he⟩ := hOu_pow
    obtain ⟨d, hd⟩ := hOz_pow
    have hf_surj : Function.Surjective (fun v : Ou => (⟨f v.1, by
        change f v.1 ∈ orb (f u); rw [← hf_orb u]; exact ⟨v.1, v.2, rfl⟩⟩ : Oz)) := by
      rintro ⟨w, hw⟩
      change w ∈ orb (f u) at hw
      rw [← hf_orb u] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨⟨v, hv⟩, rfl⟩
    have hdz_le : Fintype.card Oz ≤ Fintype.card Ou := Fintype.card_le_of_surjective _ hf_surj
    have hd_le_e : d ≤ e := by
      rw [he, hd] at hdz_le
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hdz_le
    have hP_pres_Ou : ∀ g : P, ∀ v : Fin n, (v ∉ Ou) ↔ (g • v ∉ Ou) := by
      intro g v
      simp only [not_iff_not]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨g * h, (mul_smul g h u).symm⟩
      · rintro ⟨h, hh⟩; dsimp only at hh; exact ⟨g⁻¹ * h, by dsimp only; rw [mul_smul, hh, inv_smul_smul]⟩
    let φ : P →* Equiv.Perm {v : Fin n // v ∉ Ou} := {
      toFun := fun g => Equiv.Perm.subtypePerm g.1.1 (fun v => (hP_pres_Ou g v).symm)
      map_one' := by ext ⟨v, hv⟩; rfl
      map_mul' := fun a b => by ext ⟨v, hv⟩; rfl
    }
    by_cases hde : d = e
    · have hf_inj : Function.Injective (fun v : Ou => (⟨f v.1, by
          change f v.1 ∈ orb (f u); rw [← hf_orb u]; exact ⟨v.1, v.2, rfl⟩⟩ : Oz)) := by
        have hcard_eq : Fintype.card Ou = Fintype.card Oz := by rw [he, hd, hde]
        exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨hf_surj, hcard_eq⟩).1
      have hφ_inj : Function.Injective φ := by
        intro a b hab
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro v
        by_cases hv : v ∈ Ou
        · have hfv : f v ∈ Oz := by change f v ∈ orb (f u); rw [← hf_orb u]; exact ⟨v, hv, rfl⟩
          have hfv_not : f v ∉ Ou := Set.disjoint_right.mp hdisj hfv
          have heq_fv : (a • (f v)) = (b • (f v)) :=
            congrArg (fun τ => (τ ⟨f v, hfv_not⟩).1) hab
          have heq_f : f (a • v) = f (b • v) := by rw [hfeq a v, hfeq b v, heq_fv]
          have hav : a • v ∈ Ou := by obtain ⟨h, rfl⟩ := hv; exact ⟨a * h, (mul_smul a h u).symm⟩
          have hbv : b • v ∈ Ou := by obtain ⟨h, rfl⟩ := hv; exact ⟨b * h, (mul_smul b h u).symm⟩
          exact congrArg Subtype.val (hf_inj (a₁ := ⟨a • v, hav⟩) (a₂ := ⟨b • v, hbv⟩)
            (Subtype.ext heq_f))
        · exact congrArg (fun τ => (τ ⟨v, hv⟩).1) hab
      have hdvd_P : Fintype.card P ∣ (Fintype.card {v : Fin n // v ∉ Ou}).factorial := by
        have h1 : Fintype.card P = Fintype.card φ.range :=
          Fintype.card_congr (Equiv.ofInjective φ hφ_inj)
        rw [h1]
        have h2 := card_subgroup_dvd_card_fintype φ.range
        simpa [Fintype.card_perm] using h2
      have hcard_compl : Fintype.card {v : Fin n // v ∉ Ou} ≤ n - 1 := by
        have hsum := Fintype.card_subtype_compl (fun v : Fin n => v ∈ Ou)
        have hOu_pos : 1 ≤ Fintype.card Ou := Fintype.card_pos_iff.mpr ⟨⟨u, MulAction.mem_orbit_self u⟩⟩
        rw [Fintype.card_fin] at hsum
        have hOu_eq : Fintype.card {v : Fin n // v ∈ Ou} = Fintype.card Ou := rfl
        rw [hOu_eq] at hsum
        omega
      have hdvd_nm1 : Fintype.card P ∣ (n - 1).factorial :=
        dvd_trans hdvd_P (Nat.factorial_dvd_factorial hcard_compl)
      exact padicValNat_le_of_dvd p (Nat.factorial_ne_zero _) hdvd_nm1
    · have hcard_P : Fintype.card P = Fintype.card φ.ker * Fintype.card φ.range :=
        card_eq_ker_mul_range φ
      have hOz_sub : ∀ v : {v : Fin n // v ∉ Ou}, (v.1 ∈ Oz) → ∀ g ∈ φ.range, (g v).1 ∈ Oz := by
        rintro ⟨v, hv⟩ hvz _ ⟨g, rfl⟩
        obtain ⟨h, hh⟩ := hvz
        dsimp only at hh
        exact ⟨g * h, by dsimp only; rw [mul_smul, hh]; rfl⟩
      have hrange_pres : ∀ g ∈ φ.range, ∀ v : {v : Fin n // v ∉ Ou}, (g v).1 ∈ Oz ↔ v.1 ∈ Oz := by
        intro g hg v
        constructor
        · intro h
          have := hOz_sub (g v) h g⁻¹ (inv_mem hg)
          simpa using this
        · intro h
          exact hOz_sub v h g hg
      have hdvd_range : Fintype.card φ.range ∣ (p ^ d).factorial * (n - p ^ e - p ^ d).factorial := by
        let ψr := permRestrictProd (fun v : {v : Fin n // v ∉ Ou} => v.1 ∈ Oz) φ.range hrange_pres
        have hψr_inj := permRestrictProd_injective (fun v : {v : Fin n // v ∉ Ou} => v.1 ∈ Oz) φ.range hrange_pres
        have h1 : Fintype.card φ.range ∣ Fintype.card (Equiv.Perm {v : {v : Fin n // v ∉ Ou} // v.1 ∈ Oz} ×
            Equiv.Perm {v : {v : Fin n // v ∉ Ou} // v.1 ∉ Oz}) := by
          rw [Fintype.card_congr (Equiv.ofInjective ψr hψr_inj)]
          exact card_subgroup_dvd_card_fintype ψr.range
        rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm] at h1
        have hcard1 : Fintype.card {v : {v : Fin n // v ∉ Ou} // v.1 ∈ Oz} = p ^ d := by
          rw [← hd]
          refine Fintype.card_congr ⟨fun x => ⟨x.1.1, x.2⟩,
            fun x => ⟨⟨x.1, Set.disjoint_right.mp hdisj x.2⟩, x.2⟩,
            fun _ => rfl, fun _ => rfl⟩
        have hcard2 : Fintype.card {v : {v : Fin n // v ∉ Ou} // v.1 ∉ Oz} = n - p ^ e - p ^ d := by
          have hsum1 := Fintype.card_subtype_compl (fun v : Fin n => v ∈ Ou)
          have hsum2 := Fintype.card_subtype_compl (fun v : {v : Fin n // v ∉ Ou} => v.1 ∈ Oz)
          rw [Fintype.card_fin] at hsum1
          have hOu_eq : Fintype.card {v : Fin n // v ∈ Ou} = p ^ e := he
          rw [hOu_eq] at hsum1
          rw [hcard1] at hsum2
          omega
        rw [hcard1, hcard2] at h1
        exact h1
      let fib (w : Oz) := {v : Ou // f v.1 = w.1}
      have hfib_card : ∀ w : Oz, Fintype.card (fib w) = p ^ (e - d) := by
        have hsame : ∀ w₁ w₂ : Oz, Fintype.card (fib w₁) = Fintype.card (fib w₂) := by
          intro w₁ w₂
          obtain ⟨g₁, hg₁⟩ := w₁.2
          obtain ⟨g₂, hg₂⟩ := w₂.2
          let g : P := g₂ * g₁⁻¹
          have hgw : g • w₁.1 = w₂.1 := by
            rw [← hg₁, ← hg₂, mul_smul, inv_smul_smul]
          refine Fintype.card_congr ⟨
            fun v => ⟨⟨g • v.1.1, by obtain ⟨h, hh⟩ := v.1.2; dsimp only at hh; exact ⟨g * h, by dsimp only; rw [mul_smul, hh]⟩⟩,
              by rw [hfeq g v.1.1, v.2, hgw]⟩,
            fun v => ⟨⟨g⁻¹ • v.1.1, by obtain ⟨h, hh⟩ := v.1.2; dsimp only at hh; exact ⟨g⁻¹ * h, by dsimp only; rw [mul_smul, hh]⟩⟩,
              by rw [hfeq g⁻¹ v.1.1, v.2, ← hgw, inv_smul_smul]⟩,
            fun v => by apply Subtype.ext; apply Subtype.ext; simp,
            fun v => by apply Subtype.ext; apply Subtype.ext; simp⟩
        intro w
        have hsum : Fintype.card Ou = ∑ w' : Oz, Fintype.card (fib w') := by
          have h1 := Finset.card_eq_sum_card_fiberwise
            (f := fun v : Ou => (⟨f v.1, by change f v.1 ∈ orb (f u); rw [← hf_orb u]; exact ⟨v.1, v.2, rfl⟩⟩ : Oz))
            (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          simp only [Finset.card_univ] at h1
          rw [h1]
          refine Finset.sum_congr rfl fun w' _ => ?_
          rw [← Fintype.card_subtype]
          refine Fintype.card_congr ⟨fun v => ⟨v.1, congrArg Subtype.val v.2⟩,
            fun v => ⟨v.1, Subtype.ext v.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Finset.sum_congr rfl (fun w' _ => hsame w' w), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, he, hd] at hsum
        have hpow : p ^ e = p ^ d * p ^ (e - d) := by rw [← pow_add, Nat.add_sub_of_le hd_le_e]
        rw [hpow] at hsum
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero d hp.ne_zero)) hsum.symm
      let embedK : φ.ker →* (∀ w : Oz, Equiv.Perm (fib w)) := {
        toFun := fun g w => {
          toFun := fun v => ⟨⟨g.1 • v.1.1, by
            obtain ⟨h, hh⟩ := v.1.2; dsimp only at hh; exact ⟨g.1 * h, by dsimp only; rw [mul_smul, hh]⟩⟩, by
            rw [hfeq g.1 v.1.1, v.2]
            have hw_not : w.1 ∉ Ou := Set.disjoint_right.mp hdisj w.2
            have hg : φ g.1 = 1 := g.2
            exact congrArg (fun τ => (τ ⟨w.1, hw_not⟩).1) hg⟩
          invFun := fun v => ⟨⟨g.1⁻¹ • v.1.1, by
            obtain ⟨h, hh⟩ := v.1.2; dsimp only at hh; exact ⟨g.1⁻¹ * h, by dsimp only; rw [mul_smul, hh]⟩⟩, by
            rw [hfeq g.1⁻¹ v.1.1, v.2]
            have hw_not : w.1 ∉ Ou := Set.disjoint_right.mp hdisj w.2
            have hg : φ g.1⁻¹ = 1 := by rw [map_inv, g.2, inv_one]
            exact congrArg (fun τ => (τ ⟨w.1, hw_not⟩).1) hg⟩
          left_inv := fun v => by apply Subtype.ext; apply Subtype.ext; simp
          right_inv := fun v => by apply Subtype.ext; apply Subtype.ext; simp
        }
        map_one' := by ext w v; rfl
        map_mul' := fun a b => by ext w v; rfl
      }
      have hembedK_inj : Function.Injective embedK := by
        intro a b hab
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro v
        by_cases hv : v ∈ Ou
        · let w : Oz := ⟨f v, by change f v ∈ orb (f u); rw [← hf_orb u]; exact ⟨v, hv, rfl⟩⟩
          exact congrArg (fun F => (F w ⟨⟨v, hv⟩, rfl⟩).1.1) hab
        · have ha : φ a.1 = 1 := a.2
          have hb : φ b.1 = 1 := b.2
          exact (congrArg (fun τ => (τ ⟨v, hv⟩).1) ha).trans (congrArg (fun τ => (τ ⟨v, hv⟩).1) hb).symm
      have hdvd_ker : Fintype.card φ.ker ∣ (p ^ (e - d)).factorial ^ (p ^ d) := by
        have h1 : Fintype.card φ.ker = Fintype.card embedK.range :=
          Fintype.card_congr (Equiv.ofInjective embedK hembedK_inj)
        rw [h1]
        have h2 := card_subgroup_dvd_card_fintype embedK.range
        rw [Fintype.card_pi] at h2
        simp only [Fintype.card_perm, hfib_card, Finset.prod_const, Finset.card_univ, hd] at h2
        exact h2
      have hle_P : padicValNat p (Fintype.card P) ≤
          p ^ d * padicValNat p (p ^ (e - d)).factorial +
          padicValNat p (p ^ d).factorial +
          padicValNat p (n - p ^ e - p ^ d).factorial := by
        rw [hcard_P, padicValNat.mul Fintype.card_ne_zero Fintype.card_ne_zero]
        have hk_le : padicValNat p (Fintype.card φ.ker) ≤
            p ^ d * padicValNat p (p ^ (e - d)).factorial := by
          have := padicValNat_le_of_dvd p (by positivity) hdvd_ker
          rwa [padicValNat.pow _ (p ^ d)] at this
        have hr_le : padicValNat p (Fintype.card φ.range) ≤
            padicValNat p (p ^ d).factorial + padicValNat p (n - p ^ e - p ^ d).factorial := by
          have := padicValNat_le_of_dvd p (by positivity) hdvd_range
          rwa [padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at this
        omega
      rw [padicValNat_factorial_pow_split p hd_le_e] at hle_P
      have hpe_pd : p ^ e + p ^ d ≤ n := by
        have h1 : Fintype.card {v : Fin n // v ∈ Ou ∨ v ∈ Oz} ≤ Fintype.card (Fin n) :=
          Fintype.card_subtype_le _
        rw [Fintype.card_fin] at h1
        have h2 : Fintype.card {v : Fin n // v ∈ Ou ∨ v ∈ Oz} = Fintype.card Ou + Fintype.card Oz := by
          rw [← Fintype.card_sum]
          refine Fintype.card_congr
            ⟨fun x => if h : x.1 ∈ Ou then Sum.inl ⟨x.1, h⟩ else Sum.inr ⟨x.1, x.2.resolve_left h⟩,
             fun s => Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) (fun x => ⟨x.1, Or.inr x.2⟩) s,
             fun x => by by_cases h : x.1 ∈ Ou <;> simp [h],
             fun s => by
               rcases s with x | x
               · simp [x.2]
               · have h : x.1 ∉ Ou := Set.disjoint_right.mp hdisj x.2
                 simp [h]⟩
        rw [h2, he, hd] at h1
        exact h1
      have hpd_pos : 1 ≤ p ^ d := Nat.one_le_pow d p hp.pos
      have hle_rem : n - p ^ e - p ^ d ≤ n - 1 - p ^ e := by omega
      have hle_fact_rem : padicValNat p (n - p ^ e - p ^ d).factorial ≤
          padicValNat p (n - 1 - p ^ e).factorial :=
        padicValNat_le_of_dvd p (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial hle_rem)
      have hbinom : (p ^ e).factorial * (n - 1 - p ^ e).factorial ∣ (n - 1).factorial := by
        have hsum : p ^ e + (n - 1 - p ^ e) = n - 1 := by omega
        have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (p ^ e) (n - 1 - p ^ e)
        rwa [hsum] at h1
      have hle_nm1 : padicValNat p (p ^ e).factorial + padicValNat p (n - 1 - p ^ e).factorial ≤
          padicValNat p (n - 1).factorial := by
        rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
        exact padicValNat_le_of_dvd p (Nat.factorial_ne_zero _) hbinom
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma dvd_commuting_card_of_max_cycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (M : ℕ)
    (hM : 1 ≤ M) (hpow : ∀ y : Fin n, σ^[M] y = y) (x₀ : Fin n)
    (hx₀ : Function.minimalPeriod σ x₀ = M) :
    n ∣ Fintype.card {g : Fin n → Fin n // g ∘ σ = σ ∘ g} := by
  classical
  let O : Set (Fin n) := {x | σ.SameCycle x₀ x}
  have hO_σ : ∀ x : Fin n, x ∈ O ↔ σ x ∈ O := by
    intro x
    constructor
    · rintro ⟨z, hz⟩; exact ⟨z + 1, by rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hz]⟩
    · rintro ⟨z, hz⟩; exact ⟨z - 1, by
        apply σ.injective
        rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
        have : 1 + (z - 1) = z := by ring
        rw [this, hz]⟩
  have hO_ex : ∀ x ∈ O, ∃ j : Fin M, σ^[j.1] x₀ = x := by
    intro x ⟨z, hz⟩
    let j : ℕ := (z % (M : ℤ)).toNat
    have hjlt : j < M := by
      have h1 : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (by omega)
      have h2 : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z (by omega)
      omega
    refine ⟨⟨j, hjlt⟩, ?_⟩
    have hpow_z : (σ ^ (M : ℤ)) x₀ = x₀ := by
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hpow x₀
    have hz_eq : z = (j : ℤ) + (M : ℤ) * (z / (M : ℤ)) := by
      have h1 : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (by omega)
      have hj_cast : (j : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg h1
      rw [hj_cast, add_comm, Int.mul_ediv_add_emod]
    rw [← hz, hz_eq, zpow_add, zpow_mul, Equiv.Perm.mul_apply,
      zpow_fix_of_fix (σ ^ (M : ℤ)) x₀ hpow_z (z / (M : ℤ)),
      zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  have hO_uniq : ∀ {j₁ j₂ : Fin M}, σ^[j₁.1] x₀ = σ^[j₂.1] x₀ → j₁ = j₂ := by
    intro j₁ j₂ h
    have h1 : j₁.1 < Function.minimalPeriod σ x₀ := hx₀ ▸ j₁.2
    have h2 : j₂.1 < Function.minimalPeriod σ x₀ := hx₀ ▸ j₂.2
    exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod h1 h2 h)
  let Rest := {g' : {x : Fin n // x ∉ O} → Fin n //
    ∀ x : {x : Fin n // x ∉ O}, g' ⟨σ x.1, fun h => x.2 ((hO_σ x.1).mpr h)⟩ = σ (g' x)}
  let toPair : {g : Fin n → Fin n // g ∘ σ = σ ∘ g} → Fin n × Rest := fun g =>
    (g.1 x₀, ⟨fun x => g.1 x.1, fun x => congrFun g.2 x.1⟩)
  let ofPair : Fin n × Rest → {g : Fin n → Fin n // g ∘ σ = σ ∘ g} := fun ⟨y, g'⟩ =>
    ⟨fun x => if h : x ∈ O then σ^[(hO_ex x h).choose.1] y else g'.1 ⟨x, h⟩, by
      funext x
      by_cases h : x ∈ O
      · have hσx : σ x ∈ O := (hO_σ x).mp h
        simp only [Function.comp_apply, dif_pos h, dif_pos hσx]
        set j := (hO_ex x h).choose
        set j' := (hO_ex (σ x) hσx).choose
        have hj : σ^[j.1] x₀ = x := (hO_ex x h).choose_spec
        have hj' : σ^[j'.1] x₀ = σ x := (hO_ex (σ x) hσx).choose_spec
        rw [← Function.iterate_succ_apply' σ j.1 y]
        by_cases hjM : j.1 + 1 < M
        · have heq : j' = ⟨j.1 + 1, hjM⟩ := hO_uniq (by rw [hj', Function.iterate_succ_apply', hj])
          rw [heq]
        · have hj_eq : j.1 + 1 = M := by omega
          have heq0 : j' = ⟨0, hM⟩ := hO_uniq (by
            have : σ x = σ^[j.1 + 1] x₀ := by rw [Function.iterate_succ_apply', hj]
            rw [hj', this, hj_eq, hpow x₀]; rfl)
          rw [heq0]
          change y = σ^[j.1 + 1] y
          rw [hj_eq, hpow y]
      · have hσx : σ x ∉ O := fun h' => h ((hO_σ x).mpr h')
        simp only [Function.comp_apply, dif_neg h, dif_neg hσx]
        exact g'.2 ⟨x, h⟩⟩
  have hbij : Function.Bijective toPair := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ofPair, ?_, ?_⟩
    · intro g
      apply Subtype.ext; funext x
      by_cases h : x ∈ O
      · simp only [ofPair, toPair, dif_pos h]
        have hj := (hO_ex x h).choose_spec
        have hiter : ∀ t : ℕ, g.1 (σ^[t] x₀) = σ^[t] (g.1 x₀) := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; exact congrFun g.2 _
        rw [← hiter, hj]
      · simp only [ofPair, toPair, dif_neg h]
    · rintro ⟨y, g'⟩
      ext1
      · change (if h : x₀ ∈ O then σ^[(hO_ex x₀ h).choose.1] y else g'.1 ⟨x₀, h⟩) = y
        have hx0 : x₀ ∈ O := Equiv.Perm.SameCycle.refl σ x₀
        rw [dif_pos hx0]
        have h0 : (hO_ex x₀ hx0).choose = ⟨0, hM⟩ := hO_uniq (hO_ex x₀ hx0).choose_spec
        rw [h0]; rfl
      · apply Subtype.ext; funext ⟨x, hx⟩
        change (if h : x ∈ O then σ^[(hO_ex x h).choose.1] y else g'.1 ⟨x, h⟩) = g'.1 ⟨x, hx⟩
        rw [dif_neg hx]
  have hcard : Fintype.card {g : Fin n → Fin n // g ∘ σ = σ ∘ g} = n * Fintype.card Rest := by
    rw [Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fin]
  exact ⟨Fintype.card Rest, hcard⟩

private lemma conjunct1 (n : ℕ) (hn : 0 < n) : n ∣ cp n := by
  classical
  let conjAct : MulAction (Equiv.Perm (Fin n)) (Fin n → Fin n) := {
    smul := fun τ f x => τ (f (τ⁻¹ x))
    one_smul := fun f => by funext x; rfl
    mul_smul := fun a b f => by funext x; rfl
  }
  let commSet (f : Fin n → Fin n) := {g : Fin n → Fin n // f ∘ g = g ∘ f}
  have hcp_eq : cp n = ∑ f : Fin n → Fin n, Fintype.card (commSet f) := by
    unfold cp
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun fg : {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} => fg.1.1)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      ⟨fun x => ⟨x.1.1.2, by have h := x.1.2; rw [x.2] at h; exact h⟩,
       fun g => ⟨⟨(f, g.1), g.2⟩, rfl⟩,
       fun x => by rcases x with ⟨⟨⟨f', g'⟩, h1⟩, rfl⟩; rfl,
       fun g => rfl⟩
  let R : Setoid (Fin n → Fin n) := @MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → Fin n) _ conjAct
  rw [hcp_eq]
  have hsum_orb : ∑ f : Fin n → Fin n, Fintype.card (commSet f) =
      ∑ q : Quotient R, ∑ f ∈ Finset.univ.filter (fun f => Quotient.mk R f = q),
        Fintype.card (commSet f) := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hsum_orb]
  refine Finset.dvd_sum fun q _ => ?_
  obtain ⟨f, rfl⟩ := Quotient.exists_rep q
  have hcomm_eq : ∀ f', Quotient.mk R f' = Quotient.mk R f →
      Fintype.card (commSet f') = Fintype.card (commSet f) := by
    intro f' hf'
    obtain ⟨τ, rfl⟩ := Quotient.exact hf'
    refine Fintype.card_congr
      ⟨fun g => ⟨fun x => τ⁻¹ (g.1 (τ x)), by
        funext x
        simp only [Function.comp_apply]
        apply τ.injective
        have h1 : τ (τ⁻¹ (g.1 (τ (f x)))) = g.1 (τ (f x)) := by simp
        have h2 : τ (f (τ⁻¹ (g.1 (τ x)))) = g.1 (τ (f (τ⁻¹ (τ x)))) := congrFun g.2 (τ x)
        have h3 : τ⁻¹ (τ x) = x := by simp
        rw [h1, h2, h3]⟩,
       fun g => ⟨fun x => τ (g.1 (τ⁻¹ x)), by
        funext x
        change τ (f (τ⁻¹ (τ (g.1 (τ⁻¹ x))))) = τ (g.1 (τ⁻¹ (τ (f (τ⁻¹ x)))))
        have h1 : τ⁻¹ (τ (g.1 (τ⁻¹ x))) = g.1 (τ⁻¹ x) := by simp
        have h2 : τ⁻¹ (τ (f (τ⁻¹ x))) = f (τ⁻¹ x) := by simp
        rw [h1, h2]
        exact congrArg τ (congrFun g.2 (τ⁻¹ x))⟩,
       fun g => by apply Subtype.ext; funext x; simp,
       fun g => by apply Subtype.ext; funext x; simp⟩
  rw [Finset.sum_congr rfl (fun f' hf' => hcomm_eq f' (Finset.mem_filter.mp hf').2),
    Finset.sum_const, smul_eq_mul]
  have horb_card : (Finset.univ.filter (fun f' => Quotient.mk R f' = Quotient.mk R f)).card *
      Fintype.card (autSubgroup f) = n.factorial := by
    have h1 : (Finset.univ.filter (fun f' => Quotient.mk R f' = Quotient.mk R f)).card =
        Fintype.card (@MulAction.orbit (Equiv.Perm (Fin n)) (Fin n → Fin n) conjAct.toSMul f) := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        ⟨fun x => ⟨x.1, Quotient.exact x.2⟩,
         fun x => ⟨x.1, Quotient.sound x.2⟩,
         fun _ => rfl, fun _ => rfl⟩
    have h2 : Fintype.card (autSubgroup f) =
        Fintype.card (@MulAction.stabilizer (Equiv.Perm (Fin n)) (Fin n → Fin n) _ conjAct f) := by
      refine Fintype.card_congr
        ⟨fun τ => ⟨τ.1, by
            funext x
            change τ.1 (f (τ.1⁻¹ x)) = f x
            have hτ : τ.1 (f (τ.1⁻¹ x)) = f (τ.1 (τ.1⁻¹ x)) := congrFun τ.2 (τ.1⁻¹ x)
            rw [hτ]; simp⟩,
         fun τ => ⟨τ.1, by
            funext x
            simp only [Function.comp_apply]
            have hτ : τ.1 (f (τ.1⁻¹ (τ.1 x))) = f (τ.1 x) := congrFun τ.2 (τ.1 x)
            have hinv : τ.1⁻¹ (τ.1 x) = x := by simp
            rw [hinv] at hτ
            exact hτ⟩,
         fun _ => rfl, fun _ => rfl⟩
    have h3 := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group (Equiv.Perm (Fin n)) (Fin n → Fin n) _ conjAct f _ _ _
    rw [h1, h2]
    convert h3.trans (by rw [Fintype.card_perm, Fintype.card_fin])
  suffices hsuff : Fintype.card (autSubgroup f) ∣ (n - 1).factorial * Fintype.card (commSet f) by
    obtain ⟨k, hk⟩ := hsuff
    refine ⟨k, ?_⟩
    have hpos : 0 < Fintype.card (autSubgroup f) := Fintype.card_pos_iff.mpr ⟨1⟩
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hnfact : n.factorial = n * (n - 1).factorial := by
      cases n with | zero => omega | succ n' => simp [Nat.factorial_succ]
    calc (Finset.univ.filter (fun f' => Quotient.mk R f' = Quotient.mk R f)).card *
          Fintype.card (commSet f) * Fintype.card (autSubgroup f)
        = (Finset.univ.filter (fun f' => Quotient.mk R f' = Quotient.mk R f)).card *
          Fintype.card (autSubgroup f) * Fintype.card (commSet f) := by ring
      _ = n.factorial * Fintype.card (commSet f) := by rw [horb_card]
      _ = n * ((n - 1).factorial * Fintype.card (commSet f)) := by rw [hnfact, mul_assoc]
      _ = n * (Fintype.card (autSubgroup f) * k) := by rw [hk]
      _ = n * k * Fintype.card (autSubgroup f) := by ring
  by_cases hbij : Function.Bijective f
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f hbij
    have haut_eq : Fintype.card (autSubgroup f) = centralizerCard σ := by
      rw [centralizerCard_eq_card]
      refine Fintype.card_congr
        ⟨fun τ => ⟨τ.1, by apply Equiv.ext; intro x; exact congrFun τ.2 x⟩,
         fun τ => ⟨τ.1, by funext x; exact Equiv.Perm.ext_iff.mp τ.2 x⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [haut_eq]
    by_cases hdvd : centralizerCard σ ∣ (n - 1).factorial
    · exact dvd_mul_of_dvd_left hdvd _
    · have hcomm_eq' : Fintype.card (commSet f) =
          Fintype.card {g : Fin n → Fin n // g ∘ σ = σ ∘ g} := by
        refine Fintype.card_congr ⟨fun g => ⟨g.1, g.2.symm⟩, fun g => ⟨g.1, g.2.symm⟩,
          fun _ => rfl, fun _ => rfl⟩
      suffices hndvd_c : n ∣ Fintype.card {g : Fin n → Fin n // g ∘ σ = σ ∘ g} by
        rw [hcomm_eq']
        have h1 := centralizerCard_dvd_factorial σ
        have hnfact : n.factorial = (n - 1).factorial * n := by
          cases n with | zero => omega | succ n' => simp [Nat.factorial_succ, mul_comm]
        rw [hnfact] at h1
        exact dvd_trans h1 (mul_dvd_mul_left _ hndvd_c)
      rcases conjunct2 n hn σ hdvd with ⟨p, hp, hpn, hall⟩ | ⟨h4n, hall⟩
      · by_cases h1 : σ = 1
        · rw [h1]
          exact dvd_commuting_card_of_max_cycle 1 1 le_rfl (fun y => by simp) ⟨0, hn⟩ (by simp)
        · have hne : σ.cycleType ≠ 0 := fun h0 => h1 (Equiv.Perm.cycleType_eq_zero.mp h0)
          obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
          have hkp : k = p := hall k hk
          rw [hkp] at hk
          obtain ⟨x₀, hper0⟩ := minimalPeriod_eq_of_mem_cycleType hk
          have hpow : ∀ y : Fin n, σ^[p] y = y := by
            intro y
            by_cases hfix : σ y = y
            · exact Function.IsFixedPt.iterate hfix p
            · have hpery : Function.minimalPeriod σ y = p := hall _ (minimalPeriod_mem_cycleType hfix)
              rw [← hpery]
              exact Function.iterate_minimalPeriod
          exact dvd_commuting_card_of_max_cycle σ p hp.one_lt.le hpow x₀ hper0
      · by_cases h4 : 4 ∈ σ.cycleType
        · obtain ⟨x₀, hper0⟩ := minimalPeriod_eq_of_mem_cycleType h4
          have hpow : ∀ y : Fin n, σ^[4] y = y := by
            intro y
            by_cases hfix : σ y = y
            · exact Function.IsFixedPt.iterate hfix 4
            · rcases hall _ (minimalPeriod_mem_cycleType hfix) with h2 | h4'
              · have : σ^[2] y = y := h2 ▸ Function.iterate_minimalPeriod
                change σ^[2 + 2] y = y
                rw [Function.iterate_add_apply, this, this]
              · exact h4' ▸ Function.iterate_minimalPeriod
          exact dvd_commuting_card_of_max_cycle σ 4 (by norm_num) hpow x₀ hper0
        · by_cases h2 : 2 ∈ σ.cycleType
          · obtain ⟨x₀, hper0⟩ := minimalPeriod_eq_of_mem_cycleType h2
            have hpow : ∀ y : Fin n, σ^[2] y = y := by
              intro y
              by_cases hfix : σ y = y
              · exact Function.IsFixedPt.iterate hfix 2
              · have hmem := minimalPeriod_mem_cycleType hfix
                have hpery : Function.minimalPeriod σ y = 2 :=
                  (hall _ hmem).resolve_right (fun h4' => h4 (h4' ▸ hmem))
                exact hpery ▸ Function.iterate_minimalPeriod
            exact dvd_commuting_card_of_max_cycle σ 2 (by norm_num) hpow x₀ hper0
          · have h1 : σ = 1 := by
              apply Equiv.Perm.cycleType_eq_zero.mp
              by_contra hne
              obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hne
              rcases hall k hk with rfl | rfl
              · exact h2 hk
              · exact h4 hk
            rw [h1]
            exact dvd_commuting_card_of_max_cycle 1 1 le_rfl (fun y => by simp) ⟨0, hn⟩ (by simp)
  · exact dvd_mul_of_dvd_left (autCard_dvd_factorial_pred hn f hbij) _

end OMA.P_mo_42084

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨OMA.P_mo_42084.conjunct1, OMA.P_mo_42084.conjunct2⟩
