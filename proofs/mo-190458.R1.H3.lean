import OMAReductions.R_mo_190458_R1

namespace OMA.Proof_mo_190458_R1_H3

noncomputable section

open OMA.S_mo_190458 OMA.R_mo_190458_R1 Filter
open scoped Topology

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1x : 0 < 1 - x := by linarith
  have h_le : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1x]
    nlinarith
  have hexp : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have h1 : x / (1 - x) + 1 = 1 / (1 - x) := by
      field_simp
      ring
    calc 1 / (1 - x) = x / (1 - x) + 1 := h1.symm
      _ ≤ Real.exp (x / (1 - x)) := Real.add_one_le_exp (x / (1 - x))
      _ ≤ Real.exp (2 * x) := Real.exp_le_exp.mpr h_le
  have hinv : (Real.exp (2 * x))⁻¹ ≤ (1 / (1 - x))⁻¹ :=
    inv_anti₀ (one_div_pos.mpr h1x) hexp
  simpa [Real.exp_neg, one_div, inv_inv] using hinv

private lemma prob_pos (j : ℕ) : 0 < prob j := by
  unfold prob
  positivity

private lemma prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  calc (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _

private lemma prob_lt_one (j : ℕ) : prob j < 1 :=
  lt_of_le_of_lt (prob_le_half j) (by norm_num)

private lemma mode_le (n j : ℕ) : mode n j ≤ n := by
  unfold mode
  have h2 : 2 ≤ 2 ^ (j + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdiv : (n + 1) / 2 ^ (j + 1) ≤ (n + 1) / 2 := Nat.div_le_div_left h2 (by omega)
  omega

private lemma sum_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), binMass n p m = 1 := by
  have h := add_pow p (1 - p) n
  have hp : p + (1 - p) = 1 := by ring
  rw [hp, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold binMass
  ring

private lemma binMass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    0 ≤ binMass n p m := by
  unfold binMass
  have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma binMass_pos {n k : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hkn : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have h1 : 0 < 1 - p := sub_pos.mpr hp1
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  positivity

private lemma binMass_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    binMass n p m ≤ 1 := by
  by_cases hm : m ≤ n
  · calc binMass n p m ≤ ∑ i ∈ Finset.range (n + 1), binMass n p i :=
          Finset.single_le_sum (fun i _ => binMass_nonneg hp0 hp1 i)
            (Finset.mem_range.mpr (by omega))
      _ = 1 := sum_binMass n p
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    norm_num

private lemma binMass_mode_pos (n j : ℕ) : 0 < binMass n (prob j) (mode n j) :=
  binMass_pos (prob_pos j) (prob_lt_one j) (mode_le n j)

private lemma binMass_mode_le_one (n j : ℕ) : binMass n (prob j) (mode n j) ≤ 1 :=
  binMass_le_one (le_of_lt (prob_pos j)) (le_of_lt (prob_lt_one j)) (mode n j)

private lemma cylinder_mode_pos (n d : ℕ) : 0 < cylinder n prob (mode n) d := by
  unfold cylinder
  exact Finset.prod_pos fun j _ => binMass_mode_pos n j

private lemma cylinder_mode_antitone (n : ℕ) :
    Antitone (fun d => cylinder n prob (mode n) d) := by
  intro a b hab
  dsimp only
  unfold cylinder
  have hsub : Finset.range a ⊆ Finset.range b := Finset.range_mono hab
  rw [← Finset.prod_sdiff hsub]
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range a, binMass n (prob j) (mode n j) :=
    Finset.prod_nonneg fun j _ => le_of_lt (binMass_mode_pos n j)
  have hsdiff_le : ∏ j ∈ Finset.range b \ Finset.range a, binMass n (prob j) (mode n j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => le_of_lt (binMass_mode_pos n j))
      (fun j _ => binMass_mode_le_one n j)
  calc (∏ j ∈ Finset.range b \ Finset.range a, binMass n (prob j) (mode n j)) *
        (∏ j ∈ Finset.range a, binMass n (prob j) (mode n j))
      ≤ 1 * (∏ j ∈ Finset.range a, binMass n (prob j) (mode n j)) :=
          mul_le_mul_of_nonneg_right hsdiff_le hprod_nonneg
    _ = ∏ j ∈ Finset.range a, binMass n (prob j) (mode n j) := one_mul _

private def J (n : ℕ) : ℕ := Nat.log 2 (n + 1)

private lemma sum_prob_Ico (a b : ℕ) (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, prob j = (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      unfold prob
      ring

private lemma cylinder_tail_lower (n d : ℕ) :
    cylinder n prob (mode n) (J n) * Real.exp (-4) ≤ cylinder n prob (mode n) d := by
  by_cases hd : d ≤ J n
  · have h1 : cylinder n prob (mode n) (J n) ≤ cylinder n prob (mode n) d :=
      cylinder_mode_antitone n hd
    have h2 : cylinder n prob (mode n) (J n) * Real.exp (-4) ≤ cylinder n prob (mode n) (J n) := by
      have hexp : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      have hc : 0 ≤ cylinder n prob (mode n) (J n) := le_of_lt (cylinder_mode_pos n (J n))
      simpa using mul_le_mul_of_nonneg_left hexp hc
    exact le_trans h2 h1
  · have hJd : J n ≤ d := by omega
    unfold cylinder
    have hsplit : Finset.range d = Finset.range (J n) ∪ Finset.Ico (J n) d := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (J n)) (Finset.Ico (J n) d) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have htail : Real.exp (-4) ≤ ∏ j ∈ Finset.Ico (J n) d, binMass n (prob j) (mode n j) := by
      have hfactor : ∀ j ∈ Finset.Ico (J n) d,
          Real.exp (-2 * (n : ℝ) * prob j) ≤ binMass n (prob j) (mode n j) := by
        intro j hj
        have hjJ : J n ≤ j := (Finset.mem_Ico.mp hj).1
        have hlt : n + 1 < 2 ^ (j + 1) := by
          have h1 : n + 1 < 2 ^ (J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
          have h2 : 2 ^ (J n + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hmode0 : mode n j = 0 := by
          unfold mode
          exact Nat.div_eq_of_lt hlt
        rw [hmode0]
        unfold binMass
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have h1 : Real.exp (-2 * prob j) ≤ 1 - prob j :=
          exp_neg_two_mul_le_one_sub (le_of_lt (prob_pos j)) (prob_le_half j)
        have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 n
        rw [← Real.exp_nat_mul] at hpow
        have heq : (n : ℝ) * (-2 * prob j) = -2 * (n : ℝ) * prob j := by ring
        rwa [heq] at hpow
      have hprod : ∏ j ∈ Finset.Ico (J n) d, Real.exp (-2 * (n : ℝ) * prob j) ≤
          ∏ j ∈ Finset.Ico (J n) d, binMass n (prob j) (mode n j) :=
        Finset.prod_le_prod (fun j _ => le_of_lt (Real.exp_pos _)) hfactor
      rw [← Real.exp_sum] at hprod
      refine le_trans ?_ hprod
      rw [Real.exp_le_exp]
      have hsum : ∑ j ∈ Finset.Ico (J n) d, (-2 * (n : ℝ) * prob j) =
          -2 * (n : ℝ) * ∑ j ∈ Finset.Ico (J n) d, prob j := by
        rw [Finset.mul_sum]
      rw [hsum, sum_prob_Ico (J n) d hJd]
      have hsub : (1 / 2 : ℝ) ^ (J n) - (1 / 2 : ℝ) ^ d ≤ (1 / 2 : ℝ) ^ (J n) := by
        have : 0 ≤ (1 / 2 : ℝ) ^ d := by positivity
        linarith
      have hn_lt : (n : ℝ) < 2 * (2 : ℝ) ^ (J n) := by
        have h1 : n + 1 < 2 ^ (J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
        have h2 : (n : ℝ) + 1 < (2 : ℝ) ^ (J n + 1) := by exact_mod_cast h1
        rw [pow_succ'] at h2
        linarith
      have hn_half : (n : ℝ) * (1 / 2 : ℝ) ^ (J n) ≤ 2 := by
        have hp : (0 : ℝ) < (2 : ℝ) ^ (J n) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hp]
        linarith
      nlinarith
    have hc : 0 ≤ ∏ j ∈ Finset.range (J n), binMass n (prob j) (mode n j) :=
      Finset.prod_nonneg fun j _ => le_of_lt (binMass_mode_pos n j)
    exact mul_le_mul_of_nonneg_left htail hc

private lemma modalMass_pos (n : ℕ) : 0 < modalMass n := by
  unfold modalMass pointMass
  have hle : cylinder n prob (mode n) (J n) * Real.exp (-4) ≤
      ⨅ d : ℕ, cylinder n prob (mode n) d :=
    le_ciInf (cylinder_tail_lower n)
  have hpos : 0 < cylinder n prob (mode n) (J n) * Real.exp (-4) :=
    mul_pos (cylinder_mode_pos n (J n)) (Real.exp_pos _)
  exact lt_of_lt_of_le hpos hle

private lemma log_modalMass_bounds (n : ℕ) :
    -4 ≤ Real.log (modalMass n) - ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) ∧
    Real.log (modalMass n) - ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) ≤ 0 := by
  have hlo : cylinder n prob (mode n) (J n) * Real.exp (-4) ≤ modalMass n :=
    le_ciInf (cylinder_tail_lower n)
  have hhi : modalMass n ≤ cylinder n prob (mode n) (J n) := by
    unfold modalMass pointMass
    refine ciInf_le ⟨0, ?_⟩ (J n)
    rintro _ ⟨d, rfl⟩
    exact le_of_lt (cylinder_mode_pos n d)
  have hm_pos : 0 < modalMass n := modalMass_pos n
  have hc_pos : 0 < cylinder n prob (mode n) (J n) := cylinder_mode_pos n (J n)
  have hlog_cyl : Real.log (cylinder n prob (mode n) (J n)) =
      ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) := by
    unfold cylinder
    exact Real.log_prod fun j _ => ne_of_gt (binMass_mode_pos n j)
  rw [← hlog_cyl]
  have h1 : Real.log (cylinder n prob (mode n) (J n) * Real.exp (-4)) ≤ Real.log (modalMass n) :=
    Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hlo
  rw [Real.log_mul (ne_of_gt hc_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at h1
  have h2 : Real.log (modalMass n) ≤ Real.log (cylinder n prob (mode n) (J n)) :=
    Real.log_le_log hm_pos hhi
  constructor <;> linarith

private lemma mode_eq_floor (n j : ℕ) :
    mode n j = Nat.floor (((n : ℝ) + 1) * prob j) := by
  unfold mode prob
  have hb : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hcast : ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (j + 1) = ((n : ℝ) + 1) / (2 : ℝ) ^ (j + 1) := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [hcast]
  symm
  rw [Nat.floor_eq_iff (div_nonneg (by positivity) (le_of_lt hb))]
  constructor
  · rw [le_div_iff₀ hb]
    have hdiv : (n + 1) / 2 ^ (j + 1) * 2 ^ (j + 1) ≤ n + 1 := Nat.div_mul_le_self _ _
    have hcast2 : (((n + 1) / 2 ^ (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) ≤ (n : ℝ) + 1 := by
      exact_mod_cast hdiv
    exact hcast2
  · rw [div_lt_iff₀ hb]
    have hdiv : n + 1 < ((n + 1) / 2 ^ (j + 1) + 1) * 2 ^ (j + 1) := by
      have hrem := Nat.div_add_mod (n + 1) (2 ^ (j + 1))
      have hmod : (n + 1) % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (by positivity)
      nlinarith
    have hcast2 : (n : ℝ) + 1 < ((((n + 1) / 2 ^ (j + 1) : ℕ) : ℝ) + 1) * (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast hdiv
    exact hcast2

private lemma binMass_step_eq {n m : ℕ} (hm : m < n) (p : ℝ) :
    ((m : ℝ) + 1) * (1 - p) * binMass n p (m + 1) = ((n : ℝ) - m) * p * binMass n p m := by
  unfold binMass
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hc : (n.choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n.choose m : ℝ) * ((n : ℝ) - m) := by
    have hnat : n.choose (m + 1) * (m + 1) = n.choose m * (n - m) := Nat.choose_succ_right_eq n m
    have hcast : ((n.choose (m + 1) * (m + 1) : ℕ) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (le_of_lt hm)] at hcast
    exact hcast
  rw [hsub, pow_succ p m, pow_succ (1 - p) (n - (m + 1))]
  calc ((m : ℝ) + 1) * (1 - p) * (p ^ m * p * (1 - p) ^ (n - (m + 1)) * (n.choose (m + 1) : ℝ))
      = p ^ m * p * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * ((n.choose (m + 1) : ℝ) * ((m : ℝ) + 1)) := by ring
    _ = p ^ m * p * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * ((n.choose m : ℝ) * ((n : ℝ) - m)) := by rw [hc]
    _ = ((n : ℝ) - m) * p * (p ^ m * ((1 - p) ^ (n - (m + 1)) * (1 - p)) * (n.choose m : ℝ)) := by ring

private lemma binMass_le_mode {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    let k := Nat.floor (((n : ℝ) + 1) * p)
    k ≤ n ∧ ∀ m ≤ n, binMass n p m ≤ binMass n p k := by
  intro k
  have hk_le_real : (k : ℝ) ≤ ((n : ℝ) + 1) * p :=
    Nat.floor_le (mul_nonneg (by positivity) (le_of_lt hp0))
  have hk_lt_real : ((n : ℝ) + 1) * p < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hkn : k ≤ n := by
    have : (k : ℝ) < (n : ℝ) + 1 := by nlinarith
    have : k < n + 1 := by exact_mod_cast this
    omega
  have hp1' : p ≤ 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hleft : ∀ b ≤ k, ∀ a ≤ b, binMass n p a ≤ binMass n p b := by
    intro b hbk
    induction b with
    | zero =>
        intro a ha
        have : a = 0 := by omega
        subst this
        exact le_rfl
    | succ b ih =>
        intro a ha
        by_cases hab : a = b + 1
        · subst hab; exact le_rfl
        · have hab' : a ≤ b := by omega
          have h1 : binMass n p a ≤ binMass n p b := ih (by omega) a hab'
          have h2 : binMass n p b ≤ binMass n p (b + 1) := by
            have hbn : b < n := by omega
            have heq := binMass_step_eq hbn p
            have hpos : 0 < ((b : ℝ) + 1) * (1 - p) := by positivity
            have hnonneg : 0 ≤ binMass n p b := binMass_nonneg (le_of_lt hp0) hp1' b
            have hcmp : ((b : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - b) * p := by
              have hb1 : (b : ℝ) + 1 ≤ k := by exact_mod_cast hbk
              nlinarith
            nlinarith
          exact le_trans h1 h2
  have hright : ∀ m ≤ n, k ≤ m → binMass n p m ≤ binMass n p k := by
    intro m hmn hkm
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hkm ih =>
        have hmn' : m < n := by omega
        have heq := binMass_step_eq hmn' p
        have hpos : 0 < ((m : ℝ) + 1) * (1 - p) := by positivity
        have hnonneg : 0 ≤ binMass n p m := binMass_nonneg (le_of_lt hp0) hp1' m
        have hcmp : ((n : ℝ) - m) * p ≤ ((m : ℝ) + 1) * (1 - p) := by
          have hmk : (k : ℝ) ≤ m := by exact_mod_cast hkm
          nlinarith
        have hstep : binMass n p (m + 1) ≤ binMass n p m := by nlinarith
        exact le_trans hstep (ih (by omega))
  refine ⟨hkn, fun m hmn => ?_⟩
  by_cases hmk : m ≤ k
  · exact hleft k le_rfl m hmk
  · exact hright m hmn (by omega)

private lemma succ_mul_choose (n m : ℕ) :
    (n + 1).choose (m + 1) * (m + 1) = (n + 1) * n.choose m := by
  induction n generalizing m with
  | zero =>
      cases m with
      | zero => simp
      | succ m =>
          rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          simp
  | succ n ih =>
      cases m with
      | zero => simp
      | succ m =>
          rw [Nat.choose_succ_succ (n + 1) (m + 1)]
          have h1 := ih m
          have h2 := ih (m + 1)
          have h3 : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
            Nat.choose_succ_succ n m
          calc ((n + 1).choose (m + 1) + (n + 1).choose (m + 2)) * (m + 2)
              = (n + 1).choose (m + 1) * (m + 1) + (n + 1).choose (m + 1) +
                  (n + 1).choose (m + 2) * (m + 2) := by ring
            _ = (n + 1) * n.choose m + (n.choose m + n.choose (m + 1)) +
                  (n + 1) * n.choose (m + 1) := by rw [h1, h2, ← h3]
            _ = (n + 2) * (n.choose m + n.choose (m + 1)) := by ring
            _ = (n + 2) * (n + 1).choose (m + 1) := by rw [← h3]

private lemma sum_mul_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * binMass n p m = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          ((m + 1 : ℕ) : ℝ) * binMass (n + 1) p (m + 1) = (n + 1 : ℝ) * p * binMass n p m := by
        intro m _
        unfold binMass
        have hsub : n + 1 - (m + 1) = n - m := by omega
        have hc : ((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1) = (n + 1 : ℝ) * (n.choose m : ℝ) := by
          exact_mod_cast succ_mul_choose n m
        rw [hsub, pow_succ p m]
        push_cast
        calc ((m : ℝ) + 1) * (p ^ m * p * (1 - p) ^ (n - m) * ((n + 1).choose (m + 1) : ℝ))
            = p ^ m * p * (1 - p) ^ (n - m) * (((n + 1).choose (m + 1) : ℝ) * ((m : ℝ) + 1)) := by ring
          _ = p ^ m * p * (1 - p) ^ (n - m) * ((n + 1 : ℝ) * (n.choose m : ℝ)) := by rw [hc]
          _ = (n + 1 : ℝ) * p * (p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binMass n p, mul_one]
      push_cast
      ring

private lemma sum_mul_pred_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℝ) * ((m : ℝ) - 1) * binMass n p m =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  match n with
  | 0 => simp
  | 1 => simp [Finset.sum_range_succ]
  | n + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ m ∈ Finset.range (n + 1),
          ((m + 1 + 1 : ℕ) : ℝ) * (((m + 1 + 1 : ℕ) : ℝ) - 1) * binMass (n + 2) p (m + 1 + 1) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 * binMass n p m := by
        intro m _
        unfold binMass
        have hsub : n + 2 - (m + 1 + 1) = n - m := by omega
        have hc : ((n + 2).choose (m + 2) : ℝ) * (((m : ℝ) + 2) * ((m : ℝ) + 1)) =
            ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.choose m : ℝ) := by
          have h1 := succ_mul_choose n m
          have h2 := succ_mul_choose (n + 1) (m + 1)
          have hnat : (n + 2).choose (m + 2) * ((m + 2) * (m + 1)) =
              (n + 2) * (n + 1) * n.choose m := by
            calc (n + 2).choose (m + 2) * ((m + 2) * (m + 1))
                = ((n + 2).choose (m + 2) * (m + 2)) * (m + 1) := by ring
              _ = ((n + 2) * (n + 1).choose (m + 1)) * (m + 1) := by rw [h2]
              _ = (n + 2) * ((n + 1).choose (m + 1) * (m + 1)) := by ring
              _ = (n + 2) * ((n + 1) * n.choose m) := by rw [h1]
              _ = (n + 2) * (n + 1) * n.choose m := by ring
          exact_mod_cast hnat
        rw [hsub]
        have hp2 : p ^ (m + 1 + 1) = p ^ m * p ^ 2 := by ring
        rw [hp2]
        push_cast
        have hm1 : ((m : ℝ) + 1 + 1) * (((m : ℝ) + 1 + 1) - 1) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by ring
        calc ((m : ℝ) + 1 + 1) * (((m : ℝ) + 1 + 1) - 1) *
              (p ^ m * p ^ 2 * (1 - p) ^ (n - m) * ((n + 2).choose (m + 1 + 1) : ℝ))
            = p ^ m * p ^ 2 * (1 - p) ^ (n - m) *
                (((n + 2).choose (m + 2) : ℝ) * (((m : ℝ) + 2) * ((m : ℝ) + 1))) := by
                  rw [hm1]; ring
          _ = p ^ m * p ^ 2 * (1 - p) ^ (n - m) * (((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.choose m : ℝ)) := by
                rw [hc]
          _ = ((n : ℝ) + 2) * ((n : ℝ) + 1) * p ^ 2 * (p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ)) := by
                ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binMass n p, mul_one]
      push_cast
      ring

private lemma variance_binMass (n : ℕ) (p : ℝ) :
    ∑ m ∈ Finset.range (n + 1), ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
      (n : ℝ) * p * (1 - p) := by
  have hexpand : ∀ m ∈ Finset.range (n + 1),
      ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m =
        (m : ℝ) * ((m : ℝ) - 1) * binMass n p m +
        (1 - 2 * (n : ℝ) * p) * ((m : ℝ) * binMass n p m) +
        ((n : ℝ) * p) ^ 2 * binMass n p m := by
    intro m _
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_mul_pred_binMass, sum_mul_binMass, sum_binMass]
  ring

private lemma binMass_mode_lower {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (3 / 4 : ℝ) / (4 * Real.sqrt ((n : ℝ) * p) + 2) ≤
      binMass n p (Nat.floor (((n : ℝ) + 1) * p)) := by
  set k := Nat.floor (((n : ℝ) + 1) * p)
  have ⟨_, hmode⟩ := binMass_le_mode hn hp0 hp1
  set R : ℝ := 2 * Real.sqrt ((n : ℝ) * p)
  have hnp_pos : 0 < (n : ℝ) * p := mul_pos (Nat.cast_pos.mpr hn) hp0
  have hR_pos : 0 < R := mul_pos (by norm_num) (Real.sqrt_pos.mpr hnp_pos)
  have hR_sq : R ^ 2 = 4 * ((n : ℝ) * p) := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hnp_pos)]
    norm_num
  set S : Finset ℕ := Finset.range (n + 1)
  set S_in : Finset ℕ := S.filter (fun m : ℕ => |(m : ℝ) - (n : ℝ) * p| ≤ R)
  set S_out : Finset ℕ := S.filter (fun m : ℕ => ¬ (|(m : ℝ) - (n : ℝ) * p| ≤ R))
  have hp1' : p ≤ 1 := by linarith
  have hsum_split : ∑ m ∈ S_in, binMass n p m + ∑ m ∈ S_out, binMass n p m = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact sum_binMass n p
  have hout_le : ∑ m ∈ S_out, binMass n p m ≤ 1 / 4 := by
    have h1 : R ^ 2 * ∑ m ∈ S_out, binMass n p m ≤
        ∑ m ∈ S_out, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hgt : R < |(m : ℝ) - (n : ℝ) * p| := by
        have := (Finset.mem_filter.mp hm).2
        linarith
      have hsq : R ^ 2 ≤ ((m : ℝ) - (n : ℝ) * p) ^ 2 := by
        rw [← sq_abs ((m : ℝ) - (n : ℝ) * p)]
        exact pow_le_pow_left₀ (le_of_lt hR_pos) (le_of_lt hgt) 2
      exact mul_le_mul_of_nonneg_right hsq (binMass_nonneg (le_of_lt hp0) hp1' m)
    have h2 : ∑ m ∈ S_out, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m ≤
        ∑ m ∈ S, ((m : ℝ) - (n : ℝ) * p) ^ 2 * binMass n p m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
      exact mul_nonneg (sq_nonneg _) (binMass_nonneg (le_of_lt hp0) hp1' m)
    rw [variance_binMass] at h2
    have h3 : (n : ℝ) * p * (1 - p) ≤ R ^ 2 / 4 := by
      rw [hR_sq]
      nlinarith
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    have h4 : R ^ 2 * ∑ m ∈ S_out, binMass n p m ≤ R ^ 2 * (1 / 4) := by linarith
    exact le_of_mul_le_mul_left h4 hR2_pos
  have hin_ge : 3 / 4 ≤ ∑ m ∈ S_in, binMass n p m := by linarith
  have hin_le : ∑ m ∈ S_in, binMass n p m ≤ (S_in.card : ℝ) * binMass n p k := by
    calc ∑ m ∈ S_in, binMass n p m ≤ ∑ _m ∈ S_in, binMass n p k := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
          exact hmode m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmS))
      _ = (S_in.card : ℝ) * binMass n p k := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (S_in.card : ℝ) ≤ 2 * R + 2 := by
    set a : ℕ := Nat.floor ((n : ℝ) * p - R)
    set b : ℕ := Nat.floor ((n : ℝ) * p + R)
    have hsub : S_in ⊆ Finset.Ico a (b + 1) := by
      intro m hm
      have habs : |(m : ℝ) - (n : ℝ) * p| ≤ R := (Finset.mem_filter.mp hm).2
      have hbounds := abs_le.mp habs
      have ha : a ≤ m := by
        by_cases hneg : (n : ℝ) * p - R ≤ 0
        · have : a = 0 := Nat.floor_of_nonpos hneg
          omega
        · have hpos : 0 ≤ (n : ℝ) * p - R := by linarith
          have hle : (a : ℝ) ≤ (n : ℝ) * p - R := Nat.floor_le hpos
          have hcast : (a : ℝ) ≤ m := by linarith
          exact_mod_cast hcast
      have hb : m < b + 1 := by
        have hlt : (n : ℝ) * p + R < (b : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcast : (m : ℝ) < (b : ℝ) + 1 := by linarith
        exact_mod_cast hcast
      exact Finset.mem_Ico.mpr ⟨ha, hb⟩
    have hcard : S_in.card ≤ b + 1 - a := by
      calc S_in.card ≤ (Finset.Ico a (b + 1)).card := Finset.card_le_card hsub
        _ = b + 1 - a := Nat.card_Ico a (b + 1)
    have hcast_card : (S_in.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
    refine le_trans hcast_card ?_
    by_cases hab : b + 1 < a
    · rw [Nat.sub_eq_zero_of_le (le_of_lt hab), Nat.cast_zero]
      linarith
    · have hab' : a ≤ b + 1 := Nat.not_lt.mp hab
      rw [Nat.cast_sub hab', Nat.cast_add, Nat.cast_one]
      have hb_le : (b : ℝ) ≤ (n : ℝ) * p + R := Nat.floor_le (by linarith)
      by_cases hneg : (n : ℝ) * p - R ≤ 0
      · have ha0 : a = 0 := Nat.floor_of_nonpos hneg
        rw [ha0, Nat.cast_zero]
        linarith
      · have ha_gt : (n : ℝ) * p - R < (a : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
  have hM_nonneg : 0 ≤ binMass n p k := binMass_nonneg (le_of_lt hp0) hp1' k
  have hden_pos : 0 < 4 * Real.sqrt ((n : ℝ) * p) + 2 := by positivity
  have hmul : 3 / 4 ≤ (4 * Real.sqrt ((n : ℝ) * p) + 2) * binMass n p k := by
    have h2R : 2 * R + 2 = 4 * Real.sqrt ((n : ℝ) * p) + 2 := by dsimp [R]; ring
    calc 3 / 4 ≤ (S_in.card : ℝ) * binMass n p k := le_trans hin_ge hin_le
      _ ≤ (2 * R + 2) * binMass n p k := mul_le_mul_of_nonneg_right hcard_le hM_nonneg
      _ = (4 * Real.sqrt ((n : ℝ) * p) + 2) * binMass n p k := by rw [h2R]
  rw [div_le_iff₀ hden_pos]
  linarith

private lemma binMass_mode_upper {n : ℕ} {p : ℝ} (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hnp : 32 ≤ (n : ℝ) * p) :
    binMass n p (Nat.floor (((n : ℝ) + 1) * p)) ≤ 20 / Real.sqrt ((n : ℝ) * p) := by
  set k := Nat.floor (((n : ℝ) + 1) * p)
  set M := binMass n p k
  have hk_le_real : (k : ℝ) ≤ ((n : ℝ) + 1) * p :=
    Nat.floor_le (mul_nonneg (by positivity) (le_of_lt hp0))
  have hk_lt_real : ((n : ℝ) + 1) * p < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk_ge_16 : 16 ≤ k := by
    have h1 : (32 : ℝ) < (k : ℝ) + 1 := by nlinarith
    have h2 : (31 : ℝ) < k := by linarith
    have h3 : (16 : ℝ) ≤ k := by linarith
    exact_mod_cast h3
  have hkn : k ≤ n := (binMass_le_mode hn hp0 hp1).1
  set r := Nat.floor (Real.sqrt ((k : ℝ) / 16))
  have hr_ge_1 : 1 ≤ r := by
    have hsq1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt ((k : ℝ) / 16) := by
      rw [Nat.cast_one, ← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk_ge_16
      linarith
    exact Nat.le_floor hsq1
  have hr_le_sq : (r : ℝ) ^ 2 ≤ (k : ℝ) / 16 := by
    have h1 : (r : ℝ) ≤ Real.sqrt ((k : ℝ) / 16) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : (r : ℝ) ^ 2 ≤ (Real.sqrt ((k : ℝ) / 16)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hr_lt_sqrt : Real.sqrt ((k : ℝ) / 16) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_k : r ≤ k := by
    have h1 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_ge_1
      nlinarith
    have : (r : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hp1' : p ≤ 1 := by linarith
  have h1p : 0 < 1 - p := by linarith
  set x : ℝ := 4 * (r : ℝ) / (k : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hr_pos : (1 : ℝ) ≤ r := by exact_mod_cast hr_ge_1
    rw [div_le_iff₀ hk_pos]
    nlinarith
  have hstep : ∀ t < r, Real.exp (-2 * x) * binMass n p (k - t) ≤ binMass n p (k - (t + 1)) := by
    intro t ht
    have htk : t + 1 ≤ k := by omega
    have hmn : k - (t + 1) < n := by omega
    have heq := binMass_step_eq hmn p
    have hsub1 : k - (t + 1) + 1 = k - t := by omega
    rw [hsub1] at heq
    have hden_pos : 0 < ((n : ℝ) - ↑(k - (t + 1))) * p := by
      have : ((k - (t + 1) : ℕ) : ℝ) < n := by exact_mod_cast hmn
      nlinarith
    have hden_le : ((n : ℝ) - ↑(k - (t + 1))) * p ≤ (1 - p) * ((k : ℝ) + (t : ℝ) + 2) := by
      have hcast1 : ((k - (t + 1) : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) - 1 := by
        push_cast [Nat.cast_sub htk]
        ring
      rw [hcast1]
      have htp : (t : ℝ) * p ≤ (t : ℝ) * (1 - p) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have h1_le : 1 ≤ 2 * (1 - p) := by linarith
      nlinarith
    have hnum_eq : (↑(k - (t + 1)) + 1 : ℝ) * (1 - p) = ((k : ℝ) - (t : ℝ)) * (1 - p) := by
      push_cast [Nat.cast_sub htk]
      ring
    rw [hnum_eq] at heq
    have hM_nonneg : 0 ≤ binMass n p (k - t) := binMass_nonneg (le_of_lt hp0) hp1' (k - t)
    have hratio : (1 - x) * (((n : ℝ) - ↑(k - (t + 1))) * p) ≤ ((k : ℝ) - (t : ℝ)) * (1 - p) := by
      have h1x_nonneg : 0 ≤ 1 - x := by linarith
      have h1_calc : (1 - x) * (((n : ℝ) - ↑(k - (t + 1))) * p) ≤
          (1 - x) * ((1 - p) * ((k : ℝ) + (t : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left hden_le h1x_nonneg
      refine le_trans h1_calc ?_
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have htr : (t : ℝ) + 1 ≤ r := by exact_mod_cast ht
      have h2t : 2 * (t : ℝ) + 2 ≤ 4 * (r : ℝ) := by
        have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr_ge_1
        linarith
      have hx_eq : x * (k : ℝ) = 4 * (r : ℝ) := by
        dsimp [x]
        field_simp [ne_of_gt hk_pos]
      have hpoly : (1 - x) * ((k : ℝ) + (t : ℝ) + 2) ≤ (k : ℝ) - (t : ℝ) := by
        have hxt : 0 ≤ x * ((t : ℝ) + 2) := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_left hpoly (le_of_lt h1p)]
    have hexp_le : Real.exp (-2 * x) ≤ 1 - x := exp_neg_two_mul_le_one_sub hx0 hx1
    have hcomb : Real.exp (-2 * x) * (((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - t)) ≤
        ((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - (t + 1)) := by
      calc Real.exp (-2 * x) * (((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - t))
          ≤ (1 - x) * (((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - t)) := by
              refine mul_le_mul_of_nonneg_right hexp_le ?_
              exact mul_nonneg (le_of_lt hden_pos) hM_nonneg
        _ = ((1 - x) * (((n : ℝ) - ↑(k - (t + 1))) * p)) * binMass n p (k - t) := by ring
        _ ≤ (((k : ℝ) - (t : ℝ)) * (1 - p)) * binMass n p (k - t) :=
              mul_le_mul_of_nonneg_right hratio hM_nonneg
        _ = ((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - (t + 1)) := heq
    have hcomb' : ((n : ℝ) - ↑(k - (t + 1))) * p * (Real.exp (-2 * x) * binMass n p (k - t)) ≤
        ((n : ℝ) - ↑(k - (t + 1))) * p * binMass n p (k - (t + 1)) := by
      linarith
    exact le_of_mul_le_mul_left hcomb' hden_pos
  have hlower_s : ∀ s ≤ r, Real.exp (-1 / 2) * M ≤ binMass n p (k - s) := by
    intro s hs
    have hind : ∀ t ≤ r, Real.exp (-2 * (t : ℝ) * x) * M ≤ binMass n p (k - t) := by
      intro t ht
      induction t with
      | zero => simp [M]
      | succ t ih =>
          have hstep_t := hstep t (by omega)
          have ih_t := ih (by omega)
          have hexp_pos : 0 ≤ Real.exp (-2 * x) := le_of_lt (Real.exp_pos _)
          calc Real.exp (-2 * ((t + 1 : ℕ) : ℝ) * x) * M
              = Real.exp (-2 * x) * (Real.exp (-2 * (t : ℝ) * x) * M) := by
                  rw [← mul_assoc, ← Real.exp_add]
                  congr 1
                  push_cast
                  ring
            _ ≤ Real.exp (-2 * x) * binMass n p (k - t) :=
                  mul_le_mul_of_nonneg_left ih_t hexp_pos
            _ ≤ binMass n p (k - (t + 1)) := hstep_t
    refine le_trans ?_ (hind s hs)
    refine mul_le_mul_of_nonneg_right ?_ (binMass_nonneg (le_of_lt hp0) hp1' k)
    rw [Real.exp_le_exp]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hs_le : (s : ℝ) ≤ r := by exact_mod_cast hs
    have hrx : (r : ℝ) * x ≤ 1 / 4 := by
      dsimp [x]
      rw [← mul_div_assoc, div_le_iff₀ hk_pos]
      nlinarith
    have hsx : (s : ℝ) * x ≤ (r : ℝ) * x := mul_le_mul_of_nonneg_right hs_le hx0
    nlinarith
  have hsum_ge : ((r : ℝ) + 1) * (Real.exp (-1 / 2) * M) ≤ 1 := by
    have hinj : Set.InjOn (fun s => k - s) (Finset.range (r + 1) : Set ℕ) := by
      intro s1 hs1 s2 hs2 heq
      simp only [Finset.coe_range, Set.mem_Iio] at hs1 hs2
      dsimp only at heq
      omega
    have hmap : ∀ s ∈ Finset.range (r + 1), k - s ∈ Finset.range (n + 1) := by
      intro s hs
      simp only [Finset.mem_range] at hs ⊢
      omega
    have himg_eq : ∑ s ∈ Finset.range (r + 1), binMass n p (k - s) =
        ∑ m ∈ (Finset.range (r + 1)).image (fun s => k - s), binMass n p m :=
      (Finset.sum_image (fun s1 hs1 s2 hs2 heq => hinj hs1 hs2 heq)).symm
    have himg_sub : (Finset.range (r + 1)).image (fun s => k - s) ⊆ Finset.range (n + 1) :=
      Finset.image_subset_iff.mpr hmap
    have hle_sum : ∑ s ∈ Finset.range (r + 1), binMass n p (k - s) ≤
        ∑ m ∈ Finset.range (n + 1), binMass n p m := by
      rw [himg_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub
        (fun m _ _ => binMass_nonneg (le_of_lt hp0) hp1' m)
    rw [sum_binMass] at hle_sum
    have hconst : ((r : ℝ) + 1) * (Real.exp (-1 / 2) * M) ≤
        ∑ s ∈ Finset.range (r + 1), binMass n p (k - s) := by
      calc ((r : ℝ) + 1) * (Real.exp (-1 / 2) * M)
          = ∑ _s ∈ Finset.range (r + 1), (Real.exp (-1 / 2) * M) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ Finset.range (r + 1), binMass n p (k - s) :=
              Finset.sum_le_sum fun s hs => hlower_s s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    exact le_trans hconst hle_sum
  have hsqrt_k : Real.sqrt (k : ℝ) / 4 < (r : ℝ) + 1 := by
    have hsq : Real.sqrt ((k : ℝ) / 16) = Real.sqrt (k : ℝ) / 4 := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]
      norm_num
    linarith
  have hk_half : (n : ℝ) * p / 2 ≤ k := by linarith
  have hsqrt_np : Real.sqrt ((n : ℝ) * p) / Real.sqrt 2 ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_div (by positivity)]
    exact Real.sqrt_le_sqrt hk_half
  have hM_nonneg : 0 ≤ M := binMass_nonneg (le_of_lt hp0) hp1' k
  have hprod_le : (Real.sqrt ((n : ℝ) * p) / (4 * Real.sqrt 2)) * (Real.exp (-1 / 2) * M) ≤ 1 := by
    have h1 : Real.sqrt ((n : ℝ) * p) / (4 * Real.sqrt 2) ≤ (r : ℝ) + 1 := by
      calc Real.sqrt ((n : ℝ) * p) / (4 * Real.sqrt 2)
          = (Real.sqrt ((n : ℝ) * p) / Real.sqrt 2) / 4 := by ring
        _ ≤ Real.sqrt (k : ℝ) / 4 := by linarith
        _ ≤ (r : ℝ) + 1 := le_of_lt hsqrt_k
    have h2 : 0 ≤ Real.exp (-1 / 2) * M := mul_nonneg (le_of_lt (Real.exp_pos _)) hM_nonneg
    exact le_trans (mul_le_mul_of_nonneg_right h1 h2) hsum_ge
  have hexp_half : Real.exp (1 / 2) ≤ 3 := by
    have h1 : Real.exp (1 / 2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h4e2 : 4 * Real.sqrt 2 * Real.exp (1 / 2) ≤ 20 := by
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (1 / 2 : ℝ)]
  have hnp_sqrt_pos : 0 < Real.sqrt ((n : ℝ) * p) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hnp_sqrt_pos]
  have hprod_le2 : M * Real.sqrt ((n : ℝ) * p) ≤ 4 * Real.sqrt 2 * Real.exp (1 / 2) := by
    have hexp_inv : Real.exp (-1 / 2) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      norm_num
    rw [hexp_inv] at hprod_le
    have hpos_den : 0 < 4 * Real.sqrt 2 * Real.exp (1 / 2) := by positivity
    calc M * Real.sqrt ((n : ℝ) * p)
        = (4 * Real.sqrt 2 * Real.exp (1 / 2)) *
            ((Real.sqrt ((n : ℝ) * p) / (4 * Real.sqrt 2)) * ((Real.exp (1 / 2))⁻¹ * M)) := by
              field_simp [ne_of_gt (Real.exp_pos (1 / 2 : ℝ))]
      _ ≤ (4 * Real.sqrt 2 * Real.exp (1 / 2)) * 1 := mul_le_mul_of_nonneg_left hprod_le (le_of_lt hpos_den)
      _ = 4 * Real.sqrt 2 * Real.exp (1 / 2) := mul_one _
  exact le_trans hprod_le2 h4e2

private lemma sum_nat_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma log_n_add_one_div_log_n :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1_plus : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinv_zero
  have hlog1 : Tendsto (fun n : ℕ => Real.log (1 + (1 : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log (by norm_num)
    simpa [Function.comp_def, Real.log_one] using hcont.tendsto.comp h1_plus
  have hdiv_zero : Tendsto (fun n : ℕ => Real.log (1 + (1 : ℝ) / (n : ℝ)) / Real.log n) atTop (𝓝 0) :=
    hlog1.div_atTop hlog_top
  have hsum : Tendsto (fun n : ℕ => 1 + Real.log (1 + (1 : ℝ) / (n : ℝ)) / Real.log n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv_zero
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact ne_of_gt (Real.log_pos h1)
  have hmul : (n : ℝ) + 1 = (n : ℝ) * (1 + 1 / (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
  rw [hmul, Real.log_mul (ne_of_gt hn_pos) (by positivity)]
  field_simp [hlog_ne]

private lemma J_div_log_n :
    Tendsto (fun n : ℕ => (J n : ℝ) / Real.log n) atTop (𝓝 (1 / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhi : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n / Real.log 2) atTop
      (𝓝 (1 / Real.log 2)) :=
    log_n_add_one_div_log_n.div_const (Real.log 2)
  have hinv_log : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / Real.log n / Real.log 2 - 1 / Real.log n)
      atTop (𝓝 (1 / Real.log 2)) := by
    simpa using hhi.sub hinv_log
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt : n + 1 < 2 ^ (J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
    have hltR : (n : ℝ) + 1 < (2 : ℝ) ^ (J n + 1) := by exact_mod_cast hlt
    have hlog_lt : Real.log ((n : ℝ) + 1) < ((J n : ℝ) + 1) * Real.log 2 := by
      have := Real.log_lt_log (by positivity) hltR
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
    have h1 : Real.log ((n : ℝ) + 1) / Real.log 2 - 1 < (J n : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hlog2_pos]
      linarith
    have h2 : (Real.log ((n : ℝ) + 1) / Real.log 2 - 1) / Real.log n < (J n : ℝ) / Real.log n :=
      div_lt_div_of_pos_right h1 hlog_pos
    have heq : (Real.log ((n : ℝ) + 1) / Real.log 2 - 1) / Real.log n =
        Real.log ((n : ℝ) + 1) / Real.log n / Real.log 2 - 1 / Real.log n := by
      ring
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : 2 ^ J n ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
    have hleR : (2 : ℝ) ^ J n ≤ (n : ℝ) + 1 := by exact_mod_cast hle
    have hlog_le : (J n : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1) := by
      have := Real.log_le_log (by positivity) hleR
      rwa [Real.log_pow] at this
    have h1 : (J n : ℝ) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := by
      rwa [le_div_iff₀ hlog2_pos]
    have h2 : (J n : ℝ) / Real.log n ≤ Real.log ((n : ℝ) + 1) / Real.log n / Real.log 2 := by
      calc (J n : ℝ) / Real.log n ≤ (Real.log ((n : ℝ) + 1) / Real.log 2) / Real.log n :=
            div_le_div_of_nonneg_right h1 (le_of_lt hlog_pos)
        _ = Real.log ((n : ℝ) + 1) / Real.log n / Real.log 2 := by ring
    exact h2

private lemma tendsto_H3 :
    Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n) ^ 2) atTop
      (𝓝 (-(1 / (4 * Real.log 2)))) := by
  have hlog_top : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_log : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_top
  have hinv_log2 : Tendsto (fun n : ℕ => 1 / (Real.log (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (1 / Real.log (n : ℝ)) * (1 / Real.log (n : ℝ))) atTop (𝓝 (0 * 0)) :=
      hinv_log.mul hinv_log
    simpa [sq, mul_comm] using this
  have hJ1 : Tendsto (fun n : ℕ => ((J n : ℝ) + 1) / Real.log n) atTop (𝓝 (1 / Real.log 2)) := by
    have hsum : Tendsto (fun n : ℕ => (J n : ℝ) / Real.log n + 1 / Real.log n) atTop
        (𝓝 (1 / Real.log 2 + 0)) := J_div_log_n.add hinv_log
    simp only [add_zero] at hsum
    refine hsum.congr fun n => ?_
    ring
  have hS_lin : Tendsto (fun n : ℕ =>
      (-(1 / 2 : ℝ) * (J n : ℝ) * Real.log n +
        (1 / 4 : ℝ) * (J n : ℝ) * ((J n : ℝ) + 1) * Real.log 2) / (Real.log n) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have hlim : Tendsto (fun n : ℕ =>
        -(1 / 2 : ℝ) * ((J n : ℝ) / Real.log n) +
          (1 / 4 : ℝ) * ((J n : ℝ) / Real.log n) * (((J n : ℝ) + 1) / Real.log n) * Real.log 2)
        atTop (𝓝 (-(1 / 2 : ℝ) * (1 / Real.log 2) +
          (1 / 4 : ℝ) * (1 / Real.log 2) * (1 / Real.log 2) * Real.log 2)) := by
      exact (tendsto_const_nhds.mul J_div_log_n).add
        (((tendsto_const_nhds.mul J_div_log_n).mul hJ1).mul tendsto_const_nhds)
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hval : -(1 / 2 : ℝ) * (1 / Real.log 2) +
        (1 / 4 : ℝ) * (1 / Real.log 2) * (1 / Real.log 2) * Real.log 2 =
        -(1 / (4 * Real.log 2)) := by
      field_simp [hlog2_ne]
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < n)))
    field_simp [hlog_ne]
  set C_err : ℝ := 4 + 6 * (Real.log 46 + (1 / 2 : ℝ) * Real.log 64)
  have herr_tend : Tendsto (fun n : ℕ =>
      ((J n : ℝ) * Real.log 20 + C_err) / (Real.log n) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((J n : ℝ) / Real.log n) * Real.log 20 * (1 / Real.log n))
        atTop (𝓝 ((1 / Real.log 2) * Real.log 20 * 0)) :=
      ((J_div_log_n.mul tendsto_const_nhds).mul hinv_log)
    have h2 : Tendsto (fun n : ℕ => C_err * (1 / (Real.log n) ^ 2)) atTop (𝓝 (C_err * 0)) :=
      tendsto_const_nhds.mul hinv_log2
    have hsum := h1.add h2
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun n => ?_
    ring
  have hlo : Tendsto (fun n : ℕ =>
      ((-(1 / 2 : ℝ) * (J n : ℝ) * Real.log n +
        (1 / 4 : ℝ) * (J n : ℝ) * ((J n : ℝ) + 1) * Real.log 2) -
        ((J n : ℝ) * Real.log 20 + C_err)) / (Real.log n) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have h := hS_lin.sub herr_tend
    simp only [sub_zero] at h
    refine h.congr fun n => ?_
    ring
  have hhi : Tendsto (fun n : ℕ =>
      ((-(1 / 2 : ℝ) * (J n : ℝ) * Real.log n +
        (1 / 4 : ℝ) * (J n : ℝ) * ((J n : ℝ) + 1) * Real.log 2) +
        ((J n : ℝ) * Real.log 20 + C_err)) / (Real.log n) ^ 2)
      atTop (𝓝 (-(1 / (4 * Real.log 2)))) := by
    have h := hS_lin.add herr_tend
    simp only [add_zero] at h
    refine h.congr fun n => ?_
    ring
  have hbound : ∀ᶠ n : ℕ in atTop,
      |Real.log (modalMass n) -
        (-(1 / 2 : ℝ) * (J n : ℝ) * Real.log n +
          (1 / 4 : ℝ) * (J n : ℝ) * ((J n : ℝ) + 1) * Real.log 2)| ≤
        (J n : ℝ) * Real.log 20 + C_err := by
    filter_upwards [eventually_ge_atTop 128] with n hn
    have hJ_ge_7 : 7 ≤ J n := by
      have h128 : 2 ^ 7 ≤ n + 1 := by omega
      exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h128
    set K := J n - 6
    have hKJ : K ≤ J n := Nat.sub_le _ _
    have hK_add : K + 6 = J n := by omega
    have hlin_sum : ∑ j ∈ Finset.range (J n), -(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2) =
        -(1 / 2 : ℝ) * (J n : ℝ) * Real.log n +
          (1 / 4 : ℝ) * (J n : ℝ) * ((J n : ℝ) + 1) * Real.log 2 := by
      have hexp : ∀ j ∈ Finset.range (J n),
          -(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2) =
            -(1 / 2 : ℝ) * Real.log n + (1 / 2 : ℝ) * Real.log 2 * ((j : ℝ) + 1) := by
        intro j _
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, ← Finset.mul_sum, sum_nat_add_one]
      ring
    rw [← hlin_sum]
    have hmodal := log_modalMass_bounds n
    have hstep1 : |Real.log (modalMass n) -
        ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j))| ≤ 4 :=
      abs_le.mpr ⟨hmodal.1, by linarith [hmodal.2]⟩
    have hlog_np : ∀ j : ℕ,
        Real.log ((n : ℝ) * prob j) = Real.log n - ((j : ℝ) + 1) * Real.log 2 := by
      intro j
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      unfold prob
      rw [Real.log_mul (ne_of_gt hn_pos) (by positivity)]
      rw [one_div, inv_pow, Real.log_inv, Real.log_pow]
      push_cast
      ring
    have hterm_small : ∀ j ∈ Finset.range K,
        |Real.log (binMass n (prob j) (mode n j)) -
          (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| ≤ Real.log 20 := by
      intro j hj
      have hjK : j < K := Finset.mem_range.mp hj
      have hj_pow : 2 ^ (j + 7) ≤ n + 1 := by
        have h1 : 2 ^ (j + 7) ≤ 2 ^ J n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ J n ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hj_pow2 : 2 ^ (j + 6) ≤ n := by
        have h1 : 2 * 2 ^ (j + 6) = 2 ^ (j + 7) := by ring
        omega
      have hnp32 : 32 ≤ (n : ℝ) * prob j := by
        unfold prob
        have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
        have hcast : 32 * 2 ^ (j + 1) ≤ n := by
          have : 32 * 2 ^ (j + 1) = 2 ^ (j + 6) := by ring
          linarith
        exact_mod_cast hcast
      have hn1 : 1 ≤ n := by omega
      have hlo_b := binMass_mode_lower hn1 (prob_pos j) (prob_le_half j)
      have hhi_b := binMass_mode_upper hn1 (prob_pos j) (prob_le_half j) hnp32
      rw [← mode_eq_floor n j] at hlo_b hhi_b
      have hsqrt_ge : 1 ≤ Real.sqrt ((n : ℝ) * prob j) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith)
      have hlo_20 : (1 / 20 : ℝ) / Real.sqrt ((n : ℝ) * prob j) ≤ binMass n (prob j) (mode n j) := by
        have h1 : 4 * Real.sqrt ((n : ℝ) * prob j) + 2 ≤ 6 * Real.sqrt ((n : ℝ) * prob j) := by linarith
        have h2 : (3 / 4 : ℝ) / (6 * Real.sqrt ((n : ℝ) * prob j)) ≤
            (3 / 4 : ℝ) / (4 * Real.sqrt ((n : ℝ) * prob j) + 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
        have h3 : (1 / 20 : ℝ) / Real.sqrt ((n : ℝ) * prob j) ≤
            (3 / 4 : ℝ) / (6 * Real.sqrt ((n : ℝ) * prob j)) := by
          have hsq : 0 < Real.sqrt ((n : ℝ) * prob j) := by linarith
          rw [div_le_div_iff₀ hsq (by positivity)]
          linarith
        exact le_trans h3 (le_trans h2 hlo_b)
      have hm_pos : 0 < binMass n (prob j) (mode n j) := binMass_mode_pos n j
      have hnp_pos : 0 < (n : ℝ) * prob j := by linarith
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * prob j) := Real.sqrt_pos.mpr hnp_pos
      have hlog_lo : -Real.log 20 - (1 / 2 : ℝ) * Real.log ((n : ℝ) * prob j) ≤
          Real.log (binMass n (prob j) (mode n j)) := by
        have h1 := Real.log_le_log (by positivity) hlo_20
        rw [Real.log_div (by norm_num) (ne_of_gt hsqrt_pos),
            one_div, Real.log_inv, Real.log_sqrt (le_of_lt hnp_pos)] at h1
        linarith
      have hlog_hi : Real.log (binMass n (prob j) (mode n j)) ≤
          Real.log 20 - (1 / 2 : ℝ) * Real.log ((n : ℝ) * prob j) := by
        have h1 := Real.log_le_log hm_pos hhi_b
        rw [Real.log_div (by norm_num) (ne_of_gt hsqrt_pos),
            Real.log_sqrt (le_of_lt hnp_pos)] at h1
        linarith
      rw [hlog_np j] at hlog_lo hlog_hi
      rw [abs_le]
      constructor <;> linarith
    have hterm_tail : ∀ j ∈ Finset.Ico K (J n),
        |Real.log (binMass n (prob j) (mode n j)) -
          (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| ≤
          Real.log 46 + (1 / 2 : ℝ) * Real.log 64 := by
      intro j hj
      have hj1 : K ≤ j := (Finset.mem_Ico.mp hj).1
      have hj2 : j < J n := (Finset.mem_Ico.mp hj).2
      have hnp_lt : (n : ℝ) * prob j < 64 := by
        have h1 : n + 1 < 2 ^ (J n + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
        have h2 : 2 ^ (J n + 1) ≤ 2 ^ (j + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : n < 64 * 2 ^ (j + 1) := by
          have : 64 * 2 ^ (j + 1) = 2 ^ (j + 7) := by ring
          omega
        unfold prob
        have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hp]
        exact_mod_cast h3
      have hnp_ge : 1 / 2 ≤ (n : ℝ) * prob j := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ J n := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ J n ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
        have h3 : 2 ^ (j + 1) ≤ 2 * n := by omega
        unfold prob
        have hp : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hp]
        have hcast : (2 : ℝ) ^ (j + 1) ≤ 2 * (n : ℝ) := by exact_mod_cast h3
        linarith
      have hn1 : 1 ≤ n := by omega
      have hlo_b := binMass_mode_lower hn1 (prob_pos j) (prob_le_half j)
      rw [← mode_eq_floor n j] at hlo_b
      have hsqrt_lt : Real.sqrt ((n : ℝ) * prob j) < 8 := by
        have h : Real.sqrt ((n : ℝ) * prob j) < Real.sqrt 64 := Real.sqrt_lt_sqrt (by positivity) hnp_lt
        have h64 : Real.sqrt 64 = 8 := by
          rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have hlo_46 : (1 / 46 : ℝ) ≤ binMass n (prob j) (mode n j) := by
        have h1 : 4 * Real.sqrt ((n : ℝ) * prob j) + 2 < 34 := by linarith
        have h2 : (3 / 4 : ℝ) / 34 ≤ (3 / 4 : ℝ) / (4 * Real.sqrt ((n : ℝ) * prob j) + 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (le_of_lt h1)
        have h3 : (1 / 46 : ℝ) ≤ (3 / 4 : ℝ) / 34 := by norm_num
        exact le_trans h3 (le_trans h2 hlo_b)
      have hm_pos : 0 < binMass n (prob j) (mode n j) := binMass_mode_pos n j
      have hm_le : binMass n (prob j) (mode n j) ≤ 1 := binMass_mode_le_one n j
      have hlog_m_abs : |Real.log (binMass n (prob j) (mode n j))| ≤ Real.log 46 := by
        have h1 : -Real.log 46 ≤ Real.log (binMass n (prob j) (mode n j)) := by
          have := Real.log_le_log (by norm_num) hlo_46
          rwa [one_div, Real.log_inv] at this
        have h2 : Real.log (binMass n (prob j) (mode n j)) ≤ 0 := Real.log_nonpos (le_of_lt hm_pos) hm_le
        have h46 : 0 ≤ Real.log 46 := Real.log_nonneg (by norm_num)
        rw [abs_le]
        constructor <;> linarith
      have hlog_np_abs : |Real.log n - ((j : ℝ) + 1) * Real.log 2| ≤ Real.log 64 := by
        rw [← hlog_np j, abs_le]
        have h1 : -Real.log 64 ≤ Real.log ((n : ℝ) * prob j) := by
          have h2 : (1 / 64 : ℝ) ≤ (n : ℝ) * prob j := by linarith
          have := Real.log_le_log (by norm_num) h2
          rwa [one_div, Real.log_inv] at this
        have h2 : Real.log ((n : ℝ) * prob j) ≤ Real.log 64 :=
          Real.log_le_log (by linarith) (le_of_lt hnp_lt)
        exact ⟨h1, h2⟩
      have hlin_abs : |-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2)| ≤
          (1 / 2 : ℝ) * Real.log 64 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left hlog_np_abs (by norm_num)
      calc |Real.log (binMass n (prob j) (mode n j)) -
              (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))|
          ≤ |Real.log (binMass n (prob j) (mode n j))| +
              |-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2)| := abs_sub _ _
        _ ≤ Real.log 46 + (1 / 2 : ℝ) * Real.log 64 := add_le_add hlog_m_abs hlin_abs
    have hsplit : Finset.range (J n) = Finset.range K ∪ Finset.Ico K (J n) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K (J n)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj2
      omega
    have hsum_diff : |∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) -
        ∑ j ∈ Finset.range (J n), (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| ≤
        (J n : ℝ) * Real.log 20 + 6 * (Real.log 46 + (1 / 2 : ℝ) * Real.log 64) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range (J n),
              (Real.log (binMass n (prob j) (mode n j)) -
                (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2)))|
          ≤ ∑ j ∈ Finset.range (J n),
              |Real.log (binMass n (prob j) (mode n j)) -
                (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range K,
              |Real.log (binMass n (prob j) (mode n j)) -
                (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| +
            ∑ j ∈ Finset.Ico K (J n),
              |Real.log (binMass n (prob j) (mode n j)) -
                (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| := by
              rw [hsplit, Finset.sum_union hdisj]
        _ ≤ ∑ _j ∈ Finset.range K, Real.log 20 +
            ∑ _j ∈ Finset.Ico K (J n), (Real.log 46 + (1 / 2 : ℝ) * Real.log 64) :=
              add_le_add (Finset.sum_le_sum hterm_small) (Finset.sum_le_sum hterm_tail)
        _ = (K : ℝ) * Real.log 20 + ((J n - K : ℕ) : ℝ) * (Real.log 46 + (1 / 2 : ℝ) * Real.log 64) := by
              simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
              ring
        _ ≤ (J n : ℝ) * Real.log 20 + 6 * (Real.log 46 + (1 / 2 : ℝ) * Real.log 64) := by
              have hK_le_J : (K : ℝ) ≤ J n := by exact_mod_cast hKJ
              have hJK : J n - K = 6 := by omega
              rw [hJK]
              have hlog20 : 0 ≤ Real.log 20 := Real.log_nonneg (by norm_num)
              nlinarith
    calc |Real.log (modalMass n) -
            ∑ j ∈ Finset.range (J n), (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))|
        ≤ |Real.log (modalMass n) - ∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j))| +
            |∑ j ∈ Finset.range (J n), Real.log (binMass n (prob j) (mode n j)) -
              ∑ j ∈ Finset.range (J n), (-(1 / 2 : ℝ) * (Real.log n - ((j : ℝ) + 1) * Real.log 2))| :=
            abs_sub_le _ _ _
      _ ≤ 4 + ((J n : ℝ) * Real.log 20 + 6 * (Real.log 46 + (1 / 2 : ℝ) * Real.log 64)) :=
            add_le_add hstep1 hsum_diff
      _ = (J n : ℝ) * Real.log 20 + C_err := by dsimp [C_err]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hbound, eventually_ge_atTop 2] with n hn_b hn2
    have hlog_sq_pos : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    have h1 := (abs_le.mp hn_b).1
    exact div_le_div_of_nonneg_right (by linarith) hlog_sq_pos
  · filter_upwards [hbound, eventually_ge_atTop 2] with n hn_b hn2
    have hlog_sq_pos : 0 ≤ (Real.log (n : ℝ)) ^ 2 := sq_nonneg _
    have h2 := (abs_le.mp hn_b).2
    exact div_le_div_of_nonneg_right (by linarith) hlog_sq_pos

theorem solution_H3 : OMA.R_mo_190458_R1.H3 :=
  ⟨modalMass_pos, tendsto_H3⟩

end
end OMA.Proof_mo_190458_R1_H3

theorem OMA.solution : OMA.R_mo_190458_R1.H3 :=
  OMA.Proof_mo_190458_R1_H3.solution_H3
