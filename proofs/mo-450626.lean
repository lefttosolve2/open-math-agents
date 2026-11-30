import OMAStatements.S_mo_450626

open Filter MeasureTheory ProbabilityTheory Topology

namespace OMA.P_mo_450626

private noncomputable def g (x : ℝ) : ℝ := 1 - Real.exp (-x)

private lemma g_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g x := by
  unfold g
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma g_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g y - g x ≤ y - x := by
  unfold g
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 1 - (y - x) ≤ Real.exp (-(y - x)) := by
    have := Real.add_one_le_exp (-(y - x))
    linarith
  have h3 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have h4 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  nlinarith

private lemma score_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    OMA.S_mo_450626.score X s n ω 0 = 0 := rfl

private lemma score_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) (k : ℕ) :
    OMA.S_mo_450626.score X s n ω (k + 1) =
      OMA.S_mo_450626.score X s n ω k +
        (if X k ω ≤ s + OMA.S_mo_450626.score X s n ω k then (1 : ℝ) / (n : ℝ) else 0) := rfl

private lemma score_mono {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω) :
    Monotone (OMA.S_mo_450626.score X s n ω) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [score_succ]
  split_ifs
  · have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith
  · linarith

private lemma score_sub_le_div {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) :
    OMA.S_mo_450626.score X s n ω b - OMA.S_mo_450626.score X s n ω a ≤
      ((b - a : ℕ) : ℝ) / (n : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have hih := ih hab'
      rw [score_succ]
      have hstep : (if X b ω ≤ s + OMA.S_mo_450626.score X s n ω b then (1 : ℝ) / (n : ℝ) else 0) ≤
          1 / (n : ℝ) := by
        split_ifs
        · exact le_rfl
        · positivity
      have hsub : ((b + 1 - a : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by
        have : b + 1 - a = (b - a) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub, add_div]
      linarith

private lemma score_sub_le_sum {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) {r : ℝ}
    (hr : ∀ i, a ≤ i → i < b → s + OMA.S_mo_450626.score X s n ω i ≤ r) :
    OMA.S_mo_450626.score X s n ω b - OMA.S_mo_450626.score X s n ω a ≤
      ((∑ i ∈ Finset.range b, if X i ω ≤ r then (1 : ℝ) else 0) -
       (∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0)) / (n : ℝ) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have hih := ih hab' (fun i hi1 hi2 => hr i hi1 (Nat.lt_succ_of_lt hi2))
      rw [score_succ, Finset.sum_range_succ]
      have hrb : s + OMA.S_mo_450626.score X s n ω b ≤ r := hr b hab' (Nat.lt_succ_self b)
      have hstep :
          (if X b ω ≤ s + OMA.S_mo_450626.score X s n ω b then (1 : ℝ) / (n : ℝ) else 0) ≤
          (if X b ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans h1 hrb) h2
        · positivity
        · simp
      have hdiv :
          ((∑ x ∈ Finset.range b, if X x ω ≤ r then (1 : ℝ) else 0) +
            (if X b ω ≤ r then (1 : ℝ) else 0) -
            ∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) =
          ((∑ x ∈ Finset.range b, if X x ω ≤ r then (1 : ℝ) else 0) -
            ∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) +
          (if X b ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) := by ring
      rw [hdiv]
      linarith

private lemma sum_le_score_sub {Ω : Type*} (X : ℕ → Ω → ℝ) (s : ℝ) (n : ℕ) (ω : Ω)
    {a b : ℕ} (hab : a ≤ b) {r : ℝ}
    (hr : ∀ i, a ≤ i → i < b → r ≤ s + OMA.S_mo_450626.score X s n ω i) :
    ((∑ i ∈ Finset.range b, if X i ω ≤ r then (1 : ℝ) else 0) -
     (∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0)) / (n : ℝ) ≤
      OMA.S_mo_450626.score X s n ω b - OMA.S_mo_450626.score X s n ω a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.le_of_lt_succ hlt
      have hih := ih hab' (fun i hi1 hi2 => hr i hi1 (Nat.lt_succ_of_lt hi2))
      rw [score_succ, Finset.sum_range_succ]
      have hrb : r ≤ s + OMA.S_mo_450626.score X s n ω b := hr b hab' (Nat.lt_succ_self b)
      have hstep :
          (if X b ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) ≤
          (if X b ω ≤ s + OMA.S_mo_450626.score X s n ω b then (1 : ℝ) / (n : ℝ) else 0) := by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans h1 hrb) h2
        · simp
        · simp
      have hdiv :
          ((∑ x ∈ Finset.range b, if X x ω ≤ r then (1 : ℝ) else 0) +
            (if X b ω ≤ r then (1 : ℝ) else 0) -
            ∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) =
          ((∑ x ∈ Finset.range b, if X x ω ≤ r then (1 : ℝ) else 0) -
            ∑ i ∈ Finset.range a, if X i ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) +
          (if X b ω ≤ r then (1 : ℝ) else 0) / (n : ℝ) := by ring
      rw [hdiv]
      linarith

private lemma tendsto_block_avg {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, f i) / (N : ℝ)) atTop (nhds L))
    (M j : ℕ) (hM : 0 < M) :
    Tendsto (fun n : ℕ =>
      ((∑ i ∈ Finset.range (n * (j + 1) / M), f i) -
       (∑ i ∈ Finset.range (n * j / M), f i)) / (n : ℝ))
      atTop (nhds ((1 / (M : ℝ)) * L)) := by
  have hpart : ∀ c : ℕ,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range (n * c / M), f i) / (n : ℝ))
        atTop (nhds (((c : ℝ) / (M : ℝ)) * L)) := by
    intro c
    by_cases hc : c = 0
    · subst hc; simp
    · have hdiv : Tendsto (fun n : ℕ => ((n * c / M : ℕ) : ℝ) / (n : ℝ))
          atTop (nhds ((c : ℝ) / (M : ℝ))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨max N 1, fun n hn => ?_⟩
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnR : (0 : ℝ) < (n : ℝ) := by positivity
        have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
        have hdiv_le : ((n * c / M : ℕ) : ℝ) * (M : ℝ) ≤ (n : ℝ) * (c : ℝ) := by
          have : (n * c / M) * M ≤ n * c := Nat.div_mul_le_self (n * c) M
          exact_mod_cast this
        have hdiv_gt : (n : ℝ) * (c : ℝ) - (M : ℝ) < ((n * c / M : ℕ) : ℝ) * (M : ℝ) := by
          have : n * c < (n * c / M + 1) * M := by
            have := Nat.lt_div_mul_add hM (a := n * c)
            linarith
          have hR : ((n * c : ℕ) : ℝ) < (((n * c / M + 1) * M : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at hR
          linarith
        have hlo : (c : ℝ) / (M : ℝ) - 1 / (n : ℝ) < ((n * c / M : ℕ) : ℝ) / (n : ℝ) := by
          rw [div_sub_div _ _ hM_pos.ne' hnR.ne', div_lt_div_iff₀ (mul_pos hM_pos hnR) hnR]
          nlinarith
        have hhi : ((n * c / M : ℕ) : ℝ) / (n : ℝ) ≤ (c : ℝ) / (M : ℝ) := by
          rw [div_le_div_iff₀ hnR hM_pos]
          linarith
        rw [Real.dist_eq, abs_lt]
        have h1n : 1 / (n : ℝ) < ε := by
          have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
          have h1 : 1 / ε < (n : ℝ) := lt_of_lt_of_le hN hnN
          rwa [div_lt_iff₀ hε, ← div_lt_iff₀' hnR] at h1
        constructor <;> linarith
      have htop : Tendsto (fun n : ℕ => n * c / M) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        refine ⟨b * M, fun n hn => ?_⟩
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
        have : b * M ≤ n * c := calc b * M ≤ n := hn
          _ = n * 1 := (mul_one n).symm
          _ ≤ n * c := Nat.mul_le_mul_left n hc1
        exact (Nat.le_div_iff_mul_le hM).mpr this
      have hcomp := hf.comp htop
      have hprod := hcomp.mul hdiv
      have heq : (fun n : ℕ =>
          ((∑ i ∈ Finset.range (n * c / M), f i) / ((n * c / M : ℕ) : ℝ)) *
            (((n * c / M : ℕ) : ℝ) / (n : ℝ))) =ᶠ[atTop]
          (fun n : ℕ => (∑ i ∈ Finset.range (n * c / M), f i) / (n : ℝ)) := by
        filter_upwards [htop.eventually_ge_atTop 1] with n hn
        have hne : ((n * c / M : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      have hlim : L * ((c : ℝ) / (M : ℝ)) = ((c : ℝ) / (M : ℝ)) * L := mul_comm _ _
      rw [hlim] at hprod
      exact hprod.congr' heq
  have hsub := (hpart (j + 1)).sub (hpart j)
  have hlim : (((j + 1 : ℕ) : ℝ) / (M : ℝ)) * L - ((j : ℝ) / (M : ℝ)) * L =
      (1 / (M : ℝ)) * L := by push_cast; ring
  rw [hlim] at hsub
  refine hsub.congr fun n => ?_
  ring

private noncomputable def eulerY (s : ℝ) (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => eulerY s M j + (1 / (M : ℝ)) * g (s + eulerY s M j)

private lemma eulerY_nonneg {s : ℝ} (hs : 0 ≤ s) (M j : ℕ) : 0 ≤ eulerY s M j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [eulerY]
    have hg : 0 ≤ g (s + eulerY s M j) := g_nonneg (by linarith)
    have hM : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    nlinarith

private noncomputable def errSeq (M : ℕ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => (1 + 1 / (M : ℝ)) * errSeq M j + 5 * (1 / (M : ℝ)) ^ 2

private lemma errSeq_nonneg (M j : ℕ) : 0 ≤ errSeq M j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [errSeq]
    positivity

private lemma errSeq_le (M : ℕ) (hM : 0 < M) (j : ℕ) (hj : j ≤ M) :
    errSeq M j ≤ 5 * (1 / (M : ℝ)) * Real.exp 1 := by
  have hbound : ∀ k : ℕ, errSeq M k ≤ 5 * (1 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ k - 1) := by
    intro k
    induction k with
    | zero => simp [errSeq]
    | succ k ih =>
      simp only [errSeq]
      have h1 : 0 ≤ 1 + 1 / (M : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left ih h1
      have h3 : (1 + 1 / (M : ℝ)) * (5 * (1 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ k - 1)) +
          5 * (1 / (M : ℝ)) ^ 2 =
          5 * (1 / (M : ℝ)) * ((1 + 1 / (M : ℝ)) ^ (k + 1) - 1) := by ring
      linarith
  have hle1 : (1 + 1 / (M : ℝ)) ^ j ≤ Real.exp 1 := by
    have hstep : 1 + 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) := by
      have := Real.add_one_le_exp (1 / (M : ℝ))
      linarith
    calc (1 + 1 / (M : ℝ)) ^ j ≤ (Real.exp (1 / (M : ℝ))) ^ j :=
          pow_le_pow_left₀ (by positivity) hstep j
      _ = Real.exp ((j : ℝ) * (1 / (M : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
          have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
          rw [mul_one_div, div_le_one hMpos]
          exact hjR
  have h5 : 0 ≤ 5 * (1 / (M : ℝ)) := by positivity
  nlinarith [hbound j]

private lemma deterministic_converges {Ω : Type*} (X : ℕ → Ω → ℝ) {s : ℝ} (hs : 0 ≤ s) (ω : Ω)
    (hlln : ∀ q : ℚ, 0 ≤ q →
      Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, if X i ω ≤ (q : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (nhds (g (q : ℝ)))) :
    ∃ l : ℝ, Tendsto (fun n => OMA.S_mo_450626.score X s n ω n) atTop (nhds l) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (10 * Real.exp 1 / ε)
  set M' := max M 1
  have hM_pos : 0 < M' := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hM_R : (0 : ℝ) < (M' : ℝ) := by positivity
  set δ : ℝ := 1 / (M' : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have : (1 : ℝ) ≤ (M' : ℝ) := by exact_mod_cast hM_pos
    exact div_le_one_of_le₀ this (by positivity)
  have hstep : ∀ j : ℕ, j ≤ M' →
      ∀ᶠ n in atTop, |OMA.S_mo_450626.score X s n ω (n * j / M') - eulerY s M' j| ≤ errSeq M' j := by
    intro j
    induction j with
    | zero =>
      intro _
      filter_upwards with n
      simp [score_zero, eulerY, errSeq]
    | succ j ih =>
      intro hj
      have hih := ih (Nat.le_of_succ_le hj)
      have hy_nn : 0 ≤ eulerY s M' j := eulerY_nonneg hs M' j
      have herr_nn : 0 ≤ errSeq M' j := errSeq_nonneg M' j
      -- Pick rational upper threshold q_hi in [s + y_j + err_j + 2δ, s + y_j + err_j + 3δ]
      obtain ⟨q_hi, hq_hi_lo, hq_hi_hi⟩ :=
        exists_rat_btwn (show s + eulerY s M' j + errSeq M' j + 2 * δ <
          s + eulerY s M' j + errSeq M' j + 3 * δ by linarith)
      have hq_hi_nn : (0 : ℚ) ≤ q_hi := by
        have : (0 : ℝ) ≤ (q_hi : ℝ) := by linarith
        exact_mod_cast this
      have hblock_hi := tendsto_block_avg (hlln q_hi hq_hi_nn) M' j hM_pos
      have hev_hi : ∀ᶠ n in atTop,
          ((∑ i ∈ Finset.range (n * (j + 1) / M'), if X i ω ≤ (q_hi : ℝ) then (1 : ℝ) else 0) -
           (∑ i ∈ Finset.range (n * j / M'), if X i ω ≤ (q_hi : ℝ) then (1 : ℝ) else 0)) / (n : ℝ) ≤
            δ * g (q_hi : ℝ) + δ ^ 2 := by
        have hlt := hblock_hi.eventually (gt_mem_nhds (show δ * g (q_hi : ℝ) < δ * g (q_hi : ℝ) + δ ^ 2 by nlinarith))
        filter_upwards [hlt] with n hn using le_of_lt hn
      have hev_len : ∀ᶠ n in atTop,
          (((n * (j + 1) / M' - n * j / M' : ℕ) : ℝ) / (n : ℝ)) ≤ 2 * δ := by
        obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ)
        filter_upwards [eventually_ge_atTop (max N0 1)] with n hn
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hnR : (0 : ℝ) < (n : ℝ) := by positivity
        have h1 : n * (j + 1) / M' ≤ n * j / M' + n / M' + 1 := by
          have hle1 : (n * (j + 1) / M') * M' ≤ n * j + n := by
            have := Nat.div_mul_le_self (n * (j + 1)) M'
            linarith
          have hgt1 : n * j < (n * j / M' + 1) * M' := by
            have := Nat.lt_div_mul_add hM_pos (a := n * j); linarith
          have hgt2 : n < (n / M' + 1) * M' := by
            have := Nat.lt_div_mul_add hM_pos (a := n); linarith
          have : (n * (j + 1) / M') * M' < (n * j / M' + n / M' + 2) * M' := by nlinarith
          have hlt := Nat.lt_of_mul_lt_mul_right this
          omega
        have hdiff : ((n * (j + 1) / M' - n * j / M' : ℕ) : ℝ) ≤ (n : ℝ) * δ + 1 := by
          have h2 : n * (j + 1) / M' - n * j / M' ≤ n / M' + 1 :=
            Nat.sub_le_of_le_add (by linarith [h1])
          have h2R : ((n * (j + 1) / M' - n * j / M' : ℕ) : ℝ) ≤ ((n / M' : ℕ) : ℝ) + 1 := by
            exact_mod_cast h2
          have h3 : ((n / M' : ℕ) : ℝ) ≤ (n : ℝ) / (M' : ℝ) := by
            rw [le_div_iff₀ hM_R]
            exact_mod_cast Nat.div_mul_le_self n M'
          have h4 : (n : ℝ) / (M' : ℝ) = (n : ℝ) * δ := by simp [δ, div_eq_mul_inv]
          linarith
        have h1n : 1 / (n : ℝ) ≤ δ := by
          have hnN : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
          have hlt : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN0 hnN
          rw [div_le_iff₀ hnR]
          rw [div_lt_iff₀ hδ_pos] at hlt
          linarith
        calc (((n * (j + 1) / M' - n * j / M' : ℕ) : ℝ) / (n : ℝ))
            ≤ ((n : ℝ) * δ + 1) / (n : ℝ) := div_le_div_of_nonneg_right hdiff hnR.le
          _ = δ + 1 / (n : ℝ) := by field_simp [hnR.ne']
          _ ≤ 2 * δ := by linarith
      -- Lower bound: split on whether s + y_j - err_j ≤ 0
      have hev_lo : ∀ᶠ n in atTop,
          eulerY s M' (j + 1) - errSeq M' (j + 1) ≤
            OMA.S_mo_450626.score X s n ω (n * (j + 1) / M') := by
        by_cases hneg : s + eulerY s M' j - errSeq M' j ≤ 0
        · filter_upwards [hih] with n hn
          rw [abs_sub_le_iff] at hn
          have hmono : OMA.S_mo_450626.score X s n ω (n * j / M') ≤
              OMA.S_mo_450626.score X s n ω (n * (j + 1) / M') :=
            score_mono X s n ω (Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ j)))
          have hglip : g (s + eulerY s M' j) ≤ errSeq M' j := by
            have h0 : g 0 = 0 := by simp [g]
            have := g_lip le_rfl (show 0 ≤ s + eulerY s M' j by linarith)
            linarith
          simp only [eulerY, errSeq]
          have hδ_eq : 1 / (M' : ℝ) = δ := rfl
          rw [hδ_eq]
          nlinarith
        · push Not at hneg
          obtain ⟨q_lo, hq_lo_lo, hq_lo_hi⟩ :=
            exists_rat_btwn (show max 0 (s + eulerY s M' j - errSeq M' j - δ) <
              s + eulerY s M' j - errSeq M' j by
                rw [max_lt_iff]; exact ⟨hneg, by linarith⟩)
          have hq_lo_nn : (0 : ℚ) ≤ q_lo := by
            have : (0 : ℝ) ≤ (q_lo : ℝ) := le_trans (le_max_left _ _) hq_lo_lo.le
            exact_mod_cast this
          have hblock_lo := tendsto_block_avg (hlln q_lo hq_lo_nn) M' j hM_pos
          have hev_blo : ∀ᶠ n in atTop,
              δ * g (q_lo : ℝ) - δ ^ 2 ≤
                ((∑ i ∈ Finset.range (n * (j + 1) / M'), if X i ω ≤ (q_lo : ℝ) then (1 : ℝ) else 0) -
                 (∑ i ∈ Finset.range (n * j / M'), if X i ω ≤ (q_lo : ℝ) then (1 : ℝ) else 0)) / (n : ℝ) := by
            have hlt := hblock_lo.eventually (lt_mem_nhds (show δ * g (q_lo : ℝ) - δ ^ 2 < δ * g (q_lo : ℝ) by nlinarith))
            filter_upwards [hlt] with n hn using le_of_lt hn
          filter_upwards [hih, hev_blo] with n hn hblo
          rw [abs_sub_le_iff] at hn
          have hab : n * j / M' ≤ n * (j + 1) / M' :=
            Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ j))
          have hsum_le := sum_le_score_sub X s n ω hab (r := (q_lo : ℝ)) fun i hi1 _ => by
            have hmono := score_mono X s n ω hi1
            linarith
          have hglip : g (s + eulerY s M' j) - g (q_lo : ℝ) ≤ errSeq M' j + δ := by
            have hle : (q_lo : ℝ) ≤ s + eulerY s M' j := by linarith
            have h1 := g_lip (by exact_mod_cast hq_lo_nn) hle
            have h2 : s + eulerY s M' j - errSeq M' j - δ ≤ (q_lo : ℝ) :=
              le_trans (le_max_right _ _) hq_lo_lo.le
            linarith
          simp only [eulerY, errSeq]
          have hδ_eq : 1 / (M' : ℝ) = δ := rfl
          rw [hδ_eq]
          nlinarith
      filter_upwards [hih, hev_hi, hev_len, hev_lo] with n hn hhi hlen hlo
      rw [abs_sub_le_iff] at hn ⊢
      refine ⟨?_, by linarith⟩
      have hab : n * j / M' ≤ n * (j + 1) / M' :=
        Nat.div_le_div_right (Nat.mul_le_mul_left n (Nat.le_succ j))
      have hsub_le := score_sub_le_sum X s n ω hab (r := (q_hi : ℝ)) fun i hi1 hi2 => by
        have hmono := score_mono X s n ω (le_of_lt hi2)
        have hjump := score_sub_le_div X s n ω hab
        linarith
      have hglip : g (q_hi : ℝ) - g (s + eulerY s M' j) ≤ errSeq M' j + 3 * δ := by
        have h1 := g_lip (by linarith) (show s + eulerY s M' j ≤ (q_hi : ℝ) by linarith)
        linarith
      simp only [eulerY, errSeq]
      have hδ_eq : 1 / (M' : ℝ) = δ := rfl
      rw [hδ_eq]
      nlinarith
  have hfinal := hstep M' le_rfl
  have herr_small : 2 * errSeq M' M' < ε := by
    have h1 := errSeq_le M' hM_pos M' le_rfl
    have h2 : 10 * Real.exp 1 / ε < (M' : ℝ) :=
      lt_of_lt_of_le hM_gt (by exact_mod_cast le_max_left M 1)
    rw [div_lt_iff₀ hε] at h2
    have h3 : 2 * (5 * (1 / (M' : ℝ)) * Real.exp 1) < ε := by
      have : 2 * (5 * (1 / (M' : ℝ)) * Real.exp 1) * (M' : ℝ) = 10 * Real.exp 1 := by
        field_simp [hM_R.ne']; ring
      nlinarith
    linarith
  rw [eventually_atTop] at hfinal
  obtain ⟨N, hN⟩ := hfinal
  refine ⟨N, fun m hm n hn => ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  rw [Nat.mul_div_cancel _ hM_pos] at hm' hn'
  rw [Real.dist_eq]
  calc |OMA.S_mo_450626.score X s m ω m - OMA.S_mo_450626.score X s n ω n|
      = |(OMA.S_mo_450626.score X s m ω m - eulerY s M' M') -
         (OMA.S_mo_450626.score X s n ω n - eulerY s M' M')| := by ring_nf
    _ ≤ |OMA.S_mo_450626.score X s m ω m - eulerY s M' M'| +
        |OMA.S_mo_450626.score X s n ω n - eulerY s M' M'| := abs_sub _ _
    _ ≤ errSeq M' M' + errSeq M' M' := add_le_add hm' hn'
    _ < ε := by linarith

private lemma ae_lln_single {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hmeas : ∀ k, Measurable (X k)) (hindep : iIndepFun X μ)
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hexp : ∀ (k : ℕ) (x : ℝ), 0 ≤ x → (μ {ω | x < X k ω}).toReal = Real.exp (-x))
    (q : ℚ) (hq : 0 ≤ q) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ =>
      (∑ i ∈ Finset.range N, if X i ω ≤ (q : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
      atTop (nhds (g (q : ℝ))) := by
  let φ : ℝ → ℝ := (Set.Iic (q : ℝ)).indicator (fun _ => (1 : ℝ))
  have hφ : Measurable φ := measurable_const.indicator measurableSet_Iic
  let Z : ℕ → Ω → ℝ := fun k ω => φ (X k ω)
  have hint : Integrable (Z 0) μ := by
    have h1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
    have hset : MeasurableSet {ω | X 0 ω ∈ Set.Iic (q : ℝ)} := hmeas 0 measurableSet_Iic
    have heq : Z 0 = {ω | X 0 ω ∈ Set.Iic (q : ℝ)}.indicator (fun _ => (1 : ℝ)) := by
      ext ω; simp [Z, φ, Set.indicator]
    rw [heq]
    exact h1.indicator hset
  have hindZ : Pairwise (fun i j => Z i ⟂ᵢ[μ] Z j) := by
    intro i j hij
    exact (hindep.indepFun hij).comp hφ hφ
  have hidZ : ∀ i, IdentDistrib (Z i) (Z 0) μ μ := by
    intro i
    exact (hident i).comp hφ
  have hlaw := strong_law_ae_real Z hint hindZ hidZ
  have hmean : ∫ ω, Z 0 ω ∂μ = g (q : ℝ) := by
    have hset : MeasurableSet {ω | X 0 ω ≤ (q : ℝ)} := hmeas 0 measurableSet_Iic
    have heq : Z 0 = {ω | X 0 ω ≤ (q : ℝ)}.indicator (1 : Ω → ℝ) := by
      ext ω; simp [Z, φ, Set.indicator]
    rw [heq, integral_indicator_one hset]
    have hcompl : {ω | X 0 ω ≤ (q : ℝ)} = {ω | (q : ℝ) < X 0 ω}ᶜ := by
      ext ω; simp [not_lt]
    have hgt_meas : MeasurableSet {ω | (q : ℝ) < X 0 ω} := hmeas 0 measurableSet_Ioi
    rw [hcompl, Measure.real_def, prob_compl_eq_one_sub hgt_meas,
      ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,
      ENNReal.toReal_one, hexp 0 (q : ℝ) (by exact_mod_cast hq)]
    rfl
  rw [hmean] at hlaw
  filter_upwards [hlaw] with ω hω
  refine hω.congr fun N => ?_
  simp only [Z, φ, Set.indicator, Set.mem_Iic]

end OMA.P_mo_450626

theorem OMA.solution : type_of% @OMA.S_mo_450626.main := by
  intro Ω _ μ _ X hmeas hindep hident hexp s hs
  have hall : ∀ᵐ ω ∂μ, ∀ q : {q : ℚ // 0 ≤ q},
      Tendsto (fun N : ℕ =>
        (∑ i ∈ Finset.range N, if X i ω ≤ (q.1 : ℝ) then (1 : ℝ) else 0) / (N : ℝ))
        atTop (nhds (OMA.P_mo_450626.g (q.1 : ℝ))) :=
    ae_all_iff.mpr fun q => OMA.P_mo_450626.ae_lln_single μ X hmeas hindep hident hexp q.1 q.2
  filter_upwards [hall] with ω hω
  exact OMA.P_mo_450626.deterministic_converges X hs ω (fun q hq => hω ⟨q, hq⟩)
