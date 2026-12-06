import OMAStatements.S_mo_280536
import Mathlib

namespace OMA.P_mo_280536

open Polynomial Set

noncomputable def qp (N b : ℕ) : ℝ[X] :=
  X ^ (b + 1) * ∏ i ∈ Finset.range N, (X - C (((i : ℝ) + 1) / ((N : ℝ) + 1)))

noncomputable def sp (N j : ℕ) : ℝ := (2 * (j : ℝ) + 1) / (2 * ((N : ℝ) + 1))

theorem eval_qp (N b : ℕ) (s : ℝ) :
    (qp N b).eval s = s ^ (b + 1) * ∏ i ∈ Finset.range N, (s - ((i : ℝ) + 1) / ((N : ℝ) + 1)) := by
  simp [qp, eval_prod]

theorem sp_pos (N j : ℕ) : 0 < sp N j := by unfold sp; positivity

theorem sp_lt_one {N j : ℕ} (h : j ≤ N) : sp N j < 1 := by
  unfold sp
  rw [div_lt_one (by positivity)]
  have : (j : ℝ) ≤ N := by exact_mod_cast h
  linarith

theorem sp_lt_sp (N j : ℕ) : sp N j < sp N (j + 1) := by
  unfold sp
  apply div_lt_div_of_pos_right _ (by positivity)
  push_cast; linarith

theorem sp_mono {N i j : ℕ} (h : i ≤ j) : sp N i ≤ sp N j := by
  unfold sp
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  linarith

theorem diff_eq (N i j : ℕ) :
    sp N j - ((i : ℝ) + 1) / ((N : ℝ) + 1) = (2 * (j : ℝ) - 2 * i - 1) / (2 * ((N : ℝ) + 1)) := by
  unfold sp; field_simp; ring

theorem term_eq (N i j : ℕ) :
    (sp N j - ((i : ℝ) + 1) / ((N : ℝ) + 1)) * (sp N (j + 1) - ((i : ℝ) + 1) / ((N : ℝ) + 1)) =
      (4 * ((j : ℝ) - i) ^ 2 - 1) / (4 * ((N : ℝ) + 1) ^ 2) := by
  rw [diff_eq, diff_eq]; push_cast; field_simp; ring

theorem prod_neg {N b j : ℕ} (hj : j < N) :
    (qp N b).eval (sp N j) * (qp N b).eval (sp N (j + 1)) < 0 := by
  rw [eval_qp, eval_qp]
  have e : sp N j ^ (b + 1) * (∏ i ∈ Finset.range N, (sp N j - ((i : ℝ) + 1) / ((N : ℝ) + 1))) *
      (sp N (j + 1) ^ (b + 1) *
        ∏ i ∈ Finset.range N, (sp N (j + 1) - ((i : ℝ) + 1) / ((N : ℝ) + 1))) =
      (sp N j * sp N (j + 1)) ^ (b + 1) * ∏ i ∈ Finset.range N,
        ((sp N j - ((i : ℝ) + 1) / ((N : ℝ) + 1)) *
          (sp N (j + 1) - ((i : ℝ) + 1) / ((N : ℝ) + 1))) := by
    rw [Finset.prod_mul_distrib, mul_pow]; ring
  rw [e]
  apply mul_neg_of_pos_of_neg
  · have := sp_pos N j; have := sp_pos N (j + 1); positivity
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hj)]
    apply mul_neg_of_neg_of_pos
    · rw [term_eq]
      apply div_neg_of_neg_of_pos
      · norm_num
      · positivity
    · apply Finset.prod_pos
      intro i hi
      rw [Finset.mem_erase] at hi
      rw [term_eq]
      apply div_pos _ (by positivity)
      have : 1 ≤ ((j : ℝ) - i) ^ 2 := by
        rcases lt_or_gt_of_ne hi.1 with h | h
        · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
          nlinarith
        · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
          nlinarith
      linarith

theorem eval_ne (N b j : ℕ) : (qp N b).eval (sp N j) ≠ 0 := by
  rw [eval_qp]
  apply mul_ne_zero (pow_ne_zero _ (sp_pos N j).ne')
  rw [Finset.prod_ne_zero_iff]
  intro i _
  rw [diff_eq]
  apply div_ne_zero _ (by positivity)
  intro h
  have h2 : (2 * j : ℝ) = 2 * i + 1 := by linarith
  have h3 : (2 * j : ℕ) = 2 * i + 1 := by exact_mod_cast h2
  omega

noncomputable def Cc (N b : ℕ) : ℝ := ∑ j ∈ (qp N b).support, |(qp N b).coeff j|

noncomputable def mm (N b : ℕ) : ℝ :=
  (Finset.range (N + 1)).inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero N)) (fun j => |(qp N b).eval (sp N j)|)

noncomputable def mu (N b : ℕ) : ℝ := min (mm N b / Cc N b) 1

theorem mm_pos (N b : ℕ) : 0 < mm N b := by
  unfold mm
  rw [Finset.lt_inf'_iff]
  intro j _
  exact abs_pos.2 (eval_ne N b j)

theorem Cc_pos (N b : ℕ) : 0 < Cc N b := by
  have hq : qp N b ≠ 0 := by
    intro h
    have := eval_ne N b 0
    rw [h] at this
    simp at this
  unfold Cc
  apply Finset.sum_pos
  · intro j hj
    exact abs_pos.2 (mem_support_iff.1 hj)
  · exact Polynomial.support_nonempty.2 hq

theorem mu_pos (N b : ℕ) : 0 < mu N b :=
  lt_min (div_pos (mm_pos N b) (Cc_pos N b)) one_pos

theorem mu_le_one (N b : ℕ) : mu N b ≤ 1 := min_le_right _ _

theorem mu_bound {N b j : ℕ} (hj : j ≤ N) : mu N b * Cc N b ≤ |(qp N b).eval (sp N j)| := by
  have h1 : mu N b ≤ mm N b / Cc N b := min_le_left _ _
  have h2 : mm N b ≤ |(qp N b).eval (sp N j)| :=
    Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  have h3 := Cc_pos N b
  calc mu N b * Cc N b ≤ mm N b / Cc N b * Cc N b := mul_le_mul_of_nonneg_right h1 h3.le
    _ = mm N b := by field_simp
    _ ≤ _ := h2

theorem natDegree_qp (N b : ℕ) : (qp N b).natDegree ≤ b + 1 + N := by
  unfold qp
  apply le_trans natDegree_mul_le
  have h1 : (X ^ (b + 1) : ℝ[X]).natDegree ≤ b + 1 := natDegree_X_pow_le _
  have h2 : (∏ i ∈ Finset.range N, (X - C (((i : ℝ) + 1) / ((N : ℝ) + 1)))).natDegree ≤ N := by
    have h4 := natDegree_prod_le (s := Finset.range N)
      (f := fun i : ℕ => (X - C (((i : ℝ) + 1) / ((N : ℝ) + 1))))
    refine h4.trans ?_
    have h5 := Finset.sum_le_card_nsmul (Finset.range N)
      (fun i : ℕ => (X - C (((i : ℝ) + 1) / ((N : ℝ) + 1))).natDegree) 1
      (fun i _ => natDegree_X_sub_C_le _)
    simpa using h5
  omega

theorem support_qp {N b j : ℕ} (hj : j ∈ (qp N b).support) : b < j ∧ j ≤ b + 1 + N := by
  constructor
  · rw [mem_support_iff] at hj
    unfold qp at hj
    rw [coeff_X_pow_mul'] at hj
    by_contra h
    apply hj
    rw [if_neg (by omega)]
  · exact (le_natDegree_of_mem_supp j hj).trans (natDegree_qp N b)

/-! sequences -/

def Nf (a : ℕ → ℕ) (b : ℕ) : ℕ := a (4 * b)

def bs (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bs a k + Nf a (bs a k) + 1

noncomputable def es (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => es a k * mu (Nf a (bs a k)) (bs a k) / 8

noncomputable def ps (a : ℕ → ℕ) (k : ℕ) : ℝ[X] :=
  C (es a k / Cc (Nf a (bs a k)) (bs a k)) * qp (Nf a (bs a k)) (bs a k)

noncomputable def hs (a : ℕ → ℕ) (k : ℕ) : ℝ := es a k * mu (Nf a (bs a k)) (bs a k) / 2

theorem es_pos (a : ℕ → ℕ) : ∀ k, 0 < es a k := by
  intro k
  induction k with
  | zero => simp [es]
  | succ k ih =>
    simp only [es]
    have := mu_pos (Nf a (bs a k)) (bs a k)
    positivity

theorem es_succ_le (a : ℕ → ℕ) (k : ℕ) : es a (k + 1) ≤ es a k * (1 / 8) := by
  simp only [es]
  have h1 := mu_le_one (Nf a (bs a k)) (bs a k)
  have h2 := es_pos a k
  nlinarith

theorem es_geom (a : ℕ → ℕ) (n : ℕ) : ∀ j, es a (n + j) ≤ es a n * (1 / 8) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc es a (n + (j + 1)) = es a (n + j + 1) := by rw [Nat.add_assoc]
      _ ≤ es a (n + j) * (1 / 8) := es_succ_le a _
      _ ≤ es a n * (1 / 8) ^ j * (1 / 8) := by nlinarith
      _ = es a n * (1 / 8) ^ (j + 1) := by ring

end OMA.P_mo_280536

open OMA.P_mo_280536 Polynomial Set in
theorem OMA.solution : type_of% @OMA.S_mo_280536.main := by
  intro a
  refine ⟨bs a, es a, hs a, ps a, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    show bs a k < bs a k + Nf a (bs a k) + 1
    omega
  · intro k
    refine ⟨es_pos a k, ?_⟩
    unfold hs
    have := es_pos a k
    have := mu_pos (Nf a (bs a k)) (bs a k)
    positivity
  · intro k j hj
    have hj' : j ∈ (qp (Nf a (bs a k)) (bs a k)).support := by
      rw [mem_support_iff] at hj ⊢
      unfold ps at hj
      rw [coeff_C_mul] at hj
      exact right_ne_zero_of_mul hj
    have := support_qp hj'
    refine ⟨this.1, ?_⟩
    show j ≤ bs a k + Nf a (bs a k) + 1
    omega
  · intro k
    set N := Nf a (bs a k)
    set b := bs a k
    have hc : 0 < es a k / Cc N b := div_pos (es_pos a k) (Cc_pos N b)
    have hsub : (ps a k).support ⊆ (qp N b).support := by
      intro j hj
      rw [mem_support_iff] at hj ⊢
      unfold ps at hj
      rw [coeff_C_mul] at hj
      exact right_ne_zero_of_mul hj
    calc ∑ j ∈ (ps a k).support, |(ps a k).coeff j|
        ≤ ∑ j ∈ (qp N b).support, |(ps a k).coeff j| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = ∑ j ∈ (qp N b).support, (es a k / Cc N b) * |(qp N b).coeff j| := by
          apply Finset.sum_congr rfl
          intro j _
          unfold ps
          rw [coeff_C_mul, abs_mul, abs_of_pos hc]
      _ = es a k := by
          rw [← Finset.mul_sum]
          show es a k / Cc N b * Cc N b = es a k
          exact div_mul_cancel₀ _ (Cc_pos N b).ne'
  · intro k r hr hrb
    set N := Nf a (bs a k) with hN
    set b := bs a k
    set c := es a k / Cc N b with hcdef
    have hc : 0 < c := div_pos (es_pos a k) (Cc_pos N b)
    have hevalp : ∀ t, (ps a k).eval t = c * (qp N b).eval t := by
      intro t; unfold ps; rw [eval_mul, eval_C]
    have hbig : ∀ j ≤ N, hs a k < |c * (qp N b).eval (sp N j)| := by
      intro j hj
      rw [abs_mul, abs_of_pos hc]
      have h1 := mu_bound (b := b) hj
      have h2 := es_pos a k
      have h3 := mu_pos N b
      have h4 := Cc_pos N b
      have hcC : c * Cc N b = es a k := div_mul_cancel₀ _ (Cc_pos N b).ne'
      have e : c * (mu N b * Cc N b) = 2 * hs a k := by
        unfold hs
        linear_combination (mu N b) * hcC
      have h5 : c * (mu N b * Cc N b) ≤ c * |(qp N b).eval (sp N j)| :=
        mul_le_mul_of_nonneg_left h1 hc.le
      have h6 : 0 < hs a k := by unfold hs; positivity
      linarith
    have hsp : ∀ j ≤ N, sp N j ∈ Ioo (0 : ℝ) 1 := fun j hj => ⟨sp_pos N j, sp_lt_one hj⟩
    have hzero : ∀ j : Fin N, ∃ z ∈ Ioo (sp N j) (sp N (j + 1)),
        (ps a k).eval z + r z = 0 := by
      intro j
      have hj1 : (j : ℕ) ≤ N := j.2.le
      have hj2 : (j : ℕ) + 1 ≤ N := j.2
      have hcont : ContinuousOn (fun t => (ps a k).eval t + r t) (Icc (sp N j) (sp N (j + 1))) := by
        apply ContinuousOn.add (ps a k).continuous.continuousOn
        apply hr.mono
        intro t ht
        exact ⟨lt_of_lt_of_le (sp_pos N j) ht.1, lt_of_le_of_lt ht.2 (sp_lt_one hj2)⟩
      have hle : sp N j ≤ sp N (j + 1) := (sp_lt_sp N j).le
      have hneg := prod_neg (b := b) (N := N) j.2
      have hr1 := hrb _ (hsp _ hj1)
      have hr2 := hrb _ (hsp _ hj2)
      have hb1 := hbig _ hj1
      have hb2 := hbig _ hj2
      rcases lt_or_gt_of_ne (eval_ne N b j) with hpos | hpos
      · -- eval at j negative, at j+1 positive
        have hq2 : 0 < (qp N b).eval (sp N (j + 1)) := by
          by_contra hh; push Not at hh; nlinarith
        rw [abs_of_neg (mul_neg_of_pos_of_neg hc hpos)] at hb1
        rw [abs_of_pos (mul_pos hc hq2)] at hb2
        have hlo : c * (qp N b).eval (sp N j) + r (sp N j) < 0 := by
          have := (abs_le.1 hr1).2; linarith
        have hhi : 0 < c * (qp N b).eval (sp N (j + 1)) + r (sp N (j + 1)) := by
          have := (abs_le.1 hr2).1; linarith
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hle hcont ⟨by simpa [hevalp] using hlo,
          by simpa [hevalp] using hhi⟩
        exact ⟨z, hz, hz0⟩
      · have hq2 : (qp N b).eval (sp N (j + 1)) < 0 := by
          by_contra hh; push Not at hh; nlinarith
        rw [abs_of_pos (mul_pos hc hpos)] at hb1
        rw [abs_of_neg (mul_neg_of_pos_of_neg hc hq2)] at hb2
        have hlo : 0 < c * (qp N b).eval (sp N j) + r (sp N j) := by
          have := (abs_le.1 hr1).1; linarith
        have hhi : c * (qp N b).eval (sp N (j + 1)) + r (sp N (j + 1)) < 0 := by
          have := (abs_le.1 hr2).2; linarith
        obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo' hle hcont ⟨by simpa [hevalp] using hhi,
          by simpa [hevalp] using hlo⟩
        exact ⟨z, hz, hz0⟩
    choose z hz hz0 using hzero
    have hinj : Function.Injective z := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 := (hz i).2
        have h2 := (hz j).1
        have h3 : sp N ((i : ℕ) + 1) ≤ sp N j := sp_mono (by exact h)
        rw [hij] at h1
        linarith
      · have h1 := (hz j).2
        have h2 := (hz i).1
        have h3 : sp N ((j : ℕ) + 1) ≤ sp N i := sp_mono (by exact h)
        rw [← hij] at h1
        linarith
    have hsub : range z ⊆ {t ∈ Ioo (0 : ℝ) 1 | (ps a k).eval t + r t = 0} := by
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨lt_trans (sp_pos N j) (hz j).1, lt_trans (hz j).2 (sp_lt_one j.2)⟩, hz0 j⟩
    calc (a (4 * b) : ℕ∞) = ENat.card (Fin N) := by simp [N, Nf, b]
      _ ≤ (range z).encard := hinj.encard_range
      _ ≤ _ := Set.encard_le_encard hsub
  · have hg : Summable (fun k : ℕ => (1 / 8 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun k => (es_pos a k).le) (fun k => ?_) hg
    calc es a k = es a (0 + k) := by rw [Nat.zero_add]
      _ ≤ es a 0 * (1 / 8) ^ k := es_geom a 0 k
      _ = (1 / 8) ^ k := by simp [es]
  · intro n
    have hg : Summable (fun j : ℕ => es a (n + 1) * (1 / 8 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hf : Summable (fun j : ℕ => es a (n + 1 + j)) :=
      Summable.of_nonneg_of_le (fun j => (es_pos a _).le) (fun j => es_geom a (n + 1) j) hg
    have h1 : (∑' j : ℕ, es a (n + 1 + j)) ≤ ∑' j : ℕ, es a (n + 1) * (1 / 8 : ℝ) ^ j :=
      Summable.tsum_le_tsum (fun j => es_geom a (n + 1) j) hf hg
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
    have e : es a (n + 1) = es a n * mu (Nf a (bs a n)) (bs a n) / 8 := rfl
    have h2 := es_pos a n
    have h3 := mu_pos (Nf a (bs a n)) (bs a n)
    unfold hs
    rw [e] at h1
    have h4 : 0 < es a n * mu (Nf a (bs a n)) (bs a n) := mul_pos h2 h3
    calc (∑' j : ℕ, es a (n + 1 + j))
        ≤ es a n * mu (Nf a (bs a n)) (bs a n) / 8 * (1 - 1 / 8)⁻¹ := h1
      _ < es a n * mu (Nf a (bs a n)) (bs a n) / 2 := by nlinarith
