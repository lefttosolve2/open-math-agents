import OMAStatements.S_mo_88382
import Mathlib

namespace OMA.X_mo_88382

open OMA.S_mo_88382 Finset
open scoped BigOperators ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def survival (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin t → I,
    if (∑ i, min (d i) (hits w i)) < k then ∏ j, p (w j) else 0

noncomputable def validSum (p : I → ℝ≥0∞) (d : I → ℕ)
    (f : (I → ℕ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i, if d i = 0 then 0 else p i * f (takeOne d i)

lemma hits_cons {t : ℕ} (i : I) (w : Fin t → I) (j : I) :
    hits (Fin.cons i w) j = (if i = j then 1 else 0) + hits w j := by
  rw [hits, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hits]

lemma capped_cons {t : ℕ} (d : I → ℕ) (i : I) (w : Fin t → I) :
    (∑ j, min (d j) (hits (Fin.cons i w) j)) =
      if d i = 0 then ∑ j, min (d j) (hits w j)
      else 1 + ∑ j, min (takeOne d i j) (hits w j) := by
  by_cases hi : d i = 0
  · rw [if_pos hi]
    apply sum_congr rfl
    intro j _
    by_cases hj : i = j
    · subst j
      simp [hi]
    · simp [hits_cons, hj]
  · rw [if_neg hi]
    have e : ∀ j, min (d j) (hits (Fin.cons i w) j) =
        (if i = j then 1 else 0) + min (takeOne d i j) (hits w j) := by
      intro j
      by_cases hj : i = j
      · subst j
        simp only [hits_cons, if_true, takeOne, Function.update_self]
        omega
      · simp [hits_cons, hj, takeOne, Function.update_of_ne (Ne.symm hj)]
    simp_rw [e]
    rw [sum_add_distrib]
    simp

lemma survival_zero_time (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    survival p (k + 1) d 0 = 1 := by
  simp [survival, hits]

lemma survival_zero_target (p : I → ℝ≥0∞) (d : I → ℕ) (t : ℕ) :
    survival p 0 d t = 0 := by simp [survival]

lemma survival_succ (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) (t : ℕ) :
    survival p (k + 1) d (t + 1) =
      rejected p d * survival p (k + 1) d t +
      validSum p d (fun c => survival p k c t) := by
  unfold survival at ⊢
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => I)) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [capped_cons]
  unfold rejected validSum
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : d i = 0
  · simp only [hi, if_true, add_zero]
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp
  · simp only [hi, if_false, zero_mul, zero_add]
    rw [mul_sum]
    apply sum_congr rfl
    intro w _
    have hlt (l : ℕ) : 1 + l < k + 1 ↔ l < k := by omega
    simp only [hlt]
    split_ifs <;> simp

lemma valid_tsum (p : I → ℝ≥0∞) (d : I → ℕ) (f : ℕ → (I → ℕ) → ℝ≥0∞) :
    (∑' t, validSum p d (f t)) = validSum p d (fun c => ∑' t, f t c) := by
  unfold validSum
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply sum_congr rfl
  intro i _
  by_cases hi : d i = 0 <;> simp [hi, ENNReal.tsum_mul_left]

lemma mean_eq (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ) :
    drawMean p (k + 1) d =
      1 + rejected p d * drawMean p (k + 1) d + validSum p d (drawMean p k) := by
  change (∑' t, survival p (k + 1) d t) =
    1 + rejected p d * (∑' t, survival p (k + 1) d t) + validSum p d (drawMean p k)
  nth_rw 1 [tsum_eq_zero_add' ENNReal.summable]
  rw [survival_zero_time]
  simp_rw [survival_succ, ENNReal.tsum_add, ENNReal.tsum_mul_left, valid_tsum]
  rw [add_assoc]
  rfl

lemma chance_split (p : I → ℝ≥0∞) (d : I → ℕ) :
    rejected p d + validSum p d (fun _ => 1) = ∑ i, p i := by
  unfold rejected validSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : d i = 0 <;> simp [h]

lemma rejected_le_one {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1) (d : I → ℕ) :
    rejected p d ≤ 1 := by
  rw [← hp]
  apply sum_le_sum
  intro i _
  split_ifs <;> simp

lemma prob_ne_top {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1) (i : I) : p i ≠ ∞ := by
  apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ∞)
  rw [← hp]
  exact single_le_sum (fun _ _ => zero_le) (mem_univ i)

lemma no_valid_of_rejected_one {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1)
    {d : I → ℕ} (hr : rejected p d = 1) {i : I} (hd : d i ≠ 0) : p i = 0 := by
  have h := chance_split p d
  rw [hp, hr] at h
  have hz : validSum p d (fun _ => 1) = 0 :=
    (ENNReal.add_right_inj ENNReal.one_ne_top).mp (h.trans (add_zero _).symm)
  apply le_antisymm _ zero_le
  rw [← hz]
  unfold validSum
  have hi := single_le_sum (f := fun j => if d j = 0 then 0 else p j * 1)
    (fun _ _ => zero_le) (mem_univ i)
  simpa [hd] using hi

lemma mean_one_rejected {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1)
    {d : I → ℕ} (hr : rejected p d = 1) (k : ℕ) :
    drawMean p (k + 1) d = ∞ := by
  have hz (f : (I → ℕ) → ℝ≥0∞) : validSum p d f = 0 := by
    unfold validSum
    apply sum_eq_zero
    intro i _
    by_cases hi : d i = 0
    · simp [hi]
    · simp [hi, no_valid_of_rejected_one hp hr hi]
  have h (t : ℕ) : survival p (k + 1) d t = 1 := by
    induction t with
    | zero => exact survival_zero_time p k d
    | succ t ih => simp [survival_succ, ih, hr, hz]
  change (∑' t, survival p (k + 1) d t) = ∞
  simp_rw [h]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

lemma mean_of_rejected_lt_one (p : I → ℝ≥0∞) (k : ℕ) (d : I → ℕ)
    (hr : rejected p d < 1) :
    drawMean p (k + 1) d =
      (1 - rejected p d)⁻¹ * (1 + validSum p d (drawMean p k)) := by
  let r := rejected p d
  let u := drawMean p (k + 1) d
  let b := validSum p d (drawMean p k)
  let c := (1 - r)⁻¹ * (1 + b)
  have heq : u = 1 + r * u + b := mean_eq p k d
  have hr0 : 1 - r ≠ 0 := (tsub_pos_of_lt hr).ne'
  have hrt : 1 - r ≠ ∞ := ENNReal.sub_ne_top ENNReal.one_ne_top
  change u = c
  by_cases hb : b = ∞
  · rw [hb, add_top] at heq
    rw [heq]
    simp [c, hb, ENNReal.mul_eq_top, hrt]
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hr0)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hb⟩)
  have hcm : (1 - r) * c = 1 + b := ENNReal.mul_inv_cancel_left hr0 hrt
  have hcfix : 1 + r * c + b = c := by
    calc
      1 + r * c + b = (1 + b) + r * c := by ac_rfl
      _ = (1 - r + r) * c := by rw [add_mul, hcm]
      _ = c := by rw [tsub_add_cancel_of_le hr.le, one_mul]
  have hsum (n : ℕ) : ∑ t ∈ range n, survival p (k + 1) d t ≤ c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ', survival_zero_time]
      simp_rw [survival_succ]
      rw [sum_add_distrib, ← mul_sum]
      calc
        _ ≤ (r * c + b) + 1 := by
          apply add_le_add_left
          apply add_le_add
          · exact mul_le_mul_right ih _
          · exact (ENNReal.sum_le_tsum _).trans_eq (valid_tsum p d _)
        _ = c := by rw [add_comm, ← add_assoc, hcfix]
  have hu : u ≠ ∞ := ne_top_of_le_ne_top hc (ENNReal.tsum_le_of_sum_range_le hsum)
  have hsub : (1 - r) * u = 1 + b := by
    rw [ENNReal.sub_mul (fun _ _ => hu), one_mul]
    apply ENNReal.sub_eq_of_eq_add (ENNReal.mul_ne_top (hr.trans_le (by simp)).ne hu)
    change u = 1 + b + r * u
    exact heq.trans (by ac_rfl)
  exact (ENNReal.inv_mul_cancel_left hr0 hrt).symm.trans (congrArg _ hsub)

lemma mean_recursion {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1) (k : ℕ) (d : I → ℕ) :
    drawMean p (k + 1) d =
      (1 - rejected p d)⁻¹ * (1 + validSum p d (drawMean p k)) := by
  rcases lt_or_eq_of_le (rejected_le_one hp d) with h | h
  · exact mean_of_rejected_lt_one p k d h
  · rw [mean_one_rejected hp h, h]
    simp [ENNReal.mul_eq_top]

lemma capacity_drop (p : I → ℝ≥0∞) (d : I → ℕ) (i : I)
    (hp : p i ≠ 0) (hd : d i ≠ 0) :
    capacity p d = capacity p (takeOne d i) + 1 := by
  unfold capacity
  have e (j : I) : (if p j = 0 then 0 else d j) =
      (if p j = 0 then 0 else takeOne d i j) + (if j = i then 1 else 0) := by
    by_cases h : j = i
    · subst j
      simp [hp, takeOne]
      omega
    · simp [h, takeOne, Function.update_of_ne h]
  simp_rw [e]
  rw [sum_add_distrib]
  simp

lemma drawMean_value {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1) (k : ℕ) (d : I → ℕ) :
    drawMean p k d = value p k d := by
  induction k generalizing d with
  | zero => simp [drawMean, value]
  | succ k ih =>
    rw [mean_recursion hp]
    simp_rw [validSum, ih, value]

lemma drawMean_finite {p : I → ℝ≥0∞} (hp : ∑ i, p i = 1) (k : ℕ) (d : I → ℕ) :
    drawMean p k d ≠ ∞ ↔ k ≤ capacity p d := by
  induction k generalizing d with
  | zero => simp [drawMean, hits]
  | succ k ih =>
    by_cases he : ∃ i, p i ≠ 0 ∧ d i ≠ 0
    · obtain ⟨i, hpi, hdi⟩ := he
      have hr : rejected p d < 1 := lt_of_le_of_ne (rejected_le_one hp d)
        (fun h => hpi (no_valid_of_rejected_one hp h hdi))
      rw [mean_recursion hp]
      have hrt : (1 - rejected p d)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hr).ne'
      have hr0 : (1 - rejected p d)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr (ENNReal.sub_ne_top ENNReal.one_ne_top)
      constructor
      · intro h
        have hav : validSum p d (drawMean p k) ≠ ∞ := by
          intro h'
          exact h (by simp [h', ENNReal.mul_eq_top, hr0])
        have hi := ENNReal.sum_ne_top.mp hav i (mem_univ _)
        rw [if_neg hdi] at hi
        have hi' := (ih (takeOne d i)).mp (ENNReal.lt_top_of_mul_ne_top_right hi hpi).ne
        rw [capacity_drop p d i hpi hdi]
        omega
      · intro h
        refine ENNReal.mul_ne_top hrt (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩)
        apply ENNReal.sum_ne_top.mpr
        intro j _
        by_cases hdj : d j = 0
        · simp [hdj]
        · rw [if_neg hdj]
          by_cases hpj : p j = 0
          · simp [hpj]
          · apply ENNReal.mul_ne_top (prob_ne_top hp j)
            apply (ih (takeOne d j)).mpr
            have := capacity_drop p d j hpj hdj
            omega
    · have hpj (j : I) (hj : d j ≠ 0) : p j = 0 := by
        by_contra h
        exact he ⟨j, h, hj⟩
      have hcap : capacity p d = 0 := by
        unfold capacity
        apply sum_eq_zero
        intro j _
        by_cases hj : d j = 0
        · simp [hj]
        · simp [hpj j hj]
      have hr : rejected p d = 1 := by
        rw [← hp]
        unfold rejected
        apply sum_congr rfl
        intro j _
        by_cases hj : d j = 0 <;> simp [hj, hpj]
      simp [mean_one_rejected hp hr, hcap]

end OMA.X_mo_88382

open OMA.S_mo_88382 OMA.X_mo_88382

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L p d N hp _ _ _
  exact ⟨drawMean_value hp N d, drawMean_finite hp N d⟩
