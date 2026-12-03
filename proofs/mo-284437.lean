import OMAStatements.S_mo_284437
import Mathlib

open Filter Topology

namespace OMA.P284437

noncomputable def ell (x : ℝ) : ℝ := 1 + Real.log (1 + x)

noncomputable def FF (p q : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else (min (p:ℝ) q + ell x) / (max (p:ℝ) q + ell x)

lemma one_le_ell {x : ℝ} (hx : 0 < x) : 1 ≤ ell x := by
  unfold ell
  have := Real.log_nonneg (show (1:ℝ) ≤ 1 + x by linarith)
  linarith

lemma ell_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ell x ≤ ell y := by
  unfold ell
  have := Real.log_le_log (show (0:ℝ) < 1 + x by linarith) (show 1 + x ≤ 1 + y by linarith)
  linarith

lemma ell_half {x : ℝ} (hx : 0 < x) : ell x ≤ 1 + ell (x / 2) := by
  unfold ell
  have h1 : Real.log (1 + x) ≤ Real.log (2 * (1 + x / 2)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have := Real.log_two_lt_d9
  linarith

lemma ratio_mono {a b s t : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hs : 0 < s) (hst : s ≤ t) :
    (a + s) / (b + s) ≤ (a + t) / (b + t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hst)]

lemma ratio_exp {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    min u v / max u v = Real.exp (-|Real.log u - Real.log v|) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith [Real.log_le_log hu h]),
      neg_neg, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith [Real.log_le_log hv h]),
      neg_sub, Real.exp_sub, Real.exp_log hu, Real.exp_log hv]

lemma ratio_tri {a b c s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : 0 < s) :
    (min a b + s) / (max a b + s) * ((min b c + s) / (max b c + s)) ≤
      (min a c + s) / (max a c + s) := by
  rw [← min_add_add_right, ← max_add_add_right, ← min_add_add_right, ← max_add_add_right,
    ← min_add_add_right, ← max_add_add_right,
    ratio_exp (by linarith) (by linarith), ratio_exp (by linarith) (by linarith),
    ratio_exp (by linarith) (by linarith), ← Real.exp_add, Real.exp_le_exp]
  have := abs_sub_le (Real.log (a + s)) (Real.log (b + s)) (Real.log (c + s))
  linarith

lemma FF_pos {p q : ℕ} {x : ℝ} (hx : 0 < x) :
    FF p q x = (min (p:ℝ) q + ell x) / (max (p:ℝ) q + ell x) := by
  unfold FF
  rw [if_neg (not_le.mpr hx)]

lemma FF_nonpos {p q : ℕ} {x : ℝ} (hx : x ≤ 0) : FF p q x = 0 := by
  unfold FF
  rw [if_pos hx]

lemma minmax_nonneg (p q : ℕ) : 0 ≤ min (p:ℝ) q ∧ min (p:ℝ) q ≤ max (p:ℝ) q :=
  ⟨le_min (Nat.cast_nonneg p) (Nat.cast_nonneg q), min_le_max⟩

lemma FF_nonneg (p q : ℕ) (x : ℝ) : 0 ≤ FF p q x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [FF_nonpos hx]
  · rw [FF_pos hx]
    have := one_le_ell hx
    have := minmax_nonneg p q
    exact div_nonneg (by linarith) (by linarith)

lemma FF_mono (p q : ℕ) : Monotone (FF p q) := by
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [FF_nonpos hx]; exact FF_nonneg p q y
  · rw [FF_pos hx, FF_pos (lt_of_lt_of_le hx hxy)]
    have := one_le_ell hx
    have := minmax_nonneg p q
    exact ratio_mono this.2 this.1 (by linarith) (ell_mono hx hxy)

lemma FF_self (p : ℕ) {x : ℝ} (hx : 0 < x) : FF p p x = 1 := by
  rw [FF_pos hx, min_self, max_self]
  have := one_le_ell hx
  have : (0:ℝ) ≤ p := Nat.cast_nonneg p
  exact div_self (by linarith)

lemma FF_symm (p q : ℕ) : FF p q = FF q p := by
  funext x
  unfold FF
  rw [min_comm, max_comm]

lemma FF_tri (p q r : ℕ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    FF p q x * FF q r y ≤ FF p r (x + y) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · rw [← hx0, FF_nonpos le_rfl, zero_mul]; exact FF_nonneg _ _ _
  rcases hy.eq_or_lt with hy0 | hy0
  · rw [← hy0, FF_nonpos (p := q) le_rfl, mul_zero]; exact FF_nonneg _ _ _
  have h1 : FF p q x ≤ FF p q (x + y) := FF_mono p q (by linarith)
  have h2 : FF q r y ≤ FF q r (x + y) := FF_mono q r (by linarith)
  have hxy : 0 < x + y := by linarith
  calc FF p q x * FF q r y ≤ FF p q (x + y) * FF q r (x + y) :=
        mul_le_mul h1 h2 (FF_nonneg _ _ _) (FF_nonneg _ _ _)
    _ ≤ FF p r (x + y) := by
        rw [FF_pos hxy, FF_pos hxy, FF_pos hxy]
        exact ratio_tri (Nat.cast_nonneg p) (Nat.cast_nonneg q) (Nat.cast_nonneg r)
          (by linarith [one_le_ell hxy])

lemma FF_contr (p q : ℕ) (x : ℝ) (hx : 0 < x) :
    FF p q x ≤ FF (p + 1) (q + 1) (1 / 2 * x) := by
  have hx2 : 0 < 1 / 2 * x := by positivity
  rw [FF_pos hx, FF_pos hx2]
  push_cast
  rw [min_add_add_right, max_add_add_right]
  have h1 := one_le_ell hx
  have h2 := ell_half hx
  have h3 := minmax_nonneg p q
  have h4 : 1 / 2 * x = x / 2 := by ring
  rw [h4]
  have := ratio_mono h3.2 h3.1 (show 0 < ell x by linarith) h2
  calc _ ≤ _ := this
    _ = _ := by ring

lemma FF_leftcont (p q : ℕ) (x : ℝ) : ContinuousWithinAt (FF p q) (Set.Iio x) x := by
  rcases le_or_gt x 0 with hx | hx
  · exact continuousWithinAt_const.congr
      (fun y hy => FF_nonpos (le_of_lt (lt_of_lt_of_le hy hx))) (FF_nonpos hx)
  · have hell : ContinuousAt ell x := by
      unfold ell
      exact continuousAt_const.add
        ((Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id))
    have h1 := one_le_ell hx
    have h2 := minmax_nonneg p q
    have hc : ContinuousAt (fun y => (min (p:ℝ) q + ell y) / (max (p:ℝ) q + ell y)) x :=
      ContinuousAt.div (continuousAt_const.add hell) (continuousAt_const.add hell)
        (by linarith)
    exact (hc.congr ((eventually_gt_nhds hx).mono (fun y hy => (FF_pos hy).symm))).continuousWithinAt

lemma FF_bot (p q : ℕ) : Tendsto (FF p q) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono (fun _ hy => (FF_nonpos hy).symm))

lemma FF_top (p q : ℕ) : Tendsto (FF p q) atTop (𝓝 1) := by
  have hell : Tendsto ell atTop atTop := by
    unfold ell
    exact tendsto_atTop_add_const_left atTop 1
      (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  have h0 : Tendsto (fun x => (max (p:ℝ) q - min (p:ℝ) q) / (max (p:ℝ) q + ell x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop _ hell)
  have h1 : Tendsto (fun x => 1 - (max (p:ℝ) q - min (p:ℝ) q) / (max (p:ℝ) q + ell x))
      atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h0
  rw [sub_zero] at h1
  refine h1.congr' ((eventually_gt_atTop 0).mono (fun y hy => ?_))
  rw [FF_pos hy]
  have h2 := one_le_ell hy
  have h3 := minmax_nonneg p q
  have h4 : max (p:ℝ) q + ell y ≠ 0 := by linarith
  field_simp
  ring

lemma FF_iff (p q : ℕ) : (∀ x, 0 < x → FF p q x = 1) ↔ p = q := by
  constructor
  · intro h
    have h1 := h 1 one_pos
    rw [FF_pos one_pos] at h1
    have h2 := one_le_ell one_pos
    have h3 := minmax_nonneg p q
    rw [div_eq_one_iff_eq (by linarith)] at h1
    have h4 : min (p:ℝ) q = max (p:ℝ) q := by linarith
    have h5 : (p:ℝ) = q := by
      rcases le_total (p:ℝ) q with h | h
      · rw [min_eq_left h, max_eq_right h] at h4; exact h4
      · rw [min_eq_right h, max_eq_left h] at h4; exact h4.symm
    exact_mod_cast h5
  · rintro rfl x hx
    exact FF_self p hx

lemma key_ineq {a b c B : ℝ} (hc : 1 ≤ c) (hc2 : c ≤ 2) (ha : 0 ≤ a) (hab : a + 1 ≤ b)
    (hb : b ≤ B) : (a + c) / (b + c) ≤ 1 - 1 / (B + 3) := by
  have hB : 0 < B + 3 := by linarith
  have hden : 0 < b + c := by linarith
  rw [div_le_iff₀ hden]
  have h1 : (b + c) / (B + 3) ≤ 1 := by rw [div_le_one hB]; linarith
  have e : (1 - 1 / (B + 3)) * (b + c) = (b + c) - (b + c) / (B + 3) := by ring
  linarith

lemma FF_complete : OMA.S_mo_284437.IsComplete FF := by
  intro u hu
  obtain ⟨M, hM⟩ := hu 1 one_pos (1 / 2) (by norm_num)
  have hc1 : 1 ≤ ell 1 := one_le_ell one_pos
  have hc2 : ell 1 ≤ 2 := by
    unfold ell
    have := Real.log_two_lt_d9
    norm_num
    linarith
  have hB : ∀ m ≥ M, ((u m : ℕ) : ℝ) ≤ 2 * ((u M : ℕ) : ℝ) + 2 := by
    intro m hm
    have h := hM M le_rfl m hm
    have h0 := minmax_nonneg (u M) (u m)
    rw [FF_pos one_pos, gt_iff_lt, lt_div_iff₀ (by linarith)] at h
    have h1 : min ((u M : ℕ) : ℝ) (u m) ≤ u M := min_le_left _ _
    have h2 : ((u m : ℕ) : ℝ) ≤ max ((u M : ℕ) : ℝ) (u m) := le_max_right _ _
    linarith
  have hBnn : (0:ℝ) ≤ 2 * ((u M : ℕ) : ℝ) + 2 := by positivity
  obtain ⟨M', hM'⟩ := hu 1 one_pos (1 / (2 * ((u M : ℕ) : ℝ) + 2 + 3)) (by positivity)
  obtain ⟨K, hK1, hK2⟩ : ∃ K, M ≤ K ∧ M' ≤ K := ⟨max M M', le_max_left _ _, le_max_right _ _⟩
  have hconst : ∀ n ≥ K, u n = u K := by
    intro n hn
    by_contra hne
    have h := hM' n (le_trans hK2 hn) K hK2
    rw [FF_pos one_pos] at h
    have h0 := minmax_nonneg (u n) (u K)
    have hmm : min ((u n : ℕ) : ℝ) (u K) + 1 ≤ max ((u n : ℕ) : ℝ) (u K) := by
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h5 : ((u n : ℕ) : ℝ) + 1 ≤ u K := by exact_mod_cast hlt
        have h6 : ((u n : ℕ) : ℝ) ≤ u K := by linarith
        rw [min_eq_left h6, max_eq_right h6]
        exact h5
      · have h5 : ((u K : ℕ) : ℝ) + 1 ≤ u n := by exact_mod_cast hlt
        have h6 : ((u K : ℕ) : ℝ) ≤ u n := by linarith
        rw [min_eq_right h6, max_eq_left h6]
        exact h5
    have hmaxB : max ((u n : ℕ) : ℝ) (u K) ≤ 2 * ((u M : ℕ) : ℝ) + 2 :=
      max_le (hB n (le_trans hK1 hn)) (hB K hK1)
    have := key_ineq hc1 hc2 h0.1 hmm hmaxB
    linarith
  refine ⟨u K, fun ε hε lam hlam => ⟨K, fun n hn => ?_⟩⟩
  rw [hconst n hn, FF_self _ hε]
  linarith

end OMA.P284437

theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  refine ⟨ℕ, fun a b => a * b, OMA.P284437.FF, fun n => n + 1, ?_, ?_, ?_,
    OMA.P284437.FF_complete, ⟨1 / 2, by norm_num, by norm_num, OMA.P284437.FF_contr⟩,
    fun p => Nat.succ_ne_self p⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact ⟨mul_nonneg ha.1 hb.1, mul_le_one₀ ha.2 hb.1 hb.2⟩
    · intro a _ b _
      exact mul_comm a b
    · intro a ha b hb c hc d hd hac hbd
      exact mul_le_mul hac hbd hb.1 hc.1
    · intro a _ b _ c _
      exact (mul_assoc a b c).symm
    · intro a _
      exact mul_one a
  · exact (continuous_fst.mul continuous_snd).continuousOn
  · exact ⟨fun p q => ⟨OMA.P284437.FF_mono p q, OMA.P284437.FF_leftcont p q,
      OMA.P284437.FF_bot p q, OMA.P284437.FF_top p q⟩,
      fun p q => OMA.P284437.FF_nonpos le_rfl, OMA.P284437.FF_iff, OMA.P284437.FF_symm,
      OMA.P284437.FF_tri⟩
