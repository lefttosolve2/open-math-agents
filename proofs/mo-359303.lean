import OMAStatements.S_mo_359303
import Mathlib

open MeasureTheory Set Filter Topology

namespace OMA.P359303

open OMA.S_mo_359303

noncomputable def T1 (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

noncomputable def V (x : ℝ) : ℝ := -3 * max 0 (1 - |x|)

noncomputable def I (a b : ℝ) (x : ℝ) : ℝ := (Ioo a b).indicator (fun _ => (1 : ℝ)) x

noncomputable def D1 (x : ℝ) : ℝ := I 0 1 x - I 1 2 x

noncomputable def D2 (x : ℝ) : ℝ := 3 * (I 0 1 x - I (-1) 0 x)

lemma I_memLp (a b : ℝ) : MemLp (I a b) 2 volume :=
  memLp_indicator_const 2 measurableSet_Ioo 1 (Or.inr (by simp [Real.volume_Ioo]))

lemma I_int (a b : ℝ) : Integrable (I a b) volume :=
  memLp_one_iff_integrable.1
    (memLp_indicator_const 1 measurableSet_Ioo 1 (Or.inr (by simp [Real.volume_Ioo])))

lemma I_def (a b x : ℝ) : I a b x = if a < x ∧ x < b then 1 else 0 := by
  simp only [I, Set.indicator, mem_Ioo]

lemma ftc (f f' : ℝ → ℝ) (s : Set ℝ) (hs : s.Countable) (hc : Continuous f)
    (hd : ∀ x ∉ s, HasDerivAt f (f' x) x) (hi : Integrable f' volume) :
    ∀ a b, f b - f a = ∫ x in a..b, f' x := by
  have key : ∀ a b, a ≤ b → f b - f a = ∫ x in a..b, f' x := by
    intro a b hab
    rw [integral_eq_of_hasDerivAt_off_countable_of_le f f' hab hs hc.continuousOn
      (fun x hx => hd x hx.2) hi.intervalIntegrable]
  intro a b
  rcases le_total a b with h | h
  · exact key a b h
  · rw [intervalIntegral.integral_symm, ← key b a h]
    ring

lemma T1_cont : Continuous T1 := by unfold T1; fun_prop

lemma V_cont : Continuous V := by unfold V; fun_prop

lemma T1_deriv (x : ℝ) (hx : x ∉ ({0, 1, 2} : Set ℝ)) : HasDerivAt T1 (D1 x) x := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨h0, h1, h2⟩ := hx
  rcases lt_or_gt_of_ne h0 with hx0 | hx0
  · have e : T1 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp only [mem_Iio] at hy
      unfold T1; rw [abs_of_neg (by linarith)]; simp; linarith
    have hD : D1 x = 0 := by
      rw [D1, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · have e : T1 =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      simp only [mem_Ioo] at hy
      unfold T1; rw [abs_of_neg (by linarith)]; rw [max_eq_right (by linarith)]; ring
    have hD : D1 x = 1 := by
      rw [D1, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]; exact (hasDerivAt_id x).congr_of_eventuallyEq e
  rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · have e : T1 =ᶠ[𝓝 x] fun y => 2 - y := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      simp only [mem_Ioo] at hy
      unfold T1; rw [abs_of_pos (by linarith)]; rw [max_eq_right (by linarith)]; ring
    have hD : D1 x = -1 := by
      rw [D1, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]
    exact ((hasDerivAt_id x).const_sub 2).congr_of_eventuallyEq e
  · have e : T1 =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx2] with y hy
      simp only [mem_Ioi] at hy
      unfold T1; rw [abs_of_pos (by linarith)]; simp; linarith
    have hD : D1 x = 0 := by
      rw [D1, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e

lemma V_deriv (x : ℝ) (hx : x ∉ ({-1, 0, 1} : Set ℝ)) : HasDerivAt V (D2 x) x := by
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨h0, h1, h2⟩ := hx
  rcases lt_or_gt_of_ne h0 with hx0 | hx0
  · have e : V =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx0] with y hy
      simp only [mem_Iio] at hy
      unfold V; rw [abs_of_neg (by linarith)]; rw [max_eq_left (by linarith)]; ring
    have hD : D2 x = 0 := by
      rw [D2, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : -1 < x ∧ x < 0 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · have e : V =ᶠ[𝓝 x] fun y => -3 * (1 + y) := by
      filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
      simp only [mem_Ioo] at hy
      unfold V; rw [abs_of_neg (by linarith)]; rw [max_eq_right (by linarith)]; ring
    have hD : D2 x = -3 := by
      rw [D2, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : -1 < x ∧ x < 0 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]
    have := ((hasDerivAt_id x).const_add 1).const_mul (-3 : ℝ)
    simp only [mul_one] at this
    exact this.congr_of_eventuallyEq e
  rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · have e : V =ᶠ[𝓝 x] fun y => -3 * (1 - y) := by
      filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
      simp only [mem_Ioo] at hy
      unfold V; rw [abs_of_pos (by linarith)]; rw [max_eq_right (by linarith)]
    have hD : D2 x = 3 := by
      rw [D2, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : -1 < x ∧ x < 0 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]
    have := ((hasDerivAt_id x).const_sub 1).const_mul (-3 : ℝ)
    have h3 : (3 : ℝ) = -3 * -1 := by norm_num
    rw [h3]
    exact this.congr_of_eventuallyEq e
  · have e : V =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx2] with y hy
      simp only [mem_Ioi] at hy
      unfold V; rw [abs_of_pos (by linarith)]; rw [max_eq_left (by linarith)]; ring
    have hD : D2 x = 0 := by
      rw [D2, I_def, I_def]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : -1 < x ∧ x < 0 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
    rw [hD]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e

lemma D1_int : Integrable D1 volume := (I_int 0 1).sub (I_int 1 2)

lemma D2_int : Integrable D2 volume := ((I_int 0 1).sub (I_int (-1) 0)).const_mul 3

lemma T1_supp : HasCompactSupport T1 := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun x hx => ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  unfold T1
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]; rw [max_eq_left (by linarith)]
  · rw [abs_of_pos (by linarith)]; rw [max_eq_left (by linarith)]

lemma V_supp : HasCompactSupport V := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  unfold V
  rcases hx with hx | hx
  · rw [abs_of_neg (by linarith)]; rw [max_eq_left (by linarith)]; ring
  · rw [abs_of_pos (by linarith)]; rw [max_eq_left (by linarith)]; ring

lemma T1_H1 : InH1 T1 D1 :=
  ⟨T1_cont.memLp_of_hasCompactSupport T1_supp, (I_memLp 0 1).sub (I_memLp 1 2),
    ftc T1 D1 {0, 1, 2} (by simp) T1_cont T1_deriv D1_int⟩

lemma V_H1 : InH1 V D2 :=
  ⟨V_cont.memLp_of_hasCompactSupport V_supp, ((I_memLp 0 1).sub (I_memLp (-1) 0)).const_mul 3,
    ftc V D2 {-1, 0, 1} (by simp) V_cont V_deriv D2_int⟩

lemma zero_H1 : InH1 (fun _ => (0 : ℝ)) (fun _ => 0) :=
  ⟨MemLp.zero' , MemLp.zero', fun a b => by simp⟩

noncomputable def φ (x : ℝ) : ℝ := max x 0

lemma φT1 : φ ∘ T1 = T1 := by
  funext x; simp only [Function.comp, φ]; exact max_eq_left (le_max_left _ _)

lemma φV : φ ∘ V = fun _ => 0 := by
  funext x; simp only [Function.comp, φ]; apply max_eq_right
  unfold V; nlinarith [le_max_left (0 : ℝ) (1 - |x|)]

lemma volI (a b : ℝ) (h : a ≤ b) : ∫ x, I a b x = b - a := by
  unfold I
  rw [integral_indicator_const _ measurableSet_Ioo]
  simp [Real.volume_Ioo, Measure.real, h]

lemma pair1 : pairing D1 (fun _ => 0) D1 (fun _ => 0) = -2 := by
  unfold pairing
  have e : (fun x => (D1 x - 0) * (D1 x - 0)) = fun x => I 0 1 x + I 1 2 x := by
    funext x
    simp only [D1, I_def]
    by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
  rw [e, integral_add (I_int 0 1) (I_int 1 2), volI 0 1 (by norm_num), volI 1 2 (by norm_num)]
  norm_num

lemma pair2 : pairing D1 (fun _ => 0) D1 D2 = 1 := by
  unfold pairing
  have e : (fun x => (D1 x - 0) * (D1 x - D2 x)) = fun x => -2 * I 0 1 x + I 1 2 x := by
    funext x
    simp only [D1, D2, I_def]
    by_cases h3 : -1 < x ∧ x < 0
    · have h1 : ¬ (0 < x ∧ x < 1) := fun h => by linarith [h.1, h3.2]
      have h2 : ¬ (1 < x ∧ x < 2) := fun h => by linarith [h.1, h3.2]
      simp only [h1, h2, h3, if_false]; norm_num
    · simp only [h3, if_false]
      by_cases h1 : 0 < x ∧ x < 1 <;> by_cases h2 : 1 < x ∧ x < 2 <;> simp only [h1, h2, if_false] <;>
        first | linarith [h1.1, h1.2, h2.1, h2.2] | linarith [h1.1, h1.2] | linarith [h2.1, h2.2] |
          (exfalso; apply h1; constructor <;> linarith) | (exfalso; apply h2; constructor <;> linarith) | norm_num
  rw [e, integral_add ((I_int 0 1).const_mul _) (I_int 1 2), integral_const_mul,
    volI 0 1 (by norm_num), volI 1 2 (by norm_num)]
  norm_num

theorem disproof : ¬ (type_of% @OMA.S_mo_359303.main) := by
  intro h
  have hmono : Monotone φ := fun a b hab => max_le_max hab le_rfl
  have hlip : ∃ K, LipschitzWith K φ := ⟨1, LipschitzWith.id.max_const 0⟩
  rcases h φ hmono hlip (by simp [φ]) with h | h
  · have := h T1 D1 (fun _ => 0) (fun _ => 0) D1 (fun _ => 0) T1_H1 zero_H1
      (by rw [φT1]; exact T1_H1)
      (by
        have : φ ∘ (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by funext x; simp [φ]
        rw [this]; exact zero_H1)
    rw [pair1] at this; norm_num at this
  · have := h T1 D1 V D2 D1 (fun _ => 0) T1_H1 V_H1 (by rw [φT1]; exact T1_H1)
      (by rw [φV]; exact zero_H1)
    rw [pair2] at this; norm_num at this

end OMA.P359303

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359303.main) := OMA.P359303.disproof
