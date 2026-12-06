import OMAStatements.S_mo_13215

noncomputable section
open MeasureTheory Filter Topology Set Metric

namespace OMA.Disp

abbrev E2 := EuclideanSpace ℝ (Fin 2)

def pt (a b : ℝ) : E2 := !₂[a, b]

@[simp] lemma pt0 (a b : ℝ) : pt a b 0 = a := rfl
@[simp] lemma pt1 (a b : ℝ) : pt a b 1 = b := rfl

lemma norm_le_add (x : E2) : ‖x‖ ≤ |x 0| + |x 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]

lemma abs_le_norm (x : E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this


abbrev Idx := Σ n : ℕ, Fin (2^n) × Fin (2^n)

def sc (n : ℕ) : ℝ := (1/100) * (1/8:ℝ)^n
def cc (n i : ℕ) : ℝ := (2*i+1) / 2^(n+1)
def ctr (k : Idx) : E2 := pt (cc k.1 k.2.1) (cc k.1 k.2.2)
def active (k : Idx) : Prop :=
  ∀ m < k.1, ∀ i j : Fin (2^m), 6 * sc m ≤ ‖ctr k - ctr ⟨m, i, j⟩‖

lemma sc_pos (n : ℕ) : 0 < sc n := by unfold sc; positivity

lemma sc_anti {m n : ℕ} (h : m ≤ n) : sc n ≤ sc m := by
  unfold sc
  have : (1/8:ℝ)^n ≤ (1/8)^m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

lemma sc_le (n : ℕ) : 6 * sc n ≤ 1 / 2^(n+1) := by
  unfold sc
  have h1 : (1/8:ℝ)^n ≤ (1/2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  rw [show (1:ℝ)/2^(n+1) = (1/2)^n/2 by rw [pow_succ, one_div_pow]; field_simp]
  have : (0:ℝ) ≤ (1/8)^n := by positivity
  nlinarith

lemma dyadic_sep {m n : ℕ} (h : m < n) (i i' : ℕ) :
    1 / 2^(n+1) ≤ |cc n i - cc m i'| := by
  unfold cc
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  have hz : ((2*i+1 : ℤ) - (2*i'+1) * 2^(d+1)) ≠ 0 := by
    intro h0
    have : (2:ℤ) ∣ (2*i+1 : ℤ) := by
      rw [show (2*i+1 : ℤ) = (2*i'+1) * 2^(d+1) by linarith]
      exact Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
    omega
  have hz' : (1:ℝ) ≤ |((2*i+1 : ℝ) - (2*i'+1) * 2^(d+1))| := by
    have := Int.one_le_abs hz
    exact_mod_cast this
  have e : (2*i+1:ℝ) / 2^(m+d+1+1) - (2*i'+1) / 2^(m+1)
      = ((2*i+1 : ℝ) - (2*i'+1) * 2^(d+1)) / 2^(m+d+1+1) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(m+d+1+1))]
  exact div_le_div_of_nonneg_right hz' (by positivity)

lemma same_sep {n : ℕ} {i i' : ℕ} (h : i ≠ i') : 1 / 2^n ≤ |cc n i - cc n i'| := by
  unfold cc
  have hz : (1:ℝ) ≤ |(i:ℝ) - i'| := by
    have : ((i:ℤ) - i') ≠ 0 := by omega
    have := Int.one_le_abs this
    exact_mod_cast this
  have e : (2*i+1:ℝ) / 2^(n+1) - (2*i'+1) / 2^(n+1) = ((i:ℝ) - i') / 2^n := by
    rw [pow_succ]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^n)]
  exact div_le_div_of_nonneg_right hz (by positivity)

lemma sep (j k : Idx) (hj : active j) (hk : active k) (hne : j ≠ k) :
    6 * max (sc j.1) (sc k.1) ≤ ‖ctr j - ctr k‖ := by
  obtain ⟨n, i, i2⟩ := j
  obtain ⟨m, l, l2⟩ := k
  rcases lt_trichotomy n m with h | h | h
  · have := hk n h i i2
    rw [max_eq_left (sc_anti h.le), norm_sub_rev]; exact this
  · subst h
    have hne' : i ≠ l ∨ i2 ≠ l2 := by
      by_contra hc; push Not at hc; apply hne; rw [hc.1, hc.2]
    have h6 := sc_le n
    have hp : 1 / 2^(n+1) ≤ 1 / (2:ℝ)^n := by
      apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [max_self]
    rcases hne' with h' | h'
    · have h1 := same_sep (n := n) (Fin.val_injective.ne h')
      have h2 := abs_le_norm (ctr ⟨n, i, i2⟩ - ctr ⟨n, l, l2⟩) 0
      simp only [ctr, PiLp.sub_apply, pt0] at *
      show _ ≤ ‖pt _ _ - pt _ _‖
      linarith
    · have h1 := same_sep (n := n) (Fin.val_injective.ne h')
      have h2 := abs_le_norm (ctr ⟨n, i, i2⟩ - ctr ⟨n, l, l2⟩) 1
      simp only [ctr, PiLp.sub_apply, pt1] at *
      show _ ≤ ‖pt _ _ - pt _ _‖
      linarith
  · have := hj m h l l2
    rw [max_eq_right (sc_anti h.le)]; exact this

def Xs : Set E2 := ⋃ k : Idx, closedBall (ctr k) (20 * sc k.1)
def Aset : Set E2 := ball (pt (1/2) (1/2)) (1/2) \ Xs

lemma coord_approx {y : ℝ} (h0 : 0 < y) (h1 : y < 1) (n : ℕ) :
    ∃ i : Fin (2^n), |y - cc n i| ≤ 1 / 2^(n+1) := by
  have hp : (0:ℝ) < 2^n := by positivity
  set i := ⌊y * 2^n⌋₊ with hi
  have hlt : i < 2^n := by
    have : y * 2^n < (2:ℝ)^n := by nlinarith
    have := Nat.floor_lt (by positivity) |>.mpr (by exact_mod_cast this : y * 2^n < ((2^n : ℕ) : ℝ))
    exact this
  refine ⟨⟨i, hlt⟩, ?_⟩
  have f1 : (i:ℝ) ≤ y * 2^n := Nat.floor_le (by positivity)
  have f2 : y * 2^n < i + 1 := Nat.lt_floor_add_one _
  simp only [cc]
  have e : (2 * (i:ℝ) + 1) / 2^(n+1) = (i + 1/2) / 2^n := by rw [pow_succ]; field_simp
  rw [e, show (1:ℝ)/2^(n+1) = (1/2)/2^n by rw [pow_succ]; field_simp]
  have e2 : y - (i + 1/2) / 2^n = (y * 2^n - (i + 1/2)) / 2^n := by field_simp
  rw [e2, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]; constructor <;> linarith

lemma density {x : E2} (hx : x ∈ Aset) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Idx, active k ∧ ‖x - ctr k‖ < ε ∧ sc k.1 < ε := by
  obtain ⟨hb, hX⟩ := hx
  simp only [Xs, mem_iUnion, mem_closedBall, not_exists, not_le] at hX
  rw [mem_ball] at hb
  have hb0 := abs_le_norm (x - pt (1/2) (1/2)) 0
  have hb1 := abs_le_norm (x - pt (1/2) (1/2)) 1
  simp only [PiLp.sub_apply, pt0, pt1, ← dist_eq_norm] at hb0 hb1
  obtain ⟨hb0, hb0'⟩ := lt_of_le_of_lt hb0 hb |> abs_lt.mp
  obtain ⟨hb1, hb1'⟩ := lt_of_le_of_lt hb1 hb |> abs_lt.mp
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨i, hi⟩ := coord_approx (y := x 0) (by linarith) (by linarith) n
  obtain ⟨j, hj⟩ := coord_approx (y := x 1) (by linarith) (by linarith) n
  have hpn : (1/2:ℝ)^n = 1/2^n := by rw [one_div_pow]
  have h2 : (1:ℝ)/2^(n+1) = (1/2^n)/2 := by rw [pow_succ]; field_simp
  have hxc : ‖x - ctr ⟨n, i, j⟩‖ ≤ 1/2^n := by
    refine (norm_le_add _).trans ?_
    simp only [ctr, PiLp.sub_apply, pt0, pt1]
    linarith
  refine ⟨⟨n, i, j⟩, ?_, by linarith, ?_⟩
  · intro m hm i' j'
    by_cases hc : 1/2^n ≤ 14 * sc m
    · have h1 := hX ⟨m, i', j'⟩
      have h3 := norm_sub_le_norm_sub_add_norm_sub x (ctr ⟨n, i, j⟩) (ctr ⟨m, i', j'⟩)
      rw [dist_eq_norm] at h1
      have h4 : ‖x - ctr ⟨n, i, j⟩‖ = ‖ctr ⟨n, i, j⟩ - x‖ := norm_sub_rev _ _
      have h5 := norm_sub_le_norm_sub_add_norm_sub (ctr ⟨n, i, j⟩) x (ctr ⟨m, i', j'⟩)
      have h6 := norm_sub_le_norm_sub_add_norm_sub x (ctr ⟨n, i, j⟩) (ctr ⟨m, i', j'⟩)
      dsimp only at h1 ⊢
      linarith
    · push Not at hc
      have h1 : 1 / 2^(n+1) ≤ |cc n i - cc m i'| := dyadic_sep hm i i'
      have h3 := abs_le_norm (ctr ⟨n, i, j⟩ - ctr ⟨m, i', j'⟩) 0
      simp only [ctr, PiLp.sub_apply, pt0] at h3 ⊢
      linarith [sc_pos m]
  · have := sc_le n
    dsimp only
    linarith

lemma term_eq (n : ℕ) : (4:ℝ)^n * (20 * sc n)^2 * Real.pi = Real.pi / 25 * (1/16)^n := by
  unfold sc
  have : (4:ℝ)^n * ((1/8)^n)^2 = (1/16)^n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, ← mul_pow]; norm_num
  linear_combination (Real.pi / 25) * this

lemma vol_Xs : volume Xs ≤ ENNReal.ofReal (Real.pi / 25 * (16/15)) := by
  calc volume Xs ≤ ∑' k : Idx, volume (closedBall (ctr k) (20 * sc k.1)) := measure_iUnion_le _
    _ = ∑' n : ℕ, ∑' ij : Fin (2^n) × Fin (2^n), volume (closedBall (ctr ⟨n, ij⟩) (20 * sc n)) :=
        ENNReal.tsum_sigma' _
    _ = ∑' n : ℕ, ENNReal.ofReal (Real.pi / 25 * (1/16)^n) := by
        congr 1; ext n
        rw [← term_eq]
        simp only [EuclideanSpace.volume_closedBall_fin_two, tsum_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        have h20 : 0 ≤ 20 * sc n := by unfold sc; positivity
        rw [ENNReal.ofReal_mul (p := (4:ℝ)^n * (20*sc n)^2) (by positivity),
          ENNReal.ofReal_mul (p := (4:ℝ)^n) (by positivity), ENNReal.ofReal_pow h20, show (4:ℝ)^n = ((2^n*2^n : ℕ) : ℝ) by push_cast; rw [← mul_pow]; norm_num,
          ENNReal.ofReal_natCast]
        ring
    _ = ENNReal.ofReal (∑' n : ℕ, Real.pi / 25 * (1/16)^n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    _ = ENNReal.ofReal (Real.pi / 25 * (16/15)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma vol_A_pos : 0 < volume Aset := by
  rw [pos_iff_ne_zero]
  intro h0
  have h1 : volume (ball (pt (1/2) (1/2)) (1/2)) ≤ volume Aset + volume Xs := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro x hx
    by_cases hX : x ∈ Xs
    · exact Or.inr hX
    · exact Or.inl ⟨hx, hX⟩
  rw [h0, zero_add, EuclideanSpace.volume_ball_fin_two] at h1
  have h2 := h1.trans vol_Xs
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  nlinarith [Real.pi_pos]

def e0 : E2 := EuclideanSpace.single 0 1
def e1 : E2 := EuclideanSpace.single 1 1

def Lsym : ℝ × ℝ →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e0 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e1

lemma Lsym_apply (y : ℝ × ℝ) : Lsym y = pt y.1 y.2 := by
  ext i; fin_cases i <;> simp [Lsym, e0, e1, pt]

def Te : E2 ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma Te_apply (x : E2) : Te x = (x 0, x 1) := rfl

lemma Te_mp : MeasurePreserving Te volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

lemma Lsym_Te (x : E2) : Lsym (Te x) = x := by
  ext i; fin_cases i <;> simp [Lsym_apply, Te_apply, pt]

def divg (φ : E2 → E2) (x : E2) : ℝ := ∑ i : Fin 2, fderiv ℝ φ x (EuclideanSpace.single i 1) i

lemma box_div (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (p q : ℝ × ℝ) (hpq : p ≤ q) :
    ∫ x in Te ⁻¹' Icc p q, divg φ x =
      (∫ u in p.1..q.1, φ (pt u q.2) 1) - (∫ u in p.1..q.1, φ (pt u p.2) 1)
      + (∫ v in p.2..q.2, φ (pt q.1 v) 0) - ∫ v in p.2..q.2, φ (pt p.1 v) 0 := by
  have hd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable (by norm_num) x).hasFDerivAt
  have key : ∀ x, divg φ x = divg φ (Lsym (Te x)) := fun x => by rw [Lsym_Te]
  rw [setIntegral_congr_fun (Te.measurableSet_preimage.mpr measurableSet_Icc) (fun x _ => key x)]
  rw [Te_mp.setIntegral_preimage_emb Te.measurableEmbedding (fun y => divg φ (Lsym y))]
  set f : ℝ × ℝ → ℝ := fun y => φ (Lsym y) 0
  set g : ℝ × ℝ → ℝ := fun y => φ (Lsym y) 1
  set f' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun y =>
    (EuclideanSpace.proj (0 : Fin 2)).comp ((fderiv ℝ φ (Lsym y)).comp Lsym)
  set g' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ := fun y =>
    (EuclideanSpace.proj (1 : Fin 2)).comp ((fderiv ℝ φ (Lsym y)).comp Lsym)
  have hf : ∀ y, HasFDerivAt f (f' y) y := fun y =>
    ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt).comp y ((hd _).comp y Lsym.hasFDerivAt)
  have hg : ∀ y, HasFDerivAt g (g' y) y := fun y =>
    ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt).comp y ((hd _).comp y Lsym.hasFDerivAt)
  have hcf : Continuous f := by
    have := hφ.continuous; fun_prop
  have hcg : Continuous g := by
    have := hφ.continuous; fun_prop
  have hdiv : ∀ y, divg φ (Lsym y) = f' y (1, 0) + g' y (0, 1) := by
    intro y
    simp only [divg, Fin.sum_univ_two, f', g', ContinuousLinearMap.comp_apply, Lsym_apply]
    have hs0 : (EuclideanSpace.single 0 1 : E2) = !₂[1, 0] := by ext i; fin_cases i <;> simp
    have hs1 : (EuclideanSpace.single 1 1 : E2) = !₂[0, 1] := by ext i; fin_cases i <;> simp
    simp [pt, EuclideanSpace.proj, hs0, hs1]
  have hcont : Continuous (fun y => f' y (1, 0) + g' y (0, 1)) := by
    have hc := hφ.continuous_fderiv (by norm_num)
    have : Continuous (divg φ) := by unfold divg; fun_prop
    rw [← funext hdiv]; exact this.comp Lsym.continuous
  have := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g f' g' p q hpq ∅
    countable_empty hcf.continuousOn hcg.continuousOn (fun y _ => hf y) (fun y _ => hg y)
    (hcont.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [hdiv]
  rw [this]
  simp [f, g, Lsym_apply]

def tt (n : ℕ) : ℝ := sc n / 4
lemma tt_pos (n : ℕ) : 0 < tt n := by unfold tt; linarith [sc_pos n]

def c0 (k : Idx) : ℝ := ctr k 0
def c1 (k : Idx) : ℝ := ctr k 1
def lo (k : Idx) : ℝ × ℝ := (c0 k - tt k.1, c1 k - tt k.1)
def hi (k : Idx) : ℝ × ℝ := (c0 k + tt k.1, c1 k + tt k.1)
def cbox (k : Idx) : Set E2 := Te ⁻¹' Icc (lo k) (hi k)

abbrev Ix := {k : Idx // active k}
def Eset : Set E2 := ⋃ k : Ix, cbox k.1

lemma mem_cbox {k : Idx} {x : E2} : x ∈ cbox k ↔
    (c0 k - tt k.1 ≤ x 0 ∧ x 0 ≤ c0 k + tt k.1) ∧ (c1 k - tt k.1 ≤ x 1 ∧ x 1 ≤ c1 k + tt k.1) := by
  simp only [cbox, mem_preimage, Te_apply, lo, hi, mem_Icc, Prod.mk_le_mk]
  tauto

lemma cbox_sub (k : Idx) {x : E2} (hx : x ∈ cbox k) : ‖x - ctr k‖ ≤ sc k.1 / 2 := by
  rw [mem_cbox] at hx
  refine (norm_le_add _).trans ?_
  simp only [PiLp.sub_apply]
  · unfold c0 c1 tt at hx
    have := abs_le.mpr (⟨by linarith, by linarith⟩ : -(sc k.1/4) ≤ x 0 - ctr k 0 ∧ x 0 - ctr k 0 ≤ sc k.1/4)
    have := abs_le.mpr (⟨by linarith, by linarith⟩ : -(sc k.1/4) ≤ x 1 - ctr k 1 ∧ x 1 - ctr k 1 ≤ sc k.1/4)
    linarith

lemma cbox_disj {j k : Idx} (hj : active j) (hk : active k) (hne : j ≠ k) :
    Disjoint (cbox j) (cbox k) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have h1 := cbox_sub j hxj
  have h2 := cbox_sub k hxk
  have h3 := sep j k hj hk hne
  have h4 : ‖ctr j - ctr k‖ ≤ ‖x - ctr j‖ + ‖x - ctr k‖ := by
    calc ‖ctr j - ctr k‖ = ‖(x - ctr k) - (x - ctr j)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have := le_max_left (sc j.1) (sc k.1)
  have := le_max_right (sc j.1) (sc k.1)
  linarith [sc_pos j.1]

lemma pt_eq_Lsym (a b : ℝ) : pt a b = Lsym (a, b) := (Lsym_apply (a, b)).symm
lemma cont_ptl (b : ℝ) : Continuous (fun u => pt u b) := by
  simp only [pt_eq_Lsym]; fun_prop
lemma cont_ptr (a : ℝ) : Continuous (fun v => pt a v) := by
  simp only [pt_eq_Lsym]; fun_prop

def botE (k : Idx) : Set E2 := Te ⁻¹' (Ioo (c0 k - tt k.1) (c0 k + tt k.1) ×ˢ {c1 k - tt k.1})
def topE (k : Idx) : Set E2 := Te ⁻¹' (Ioo (c0 k - tt k.1) (c0 k + tt k.1) ×ˢ {c1 k + tt k.1})
def lftE (k : Idx) : Set E2 := Te ⁻¹' ({c0 k - tt k.1} ×ˢ Ioo (c1 k - tt k.1) (c1 k + tt k.1))
def rgtE (k : Idx) : Set E2 := Te ⁻¹' ({c0 k + tt k.1} ×ˢ Ioo (c1 k - tt k.1) (c1 k + tt k.1))

lemma mem_botE {k : Idx} {x : E2} : x ∈ botE k ↔
    (c0 k - tt k.1 < x 0 ∧ x 0 < c0 k + tt k.1) ∧ x 1 = c1 k - tt k.1 := by
  simp [botE, Te_apply]
lemma mem_topE {k : Idx} {x : E2} : x ∈ topE k ↔
    (c0 k - tt k.1 < x 0 ∧ x 0 < c0 k + tt k.1) ∧ x 1 = c1 k + tt k.1 := by
  simp [topE, Te_apply]
lemma mem_lftE {k : Idx} {x : E2} : x ∈ lftE k ↔
    x 0 = c0 k - tt k.1 ∧ (c1 k - tt k.1 < x 1 ∧ x 1 < c1 k + tt k.1) := by
  simp [lftE, Te_apply]
lemma mem_rgtE {k : Idx} {x : E2} : x ∈ rgtE k ↔
    x 0 = c0 k + tt k.1 ∧ (c1 k - tt k.1 < x 1 ∧ x 1 < c1 k + tt k.1) := by
  simp [rgtE, Te_apply]

lemma botE_sub (k : Idx) : botE k ⊆ cbox k := fun x hx => by
  rw [mem_botE] at hx; rw [mem_cbox]; have := tt_pos k.1
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma topE_sub (k : Idx) : topE k ⊆ cbox k := fun x hx => by
  rw [mem_topE] at hx; rw [mem_cbox]; have := tt_pos k.1
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma lftE_sub (k : Idx) : lftE k ⊆ cbox k := fun x hx => by
  rw [mem_lftE] at hx; rw [mem_cbox]; have := tt_pos k.1
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
lemma rgtE_sub (k : Idx) : rgtE k ⊆ cbox k := fun x hx => by
  rw [mem_rgtE] at hx; rw [mem_cbox]; have := tt_pos k.1
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

def BotS : Set E2 := ⋃ k : Ix, botE k.1
def TopS : Set E2 := ⋃ k : Ix, topE k.1
def LftS : Set E2 := ⋃ k : Ix, lftE k.1
def RgtS : Set E2 := ⋃ k : Ix, rgtE k.1

open Classical in
def nu (x : E2) : E2 :=
  if x ∈ BotS then e1 else if x ∈ TopS then -e1 else if x ∈ LftS then e0 else if x ∈ RgtS then -e0
  else e0

lemma notin_U (S : Idx → Set E2) (hS : ∀ j, S j ⊆ cbox j) (k : Ix) {x : E2} (hx : x ∈ cbox k.1)
    (hn : x ∉ S k.1) : x ∉ ⋃ j : Ix, S j.1 := by
  simp only [mem_iUnion, not_exists]
  intro j hj
  by_cases h : j = k
  · subst h; exact hn hj
  · have hne : j.1 ≠ k.1 := fun h' => h (Subtype.ext h')
    exact Set.disjoint_left.mp (cbox_disj j.2 k.2 hne) (hS j.1 hj) hx

lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]
lemma norm_e1 : ‖e1‖ = 1 := by simp [e1]

lemma norm_nu (x : E2) : ‖nu x‖ = 1 := by
  unfold nu; split_ifs <;> simp [norm_e0, norm_e1]

lemma meas_edges : MeasurableSet BotS ∧ MeasurableSet TopS ∧ MeasurableSet LftS ∧ MeasurableSet RgtS := by
  refine ⟨MeasurableSet.iUnion fun k => ?_, MeasurableSet.iUnion fun k => ?_,
    MeasurableSet.iUnion fun k => ?_, MeasurableSet.iUnion fun k => ?_⟩ <;>
  exact Te.measurable (by measurability)

lemma measurable_nu : Measurable nu := by
  obtain ⟨h1, h2, h3, h4⟩ := meas_edges
  unfold nu
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const
    (Measurable.ite h3 measurable_const (Measurable.ite h4 measurable_const measurable_const)))

lemma nu_bot (k : Ix) {u : ℝ} (hu : u ∈ Ioo (c0 k.1 - tt k.1.1) (c0 k.1 + tt k.1.1)) :
    nu (pt u (c1 k.1 - tt k.1.1)) = e1 := by
  have : pt u (c1 k.1 - tt k.1.1) ∈ BotS := mem_iUnion.mpr ⟨k, mem_botE.mpr ⟨hu, rfl⟩⟩
  simp [nu, this]

lemma nu_top (k : Ix) {u : ℝ} (hu : u ∈ Ioo (c0 k.1 - tt k.1.1) (c0 k.1 + tt k.1.1)) :
    nu (pt u (c1 k.1 + tt k.1.1)) = -e1 := by
  have hT : pt u (c1 k.1 + tt k.1.1) ∈ TopS := mem_iUnion.mpr ⟨k, mem_topE.mpr ⟨hu, rfl⟩⟩
  have hx : pt u (c1 k.1 + tt k.1.1) ∈ cbox k.1 := topE_sub _ (mem_topE.mpr ⟨hu, rfl⟩)
  have := tt_pos k.1.1
  have hB : pt u (c1 k.1 + tt k.1.1) ∉ BotS := notin_U botE botE_sub k hx (by
    rw [mem_botE]; simp; intros; linarith)
  simp [nu, hB, hT]

lemma nu_lft (k : Ix) {v : ℝ} (hv : v ∈ Ioo (c1 k.1 - tt k.1.1) (c1 k.1 + tt k.1.1)) :
    nu (pt (c0 k.1 - tt k.1.1) v) = e0 := by
  have hL : pt (c0 k.1 - tt k.1.1) v ∈ LftS := mem_iUnion.mpr ⟨k, mem_lftE.mpr ⟨rfl, hv⟩⟩
  have hx : pt (c0 k.1 - tt k.1.1) v ∈ cbox k.1 := lftE_sub _ (mem_lftE.mpr ⟨rfl, hv⟩)
  have hB : pt (c0 k.1 - tt k.1.1) v ∉ BotS := notin_U botE botE_sub k hx (by
    rw [mem_botE]; simp)
  have hT : pt (c0 k.1 - tt k.1.1) v ∉ TopS := notin_U topE topE_sub k hx (by
    rw [mem_topE]; simp)
  simp [nu, hB, hT, hL]

lemma nu_rgt (k : Ix) {v : ℝ} (hv : v ∈ Ioo (c1 k.1 - tt k.1.1) (c1 k.1 + tt k.1.1)) :
    nu (pt (c0 k.1 + tt k.1.1) v) = -e0 := by
  have hR : pt (c0 k.1 + tt k.1.1) v ∈ RgtS := mem_iUnion.mpr ⟨k, mem_rgtE.mpr ⟨rfl, hv⟩⟩
  have hx : pt (c0 k.1 + tt k.1.1) v ∈ cbox k.1 := rgtE_sub _ (mem_rgtE.mpr ⟨rfl, hv⟩)
  have := tt_pos k.1.1
  have hB : pt (c0 k.1 + tt k.1.1) v ∉ BotS := notin_U botE botE_sub k hx (by
    rw [mem_botE]; simp)
  have hT : pt (c0 k.1 + tt k.1.1) v ∉ TopS := notin_U topE topE_sub k hx (by
    rw [mem_topE]; simp)
  have hL : pt (c0 k.1 + tt k.1.1) v ∉ LftS := notin_U lftE lftE_sub k hx (by
    rw [mem_lftE]; simp; intros; linarith)
  simp [nu, hB, hT, hL, hR]

def segm (e : ℝ → E2) (a b : ℝ) : Measure E2 := Measure.map e (volume.restrict (Ioo a b))

instance segm_fin (e : ℝ → E2) (a b : ℝ) : IsFiniteMeasure (segm e a b) := by
  unfold segm; infer_instance

lemma segm_univ {e : ℝ → E2} (he : Continuous e) (a b : ℝ) :
    segm e a b univ = ENNReal.ofReal (b - a) := by
  rw [segm, Measure.map_apply he.measurable MeasurableSet.univ]; simp

lemma segm_integral {e : ℝ → E2} (he : Continuous e) (a b : ℝ) {h : E2 → ℝ} (hm : Measurable h) :
    ∫ x, h x ∂(segm e a b) = ∫ u in Ioo a b, h (e u) :=
  integral_map he.aemeasurable hm.aestronglyMeasurable

def μk (k : Idx) : Measure E2 :=
  segm (fun u => pt u (c1 k - tt k.1)) (c0 k - tt k.1) (c0 k + tt k.1)
  + segm (fun u => pt u (c1 k + tt k.1)) (c0 k - tt k.1) (c0 k + tt k.1)
  + segm (fun v => pt (c0 k - tt k.1) v) (c1 k - tt k.1) (c1 k + tt k.1)
  + segm (fun v => pt (c0 k + tt k.1) v) (c1 k - tt k.1) (c1 k + tt k.1)

def mu : Measure E2 := Measure.sum (fun k : Ix => μk k.1)

lemma μk_univ (k : Idx) : μk k univ = ENNReal.ofReal (8 * tt k.1) := by
  have := tt_pos k.1
  simp only [μk, Measure.add_apply, segm_univ (cont_ptl _), segm_univ (cont_ptr _)]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1; ring

lemma term2 (n : ℕ) : (4:ℝ)^n * (8 * tt n) = 1/50 * (1/2)^n := by
  unfold tt sc
  have : (4:ℝ)^n * (1/8)^n = (1/2)^n := by rw [← mul_pow]; norm_num
  linear_combination (1/50) * this

instance mu_fin : IsFiniteMeasure mu := by
  constructor
  rw [mu, Measure.sum_apply _ MeasurableSet.univ]
  calc ∑' k : Ix, μk k.1 univ ≤ ∑' k : Idx, μk k univ :=
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ = ∑' n : ℕ, ∑' ij : Fin (2^n) × Fin (2^n), μk ⟨n, ij⟩ univ := ENNReal.tsum_sigma' _
    _ = ∑' n : ℕ, ENNReal.ofReal (1/50 * (1/2)^n) := by
        congr 1; ext n
        rw [← term2]
        simp only [μk_univ, tsum_fintype, Finset.sum_const,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (p := (4:ℝ)^n) (by positivity),
          show (4:ℝ)^n = ((2^n*2^n : ℕ) : ℝ) by push_cast; rw [← mul_pow]; norm_num,
          ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal (∑' n : ℕ, 1/50 * (1/2:ℝ)^n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma inner_e0 (y : E2) : inner ℝ y e0 = y 0 := by simp [e0, EuclideanSpace.inner_single_right]
lemma inner_e1 (y : E2) : inner ℝ y e1 = y 1 := by simp [e1, EuclideanSpace.inner_single_right]

lemma ioo_eq {F : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) : ∫ u in Ioo a b, F u = ∫ u in a..b, F u := by
  rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]

lemma box_gg (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) (k : Ix) :
    ∫ x in cbox k.1, divg φ x = - ∫ x, inner ℝ (φ x) (nu x) ∂(μk k.1) := by
  have hm : Measurable (fun x => inner ℝ (φ x) (nu x)) :=
    hφ.continuous.measurable.inner measurable_nu
  have hint : ∀ e a b, Integrable (fun x => inner ℝ (φ x) (nu x)) (segm e a b) := fun e a b =>
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun x => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_nu, mul_one]; exact hC x)
  have ht := tt_pos k.1.1
  simp only [μk]
  rw [integral_add_measure ((hint _ _ _).add_measure (hint _ _ _) |>.add_measure (hint _ _ _)) (hint _ _ _),
    integral_add_measure ((hint _ _ _).add_measure (hint _ _ _)) (hint _ _ _),
    integral_add_measure (hint _ _ _) (hint _ _ _)]
  rw [segm_integral (cont_ptl _) _ _ hm, segm_integral (cont_ptl _) _ _ hm,
    segm_integral (cont_ptr _) _ _ hm, segm_integral (cont_ptr _) _ _ hm]
  set a0 := c0 k.1 - tt k.1.1
  set b0 := c0 k.1 + tt k.1.1
  set a1 := c1 k.1 - tt k.1.1
  set b1 := c1 k.1 + tt k.1.1
  have I1 : ∫ u in Ioo a0 b0, inner ℝ (φ (pt u a1)) (nu (pt u a1)) = ∫ u in a0..b0, φ (pt u a1) 1 := by
    rw [← ioo_eq (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only; rw [nu_bot k hu, inner_e1])
  have I2 : ∫ u in Ioo a0 b0, inner ℝ (φ (pt u b1)) (nu (pt u b1)) = -∫ u in a0..b0, φ (pt u b1) 1 := by
    rw [← ioo_eq (by linarith), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => by
      simp only; rw [nu_top k hu, inner_neg_right, inner_e1])
  have I3 : ∫ u in Ioo a1 b1, inner ℝ (φ (pt a0 u)) (nu (pt a0 u)) = ∫ u in a1..b1, φ (pt a0 u) 0 := by
    rw [← ioo_eq (by linarith)]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => by simp only; rw [nu_lft k hu, inner_e0])
  have I4 : ∫ u in Ioo a1 b1, inner ℝ (φ (pt b0 u)) (nu (pt b0 u)) = -∫ u in a1..b1, φ (pt b0 u) 0 := by
    rw [← ioo_eq (by linarith), ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => by
      simp only; rw [nu_rgt k hu, inner_neg_right, inner_e0])
  rw [I1, I2, I3, I4]
  rw [cbox, box_div φ hφ (lo k.1) (hi k.1) (by simp only [lo, hi, Prod.mk_le_mk]; constructor <;> linarith)]
  simp only [lo, hi]
  ring

lemma meas_cbox (k : Idx) : MeasurableSet (cbox k) := Te.measurable measurableSet_Icc

lemma gg_int (φ : E2 → E2) (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    ∫ x in Eset, divg φ x = - ∫ x, inner ℝ (φ x) (nu x) ∂mu := by
  obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hφ.continuous
  have hm : Measurable (fun x => inner ℝ (φ x) (nu x)) :=
    hφ.continuous.measurable.inner measurable_nu
  have hint : Integrable (fun x => inner ℝ (φ x) (nu x)) mu :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun x => by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [norm_nu, mul_one]; exact hC x)
  have hdc : Continuous (divg φ) := by
    have hc := hφ.continuous_fderiv (by norm_num); unfold divg; fun_prop
  have hds : HasCompactSupport (divg φ) := by
    apply hcs.mono'
    intro x hx
    by_contra h
    apply hx
    simp [divg, fderiv_of_notMem_tsupport (𝕜 := ℝ) h]
  have hdi : Integrable (divg φ) volume := hdc.integrable_of_hasCompactSupport hds
  have hpd : Pairwise (Function.onFun Disjoint (fun k : Ix => cbox k.1)) := by
    intro j k hne
    exact cbox_disj j.2 k.2 (fun h => hne (Subtype.ext h))
  have hU : ∫ x in ⋃ k : Ix, cbox k.1, divg φ x = ∑' k : Ix, ∫ x in cbox k.1, divg φ x :=
    integral_iUnion (fun k => meas_cbox k.1) hpd hdi.integrableOn
  have hS : ∫ x, inner ℝ (φ x) (nu x) ∂mu = ∑' k : Ix, ∫ x, inner ℝ (φ x) (nu x) ∂(μk k.1) :=
    integral_sum_measure hint
  rw [Eset, hU, hS, ← tsum_neg]
  exact tsum_congr fun k => box_gg φ hφ C hC k

lemma gg_data : OMA.S_mo_13215.GaussGreenData Eset mu nu :=
  ⟨inferInstance, measurable_nu, Eventually.of_forall norm_nu, fun φ hφ hcs => gg_int φ hφ hcs⟩


lemma grad_apply (f : E2 → ℝ) (x : E2) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E2) (x := EuclideanSpace.single i 1)
    (y := fderiv ℝ f x)
  rw [gradient, ← this, EuclideanSpace.inner_single_right]; simp

lemma norm_grad (f : E2 → ℝ) (x : E2) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient]; exact LinearIsometryEquiv.norm_map _ _

lemma memLp_of_conv {Ω : Set E2} {F : Type*} [NormedAddCommGroup F] (w : E2 → F)
    (hw : AEStronglyMeasurable w (volume.restrict Ω)) (Φ : ℕ → E2 → F)
    (hΦ : ∀ n, MemLp (Φ n) 1 (volume.restrict Ω))
    (h : Tendsto (fun n => eLpNorm (fun x => Φ n x - w x) 1 (volume.restrict Ω)) atTop (𝓝 0)) :
    MemLp w 1 (volume.restrict Ω) := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (show (0:ENNReal) < 1 by norm_num))).exists
  have hd : MemLp (fun x => Φ n x - w x) 1 (volume.restrict Ω) :=
    ⟨((hΦ n).1.sub hw), hn.trans ENNReal.one_lt_top⟩
  have := (hΦ n).sub hd
  convert this using 1; ext x; simp

lemma weak_of_conv {Ω : Set E2} (w : E2 → ℝ) (g : E2 → E2)
    (hw : AEStronglyMeasurable w (volume.restrict Ω)) (hg : AEStronglyMeasurable g (volume.restrict Ω))
    (Φ : ℕ → E2 → ℝ) (hΦ : ∀ n, ContDiff ℝ 1 (Φ n) ∧ HasCompactSupport (Φ n))
    (h1 : Tendsto (fun n => eLpNorm (fun x => Φ n x - w x) 1 (volume.restrict Ω)) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (fun x => gradient (Φ n) x - g x) 1 (volume.restrict Ω))
      atTop (𝓝 0)) :
    OMA.S_mo_13215.IsWeakGrad Ω 1 w g := by
  have hc : ∀ n, Continuous (Φ n) := fun n => (hΦ n).1.continuous
  have hgc : ∀ n, Continuous (gradient (Φ n)) := fun n => by
    have := (hΦ n).1.continuous_fderiv (by norm_num)
    unfold gradient; fun_prop
  have hgs : ∀ n, HasCompactSupport (gradient (Φ n)) := fun n => by
    apply ((hΦ n).2.fderiv (𝕜 := ℝ)).mono'
    intro x hx; by_contra h; apply hx
    have : fderiv ℝ (Φ n) x = 0 := by
      by_contra h'; exact h (subset_tsupport _ h')
    simp [gradient, this]
  unfold OMA.S_mo_13215.IsWeakGrad
  rw [ENNReal.ofReal_one]
  refine ⟨memLp_of_conv w hw Φ (fun n => ((hc n).memLp_of_hasCompactSupport (hΦ n).2).restrict _) h1,
    memLp_of_conv g hg (fun n => gradient (Φ n))
      (fun n => ((hgc n).memLp_of_hasCompactSupport (hgs n)).restrict _) h2, ?_⟩
  intro φ hφ hcs hsub i
  set v : E2 := EuclideanSpace.single i 1
  have hφ1 : ContDiff ℝ 1 φ := hφ 1
  have hDc : Continuous (fun x => fderiv ℝ φ x v) := by
    have := hφ1.continuous_fderiv (by norm_num); fun_prop
  obtain ⟨C1, hC1⟩ := (hcs.fderiv_apply (𝕜 := ℝ) v).exists_bound_of_continuous hDc
  obtain ⟨C2, hC2⟩ := hcs.exists_bound_of_continuous hφ1.continuous
  have L : Tendsto (fun n => ∫ x in Ω, Φ n x * fderiv ℝ φ x v) atTop
      (𝓝 (∫ x in Ω, w x * fderiv ℝ φ x v)) := by
    refine tendsto_integral_of_L1' _ (hw.mul hDc.aestronglyMeasurable) (Eventually.of_forall
      fun n => ?_) ?_
    · exact (((hc n).mul hDc).integrable_of_hasCompactSupport ((hΦ n).2.mul_right)).restrict
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
          (a := ENNReal.ofReal C1))) (fun _ => by simp) (fun n => ?_)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 1
      show ‖Φ n x * fderiv ℝ φ x v - w x * fderiv ℝ φ x v‖ ≤ _
      rw [← sub_mul, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC1 x) (norm_nonneg _)
  have R : Tendsto (fun n => ∫ x in Ω, gradient (Φ n) x i * φ x) atTop
      (𝓝 (∫ x in Ω, g x i * φ x)) := by
    refine tendsto_integral_of_L1' _ (((EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hg).mul hφ1.continuous.aestronglyMeasurable) (Eventually.of_forall
      fun n => ?_) ?_
    · have : Continuous (fun x => gradient (Φ n) x i) := by
        have := hgc n; fun_prop
      exact ((this.mul hφ1.continuous).integrable_of_hasCompactSupport (hcs.mul_left)).restrict
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (ENNReal.Tendsto.const_mul h2 (Or.inr ENNReal.ofReal_ne_top)
          (a := ENNReal.ofReal C2))) (fun _ => by simp) (fun n => ?_)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) 1
      show ‖gradient (Φ n) x i * φ x - g x i * φ x‖ ≤ _
      rw [← sub_mul, norm_mul, mul_comm]
      refine mul_le_mul (hC2 x) ?_ (norm_nonneg _) (le_trans (norm_nonneg _) (hC2 x))
      have := PiLp.norm_apply_le (gradient (Φ n) x - g x) i
      simpa using this
  have E : ∀ n, ∫ x in Ω, Φ n x * fderiv ℝ φ x v = -∫ x in Ω, gradient (Φ n) x i * φ x := by
    intro n
    have hz : ∀ x ∉ Ω, φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx => by
      have : x ∉ tsupport φ := fun h => hx (hsub h)
      exact ⟨image_eq_zero_of_notMem_tsupport this, fderiv_of_notMem_tsupport (𝕜 := ℝ) this⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hz x hx).2]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hz x hx).1])]
    simp only [grad_apply]
    have hd := (hΦ n).1.continuous_fderiv (by norm_num)
    have hDn : Continuous (fun x => fderiv ℝ (Φ n) x v) := by fun_prop
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hDn.mul hφ1.continuous).integrable_of_hasCompactSupport hcs.mul_left)
      (((hc n).mul hDc).integrable_of_hasCompactSupport ((hΦ n).2.mul_right))
      (((hc n).mul hφ1.continuous).integrable_of_hasCompactSupport ((hΦ n).2.mul_right))
      (fun x _ => ((hΦ n).1.differentiable (by norm_num)) x)
      (fun x _ => (hφ1.differentiable (by norm_num)) x)
  have R' := R.neg
  rw [← funext E] at R'
  exact tendsto_nhds_unique L R'

def β0 : ContDiffBump (0 : E2) := ⟨3/4, 1, by norm_num, by norm_num⟩
def bk (k : Idx) (x : E2) : ℝ := β0 ((sc k.1)⁻¹ • (x - ctr k))

lemma bk_smooth (k : Idx) {n : ℕ∞} : ContDiff ℝ n (bk k) := by
  show ContDiff ℝ n (β0 ∘ fun x : E2 => (sc k.1)⁻¹ • (x - ctr k))
  exact β0.contDiff.comp (by fun_prop)

lemma bk_norm (k : Idx) (x : E2) : ‖(sc k.1)⁻¹ • (x - ctr k)‖ = ‖x - ctr k‖ / sc k.1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sc_pos _).le), div_eq_inv_mul]

lemma bk_one (k : Idx) {x : E2} (h : ‖x - ctr k‖ ≤ 3/4 * sc k.1) : bk k x = 1 := by
  apply β0.one_of_mem_closedBall
  rw [mem_closedBall, dist_zero_right, bk_norm, div_le_iff₀ (sc_pos _)]
  exact h

lemma bk_zero (k : Idx) {x : E2} (h : sc k.1 ≤ ‖x - ctr k‖) : bk k x = 0 := by
  apply β0.zero_of_le_dist
  rw [dist_zero_right, bk_norm, le_div_iff₀ (sc_pos _)]
  show 1 * sc k.1 ≤ _
  linarith

lemma bk_nonneg (k : Idx) (x : E2) : 0 ≤ bk k x := β0.nonneg
lemma bk_le_one (k : Idx) (x : E2) : bk k x ≤ 1 := β0.le_one

lemma bk_tsupport (k : Idx) : tsupport (bk k) ⊆ closedBall (ctr k) (sc k.1) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  exact hx (bk_zero k h.le)

lemma bk_fderiv_zero (k : Idx) {x : E2} (h : ‖x - ctr k‖ < 3/4 * sc k.1) :
    fderiv ℝ (bk k) x = 0 := by
  have : bk k =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
    have ho : IsOpen {y : E2 | ‖y - ctr k‖ < 3/4 * sc k.1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds h] with y hy
    exact bk_one k (le_of_lt hy)
  rw [this.fderiv_eq]; exact fderiv_const_apply _

lemma exists_Mb : ∃ M : ℝ, 0 ≤ M ∧ ∀ y, ‖fderiv ℝ β0 y‖ ≤ M := by
  have hc : Continuous (fderiv ℝ β0) := β0.contDiff.continuous_fderiv (n := 1) (by norm_num)
  obtain ⟨C, hC⟩ := (β0.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hc
  exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩

def Mb : ℝ := Classical.choose exists_Mb
lemma Mb_nonneg : 0 ≤ Mb := (Classical.choose_spec exists_Mb).1
lemma Mb_spec (y : E2) : ‖fderiv ℝ β0 y‖ ≤ Mb := (Classical.choose_spec exists_Mb).2 y

lemma bk_fderiv_le (k : Idx) (x : E2) : ‖fderiv ℝ (bk k) x‖ ≤ Mb / sc k.1 := by
  have hA : HasFDerivAt (fun x : E2 => (sc k.1)⁻¹ • (x - ctr k))
      ((sc k.1)⁻¹ • ContinuousLinearMap.id ℝ E2) x := by
    have h0 := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (ctr k)).const_smul (sc k.1)⁻¹
    exact h0
  have hβ : HasFDerivAt β0 (fderiv ℝ β0 ((sc k.1)⁻¹ • (x - ctr k))) ((sc k.1)⁻¹ • (x - ctr k)) :=
    ((β0.contDiff (n := 1)).differentiable (by norm_num) _).hasFDerivAt
  have := (hβ.comp x hA).fderiv
  rw [show bk k = β0 ∘ (fun x : E2 => (sc k.1)⁻¹ • (x - ctr k)) from rfl, this]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul (Mb_spec _) ?_ (norm_nonneg _) Mb_nonneg
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sc_pos _).le)]
  calc (sc k.1)⁻¹ * ‖ContinuousLinearMap.id ℝ E2‖ ≤ (sc k.1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.2 (sc_pos _).le)
    _ = _ := mul_one _

lemma ball_unique {j k : Idx} (hj : active j) (hk : active k) {x : E2}
    (h1 : ‖x - ctr j‖ ≤ sc j.1) (h2 : ‖x - ctr k‖ ≤ sc k.1) : j = k := by
  by_contra hne
  have h3 := sep j k hj hk hne
  have h4 : ‖ctr j - ctr k‖ ≤ ‖x - ctr j‖ + ‖x - ctr k‖ := by
    calc ‖ctr j - ctr k‖ = ‖(x - ctr k) - (x - ctr j)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ = _ := add_comm _ _
  have := le_max_left (sc j.1) (sc k.1)
  have := le_max_right (sc j.1) (sc k.1)
  linarith [sc_pos j.1]

open Classical in
def ak (k : Idx) (x : E2) : ℝ := if active k then bk k x else 0
open Classical in
def gk (k : Idx) (x : E2) : E2 := if active k then gradient (bk k) x else 0

lemma ak_ne {k : Idx} {x : E2} (h : ak k x ≠ 0) : active k ∧ ‖x - ctr k‖ ≤ sc k.1 := by
  unfold ak at h
  split_ifs at h with ha
  · refine ⟨ha, ?_⟩
    by_contra h'; exact h (bk_zero k (not_le.1 h').le)
  · exact absurd rfl h

lemma gk_ne {k : Idx} {x : E2} (h : gk k x ≠ 0) : active k ∧ ‖x - ctr k‖ ≤ sc k.1 := by
  unfold gk at h
  split_ifs at h with ha
  · refine ⟨ha, ?_⟩
    by_contra h'
    have : x ∉ tsupport (bk k) := fun hx => h' (by
      have := bk_tsupport k hx; rwa [mem_closedBall, dist_eq_norm] at this)
    apply h; simp [gradient, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
  · exact absurd rfl h

def Lm (m : ℕ) (x : E2) : ℝ := ∑ ij : Fin (2^m) × Fin (2^m), ak ⟨m, ij⟩ x
def Gm (m : ℕ) (x : E2) : E2 := ∑ ij : Fin (2^m) × Fin (2^m), gk ⟨m, ij⟩ x

lemma one_supp {F : Type*} [AddCommMonoid F] (f : Idx → E2 → F) (x : E2)
    (hf : ∀ k, f k x ≠ 0 → active k ∧ ‖x - ctr k‖ ≤ sc k.1) :
    ∃ m0, ∀ m ≠ m0, ∑ ij : Fin (2^m) × Fin (2^m), f ⟨m, ij⟩ x = 0 := by
  by_cases h : ∃ m0, ∑ ij : Fin (2^m0) × Fin (2^m0), f ⟨m0, ij⟩ x ≠ 0
  · obtain ⟨m0, h0⟩ := h
    refine ⟨m0, fun m hm => ?_⟩
    by_contra h1
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨i0, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have := ball_unique (hf _ hi).1 (hf _ hi0).1 (hf _ hi).2 (hf _ hi0).2
    exact hm (congrArg Sigma.fst this)
  · push Not at h
    exact ⟨0, fun m _ => h m⟩

lemma Lm_summable (x : E2) : Summable (fun m => Lm m x) := by
  obtain ⟨m0, h⟩ := one_supp ak x (fun k hk => ak_ne hk)
  exact summable_of_ne_finset_zero (s := {m0}) (fun m hm => h m (by simpa using hm))

lemma Gm_summable (x : E2) : Summable (fun m => Gm m x) := by
  obtain ⟨m0, h⟩ := one_supp gk x (fun k hk => gk_ne hk)
  exact summable_of_ne_finset_zero (s := {m0}) (fun m hm => h m (by simpa using hm))

def c2 : E2 := pt (1/2) (1/2)
def ψ0 : ContDiffBump c2 := ⟨3/2, 2, by norm_num, by norm_num⟩

lemma sc_le_small (n : ℕ) : sc n ≤ 1/100 := by
  unfold sc
  have : (1/8:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma cc_mem (n : ℕ) (i : Fin (2^n)) : |cc n i - 1/2| ≤ 1/2 := by
  have hi : (i:ℝ) + 1 ≤ 2^n := by exact_mod_cast i.2
  have hp : (0:ℝ) < 2^n := by positivity
  unfold cc
  rw [abs_le]; constructor
  · have : 0 ≤ (2 * (i:ℝ) + 1) / 2^(n+1) := by positivity
    linarith
  · rw [pow_succ]
    have : (2*(i:ℝ)+1)/(2^n*2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith

lemma ctr_near (k : Idx) : ‖ctr k - c2‖ ≤ 1 := by
  refine (norm_le_add _).trans ?_
  simp only [ctr, c2, PiLp.sub_apply, pt0, pt1]
  linarith [cc_mem k.1 k.2.1, cc_mem k.1 k.2.2]

lemma near_c {k : Idx} {x : E2} (h : ‖x - ctr k‖ ≤ sc k.1) : ‖x - c2‖ ≤ 1 + 1/100 := by
  have := norm_sub_le_norm_sub_add_norm_sub x (ctr k) c2
  linarith [ctr_near k, sc_le_small k.1]

def Phi (n : ℕ) (x : E2) : ℝ := ψ0 x - ∑ m ∈ Finset.range n, Lm m x
def W (x : E2) : ℝ := ψ0 x - ∑' m, Lm m x
def G (x : E2) : E2 := gradient ψ0 x - ∑' m, Gm m x

lemma ak_smooth (k : Idx) {N : ℕ∞} : ContDiff ℝ N (ak k) := by
  by_cases h : active k
  · have : ak k = bk k := funext fun x => by simp [ak, h]
    rw [this]; exact bk_smooth k
  · have : ak k = fun _ => 0 := funext fun x => by simp [ak, h]
    rw [this]; exact contDiff_const

lemma grad_ak (k : Idx) (x : E2) : gradient (ak k) x = gk k x := by
  by_cases h : active k
  · have : ak k = bk k := funext fun x => by simp [ak, h]
    rw [this]; simp [gk, h]
  · have : ak k = fun _ => 0 := funext fun x => by simp [ak, h]
    rw [this]; simp [gk, h, gradient]

lemma Phi_smooth (n : ℕ) {N : ℕ∞} : ContDiff ℝ N (Phi n) :=
  ψ0.contDiff.sub (ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => ak_smooth _)

lemma Phi_zero (n : ℕ) {x : E2} (hx : 2 ≤ ‖x - c2‖) : Phi n x = 0 := by
  have h1 : ψ0 x = 0 := ψ0.zero_of_le_dist (by rw [dist_eq_norm]; exact hx)
  have h2 : ∀ k, ak k x = 0 := fun k => by
    by_contra h
    have := near_c (ak_ne h).2
    linarith
  simp [Phi, h1, Lm, h2]

lemma Phi_tsupport (n : ℕ) : tsupport (Phi n) ⊆ closedBall c2 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra h
  rw [mem_closedBall, dist_eq_norm, not_le] at h
  exact hx (Phi_zero n h.le)

lemma Phi_cs (n : ℕ) : HasCompactSupport (Phi n) :=
  HasCompactSupport.intro (isCompact_closedBall c2 2) (fun x hx => by
    rw [mem_closedBall, dist_eq_norm, not_le] at hx; exact Phi_zero n hx.le)

lemma grad_Phi (n : ℕ) (x : E2) : gradient (Phi n) x = gradient ψ0 x - ∑ m ∈ Finset.range n, Gm m x := by
  have hd : ∀ k, HasFDerivAt (ak k) (fderiv ℝ (ak k) x) x := fun k =>
    (((ak_smooth k (N := 1)).differentiable (by norm_num)) x).hasFDerivAt
  have hψ : HasFDerivAt ψ0 (fderiv ℝ ψ0 x) x :=
    (((ψ0.contDiff (n := 1)).differentiable (by norm_num)) x).hasFDerivAt
  have h := hψ.sub (HasFDerivAt.fun_sum (u := Finset.range n) (fun m _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun ij _ => hd ⟨m, ij⟩)))
  have hf : fderiv ℝ (Phi n) x = _ := h.fderiv
  simp only [gradient, Gm, ← grad_ak] at hf ⊢
  rw [hf, map_sub, map_sum]
  simp [map_sum]

lemma tail_tendsto {F : Type*} [NormedAddCommGroup F] (f : ℕ → E2 → F) (hc : ∀ m, Continuous (f m))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ m, ∫⁻ x, ‖f m x‖ₑ ≤ ENNReal.ofReal (K * (1/2)^m)) :
    Tendsto (fun n => ∫⁻ x, ‖∑' m, f (m+n) x‖ₑ) atTop (𝓝 0) := by
  have hle : ∀ n, ∫⁻ x, ‖∑' m, f (m+n) x‖ₑ ≤ ENNReal.ofReal (2 * K * (1/2)^n) := by
    intro n
    calc ∫⁻ x, ‖∑' m, f (m+n) x‖ₑ ≤ ∫⁻ x, ∑' m, ‖f (m+n) x‖ₑ :=
          lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)
      _ = ∑' m, ∫⁻ x, ‖f (m+n) x‖ₑ :=
          lintegral_tsum (fun m => (hc _).enorm.measurable.aemeasurable)
      _ ≤ ∑' m, ENNReal.ofReal (K * (1/2)^(m+n)) := ENNReal.tsum_le_tsum (fun m => hb _)
      _ = ENNReal.ofReal (∑' m, K * (1/2:ℝ)^(m+n)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)]
          simp_rw [pow_add]
          exact ((summable_geometric_two.mul_right _).mul_left K)
      _ = ENNReal.ofReal (2 * K * (1/2)^n) := by
          congr 1
          simp_rw [pow_add]
          rw [tsum_mul_left, tsum_mul_right, tsum_geometric_two]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => by simp) hle
  have : Tendsto (fun n : ℕ => 2 * K * (1/2:ℝ)^n) atTop (𝓝 (2 * K * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
  rw [mul_zero] at this
  simpa using ENNReal.tendsto_ofReal this

def Kc : ℝ := Real.pi * (Mb + 1)
lemma Kc_nonneg : 0 ≤ Kc := by unfold Kc; have := Mb_nonneg; positivity

lemma ak_lint (k : Idx) : ∫⁻ x, ‖ak k x‖ₑ ≤ ENNReal.ofReal (Real.pi * sc k.1 ^ 2) := by
  calc ∫⁻ x, ‖ak k x‖ₑ ≤ ∫⁻ x, (closedBall (ctr k) (sc k.1)).indicator 1 x := by
        refine lintegral_mono (fun x => ?_)
        by_cases hx : x ∈ closedBall (ctr k) (sc k.1)
        · rw [indicator_of_mem hx]
          have h0 : 0 ≤ ak k x := by unfold ak; split_ifs; exacts [bk_nonneg _ _, le_rfl]
          have h1 : ak k x ≤ 1 := by unfold ak; split_ifs; exacts [bk_le_one _ _, zero_le_one]
          rw [Real.enorm_eq_ofReal h0]; simpa using h1
        · rw [indicator_of_notMem hx]
          have : ak k x = 0 := by
            by_contra h; apply hx; rw [mem_closedBall, dist_eq_norm]; exact (ak_ne h).2
          simp [this]
    _ = _ := by
        rw [lintegral_indicator_one measurableSet_closedBall, EuclideanSpace.volume_closedBall_fin_two,
          ← ENNReal.ofReal_pow (sc_pos _).le, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma gk_lint (k : Idx) : ∫⁻ x, ‖gk k x‖ₑ ≤ ENNReal.ofReal (Mb * Real.pi * sc k.1) := by
  calc ∫⁻ x, ‖gk k x‖ₑ ≤ ∫⁻ x, (closedBall (ctr k) (sc k.1)).indicator
        (fun _ => ENNReal.ofReal (Mb / sc k.1)) x := by
        refine lintegral_mono (fun x => ?_)
        by_cases hx : x ∈ closedBall (ctr k) (sc k.1)
        · rw [indicator_of_mem hx, ← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          unfold gk; split_ifs
          · rw [norm_grad]; exact bk_fderiv_le k x
          · simp; exact div_nonneg Mb_nonneg (sc_pos _).le
        · rw [indicator_of_notMem hx]
          have : gk k x = 0 := by
            by_contra h; apply hx; rw [mem_closedBall, dist_eq_norm]; exact (gk_ne h).2
          simp [this]
    _ = _ := by
        have := sc_pos k.1
        rw [lintegral_indicator_const measurableSet_closedBall, EuclideanSpace.volume_closedBall_fin_two,
          ← ENNReal.ofReal_pow (sc_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (div_nonneg Mb_nonneg this.le)]
        congr 1; field_simp

lemma card_ij (m : ℕ) (a : ℝ) : ∑ _ij : Fin (2^m) × Fin (2^m), a = 4^m * a := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [← mul_pow]; norm_num

lemma ak_cont (k : Idx) : Continuous (ak k) := (ak_smooth k (N := 0)).continuous
lemma gk_cont (k : Idx) : Continuous (gk k) := by
  have : gk k = gradient (ak k) := funext fun x => (grad_ak k x).symm
  rw [this]
  have := (ak_smooth k (N := 1)).continuous_fderiv (by norm_num)
  unfold gradient; fun_prop
lemma Lm_cont (m : ℕ) : Continuous (Lm m) := by
  unfold Lm; exact continuous_finsetSum _ (fun ij _ => ak_cont _)
lemma Gm_cont (m : ℕ) : Continuous (Gm m) := by
  unfold Gm; exact continuous_finsetSum _ (fun ij _ => gk_cont _)

lemma Lm_lint (m : ℕ) : ∫⁻ x, ‖Lm m x‖ₑ ≤ ENNReal.ofReal (Kc * (1/2)^m) := by
  calc ∫⁻ x, ‖Lm m x‖ₑ ≤ ∫⁻ x, ∑ ij : Fin (2^m) × Fin (2^m), ‖ak ⟨m, ij⟩ x‖ₑ :=
        lintegral_mono (fun x => enorm_sum_le _ _)
    _ = ∑ ij : Fin (2^m) × Fin (2^m), ∫⁻ x, ‖ak ⟨m, ij⟩ x‖ₑ :=
        lintegral_finsetSum' _ (fun ij _ => (ak_cont _).measurable.enorm.aemeasurable)
    _ ≤ ∑ _ij : Fin (2^m) × Fin (2^m), ENNReal.ofReal (Real.pi * sc m ^ 2) :=
        Finset.sum_le_sum (fun ij _ => ak_lint _)
    _ = ENNReal.ofReal (4^m * (Real.pi * sc m ^ 2)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), card_ij]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e : (4:ℝ)^m * sc m ^ 2 = 1/10000 * (1/16)^m := by
          unfold sc; rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_assoc, mul_comm ((4:ℝ)^m),
            mul_assoc, ← mul_pow]; norm_num
        have h1 : (1/16:ℝ)^m ≤ (1/2)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have h2 : (0:ℝ) ≤ (1/16)^m := by positivity
        have := Mb_nonneg
        unfold Kc
        have : 4^m * (Real.pi * sc m ^ 2) = Real.pi * (1/10000 * (1/16:ℝ)^m) := by rw [← e]; ring
        rw [this, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        nlinarith

lemma Gm_lint (m : ℕ) : ∫⁻ x, ‖Gm m x‖ₑ ≤ ENNReal.ofReal (Kc * (1/2)^m) := by
  calc ∫⁻ x, ‖Gm m x‖ₑ ≤ ∫⁻ x, ∑ ij : Fin (2^m) × Fin (2^m), ‖gk ⟨m, ij⟩ x‖ₑ :=
        lintegral_mono (fun x => enorm_sum_le _ _)
    _ = ∑ ij : Fin (2^m) × Fin (2^m), ∫⁻ x, ‖gk ⟨m, ij⟩ x‖ₑ :=
        lintegral_finsetSum' _ (fun ij _ => (gk_cont _).measurable.enorm.aemeasurable)
    _ ≤ ∑ _ij : Fin (2^m) × Fin (2^m), ENNReal.ofReal (Mb * Real.pi * sc m) :=
        Finset.sum_le_sum (fun ij _ => gk_lint _)
    _ = ENNReal.ofReal (4^m * (Mb * Real.pi * sc m)) := by
        have := Mb_nonneg; have := sc_pos m
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), card_ij]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have e : (4:ℝ)^m * sc m = 1/100 * (1/2)^m := by
          unfold sc; rw [mul_left_comm, ← mul_pow]; norm_num
        have h2 : (0:ℝ) ≤ (1/2)^m := by positivity
        have := Mb_nonneg
        unfold Kc
        have : 4^m * (Mb * Real.pi * sc m) = Real.pi * (Mb * (1/100 * (1/2:ℝ)^m)) := by rw [← e]; ring
        rw [this, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
        nlinarith

lemma Phi_W (n : ℕ) (x : E2) : Phi n x - W x = ∑' m, Lm (m+n) x := by
  have := (Lm_summable x).sum_add_tsum_nat_add n
  simp only [Phi, W]; linarith

lemma gPhi_G (n : ℕ) (x : E2) : gradient (Phi n) x - G x = ∑' m, Gm (m+n) x := by
  have := (Gm_summable x).sum_add_tsum_nat_add n
  rw [grad_Phi, G, ← this]; abel

lemma gPhi_cont (n : ℕ) : Continuous (gradient (Phi n)) := by
  have := (Phi_smooth n (N := 1)).continuous_fderiv (by norm_num)
  unfold gradient; fun_prop

lemma W_meas (μ : Measure E2) : AEStronglyMeasurable W μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Phi_smooth n (N := 0)).continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [Phi, W]
  exact ((Lm_summable x).hasSum.tendsto_sum_nat).const_sub _

lemma G_meas (μ : Measure E2) : AEStronglyMeasurable G μ := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (gPhi_cont n).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  simp only [grad_Phi, G]
  exact ((Gm_summable x).hasSum.tendsto_sum_nat).const_sub _

lemma conv1 (Ω : Set E2) :
    Tendsto (fun n => eLpNorm (fun x => Phi n x - W x) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail_tendsto Lm Lm_cont Kc Kc_nonneg Lm_lint) (fun _ => by simp) (fun n => ?_)
  rw [eLpNorm_one_eq_lintegral_enorm]; simp_rw [Phi_W]; exact setLIntegral_le_lintegral _ _

lemma conv2 (Ω : Set E2) :
    Tendsto (fun n => eLpNorm (fun x => gradient (Phi n) x - G x) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tail_tendsto Gm Gm_cont Kc Kc_nonneg Gm_lint) (fun _ => by simp) (fun n => ?_)
  rw [eLpNorm_one_eq_lintegral_enorm]; simp_rw [gPhi_G]; exact setLIntegral_le_lintegral _ _

lemma W_on_box {k : Idx} (hk : active k) {x : E2} (hx : x ∈ cbox k) : W x = 0 ∧ G x = 0 := by
  have hn := cbox_sub k hx
  have hs := sc_pos k.1
  have hc := near_c (k := k) (x := x) (by linarith)
  have hψ : ψ0 =ᶠ[𝓝 x] 1 := ψ0.eventuallyEq_one_of_mem_ball (by
    rw [mem_ball, dist_eq_norm]; show _ < 3/2; linarith)
  have hψ1 : ψ0 x = 1 := hψ.eq_of_nhds
  have hψg : gradient ψ0 x = 0 := by
    rw [hψ.gradient_eq]; simp [gradient]
  have hak : ∀ j, ak j x = if j = k then 1 else 0 := by
    intro j
    split_ifs with h
    · subst h; simp only [ak, hk, if_true]; exact bk_one j (by linarith)
    · by_contra h'
      have := ak_ne h'
      exact h (ball_unique this.1 hk this.2 (by linarith))
  have hgk : ∀ j, gk j x = 0 := by
    intro j
    by_cases h : j = k
    · subst h; simp only [gk, hk, if_true, gradient]
      rw [bk_fderiv_zero j (by linarith)]; simp
    · by_contra h'
      have := gk_ne h'
      exact h (ball_unique this.1 hk this.2 (by linarith))
  have hL : ∀ m, Lm m x = if m = k.1 then 1 else 0 := by
    intro m
    obtain ⟨n, ij⟩ := k
    simp only [Lm, hak]
    split_ifs with hm
    · subst hm
      simp
    · apply Finset.sum_eq_zero
      intro ij' _
      rw [if_neg]
      intro h; exact hm (congrArg Sigma.fst h)
  constructor
  · simp only [W, hψ1, hL]
    rw [tsum_ite_eq]; ring
  · simp [G, hψg, Gm, hgk]

lemma W_on_A {x : E2} (hx : x ∈ Aset) : W x = 1 := by
  obtain ⟨hb, hX⟩ := hx
  have hψ1 : ψ0 x = 1 := ψ0.one_of_mem_closedBall (by
    rw [mem_ball] at hb; rw [mem_closedBall]; show dist x (pt (1/2) (1/2)) ≤ 3/2; linarith)
  have hak : ∀ k, ak k x = 0 := by
    intro k
    by_contra h
    have := ak_ne h
    apply hX
    simp only [Xs, mem_iUnion, mem_closedBall, dist_eq_norm]
    exact ⟨k, by linarith [sc_pos k.1]⟩
  simp [W, hψ1, Lm, hak]

def Om : Set E2 := ball c2 3

lemma Eset_sub : Eset ⊆ Om := by
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  have hn := cbox_sub k.1 hk
  have := near_c (k := k.1) (x := x) (by linarith [sc_pos k.1.1])
  rw [Om, mem_ball, dist_eq_norm]; linarith

lemma Aset_sub : Aset ⊆ Om := by
  intro x hx
  have := hx.1
  rw [mem_ball] at this; rw [Om, mem_ball, c2]; linarith

lemma meas_Eset : MeasurableSet Eset := MeasurableSet.iUnion fun k => meas_cbox k.1
lemma meas_Aset : MeasurableSet Aset :=
  measurableSet_ball.diff (MeasurableSet.iUnion fun _ => measurableSet_closedBall)

lemma pt_eta (x : E2) : x = pt (x 0) (x 1) := by ext i; fin_cases i <;> simp [pt]

lemma dist_pt_same (t u b : ℝ) : dist (pt t b) (pt u b) = |t - u| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

lemma coord_le (y x : E2) (i : Fin 2) : |y i - x i| ≤ dist y x := by
  have := abs_le_norm (y - x) i
  rw [dist_eq_norm]; simpa using this

lemma segm_zero {e : ℝ → E2} (he : Continuous e) {a b : ℝ} {S : Set E2} (hS : MeasurableSet S)
    (h : ∀ t ∈ Ioo a b, e t ∉ S) : segm e a b S = 0 := by
  rw [segm, Measure.map_apply he.measurable hS, Measure.restrict_apply (hS.preimage he.measurable)]
  apply measure_mono_null _ measure_empty
  intro t ⟨h1, h2⟩; exact h t h2 h1

lemma segm_ball_pos {e : ℝ → E2} (he : Continuous e) {a b u r : ℝ} {x : E2} (hu : u ∈ Ioo a b)
    (hr : 0 < r) (hd : ∀ t, dist (e t) x ≤ |t - u|) : 0 < segm e a b (ball x r) := by
  rw [segm, Measure.map_apply he.measurable measurableSet_ball,
    Measure.restrict_apply (measurableSet_ball.preimage he.measurable)]
  have hsub : Ioo (max a (u - r)) (min b (u + r)) ⊆ e ⁻¹' ball x r ∩ Ioo a b := by
    intro t ⟨h1, h2⟩
    have := le_max_left a (u - r); have := le_max_right a (u - r)
    have := min_le_left b (u + r); have := min_le_right b (u + r)
    refine ⟨?_, by constructor <;> linarith⟩
    rw [mem_preimage, mem_ball]
    refine lt_of_le_of_lt (hd t) ?_
    rw [abs_lt]; constructor <;> linarith
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  obtain ⟨h1, h2⟩ := hu
  have : max a (u - r) < min b (u + r) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  linarith

lemma μk_zero (j : Idx) {S : Set E2} (hS : MeasurableSet S) (h : ∀ y ∈ cbox j, y ∉ S) :
    μk j S = 0 := by
  have ht := tt_pos j.1
  simp only [μk, Measure.add_apply]
  rw [segm_zero (cont_ptl _) hS, segm_zero (cont_ptl _) hS, segm_zero (cont_ptr _) hS,
    segm_zero (cont_ptr _) hS]
  · simp
  all_goals
    intro t ⟨h1, h2⟩
    apply h
    rw [mem_cbox]; simp only [pt0, pt1]
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma far_box {j k : Idx} (hj : active j) (hk : active k) (hne : j ≠ k) {x y : E2}
    (hy : y ∈ cbox j) (hx : x ∈ cbox k) : tt k.1 < dist y x := by
  have h1 := cbox_sub j hy
  have h2 := cbox_sub k hx
  have h3 := sep j k hj hk hne
  have h4 : ‖ctr j - ctr k‖ ≤ ‖y - ctr j‖ + dist y x + ‖x - ctr k‖ := by
    rw [dist_eq_norm]
    calc ‖ctr j - ctr k‖ = ‖-(y - ctr j) + (y - x) + (x - ctr k)‖ := by congr 1; abel
      _ ≤ ‖-(y - ctr j) + (y - x)‖ + ‖x - ctr k‖ := norm_add_le _ _
      _ ≤ ‖-(y - ctr j)‖ + ‖y - x‖ + ‖x - ctr k‖ := by gcongr; exact norm_add_le _ _
      _ = _ := by rw [norm_neg]
  have := le_max_left (sc j.1) (sc k.1)
  have := le_max_right (sc j.1) (sc k.1)
  unfold tt
  linarith [sc_pos k.1]

lemma botE_reduced (k : Ix) {x : E2} (hx : x ∈ botE k.1) :
    x ∈ OMA.S_mo_13215.reducedBoundary mu nu := by
  rw [mem_botE] at hx
  obtain ⟨⟨hu1, hu2⟩, hx1⟩ := hx
  have ht := tt_pos k.1.1
  have hxk : x ∈ cbox k.1 := by
    rw [mem_cbox]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hx' : x = pt (x 0) (c1 k.1 - tt k.1.1) := by rw [← hx1]; exact pt_eta x
  have hmu_le : ∀ s, MeasurableSet s → μk k.1 s ≤ mu s := fun s hs => by
    rw [mu, Measure.sum_apply _ hs]; exact ENNReal.le_tsum k
  have hpos : ∀ r : ℝ, 0 < r → 0 < mu (ball x r) := by
    intro r hr
    refine lt_of_lt_of_le ?_ (hmu_le _ measurableSet_ball)
    simp only [μk, Measure.add_apply]
    refine lt_of_lt_of_le ?_ (le_add_right (le_add_right (le_add_right le_rfl)))
    exact segm_ball_pos (cont_ptl _) ⟨hu1, hu2⟩ hr (fun t => by rw [hx', dist_pt_same]; simp)
  refine ⟨hpos, e1, norm_e1, ?_⟩
  set δ := min (tt k.1.1) (min (x 0 - (c0 k.1 - tt k.1.1)) (c0 k.1 + tt k.1.1 - x 0))
  have hδ : 0 < δ := lt_min ht (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ tt k.1.1 := min_le_left _ _
  have hδ2 : δ ≤ x 0 - (c0 k.1 - tt k.1.1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ c0 k.1 + tt k.1.1 - x 0 := (min_le_right _ _).trans (min_le_right _ _)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
  have hS : MeasurableSet (ball x r ∩ {y | nu y ≠ e1}) :=
    measurableSet_ball.inter (measurable_nu (measurableSet_singleton e1).compl)
  have hnull : mu (ball x r ∩ {y | nu y ≠ e1}) = 0 := by
    rw [mu, Measure.sum_apply _ hS, ENNReal.tsum_eq_zero]
    intro j
    by_cases hj : j = k
    · subst hj
      simp only [μk, Measure.add_apply]
      rw [segm_zero (cont_ptl _) hS, segm_zero (cont_ptl _) hS, segm_zero (cont_ptr _) hS,
        segm_zero (cont_ptr _) hS]
      · simp
      all_goals
        intro t ht' hy
        obtain ⟨hb, hn⟩ := hy
        rw [mem_ball] at hb
        beta_reduce at hb
        obtain ⟨h1, h2⟩ := ht'
        first
        | exact hn (nu_bot j ⟨h1, h2⟩)
        | (have := coord_le (pt t (c1 j.1 + tt j.1.1)) x 1; simp only [pt1] at this
           rw [abs_le] at this; linarith)
        | (have := coord_le (pt (c0 j.1 - tt j.1.1) t) x 0; simp only [pt0] at this
           rw [abs_le] at this; linarith)
        | (have := coord_le (pt (c0 j.1 + tt j.1.1) t) x 0; simp only [pt0] at this
           rw [abs_le] at this; linarith)
    · apply μk_zero j.1 hS
      intro y hy ⟨hb, _⟩
      have := far_box j.2 k.2 (fun h => hj (Subtype.ext h)) hy hxk
      rw [mem_ball] at hb; linarith
  have hae : ∀ᵐ y ∂(mu.restrict (ball x r)), nu y = e1 := by
    rw [ae_restrict_iff' measurableSet_ball]
    refine measure_mono_null (fun y hy => ?_) hnull
    have hy' := _root_.not_imp.1 hy
    exact ⟨hy'.1, hy'.2⟩
  have hI : ∫ y in ball x r, nu y ∂mu = ∫ y in ball x r, e1 ∂mu := integral_congr_ae hae
  rw [hI, setIntegral_const, measureReal_def, smul_smul, inv_mul_cancel₀, one_smul]
  exact ENNReal.toReal_ne_zero.mpr ⟨(hpos r hr0).ne', measure_ne_top _ _⟩

lemma iso_l (b : ℝ) : Isometry (fun t : ℝ => pt t b) :=
  Isometry.of_dist_eq (fun t u => dist_pt_same t u b)

lemma H1_pos (b a a' : ℝ) (h : a < a') :
    0 < Measure.hausdorffMeasure (1:ℝ) ((fun t : ℝ => pt t b) '' Ioo a a') := by
  rw [(iso_l b).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real, Real.volume_Ioo]
  simp [h]

end OMA.Disp

open OMA.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13215.main) := by
  intro h
  have hW : OMA.S_mo_13215.IsWeakGrad Om 1 W G :=
    weak_of_conv W G (W_meas _) (G_meas _) Phi (fun n => ⟨Phi_smooth n, Phi_cs n⟩) (conv1 Om) (conv2 Om)
  have hyp : ∀ η : E2 → E2, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ Om →
      ∫ x in Eset, (W x * (∑ i : Fin 2, fderiv ℝ η x (EuclideanSpace.single i 1) i)
        + inner ℝ (G x) (η x)) = 0 := by
    intro η _ _ _
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨h1, h2⟩ := W_on_box k.2 hk
    simp [h1, h2]
  obtain ⟨wn, hwn, hc1, -⟩ := h 2 1 (by norm_num) le_rfl Om Eset Om isOpen_ball isBounded_ball
    meas_Eset Eset_sub isOpen_ball subset_rfl mu nu gg_data W G hW
    ⟨Phi, fun n => ⟨fun k => Phi_smooth n (N := k), Phi_cs n,
      (Phi_tsupport n).trans (closedBall_subset_ball (by norm_num))⟩,
      by rw [ENNReal.ofReal_one]; exact conv1 Om, by rw [ENNReal.ofReal_one]; exact conv2 Om⟩ hyp
  have hz : ∀ n, ∀ x ∈ Aset, wn n x = 0 := by
    intro n x hx
    by_contra hne
    obtain ⟨hC, _, _, hH⟩ := hwn n
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      ((isOpen_ne_fun hC.continuous continuous_const).inter isOpen_ball) x ⟨hne, Aset_sub hx⟩
    obtain ⟨k, hk, hd, hs⟩ := density hx (ε := ε/2) (by linarith)
    have ht := tt_pos k.1
    have hsub : (fun t : ℝ => pt t (c1 k - tt k.1)) '' Ioo (c0 k - tt k.1) (c0 k + tt k.1) ⊆
        Om ∩ OMA.S_mo_13215.reducedBoundary mu nu ∩ {x | wn n x ≠ 0} := by
      rintro _ ⟨t, ht', rfl⟩
      have hb : pt t (c1 k - tt k.1) ∈ botE k := mem_botE.mpr ⟨ht', by simp⟩
      have h1 := cbox_sub k (botE_sub k hb)
      have hin : pt t (c1 k - tt k.1) ∈ ball x ε := by
        rw [mem_ball, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub (pt t (c1 k - tt k.1)) (ctr k) x
        rw [norm_sub_rev (ctr k) x] at this
        linarith
      exact ⟨⟨(hball hin).2, botE_reduced ⟨k, hk⟩ hb⟩, (hball hin).1⟩
    have h2 : ((2:ℕ):ℝ) - 1 = 1 := by norm_num
    rw [h2] at hH
    have := measure_mono (μ := Measure.hausdorffMeasure (1:ℝ)) hsub
    rw [hH] at this
    have := H1_pos (c1 k - tt k.1) (c0 k - tt k.1) (c0 k + tt k.1) (by linarith)
    simp_all
  have hlow : ∀ n, volume Aset ≤
      eLpNorm (fun x => wn n x - W x) (ENNReal.ofReal 1) (volume.restrict Om) := by
    intro n
    rw [ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_enorm]
    calc volume Aset = ∫⁻ _ in Aset, 1 := (setLIntegral_one _).symm
      _ = ∫⁻ x in Aset, ‖wn n x - W x‖ₑ :=
          setLIntegral_congr_fun meas_Aset (fun x hx => by simp [hz n x hx, W_on_A hx])
      _ ≤ _ := lintegral_mono_set Aset_sub
  have := ge_of_tendsto' hc1 hlow
  exact (vol_A_pos.trans_le this).ne' rfl
