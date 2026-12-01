import OMAStatements.S_mo_435068

-- Problem: Coupled 1-dimensional Allen-Cahn system
-- Upstream: formal-conjectures statements/mo-435068.lean:0 (declaration OMA.S_mo_435068.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)

open Set

private theorem deriv_nonneg_at_left_min {f : ℝ → ℝ} {a b f' : ℝ}
    (hab : a < b) (hf : HasDerivWithinAt f f' (Icc a b) a)
    (hmin : IsMinOn f (Icc a b) a) : 0 ≤ f' := by
  have ht : b - a ∈ posTangentConeAt (Icc a b) a :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hab.le])
  have h := hmin.localize.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt ht
  have hmul : 0 ≤ (b - a) * f' := by simpa [smul_eq_mul] using h
  exact nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hab)

private theorem deriv_nonpos_at_right_min {f : ℝ → ℝ} {a b f' : ℝ}
    (hab : a < b) (hf : HasDerivWithinAt f f' (Icc a b) b)
    (hmin : IsMinOn f (Icc a b) b) : f' ≤ 0 := by
  have ht : a - b ∈ posTangentConeAt (Icc a b) b :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc hab.le])
  have h := hmin.localize.hasFDerivWithinAt_nonneg hf.hasFDerivWithinAt ht
  have hmul : 0 ≤ (a - b) * f' := by simpa [smul_eq_mul] using h
  exact nonpos_of_mul_nonneg_right hmul (sub_neg.mpr hab)

-- An exponential bound on f² + g² gives uniqueness in both directions.
private theorem zero_of_zero_cauchy_data {f g q : ℝ → ℝ} {a b c : ℝ}
    (hq : ContinuousOn q (Icc a b))
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (g x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (q x * f x) (Icc a b) x)
    (hc : c ∈ Icc a b) (hfc : f c = 0) (hgc : g c = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  let E (x : ℝ) := f x ^ 2 + g x ^ 2
  let D (x : ℝ) := 2 * (1 + q x) * (f x * g x)
  have hE (x : ℝ) (hx : x ∈ Icc a b) : HasDerivWithinAt E (D x) (Icc a b) x := by
    apply (((hf x hx).pow 2).add ((hg x hx).pow 2)).congr_deriv
    dsimp [D]
    ring
  have hcE : E c = 0 := by simp [E, hfc, hgc]
  have hqc : ContinuousOn (fun x => |1 + q x|) (Icc a b) :=
    (continuousOn_const.add hq).abs
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hc⟩ hqc
  let K := |1 + q m|
  have hbound (x : ℝ) (hx : x ∈ Icc a b) : |D x| ≤ K * E x := by
    have habs : 2 * |f x * g x| ≤ E x := by
      change _ ≤ f x ^ 2 + g x ^ 2
      rcases le_total 0 (f x * g x) with h | h
      · rw [abs_of_nonneg h]
        nlinarith [sq_nonneg (f x - g x)]
      · rw [abs_of_nonpos h]
        nlinarith [sq_nonneg (f x + g x)]
    calc
      |D x| = |1 + q x| * (2 * |f x * g x|) := by
        simp only [D, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      _ ≤ K * E x := mul_le_mul (hmax hx) habs (by positivity) (abs_nonneg _)
  have hderiv (k x : ℝ) (hx : x ∈ Icc a b) :
      HasDerivWithinAt (fun y => Real.exp (k * y) * E y)
        (Real.exp (k * x) * (k * E x + D x)) (Icc a b) x := by
    apply (((hasDerivWithinAt_id x (Icc a b)).const_mul k).exp.mul (hE x hx)).congr_deriv
    dsimp
    ring
  have hmono : MonotoneOn (fun x => Real.exp (K * x) * E x) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun x hx => (hderiv K x hx).continuousWithinAt)
      (fun x hx => (hderiv K x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    exact mul_nonneg (Real.exp_pos _).le (by linarith [(abs_le.mp (hbound x (interior_subset hx))).1])
  have hanti : AntitoneOn (fun x => Real.exp (-K * x) * E x) (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun x hx => (hderiv (-K) x hx).continuousWithinAt)
      (fun x hx => (hderiv (-K) x (interior_subset hx)).mono interior_subset) ?_
    intro x hx
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [(abs_le.mp (hbound x (interior_subset hx))).2])
  intro x hx
  have hEx : E x ≤ 0 := by
    rcases le_total x c with hxc | hcx
    · have h := hmono hx hc hxc
      exact nonpos_of_mul_nonpos_right (by simpa only [hcE, mul_zero] using h) (Real.exp_pos _)
    · have h := hanti hc hx hcx
      exact nonpos_of_mul_nonpos_right (by simpa only [hcE, mul_zero] using h) (Real.exp_pos _)
  change f x ^ 2 + g x ^ 2 ≤ 0 at hEx
  by_contra h
  exact (not_lt_of_ge hEx) (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _))

private theorem exists_pos_interval {v : ℝ → ℝ} {a b t : ℝ}
    (hv : ContinuousOn v (Icc a b)) (ha : v a ≤ 0) (hb : v b = 0)
    (ht : t ∈ Icc a b) (hpos : 0 < v t) :
    ∃ l r, l ∈ Icc a b ∧ r ∈ Icc a b ∧ l < t ∧ t < r ∧
      v l = 0 ∧ v r = 0 ∧ ∀ x ∈ Ioo l r, 0 < v x := by
  let Z (l r : ℝ) := Icc l r ∩ v ⁻¹' ({0} : Set ℝ)
  have hZ {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) : IsCompact (Z l r) := by
    have hcont := hv.mono (Icc_subset_Icc hl hr)
    exact isCompact_Icc.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hleft : (Z a t).Nonempty := by
    obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc ht.1
      (hv.mono (Icc_subset_Icc le_rfl ht.2)) (show 0 ∈ Icc (v a) (v t) from ⟨ha, hpos.le⟩)
    exact ⟨z, hz, hvz⟩
  have hright : (Z t b).Nonempty :=
    ⟨b, right_mem_Icc.mpr ht.2, hb⟩
  obtain ⟨l, hl, hmax⟩ := (hZ le_rfl ht.2).exists_isMaxOn hleft continuousOn_id
  obtain ⟨r, hr, hmin⟩ := (hZ ht.1 le_rfl).exists_isMinOn hright continuousOn_id
  have hl0 : v l = 0 := hl.2
  have hr0 : v r = 0 := hr.2
  have hlt : l < t := hl.1.2.lt_of_ne (by intro h; subst l; linarith)
  have htr : t < r := hr.1.1.lt_of_ne (by intro h; subst r; linarith)
  refine ⟨l, r, ⟨hl.1.1, hl.1.2.trans ht.2⟩, ⟨ht.1.trans hr.1.1, hr.1.2⟩,
    hlt, htr, hl0, hr0, ?_⟩
  intro x hx
  by_contra! hn
  rcases le_total x t with hxt | htx
  · obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc hxt
      (hv.mono (Icc_subset_Icc (hl.1.1.trans hx.1.le) ht.2))
      (show 0 ∈ Icc (v x) (v t) from ⟨hn, hpos.le⟩)
    have hz' : z ∈ Z a t := ⟨⟨hl.1.1.trans (hx.1.le.trans hz.1), hz.2⟩, hvz⟩
    exact (not_le_of_gt (hx.1.trans_le hz.1)) (hmax hz')
  · obtain ⟨z, hz, hvz⟩ := intermediate_value_Icc' htx
      (hv.mono (Icc_subset_Icc ht.1 (hx.2.le.trans hr.1.2)))
      (show 0 ∈ Icc (v x) (v t) from ⟨hn, hpos.le⟩)
    have hz' : z ∈ Z t b := ⟨⟨hz.1, hz.2.trans (hx.2.le.trans hr.1.2)⟩, hvz⟩
    exact (not_le_of_gt (hz.2.trans_lt hx.2)) (hmin hz')

private theorem nonpos_of_wronskian {u du v dv R : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ x ∈ Icc a b, 0 ≤ u x)
    (hva : v a ≤ 0) (hvb : v b = 0)
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (dv x) (Icc a b) x)
    (hW : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun x => u x * dv x - du x * v x) (R x) (Icc a b) x)
    (hR : ∀ x ∈ Ioo a b, 0 < v x → 0 < R x) :
    ∀ x ∈ Icc a b, v x ≤ 0 := by
  intro t ht
  by_contra! hvt
  obtain ⟨l, r, hl, hr, hlt, htr, hl0, hr0, hpos⟩ :=
    exists_pos_interval (fun x hx => (hv x hx).continuousWithinAt) hva hvb ht hvt
  have hlr := hlt.trans htr
  have hsub : Icc l r ⊆ Icc a b := Icc_subset_Icc hl.1 hr.2
  have hmin (x : ℝ) (hx : x ∈ Icc l r) : 0 ≤ v x := by
    rcases eq_or_lt_of_le hx.1 with he | he
    · simpa [← he, hl0]
    rcases eq_or_lt_of_le hx.2 with he' | he'
    · simpa [he', hr0]
    exact (hpos x ⟨he, he'⟩).le
  have hdl := deriv_nonneg_at_left_min hlr ((hv l hl).mono hsub)
    (show IsMinOn v (Icc l r) l from fun x hx => hl0.symm ▸ hmin x hx)
  have hdr := deriv_nonpos_at_right_min hlr ((hv r hr).mono hsub)
    (show IsMinOn v (Icc l r) r from fun x hx => hr0.symm ▸ hmin x hx)
  have hWcont : ContinuousOn (fun x => u x * dv x - du x * v x) (Icc a b) :=
    fun x hx => (hW x hx).continuousWithinAt
  have hmono : StrictMonoOn (fun x => u x * dv x - du x * v x) (Icc l r) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc l r) (hWcont.mono hsub)
    · intro x hx
      exact (hW x (hsub (interior_subset hx))).mono (interior_subset.trans hsub)
    · intro x hx
      rw [interior_Icc] at hx
      exact hR x ⟨hl.1.trans_lt hx.1, hx.2.trans_le hr.2⟩ (hpos x hx)
  have h := hmono (left_mem_Icc.mpr hlr.le) (right_mem_Icc.mpr hlr.le) hlr
  simp only [hl0, hr0, mul_zero, sub_zero] at h
  exact (not_lt_of_ge ((mul_nonpos_of_nonneg_of_nonpos (hu r hr) hdr).trans
    (mul_nonneg (hu l hl) hdl))) h

theorem OMA.solution : type_of% @OMA.S_mo_435068.main := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro ε hε _ u du v dv hua hub hva hvb hu h
  let I := Icc (-1 : ℝ) 1
  let A (x : ℝ) := u x * (u x ^ 2 - 1) / ε ^ 2
  let q (x : ℝ) := (3 * u x ^ 2 - 1) / ε ^ 2
  have hab : (-1 : ℝ) < 1 := by norm_num
  have ha : (-1 : ℝ) ∈ I := left_mem_Icc.mpr hab.le
  have hb : (1 : ℝ) ∈ I := right_mem_Icc.mpr hab.le
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hU (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt u (du x) I x := (h x hx).1
  have hDU (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt du (A x) I x := (h x hx).2.1
  have hV (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt v (dv x) I x := (h x hx).2.2.1
  have hDV (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt dv (q x * v x) I x := by
    apply (h x hx).2.2.2.congr_deriv
    dsimp [q]
    ring
  have hUc : ContinuousOn u I := fun x hx => (hU x hx).continuousWithinAt
  have hUn (x : ℝ) (hx : x ∈ I) : 0 ≤ u x := by
    rcases eq_or_lt_of_le hx.1 with he | he
    · simpa [← he, hua]
    rcases eq_or_lt_of_le hx.2 with he' | he'
    · simpa [he', hub]
    exact (hu x ⟨he, he'⟩).le
  have huODE (x : ℝ) (hx : x ∈ I) :
      HasDerivWithinAt du (((u x ^ 2 - 1) / ε ^ 2) * u x) I x := by
    apply (hDU x hx).congr_deriv
    dsimp [A]
    ring
  have huq : ContinuousOn (fun x => (u x ^ 2 - 1) / ε ^ 2) I :=
    ((hUc.pow 2).sub continuousOn_const).div_const _
  have du_ne_zero (x : ℝ) (hx : x ∈ I) (hux : u x = 0) : du x ≠ 0 := by
    intro hdx
    exact (hu 0 h0).ne' (zero_of_zero_cauchy_data huq hU huODE hx hux hdx
      0 (Ioo_subset_Icc_self h0))
  have hdua : 0 < du (-1) := by
    refine lt_of_le_of_ne (deriv_nonneg_at_left_min hab (hU (-1) ha) ?_)
      (du_ne_zero (-1) ha hua).symm
    intro x hx
    rw [hua]
    exact hUn x hx
  have hdub : du 1 < 0 := by
    refine lt_of_le_of_ne (deriv_nonpos_at_right_min hab (hU 1 hb) ?_)
      (du_ne_zero 1 hb hub)
    intro x hx
    rw [hub]
    exact hUn x hx
  have hW (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt
      (fun y => u y * dv y - du y * v y) (2 * u x ^ 3 * v x / ε ^ 2) I x := by
    apply (((hU x hx).mul (hDV x hx)).sub ((hDU x hx).mul (hV x hx))).congr_deriv
    dsimp [q, A]
    ring
  have hvn : ∀ x ∈ I, v x ≤ 0 := by
    refine nonpos_of_wronskian hUn (by rw [hva]; norm_num) hvb hV hW ?_
    intro x hx hvx
    exact div_pos (mul_pos (mul_pos (by norm_num) (pow_pos (hu x hx) 3)) hvx) (pow_pos hε 2)
  have hqc : ContinuousOn q I :=
    (((hUc.pow 2).const_mul 3).sub continuousOn_const).div_const _
  have hdvb : 0 < dv 1 := by
    have hmin : IsMinOn (fun x => - v x) I 1 := by
      intro x hx
      change -v 1 ≤ -v x
      rw [hvb, neg_zero]
      exact neg_nonneg.mpr (hvn x hx)
    have hn := deriv_nonpos_at_right_min hab (hV 1 hb).neg hmin
    refine lt_of_le_of_ne (by linarith) (Ne.symm ?_)
    intro hd
    have hz := zero_of_zero_cauchy_data hqc hV hDV hb hvb hd (-1) ha
    linarith
  have hA (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt A (q x * du x) I x := by
    apply (((hU x hx).mul (((hU x hx).pow 2).sub_const 1)).div_const (ε ^ 2)).congr_deriv
    dsimp [q]
    ring
  let W (x : ℝ) := du x * dv x - A x * v x
  have hW' (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt W 0 I x := by
    apply (((hDU x hx).mul (hDV x hx)).sub ((hA x hx).mul (hV x hx))).congr_deriv
    ring
  have hconst : W 1 = W (-1) :=
    constant_of_derivWithin_zero (fun x hx => (hW' x hx).differentiableWithinAt)
      (fun x hx => (hW' x (Ico_subset_Icc_self hx)).derivWithin
        (uniqueDiffOn_Icc hab x (Ico_subset_Icc_self hx))) 1 hb
  have hprod : du 1 * dv 1 = du (-1) * dv (-1) := by
    simpa [W, A, hua, hva, hvb] using hconst
  have hneg : du (-1) * dv (-1) < 0 := hprod ▸ mul_neg_of_neg_of_pos hdub hdvb
  exact neg_of_mul_neg_right hneg hdua.le
