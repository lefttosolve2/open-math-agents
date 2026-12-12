import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @chaselario
/-
A diameter chord of the finite critical-value set determines an arc. Rotate the
chord to be vertical. The distances to its endpoints bound every imaginary part;
the circle equation then bounds the real parts from below. This controls the
stereographic parameter without choosing a branch of the complex argument.
Translate to kill the next-to-leading coefficient and separate the source
isometry from the dilation so that the Hausdorff length is preserved.
-/

open Polynomial Complex MeasureTheory Set
open scoped ENNReal

private lemma unit_coord {z : ℂ} (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have h := congrArg (fun x : ℝ => x ^ 2) hz
  change ‖z‖ ^ 2 = 1 ^ 2 at h
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith

private lemma mul_dist {v : ℂ} (hv : ‖v‖ = 1) (x y : ℂ) :
    ‖v*x - v*y‖ = ‖x-y‖ := by rw [← mul_sub, norm_mul, hv, one_mul]

/-- Pick the most widely separated critical values and rotate their bisector
to the positive real axis. Both extremal points remain in the image. -/
private lemma extremal_chord {K : Set ℂ} (hK : K.Finite)
    (hu : ∀ z ∈ K, ‖z‖ = 1) (hne : ∃ x ∈ K, ∃ y ∈ K, x ≠ y)
    (hs : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2 * (1/400 : ℝ)) :
    ∃ (v a b : ℂ), ‖v‖ = 1 ∧ a ∈ K ∧ b ∈ K ∧
      0 < (v*a).re ∧ (v*b).re = (v*a).re ∧ (v*b).im = -(v*a).im ∧
      0 < (v*a).im ∧ (v*a).im ≤ 1/400 ∧
      ∀ z ∈ K, ‖v*z - v*a‖ ≤ 2 * (v*a).im ∧ ‖v*z - v*b‖ ≤ 2 * (v*a).im := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hne
  obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, hmax⟩ :=
    (hK.isCompact.prod hK.isCompact).exists_isMaxOn
      (show (K ×ˢ K).Nonempty from ⟨(x,y), hx, hy⟩)
      (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (by fun_prop)
  have hpos : 0 < ‖a-b‖ :=
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)).trans_le (hmax (show (x,y) ∈ K ×ˢ K from ⟨hx,hy⟩))
  have hsmall := hs a ha b hb
  have hab : a+b ≠ 0 := by
    intro h
    have ht := norm_add_le (a-b) (a+b)
    rw [show a-b+(a+b) = (2:ℂ)*a by ring, norm_mul, hu a ha, h, norm_zero] at ht
    norm_num at ht
    linarith
  let v : ℂ := (‖a+b‖ : ℂ)/(a+b)
  have hv : ‖v‖ = 1 := by
    simp [v, Complex.norm_real, div_self, hab]
  let A := v*a
  let B := v*b
  have he : A + B = (‖a+b‖ : ℂ) := by
    rw [show A + B = v*(a+b) by dsimp [A,B]; ring]
    exact div_mul_cancel₀ _ hab
  have hre : A.re + B.re = ‖a+b‖ := by simpa using congrArg Complex.re he
  have him : A.im + B.im = 0 := by simpa using congrArg Complex.im he
  have hsum : 0 < A.re + B.re := hre.symm ▸ norm_pos_iff.mpr hab
  have hA : ‖A‖ = 1 := by simp [A,hv,hu _ ha]
  have hB : ‖B‖ = 1 := by simp [B,hv,hu _ hb]
  have hr : B.re = A.re := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (B.re-A.re)*(A.re+B.re)=0 by
      nlinarith [unit_coord hA, unit_coord hB, congrArg (fun x : ℝ => x^2)
        (show B.im = -A.im by linarith)])).resolve_right hsum.ne'
  have hd : ‖a-b‖ = |2 * A.im| := by
    rw [← mul_dist hv]
    have h : A-B = (2*A.im : ℝ) * (I : ℂ) := by
      apply Complex.ext <;> simp [hr]
      linarith
    change ‖A-B‖ = _
    rw [h, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hdist (z : ℂ) (hz : z ∈ K) :
      ‖v*z-A‖ ≤ ‖a-b‖ ∧ ‖v*z-B‖ ≤ ‖a-b‖ := by
    dsimp [A,B]
    rw [mul_dist hv, mul_dist hv]
    exact ⟨hmax (show (z,a) ∈ K ×ˢ K from ⟨hz,ha⟩),
           hmax (show (z,b) ∈ K ×ˢ K from ⟨hz,hb⟩)⟩
  by_cases hi : 0 ≤ A.im
  · rw [abs_of_nonneg (by positivity : 0 ≤ 2 * A.im)] at hd
    refine ⟨v,a,b,hv,ha,hb,?_,hr,?_,?_,?_,?_⟩
    · change 0 < A.re; linarith
    · change B.im = -A.im; linarith
    · change 0 < A.im; linarith
    · change A.im ≤ 1/400; linarith
    · intro z hz
      exact hd ▸ hdist z hz
  · rw [abs_of_neg (by linarith : 2 * A.im < 0)] at hd
    have hbim : ‖a-b‖ = 2*B.im := by linarith
    refine ⟨v,b,a,hv,hb,ha,?_,hr.symm,?_,?_,?_,?_⟩
    · change 0 < B.re; linarith
    · change A.im = -B.im; linarith
    · change 0 < B.im; linarith
    · change B.im ≤ 1/400; linarith
    · intro z hz
      exact hbim ▸ (hdist z hz).symm

/-- On the right-hand arc, stereographic projection is the real coordinate
used in the critical-value normal form. -/
private lemma cayley {z : ℂ} (hz : ‖z‖ = 1) (hr : 0 < z.re)
    {τ r : ℝ} (hτ : 0 < τ) (ht : z.im = τ * r * (1 + z.re)) :
    ((2 * I * (τ : ℂ))⁻¹) * (z - 1) =
      (r : ℂ) / (1 - I * (τ : ℂ) * (r : ℂ)) := by
  have hne : 1 - I * (τ : ℂ) * (r : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have hp : 1 + (z.re : ℂ) ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hx : (z-1)*(1+(z.re : ℂ)) = I*(z.im : ℂ)*(z+1) := by
    apply Complex.ext <;> simp only [mul_re, mul_im, sub_re, sub_im, add_re, add_im,
      ofReal_re, ofReal_im, one_re, one_im, I_re, I_im] <;> nlinarith [unit_coord hz]
  have ht' : (z.im : ℂ) = (τ:ℂ) * r * (1+(z.re : ℂ)) := by exact_mod_cast ht
  rw [ht'] at hx
  have hm : z-1 = I*(τ:ℂ)*r*(z+1) := by
    apply mul_right_cancel₀ hp
    rw [hx]; ring
  have ht0 : (τ:ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  rw [eq_div_iff hne, mul_assoc]
  have hh : (2 * I * (τ:ℂ)) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) ht0
  apply mul_left_cancel₀ hh
  rw [mul_inv_cancel_left₀ hh]
  linear_combination hm

private lemma arc_interval {A B z : ℂ} (ha : ‖A‖ = 1) (hz : ‖z‖ = 1)
    (ha0 : 0 < A.re) (hb : B.im = -A.im)
    (hi : 0 < A.im) (hu : A.im ≤ 1/400)
    (hza : ‖z-A‖ ≤ 2 * A.im) (hzb : ‖z-B‖ ≤ 2 * A.im) :
    let τ := A.im / (1 + A.re)
    ∃ r : ℝ, r ∈ Icc (-1 : ℝ) 1 ∧
      ((2 * I * (τ : ℂ))⁻¹) * (z - 1) =
        (r : ℂ) / (1 - I * (τ : ℂ) * (r : ℂ)) := by
  intro τ
  have hτ : 0 < τ := div_pos hi (by linarith)
  have hl : -A.im ≤ z.im := by
    have h := (abs_le.mp ((abs_im_le_norm (z-A)).trans hza)).1
    rw [sub_im] at h; linarith
  have hh : z.im ≤ A.im := by
    have h := (abs_le.mp ((abs_im_le_norm (z-B)).trans hzb)).2
    rw [sub_im, hb] at h; linarith
  have hR : 99/100 < A.re := by nlinarith [unit_coord ha]
  have hzr : 0 < z.re := by
    have h := (abs_le.mp ((abs_re_le_norm (z-A)).trans hza)).1
    rw [sub_re] at h; linarith
  have hc : A.re ≤ z.re := by
    nlinarith [unit_coord ha, unit_coord hz, mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ A.im + z.im by linarith)]
  have hp : 0 < τ * (1 + z.re) := mul_pos hτ (by linarith)
  have hd : A.im ≤ τ * (1 + z.re) := by
    calc A.im = τ * (1 + A.re) := (div_mul_cancel₀ _ (by linarith : 1 + A.re ≠ 0)).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hτ.le
  refine ⟨z.im / (τ * (1 + z.re)), ⟨(le_div_iff₀ hp).2 (by linarith),
    (div_le_iff₀ hp).2 (by linarith)⟩, cayley hz hzr hτ ?_⟩
  field_simp

/- Normalize the leading two coefficients by translating the input and taking
roots of the two rescalings. After undoing the dilation by σ the only change
in the source is an isometry, so Hausdorff length is unchanged. -/
set_option maxHeartbeats 800000 in
private lemma normalize_poly {n : ℕ} (hn : 2 ≤ n) {q : ℂ[X]}
    (hm : q.Monic) (hd : q.natDegree = n) {v d : ℂ} (hv : ‖v‖ = 1) (hl : d ≠ 0) :
    ∃ (G : ℂ[X]) (σ : ℂ) (e : ℂ ≃ ℂ),
      G.Monic ∧ G.natDegree = n ∧ G.coeff (n-1) = 0 ∧
      (∀ z, G.derivative.IsRoot z ↔ q.derivative.IsRoot (e z)) ∧
      (∀ z, G.eval z = d⁻¹ * (v * q.eval (e z) - 1)) ∧
      σ ^ n = d ∧ Erdos114.lemniscateLength q =
        Erdos114.lemniscateLength (1 + C d * G.comp (C σ⁻¹ * X)) := by
  have hn' : 0 < n := by omega
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq v⁻¹ hn'
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq d hn'
  have hs : σ ≠ 0 := fun h => hl (hσ.symm.trans (by simp [h, hn'.ne']))
  have ha : ‖α‖ = 1 := (pow_left_inj₀ (norm_nonneg α) zero_le_one hn'.ne').mp
    (by rw [← norm_pow, hα, norm_inv, hv, inv_one, one_pow])
  have ha0 : α ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  let c := -q.coeff (n - 1) / (n : ℂ)
  have hc : (taylor c q).coeff (n-1) = 0 := by
    have hd' : (hasseDeriv (n-1) q).natDegree < 2 := by
      have h := natDegree_hasseDeriv_le q (n-1)
      omega
    have hb : n.choose (n-1) = n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
      exact Nat.choose_succ_self_right k
    have hcoef : q.coeff n = 1 := hd ▸ hm.coeff_natDegree
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn'.ne'
    rw [taylor_coeff, eval_eq_sum_range' hd', Finset.sum_range_succ, Finset.sum_range_one,
      hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self,
      show 1 + (n - 1) = n by omega, hb, hcoef]
    simp only [c, Nat.cast_one, one_mul, mul_one, pow_zero, pow_one]
    field_simp
    ring
  let a := α * σ
  have ha' : a ≠ 0 := mul_ne_zero ha0 hs
  let Q := (taylor c q).comp (C a * X)
  let G := C d⁻¹ * (C v * Q - 1)
  let e : ℂ ≃ ℂ := {
    toFun := fun z => a * z + c
    invFun := fun z => (z-c)/a
    left_inv := by intro z; simp [ha']
    right_inv := by intro z; field_simp; ring }
  have hdeg : G.natDegree ≤ n := by
    apply (natDegree_C_mul_le _ _).trans
    apply (natDegree_sub_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans ?_) (by simp)
    simp only [Q, natDegree_comp, natDegree_taylor, hd,
      natDegree_C_mul ha', natDegree_X, mul_one, le_refl]
  have hcoeff (j : ℕ) (hj : 0 < j) :
      G.coeff j = d⁻¹ * (v * ((taylor c q).coeff j * a ^ j)) := by
    simp only [G, Q, coeff_C_mul, coeff_sub, comp_C_mul_X_coeff, coeff_one,
      if_neg hj.ne', sub_zero]
  have htop : G.coeff n = 1 := by
    have ht : (taylor c q).coeff n = 1 := by
      rw [← hd, coeff_taylor_natDegree, hm.leadingCoeff]
    rw [hcoeff n hn', ht, one_mul, show a ^ n = v⁻¹ * d by rw [show a = α * σ from rfl, mul_pow, hα, hσ]]
    field_simp
  have hcrit (z : ℂ) : G.derivative.IsRoot z ↔ q.derivative.IsRoot (e z) := by
    simp [G, Q, taylor_apply, Polynomial.IsRoot, derivative_comp,
      eval_comp, e, hl, hv0, ha']
  have hev (z : ℂ) : G.eval z = d⁻¹ * (v * q.eval (e z) - 1) := by
    simp [G, Q, eval_comp, taylor_eval, e]
  refine ⟨G, σ, e, monic_of_natDegree_le_of_coeff_eq_one n hdeg htop,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [htop]; norm_num), ?_, hcrit, hev, hσ, ?_⟩
  · rw [hcoeff _ (by omega), hc, zero_mul, mul_zero, mul_zero]
  · let f : ℂ ≃ᵢ ℂ := {
      toEquiv := {
        toFun := fun z => α * z + c
        invFun := fun z => (z-c)/α
        left_inv := by intro z; simp [ha0]
        right_inv := by intro z; field_simp; ring }
      isometry_toFun := Isometry.of_dist_eq (by
        intro x y
        change dist (α*x+c) (α*y+c) = _
        rw [dist_add_right, dist_eq_norm, mul_dist ha, dist_eq_norm]) }
    have heq : Erdos114.lemniscate (1 + C d * G.comp (C σ⁻¹ * X)) =
        f ⁻¹' Erdos114.lemniscate q := by
      ext z
      have hh : e (σ⁻¹ * z) = f z := by
        change α * σ * (σ⁻¹ * z) + c = α * z + c
        field_simp
      simp only [Erdos114.lemniscate, mem_preimage, mem_ofPred_eq, eval_add, eval_one,
        eval_mul, eval_C, eval_comp, eval_X, hev, hh, mul_inv_cancel_left₀ hl,
        add_sub_cancel, norm_mul, hv, one_mul]
    rw [Erdos114.lemniscateLength, Erdos114.lemniscateLength, heq,
      IsometryEquiv.hausdorffMeasure_preimage]

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hn q hm hd hu hne hs
  let K := q.eval '' {z | q.derivative.IsRoot z}
  have hder : q.derivative ≠ 0 := by
    intro h
    have h' := natDegree_derivative q
    rw [h, natDegree_zero, hd] at h'
    omega
  have hf : K.Finite := (finite_setOfPred_isRoot hder).image _
  have huK : ∀ z ∈ K, ‖z‖ = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hu _ hx
  have hnK : ∃ x ∈ K, ∃ y ∈ K, x ≠ y := by
    obtain ⟨x,y,hx,hy,hxy⟩ := hne
    exact ⟨_, ⟨x,hx,rfl⟩, _, ⟨y,hy,rfl⟩, hxy⟩
  have hsK : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ 2 * (1/400 : ℝ) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact hs _ _ hx hy
  obtain ⟨v,a,b,hv,ha,hb,hreal,hbr,hbi,hi,hcap,hclose⟩ :=
    extremal_chord hf huK hnK hsK
  have hunit (z : ℂ) (h : z ∈ K) : ‖v*z‖ = 1 := by rw [norm_mul, hv, huK z h, one_mul]
  let τ := (v*a).im / (1 + (v*a).re)
  have hden : 0 < 1 + (v*a).re := by linarith
  have hτ : 0 < τ := div_pos hi hden
  have hτu : τ ≤ 1/790 := by
    have hr : 99/100 < (v*a).re := by nlinarith [unit_coord (hunit a ha)]
    exact (div_le_iff₀ hden).2 (by linarith)
  have ht : τ * (1 + (v*a).re) = (v*a).im := div_mul_cancel₀ _ hden.ne'
  have hscale : 2 * I * (τ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (by exact_mod_cast hτ.ne')
  obtain ⟨G,σ,e,hgm,hgd,hgc,hge,hev,hσ,hlen⟩ := normalize_poly hn hm hd hv hscale
  refine ⟨τ,G,σ,hτ,hτu,hgm,hgd,hgc,?_,?_,?_,hσ,hlen⟩
  · intro x hx
    have hz : q.eval (e x) ∈ K := ⟨_, (hge x).mp hx, rfl⟩
    rw [hev]
    exact arc_interval (hunit _ ha) (hunit _ hz) hreal hbi hi hcap
      (hclose _ hz).1 (hclose _ hz).2
  · have hp := cayley (hunit _ ha) hreal (r := 1) hτ (by simpa using ht.symm)
    obtain ⟨x,hx,hxe⟩ := ha
    change q.eval x = a at hxe
    refine ⟨e.symm x, (hge _).mpr (by rw [e.apply_symm_apply]; exact hx), ?_⟩
    rw [hev, e.apply_symm_apply, hxe]
    simpa using hp
  · have hp := cayley (hunit _ hb) (hbr.symm ▸ hreal) (r := -1) hτ (by
      rw [hbr,hbi]; linarith)
    obtain ⟨x,hx,hxe⟩ := hb
    change q.eval x = b at hxe
    refine ⟨e.symm x, (hge _).mpr (by rw [e.apply_symm_apply]; exact hx), ?_⟩
    rw [hev, e.apply_symm_apply, hxe]
    simpa using hp
