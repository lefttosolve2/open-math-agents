import OMAStatements.S_mo_346533
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Set Metric
open OMA.S_mo_346533

namespace OMA_Proof_346533

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def toC (v : R2) : ℂ := ⟨v 0, v 1⟩

private lemma toC_zero : toC 0 = 0 := rfl

private lemma toC_inj {u v : R2} (h : toC u = toC v) : u = v := by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

private lemma dist_sq_eq (x y : R2) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  have hnn : 0 ≤ dist (x 0) (y 0) ^ 2 + dist (x 1) (y 1) ^ 2 := by positivity
  rw [Real.sq_sqrt hnn, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma norm_toC_sub (x y : R2) : ‖toC (x - y)‖ = dist x y := by
  have h1 : ‖toC (x - y)‖ ^ 2 = dist x y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, dist_sq_eq]
    simp only [toC, PiLp.sub_apply]
    ring
  have h2 : 0 ≤ ‖toC (x - y)‖ := norm_nonneg _
  have h3 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma toC_rotateAbout_sub (p : R2) (θ : ℝ) (z : R2) :
    toC (rotateAbout p θ z - p) = Complex.exp ((θ : ℂ) * Complex.I) * toC (z - p) := by
  apply Complex.ext
  · simp only [toC, rotateAbout, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  · simp only [toC, rotateAbout, PiLp.sub_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    ring

private lemma rotateAbout_zero (p z : R2) : rotateAbout p 0 z = z := by
  suffices h : rotateAbout p 0 z - p = z - p from sub_left_inj.mp h
  apply toC_inj
  rw [toC_rotateAbout_sub]
  simp

private lemma rotateAbout_add (p : R2) (θ₁ θ₂ : ℝ) (z : R2) :
    rotateAbout p (θ₁ + θ₂) z = rotateAbout p θ₁ (rotateAbout p θ₂ z) := by
  suffices h : rotateAbout p (θ₁ + θ₂) z - p = rotateAbout p θ₁ (rotateAbout p θ₂ z) - p from
    sub_left_inj.mp h
  apply toC_inj
  rw [toC_rotateAbout_sub, toC_rotateAbout_sub, toC_rotateAbout_sub]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc]

private lemma rotateAbout_self (p : R2) (θ : ℝ) : rotateAbout p θ p = p := by
  suffices h : rotateAbout p θ p - p = p - p from sub_left_inj.mp h
  apply toC_inj
  rw [toC_rotateAbout_sub, sub_self, toC_zero, mul_zero]

private lemma rotateAbout_isometry (p : R2) (θ : ℝ) : Isometry (rotateAbout p θ) := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  have hsq : dist (rotateAbout p θ x) (rotateAbout p θ y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [rotateAbout, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1),
      mul_nonneg (sq_nonneg (x 0 - y 0)) (sq_nonneg (Real.cos θ)),
      show (p 0 + Real.cos θ * (x 0 - p 0) - Real.sin θ * (x 1 - p 1) -
            (p 0 + Real.cos θ * (y 0 - p 0) - Real.sin θ * (y 1 - p 1))) ^ 2 +
           (p 1 + Real.sin θ * (x 0 - p 0) + Real.cos θ * (x 1 - p 1) -
            (p 1 + Real.sin θ * (y 0 - p 0) + Real.cos θ * (y 1 - p 1))) ^ 2 =
           (Real.cos θ ^ 2 + Real.sin θ ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) by ring]
  have h1 : 0 ≤ dist (rotateAbout p θ x) (rotateAbout p θ y) := dist_nonneg
  have h2 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private noncomputable def rotateAboutHomeomorph (p : R2) (θ : ℝ) : R2 ≃ₜ R2 where
  toFun := rotateAbout p θ
  invFun := rotateAbout p (-θ)
  left_inv z := by rw [← rotateAbout_add, neg_add_cancel, rotateAbout_zero]
  right_inv z := by rw [← rotateAbout_add, add_neg_cancel, rotateAbout_zero]
  continuous_toFun := (rotateAbout_isometry p θ).continuous
  continuous_invFun := (rotateAbout_isometry p (-θ)).continuous

private lemma rotateAbout_exists_of_dist_eq (p s x₀ : R2) (h : dist s p = dist x₀ p) :
    ∃ θ : ℝ, rotateAbout p θ s = x₀ := by
  by_cases hs : s = p
  · rw [hs, dist_self] at h
    have hx : x₀ = p := dist_eq_zero.mp h.symm
    exact ⟨0, by rw [rotateAbout_zero, hs, hx]⟩
  · have hcs : toC (s - p) ≠ 0 := by
      intro h0
      apply hs
      have : s - p = 0 := toC_inj (h0.trans toC_zero.symm)
      exact sub_eq_zero.mp this
    let u : ℂ := toC (x₀ - p) / toC (s - p)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, norm_toC_sub, norm_toC_sub, h]
      have hpos : dist x₀ p ≠ 0 := by
        rw [← h]
        exact dist_ne_zero.mpr hs
      exact div_self hpos
    refine ⟨Complex.arg u, ?_⟩
    suffices hsub : rotateAbout p (Complex.arg u) s - p = x₀ - p from sub_left_inj.mp hsub
    apply toC_inj
    rw [toC_rotateAbout_sub]
    have hexp : Complex.exp ((Complex.arg u : ℂ) * Complex.I) = u := by
      have h1 := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm] at h1
      simpa using h1
    rw [hexp]
    exact div_mul_cancel₀ _ hcs

private lemma rotateAbout_eq_of_eq (p t : R2) (ht : t ≠ p) {θ₁ θ₂ : ℝ}
    (h : rotateAbout p θ₁ t = rotateAbout p θ₂ t) :
    rotateAbout p θ₁ = rotateAbout p θ₂ := by
  have hct : toC (t - p) ≠ 0 := by
    intro h0
    apply ht
    have : t - p = 0 := toC_inj (h0.trans toC_zero.symm)
    exact sub_eq_zero.mp this
  have h1 : toC (rotateAbout p θ₁ t - p) = toC (rotateAbout p θ₂ t - p) := by rw [h]
  rw [toC_rotateAbout_sub, toC_rotateAbout_sub] at h1
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
    mul_right_cancel₀ hct h1
  funext z
  suffices hsub : rotateAbout p θ₁ z - p = rotateAbout p θ₂ z - p from sub_left_inj.mp hsub
  apply toC_inj
  rw [toC_rotateAbout_sub, toC_rotateAbout_sub, hexp]

private lemma not_four_equidistant {a b c d : R2} {D : ℝ} (hD : 0 < D)
    (hab : dist a b = D) (hac : dist a c = D) (had : dist a d = D)
    (hbc : dist b c = D) (hbd : dist b d = D) (hcd : dist c d = D) : False := by
  let u0 : ℝ := b 0 - a 0
  let u1 : ℝ := b 1 - a 1
  let v0 : ℝ := c 0 - a 0
  let v1 : ℝ := c 1 - a 1
  let w0 : ℝ := d 0 - a 0
  let w1 : ℝ := d 1 - a 1
  have hu : u0 ^ 2 + u1 ^ 2 = D ^ 2 := by
    have h1 := dist_sq_eq b a
    rw [dist_comm, hab] at h1
    exact h1.symm
  have hv : v0 ^ 2 + v1 ^ 2 = D ^ 2 := by
    have h1 := dist_sq_eq c a
    rw [dist_comm, hac] at h1
    exact h1.symm
  have hw : w0 ^ 2 + w1 ^ 2 = D ^ 2 := by
    have h1 := dist_sq_eq d a
    rw [dist_comm, had] at h1
    exact h1.symm
  have huv : u0 * v0 + u1 * v1 = D ^ 2 / 2 := by
    have h1 := dist_sq_eq b c
    rw [hbc] at h1
    have h2 : (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) + (v0 ^ 2 + v1 ^ 2) - 2 * (u0 * v0 + u1 * v1) := by
      dsimp only [u0, u1, v0, v1]; ring
    linarith
  have huw : u0 * w0 + u1 * w1 = D ^ 2 / 2 := by
    have h1 := dist_sq_eq b d
    rw [hbd] at h1
    have h2 : (b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) + (w0 ^ 2 + w1 ^ 2) - 2 * (u0 * w0 + u1 * w1) := by
      dsimp only [u0, u1, w0, w1]; ring
    linarith
  have hvw : v0 * w0 + v1 * w1 = D ^ 2 / 2 := by
    have h1 := dist_sq_eq c d
    rw [hcd] at h1
    have h2 : (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 =
        (v0 ^ 2 + v1 ^ 2) + (w0 ^ 2 + w1 ^ 2) - 2 * (v0 * w0 + v1 * w1) := by
      dsimp only [v0, v1, w0, w1]; ring
    linarith
  have hgram :
      (u0 ^ 2 + u1 ^ 2) * ((v0 ^ 2 + v1 ^ 2) * (w0 ^ 2 + w1 ^ 2) - (v0 * w0 + v1 * w1) ^ 2) -
      (u0 * v0 + u1 * v1) * ((u0 * v0 + u1 * v1) * (w0 ^ 2 + w1 ^ 2) -
        (v0 * w0 + v1 * w1) * (u0 * w0 + u1 * w1)) +
      (u0 * w0 + u1 * w1) * ((u0 * v0 + u1 * v1) * (v0 * w0 + v1 * w1) -
        (v0 ^ 2 + v1 ^ 2) * (u0 * w0 + u1 * w1)) = 0 := by
    ring
  have hD6 : 0 < D ^ 6 := by positivity
  rw [hu, hv, hw, huv, huw, hvw] at hgram
  have hval :
      D ^ 2 * (D ^ 2 * D ^ 2 - (D ^ 2 / 2) ^ 2) -
      (D ^ 2 / 2) * ((D ^ 2 / 2) * D ^ 2 - (D ^ 2 / 2) * (D ^ 2 / 2)) +
      (D ^ 2 / 2) * ((D ^ 2 / 2) * (D ^ 2 / 2) - D ^ 2 * (D ^ 2 / 2)) = D ^ 6 / 2 := by
    ring
  linarith

private lemma finite_of_pairwise_dist_eq {S : Set R2} {D : ℝ} (hD : 0 < D)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = D) : S.Finite := by
  by_contra hinf
  have hinf' : S.Infinite := hinf
  obtain ⟨a, ha⟩ := hinf'.nonempty
  obtain ⟨b, hb, hba⟩ := (hinf'.sdiff (Set.finite_singleton a)).nonempty
  have hfin2 : ({a, b} : Set R2).Finite := by simp
  obtain ⟨c, hc, hc_not⟩ := (hinf'.sdiff hfin2).nonempty
  have hfin3 : ({a, b, c} : Set R2).Finite := by simp
  obtain ⟨d, hd, hd_not⟩ := (hinf'.sdiff hfin3).nonempty
  have hab : a ≠ b := fun heq => hba (by rw [← heq]; exact Set.mem_singleton a)
  have hac : a ≠ c := fun heq => hc_not (by rw [← heq]; simp)
  have hbc : b ≠ c := fun heq => hc_not (by rw [← heq]; simp)
  have had : a ≠ d := fun heq => hd_not (by rw [← heq]; simp)
  have hbd : b ≠ d := fun heq => hd_not (by rw [← heq]; simp)
  have hcd : c ≠ d := fun heq => hd_not (by rw [← heq]; simp)
  exact not_four_equidistant hD
    (h a ha b hb hab)
    (h a ha c hc hac)
    (h a ha d hd had)
    (h b hb c hc hbc)
    (h b hb d hd hbd)
    (h c hc d hd hcd)

private lemma isPreconnected_punctured_ball (x₀ : R2) {D : ℝ} (hD : 0 < D) :
    IsPreconnected (Metric.ball x₀ D \ {x₀}) := by
  let f : ℝ × ℝ → R2 := fun q =>
    x₀ + WithLp.toLp 2 ![q.1 * Real.cos q.2, q.1 * Real.sin q.2]
  have hf_cont : Continuous f := by
    refine continuous_const.add ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_)
    refine continuous_pi (fun i => ?_)
    fin_cases i
    · exact continuous_fst.mul (Real.continuous_cos.comp continuous_snd)
    · exact continuous_fst.mul (Real.continuous_sin.comp continuous_snd)
  have himg : f '' (Set.Ioo (0 : ℝ) D ×ˢ Set.univ) = Metric.ball x₀ D \ {x₀} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hrD⟩, _⟩, rfl⟩
      have hdist : dist (f (r, θ)) x₀ = r := by
        have hsq : dist (f (r, θ)) x₀ ^ 2 = r ^ 2 := by
          rw [dist_sq_eq]
          simp only [f, PiLp.add_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, add_sub_cancel_left]
          have hcs := Real.cos_sq_add_sin_sq θ
          nlinarith [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
            r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring]
        have h1 : 0 ≤ dist (f (r, θ)) x₀ := dist_nonneg
        nlinarith
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, hdist]; exact hrD
      · intro heq
        rw [mem_singleton_iff] at heq
        rw [heq, dist_self] at hdist
        linarith
    · rintro ⟨hzb, hzne⟩
      rw [Metric.mem_ball] at hzb
      rw [mem_singleton_iff] at hzne
      let r := dist z x₀
      have hr0 : 0 < r := dist_pos.mpr hzne
      let c : ℂ := toC (z - x₀)
      have hc_norm : ‖c‖ = r := norm_toC_sub z x₀
      refine ⟨(r, Complex.arg c), ⟨⟨hr0, hzb⟩, trivial⟩, ?_⟩
      suffices hsub : f (r, Complex.arg c) - x₀ = z - x₀ from sub_left_inj.mp hsub
      apply toC_inj
      have hpolar := Complex.norm_mul_exp_arg_mul_I c
      rw [hc_norm] at hpolar
      apply Complex.ext
      · simp only [toC, f, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply,
          Matrix.cons_val_zero, add_sub_cancel_left]
        have hre := congrArg Complex.re hpolar
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre
        exact hre
      · simp only [toC, f, PiLp.add_apply, PiLp.sub_apply, PiLp.toLp_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, add_sub_cancel_left]
        have him := congrArg Complex.im hpolar
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at him
        exact him
  rw [← himg]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image f hf_cont.continuousOn

end OMA_Proof_346533

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346533.main) := by
  open OMA_Proof_346533 in
  rintro ⟨K, p, hK, ⟨x_ex, hx_ex, y_ex, hy_ex, hxy_ne, hxy_lt⟩, hprop⟩
  set D := Metric.diam K
  have hD_pos : 0 < D := lt_of_le_of_lt dist_nonneg hxy_lt
  have hK_bdd : Bornology.IsBounded K := hK.isBounded
  let A : Set R2 := { x ∈ K | ∀ y ∈ K, y ≠ x → dist x y = D }
  have hA_fin : A.Finite := by
    refine finite_of_pairwise_dist_eq hD_pos (fun x hx y hy hne => ?_)
    exact hx.2 y hy.1 (Ne.symm hne)
  have hKA_eq : K \ A = K ∩ (⋃ a ∈ A, Metric.ball a D)ᶜ := by
    ext x
    constructor
    · rintro ⟨hxK, hxA⟩
      refine ⟨hxK, ?_⟩
      simp only [mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists]
      intro a ha hlt
      have hne : x ≠ a := by
        intro heq; subst heq; exact hxA ha
      have heq := ha.2 x hxK hne
      rw [dist_comm] at heq
      linarith
    · rintro ⟨hxK, hxnot⟩
      refine ⟨hxK, ?_⟩
      intro hxA
      simp only [mem_compl_iff, mem_iUnion, Metric.mem_ball, not_exists] at hxnot
      exact hxnot x hxA (by rw [dist_self]; exact hD_pos)
  have hKA_compact : IsCompact (K \ A) := by
    rw [hKA_eq]
    refine hK.inter_right ?_
    exact (isOpen_biUnion (fun a _ => Metric.isOpen_ball)).isClosed_compl
  have hKA_ne : (K \ A).Nonempty := by
    refine ⟨x_ex, hx_ex, ?_⟩
    intro hxA
    have := hxA.2 y_ex hy_ex (Ne.symm hxy_ne)
    linarith
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    hKA_compact.exists_isMaxOn hKA_ne (continuous_id.dist continuous_const).continuousOn
  set M' := dist x₀ p
  have hM'_pos : 0 < M' := by
    by_contra hle
    have hM'_zero : M' = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    have hx₀_eq_p : x₀ = p := dist_eq_zero.mp hM'_zero
    have hx₀_notA : x₀ ∉ A := hx₀_mem.2
    have hnot : ¬ ∀ y ∈ K, y ≠ x₀ → dist x₀ y = D := fun h => hx₀_notA ⟨hx₀_mem.1, h⟩
    push Not at hnot
    obtain ⟨y, hyK, hy_ne, hy_dist_ne⟩ := hnot
    have hy_notA : y ∉ A := by
      intro hyA
      have := hyA.2 x₀ hx₀_mem.1 (Ne.symm hy_ne)
      rw [dist_comm] at this
      exact hy_dist_ne this
    have hy_le : dist y p ≤ M' := hx₀_max ⟨hyK, hy_notA⟩
    have hy_eq_p : y = p := dist_eq_zero.mp (le_antisymm (hM'_zero ▸ hy_le) dist_nonneg)
    exact hy_ne (hy_eq_p.trans hx₀_eq_p.symm)
  have hx₀_ne_p : x₀ ≠ p := dist_ne_zero.mp (ne_of_gt hM'_pos)
  -- Find M_above > M' such that no point of K has M' < dist z p < M_above
  have hM_above : ∃ M_above : ℝ, M' < M_above ∧
      ∀ z ∈ K, dist z p ≤ M' ∨ M_above ≤ dist z p := by
    let F : Finset R2 := hA_fin.toFinset.filter (fun a => M' < dist a p)
    by_cases hF : F.Nonempty
    · obtain ⟨a_min, ha_min_mem, ha_min_le⟩ :=
        F.exists_min_image (fun a => dist a p) hF
      have ha_gt : M' < dist a_min p := (Finset.mem_filter.mp ha_min_mem).2
      refine ⟨dist a_min p, ha_gt, fun z hzK => ?_⟩
      by_cases hle : dist z p ≤ M'
      · exact Or.inl hle
      · right
        have hgt : M' < dist z p := lt_of_not_ge hle
        have hzA : z ∈ A := by
          by_contra hznotA
          have hle' : dist z p ≤ M' := hx₀_max ⟨hzK, hznotA⟩
          linarith
        have hzF : z ∈ F := Finset.mem_filter.mpr ⟨hA_fin.mem_toFinset.mpr hzA, hgt⟩
        exact ha_min_le z hzF
    · refine ⟨M' + 1, by linarith, fun z hzK => ?_⟩
      by_cases hle : dist z p ≤ M'
      · exact Or.inl hle
      · exfalso
        have hgt : M' < dist z p := lt_of_not_ge hle
        have hzA : z ∈ A := by
          by_contra hznotA
          have hle' : dist z p ≤ M' := hx₀_max ⟨hzK, hznotA⟩
          linarith
        have hzF : z ∈ F := Finset.mem_filter.mpr ⟨hA_fin.mem_toFinset.mpr hzA, hgt⟩
        exact hF ⟨z, hzF⟩
  obtain ⟨M_above, hM_lt, hK_gap⟩ := hM_above
  let S : Set R2 := { z ∈ K | dist z p = M' }
  have hx₀_S : x₀ ∈ S := ⟨hx₀_mem.1, rfl⟩
  -- Key step: no point of S can lie in the interior of any rotation of K about p
  have hS_not_int : ∀ s ∈ S, ∀ θ : ℝ, s ∉ interior (rotateAbout p θ '' K) := by
    intro s hs θ hs_int
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hs_int
    obtain ⟨r, hr_pos, hr_sub⟩ := hs_int
    set δ : ℝ := min (r / (2 * M')) ((M_above - M') / (2 * M'))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos hr_pos (by linarith)) (div_pos (by linarith) (by linarith))
    let q : R2 := p + (1 + δ) • (s - p)
    have hq_dist_s : dist q s = δ * M' := by
      have h1 : q - s = δ • (s - p) := by
        dsimp only [q]
        rw [add_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), ← dist_eq_norm, hs.2]
    have hq_ball : q ∈ Metric.ball s r := by
      rw [Metric.mem_ball, hq_dist_s]
      have h1 : δ ≤ r / (2 * M') := min_le_left _ _
      have h2 : δ * M' ≤ r / 2 := by
        have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM'_pos)
        have h4 : r / (2 * M') * M' = r / 2 := by field_simp
        linarith
      linarith
    obtain ⟨z, hzK, hqz⟩ := hr_sub hq_ball
    have hz_dist : dist z p = (1 + δ) * M' := by
      have h1 : dist z p = dist (rotateAbout p θ z) (rotateAbout p θ p) :=
        ((rotateAbout_isometry p θ).dist_eq z p).symm
      rw [hqz, rotateAbout_self] at h1
      rw [h1, dist_eq_norm]
      have h2 : q - p = (1 + δ) • (s - p) := by dsimp only [q]; abel
      rw [h2, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm, hs.2]
    have hgt : M' < dist z p := by rw [hz_dist]; nlinarith
    have hlt : dist z p < M_above := by
      rw [hz_dist]
      have h1 : δ ≤ (M_above - M') / (2 * M') := min_le_right _ _
      have h2 : δ * M' ≤ (M_above - M') / 2 := by
        have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM'_pos)
        have h4 : (M_above - M') / (2 * M') * M' = (M_above - M') / 2 := by field_simp
        linarith
      linarith
    rcases hK_gap z hzK with hle | hge <;> linarith
  -- S is finite since all pairwise distances in S equal D
  have hS_fin : S.Finite := by
    refine finite_of_pairwise_dist_eq hD_pos (fun s₁ hs₁ s₂ hs₂ hne => ?_)
    have hle : dist s₁ s₂ ≤ D := Metric.dist_le_diam_of_mem hK_bdd hs₁.1 hs₂.1
    by_contra hneq
    have hlt : dist s₁ s₂ < D := lt_of_le_of_ne hle hneq
    obtain ⟨θ, _, _, h1 | h2⟩ := hprop s₁ hs₁.1 s₂ hs₂.1 hne hlt
    · exact hS_not_int s₁ hs₁ θ h1
    · exact hS_not_int s₂ hs₂ θ h2
  -- For each s ∈ S, pick a rotation angle φ s taking s to x₀
  have hφ_ex : ∀ s : R2, ∃ θ : ℝ, s ∈ S → rotateAbout p θ s = x₀ := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨θ, hθ⟩ := rotateAbout_exists_of_dist_eq p s x₀ hs.2
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose φ hφ using hφ_ex
  let W : Set R2 := ⋃ s ∈ S, rotateAbout p (φ s) '' K
  have hW_closed : IsClosed W := by
    refine hS_fin.isClosed_biUnion (fun s _ => ?_)
    exact (hK.image (rotateAbout_isometry p (φ s)).continuous).isClosed
  have hK_sub_W : K ⊆ W := by
    have hrot_id : rotateAbout p (φ x₀) = rotateAbout p 0 := by
      refine rotateAbout_eq_of_eq p x₀ hx₀_ne_p ?_
      rw [hφ x₀ hx₀_S, rotateAbout_zero]
    intro z hzK
    refine mem_biUnion hx₀_S ?_
    refine ⟨z, hzK, ?_⟩
    rw [hrot_id, rotateAbout_zero]
  let U : Set R2 := Metric.ball x₀ D \ {x₀}
  have hU_preconn : IsPreconnected U := isPreconnected_punctured_ball x₀ hD_pos
  -- Every point z ∈ W ∩ U lies in interior W
  have hWU_sub_int : W ∩ U ⊆ interior W := by
    rintro z ⟨hzW, hzU⟩
    obtain ⟨s, hsS, w, hwK, rfl⟩ := mem_iUnion₂.mp hzW
    have hs_ne_p : s ≠ p := dist_ne_zero.mp (by rw [hsS.2]; exact ne_of_gt hM'_pos)
    have hws_dist : dist w s = dist (rotateAbout p (φ s) w) x₀ := by
      rw [← hφ s hsS]
      exact ((rotateAbout_isometry p (φ s)).dist_eq w s).symm
    have hws_lt : dist w s < D := by rw [hws_dist]; exact hzU.1
    have hws_ne : w ≠ s := by
      intro heq
      apply hzU.2
      rw [mem_singleton_iff, heq, hφ s hsS]
    obtain ⟨θ, hs_rot, hw_rot, hs_int | hw_int⟩ :=
      hprop s hsS.1 w hwK (Ne.symm hws_ne) (by rw [dist_comm]; exact hws_lt)
    · exact absurd hs_int (hS_not_int s hsS θ)
    · obtain ⟨t, htK, ht_eq⟩ := hs_rot
      have ht_dist : dist t p = M' := by
        have h1 := ((rotateAbout_isometry p θ).dist_eq t p).symm
        rw [ht_eq, rotateAbout_self] at h1
        rw [h1, hsS.2]
      have htS : t ∈ S := ⟨htK, ht_dist⟩
      have ht_ne_p : t ≠ p := dist_ne_zero.mp (by rw [ht_dist]; exact ne_of_gt hM'_pos)
      have hcomp_eq : rotateAbout p (φ s + θ) = rotateAbout p (φ t) := by
        refine rotateAbout_eq_of_eq p t ht_ne_p ?_
        rw [rotateAbout_add, ht_eq, hφ s hsS, hφ t htS]
      have himg_eq : rotateAbout p (φ s) '' (rotateAbout p θ '' K) = rotateAbout p (φ t) '' K := by
        ext u
        simp only [mem_image]
        constructor
        · rintro ⟨v, ⟨y, hyK, rfl⟩, rfl⟩
          exact ⟨y, hyK, by rw [← rotateAbout_add, hcomp_eq]⟩
        · rintro ⟨y, hyK, rfl⟩
          exact ⟨rotateAbout p θ y, ⟨y, hyK, rfl⟩, by rw [← rotateAbout_add, hcomp_eq]⟩
      have hmem_int : rotateAbout p (φ s) w ∈ interior (rotateAbout p (φ t) '' K) := by
        rw [← himg_eq]
        have hhi := (rotateAboutHomeomorph p (φ s)).image_interior (rotateAbout p θ '' K)
        change rotateAbout p (φ s) '' interior (rotateAbout p θ '' K) =
          interior (rotateAbout p (φ s) '' (rotateAbout p θ '' K)) at hhi
        rw [← hhi]
        exact ⟨w, hw_int, rfl⟩
      exact interior_mono (subset_biUnion_of_mem htS) hmem_int
  -- Exhibit a point q ∈ U \ W
  have hU_not_sub : ∃ q ∈ U, q ∉ W := by
    set δ : ℝ := min (D / (2 * M')) ((M_above - M') / (2 * M'))
    have hδ_pos : 0 < δ :=
      lt_min (div_pos hD_pos (by linarith)) (div_pos (by linarith) (by linarith))
    let q : R2 := p + (1 + δ) • (x₀ - p)
    have hq_dist_x₀ : dist q x₀ = δ * M' := by
      have h1 : q - x₀ = δ • (x₀ - p) := by
        dsimp only [q]; rw [add_smul, one_smul]; abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos), ← dist_eq_norm]
    have hq_U : q ∈ U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, hq_dist_x₀]
        have h1 : δ ≤ D / (2 * M') := min_le_left _ _
        have h2 : δ * M' ≤ D / 2 := by
          have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM'_pos)
          have h4 : D / (2 * M') * M' = D / 2 := by field_simp
          linarith
        linarith
      · rw [mem_singleton_iff]
        intro heq
        have : dist q x₀ = 0 := by rw [heq, dist_self]
        rw [hq_dist_x₀] at this
        have : 0 < δ * M' := mul_pos hδ_pos hM'_pos
        linarith
    have hq_notW : q ∉ W := by
      intro hqW
      obtain ⟨s, _, z, hzK, hqz⟩ := mem_iUnion₂.mp hqW
      have hz_dist : dist z p = (1 + δ) * M' := by
        have h1 : dist z p = dist (rotateAbout p (φ s) z) (rotateAbout p (φ s) p) :=
          ((rotateAbout_isometry p (φ s)).dist_eq z p).symm
        rw [hqz, rotateAbout_self] at h1
        rw [h1, dist_eq_norm]
        have h2 : q - p = (1 + δ) • (x₀ - p) := by dsimp only [q]; abel
        rw [h2, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      have hgt : M' < dist z p := by rw [hz_dist]; nlinarith
      have hlt : dist z p < M_above := by
        rw [hz_dist]
        have h1 : δ ≤ (M_above - M') / (2 * M') := min_le_right _ _
        have h2 : δ * M' ≤ (M_above - M') / 2 := by
          have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hM'_pos)
          have h4 : (M_above - M') / (2 * M') * M' = (M_above - M') / 2 := by field_simp
          linarith
        linarith
      rcases hK_gap z hzK with hle | hge <;> linarith
    exact ⟨q, hq_U, hq_notW⟩
  -- Connectedness of U implies W ∩ U = ∅
  have hWU_empty : W ∩ U = ∅ := by
    by_contra hne
    have hne' : (U ∩ interior W).Nonempty := by
      obtain ⟨z, hzW, hzU⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact ⟨z, hzU, hWU_sub_int ⟨hzW, hzU⟩⟩
    obtain ⟨q, hqU, hqnotW⟩ := hU_not_sub
    have hU_sub : U ⊆ interior W ∪ Wᶜ := by
      intro z hzU
      by_cases hzW : z ∈ W
      · exact Or.inl (hWU_sub_int ⟨hzW, hzU⟩)
      · exact Or.inr hzW
    have hdisj := hU_preconn (interior W) Wᶜ isOpen_interior hW_closed.isOpen_compl
      hU_sub hne' ⟨q, hqU, hqnotW⟩
    obtain ⟨z, _, hz_int, hz_notW⟩ := hdisj
    exact hz_notW (interior_subset hz_int)
  -- Therefore K ∩ U = ∅, which forces x₀ ∈ A, contradicting x₀ ∈ K \ A
  have hx₀_A : x₀ ∈ A := by
    refine ⟨hx₀_mem.1, fun y hyK hy_ne => ?_⟩
    have hle : dist x₀ y ≤ D := Metric.dist_le_diam_of_mem hK_bdd hx₀_mem.1 hyK
    by_contra hneq
    have hlt : dist y x₀ < D := by rw [dist_comm]; exact lt_of_le_of_ne hle hneq
    have hyU : y ∈ U := ⟨hlt, hy_ne⟩
    have hyW : y ∈ W := hK_sub_W hyK
    have : y ∈ (∅ : Set R2) := hWU_empty ▸ ⟨hyW, hyU⟩
    exact this
  exact hx₀_mem.2 hx₀_A
