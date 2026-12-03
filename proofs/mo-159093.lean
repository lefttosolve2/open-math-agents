import OMAStatements.S_mo_159093
import Mathlib

open OMA.S_mo_159093

private def zeroI01 : I01 := ⟨0, by norm_num⟩
private def oneI01 : I01 := ⟨1, by norm_num⟩

private lemma zero_ne_one_I01 : zeroI01 ≠ oneI01 := by
  intro h
  have : (0 : ℝ) = 1 := congrArg Subtype.val h
  norm_num at this

private lemma lipNorm_set_nonempty (g : I01 → ℝ) :
    {r : ℝ | ∃ x y : I01, x ≠ y ∧ r = |g x - g y| / |x.1 - y.1|}.Nonempty :=
  ⟨|g zeroI01 - g oneI01| / |zeroI01.1 - oneI01.1|, zeroI01, oneI01, zero_ne_one_I01, rfl⟩

private lemma lipNorm_set_bddAbove {g : I01 → ℝ} (hg : IsLipZero g) :
    BddAbove {r : ℝ | ∃ x y : I01, x ≠ y ∧ r = |g x - g y| / |x.1 - y.1|} := by
  obtain ⟨_, C, _, hC⟩ := hg
  refine ⟨C, ?_⟩
  rintro r ⟨x, y, hxy, rfl⟩
  have hpos : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hxy (Subtype.ext h)))
  exact (div_le_iff₀ hpos).mpr (hC x y)

private lemma lipNorm_nonneg {g : I01 → ℝ} (hg : IsLipZero g) : 0 ≤ lipNorm g := by
  have hmem : |g zeroI01 - g oneI01| / |zeroI01.1 - oneI01.1| ∈
      {r : ℝ | ∃ x y : I01, x ≠ y ∧ r = |g x - g y| / |x.1 - y.1|} :=
    ⟨zeroI01, oneI01, zero_ne_one_I01, rfl⟩
  exact le_trans (div_nonneg (abs_nonneg _) (abs_nonneg _)) (le_csSup (lipNorm_set_bddAbove hg) hmem)

private lemma abs_sub_le_lipNorm {g : I01 → ℝ} (hg : IsLipZero g) (x y : I01) :
    |g x - g y| ≤ lipNorm g * |x.1 - y.1| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hxy (Subtype.ext h)))
    have hmem : |g x - g y| / |x.1 - y.1| ∈
        {r : ℝ | ∃ a b : I01, a ≠ b ∧ r = |g a - g b| / |a.1 - b.1|} :=
      ⟨x, y, hxy, rfl⟩
    exact (div_le_iff₀ hpos).mp (le_csSup (lipNorm_set_bddAbove hg) hmem)

private lemma lipNorm_le {g : I01 → ℝ} {C : ℝ}
    (h : ∀ x y : I01, |g x - g y| ≤ C * |x.1 - y.1|) : lipNorm g ≤ C := by
  apply csSup_le (lipNorm_set_nonempty g)
  rintro r ⟨x, y, hxy, rfl⟩
  have hpos : 0 < |x.1 - y.1| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hxy (Subtype.ext h)))
  exact (div_le_iff₀ hpos).mpr (h x y)

private structure LipSpace where
  toFun : I01 → ℝ
  prop : IsLipZero toFun

private lemma LipSpace.eq_of_toFun_eq {f g : LipSpace} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

private instance : Zero LipSpace where
  zero := ⟨0, ⟨rfl, ⟨0, le_rfl, fun _ _ => by simp⟩⟩⟩

private instance : Add LipSpace where
  add f g :=
    ⟨f.toFun + g.toFun, ⟨by
      change f.toFun zeroI01 + g.toFun zeroI01 = 0
      rw [f.prop.1, g.prop.1, add_zero], by
      obtain ⟨_, Cf, hCf, hf⟩ := f.prop
      obtain ⟨_, Cg, hCg, hg⟩ := g.prop
      refine ⟨Cf + Cg, by linarith, fun x y => ?_⟩
      change |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)| ≤ _
      have htri : |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)| ≤
          |f.toFun x - f.toFun y| + |g.toFun x - g.toFun y| := by
        rw [show (f.toFun x + g.toFun x) - (f.toFun y + g.toFun y) =
            (f.toFun x - f.toFun y) + (g.toFun x - g.toFun y) by ring]
        exact abs_add_le _ _
      linarith [hf x y, hg x y]⟩⟩

private instance : Neg LipSpace where
  neg f :=
    ⟨-f.toFun, ⟨by
      change -f.toFun zeroI01 = 0
      rw [f.prop.1, neg_zero], by
      obtain ⟨_, Cf, hCf, hf⟩ := f.prop
      refine ⟨Cf, hCf, fun x y => ?_⟩
      change |-f.toFun x - -f.toFun y| ≤ _
      rw [show -f.toFun x - -f.toFun y = -(f.toFun x - f.toFun y) by ring, abs_neg]
      exact hf x y⟩⟩

private instance : SMul ℝ LipSpace where
  smul c f :=
    ⟨c • f.toFun, ⟨by
      change c * f.toFun zeroI01 = 0
      rw [f.prop.1, mul_zero], by
      obtain ⟨_, Cf, hCf, hf⟩ := f.prop
      refine ⟨|c| * Cf, mul_nonneg (abs_nonneg c) hCf, fun x y => ?_⟩
      change |c * f.toFun x - c * f.toFun y| ≤ _
      rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf x y) (abs_nonneg c)⟩⟩

private instance : AddCommGroup LipSpace where
  add_assoc f g h := LipSpace.eq_of_toFun_eq (add_assoc _ _ _)
  zero_add f := LipSpace.eq_of_toFun_eq (zero_add _)
  add_zero f := LipSpace.eq_of_toFun_eq (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := LipSpace.eq_of_toFun_eq (neg_add_cancel _)
  add_comm f g := LipSpace.eq_of_toFun_eq (add_comm _ _)

private instance : Module ℝ LipSpace where
  one_smul f := LipSpace.eq_of_toFun_eq (one_smul _ _)
  mul_smul a b f := LipSpace.eq_of_toFun_eq (mul_smul _ _ _)
  smul_zero a := LipSpace.eq_of_toFun_eq (smul_zero _)
  smul_add a f g := LipSpace.eq_of_toFun_eq (smul_add _ _ _)
  add_smul a b f := LipSpace.eq_of_toFun_eq (add_smul _ _ _)
  zero_smul f := LipSpace.eq_of_toFun_eq (zero_smul _ _)

private noncomputable instance : NormedAddCommGroup LipSpace :=
  NormedAddCommGroup.ofCore {
    norm := fun f => lipNorm f.toFun
    norm_eq_zero := fun f => by
      constructor
      · intro hf
        apply LipSpace.eq_of_toFun_eq
        ext x
        have h := abs_sub_le_lipNorm f.prop x zeroI01
        rw [hf, zero_mul, f.prop.1, sub_zero] at h
        exact abs_nonpos_iff.mp h
      · rintro rfl
        exact le_antisymm (lipNorm_le (fun _ _ => by simp [Zero.zero])) (lipNorm_nonneg (0 : LipSpace).prop)
    triangle := fun f g => by
      apply lipNorm_le
      intro x y
      change |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)| ≤ _
      have htri : |(f.toFun x + g.toFun x) - (f.toFun y + g.toFun y)| ≤
          |f.toFun x - f.toFun y| + |g.toFun x - g.toFun y| := by
        rw [show (f.toFun x + g.toFun x) - (f.toFun y + g.toFun y) =
            (f.toFun x - f.toFun y) + (g.toFun x - g.toFun y) by ring]
        exact abs_add_le _ _
      linarith [abs_sub_le_lipNorm f.prop x y, abs_sub_le_lipNorm g.prop x y]
    norm_neg := fun f => by
      apply le_antisymm
      · apply lipNorm_le
        intro x y
        change |-f.toFun x - -f.toFun y| ≤ _
        rw [show -f.toFun x - -f.toFun y = -(f.toFun x - f.toFun y) by ring, abs_neg]
        exact abs_sub_le_lipNorm f.prop x y
      · apply lipNorm_le
        intro x y
        have h := abs_sub_le_lipNorm (-f).prop x y
        change |-f.toFun x - -f.toFun y| ≤ _ at h
        rwa [show -f.toFun x - -f.toFun y = -(f.toFun x - f.toFun y) by ring, abs_neg] at h
  }

private instance : NormedSpace ℝ LipSpace where
  norm_smul_le c f := by
    change lipNorm (c • f.toFun) ≤ |c| * lipNorm f.toFun
    apply lipNorm_le
    intro x y
    change |c * f.toFun x - c * f.toFun y| ≤ _
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_sub_le_lipNorm f.prop x y) (abs_nonneg c)

private noncomputable def toBCF (g : I01 → ℝ) (hg : IsLipZero g) (K : ℝ) (hK : lipNorm g ≤ K) :
    BoundedContinuousFunction I01 ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨g, by
      rw [Metric.continuous_iff]
      intro x ε hε
      have hKnn : 0 ≤ K := le_trans (lipNorm_nonneg hg) hK
      have hK1 : 0 < K + 1 := by linarith
      refine ⟨ε / (K + 1), div_pos hε hK1, fun y hy => ?_⟩
      rw [Real.dist_eq]
      have h1 := abs_sub_le_lipNorm hg y x
      have h2 : |y.1 - x.1| < ε / (K + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      calc |g y - g x|
          ≤ lipNorm g * |y.1 - x.1| := h1
        _ ≤ K * |y.1 - x.1| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
        _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h2.le hKnn
        _ < (K + 1) * (ε / (K + 1)) := by nlinarith [div_pos hε hK1]
        _ = ε := mul_div_cancel₀ ε hK1.ne'⟩
    (2 * K) (fun x y => by
      rw [Real.dist_eq]
      have h1 := abs_sub_le_lipNorm hg x y
      have h2 : |x.1 - y.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [x.2.1, x.2.2, y.2.1, y.2.2]
      have hKnn : 0 ≤ K := le_trans (lipNorm_nonneg hg) hK
      calc |g x - g y|
          ≤ lipNorm g * |x.1 - y.1| := h1
        _ ≤ K * 1 := mul_le_mul hK h2 (abs_nonneg _) hKnn
        _ ≤ 2 * K := by linarith)

private noncomputable def fnFun (n : ℕ) (x : I01) : ℝ :=
  min x.1 (1 / ((n : ℝ) + 1))

private lemma fnFun_isLipZero (n : ℕ) : IsLipZero (fnFun n) := by
  refine ⟨by apply min_eq_left; positivity, 1, by norm_num, fun x y => ?_⟩
  rw [one_mul]
  simpa [fnFun] using abs_min_sub_min_le_max x.1 y.1 (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))

private noncomputable def fnLip (n : ℕ) : LipSpace :=
  ⟨fnFun n, fnFun_isLipZero n⟩

private def clamp01 (t : ℝ) : I01 :=
  ⟨max 0 (min t 1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩

private def extFun (g : LipSpace) (t : ℝ) : ℝ :=
  g.toFun (clamp01 t)

private def diffSubmodule : Submodule ℝ LipSpace where
  carrier := {g : LipSpace | ∃ d : ℝ, HasDerivWithinAt (extFun g) d (Set.Ici 0) 0}
  zero_mem' := ⟨0, hasDerivWithinAt_const 0 (Set.Ici 0) 0⟩
  add_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ => ⟨df + dg, hf.add hg⟩
  smul_mem' := fun c _ ⟨df, hf⟩ => ⟨c * df, hf.const_mul c⟩

private noncomputable def derivAtZeroLin : diffSubmodule →ₗ[ℝ] ℝ where
  toFun g := derivWithin (extFun g.1) (Set.Ici 0) 0
  map_add' f g := by
    obtain ⟨df, hf⟩ := f.2
    obtain ⟨dg, hg⟩ := g.2
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    rw [(hf.add hg).derivWithin hu, hf.derivWithin hu, hg.derivWithin hu]
  map_smul' c f := by
    obtain ⟨df, hf⟩ := f.2
    have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [(hf.const_mul c).derivWithin hu, hf.derivWithin hu]

private lemma derivAtZeroLin_bound (g : diffSubmodule) :
    ‖derivAtZeroLin g‖ ≤ 1 * ‖g‖ := by
  obtain ⟨d, hd⟩ := g.2
  have hu : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) 0 := uniqueDiffWithinAt_Ici 0
  have hval : derivAtZeroLin g = d := hd.derivWithin hu
  rw [hval, one_mul, Real.norm_eq_abs]
  have hslope : Filter.Tendsto (slope (extFun g.1) 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
    have h0 := (hasDerivWithinAt_iff_tendsto_slope).mp hd
    have hsub : Set.Ioi (0 : ℝ) ⊆ Set.Ici (0 : ℝ) \ {0} := fun t ht => ⟨le_of_lt ht, ne_of_gt ht⟩
    exact h0.mono_left (nhdsWithin_mono 0 hsub)
  have habs : Filter.Tendsto (fun t => |slope (extFun g.1) 0 t|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds |d|) := hslope.abs
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |slope (extFun g.1) 0 t| ≤ ‖g.1‖ := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hmem] with t ht
    rw [slope_def_field, extFun, extFun]
    have hcl0 : clamp01 0 = zeroI01 := Subtype.ext (by simp [clamp01, zeroI01])
    have hclt : clamp01 t = ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩ :=
      Subtype.ext (by simp [clamp01, min_eq_left (le_of_lt ht.2), max_eq_right (le_of_lt ht.1)])
    rw [hcl0, hclt, g.1.prop.1, sub_zero, sub_zero, abs_div, abs_of_pos ht.1]
    have hlip := abs_sub_le_lipNorm g.1.prop ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩ zeroI01
    rw [g.1.prop.1, sub_zero] at hlip
    change |g.1.toFun ⟨t, ⟨le_of_lt ht.1, le_of_lt ht.2⟩⟩| / t ≤ lipNorm g.1.toFun
    have ht0 : |t - zeroI01.1| = t := by simp [zeroI01, abs_of_pos ht.1]
    rw [ht0] at hlip
    exact (div_le_iff₀ ht.1).mpr hlip
  exact le_of_tendsto habs hev

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  constructor
  · intro K hK f hf
    let F : ℕ → BoundedContinuousFunction I01 ℝ := fun n => toBCF (f n) (hf n).1 K (hf n).2
    have hcomp : IsCompact (closure (Set.range F)) := by
      refine BoundedContinuousFunction.arzela_ascoli (Set.Icc (-K) K) isCompact_Icc (Set.range F)
        ?_ ?_
      · rintro _ x ⟨n, rfl⟩
        have h1 := abs_sub_le_lipNorm (hf n).1 x zeroI01
        rw [(hf n).1.1, sub_zero] at h1
        have hx0 : |x.1 - zeroI01.1| = x.1 := by simp [zeroI01, abs_of_nonneg x.2.1]
        rw [hx0] at h1
        have h2 : |f n x| ≤ K := by
          calc |f n x| ≤ lipNorm (f n) * x.1 := h1
            _ ≤ K * 1 := mul_le_mul (hf n).2 x.2.2 x.2.1 hK
            _ = K := mul_one K
        exact abs_le.mp h2
      · rw [Metric.equicontinuous_iff]
        intro x ε hε
        have hK1 : 0 < K + 1 := by linarith
        refine ⟨ε / (K + 1), div_pos hε hK1, fun y hy ⟨_, ⟨n, rfl⟩⟩ => ?_⟩
        rw [Real.dist_eq]
        change |f n y - f n x| < ε
        have h1 := abs_sub_le_lipNorm (hf n).1 y x
        have h2 : |y.1 - x.1| < ε / (K + 1) := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
        calc |f n y - f n x|
            ≤ lipNorm (f n) * |y.1 - x.1| := h1
          _ ≤ K * |y.1 - x.1| := mul_le_mul_of_nonneg_right (hf n).2 (abs_nonneg _)
          _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h2.le hK
          _ < (K + 1) * (ε / (K + 1)) := by nlinarith [div_pos hε hK1]
          _ = ε := mul_div_cancel₀ ε hK1.ne'
    obtain ⟨G, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact (fun n => subset_closure ⟨n, rfl⟩)
    have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : I01,
        |f (φ n) x - G x| < ε := by
      intro ε hε
      rw [Metric.tendsto_atTop] at hlim
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨N, fun n hn x => ?_⟩
      have hdist : dist (F (φ n) x) (G x) ≤ dist (F (φ n)) G :=
        BoundedContinuousFunction.dist_coe_le_dist x
      have hlt : dist (F (φ n)) G < ε := hN n hn
      have hlt2 : dist (F (φ n) x) (G x) < ε := lt_of_le_of_lt hdist hlt
      simpa [F, toBCF, Real.dist_eq] using hlt2
    have hG0 : G zeroI01 = 0 := by
      by_contra hne
      have hpos : 0 < |G zeroI01| := abs_pos.mpr hne
      obtain ⟨N, hN⟩ := hunif |G zeroI01| hpos
      have hlt := hN N le_rfl zeroI01
      rw [(hf (φ N)).1.1, zero_sub, abs_neg] at hlt
      exact lt_irrefl _ hlt
    have hGlip : ∀ x y : I01, |G x - G y| ≤ K * |x.1 - y.1| := by
      intro x y
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (|G x - G y| - K * |x.1 - y.1|) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨N, hN⟩ := hunif δ hδ
      have hx := hN N le_rfl x
      have hy := hN N le_rfl y
      have hfn := abs_sub_le_lipNorm (hf (φ N)).1 x y
      have hfnK : |f (φ N) x - f (φ N) y| ≤ K * |x.1 - y.1| :=
        le_trans hfn (mul_le_mul_of_nonneg_right (hf (φ N)).2 (abs_nonneg _))
      have htri : |G x - G y| ≤
          |f (φ N) x - G x| + |f (φ N) x - f (φ N) y| + |f (φ N) y - G y| := by
        have h1 : G x - G y =
            -(f (φ N) x - G x) + (f (φ N) x - f (φ N) y) + (f (φ N) y - G y) := by ring
        rw [h1]
        calc |-(f (φ N) x - G x) + (f (φ N) x - f (φ N) y) + (f (φ N) y - G y)|
            ≤ |-(f (φ N) x - G x) + (f (φ N) x - f (φ N) y)| + |f (φ N) y - G y| := abs_add_le _ _
          _ ≤ |-(f (φ N) x - G x)| + |f (φ N) x - f (φ N) y| + |f (φ N) y - G y| := by
              linarith [abs_add_le (-(f (φ N) x - G x)) (f (φ N) x - f (φ N) y)]
          _ = _ := by rw [abs_neg]
      dsimp [δ] at hx hy
      linarith
    exact ⟨G, φ, hφ, ⟨hG0, ⟨K, hK, hGlip⟩⟩, lipNorm_le hGlip, hunif⟩
  · let Lc : diffSubmodule →L[ℝ] ℝ := derivAtZeroLin.mkContinuous 1 derivAtZeroLin_bound
    obtain ⟨ΦL, hΦext, _⟩ := exists_extension_norm_eq diffSubmodule Lc
    classical
    let Φ : (I01 → ℝ) → ℝ := fun g => if h : IsLipZero g then ΦL ⟨g, h⟩ else 0
    refine ⟨fnFun, Φ, ?_, ?_, ?_, ?_⟩
    · intro n
      refine ⟨fnFun_isLipZero n, lipNorm_le (fun x y => ?_)⟩
      rw [one_mul]
      simpa [fnFun] using abs_min_sub_min_le_max x.1 y.1 (1 / ((n : ℝ) + 1)) (1 / ((n : ℝ) + 1))
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn x => ?_⟩
      have hnn : 0 ≤ fnFun n x := le_min x.2.1 (by positivity)
      have hle : fnFun n x ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
      rw [abs_of_nonneg hnn]
      have h1 : (1 / ε) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have h2 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have := (div_lt_iff₀ hε).mp h1
        linarith
      linarith
    · refine ⟨?_, ?_, ?_⟩
      · intro f g hf hg
        have hfg : IsLipZero (f + g) := (⟨f, hf⟩ + ⟨g, hg⟩ : LipSpace).prop
        simp only [Φ, dif_pos hf, dif_pos hg, dif_pos hfg]
        exact map_add ΦL ⟨f, hf⟩ ⟨g, hg⟩
      · intro c f hf
        have hcf : IsLipZero (c • f) := (c • (⟨f, hf⟩ : LipSpace)).prop
        simp only [Φ, dif_pos hf, dif_pos hcf]
        exact map_smul ΦL c ⟨f, hf⟩
      · refine ⟨‖ΦL‖, norm_nonneg ΦL, fun f hf => ?_⟩
        simp only [Φ, dif_pos hf]
        exact ΦL.le_opNorm ⟨f, hf⟩
    · intro n
      have hderiv : HasDerivWithinAt (extFun (fnLip n)) 1 (Set.Ici 0) 0 := by
        have hev : extFun (fnLip n) =ᶠ[nhdsWithin 0 (Set.Ici 0)] (fun t : ℝ => t) := by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          have hmemI : Set.Ico (0 : ℝ) (1 / ((n : ℝ) + 1)) ∈ nhdsWithin (0 : ℝ) (Set.Ici 0) :=
            Ico_mem_nhdsGE hpos
          filter_upwards [hmemI] with t ht
          have ht1 : t ≤ 1 := by
            have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
              rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
              linarith
            linarith [ht.2]
          simp only [extFun, clamp01, fnLip, fnFun, min_eq_left ht1, max_eq_right ht.1]
          exact min_eq_left (le_of_lt ht.2)
        exact (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr_of_eventuallyEq hev (by
          simp [extFun, clamp01, fnLip, fnFun])
      have hmem : fnLip n ∈ diffSubmodule := ⟨1, hderiv⟩
      simp only [Φ, dif_pos (fnFun_isLipZero n)]
      change ΦL (fnLip n) = 1
      have hval := hΦext ⟨fnLip n, hmem⟩
      rw [hval]
      change derivWithin (extFun (fnLip n)) (Set.Ici 0) 0 = 1
      exact hderiv.derivWithin (uniqueDiffWithinAt_Ici 0)
