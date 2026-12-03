import OMAStatements.S_mo_314348
import Mathlib

/-!
# Refutation of MO 314348: uniqueness of boundary representation fails on the unit square

Choquet's uniqueness theorem requires the compact convex set `D` to be a Choquet simplex.
On the unit square `D = [0, 1] × [0, 1] ⊆ ℝ × ℝ`, the two positive measures
`μ = δ_{(0,0)} + δ_{(1,1)}` and `ν = δ_{(1,0)} + δ_{(0,1)}` are supported on opposite pairs of
extreme points and share the same barycenter `(1/2, 1/2)`, so they agree on all affine functions
on `D`. Each is maximal in the Choquet order on `D` (verified by testing against the continuous
convex functions `(x + y - 1)^2` and `(x - y)^2`, which attain their maximum `1` on `D` precisely
on `{(0,0), (1,1)}` and `{(1,0), (0,1)}`, respectively), yet `μ ≠ ν`.
-/

-- Credit: @Oceanswave

open MeasureTheory OMA.S_mo_314348

private def sqD : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma integral_dirac_add_dirac (a b : ℝ × ℝ) (f : ℝ × ℝ → ℝ) :
    ∫ x, f x ∂(Measure.dirac a + Measure.dirac b) = f a + f b := by
  rw [integral_add_measure (integrable_dirac enorm_lt_top) (integrable_dirac enorm_lt_top),
    integral_dirac, integral_dirac]

private lemma maximal_pair {a b : ℝ × ℝ} (ha : a ∈ sqD) (hb : b ∈ sqD) (hab : a.1 ≠ b.1)
    (h : ℝ × ℝ → ℝ) (hcont : Continuous h) (hconv : ConvexOn ℝ sqD h)
    (h0 : ∀ x ∈ sqD, 0 ≤ h x) (h1 : ∀ x ∈ sqD, h x ≤ 1)
    (ha1 : h a = 1) (hb1 : h b = 1)
    (heq : ∀ x ∈ sqD, h x = 1 → x = a ∨ x = b) :
    Maximal sqD (Measure.dirac a + Measure.dirac b) := by
  have hDconv : Convex ℝ sqD := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hDmeas : MeasurableSet sqD := measurableSet_Icc.prod measurableSet_Icc
  have hab' : a ≠ b := fun h' => hab (congrArg Prod.fst h')
  refine ⟨?_, ?_⟩
  · rw [ae_iff]
    change (Measure.dirac a + Measure.dirac b) sqDᶜ = 0
    rw [Measure.add_apply, Measure.dirac_apply' _ hDmeas.compl,
      Measure.dirac_apply' _ hDmeas.compl,
      Set.indicator_of_notMem (show a ∉ sqDᶜ from not_not.mpr ha),
      Set.indicator_of_notMem (show b ∉ sqDᶜ from not_not.mpr hb), add_zero]
  · intro ν _ hνD hdom
    have h1_le : (2 : ℝ) ≤ ν.real Set.univ := by
      have htmp := hdom (fun _ => (1 : ℝ)) continuousOn_const (convexOn_const 1 hDconv)
      rw [integral_dirac_add_dirac, integral_const, smul_eq_mul, mul_one] at htmp
      linarith
    have h1_ge : ν.real Set.univ ≤ 2 := by
      have htmp := hdom (fun _ => (-1 : ℝ)) continuousOn_const (convexOn_const (-1) hDconv)
      rw [integral_dirac_add_dirac, integral_const, smul_eq_mul] at htmp
      linarith
    have huniv : ν.real Set.univ = 2 := le_antisymm h1_ge h1_le
    have hh_le : (2 : ℝ) ≤ ∫ x, h x ∂ν := by
      have htmp := hdom h hcont.continuousOn hconv
      rw [integral_dirac_add_dirac, ha1, hb1] at htmp
      linarith
    have hh_int : Integrable h ν :=
      Integrable.of_bound hcont.aestronglyMeasurable 1 (hνD.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]
        exact h1 x hx)
    have hg_nonneg : 0 ≤ᵐ[ν] fun x => 1 - h x :=
      hνD.mono fun x hx => by change (0 : ℝ) ≤ 1 - h x; linarith [h1 x hx]
    have hg_int : Integrable (fun x => 1 - h x) ν := (integrable_const (1 : ℝ)).sub hh_int
    have hg_zero : ∫ x, (1 - h x) ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg_of_ae hg_nonneg)
      rw [integral_sub (integrable_const (1 : ℝ)) hh_int, integral_const, smul_eq_mul,
        mul_one, huniv]
      linarith
    have hg_ae : (fun x => 1 - h x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hg_nonneg hg_int).mp hg_zero
    have hsupp : ∀ᵐ x ∂ν, x ∈ ({a, b} : Set (ℝ × ℝ)) := by
      filter_upwards [hνD, hg_ae] with x hx hxg
      have hx1 : h x = 1 := by
        simp only [Pi.zero_apply] at hxg
        linarith
      simpa using heq x hx hx1
    have hnull : ν ({a, b}ᶜ) = 0 := ae_iff.mp hsupp
    have hab_meas : MeasurableSet ({a, b} : Set (ℝ × ℝ)) :=
      (measurableSet_singleton a).union (measurableSet_singleton b)
    have hν_eq : ν = ν {a} • Measure.dirac a + ν {b} • Measure.dirac b := by
      ext s hs
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply a s, Measure.dirac_apply b s, ← measure_inter_add_sdiff s hab_meas]
      have hsdiff : ν (s \ {a, b}) = 0 := measure_mono_null (fun _ hx => hx.2) hnull
      rw [hsdiff, add_zero]
      have hinter : s ∩ {a, b} = (s ∩ {a}) ∪ (s ∩ {b}) := by
        ext x
        simp [and_or_left]
      have hdisj : Disjoint (s ∩ {a}) (s ∩ {b}) :=
        Set.disjoint_left.mpr fun _ hxa hxb => hab' (hxa.2.symm.trans hxb.2)
      rw [hinter, measure_union hdisj (hs.inter (measurableSet_singleton b))]
      congr 1
      · by_cases has : a ∈ s
        · have hset : s ∩ {a} = {a} := by ext x; simp [has]
          rw [hset, Set.indicator_of_mem has, Pi.one_apply, mul_one]
        · have hset : s ∩ {a} = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]
            rintro hxs rfl
            exact has hxs
          rw [hset, Set.indicator_of_notMem has, measure_empty, mul_zero]
      · by_cases hbs : b ∈ s
        · have hset : s ∩ {b} = {b} := by ext x; simp [hbs]
          rw [hset, Set.indicator_of_mem hbs, Pi.one_apply, mul_one]
        · have hset : s ∩ {b} = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
              iff_false, not_and]
            rintro hxs rfl
            exact hbs hxs
          rw [hset, Set.indicator_of_notMem hbs, measure_empty, mul_zero]
    have hint_ν : ∀ f : ℝ × ℝ → ℝ,
        ∫ x, f x ∂ν = (ν {a}).toReal * f a + (ν {b}).toReal * f b := by
      intro f
      conv_lhs => rw [hν_eq]
      rw [integral_add_measure
          ((integrable_dirac enorm_lt_top).smul_measure (measure_ne_top ν {a}))
          ((integrable_dirac enorm_lt_top).smul_measure (measure_ne_top ν {b})),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
        smul_eq_mul, smul_eq_mul]
    have hsum : (ν {a}).toReal + (ν {b}).toReal = 2 := by
      have htmp := hint_ν (fun _ => (1 : ℝ))
      rw [integral_const, smul_eq_mul, mul_one, huniv] at htmp
      linarith
    have hfst_le : a.1 + b.1 ≤ (ν {a}).toReal * a.1 + (ν {b}).toReal * b.1 := by
      have hconv1 : ConvexOn ℝ sqD (fun x : ℝ × ℝ => x.1) :=
        ⟨hDconv, fun x _ y _ c d _ _ _ => by
          simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
          exact le_rfl⟩
      have htmp := hdom (fun x => x.1) continuous_fst.continuousOn hconv1
      rw [integral_dirac_add_dirac, hint_ν] at htmp
      exact htmp
    have hfst_ge : (ν {a}).toReal * a.1 + (ν {b}).toReal * b.1 ≤ a.1 + b.1 := by
      have hconv2 : ConvexOn ℝ sqD (fun x : ℝ × ℝ => -x.1) :=
        ⟨hDconv, fun x _ y _ c d _ _ _ => by
          simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]
          linarith⟩
      have htmp := hdom (fun x => -x.1) continuous_fst.neg.continuousOn hconv2
      rw [integral_dirac_add_dirac, hint_ν] at htmp
      linarith
    have hfst_eq : (ν {a}).toReal * a.1 + (ν {b}).toReal * b.1 = a.1 + b.1 :=
      le_antisymm hfst_ge hfst_le
    have hprod : ((ν {a}).toReal - 1) * (a.1 - b.1) = 0 := by
      calc ((ν {a}).toReal - 1) * (a.1 - b.1)
          = ((ν {a}).toReal * a.1 + (ν {b}).toReal * b.1 - (a.1 + b.1)) +
              (2 - ((ν {a}).toReal + (ν {b}).toReal)) * b.1 := by ring
        _ = 0 := by rw [hfst_eq, hsum]; ring
    have ha_real : (ν {a}).toReal = 1 := by
      rcases mul_eq_zero.mp hprod with h0' | h0'
      · linarith
      · exact False.elim (hab (sub_eq_zero.mp h0'))
    have hb_real : (ν {b}).toReal = 1 := by linarith
    have ha_one : ν {a} = 1 :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν {a}) ENNReal.one_ne_top).mp
        (by simpa using ha_real)
    have hb_one : ν {b} = 1 :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν {b}) ENNReal.one_ne_top).mp
        (by simpa using hb_real)
    rw [hν_eq, ha_one, hb_one, one_smul, one_smul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314348.main) := by
  intro hmain
  have hDcomp : IsCompact sqD := isCompact_Icc.prod isCompact_Icc
  have hDconv : Convex ℝ sqD := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  let p₁ : ℝ × ℝ := (0, 0)
  let p₂ : ℝ × ℝ := (1, 1)
  let q₁ : ℝ × ℝ := (1, 0)
  let q₂ : ℝ × ℝ := (0, 1)
  have hp₁ : p₁ ∈ sqD := by simp [sqD, p₁]
  have hp₂ : p₂ ∈ sqD := by simp [sqD, p₂]
  have hq₁ : q₁ ∈ sqD := by simp [sqD, q₁]
  have hq₂ : q₂ ∈ sqD := by simp [sqD, q₂]
  let mμ : Measure (ℝ × ℝ) := Measure.dirac p₁ + Measure.dirac p₂
  let mν : Measure (ℝ × ℝ) := Measure.dirac q₁ + Measure.dirac q₂
  let jμ : JordanDecomposition (ℝ × ℝ) := ⟨mμ, 0, Measure.MutuallySingular.zero_right⟩
  let jν : JordanDecomposition (ℝ × ℝ) := ⟨mν, 0, Measure.MutuallySingular.zero_right⟩
  let μ : SignedMeasure (ℝ × ℝ) := jμ.toSignedMeasure
  let ν : SignedMeasure (ℝ × ℝ) := jν.toSignedMeasure
  have hBμ : Boundary sqD μ := by
    rw [Boundary]
    dsimp only [μ]
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    dsimp only [jμ]
    rw [add_zero]
    refine maximal_pair hp₁ hp₂ (by norm_num [p₁, p₂])
      (fun x : ℝ × ℝ => (x.1 + x.2 - 1) ^ 2) (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨hDconv, fun x _ y _ c d hc hd hcd => ?_⟩
      simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      have hdiff :
          c * (x.1 + x.2 - 1) ^ 2 + d * (y.1 + y.2 - 1) ^ 2 -
              (c * x.1 + d * y.1 + (c * x.2 + d * y.2) - 1) ^ 2 =
            c * d * ((x.1 + x.2 - 1) - (y.1 + y.2 - 1)) ^ 2 := by
        rw [show d = 1 - c by linarith]
        ring
      have hnn : 0 ≤ c * d * ((x.1 + x.2 - 1) - (y.1 + y.2 - 1)) ^ 2 :=
        mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
      linarith
    · intro x _; exact sq_nonneg _
    · intro x hx
      rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hlo : -1 ≤ x.1 + x.2 - 1 := by linarith
      have hhi : x.1 + x.2 - 1 ≤ 1 := by linarith
      nlinarith
    · norm_num [p₁]
    · norm_num [p₂]
    · intro x hx hxeq
      rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hfac : (x.1 + x.2 - 2) * (x.1 + x.2) = 0 := by
        calc (x.1 + x.2 - 2) * (x.1 + x.2) = (x.1 + x.2 - 1) ^ 2 - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h' | h'
      · right; dsimp only [p₂]; exact Prod.ext (by linarith) (by linarith)
      · left; dsimp only [p₁]; exact Prod.ext (by linarith) (by linarith)
  have hBν : Boundary sqD ν := by
    rw [Boundary]
    dsimp only [ν]
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    dsimp only [jν]
    rw [add_zero]
    refine maximal_pair hq₁ hq₂ (by norm_num [q₁, q₂])
      (fun x : ℝ × ℝ => (x.1 - x.2) ^ 2) (by fun_prop) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨hDconv, fun x _ y _ c d hc hd hcd => ?_⟩
      simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      have hdiff :
          c * (x.1 - x.2) ^ 2 + d * (y.1 - y.2) ^ 2 -
              (c * x.1 + d * y.1 - (c * x.2 + d * y.2)) ^ 2 =
            c * d * ((x.1 - x.2) - (y.1 - y.2)) ^ 2 := by
        rw [show d = 1 - c by linarith]
        ring
      have hnn : 0 ≤ c * d * ((x.1 - x.2) - (y.1 - y.2)) ^ 2 :=
        mul_nonneg (mul_nonneg hc hd) (sq_nonneg _)
      linarith
    · intro x _; exact sq_nonneg _
    · intro x hx
      rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hlo : -1 ≤ x.1 - x.2 := by linarith
      have hhi : x.1 - x.2 ≤ 1 := by linarith
      nlinarith
    · norm_num [q₁]
    · norm_num [q₂]
    · intro x hx hxeq
      rcases hx with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      have hfac : (x.1 - x.2 - 1) * (x.1 - x.2 + 1) = 0 := by
        calc (x.1 - x.2 - 1) * (x.1 - x.2 + 1) = (x.1 - x.2) ^ 2 - 1 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h' | h'
      · left; dsimp only [q₁]; exact Prod.ext (by linarith) (by linarith)
      · right; dsimp only [q₂]; exact Prod.ext (by linarith) (by linarith)
  have haff : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f sqD → AffineOn sqD f →
      Evaluation μ f = Evaluation ν f := by
    intro f _ hf
    rw [Evaluation, Evaluation]
    dsimp only [μ, ν]
    rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure,
      JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    dsimp only [jμ, jν, mμ, mν]
    rw [integral_zero_measure, sub_zero, sub_zero,
      integral_dirac_add_dirac, integral_dirac_add_dirac]
    have hmid : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂) = (1 / 2 : ℝ) • q₁ + (1 / 2 : ℝ) • q₂ := by
      apply Prod.ext <;> simp [p₁, p₂, q₁, q₂]
    have h1 := hf p₁ hp₁ p₂ hp₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have h2 := hf q₁ hq₁ q₂ hq₂ (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [hmid] at h1
    linarith
  have heq : μ = ν := hmain (ℝ × ℝ) sqD hDcomp hDconv μ ν hBμ hBν haff
  have hjd : jμ = jν := by
    rw [← JordanDecomposition.toJordanDecomposition_toSignedMeasure jμ,
      ← JordanDecomposition.toJordanDecomposition_toSignedMeasure jν]
    exact congrArg SignedMeasure.toJordanDecomposition heq
  have hpos : mμ = mν := congrArg JordanDecomposition.posPart hjd
  have h00 := congrArg (fun m : Measure (ℝ × ℝ) => m {p₁}) hpos
  simp [mμ, mν, Measure.add_apply, p₁, p₂, q₁, q₂] at h00
