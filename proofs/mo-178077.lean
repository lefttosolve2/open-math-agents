import OMAStatements.S_mo_178077

/-!
# Refutation of MathOverflow 178077

There is no differentiable embedding `ψ : ℝ² \ {0} ≃ₜ 𝕋² \ S¹` carrying every planar polynomial
vector field `X` with a unique zero at the origin to a real-analytic vector field `Y = g • ψ_* X`
on `𝕋²` (even allowing the non-trivial real-analytic multiplier `g : 𝕋² → ℝ` to depend on `X`).

Proof outline:
1. Take `X₁(x, y) = (-y, x)` and `X₂(x, y) = (1 + x² + y²) • X₁(x, y)`, both polynomial vector
   fields on `ℝ²` with unique zero at `(0, 0)`.
2. For compactifications `(g₁, Y₁)` and `(g₂, Y₂)` of `X₁` and `X₂`, pushforward linearity gives
   `g₁(p) • Y₂(p) = (1 + ‖ψ⁻¹(p)‖²) • g₂(p) • Y₁(p)` for all `p ∈ 𝕋² \ S¹`.
3. Pick a coordinate projection `proj : ℝ² →L[ℝ] ℝ` with `proj (Y₁ p₁) ≠ 0` at a point `p₁ ∉ S¹`
   where `g₁ p₁ ≠ 0`. By the real-analytic identity theorem on `ℝ²`, the lifted product
   `B(z) = g₂(π z) * proj(Y₁(π z))` is not identically zero, so there is `θ₀ ∈ ℝ` for which
   `t ↦ B(θ₀, t)` is not identically zero near `t = 0`.
4. By a two-ends connectedness and compactness argument for `ψ : ℝ² \ {0} ≃ₜ 𝕋² \ S¹`, as
   `t → 0` from the two sides of `S¹ × {0}`, `1 + ‖ψ⁻¹(θ₀, t)‖²` tends to `1` on one side and to
   `+∞` on the other.
5. Factoring the 1D real-analytic functions `a(t) = A(θ₀, t) = t^p fa(t)` and
   `b(t) = B(θ₀, t) = t^q fb(t)` with `fa(0) ≠ 0`, `fb(0) ≠ 0` gives a contradiction: `p ≥ q`
   forces a finite limit of `a(t)/b(t)` (contradicting `+∞`), while `p < q` forces `fa(t) → 0`
   on the side where the ratio tends to `1` (contradicting `fa(0) ≠ 0`).
-/

namespace Disproof178077

open Filter Topology OMA.S_mo_178077

private abbrev PPlane := {x : Plane // x ≠ 0}
private abbrev PTorus := {p : Torus // p ∉ torusCircle}

private def radSq (x : Plane) : ℝ := x.1 ^ 2 + x.2 ^ 2

private lemma radSq_nonneg (x : Plane) : 0 ≤ radSq x := by
  unfold radSq; positivity

private lemma radSq_pos_iff (x : Plane) : 0 < radSq x ↔ x ≠ 0 := by
  unfold radSq
  constructor
  · intro h hx
    subst hx
    simp at h
  · intro hx
    by_contra h
    push Not at h
    have h1 : x.1 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    have h2 : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
    exact hx (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))

private lemma continuous_radSq : Continuous radSq := by
  unfold radSq
  fun_prop

private lemma continuous_torusProj : Continuous torusProj := by
  unfold torusProj
  exact Continuous.prodMk
    (continuous_quotient_mk'.comp continuous_fst)
    (continuous_quotient_mk'.comp continuous_snd)

private lemma addCircle_coe_ne_zero_of_Ioo {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    (t : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk0 : (0 : ℝ) < (k : ℝ) := hk ▸ h0
  have hk1 : (k : ℝ) < (1 : ℝ) := hk ▸ h1
  have : (0 : ℤ) < k := Int.cast_pos.mp hk0
  have : k < (1 : ℤ) := by exact_mod_cast hk1
  omega

private lemma addCircle_coe_ne_zero_of_Ioo_neg {t : ℝ} (h0 : -1 < t) (h1 : t < 0) :
    (t : AddCircle (1 : ℝ)) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk0 : (-1 : ℝ) < (k : ℝ) := hk ▸ h0
  have hk1 : (k : ℝ) < (0 : ℝ) := hk ▸ h1
  have : (-1 : ℤ) < k := by exact_mod_cast hk0
  have : k < (0 : ℤ) := Int.cast_lt_zero.mp hk1
  omega

private lemma addCircle_coe_sub_one (t : ℝ) :
    ((t - 1 : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  rw [QuotientAddGroup.eq]
  refine ⟨1, ?_⟩
  simp

private lemma addCircle_exists_Ico (q : AddCircle (1 : ℝ)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, ?_⟩
  rw [QuotientAddGroup.eq]
  refine ⟨⌊x⌋, ?_⟩
  simp only [Int.fract, zsmul_eq_mul, mul_one]
  ring

private lemma torusProj_surjective : Function.Surjective torusProj := by
  rintro ⟨q₁, q₂⟩
  obtain ⟨t₁, _, rfl⟩ := addCircle_exists_Ico q₁
  obtain ⟨t₂, _, rfl⟩ := addCircle_exists_Ico q₂
  exact ⟨(t₁, t₂), rfl⟩

-- Step 1: Two polynomial vector fields with unique singularity at 0.
private def X₁ (x : Plane) : Plane := (-x.2, x.1)
private def X₂ (x : Plane) : Plane := (1 + radSq x) • X₁ x

private lemma isPoly_X₁ : IsPolyVectorField X₁ := by
  refine ⟨-MvPolynomial.X 1, MvPolynomial.X 0, fun x => ?_⟩
  simp [X₁]

private lemma uniqueZero_X₁ : HasUniqueZeroAtOrigin X₁ := by
  intro x
  constructor
  · intro h
    have h1 : -x.2 = 0 := congrArg Prod.fst h
    have h2 : x.1 = 0 := congrArg Prod.snd h
    exact Prod.ext h2 (neg_eq_zero.mp h1)
  · rintro rfl
    simp [X₁]

private lemma isPoly_X₂ : IsPolyVectorField X₂ := by
  let S : MvPolynomial (Fin 2) ℝ := 1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  refine ⟨S * (-MvPolynomial.X 1), S * MvPolynomial.X 0, fun x => ?_⟩
  simp only [X₂, X₁, radSq, S, Prod.smul_mk, smul_eq_mul, map_mul, map_add, map_one, map_pow,
    map_neg, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Prod.ext (by ring) (by ring)

private lemma uniqueZero_X₂ : HasUniqueZeroAtOrigin X₂ := by
  intro x
  have hpos : 1 + radSq x ≠ 0 := by linarith [radSq_nonneg x]
  simp only [X₂, smul_eq_zero, hpos, false_or]
  exact uniqueZero_X₁ x

-- Step 2: Two-ends topology lemma for ψ : PPlane ≃ₜ PTorus.
private lemma isCompact_annulus (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) :
    IsCompact {x : PPlane | r₁ ≤ radSq x.1 ∧ radSq x.1 ≤ r₂} := by
  have hbase : IsCompact {x : Plane | r₁ ≤ radSq x ∧ radSq x ≤ r₂} := by
    let B := Set.Icc (-Real.sqrt (max r₂ 0)) (Real.sqrt (max r₂ 0)) ×ˢ
      Set.Icc (-Real.sqrt (max r₂ 0)) (Real.sqrt (max r₂ 0))
    have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
    have hcl : IsClosed {x : Plane | r₁ ≤ radSq x ∧ radSq x ≤ r₂} :=
      (isClosed_le continuous_const continuous_radSq).inter
        (isClosed_le continuous_radSq continuous_const)
    refine hB.of_isClosed_subset hcl fun x hx => ?_
    have hr₂ : 0 ≤ max r₂ 0 := le_max_right r₂ 0
    have h1 : x.1 ^ 2 ≤ max r₂ 0 := by
      have : x.1 ^ 2 ≤ radSq x := by unfold radSq; linarith [sq_nonneg x.2]
      exact this.trans (hx.2.trans (le_max_left r₂ 0))
    have h2 : x.2 ^ 2 ≤ max r₂ 0 := by
      have : x.2 ^ 2 ≤ radSq x := by unfold radSq; linarith [sq_nonneg x.1]
      exact this.trans (hx.2.trans (le_max_left r₂ 0))
    have ha1 : |x.1| ≤ Real.sqrt (max r₂ 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
    have ha2 : |x.2| ≤ Real.sqrt (max r₂ 0) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h2
    exact ⟨abs_le.mp ha1, abs_le.mp ha2⟩
  refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
  convert hbase using 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
  constructor
  · rintro ⟨y, _, hy, rfl⟩; exact hy
  · intro hx
    have hne : x ≠ 0 := (radSq_pos_iff x).mp (hr₁.trans_le hx.1)
    exact ⟨x, hne, hx, rfl⟩

private def stripPos (δ : ℝ) (hδ : δ ≤ 1) : Set PTorus :=
  Set.range fun z : ℝ × Set.Ioo (0 : ℝ) δ =>
    ⟨torusProj (z.1, z.2.1), fun h =>
      addCircle_coe_ne_zero_of_Ioo z.2.2.1 (z.2.2.2.trans_le hδ) h⟩

private def stripNeg (δ : ℝ) (hδ : δ ≤ 1) : Set PTorus :=
  Set.range fun z : ℝ × Set.Ioo (-δ) (0 : ℝ) =>
    ⟨torusProj (z.1, z.2.1), fun h =>
      addCircle_coe_ne_zero_of_Ioo_neg (by linarith [z.2.2.1]) z.2.2.2 h⟩

private lemma isPreconnected_stripPos (δ : ℝ) (hδ1 : δ ≤ 1) :
    IsPreconnected (stripPos δ hδ1) := by
  have hcont : Continuous fun z : ℝ × Set.Ioo (0 : ℝ) δ =>
      (⟨torusProj (z.1, z.2.1), fun h =>
        addCircle_coe_ne_zero_of_Ioo z.2.2.1 (z.2.2.2.trans_le hδ1) h⟩ : PTorus) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_torusProj.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) δ) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have : PreconnectedSpace (ℝ × Set.Ioo (0 : ℝ) δ) := inferInstance
  simpa [stripPos, Set.image_univ] using isPreconnected_univ.image _ hcont.continuousOn

private lemma isPreconnected_stripNeg (δ : ℝ) (hδ1 : δ ≤ 1) :
    IsPreconnected (stripNeg δ hδ1) := by
  have hcont : Continuous fun z : ℝ × Set.Ioo (-δ) (0 : ℝ) =>
      (⟨torusProj (z.1, z.2.1), fun h =>
        addCircle_coe_ne_zero_of_Ioo_neg (by linarith [z.2.2.1]) z.2.2.2 h⟩ : PTorus) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_torusProj.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have : PreconnectedSpace (Set.Ioo (-δ) (0 : ℝ)) :=
    Subtype.preconnectedSpace isPreconnected_Ioo
  have : PreconnectedSpace (ℝ × Set.Ioo (-δ) (0 : ℝ)) := inferInstance
  simpa [stripNeg, Set.image_univ] using isPreconnected_univ.image _ hcont.continuousOn

private lemma two_ends_separation
    (ψ : PPlane ≃ₜ PTorus) (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ hδ : δ ≤ 1 / 2,
      ((∀ p ∈ stripPos δ (by linarith), radSq (ψ.symm p).1 < r₁) ∧
       (∀ p ∈ stripNeg δ (by linarith), r₂ < radSq (ψ.symm p).1)) ∨
      ((∀ p ∈ stripPos δ (by linarith), r₂ < radSq (ψ.symm p).1) ∧
       (∀ p ∈ stripNeg δ (by linarith), radSq (ψ.symm p).1 < r₁)) := by
  -- Image of annulus under second coordinate of ψ is compact in AddCircle 1 and misses 0.
  let A : Set PPlane := {x : PPlane | r₁ ≤ radSq x.1 ∧ radSq x.1 ≤ r₂}
  have hA : IsCompact A := isCompact_annulus r₁ r₂ hr₁
  let proj₂ : PTorus → AddCircle (1 : ℝ) := fun p => p.1.2
  have hproj₂ : Continuous proj₂ := continuous_snd.comp continuous_subtype_val
  let K₂ : Set (AddCircle (1 : ℝ)) := (proj₂ ∘ ψ) '' A
  have hK₂ : IsCompact K₂ := hA.image (hproj₂.comp ψ.continuous)
  have h0K₂ : (0 : AddCircle (1 : ℝ)) ∉ K₂ := by
    rintro ⟨x, _, hx⟩
    exact (ψ x).2 hx
  have hopen : IsOpen K₂ᶜ := hK₂.isClosed.isOpen_compl
  have hmem : K₂ᶜ ∈ 𝓝 (0 : AddCircle (1 : ℝ)) := hopen.mem_nhds h0K₂
  have hpre : ((fun t : ℝ => (t : AddCircle (1 : ℝ))) ⁻¹' K₂ᶜ) ∈ 𝓝 (0 : ℝ) :=
    continuous_quotient_mk'.continuousAt.preimage_mem_nhds hmem
  obtain ⟨δ₀, hδ₀pos, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let δ := min (δ₀ / 2) (1 / 2)
  have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδone : δ ≤ 1 := by linarith
  have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀pos)
  -- For any p ∈ stripPos δ ∪ stripNeg δ, ψ.symm p ∉ A, so radSq < r₁ or r₂ < radSq.
  have hmiss_pos : ∀ p ∈ stripPos δ hδone, radSq (ψ.symm p).1 < r₁ ∨ r₂ < radSq (ψ.symm p).1 := by
    rintro p ⟨⟨θ, ⟨t, ht0, htδ⟩⟩, rfl⟩
    by_contra h
    push Not at h
    have hmemA : ψ.symm ⟨torusProj (θ, t), _⟩ ∈ A := ⟨h.1, h.2⟩
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htδ.trans hδlt
    have hnotK : (t : AddCircle (1 : ℝ)) ∉ K₂ := hball hdist
    have hinK : (t : AddCircle (1 : ℝ)) ∈ K₂ := by
      refine ⟨ψ.symm ⟨torusProj (θ, t), _⟩, hmemA, ?_⟩
      simp [proj₂, torusProj]
    exact hnotK hinK
  have hmiss_neg : ∀ p ∈ stripNeg δ hδone, radSq (ψ.symm p).1 < r₁ ∨ r₂ < radSq (ψ.symm p).1 := by
    rintro p ⟨⟨θ, ⟨t, htδ, ht0⟩⟩, rfl⟩
    by_contra h
    push Not at h
    have hmemA : ψ.symm ⟨torusProj (θ, t), _⟩ ∈ A := ⟨h.1, h.2⟩
    have hdist : dist t 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg ht0]
      linarith
    have hnotK : (t : AddCircle (1 : ℝ)) ∉ K₂ := hball hdist
    have hinK : (t : AddCircle (1 : ℝ)) ∈ K₂ := by
      refine ⟨ψ.symm ⟨torusProj (θ, t), _⟩, hmemA, ?_⟩
      simp [proj₂, torusProj]
    exact hnotK hinK
  -- By connectedness, radSq ∘ ψ.symm is either < r₁ on all of stripPos or > r₂ on all of stripPos.
  have hRcont : Continuous (fun p : PTorus => radSq (ψ.symm p).1) :=
    continuous_radSq.comp (continuous_subtype_val.comp ψ.symm.continuous)
  have hsplit : ∀ (S : Set PTorus), IsPreconnected S →
      (∀ p ∈ S, radSq (ψ.symm p).1 < r₁ ∨ r₂ < radSq (ψ.symm p).1) →
      (∀ p ∈ S, radSq (ψ.symm p).1 < r₁) ∨ (∀ p ∈ S, r₂ < radSq (ψ.symm p).1) := by
    intro S hS hdisj
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩ := hboth
    have h1' : r₂ < radSq (ψ.symm p₁).1 := (hdisj p₁ hp₁).resolve_left (not_lt.mpr h1)
    have h2' : radSq (ψ.symm p₂).1 < r₁ := (hdisj p₂ hp₂).resolve_right (not_lt.mpr h2)
    have hconn := hS.image (fun p : PTorus => radSq (ψ.symm p).1) hRcont.continuousOn
    have hsub : (fun p : PTorus => radSq (ψ.symm p).1) '' S ⊆ Set.Iio r₁ ∪ Set.Ioi r₂ := by
      rintro _ ⟨p, hp, rfl⟩; exact hdisj p hp
    have hne1 : ((fun p : PTorus => radSq (ψ.symm p).1) '' S ∩ Set.Iio r₁).Nonempty :=
      ⟨_, ⟨p₂, hp₂, rfl⟩, h2'⟩
    have hne2 : ((fun p : PTorus => radSq (ψ.symm p).1) '' S ∩ Set.Ioi r₂).Nonempty :=
      ⟨_, ⟨p₁, hp₁, rfl⟩, h1'⟩
    obtain ⟨y, _, hy1, hy2⟩ := hconn (Set.Iio r₁) (Set.Ioi r₂) isOpen_Iio isOpen_Ioi hsub hne1 hne2
    linarith [show y < r₁ from hy1, show r₂ < y from hy2]
  have hpos_or := hsplit _ (isPreconnected_stripPos δ hδone) hmiss_pos
  have hneg_or := hsplit _ (isPreconnected_stripNeg δ hδone) hmiss_neg
  -- Middle compact cylinder covering PTorus \ (stripPos ∪ stripNeg).
  let fmid : (Set.Icc (0 : ℝ) 1 × Set.Icc (δ / 2) (1 - δ / 2)) → PTorus := fun z =>
    ⟨torusProj (z.1.1, z.2.1), fun h =>
      addCircle_coe_ne_zero_of_Ioo (by linarith [z.2.2.1]) (by linarith [z.2.2.2]) h⟩
  have hfmid_cont : Continuous fmid := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_torusProj.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have : CompactSpace (Set.Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : CompactSpace (Set.Icc (δ / 2) (1 - δ / 2)) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Cmid : Set PTorus := Set.range fmid
  have hCmid : IsCompact Cmid := isCompact_range hfmid_cont
  have hcover : ∀ p : PTorus, p ∈ Cmid ∨ p ∈ stripPos δ hδone ∨ p ∈ stripNeg δ hδone := by
    intro p
    obtain ⟨θ, hθ, hθeq⟩ := addCircle_exists_Ico p.1.1
    obtain ⟨t, ht, hteq⟩ := addCircle_exists_Ico p.1.2
    have ht1 : 0 ≤ t := ht.1
    have ht2 : t < 1 := ht.2
    have ht0 : 0 < t := by
      rcases lt_or_eq_of_le ht1 with h | h
      · exact h
      · exfalso; apply p.2; show p.1.2 = 0; rw [← hteq, ← h]; rfl
    by_cases h1 : t < δ
    · right; left
      refine ⟨(θ, ⟨t, ht0, h1⟩), ?_⟩
      apply Subtype.ext; exact Prod.ext hθeq hteq
    · by_cases h2 : 1 - δ < t
      · right; right
        refine ⟨(θ, ⟨t - 1, by linarith, by linarith⟩), ?_⟩
        apply Subtype.ext
        exact Prod.ext hθeq (by dsimp only [torusProj]; rw [addCircle_coe_sub_one]; exact hteq)
      · left
        refine ⟨(⟨θ, hθ.1, le_of_lt hθ.2⟩, ⟨t, by linarith, by linarith⟩), ?_⟩
        apply Subtype.ext; exact Prod.ext hθeq hteq
  -- Cmid is nonempty so radSq ∘ ψ.symm attains min > 0 and max < ∞ on Cmid.
  have hCmid_ne : Cmid.Nonempty :=
    ⟨fmid (⟨0, by norm_num, by norm_num⟩, ⟨1 / 2, by linarith, by linarith⟩), ⟨_, rfl⟩⟩
  have hRimg : IsCompact ((fun p : PTorus => radSq (ψ.symm p).1) '' Cmid) :=
    hCmid.image hRcont
  obtain ⟨M, _, hM⟩ := hRimg.isBounded.exists_pos_norm_le
  -- Also positive lower bound on Cmid:
  obtain ⟨pmin, hpmin_mem, hpmin⟩ := hCmid.exists_isMinOn hCmid_ne hRcont.continuousOn
  let m0 := radSq (ψ.symm pmin).1
  have hm0_pos : 0 < m0 := (radSq_pos_iff _).mpr (ψ.symm pmin).2
  refine ⟨δ, hδpos, hδhalf, ?_⟩
  rcases hpos_or with hpos_lt | hpos_gt
  · rcases hneg_or with hneg_lt | hneg_gt
    · -- Contradiction: both < r₁ implies radSq bounded above on all PPlane!
      exfalso
      let B := max r₁ M + 1
      have hB : 0 < B := by positivity
      let xbig : Plane := (Real.sqrt B, 0)
      have hxbig_ne : xbig ≠ 0 := by
        intro h
        have : Real.sqrt B = 0 := congrArg Prod.fst h
        have : B ≤ 0 := (Real.sqrt_eq_zero').mp this
        linarith
      have hrad : radSq xbig = B := by
        simp [radSq, xbig, Real.sq_sqrt (le_of_lt hB)]
      let p := ψ ⟨xbig, hxbig_ne⟩
      have hp_rad : radSq (ψ.symm p).1 = B := by simp [p, hrad]
      have hB_def : B = max r₁ M + 1 := rfl
      rcases hcover p with hC | hP | hN
      · have hle : ‖radSq (ψ.symm p).1‖ ≤ M := hM _ ⟨p, hC, rfl⟩
        rw [Real.norm_of_nonneg (radSq_nonneg _)] at hle
        linarith [le_max_right r₁ M]
      · linarith [hpos_lt p hP, le_max_left r₁ M]
      · linarith [hneg_lt p hN, le_max_left r₁ M]
    · exact Or.inl ⟨hpos_lt, hneg_gt⟩
  · rcases hneg_or with hneg_lt | hneg_gt
    · exact Or.inr ⟨hpos_gt, hneg_lt⟩
    · -- Contradiction: both > r₂ implies radSq bounded below by min r₂ m0 > 0 on all PPlane!
      exfalso
      let ε := min r₂ m0 / 2
      have hε : 0 < ε := half_pos (lt_min (hr₁.trans hr₁₂) hm0_pos)
      let xsm : Plane := (Real.sqrt ε, 0)
      have hxsm_ne : xsm ≠ 0 := by
        intro h
        have : Real.sqrt ε = 0 := congrArg Prod.fst h
        have : ε ≤ 0 := (Real.sqrt_eq_zero').mp this
        linarith
      have hrad : radSq xsm = ε := by
        simp [radSq, xsm, Real.sq_sqrt (le_of_lt hε)]
      let p := ψ ⟨xsm, hxsm_ne⟩
      have hp_rad : radSq (ψ.symm p).1 = ε := by simp [p, hrad]
      have hε_def : ε = min r₂ m0 / 2 := rfl
      rcases hcover p with hC | hP | hN
      · have hge : m0 ≤ radSq (ψ.symm p).1 := hpmin hC
        linarith [min_le_right r₂ m0]
      · linarith [hpos_gt p hP, min_le_left r₂ m0]
      · linarith [hneg_gt p hN, min_le_left r₂ m0]

-- Step 3: Consistent two-ends limits along any vertical line (θ₀, t) as t → 0⁺ and t → 0⁻.
private noncomputable def liftRad (ψ : PPlane ≃ₜ PTorus) (θ₀ t : ℝ) : ℝ :=
  if h : (t : AddCircle (1 : ℝ)) = 0 then 0
  else 1 + radSq (ψ.symm ⟨torusProj (θ₀, t), h⟩).1

private lemma two_ends_limits (ψ : PPlane ≃ₜ PTorus) (θ₀ : ℝ) :
    (Tendsto (liftRad ψ θ₀) (𝓝[>] 0) (𝓝 1) ∧ Tendsto (liftRad ψ θ₀) (𝓝[<] 0) atTop) ∨
    (Tendsto (liftRad ψ θ₀) (𝓝[>] 0) atTop ∧ Tendsto (liftRad ψ θ₀) (𝓝[<] 0) (𝓝 1)) := by
  obtain ⟨δ₀, hδ₀pos, hδ₀half, h0⟩ := two_ends_separation ψ (1 / 2) 2 (by norm_num) (by norm_num)
  rcases h0 with ⟨hpos0, hneg0⟩ | ⟨hpos0, hneg0⟩
  · left
    constructor
    · -- t → 0⁺ : liftRad → 1
      rw [Metric.tendsto_nhds]
      intro ε hε
      let r₁ := min (ε / 2) (1 / 2)
      have hr₁ : 0 < r₁ := lt_min (half_pos hε) (by norm_num)
      obtain ⟨δ, hδpos, hδhalf, hsep⟩ :=
        two_ends_separation ψ r₁ 2 hr₁ (by linarith [min_le_right (ε / 2) (1 / 2)])
      have hpos_small : ∀ p ∈ stripPos δ (by linarith), radSq (ψ.symm p).1 < r₁ := by
        rcases hsep with ⟨hp, _⟩ | ⟨hp, _⟩
        · exact hp
        · exfalso
          let t := min δ δ₀ / 2
          have htpos : 0 < t := half_pos (lt_min hδpos hδ₀pos)
          have htd : t < δ := (half_lt_self (lt_min hδpos hδ₀pos)).trans_le (min_le_left _ _)
          have htd0 : t < δ₀ := (half_lt_self (lt_min hδpos hδ₀pos)).trans_le (min_le_right _ _)
          let p : PTorus := ⟨torusProj (θ₀, t), fun h =>
            addCircle_coe_ne_zero_of_Ioo htpos (by linarith) h⟩
          have hp1 : p ∈ stripPos δ (by linarith) := ⟨(θ₀, ⟨t, htpos, htd⟩), rfl⟩
          have hp2 : p ∈ stripPos δ₀ (by linarith) := ⟨(θ₀, ⟨t, htpos, htd0⟩), rfl⟩
          linarith [hp p hp1, hpos0 p hp2]
      filter_upwards [Ioo_mem_nhdsGT hδpos] with t ht
      have hne : (t : AddCircle (1 : ℝ)) ≠ 0 :=
        addCircle_coe_ne_zero_of_Ioo ht.1 (by linarith [ht.2])
      simp only [liftRad, hne, ↓reduceDIte, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (radSq_nonneg _)]
      have hp : (⟨torusProj (θ₀, t), hne⟩ : PTorus) ∈ stripPos δ (by linarith) :=
        ⟨(θ₀, ⟨t, ht.1, ht.2⟩), rfl⟩
      linarith [hpos_small _ hp, min_le_left (ε / 2) (1 / 2)]
    · -- t → 0⁻ : liftRad → atTop
      rw [tendsto_atTop]
      intro M
      let r₂ := max M 2
      obtain ⟨δ, hδpos, hδhalf, hsep⟩ := two_ends_separation ψ (1 / 2) r₂ (by norm_num)
        (by linarith [le_max_right M 2])
      have hneg_big : ∀ p ∈ stripNeg δ (by linarith), r₂ < radSq (ψ.symm p).1 := by
        rcases hsep with ⟨_, hn⟩ | ⟨_, hn⟩
        · exact hn
        · exfalso
          let t := -(min δ δ₀ / 2)
          have ht_def : t = -(min δ δ₀ / 2) := rfl
          have htneg : t < 0 := neg_lt_zero.mpr (half_pos (lt_min hδpos hδ₀pos))
          have htd : -δ < t := by linarith [min_le_left δ δ₀, hδpos, hδ₀pos, ht_def]
          have htd0 : -δ₀ < t := by linarith [min_le_right δ δ₀, hδpos, hδ₀pos, ht_def]
          let p : PTorus := ⟨torusProj (θ₀, t), fun h =>
            addCircle_coe_ne_zero_of_Ioo_neg (by linarith) htneg h⟩
          have hp1 : p ∈ stripNeg δ (by linarith) := ⟨(θ₀, ⟨t, htd, htneg⟩), rfl⟩
          have hp2 : p ∈ stripNeg δ₀ (by linarith) := ⟨(θ₀, ⟨t, htd0, htneg⟩), rfl⟩
          linarith [hn p hp1, hneg0 p hp2]
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδpos)] with t ht
      have hne : (t : AddCircle (1 : ℝ)) ≠ 0 :=
        addCircle_coe_ne_zero_of_Ioo_neg (by linarith [ht.1]) ht.2
      simp only [liftRad, hne, ↓reduceDIte]
      have hp : (⟨torusProj (θ₀, t), hne⟩ : PTorus) ∈ stripNeg δ (by linarith) :=
        ⟨(θ₀, ⟨t, ht.1, ht.2⟩), rfl⟩
      linarith [hneg_big _ hp, le_max_left M 2]
  · right
    constructor
    · -- t → 0⁺ : liftRad → atTop
      rw [tendsto_atTop]
      intro M
      let r₂ := max M 2
      obtain ⟨δ, hδpos, hδhalf, hsep⟩ := two_ends_separation ψ (1 / 2) r₂ (by norm_num)
        (by linarith [le_max_right M 2])
      have hpos_big : ∀ p ∈ stripPos δ (by linarith), r₂ < radSq (ψ.symm p).1 := by
        rcases hsep with ⟨hp, _⟩ | ⟨hp, _⟩
        · exfalso
          let t := min δ δ₀ / 2
          have htpos : 0 < t := half_pos (lt_min hδpos hδ₀pos)
          have htd : t < δ := (half_lt_self (lt_min hδpos hδ₀pos)).trans_le (min_le_left _ _)
          have htd0 : t < δ₀ := (half_lt_self (lt_min hδpos hδ₀pos)).trans_le (min_le_right _ _)
          let p : PTorus := ⟨torusProj (θ₀, t), fun h =>
            addCircle_coe_ne_zero_of_Ioo htpos (by linarith) h⟩
          have hp1 : p ∈ stripPos δ (by linarith) := ⟨(θ₀, ⟨t, htpos, htd⟩), rfl⟩
          have hp2 : p ∈ stripPos δ₀ (by linarith) := ⟨(θ₀, ⟨t, htpos, htd0⟩), rfl⟩
          linarith [hp p hp1, hpos0 p hp2]
        · exact hp
      filter_upwards [Ioo_mem_nhdsGT hδpos] with t ht
      have hne : (t : AddCircle (1 : ℝ)) ≠ 0 :=
        addCircle_coe_ne_zero_of_Ioo ht.1 (by linarith [ht.2])
      simp only [liftRad, hne, ↓reduceDIte]
      have hp : (⟨torusProj (θ₀, t), hne⟩ : PTorus) ∈ stripPos δ (by linarith) :=
        ⟨(θ₀, ⟨t, ht.1, ht.2⟩), rfl⟩
      linarith [hpos_big _ hp, le_max_left M 2]
    · -- t → 0⁻ : liftRad → 1
      rw [Metric.tendsto_nhds]
      intro ε hε
      let r₁ := min (ε / 2) (1 / 2)
      have hr₁ : 0 < r₁ := lt_min (half_pos hε) (by norm_num)
      obtain ⟨δ, hδpos, hδhalf, hsep⟩ := two_ends_separation ψ r₁ 2 hr₁
        (by linarith [min_le_right (ε / 2) (1 / 2)])
      have hneg_small : ∀ p ∈ stripNeg δ (by linarith), radSq (ψ.symm p).1 < r₁ := by
        rcases hsep with ⟨_, hn⟩ | ⟨_, hn⟩
        · exfalso
          let t := -(min δ δ₀ / 2)
          have ht_def : t = -(min δ δ₀ / 2) := rfl
          have htneg : t < 0 := neg_lt_zero.mpr (half_pos (lt_min hδpos hδ₀pos))
          have htd : -δ < t := by linarith [min_le_left δ δ₀, hδpos, hδ₀pos, ht_def]
          have htd0 : -δ₀ < t := by linarith [min_le_right δ δ₀, hδpos, hδ₀pos, ht_def]
          let p : PTorus := ⟨torusProj (θ₀, t), fun h =>
            addCircle_coe_ne_zero_of_Ioo_neg (by linarith) htneg h⟩
          have hp1 : p ∈ stripNeg δ (by linarith) := ⟨(θ₀, ⟨t, htd, htneg⟩), rfl⟩
          have hp2 : p ∈ stripNeg δ₀ (by linarith) := ⟨(θ₀, ⟨t, htd0, htneg⟩), rfl⟩
          linarith [hn p hp1, hneg0 p hp2]
        · exact hn
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδpos)] with t ht
      have hne : (t : AddCircle (1 : ℝ)) ≠ 0 :=
        addCircle_coe_ne_zero_of_Ioo_neg (by linarith [ht.1]) ht.2
      simp only [liftRad, hne, ↓reduceDIte, Real.dist_eq, add_sub_cancel_left,
        abs_of_nonneg (radSq_nonneg _)]
      have hp : (⟨torusProj (θ₀, t), hne⟩ : PTorus) ∈ stripNeg δ (by linarith) :=
        ⟨(θ₀, ⟨t, ht.1, ht.2⟩), rfl⟩
      linarith [hneg_small _ hp, min_le_left (ε / 2) (1 / 2)]

-- Step 4: 1D real-analytic quotient contradiction at t = 0.
private lemma analytic_quotient_contradiction {a b R : ℝ → ℝ}
    (ha : AnalyticAt ℝ a 0) (hb : AnalyticAt ℝ b 0)
    (hb_nz : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), b t = 0)
    (heq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), a t = R t * b t)
    (hR_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 ≤ R t)
    (hlim : (Tendsto R (𝓝[>] 0) (𝓝 1) ∧ Tendsto R (𝓝[<] 0) atTop) ∨
            (Tendsto R (𝓝[>] 0) atTop ∧ Tendsto R (𝓝[<] 0) (𝓝 1))) : False := by
  -- Show a is also not eventually zero near 0.
  have ha_nz : ¬ ∀ᶠ t in 𝓝 (0 : ℝ), a t = 0 := by
    intro h
    have h0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), a t = 0 := nhdsWithin_le_nhds h
    have hb0 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b t = 0 := by
      filter_upwards [h0, heq, hR_pos] with t hat hrt h1
      have hRt : R t ≠ 0 := by linarith
      rw [hat] at hrt
      exact (mul_eq_zero.mp hrt.symm).resolve_left hRt
    have hb_all : ∀ᶠ t in 𝓝 (0 : ℝ), b t = 0 := by
      have hcont := hb.continuousAt
      have hb0_at : b 0 = 0 := by
        have hlim0 : Tendsto b (𝓝[≠] 0) (𝓝 (b 0)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0' : Tendsto b (𝓝[≠] 0) (𝓝 0) :=
          tendsto_const_nhds.congr' (hb0.mono fun _ h => h.symm)
        exact tendsto_nhds_unique hlim0 hlim0'
      rw [eventually_nhdsWithin_iff] at hb0
      filter_upwards [hb0] with t ht
      by_cases htz : t = 0
      · exact htz ▸ hb0_at
      · exact ht htz
    exact hb_nz hb_all
  obtain ⟨p, fa, hfa, hfa0, hfa_eq⟩ :=
    ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr ha_nz
  obtain ⟨q, fb, hfb, hfb0, hfb_eq⟩ :=
    hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hb_nz
  have hrel : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ^ p * fa t = R t * (t ^ q * fb t) := by
    filter_upwards [heq, nhdsWithin_le_nhds hfa_eq, nhdsWithin_le_nhds hfb_eq] with t h1 h2 h3
    simp only [sub_zero, smul_eq_mul] at h2 h3
    rw [← h2, ← h3, h1]
  by_cases hpq : q ≤ p
  · -- Case p ≥ q: R t = t^(p - q) * fa t / fb t converges to a finite limit as t → 0 (both sides!)
    have hR_eq : ∀ᶠ t in 𝓝[≠] (0 : ℝ), R t = t ^ (p - q) * fa t / fb t := by
      have hfb_ne : ∀ᶠ t in 𝓝 (0 : ℝ), fb t ≠ 0 :=
        hfb.continuousAt.eventually_ne hfb0
      filter_upwards [hrel, self_mem_nhdsWithin, nhdsWithin_le_nhds hfb_ne] with t ht htne hfbt
      have htq : t ^ q ≠ 0 := pow_ne_zero q htne
      have hpow : t ^ p = t ^ (p - q) * t ^ q := by
        rw [← pow_add, Nat.sub_add_cancel hpq]
      rw [hpow] at ht
      have : t ^ (p - q) * fa t = R t * fb t := by
        apply mul_right_cancel₀ htq
        linarith
      rw [eq_div_iff hfbt]
      linarith
    have hcont_rhs : Tendsto (fun t : ℝ => t ^ (p - q) * fa t / fb t) (𝓝[≠] 0)
        (𝓝 ((0 : ℝ) ^ (p - q) * fa 0 / fb 0)) := by
      have h1 : ContinuousAt (fun t : ℝ => t ^ (p - q) * fa t / fb t) 0 :=
        ((continuousAt_id.pow (p - q)).mul hfa.continuousAt).div hfb.continuousAt hfb0
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hR_lim : Tendsto R (𝓝[≠] 0) (𝓝 ((0 : ℝ) ^ (p - q) * fa 0 / fb 0)) :=
      hcont_rhs.congr' (hR_eq.mono fun _ h => h.symm)
    rcases hlim with ⟨_, htop⟩ | ⟨htop, _⟩
    · have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Set.Iio 0) => ne_of_lt hx
      exact not_tendsto_atTop_of_tendsto_nhds (hR_lim.mono_left hle) htop
    · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 :=
        nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Set.Ioi 0) => ne_of_gt hx
      exact not_tendsto_atTop_of_tendsto_nhds (hR_lim.mono_left hle) htop
  · -- Case p < q: fa t = R t * t^(q - p) * fb t → 0 on the 1-limit side, contradicting fa 0 ≠ 0.
    have hpq' : p < q := lt_of_not_ge hpq
    have hqp_pos : 0 < q - p := Nat.sub_pos_of_lt hpq'
    have hfa_rhs : ∀ᶠ t in 𝓝[≠] (0 : ℝ), fa t = R t * (t ^ (q - p) * fb t) := by
      filter_upwards [hrel, self_mem_nhdsWithin] with t ht htne
      have htp : t ^ p ≠ 0 := pow_ne_zero p htne
      have hpow : t ^ q = t ^ p * t ^ (q - p) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hpq')]
      rw [hpow] at ht
      apply mul_left_cancel₀ htp
      linarith
    have hzero : (0 : ℝ) ^ (q - p) = 0 := zero_pow (Nat.ne_of_gt hqp_pos)
    rcases hlim with ⟨h1, _⟩ | ⟨_, h1⟩
    · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx => ne_of_gt hx
      have hLHS : Tendsto fa (𝓝[>] 0) (𝓝 (fa 0)) :=
        hfa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hRHS : Tendsto (fun t => R t * (t ^ (q - p) * fb t)) (𝓝[>] 0) (𝓝 0) := by
        have ht1 : Tendsto (fun t : ℝ => t ^ (q - p) * fb t) (𝓝[>] 0)
            (𝓝 ((0 : ℝ) ^ (q - p) * fb 0)) :=
          ((continuousAt_id.pow (q - p)).mul hfb.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        simpa [hzero] using h1.mul ht1
      have hRHS' : Tendsto fa (𝓝[>] 0) (𝓝 0) :=
        hRHS.congr' ((hfa_rhs.filter_mono hle).mono fun _ h => h.symm)
      exact hfa0 (tendsto_nhds_unique hLHS hRHS')
    · have hle : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono 0 fun _ hx => ne_of_lt hx
      have hLHS : Tendsto fa (𝓝[<] 0) (𝓝 (fa 0)) :=
        hfa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hRHS : Tendsto (fun t => R t * (t ^ (q - p) * fb t)) (𝓝[<] 0) (𝓝 0) := by
        have ht1 : Tendsto (fun t : ℝ => t ^ (q - p) * fb t) (𝓝[<] 0)
            (𝓝 ((0 : ℝ) ^ (q - p) * fb 0)) :=
          ((continuousAt_id.pow (q - p)).mul hfb.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        simpa [hzero] using h1.mul ht1
      have hRHS' : Tendsto fa (𝓝[<] 0) (𝓝 0) :=
        hRHS.congr' ((hfa_rhs.filter_mono hle).mono fun _ h => h.symm)
      exact hfa0 (tendsto_nhds_unique hLHS hRHS')

-- Step 5: Product of nonzero analytic functions on Plane is nonzero, and some vertical line is too.
private lemma analytic_plane_mul_exists_ne_zero {f₁ f₂ : Plane → ℝ}
    (hf₁ : ∀ z, AnalyticAt ℝ f₁ z) (hf₂ : ∀ z, AnalyticAt ℝ f₂ z)
    (h₁ : ∃ z, f₁ z ≠ 0) (h₂ : ∃ z, f₂ z ≠ 0) :
    ∃ z : Plane, f₁ z * f₂ z ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := h₁
  obtain ⟨z₂, hz₂⟩ := h₂
  let line : ℝ → Plane := fun t => ((1 - t) * z₁.1 + t * z₂.1, (1 - t) * z₁.2 + t * z₂.2)
  have hline : ∀ t : ℝ, AnalyticAt ℝ line t := fun t =>
    (((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const)).prod
    (((analyticAt_const.sub analyticAt_id).mul analyticAt_const).add
      (analyticAt_id.mul analyticAt_const))
  have hf₂_line : AnalyticOnNhd ℝ (f₂ ∘ line) Set.univ := fun t _ =>
    (hf₂ (line t)).comp (hline t)
  have hf₁_ne : ∀ᶠ t in 𝓝 (0 : ℝ), f₁ (line t) ≠ 0 := by
    have h0 : line 0 = z₁ := by simp [line]
    exact ((hf₁ (line 0)).comp (hline 0)).continuousAt.eventually_ne
      (by change f₁ (line 0) ≠ 0; rwa [h0])
  have hf₂_freq : ∃ᶠ t in 𝓝 (0 : ℝ), f₂ (line t) ≠ 0 := by
    by_contra h
    rw [Filter.not_frequently] at h
    have h0 : (f₂ ∘ line) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [h] with t ht; simpa using ht
    have hall := hf₂_line.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) h0
    have h1 : f₂ (line 1) = 0 := hall (Set.mem_univ 1)
    have hline1 : line 1 = z₂ := by simp [line]
    rw [hline1] at h1
    exact hz₂ h1
  obtain ⟨t, ht1, ht2⟩ := (hf₂_freq.and_eventually hf₁_ne).exists
  exact ⟨line t, mul_ne_zero ht2 ht1⟩

private lemma analytic_plane_exists_vertical_ne_zero {B : Plane → ℝ}
    (hB : ∀ z, AnalyticAt ℝ B z) (hBnz : ∃ z, B z ≠ 0) :
    ∃ θ₀ : ℝ, ¬ ∀ᶠ t in 𝓝 (0 : ℝ), B (θ₀, t) = 0 := by
  by_contra h
  push Not at h
  obtain ⟨z₀, hz₀⟩ := hBnz
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), B (z₀.1, t) = 0 := h z₀.1
  have hline : AnalyticOnNhd ℝ (fun t : ℝ => B (z₀.1, t)) Set.univ := fun t _ =>
    (hB (z₀.1, t)).comp (analyticAt_const.prod analyticAt_id)
  have hzero := hline.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ 0) hall
  exact hz₀ (hzero (Set.mem_univ z₀.2))

theorem disproof_main :
    ¬ (∃ ψ : {x : Plane // x ≠ 0} ≃ₜ {p : Torus // p ∉ torusCircle},
      IsTorusEmbedding ψ ∧
      ∀ X : Plane → Plane, IsPolyVectorField X → HasUniqueZeroAtOrigin X →
        ∃ (g : Torus → ℝ) (Y : Torus → Plane),
          IsCompactification ψ X g Y) := by
  rintro ⟨ψ, hψ, hcomp⟩
  obtain ⟨g₁, Y₁, hg₁_ana, hg₁_zero, hg₁_nz, hY₁_ana, hY₁_eq⟩ := hcomp X₁ isPoly_X₁ uniqueZero_X₁
  obtain ⟨g₂, Y₂, hg₂_ana, hg₂_zero, hg₂_nz, hY₂_ana, hY₂_eq⟩ := hcomp X₂ isPoly_X₂ uniqueZero_X₂
  -- Show Y₁ is nonzero at some point off torusCircle.
  obtain ⟨p₁, hp₁_nz⟩ := hg₁_nz
  have hp₁_off : p₁ ∉ torusCircle := fun h => hp₁_nz (hg₁_zero p₁ h)
  let p₁' : PTorus := ⟨p₁, hp₁_off⟩
  let x₁ : PPlane := ψ.symm p₁'
  obtain ⟨φ₁, hφ₁_diff, hφ₁_lift, hφ₁_bij⟩ := hψ x₁
  have hY₁_p₁ : Y₁ p₁ ≠ 0 := by
    have heq := hY₁_eq x₁ φ₁ hφ₁_lift hφ₁_diff
    have hψx : (ψ x₁).1 = p₁ := by simp [x₁, p₁']
    rw [hψx] at heq
    rw [← heq]
    intro hzero
    rcases smul_eq_zero.mp hzero with hg0 | hdf0
    · exact hp₁_nz hg0
    · have hx0 : X₁ x₁.1 = 0 := hφ₁_bij.1 (by rw [hdf0, map_zero])
      exact x₁.2 ((uniqueZero_X₁ x₁.1).mp hx0)
  -- Pick a coordinate projection proj : Plane →L[ℝ] ℝ with proj (Y₁ p₁) ≠ 0.
  have hcoord : ∃ proj : Plane →L[ℝ] ℝ, proj (Y₁ p₁) ≠ 0 := by
    by_cases h : (Y₁ p₁).1 ≠ 0
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, h⟩
    · push Not at h
      refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun h2 => hY₁_p₁ (Prod.ext h h2)⟩
  obtain ⟨proj, hproj_nz⟩ := hcoord
  -- Define lifted real-analytic functions A, B : Plane → ℝ.
  let A : Plane → ℝ := fun z => g₁ (torusProj z) * proj (Y₂ (torusProj z))
  let B : Plane → ℝ := fun z => g₂ (torusProj z) * proj (Y₁ (torusProj z))
  have hA_ana : ∀ z, AnalyticAt ℝ A z := fun z =>
    (hg₁_ana z).mul (proj.analyticAt _ |>.comp (hY₂_ana z))
  have hB_ana : ∀ z, AnalyticAt ℝ B z := fun z =>
    (hg₂_ana z).mul (proj.analyticAt _ |>.comp (hY₁_ana z))
  -- Show B is not identically zero on Plane.
  obtain ⟨p₂, hp₂_nz⟩ := hg₂_nz
  obtain ⟨z₂, hz₂⟩ := torusProj_surjective p₂
  obtain ⟨z₁, hz₁⟩ := torusProj_surjective p₁
  have hB_nz : ∃ z, B z ≠ 0 :=
    analytic_plane_mul_exists_ne_zero hg₂_ana (fun z => proj.analyticAt _ |>.comp (hY₁_ana z))
      ⟨z₂, by simpa [hz₂] using hp₂_nz⟩
      ⟨z₁, by simpa [hz₁] using hproj_nz⟩
  -- Pick θ₀ with t ↦ B (θ₀, t) not eventually zero near t = 0.
  obtain ⟨θ₀, hθ₀⟩ := analytic_plane_exists_vertical_ne_zero hB_ana hB_nz
  -- Establish A (θ₀, t) = liftRad ψ θ₀ t * B (θ₀, t) for 0 < |t| < 1.
  have heq_t : ∀ᶠ t in 𝓝[≠] (0 : ℝ), A (θ₀, t) = liftRad ψ θ₀ t * B (θ₀, t) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hne : (t : AddCircle (1 : ℝ)) ≠ 0 := by
      rcases lt_or_gt_of_ne ht.2 with hlt | hgt
      · exact addCircle_coe_ne_zero_of_Ioo_neg ht.1.1 hlt
      · exact addCircle_coe_ne_zero_of_Ioo hgt ht.1.2
    let p : PTorus := ⟨torusProj (θ₀, t), hne⟩
    let x : PPlane := ψ.symm p
    obtain ⟨φ, hφ_diff, hφ_lift, _⟩ := hψ x
    have h1 := hY₁_eq x φ hφ_lift hφ_diff
    have h2 := hY₂_eq x φ hφ_lift hφ_diff
    have hψx : (ψ x).1 = torusProj (θ₀, t) := by simp [x, p]
    rw [hψx] at h1 h2
    have hX2 : fderiv ℝ φ x.1 (X₂ x.1) = (1 + radSq x.1) • fderiv ℝ φ x.1 (X₁ x.1) := by
      simp [X₂, map_smul]
    rw [hX2] at h2
    have hvec : g₁ (torusProj (θ₀, t)) • Y₂ (torusProj (θ₀, t)) =
        (1 + radSq x.1) • (g₂ (torusProj (θ₀, t)) • Y₁ (torusProj (θ₀, t))) := by
      rw [← h2, ← h1]
      rw [smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    have hproj := congrArg proj hvec
    simp only [map_smul, smul_eq_mul] at hproj
    simp only [A, B, liftRad, hne, ↓reduceDIte]
    simpa [x, p, mul_assoc] using hproj
  have hR_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 1 ≤ liftRad ψ θ₀ t := by
    have hmem : Set.Ioo (-1 : ℝ) 1 \ {0} ∈ 𝓝[≠] (0 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) self_mem_nhdsWithin
    filter_upwards [hmem] with t ht
    have hne : (t : AddCircle (1 : ℝ)) ≠ 0 := by
      rcases lt_or_gt_of_ne ht.2 with hlt | hgt
      · exact addCircle_coe_ne_zero_of_Ioo_neg ht.1.1 hlt
      · exact addCircle_coe_ne_zero_of_Ioo hgt ht.1.2
    simp only [liftRad, hne, ↓reduceDIte]
    linarith [radSq_nonneg (ψ.symm ⟨torusProj (θ₀, t), hne⟩).1]
  exact analytic_quotient_contradiction
    ((hA_ana (θ₀, 0)).comp (analyticAt_const.prod analyticAt_id))
    ((hB_ana (θ₀, 0)).comp (analyticAt_const.prod analyticAt_id))
    hθ₀ heq_t hR_pos (two_ends_limits ψ θ₀)

end Disproof178077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178077.main) :=
  Disproof178077.disproof_main
