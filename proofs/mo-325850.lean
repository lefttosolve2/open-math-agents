import OMAStatements.S_mo_325850
import Mathlib

open OMA.S_mo_325850
open Set Filter Topology
open scoped RealInnerProductSpace

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma mo_affine (a : H) (b : ℝ) :
    IsConvexEReal (fun x => ((⟪a, x⟫ + b : ℝ) : EReal)) := by
  intro p hp q hq s t hs ht hst
  change ((⟪a, p.1⟫ + b : ℝ) : EReal) ≤ ↑p.2 at hp
  change ((⟪a, q.1⟫ + b : ℝ) : EReal) ≤ ↑q.2 at hq
  change ((⟪a, s • p.1 + t • q.1⟫ + b : ℝ) : EReal) ≤ ↑(s * p.2 + t * q.2)
  rw [EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [EReal.coe_le_coe_iff] at hp hq
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hp), mul_nonneg ht (sub_nonneg.mpr hq),
    congrArg (fun u : ℝ => u * b) hst]

lemma mo_affine_lsc (a : H) (b : ℝ) :
    LowerSemicontinuous (fun x => ((⟪a, x⟫ + b : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).add
    continuous_const)).lowerSemicontinuous

lemma mo_c_le (g : H → EReal) (x : H) : convEnv g x ≤ g x := by
  exact iSup_le fun f => iSup_le fun _ => iSup_le fun h => h x

lemma mo_l_le (g : H → EReal) (x : H) : lscConvEnv g x ≤ g x := by
  exact iSup_le fun f => iSup_le fun _ => iSup_le fun _ => iSup_le fun h => h x

lemma mo_c_ge {g f : H → EReal} (hc : IsConvexEReal f) (h : ∀ z, f z ≤ g z) (x : H) :
    f x ≤ convEnv g x := by
  unfold convEnv
  exact le_iSup_of_le f (le_iSup_of_le hc (le_iSup_of_le h le_rfl))

lemma mo_l_ge {g f : H → EReal} (hc : IsConvexEReal f) (hl : LowerSemicontinuous f)
    (h : ∀ z, f z ≤ g z) (x : H) : f x ≤ lscConvEnv g x := by
  unfold lscConvEnv
  exact le_iSup_of_le f (le_iSup_of_le hc (le_iSup_of_le hl (le_iSup_of_le h le_rfl)))

lemma mo_c_convex (g : H → EReal) : IsConvexEReal (convEnv g) := by
  intro p hp q hq s t hs ht hst
  change convEnv g p.1 ≤ ↑p.2 at hp
  change convEnv g q.1 ≤ ↑q.2 at hq
  change convEnv g _ ≤ ↑_
  refine iSup_le fun f => iSup_le fun hc => iSup_le fun h => ?_
  exact hc ((mo_c_ge hc h _).trans hp : f p.1 ≤ ↑p.2)
    ((mo_c_ge hc h _).trans hq : f q.1 ≤ ↑q.2) hs ht hst

lemma mo_l_convex (g : H → EReal) : IsConvexEReal (lscConvEnv g) := by
  intro p hp q hq s t hs ht hst
  change lscConvEnv g p.1 ≤ ↑p.2 at hp
  change lscConvEnv g q.1 ≤ ↑q.2 at hq
  change lscConvEnv g _ ≤ ↑_
  refine iSup_le fun f => iSup_le fun hc => iSup_le fun hl => iSup_le fun h => ?_
  exact hc ((mo_l_ge hc hl h _).trans hp : f p.1 ≤ ↑p.2)
    ((mo_l_ge hc hl h _).trans hq : f q.1 ≤ ↑q.2) hs ht hst

lemma mo_l_lsc (g : H → EReal) : LowerSemicontinuous (lscConvEnv g) :=
  lowerSemicontinuous_iSup fun f => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_iSup fun hl => lowerSemicontinuous_iSup fun _ => hl

lemma mo_l_c (g : H → EReal) (x : H) : lscConvEnv g x ≤ convEnv g x := by
  exact iSup_le fun f => iSup_le fun hc => iSup_le fun _ => iSup_le fun h => mo_c_ge hc h x

lemma mo_sub (s t : ℝ) (e : EReal) : (s : EReal) - e ≤ (t : EReal) ↔
    ((s - t : ℝ) : EReal) ≤ e := by
  induction e using EReal.rec with
  | bot => simp [EReal.sub_bot, ← EReal.coe_sub]
  | top => simp [EReal.sub_top]
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

lemma mo_conj_bound (g : H → EReal) (a : H) (b : ℝ) :
    fenchelConj g a ≤ ((-b : ℝ) : EReal) ↔
      ∀ z, ((⟪a, z⟫ + b : ℝ) : EReal) ≤ g z := by
  unfold fenchelConj
  rw [iSup_le_iff]
  simp only [mo_sub, sub_neg_eq_add]

lemma mo_conj_eq (g : H → EReal) (x : H) :
    fenchelConj (fenchelConj g) x = fenchelBiconj g x := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    generalize he : fenchelConj g a = e
    induction e using EReal.rec with
    | bot =>
      rw [EReal.sub_bot (EReal.coe_ne_bot _)]
      apply EReal.le_of_forall_lt_iff_le.mp
      intro r hr
      have hh := (mo_conj_bound g a (r - ⟪a, x⟫)).mp (he.trans_le bot_le)
      have hi : ((⟪a, x⟫ + (r - ⟪a, x⟫) : ℝ) : EReal) ≤ fenchelBiconj g x :=
        le_iSup_of_le a (le_iSup_of_le _ (le_iSup_of_le hh le_rfl))
      rw [show ⟪a, x⟫ + (r - ⟪a, x⟫) = r by ring] at hi
      exact False.elim ((not_lt_of_ge hi) hr)
    | top => simp [EReal.sub_top]
    | coe r =>
      have hh := (mo_conj_bound g a (-r)).mp (by simpa using he.le)
      rw [real_inner_comm a x, ← EReal.coe_sub, sub_eq_add_neg]
      exact le_iSup_of_le a (le_iSup_of_le (-r) (le_iSup_of_le hh le_rfl))
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun h => ?_
    have he := (mo_conj_bound g a b).mpr h
    apply le_iSup_of_le a
    rw [real_inner_comm x a]
    revert he
    generalize fenchelConj g a = e
    induction e using EReal.rec with
    | bot => simp [EReal.sub_bot]
    | top => simp
    | coe r =>
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      intro h'
      linarith
end

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma mo_separate {f : H → EReal} (hc : IsConvexEReal f) (hl : LowerSemicontinuous f)
    (a : H) (b : ℝ) (ha : ∀ z, ((⟪a, z⟫ + b : ℝ) : EReal) ≤ f z)
    (x : H) (r : ℝ) (hr : (r : EReal) < f x) :
    ∃ (y : H) (d : ℝ), r < ⟪y, x⟫ + d ∧
      ∀ z, ((⟪y, z⟫ + d : ℝ) : EReal) ≤ f z := by
  let S : Set (H × ℝ) := {p | f p.1 ≤ (p.2 : EReal)}
  have hclosed : IsClosed S :=
    (lowerSemicontinuous_iff_isClosed_epigraph.mp hl).preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  have hx : (x, r) ∉ S := not_le.mpr hr
  obtain ⟨L, u, hu, hL⟩ := geometric_hahn_banach_point_closed hc hclosed hx
  let v : H := (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inl ℝ H ℝ))
  let c : ℝ := L (0, 1)
  have he (z : H) (s : ℝ) : L (z, s) = ⟪v, z⟫ + c * s := by
    have h₁ : ⟪v, z⟫ = L (z, 0) := InnerProductSpace.toDual_symm_apply
    have h₂ : L (0, s) = s * c := by
      have hh : (0, s) = s • ((0, 1) : H × ℝ) := by simp
      rw [hh, map_smul]
      rfl
    rw [h₁, mul_comm c s, ← h₂, ← map_add]
    simp
  rw [he] at hu
  have hh (z : H) (s : ℝ) (hs : f z ≤ (s : EReal)) : u < ⟪v, z⟫ + c * s := by
    rw [← he]
    exact hL (z, s) hs
  by_cases hp : 0 < c
  · have hform (z : H) : ⟪(-(1 / c)) • v, z⟫ + u / c = (u - ⟪v, z⟫) / c := by
      rw [real_inner_smul_left]
      ring
    refine ⟨(-(1 / c)) • v, u / c, ?_, ?_⟩
    · rw [hform, lt_div_iff₀ hp]
      linarith
    · intro z
      apply EReal.le_of_forall_lt_iff_le.mp
      intro s hs
      rw [EReal.coe_le_coe_iff, hform, div_le_iff₀ hp]
      have := hh z s hs.le
      linarith
  · let D := u - ⟪v, x⟫ - c * r
    have hD : 0 < D := by dsimp [D]; linarith
    let k := (|r - (⟪a, x⟫ + b)| + 1) / D
    have hk : 0 ≤ k := div_nonneg (by positivity) hD.le
    have hkD : k * D = |r - (⟪a, x⟫ + b)| + 1 :=
      div_mul_cancel₀ _ hD.ne'
    have hform (z : H) : ⟪a - k • v, z⟫ + (b + k * (u - c * r)) =
        ⟪a, z⟫ + b + k * (u - c * r - ⟪v, z⟫) := by
      rw [inner_sub_left, real_inner_smul_left]
      ring
    refine ⟨a - k • v, b + k * (u - c * r), ?_, ?_⟩
    · rw [hform, show u - c * r - ⟪v, x⟫ = D by dsimp [D]; ring, hkD]
      linarith [le_abs_self (r - (⟪a, x⟫ + b))]
    · intro z
      apply EReal.le_of_forall_lt_iff_le.mp
      intro s hs
      have hzs : f z ≤ ((max r s : ℝ) : EReal) :=
        hs.le.trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _))
      have ht := hh z (max r s) hzs
      have ht' := mul_le_mul_of_nonpos_left (le_max_left r s) (le_of_not_gt hp)
      have hn : u - c * r - ⟪v, z⟫ ≤ 0 := by linarith
      have hb := EReal.coe_le_coe_iff.mp ((ha z).trans hs.le)
      rw [EReal.coe_le_coe_iff, hform]
      linarith [mul_nonpos_of_nonneg_of_nonpos hk hn]

lemma mo_b_eq (g : H → EReal) (a : H) (b : ℝ)
    (ha : ∀ z, ((⟪a, z⟫ + b : ℝ) : EReal) ≤ g z) (x : H) :
    fenchelBiconj g x = lscConvEnv g x := by
  apply le_antisymm
  · exact iSup_le fun y => iSup_le fun d => iSup_le fun h =>
      mo_l_ge (mo_affine y d) (mo_affine_lsc y d) h x
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro r hr
    by_contra! h
    obtain ⟨y, d, hy, hd⟩ := mo_separate (mo_l_convex g) (mo_l_lsc g) a b
      (fun z => mo_l_ge (mo_affine a b) (mo_affine_lsc a b) ha z) x r h
    have hg z := (hd z).trans (mo_l_le g z)
    have hle : ((⟪y, x⟫ + d : ℝ) : EReal) ≤ fenchelBiconj g x :=
      le_iSup_of_le y (le_iSup_of_le d (le_iSup_of_le hg le_rfl))
    exact (not_lt_of_ge hle) (hr.trans (EReal.coe_lt_coe_iff.mpr hy))
end

lemma mo_finite (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ha : ∀ x, ⟪a, x⟫ + b ≤ g x) :
    (∀ x, convEnv (fun z => (g z : EReal)) x ≠ ⊥ ∧
          convEnv (fun z => (g z : EReal)) x ≠ ⊤) ∧
    Continuous (fun x => (convEnv (fun z => (g z : EReal)) x).toReal) ∧
    (∀ x, fenchelConj (fenchelConj (fun z => (g z : EReal))) x =
          convEnv (fun z => (g z : EReal)) x) := by
  let G := fun z => (g z : EReal)
  have hA (z) : ((⟪a, z⟫ + b : ℝ) : EReal) ≤ G z := EReal.coe_le_coe_iff.mpr (ha z)
  have hfin (x) : convEnv G x ≠ ⊥ ∧ convEnv G x ≠ ⊤ := by
    constructor
    · exact ne_of_gt ((bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)).trans_le
        (mo_c_ge (mo_affine a b) hA x))
    · exact ne_of_lt ((mo_c_le G x).trans_lt (lt_top_iff_ne_top.mpr (EReal.coe_ne_top _)))
  have he (x) : ((convEnv G x).toReal : EReal) = convEnv G x :=
    EReal.coe_toReal (hfin x).2 (hfin x).1
  have hc : ConvexOn ℝ univ (fun x => (convEnv G x).toReal) := by
    apply convexOn_iff_convex_epigraph.mpr
    simpa only [IsConvexEReal, mem_univ, true_and, ← EReal.coe_le_coe_iff, he] using mo_c_convex G
  have ht : Continuous (fun x => (convEnv G x).toReal) :=
    continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  have hl : LowerSemicontinuous (convEnv G) := by
    have hh := (continuous_coe_real_ereal.comp ht).lowerSemicontinuous
    simpa only [Function.comp_def, he] using hh
  refine ⟨hfin, ht, fun x => ?_⟩
  rw [mo_conj_eq, mo_b_eq G a b hA]
  exact le_antisymm (mo_l_c G x) (mo_l_ge (mo_c_convex G) hl (mo_c_le G) x)

lemma mo_g1_epi (x t : ℝ) :
    g₁ x ≤ (t : EReal) ↔ 0 ≤ x ∧ 0 ≤ t ∧ (x = 0 → 1 ≤ t) := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [g₁, not_lt.mpr h.le, h.ne, not_le.mpr h]
  · subst x
    have hh : (1 : EReal) ≤ (t : EReal) ↔ (1 : ℝ) ≤ t := EReal.coe_le_coe_iff
    simp only [g₁, lt_irrefl, if_false, if_true, le_refl, true_and, true_implies, hh]
    exact ⟨fun h => ⟨by linarith, h⟩, And.right⟩
  · have hh : (0 : EReal) ≤ (t : EReal) ↔ (0 : ℝ) ≤ t := EReal.coe_le_coe_iff
    simp [g₁, h, h.le, h.ne', hh]

lemma mo_g1_conv : IsConvexEReal g₁ := by
  intro p hp q hq s t hs ht hst
  change g₁ p.1 ≤ (p.2 : EReal) at hp
  change g₁ q.1 ≤ (q.2 : EReal) at hq
  change g₁ (s * p.1 + t * q.1) ≤ ((s * p.2 + t * q.2 : ℝ) : EReal)
  rcases eq_or_lt_of_le hs with h | h
  · have ht' : t = 1 := by linarith
    simpa [← h, ht'] using hq
  rcases eq_or_lt_of_le ht with h' | h'
  · have hs' : s = 1 := by linarith
    simpa [← h', hs'] using hp
  obtain ⟨hp0, hp1, hp2⟩ := (mo_g1_epi _ _).mp hp
  obtain ⟨hq0, hq1, hq2⟩ := (mo_g1_epi _ _).mp hq
  rw [mo_g1_epi]
  refine ⟨by positivity, by positivity, fun he => ?_⟩
  have hpz : p.1 = 0 := by
    have hh : 0 ≤ t * q.1 := by positivity
    rcases eq_or_lt_of_le hp0 with hz | hz
    · exact hz.symm
    · have := mul_pos h hz
      linarith
  have hqz : q.1 = 0 := by
    have hh : 0 ≤ s * p.1 := by positivity
    rcases eq_or_lt_of_le hq0 with hz | hz
    · exact hz.symm
    · have := mul_pos h' hz
      linarith
  linarith [mul_le_mul_of_nonneg_left (hp2 hpz) hs,
    mul_le_mul_of_nonneg_left (hq2 hqz) ht, mul_one s, mul_one t]

lemma mo_g1_nonneg (x : ℝ) : 0 ≤ g₁ x := by
  unfold g₁
  split_ifs <;> simp

lemma mo_lsc_ray {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {p : ℝ → X} (hp : Continuous p)
    (h : ∀ t, 0 < t → f (p t) ≤ 0) : f (p 0) ≤ 0 := by
  let S := (f ∘ p) ⁻¹' Iic (0 : EReal)
  have hc : IsClosed S := lowerSemicontinuous_iff_isClosed_preimage.mp (hf.comp hp) 0
  have hsub : Ioi (0 : ℝ) ⊆ S := h
  have hz : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp [closure_Ioi]
  exact (closure_minimal hsub hc) hz

set_option maxHeartbeats 1500000 in
lemma mo_ex1 :
    convEnv g₁ = g₁ ∧ ¬ LowerSemicontinuous (convEnv g₁) ∧
      lscConvEnv g₁ 0 = 0 ∧ convEnv g₁ 0 = 1 ∧ lscConvEnv g₁ 0 < convEnv g₁ 0 := by
  have he : convEnv g₁ = g₁ := funext fun x =>
    le_antisymm (mo_c_le g₁ x) (mo_c_ge mo_g1_conv (fun _ => le_rfl) x)
  have h0 : g₁ 0 = 1 := by simp [g₁]
  have hp (t : ℝ) (ht : 0 < t) : g₁ t = 0 := by simp [g₁, ht]
  have hl : lscConvEnv g₁ 0 = 0 := by
    apply le_antisymm
    · exact mo_lsc_ray (p := (id : ℝ → ℝ)) (mo_l_lsc g₁) continuous_id
        (fun t ht => (mo_l_le g₁ t).trans (hp t ht).le)
    · simpa only [inner_zero_left, zero_add, EReal.coe_zero] using
        mo_l_ge (mo_affine (0 : ℝ) 0) (mo_affine_lsc (0 : ℝ) 0)
          (fun z => by simpa using mo_g1_nonneg z) 0
  refine ⟨he, ?_, hl, by rw [he, h0], ?_⟩
  · rw [he]
    intro h
    have hh := mo_lsc_ray (p := (id : ℝ → ℝ)) h continuous_id (fun t ht => (hp t ht).le)
    change g₁ 0 ≤ 0 at hh
    exact (not_le_of_gt (show (0 : EReal) < 1 from zero_lt_one)) (h0 ▸ hh)
  · rw [he, hl, h0]
    exact zero_lt_one

abbrev MoPlane := EuclideanSpace ℝ (Fin 2)

lemma mo_plane_coord (i : Fin 2) : Continuous (fun p : MoPlane => p i) :=
  PiLp.continuous_apply 2 _ i

lemma mo_branch_eq (p : MoPlane) :
    p ∈ hyperbolaBranches ↔ |p 0| * p 1 = 1 := by
  change (0 < p 0 ∧ p 0 * p 1 = 1) ∨ (p 0 < 0 ∧ (-p 0) * p 1 = 1) ↔ _
  rcases lt_trichotomy (p 0) 0 with h | h | h
  · simp [h, not_lt.mpr h.le, abs_of_neg h]
  · simp [h]
  · simp [h, not_lt.mpr h.le, abs_of_pos h]

lemma mo_g2_lsc : LowerSemicontinuous g₂ := by
  classical
  have hb : IsClosed hyperbolaBranches := by
    have he : hyperbolaBranches = {p : MoPlane | |p 0| * p 1 = 1} :=
      Set.ext mo_branch_eq
    rw [he]
    exact isClosed_eq ((mo_plane_coord 0).abs.mul (mo_plane_coord 1)) continuous_const
  have hzero : (0 : MoPlane) ∉ hyperbolaBranches := by simp [mo_branch_eq]
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro e
  by_cases h0 : 0 ≤ e
  · by_cases h1 : 1 ≤ e
    · by_cases ht : e = ⊤
      · subst e
        simpa using (isClosed_univ : IsClosed (univ : Set MoPlane))
      · have he : g₂ ⁻¹' Iic e = hyperbolaBranches ∪ {0} := by
          ext p
          simp only [mem_preimage, mem_Iic, mem_union, mem_singleton_iff, g₂]
          split_ifs <;> simp_all
        rw [he]
        exact hb.union isClosed_singleton
    · have he : g₂ ⁻¹' Iic e = hyperbolaBranches := by
        ext p
        simp only [mem_preimage, mem_Iic, g₂]
        have ht : e ≠ ⊤ := fun he => h1 (he ▸ le_top)
        split_ifs <;> simp_all
      exact he ▸ hb
  · have he : g₂ ⁻¹' Iic e = ∅ := by
      ext p
      simp only [mem_preimage, mem_Iic, g₂, mem_empty_iff_false]
      have h1 : ¬ (1 : EReal) ≤ e := fun h => h0 (zero_le_one.trans h)
      have ht : e ≠ ⊤ := fun he => h0 (he ▸ le_top)
      split_ifs <;> simp_all
    rw [he]
    exact isClosed_empty

lemma mo_branch_pos {p : MoPlane} (hp : p ∈ hyperbolaBranches) : 0 < p 1 := by
  rw [mo_branch_eq] at hp
  by_contra! h
  have := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg (p 0)) h
  linarith

lemma mo_g2_axis_minorant : ∀ p : MoPlane, g₁ (p 1) ≤ g₂ p := by
  classical
  intro p
  unfold g₂
  split_ifs with h h'
  · simp [g₁, mo_branch_pos h]
  · subst p
    simp [g₁]
  · exact le_top

lemma mo_g2_axis_conv : IsConvexEReal (fun p : MoPlane => g₁ (p 1)) := by
  intro p hp q hq s t hs ht hst
  change g₁ (s * p.1 1 + t * q.1 1) ≤ ((s * p.2 + t * q.2 : ℝ) : EReal)
  exact mo_g1_conv (x := (p.1 1, p.2)) (y := (q.1 1, q.2)) hp hq hs ht hst

lemma mo_g2_nonneg (p : MoPlane) : 0 ≤ g₂ p :=
  (mo_g1_nonneg (p 1)).trans (mo_g2_axis_minorant p)

lemma mo_g2_conv_zero : convEnv g₂ 0 = 1 := by
  apply le_antisymm
  · have h : (0 : MoPlane) ∉ hyperbolaBranches := by simp [mo_branch_eq]
    simpa [g₂, h] using mo_c_le g₂ 0
  · simpa [g₁] using mo_c_ge mo_g2_axis_conv mo_g2_axis_minorant 0

lemma mo_g2_mid (t : ℝ) (ht : 0 < t) :
    convEnv g₂ (WithLp.toLp 2 ![0, t]) = 0 := by
  classical
  let p : MoPlane := WithLp.toLp 2 ![1 / t, t]
  let q : MoPlane := WithLp.toLp 2 ![-(1 / t), t]
  have hp : p ∈ hyperbolaBranches := by
    rw [mo_branch_eq]
    change |1 / t| * t = 1
    rw [abs_of_pos (one_div_pos.mpr ht), one_div, inv_mul_cancel₀ ht.ne']
  have hq : q ∈ hyperbolaBranches := by
    rw [mo_branch_eq]
    change |-(1 / t)| * t = 1
    rw [abs_neg, abs_of_pos (one_div_pos.mpr ht), one_div, inv_mul_cancel₀ ht.ne']
  have he : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = WithLp.toLp 2 ![0, t] := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i
    · change (1 / 2 : ℝ) * (1 / t) + (1 / 2 : ℝ) * (-(1 / t)) = 0
      ring
    · change (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * t = t
      ring
  have hpc : convEnv g₂ p ≤ ((0 : ℝ) : EReal) := by
    simpa [g₂, hp] using mo_c_le g₂ p
  have hqc : convEnv g₂ q ≤ ((0 : ℝ) : EReal) := by
    simpa [g₂, hq] using mo_c_le g₂ q
  have hh := mo_c_convex g₂ (x := (p, 0)) (y := (q, 0)) hpc hqc
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  change convEnv g₂ ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) ≤
    (((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0 : ℝ) : EReal) at hh
  rw [he] at hh
  apply le_antisymm (by simpa using hh)
  simpa only [inner_zero_left, zero_add, EReal.coe_zero] using
    mo_c_ge (mo_affine (0 : MoPlane) 0)
      (fun z => by simpa using mo_g2_nonneg z) (WithLp.toLp 2 ![0, t])

lemma mo_g2_ray : Continuous (fun t : ℝ => (WithLp.toLp 2 ![0, t] : MoPlane)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

lemma mo_ex2 :
    LowerSemicontinuous g₂ ∧
      (∀ y : ℝ, 0 < y → convEnv g₂ (WithLp.toLp 2 ![0, y]) = 0) ∧
      convEnv g₂ 0 = 1 ∧ ¬ LowerSemicontinuous (convEnv g₂) ∧
      lscConvEnv g₂ 0 = 0 ∧ lscConvEnv g₂ 0 < convEnv g₂ 0 := by
  have hz : (WithLp.toLp 2 ![(0 : ℝ), 0] : MoPlane) = 0 := by
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i <;> rfl
  have hl : lscConvEnv g₂ 0 = 0 := by
    apply le_antisymm
    · have hh := mo_lsc_ray (mo_l_lsc g₂) mo_g2_ray
        (fun t ht => (mo_l_c g₂ _).trans (mo_g2_mid t ht).le)
      simpa only [hz] using hh
    · simpa only [inner_zero_left, zero_add, EReal.coe_zero] using
        mo_l_ge (mo_affine (0 : MoPlane) 0) (mo_affine_lsc (0 : MoPlane) 0)
          (fun z => by simpa using mo_g2_nonneg z) 0
  refine ⟨mo_g2_lsc, mo_g2_mid, mo_g2_conv_zero, ?_, hl, ?_⟩
  · intro h
    have hh := mo_lsc_ray h mo_g2_ray (fun t ht => (mo_g2_mid t ht).le)
    exact (not_le_of_gt (show (0 : EReal) < 1 from zero_lt_one))
      (by simpa only [hz, mo_g2_conv_zero] using hh)
  · rw [hl, mo_g2_conv_zero]
    exact zero_lt_one

theorem OMA.solution : type_of% @OMA.S_mo_325850.main := by
  refine ⟨?_, ?_, mo_ex1, mo_ex2⟩
  · intro H _ _ _ g h
    obtain ⟨a, b, ha⟩ := h
    refine ⟨mo_l_convex g, mo_l_lsc g, mo_l_le g, ?_, mo_b_eq g a b ha⟩
    intro x
    rw [mo_conj_eq, mo_b_eq g a b ha]
  · intro n g h
    obtain ⟨a, b, ha⟩ := h
    exact mo_finite n g a b ha
