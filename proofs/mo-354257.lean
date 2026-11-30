import OMAStatements.S_mo_354257

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace Mo354257

open OMA.S_mo_354257

noncomputable def coordinate : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

def domain : Set (Fin 1 → ℝ) := coordinate ⁻¹' Ioo (-1) 2

lemma domain_smooth : IsSmoothBoundedDomain domain := by
  have hopen : IsOpen domain := isOpen_Ioo.preimage coordinate.continuous
  have hbdd : Bornology.IsBounded domain := by
    have hc : IsCompact (coordinate ⁻¹' Icc (-1) 2) :=
      coordinate.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
    exact hc.isBounded.subset (preimage_mono Ioo_subset_Icc_self)
  have hconn : IsConnected domain := by
    change IsConnected (coordinate.toHomeomorph ⁻¹' Ioo (-1) 2)
    rw [← coordinate.toHomeomorph.image_symm]
    exact (isConnected_Ioo (by norm_num : (-1 : ℝ) < 2)).image _
      coordinate.symm.continuous.continuousOn
  let Φ (x : Fin 1 → ℝ) := (coordinate x + 1) * (coordinate x - 2)
  have hcoord : ContDiff ℝ (⊤ : ℕ∞) (coordinate : (Fin 1 → ℝ) → ℝ) :=
    coordinate.contDiff
  refine ⟨hopen, hbdd, hconn, Φ, (hcoord.add contDiff_const).mul
    (hcoord.sub contDiff_const), ?_, ?_⟩
  · ext x
    change (-1 < coordinate x ∧ coordinate x < 2) ↔ Φ x < 0
    dsimp [Φ]
    constructor
    · intro hx
      exact mul_neg_of_pos_of_neg (by linarith [hx.1]) (by linarith [hx.2])
    · intro hx
      rcases mul_neg_iff.mp hx with h | h
      · exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · linarith [h.1, h.2]
  · intro x hx hderiv
    have hd : HasFDerivAt Φ
        ((coordinate x + 1) • coordinate.toContinuousLinearMap +
          (coordinate x - 2) • coordinate.toContinuousLinearMap) x := by
      exact (coordinate.toContinuousLinearMap.hasFDerivAt.add_const 1).mul
        (coordinate.toContinuousLinearMap.hasFDerivAt.sub_const 2)
    have hz := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ => L (coordinate.symm 1))
      (hd.fderiv.symm.trans hderiv)
    change ((coordinate x + 1) * (coordinate x - 2)) = 0 at hx
    simp at hz
    rcases mul_eq_zero.mp hx with h | h <;> linarith

lemma norm_sub_self_tendsto {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    (f : X → F) (μ : Measure X) :
    Tendsto (fun _ : ℕ => eLpNorm (f - f) 2 μ) atTop (𝓝 0) := by
  simpa only [sub_self, eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

lemma compact_test {v : (Fin 1 → ℝ) → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ domain) :
    InH1Zero domain v (fderiv ℝ v) := by
  have hd : Continuous (fderiv ℝ v) := hv.continuous_fderiv (by simp)
  exact ⟨hv.continuous.aestronglyMeasurable, hd.aestronglyMeasurable,
    fun _ => v, fun _ => ⟨hv, hc, hs⟩,
    norm_sub_self_tendsto v _, norm_sub_self_tendsto (fderiv ℝ v) _⟩

-- Scale both the function and its derivative by the same positive scalar.
lemma small_scalars {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (v : ℕ → α → E) (w : ℕ → α → F)
    (hv : ∀ n, eLpNorm (v n) 2 μ < ∞) (hw : ∀ n, eLpNorm (w n) 2 μ < ∞) :
    ∃ c : ℕ → ℝ, (∀ n, 0 < c n) ∧
      Tendsto (fun n => eLpNorm (c n • v n) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (c n • w n) 2 μ) atTop (𝓝 0) := by
  let ε (n : ℕ) : ℝ := 1 / (1 + (n : ℝ))
  have hε : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    have ht : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε, add_comm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    change Tendsto (ENNReal.ofReal ∘ ε) atTop (𝓝 0)
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  let C (n : ℕ) : ℝ :=
    1 + (eLpNorm (v n) 2 μ).toReal + (eLpNorm (w n) 2 μ).toReal
  let c (n : ℕ) : ℝ := ε n / C n
  have hC (n : ℕ) : 0 < C n := by
    dsimp [C]
    positivity
  have hc (n : ℕ) : 0 < c n := by
    dsimp [c, ε]
    positivity
  have hprod (n : ℕ) (A : ℝ≥0∞) (hA : A < ∞) (hAC : A.toReal ≤ C n) :
      ‖c n‖ₑ * A ≤ ENNReal.ofReal (ε n) := by
    rw [Real.enorm_eq_ofReal (hc n).le, ← ENNReal.ofReal_toReal hA.ne,
      ← ENNReal.ofReal_mul (hc n).le]
    apply ENNReal.ofReal_le_ofReal
    calc
      c n * A.toReal ≤ c n * C n := mul_le_mul_of_nonneg_left hAC (hc n).le
      _ = ε n := div_mul_cancel₀ _ (hC n).ne'
  refine ⟨c, hc,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) ?_,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) ?_⟩
  · intro n
    dsimp only
    rw [eLpNorm_const_smul]
    apply hprod n _ (hv n)
    dsimp [C]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (w n) 2 μ)]
  · intro n
    dsimp only
    rw [eLpNorm_const_smul]
    apply hprod n _ (hw n)
    dsimp [C]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (v n) 2 μ)]

def cell (D : ℝ) (j : ℕ) : Set ℝ :=
  Ioo ((j : ℝ) / D) (((j : ℝ) + 1) / D)

lemma cell_disjoint {D : ℝ} (hD : 0 < D) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell D i) (cell D j) := by
  have aux : ∀ a b : ℕ, a < b → Disjoint (cell D a) (cell D b) := by
    intro a b hab
    have hcast : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (not_lt_of_ge ((div_le_div_iff_of_pos_right hD).2 hcast))
      (hy.1.trans hx.2)
  rcases lt_or_gt_of_ne h with h | h
  · exact aux _ _ h
  · exact (aux _ _ h).symm

lemma cell_union_volume {ι : Type*} [Fintype ι] {D : ℝ} (hD : 0 < D)
    {f : ι → ℕ} (hf : Function.Injective f) :
    volume (⋃ i, cell D (f i)) = ENNReal.ofReal ((Fintype.card ι : ℝ) / D) := by
  classical
  rw [measure_iUnion (fun i j hij => cell_disjoint hD (fun h => hij (hf h)))
    (fun _ => measurableSet_Ioo)]
  have hlen (j : ℕ) : ((j : ℝ) + 1) / D - (j : ℝ) / D = 1 / D := by
    rw [← sub_div, add_sub_cancel_left]
  simp only [cell, Real.volume_Ioo, hlen, tsum_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def stripes (a : ℕ) : Set ℝ :=
  ⋃ i : Fin a, cell (2 * (a : ℝ)) (2 * (i : ℕ))

lemma stripes_open (a : ℕ) : IsOpen (stripes a) :=
  isOpen_iUnion fun _ => isOpen_Ioo

lemma stripes_subset (a : ℕ) : stripes a ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have ha : 0 < (a : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  have hi' : (i : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast i.isLt
  refine ⟨(div_nonneg (Nat.cast_nonneg _) (by positivity)).trans hi.1.le, hi.2.le.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith

-- Select the odd fine-grid cells in each even coarse-grid cell.
lemma stripe_sep (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal (1 / 4) ≤ volume (stripes a \ stripes (2 * a * b)) := by
  let D : ℝ := 2 * ((2 * a * b : ℕ) : ℝ)
  let f (ij : Fin a × Fin b) : ℕ := 2 * (2 * (ij.1 : ℕ) * b + (ij.2 : ℕ)) + 1
  have hD : 0 < D := by
    dsimp [D]
    positivity
  have hf : Function.Injective f := by
    intro ⟨i,j⟩ ⟨k,l⟩ h
    change 2 * (2 * (i : ℕ) * b + (j : ℕ)) + 1 =
      2 * (2 * (k : ℕ) * b + (l : ℕ)) + 1 at h
    have h' : (2 * (i : ℕ)) * b + (j : ℕ) = (2 * (k : ℕ)) * b + (l : ℕ) := by omega
    have hmod := congrArg (fun x : ℕ => x % b) h'
    change ((2 * (i : ℕ)) * b + (j : ℕ)) % b =
      ((2 * (k : ℕ)) * b + (l : ℕ)) % b at hmod
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at hmod
    have hik : (i : ℕ) = (k : ℕ) := by
      have hmul : 2 * (i : ℕ) * b = 2 * (k : ℕ) * b := by omega
      have hh := Nat.eq_of_mul_eq_mul_right hb hmul
      omega
    exact Prod.ext (Fin.ext hik) (Fin.ext hmod)
  have hsub : (⋃ ij, cell D (f ij)) ⊆ stripes a \ stripes (2 * a * b) := by
    intro x hx
    obtain ⟨⟨i,j⟩, hx⟩ := Set.mem_iUnion.mp hx
    refine ⟨Set.mem_iUnion.mpr ⟨i, ?_⟩, ?_⟩
    · have haR : 0 < (a : ℝ) := by exact_mod_cast ha
      have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
      have hj : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast j.isLt
      have hrewrite : D = (2 * (b : ℝ)) * (2 * (a : ℝ)) := by
        dsimp [D]
        push_cast
        ring
      rw [cell, Set.mem_Ioo] at hx ⊢
      push_cast at hx ⊢
      obtain ⟨hxL, hxU⟩ := hx
      rw [hrewrite, ← div_div] at hxL hxU
      refine ⟨lt_of_le_of_lt ((div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (a : ℝ))).2 ?_) hxL,
        lt_of_lt_of_le hxU ((div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (a : ℝ))).2 ?_)⟩
      · rw [le_div_iff₀ (by positivity)]
        dsimp [f]
        push_cast
        nlinarith [show 0 ≤ (j : ℝ) by positivity]
      · rw [div_le_iff₀ (by positivity)]
        dsimp [f]
        push_cast
        nlinarith
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      have hne : f (i,j) ≠ 2 * (k : ℕ) := by
        dsimp [f]
        omega
      exact (Set.disjoint_left.mp (cell_disjoint hD hne)) hx hk
  have hvol := cell_union_volume hD hf
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hvol
  have heq : ((a * b : ℕ) : ℝ) / D = 1 / 4 := by
    dsimp [D]
    push_cast
    have haR : 0 < (a : ℝ) := by exact_mod_cast ha
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
    field_simp
    ring
  rw [heq] at hvol
  exact hvol ▸ measure_mono hsub

lemma dyadic_sep {n m : ℕ} (hnm : n < m) :
    ENNReal.ofReal (1 / 4) ≤ volume (stripes (2 ^ n) \ stripes (2 ^ m)) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = n + 1 + r := ⟨m - n - 1, by omega⟩
  rw [pow_add, pow_succ, mul_comm (2 ^ n) 2]
  exact stripe_sep _ _ (by positivity) (by positivity)

end Mo354257

open Mo354257 OMA.S_mo_354257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354257.main) := by
  classical
  intro h
  let A (n : ℕ) : Set (Fin 1 → ℝ) := coordinate ⁻¹' stripes (2 ^ n)
  let K : Set (Fin 1 → ℝ) := coordinate ⁻¹' Icc 0 1
  have hA (n : ℕ) : IsOpen (A n) := (stripes_open _).preimage coordinate.continuous
  have hAK (n : ℕ) : A n ⊆ K := preimage_mono (stripes_subset _)
  have hK : IsCompact K := coordinate.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hKsub : K ⊆ domain := by
    intro x hx
    change (0 ≤ coordinate x ∧ coordinate x ≤ 1) at hx
    change -1 < coordinate x ∧ coordinate x < 2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  choose v hvSupp hvDiff hvRange using
    fun n => (hA n).exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hvT (n : ℕ) : tsupport (v n) ⊆ K := by
    rw [tsupport, hvSupp n]
    exact closure_minimal (hAK n) hK.isClosed
  have hvC (n : ℕ) : HasCompactSupport (v n) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hvT n)
  have hvD (n : ℕ) : Continuous (fderiv ℝ (v n)) := (hvDiff n).continuous_fderiv (by simp)
  let μ : Measure (Fin 1 → ℝ) := volume.restrict domain
  have hvlp (n : ℕ) : MemLp (v n) 2 μ :=
    (hvDiff n).continuous.memLp_of_hasCompactSupport (hvC n)
  have hdlp (n : ℕ) : MemLp (fderiv ℝ (v n)) 2 μ :=
    (hvD n).memLp_of_hasCompactSupport ((hvC n).fderiv ℝ)
  obtain ⟨c, hc, hval, hder⟩ :=
    small_scalars v (fun n => fderiv ℝ (v n)) (fun n => (hvlp n).2) (fun n => (hdlp n).2)
  let u (n : ℕ) : (Fin 1 → ℝ) → ℝ := c n • v n
  have huSupp (n : ℕ) : Function.support (u n) = A n := by
    rw [← hvSupp n]
    ext x
    change c n * v n x ≠ 0 ↔ v n x ≠ 0
    simp [(hc n).ne']
  have huDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (u n) := (hvDiff n).const_smul (c n)
  have hH : TendstoH1Zero domain u (fun n => fderiv ℝ (u n)) 0 0 := by
    refine ⟨fun n => compact_test (huDiff n) ?_ ?_, ?_, ?_, ?_⟩
    · change IsCompact (closure (Function.support (u n)))
      rw [huSupp n, ← hvSupp n]
      exact hvC n
    · change closure (Function.support (u n)) ⊆ domain
      rw [huSupp n, ← hvSupp n]
      exact (hvT n).trans hKsub
    · have hz := compact_test (v := (0 : (Fin 1 → ℝ) → ℝ))
          (by exact contDiff_const) (by simp [HasCompactSupport, tsupport]) (by simp [tsupport])
      simpa only [fderiv_zero] using hz
    · simpa only [Pi.zero_apply, sub_zero] using hval
    · simpa only [Pi.zero_apply, sub_zero, u, fderiv_const_smul_field] using hder
  obtain ⟨p, hp, g, φ, hφ, hg, hlim⟩ :=
    h 1 (le_refl 1) domain domain_smooth u (fun n => fderiv ℝ (u n)) 0 0 hH
  let z (n : ℕ) : (Fin 1 → ℝ) → ℝ := zeroIndicator (u n)
  have hzmeas (n : ℕ) : AEStronglyMeasurable (z n) μ := by
    have hzero : MeasurableSet {x | u n x = 0} :=
      (isClosed_eq (huDiff n).continuous continuous_const).measurableSet
    have hz : z n = {x | u n x = 0}.indicator (fun _ => (1 : ℝ)) := by
      ext x
      simp [z, zeroIndicator, Set.indicator]
    rw [hz]
    exact (measurable_const.indicator hzero).aestronglyMeasurable
  have hm : TendstoInMeasure μ (fun k => z (φ k)) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm
      (ENNReal.ofReal_ne_zero_iff.mpr (zero_lt_one.trans_le hp))
      (fun k => hzmeas (φ k)) hg hlim
  let B (k : ℕ) := {x | (1 / 2 : ℝ) ≤ dist (z (φ k) x) (g x)}
  have hb : Tendsto (fun k => μ (B k)) atTop (𝓝 0) :=
    (tendstoInMeasure_iff_dist.mp hm) (1 / 2) (by norm_num)
  have hquarter : ∀ᶠ k in atTop, μ (B k) < ENNReal.ofReal (1 / 8) :=
    hb.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hquarter
  let n := φ N
  let m := φ (N + 1)
  let S := A n \ A m
  have hsmeas : MeasurableSet S := (hA n).measurableSet.diff (hA m).measurableSet
  have hsdom : S ⊆ domain := (sdiff_subset (s := A n) (t := A m)).trans ((hAK n).trans hKsub)
  have hsvol : ENNReal.ofReal (1 / 4) ≤ μ S := by
    have hcvol : MeasurePreserving coordinate volume volume :=
      volume_preserving_funUnique (Fin 1) ℝ
    change _ ≤ volume.restrict domain S
    rw [Measure.restrict_apply hsmeas, inter_eq_left.mpr hsdom]
    change _ ≤ volume (coordinate ⁻¹' (stripes (2 ^ n) \ stripes (2 ^ m)))
    rw [hcvol.measure_preimage ((stripes_open _).measurableSet.diff
      (stripes_open _).measurableSet).nullMeasurableSet]
    exact dyadic_sep (hφ (Nat.lt_succ_self N))
  -- On S the two indicators are 0 and 1, so one is at least 1/2 from g.
  have hSB : S ⊆ B N ∪ B (N + 1) := by
    intro x hx
    by_contra hout
    have hlt₁ : dist (z n x) (g x) < 1 / 2 := lt_of_not_ge (fun hx => hout (Or.inl hx))
    have hlt₂ : dist (z m x) (g x) < 1 / 2 := lt_of_not_ge (fun hx => hout (Or.inr hx))
    have hzero : z n x = 0 := by
      have hn := hx.1
      rw [← huSupp n] at hn
      exact if_neg hn
    have hone : z m x = 1 := by
      have hm := hx.2
      rw [← huSupp m] at hm
      exact if_pos (by simpa [Function.mem_support] using hm)
    have hdist : dist (z n x) (z m x) = 1 := by
      rw [hzero, hone]
      norm_num [Real.dist_eq]
    linarith [dist_triangle_right (z n x) (z m x) (g x)]
  have hsmall := ENNReal.add_lt_add (hN N (le_refl _)) (hN (N + 1) (Nat.le_succ _))
  have hsum : ENNReal.ofReal (1 / 8) + ENNReal.ofReal (1 / 8) = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hsum] at hsmall
  exact (not_lt_of_ge hsvol) ((measure_mono hSB).trans_lt (measure_union_le _ _ |>.trans_lt hsmall))
