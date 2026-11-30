import OMAStatements.S_mo_203958

/-!
# The statement is false: integer-valued functions in `L¹[0,1)`

Let `B = L¹[0,1)` and let `H` be the subgroup of almost everywhere integer-valued functions.

* The constant `1` lies in `H`, but the constant `1/2` is at distance at least `1/2` from `H`, so
  the closure of `H` is not stable under scalar multiplication.
* Let `σ` be a continuous functional with `σ h ≠ 0` for some `h ∈ H`. Cutting `[0,1)` into halves
  again and again gives intervals `I` of length `2^-k` with `σ (h 1_I) ≠ 0`, and `h 1_I ∈ H`. As
  `‖h 1_I‖ → 0` uniformly in the position of `I`, the subgroup `σ(H)` of `ℝ` contains nonzero
  elements of arbitrarily small absolute value, so it is not cyclic and therefore dense.
-/

open MeasureTheory Set

namespace MO203958

/-- Lebesgue measure on `[0, 1)`. -/
noncomputable abbrev μ : Measure ℝ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)

/-- The space `L¹[0,1)`. -/
abbrev B : Type := Lp ℝ 1 μ

/-- The almost everywhere integer-valued functions. -/
noncomputable def H : AddSubgroup B where
  carrier := {f | ∀ᵐ x ∂μ, ∃ k : ℤ, f x = k}
  zero_mem' := by
    show ∀ᵐ x ∂μ, ∃ k : ℤ, (0 : B) x = k
    filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
    exact ⟨0, by rw [hx]; simp⟩
  add_mem' := by
    intro f g hf hg
    show ∀ᵐ x ∂μ, ∃ k : ℤ, (f + g) x = k
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hfx hgx hx
    obtain ⟨a, ha⟩ := hfx
    obtain ⟨b, hb⟩ := hgx
    exact ⟨a + b, by rw [hx, Pi.add_apply, ha, hb]; push_cast; ring⟩
  neg_mem' := by
    intro f hf
    show ∀ᵐ x ∂μ, ∃ k : ℤ, (-f) x = k
    filter_upwards [hf, Lp.coeFn_neg f] with x hfx hx
    obtain ⟨a, ha⟩ := hfx
    exact ⟨-a, by rw [hx, Pi.neg_apply, ha]; push_cast; ring⟩

theorem mem_H (f : B) : f ∈ H ↔ ∀ᵐ x ∂μ, ∃ k : ℤ, f x = k := Iff.rfl

/-- The function `h · 1_[a,b)` as an element of `L¹`. -/
noncomputable def indI (a b : ℝ) (h : B) : B :=
  ((Lp.memLp h).indicator (measurableSet_Ico (a := a) (b := b))).toLp ((Ico a b).indicator h)

theorem indI_ae (a b : ℝ) (h : B) : indI a b h =ᵐ[μ] (Ico a b).indicator h :=
  MemLp.coeFn_toLp _

theorem indI_mem (a b : ℝ) (h : B) (hh : h ∈ H) : indI a b h ∈ H := by
  rw [mem_H] at hh ⊢
  filter_upwards [indI_ae a b h, hh] with x hx hhx
  obtain ⟨k, hk⟩ := hhx
  by_cases hxE : x ∈ Ico a b
  · exact ⟨k, by rw [hx, Set.indicator_of_mem hxE, hk]⟩
  · exact ⟨0, by rw [hx, Set.indicator_of_notMem hxE]; simp⟩

theorem indI_split (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) (h : B) :
    indI a c h = indI a b h + indI b c h := by
  apply Lp.ext
  filter_upwards [indI_ae a c h, indI_ae a b h, indI_ae b c h,
    Lp.coeFn_add (indI a b h) (indI b c h)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  by_cases hx : x < b
  · by_cases hxa : a ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Ico a c from ⟨hxa, lt_of_lt_of_le hx hbc⟩),
        Set.indicator_of_mem (show x ∈ Ico a b from ⟨hxa, hx⟩),
        Set.indicator_of_notMem (show x ∉ Ico b c from fun hm => absurd hm.1 (not_le.mpr hx)),
        add_zero]
    · rw [Set.indicator_of_notMem (show x ∉ Ico a c from fun hm => hxa hm.1),
        Set.indicator_of_notMem (show x ∉ Ico a b from fun hm => hxa hm.1),
        Set.indicator_of_notMem (show x ∉ Ico b c from fun hm => absurd hm.1 (not_le.mpr hx)),
        add_zero]
  · have hbx : b ≤ x := not_lt.mp hx
    by_cases hxc : x < c
    · rw [Set.indicator_of_mem (show x ∈ Ico a c from ⟨hab.trans hbx, hxc⟩),
        Set.indicator_of_notMem (show x ∉ Ico a b from fun hm => hx hm.2),
        Set.indicator_of_mem (show x ∈ Ico b c from ⟨hbx, hxc⟩), zero_add]
    · rw [Set.indicator_of_notMem (show x ∉ Ico a c from fun hm => hxc hm.2),
        Set.indicator_of_notMem (show x ∉ Ico a b from fun hm => hx hm.2),
        Set.indicator_of_notMem (show x ∉ Ico b c from fun hm => hxc hm.2), add_zero]

theorem indI_unit (h : B) : indI 0 1 h = h := by
  apply Lp.ext
  filter_upwards [indI_ae 0 1 h, ae_restrict_mem (measurableSet_Ico (a := (0 : ℝ)) (b := 1))]
    with x h1 hx
  rw [h1, Set.indicator_of_mem hx]

theorem norm_indI (a b : ℝ) (h : B) :
    ‖indI a b h‖ = (∫⁻ x in Ico a b, ‖h x‖ₑ ∂μ).toReal := by
  unfold indI
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm]
  congr 1
  have e1 : ∫⁻ x, ‖(Ico a b).indicator (⇑h) x‖ₑ ∂μ
      = ∫⁻ x, (Ico a b).indicator (fun x => ‖h x‖ₑ) x ∂μ := by
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Ico a b
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, enorm_zero]
  exact e1.trans (lintegral_indicator (μ := μ) measurableSet_Ico (fun x => ‖h x‖ₑ))

/-- Short intervals carry little of `σ`. -/
theorem small (σ : B →L[ℝ] ℝ) (h : B) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, b - a ≤ δ → |σ (indI a b h)| < ε := by
  have hfin : ∫⁻ x, ‖h x‖ₑ ∂μ ≠ ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact (Lp.memLp h).2.ne
  have hη : 0 < ε / (‖σ‖ + 1) := div_pos hε (by positivity)
  obtain ⟨δ', hδ'pos, hδ'⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfin
    (ε := ENNReal.ofReal (ε / (‖σ‖ + 1))) (by simpa using hη)
  obtain ⟨r, hr0, hrδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ'pos
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  refine ⟨r, hr0', ?_⟩
  intro a b hab
  have hmeas : μ (Ico a b) < δ' := by
    calc μ (Ico a b) ≤ volume (Ico a b) := Measure.restrict_apply_le _ _
      _ = ENNReal.ofReal (b - a) := Real.volume_Ico
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hab
      _ = (r : ENNReal) := ENNReal.ofReal_coe_nnreal
      _ < δ' := hrδ
  have hint := hδ' (Ico a b) hmeas
  have hnorm : ‖indI a b h‖ < ε / (‖σ‖ + 1) := by
    rw [norm_indI]
    exact ENNReal.toReal_lt_of_lt_ofReal hint
  have h1 : |σ (indI a b h)| ≤ ‖σ‖ * ‖indI a b h‖ := by
    rw [← Real.norm_eq_abs]
    exact σ.le_opNorm _
  have h2 : ‖σ‖ * ‖indI a b h‖ ≤ ‖σ‖ * (ε / (‖σ‖ + 1)) :=
    mul_le_mul_of_nonneg_left hnorm.le (norm_nonneg σ)
  have h3 : ‖σ‖ * (ε / (‖σ‖ + 1)) < ε := by
    have h4 : (‖σ‖ + 1) * (ε / (‖σ‖ + 1)) = ε := by field_simp
    nlinarith [norm_nonneg σ]
  linarith

/-- Halving: some interval of length `2^-k` still carries a nonzero value of `σ`. -/
theorem bisect (σ : B →L[ℝ] ℝ) (h : B) (hσ : σ h ≠ 0) :
    ∀ k : ℕ, ∃ a : ℝ, σ (indI a (a + (1 / 2 : ℝ) ^ k) h) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, zero_add, indI_unit]
    exact hσ
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    by_contra hcon
    push Not at hcon
    have h1 := hcon a
    have h2 := hcon (a + (1 / 2 : ℝ) ^ (k + 1))
    have e : a + (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = a + (1 / 2 : ℝ) ^ k := by ring
    rw [e] at h2
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hle : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    have hs := indI_split a (a + (1 / 2 : ℝ) ^ (k + 1)) (a + (1 / 2 : ℝ) ^ k)
      (by linarith) (by linarith) h
    rw [hs, map_add, h1, h2, add_zero] at ha
    exact ha rfl

theorem dense_image (σ : B →L[ℝ] ℝ) (h₀ : B) (hh₀ : h₀ ∈ H) (hσ : σ h₀ ≠ 0) :
    Dense (σ '' (H : Set B)) := by
  have hS : (σ '' (H : Set B)) = ((H.map (σ : B →+ ℝ) : AddSubgroup ℝ) : Set ℝ) := by
    ext y
    simp
  rw [hS]
  rcases AddSubgroup.dense_or_cyclic (H.map (σ : B →+ ℝ)) with hd | ⟨a, ha⟩
  · exact hd
  · exfalso
    have hmem : ∀ g ∈ H, ∃ n : ℤ, n • a = σ g := by
      intro g hg
      have h1 : σ g ∈ H.map (σ : B →+ ℝ) := ⟨g, hg, rfl⟩
      rw [ha, AddSubgroup.mem_closure_singleton] at h1
      exact h1
    have ha0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨n, hn⟩ := hmem h₀ hh₀
      rw [smul_zero] at hn
      exact hσ hn.symm
    obtain ⟨δ, hδ, hsmall⟩ := small σ h₀ |a| (abs_pos.mpr ha0)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨c, hc⟩ := bisect σ h₀ hσ k
    have h2 := hsmall c (c + (1 / 2 : ℝ) ^ k) (by linarith)
    obtain ⟨n, hn⟩ := hmem _ (indI_mem c (c + (1 / 2 : ℝ) ^ k) h₀ hh₀)
    rw [← hn] at h2 hc
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hc (zero_smul ℤ a)
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    rw [zsmul_eq_mul, abs_mul] at h2
    nlinarith [abs_nonneg a, abs_pos.mpr ha0]

theorem not_closure : ¬ ∃ V : Submodule ℝ B, (V : Set B) = closure (H : Set B) := by
  rintro ⟨V, hV⟩
  have hμ : μ univ ≠ ⊤ := by simp [μ]
  have hf₁ae : (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := MeasurableSet.univ) (hμs := hμ)
      (c := (1 : ℝ))] with x hx
    rw [hx]
    simp
  have hf₁H : (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) ∈ H := by
    rw [mem_H]
    filter_upwards [hf₁ae] with x hx
    exact ⟨1, by rw [hx]; simp⟩
  have h1 : (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) ∈ (V : Set B) := by
    rw [hV]
    exact subset_closure hf₁H
  have h2 : (1 / 2 : ℝ) • (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) ∈ (V : Set B) :=
    V.smul_mem _ h1
  rw [hV, Metric.mem_closure_iff] at h2
  obtain ⟨g, hg, hdist⟩ := h2 (1 / 2) (by norm_num)
  have hgH : ∀ᵐ x ∂μ, ∃ k : ℤ, g x = k := hg
  have hae : ∀ᵐ x ∂μ, (1 / 2 : ℝ) ≤
      ‖((1 / 2 : ℝ) • (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) - g) x‖ := by
    filter_upwards [Lp.coeFn_sub ((1 / 2 : ℝ) • (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B)) g,
      Lp.coeFn_smul (1 / 2 : ℝ) (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B), hf₁ae, hgH]
      with x e1 e2 e3 e4
    obtain ⟨k, hk⟩ := e4
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, hk, Real.norm_eq_abs, smul_eq_mul, mul_one]
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk1 : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hge : (1 / 2 : ℝ) ≤
      ‖(1 / 2 : ℝ) • (indicatorConstLp 1 MeasurableSet.univ hμ (1 : ℝ) : B) - g‖ := by
    rw [L1.norm_eq_integral_norm]
    have hc : ∫ _x, (1 / 2 : ℝ) ∂μ = 1 / 2 := by simp [μ]
    calc (1 / 2 : ℝ) = ∫ _x, (1 / 2 : ℝ) ∂μ := hc.symm
      _ ≤ _ := integral_mono_ae (integrable_const _) ((L1.integrable_coeFn _).norm) hae
  rw [dist_eq_norm] at hdist
  linarith

end MO203958

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203958.main) := by
  intro hmain
  apply MO203958.not_closure
  apply hmain MO203958.B MO203958.H
  intro σ
  by_cases hz : ∀ h ∈ MO203958.H, σ h = 0
  · exact Or.inl hz
  · right
    push Not at hz
    obtain ⟨h₀, hh₀, hσ⟩ := hz
    exact MO203958.dense_image σ h₀ hh₀ hσ
