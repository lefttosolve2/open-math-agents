import OMAStatements.S_mo_409445

/-!
Counterexample in `d = 1` with `L = 0`: `K_n(x, y) = ω^{⌊N x⌋ ⌊N y⌋}` on `[0,1)²` (zero outside),
`N = n + 1`, `ω = e^{2πi/N}`. Then `‖K_n‖_{L²} = 1` and `|K_n| = 1` on `[0,1)²`, so no subsequence
tends to `0` almost everywhere. The operator is the discrete Fourier matrix acting on cell averages:
by discrete Parseval and Cauchy–Schwarz on each cell, `‖K_n f‖² ≤ ‖f‖² / N`, so `K_n → 0` in
operator norm.
-/

open MeasureTheory Complex

namespace MO409445Proof

/-- `ω = e^{2πi/n}`. -/
noncomputable def ω (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / n)

theorem ω_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (ω n) n := by
  unfold ω; exact Complex.isPrimitiveRoot_exp n hn.ne'

theorem norm_ω_pow (n m : ℕ) : ‖ω n ^ m‖ = 1 := by
  rw [norm_pow, ω, show 2 * (Real.pi : ℂ) * I / n = ((2 * Real.pi / n : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Discrete Parseval. -/
theorem parseval {n : ℕ} (hn : 0 < n) (c : Fin n → ℂ) :
    ∑ a : Fin n, ‖∑ j : Fin n, ω n ^ ((a : ℕ) * j) * c j‖ ^ 2 = n * ∑ j : Fin n, ‖c j‖ ^ 2 := by
  have hprim := ω_prim hn
  have hω0 : ω n ≠ 0 := hprim.ne_zero hn.ne'
  -- the geometric sums
  have hgeom : ∀ j k : Fin n, ∑ a : Fin n, (ω n ^ (j : ℕ) * (ω n ^ (k : ℕ))⁻¹) ^ (a : ℕ) =
      if j = k then (n : ℂ) else 0 := by
    intro j k
    split_ifs with h
    · subst h; rw [mul_inv_cancel₀ (pow_ne_zero _ hω0)]; simp
    · have hr1 : ω n ^ (j : ℕ) * (ω n ^ (k : ℕ))⁻¹ ≠ 1 := by
        intro h1
        rw [mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h1
        exact h (Fin.ext (hprim.pow_inj j.isLt k.isLt h1))
      have hrn : (ω n ^ (j : ℕ) * (ω n ^ (k : ℕ))⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ), mul_comm (k : ℕ), pow_mul,
          pow_mul, hprim.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
      rw [Fin.sum_univ_eq_sum_range (fun a => (ω n ^ (j : ℕ) * (ω n ^ (k : ℕ))⁻¹) ^ a),
        geom_sum_eq hr1, hrn, sub_self, zero_div]
  have hconj : ∀ m : ℕ, (starRingEnd ℂ) (ω n ^ m) = (ω n ^ m)⁻¹ := by
    intro m
    rw [Complex.inv_def, ← Complex.sq_norm, norm_ω_pow, one_pow]
    simp
  have key : (∑ a : Fin n, (‖∑ j : Fin n, ω n ^ ((a : ℕ) * j) * c j‖ ^ 2 : ℝ) : ℂ) =
      ((n * ∑ j : Fin n, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, hconj, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin n, ∑ x : Fin n, ω n ^ ((x : ℕ) * y) * c y *
        ((ω n ^ ((x : ℕ) * i))⁻¹ * (starRingEnd ℂ) (c i)) =
        c y * (starRingEnd ℂ) (c i) * ∑ x : Fin n, (ω n ^ (y : ℕ) * (ω n ^ (i : ℕ))⁻¹) ^ (x : ℕ) := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm (y : ℕ), mul_comm (i : ℕ)]
      ring
    simp_rw [h1, hgeom]
    simp [Finset.sum_ite_eq]
    ring
  exact_mod_cast key

/-- The `j`-th cell `[j/n, (j+1)/n)`. -/
def cell (n : ℕ) (j : ℕ) : Set ℝ := Set.Ico ((j : ℝ) / n) ((j + 1 : ℝ) / n)

/-- The kernel on `ℝ²`. -/
noncomputable def kk (n : ℕ) (s t : ℝ) : ℂ :=
  if s ∈ Set.Ico (0 : ℝ) 1 ∧ t ∈ Set.Ico (0 : ℝ) 1 then ω n ^ (⌊n * s⌋₊ * ⌊n * t⌋₊) else 0

theorem mem_cell_iff {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    t ∈ cell n j ↔ ⌊n * t⌋₊ = j := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [cell, Set.mem_Ico, Nat.floor_eq_iff (by positivity), div_le_iff₀ hn', lt_div_iff₀ hn']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem floor_lt {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) : ⌊n * t⌋₊ < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.floor_lt (by have := ht.1; positivity)]
  have := ht.2
  nlinarith

theorem cell_sub {n : ℕ} (hn : 0 < n) (j : Fin n) : cell n j ⊆ Set.Ico (0 : ℝ) 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro t ht
  rw [cell, Set.mem_Ico] at ht
  constructor
  · exact le_trans (by positivity) ht.1
  · refine lt_of_lt_of_le ht.2 ?_
    rw [div_le_one hn']
    have := j.isLt
    exact_mod_cast this

theorem kk_eq {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (t : ℝ) :
    kk n s t = ∑ j : Fin n, (cell n j).indicator (fun _ => ω n ^ (⌊n * s⌋₊ * j)) t := by
  unfold kk
  by_cases ht : t ∈ Set.Ico (0 : ℝ) 1
  · rw [if_pos ⟨hs, ht⟩]
    rw [Finset.sum_eq_single (⟨⌊n * t⌋₊, floor_lt hn ht⟩ : Fin n)]
    · rw [Set.indicator_of_mem ((mem_cell_iff hn ht.1 _).2 rfl)]
    · intro j _ hj
      rw [Set.indicator_of_notMem]
      intro hmem
      apply hj
      exact Fin.ext ((mem_cell_iff hn ht.1 _).1 hmem).symm
    · simp
  · rw [if_neg (fun h => ht h.2)]
    symm
    refine Finset.sum_eq_zero fun j _ => Set.indicator_of_notMem (fun h => ht (cell_sub hn j h)) _

theorem meas_cell (n j : ℕ) : MeasurableSet (cell n j) := measurableSet_Ico

theorem kk_int {n : ℕ} (hn : 0 < n) {g : ℝ → ℂ} (hg : Integrable g) {s : ℝ}
    (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    ∫ t, kk n s t * g t = ∑ j : Fin n, ω n ^ (⌊n * s⌋₊ * j) * ∫ t in cell n j, g t := by
  simp_rw [kk_eq hn hs, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← Set.indicator_mul_left]
    rw [integral_indicator (meas_cell _ _), integral_const_mul]
  · intro j _
    simp_rw [← Set.indicator_mul_left]
    exact (hg.const_mul _).indicator (meas_cell _ _)

theorem kk_out {n : ℕ} {s : ℝ} (hs : s ∉ Set.Ico (0 : ℝ) 1) (t : ℝ) : kk n s t = 0 := by
  unfold kk; rw [if_neg (fun h => hs h.1)]

theorem volume_cell {n : ℕ} (hn : 0 < n) (j : ℕ) : volume (cell n j) = ENNReal.ofReal (1 / n) := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

theorem cell_disjoint {n : ℕ} (hn : 0 < n) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) (fun j : Fin n => cell n j) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_left]
  intro t hj hk
  have ht := (cell_sub hn j hj).1
  apply hjk
  exact Fin.ext (((mem_cell_iff hn ht _).1 hj).symm.trans ((mem_cell_iff hn ht _).1 hk))

theorem cs_cell {n : ℕ} (hn : 0 < n) {g : ℝ → ℂ} (hg : Integrable g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) (j : ℕ) :
    ‖∫ t in cell n j, g t‖ ^ 2 ≤ (1 / n) * ∫ t in cell n j, ‖g t‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set I := cell n j
  have hvol : volume.real I = 1 / n := by
    rw [measureReal_def, volume_cell hn, ENNReal.toReal_ofReal (by positivity)]
  set A := ∫ t in I, ‖g t‖
  set B := ∫ t in I, ‖g t‖ ^ 2
  have h1 : ‖∫ t in I, g t‖ ≤ A := norm_integral_le_integral_norm _
  have hA0 : 0 ≤ A := integral_nonneg fun t => norm_nonneg _
  have hfin : volume I < ⊤ := by rw [volume_cell hn]; exact ENNReal.ofReal_lt_top
  have hgI : IntegrableOn (fun t => ‖g t‖) I := hg.norm.integrableOn
  have hg2I : IntegrableOn (fun t => ‖g t‖ ^ 2) I := hg2.integrableOn
  set m := n * A
  have h2 : 0 ≤ ∫ t in I, (‖g t‖ - m) ^ 2 := integral_nonneg fun t => sq_nonneg _
  have h3 : ∫ t in I, (‖g t‖ - m) ^ 2 = B - 2 * m * A + m ^ 2 * (1 / n) := by
    have e : ∀ t, (‖g t‖ - m) ^ 2 = ‖g t‖ ^ 2 - 2 * m * ‖g t‖ + m ^ 2 := fun t => by ring
    simp_rw [e]
    rw [integral_add (f := fun t => ‖g t‖ ^ 2 - 2 * m * ‖g t‖) (g := fun _ => m ^ 2)
      (by exact hg2I.sub (hgI.const_mul (2 * m))) (integrableOn_const hfin.ne),
      integral_sub (f := fun t => ‖g t‖ ^ 2) (g := fun t => 2 * m * ‖g t‖) hg2I (hgI.const_mul (2 * m)),
      integral_const_mul, setIntegral_const, hvol,
      smul_eq_mul]
    ring
  have h4 : A ^ 2 ≤ (1 / n) * B := by
    rw [h3] at h2
    have : B - 2 * m * A + m ^ 2 * (1 / n) = B - n * A ^ 2 := by
      simp only [m]; field_simp; ring
    rw [this] at h2
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hn']
    nlinarith
  have h5 : ‖∫ t in I, g t‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith

theorem est1 {n : ℕ} (hn : 0 < n) {g : ℝ → ℂ} (hg : Integrable g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) :
    ∫ s, ‖∫ t, kk n s t * g t‖ ^ 2 ≤ (1 / n) * ∫ t, ‖g t‖ ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set c : Fin n → ℂ := fun j => ∫ t in cell n j, g t with hc
  set S : Fin n → ℂ := fun a => ∑ j : Fin n, ω n ^ ((a : ℕ) * j) * c j with hS
  have hF : ∀ s, ‖∫ t, kk n s t * g t‖ ^ 2 =
      ∑ a : Fin n, (cell n a).indicator (fun _ => ‖S a‖ ^ 2) s := by
    intro s
    by_cases hs : s ∈ Set.Ico (0 : ℝ) 1
    · rw [kk_int hn hg hs]
      set a0 : Fin n := ⟨⌊n * s⌋₊, floor_lt hn hs⟩ with ha0
      have e : ∑ j : Fin n, ω n ^ (⌊n * s⌋₊ * j) * ∫ t in cell n j, g t = S a0 := rfl
      rw [e, Finset.sum_eq_single a0]
      · rw [Set.indicator_of_mem ((mem_cell_iff hn hs.1 _).2 rfl)]
      · intro j _ hj
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hj
        exact Fin.ext ((mem_cell_iff hn hs.1 _).1 hmem).symm
      · simp
    · simp only [kk_out hs, zero_mul, integral_zero, norm_zero]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, eq_comm]
      exact Finset.sum_eq_zero fun a _ =>
        Set.indicator_of_notMem (fun h => hs (cell_sub hn a h)) _
  simp_rw [hF]
  have hfin : ∀ a : Fin n, volume (cell n a) ≠ ⊤ := fun a => by
    rw [volume_cell hn]; exact ENNReal.ofReal_ne_top
  rw [integral_finsetSum]
  swap
  · intro a _
    exact (integrable_indicator_iff (meas_cell _ _)).2 (integrableOn_const (hfin a))
  simp_rw [integral_indicator_const _ (meas_cell _ _)]
  have hvol : ∀ a : Fin n, volume.real (cell n a) = 1 / n := fun a => by
    rw [measureReal_def, volume_cell hn, ENNReal.toReal_ofReal (by positivity)]
  simp_rw [hvol, smul_eq_mul]
  rw [← Finset.mul_sum, hS, parseval hn c]
  -- Cauchy–Schwarz on each cell
  have hcs : ∑ j : Fin n, ‖c j‖ ^ 2 ≤ ∑ j : Fin n, (1 / n) * ∫ t in cell n j, ‖g t‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => cs_cell hn hg hg2 j
  have hunion : ∑ j : Fin n, ∫ t in cell n j, ‖g t‖ ^ 2 ≤ ∫ t, ‖g t‖ ^ 2 := by
    rw [← integral_biUnion_finset Finset.univ (fun j _ => meas_cell _ _) (cell_disjoint hn)
      (fun i _ => hg2.integrableOn)]
    exact setIntegral_le_integral hg2 (Filter.Eventually.of_forall fun t => by positivity)
  rw [← Finset.mul_sum] at hcs
  calc 1 / (n : ℝ) * (n * ∑ j : Fin n, ‖c j‖ ^ 2) = ∑ j : Fin n, ‖c j‖ ^ 2 := by field_simp
    _ ≤ 1 / n * ∑ j : Fin n, ∫ t in cell n j, ‖g t‖ ^ 2 := hcs
    _ ≤ 1 / n * ∫ t, ‖g t‖ ^ 2 := by gcongr

/-! ### Transfer to `Space 1 = EuclideanSpace ℝ (Fin 1)` -/

open OMA.S_mo_409445

/-- The coordinate `Space 1 ≃ ℝ`. -/
noncomputable def e1 : Space 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

theorem e1_mp : MeasurePreserving e1 volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- The counterexample kernels. -/
noncomputable def Kn (n : ℕ) (z : Space 1 × Space 1) : ℂ := kk (n + 1) (e1 z.1) (e1 z.2)

/-- The box where `|Kn| = 1`. -/
def box : Set (Space 1 × Space 1) := (e1 ⁻¹' Set.Ico 0 1) ×ˢ (e1 ⁻¹' Set.Ico 0 1)

theorem meas_box : MeasurableSet box :=
  (e1.measurable measurableSet_Ico).prod (e1.measurable measurableSet_Ico)

theorem volume_box : volume box = 1 := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod, e1_mp.measure_preimage
    measurableSet_Ico.nullMeasurableSet, Real.volume_Ico]
  norm_num

theorem norm_Kn_box (n : ℕ) {z : Space 1 × Space 1} (hz : z ∈ box) : ‖Kn n z‖ = 1 := by
  unfold Kn kk
  rw [if_pos ⟨hz.1, hz.2⟩, norm_ω_pow]

theorem Kn_out (n : ℕ) {z : Space 1 × Space 1} (hz : z ∉ box) : Kn n z = 0 := by
  unfold Kn kk
  rw [if_neg (fun h => hz ⟨h.1, h.2⟩)]

theorem Kn_meas (n : ℕ) : Measurable (Kn n) := by
  unfold Kn kk
  refine Measurable.ite ?_ ?_ measurable_const
  · exact ((e1.measurable.comp measurable_fst) measurableSet_Ico).inter
      ((e1.measurable.comp measurable_snd) measurableSet_Ico)
  · refine (measurable_from_nat (f := fun k : ℕ => ω (n + 1) ^ k)).comp ?_
    exact ((Nat.measurable_floor.comp (measurable_const.mul (e1.measurable.comp measurable_fst))).mul
      (Nat.measurable_floor.comp (measurable_const.mul (e1.measurable.comp measurable_snd))))

theorem Kn_eq_indicator (n : ℕ) : Kn n = box.indicator (Kn n) := by
  funext z
  by_cases hz : z ∈ box
  · rw [Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz, Kn_out n hz]

theorem Kn_memLp (n : ℕ) : MemLp (Kn n) 2 volume := by
  rw [Kn_eq_indicator n, memLp_indicator_iff_restrict meas_box]
  haveI : IsFiniteMeasure (volume.restrict box) := ⟨by
    rw [Measure.restrict_apply_univ, volume_box]; exact ENNReal.one_lt_top⟩
  refine MemLp.of_bound (Kn_meas n).aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem meas_box] with z hz
  rw [norm_Kn_box n hz]

theorem Kn_sq (n : ℕ) : (∫ z, ‖Kn n z‖ ^ 2) ≤ 1 := by
  have : (fun z => ‖Kn n z‖ ^ 2) = box.indicator (fun _ => (1 : ℝ)) := by
    funext z
    by_cases hz : z ∈ box
    · rw [Set.indicator_of_mem hz, norm_Kn_box n hz, one_pow]
    · rw [Set.indicator_of_notMem hz, Kn_out n hz, norm_zero]; norm_num
  rw [this, integral_indicator_const _ meas_box, measureReal_def, volume_box]
  norm_num

theorem op_est (n : ℕ) (f : SchwartzMap (Space 1) ℂ) :
    (∫ x, ‖∫ y, (Kn n (x, y) - 0) * f y‖ ^ 2) ≤ (1 / (n + 1 : ℕ)) * ∫ y, ‖f y‖ ^ 2 := by
  set g : ℝ → ℂ := fun t => f (e1.symm t) with hgdef
  have hmps := e1_mp.symm
  have hg : Integrable g := by
    have := (f.integrable (μ := volume))
    exact (hmps.integrable_comp_emb e1.symm.measurableEmbedding).2 this
  have hf2 : Integrable fun y => ‖f y‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm (f.continuous.aestronglyMeasurable)).1 (f.memLp 2 volume)
  have hg2 : Integrable fun t => ‖g t‖ ^ 2 := by
    exact (hmps.integrable_comp_emb e1.symm.measurableEmbedding).2 hf2
  have h1 : ∀ x : Space 1, (∫ y, (Kn n (x, y) - 0) * f y) = ∫ t, kk (n + 1) (e1 x) t * g t := by
    intro x
    simp only [sub_zero, Kn]
    rw [← e1_mp.integral_comp' (fun t => kk (n + 1) (e1 x) t * g t)]
    simp [hgdef]
  simp_rw [h1]
  rw [e1_mp.integral_comp' (fun s => ‖∫ t, kk (n + 1) s t * g t‖ ^ 2)]
  have h2 : (∫ y, ‖f y‖ ^ 2) = ∫ t, ‖g t‖ ^ 2 := by
    rw [← e1_mp.integral_comp' (fun t => ‖g t‖ ^ 2)]
    simp [hgdef]
  rw [h2]
  have := est1 (Nat.succ_pos n) hg hg2
  push_cast at this ⊢
  exact this

end MO409445Proof

open MO409445Proof OMA.S_mo_409445 in
theorem OMA.solution : type_of% @OMA.S_mo_409445.main := by
  intro h
  obtain ⟨s, -, hs⟩ := h 1 one_pos Kn 0 Kn_memLp (MemLp.zero) ⟨1, Kn_sq⟩ (by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn f
    refine le_trans (op_est n f) ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun y => by positivity)
    · rw [div_le_iff₀ (by positivity)]
      have : (1 / ε) < n + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hε] at this
      push_cast
      linarith)
  -- on the box the kernels have modulus one, so they cannot tend to `0`
  have hbad : ∀ᵐ z ∂(volume : Measure (Space 1 × Space 1)), z ∉ box := by
    filter_upwards [hs] with z hz hzb
    have := (hz.norm).eventually (gt_mem_nhds (show ‖(0 : (Space 1 × Space 1 → ℂ)) z‖ < 1 by simp))
    obtain ⟨m, hm⟩ := this.exists
    rw [norm_Kn_box _ hzb] at hm
    exact lt_irrefl _ hm
  have h0 : volume box = 0 := measure_eq_zero_iff_ae_notMem.2 hbad
  rw [volume_box] at h0
  exact one_ne_zero h0
