import OMAStatements.S_mo_230456

/-!
# Stochastic Covering Number of a Convex Set

Source: https://mathoverflow.net/questions/230456 (Steve, CC BY-SA 3.0).
Credit: @enzomorvan

Proof via a deterministic subcube partition of the unit cube [0, 1]^d into M = m^d
axis-aligned subcubes of side length 1 / m with sqrt(d) / m <= r. If every subcube
contains at least one of the first t random points, then the closed balls of radius r
centered at those points cover [0, 1]^d. A union bound over the M subcubes together
with independence of the uniform samples yields P(N > t) <= M * (1 - 1 / M)^t <= M * exp(-t / M).
-/

open MeasureTheory ProbabilityTheory OMA.S_mo_230456

private def box {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

private def subcube {d m : ℕ} (k : Fin d → Fin m) : Set (EuclideanSpace ℝ (Fin d)) :=
  box (fun i => ((k i : ℕ) : ℝ) / m) (fun i => (((k i : ℕ) + 1 : ℕ) : ℝ) / m)

private lemma box_eq_preimage {d : ℕ} (a b : Fin d → ℝ) :
    box a b = (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' Set.univ.pi (fun i => Set.Icc (a i) (b i)) := by
  ext x
  simp [box, Pi.le_def, forall_and]

private lemma measurableSet_box {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (box a b) := by
  rw [box_eq_preimage]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable

private lemma volume_box {d : ℕ} (a b : Fin d → ℝ) :
    volume (box a b) = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  rw [box_eq_preimage, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp [Real.volume_Icc]

private lemma volume_cube (d : ℕ) : volume (cube d) = 1 := by
  change volume (box (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => (1 : ℝ))) = 1
  rw [volume_box]
  simp

private lemma volume_subcube {d m : ℕ} (hm : 0 < m) (k : Fin d → Fin m) :
    volume (subcube k) = ENNReal.ofReal (1 / ((m ^ d : ℕ) : ℝ)) := by
  rw [subcube, volume_box]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsub : ∀ i : Fin d,
      (((k i : ℕ) + 1 : ℕ) : ℝ) / m - ((k i : ℕ) : ℝ) / m = 1 / (m : ℝ) := by
    intro i
    push_cast
    ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [one_div_pow, Nat.cast_pow]

private lemma subcube_subset_cube {d m : ℕ} (hm : 0 < m) (k : Fin d → Fin m) :
    subcube k ⊆ cube d := by
  intro x hx i
  have hxi := hx i
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk : ((k i : ℕ) + 1 : ℕ) ≤ m := (k i).isLt
  have hk' : (((k i : ℕ) + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr hk
  constructor
  · exact le_trans (by positivity) hxi.1
  · exact le_trans hxi.2 ((div_le_one hm').mpr hk')

private lemma cube_subset_iUnion_subcube {d m : ℕ} (hm : 0 < m) :
    cube d ⊆ ⋃ k : Fin d → Fin m, subcube k := by
  intro x hx
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let k : Fin d → Fin m := fun i => ⟨min (m - 1) ⌊x i * m⌋₊, by omega⟩
  refine Set.mem_iUnion.mpr ⟨k, fun i => ?_⟩
  have hxi0 : 0 ≤ x i := (hx i).1
  have hxi1 : x i ≤ 1 := (hx i).2
  by_cases hle : ⌊x i * m⌋₊ ≤ m - 1
  · have hki : (k i : ℕ) = ⌊x i * m⌋₊ := Nat.min_eq_right hle
    dsimp only
    rw [Set.mem_Icc, hki]
    constructor
    · rw [div_le_iff₀ hm']
      exact Nat.floor_le (by positivity)
    · rw [le_div_iff₀ hm']
      push_cast
      exact le_of_lt (Nat.lt_floor_add_one (x i * m))
  · have hki : (k i : ℕ) = m - 1 := Nat.min_eq_left (by omega)
    have hfl : m ≤ ⌊x i * m⌋₊ := by omega
    have hxm : (m : ℝ) ≤ x i * m := le_trans (Nat.cast_le.mpr hfl) (Nat.floor_le (by positivity))
    have hxm' : x i * m ≤ m := by nlinarith
    have hxi_eq : x i = 1 := by nlinarith
    dsimp only
    rw [Set.mem_Icc, hki, hxi_eq]
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [hm1, div_self (ne_of_gt hm')]
    refine ⟨(div_le_one hm').mpr ?_, le_rfl⟩
    exact Nat.cast_le.mpr (Nat.sub_le m 1)

private lemma dist_le_of_mem_subcube {d m : ℕ} (hm : 0 < m) (k : Fin d → Fin m)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ subcube k) (hy : y ∈ subcube k) :
    dist x y ≤ Real.sqrt d / m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ i : Fin d, dist (x i) (y i) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
    intro i
    have hxi := hx i
    have hyi := hy i
    have hdiff : (((k i : ℕ) + 1 : ℕ) : ℝ) / m - ((k i : ℕ) : ℝ) / m = 1 / (m : ℝ) := by
      push_cast; ring
    have habs : |x i - y i| ≤ 1 / (m : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2, hdiff]
    rw [Real.dist_eq]
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / m)] using habs)
  calc
    Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2)
      ≤ Real.sqrt (∑ _ : Fin d, (1 / (m : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
    _ = Real.sqrt (d * (1 / (m : ℝ)) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = Real.sqrt d / m := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity), one_div, div_eq_mul_inv]

private lemma cond_subcube_compl {d m : ℕ} (hm : 0 < m) (k : Fin d → Fin m) :
    cond volume (cube d) (subcube k)ᶜ = ENNReal.ofReal (1 - 1 / ((m ^ d : ℕ) : ℝ)) := by
  have hvol : volume (cube d) = 1 := volume_cube d
  have hsub : subcube k ⊆ cube d := subcube_subset_cube hm k
  have hmeas_c : MeasurableSet (cube d) := measurableSet_box _ _
  have hmeas_s : MeasurableSet (subcube k) := measurableSet_box _ _
  have hcond_univ : cond volume (cube d) Set.univ = 1 := by
    rw [cond_apply hmeas_c, Set.inter_univ, hvol]
    simp
  have hcond_s : cond volume (cube d) (subcube k) = ENNReal.ofReal (1 / ((m ^ d : ℕ) : ℝ)) := by
    rw [cond_apply hmeas_c, Set.inter_eq_right.mpr hsub, hvol, inv_one, one_mul, volume_subcube hm k]
  have hlt : cond volume (cube d) (subcube k) ≠ ⊤ := by
    rw [hcond_s]
    exact ENNReal.ofReal_ne_top
  rw [measure_compl hmeas_s hlt, hcond_univ, hcond_s]
  have hpos : (0 : ℝ) ≤ 1 / ((m ^ d : ℕ) : ℝ) := by positivity
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hpos]

theorem OMA.solution : type_of% @OMA.S_mo_230456.main := by
  intro d r hd hr0 _hr1
  let m : ℕ := Nat.ceil (Real.sqrt d / r) + 1
  have hm : 0 < m := Nat.succ_pos _
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_le : Real.sqrt d / m ≤ r := by
    have h1 : Real.sqrt d / r ≤ (m : ℝ) := by
      have hc : Real.sqrt d / r ≤ (Nat.ceil (Real.sqrt d / r) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.sqrt d / r) : ℝ) ≤ (m : ℝ) := by
        simp [m]
      exact le_trans hc h2
    rw [div_le_iff₀ hm_real]
    have := (div_le_iff₀ hr0).mp h1
    linarith
  let M : ℕ := m ^ d
  have hM_pos : 0 < M := Nat.pow_pos hm
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  refine ⟨(M : ℝ), 1 / (M : ℝ), hM_real_pos, by positivity, ?_⟩
  intro Ω _ P _ X hInd hLaw t
  have hsub_event : {ω | (t : ℕ∞) < coveringNumber d r X ω} ⊆
      ⋃ k : Fin d → Fin m, ⋂ j ∈ Finset.range t, X j ⁻¹' (subcube k)ᶜ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, not_exists,
      not_forall, not_not] at hnot
    have hcov : cube d ⊆ ⋃ j ∈ Finset.range t, Metric.closedBall (X j ω) r := by
      intro x hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (cube_subset_iUnion_subcube hm hx)
      obtain ⟨j, hj, hXk⟩ := hnot k
      refine Set.mem_iUnion₂.mpr ⟨j, hj, ?_⟩
      rw [Metric.mem_closedBall]
      exact le_trans (dist_le_of_mem_subcube hm k hxk hXk) hsqrt_le
    have hle : coveringNumber d r X ω ≤ (t : ℕ∞) := iInf₂_le t hcov
    exact not_lt_of_ge hle hω
  have hnonneg_base : 0 ≤ 1 - 1 / (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM_pos
    have : 1 / (M : ℝ) ≤ 1 := div_le_one_of_le₀ hM1 (le_of_lt hM_real_pos)
    linarith
  have hmeas_event : ∀ k : Fin d → Fin m,
      P (⋂ j ∈ Finset.range t, X j ⁻¹' (subcube k)ᶜ) =
        ENNReal.ofReal ((1 - 1 / (M : ℝ)) ^ t) := by
    intro k
    have hmeas_compl : MeasurableSet (subcube k)ᶜ := (measurableSet_box _ _).compl
    rw [hInd.measure_inter_preimage_eq_mul (Finset.range t) (fun _ _ => hmeas_compl)]
    have hsingle : ∀ j, P (X j ⁻¹' (subcube k)ᶜ) = ENNReal.ofReal (1 - 1 / (M : ℝ)) := by
      intro j
      rw [← Measure.map_apply_of_aemeasurable (hLaw j).aemeasurable hmeas_compl, (hLaw j).map_eq]
      exact cond_subcube_compl hm k
    simp_rw [hsingle]
    rw [Finset.prod_const, Finset.card_range]
    exact (ENNReal.ofReal_pow hnonneg_base t).symm
  have hmeas_bound : P {ω | (t : ℕ∞) < coveringNumber d r X ω} ≤
      ENNReal.ofReal ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ t) := by
    calc
      P {ω | (t : ℕ∞) < coveringNumber d r X ω}
        ≤ P (⋃ k : Fin d → Fin m, ⋂ j ∈ Finset.range t, X j ⁻¹' (subcube k)ᶜ) :=
          measure_mono hsub_event
      _ ≤ ∑ k : Fin d → Fin m, P (⋂ j ∈ Finset.range t, X j ⁻¹' (subcube k)ᶜ) :=
          measure_iUnion_fintype_le P _
      _ = ∑ _ : Fin d → Fin m, ENNReal.ofReal ((1 - 1 / (M : ℝ)) ^ t) := by
          simp_rw [hmeas_event]
      _ = (M : ENNReal) * ENNReal.ofReal ((1 - 1 / (M : ℝ)) ^ t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
      _ = ENNReal.ofReal ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ t) := by
          rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  have hreal_bound : P.real {ω | (t : ℕ∞) < coveringNumber d r X ω} ≤
      (M : ℝ) * (1 - 1 / (M : ℝ)) ^ t := by
    rw [Measure.real]
    calc
      (P {ω | (t : ℕ∞) < coveringNumber d r X ω}).toReal
        ≤ (ENNReal.ofReal ((M : ℝ) * (1 - 1 / (M : ℝ)) ^ t)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_bound
      _ = (M : ℝ) * (1 - 1 / (M : ℝ)) ^ t :=
          ENNReal.toReal_ofReal (by positivity)
  have hexp_base : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
    have h := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have hexp_pow : (1 - 1 / (M : ℝ)) ^ t ≤ Real.exp (-(1 / (M : ℝ)) * t) := by
    calc
      (1 - 1 / (M : ℝ)) ^ t
        ≤ (Real.exp (-(1 / (M : ℝ)))) ^ t := pow_le_pow_left₀ hnonneg_base hexp_base t
      _ = Real.exp ((t : ℝ) * -(1 / (M : ℝ))) := (Real.exp_nat_mul _ t).symm
      _ = Real.exp (-(1 / (M : ℝ)) * t) := by ring_nf
  exact le_trans hreal_bound (mul_le_mul_of_nonneg_left hexp_pow (le_of_lt hM_real_pos))
