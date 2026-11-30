import OMAStatements.S_mo_496114
import Mathlib

open OMA.S_mo_496114
open scoped Manifold ContDiff Topology

noncomputable def tchart (a : E 1) : OpenPartialHomeomorph (Fin 1 × Bool → UnitAddCircle) (E 1) :=
  OpenPartialHomeomorph.pi fun j => (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a j)).symm

lemma small (u v : ℝ) (h : (u : UnitAddCircle) = (v : UnitAddCircle)) (h1 : -1 < u - v)
    (h2 : u - v < 1) : u = v := by
  have h0 : ((u - v : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  rw [zsmul_eq_mul, mul_one] at hn
  rw [← hn] at h1 h2
  have h3 : -1 < n := by exact_mod_cast h1
  have h4 : n < 1 := by exact_mod_cast h2
  have h5 : n = 0 := by omega
  rw [h5, Int.cast_zero] at hn
  linarith

lemma base_ex (y : UnitAddCircle) : ∃ a : ℝ, y ≠ (a : UnitAddCircle) := by
  have h : ((1/2 : ℝ) : UnitAddCircle) ≠ 0 := by
    intro h
    have := small (1/2) 0 h (by norm_num) (by norm_num)
    norm_num at this
  by_cases hy : y = 0
  · exact ⟨1/2, by rw [hy]; exact h.symm⟩
  · exact ⟨0, hy⟩

lemma key {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E 1) (A : F →L[ℝ] E 1) (x : F)
    (h : ∀ j, ((A x j : ℝ) : UnitAddCircle) ≠ (a j : UnitAddCircle)) :
    ∃ d : E 1, (fun z => tchart a (fun j => ((A z j : ℝ) : UnitAddCircle)))
      =ᶠ[𝓝 x] fun z => A z + d := by
  let p := fun j => AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a j)
  let y : E 1 := fun j => (p j).symm ((A x j : ℝ) : UnitAddCircle)
  have hs : ∀ j, y j ∈ (p j).source := fun j => (p j).map_target (h j)
  have hy : ∀ j, (y j : UnitAddCircle) = ((A x j : ℝ) : UnitAddCircle) :=
    fun j => (p j).right_inv (h j)
  have hev : ∀ᶠ z in 𝓝 x, ∀ j, A z j + (y j - A x j) ∈ (p j).source := by
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous fun z => A z j + (y j - A x j) :=
      ((continuous_apply j).comp A.continuous).add continuous_const
    exact hc.continuousAt.preimage_mem_nhds
      ((p j).open_source.mem_nhds (by rw [add_sub_cancel]; exact hs j))
  refine ⟨y - A x, hev.mono fun z hz => funext fun j => ?_⟩
  have e : (p j) (A z j + (y j - A x j)) = ((A z j : ℝ) : UnitAddCircle) := by
    show ((A z j + (y j - A x j) : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, AddCircle.coe_sub, hy j, sub_self, add_zero]
  show (p j).symm ((A z j : ℝ) : UnitAddCircle) = A z j + (y j - A x j)
  exact (congrArg (p j).symm e).symm.trans ((p j).left_inv (hz j))

lemma symp {s : Set (E 1)} {f : E 1 → E 1} (A : E 1 →L[ℝ] E 1)
    (hA : ∀ u v, form (A u) (A v) = form u v)
    (h : ∀ x ∈ s, ∃ d, f =ᶠ[𝓝 x] fun z => A z + d) : IsSymplecticOn f s := by
  constructor
  · intro x hx
    obtain ⟨d, hd⟩ := h x hx
    exact ((A.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hd).contDiffWithinAt
  · intro x hx u v
    obtain ⟨d, hd⟩ := h x hx
    rw [hd.fderiv_eq, fderiv_add_const, A.fderiv]
    exact hA u v

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro H
  choose b hb using base_ex
  letI : ChartedSpace (E 1) (Fin 1 × Bool → UnitAddCircle) :=
    { atlas := Set.range tchart
      chartAt := fun m => tchart fun j => b (m j)
      mem_chart_source := fun m j _ => hb (m j)
      chart_mem_atlas := fun m => Set.mem_range_self _ }
  let L : ℝ →L[ℝ] E 1 := ContinuousLinearMap.pi fun j =>
    (if j.2 then 0 else 4⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let c : ℝ → (Fin 1 × Bool → UnitAddCircle) := fun t j => ((L t j : ℝ) : UnitAddCircle)
  have hpos := H 1 one_pos (Fin 1 × Bool → UnitAddCircle) ?_ c ?_ ?_
  rotate_left
  · rintro e ⟨a, rfl⟩ e' ⟨a', rfl⟩
    refine symp (ContinuousLinearMap.id ℝ (E 1)) (fun u v => rfl) fun x hx => ?_
    exact key a' (ContinuousLinearMap.id ℝ (E 1)) x fun j => hx.2 j (Set.mem_univ j)
  · intro t _
    refine (contMDiffAt_iff_target.2 ⟨?_, contMDiffAt_iff_contDiffAt.2 ?_⟩).contMDiffWithinAt
    · exact (continuous_pi fun j => QuotientAddGroup.continuous_mk.comp
        ((continuous_apply j).comp L.continuous)).continuousAt
    · obtain ⟨d, hd⟩ := key (fun j => b (c t j)) L t fun j => hb (c t j)
      exact (L.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hd
  · refine ⟨0, by norm_num, 1, by norm_num, fun h => ?_⟩
    have h0 := small (4⁻¹ * 0) (4⁻¹ * 1) (congrFun h (0, false)) (by norm_num) (by norm_num)
    norm_num at h0
  have hbdd : BddBelow (coverSums 1 c) := by
    refine ⟨0, ?_⟩
    rintro l ⟨N, r, φ, -, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨ε, e0, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ sInf (coverSums 1 c) / 4 ∧ ε ≤ 1/4 :=
    ⟨min (sInf (coverSums 1 c) / 4) (1/4), lt_min (by linarith) (by norm_num),
      min_le_left _ _, min_le_right _ _⟩
  have h3 : 3 * ε ≠ 0 := by positivity
  let s : Fin 1 × Bool → ℝ := fun j => if j.2 then 3 * ε else (3 * ε)⁻¹
  let A : E 1 →L[ℝ] E 1 := ContinuousLinearMap.pi fun j => s j • ContinuousLinearMap.proj j
  let φ : E 1 → (Fin 1 × Bool → UnitAddCircle) := fun x j => ((A x j : ℝ) : UnitAddCircle)
  have hA : ∀ u v, form (A u) (A v) = form u v := by
    intro u v
    refine Finset.sum_congr rfl fun i _ => ?_
    show (3 * ε)⁻¹ * u (i, false) * (3 * ε * v (i, true))
      - 3 * ε * u (i, true) * ((3 * ε)⁻¹ * v (i, false))
      = u (i, false) * v (i, true) - u (i, true) * v (i, false)
    rw [show (3 * ε)⁻¹ * u (i, false) * (3 * ε * v (i, true))
          - 3 * ε * u (i, true) * ((3 * ε)⁻¹ * v (i, false))
        = ((3 * ε)⁻¹ * (3 * ε)) * (u (i, false) * v (i, true) - u (i, true) * v (i, false))
        by ring, inv_mul_cancel₀ h3, one_mul]
  have hball : ∀ x ∈ stdBall 1 ε, ∀ j, -ε < x j ∧ x j < ε := by
    intro x hx j
    have h1 : x j ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
    exact abs_lt.1 (abs_lt_of_sq_lt_sq (lt_of_le_of_lt h1 hx) e0.le)
  have hinj : Set.InjOn φ (stdBall 1 ε) := by
    intro x hx y hy h
    funext j
    have hs : 0 < s j := by
      dsimp only [s]
      split <;> positivity
    have hse : s j * ε ≤ 1/3 := by
      dsimp only [s]
      split
      · nlinarith
      · rw [mul_inv, mul_assoc, inv_mul_cancel₀ e0.ne', mul_one]
        norm_num
    have hz : ∀ z ∈ stdBall 1 ε, -(1/3) ≤ s j * z j ∧ s j * z j ≤ 1/3 := by
      intro z hz
      have k1 := mul_lt_mul_of_pos_left (hball z hz j).1 hs
      have k2 := mul_lt_mul_of_pos_left (hball z hz j).2 hs
      rw [mul_neg] at k1
      constructor <;> linarith
    have hx' := hz x hx
    have hy' := hz y hy
    have := small (s j * x j) (s j * y j) (congrFun h j) (by linarith [hx'.1, hy'.2])
      (by linarith [hx'.2, hy'.1])
    exact mul_left_cancel₀ hs.ne' this
  have hle : sInf (coverSums 1 c)
      ≤ (MeasureTheory.volume (stdBall 1 ε)).toReal ^ ((2 * (1 : ℕ) : ℝ)⁻¹) := by
    refine csInf_le hbdd ⟨1, fun _ => ε, fun _ => φ, fun _ => ⟨e0, hinj, ?_, ?_⟩, ?_, by simp⟩
    · exact (continuous_pi fun j => QuotientAddGroup.continuous_mk.comp
        ((continuous_apply j).comp A.continuous)).continuousOn
    · rintro e ⟨a, rfl⟩
      exact symp A hA fun x hx => key a A x fun j => hx.2 j (Set.mem_univ j)
    · rintro m ⟨t, ht, rfl⟩
      refine Set.mem_iUnion.2 ⟨0, fun j => if j.2 then 0 else 3 * ε * (t/4), ?_, ?_⟩
      · show ∑ j : Fin 1 × Bool, (if j.2 then (0 : ℝ) else 3 * ε * (t/4)) ^ 2 < ε ^ 2
        rw [Fintype.sum_prod_type]
        simp [Fintype.sum_bool]
        have ht2 : (3 * t / 4) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
        nlinarith [mul_lt_mul_of_pos_left ht2 (pow_pos e0 2)]
      · funext j
        refine congrArg (fun r : ℝ => (r : UnitAddCircle)) ?_
        obtain ⟨i, q⟩ := j
        cases q
        · show (3 * ε)⁻¹ * (3 * ε * (t/4)) = 4⁻¹ * t
          rw [← mul_assoc, inv_mul_cancel₀ h3]
          ring
        · show 3 * ε * 0 = 0 * t
          ring
  have hvol : (MeasureTheory.volume (stdBall 1 ε)).toReal ≤ (2 * ε) ^ 2 := by
    have hsub : stdBall 1 ε ⊆ Set.pi Set.univ fun _ => Set.Icc (-ε) ε :=
      fun x hx j _ => ⟨(hball x hx j).1.le, (hball x hx j).2.le⟩
    refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _)
      ((MeasureTheory.measure_mono hsub).trans (le_of_eq ?_))
    have hc : (Finset.univ : Finset (Fin 1 × Bool)).card = 2 := rfl
    rw [MeasureTheory.volume_pi_pi, Finset.prod_const, hc, Real.volume_Icc,
      show ε - -ε = 2 * ε by ring, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * ε)]
  have hfin : (MeasureTheory.volume (stdBall 1 ε)).toReal ^ ((2 * (1 : ℕ) : ℝ)⁻¹) ≤ 2 * ε := by
    refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hvol (by positivity)).trans (le_of_eq ?_)
    rw [show ((2 * (1 : ℕ) : ℝ)⁻¹) = ((2 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (by positivity) two_ne_zero
  linarith
