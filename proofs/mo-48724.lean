import OMAStatements.S_mo_48724

namespace OMA.S_mo_48724
open Set Filter Topology

noncomputable def counterField (y x : ℝ) : ℝ :=
  -(Real.pi ^ 2) * y + min |y| (Real.sin (Real.pi * x))

lemma lipschitz_scalar_mul (c : ℝ) : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [dist_eq_norm, ← mul_sub, norm_mul]

lemma counterField_lipschitz : ∃ L : NNReal,
    LipschitzOnWith L (fun p : ℝ × ℝ => counterField p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hl := (lipschitz_scalar_mul (-(Real.pi ^ 2))).comp
    (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  have ha := lipschitzWith_one_norm.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ))
  have hs := Real.lipschitzWith_sin.comp ((lipschitz_scalar_mul Real.pi).comp
    (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)))
  refine ⟨‖-(Real.pi ^ 2)‖₊ * 1 + max (1 * 1) (1 * (‖Real.pi‖₊ * 1)), ?_⟩
  simpa only [counterField, Function.comp_def, Real.norm_eq_abs] using
    (hl.add (ha.min hs)).lipschitzOnWith (s := univ ×ˢ Icc (0 : ℝ) 1)

lemma sine_nonneg_on_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.sin (Real.pi * x) := by
  apply Real.sin_nonneg_of_nonneg_of_le_pi <;> nlinarith [Real.pi_pos, hx.1, hx.2]

lemma sine_pos_on_unit {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) := by
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos, hx.1, hx.2]

lemma counterField_zero_on_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    counterField 0 x = 0 := by
  simp [counterField, min_eq_left (sine_nonneg_on_unit hx)]

lemma zero_isSolution : IsSolution counterField 0 0 (fun _ => 0) := by
  refine ⟨rfl, rfl, fun _ => 0, ?_⟩
  intro x hx
  rw [counterField_zero_on_unit hx]
  exact ⟨hasDerivWithinAt_const _ _ _, hasDerivWithinAt_const _ _ _⟩

noncomputable def wronskian (y v : ℝ → ℝ) (x : ℝ) : ℝ :=
  v x * Real.sin (Real.pi * x) - Real.pi * y x * Real.cos (Real.pi * x)

lemma wronskian_derivative {y v : ℝ → ℝ} {x : ℝ}
    (hy : HasDerivWithinAt y (v x) (Icc 0 1) x)
    (hv : HasDerivWithinAt v (counterField (y x) x) (Icc 0 1) x) :
    HasDerivWithinAt (wronskian y v)
      (Real.sin (Real.pi * x) * min |y x| (Real.sin (Real.pi * x))) (Icc 0 1) x := by
  have harg : HasDerivWithinAt (fun u : ℝ => Real.pi * u) Real.pi (Icc 0 1) x := by
    convert! (hasDerivWithinAt_id x (Icc 0 1)).const_mul Real.pi using 1 <;> simp
  have hh := (hv.mul harg.sin).sub ((hy.const_mul Real.pi).mul harg.cos)
  convert! hh using 1 <;> simp [wronskian, counterField] <;> ring

lemma counterField_unique {y : ℝ → ℝ} (hy : IsSolution counterField 0 0 y) :
    EqOn y (fun _ => 0) (Icc (0 : ℝ) 1) := by
  obtain ⟨hy0, hy1, v, hv⟩ := hy
  have hw (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :=
    wronskian_derivative (hv x hx).1 (hv x hx).2
  have hm : MonotoneOn (wronskian y v) (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x hx => (hw x hx).continuousWithinAt)
    · intro x hx
      exact (hw x (interior_subset hx)).mono interior_subset
    · intro x hx
      exact mul_nonneg (sine_nonneg_on_unit (interior_subset hx))
        (le_min (abs_nonneg _) (sine_nonneg_on_unit (interior_subset hx)))
  have hW0 : wronskian y v 0 = 0 := by simp [wronskian, hy0]
  have hW1 : wronskian y v 1 = 0 := by simp [wronskian, hy1]
  have hW (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : wronskian y v x = 0 := by
    have hl := hm (show 0 ∈ Icc (0 : ℝ) 1 by simp) hx hx.1
    have hr := hm hx (show 1 ∈ Icc (0 : ℝ) 1 by simp) hx.2
    rw [hW0] at hl
    rw [hW1] at hr
    exact le_antisymm hr hl
  intro x hx
  rcases hx.1.eq_or_lt with hzero | hxpos
  · simpa only [← hzero] using hy0
  rcases hx.2.eq_or_lt with hone | hxlt
  · simpa only [hone] using hy1
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨hxpos, hxlt⟩
  have hc : HasDerivWithinAt (wronskian y v) 0 (Icc 0 1) x :=
    (hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)).congr
      (fun t ht => hW t ht) (hW x hx)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) x :=
    uniqueDiffWithinAt_of_mem_nhds (Icc_mem_nhds hxpos hxlt)
  have hderiv : Real.sin (Real.pi * x) * min |y x| (Real.sin (Real.pi * x)) = 0 :=
    ((hw x hx).derivWithin hu).symm.trans (hc.derivWithin hu)
  have hs := sine_pos_on_unit hxi
  have hmin : min |y x| (Real.sin (Real.pi * x)) = 0 := by nlinarith
  have habs : |y x| = 0 := by
    rcases min_choice |y x| (Real.sin (Real.pi * x)) with h | h
    · rw [h] at hmin
      exact hmin
    · rw [h] at hmin
      linarith
  exact abs_eq_zero.mp habs

noncomputable def discreteSineGap (N : ℕ) : ℝ :=
  Real.pi ^ 2 - 4 * (N : ℝ) ^ 2 * Real.sin (Real.pi / (2 * (N : ℝ))) ^ 2
lemma discreteSineGap_pos {N : ℕ} (hN : 0 < N) : 0 < discreteSineGap N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := Real.pi / (2 * (N : ℝ))
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hs : Real.sin a ^ 2 < a ^ 2 := by
    have h := Real.abs_sin_lt_abs (ne_of_gt ha)
    nlinarith [abs_nonneg (Real.sin a), abs_nonneg a,
      sq_abs (Real.sin a), sq_abs a]
  have hid : 4 * (N : ℝ) ^ 2 * a ^ 2 = Real.pi ^ 2 := by
    dsimp [a]
    field_simp
    <;> ring
  unfold discreteSineGap
  change 0 < Real.pi ^ 2 - 4 * (N : ℝ) ^ 2 * Real.sin a ^ 2
  nlinarith [mul_pos (show 0 < 4 * (N : ℝ) ^ 2 by positivity) (sub_pos.mpr hs)]

lemma discreteSineGap_le {N : ℕ} (hN : 0 < N) :
    discreteSineGap N ≤ Real.pi ^ 4 / (12 * (N : ℝ) ^ 2) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let a : ℝ := Real.pi / (2 * (N : ℝ))
  have ha : 0 < a := div_pos Real.pi_pos (by positivity)
  have hNa : a ≤ Real.pi := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
    have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith [Real.pi_pos]
  have hsin : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.le hNa
  have hsinle := Real.sin_le ha.le
  have hsinlo := Real.sin_ge_sub_cube ha.le
  have hsq : a ^ 2 - Real.sin a ^ 2 ≤ a ^ 4 / 3 := by
    calc
      a ^ 2 - Real.sin a ^ 2 = (a - Real.sin a) * (a + Real.sin a) := by ring
      _ ≤ (a ^ 3 / 6) * (2 * a) :=
        mul_le_mul (by linarith : a - Real.sin a ≤ a ^ 3 / 6)
          (by linarith : a + Real.sin a ≤ 2 * a) (by linarith) (by positivity)
      _ = a ^ 4 / 3 := by ring
  have hid : 4 * (N : ℝ) ^ 2 * a ^ 2 = Real.pi ^ 2 := by
    dsimp [a]
    field_simp
    <;> ring
  calc
    discreteSineGap N = 4 * (N : ℝ) ^ 2 * (a ^ 2 - Real.sin a ^ 2) := by
      unfold discreteSineGap
      change Real.pi ^ 2 - 4 * (N : ℝ) ^ 2 * Real.sin a ^ 2 = _
      rw [← hid]
      ring
    _ ≤ 4 * (N : ℝ) ^ 2 * (a ^ 4 / 3) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.pi ^ 4 / (12 * (N : ℝ) ^ 2) := by
      dsimp [a]
      field_simp
      <;> ring
lemma discreteSineGap_tendsto_zero : Tendsto discreteSineGap atTop (𝓝 0) := by
  have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hup : Tendsto (fun N : ℕ => Real.pi ^ 4 / (12 * (N : ℝ) ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 12))
  apply squeeze_zero' _ _ hup
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (discreteSineGap_pos hN).le
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact discreteSineGap_le hN

lemma eventually_discreteSineGap_le_one : ∀ᶠ N : ℕ in atTop, discreteSineGap N ≤ 1 :=
  ((tendsto_order.mp discreteSineGap_tendsto_zero).2 1 zero_lt_one).mono (fun _ h => h.le)


lemma sine_stencil (x h : ℝ) :
    Real.sin (x + h) - 2 * Real.sin x + Real.sin (x - h) =
      -(4 * Real.sin (h / 2) ^ 2 * Real.sin x) := by
  rw [Real.sin_add, Real.sin_sub]
  have hc := Real.cos_two_mul' (h / 2)
  rw [show 2 * (h / 2) = h by ring] at hc
  rw [hc, show Real.cos (h / 2) ^ 2 = 1 - Real.sin (h / 2) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq (h / 2)]]
  ring

noncomputable def discreteMode (N i : ℕ) : ℝ :=
  (discreteSineGap N)⁻¹ * Real.sin (Real.pi * (i : ℝ) / (N : ℝ))

lemma discreteMode_zero (N : ℕ) : discreteMode N 0 = 0 := by simp [discreteMode]

lemma discreteMode_boundary {N : ℕ} (hN : 0 < N) : discreteMode N N = 0 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  simp [discreteMode, hNr]

lemma discreteMode_stencil {N i : ℕ} (hN : 0 < N) (hi : 0 < i) :
    discreteMode N (i + 1) - 2 * discreteMode N i + discreteMode N (i - 1) =
      (1 / (N : ℝ)) ^ 2 *
        (-(Real.pi ^ 2) * discreteMode N i + Real.sin (Real.pi * (i : ℝ) / (N : ℝ))) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hg := discreteSineGap_pos hN
  have hh := sine_stencil (Real.pi * (i : ℝ) / (N : ℝ)) (Real.pi / (N : ℝ))
  have hp : Real.pi * ((i : ℝ) + 1) / (N : ℝ) = Real.pi * (i : ℝ) / (N : ℝ) + Real.pi / (N : ℝ) := by ring
  have hm : Real.pi * ((i : ℝ) - 1) / (N : ℝ) = Real.pi * (i : ℝ) / (N : ℝ) - Real.pi / (N : ℝ) := by ring
  simp only [discreteMode, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ i), hp, hm]
  rw [show (discreteSineGap N)⁻¹ * Real.sin (Real.pi * (i : ℝ) / (N : ℝ) + Real.pi / (N : ℝ)) -
      2 * ((discreteSineGap N)⁻¹ * Real.sin (Real.pi * (i : ℝ) / (N : ℝ))) +
      (discreteSineGap N)⁻¹ * Real.sin (Real.pi * (i : ℝ) / (N : ℝ) - Real.pi / (N : ℝ)) =
      (discreteSineGap N)⁻¹ * (Real.sin (Real.pi * (i : ℝ) / (N : ℝ) + Real.pi / (N : ℝ)) -
      2 * Real.sin (Real.pi * (i : ℝ) / (N : ℝ)) + Real.sin (Real.pi * (i : ℝ) / (N : ℝ) - Real.pi / (N : ℝ))) by ring]
  rw [hh]
  have hhalf : Real.pi / (N : ℝ) / 2 = Real.pi / (2 * (N : ℝ)) := by ring
  rw [hhalf]
  field_simp [hNr, ne_of_gt hg]
  unfold discreteSineGap
  ring


lemma discreteMode_cap {N i : ℕ} (hN : 0 < N) (hi : i ≤ N)
    (hgap : discreteSineGap N ≤ 1) :
    min |discreteMode N i| (Real.sin (Real.pi * ((i : ℝ) / (N : ℝ)))) =
      Real.sin (Real.pi * (i : ℝ) / (N : ℝ)) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfrac : (i : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one hNr).mpr (by exact_mod_cast hi)
  have hs := sine_nonneg_on_unit hfrac
  have hgp := discreteSineGap_pos hN
  have hinv := mul_le_mul_of_nonneg_right hgap (inv_pos.mpr hgp).le
  rw [mul_inv_cancel₀ (ne_of_gt hgp), one_mul] at hinv
  have hmul := mul_le_mul_of_nonneg_right hinv hs
  have halg : Real.pi * ((i : ℝ) / (N : ℝ)) = Real.pi * (i : ℝ) / (N : ℝ) := by ring
  rw [halg] at hmul ⊢
  apply min_eq_right
  have hmode : Real.sin (Real.pi * (i : ℝ) / (N : ℝ)) ≤ discreteMode N i := by
    simpa only [one_mul, discreteMode] using hmul
  exact hmode.trans (le_abs_self _)

noncomputable def counterFamily (n i : ℕ) : ℝ :=
  if discreteSineGap (n + 1) ≤ 1 then discreteMode (n + 1) i else 0

lemma counterFamily_isDiscreteSolution (n : ℕ) :
    IsDiscreteSolution counterField 0 0 n (counterFamily n) := by
  by_cases hg : discreteSineGap (n + 1) ≤ 1
  · refine ⟨?_, ?_, ?_⟩
    · simp [counterFamily, hg, discreteMode_zero]
    · simp [counterFamily, hg, discreteMode_boundary (by omega : 0 < n + 1)]
    · intro i hi hin
      simp only [counterFamily, if_pos hg]
      have hc := discreteMode_cap (by omega : 0 < n + 1) hin.le hg
      simp only [Nat.cast_add, Nat.cast_one] at hc
      rw [counterField, hc]
      simpa only [Nat.cast_add, Nat.cast_one] using discreteMode_stencil (by omega : 0 < n + 1) hi
  · refine ⟨?_, ?_, ?_⟩
    · simp [counterFamily, hg]
    · simp [counterFamily, hg]
    · intro i hi hin
      have hx : (i : ℝ) / (n + 1 : ℝ) ∈ Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · apply (div_le_one (by positivity : 0 < (n + 1 : ℝ))).mpr
          exact_mod_cast hin.le
      simp [counterFamily, hg, counterField_zero_on_unit hx]

lemma midpoint_mode {k : ℕ} : discreteMode (2 * (k + 1)) (k + 1) =
    (discreteSineGap (2 * (k + 1)))⁻¹ := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have harg : Real.pi * (k + 1 : ℝ) / (2 * (k + 1 : ℝ)) = Real.pi / 2 := by
    field_simp
  simp only [discreteMode, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, harg,
    Real.sin_pi_div_two, mul_one]

lemma midpoint_maxError_lower {k : ℕ} (hgap : discreteSineGap (2 * (k + 1)) ≤ 1) :
    1 ≤ maxError (fun _ => 0) (2 * k + 1) (counterFamily (2 * k + 1)) := by
  have hgp := discreteSineGap_pos (show 0 < 2 * (k + 1) by omega)
  have hinv := mul_le_mul_of_nonneg_right hgap (inv_pos.mpr hgp).le
  rw [mul_inv_cancel₀ (ne_of_gt hgp), one_mul] at hinv
  have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  have hmid : |0 - counterFamily (2 * k + 1) (k + 1)| = (discreteSineGap (2 * (k + 1)))⁻¹ := by
    simp only [counterFamily, hidx, if_pos hgap, midpoint_mode, zero_sub, abs_neg,
      abs_of_pos (inv_pos.mpr hgp)]
  apply hinv.trans
  rw [← hmid]
  exact Finset.le_sup' (s := Finset.range (2 * k + 1 + 2))
    (f := fun i => |(0 : ℝ) - counterFamily (2 * k + 1) i|)
    (Finset.mem_range.mpr (by omega : k + 1 < 2 * k + 1 + 2))

end OMA.S_mo_48724

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48724.main) := by
  intro h
  have hconv := h OMA.S_mo_48724.counterField OMA.S_mo_48724.counterField_lipschitz
    0 0 (fun _ => 0) OMA.S_mo_48724.zero_isSolution
    (fun z hz => OMA.S_mo_48724.counterField_unique hz)
    OMA.S_mo_48724.counterFamily OMA.S_mo_48724.counterFamily_isDiscreteSolution
  have herr := (tendsto_order.mp hconv).2 (1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp herr
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp OMA.S_mo_48724.eventually_discreteSineGap_le_one
  let k := max N₁ N₂
  have hk1 : N₁ ≤ k := le_max_left _ _
  have hk2 : N₂ ≤ k := le_max_right _ _
  have hlarge := OMA.S_mo_48724.midpoint_maxError_lower
    (hN₂ (2 * (k + 1)) (by omega))
  have hsmall := hN₁ (2 * k + 1) (by omega)
  linarith
