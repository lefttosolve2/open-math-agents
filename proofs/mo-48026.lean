import OMAStatements.S_mo_48026

open Real Finset Set OMA.S_mo_48026

theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  classical
  intro m k a b ha hb hmk
  let A : ℝ := ∑ i, a i
  let L : ℝ → ℝ := fun u => -A * u + ∑ j, log (1 - exp (-b j * u))
  have hfac (u : ℝ) (hu : 0 < u) (j : Fin k) : 0 < 1 - exp (-b j * u) := by
    rw [sub_pos, ← exp_zero]
    exact exp_lt_exp.mpr (by nlinarith [mul_pos (hb j) hu])
  have hden (u : ℝ) (hu : 0 < u) (j : Fin k) : 0 < exp (b j * u) - 1 := by
    rw [sub_pos, ← exp_zero]
    exact exp_lt_exp.mpr (mul_pos (hb j) hu)
  have hterm (u : ℝ) (hu : 0 < u) (j : Fin k) :
      0 < b j / (exp (b j * u) - 1) := div_pos (hb j) (hden u hu j)
  have hL (u : ℝ) (hu : 0 < u) : HasDerivAt L (odds b u - A) u := by
    have h (j : Fin k) : HasDerivAt (fun v => log (1 - exp (-b j * v)))
        (b j / (exp (b j * u) - 1)) u := by
      have hh := (hasDerivAt_id u).const_mul (-b j)
      have ht := ((hasDerivAt_const u (1 : ℝ)).sub hh.exp).log (hfac u hu j).ne'
      convert ht using 1
      · rfl
      simp only [id_eq, Pi.sub_apply, mul_one]
      rw [show -b j * u = -(b j * u) by ring, exp_neg]
      field_simp [exp_ne_zero, (hden u hu j).ne'] <;> ring
    unfold L odds
    convert ((hasDerivAt_id u).const_mul (-A)).add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h j) using 1 <;> first | rfl | ring
  have hcont : ContinuousOn L (Ioi 0) := fun u hu =>
    (hL u hu).continuousAt.continuousWithinAt
  have hlike (u : ℝ) (hu : 0 < u) : exp (L u) = likelihood a b u⁻¹ := by
    unfold L likelihood
    rw [exp_add, exp_sum]
    simp_rw [exp_log (hfac u hu _), div_inv_eq_mul]
    congr 1
    rw [← exp_sum]
    congr 1
    simp [A, sum_mul]
  have hcompar (hm : 0 < m) (hk : 0 < k) :
      ∃! u : ℝ, 0 < u ∧ odds b u = A ∧ Maximizes (likelihood a b) u⁻¹ := by
    have hA : 0 < A := sum_pos (fun i _ => ha i) ⟨⟨0, hm⟩, mem_univ _⟩
    let j : Fin k := ⟨0, hk⟩
    have hanti : StrictAntiOn (odds b) (Ioi 0) := by
      intro x hx y hy hxy
      apply sum_lt_sum_of_nonempty ⟨j, mem_univ j⟩
      intro i _
      apply div_lt_div_of_pos_left (hb i) (hden x hx i)
      exact sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy (hb i))) _
    let p := log (1 + b j / (2 * A)) / b j
    have hp : 0 < p := div_pos (log_pos (by have := div_pos (hb j) (by positivity : 0 < 2 * A); linarith)) (hb j)
    have hpe : exp (b j * p) = 1 + b j / (2 * A) := by
      unfold p
      have he : b j * (log (1 + b j / (2 * A)) / b j) = log (1 + b j / (2 * A)) := by field_simp [(hb j).ne']
      rw [he, exp_log (by have := div_pos (hb j) (by positivity : 0 < 2 * A); linarith)]
    have hp' : A < odds b p := by
      have hh : b j / (exp (b j * p) - 1) = 2 * A := by
        rw [hpe, add_sub_cancel_left]
        field_simp [(hb j).ne']
      have hle : b j / (exp (b j * p) - 1) ≤ odds b p :=
        single_le_sum (fun i _ => (hterm p hp i).le) (mem_univ j)
      linarith
    let q := ((k : ℝ) + 1) / A
    have hq : 0 < q := by dsimp [q]; positivity
    have hq' : odds b q < A := by
      have hh (i : Fin k) : b i / (exp (b i * q) - 1) ≤ 1 / q := by
        apply (div_le_div_iff₀ (hden q hq i) hq).mpr
        have := add_one_le_exp (b i * q)
        linarith
      calc
        odds b q ≤ ∑ i : Fin k, 1 / q := sum_le_sum fun i _ => hh i
        _ = (k : ℝ) / q := by simp [div_eq_mul_inv]
        _ < A := by
          apply (div_lt_iff₀ hq).mpr
          have he : A * q = (k : ℝ) + 1 := by dsimp [q]; field_simp
          linarith
    have hpq : p ≤ q := by
      by_contra! hn
      linarith [hanti hq hp hn]
    have hc : ContinuousOn (odds b) (Icc p q) := by
      unfold odds
      apply continuousOn_finsetSum
      intro i _
      apply continuousOn_const.div (by fun_prop)
      intro v hv
      exact (hden v (hp.trans_le hv.1) i).ne'
    obtain ⟨u, hu, huA⟩ := intermediate_value_Icc' hpq hc
      (show A ∈ Icc (odds b q) (odds b p) from ⟨hq'.le, hp'.le⟩)
    have hu₀ := hp.trans_le hu.1
    have hmax : Maximizes (likelihood a b) u⁻¹ := by
      refine ⟨inv_pos.mpr hu₀, fun t ht => ?_⟩
      have hs := inv_pos.mpr ht
      have hleft : StrictMonoOn L (Ioc 0 u) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioc 0 u) (hcont.mono fun x hx => hx.1)
        intro x hx
        rw [interior_Ioc] at hx
        rw [(hL x hx.1).deriv, sub_pos, ← huA]
        exact hanti hx.1 hu₀ hx.2
      have hright : StrictAntiOn L (Ici u) := by
        apply strictAntiOn_of_deriv_neg (convex_Ici u) (hcont.mono fun x hx => hu₀.trans_le hx)
        intro x hx
        rw [interior_Ici] at hx
        rw [(hL x (hu₀.trans hx)).deriv, sub_neg, ← huA]
        exact hanti hu₀ (hu₀.trans hx) hx
      have hbound : L t⁻¹ ≤ L u := by
        by_cases h : t⁻¹ ≤ u
        · exact hleft.monotoneOn ⟨hs, h⟩ ⟨hu₀, le_rfl⟩ h
        · exact hright.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_of_not_ge h)) (le_of_not_ge h)
      have he := exp_le_exp.mpr hbound
      simpa only [hlike _ hs, hlike _ hu₀, inv_inv] using he
    refine ⟨u, ⟨hu₀, huA, hmax⟩, ?_⟩
    intro v hv
    exact hanti.injOn hv.1 hu₀ (hv.2.1.trans huA.symm)
  refine ⟨⟨?_, ?_⟩, hcompar⟩
  · rintro ⟨s, hs, hsmax⟩
    have hu := inv_pos.mpr hs
    have hw (v : ℝ) (hv : 0 < v) : L v ≤ L s⁻¹ := by
      apply exp_le_exp.mp
      rw [hlike v hv, hlike s⁻¹ hu, inv_inv]
      exact hsmax _ (inv_pos.mpr hv)
    constructor
    · by_contra! hm
      have hm₀ : m = 0 := by omega
      have hk : 0 < k := by omega
      have hA : A = 0 := by subst m; simp [A]
      have hmL : StrictMonoOn L (Ioi 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
        intro v hv
        rw [interior_Ioi] at hv
        rw [(hL v hv).deriv, hA, sub_zero]
        exact sum_pos (fun j _ => hterm v hv j) ⟨⟨0, hk⟩, mem_univ _⟩
      have hv : 0 < s⁻¹ + 1 := by linarith
      exact (not_lt_of_ge (hw _ hv)) (hmL hu hv (by linarith))
    · by_contra! hk
      have hk₀ : k = 0 := by omega
      have hm : 0 < m := by omega
      have hA : 0 < A := sum_pos (fun i _ => ha i) ⟨⟨0, hm⟩, mem_univ _⟩
      have hzero (v : ℝ) : odds b v = 0 := by subst k; simp [odds]
      have hmL : StrictAntiOn L (Ioi 0) := by
        apply strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont
        intro v hv
        rw [interior_Ioi] at hv
        rw [(hL v hv).deriv, hzero]
        linarith
      have hv : 0 < s⁻¹ / 2 := by linarith
      exact (not_lt_of_ge (hw _ hv)) (hmL hv hu (by linarith))
  · rintro ⟨hm, hk⟩
    obtain ⟨u, hu, _⟩ := hcompar hm hk
    exact ⟨u⁻¹, hu.2.2⟩
