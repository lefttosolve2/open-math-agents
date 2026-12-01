import OMAStatements.S_mo_278734

open Set MeasureTheory Filter
open scoped Topology

namespace OMA.X_mo_278734

private theorem nonnegativeSystem {ι : Type} [Finite ι] (prev : ι → ι)
    (T C : ℝ) (hT : 0 ≤ T) (f a b : ι → ℝ → ℝ)
    (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) 0 T)
    (hinit : ∀ i, 0 ≤ f i 0)
    (ha : ∀ i t, 0 ≤ a i t)
    (hb : ∀ i t, 0 ≤ b i t ∧ b i t ≤ C ∧ a i t ≤ C)
    (hd : ∀ i, ∀ᵐ t, t ∈ Ioo 0 T →
      HasDerivAt (f i) (a i t * f (prev i) t - b i t * f i t) t) :
    ∀ i t, t ∈ Icc 0 T → 0 ≤ f i t := by
  classical
  have expAc : AbsolutelyContinuousOnInterval (fun t : ℝ => Real.exp (C * t)) 0 T := by
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.absolutelyContinuousOnInterval
  have expDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => Real.exp (C * s)) (C * Real.exp (C * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul C).exp
  have positivePerturbation (ε : ℝ) (hε : 0 < ε) :
      ∀ i t, t ∈ Icc 0 T → 0 < f i t + ε * Real.exp (C * t) := by
    let e (t : ℝ) := Real.exp (C * t)
    let y (i : ι) (t : ℝ) := f i t + ε * e t
    have yAc (i : ι) : AbsolutelyContinuousOnInterval (y i) 0 T :=
      (hf i).fun_add (expAc.const_mul ε)
    have yZero (i : ι) : 0 < y i 0 := by
      simpa [y, e] using add_pos_of_nonneg_of_pos (hinit i) hε
    let bad : Set ℝ := ⋃ i : ι, Icc 0 T ∩ (y i) ⁻¹' Iic 0
    intro i t ht
    by_contra! ht'
    have htbad : t ∈ bad := mem_iUnion.mpr ⟨i, ht, ht'⟩
    have badCompact : IsCompact bad := by
      apply isCompact_iUnion
      intro j
      have hc : ContinuousOn (y j) (Icc 0 T) := by
        simpa only [uIcc_of_le hT] using (yAc j).continuousOn
      exact isCompact_Icc.of_isClosed_subset
        (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨s, hsbad, hsmin⟩ := badCompact.exists_isMinOn ⟨t, htbad⟩ continuous_id.continuousOn
    obtain ⟨j, hs, hjs⟩ := mem_iUnion.mp hsbad
    have ypos (k : ι) (x : ℝ) (hx : x ∈ Ioo 0 s) : 0 < y k x := by
      apply lt_of_not_ge
      intro h
      have hxbad : x ∈ bad := mem_iUnion.mpr ⟨k, ⟨hx.1.le, hx.2.le.trans hs.2⟩, h⟩
      exact (not_le_of_gt hx.2) (hsmin hxbad)
    have productAc : AbsolutelyContinuousOnInterval (fun x => e x * y j x) 0 s := by
      apply (expAc.fun_mul (yAc j)).mono
      rw [uIcc_of_le hs.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hs.2
    have productNonneg :
        0 ≤ᵐ[volume.restrict (Icc 0 s)] deriv (fun x => e x * y j x) := by
      rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hd j] with x hx hxs
      have hxT : x ∈ Ioo 0 T := ⟨hxs.1, hxs.2.trans_le hs.2⟩
      have hy : HasDerivAt (y j)
          (a j x * f (prev j) x - b j x * f j x + ε * (C * e x)) x :=
        (hx hxT).add ((expDeriv x).const_mul ε)
      change 0 ≤ deriv ((fun t => Real.exp (C * t)) * y j) x
      rw [((expDeriv x).mul hy).deriv]
      have he : 0 ≤ e x := (Real.exp_pos _).le
      have hsum :
          0 ≤ (C - b j x) * y j x + a j x * y (prev j) x +
            ε * e x * (C + b j x - a j x) := by
        exact add_nonneg
          (add_nonneg (mul_nonneg (sub_nonneg.mpr (hb j x).2.1) (ypos j x hxs).le)
            (mul_nonneg (ha j x) (ypos (prev j) x hxs).le))
          (mul_nonneg (mul_nonneg hε.le he) (by linarith [(hb j x).1, (hb j x).2.2]))
      change 0 ≤ C * e x * y j x +
        e x * (a j x * f (prev j) x - b j x * f j x + ε * (C * e x))
      calc
        0 ≤ e x * ((C - b j x) * y j x + a j x * y (prev j) x +
          ε * e x * (C + b j x - a j x)) := mul_nonneg he hsum
        _ = _ := by simp only [y]; ring
    have hcompare := intervalIntegral.integral_nonneg_of_ae_restrict hs.1 productNonneg
    rw [productAc.integral_deriv_eq_sub] at hcompare
    exact (not_le_of_gt (mul_pos (Real.exp_pos _) (yZero j)))
      ((sub_nonneg.mp hcompare).trans (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hjs))
  intro i t ht
  by_contra! hneg
  have hε : 0 < -(f i t) / (2 * Real.exp (C * t)) := div_pos (neg_pos.mpr hneg) (by positivity)
  have h := positivePerturbation _ hε i t ht
  have he := Real.exp_pos (C * t)
  field_simp at h
  nlinarith

end OMA.X_mo_278734

theorem OMA.solution : type_of% @OMA.S_mo_278734.main := by
  intro δ γ umax T u q r hδ hγ hu hq hr hqd hrd hinit t ht
  change 0 ≤ q 0 ∧ q 0 ≤ 1 ∧ 0 ≤ r 0 ∧ r 0 ≤ 1 ∧ q 0 + r 0 ≤ 1 at hinit
  let p : ℝ → ℝ := fun x => 1 - q x - r x
  have hp : AbsolutelyContinuousOnInterval p 0 T := by
    have hOne : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 T :=
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
    exact (hOne.fun_sub hq).fun_sub hr
  have hpd : ∀ᵐ x, x ∈ Ioo 0 T → HasDerivAt p (γ * r x - u x * p x) x := by
    filter_upwards [hqd, hrd] with x hqx hrx hx
    have heq : γ * r x - u x * p x =
        0 - (u x * (1 - q x - r x) - δ * q x) - (δ * q x - γ * r x) := by
      dsimp [p]
      ring
    rw [heq]
    exact ((hasDerivAt_const x (1 : ℝ)).sub (hqx hx)).sub (hrx hx)
  let f : Fin 3 → ℝ → ℝ := ![p, q, r]
  let prev : Fin 3 → Fin 3 := ![2, 0, 1]
  let a : Fin 3 → ℝ → ℝ := ![fun _ => γ, u, fun _ => δ]
  let b : Fin 3 → ℝ → ℝ := ![u, fun _ => δ, fun _ => γ]
  have humax : 0 ≤ umax := (hu 0).1.trans (hu 0).2
  have hn := OMA.X_mo_278734.nonnegativeSystem prev T (δ + γ + umax)
    (ht.1.trans ht.2) f a b
  have hf : ∀ i x, x ∈ Icc 0 T → 0 ≤ f i x := by
    apply hn
    · intro i
      fin_cases i
      · exact hp
      · exact hq
      · exact hr
    · intro i
      fin_cases i
      · change 0 ≤ 1 - q 0 - r 0
        linarith [hinit.2.2.2.2]
      · exact hinit.1
      · exact hinit.2.2.1
    · intro i x
      fin_cases i
      · exact hγ
      · exact (hu x).1
      · exact hδ
    · intro i x
      obtain ⟨hux, huxMax⟩ := hu x
      fin_cases i <;> refine ⟨?_, ?_, ?_⟩ <;> simp [a, b] <;> linarith
    · intro i
      fin_cases i
      · exact hpd
      · simpa [f, a, b, prev, p] using hqd
      · exact hrd
  have hpt : 0 ≤ p t := hf 0 t ht
  have hqt : 0 ≤ q t := hf 1 t ht
  have hrt : 0 ≤ r t := hf 2 t ht
  change 0 ≤ q t ∧ q t ≤ 1 ∧ 0 ≤ r t ∧ r t ≤ 1 ∧ q t + r t ≤ 1
  dsimp [p] at hpt
  exact ⟨hqt, by linarith, hrt, by linarith, by linarith⟩
