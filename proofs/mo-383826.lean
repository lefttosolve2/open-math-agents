import OMAStatements.S_mo_383826
import Mathlib

open OMA.S_mo_383826

noncomputable def OMA.auxFc (p : Fin 2 → ℝ) : ℝ := p 0 * p 1 * (p 0 - p 1)

noncomputable def OMA.auxFd (p v : Fin 2 → ℝ) : ℝ :=
  v 0 * p 1 * (p 0 - p 1) + p 0 * v 1 * (p 0 - p 1) + p 0 * p 1 * (v 0 - v 1)

noncomputable def OMA.auxX (c : ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  OMA.auxFc p • (Pi.single 0 1 : Fin 2 → ℝ) + c • (Pi.single 1 1 : Fin 2 → ℝ)

theorem OMA.auxFc_deriv (p : Fin 2 → ℝ) :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] ℝ, HasFDerivAt OMA.auxFc L p ∧ ∀ v, L v = OMA.auxFd p v := by
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  refine ⟨_, (h0.mul h1).mul (h0.sub h1), ?_⟩
  intro v
  simp only [OMA.auxFd, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.mul_apply]
  ring

theorem OMA.auxX_fderiv (c : ℝ) (p v : Fin 2 → ℝ) :
    fderiv ℝ (OMA.auxX c) p v = OMA.auxFd p v • (Pi.single 0 1 : Fin 2 → ℝ) := by
  obtain ⟨L, hL, hLv⟩ := OMA.auxFc_deriv p
  have h : HasFDerivAt (OMA.auxX c) (L.smulRight (Pi.single 0 1 : Fin 2 → ℝ)) p :=
    (hL.smul_const (Pi.single 0 1 : Fin 2 → ℝ)).add_const (c • (Pi.single 1 1 : Fin 2 → ℝ))
  rw [h.fderiv, ContinuousLinearMap.smulRight_apply, hLv]

theorem OMA.auxX_smooth (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (OMA.auxX c) := by
  have hF : ContDiff ℝ (⊤ : ℕ∞) OMA.auxFc :=
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).mul (contDiff_apply ℝ ℝ (1 : Fin 2))).mul
      ((contDiff_apply ℝ ℝ (0 : Fin 2)).sub (contDiff_apply ℝ ℝ (1 : Fin 2)))
  exact (hF.smul contDiff_const).add contDiff_const

theorem OMA.aux_inner (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (p : Fin 2 → ℝ) (α β : ℝ) :
    riemannianInner g p (α • (Pi.single 0 1 : Fin 2 → ℝ)) (β • (Pi.single 0 1 : Fin 2 → ℝ))
      = g p 0 0 * α * β := by
  simp [riemannianInner, Fin.sum_univ_two]

theorem OMA.aux_reduce (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (X : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (p : Fin 2 → ℝ)
    (hpos : 0 < g p 0 0)
    (horth : riemannianInner g p (V 0 p) (V 1 p) = 0)
    (hcov : ∀ v, covDeriv g X p v = OMA.auxFd p v • (Pi.single 0 1 : Fin 2 → ℝ))
    (hS : sasakianInnerDX g X p (V 0 p) (V 1 p) = 0) :
    OMA.auxFd p (V 0 p) * OMA.auxFd p (V 1 p) = 0 := by
  unfold sasakianInnerDX at hS
  rw [horth, hcov, hcov, OMA.aux_inner, zero_add] at hS
  have h2 : g p 0 0 * (OMA.auxFd p (V 0 p) * OMA.auxFd p (V 1 p)) = 0 := by
    linear_combination hS
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h hpos.ne'
  · exact h

theorem OMA.aux_key (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hc : ∀ a, Continuous (V a))
    (h : ∀ p, OMA.auxFc p = 0 → OMA.auxFd p (V 0 p) * OMA.auxFd p (V 1 p) = 0)
    (w : Fin 2 → ℝ) (hw : OMA.auxFc w = 0) :
    OMA.auxFd w (V 0 0) * OMA.auxFd w (V 1 0) = 0 := by
  have hl : Continuous (OMA.auxFd w) := by
    unfold OMA.auxFd
    fun_prop
  have hγ : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
  have hcont : Continuous fun t : ℝ => OMA.auxFd w (V 0 (t • w)) * OMA.auxFd w (V 1 (t • w)) :=
    (hl.comp ((hc 0).comp hγ)).mul (hl.comp ((hc 1).comp hγ))
  have hz : ∀ t : ℝ, t ≠ 0 →
      OMA.auxFd w (V 0 (t • w)) * OMA.auxFd w (V 1 (t • w)) = 0 := by
    intro t ht
    have hFc : OMA.auxFc (t • w) = 0 := by
      have e1 : OMA.auxFc (t • w) = t ^ 3 * OMA.auxFc w := by
        simp only [OMA.auxFc, Pi.smul_apply, smul_eq_mul]
        ring
      rw [e1, hw, mul_zero]
    have e := h (t • w) hFc
    have hs : ∀ v, OMA.auxFd (t • w) v = t ^ 2 * OMA.auxFd w v := by
      intro v
      simp only [OMA.auxFd, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hs, hs] at e
    have e2 : t ^ 4 * (OMA.auxFd w (V 0 (t • w)) * OMA.auxFd w (V 1 (t • w))) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp e2 with h' | h'
    · exact absurd h' (pow_ne_zero 4 ht)
    · exact h'
  have hfun := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hcont
    (continuous_const (y := (0 : ℝ))) (fun t ht => hz t ht)
  have h3 := congrFun hfun 0
  simpa using h3

theorem OMA.aux_core (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hc : ∀ a, Continuous (V a))
    (h : ∀ p, OMA.auxFc p = 0 → OMA.auxFd p (V 0 p) * OMA.auxFd p (V 1 p) = 0)
    (h0 : V 0 0 ≠ 0) (h1 : V 1 0 ≠ 0) : False := by
  have k1 := OMA.aux_key V hc h ![0, 1] (by simp [OMA.auxFc])
  have k2 := OMA.aux_key V hc h ![1, 0] (by simp [OMA.auxFc])
  have k3 := OMA.aux_key V hc h ![1, 1] (by simp [OMA.auxFc])
  have k1' : (V 0 0 0 * 1 * (0 - 1) + 0 * V 0 0 1 * (0 - 1) + 0 * 1 * (V 0 0 0 - V 0 0 1)) *
      (V 1 0 0 * 1 * (0 - 1) + 0 * V 1 0 1 * (0 - 1) + 0 * 1 * (V 1 0 0 - V 1 0 1)) = 0 := k1
  have k2' : (V 0 0 0 * 0 * (1 - 0) + 1 * V 0 0 1 * (1 - 0) + 1 * 0 * (V 0 0 0 - V 0 0 1)) *
      (V 1 0 0 * 0 * (1 - 0) + 1 * V 1 0 1 * (1 - 0) + 1 * 0 * (V 1 0 0 - V 1 0 1)) = 0 := k2
  have k3' : (V 0 0 0 * 1 * (1 - 1) + 1 * V 0 0 1 * (1 - 1) + 1 * 1 * (V 0 0 0 - V 0 0 1)) *
      (V 1 0 0 * 1 * (1 - 1) + 1 * V 1 0 1 * (1 - 1) + 1 * 1 * (V 1 0 0 - V 1 0 1)) = 0 := k3
  have m1 : V 0 0 0 * V 1 0 0 = 0 := by linear_combination k1'
  have m2 : V 0 0 1 * V 1 0 1 = 0 := by linear_combination k2'
  have m3 : (V 0 0 0 - V 0 0 1) * (V 1 0 0 - V 1 0 1) = 0 := by linear_combination k3'
  have ha : V 0 0 0 ≠ 0 ∨ V 0 0 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (funext (Fin.forall_fin_two.mpr ⟨hcon.1, hcon.2⟩))
  have hb : V 1 0 0 ≠ 0 ∨ V 1 0 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h1 (funext (Fin.forall_fin_two.mpr ⟨hcon.1, hcon.2⟩))
  rcases ha with ha0 | ha1
  · have hb0 : V 1 0 0 = 0 := (mul_eq_zero.mp m1).resolve_left ha0
    have hb1 : V 1 0 1 ≠ 0 := hb.resolve_left (fun hh => hh hb0)
    have ha1 : V 0 0 1 = 0 := (mul_eq_zero.mp m2).resolve_right hb1
    rw [ha1, hb0] at m3
    have m4 : V 0 0 0 * V 1 0 1 = 0 := by linear_combination -m3
    rcases mul_eq_zero.mp m4 with hh | hh
    · exact ha0 hh
    · exact hb1 hh
  · have hb1 : V 1 0 1 = 0 := (mul_eq_zero.mp m2).resolve_left ha1
    have hb0 : V 1 0 0 ≠ 0 := hb.resolve_right (fun hh => hh hb1)
    have ha0 : V 0 0 0 = 0 := (mul_eq_zero.mp m1).resolve_right hb0
    rw [ha0, hb1] at m3
    have m4 : V 0 0 1 * V 1 0 0 = 0 := by linear_combination -m3
    rcases mul_eq_zero.mp m4 with hh | hh
    · exact ha1 hh
    · exact hb0 hh

theorem OMA.aux_ne (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (V : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (hV : IsGlobalOrthonormalFrame g V) (a : Fin 2) :
    V a 0 ≠ 0 := by
  intro h0
  have h := hV.2 0 a a
  rw [h0] at h
  simp [riemannianInner] at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383826.main) := by
  rintro (h | h)
  · obtain ⟨g, hg, V, hV, hM⟩ := h (OMA.auxX 0) (OMA.auxX_smooth 0)
    refine OMA.aux_core V (fun a => (hV.1 a).continuous) ?_ (OMA.aux_ne g V hV 0)
      (OMA.aux_ne g V hV 1)
    intro p hp
    have hXp : OMA.auxX 0 p = 0 := by simp [OMA.auxX, hp]
    have hpos : 0 < g p 0 0 := by
      have h3 := hg.2.2 p (Pi.single 0 1) (by
        intro h4
        have h5 := congrFun h4 0
        simp at h5)
      simpa [riemannianInner, Fin.sum_univ_two] using h3
    refine OMA.aux_reduce g (OMA.auxX 0) V p hpos (by simpa using hV.2 p 0 1) ?_
      (hM p 0 1 (by decide))
    intro v
    funext k
    simp [covDeriv, OMA.auxX_fderiv, hXp]
  · obtain ⟨V, hV, hM⟩ := h (OMA.auxX 1) (OMA.auxX_smooth 1) (by
      intro p h4
      have h5 := congrFun h4 1
      simp [OMA.auxX] at h5)
    refine OMA.aux_core V (fun a => (hV.1 a).continuous) ?_ (OMA.aux_ne _ V hV 0)
      (OMA.aux_ne _ V hV 1)
    intro p _
    have hchr : ∀ k i j, christoffel (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p k i j = 0 := by
      intro k i j
      simp [christoffel]
    refine OMA.aux_reduce _ (OMA.auxX 1) V p (by simp) (by simpa using hV.2 p 0 1) ?_
      (hM p 0 1 (by decide))
    intro v
    funext k
    simp [covDeriv, OMA.auxX_fderiv, hchr]
