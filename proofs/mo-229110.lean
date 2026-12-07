import OMAStatements.S_mo_229110

/-!
# Adapted `G₂` structure on `CY₃ × S¹` (MO 229110)

Proves `OMA.S_mo_229110.main`:
1. Given a unit complex scalar `phase` (`normSq phase = 1`), choosing a unit cube root
   `u = exp ((arg phase / 3) * I)` and rotating the complex coframe `e` by `u` preserves
   `metric` and `kahler` while scaling `volume` by `u ^ 3 = phase`.
2. Combining the rotated coframe `e'` with `coords` produces an `ℝ`-linear equivalence
   `E : (V p × ℝ) ≃ₗ[ℝ] Fin 7 → ℝ` identifying `ω ∧ dt + Re(phase * Ω)` with `positive`.
-/

namespace OMA.P_mo_229110

private noncomputable def coordsEquiv : (OMA.S_mo_229110.C3 × ℝ) ≃ₗ[ℝ] OMA.S_mo_229110.R7 where
  toFun := OMA.S_mo_229110.coords
  invFun r := (![⟨r 0, r 1⟩, ⟨r 2, r 3⟩, ⟨r 4, r 5⟩], r 6)
  left_inv v := by
    rcases v with ⟨x, t⟩
    ext i
    · fin_cases i <;> rfl
    · rfl
  right_inv r := by
    ext i
    fin_cases i <;> rfl
  map_add' v w := by
    ext i
    fin_cases i <;> rfl
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [OMA.S_mo_229110.coords]

private lemma metric_smul_unit (u : ℂ) (hu : Complex.normSq u = 1)
    (x y : OMA.S_mo_229110.C3) :
    OMA.S_mo_229110.metric (fun i => u * x i) (fun i => u * y i) =
      OMA.S_mo_229110.metric x y := by
  unfold OMA.S_mo_229110.metric
  refine Finset.sum_congr rfl fun i _ => ?_
  have hus : u * starRingEnd ℂ u = (1 : ℂ) := by
    rw [Complex.mul_conj, hu, Complex.ofReal_one]
  calc (u * x i * starRingEnd ℂ (u * y i)).re
      = ((u * starRingEnd ℂ u) * (x i * starRingEnd ℂ (y i))).re := by
          rw [map_mul]; ring_nf
    _ = (x i * starRingEnd ℂ (y i)).re := by rw [hus, one_mul]

private lemma kahler_smul_unit (u : ℂ) (hu : Complex.normSq u = 1)
    (x y : OMA.S_mo_229110.C3) :
    OMA.S_mo_229110.kahler (fun i => u * x i) (fun i => u * y i) =
      OMA.S_mo_229110.kahler x y := by
  unfold OMA.S_mo_229110.kahler
  refine Finset.sum_congr rfl fun i _ => ?_
  have hus : starRingEnd ℂ u * u = (1 : ℂ) := by
    rw [mul_comm, Complex.mul_conj, hu, Complex.ofReal_one]
  calc (starRingEnd ℂ (u * x i) * (u * y i)).im
      = ((starRingEnd ℂ u * u) * (starRingEnd ℂ (x i) * y i)).im := by
          rw [map_mul]; ring_nf
    _ = (starRingEnd ℂ (x i) * y i).im := by rw [hus, one_mul]

private lemma volume_smul (u : ℂ) (x y z : OMA.S_mo_229110.C3) :
    OMA.S_mo_229110.volume (fun i => u * x i) (fun i => u * y i) (fun i => u * z i) =
      u ^ 3 * OMA.S_mo_229110.volume x y z := by
  simp only [OMA.S_mo_229110.volume, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma positive_coords (x y z : OMA.S_mo_229110.C3) (t₁ t₂ t₃ : ℝ) :
    OMA.S_mo_229110.kahler x y * t₃ + OMA.S_mo_229110.kahler y z * t₁ +
      OMA.S_mo_229110.kahler z x * t₂ + (OMA.S_mo_229110.volume x y z).re =
      OMA.S_mo_229110.positive (OMA.S_mo_229110.coords (x, t₁))
        (OMA.S_mo_229110.coords (y, t₂)) (OMA.S_mo_229110.coords (z, t₃)) := by
  simp only [OMA.S_mo_229110.kahler, OMA.S_mo_229110.volume, OMA.S_mo_229110.positive,
    OMA.S_mo_229110.wedge3, OMA.S_mo_229110.coords, Fin.sum_univ_three, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  simp [Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.sub_re]
  ring

end OMA.P_mo_229110

theorem OMA.solution : type_of% @OMA.S_mo_229110.main := by
  intro M V _ _ g ω Ω hcoframe phase hphase p
  obtain ⟨e, hg, hω, hΩ⟩ := hcoframe p
  let u : ℂ := Complex.exp ((Complex.arg phase / 3 : ℝ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    exact Complex.norm_exp_ofReal_mul_I _
  have hu_sq : Complex.normSq u = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow]
  have hphase_norm : ‖phase‖ = 1 := by
    have hsq : ‖phase‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, hphase]
    nlinarith [norm_nonneg phase]
  have hu3 : u ^ 3 = phase := by
    dsimp [u]
    rw [← Complex.exp_nat_mul]
    have harg : ((3 : ℕ) : ℂ) * ((Complex.arg phase / 3 : ℝ) * Complex.I) =
        (Complex.arg phase : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I phase
    rw [hphase_norm, Complex.ofReal_one, one_mul] at hpolar
    exact hpolar
  let e' : V p ≃ₗ[ℝ] OMA.S_mo_229110.C3 :=
    { toFun := fun v i => u * e v i
      invFun := fun w => e.symm (fun i => u⁻¹ * w i)
      left_inv := fun v => by
        dsimp only
        have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
        have heq : (fun i => u⁻¹ * (u * e v i)) = e v := by
          ext i
          rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
        rw [heq, e.symm_apply_apply]
      right_inv := fun w => by
        dsimp only
        have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
        rw [e.apply_symm_apply]
        ext i
        rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      map_add' := fun x y => by ext i; simp [map_add, mul_add]
      map_smul' := fun c x => by ext i; simp [map_smul, Complex.real_smul]; ring }
  refine ⟨⟨e', ?_, ?_, ?_⟩, (LinearEquiv.prodCongr e' (LinearEquiv.refl ℝ ℝ)).trans OMA.P_mo_229110.coordsEquiv, ?_⟩
  · intro x y
    rw [hg x y]
    exact (OMA.P_mo_229110.metric_smul_unit u hu_sq (e x) (e y)).symm
  · intro x y
    rw [hω x y]
    exact (OMA.P_mo_229110.kahler_smul_unit u hu_sq (e x) (e y)).symm
  · intro x y z
    rw [hΩ x y z]
    change phase * OMA.S_mo_229110.volume (e x) (e y) (e z) =
      OMA.S_mo_229110.volume (fun i => u * e x i) (fun i => u * e y i) (fun i => u * e z i)
    rw [OMA.P_mo_229110.volume_smul, hu3]
  · intro x y z
    have hω1' : ω p x.1 y.1 = OMA.S_mo_229110.kahler (e' x.1) (e' y.1) := by
      rw [hω x.1 y.1]; exact (OMA.P_mo_229110.kahler_smul_unit u hu_sq (e x.1) (e y.1)).symm
    have hω2' : ω p y.1 z.1 = OMA.S_mo_229110.kahler (e' y.1) (e' z.1) := by
      rw [hω y.1 z.1]; exact (OMA.P_mo_229110.kahler_smul_unit u hu_sq (e y.1) (e z.1)).symm
    have hω3' : ω p z.1 x.1 = OMA.S_mo_229110.kahler (e' z.1) (e' x.1) := by
      rw [hω z.1 x.1]; exact (OMA.P_mo_229110.kahler_smul_unit u hu_sq (e z.1) (e x.1)).symm
    have hΩ1' : phase * Ω p x.1 y.1 z.1 = OMA.S_mo_229110.volume (e' x.1) (e' y.1) (e' z.1) := by
      rw [hΩ x.1 y.1 z.1]
      change phase * OMA.S_mo_229110.volume (e x.1) (e y.1) (e z.1) =
        OMA.S_mo_229110.volume (fun i => u * e x.1 i) (fun i => u * e y.1 i) (fun i => u * e z.1 i)
      rw [OMA.P_mo_229110.volume_smul, hu3]
    rw [hω1', hω2', hω3', hΩ1']
    exact OMA.P_mo_229110.positive_coords (e' x.1) (e' y.1) (e' z.1) x.2 y.2 z.2
