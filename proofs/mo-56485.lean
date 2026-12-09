import OMAStatements.S_mo_56485

open OMA.S_mo_56485

lemma exp_const_aux {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] (E : S → ℂ)
    (hE : Continuous E) (h : ∀ x, Complex.exp (E x) = 1) (x y : S) : E x = E y := by
  have hT : IsDiscrete ((AddSubgroup.zmultiples (2 * (Real.pi : ℂ) * Complex.I) :
      AddSubgroup ℂ) : Set ℂ) := by
    rw [isDiscrete_iff_discreteTopology]
    exact ⟨(NormedSpace.discreteTopology_zmultiples _).eq_bot⟩
  refine isPreconnected_univ.constant_of_mapsTo hT hE.continuousOn (fun z _ => ?_) trivial trivial
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (h z)
  rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by rw [hn, zsmul_eq_mul]⟩

lemma key_aux (c : ℝ) (hc : 0 < c) (Φ : C(unitInterval × ℝ, ℂ)) (hne : ∀ p, Φ p ≠ 0)
    (hper : ∀ s t, Φ (s, t + 1) = Φ (s, t))
    (h0 : ∀ t : ℝ, Φ (0, t) = c * Complex.exp (2 * Real.pi * Complex.I * t))
    (h1 : ∀ t : ℝ, Φ (1, t) = c * Complex.exp (-(2 * Real.pi * Complex.I * t))) : False := by
  let Φ' : C(unitInterval × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨Φ p, hne p⟩, Φ.continuous.subtype_mk _⟩
  let f₀ : C(ℝ, ℂ) := ⟨fun t => (Real.log c : ℂ) + 2 * Real.pi * Complex.I * t, by fun_prop⟩
  have hf₀ : ∀ t : ℝ, Complex.exp (f₀ t) = c * Complex.exp (2 * Real.pi * Complex.I * t) := by
    intro t
    show Complex.exp ((Real.log c : ℂ) + 2 * Real.pi * Complex.I * t) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]
  have hexp : ∀ z : ℂ, Complex.exp (-z) = (Complex.exp z)⁻¹ := fun z => Complex.exp_neg z
  have H_0 : ∀ t : ℝ, Φ' (0, t) =
      (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) (f₀ t) := by
    intro t
    apply Subtype.ext
    show Φ (0, t) = Complex.exp (f₀ t)
    rw [h0, hf₀]
  let L := Complex.isCoveringMap_exp.liftHomotopy Φ' f₀ H_0
  have hL : ∀ p, Complex.exp (L p) = Φ p := by
    intro p
    have := congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts Φ' f₀ H_0) p
    exact congr_arg Subtype.val this
  have hL0 : ∀ t : ℝ, L (0, t) = f₀ t := fun t =>
    Complex.isCoveringMap_exp.liftHomotopy_zero Φ' f₀ H_0 t
  have hLc : Continuous L := L.continuous
  -- the winding number is constant along the homotopy
  have hD : (L (1, 1) - L (1, 0)) = L (0, 1) - L (0, 0) := by
    have := exp_const_aux (S := unitInterval) (fun s => L (s, 1) - L (s, 0))
      (by fun_prop) (fun s => by
        rw [Complex.exp_sub, hL, hL, show (1 : ℝ) = 0 + 1 by norm_num, hper,
          div_self (hne _)]) 1 0
    exact this
  -- along the final map, the lift is a fixed integer translate of the standard lift
  have hE : ∀ t : ℝ, Complex.exp (L (1, t) - ((Real.log c : ℂ) + -(2 * Real.pi * Complex.I * t)))
      = 1 := by
    intro t
    rw [Complex.exp_sub, hL, h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hc]
    exact div_self (mul_ne_zero (by exact_mod_cast hc.ne') (Complex.exp_ne_zero _))
  have hE' := exp_const_aux (S := ℝ)
    (fun t => L (1, t) - ((Real.log c : ℂ) + -(2 * Real.pi * Complex.I * t)))
    (by fun_prop) hE 1 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero] at hE'
  rw [hL0, hL0] at hD
  have h2 : (L (1, 1) - L (1, 0)) = -(2 * Real.pi * Complex.I) := by
    linear_combination hE'
  have h3 : (f₀ 1 - f₀ 0) = 2 * Real.pi * Complex.I := by
    show ((Real.log c : ℂ) + 2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ)) -
      ((Real.log c : ℂ) + 2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) = _
    simp
  rw [h3, h2] at hD
  have h4 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have : (4 * Real.pi * Complex.I : ℂ) = 0 := by linear_combination -hD
  apply h4
  linear_combination (1 / 2 : ℂ) * this

noncomputable def sc (r₁ r₂ a : ℝ) : ℝ := 1 + (r₂ - 1) / (r₁ - 1) * (a - 1)

noncomputable def rm (r₁ r₂ : ℝ) (z : ℂ) : ℂ := ((sc r₁ r₂ ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

lemma sc_mem {r₁ r₂ a : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) (ha : 1 < a) (ha' : a < r₁) :
    1 < sc r₁ r₂ a ∧ sc r₁ r₂ a < r₂ := by
  have hk : 0 < (r₂ - 1) / (r₁ - 1) := div_pos (by linarith) (by linarith)
  have hk' : (r₂ - 1) / (r₁ - 1) * (r₁ - 1) = r₂ - 1 :=
    div_mul_cancel₀ _ (by linarith)
  unfold sc
  constructor
  · nlinarith
  · nlinarith

lemma rm_norm {r₁ r₂ : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) {z : ℂ} (hz : z ∈ Ann r₁) :
    ‖rm r₁ r₂ z‖ = sc r₁ r₂ ‖z‖ := by
  have hpos : 0 < ‖z‖ := by linarith [hz.1]
  have := sc_mem h₁ h₂ hz.1 hz.2
  unfold rm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
    apply div_nonneg <;> linarith)]
  field_simp

lemma rm_mem {r₁ r₂ : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) {z : ℂ} (hz : z ∈ Ann r₁) :
    rm r₁ r₂ z ∈ Ann r₂ := by
  show 1 < ‖rm r₁ r₂ z‖ ∧ ‖rm r₁ r₂ z‖ < r₂
  rw [rm_norm h₁ h₂ hz]
  exact sc_mem h₁ h₂ hz.1 hz.2

lemma sc_inv {r₁ r₂ : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) (a : ℝ) :
    sc r₂ r₁ (sc r₁ r₂ a) = a := by
  have h1 : r₁ - 1 ≠ 0 := by linarith
  have h2 : r₂ - 1 ≠ 0 := by linarith
  unfold sc
  field_simp
  ring

lemma rm_rm {r₁ r₂ : ℝ} (h₁ : 1 < r₁) (h₂ : 1 < r₂) {z : ℂ} (hz : z ∈ Ann r₁) :
    rm r₂ r₁ (rm r₁ r₂ z) = z := by
  have hpos : 0 < ‖z‖ := by linarith [hz.1]
  have := sc_mem h₁ h₂ hz.1 hz.2
  have hs : 0 < sc r₁ r₂ ‖z‖ := by linarith
  have hw := rm_norm h₁ h₂ hz
  show ((sc r₂ r₁ ‖rm r₁ r₂ z‖ / ‖rm r₁ r₂ z‖ : ℝ) : ℂ) * rm r₁ r₂ z = z
  rw [hw, sc_inv h₁ h₂]
  unfold rm
  rw [← mul_assoc, ← Complex.ofReal_mul]
  have : ‖z‖ / sc r₁ r₂ ‖z‖ * (sc r₁ r₂ ‖z‖ / ‖z‖) = 1 := by field_simp
  rw [this]
  simp

lemma rm_cont (r₁ r₂ : ℝ) :
    Continuous (fun z : Ann r₁ => rm r₁ r₂ (z : ℂ)) := by
  unfold rm sc
  have hne : ∀ z : Ann r₁, ‖(z : ℂ)‖ ≠ 0 := fun z => by
    have := z.2.1
    linarith
  refine Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_subtype_val
  refine Continuous.div ?_ (by fun_prop) hne
  fun_prop

noncomputable def radH (r₁ r₂ : ℝ) (h₁ : 1 < r₁) (h₂ : 1 < r₂) : Ann r₁ ≃ₜ Ann r₂ where
  toFun z := ⟨rm r₁ r₂ z, rm_mem h₁ h₂ z.2⟩
  invFun z := ⟨rm r₂ r₁ z, rm_mem h₂ h₁ z.2⟩
  left_inv z := Subtype.ext (rm_rm h₁ h₂ z.2)
  right_inv z := Subtype.ext (rm_rm h₂ h₁ z.2)
  continuous_toFun := (rm_cont r₁ r₂).subtype_mk _
  continuous_invFun := (rm_cont r₂ r₁).subtype_mk _

lemma conj_mem {r : ℝ} {z : ℂ} (hz : z ∈ Ann r) : (starRingEnd ℂ) z ∈ Ann r := by
  simpa [Ann] using hz

noncomputable def conjH (r : ℝ) : Ann r ≃ₜ Ann r where
  toFun z := ⟨(starRingEnd ℂ) z, conj_mem z.2⟩
  invFun z := ⟨(starRingEnd ℂ) z, conj_mem z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _

theorem OMA.solution : type_of% @OMA.S_mo_56485.main := by
  intro r₁ r₂ h₁ h₂
  refine ⟨radH r₁ r₂ h₁ h₂, (radH r₁ r₂ h₁ h₂).trans (conjH r₂), ?_⟩
  rintro ⟨H⟩
  set ρ : ℝ := (1 + r₁) / 2 with hρ
  have hρ1 : 1 < ρ := by rw [hρ]; linarith
  have hρ2 : ρ < r₁ := by rw [hρ]; linarith
  have hψmem : ∀ t : ℝ, (ρ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) ∈ Ann r₁ := by
    intro t
    show 1 < ‖(ρ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ ∧ _ < r₁
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    simp only [mul_one]
    exact ⟨hρ1, hρ2⟩
  let ψ : C(ℝ, Ann r₁) := ⟨fun t => ⟨_, hψmem t⟩, by fun_prop⟩
  let c0 : ℝ := sc r₁ r₂ ρ
  have hc0 : 0 < c0 := by
    have := sc_mem h₁ h₂ hρ1 hρ2
    show 0 < sc r₁ r₂ ρ
    linarith
  let Φ : C(unitInterval × ℝ, ℂ) :=
    ⟨fun p => ((H (p.1, ψ p.2) : Ann r₂) : ℂ), by fun_prop⟩
  have hn : ∀ t : ℝ, ‖((ψ t : Ann r₁) : ℂ)‖ = ρ := by
    intro t
    show ‖(ρ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)‖ = ρ
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), mul_one]
  have hf : ∀ t : ℝ, ((radH r₁ r₂ h₁ h₂ (ψ t) : Ann r₂) : ℂ) =
      c0 * Complex.exp (2 * Real.pi * Complex.I * t) := by
    intro t
    show rm r₁ r₂ ((ψ t : Ann r₁) : ℂ) = _
    unfold rm
    rw [hn t]
    show ((sc r₁ r₂ ρ / ρ : ℝ) : ℂ) * ((ρ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) *
      Complex.I)) = c0 * Complex.exp (2 * Real.pi * Complex.I * t)
    have h3 : ((sc r₁ r₂ ρ / ρ : ℝ) : ℂ) * (ρ : ℂ) = c0 := by
      rw [← Complex.ofReal_mul]
      congr 1
      exact div_mul_cancel₀ _ (by linarith)
    rw [← mul_assoc, h3]
    congr 2
    push_cast
    ring
  refine key_aux c0 hc0 Φ ?_ ?_ ?_ ?_
  · intro p
    have := (H (p.1, ψ p.2)).2.1
    intro h0
    have h00 : ((H (p.1, ψ p.2) : Ann r₂) : ℂ) = 0 := h0
    rw [h00] at this
    simp at this
    linarith
  · intro s t
    have : ψ (t + 1) = ψ t := by
      apply Subtype.ext
      show (ρ : ℂ) * Complex.exp (((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I) =
        (ρ : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
      congr 1
      have : (((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I) =
          (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    show ((H (s, ψ (t + 1)) : Ann r₂) : ℂ) = ((H (s, ψ t) : Ann r₂) : ℂ)
    rw [this]
  · intro t
    show ((H (0, ψ t) : Ann r₂) : ℂ) = _
    rw [H.apply_zero]
    exact hf t
  · intro t
    show ((H (1, ψ t) : Ann r₂) : ℂ) = _
    rw [H.apply_one]
    show (starRingEnd ℂ) ((radH r₁ r₂ h₁ h₂ (ψ t) : Ann r₂) : ℂ) = _
    rw [hf t, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring_nf
