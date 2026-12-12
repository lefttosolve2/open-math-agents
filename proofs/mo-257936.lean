import OMAStatements.S_mo_257936
import Mathlib
open OMA.S_mo_257936
-- Credit: @pankajarm

noncomputable def dE (i : ZMod 4) : ℂ := Complex.I ^ i.val

theorem I_pow_mod (m : ℕ) : Complex.I ^ (m % 4) = Complex.I ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]

theorem dE_add (i j : ZMod 4) :
    dE (i + j) = dE i * dE j := by
  unfold dE
  rw [ZMod.val_add, I_pow_mod, pow_add]

theorem dE_zero : dE 0 = 1 := by
  simp [dE]

theorem dE_four (i : ZMod 4) : dE i ^ 4 = 1 := by
  unfold dE
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

theorem dE_neg_mul (i : ZMod 4) :
    dE (-i) * dE i = 1 := by
  rw [← dE_add, neg_add_cancel, dE_zero]

theorem dE_sq (i : ZMod 4) :
    dE (-i) ^ 2 = dE i ^ 2 := by
  have h1 := dE_neg_mul i
  have h2 := dE_four i
  calc dE (-i) ^ 2
      = dE (-i) ^ 2 * dE i ^ 4 := by rw [h2, mul_one]
    _ = (dE (-i) * dE i) ^ 2 * dE i ^ 2 := by ring
    _ = _ := by rw [h1]; ring

noncomputable def dF : DihedralGroup 4 → Module.End ℂ V
  | .r i => (dE i • LinearMap.fst ℂ ℂ ℂ).prod
      (dE (-i) • LinearMap.snd ℂ ℂ ℂ)
  | .sr i => (dE (-i) • LinearMap.snd ℂ ℂ ℂ).prod
      (dE i • LinearMap.fst ℂ ℂ ℂ)

theorem dF_r (i : ZMod 4) (x : V) :
    dF (.r i) x =
      (dE i * x.1, dE (-i) * x.2) := rfl

theorem dF_sr (i : ZMod 4) (x : V) :
    dF (.sr i) x =
      (dE (-i) * x.2, dE i * x.1) := rfl

noncomputable def dFm : DihedralGroup 4 →* Module.End ℂ V where
  toFun := dF
  map_one' := by
    show dF (DihedralGroup.r 0) = 1
    refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;>
      simp only [dF_r, dE_zero, neg_zero, one_mul,
        Module.End.one_apply]
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;>
      refine LinearMap.ext fun x => Prod.ext ?_ ?_ <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Module.End.mul_apply, dF_r,
        dF_sr] <;>
      rw [← mul_assoc, ← dE_add] <;>
      congr 2 <;> ring

noncomputable def dRho : DihedralGroup 4 →* (V ≃ₗ[ℂ] V) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp
    dFm.toHomUnits

theorem dRho_apply (g : DihedralGroup 4) (x : V) :
    dRho g x = dF g x := rfl

def dR : Subgroup (DihedralGroup 4) where
  carrier := {g | g = 1 ∨ g = .sr 0}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (by rw [DihedralGroup.sr_mul_sr, sub_self]; rfl)
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (DihedralGroup.inv_sr 0)


theorem dE_one : dE 1 = Complex.I := by
  have : (1 : ZMod 4).val = 1 := rfl
  simp [dE, this]

theorem dE_neg_one : dE (-1) = -Complex.I := by
  have h := dE_neg_mul 1
  rw [dE_one] at h
  have : dE (-1) = dE (-1) * (Complex.I * -Complex.I) := by
    simp
  rw [this, ← mul_assoc, h, one_mul]

theorem dE_eq_one (i : ZMod 4) (h : dE i = 1) : i = 0 := by
  fin_cases i
  · rfl
  · exfalso
    have : dE 1 = 1 := h
    rw [dE_one] at this
    have := congrArg Complex.im this
    simp at this
  · exfalso
    have h2 : dE 2 = 1 := h
    have : (2 : ZMod 4).val = 2 := rfl
    simp [dE, this] at h2
    norm_num at h2
  · exfalso
    have h3 : dE (-1) = 1 := h
    rw [dE_neg_one] at h3
    have := congrArg Complex.im h3
    simp at this

theorem sat_sub (p : V)
    (hp : p ∈ sat dRho dR) :
    p.1 ^ 2 = p.2 ^ 2 := by
  obtain ⟨g, x, hx, rfl⟩ := hp
  have hfix := hx (.sr 0) (Or.inr rfl)
  rw [dRho_apply, dF_sr, neg_zero,
    dE_zero, one_mul, one_mul] at hfix
  have h12 : x.2 = x.1 := congrArg Prod.fst hfix
  rcases g with i | i
  · rw [dRho_apply, dF_r]
    simp only [mul_pow, dE_sq, h12]
  · rw [dRho_apply, dF_sr]
    simp only [mul_pow, dE_sq, h12]

theorem free :
    ∃ f : MvPolynomial (Fin 2) ℂ, f ≠ 0 ∧ ∀ x : V,
      MvPolynomial.eval (![x.1,x.2]) f ≠ 0 →
        ∀ g : DihedralGroup 4, dRho g x = x → g = 1 := by
  refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 1 ^ 4),
    ?_, ?_⟩
  · intro hf
    have := congrArg (MvPolynomial.eval ![(1 : ℂ), 2]) hf
    simp at this
    norm_num at this
  · intro x hx g hg
    have hx' : x.1 * x.2 * (x.1 ^ 4 - x.2 ^ 4) ≠ 0 := by simpa using hx
    have hz : x.1 ≠ 0 := fun h => hx' (by rw [h]; ring)
    have h4 : x.1 ^ 4 - x.2 ^ 4 ≠ 0 := fun h => hx' (by rw [h]; ring)
    rcases g with i | i
    · rw [dRho_apply, dF_r] at hg
      have h1 : dE i * x.1 = 1 * x.1 := by
        rw [one_mul]; exact congrArg Prod.fst hg
      have := dE_eq_one i (mul_right_cancel₀ hz h1)
      rw [this]; rfl
    · exfalso
      rw [dRho_apply, dF_sr] at hg
      have h1 : dE (-i) * x.2 = x.1 := congrArg Prod.fst hg
      apply h4
      rw [← h1, mul_pow, dE_four, one_mul, sub_self]

theorem fixU (t : ℝ) :
    ∀ r ∈ dR, dRho r (t • ((1 : ℂ), (1 : ℂ))) =
      t • ((1 : ℂ), (1 : ℂ)) := by
  rintro r (rfl | rfl)
  · rw [map_one]; rfl
  · rw [dRho_apply, dF_sr, neg_zero, dE_zero]
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257936.main) := by
  intro h
  have hu : HasDerivAt (fun t : ℝ => t • ((1 : ℂ), (1 : ℂ))) ((1 : ℂ), (1 : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const ((1 : ℂ), (1 : ℂ))
  have hv : HasDerivAt (fun t : ℝ => t • (dE (-1), dE 1))
      (dE (-1), dE 1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const
      (dE (-1), dE 1)
  have hsv : ∀ t : ℝ, t • (dE (-1), dE 1) ∈
      sat dRho dR := by
    intro t
    refine ⟨.sr 1, _, fixU t, ?_⟩
    rw [dRho_apply, dF_sr]
    refine Prod.ext ?_ ?_ <;> simp [Complex.real_smul, mul_comm]
  have hsu : ∀ t : ℝ, t • ((1 : ℂ), (1 : ℂ)) ∈
      sat dRho dR := by
    intro t
    exact ⟨1, _, fixU t, by rw [map_one]; rfl⟩
  have key := h (DihedralGroup 4) dRho free
    dR 0 ⟨1, 0, fun _ _ => map_zero _, map_zero _⟩
    ((1 : ℂ), (1 : ℂ)) (dE (-1), dE 1)
    ⟨_, by simp, hu, Filter.Eventually.of_forall hsu⟩
    ⟨_, by simp, hv, Filter.Eventually.of_forall hsv⟩
  obtain ⟨c, hc0, hd, hev⟩ := key
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd
  set q : V → ℂ := fun y => y.1 ^ 2 - y.2 ^ 2 with hq
  have hqc : Continuous q := by fun_prop
  have hlim := (hqc.tendsto _).comp hd
  have hev' : ∀ᶠ t in nhdsWithin (0:ℝ) {0}ᶜ,
      (q ∘ fun t => t⁻¹ • (c (0 + t) - c 0)) t = 0 := by
    filter_upwards [nhdsWithin_le_nhds hev] with t ht
    have := sat_sub _ ht
    simp only [Function.comp_apply, hq, hc0, zero_add, sub_zero, Prod.smul_fst, Prod.smul_snd,
      Complex.real_smul, mul_pow, this, sub_self]
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev'.mono fun t ht => ht.symm))
  simp only [hq, Prod.fst_add, Prod.snd_add, dE_one,
    dE_neg_one] at h0
  have := congrArg Complex.im h0
  simp [sq] at this
  norm_num at this
