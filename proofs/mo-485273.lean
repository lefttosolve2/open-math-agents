import OMAStatements.S_mo_485273

namespace OMA.X_mo_485273
open Finset Set
noncomputable section

def cosRat (x : ℝ) : Prop := ∃ q : ℚ, x = Real.cos ((q : ℝ) * Real.pi)

lemma integral_twice_of_cosRat {x : ℝ} (h : cosRat x) : IsIntegral ℤ (2 * x) := by
  obtain ⟨q, rfl⟩ := h
  exact Real.isIntegral_two_mul_cos_rat_mul_pi q

lemma integral_zero_of_norms {K : Type*} [Field K] [NumberField K]
    {z : K} (hz : IsIntegral ℤ z) (h : ∀ σ : K →+* ℂ, ‖σ z‖ ≤ 1)
    (σ : K →+* ℂ) (hs : ‖σ z‖ < 1) : z = 0 := by
  by_contra hz0
  have hhouse : NumberField.house z ≤ 1 := by
    rw [NumberField.house_eq_sup']
    have H : Finset.univ.sup' Finset.univ_nonempty (fun φ : K →+* ℂ => ‖φ z‖₊) ≤ 1 :=
      Finset.sup'_le _ _ (fun φ _ => h φ)
    exact_mod_cast H
  have H := NumberField.norm_norm_le_norm_mul_house_pow z σ
  have hB : NumberField.house z ^ (Module.finrank ℚ K - 1) ≤ 1 :=
    pow_le_one₀ (NumberField.house_nonneg _) hhouse
  have hnorm : ‖Algebra.norm ℚ z‖ < 1 :=
    H.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hB).trans_lt hs)
  have hnz : Algebra.norm ℚ z ≠ 0 := Algebra.norm_ne_zero_iff.mpr hz0
  obtain ⟨k, hk⟩ := (Algebra.isIntegral_norm ℚ hz).exists_int_iff_exists_rat.mp ⟨_, rfl⟩
  rw [hk, ← Rat.norm_cast_real, Rat.cast_intCast, Real.norm_eq_abs] at hnorm
  have hk0 : k ≠ 0 := by rintro rfl; exact hnz (by simpa using hk)
  have hkB : (|k| : ℤ) < 1 := by exact_mod_cast hnorm
  have := abs_lt.mp hkB
  omega

lemma prod_squares_lt_one {n : ℕ} (hn : 4 < n) (x : Fin n → ℝ)
    (hx : ∑ i, (x i)^2 = 4) : ∏ i, (x i)^2 < 1 := by
  have hnR : (4:ℝ) < n := by exact_mod_cast hn
  have hnz : 0 < (n:ℝ) := by linarith
  have H := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1:ℝ))
    (fun i => (x i)^2) (by simp) (by simpa using (show 0 < n by omega)) (fun _ _ => sq_nonneg _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, Real.rpow_one, one_mul, hx] at H
  by_contra! h
  have hh := Real.one_le_rpow h (inv_nonneg.mpr hnz.le)
  have hd : (4:ℝ) / n < 1 := (div_lt_one hnz).2 hnR
  linarith

-- Conjugates of twice a rational-angle cosine are real sums of a root of unity and its inverse.
lemma squares_of_cosRat {n : ℕ} (u : Fin n → ℝ) (hu : ∑ i, (u i)^2 = 1)
    (hc : ∀ i, cosRat (u i)) :
    (4 < n → ∃ i, u i = 0) ∧
    ∀ i, IsIntegral ℤ (2 * (u i)^2) → (u i)^2 = 0 ∨ (u i)^2 = 1/2 ∨ (u i)^2 = 1 := by
  classical
  have hc_copy := hc
  choose q hq using hc
  let roots (i : Fin n) : ℂ := Complex.exp ((q i : ℂ) * (Real.pi : ℂ) * Complex.I)
  let K := IntermediateField.adjoin ℚ (Set.range roots)
  have hfindim : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (Complex.isIntegral_exp_rat_mul_pi_mul_I (q i)).tower_top)
  letI : NumberField K := ⟨⟩
  let ζ (i : Fin n) : K := ⟨roots i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let a (i : Fin n) : K := ζ i + (ζ i)⁻¹
  have ha (i : Fin n) : (a i : ℂ) = ((2 * u i : ℝ) : ℂ) := by
    rw [hq i, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos.eq_1]
    change roots i + (roots i)⁻¹ = (↑(2:ℝ) : ℂ) * _
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero]
    simp [roots, ← Complex.exp_neg, neg_mul]
  have haint (i : Fin n) : IsIntegral ℤ (a i) := by
    apply (isIntegral_algebraMap_iff (B := ℂ) Subtype.val_injective).mp
    rw [IntermediateField.algebraMap_apply, ha]
    exact (integral_twice_of_cosRat (hc_copy i)).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  have hsum : ∑ i, (a i)^2 = 4 := by
    apply K.val.injective
    rw [map_sum, map_ofNat]
    simp_rw [map_pow]
    change (∑ i, ((a i : ℂ))^2) = (4:ℂ)
    simp_rw [ha, ← Complex.ofReal_pow]
    rw [← Complex.ofReal_sum]
    norm_cast
    simp_rw [mul_pow]
    rw [← Finset.mul_sum, hu]
    norm_num
  let b (σ : K →+* ℂ) (i : Fin n) : ℝ := 2 * (σ (ζ i)).re
  have hb (σ : K →+* ℂ) (i : Fin n) : σ (a i) = (b σ i : ℂ) := by
    have hz : (ζ i) ^ (2 * (q i).den) = 1 := by
      apply Subtype.val_injective
      simpa [ζ, roots, IntermediateField.coe_pow] using
        Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den (q i)
    have hp : ‖σ (ζ i)‖ ^ (2 * (q i).den) = 1 := by
      rw [← norm_pow, ← map_pow, hz, map_one, norm_one]
    have hn : 2 * (q i).den ≠ 0 := by positivity
    have hnorm := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).mp hp
    simp only [a, map_add, map_inv₀, Complex.inv_eq_conj hnorm, Complex.add_conj, b]
  have hbsum (σ : K →+* ℂ) : ∑ i, (b σ i)^2 = 4 := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← hb, ← map_pow]
    rw [← map_sum, hsum, map_ofNat]
  constructor
  · intro hn
    by_contra! hu0
    let z : K := ∏ i, (a i)^2
    have h0 : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by
      intro h
      have h' := ha i
      rw [h] at h'
      simpa [hu0 i] using h')
    have hI : IsIntegral ℤ z := IsIntegral.prod (fun i => (a i)^2) (fun i _ => (haint i).pow 2)
    obtain ⟨σ, hσ⟩ := NumberField.exists_conjugate_one_le_norm (K := K)
      (α := ⟨z, hI⟩) (fun h => h0 (congrArg Subtype.val h))
    have hval : σ z = ((∏ i, (b σ i)^2 : ℝ) : ℂ) := by
      simp only [z, map_prod, map_pow, hb, Complex.ofReal_prod, Complex.ofReal_pow]
    change 1 ≤ ‖σ z‖ at hσ
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _)] at hσ
    exact (prod_squares_lt_one hn (b σ) (hbsum σ)).not_ge hσ
  · intro i hI
    let z : K := (a i)^2 / 2 - 1
    have hcast : (z : ℂ) = ((2 * (u i)^2 - 1 : ℝ) : ℂ) := by
      change K.val ((a i)^2 / 2 - 1) = _
      rw [map_sub, map_div₀, map_pow, map_ofNat, map_one]
      change (a i : ℂ)^2 / 2 - 1 = _
      rw [ha]
      push_cast
      ring
    have hZI : IsIntegral ℤ z := by
      apply (isIntegral_algebraMap_iff (B := ℂ) Subtype.val_injective).mp
      rw [IntermediateField.algebraMap_apply, hcast]
      exact (hI.sub isIntegral_one).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
    have hnorm (σ : K →+* ℂ) : ‖σ z‖ ≤ 1 := by
      have hval : σ z = (((b σ i)^2 / 2 - 1 : ℝ) : ℂ) := by
        simp only [z, map_sub, map_div₀, map_pow, map_ofNat, map_one, hb]
        push_cast
        rfl
      have hB : (b σ i)^2 ≤ 4 := by
        rw [← hbsum σ]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (b σ j)) (Finset.mem_univ i)
      rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [sq_nonneg (b σ i)]
    have hB : (u i)^2 ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    by_cases h0 : (u i)^2 = 0
    · exact Or.inl h0
    by_cases h1 : (u i)^2 = 1
    · exact Or.inr (Or.inr h1)
    have hval : ‖K.val.toRingHom z‖ < 1 := by
      change ‖(z : ℂ)‖ < 1
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have hl : 0 < (u i)^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have hr : (u i)^2 < 1 := lt_of_le_of_ne hB h1
      constructor <;> linarith
    have hz0 := integral_zero_of_norms hZI hnorm K.val.toRingHom hval
    rw [hz0] at hcast
    have he : 2 * (u i)^2 - 1 = 0 := Complex.ofReal_eq_zero.mp hcast.symm
    exact Or.inr (Or.inl (by linarith))

end
end OMA.X_mo_485273

namespace OMA.X_mo_485273

open Matrix Finset Set
open scoped Topology
open Filter

noncomputable section

abbrev V (n : ℕ) := Fin n → ℝ
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

variable {n : ℕ}

def e (i : Fin n) : V n := Pi.single i 1

def unit (x : V n) : Prop := x ⬝ᵥ x = 1

lemma dot_sq (x : V n) : x ⬝ᵥ x = ∑ i, (x i)^2 := by
  simp [dotProduct, pow_two]

lemma e_unit (i : Fin n) : unit (e i) := by
  simp [unit, e]

lemma dot_e (x : V n) (i : Fin n) : x ⬝ᵥ e i = x i := dotProduct_single_one _ _

lemma e_dot (i : Fin n) (x : V n) : e i ⬝ᵥ x = x i := by
  rw [dotProduct_comm, dot_e]

lemma ext_action {A B : Matrix (Fin n) (Fin n) ℝ} (h : ∀ x, A *ᵥ x = B *ᵥ x) :
    A = B := by
  ext i j
  have H := congrFun (h (e j)) i
  simpa [e, mulVec, dotProduct_single_one] using H

lemma preserving_orthogonal (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x y, (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y) :
    A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  apply (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
  ext i j
  have H := h (e i) (e j)
  simp only [e_dot, e, mulVec, dotProduct_single_one] at H
  simpa [mul_apply, dotProduct, one_apply, Pi.single_apply, eq_comm,
    Matrix.transpose_apply] using H

lemma orthogonal_preserving (A : O n) (x y : V n) :
    ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) ⬝ᵥ ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) = x ⬝ᵥ y := by
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, dotProduct_comm]

lemma dot_bilinear_add (a b : ℝ) (u v x : V n) :
    (a • u + b • v) ⬝ᵥ x = a * (u ⬝ᵥ x) + b * (v ⬝ᵥ x) := by
  simp [add_dotProduct, smul_dotProduct]

def refMat (u : V n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2:ℝ) • Matrix.vecMulVec u u

lemma refMat_action (u x : V n) :
    refMat u *ᵥ x = x - (2 * (u ⬝ᵥ x)) • u := by
  ext i
  simp [refMat, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  ring

lemma refMat_preserving {u : V n} (hu : unit u) (x y : V n) :
    (refMat u *ᵥ x) ⬝ᵥ (refMat u *ᵥ y) = x ⬝ᵥ y := by
  change u ⬝ᵥ u = 1 at hu
  rw [refMat_action, refMat_action]
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hu]
  rw [dotProduct_comm x u]
  ring

def ref (u : V n) (hu : unit u) : O n :=
  ⟨refMat u, preserving_orthogonal _ (refMat_preserving hu)⟩

def Root (K : Subgroup (O n)) (u : V n) : Prop :=
  ∃ h : unit u, ref u h ∈ K

lemma ref_eq_iff {K : Subgroup (O n)} {u : V n} (h : unit u) :
    Root K u ↔ ref u h ∈ K := by
  simp [Root, h]

lemma ref_e_entries (i j k : Fin n) :
    let z := (ref (e i) (e_unit i) : Matrix (Fin n) (Fin n) ℝ) j k
    z = 0 ∨ z = 1 ∨ z = -1 := by
  change refMat (e i) j k = 0 ∨ refMat (e i) j k = 1 ∨ refMat (e i) j k = -1
  simp only [refMat, Matrix.sub_apply, one_apply, Matrix.smul_apply, vecMulVec_apply, e, Pi.single_apply,
    smul_eq_mul]
  split_ifs <;> norm_num <;> aesop

lemma unit_mix {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0)
    {a b : ℝ} (hab : a^2 + b^2 = 1) : unit (a • u + b • v) := by
  have h' : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h
  unfold unit at *
  rw [dot_bilinear_add, dotProduct_comm u, dotProduct_comm v,
    dot_bilinear_add, dot_bilinear_add, hu, hv, h, h']
  nlinarith

def mix (u v : V n) (t : ℝ) : V n :=
  Real.cos t • u + Real.sin t • v

lemma mix_unit {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0) (t : ℝ) :
    unit (mix u v t) :=
  unit_mix hu hv h (by linarith [Real.sin_sq_add_cos_sq t])

def rotMat (u v : V n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos t - 1) • (Matrix.vecMulVec u u + Matrix.vecMulVec v v) +
    Real.sin t • (Matrix.vecMulVec v u - Matrix.vecMulVec u v)

lemma rotMat_action (u v x : V n) (t : ℝ) :
    rotMat u v t *ᵥ x =
      x + (((Real.cos t - 1) * (u ⬝ᵥ x) - Real.sin t * (v ⬝ᵥ x)) • u) +
        (((Real.cos t - 1) * (v ⬝ᵥ x) + Real.sin t * (u ⬝ᵥ x)) • v) := by
  ext i
  simp [rotMat, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  ring

lemma rotMat_preserving {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0)
    (t : ℝ) (x y : V n) :
    (rotMat u v t *ᵥ x) ⬝ᵥ (rotMat u v t *ᵥ y) = x ⬝ᵥ y := by
  have h' : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h
  unfold unit at hu hv
  rw [rotMat_action, rotMat_action]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hu, hv, h, h']
  rw [dotProduct_comm x u, dotProduct_comm x v]
  have ht := Real.sin_sq_add_cos_sq t
  linear_combination (u ⬝ᵥ x) * (u ⬝ᵥ y) * ht + (v ⬝ᵥ x) * (v ⬝ᵥ y) * ht

def rot (u v : V n) (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0) (t : ℝ) : O n :=
  ⟨rotMat u v t, preserving_orthogonal _ (rotMat_preserving hu hv h t)⟩

lemma rot_dot_u {u v : V n} (hu : unit u) (h : u ⬝ᵥ v = 0) (x : V n) (t : ℝ) :
    u ⬝ᵥ (rotMat u v t *ᵥ x) = Real.cos t * (u ⬝ᵥ x) - Real.sin t * (v ⬝ᵥ x) := by
  change u ⬝ᵥ u = 1 at hu
  rw [rotMat_action]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hu, h]
  ring

lemma rot_dot_v {u v : V n} (hv : unit v) (h : u ⬝ᵥ v = 0) (x : V n) (t : ℝ) :
    v ⬝ᵥ (rotMat u v t *ᵥ x) = Real.sin t * (u ⬝ᵥ x) + Real.cos t * (v ⬝ᵥ x) := by
  change v ⬝ᵥ v = 1 at hv
  rw [rotMat_action]
  have h' : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hv, h']
  ring

lemma rot_add {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0)
    (s t : ℝ) : rot u v hu hv h (s+t) = rot u v hu hv h s * rot u v hu hv h t := by
  apply Subtype.ext
  apply ext_action
  intro x
  change rotMat u v (s+t) *ᵥ x = (rotMat u v s * rotMat u v t) *ᵥ x
  rw [← mulVec_mulVec, rotMat_action u v (rotMat u v t *ᵥ x),
    rot_dot_u hu h, rot_dot_v hv h, rotMat_action, rotMat_action, Real.cos_add, Real.sin_add]
  ext i
  simp
  ring

lemma rot_zero {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0) :
    rot u v hu hv h 0 = 1 := by
  apply Subtype.ext
  simp [rot, rotMat]

lemma rot_period {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0) (t : ℝ) (k : ℤ) :
    rot u v hu hv h (t + k * (2 * Real.pi)) = rot u v hu hv h t := by
  apply Subtype.ext
  simp [rot, rotMat, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma rot_cont {α : Type*} [TopologicalSpace α]
    {u v : α → V n} {t : α → ℝ} (hu : ∀ x, unit (u x)) (hv : ∀ x, unit (v x))
    (h : ∀ x, u x ⬝ᵥ v x = 0) (cu : Continuous u) (cv : Continuous v)
    (ct : Continuous t) :
    Continuous (fun x => rot (u x) (v x) (hu x) (hv x) (h x) (t x)) := by
  apply Continuous.subtype_mk
  change Continuous (fun x => rotMat (u x) (v x) (t x))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [rotMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    vecMulVec_apply, smul_eq_mul]
  fun_prop

lemma rot_on_u {u v : V n} (hu : unit u) (h : u ⬝ᵥ v = 0) (t : ℝ) :
    rotMat u v t *ᵥ u = mix u v t := by
  have h' : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h
  change u ⬝ᵥ u = 1 at hu
  rw [rotMat_action, hu, h']
  ext i
  simp [mix]
  ring

lemma ref_mul_eq_rot {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0)
    (t : ℝ) :
    ref (mix u v t) (mix_unit hu hv h t) * ref u hu = rot u v hu hv h (2*t) := by
  apply Subtype.ext
  apply ext_action
  intro x
  change (refMat (mix u v t) * refMat u) *ᵥ x = rotMat u v (2*t) *ᵥ x
  have hu' : u ⬝ᵥ u = 1 := hu
  rw [← mulVec_mulVec, refMat_action (mix u v t), refMat_action u, rotMat_action]
  simp only [mix, dot_bilinear_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu', h,
    (dotProduct_comm v u).trans h]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.cos_two_mul,
    Real.sin_two_mul]
  linear_combination (-2 * (v ⬝ᵥ x) * v i) * (Real.sin_sq_add_cos_sq t)

lemma conj_ref {u : V n} (hu : unit u) (A : O n) :
    let w := (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u
    ref w (by change unit ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u); simpa [unit, orthogonal_preserving] using hu) =
      A * ref u hu * A⁻¹ := by
  dsimp
  apply eq_mul_inv_iff_mul_eq.mpr
  apply Subtype.ext
  apply ext_action
  intro x
  change (refMat ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) * (A : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x =
    ((A : Matrix (Fin n) (Fin n) ℝ) * refMat u) *ᵥ x
  simp only [← mulVec_mulVec, refMat_action, orthogonal_preserving, mulVec_sub, mulVec_smul]

lemma root_map {K : Subgroup (O n)} {u : V n} (hr : Root K u) {A : O n} (hA : A ∈ K) :
    Root K ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) := by
  obtain ⟨hu, hR⟩ := hr
  refine ⟨by simpa [unit, orthogonal_preserving] using hu, ?_⟩
  rw [conj_ref hu A]
  exact K.mul_mem (K.mul_mem hA hR) (K.inv_mem hA)

lemma rotations_of_irrational {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    {u v : V n} (hu : unit u) (hv : unit v) (h : u ⬝ᵥ v = 0)
    (hr : Root K u) {θ : ℝ} (hθ : Root K (mix u v θ))
    (hi : Irrational (θ / Real.pi)) : ∀ t, rot u v hu hv h t ∈ K := by
  have hz := rot_zero hu hv h
  let S : AddSubgroup ℝ :=
    { carrier := {t | rot u v hu hv h t ∈ K}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, hz] using K.one_mem
      add_mem' := fun {s t} hs ht => by
        simpa only [Set.mem_ofPred_eq, rot_add hu hv h] using K.mul_mem hs ht
      neg_mem' := fun {t} ht => by
        have he : rot u v hu hv h (-t) = (rot u v hu hv h t)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← rot_add hu hv h, neg_add_cancel, hz]
        simpa only [Set.mem_ofPred_eq, he] using K.inv_mem ht }
  have hS : IsClosed (S : Set ℝ) :=
    hK.preimage (rot_cont (fun _ => hu) (fun _ => hv) (fun _ => h)
      continuous_const continuous_const continuous_id)
  have hθ' : 2 * θ ∈ S := by
    change rot u v hu hv h (2 * θ) ∈ K
    rw [← ref_mul_eq_rot hu hv h]
    exact K.mul_mem ((ref_eq_iff _).mp hθ) ((ref_eq_iff _).mp hr)
  have hπ : 2 * Real.pi ∈ S := by
    change rot u v hu hv h (2 * Real.pi) ∈ K
    have he := rot_period hu hv h 0 1
    simp only [Int.cast_one, one_mul, zero_add, hz] at he
    rw [he]
    exact K.one_mem
  have hi' : Irrational (2 * θ / (2 * Real.pi)) := by
    rwa [mul_div_mul_left _ _ (by norm_num)]
  have hd : Dense (S : Set ℝ) := (dense_addSubgroupClosure_pair_iff.mpr hi').mono
    ((AddSubgroup.closure_le S).2 (Set.pair_subset_iff.mpr ⟨hθ', hπ⟩))
  intro t
  change t ∈ (S : Set ℝ)
  simpa only [hS.closure_eq] using hd t

lemma roots_of_rotations {K : Subgroup (O n)} {u v : V n} {hu : unit u} {hv : unit v}
    {h : u ⬝ᵥ v = 0} (hr : Root K u) (hr' : ∀ t, rot u v hu hv h t ∈ K) (t : ℝ) :
    Root K (mix u v t) := by
  rw [← rot_on_u hu h]
  exact root_map hr (hr' t)

lemma coord_bound {x : V n} (hx : unit x) (i : Fin n) : (x i)^2 ≤ 1 := by
  rw [unit, dot_sq] at hx
  rw [← hx]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

lemma dot_bound {x y : V n} (hx : unit x) (hy : unit y) : (x ⬝ᵥ y)^2 ≤ 1 := by
  have hn : 0 ≤ (y - (x ⬝ᵥ y) • x) ⬝ᵥ (y - (x ⬝ᵥ y) • x) := by
    rw [dot_sq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold unit at hx hy
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, hx, hy, dotProduct_comm y x] at hn
  nlinarith

def orthComponent (x y : V n) : V n :=
  (√(1 - (x ⬝ᵥ y)^2))⁻¹ • (y - (x ⬝ᵥ y) • x)

lemma orthComponent_dot {x y : V n} (hx : unit x) :
    x ⬝ᵥ orthComponent x y = 0 := by
  unfold unit at hx
  simp [orthComponent, dotProduct_smul, dotProduct_sub, hx]

lemma orthComponent_unit {x y : V n} (hx : unit x) (hy : unit y)
    (hd : (x ⬝ᵥ y)^2 < 1) : unit (orthComponent x y) := by
  have hs : 0 < √(1 - (x ⬝ᵥ y)^2) := Real.sqrt_pos.2 (sub_pos.2 hd)
  have hss := Real.sq_sqrt (show 0 ≤ 1 - (x ⬝ᵥ y)^2 by linarith)
  unfold unit at *
  unfold orthComponent
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_sub,
    sub_dotProduct, hx, hy, dotProduct_comm y x]
  field_simp
  nlinarith

lemma mix_orthComponent {x y : V n} (hd : (x ⬝ᵥ y)^2 < 1) :
    mix x (orthComponent x y) (Real.arccos (x ⬝ᵥ y)) = y := by
  let c := x ⬝ᵥ y
  have hc : c^2 < 1 := hd
  have hcos : Real.cos (Real.arccos c) = c :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hs : 0 < √(1 - c^2) := Real.sqrt_pos.2 (sub_pos.2 hc)
  change Real.cos (Real.arccos c) • x + Real.sin (Real.arccos c) •
    ((√(1 - c^2))⁻¹ • (y - c • x)) = y
  rw [hcos, Real.sin_arccos, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  exact add_sub_cancel _ _

lemma irrational_dot_rotations {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    {x y : V n} (hx : unit x) (hy : unit y) (hr : Root K x) (hr' : Root K y)
    (hd : (x ⬝ᵥ y)^2 < 1) (hi : Irrational (Real.arccos (x ⬝ᵥ y) / Real.pi)) :
    ∀ t, rot x (orthComponent x y) hx (orthComponent_unit hx hy hd) (orthComponent_dot hx) t ∈ K :=
  rotations_of_irrational hK _ _ _ hr (by rwa [mix_orthComponent hd]) hi

lemma irrational_small_rat (q : ℚ) (hq : 0 < (q : ℝ)) (hq' : (q : ℝ) < 1/2) :
    Irrational (Real.arccos (q : ℝ) / Real.pi) := by
  rintro ⟨z, hz⟩
  have ha : Real.arccos (q : ℝ) = (z : ℝ) * Real.pi := by
    apply (div_eq_iff Real.pi_ne_zero).mp
    exact hz.symm
  have hc : Real.cos (Real.arccos (q : ℝ)) = (q : ℝ) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hi := Real.isIntegral_two_mul_cos_rat_mul_pi z
  rw [← ha, hc] at hi
  obtain ⟨k, hk⟩ := hi.exists_int_iff_exists_rat.mp ⟨2 * q, by push_cast; rfl⟩
  have hk' : 0 < k ∧ k < 1 := by exact_mod_cast (show (0:ℝ) < (k:ℝ) ∧ (k:ℝ) < 1 by
    constructor <;> linarith)
  omega

lemma exists_angle {a b : ℝ} (h : a^2 + b^2 = 1) :
    ∃ t : ℝ, Real.cos t = a ∧ Real.sin t = b := by
  have hcos : Real.cos (Real.arccos a) = a :=
    Real.cos_arccos (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg b])
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  by_cases hb : 0 ≤ b
  · exact ⟨Real.arccos a, hcos, by simpa [abs_of_nonneg hb] using hsin⟩
  · exact ⟨-Real.arccos a, by simpa using hcos, by simp [hsin, abs_of_neg (lt_of_not_ge hb)]⟩

lemma root_mix_of_pair {K : Subgroup (O n)} {u v : V n} {hu : unit u} {hv : unit v}
    {h : u ⬝ᵥ v = 0} (hr : Root K u) (hr' : ∀ t, rot u v hu hv h t ∈ K)
    {a b : ℝ} (hab : a^2+b^2=1) :
    Root K (a • u + b • v) := by
  obtain ⟨t, ht, ht'⟩ := exists_angle hab
  simpa [mix, ht, ht'] using roots_of_rotations hr hr' t

lemma coord_root_in_circle {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    (he : ∀ i, Root K (e i))
    {u v : V n} {hu : unit u} {hv : unit v} {h : u ⬝ᵥ v = 0}
    (hr : Root K u) (hr' : ∀ t, rot u v hu hv h t ∈ K) :
    ∃ (i : Fin n) (w : V n) (hw : unit w) (hd : e i ⬝ᵥ w = 0),
      ∀ t, rot (e i) w (e_unit i) hw hd t ∈ K := by
  have hex : ∃ i, u i ≠ 0 := by
    by_contra! hh
    simp [unit, dot_sq, hh] at hu
  obtain ⟨i, hi⟩ := hex
  let f := fun t => mix u v t i
  have hfc : Continuous f := by dsimp [f, mix]; fun_prop
  have h0 : f 0 = u i := by simp [f, mix]
  have hπ : f Real.pi = -u i := by simp [f, mix]
  have hmin : 0 < min |u i| (1/2 : ℝ) := lt_min (abs_pos.mpr hi) (by norm_num)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hmin
  have himg : (q : ℝ) ∈ f '' Set.Icc 0 Real.pi := by
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · apply intermediate_value_Icc Real.pi_pos.le hfc.continuousOn
      rw [h0, hπ]
      exact ⟨by linarith, (lt_min_iff.mp (by simpa [abs_of_neg hneg] using hq')).1.le⟩
    · apply intermediate_value_Icc' Real.pi_pos.le hfc.continuousOn
      rw [h0, hπ]
      exact ⟨by linarith, (lt_min_iff.mp (by simpa [abs_of_pos hpos] using hq')).1.le⟩
  obtain ⟨t, _, ht⟩ := himg
  have hdot : e i ⬝ᵥ mix u v t = (q : ℝ) := by rwa [e_dot]
  have hq'' := (lt_min_iff.mp hq').2
  have hd : (e i ⬝ᵥ mix u v t)^2 < 1 := by rw [hdot]; nlinarith
  have hi' : Irrational (Real.arccos (e i ⬝ᵥ mix u v t) / Real.pi) := by
    rw [hdot]
    exact irrational_small_rat q hq hq''
  exact ⟨i, _, _, _, irrational_dot_rotations hK (e_unit i) (mix_unit hu hv h t) (he i)
    (roots_of_rotations hr hr' t) hd hi'⟩

-- Vary a root approaching a coordinate axis and take a limit of the resulting rotations.
lemma plane_has_coordinate_rotations {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    (he : ∀ i, Root K (e i)) {i : Fin n} {v : V n}
    (hv : unit v) (hd : e i ⬝ᵥ v = 0)
    (hr : ∀ t, rot (e i) v (e_unit i) hv hd t ∈ K) :
    ∃ (j : Fin n) (hji : j ≠ i), ∀ t,
      rot (e j) (e i) (e_unit j) (e_unit i) (by simp [e_dot, e, hji, Ne.symm hji]) t ∈ K := by
  have hex : ∃ j, v j ≠ 0 := by
    by_contra! hh
    simp [unit, dot_sq, hh] at hv
  obtain ⟨j, hj⟩ := hex
  have hji : j ≠ i := by
    intro heq
    subst j
    exact hj (by simpa only [e_dot] using hd)
  let B := min |v j| (1/2 : ℝ)
  have hB : 0 < B := lt_min (abs_pos.mpr hj) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (1/B)
  have hnp (k : ℕ) : 0 < (N + k : ℝ) := by
    have hinv : 0 < 1/B := by positivity
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let q (k : ℕ) : ℚ := 1 / ((N : ℚ) + k)
  have hq_cast (k : ℕ) : (q k : ℝ) = 1 / ((N : ℝ) + k) := by
    simp [q]
  have hq (k : ℕ) : 0 < (q k : ℝ) := by
    rw [hq_cast]
    exact div_pos zero_lt_one (hnp k)
  have hqsmall (k : ℕ) : (q k : ℝ) < B := by
    rw [hq_cast, div_lt_iff₀ (hnp k)]
    have hN' := (div_lt_iff₀ hB).mp hN
    nlinarith
  have hlim : Tendsto (fun k => (q k : ℝ)) atTop (𝓝 0) := by
    have hh : Tendsto (fun k : ℕ => (N : ℝ) + k) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, hq_cast, one_div] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hh
  let b (k : ℕ) := (q k : ℝ) / v j
  have hb (k : ℕ) : |b k| < 1 := by
    simp only [b, abs_div, abs_of_pos (hq k)]
    rw [div_lt_iff₀ (abs_pos.mpr hj), one_mul]
    exact (hqsmall k).trans_le (min_le_left _ _)
  let w (k : ℕ) : V n := √(1 - (b k)^2) • e i + (b k) • v
  have hadd (k : ℕ) : (√(1-(b k)^2))^2 + (b k)^2 = 1 := by
    have hb' := abs_lt.mp (hb k)
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  have hwu (k : ℕ) : unit (w k) := unit_mix (e_unit i) hv hd (hadd k)
  have hwr (k : ℕ) : Root K (w k) := root_mix_of_pair (he i) hr (hadd k)
  have hdot (k : ℕ) : e j ⬝ᵥ w k = (q k : ℝ) := by
    rw [e_dot]
    simp [w, b, e, Pi.single_apply, hji, div_mul_cancel₀ _ hj]
  have hdw (k : ℕ) : (e j ⬝ᵥ w k)^2 < 1 := by
    rw [hdot]
    have := (hqsmall k).trans_le (min_le_right _ _)
    nlinarith [hq k]
  have hi' (k : ℕ) : Irrational (Real.arccos (e j ⬝ᵥ w k) / Real.pi) := by
    rw [hdot]
    exact irrational_small_rat (q k) (hq k) ((hqsmall k).trans_le (min_le_right _ _))
  have hmem (k : ℕ) := irrational_dot_rotations hK (e_unit j) (hwu k) (he j) (hwr k) (hdw k) (hi' k)
  have hblim : Tendsto b atTop (𝓝 0) := by simpa [b] using hlim.div_const (v j)
  have hwlim : Tendsto w atTop (𝓝 (e i)) := by
    have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub (hblim.pow 2)
    simpa [w] using (hc.sqrt.smul tendsto_const_nhds).add (hblim.smul (tendsto_const_nhds (x := v)))
  have hdlim : Tendsto (fun k => e j ⬝ᵥ w k) atTop (𝓝 0) := by
    simpa only [hdot] using hlim
  have hcomp : Tendsto (fun k => orthComponent (e j) (w k)) atTop (𝓝 (e i)) := by
    have hc := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hdlim.pow 2)).sqrt
    have hci := hc.inv₀ (by simp)
    simpa [orthComponent] using hci.smul (hwlim.sub (hdlim.smul (tendsto_const_nhds (x := e j))))
  have hij : e j ⬝ᵥ e i = 0 := by simp [e_dot, e, hji, Ne.symm hji]
  refine ⟨j, hji, fun t => ?_⟩
  let f (k : ℕ) : O n := rot (e j) (orthComponent (e j) (w k))
    (e_unit j) (orthComponent_unit (e_unit j) (hwu k) (hdw k)) (orthComponent_dot (e_unit j)) t
  refine hK.mem_of_tendsto (b := atTop) (f := f) ?_ (Eventually.of_forall fun k => hmem k t)
  rw [tendsto_subtype_rng]
  change Tendsto (fun k => rotMat (e j) (orthComponent (e j) (w k)) t) atTop
    (𝓝 (rotMat (e j) (e i) t))
  have hf : Continuous (fun z : V n => rotMat (e j) z t) := by
    refine continuous_pi fun r => continuous_pi fun s => ?_
    simp only [rotMat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    fun_prop
  exact (hf.continuousAt (x := e i)).tendsto.comp hcomp

def perm (σ : Equiv.Perm (Fin n)) : O n :=
  ⟨σ.permMatrix ℝ, preserving_orthogonal _ fun x y => by
    rw [permMatrix_mulVec, permMatrix_mulVec, dotProduct, dotProduct]
    exact Equiv.sum_comp σ (fun i => x i * y i)⟩

lemma perm_entry (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (perm σ : Matrix (Fin n) (Fin n) ℝ) i j = 0 ∨
      (perm σ : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by
  change σ.permMatrix ℝ i j = 0 ∨ σ.permMatrix ℝ i j = 1
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv_apply]
  exact em _ |>.symm

lemma perm_exists_pair {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
  let ρ := Equiv.swap i k
  have hρ : ρ i = k := Equiv.swap_apply_left i k
  have hρ' : ρ j ≠ k := by
    intro heq
    exact hij (ρ.injective (hρ.trans heq.symm))
  let τ := Equiv.swap (ρ j) l
  refine ⟨ρ.trans τ, ?_, Equiv.swap_apply_left _ _⟩
  change τ (ρ i) = k
  rw [hρ]
  exact Equiv.swap_apply_of_ne_of_ne hρ'.symm hkl

lemma perm_basis (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (perm σ : Matrix (Fin n) (Fin n) ℝ) *ᵥ e i = e (σ.symm i) := by
  change σ.permMatrix ℝ *ᵥ e i = e (σ.symm i)
  rw [permMatrix_mulVec]
  ext j
  simp [e, Pi.single_apply, Function.comp_apply, Equiv.eq_symm_apply]

lemma rotations_of_coordinate_pair {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    (he : ∀ i, Root K (e i)) (hp : ∀ σ, perm σ ∈ K)
    {i j : Fin n} (hij : i ≠ j) {h : e i ⬝ᵥ e j = 0}
    (hr : ∀ t, rot (e i) (e j) (e_unit i) (e_unit j) h t ∈ K)
    {k l : Fin n} (hkl : k ≠ l) (h' : e k ⬝ᵥ e l = 0) :
    ∀ t, rot (e k) (e l) (e_unit k) (e_unit l) h' t ∈ K := by
  obtain ⟨σ, hσ, hσ'⟩ := perm_exists_pair hkl hij
  let t := Real.arccos (1/4)
  have ht : Irrational (t / Real.pi) := by
    simpa [t] using irrational_small_rat (1/4) (by norm_num) (by norm_num)
  have hroot := root_map (roots_of_rotations (he i) hr t) (hp σ)
  simp only [mix, mulVec_add, mulVec_smul, perm_basis, σ.symm_apply_eq.mpr hσ.symm,
    σ.symm_apply_eq.mpr hσ'.symm] at hroot
  have hdot : e k ⬝ᵥ mix (e k) (e l) t = 1/4 := by
    rw [mix, dotProduct_add, dotProduct_smul, dotProduct_smul, h']
    have h1 : e k ⬝ᵥ e k = 1 := e_unit k
    simp only [h1, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact Real.cos_arccos (by norm_num) (by norm_num)
  have hd : (e k ⬝ᵥ mix (e k) (e l) t)^2 < 1 := by norm_num [hdot]
  have hc : orthComponent (e k) (mix (e k) (e l) t) = e l := by
    have hs : 0 < √(1 - (1/4:ℝ)^2) := Real.sqrt_pos.2 (by norm_num)
    unfold orthComponent
    rw [hdot]
    simp only [mix, t, Real.sin_arccos,
      Real.cos_arccos (by norm_num : -1 ≤ (1:ℝ)/4) (by norm_num : (1:ℝ)/4 ≤ 1)]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have H := irrational_dot_rotations hK (e_unit k) (mix_unit (e_unit k) (e_unit l) h' t)
    (he k) hroot hd (by rwa [hdot])
  intro s
  convert H s using 2
  exact hc.symm

lemma e_orth {i j : Fin n} (hij : i ≠ j) : e i ⬝ᵥ e j = 0 := by
  rw [e_dot]
  simp [e, Pi.single_apply, hij]

lemma root_neg {K : Subgroup (O n)} {x : V n} (hx : Root K x) : Root K (-x) := by
  obtain ⟨hu, hm⟩ := hx
  have hneg : unit (-x) := by simp [unit, show x ⬝ᵥ x = 1 from hu]
  refine ⟨hneg, ?_⟩
  convert hm using 1
  apply Subtype.ext
  ext i j
  simp [ref, refMat, vecMulVec_apply]

lemma support_nonempty {x : V n} (hx : unit x) : ∃ i, x i ≠ 0 := by
  by_contra! hh
  simp [unit, dot_sq, hh] at hx

lemma unit_single {x : V n} (hx : unit x) (i : Fin n)
    (hi : ∀ j, j ≠ i → x j = 0) : x = e i ∨ x = -e i := by
  have HS := Finset.sum_eq_single (s := Finset.univ) (f := fun i => (x i)^2) i
    (by intro j _ hj; simp [hi j hj]) (by simp)
  have hu := (dot_sq x).symm.trans hx
  rw [HS] at hu
  have h : x i = 1 ∨ x i = -1 := sq_eq_one_iff.mp hu
  rcases h with h | h
  · left
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simpa [e] using h
    · simp [e, Pi.single_apply, hj, hi j hj]
  · right
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simpa [e] using h
    · simp [e, Pi.single_apply, hj, hi j hj]

lemma mulVec_comp (A B : O n) (x : V n) :
    ((A * B : O n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x =
      (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ ((B : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) := by
  change ((A : Matrix (Fin n) (Fin n) ℝ) * (B : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x = _
  rw [mulVec_mulVec]

lemma mulVec_one (x : V n) :
    ((1 : O n) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x := by
  exact Matrix.one_mulVec x

lemma unit_action (A : O n) {u : V n} (hu : unit u) :
    unit ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) := by
  simpa [unit, orthogonal_preserving] using hu

lemma root_of_all_coordinate_rotations {K : Subgroup (O n)}
    (he : ∀ i, Root K (e i))
    (hr : ∀ i j : Fin n, ∀ hij : i ≠ j, ∀ t,
      rot (e i) (e j) (e_unit i) (e_unit j) (e_orth hij) t ∈ K)
    {u : V n} (hu : unit u) : Root K u := by
  classical
  let act (A : O n) := (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ u
  let support (x : V n) := Finset.univ.filter (fun i => x i ≠ 0)
  let P (k : ℕ) := ∃ A ∈ K, (support (act A)).card = k
  have hex : ∃ k, P k := ⟨_, 1, K.one_mem, rfl⟩
  let m := Nat.find hex
  obtain ⟨A, hA, hAeq⟩ := Nat.find_spec hex
  let v := act A
  have hv : unit v := unit_action A hu
  obtain ⟨i, hi⟩ := support_nonempty hv
  have hz : ∀ j, j ≠ i → v j = 0 := by
    intro j hji
    by_contra hj
    let s := √((v i)^2 + (v j)^2)
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s^2 = (v i)^2+(v j)^2 := Real.sq_sqrt (by positivity)
    have ht0 : (v i/s)^2 + (-v j/s)^2 = 1 := by field_simp; nlinarith
    obtain ⟨t, hcos, hsin⟩ := exists_angle ht0
    let B := rot (e i) (e j) (e_unit i) (e_unit j) (e_orth hji.symm) t
    let w := act (B * A)
    have hw : w = rotMat (e i) (e j) t *ᵥ v := mulVec_comp B A u
    have hwj : w j = 0 := by
      rw [hw, ← e_dot j (rotMat (e i) (e j) t *ᵥ v), rot_dot_v (e_unit j) (e_orth hji.symm),
        e_dot, e_dot, hcos, hsin]
      ring
    have hwo (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : w k = v k := by
      rw [hw, rotMat_action]
      simp [e, Pi.single_apply, hki, hkj]
    have hsub : support w ⊆ support v := by
      intro k hk
      have hk' : w k ≠ 0 := by simpa [support] using hk
      simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_or_ne k i with rfl | hki
      · exact hi
      rcases eq_or_ne k j with rfl | hkj
      · exact hj
      simpa [hwo k hki hkj] using hk'
    have hne : support w ≠ support v := by
      intro heq
      have hjin : j ∈ support v := by simp [support, hj]
      rw [← heq] at hjin
      simpa [support, hwj] using hjin
    have hlt : (support w).card < m := by
      change (support w).card < Nat.find hex
      rw [← hAeq]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    exact (Nat.find_min hex hlt) ⟨_, K.mul_mem (hr i j hji.symm t) hA, rfl⟩
  have hroot : Root K v := (unit_single hv i hz).elim
    (fun h => h.symm ▸ he i) (fun h => h.symm ▸ root_neg (he i))
  have hh := root_map hroot (K.inv_mem hA)
  change Root K ((A⁻¹ : O n).val *ᵥ act A) at hh
  unfold act at hh
  rw [← mulVec_comp, inv_mul_cancel, mulVec_one] at hh
  exact hh

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def matrixIso : O n ≃* (E n ≃ₗᵢ[ℝ] E n) :=
  let f := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let f' : Matrix (Fin n) (Fin n) ℝ ≃⋆* (E n →L[ℝ] E n) :=
    { f.toEquiv with map_mul' := f.map_mul, map_star' := map_star f }
  (Unitary.mapEquiv f').toMulEquiv.trans Unitary.linearIsometryEquiv

lemma matrixIso_apply (A : O n) (x : E n) :
    matrixIso A x = WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) := rfl

lemma reflection_in_map_of_roots {K : Subgroup (O n)} (hK : ∀ u, unit u → Root K u)
    (y : E n) : (ℝ ∙ y)ᗮ.reflection ∈ K.map matrixIso.toMonoidHom := by
  by_cases hy : y = 0
  · subst y
    have he : (ℝ ∙ (0 : E n))ᗮ.reflection = 1 := by
      apply LinearIsometryEquiv.ext
      intro x
      apply (Submodule.reflection_eq_self_iff x).mpr
      simp
    rw [he]
    exact (K.map matrixIso.toMonoidHom).one_mem
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let u := ‖y‖⁻¹ • WithLp.ofLp y
  have dot_inner (x y : E n) : WithLp.ofLp x ⬝ᵥ WithLp.ofLp y = inner ℝ x y := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hu : unit u := by
    unfold unit u
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, dot_inner,
      real_inner_self_eq_norm_sq]
    field_simp
  refine ⟨ref u hu, (ref_eq_iff hu).mp (hK u hu), ?_⟩
  ext x i
  change matrixIso (ref u hu) x i = ((ℝ ∙ y)ᗮ.reflection x) i
  rw [matrixIso_apply, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  change (refMat u *ᵥ WithLp.ofLp x) i = _
  rw [refMat_action]
  simp only [u, smul_dotProduct, smul_eq_mul]
  rw [dot_inner]
  simp only [Pi.sub_apply, Pi.smul_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq]
  field_simp
  have hh : ‖y‖^2 * ‖y‖⁻¹^2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]
  linear_combination (inner ℝ y x * y.ofLp i * 2) * hh

lemma top_of_all_coordinate_rotations {K : Subgroup (O n)}
    (he : ∀ i, Root K (e i))
    (hr : ∀ i j : Fin n, ∀ hij : i ≠ j, ∀ t,
      rot (e i) (e j) (e_unit i) (e_unit j) (e_orth hij) t ∈ K) :
    K = ⊤ := by
  have hcl : Subgroup.closure (Set.range fun v : E n => (ℝ ∙ v)ᗮ.reflection)
      ≤ K.map matrixIso.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨v, rfl⟩
    exact reflection_in_map_of_roots (fun u hu => root_of_all_coordinate_rotations he hr hu) v
  rw [LinearIsometryEquiv.reflections_generate] at hcl
  rw [Subgroup.eq_top_iff']
  intro A
  have H : matrixIso A ∈ K.map matrixIso.toMonoidHom := hcl (by simp)
  obtain ⟨B, hB, hBA⟩ := H
  rwa [show B = A from matrixIso.injective hBA] at hB

lemma top_of_irrational {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    (he : ∀ i, Root K (e i)) (hp : ∀ σ, perm σ ∈ K)
    {x y : V n} (hr : Root K x) (hr' : Root K y)
    (hd : (x ⬝ᵥ y)^2 < 1) (hi : Irrational (Real.arccos (x ⬝ᵥ y) / Real.pi)) :
    K = ⊤ := by
  have hx := hr.choose
  have hy := hr'.choose
  obtain ⟨i, v, hv, hd', hrot⟩ := coord_root_in_circle hK he hr
    (irrational_dot_rotations hK hx hy hr hr' hd hi)
  obtain ⟨j, hji, hcircle⟩ := plane_has_coordinate_rotations hK he hv hd' hrot
  exact top_of_all_coordinate_rotations he fun _ _ hij =>
    rotations_of_coordinate_pair hK he hp hji hcircle hij (e_orth hij)

end

end OMA.X_mo_485273

namespace OMA.X_mo_485273

open Matrix Finset Set
open OMA.S_mo_485273
open scoped Topology

noncomputable section

variable {n : ℕ}

lemma root_e_of_signed {K : Subgroup (O n)} (h : signedPerms n ⊆ (K : Set (O n))) (i : Fin n) :
    Root K (e i) := ⟨e_unit i, h (ref_e_entries i)⟩

lemma perm_of_signed {K : Subgroup (O n)} (h : signedPerms n ⊆ (K : Set (O n)))
    (σ : Equiv.Perm (Fin n)) : perm σ ∈ K :=
  h fun i j => (perm_entry σ i j).elim Or.inl (fun hh => Or.inr (Or.inl hh))

def D : ℝ := (√(2:ℝ))⁻¹

lemma D_sq : D^2 = 1/2 := by
  rw [D, inv_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
  norm_num

def pairVector (i j : Fin n) (s : ℝ) : V n := D • e i + (s * D) • e j

lemma pair_unit {i j : Fin n} (hij : i ≠ j) {s : ℝ} (hs : s^2 = 1) :
    unit (pairVector i j s) :=
  unit_mix (e_unit i) (e_unit j) (e_orth hij) (by rw [mul_pow, hs, D_sq]; norm_num)

lemma pair_ref_entries {i j : Fin n} (hij : i ≠ j) {s : ℝ} (hs : s^2 = 1) :
    ref (pairVector i j s) (pair_unit hij hs) ∈ signedPerms n := by
  have hd : 2 * (D*D) = 1 := by nlinarith [D_sq]
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
    intro r c <;>
    change refMat (pairVector i j _) r c = 0 ∨
      refMat (pairVector i j _) r c = 1 ∨ refMat (pairVector i j _) r c = -1 <;>
    simp only [refMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
      smul_eq_mul, pairVector, Pi.add_apply, Pi.smul_apply, e, Pi.single_apply] <;>
    split_ifs <;> simp_all [← mul_assoc]

lemma root_pair_of_signed {K : Subgroup (O n)} (h : signedPerms n ⊆ (K : Set (O n)))
    {i j : Fin n} (hij : i ≠ j) {s : ℝ} (hs : s^2 = 1) :
    Root K (pairVector i j s) := ⟨pair_unit hij hs, h (pair_ref_entries hij hs)⟩

lemma cosRat_of_proper {K : Subgroup (O n)} (hK : IsClosed (K : Set (O n)))
    (hS : signedPerms n ⊆ (K : Set (O n))) (hproper : K ≠ ⊤)
    {x y : V n} (hx : Root K x) (hy : Root K y) :
    cosRat (x ⬝ᵥ y) := by
  have hb := dot_bound hx.choose hy.choose
  rcases hb.lt_or_eq with hlt | heq
  · have hn : ¬ Irrational (Real.arccos (x ⬝ᵥ y) / Real.pi) := fun hi =>
      hproper (top_of_irrational hK (root_e_of_signed hS) (perm_of_signed hS) hx hy hlt hi)
    obtain ⟨q, hq⟩ := by
      classical
      simpa only [Irrational, Set.mem_range, not_not] using hn
    have he : Real.arccos (x ⬝ᵥ y) = (q : ℝ) * Real.pi :=
      (div_eq_iff Real.pi_ne_zero).mp hq.symm
    use q
    rw [← he, Real.cos_arccos] <;> nlinarith
  · rcases sq_eq_one_iff.mp heq with hh | hh
    · exact ⟨0, by simpa⟩
    · exact ⟨1, by simpa⟩

lemma integral_twice_diff_sq {K : Subgroup (O n)}
    (hK : IsClosed (K : Set (O n))) (hS : signedPerms n ⊆ (K : Set (O n)))
    (hproper : K ≠ ⊤) {u : V n} (hu : Root K u) (i j : Fin n) :
    IsIntegral ℤ (2 * (u i)^2 - 2 * (u j)^2) := by
  by_cases hij : i = j
  · subst j
    rw [sub_self]
    exact isIntegral_zero
  have hplus := integral_twice_of_cosRat (cosRat_of_proper hK hS hproper
    (root_pair_of_signed hS hij (show (1:ℝ)^2 = 1 by norm_num)) hu)
  have hminus := integral_twice_of_cosRat (cosRat_of_proper hK hS hproper
    (root_pair_of_signed hS hij (show (-1:ℝ)^2 = 1 by norm_num)) hu)
  have H := hplus.mul hminus
  simp only [pairVector, dot_bilinear_add, e_dot, one_mul, neg_one_mul] at H
  have he : (2 * (D * u i + D * u j)) * (2 * (D * u i + -D * u j)) =
      2 * (u i)^2 - 2 * (u j)^2 := by
    linear_combination (4 * (u i)^2 - 4 * (u j)^2) * D_sq
  simpa only [he] using H

-- In dimension three the pair differences and the sum of the squares give integrality directly.
lemma root_squares_of_proper {K : Subgroup (O n)}
    (hK : IsClosed (K : Set (O n))) (hS : signedPerms n ⊆ (K : Set (O n)))
    (hproper : K ≠ ⊤) (hn : 3 ≤ n) (hn4 : n ≠ 4)
    {u : V n} (hu : Root K u) (i : Fin n) :
    (u i)^2 = 0 ∨ (u i)^2 = 1/2 ∨ (u i)^2 = 1 := by
  have hc : ∀ j, cosRat (u j) := fun j => by
    simpa only [e_dot] using cosRat_of_proper hK hS hproper (root_e_of_signed hS j) hu
  have hsum : ∑ j, (u j)^2 = 1 := (dot_sq u).symm.trans hu.choose
  obtain ⟨hzero, hsquare⟩ := squares_of_cosRat u hsum hc
  apply hsquare
  rcases eq_or_ne n 3 with hn3 | hn3
  · have hsumI : IsIntegral ℤ (∑ j, (2 * (u i)^2 - 2 * (u j)^2)) :=
      IsIntegral.sum _ fun j _ => integral_twice_diff_sq hK hS hproper hu i j
    have hsumE : (∑ j, (2 * (u i)^2 - 2 * (u j)^2)) =
        3 * (2 * (u i)^2) - 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum, hn3]
      norm_num
    rw [hsumE] at hsumI
    have HI := (hsumI.sub ((integral_twice_of_cosRat (hc i)).pow 2)).add (isIntegral_intCast (n := 2))
    have hEq : 3 * (2 * (u i)^2) - 2 - (2 * u i)^2 + (↑(2:ℤ) : ℝ) = 2 * (u i)^2 := by
      norm_num
      <;> ring
    exact hEq ▸ HI
  · obtain ⟨j, hj⟩ := hzero (by omega)
    have I := integral_twice_diff_sq hK hS hproper hu i j
    simpa [hj] using I

lemma column_action (A : O n) (j : Fin n) :
    (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ e j = fun i => (A : Matrix (Fin n) (Fin n) ℝ) i j := by
  ext i
  exact dot_e _ _

lemma signed_of_proper {K : Subgroup (O n)}
    (hK : IsClosed (K : Set (O n))) (hS : signedPerms n ⊆ (K : Set (O n)))
    (hproper : K ≠ ⊤) (hn : 3 ≤ n) (hn4 : n ≠ 4) :
    (K : Set (O n)) = signedPerms n := by
  refine Set.Subset.antisymm ?_ hS
  intro A hA
  let M := (A : Matrix (Fin n) (Fin n) ℝ)
  have hcol (i j : Fin n) : (M i j)^2 = 0 ∨ (M i j)^2 = 1/2 ∨ (M i j)^2 = 1 := by
    have hc := root_map (root_e_of_signed hS j) hA
    simpa only [column_action] using root_squares_of_proper hK hS hproper hn hn4 hc i
  intro i j
  change M i j = 0 ∨ M i j = 1 ∨ M i j = -1
  rcases hcol i j with h0 | hh | h1
  · exact Or.inl (sq_eq_zero_iff.mp h0)
  · exfalso
    have hNZ (k : Fin n) : M i k ≠ 0 := by
      intro hk
      have hkj : j ≠ k := by rintro rfl; norm_num [hk] at hh
      have hR := root_map (root_pair_of_signed hS hkj (show (1:ℝ)^2=1 by norm_num)) hA
      have H := root_squares_of_proper hK hS hproper hn hn4 hR i
      simp only [pairVector, mulVec_add, mulVec_smul, column_action, one_mul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at H
      change (D * M i j + D * M i k)^2 = 0 ∨ (D * M i j + D * M i k)^2 = 1/2 ∨
        (D * M i j + D * M i k)^2 = 1 at H
      rw [hk, mul_zero, add_zero, mul_pow, D_sq, hh] at H
      norm_num at H
    have hmin (k : Fin n) : (1:ℝ)/2 ≤ (M i k)^2 := by
      rcases hcol i k with h0 | hh | h1
      · exact (hNZ k (sq_eq_zero_iff.mp h0)).elim
      · linarith
      · linarith
    have hrow : ∑ k, (M i k)^2 = 1 := by
      have he := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp A.property) i) i
      simpa [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, pow_two] using he
    have H := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hmin k)
    rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · exact Or.inr (sq_eq_one_iff.mp h1)

def half (x : ℝ) : Prop := x = 1/2 ∨ x = -1/2

def small (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1 ∨ half x

lemma small_neg {x : ℝ} (hx : small x) : small (-x) := by
  rcases hx with h | h | h | h | h <;> rw [h] <;> norm_num [small, half]

lemma small_coord_types {u : V 4} (hu : unit u) (hs : ∀ i, small (u i)) :
    (∃ i, u = e i ∨ u = -e i) ∨ (∀ i, half (u i)) := by
  have hsum : ∑ i, (u i)^2 = 1 := (dot_sq u).symm.trans hu
  by_cases h : ∃ i, (u i)^2 = 1
  · obtain ⟨i, hi⟩ := h
    left
    refine ⟨i, unit_single hu i ?_⟩
    intro j hji
    have hj := Finset.single_le_sum (s := Finset.univ.erase i)
      (f := fun k => (u k)^2) (fun k _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
    have HS := Finset.sum_erase_add (f := fun k => (u k)^2) Finset.univ (Finset.mem_univ i)
    rw [hi, hsum] at HS
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (u j)])
  · have hle (i : Fin 4) : (u i)^2 ≤ 1/4 := by
      rcases hs i with hh | hh | hh | hh | hh
      · norm_num [hh]
      · exact (h ⟨i, by norm_num [hh]⟩).elim
      · exact (h ⟨i, by norm_num [hh]⟩).elim
      · norm_num [hh]
      · norm_num [hh]
    have H := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)).mp
      (show ∑ i, (u i)^2 = ∑ _ : Fin 4, (1/4:ℝ) by rw [hsum, Fin.sum_univ_four]; norm_num)
    right
    intro i
    have heq := H i (Finset.mem_univ i)
    rcases hs i with hh | hh | hh | hh
    · norm_num [hh] at heq
    · norm_num [hh] at heq
    · norm_num [hh] at heq
    · exact hh

lemma half_mul {x y : ℝ} (hx : half x) (hy : half y) :
    x * y = 1/4 ∨ x * y = -1/4 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] <;> norm_num

lemma small_dot {u v : V 4} (hu : unit u) (hv : unit v)
    (hsu : ∀ i, small (u i)) (hsv : ∀ i, small (v i)) : small (u ⬝ᵥ v) := by
  rcases small_coord_types hu hsu with ⟨i, hu' | hu'⟩ | hu'
  · simpa [hu', e_dot] using hsv i
  · simpa [hu', neg_dotProduct, e_dot] using small_neg (hsv i)
  rcases small_coord_types hv hsv with ⟨j, hv' | hv'⟩ | hv'
  · simpa [hv', dot_e] using hsu j
  · simpa [hv', dotProduct_neg, dot_e] using small_neg (hsu j)
  have h (i : Fin 4) := half_mul (hu' i) (hv' i)
  rw [dotProduct, Fin.sum_univ_four]
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;>
    rcases h 2 with h2 | h2 <;> rcases h 3 with h3 | h3 <;>
    rw [h0, h1, h2, h3] <;> norm_num [small, half]

lemma row_unit (A : O n) (i : Fin n) :
    unit ((A : Matrix (Fin n) (Fin n) ℝ) i) := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp A.property) i) i
  simpa [unit, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h

-- In dimension four, the extra unit vectors have all coordinates equal to a signed half.
def exceptionGroup : Subgroup (O 4) where
  carrier := {A | ∀ i j, small ((A : Matrix (Fin 4) (Fin 4) ℝ) i j)}
  one_mem' := by
    intro i j
    change small ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
    rw [Matrix.one_apply]
    split_ifs <;> norm_num [small]
  mul_mem' := by
    intro A B hA hB i j
    change small (((A : Matrix (Fin 4) (Fin 4) ℝ) * (B : Matrix (Fin 4) (Fin 4) ℝ)) i j)
    rw [Matrix.mul_apply']
    exact small_dot (row_unit A i) (by
      rw [← column_action]
      exact unit_action B (e_unit j)) (fun k => hA i k) (fun k => hB k j)
  inv_mem' := by
    intro A hA i j
    change small ((star (A : Matrix (Fin 4) (Fin 4) ℝ)) i j)
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hA j i

lemma small_isClosed : IsClosed {x : ℝ | small x} := by
  have h : {x : ℝ | small x} = {0} ∪ ({1} ∪ ({-1} ∪ ({1/2} ∪ {-1/2}))) := by
    ext x
    simp [small, half]
    tauto
  rw [h]
  exact isClosed_singleton.union (isClosed_singleton.union (isClosed_singleton.union
    (isClosed_singleton.union isClosed_singleton)))

lemma exception_closed : IsClosed (exceptionGroup : Set (O 4)) := by
  have h : (exceptionGroup : Set (O 4)) =
      ⋂ (i : Fin 4) (j : Fin 4), (fun A : O 4 => (A : Matrix (Fin 4) (Fin 4) ℝ) i j) ⁻¹'
        {x : ℝ | small x} := by
    ext A
    simp [exceptionGroup]
  rw [h]
  have hcoe : Continuous (Subtype.val : O 4 → Matrix (Fin 4) (Fin 4) ℝ) := continuous_subtype_val
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    small_isClosed.preimage ((continuous_apply j).comp ((continuous_apply i).comp hcoe))

lemma exception_contains_signed : signedPerms 4 ⊆ (exceptionGroup : Set (O 4)) := by
  intro A hA i j
  exact (hA i j).elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun hh => Or.inr (Or.inl hh))))

lemma exception_larger : (exceptionGroup : Set (O 4)) ≠ signedPerms 4 := by
  let u : V 4 := fun _ => 1/2
  have hu : unit u := by norm_num [unit, dot_sq, u, Fin.sum_univ_four]
  let A := ref u hu
  have hA : A ∈ exceptionGroup := by
    intro i j
    change small (refMat u i j)
    simp only [refMat, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      vecMulVec_apply, u, smul_eq_mul]
    split_ifs <;> norm_num [small, half]
  intro heq
  have hh : A ∈ signedPerms 4 := heq ▸ hA
  have H := hh 0 1
  change refMat u 0 1 = 0 ∨ refMat u 0 1 = 1 ∨ refMat u 0 1 = -1 at H
  norm_num [refMat, Matrix.one_apply, u, vecMulVec_apply] at H

lemma exception_proper : exceptionGroup ≠ ⊤ := by
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  let A := rot (e 0) (e 1) (e_unit 0) (e_unit 1) (e_orth h01) (Real.pi/4)
  have hentry : (A : Matrix (Fin 4) (Fin 4) ℝ) 0 0 = Real.cos (Real.pi/4) := by
    change rotMat (e 0) (e 1) (Real.pi/4) 0 0 = _
    simp [rotMat, e, Pi.single_apply, h01, Ne.symm h01, vecMulVec_apply, Matrix.one_apply]
  have hsq : (Real.cos (Real.pi/4))^2 = 1/2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  intro htop
  have hA : A ∈ exceptionGroup := htop.symm ▸ Subgroup.mem_top A
  have H := hA 0 0
  change small ((A : Matrix (Fin 4) (Fin 4) ℝ) 0 0) at H
  rw [hentry] at H
  rcases H with hh | hh | hh | hh | hh <;> norm_num [hh] at hsq

end

end OMA.X_mo_485273

open OMA.X_mo_485273 OMA.S_mo_485273 in
theorem OMA.solution : type_of% @OMA.S_mo_485273.main := by
  intro n hn
  constructor
  · intro H heq
    subst n
    exact (H exceptionGroup exception_closed exception_contains_signed).elim exception_larger exception_proper
  · intro hn4 K hK hS
    by_cases htop : K = ⊤
    · exact Or.inr htop
    · exact Or.inl (signed_of_proper hK hS htop hn hn4)
