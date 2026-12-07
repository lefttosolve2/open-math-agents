import OMAStatements.S_mo_319120
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Disproof of MathOverflow 319120

We show that the second Griffiths intermediate Jacobian `J²(A)` of the complex abelian threefold
`A = E³ = ℂ³ / (ℤ + i ∛2 ℤ)³` (the cube of the non-CM elliptic curve `E = ℂ / (ℤ + i ∛2 ℤ)`) does
not admit a Riemann form, and hence is not a complex abelian variety.

Suppose `E` is a Riemann form on `J²(A) = H³(A, ℂ) / (F² H³(A, ℂ) + H³(A, ℤ))`. Evaluating `E` on
the four `S₃`-symmetric integral `3`-forms `u₀, u₁, u₂, u₃` yields six integers `q_{jk}`. Using
the linear independence of `1, ∛2, ∛2²` over `ℤ`, the first Riemann bilinear relation between
`ω₀ = dz₀ ∧ dz₁ ∧ dz₂ ∈ H^{3,0}(A)` and `ω_s = ∑ d z̄_j ∧ dz_k ∧ dz_l ∈ H^{2,1}(A)` forces
`q₀₁ = q₂₃ = 0` and `q₁₂ = -3 q₀₃`. Positivity on `Re(ω₀)` and `Re(ω_s)` (both nonzero modulo
`F² H³(A, ℂ)`) then yields `0 < 8 q₀₃` and `0 < -24 q₀₃`, a contradiction.
-/

namespace Mo319120Proof

open OMA.S_mo_319120

/-- The real cube root of `2`, used as the imaginary part of the elliptic period `τ = i ∛2`. -/
noncomputable def cbrt2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)

lemma cbrt2_pos : 0 < cbrt2 :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma cbrt2_ne_zero : cbrt2 ≠ 0 :=
  ne_of_gt cbrt2_pos

lemma cbrt2_cubed : cbrt2 ^ 3 = 2 := by
  unfold cbrt2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma cbrt2_cubed_complex : (cbrt2 : ℂ) ^ 3 = 2 := by
  exact_mod_cast cbrt2_cubed

private lemma even_of_two_dvd_cube {x : ℤ} (h : 2 ∣ x ^ 3) : ∃ y : ℤ, x = 2 * y := by
  obtain ⟨y, rfl | rfl⟩ := Int.even_or_odd' x
  · exact ⟨y, rfl⟩
  · exfalso
    rcases h with ⟨k, hk⟩
    have hexp : (2 * y + 1) ^ 3 = 2 * (4 * y ^ 3 + 6 * y ^ 2 + 3 * y) + 1 := by ring
    omega

private lemma norm_form_eq_zero_aux :
    ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs ≤ n →
      a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 → a = 0 ∧ b = 0 ∧ c = 0
  | 0, a, b, c, hn, _ => by omega
  | n + 1, a, b, c, hn, h => by
    obtain ⟨a', rfl⟩ :=
      even_of_two_dvd_cube (x := a) ⟨3 * a * b * c - b ^ 3 - 2 * c ^ 3, by linarith⟩
    have hb : b ^ 3 + 2 * c ^ 3 + 4 * a' ^ 3 - 6 * a' * b * c = 0 := by linarith
    obtain ⟨b', rfl⟩ :=
      even_of_two_dvd_cube (x := b) ⟨3 * a' * b * c - c ^ 3 - 2 * a' ^ 3, by linarith⟩
    have hc : c ^ 3 + 2 * a' ^ 3 + 4 * b' ^ 3 - 6 * a' * b' * c = 0 := by linarith
    obtain ⟨c', rfl⟩ :=
      even_of_two_dvd_cube (x := c) ⟨3 * a' * b' * c - a' ^ 3 - 2 * b' ^ 3, by linarith⟩
    have h' : a' ^ 3 + 2 * b' ^ 3 + 4 * c' ^ 3 - 6 * a' * b' * c' = 0 := by linarith
    by_cases hzero : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rcases hzero with ⟨rfl, rfl, rfl⟩; simp
    · have hlt : a'.natAbs + b'.natAbs + c'.natAbs ≤ n := by omega
      rcases norm_form_eq_zero_aux n a' b' c' hlt h' with ⟨rfl, rfl, rfl⟩
      simp

lemma cbrt2_linear_independent {a b c : ℤ}
    (h : (a : ℝ) + (b : ℝ) * cbrt2 + (c : ℝ) * cbrt2 ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h3 : cbrt2 ^ 3 - 2 = 0 := sub_eq_zero.mpr cbrt2_cubed
  have h1 : 2 * (c : ℝ) + (a : ℝ) * cbrt2 + (b : ℝ) * cbrt2 ^ 2 = 0 := by
    linear_combination cbrt2 * h - (c : ℝ) * h3
  have h2 : 2 * (b : ℝ) + 2 * (c : ℝ) * cbrt2 + (a : ℝ) * cbrt2 ^ 2 = 0 := by
    linear_combination cbrt2 * h1 - (b : ℝ) * h3
  have hdetR : (a : ℝ) ^ 3 + 2 * (b : ℝ) ^ 3 + 4 * (c : ℝ) ^ 3 - 6 * (a : ℝ) * b * c = 0 := by
    linear_combination
      ((a : ℝ) ^ 2 - 2 * b * c) * h +
      (2 * (c : ℝ) ^ 2 - a * b) * h1 +
      ((b : ℝ) ^ 2 - a * c) * h2
  have hdet : a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 - 6 * a * b * c = 0 := by exact_mod_cast hdetR
  exact norm_form_eq_zero_aux (a.natAbs + b.natAbs + c.natAbs) a b c le_rfl hdet

abbrev V3 : Type := Fin 3 → ℂ

/-- Real coordinate isomorphism `ℂ³ ≃ₗ[ℝ] ℝ⁶` adapted to the lattice `(ℤ + i ∛2 ℤ)³`. -/
noncomputable def coordEquiv : V3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z i :=
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).re else (z ⟨i.1 / 2, by omega⟩).im / cbrt2
  map_add' z w := by
    ext i
    by_cases h : i.1 % 2 = 0 <;> simp [h, add_div]
  map_smul' r z := by
    ext i
    by_cases h : i.1 % 2 = 0 <;> simp [h, mul_div_assoc]
  invFun c j :=
    ⟨c ⟨2 * j.1, by omega⟩, c ⟨2 * j.1 + 1, by omega⟩ * cbrt2⟩
  left_inv z := by
    ext j
    have h0 : (2 * j.1) % 2 = 0 := by omega
    have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
    have hd0 : (2 * j.1) / 2 = j.1 := by omega
    have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
    apply Complex.ext
    · simp [h0, hd0]
    · simp [h1, hd1, div_mul_cancel₀ _ cbrt2_ne_zero]
  right_inv c := by
    ext i
    fin_cases i <;> simp [mul_div_cancel_right₀ _ cbrt2_ne_zero]

noncomputable def latBasis : Module.Basis (Fin 6) ℝ V3 :=
  Module.Basis.ofEquivFun coordEquiv

/-- The product lattice `Λ₃ = (ℤ + i ∛2 ℤ)³ ⊂ ℂ³`. -/
noncomputable def lat3 : AddSubgroup V3 :=
  AddSubgroup.closure (Set.range latBasis)

lemma mem_lat3_coords {z : V3} (hz : z ∈ lat3) :
    ∀ j : Fin 3, (∃ a : ℤ, (z j).re = (a : ℝ)) ∧ (∃ b : ℤ, (z j).im / cbrt2 = (b : ℝ)) := by
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨i, rfl⟩ j
    have hre : (latBasis i j).re = coordEquiv (latBasis i) ⟨2 * j.1, by omega⟩ := by
      have h0 : (2 * j.1) % 2 = 0 := by omega
      have hd0 : (2 * j.1) / 2 = j.1 := by omega
      simp [coordEquiv, h0, hd0]
    have him : (latBasis i j).im / cbrt2 = coordEquiv (latBasis i) ⟨2 * j.1 + 1, by omega⟩ := by
      have h1 : (2 * j.1 + 1) % 2 = 1 := by omega
      have hd1 : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [coordEquiv, h1, hd1]
    constructor
    · rw [hre]
      change ∃ a : ℤ, latBasis.repr (latBasis i) ⟨2 * j.1, by omega⟩ = (a : ℝ)
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [him]
      change ∃ b : ℤ, latBasis.repr (latBasis i) ⟨2 * j.1 + 1, by omega⟩ = (b : ℝ)
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  · intro _
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · intro x y _ _ hx hy j
    rcases hx j with ⟨⟨ax, hax⟩, ⟨bx, hbx⟩⟩
    rcases hy j with ⟨⟨ay, hay⟩, ⟨by_, hby⟩⟩
    exact ⟨⟨ax + ay, by simp [hax, hay]⟩, ⟨bx + by_, by simp [add_div, hbx, hby]⟩⟩
  · intro x _ hx j
    rcases hx j with ⟨⟨ax, hax⟩, ⟨bx, hbx⟩⟩
    exact ⟨⟨-ax, by simp [hax]⟩, ⟨-bx, by simp [neg_div, hbx]⟩⟩

private noncomputable def rfVal (z w : V3) : ℝ :=
  ∑ j : Fin 3, ((w j).re * (z j).im - (z j).re * (w j).im) / cbrt2

/-- Principal polarization Riemann form on `A = ℂ³ / (ℤ + i ∛2 ℤ)³`. -/
noncomputable def riemannForm3 : V3 →ₗ[ℝ] V3 →ₗ[ℝ] ℝ where
  toFun z :=
    { toFun := fun w => rfVal z w
      map_add' := fun w1 w2 => by
        simp only [rfVal, ← Finset.sum_add_distrib, Pi.add_apply, Complex.add_re, Complex.add_im]
        refine Finset.sum_congr rfl fun j _ => by ring
      map_smul' := fun r w => by
        change rfVal z (r • w) = r * rfVal z w
        simp only [rfVal, Finset.mul_sum, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        refine Finset.sum_congr rfl fun j _ => by ring }
  map_add' z1 z2 := LinearMap.ext fun w => by
    change rfVal (z1 + z2) w = rfVal z1 w + rfVal z2 w
    simp only [rfVal, ← Finset.sum_add_distrib, Pi.add_apply, Complex.add_re, Complex.add_im]
    refine Finset.sum_congr rfl fun j _ => by ring
  map_smul' r z := LinearMap.ext fun w => by
    change rfVal (r • z) w = r * rfVal z w
    simp only [rfVal, Finset.mul_sum, Pi.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma isAbelian_lat3 : IsComplexAbelianVariety V3 lat3 := by
  refine ⟨⟨6, latBasis, rfl⟩, riemannForm3, ?_, ?_, ?_, ?_⟩
  · intro z
    simp [riemannForm3, rfVal]
  · intro z hz w hw
    have hzc := mem_lat3_coords hz
    have hwc := mem_lat3_coords hw
    choose az haz using fun j => (hzc j).1
    choose bz hbz using fun j => (hzc j).2
    choose aw haw using fun j => (hwc j).1
    choose bw hbw using fun j => (hwc j).2
    refine ⟨∑ j : Fin 3, (aw j * bz j - az j * bw j), ?_⟩
    change rfVal z w = _
    simp only [rfVal, Int.cast_sum, Int.cast_sub, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hzim : (z j).im = (bz j : ℝ) * cbrt2 := (div_eq_iff cbrt2_ne_zero).mp (hbz j)
    have hwim : (w j).im = (bw j : ℝ) * cbrt2 := (div_eq_iff cbrt2_ne_zero).mp (hbw j)
    rw [haz j, haw j, hzim, hwim]
    have ht := cbrt2_ne_zero
    field_simp
  · intro z w
    change rfVal (Complex.I • z) (Complex.I • w) = rfVal z w
    simp only [rfVal, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro z hz
    have hex : ∃ j : Fin 3, z j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    rcases hex with ⟨j0, hj0⟩
    have hsq : 0 < (z j0).re ^ 2 + (z j0).im ^ 2 := by
      by_cases hre : (z j0).re = 0
      · have him : (z j0).im ≠ 0 := fun him => hj0 (Complex.ext hre him)
        positivity
      · positivity
    have hterm : 0 < ((z j0).re ^ 2 + (z j0).im ^ 2) / cbrt2 := div_pos hsq cbrt2_pos
    have heq : riemannForm3 (Complex.I • z) z =
        ∑ j : Fin 3, ((z j).re ^ 2 + (z j).im ^ 2) / cbrt2 := by
      change rfVal (Complex.I • z) z = _
      simp only [rfVal, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    have hle : ((z j0).re ^ 2 + (z j0).im ^ 2) / cbrt2 ≤
        ∑ j : Fin 3, ((z j).re ^ 2 + (z j).im ^ 2) / cbrt2 :=
      Finset.single_le_sum
        (f := fun j : Fin 3 => ((z j).re ^ 2 + (z j).im ^ 2) / cbrt2)
        (fun j _ => div_nonneg (by positivity) (le_of_lt cbrt2_pos))
        (Finset.mem_univ j0)
    exact lt_of_lt_of_le hterm hle

/-! ### Integral, holomorphic, and antiholomorphic `1`-forms and `3`-forms on `V3` -/

def eForm (j : Fin 3) : V3 →ₗ[ℝ] ℂ where
  toFun z := ((z j).re : ℂ)
  map_add' z w := by simp
  map_smul' r z := by simp [Complex.real_smul]

noncomputable def fForm (j : Fin 3) : V3 →ₗ[ℝ] ℂ where
  toFun z := (((z j).im / cbrt2 : ℝ) : ℂ)
  map_add' z w := by simp [add_div]
  map_smul' r z := by simp [Complex.real_smul, mul_div_assoc]

noncomputable def dzForm (j : Fin 3) : V3 →ₗ[ℝ] ℂ :=
  eForm j + (Complex.I * (cbrt2 : ℂ)) • fForm j

noncomputable def dzBarForm (j : Fin 3) : V3 →ₗ[ℝ] ℂ :=
  eForm j + (-Complex.I * (cbrt2 : ℂ)) • fForm j

lemma dzForm_apply (j : Fin 3) (z : V3) : dzForm j z = z j := by
  simp only [dzForm, eForm, fForm, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Complex.ofReal_div]
  have hc : (cbrt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cbrt2_ne_zero
  have hmul : Complex.I * (cbrt2 : ℂ) * ((z j).im / (cbrt2 : ℂ)) = (z j).im * Complex.I := by
    field_simp
  rw [hmul, Complex.re_add_im]

lemma dzBarForm_apply (j : Fin 3) (z : V3) : dzBarForm j z = starRingEnd ℂ (z j) := by
  simp only [dzBarForm, eForm, fForm, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Complex.ofReal_div]
  have hc : (cbrt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cbrt2_ne_zero
  have hmul : -Complex.I * (cbrt2 : ℂ) * ((z j).im / (cbrt2 : ℂ)) = -((z j).im * Complex.I) := by
    field_simp
  rw [hmul]
  apply Complex.ext <;> simp

lemma isForm10_dz (j : Fin 3) : IsForm10 (dzForm j) := by
  intro v; simp [dzForm_apply]

lemma isForm01_dzBar (j : Fin 3) : IsForm01 (dzBarForm j) := by
  intro v; simp [dzBarForm_apply]

abbrev Form3 : Type := V3 [⋀^Fin 3]→ₗ[ℝ] ℂ

noncomputable def w3 (α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ) : Form3 :=
  exteriorProduct V3 ![α₀, α₁, α₂]

lemma w3_apply (α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ) (v : Fin 3 → V3) :
    w3 α₀ α₁ α₂ v =
      ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (α₀ (v (σ 0)) * α₁ (v (σ 1)) * α₂ (v (σ 2))) := by
  simp only [w3, exteriorProduct, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine Finset.sum_congr rfl fun σ _ => by
    rw [Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]

lemma w3_add_left (a b α₁ α₂ : V3 →ₗ[ℝ] ℂ) : w3 (a + b) α₁ α₂ = w3 a α₁ α₂ + w3 b α₁ α₂ := by
  ext v
  simp only [AlternatingMap.add_apply, w3_apply, ← Finset.sum_add_distrib, LinearMap.add_apply]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma w3_add_mid (α₀ a b α₂ : V3 →ₗ[ℝ] ℂ) : w3 α₀ (a + b) α₂ = w3 α₀ a α₂ + w3 α₀ b α₂ := by
  ext v
  simp only [AlternatingMap.add_apply, w3_apply, ← Finset.sum_add_distrib, LinearMap.add_apply]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma w3_add_right (α₀ α₁ a b : V3 →ₗ[ℝ] ℂ) : w3 α₀ α₁ (a + b) = w3 α₀ α₁ a + w3 α₀ α₁ b := by
  ext v
  simp only [AlternatingMap.add_apply, w3_apply, ← Finset.sum_add_distrib, LinearMap.add_apply]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma w3_smul_left (c : ℂ) (α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ) : w3 (c • α₀) α₁ α₂ = c • w3 α₀ α₁ α₂ := by
  ext v
  simp only [AlternatingMap.smul_apply, w3_apply, Finset.mul_sum, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma w3_smul_mid (c : ℂ) (α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ) : w3 α₀ (c • α₁) α₂ = c • w3 α₀ α₁ α₂ := by
  ext v
  simp only [AlternatingMap.smul_apply, w3_apply, Finset.mul_sum, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => by ring

lemma w3_smul_right (c : ℂ) (α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ) : w3 α₀ α₁ (c • α₂) = c • w3 α₀ α₁ α₂ := by
  ext v
  simp only [AlternatingMap.smul_apply, w3_apply, Finset.mul_sum, LinearMap.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => by ring

noncomputable def u0 : Form3 := w3 (eForm 0) (eForm 1) (eForm 2)

noncomputable def u1 : Form3 :=
  w3 (fForm 0) (eForm 1) (eForm 2) + w3 (eForm 0) (fForm 1) (eForm 2) +
    w3 (eForm 0) (eForm 1) (fForm 2)

noncomputable def u2 : Form3 :=
  w3 (eForm 0) (fForm 1) (fForm 2) + w3 (fForm 0) (eForm 1) (fForm 2) +
    w3 (fForm 0) (fForm 1) (eForm 2)

noncomputable def u3 : Form3 := w3 (fForm 0) (fForm 1) (fForm 2)

private lemma isIntegral_w3 {α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ}
    (h0 : ∀ z ∈ lat3, ∃ m : ℤ, α₀ z = m)
    (h1 : ∀ z ∈ lat3, ∃ m : ℤ, α₁ z = m)
    (h2 : ∀ z ∈ lat3, ∃ m : ℤ, α₂ z = m) :
    w3 α₀ α₁ α₂ ∈ AddSubgroup.closure {η | IsIntegralForm V3 lat3 3 η} := by
  apply AddSubgroup.subset_closure
  intro v hv
  choose m0 hm0 using fun σ : Equiv.Perm (Fin 3) => h0 (v (σ 0)) (hv (σ 0))
  choose m1 hm1 using fun σ : Equiv.Perm (Fin 3) => h1 (v (σ 1)) (hv (σ 1))
  choose m2 hm2 using fun σ : Equiv.Perm (Fin 3) => h2 (v (σ 2)) (hv (σ 2))
  refine ⟨∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) * (m0 σ * m1 σ * m2 σ), ?_⟩
  rw [w3_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hm0 σ, hm1 σ, hm2 σ]
  push_cast
  ring

private lemma eForm_int (j : Fin 3) : ∀ z ∈ lat3, ∃ m : ℤ, eForm j z = m := by
  intro z hz
  rcases (mem_lat3_coords hz j).1 with ⟨a, ha⟩
  exact ⟨a, by simp [eForm, ha]⟩

private lemma fForm_int (j : Fin 3) : ∀ z ∈ lat3, ∃ m : ℤ, fForm j z = m := by
  intro z hz
  rcases (mem_lat3_coords hz j).2 with ⟨b, hb⟩
  exact ⟨b, by simp only [fForm, LinearMap.coe_mk, AddHom.coe_mk, hb, Complex.ofReal_intCast]⟩

noncomputable abbrev F2 : Submodule ℂ Form3 := hodgeFiltration V3 3 2

noncomputable def qMap : Form3 →ₗ[ℂ] GriffithsJacobianSpace V3 2 :=
  Submodule.mkQ F2

lemma qMap_mem_lat {η : Form3}
    (hη : η ∈ AddSubgroup.closure {ω | IsIntegralForm V3 lat3 3 ω}) :
    qMap η ∈ griffithsJacobianLattice V3 lat3 2 :=
  ⟨η, hη, rfl⟩

lemma qu0_mem : qMap u0 ∈ griffithsJacobianLattice V3 lat3 2 :=
  qMap_mem_lat (isIntegral_w3 (eForm_int 0) (eForm_int 1) (eForm_int 2))

lemma qu1_mem : qMap u1 ∈ griffithsJacobianLattice V3 lat3 2 :=
  qMap_mem_lat (AddSubgroup.add_mem _ (AddSubgroup.add_mem _
    (isIntegral_w3 (fForm_int 0) (eForm_int 1) (eForm_int 2))
    (isIntegral_w3 (eForm_int 0) (fForm_int 1) (eForm_int 2)))
    (isIntegral_w3 (eForm_int 0) (eForm_int 1) (fForm_int 2)))

lemma qu2_mem : qMap u2 ∈ griffithsJacobianLattice V3 lat3 2 :=
  qMap_mem_lat (AddSubgroup.add_mem _ (AddSubgroup.add_mem _
    (isIntegral_w3 (eForm_int 0) (fForm_int 1) (fForm_int 2))
    (isIntegral_w3 (fForm_int 0) (eForm_int 1) (fForm_int 2)))
    (isIntegral_w3 (fForm_int 0) (fForm_int 1) (eForm_int 2)))

lemma qu3_mem : qMap u3 ∈ griffithsJacobianLattice V3 lat3 2 :=
  qMap_mem_lat (isIntegral_w3 (fForm_int 0) (fForm_int 1) (fForm_int 2))

noncomputable def omega0 : Form3 := w3 (dzForm 0) (dzForm 1) (dzForm 2)

noncomputable def omegaS : Form3 :=
  w3 (dzBarForm 0) (dzForm 1) (dzForm 2) +
    w3 (dzForm 0) (dzBarForm 1) (dzForm 2) +
    w3 (dzForm 0) (dzForm 1) (dzBarForm 2)

lemma omega0_mem_F2 : omega0 ∈ F2 := by
  apply Submodule.subset_span
  refine ⟨![dzForm 0, dzForm 1, dzForm 2], Finset.univ, by decide, ?_, ?_, rfl⟩
  · intro j _; fin_cases j <;> exact isForm10_dz _
  · intro j hj; exact absurd (Finset.mem_univ j) hj

lemma omegaS_mem_F2 : omegaS ∈ F2 := by
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · apply Submodule.subset_span
    refine ⟨![dzBarForm 0, dzForm 1, dzForm 2], {1, 2}, by decide, ?_, ?_, rfl⟩
    · intro j hj; fin_cases j <;> simp_all [isForm10_dz]
    · intro j hj; fin_cases j <;> simp_all [isForm01_dzBar]
  · apply Submodule.subset_span
    refine ⟨![dzForm 0, dzBarForm 1, dzForm 2], {0, 2}, by decide, ?_, ?_, rfl⟩
    · intro j hj; fin_cases j <;> simp_all [isForm10_dz]
    · intro j hj; fin_cases j <;> simp_all [isForm01_dzBar]
  · apply Submodule.subset_span
    refine ⟨![dzForm 0, dzForm 1, dzBarForm 2], {0, 1}, by decide, ?_, ?_, rfl⟩
    · intro j hj; fin_cases j <;> simp_all [isForm10_dz]
    · intro j hj; fin_cases j <;> simp_all [isForm01_dzBar]

noncomputable def alpha0 : Form3 := u0 - (cbrt2 ^ 2 : ℝ) • u2
noncomputable def beta0 : Form3 := cbrt2 • u1 - (2 : ℝ) • u3
noncomputable def alphaS : Form3 := (3 : ℝ) • u0 + (cbrt2 ^ 2 : ℝ) • u2
noncomputable def betaS : Form3 := cbrt2 • u1 + (6 : ℝ) • u3

private lemma real_smul_eq_complex (r : ℝ) (η : Form3) : r • η = (r : ℂ) • η :=
  (algebraMap_smul ℂ r η).symm

private lemma expand_w3 (s0 s1 s2 : ℂ) :
    w3 (eForm 0 + (s0 * Complex.I * (cbrt2 : ℂ)) • fForm 0)
       (eForm 1 + (s1 * Complex.I * (cbrt2 : ℂ)) • fForm 1)
       (eForm 2 + (s2 * Complex.I * (cbrt2 : ℂ)) • fForm 2) =
      w3 (eForm 0) (eForm 1) (eForm 2) +
      (s0 * Complex.I * cbrt2) • w3 (fForm 0) (eForm 1) (eForm 2) +
      (s1 * Complex.I * cbrt2) • w3 (eForm 0) (fForm 1) (eForm 2) +
      (s2 * Complex.I * cbrt2) • w3 (eForm 0) (eForm 1) (fForm 2) +
      (-(s1 * s2 * (cbrt2 : ℂ) ^ 2)) • w3 (eForm 0) (fForm 1) (fForm 2) +
      (-(s0 * s2 * (cbrt2 : ℂ) ^ 2)) • w3 (fForm 0) (eForm 1) (fForm 2) +
      (-(s0 * s1 * (cbrt2 : ℂ) ^ 2)) • w3 (fForm 0) (fForm 1) (eForm 2) +
      (-(2 * s0 * s1 * s2 * Complex.I)) • w3 (fForm 0) (fForm 1) (fForm 2) := by
  ext v
  simp only [w3_add_left, w3_add_mid, w3_add_right, w3_smul_left, w3_smul_mid, w3_smul_right,
    AlternatingMap.add_apply, AlternatingMap.smul_apply, smul_eq_mul]
  linear_combination
    (s1 * s2 * (cbrt2 : ℂ) ^ 2 * w3 (eForm 0) (fForm 1) (fForm 2) v +
     s0 * s2 * (cbrt2 : ℂ) ^ 2 * w3 (fForm 0) (eForm 1) (fForm 2) v +
     s0 * s1 * (cbrt2 : ℂ) ^ 2 * w3 (fForm 0) (fForm 1) (eForm 2) v +
     s0 * s1 * s2 * Complex.I * (cbrt2 : ℂ) ^ 3 * w3 (fForm 0) (fForm 1) (fForm 2) v) *
      Complex.I_sq +
    (-s0 * s1 * s2 * Complex.I * w3 (fForm 0) (fForm 1) (fForm 2) v) *
      cbrt2_cubed_complex

lemma omega0_decomp : omega0 = alpha0 + Complex.I • beta0 := by
  have heq : omega0 =
      w3 (eForm 0 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 0)
         (eForm 1 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 1)
         (eForm 2 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 2) := by
    simp [omega0, dzForm]
  rw [heq, expand_w3 1 1 1]
  ext v
  simp only [alpha0, beta0, u0, u1, u2, u3, real_smul_eq_complex, Complex.ofReal_pow,
    Complex.ofReal_ofNat, AlternatingMap.add_apply, AlternatingMap.sub_apply,
    AlternatingMap.smul_apply, smul_eq_mul]
  ring

lemma omegaS_decomp : omegaS = alphaS + Complex.I • betaS := by
  have heq : omegaS =
      w3 (eForm 0 + ((-1) * Complex.I * (cbrt2 : ℂ)) • fForm 0)
         (eForm 1 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 1)
         (eForm 2 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 2) +
      w3 (eForm 0 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 0)
         (eForm 1 + ((-1) * Complex.I * (cbrt2 : ℂ)) • fForm 1)
         (eForm 2 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 2) +
      w3 (eForm 0 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 0)
         (eForm 1 + (1 * Complex.I * (cbrt2 : ℂ)) • fForm 1)
         (eForm 2 + ((-1) * Complex.I * (cbrt2 : ℂ)) • fForm 2) := by
    simp [omegaS, dzForm, dzBarForm]
  rw [heq, expand_w3 (-1) 1 1, expand_w3 1 (-1) 1, expand_w3 1 1 (-1)]
  ext v
  simp only [alphaS, betaS, u0, u1, u2, u3, real_smul_eq_complex, Complex.ofReal_pow,
    Complex.ofReal_ofNat, AlternatingMap.add_apply, AlternatingMap.smul_apply, smul_eq_mul]
  ring

lemma I_smul_qMap_eq {α β : Form3} (h : α + Complex.I • β ∈ F2) :
    Complex.I • qMap α = qMap β := by
  have h0 : qMap α + Complex.I • qMap β = 0 := by
    rw [← map_smul, ← map_add]
    exact (Submodule.Quotient.mk_eq_zero F2).mpr h
  have h1 : Complex.I • (qMap α + Complex.I • qMap β) = 0 := by rw [h0, smul_zero]
  rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_eq_zero] at h1
  exact h1

/-! ### Separating functional showing `qMap alpha0 ≠ 0` and `qMap alphaS ≠ 0` -/

noncomputable def zeta8 : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

lemma sqrt2_sq_complex : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

lemma sqrt2_ne_complex : (Real.sqrt 2 : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

lemma zeta8_sq : zeta8 ^ 2 = Complex.I := by
  have hs := sqrt2_ne_complex
  unfold zeta8
  rw [div_pow, sqrt2_sq_complex]
  have hnum : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
    calc (1 + Complex.I) ^ 2 = 1 + 2 * Complex.I + Complex.I ^ 2 := by ring
      _ = 2 * Complex.I := by rw [Complex.I_sq]; ring
  rw [hnum]
  field_simp

lemma zeta8_four : zeta8 ^ 4 = -1 := by
  calc zeta8 ^ 4 = (zeta8 ^ 2) ^ 2 := by ring
    _ = -1 := by rw [zeta8_sq, Complex.I_sq]

lemma conj_zeta8 : starRingEnd ℂ zeta8 = -zeta8 ^ 3 := by
  have h1 : starRingEnd ℂ zeta8 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    simp only [zeta8, map_div₀, map_add, map_one, Complex.conj_I, Complex.conj_ofReal]
    ring
  have h2 : -zeta8 ^ 3 = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
    calc -zeta8 ^ 3 = -(zeta8 ^ 2 * zeta8) := by ring
      _ = -(Complex.I * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))) := by rw [zeta8_sq]; rfl
      _ = (-(Complex.I + Complex.I ^ 2)) / (Real.sqrt 2 : ℂ) := by ring
      _ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by rw [Complex.I_sq]; ring
  rw [h1, h2]

private lemma complex_smul_decomp (z : ℂ) (v : V3) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  ext j
  simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
  calc z * v j = (↑z.re + ↑z.im * Complex.I) * v j := by rw [Complex.re_add_im]
    _ = ↑z.re * v j + ↑z.im * (Complex.I * v j) := by ring

private lemma isForm10_smul {φ : V3 →ₗ[ℝ] ℂ} (hφ : IsForm10 φ) (z : ℂ) (v : V3) :
    φ (z • v) = z * φ v := by
  rw [complex_smul_decomp, map_add, map_smul, map_smul, hφ v,
    Complex.real_smul, Complex.real_smul]
  calc ↑z.re * φ v + ↑z.im * (Complex.I * φ v)
      = (↑z.re + ↑z.im * Complex.I) * φ v := by ring
    _ = z * φ v := by rw [Complex.re_add_im]

private lemma isForm01_smul {φ : V3 →ₗ[ℝ] ℂ} (hφ : IsForm01 φ) (z : ℂ) (v : V3) :
    φ (z • v) = starRingEnd ℂ z * φ v := by
  rw [complex_smul_decomp, map_add, map_smul, map_smul, hφ v,
    Complex.real_smul, Complex.real_smul]
  have hcj : starRingEnd ℂ z = ↑z.re - ↑z.im * Complex.I := by apply Complex.ext <;> simp
  rw [hcj]; ring

noncomputable def stdTriple : Fin 3 → V3 :=
  ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

noncomputable def killF2 (η : Form3) : ℂ :=
  η (Complex.I • stdTriple) - (zeta8 + zeta8 ^ 3) * η (zeta8 • stdTriple) - η stdTriple

private lemma exterior_smul_eval {α : Fin 3 → (V3 →ₗ[ℝ] ℂ)} {S : Finset (Fin 3)}
    (h10 : ∀ j ∈ S, IsForm10 (α j)) (h01 : ∀ j ∉ S, IsForm01 (α j)) (z : ℂ) :
    exteriorProduct V3 α (z • stdTriple) =
      (z ^ S.card * (starRingEnd ℂ z) ^ (3 - S.card)) * exteriorProduct V3 α stdTriple := by
  classical
  simp only [exteriorProduct, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Pi.smul_apply, Units.smul_def, zsmul_eq_mul]
  have hprod : (∏ i : Fin 3, α i (z • stdTriple (σ i))) =
      (∏ i : Fin 3, if i ∈ S then z else starRingEnd ℂ z) *
        ∏ i : Fin 3, α i (stdTriple (σ i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, isForm10_smul (h10 i hi)]
    · simp [hi, isForm01_smul (h01 i hi)]
  have hfac : (∏ i : Fin 3, if i ∈ S then z else starRingEnd ℂ z) =
      z ^ S.card * (starRingEnd ℂ z) ^ (3 - S.card) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have hf1 : Finset.filter (· ∈ S) Finset.univ = S := by ext i; simp
    have hf2 : Finset.filter (fun i : Fin 3 => i ∉ S) Finset.univ = Finset.univ \ S := by
      ext i; simp
    have hcard : (Finset.univ \ S).card = 3 - S.card := by
      have hsc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      have hu : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    have hp1 : (∏ x ∈ S, if x ∈ S then z else starRingEnd ℂ z) = z ^ S.card := by
      calc (∏ x ∈ S, if x ∈ S then z else starRingEnd ℂ z)
          = ∏ _x ∈ S, z := Finset.prod_congr rfl fun x hx => if_pos hx
        _ = z ^ S.card := Finset.prod_const z
    have hp2 : (∏ x ∈ Finset.univ \ S, if x ∈ S then z else starRingEnd ℂ z) =
        (starRingEnd ℂ z) ^ (3 - S.card) := by
      calc (∏ x ∈ Finset.univ \ S, if x ∈ S then z else starRingEnd ℂ z)
          = ∏ _x ∈ Finset.univ \ S, starRingEnd ℂ z :=
            Finset.prod_congr rfl fun x hx => if_neg (Finset.mem_sdiff.mp hx).2
        _ = (starRingEnd ℂ z) ^ (3 - S.card) := by rw [Finset.prod_const, hcard]
    rw [hf1, hf2, hp1, hp2]
  rw [hprod, hfac]
  ring

lemma killF2_eq_zero_of_mem {η : Form3} (hη : η ∈ F2) : killF2 η = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
  · rintro _ ⟨α, S, hcard, h10, h01, rfl⟩
    have hle : S.card ≤ 3 := by
      have h1 := Finset.card_le_univ S
      have h2 : Fintype.card (Fin 3) = 3 := by decide
      omega
    unfold killF2
    rw [exterior_smul_eval h10 h01 Complex.I, exterior_smul_eval h10 h01 zeta8, conj_zeta8]
    have hconjI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    rw [hconjI]
    have hcases : S.card = 2 ∨ S.card = 3 := by omega
    rcases hcases with hc | hc
    · rw [hc]
      have hcoeff : Complex.I ^ 2 * (-Complex.I) ^ 1 -
          (zeta8 + zeta8 ^ 3) * (zeta8 ^ 2 * (-zeta8 ^ 3) ^ 1) - 1 = 0 := by
        calc Complex.I ^ 2 * (-Complex.I) ^ 1 -
              (zeta8 + zeta8 ^ 3) * (zeta8 ^ 2 * (-zeta8 ^ 3) ^ 1) - 1
            = (zeta8 ^ 4) ^ 2 - 1 := by
              rw [← zeta8_sq]; ring
          _ = 0 := by rw [zeta8_four]; ring
      linear_combination exteriorProduct V3 α stdTriple * hcoeff
    · rw [hc]
      have hcoeff : Complex.I ^ 3 * (-Complex.I) ^ 0 -
          (zeta8 + zeta8 ^ 3) * (zeta8 ^ 3 * (-zeta8 ^ 3) ^ 0) - 1 = 0 := by
        calc Complex.I ^ 3 * (-Complex.I) ^ 0 -
              (zeta8 + zeta8 ^ 3) * (zeta8 ^ 3 * (-zeta8 ^ 3) ^ 0) - 1
            = (zeta8 ^ 2) ^ 3 - zeta8 ^ 4 - (zeta8 ^ 2) ^ 3 - 1 := by
              rw [← zeta8_sq]; ring
          _ = 0 := by rw [zeta8_four]; ring
      linear_combination exteriorProduct V3 α stdTriple * hcoeff
  · simp [killF2]
  · intro x y _ _ hx hy
    have hadd : killF2 (x + y) = killF2 x + killF2 y := by simp [killF2]; ring
    rw [hadd, hx, hy, add_zero]
  · intro c x _ hx
    have hsmul : killF2 (c • x) = c * killF2 x := by simp [killF2]; ring
    rw [hsmul, hx, mul_zero]

private lemma w3_diag_eval {α₀ α₁ α₂ : V3 →ₗ[ℝ] ℂ} {z : ℂ} {c0 c1 c2 : ℂ}
    (h0 : ∀ k : Fin 3, α₀ (z • stdTriple k) = if k = 0 then c0 else 0)
    (h1 : ∀ k : Fin 3, α₁ (z • stdTriple k) = if k = 1 then c1 else 0)
    (h2 : ∀ k : Fin 3, α₂ (z • stdTriple k) = if k = 2 then c2 else 0) :
    w3 α₀ α₁ α₂ (z • stdTriple) = c0 * c1 * c2 := by
  rw [w3_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
  · simp [h0, h1, h2]
  · intro σ _ hσ
    simp only [Pi.smul_apply, h0 (σ 0), h1 (σ 1), h2 (σ 2)]
    by_cases hs0 : σ 0 = 0
    · by_cases hs1 : σ 1 = 1
      · have hs2 : σ 2 = 2 := by
          have hinj := σ.injective
          have h20 : σ 2 ≠ 0 := fun h => by
            have heq : (2 : Fin 3) = 0 := hinj (h.trans hs0.symm)
            exact absurd heq (by decide)
          have h21 : σ 2 ≠ 1 := fun h => by
            have heq : (2 : Fin 3) = 1 := hinj (h.trans hs1.symm)
            exact absurd heq (by decide)
          have hv := (σ 2).isLt
          have hne0 : (σ 2).1 ≠ 0 := fun h => h20 (Fin.ext h)
          have hne1 : (σ 2).1 ≠ 1 := fun h => h21 (Fin.ext h)
          exact Fin.ext (by omega)
        exfalso; apply hσ; ext i; fin_cases i <;> simp [hs0, hs1, hs2]
      · simp [hs1]
    · simp [hs0]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma eForm_std (j k : Fin 3) (z : ℂ) :
    eForm j (z • stdTriple k) = if k = j then (z.re : ℂ) else 0 := by
  fin_cases j <;> fin_cases k <;> simp [eForm, stdTriple]

private lemma fForm_std (j k : Fin 3) (z : ℂ) :
    fForm j (z • stdTriple k) = if k = j then ((z.im / cbrt2 : ℝ) : ℂ) else 0 := by
  fin_cases j <;> fin_cases k <;> simp [fForm, stdTriple]

private lemma u0_std (z : ℂ) : u0 (z • stdTriple) = (z.re : ℂ) ^ 3 := by
  rw [u0, w3_diag_eval (eForm_std 0 · z) (eForm_std 1 · z) (eForm_std 2 · z)]
  ring

private lemma u2_std (z : ℂ) :
    u2 (z • stdTriple) = 3 * (z.re : ℂ) * ((z.im / cbrt2 : ℝ) : ℂ) ^ 2 := by
  simp only [u2, AlternatingMap.add_apply]
  rw [w3_diag_eval (eForm_std 0 · z) (fForm_std 1 · z) (fForm_std 2 · z),
      w3_diag_eval (fForm_std 0 · z) (eForm_std 1 · z) (fForm_std 2 · z),
      w3_diag_eval (fForm_std 0 · z) (fForm_std 1 · z) (eForm_std 2 · z)]
  ring

private lemma zeta8_add_cube : zeta8 + zeta8 ^ 3 = Complex.I * (Real.sqrt 2 : ℂ) := by
  have hs := sqrt2_ne_complex
  calc zeta8 + zeta8 ^ 3 = zeta8 * (1 + zeta8 ^ 2) := by ring
    _ = ((1 + Complex.I) / (Real.sqrt 2 : ℂ)) * (1 + Complex.I) := by rw [zeta8_sq]; rfl
    _ = (1 + 2 * Complex.I + Complex.I ^ 2) / (Real.sqrt 2 : ℂ) := by ring
    _ = (2 * Complex.I) / (Real.sqrt 2 : ℂ) := by rw [Complex.I_sq]; ring
    _ = ((Real.sqrt 2 : ℂ) ^ 2 * Complex.I) / (Real.sqrt 2 : ℂ) := by rw [sqrt2_sq_complex]
    _ = Complex.I * (Real.sqrt 2 : ℂ) := by field_simp

private lemma zeta8_re : (zeta8.re : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
  have h : zeta8.re = 1 / Real.sqrt 2 := by
    have h1 : zeta8 = ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      simp only [zeta8, Complex.ofReal_div, Complex.ofReal_one]; ring
    rw [h1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [h, Complex.ofReal_div, Complex.ofReal_one]

private lemma zeta8_im : (zeta8.im : ℂ) = 1 / (Real.sqrt 2 : ℂ) := by
  have h : zeta8.im = 1 / Real.sqrt 2 := by
    have h1 : zeta8 = ((1 / Real.sqrt 2 : ℝ) : ℂ) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I := by
      simp only [zeta8, Complex.ofReal_div, Complex.ofReal_one]; ring
    rw [h1]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  rw [h, Complex.ofReal_div, Complex.ofReal_one]

private lemma u0_zeta8 : u0 (zeta8 • stdTriple) = 1 / (2 * (Real.sqrt 2 : ℂ)) := by
  rw [u0_std, zeta8_re]
  calc (1 / (Real.sqrt 2 : ℂ)) ^ 3
      = 1 / ((Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) := by ring
    _ = 1 / (2 * (Real.sqrt 2 : ℂ)) := by rw [sqrt2_sq_complex]

private lemma t2_u2_zeta8 :
    ((cbrt2 ^ 2 : ℝ) : ℂ) * u2 (zeta8 • stdTriple) = 3 / (2 * (Real.sqrt 2 : ℂ)) := by
  have hc : (cbrt2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr cbrt2_ne_zero
  have hs := sqrt2_ne_complex
  rw [u2_std, Complex.ofReal_pow, Complex.ofReal_div, zeta8_re, zeta8_im]
  have hsimp : (cbrt2 : ℂ) ^ 2 * (3 * (1 / (Real.sqrt 2 : ℂ)) *
      (1 / (Real.sqrt 2 : ℂ) / (cbrt2 : ℂ)) ^ 2) =
      3 / ((Real.sqrt 2 : ℂ) ^ 2 * (Real.sqrt 2 : ℂ)) := by field_simp
  rw [hsimp, sqrt2_sq_complex]

lemma qMap_alpha0_ne_zero : qMap alpha0 ≠ 0 := by
  intro h
  have hk := killF2_eq_zero_of_mem ((Submodule.Quotient.mk_eq_zero F2).mp h)
  have h1 : alpha0 stdTriple = 1 := by
    rw [← one_smul ℂ stdTriple]
    simp only [alpha0, AlternatingMap.sub_apply, AlternatingMap.smul_apply, u0_std, u2_std]
    simp
  have hI : alpha0 (Complex.I • stdTriple) = 0 := by
    simp [alpha0, u0_std, u2_std]
  have hz : alpha0 (zeta8 • stdTriple) = -1 / (Real.sqrt 2 : ℂ) := by
    simp only [alpha0, real_smul_eq_complex, AlternatingMap.sub_apply, AlternatingMap.smul_apply,
      smul_eq_mul, u0_zeta8, t2_u2_zeta8]
    have hs := sqrt2_ne_complex
    field_simp
    norm_num
  have hval : killF2 alpha0 = Complex.I - 1 := by
    have hs := sqrt2_ne_complex
    unfold killF2
    rw [hI, h1, hz, zeta8_add_cube]
    have hmul : Complex.I * (Real.sqrt 2 : ℂ) * (-1 / (Real.sqrt 2 : ℂ)) = -Complex.I := by
      field_simp
    rw [hmul]; ring
  rw [hval] at hk
  have hre := congr_arg Complex.re hk
  simp at hre

lemma qMap_alphaS_ne_zero : qMap alphaS ≠ 0 := by
  intro h
  have hk := killF2_eq_zero_of_mem ((Submodule.Quotient.mk_eq_zero F2).mp h)
  have h1 : alphaS stdTriple = 3 := by
    rw [← one_smul ℂ stdTriple]
    simp only [alphaS, AlternatingMap.add_apply, AlternatingMap.smul_apply, u0_std, u2_std]
    norm_num
  have hI : alphaS (Complex.I • stdTriple) = 0 := by
    simp [alphaS, u0_std, u2_std]
  have hz : alphaS (zeta8 • stdTriple) = 3 / (Real.sqrt 2 : ℂ) := by
    simp only [alphaS, real_smul_eq_complex, AlternatingMap.add_apply, AlternatingMap.smul_apply,
      smul_eq_mul, u0_zeta8, t2_u2_zeta8, Complex.ofReal_ofNat]
    have hs := sqrt2_ne_complex
    field_simp
    norm_num
  have hval : killF2 alphaS = -3 * Complex.I - 3 := by
    have hs := sqrt2_ne_complex
    unfold killF2
    rw [hI, h1, hz, zeta8_add_cube]
    have hmul : Complex.I * (Real.sqrt 2 : ℂ) * (3 / (Real.sqrt 2 : ℂ)) = 3 * Complex.I := by
      field_simp
    rw [hmul]; ring
  rw [hval] at hk
  have hre := congr_arg Complex.re hk
  simp at hre

/-! ### Obstruction to a Riemann form on `J²(A)` -/

private lemma alt_skew {W : Type*} [AddCommGroup W] [Module ℝ W]
    {E : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (halt : ∀ x, E x x = 0) (x y : W) :
    E y x = -E x y := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  linarith

theorem no_riemann_form_J2 :
    ¬ IsComplexAbelianVariety (GriffithsJacobianSpace V3 2)
        (griffithsJacobianLattice V3 lat3 2) := by
  rintro ⟨_, E, halt, hint, hinv, hpos⟩
  obtain ⟨q01, hq01⟩ := hint _ qu0_mem _ qu1_mem
  obtain ⟨q02, hq02⟩ := hint _ qu0_mem _ qu2_mem
  obtain ⟨q03, hq03⟩ := hint _ qu0_mem _ qu3_mem
  obtain ⟨q12, hq12⟩ := hint _ qu1_mem _ qu2_mem
  obtain ⟨q13, hq13⟩ := hint _ qu1_mem _ qu3_mem
  obtain ⟨q23, hq23⟩ := hint _ qu2_mem _ qu3_mem
  have hq10 : E (qMap u1) (qMap u0) = -(q01 : ℝ) := by rw [alt_skew halt, hq01]
  have hq20 : E (qMap u2) (qMap u0) = -(q02 : ℝ) := by rw [alt_skew halt, hq02]
  have hq30 : E (qMap u3) (qMap u0) = -(q03 : ℝ) := by rw [alt_skew halt, hq03]
  have hq21 : E (qMap u2) (qMap u1) = -(q12 : ℝ) := by rw [alt_skew halt, hq12]
  have hq31 : E (qMap u3) (qMap u1) = -(q13 : ℝ) := by rw [alt_skew halt, hq13]
  have hq32 : E (qMap u3) (qMap u2) = -(q23 : ℝ) := by rw [alt_skew halt, hq23]
  have hI0 : Complex.I • qMap alpha0 = qMap beta0 :=
    I_smul_qMap_eq (omega0_decomp ▸ omega0_mem_F2)
  have hIS : Complex.I • qMap alphaS = qMap betaS :=
    I_smul_qMap_eq (omegaS_decomp ▸ omegaS_mem_F2)
  have hmapR : ∀ (r : ℝ) (η : Form3), qMap (r • η) = r • qMap η := fun _ _ => rfl
  -- First Riemann bilinear relation (imaginary part): E(alpha0, betaS) + E(beta0, alphaS) = 0
  have hrel2 : E (qMap alpha0) (qMap betaS) + E (qMap beta0) (qMap alphaS) = 0 := by
    have h := hinv (qMap alpha0) (Complex.I • qMap alphaS)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, LinearMap.map_neg, hI0, hIS] at h
    linarith
  have he1 : E (qMap alpha0) (qMap betaS) =
      6 * (q03 : ℝ) + 2 * (q12 : ℝ) + (q01 : ℝ) * cbrt2 - 6 * (q23 : ℝ) * cbrt2 ^ 2 := by
    simp only [alpha0, betaS, map_sub, map_add, hmapR, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hq01, hq03, hq21, hq23]
    linear_combination (q12 : ℝ) * cbrt2_cubed
  have he2 : E (qMap beta0) (qMap alphaS) =
      6 * (q03 : ℝ) + 2 * (q12 : ℝ) - 3 * (q01 : ℝ) * cbrt2 + 2 * (q23 : ℝ) * cbrt2 ^ 2 := by
    simp only [beta0, alphaS, map_sub, map_add, hmapR, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hq10, hq12, hq30, hq32]
    linear_combination (q12 : ℝ) * cbrt2_cubed
  have hlin2 :
      ((6 * q03 + 2 * q12 : ℤ) : ℝ) + ((-q01 : ℤ) : ℝ) * cbrt2 +
        ((-2 * q23 : ℤ) : ℝ) * cbrt2 ^ 2 = 0 := by
    push_cast
    linarith
  obtain ⟨h03_12, h01_z, h23_z⟩ := cbrt2_linear_independent hlin2
  have hq01' : (q01 : ℝ) = 0 := by exact_mod_cast (show q01 = 0 by omega)
  have hq23' : (q23 : ℝ) = 0 := by exact_mod_cast (show q23 = 0 by omega)
  have hq12' : (q12 : ℝ) = -3 * (q03 : ℝ) := by
    exact_mod_cast (show q12 = -3 * q03 by omega)
  -- Second Riemann bilinear relation (positivity) on alpha0 and alphaS
  have hp0 : 0 < E (qMap beta0) (qMap alpha0) := by
    rw [← hI0]; exact hpos _ qMap_alpha0_ne_zero
  have hpS : 0 < E (qMap betaS) (qMap alphaS) := by
    rw [← hIS]; exact hpos _ qMap_alphaS_ne_zero
  have hv0 : E (qMap beta0) (qMap alpha0) = 8 * (q03 : ℝ) := by
    simp only [beta0, alpha0, map_sub, hmapR, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hq10, hq12, hq30, hq32, hq01', hq23', hq12']
    linear_combination 3 * (q03 : ℝ) * cbrt2_cubed
  have hvS : E (qMap betaS) (qMap alphaS) = -24 * (q03 : ℝ) := by
    simp only [betaS, alphaS, map_add, hmapR, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hq10, hq12, hq30, hq32, hq01', hq23', hq12']
    linear_combination -3 * (q03 : ℝ) * cbrt2_cubed
  linarith

theorem not_main : ¬ (type_of% @OMA.S_mo_319120.main) := fun h =>
  no_riemann_form_J2 (h 3 lat3 isAbelian_lat3 2 (by omega) (by omega))

end Mo319120Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319120.main) :=
  Mo319120Proof.not_main
