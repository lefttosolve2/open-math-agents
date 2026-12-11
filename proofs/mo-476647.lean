import OMAStatements.S_mo_476647

namespace OMA.P_mo_476647

open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology
open OMA.S_mo_476647 Metric Filter

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S2 := Metric.sphere (0 : E3) 1

instance instFactE3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)

lemma eq_zero_of_fin2_fin3 (α : ContinuousAlternatingMap ℝ (Model 1) ℝ (Fin 3)) : α = 0 := by
  ext v
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 2, (b.repr (v i) j) • b j := by
    intro i
    simpa using (b.sum_repr (v i)).symm
  have hsum : α v = ∑ f : Fin 3 → Fin 2, (∏ i : Fin 3, b.repr (v i) (f i)) * α (fun i => b (f i)) := by
    conv_lhs =>
      arg 2
      ext i
      rw [hv i]
    change α.toContinuousMultilinearMap (fun i => ∑ j ∈ Finset.univ, (b.repr (v i) j) • b j) = _
    rw [α.toContinuousMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun f _ => ?_
    change α.toContinuousMultilinearMap (fun i => (b.repr (v i) (f i)) • b (f i)) = _
    rw [α.toContinuousMultilinearMap.map_smul_univ]
    simp [smul_eq_mul]
  rw [hsum]
  refine Finset.sum_eq_zero fun f _ => ?_
  have hcard : Fintype.card (Fin 2) < Fintype.card (Fin 3) := by decide
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have h0 : α (fun k => b (f k)) = 0 :=
    α.map_eq_zero_of_eq (fun k => b (f k)) (congrArg b hfeq) hij
  rw [h0, mul_zero]

noncomputable def actCircle (c : ℂ) (x : E3) : E3 :=
  !₂[c.re * x 0 - c.im * x 1, c.im * x 0 + c.re * x 1, x 2]

lemma actCircle_one (x : E3) : actCircle 1 x = x := by
  ext i
  fin_cases i <;> simp [actCircle]

lemma actCircle_mul (c₁ c₂ : ℂ) (x : E3) :
    actCircle (c₁ * c₂) x = actCircle c₁ (actCircle c₂ x) := by
  ext i
  fin_cases i <;> simp [actCircle, Complex.mul_re, Complex.mul_im] <;> ring

lemma norm_actCircle_of_mem_circle (c : Circle) (x : E3) :
    ‖actCircle (c : ℂ) x‖ = ‖x‖ := by
  have hc : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
    have h1 : ‖(c : ℂ)‖ = 1 := Circle.norm_coe c
    have h2 : Complex.normSq (c : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    simpa [Complex.normSq_apply, sq] using h2
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  simp only [actCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    ((c : ℂ).re * x 0 - (c : ℂ).im * x 1) ^ 2 +
        ((c : ℂ).im * x 0 + (c : ℂ).re * x 1) ^ 2 + x 2 ^ 2
      = ((c : ℂ).re ^ 2 + (c : ℂ).im ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by ring
    _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hc, one_mul]

noncomputable instance instAddActionS2 : AddAction (Torus 1) S2 where
  vadd t x := ⟨actCircle (AddCircle.toCircle (t 0) : ℂ) x.1, by
    simpa [mem_sphere_zero_iff_norm, norm_actCircle_of_mem_circle] using x.2⟩
  zero_vadd x := by
    ext1
    change actCircle (AddCircle.toCircle (0 : AddCircle (1 : ℝ)) : ℂ) x.1 = x.1
    simp [actCircle_one]
  add_vadd t₁ t₂ x := by
    ext1
    change actCircle (AddCircle.toCircle (t₁ 0 + t₂ 0) : ℂ) x.1 =
      actCircle (AddCircle.toCircle (t₁ 0) : ℂ) (actCircle (AddCircle.toCircle (t₂ 0) : ℂ) x.1)
    rw [AddCircle.toCircle_add, Circle.coe_mul, actCircle_mul]

lemma torusProjection_vadd_coe (t : Fin 1 → ℝ) (x : S2) :
    ((torusProjection t +ᵥ x : S2) : E3) =
      !₂[Real.cos (2 * Real.pi * t 0) * (x : E3) 0 - Real.sin (2 * Real.pi * t 0) * (x : E3) 1,
         Real.sin (2 * Real.pi * t 0) * (x : E3) 0 + Real.cos (2 * Real.pi * t 0) * (x : E3) 1,
         (x : E3) 2] := by
  change actCircle (AddCircle.toCircle (torusProjection t 0) : ℂ) x.1 = _
  simp only [torusProjection]
  have hre : (Complex.exp (↑(2 * Real.pi * t 0) * Complex.I)).re = Real.cos (2 * Real.pi * t 0) :=
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * t 0)
  have him : (Complex.exp (↑(2 * Real.pi * t 0) * Complex.I)).im = Real.sin (2 * Real.pi * t 0) :=
    Complex.exp_ofReal_mul_I_im (2 * Real.pi * t 0)
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
  ext i
  fin_cases i <;>
    simp only [actCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hre, him]

noncomputable def vec3Map : (Fin 3 → ℝ) →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

lemma vec3Map_apply (f : Fin 3 → ℝ) : vec3Map f = !₂[f 0, f 1, f 2] := by
  ext i
  fin_cases i <;> rfl

lemma contMDiff_act_S2 :
    ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun p : (Fin 1 → ℝ) × S2 => torusProjection p.1 +ᵥ p.2) := by
  apply ContMDiff.codRestrict_sphere
  have h1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => p.1 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0).contMDiff.comp contMDiff_fst)
  have h2 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      (fun p : (Fin 1 → ℝ) × S2 => (p.2 : E3)) :=
    (contMDiff_coe_sphere (n := 2) (E := E3)).comp contMDiff_snd
  have hc : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => Real.cos (2 * Real.pi * p.1 0)) :=
    Real.contDiff_cos.contMDiff.comp ((contMDiff_const.mul h1))
  have hs : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => Real.sin (2 * Real.pi * p.1 0)) :=
    Real.contDiff_sin.contMDiff.comp ((contMDiff_const.mul h1))
  have hx0 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => (p.2 : E3) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff.comp h2
  have hx1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => (p.2 : E3) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contMDiff.comp h2
  have hx2 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : (Fin 1 → ℝ) × S2 => (p.2 : E3) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp h2
  have hvec : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      (fun p : (Fin 1 → ℝ) × S2 =>
        (Real.cos (2 * Real.pi * p.1 0) * (p.2 : E3) 0 -
          Real.sin (2 * Real.pi * p.1 0) * (p.2 : E3) 1) •
            EuclideanSpace.basisFun (Fin 3) ℝ 0 +
        (Real.sin (2 * Real.pi * p.1 0) * (p.2 : E3) 0 +
          Real.cos (2 * Real.pi * p.1 0) * (p.2 : E3) 1) •
            EuclideanSpace.basisFun (Fin 3) ℝ 1 +
        ((p.2 : E3) 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
    refine (((hc.mul hx0).sub (hs.mul hx1)).smul contMDiff_const).add ?_ |>.add
      (hx2.smul contMDiff_const)
    exact ((hs.mul hx0).add (hc.mul hx1)).smul contMDiff_const
  refine hvec.congr fun p => ?_
  change ((torusProjection p.1 +ᵥ p.2 : S2) : E3) = _
  rw [torusProjection_vadd_coe]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

noncomputable def det3Alt : E3 [⋀^Fin 3]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap

lemma det3Alt_apply (m : Fin 3 → E3) :
    det3Alt m =
      m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
      m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
      m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0) := by
  change Matrix.det (Matrix.of (fun i j => m i j)) = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  ring

noncomputable def det3 : E3 [⋀^Fin 3]→L[ℝ] ℝ :=
  det3Alt.mkContinuous 6 fun m => by
    rw [Real.norm_eq_abs, det3Alt_apply]
    have hle : ∀ i j : Fin 3, |m i j| ≤ ‖m i‖ := fun i j => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (m i) j
    have hprod : ∏ i : Fin 3, ‖m i‖ = ‖m 0‖ * ‖m 1‖ * ‖m 2‖ := by
      rw [Fin.prod_univ_three, mul_assoc]
    rw [hprod]
    have h01 : |m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1)| ≤ 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by
      rw [abs_mul]
      calc |m 0 0| * |m 1 1 * m 2 2 - m 1 2 * m 2 1|
          ≤ ‖m 0‖ * (|m 1 1 * m 2 2| + |m 1 2 * m 2 1|) :=
            mul_le_mul (hle 0 0) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖m 0‖ * (‖m 1‖ * ‖m 2‖ + ‖m 1‖ * ‖m 2‖) := by
            gcongr
            · rw [abs_mul]; exact mul_le_mul (hle 1 1) (hle 2 2) (abs_nonneg _) (norm_nonneg _)
            · rw [abs_mul]; exact mul_le_mul (hle 1 2) (hle 2 1) (abs_nonneg _) (norm_nonneg _)
        _ = 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
    have h02 : |m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0)| ≤ 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by
      rw [abs_mul]
      calc |m 0 1| * |m 1 0 * m 2 2 - m 1 2 * m 2 0|
          ≤ ‖m 0‖ * (|m 1 0 * m 2 2| + |m 1 2 * m 2 0|) :=
            mul_le_mul (hle 0 1) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖m 0‖ * (‖m 1‖ * ‖m 2‖ + ‖m 1‖ * ‖m 2‖) := by
            gcongr
            · rw [abs_mul]; exact mul_le_mul (hle 1 0) (hle 2 2) (abs_nonneg _) (norm_nonneg _)
            · rw [abs_mul]; exact mul_le_mul (hle 1 2) (hle 2 0) (abs_nonneg _) (norm_nonneg _)
        _ = 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
    have h03 : |m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)| ≤ 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by
      rw [abs_mul]
      calc |m 0 2| * |m 1 0 * m 2 1 - m 1 1 * m 2 0|
          ≤ ‖m 0‖ * (|m 1 0 * m 2 1| + |m 1 1 * m 2 0|) :=
            mul_le_mul (hle 0 2) (abs_sub _ _) (abs_nonneg _) (norm_nonneg _)
        _ ≤ ‖m 0‖ * (‖m 1‖ * ‖m 2‖ + ‖m 1‖ * ‖m 2‖) := by
            gcongr
            · rw [abs_mul]; exact mul_le_mul (hle 1 0) (hle 2 1) (abs_nonneg _) (norm_nonneg _)
            · rw [abs_mul]; exact mul_le_mul (hle 1 1) (hle 2 0) (abs_nonneg _) (norm_nonneg _)
        _ = 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring
    calc |m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
            m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0) +
            m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)|
        ≤ |m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1) -
            m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0)| +
            |m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)| := abs_add_le _ _
      _ ≤ |m 0 0 * (m 1 1 * m 2 2 - m 1 2 * m 2 1)| +
            |m 0 1 * (m 1 0 * m 2 2 - m 1 2 * m 2 0)| +
            |m 0 2 * (m 1 0 * m 2 1 - m 1 1 * m 2 0)| := by
            gcongr; exact abs_sub _ _
      _ ≤ 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) + 2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) +
            2 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by linarith
      _ = 6 * (‖m 0‖ * ‖m 1‖ * ‖m 2‖) := by ring

lemma det3_apply (a b c : E3) :
    det3 ![a, b, c] =
      a 0 * (b 1 * c 2 - b 2 * c 1) -
      a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) :=
  det3Alt_apply ![a, b, c]

noncomputable def Dι (x : S2) : TangentSpace (𝓡 2) x →L[ℝ] E3 :=
  mvfderiv (𝓡 2) ((↑) : S2 → E3) x

noncomputable def formS2 : TwoForm 1 S2 := fun x =>
  (det3.curryLeft (x : E3)).compContinuousLinearMap (Dι x)

lemma formS2_apply (x : S2) (u v : TangentSpace (𝓡 2) x) :
    formS2 x ![u, v] = det3 ![(x : E3), Dι x u, Dι x v] := by
  simp only [formS2, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

noncomputable def det2Alt : Model 1 [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  Matrix.detRowAlternating.compLinearMap (EuclideanSpace.equiv (Fin 2) ℝ).toLinearMap

noncomputable def det2 : Model 1 [⋀^Fin 2]→L[ℝ] ℝ :=
  det2Alt.mkContinuous 2 fun m => by
    rw [Real.norm_eq_abs]
    change |Matrix.det (Matrix.of (fun i j => m i j))| ≤ 2 * ∏ i : Fin 2, ‖m i‖
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.prod_univ_two]
    have hle : ∀ i j : Fin 2, |m i j| ≤ ‖m i‖ := fun i j => by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (m i) j
    calc |m 0 0 * m 1 1 - m 0 1 * m 1 0|
        ≤ |m 0 0 * m 1 1| + |m 0 1 * m 1 0| := abs_sub _ _
      _ ≤ ‖m 0‖ * ‖m 1‖ + ‖m 0‖ * ‖m 1‖ := by
          gcongr <;> rw [abs_mul] <;> gcongr <;> exact hle _ _
      _ = 2 * (‖m 0‖ * ‖m 1‖) := by ring

lemma det2_basis :
    det2 ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] = 1 := by
  change Matrix.det (Matrix.of (fun i j : Fin 2 =>
    (![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1] i) j)) = 1
  rw [Matrix.det_fin_two]
  simp [EuclideanSpace.basisFun_apply]

lemma continuousAlternatingMap_eq_smul_det2 (α : Model 1 [⋀^Fin 2]→L[ℝ] ℝ) :
    α = (α ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) • det2 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  ext m
  have hm0 : m 0 = m 0 0 • e 0 + m 0 1 • e 1 := by
    have h := (e.sum_repr (m 0)).symm
    simpa [e, Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using h
  have hm1 : m 1 = m 1 0 • e 0 + m 1 1 • e 1 := by
    have h := (e.sum_repr (m 1)).symm
    simpa [e, Fin.sum_univ_two, EuclideanSpace.basisFun_repr] using h
  have hmeq : m = ![m 0, m 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hmeq, hm0, hm1]
  have expand : ∀ (β : Model 1 [⋀^Fin 2]→L[ℝ] ℝ),
      β ![m 0 0 • e 0 + m 0 1 • e 1, m 1 0 • e 0 + m 1 1 • e 1] =
        (m 0 0 * m 1 1 - m 0 1 * m 1 0) * β ![e 0, e 1] := by
    intro β
    have h00 : β ![e 0, e 0] = 0 := β.map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    have h11 : β ![e 1, e 1] = 0 := β.map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
    have h10 : β ![e 1, e 0] = -β ![e 0, e 1] := by
      have hs := β.map_swap ![e 0, e 1] (by decide : (0 : Fin 2) ≠ 1)
      have hswap : ![e 0, e 1] ∘ Equiv.swap (0 : Fin 2) 1 = ![e 1, e 0] := by
        ext k; fin_cases k <;> rfl
      rw [hswap] at hs
      exact hs
    have ha1 : ![m 0 0 • e 0 + m 0 1 • e 1, m 1 0 • e 0 + m 1 1 • e 1] =
        Function.update ![e 0, m 1 0 • e 0 + m 1 1 • e 1] 0 (m 0 0 • e 0 + m 0 1 • e 1) := by
      ext i; fin_cases i <;> rfl
    calc β ![m 0 0 • e 0 + m 0 1 • e 1, m 1 0 • e 0 + m 1 1 • e 1]
        = m 0 0 * β ![e 0, m 1 0 • e 0 + m 1 1 • e 1] +
            m 0 1 * β ![e 1, m 1 0 • e 0 + m 1 1 • e 1] := by
          have hu0 : Function.update ![e 0, m 1 0 • e 0 + m 1 1 • e 1] 0 (e 0) =
              ![e 0, m 1 0 • e 0 + m 1 1 • e 1] := by ext k; fin_cases k <;> rfl
          have hu1 : Function.update ![e 0, m 1 0 • e 0 + m 1 1 • e 1] 0 (e 1) =
              ![e 1, m 1 0 • e 0 + m 1 1 • e 1] := by ext k; fin_cases k <;> rfl
          rw [ha1, β.map_update_add, β.map_update_smul, β.map_update_smul, hu0, hu1]
          simp [smul_eq_mul]
      _ = m 0 0 * (m 1 0 * β ![e 0, e 0] + m 1 1 * β ![e 0, e 1]) +
            m 0 1 * (m 1 0 * β ![e 1, e 0] + m 1 1 * β ![e 1, e 1]) := by
          have hb0 : ![e 0, m 1 0 • e 0 + m 1 1 • e 1] =
              Function.update ![e 0, e 0] 1 (m 1 0 • e 0 + m 1 1 • e 1) := by
            ext i; fin_cases i <;> rfl
          have hb1 : ![e 1, m 1 0 • e 0 + m 1 1 • e 1] =
              Function.update ![e 1, e 0] 1 (m 1 0 • e 0 + m 1 1 • e 1) := by
            ext i; fin_cases i <;> rfl
          have hu00 : Function.update ![e 0, e 0] 1 (e 0) = ![e 0, e 0] := by
            ext k; fin_cases k <;> rfl
          have hu01 : Function.update ![e 0, e 0] 1 (e 1) = ![e 0, e 1] := by
            ext k; fin_cases k <;> rfl
          have hu10 : Function.update ![e 1, e 0] 1 (e 0) = ![e 1, e 0] := by
            ext k; fin_cases k <;> rfl
          have hu11 : Function.update ![e 1, e 0] 1 (e 1) = ![e 1, e 1] := by
            ext k; fin_cases k <;> rfl
          rw [hb0, β.map_update_add, β.map_update_smul, β.map_update_smul, hu00, hu01]
          rw [hb1, β.map_update_add, β.map_update_smul, β.map_update_smul, hu10, hu11]
          simp [smul_eq_mul]
      _ = (m 0 0 * m 1 1 - m 0 1 * m 1 0) * β ![e 0, e 1] := by
          rw [h00, h11, h10]; ring
  rw [expand α]
  have hdet2 : det2 ![e 0, e 1] = 1 := det2_basis
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, expand det2, hdet2]
  dsimp only [e]
  ring

lemma isSymplectic_S2 : IsSymplectic formS2 := by
  refine ⟨?_, ?_⟩
  · intro p
    let U := (chartAt (Model 1) p).target
    have hU : U = Set.univ := stereographic'_target (-p)
    refine ⟨?_, fun y _ => eq_zero_of_fin2_fin3 _⟩
    let g : Model 1 → S2 := (chartAt (Model 1) p).symm
    let φ : Model 1 → E3 := ((↑) : S2 → E3) ∘ g
    have hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g := by
      rw [← contMDiffOn_univ, ← hU]
      exact contMDiffOn_chart_symm
    have hφM : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ φ :=
      (contMDiff_coe_sphere (n := 2) (E := E3)).comp hg
    have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.mp hφM
    have hform : ∀ y : Model 1,
        formInChart formS2 p y =
          (det3 ![φ y, fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 0),
                       fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) • det2 := by
      intro y
      rw [continuousAlternatingMap_eq_smul_det2 (formInChart formS2 p y)]
      congr 1
      dsimp only [formInChart]
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      let L := (mfderiv (𝓡 2) (𝓡 2) g y).comp
        (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap
      have hvec : (⇑L ∘ ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) =
          ![L (EuclideanSpace.basisFun (Fin 2) ℝ 0), L (EuclideanSpace.basisFun (Fin 2) ℝ 1)] := by
        ext k; fin_cases k <;> rfl
      change (formS2 (g y)) (⇑L ∘ ![EuclideanSpace.basisFun (Fin 2) ℝ 0, EuclideanSpace.basisFun (Fin 2) ℝ 1]) = _
      rw [hvec, formS2_apply]
      have hchain : (Dι (g y)).comp L = fderiv ℝ φ y := by
        have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (g y) :=
          (contMDiff_coe_sphere (n := 2) (E := E3) (m := ∞)).mdifferentiableAt (by simp)
        have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) g y := hg.mdifferentiableAt (by simp)
        have h3 : mfderiv (𝓡 2) 𝓘(ℝ, E3) φ y =
            (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) (g y)).comp (mfderiv (𝓡 2) (𝓡 2) g y) :=
          mfderiv_comp y h1 h2
        ext v
        have hf : (fderiv ℝ φ y) v =
            NormedSpace.fromTangentSpace (φ y)
              (mfderiv (𝓡 2) 𝓘(ℝ, E3) φ y ((NormedSpace.fromTangentSpace y).symm v)) := by
          rw [mfderiv_eq_fderiv]
          rfl
        rw [hf, h3]
        rfl
      have h1 := DFunLike.congr_fun hchain (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      have h2 := DFunLike.congr_fun hchain (EuclideanSpace.basisFun (Fin 2) ℝ 1)
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      have hphi : (↑(g y) : E3) = φ y := rfl
      rw [h1, h2, hphi]
    rw [show formInChart formS2 p = fun y =>
        (det3 ![φ y, fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 0),
                     fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) • det2 from funext hform]
    have hdf : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
    have hc0 : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) :=
      (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.basisFun (Fin 2) ℝ 0)).contDiff.comp hdf
    have hc1 : ContDiff ℝ ∞ (fun y => fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) :=
      (ContinuousLinearMap.apply ℝ E3 (EuclideanSpace.basisFun (Fin 2) ℝ 1)).contDiff.comp hdf
    have hcoordφ : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => φ y i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ
    have hcoord0 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => (fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 0)) i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc0
    have hcoord1 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y => (fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 1)) i) := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hc1
    have hdet : ContDiff ℝ ∞ (fun y => det3 ![φ y,
        fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 0),
        fderiv ℝ φ y (EuclideanSpace.basisFun (Fin 2) ℝ 1)]) := by
      simp_rw [det3_apply]
      exact (((hcoordφ 0).mul (((hcoord0 1).mul (hcoord1 2)).sub ((hcoord0 2).mul (hcoord1 1)))).sub
        ((hcoordφ 1).mul (((hcoord0 0).mul (hcoord1 2)).sub ((hcoord0 2).mul (hcoord1 0))))).add
        ((hcoordφ 2).mul (((hcoord0 0).mul (hcoord1 1)).sub ((hcoord0 1).mul (hcoord1 0))))
    exact ((hdet.smul contDiff_const).contDiffOn)
  · intro x v hv
    let v' : E3 := Dι x v
    have hmem : v' ∈ (mvfderiv (𝓡 2) ((↑) : S2 → E3) x).range := ⟨v, rfl⟩
    rw [range_mvfderiv_subtypeVal (n := 2) x, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    let w' : E3 := !₂[(x : E3) 1 * v' 2 - (x : E3) 2 * v' 1,
                     (x : E3) 2 * v' 0 - (x : E3) 0 * v' 2,
                     (x : E3) 0 * v' 1 - (x : E3) 1 * v' 0]
    have hw_orth : w' ∈ (ℝ ∙ (x : E3))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [← range_mvfderiv_subtypeVal (n := 2) x] at hw_orth
    obtain ⟨w, hw⟩ := hw_orth
    change Dι x w = w' at hw
    have h0 := hv w
    rw [formS2_apply, hw, det3_apply] at h0
    have hxv : (x : E3) 0 * v' 0 + (x : E3) 1 * v' 1 + (x : E3) 2 * v' 2 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at hmem
      linarith
    have hxx : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
      have hn : ‖(x : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    have hid :
        (x : E3) 0 * (v' 1 * w' 2 - v' 2 * w' 1) -
        (x : E3) 1 * (v' 0 * w' 2 - v' 2 * w' 0) +
        (x : E3) 2 * (v' 0 * w' 1 - v' 1 * w' 0) =
        ((x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2) * (v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2) -
        ((x : E3) 0 * v' 0 + (x : E3) 1 * v' 1 + (x : E3) 2 * v' 2) ^ 2 := by
      simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hid, hxx, hxv, one_mul, zero_pow (by decide), sub_zero] at h0
    have hv0 : v' 0 = 0 := by nlinarith [sq_nonneg (v' 0), sq_nonneg (v' 1), sq_nonneg (v' 2)]
    have hv1 : v' 1 = 0 := by nlinarith [sq_nonneg (v' 0), sq_nonneg (v' 1), sq_nonneg (v' 2)]
    have hv2 : v' 2 = 0 := by nlinarith [sq_nonneg (v' 0), sq_nonneg (v' 1), sq_nonneg (v' 2)]
    have hv'0 : v' = 0 := by
      ext i
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact hv0
      · exact hv1
      · exact hv2
      · omega
    exact injective_mvfderiv_subtypeVal_sphere x (hv'0.trans (map_zero (Dι x)).symm)

lemma Dι_infinitesimalAction (ξ : Fin 1 → ℝ) (x : S2) :
    Dι x (infinitesimalAction ξ x) =
      (2 * Real.pi * ξ 0) • !₂[-(x : E3) 1, (x : E3) 0, 0] := by
  let f : (Fin 1 → ℝ) → S2 := fun t => torusProjection t +ᵥ x
  let g : S2 → E3 := (↑)
  have hf_mdiff : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) ∞ f := by
    change ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) ∞
      (fun t => (fun p : (Fin 1 → ℝ) × S2 => torusProjection p.1 +ᵥ p.2) (t, x))
    exact contMDiff_act_S2.comp (contMDiff_id.prodMk contMDiff_const)
  have hg_mdiff : ContMDiff (𝓡 2) 𝓘(ℝ, E3) ∞ g := contMDiff_coe_sphere (n := 2) (E := E3)
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) g (f 0) ∘L mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) f 0 =
      mfderiv 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, E3) (g ∘ f) 0 :=
    (mfderiv_comp 0 (hg_mdiff.mdifferentiableAt (by simp))
      (hf_mdiff.mdifferentiableAt (by simp))).symm
  have hL : Dι x (infinitesimalAction ξ x) = fderiv ℝ (g ∘ f) 0 ξ := by
    have hf0 : f 0 = x := by
      have h0t : torusProjection (0 : Fin 1 → ℝ) = 0 := by ext i; rfl
      simp [f, h0t]
    have hD : ∀ (y : S2), f 0 = y → ∀ (v : Model 1),
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) g y) v = (mfderiv (𝓡 2) 𝓘(ℝ, E3) g (f 0)) v := by
      rintro _ rfl _; rfl
    dsimp only [Dι, infinitesimalAction, mvfderiv]
    change (NormedSpace.fromTangentSpace (g x)) ((mfderiv (𝓡 2) 𝓘(ℝ, E3) g x)
      ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) f 0) ((NormedSpace.fromTangentSpace (0 : Fin 1 → ℝ)).symm ξ))) =
      fderiv ℝ (g ∘ f) 0 ξ
    rw [hD x hf0 ((mfderiv 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) f 0) ((NormedSpace.fromTangentSpace (0 : Fin 1 → ℝ)).symm ξ))]
    have hc := DFunLike.congr_fun hcomp ((NormedSpace.fromTangentSpace (0 : Fin 1 → ℝ)).symm ξ)
    simp only [ContinuousLinearMap.comp_apply] at hc
    rw [hc, mfderiv_eq_fderiv]
    rfl
  rw [hL]
  let γ : ℝ → E3 := fun u =>
    (Real.cos (2 * Real.pi * u) * (x : E3) 0 - Real.sin (2 * Real.pi * u) * (x : E3) 1) •
      EuclideanSpace.basisFun (Fin 3) ℝ 0 +
    (Real.sin (2 * Real.pi * u) * (x : E3) 0 + Real.cos (2 * Real.pi * u) * (x : E3) 1) •
      EuclideanSpace.basisFun (Fin 3) ℝ 1 +
    ((x : E3) 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2
  have hgf : g ∘ f = fun t : Fin 1 → ℝ => γ (t 0) := by
    ext t i
    simp only [Function.comp_apply, g, f, γ, torusProjection_vadd_coe]
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have h0 : HasFDerivAt (fun t : Fin 1 → ℝ => t 0)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ => ℝ) 0).hasFDerivAt
  have hlin1 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi)
  rw [mul_one] at hlin1
  have hcos1 := (Real.hasDerivAt_cos (2 * Real.pi * id (0 : ℝ))).comp 0 hlin1
  change HasDerivAt (fun u : ℝ => Real.cos (2 * Real.pi * u)) (-Real.sin (2 * Real.pi * 0) * (2 * Real.pi)) 0 at hcos1
  rw [mul_zero, Real.sin_zero, neg_zero, zero_mul] at hcos1
  have hsin1 := (Real.hasDerivAt_sin (2 * Real.pi * id (0 : ℝ))).comp 0 hlin1
  change HasDerivAt (fun u : ℝ => Real.sin (2 * Real.pi * u)) (Real.cos (2 * Real.pi * 0) * (2 * Real.pi)) 0 at hsin1
  rw [mul_zero, Real.cos_zero, one_mul] at hsin1
  have hc0 := ((hcos1.mul_const ((x : E3) 0)).sub (hsin1.mul_const ((x : E3) 1))).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  have hc1 := ((hsin1.mul_const ((x : E3) 0)).add (hcos1.mul_const ((x : E3) 1))).smul_const
    (EuclideanSpace.basisFun (Fin 3) ℝ 1)
  have hc2 := hasDerivAt_const (0 : ℝ) (((x : E3) 2) • EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have hγ := (hc0.add hc1).add hc2
  change HasDerivAt γ _ ((0 : Fin 1 → ℝ) 0) at hγ
  have htot := hγ.hasFDerivAt.comp (0 : Fin 1 → ℝ) h0
  have hfderiv := htot.fderiv
  change fderiv ℝ (fun t : Fin 1 → ℝ => γ (t 0)) 0 = _ at hfderiv
  rw [hgf, hfderiv]
  ext i
  fin_cases i <;> simp [EuclideanSpace.basisFun_apply] <;> ring

lemma mvfderiv_const_mul (c : ℝ) (f : S2 → ℝ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (x : S2) :
    mvfderiv (𝓡 2) (fun y : S2 => c * f y) x = c • mvfderiv (𝓡 2) f x := by
  have hc : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun _ : S2 => c) x :=
    (contMDiff_const : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S2 => c)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  have hm := mvfderiv_fun_mul (I := 𝓡 2) (x := x) hc hf'
  rw [mvfderiv_const (I := 𝓡 2) c] at hm
  simpa using hm

lemma mvfderiv_coord2 (x : S2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y : S2 => (y : E3) 2) x v = (Dι x v) 2 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (x : E3)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasMFDerivAt
  have h2' : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) ((↑) : S2 → E3) x) :=
    (contMDiff_coe_sphere (n := 2) (E := E3)).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have hc := (h1.comp x h2').mfderiv
  change (NormedSpace.fromTangentSpace _) (mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ ((↑) : S2 → E3)) x v) = _
  rw [hc]
  rfl

noncomputable def muS2 (x : S2) : Fin 1 → ℝ := ![2 * Real.pi * (x : E3) 2]
noncomputable def FS2 (x : S2) : Fin 1 → ℝ := ![4 * Real.pi * (x : E3) 2]

lemma isMomentMap_muS2 : IsMomentMap formS2 muS2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x : S2 => (x : E3) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        (contMDiff_coe_sphere (n := 2) (E := E3))
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ![2 * Real.pi]
    have hmu : muS2 = L ∘ fun x : S2 => (x : E3) 2 := by
      ext x i
      obtain rfl : i = 0 := Fin.eq_zero i
      simp [L, muS2, mul_comm]
    rw [hmu]
    exact L.contMDiff.comp h2
  · intro g x
    ext i
    fin_cases i
    change 2 * Real.pi * ((actCircle (AddCircle.toCircle (g 0) : ℂ) x.1) 2) = 2 * Real.pi * (x : E3) 2
    simp [actCircle]
  · intro ξ x v
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => (y : E3) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        (contMDiff_coe_sphere (n := 2) (E := E3))
    have hfun : (fun y : S2 => ∑ i : Fin 1, muS2 y i * ξ i) =
        fun y : S2 => (2 * Real.pi * ξ 0) * (y : E3) 2 := by
      ext y
      simp [muS2, mul_assoc, mul_comm, mul_left_comm]
    rw [hfun]
    have hderiv : mvfderiv (𝓡 2) (fun y : S2 => (2 * Real.pi * ξ 0) * (y : E3) 2) x v =
        (2 * Real.pi * ξ 0) * (Dι x v) 2 := by
      have hm := mvfderiv_const_mul (2 * Real.pi * ξ 0) (fun y : S2 => (y : E3) 2) h2 x
      simpa [smul_eq_mul, mvfderiv_coord2 x v] using DFunLike.congr_fun hm v
    rw [hderiv, formS2_apply, Dι_infinitesimalAction, det3_apply]
    have hmem : Dι x v ∈ (mvfderiv (𝓡 2) ((↑) : S2 → E3) x).range := ⟨v, rfl⟩
    rw [range_mvfderiv_subtypeVal (n := 2) x, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
    have hxv : (x : E3) 0 * (Dι x v) 0 + (x : E3) 1 * (Dι x v) 1 + (x : E3) 2 * (Dι x v) 2 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at hmem
      linarith
    have hxx : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
      have hn : ‖(x : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
      simpa [Real.norm_eq_abs, sq_abs] using hn
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hid :
        (x : E3) 0 * (2 * Real.pi * ξ 0 * (x : E3) 0 * (Dι x v) 2 - 2 * Real.pi * ξ 0 * 0 * (Dι x v) 1) -
        (x : E3) 1 * (2 * Real.pi * ξ 0 * -(x : E3) 1 * (Dι x v) 2 - 2 * Real.pi * ξ 0 * 0 * (Dι x v) 0) +
        (x : E3) 2 * (2 * Real.pi * ξ 0 * -(x : E3) 1 * (Dι x v) 1 - 2 * Real.pi * ξ 0 * (x : E3) 0 * (Dι x v) 0) =
        2 * Real.pi * ξ 0 * (((x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2) * (Dι x v) 2 -
          (x : E3) 2 * ((x : E3) 0 * (Dι x v) 0 + (x : E3) 1 * (Dι x v) 1 + (x : E3) 2 * (Dι x v) 2)) := by
      ring
    rw [hid, hxx, hxv, one_mul, mul_zero, sub_zero]

lemma isHamiltonianAction_S2 : IsHamiltonianAction formS2 :=
  ⟨contMDiff_act_S2, muS2, isMomentMap_muS2⟩

lemma mvfderiv_FS2_0 (x : S2) (v : TangentSpace (𝓡 2) x) :
    mvfderiv (𝓡 2) (fun y : S2 => FS2 y 0) x v = 4 * Real.pi * (Dι x v) 2 := by
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => (y : E3) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
      (contMDiff_coe_sphere (n := 2) (E := E3))
  have hm := mvfderiv_const_mul (4 * Real.pi) (fun y : S2 => (y : E3) 2) h2 x
  simpa [FS2, smul_eq_mul, mvfderiv_coord2 x v] using DFunLike.congr_fun hm v

lemma isIntegrable_S2 : IsIntegrable formS2 FS2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x : S2 => (x : E3) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        (contMDiff_coe_sphere (n := 2) (E := E3))
    let L : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ![4 * Real.pi]
    have hF : FS2 = L ∘ fun x : S2 => (x : E3) 2 := by
      ext x i
      obtain rfl : i = 0 := Fin.eq_zero i
      simp [L, FS2, mul_comm]
    rw [hF]
    exact L.contMDiff.comp h2
  · rw [Metric.dense_iff]
    intro x r hr
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
    have hct : c.target = Set.univ := stereographic'_target (-x)
    have hc_cont : ContinuousAt c.symm (c x) :=
      c.symm.continuousAt (by simp [hct])
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hc_cont r hr
    let b0 : Model 1 := EuclideanSpace.basisFun (Fin 2) ℝ 0
    have hb0 : ‖b0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
    let s1 : Model 1 := c x + (δ / 2) • b0
    let s2 : Model 1 := c x + (δ / 3) • b0
    let s3 : Model 1 := c x + (δ / 4) • b0
    have hs_mem : ∀ s : Model 1, dist s (c x) < δ → c.symm s ∈ Metric.ball x r := by
      intro s hs
      have hcx : c.symm (c x) = x := c.left_inv (mem_chart_source (EuclideanSpace ℝ (Fin 2)) x)
      simpa [Metric.mem_ball, hcx] using hδ hs
    have hd1 : dist s1 (c x) < δ := by
      simp [s1, dist_eq_norm, norm_smul, hb0, abs_of_pos hδpos]; linarith
    have hd2 : dist s2 (c x) < δ := by
      simp [s2, dist_eq_norm, norm_smul, hb0, abs_of_pos hδpos]; linarith
    have hd3 : dist s3 (c x) < δ := by
      simp [s3, dist_eq_norm, norm_smul, hb0, abs_of_pos hδpos]; linarith
    have hinj : Function.Injective c.symm := fun a b hab => by
      have ha : a ∈ c.target := by rw [hct]; trivial
      have hb : b ∈ c.target := by rw [hct]; trivial
      calc a = c (c.symm a) := (c.right_inv ha).symm
        _ = c (c.symm b) := congrArg c hab
        _ = b := c.right_inv hb
    have hne12 : c.symm s1 ≠ c.symm s2 := fun h => by
      have h1 := add_left_cancel (hinj h)
      have h2 := congrArg (fun z => ‖z‖) h1
      simp only [norm_smul, hb0, mul_one, Real.norm_eq_abs, abs_div, Nat.abs_ofNat] at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have hne13 : c.symm s1 ≠ c.symm s3 := fun h => by
      have h1 := add_left_cancel (hinj h)
      have h2 := congrArg (fun z => ‖z‖) h1
      simp only [norm_smul, hb0, mul_one, Real.norm_eq_abs, abs_div, Nat.abs_ofNat] at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have hne23 : c.symm s2 ≠ c.symm s3 := fun h => by
      have h1 := add_left_cancel (hinj h)
      have h2 := congrArg (fun z => ‖z‖) h1
      simp only [norm_smul, hb0, mul_one, Real.norm_eq_abs, abs_div, Nat.abs_ofNat] at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have hgood : ∃ y ∈ Metric.ball x r, (y : E3) 0 ^ 2 + (y : E3) 1 ^ 2 ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hsq : ∀ y ∈ ({c.symm s1, c.symm s2, c.symm s3} : Set S2), (y : E3) 0 = 0 ∧ (y : E3) 1 = 0 ∧ (y : E3) 2 ^ 2 = 1 := by
        intro y hy
        have hball : y ∈ Metric.ball x r := by
          rcases hy with rfl | rfl | rfl
          · exact hs_mem s1 hd1
          · exact hs_mem s2 hd2
          · exact hs_mem s3 hd3
        have h01 := hnone y hball
        have hy0 : (y : E3) 0 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
        have hy1 : (y : E3) 1 = 0 := by nlinarith [sq_nonneg ((y : E3) 0), sq_nonneg ((y : E3) 1)]
        have hn : ‖(y : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        have hnorm : (y : E3) 0 ^ 2 + (y : E3) 1 ^ 2 + (y : E3) 2 ^ 2 = 1 := by
          simpa [Real.norm_eq_abs, sq_abs] using hn
        exact ⟨hy0, hy1, by linarith⟩
      obtain ⟨h10, h11, h12⟩ := hsq (c.symm s1) (by simp)
      obtain ⟨h20, h21, h22⟩ := hsq (c.symm s2) (by simp)
      obtain ⟨h30, h31, h32⟩ := hsq (c.symm s3) (by simp)
      have heq_of : ∀ a b : S2, (a : E3) 0 = 0 → (a : E3) 1 = 0 → (b : E3) 0 = 0 → (b : E3) 1 = 0 →
          (a : E3) 2 = (b : E3) 2 → a = b := by
        intro a b ha0 ha1 hb0 hb1 hab2
        ext i; fin_cases i <;> simp [ha0, ha1, hb0, hb1, hab2]
      rcases sq_eq_one_iff.mp h12 with h1p | h1n <;>
      rcases sq_eq_one_iff.mp h22 with h2p | h2n <;>
      rcases sq_eq_one_iff.mp h32 with h3p | h3n
      · exact hne12 (heq_of _ _ h10 h11 h20 h21 (by linarith))
      · exact hne12 (heq_of _ _ h10 h11 h20 h21 (by linarith))
      · exact hne13 (heq_of _ _ h10 h11 h30 h31 (by linarith))
      · exact hne23 (heq_of _ _ h20 h21 h30 h31 (by linarith))
      · exact hne23 (heq_of _ _ h20 h21 h30 h31 (by linarith))
      · exact hne13 (heq_of _ _ h10 h11 h30 h31 (by linarith))
      · exact hne12 (heq_of _ _ h10 h11 h20 h21 (by linarith))
      · exact hne12 (heq_of _ _ h10 h11 h20 h21 (by linarith))
    obtain ⟨y, hyball, hyne⟩ := hgood
    refine ⟨y, hyball, ?_⟩
    rw [Set.mem_ofPred_eq, linearIndependent_unique_iff]
    let w' : E3 := !₂[-(y : E3) 2 * (y : E3) 0, -(y : E3) 2 * (y : E3) 1, (y : E3) 0 ^ 2 + (y : E3) 1 ^ 2]
    have hw_orth : w' ∈ (ℝ ∙ (y : E3))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [← range_mvfderiv_subtypeVal (n := 2) y] at hw_orth
    obtain ⟨v, hv⟩ := hw_orth
    change Dι y v = w' at hv
    intro h0
    have hval := DFunLike.congr_fun h0 v
    change mvfderiv (𝓡 2) (fun z => FS2 z 0) y v = 0 at hval
    rw [mvfderiv_FS2_0, hv] at hval
    have hw2 : w' 2 = (y : E3) 0 ^ 2 + (y : E3) 1 ^ 2 := rfl
    rw [hw2] at hval
    have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact hyne ((mul_eq_zero.mp hval).resolve_left hpi)
  · intro x
    refine ⟨fun _ => (2 : ℝ) • infinitesimalAction ![1] x, ?_, ?_⟩
    · intro i v
      obtain rfl : i = 0 := Fin.eq_zero i
      have hu : ![(fun (_ : Fin 1) => (2 : ℝ) • infinitesimalAction ![1] x) 0, v] =
          Function.update ![infinitesimalAction ![1] x, v] 0 ((2 : ℝ) • infinitesimalAction ![1] x) := by
        ext k; fin_cases k <;> rfl
      have hu2 : Function.update ![infinitesimalAction ![1] x, v] 0 (infinitesimalAction ![1] x) =
          ![infinitesimalAction ![1] x, v] := by
        ext k; fin_cases k <;> rfl
      rw [mvfderiv_FS2_0, hu, (formS2 x).map_update_smul, hu2, smul_eq_mul,
        formS2_apply, Dι_infinitesimalAction, det3_apply]
      have hmem : Dι x v ∈ (mvfderiv (𝓡 2) ((↑) : S2 → E3) x).range := ⟨v, rfl⟩
      rw [range_mvfderiv_subtypeVal (n := 2) x, Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
      have hxv : (x : E3) 0 * (Dι x v) 0 + (x : E3) 1 * (Dι x v) 1 + (x : E3) 2 * (Dι x v) 2 = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three] at hmem
        linarith
      have hxx : (x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2 = 1 := by
        have hn : ‖(x : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp x.2, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
        simpa [Real.norm_eq_abs, sq_abs] using hn
      simp only [Matrix.cons_val_zero, PiLp.smul_apply, smul_eq_mul, mul_one,
        Matrix.cons_val_one, Matrix.cons_val]
      have hid :
          2 *
            ((x : E3) 0 * (2 * Real.pi * (x : E3) 0 * (Dι x v) 2 - 2 * Real.pi * 0 * (Dι x v) 1) -
             (x : E3) 1 * (2 * Real.pi * -(x : E3) 1 * (Dι x v) 2 - 2 * Real.pi * 0 * (Dι x v) 0) +
             (x : E3) 2 * (2 * Real.pi * -(x : E3) 1 * (Dι x v) 1 - 2 * Real.pi * (x : E3) 0 * (Dι x v) 0)) =
          4 * Real.pi * (((x : E3) 0 ^ 2 + (x : E3) 1 ^ 2 + (x : E3) 2 ^ 2) * (Dι x v) 2 -
            (x : E3) 2 * ((x : E3) 0 * (Dι x v) 0 + (x : E3) 1 * (Dι x v) 1 + (x : E3) 2 * (Dι x v) 2)) := by
        ring
      rw [hid, hxx, hxv, one_mul, mul_zero, sub_zero]
    · intro i j
      obtain rfl : i = 0 := Fin.eq_zero i
      obtain rfl : j = 0 := Fin.eq_zero j
      exact (formS2 x).map_eq_zero_of_eq _ (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)

lemma range_FS2 : Set.range FS2 = {y : Fin 1 → ℝ | -(4 * Real.pi) ≤ y 0 ∧ y 0 ≤ 4 * Real.pi} := by
  ext y
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, rfl⟩
    have hle : |(x : E3) 2| ≤ 1 := by
      have h1 : |(x : E3) 2| ≤ ‖(x : E3)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (x : E3) 2
      rw [mem_sphere_zero_iff_norm.mp x.2] at h1
      exact h1
    rcases abs_le.mp hle with ⟨hlo, hhi⟩
    simp only [FS2, Matrix.cons_val_zero]
    constructor <;> nlinarith [Real.pi_pos]
  · rintro ⟨hlo, hhi⟩
    let z : ℝ := y 0 / (4 * Real.pi)
    have hpi : 0 < 4 * Real.pi := by positivity
    have hz_lo : -1 ≤ z := (le_div_iff₀ hpi).mpr (by linarith)
    have hz_hi : z ≤ 1 := (div_le_one hpi).mpr hhi
    have hz1 : z ^ 2 ≤ 1 := by nlinarith
    let p : E3 := !₂[Real.sqrt (1 - z ^ 2), 0, z]
    have hp : p ∈ S2 := by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
      simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [Real.sq_sqrt (by linarith)]
      ring
    refine ⟨⟨p, hp⟩, ?_⟩
    ext i
    fin_cases i
    simp [FS2, p, z, mul_div_cancel₀ _ hpi.ne']

lemma isDelzant_S2 : IsDelzant (Set.range FS2) := by
  rw [range_FS2]
  let P : Set (Fin 1 → ℝ) := {y : Fin 1 → ℝ | -(4 * Real.pi) ≤ y 0 ∧ y 0 ≤ 4 * Real.pi}
  refine ⟨?_, ?_, 2, ![![-1], ![1]], ![4 * Real.pi, 4 * Real.pi], ?_, ?_, ?_⟩
  · have hP : P = (fun c : ℝ => (![c] : Fin 1 → ℝ)) '' Set.Icc (-(4 * Real.pi)) (4 * Real.pi) := by
      ext y
      simp only [P, Set.mem_ofPred_eq, Set.mem_image, Set.mem_Icc]
      constructor
      · intro hy
        exact ⟨y 0, hy, by ext i; fin_cases i; rfl⟩
      · rintro ⟨c, hc, rfl⟩
        exact hc
    change IsCompact P
    rw [hP]
    exact isCompact_Icc.image (continuous_pi fun i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      exact continuous_id)
  · refine ⟨0, ?_⟩
    rw [mem_interior_iff_mem_nhds]
    have hopen : IsOpen {y : Fin 1 → ℝ | -(4 * Real.pi) < y 0 ∧ y 0 < 4 * Real.pi} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    refine mem_nhds_iff.mpr ⟨_, fun y hy => ⟨hy.1.le, hy.2.le⟩, hopen, ?_⟩
    simp [Real.pi_pos]
  · ext y
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, Fin.sum_univ_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
      Int.cast_one, neg_mul, one_mul]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro j
    fin_cases j
    · refine ⟨?_, ![-(4 * Real.pi)], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num at this
      · simp
      · intro k hk
        fin_cases k
        · exact absurd rfl hk
        · simp; linarith [Real.pi_pos]
    · refine ⟨?_, ![4 * Real.pi], ?_, ?_⟩
      · intro h
        have := congrFun h 0
        norm_num at this
      · simp
      · intro k hk
        fin_cases k
        · simp; linarith [Real.pi_pos]
        · exact absurd rfl hk
  · intro v hv
    have hvP : v ∈ P := hv.1
    have hv_end : v 0 = -(4 * Real.pi) ∨ v 0 = 4 * Real.pi := by
      by_contra hnot
      push Not at hnot
      have hlo : -(4 * Real.pi) < v 0 := lt_of_le_of_ne hvP.1 (Ne.symm hnot.1)
      have hhi : v 0 < 4 * Real.pi := lt_of_le_of_ne hvP.2 hnot.2
      let ε : ℝ := min (v 0 + 4 * Real.pi) (4 * Real.pi - v 0)
      have hε : 0 < ε := lt_min (by linarith) (by linarith)
      let x₁ : Fin 1 → ℝ := ![v 0 - ε]
      let x₂ : Fin 1 → ℝ := ![v 0 + ε]
      have hx₁0 : x₁ 0 = v 0 - ε := rfl
      have hx₂0 : x₂ 0 = v 0 + ε := rfl
      have hε1 : ε ≤ v 0 + 4 * Real.pi := min_le_left _ _
      have hε2 : ε ≤ 4 * Real.pi - v 0 := min_le_right _ _
      have hx₁ : x₁ ∈ P := ⟨by rw [hx₁0]; linarith, by rw [hx₁0]; linarith⟩
      have hx₂ : x₂ ∈ P := ⟨by rw [hx₂0]; linarith, by rw [hx₂0]; linarith⟩
      have hseg : v ∈ openSegment ℝ x₁ x₂ := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i
        simp [x₁, x₂]; ring
      have heq := hv.2 hx₁ hx₂ hseg
      have h0 := congrFun heq 0
      rw [hx₁0] at h0
      linarith
    rcases hv_end with hneg | hpos
    · have huniv : ∀ j : {j : Fin 2 // (fun j y => ∑ i : Fin 1, ((![![-1], ![1]] j i : ℤ) : ℝ) * y i) j v =
          ![4 * Real.pi, 4 * Real.pi] j}, j.1 = 0 := by
        rintro ⟨j, hj⟩
        rcases j with ⟨_ | k, hjlt⟩
        · rfl
        · obtain rfl : k = 0 := by omega
          have hj' : ((![![-1], ![1]] (1 : Fin 2) 0 : ℤ) : ℝ) * v 0 = ![4 * Real.pi, 4 * Real.pi] 1 := by
            simpa [Fin.sum_univ_one] using hj
          rw [hneg] at hj'
          norm_num at hj'
          linarith [Real.pi_pos]
      let e : (Fin 1 → ℤ) ≃ₗ[ℤ] (Fin 1 → ℤ) :=
        { toFun := fun f => -f
          invFun := fun f => -f
          left_inv := neg_neg
          right_inv := neg_neg
          map_add' := neg_add
          map_smul' := fun c f => (smul_neg c f).symm }
      let b0 := (Pi.basisFun ℤ (Fin 1)).map e
      let eqv : Fin 1 ≃ {j : Fin 2 // (fun j y => ∑ i : Fin 1, ((![![-1], ![1]] j i : ℤ) : ℝ) * y i) j v =
          ![4 * Real.pi, 4 * Real.pi] j} :=
        ⟨fun _ => ⟨0, by simp [hneg]⟩, fun _ => 0, fun i => (Fin.eq_zero i).symm,
          fun j => Subtype.ext (huniv j).symm⟩
      refine ⟨b0.reindex eqv, fun j => ?_⟩
      have hj0 : j.1 = 0 := huniv j
      have hsymm : eqv.symm j = 0 := rfl
      rw [Module.Basis.reindex_apply, hsymm, hj0]
      ext i
      obtain rfl : i = 0 := Fin.eq_zero i
      simp [b0, e, Pi.basisFun_apply]
    · have huniv : ∀ j : {j : Fin 2 // (fun j y => ∑ i : Fin 1, ((![![-1], ![1]] j i : ℤ) : ℝ) * y i) j v =
          ![4 * Real.pi, 4 * Real.pi] j}, j.1 = 1 := by
        rintro ⟨j, hj⟩
        rcases j with ⟨_ | k, hjlt⟩
        · have hj' : ((![![-1], ![1]] (0 : Fin 2) 0 : ℤ) : ℝ) * v 0 = ![4 * Real.pi, 4 * Real.pi] 0 := by
            simpa [Fin.sum_univ_one] using hj
          rw [hpos] at hj'
          norm_num at hj'
          linarith [Real.pi_pos]
        · obtain rfl : k = 0 := by omega
          rfl
      let b0 := Pi.basisFun ℤ (Fin 1)
      let eqv : Fin 1 ≃ {j : Fin 2 // (fun j y => ∑ i : Fin 1, ((![![-1], ![1]] j i : ℤ) : ℝ) * y i) j v =
          ![4 * Real.pi, 4 * Real.pi] j} :=
        ⟨fun _ => ⟨1, by simp [hpos]⟩, fun _ => 0, fun i => (Fin.eq_zero i).symm,
          fun j => Subtype.ext (huniv j).symm⟩
      refine ⟨b0.reindex eqv, fun j => ?_⟩
      have hj1 : j.1 = 1 := huniv j
      have hsymm : eqv.symm j = 0 := rfl
      rw [Module.Basis.reindex_apply, hsymm, hj1]
      ext i
      obtain rfl : i = 0 := Fin.eq_zero i
      simp [b0, Pi.basisFun_apply]

lemma not_isMomentMap_S2 : ¬ IsMomentMap formS2 FS2 := by
  intro hF
  let p0 : E3 := !₂[1, 0, 0]
  have hp0 : p0 ∈ S2 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, p0]
  let x : S2 := ⟨p0, hp0⟩
  let w' : E3 := !₂[0, 0, 1]
  have hw_orth : w' ∈ (ℝ ∙ (x : E3))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, x, p0, w']
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  rw [← range_mvfderiv_subtypeVal (n := 2) x] at hw_orth
  obtain ⟨v, hv⟩ := hw_orth
  change Dι x v = w' at hv
  have hmom := hF.2.2 ![1] x v
  have hfun : (fun y : S2 => ∑ i : Fin 1, FS2 y i * (![1] : Fin 1 → ℝ) i) = fun y : S2 => FS2 y 0 := by
    ext y; simp
  rw [hfun, mvfderiv_FS2_0, hv] at hmom
  have hmu := (isMomentMap_muS2.2.2 ![1] x v).symm
  have hfun_mu : (fun y : S2 => ∑ i : Fin 1, muS2 y i * (![1] : Fin 1 → ℝ) i) =
      fun y : S2 => muS2 y 0 := by
    ext y; simp
  rw [hfun_mu] at hmu
  have hmu_eq : mvfderiv (𝓡 2) (fun y : S2 => muS2 y 0) x v = 2 * Real.pi * (Dι x v) 2 := by
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => (y : E3) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        (contMDiff_coe_sphere (n := 2) (E := E3))
    have hm := mvfderiv_const_mul (2 * Real.pi) (fun y : S2 => (y : E3) 2) h2 x
    simpa [muS2, smul_eq_mul, mvfderiv_coord2 x v] using DFunLike.congr_fun hm v
  rw [← hmom, hmu_eq, hv] at hmu
  have hw2 : w' 2 = 1 := rfl
  rw [hw2] at hmu
  linarith [Real.pi_pos]

section Lift
universe u

abbrev S2L := ULift.{u} S2

noncomputable instance instChartedSpaceS2L : ChartedSpace (Model 1) S2L.{u} where
  atlas := {f | ∃ e ∈ atlas (Model 1) S2,
    f = (Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ e}
  chartAt x := (Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ chartAt (Model 1) x.down
  mem_chart_source x := ⟨trivial, mem_chart_source (Model 1) x.down⟩
  chart_mem_atlas x := ⟨chartAt (Model 1) x.down, chart_mem_atlas (H := Model 1) x.down, rfl⟩

noncomputable instance instIsManifoldS2L : IsManifold 𝓘(ℝ, Model 1) ∞ S2L.{u} := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Model 1) ∞ S2L.{u} ?_
  rintro _ _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩
  have hcomp := ((contDiffGroupoid ∞ 𝓘(ℝ, Model 1)).compatible he₁ he₂).1
  have hsrc : (((Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ e₁).symm ≫ₕ
      ((Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ e₂)).source =
      (e₁.symm ≫ₕ e₂).source := by
    ext y
    simp
  rw [hsrc]
  exact hcomp.congr (fun y _ => rfl)

noncomputable instance instAddActionS2L : AddAction (Torus 1) S2L.{u} where
  vadd t x := ULift.up (t +ᵥ x.down)
  zero_vadd x := congrArg ULift.up (zero_vadd (Torus 1) x.down)
  add_vadd t₁ t₂ x := congrArg ULift.up (add_vadd t₁ t₂ x.down)

lemma chartAt_S2L_target (x : S2L.{u}) :
    (chartAt (Model 1) x).target = (chartAt (Model 1) x.down).target := by
  change ((Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ chartAt (Model 1) x.down).target = _
  simp

lemma chartAt_S2L_source (x : S2L.{u}) :
    (chartAt (Model 1) x).source = ULift.down ⁻¹' (chartAt (Model 1) x.down).source := by
  change ((Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ chartAt (Model 1) x.down).source = _
  simp
  rfl

lemma contMDiff_uliftDown : ContMDiff 𝓘(ℝ, Model 1) (𝓡 2) ∞ (ULift.down : S2L.{u} → S2) := by
  rw [contMDiff_iff]
  refine ⟨continuous_uliftDown, fun x y => ?_⟩
  have hcd := contDiffOn_ext_coord_change (I := 𝓡 2) (n := ∞) y x.down
  refine hcd.congr_mono (fun z _ => rfl) ?_
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  simp only [mfld_simps, chartAt_S2L_target] at hz1 hz2 ⊢
  exact ⟨hz1, hz2⟩

lemma contMDiff_uliftUp : ContMDiff (𝓡 2) 𝓘(ℝ, Model 1) ∞ (ULift.up : S2 → S2L.{u}) := by
  rw [contMDiff_iff]
  refine ⟨continuous_uliftUp, fun x y => ?_⟩
  have hcd := contDiffOn_ext_coord_change (I := 𝓡 2) (n := ∞) y.down x
  refine hcd.congr_mono (fun z _ => rfl) ?_
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  simp only [mfld_simps, chartAt_S2L_source] at hz1 hz2 ⊢
  exact ⟨hz1, hz2⟩

lemma mfderiv_uliftDown (x : S2L.{u}) :
    mfderiv 𝓘(ℝ, Model 1) (𝓡 2) (ULift.down : S2L.{u} → S2) x = ContinuousLinearMap.id ℝ (Model 1) := by
  rw [(contMDiff_uliftDown.mdifferentiableAt (by simp) (x := x)).mfderiv]
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have htar : (chartAt (EuclideanSpace ℝ (Fin 2)) x.down).target = Set.univ :=
    stereographic'_target (-x.down)
  have hid : writtenInExtChartAt 𝓘(ℝ, Model 1) (𝓡 2) x (ULift.down : S2L.{u} → S2) = id := by
    funext z
    dsimp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend]
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) x.down).right_inv (by rw [htar]; trivial)
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hid]
  exact fderiv_id

lemma mfderiv_uliftUp (x : S2) :
    mfderiv (𝓡 2) 𝓘(ℝ, Model 1) (ULift.up : S2 → S2L.{u}) x = ContinuousLinearMap.id ℝ (Model 1) := by
  rw [(contMDiff_uliftUp.mdifferentiableAt (by simp) (x := x)).mfderiv]
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have htar : (chartAt (EuclideanSpace ℝ (Fin 2)) x).target = Set.univ :=
    stereographic'_target (-x)
  have hid : writtenInExtChartAt (𝓡 2) 𝓘(ℝ, Model 1) x (ULift.up : S2 → S2L.{u}) = id := by
    funext z
    dsimp [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend]
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) x).right_inv (by rw [htar]; trivial)
  rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, hid]
  exact fderiv_id

noncomputable def formS2L : TwoForm 1 S2L.{u} := fun x => formS2 x.down

lemma formInChart_S2L (p : S2L.{u}) (y : Model 1) :
    formInChart formS2L.{u} p y = formInChart formS2 p.down y := by
  dsimp only [formInChart]
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have hsymm : (chartAt (Model 1) p).symm = ULift.up ∘ (chartAt (Model 1) p.down).symm := rfl
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Model 1) (ULift.up : S2 → S2L.{u})
      ((chartAt (Model 1) p.down).symm y) :=
    contMDiff_uliftUp.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Model 1) (𝓡 2) (chartAt (Model 1) p.down).symm y := by
    have : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (chartAt (EuclideanSpace ℝ (Fin 2)) p.down).symm
        (chartAt (EuclideanSpace ℝ (Fin 2)) p.down).target := contMDiffOn_chart_symm
    have htar : (chartAt (EuclideanSpace ℝ (Fin 2)) p.down).target = Set.univ :=
      stereographic'_target (-p.down)
    rw [htar, contMDiffOn_univ] at this
    exact this.mdifferentiableAt (by simp)
  have hmf : mfderiv 𝓘(ℝ, Model 1) 𝓘(ℝ, Model 1) (chartAt (Model 1) p).symm y =
      mfderiv (𝓡 2) (𝓡 2) (chartAt (Model 1) p.down).symm y := by
    rw [hsymm, mfderiv_comp y h1 h2, mfderiv_uliftUp]
    rfl
  rw [hmf]
  rfl

lemma mvfderiv_comp_uliftDown {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (f : S2 → F') (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F') ∞ f) (x : S2L.{u}) :
    mvfderiv 𝓘(ℝ, Model 1) (f ∘ ULift.down) x = mvfderiv (𝓡 2) f x.down := by
  ext v
  dsimp only [mvfderiv]
  rw [ContinuousLinearMap.comp_apply,
    mfderiv_comp x (hf.mdifferentiableAt (by simp)) (contMDiff_uliftDown.mdifferentiableAt (by simp)),
    mfderiv_uliftDown]
  rfl

lemma infinitesimalAction_S2L (ξ : Fin 1 → ℝ) (x : S2L.{u}) :
    infinitesimalAction ξ x = infinitesimalAction ξ x.down := by
  dsimp only [infinitesimalAction]
  have hact : (fun t : Fin 1 → ℝ => torusProjection t +ᵥ x) =
      ULift.up ∘ (fun t : Fin 1 → ℝ => torusProjection t +ᵥ x.down) := rfl
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Model 1) (ULift.up : S2 → S2L.{u})
      (torusProjection (0 : Fin 1 → ℝ) +ᵥ x.down) :=
    contMDiff_uliftUp.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2)
      (fun t : Fin 1 → ℝ => torusProjection t +ᵥ x.down) 0 := by
    have hact_s2 : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 2) ∞
        (fun t : Fin 1 → ℝ => torusProjection t +ᵥ x.down) :=
      contMDiff_act_S2.comp (contMDiff_id.prodMk contMDiff_const)
    exact hact_s2.mdifferentiableAt (by simp)
  rw [hact, mfderiv_comp 0 h1 h2, mfderiv_uliftUp]
  rfl

lemma isSymplectic_S2L : IsSymplectic formS2L.{u} := by
  refine ⟨fun p => ?_, fun x v hv => isSymplectic_S2.2 x.down v hv⟩
  have h1 := isSymplectic_S2.1 p.down
  have ht : (chartAt (Model 1) p).target = (chartAt (Model 1) p.down).target := by
    change ((Homeomorph.ulift : S2L.{u} ≃ₜ S2).toOpenPartialHomeomorph ≫ₕ chartAt (Model 1) p.down).target =
      (chartAt (Model 1) p.down).target
    simp
  rw [ht]
  have hfeq : formInChart formS2L.{u} p = formInChart formS2 p.down := funext (formInChart_S2L p)
  rw [hfeq]
  exact h1

lemma isMomentMap_comp_uliftDown (f : S2 → Fin 1 → ℝ)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 1 → ℝ) ∞ f) :
    IsMomentMap formS2L.{u} (f ∘ ULift.down) ↔ IsMomentMap formS2 f := by
  constructor
  · intro ⟨_, hinv, hmom⟩
    refine ⟨hf, fun g x => hinv g (ULift.up x), fun ξ x v => ?_⟩
    have h := hmom ξ (ULift.up x) v
    rw [infinitesimalAction_S2L] at h
    have hsum : (fun y : S2L.{u} => ∑ i : Fin 1, (f ∘ ULift.down) y i * ξ i) =
        (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) ∘ ULift.down := rfl
    have hsum_md : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) := by
      have : (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) =
          fun y => (f y 0) * ξ 0 := by ext y; simp
      rw [this]
      exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).contMDiff.comp hf).mul contMDiff_const
    rw [hsum, mvfderiv_comp_uliftDown _ hsum_md (ULift.up x)] at h
    exact h
  · intro ⟨_, hinv, hmom⟩
    refine ⟨hf.comp contMDiff_uliftDown, fun g x => hinv g x.down, fun ξ x v => ?_⟩
    have hsum : (fun y : S2L.{u} => ∑ i : Fin 1, (f ∘ ULift.down) y i * ξ i) =
        (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) ∘ ULift.down := rfl
    have hsum_md : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) := by
      have : (fun y : S2 => ∑ i : Fin 1, f y i * ξ i) =
          fun y => (f y 0) * ξ 0 := by ext y; simp
      rw [this]
      exact ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).contMDiff.comp hf).mul contMDiff_const
    rw [hsum, mvfderiv_comp_uliftDown _ hsum_md x, infinitesimalAction_S2L]
    exact hmom ξ x.down v

lemma isHamiltonianAction_S2L : IsHamiltonianAction formS2L.{u} := by
  refine ⟨?_, muS2 ∘ ULift.down, ?_⟩
  · have hact : (fun p : (Fin 1 → ℝ) × S2L.{u} => torusProjection p.1 +ᵥ p.2) =
        ULift.up ∘ (fun p : (Fin 1 → ℝ) × S2 => torusProjection p.1 +ᵥ p.2) ∘
          (fun p : (Fin 1 → ℝ) × S2L.{u} => (p.1, p.2.down)) := rfl
    rw [hact]
    exact contMDiff_uliftUp.comp (contMDiff_act_S2.comp
      (contMDiff_fst.prodMk (contMDiff_uliftDown.comp contMDiff_snd)))
  · exact (isMomentMap_comp_uliftDown muS2 isMomentMap_muS2.1).mpr isMomentMap_muS2

lemma isIntegrable_S2L : IsIntegrable formS2L.{u} (FS2 ∘ ULift.down) := by
  have hF := isIntegrable_S2.1
  refine ⟨hF.comp contMDiff_uliftDown, ?_, ?_⟩
  · have hd := isIntegrable_S2.2.1
    have hset : {x : S2L.{u} | LinearIndependent ℝ (fun i => mvfderiv 𝓘(ℝ, Model 1) (fun y => (FS2 ∘ ULift.down) y i) x)} =
        ULift.down ⁻¹' {x : S2 | LinearIndependent ℝ (fun i => mvfderiv (𝓡 2) (fun y => FS2 y i) x)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      have hf0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => FS2 y 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).contMDiff.comp hF
      have hderiv : ∀ i : Fin 1, mvfderiv 𝓘(ℝ, Model 1) (fun y : S2L.{u} => (FS2 ∘ ULift.down) y i) x =
          mvfderiv (𝓡 2) (fun y : S2 => FS2 y i) x.down := fun i => by
        fin_cases i
        exact mvfderiv_comp_uliftDown _ hf0 x
      simp_rw [hderiv]
      rfl
    rw [hset, dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨x₀, hx₀⟩ := hUne
    have hU' : IsOpen (ULift.up ⁻¹' U) := hU.preimage continuous_uliftUp
    have hU'ne : (ULift.up ⁻¹' U).Nonempty := ⟨x₀.down, by simpa using hx₀⟩
    obtain ⟨y, hy1, hy2⟩ := hd.inter_open_nonempty (ULift.up ⁻¹' U) hU' hU'ne
    exact ⟨ULift.up y, hy1, hy2⟩
  · intro x
    obtain ⟨X, hX1, hX2⟩ := isIntegrable_S2.2.2 x.down
    let X' : Fin 1 → TangentSpace 𝓘(ℝ, Model 1) x := fun i => (X i : Model 1)
    refine ⟨X', fun i v => ?_, fun i j => hX2 i j⟩
    fin_cases i
    have hf0 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : S2 => FS2 y 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) 0).contMDiff.comp hF
    change mvfderiv 𝓘(ℝ, Model 1) ((fun y : S2 => FS2 y 0) ∘ ULift.down) x v =
      formS2L.{u} x ![X' 0, v]
    rw [mvfderiv_comp_uliftDown _ hf0 x]
    exact hX1 0 (v : Model 1)

lemma isDelzant_S2L : IsDelzant (Set.range (FS2 ∘ ULift.down : S2L.{u} → Fin 1 → ℝ)) := by
  have hr : Set.range (FS2 ∘ ULift.down : S2L.{u} → Fin 1 → ℝ) = Set.range FS2 := by
    ext y
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨x, hx⟩ => ⟨x.down, hx⟩, fun ⟨x, hx⟩ => ⟨ULift.up x, hx⟩⟩
  rw [hr]
  exact isDelzant_S2

lemma not_isMomentMap_S2L : ¬ IsMomentMap formS2L.{u} (FS2 ∘ ULift.down) := by
  rw [isMomentMap_comp_uliftDown FS2 isIntegrable_S2.1]
  exact not_isMomentMap_S2

end Lift

end OMA.P_mo_476647

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476647.main) := by
  intro hall
  let hCS2 : CompactSpace OMA.P_mo_476647.S2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let hT2 : T2Space OMA.P_mo_476647.S2L :=
    (Homeomorph.ulift : OMA.P_mo_476647.S2L ≃ₜ OMA.P_mo_476647.S2).symm.t2Space
  let hSC : SecondCountableTopology OMA.P_mo_476647.S2L :=
    (Homeomorph.ulift : OMA.P_mo_476647.S2L ≃ₜ OMA.P_mo_476647.S2).secondCountableTopology
  let hCS : CompactSpace OMA.P_mo_476647.S2L :=
    @Homeomorph.compactSpace _ _ _ _ hCS2
      (Homeomorph.ulift : OMA.P_mo_476647.S2L ≃ₜ OMA.P_mo_476647.S2).symm
  have hm := @hall 1 OMA.P_mo_476647.S2L _ _ _ hT2 hSC hCS
    OMA.P_mo_476647.instIsManifoldS2L
    OMA.P_mo_476647.formS2L (OMA.P_mo_476647.FS2 ∘ ULift.down)
    OMA.P_mo_476647.isSymplectic_S2L
    OMA.P_mo_476647.isHamiltonianAction_S2L
    OMA.P_mo_476647.isIntegrable_S2L
    OMA.P_mo_476647.isDelzant_S2L
  exact OMA.P_mo_476647.not_isMomentMap_S2L hm
