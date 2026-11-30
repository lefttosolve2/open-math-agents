import OMAStatements.S_mo_160194

open scoped Manifold ContDiff Matrix

namespace OMA.P_mo_160194

open OMA.S_mo_160194

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev H2 := EuclideanSpace ℂ (Fin 2)
private abbrev K4 := EuclideanSpace ℂ (Fin 4)

private noncomputable def hurwitzMat (a b c d : ℤ) : M2 :=
  (1 / 2 : ℂ) • ![![(a : ℂ) + (b : ℂ) * Complex.I, (c : ℂ) + (d : ℂ) * Complex.I],
                  ![-(c : ℂ) + (d : ℂ) * Complex.I, (a : ℂ) - (b : ℂ) * Complex.I]]

private def Is2T (A : M2) : Prop :=
  ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 ∧
    a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 ∧
    A = hurwitzMat a b c d

private lemma hurwitzMat_unitary {a b c d : ℤ} (hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4) :
    hurwitzMat a b c d ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hsqR : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 + (c : ℝ) ^ 2 + (d : ℝ) ^ 2) = 4 := by
    exact_mod_cast hsq
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> (
    apply Complex.ext <;> simp [hurwitzMat, Complex.star_def] <;> ring_nf <;> linarith [hsqR])

private lemma hurwitzMat_conjTranspose (a b c d : ℤ) :
    (hurwitzMat a b c d)ᴴ = hurwitzMat a (-b) (-c) (-d) := by
  apply Matrix.ext; intro i j
  simp only [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;> simp [hurwitzMat] <;> ring

private lemma hurwitzMat_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℤ)
    (hp₁ : a₁ % 2 = b₁ % 2 ∧ b₁ % 2 = c₁ % 2 ∧ c₁ % 2 = d₁ % 2)
    (hp₂ : a₂ % 2 = b₂ % 2 ∧ b₂ % 2 = c₂ % 2 ∧ c₂ % 2 = d₂ % 2)
    (hsq₁ : a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 + d₁ ^ 2 = 4)
    (hsq₂ : a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 + d₂ ^ 2 = 4) :
    Is2T (hurwitzMat a₁ b₁ c₁ d₁ * hurwitzMat a₂ b₂ c₂ d₂) := by
  let A := a₁ * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂
  let B := a₁ * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂
  let C := a₁ * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂
  let D := a₁ * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂
  have hdiv2 : 2 ∣ A ∧ 2 ∣ B ∧ 2 ∣ C ∧ 2 ∣ D := by
    set qa := a₁ / 2; set qb := b₁ / 2; set qc := c₁ / 2; set qd := d₁ / 2
    set qa' := a₂ / 2; set qb' := b₂ / 2; set qc' := c₂ / 2; set qd' := d₂ / 2
    set r1 := a₁ % 2; set r2 := a₂ % 2
    have ha1 : a₁ = 2 * qa + r1 := by omega
    have hb1 : b₁ = 2 * qb + r1 := by omega
    have hc1 : c₁ = 2 * qc + r1 := by omega
    have hd1 : d₁ = 2 * qd + r1 := by omega
    have ha2 : a₂ = 2 * qa' + r2 := by omega
    have hb2 : b₂ = 2 * qb' + r2 := by omega
    have hc2 : c₂ = 2 * qc' + r2 := by omega
    have hd2 : d₂ = 2 * qd' + r2 := by omega
    refine ⟨
      ⟨2 * (qa * qa' - qb * qb' - qc * qc' - qd * qd') +
        r1 * (qa' - qb' - qc' - qd') + r2 * (qa - qb - qc - qd) - r1 * r2,
       by dsimp [A]; rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]; ring⟩,
      ⟨2 * (qa * qb' + qb * qa' + qc * qd' - qd * qc') +
        r1 * (qb' + qa' + qd' - qc') + r2 * (qa + qb + qc - qd) + r1 * r2,
       by dsimp [B]; rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]; ring⟩,
      ⟨2 * (qa * qc' - qb * qd' + qc * qa' + qd * qb') +
        r1 * (qc' - qd' + qa' + qb') + r2 * (qa - qb + qc + qd) + r1 * r2,
       by dsimp [C]; rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]; ring⟩,
      ⟨2 * (qa * qd' + qb * qc' - qc * qb' + qd * qa') +
        r1 * (qd' + qc' - qb' + qa') + r2 * (qa + qb - qc + qd) + r1 * r2,
       by dsimp [D]; rw [ha1, hb1, hc1, hd1, ha2, hb2, hc2, hd2]; ring⟩⟩
  obtain ⟨a, ha⟩ := hdiv2.1
  obtain ⟨b, hb⟩ := hdiv2.2.1
  obtain ⟨c, hc⟩ := hdiv2.2.2.1
  obtain ⟨d, hd⟩ := hdiv2.2.2.2
  have heuler : A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 =
      (a₁ ^ 2 + b₁ ^ 2 + c₁ ^ 2 + d₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2 + c₂ ^ 2 + d₂ ^ 2) := by
    dsimp [A, B, C, D]; ring
  rw [hsq₁, hsq₂, ha, hb, hc, hd] at heuler
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 := by
    ring_nf at heuler; linarith
  have hpar : a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 := by
    have h4 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by omega
    have hsq_mod : ∀ x : ℤ, (x ^ 2) % 4 = if x % 2 = 0 then 0 else 1 := by
      intro x
      have hx : x = 2 * (x / 2) + x % 2 := by omega
      rcases Int.emod_two_eq_zero_or_one x with h | h
      · rw [h]; simp; rw [hx, h]; ring_nf; omega
      · rw [h]; simp; rw [hx, h]; ring_nf; omega
    have ha4 := hsq_mod a
    have hb4 := hsq_mod b
    have hc4 := hsq_mod c
    have hd4 := hsq_mod d
    split_ifs at ha4 hb4 hc4 hd4 <;> omega
  refine ⟨a, b, c, d, hsq, hpar.1, hpar.2.1, hpar.2.2, ?_⟩
  have hAC : (2 * (a : ℂ)) = (a₁ : ℂ) * a₂ - b₁ * b₂ - c₁ * c₂ - d₁ * d₂ := by
    exact_mod_cast ha.symm
  have hBC : (2 * (b : ℂ)) = (a₁ : ℂ) * b₂ + b₁ * a₂ + c₁ * d₂ - d₁ * c₂ := by
    exact_mod_cast hb.symm
  have hCC : (2 * (c : ℂ)) = (a₁ : ℂ) * c₂ - b₁ * d₂ + c₁ * a₂ + d₁ * b₂ := by
    exact_mod_cast hc.symm
  have hDC : (2 * (d : ℂ)) = (a₁ : ℂ) * d₂ + b₁ * c₂ - c₁ * b₂ + d₁ * a₂ := by
    exact_mod_cast hd.symm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  apply Matrix.ext; intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [hurwitzMat]
  · linear_combination -(1 / 4 : ℂ) * hAC - (1 / 4 : ℂ) * Complex.I * hBC +
      (1 / 4 : ℂ) * ((b₁ : ℂ) * b₂ + d₁ * d₂) * hI2
  · linear_combination -(1 / 4 : ℂ) * hCC - (1 / 4 : ℂ) * Complex.I * hDC +
      (1 / 4 : ℂ) * ((b₁ : ℂ) * d₂ - d₁ * b₂) * hI2
  · linear_combination (1 / 4 : ℂ) * hCC - (1 / 4 : ℂ) * Complex.I * hDC +
      (1 / 4 : ℂ) * (-(b₁ : ℂ) * d₂ + d₁ * b₂) * hI2
  · linear_combination -(1 / 4 : ℂ) * hAC + (1 / 4 : ℂ) * Complex.I * hBC +
      (1 / 4 : ℂ) * ((b₁ : ℂ) * b₂ + d₁ * d₂) * hI2

private def sub2T : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {U | Is2T (U : M2)}
  one_mem' := by
    refine ⟨2, 0, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [hurwitzMat]
  mul_mem' := by
    rintro U V ⟨a₁, b₁, c₁, d₁, hs₁, hp₁1, hp₁2, hp₁3, hU⟩ ⟨a₂, b₂, c₂, d₂, hs₂, hp₂1, hp₂2, hp₂3, hV⟩
    change Is2T ((U : M2) * (V : M2))
    rw [hU, hV]
    exact hurwitzMat_mul a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ ⟨hp₁1, hp₁2, hp₁3⟩ ⟨hp₂1, hp₂2, hp₂3⟩ hs₁ hs₂
  inv_mem' := by
    rintro U ⟨a, b, c, d, hs, hp1, hp2, hp3, hU⟩
    change Is2T ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2)
    have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2) = (U : M2)ᴴ := by
      have h1 : (U : M2)ᴴ * (U : M2) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have h2 : (U : M2) * ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2) = 1 :=
        congrArg Subtype.val (mul_inv_cancel U)
      calc ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2)
          = ((U : M2)ᴴ * (U : M2)) * ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2) := by
              rw [h1, Matrix.one_mul]
        _ = (U : M2)ᴴ * ((U : M2) * ((U⁻¹ : Matrix.unitaryGroup (Fin 2) ℂ) : M2)) := by
              rw [Matrix.mul_assoc]
        _ = (U : M2)ᴴ := by rw [h2, Matrix.mul_one]
    rw [hinv, hU, hurwitzMat_conjTranspose]
    refine ⟨a, -b, -c, -d, by linarith, by omega, by omega, by omega, rfl⟩

private abbrev G2T := sub2T

private lemma finite_G2T : Finite G2T := by
  have hbd : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 →
      (-2 ≤ a ∧ a ≤ 2) ∧ (-2 ≤ b ∧ b ≤ 2) ∧ (-2 ≤ c ∧ c ≤ 2) ∧ (-2 ≤ d ∧ d ≤ 2) := by
    intro a b c d h
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
      ⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  let f : G2T → Fin 5 × Fin 5 × Fin 5 × Fin 5 := fun g =>
    let a := Classical.choose g.2
    let b := Classical.choose (Classical.choose_spec g.2)
    let c := Classical.choose (Classical.choose_spec (Classical.choose_spec g.2))
    let d := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g.2)))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g.2)))
    have hb := hbd a b c d hspec.1
    (⟨(a + 2).toNat, by omega⟩, ⟨(b + 2).toNat, by omega⟩,
     ⟨(c + 2).toNat, by omega⟩, ⟨(d + 2).toNat, by omega⟩)
  apply Finite.of_injective f
  intro g₁ g₂ heq
  set a₁ := Classical.choose g₁.2
  set b₁ := Classical.choose (Classical.choose_spec g₁.2)
  set c₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec g₁.2))
  set d₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₁.2)))
  have hs₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₁.2)))
  set a₂ := Classical.choose g₂.2
  set b₂ := Classical.choose (Classical.choose_spec g₂.2)
  set c₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec g₂.2))
  set d₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₂.2)))
  have hs₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec g₂.2)))
  have hb₁ := hbd a₁ b₁ c₁ d₁ hs₁.1
  have hb₂ := hbd a₂ b₂ c₂ d₂ hs₂.1
  have h1 : (a₁ + 2).toNat = (a₂ + 2).toNat := congrArg (fun x => x.1.val) heq
  have h2 : (b₁ + 2).toNat = (b₂ + 2).toNat := congrArg (fun x => x.2.1.val) heq
  have h3 : (c₁ + 2).toNat = (c₂ + 2).toNat := congrArg (fun x => x.2.2.1.val) heq
  have h4 : (d₁ + 2).toNat = (d₂ + 2).toNat := congrArg (fun x => x.2.2.2.val) heq
  have htoNat : ∀ x y : ℤ, -2 ≤ x → -2 ≤ y → (x + 2).toNat = (y + 2).toNat → x = y := by
    intro x y hx hy hxy; omega
  have ha : a₁ = a₂ := htoNat a₁ a₂ hb₁.1.1 hb₂.1.1 h1
  have hb : b₁ = b₂ := htoNat b₁ b₂ hb₁.2.1.1 hb₂.2.1.1 h2
  have hc : c₁ = c₂ := htoNat c₁ c₂ hb₁.2.2.1.1 hb₂.2.2.1.1 h3
  have hd : d₁ = d₂ := htoNat d₁ d₂ hb₁.2.2.2.1 hb₂.2.2.2.1 h4
  have heq1 : (g₁.1 : M2) = hurwitzMat a₁ b₁ c₁ d₁ := hs₁.2.2.2.2
  have heq2 : (g₂.1 : M2) = hurwitzMat a₂ b₂ c₂ d₂ := hs₂.2.2.2.2
  apply Subtype.ext; apply Subtype.ext
  rw [heq1, heq2, ha, hb, hc, hd]

private def discG : TopologicalSpace G2T := ⊥

private noncomputable def gI : G2T :=
  ⟨⟨hurwitzMat 0 2 0 0, hurwitzMat_unitary (by norm_num)⟩,
   ⟨0, 2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩⟩

private noncomputable def gJ : G2T :=
  ⟨⟨hurwitzMat 0 0 2 0, hurwitzMat_unitary (by norm_num)⟩,
   ⟨0, 0, 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩⟩

private noncomputable def gK : G2T :=
  ⟨⟨hurwitzMat 0 0 0 2, hurwitzMat_unitary (by norm_num)⟩,
   ⟨0, 0, 0, 2, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩⟩

private noncomputable def gW : G2T :=
  ⟨⟨hurwitzMat 1 1 1 1, hurwitzMat_unitary (by norm_num)⟩,
   ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩⟩

private noncomputable def rho : Representation ℂ G2T H2 where
  toFun g :=
    { toFun := fun x => WithLp.toLp 2 ((g.1 : M2).mulVec x.ofLp)
      map_add' := fun x y => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x => by ext i; simp [Matrix.mulVec_smul] }
  map_one' := by
    ext x i
    change ((1 : M2).mulVec x.ofLp) i = x.ofLp i
    simp
  map_mul' := fun g h => by
    ext x i
    change (((g.1 : M2) * (h.1 : M2)).mulVec x.ofLp) i = ((g.1 : M2).mulVec ((h.1 : M2).mulVec x.ofLp)) i
    rw [Matrix.mulVec_mulVec]

private lemma rho_inner (g : G2T) (x y : H2) : inner ℂ (rho g x) (rho g y) = inner ℂ x y := by
  have hunit : (g.1 : M2)ᴴ * (g.1 : M2) = 1 := Matrix.mem_unitaryGroup_iff'.mp g.1.2
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hdot : ∀ u v : Fin 2 → ℂ,
      ∑ i : Fin 2, starRingEnd ℂ (((g.1 : M2).mulVec u) i) * ((g.1 : M2).mulVec v) i =
      ∑ i : Fin 2, starRingEnd ℂ (u i) * v i := by
    intro u v
    have h1 : (∑ i : Fin 2, starRingEnd ℂ (((g.1 : M2).mulVec u) i) * ((g.1 : M2).mulVec v) i) =
        dotProduct (star u) (((g.1 : M2)ᴴ * (g.1 : M2)).mulVec v) := by
      simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
      ring
    rw [h1, hunit, Matrix.one_mulVec]
    simp [dotProduct, Fin.sum_univ_two]
  simpa [rho, RCLike.inner_apply, mul_comm] using hdot x.ofLp y.ofLp

private lemma rho_norm (g : G2T) (x : H2) : ‖rho g x‖ = ‖x‖ := by
  have h1 : ‖rho g x‖ ^ 2 = ‖x‖ ^ 2 := by
    have := congrArg Complex.re (rho_inner g x x)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
  nlinarith [norm_nonneg (rho g x), norm_nonneg x]

private noncomputable def Pmap : H2 →ₗ[ℂ] H2 →ₗ[ℂ] K4 where
  toFun x :=
    { toFun := fun y => WithLp.toLp 2 ![x 0 * y 0, x 0 * y 1, x 1 * y 0, x 1 * y 1]
      map_add' := fun y z => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c y => by ext i; fin_cases i <;> simp <;> ring }
  map_add' := fun x y => by ext z i; fin_cases i <;> simp <;> ring
  map_smul' := fun c x => by ext z i; fin_cases i <;> simp <;> ring

private lemma Pmap_inner (x y u v : H2) :
    inner ℂ (Pmap x y) (Pmap u v) = inner ℂ x u * inner ℂ y v := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp [Pmap, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

private noncomputable def matOfK4 (w : K4) : M2 :=
  ![![w 0, w 1], ![w 2, w 3]]

private noncomputable def k4OfMat (A : M2) : K4 :=
  WithLp.toLp 2 ![A 0 0, A 0 1, A 1 0, A 1 1]

private noncomputable def tau : Representation ℂ G2T K4 where
  toFun g :=
    { toFun := fun w => k4OfMat ((g.1 : M2) * matOfK4 w * (g.1 : M2)ᵀ)
      map_add' := fun w₁ w₂ => by
        have h : matOfK4 (w₁ + w₂) = matOfK4 w₁ + matOfK4 w₂ := by
          apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
        rw [h, Matrix.mul_add, Matrix.add_mul]
        ext k; fin_cases k <;> simp [k4OfMat]
      map_smul' := fun c w => by
        have h : matOfK4 (c • w) = c • matOfK4 w := by
          apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
        rw [h, Matrix.mul_smul, Matrix.smul_mul]
        ext k; fin_cases k <;> simp [k4OfMat] }
  map_one' := by
    apply LinearMap.ext; intro w
    have hone : ((1 : G2T).1 : M2) = 1 := rfl
    have h1 : ((1 : G2T).1 : M2) * matOfK4 w * ((1 : G2T).1 : M2)ᵀ = matOfK4 w := by
      rw [hone, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.one_apply]
    rw [h1]
    ext k; fin_cases k <;> simp [k4OfMat, matOfK4]
  map_mul' := fun g h => by
    apply LinearMap.ext; intro w
    have hm : matOfK4 (k4OfMat ((h.1 : M2) * matOfK4 w * (h.1 : M2)ᵀ)) =
        (h.1 : M2) * matOfK4 w * (h.1 : M2)ᵀ := by
      apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [matOfK4, k4OfMat]
    have hmul : ((g * h).1 : M2) * matOfK4 w * ((g * h).1 : M2)ᵀ =
        (g.1 : M2) * ((h.1 : M2) * matOfK4 w * (h.1 : M2)ᵀ) * (g.1 : M2)ᵀ := by
      change ((g.1 : M2) * (h.1 : M2)) * matOfK4 w * ((g.1 : M2) * (h.1 : M2))ᵀ = _
      rw [Matrix.transpose_mul]
      simp [Matrix.mul_assoc]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
    rw [hm, hmul]

private lemma tau_Pmap (g : G2T) (x y : H2) : tau g (Pmap x y) = Pmap (rho g x) (rho g y) := by
  ext k
  fin_cases k <;> (
    dsimp [tau, k4OfMat, Pmap, rho]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [matOfK4]
    ring)

private def b0 : H2 := WithLp.toLp 2 ![1, 0]
private def b1 : H2 := WithLp.toLp 2 ![0, 1]

private lemma k4_decomp (w : K4) :
    w = w 0 • Pmap b0 b0 + w 1 • Pmap b0 b1 + w 2 • Pmap b1 b0 + w 3 • Pmap b1 b1 := by
  ext k; fin_cases k <;> simp [Pmap, b0, b1]

private lemma Pmap_dense :
    (Submodule.span ℂ (Set.range (fun p : H2 × H2 => Pmap p.1 p.2))).topologicalClosure = ⊤ := by
  have htop : Submodule.span ℂ (Set.range (fun p : H2 × H2 => Pmap p.1 p.2)) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [k4_decomp w]
    have hm : ∀ x y : H2, Pmap x y ∈ Submodule.span ℂ (Set.range (fun p : H2 × H2 => Pmap p.1 p.2)) :=
      fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hm b0 b0)) (Submodule.smul_mem _ _ (hm b0 b1)))
      (Submodule.smul_mem _ _ (hm b1 b0))) (Submodule.smul_mem _ _ (hm b1 b1))
  rw [htop]; simp

private lemma tau_norm (g : G2T) (w : K4) : ‖tau g w‖ = ‖w‖ := by
  have hinner : ∀ u v : K4, inner ℂ (tau g u) (tau g v) = inner ℂ u v := by
    intro u v
    conv_lhs => rw [k4_decomp u, k4_decomp v]
    conv_rhs => rw [k4_decomp u, k4_decomp v]
    simp only [map_add, map_smul, tau_Pmap, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Pmap_inner, rho_inner]
  have hsq : ‖tau g w‖ ^ 2 = ‖w‖ ^ 2 := by
    have := congrArg Complex.re (hinner w w)
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
  nlinarith [norm_nonneg (tau g w), norm_nonneg w]

private lemma rho_irred (x : H2) (hx : x ≠ 0) : cyclicSpace rho x = ⊤ := by
  have hspan : Submodule.span ℂ (Set.range (fun g : G2T => rho g x)) = ⊤ := by
    set S := Submodule.span ℂ (Set.range (fun g : G2T => rho g x))
    have hmem : ∀ g : G2T, rho g x ∈ S := fun g => Submodule.subset_span ⟨g, rfl⟩
    have hx_mem : x ∈ S := by simpa using hmem 1
    have hgI_x : rho gI x = WithLp.toLp 2 ![Complex.I * x 0, -Complex.I * x 1] := by
      ext i; fin_cases i <;> simp [rho, gI, hurwitzMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    have hgJ_x : rho gJ x = WithLp.toLp 2 ![x 1, -x 0] := by
      ext i; fin_cases i <;> simp [rho, gJ, hurwitzMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h0_mem : x 0 • b0 ∈ S := by
      have h1 : (1 / 2 : ℂ) • (x + (-Complex.I) • rho gI x) = x 0 • b0 := by
        ext i; fin_cases i
        · simp [hgI_x, b0]; linear_combination -(1 / 2 : ℂ) * x 0 * Complex.I_sq
        · simp [hgI_x, b0]; linear_combination (1 / 2 : ℂ) * x 1 * Complex.I_sq
      rw [← h1]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hx_mem (Submodule.smul_mem _ _ (hmem gI)))
    have h1_mem : x 1 • b1 ∈ S := by
      have h1 : (1 / 2 : ℂ) • (x + Complex.I • rho gI x) = x 1 • b1 := by
        ext i; fin_cases i
        · simp [hgI_x, b1]; linear_combination (1 / 2 : ℂ) * x 0 * Complex.I_sq
        · simp [hgI_x, b1]; linear_combination -(1 / 2 : ℂ) * x 1 * Complex.I_sq
      rw [← h1]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hx_mem (Submodule.smul_mem _ _ (hmem gI)))
    have hJ_b0 : rho gJ b0 = (-1 : ℂ) • b1 := by
      ext i; fin_cases i <;> simp [rho, gJ, hurwitzMat, b0, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hJ_b1 : rho gJ b1 = b0 := by
      ext i; fin_cases i <;> simp [rho, gJ, hurwitzMat, b0, b1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hS_inv : ∀ g : G2T, ∀ y ∈ S, rho g y ∈ S := by
      intro g y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with ⟨h, rfl⟩
        simpa [map_mul, Module.End.mul_apply] using hmem (g * h)
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
      | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    have hb01 : b0 ∈ S ∧ b1 ∈ S := by
      by_cases hx0 : x 0 ≠ 0
      · have hb0 : b0 ∈ S := by
          simpa [smul_smul, inv_mul_cancel₀ hx0] using Submodule.smul_mem _ (x 0)⁻¹ h0_mem
        have hb1 : b1 ∈ S := by
          have := hS_inv gJ b0 hb0
          rw [hJ_b0] at this
          simpa using Submodule.smul_mem _ (-1 : ℂ) this
        exact ⟨hb0, hb1⟩
      · push Not at hx0
        have hx1 : x 1 ≠ 0 := by
          intro h1; apply hx; ext i; fin_cases i <;> simp [hx0, h1]
        have hb1 : b1 ∈ S := by
          simpa [smul_smul, inv_mul_cancel₀ hx1] using Submodule.smul_mem _ (x 1)⁻¹ h1_mem
        have hb0 : b0 ∈ S := by
          have := hS_inv gJ b1 hb1
          rw [hJ_b1] at this
          exact this
        exact ⟨hb0, hb1⟩
    rw [eq_top_iff]
    intro y _
    have hy : y = y 0 • b0 + y 1 • b1 := by ext i; fin_cases i <;> simp [b0, b1]
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hb01.1) (Submodule.smul_mem _ _ hb01.2)
  unfold cyclicSpace
  rw [hspan]; simp

private def Sym2 : Submodule ℂ K4 where
  carrier := {w | w 1 = w 2}
  add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, PiLp.add_apply] at ha hb ⊢; rw [ha, hb]
  zero_mem' := by simp
  smul_mem' := fun c _ ha => by simp only [Set.mem_setOf_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢; rw [ha]

private lemma Sym2_closed : IsClosed (Sym2 : Set K4) := by
  have hcont1 : Continuous (fun w : K4 => w 1) := EuclideanSpace.proj 1 |>.continuous
  have hcont2 : Continuous (fun w : K4 => w 2) := EuclideanSpace.proj 2 |>.continuous
  exact isClosed_eq hcont1 hcont2

private lemma tau_mem_Sym2 (g : G2T) {w : K4} (hw : w ∈ Sym2) : tau g w ∈ Sym2 := by
  change (tau g w) 1 = (tau g w) 2
  have hw12 : w 1 = w 2 := hw
  dsimp [tau, k4OfMat]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  simp [matOfK4, hw12]
  ring

private def e1 : K4 := WithLp.toLp 2 ![1, 0, 0, 1]
private def e2 : K4 := WithLp.toLp 2 ![1, 0, 0, -1]
private def e3 : K4 := WithLp.toLp 2 ![0, 1, 1, 0]

private lemma tau_apply (g : G2T) (w : K4) :
    tau g w = k4OfMat ((g.1 : M2) * matOfK4 w * (g.1 : M2)ᵀ) := rfl

private lemma gI_mat : (gI.1 : M2) = ![![Complex.I, 0], ![0, -Complex.I]] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (
    change hurwitzMat 0 2 0 0 _ _ = _; simp [hurwitzMat])

private lemma gJ_mat : (gJ.1 : M2) = ![![0, 1], ![-1, 0]] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (
    change hurwitzMat 0 0 2 0 _ _ = _; simp [hurwitzMat])

private lemma gW_mat : (gW.1 : M2) =
    (1 / 2 : ℂ) • ![![1 + Complex.I, 1 + Complex.I], ![-1 + Complex.I, 1 - Complex.I]] := by
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> (
    change hurwitzMat 1 1 1 1 _ _ = _; simp [hurwitzMat])

private lemma tau_gI_sym {y : K4} (hy12 : y 1 = y 2) :
    tau gI y = WithLp.toLp 2 ![-y 0, y 1, y 1, -y 3] := by
  rw [tau_apply]
  ext k; fin_cases k <;> (
    dsimp [k4OfMat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [gI_mat]
    simp [matOfK4, hy12]
    try (apply Complex.ext <;> simp <;> ring))

private lemma tau_gJ_sym {y : K4} (hy12 : y 1 = y 2) :
    tau gJ y = WithLp.toLp 2 ![y 3, -y 1, -y 1, y 0] := by
  rw [tau_apply]
  ext k; fin_cases k <;> (
    dsimp [k4OfMat]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [gJ_mat]
    simp [matOfK4, hy12]
    try ring)

private lemma tau_gW_e1 : tau gW e1 = Complex.I • e2 := by
  rw [tau_apply]
  ext k; fin_cases k <;> (
    dsimp [k4OfMat, e1, e2]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [gW_mat]
    simp [matOfK4, Matrix.smul_apply]
    try (apply Complex.ext <;> simp <;> ring))

private lemma tau_gW_e2 : tau gW e2 = (-1 : ℂ) • e3 := by
  rw [tau_apply]
  ext k; fin_cases k <;> (
    dsimp [k4OfMat, e2, e3]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [gW_mat]
    simp [matOfK4, Matrix.smul_apply]
    try (apply Complex.ext <;> simp <;> ring))

private lemma tau_gW_e3 : tau gW e3 = Complex.I • e1 := by
  rw [tau_apply]
  ext k; fin_cases k <;> (
    dsimp [k4OfMat, e3, e1]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [gW_mat]
    simp [matOfK4, Matrix.smul_apply]
    try (apply Complex.ext <;> simp <;> ring))

private lemma cyclicSpace_eq_Sym2 {y : K4} (hy : y ∈ Sym2) (hy0 : y ≠ 0) :
    cyclicSpace tau y = Sym2 := by
  have hy12 : y 1 = y 2 := hy
  set S := Submodule.span ℂ (Set.range (fun g : G2T => tau g y))
  have hS_le : S ≤ Sym2 := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact tau_mem_Sym2 g hy
  have hmem : ∀ g : G2T, tau g y ∈ S := fun g => Submodule.subset_span ⟨g, rfl⟩
  have hS_inv : ∀ g : G2T, ∀ z ∈ S, tau g z ∈ S := by
    intro g z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨h, rfl⟩
      simpa [map_mul, Module.End.mul_apply] using hmem (g * h)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
  have hI_y : tau gI y = WithLp.toLp 2 ![-y 0, y 1, y 1, -y 3] := tau_gI_sym hy12
  have hJ_y : tau gJ y = WithLp.toLp 2 ![y 3, -y 1, -y 1, y 0] := tau_gJ_sym hy12
  have hW_e1 : tau gW e1 = Complex.I • e2 := tau_gW_e1
  have hW_e2 : tau gW e2 = (-1 : ℂ) • e3 := tau_gW_e2
  have hW_e3 : tau gW e3 = Complex.I • e1 := tau_gW_e3
  have hy_mem : y ∈ S := by simpa using hmem 1
  have hc1 : (y 0 + y 3) • e1 ∈ S := by
    have h : y + tau gJ y = (y 0 + y 3) • e1 := by
      ext k; fin_cases k <;> simp [hJ_y, e1, hy12] <;> ring
    rw [← h]; exact Submodule.add_mem _ hy_mem (hmem gJ)
  have hc2 : (y 0 - y 3) • e2 ∈ S := by
    have heq : (2 : ℂ) • y - (y + tau gJ y) - (y + tau gI y) = (y 0 - y 3) • e2 := by
      ext k; fin_cases k <;> simp [hJ_y, hI_y, e2, hy12] <;> ring
    rw [← heq]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.smul_mem _ 2 hy_mem)
      (Submodule.add_mem _ hy_mem (hmem gJ))) (Submodule.add_mem _ hy_mem (hmem gI))
  have hc3 : (2 * y 1) • e3 ∈ S := by
    have h : y + tau gI y = (2 * y 1) • e3 := by
      ext k; fin_cases k <;> simp [hI_y, e3, hy12] <;> ring
    rw [← h]; exact Submodule.add_mem _ hy_mem (hmem gI)
  have he1_to_all : e1 ∈ S → e1 ∈ S ∧ e2 ∈ S ∧ e3 ∈ S := by
    intro h1
    have h2 : e2 ∈ S := by
      have hm := hS_inv gW e1 h1; rw [hW_e1] at hm
      have hm2 := Submodule.smul_mem S (-Complex.I) hm
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hm2
    have h3 : e3 ∈ S := by
      have hm := hS_inv gW e2 h2; rw [hW_e2] at hm
      have hm2 := Submodule.smul_mem S (-1 : ℂ) hm
      rwa [smul_smul, neg_mul_neg, one_mul, one_smul] at hm2
    exact ⟨h1, h2, h3⟩
  have he2_to_all : e2 ∈ S → e1 ∈ S ∧ e2 ∈ S ∧ e3 ∈ S := by
    intro h2
    have h3 : e3 ∈ S := by
      have hm := hS_inv gW e2 h2; rw [hW_e2] at hm
      have hm2 := Submodule.smul_mem S (-1 : ℂ) hm
      rwa [smul_smul, neg_mul_neg, one_mul, one_smul] at hm2
    have h1 : e1 ∈ S := by
      have hm := hS_inv gW e3 h3; rw [hW_e3] at hm
      have hm2 := Submodule.smul_mem S (-Complex.I) hm
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hm2
    exact ⟨h1, h2, h3⟩
  have he3_to_all : e3 ∈ S → e1 ∈ S ∧ e2 ∈ S ∧ e3 ∈ S := by
    intro h3
    have h1 : e1 ∈ S := by
      have hm := hS_inv gW e3 h3; rw [hW_e3] at hm
      have hm2 := Submodule.smul_mem S (-Complex.I) hm
      rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at hm2
    exact he1_to_all h1
  have hall : e1 ∈ S ∧ e2 ∈ S ∧ e3 ∈ S := by
    by_cases h1 : y 0 + y 3 ≠ 0
    · apply he1_to_all
      have hm := Submodule.smul_mem S (y 0 + y 3)⁻¹ hc1
      rwa [smul_smul, inv_mul_cancel₀ h1, one_smul] at hm
    · by_cases h2 : y 0 - y 3 ≠ 0
      · apply he2_to_all
        have hm := Submodule.smul_mem S (y 0 - y 3)⁻¹ hc2
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hm
      · by_cases h3 : 2 * y 1 ≠ 0
        · apply he3_to_all
          have hm := Submodule.smul_mem S (2 * y 1)⁻¹ hc3
          rwa [smul_smul, inv_mul_cancel₀ h3, one_smul] at hm
        · push Not at h1 h2 h3
          exfalso; apply hy0
          ext k; fin_cases k
          · simp; linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
          · simp; linear_combination (1 / 2 : ℂ) * h3
          · simp; rw [← hy12]; linear_combination (1 / 2 : ℂ) * h3
          · simp; linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  have hSym_le : Sym2 ≤ S := by
    intro z hz
    have hz12 : z 1 = z 2 := hz
    have hdecomp : z = ((z 0 + z 3) / 2) • e1 + ((z 0 - z 3) / 2) • e2 + z 1 • e3 := by
      ext k; fin_cases k <;> simp [e1, e2, e3, hz12] <;> ring
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ hall.1) (Submodule.smul_mem _ _ hall.2.1))
      (Submodule.smul_mem _ _ hall.2.2)
  have hSeq : S = Sym2 := le_antisymm hS_le hSym_le
  unfold cyclicSpace
  change S.topologicalClosure = Sym2
  rw [hSeq]
  exact Sym2_closed.submodule_topologicalClosure_eq

private lemma not_in_orbit :
    let φ : H2 := WithLp.toLp 2 ![1, 0]
    let ψ : H2 := WithLp.toLp 2 ![1, 2]
    ∀ (g : G2T) (c : ℂ), c ≠ 0 → rho g φ ≠ c • ψ := by
  intro φ ψ g c hc heq
  rcases g.2 with ⟨a, b, s, d, hsq, _, _, _, hg⟩
  have h0 := congrFun (congrArg WithLp.ofLp heq) 0
  have h1 := congrFun (congrArg WithLp.ofLp heq) 1
  have h0_eq : 2 * c = (a : ℂ) + (b : ℂ) * Complex.I := by
    have h0' : ((a : ℂ) + (b : ℂ) * Complex.I) / 2 = c := by
      simpa [rho, φ, ψ, hg, hurwitzMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        one_div, div_eq_inv_mul] using h0
    linear_combination -2 * h0'
  have h1_eq : 4 * c = -(s : ℂ) + (d : ℂ) * Complex.I := by
    have h1' : (-(s : ℂ) + (d : ℂ) * Complex.I) / 2 = c * 2 := by
      simpa [rho, φ, ψ, hg, hurwitzMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        one_div, div_eq_inv_mul] using h1
    linear_combination -2 * h1'
  have hn0 : 4 * Complex.normSq c = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have h := congrArg Complex.normSq h0_eq
    rw [map_mul] at h
    have h2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
    have hr : Complex.normSq ((a : ℂ) + (b : ℂ) * Complex.I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [h2, hr] at h
    exact h
  have hn1 : 16 * Complex.normSq c = (s : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
    have h := congrArg Complex.normSq h1_eq
    rw [map_mul] at h
    have h4 : Complex.normSq (4 : ℂ) = 16 := by norm_num [Complex.normSq_apply]
    have hr : Complex.normSq (-(s : ℂ) + (d : ℂ) * Complex.I) = (s : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [h4, hr] at h
    exact h
  have hint : 4 * (a ^ 2 + b ^ 2) = s ^ 2 + d ^ 2 := by
    have hR : (4 * (a ^ 2 + b ^ 2) : ℝ) = (s ^ 2 + d ^ 2 : ℝ) := by linarith
    exact_mod_cast hR
  omega

end OMA.P_mo_160194

theorem OMA.solution : type_of% @OMA.S_mo_160194.main := by
  intro hall
  let : TopologicalSpace OMA.P_mo_160194.G2T := OMA.P_mo_160194.discG
  have : DiscreteTopology OMA.P_mo_160194.G2T := ⟨rfl⟩
  have : Finite OMA.P_mo_160194.G2T := OMA.P_mo_160194.finite_G2T
  let : ChartedSpace (Fin 0 → ℝ) OMA.P_mo_160194.G2T := ChartedSpace.ofDiscreteTopology
  have : IsManifold 𝓘(ℝ, Fin 0 → ℝ) ∞ OMA.P_mo_160194.G2T := IsManifold.of_discreteTopology ∞
  have : ContMDiffMul 𝓘(ℝ, Fin 0 → ℝ) ∞ OMA.P_mo_160194.G2T :=
    ⟨fun _ => contMDiffAt_iff.mpr ⟨continuous_of_discreteTopology.continuousAt,
      contDiff_of_subsingleton.contDiffWithinAt⟩⟩
  have : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ OMA.P_mo_160194.G2T :=
    ⟨fun _ => contMDiffAt_iff.mpr ⟨continuous_of_discreteTopology.continuousAt,
      contDiff_of_subsingleton.contDiffWithinAt⟩⟩
  let φ : OMA.P_mo_160194.H2 := WithLp.toLp 2 ![1, 0]
  let ψ : OMA.P_mo_160194.H2 := WithLp.toLp 2 ![1, 2]
  have hPφ_ne : OMA.P_mo_160194.Pmap φ φ ≠ 0 := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [OMA.P_mo_160194.Pmap, φ] at this
  have hPψ_ne : OMA.P_mo_160194.Pmap ψ ψ ≠ 0 := by
    intro h; have := congrFun (congrArg WithLp.ofLp h) 0; simp [OMA.P_mo_160194.Pmap, ψ] at this
  have hPφ_sym : OMA.P_mo_160194.Pmap φ φ ∈ OMA.P_mo_160194.Sym2 := by
    change (OMA.P_mo_160194.Pmap φ φ) 1 = (OMA.P_mo_160194.Pmap φ φ) 2
    simp [OMA.P_mo_160194.Pmap, φ]
  have hPψ_sym : OMA.P_mo_160194.Pmap ψ ψ ∈ OMA.P_mo_160194.Sym2 := by
    change (OMA.P_mo_160194.Pmap ψ ψ) 1 = (OMA.P_mo_160194.Pmap ψ ψ) 2
    simp [OMA.P_mo_160194.Pmap, ψ]
  have hirr_φ : OMA.S_mo_160194.cyclicIrreducible OMA.P_mo_160194.tau (OMA.P_mo_160194.Pmap φ φ) := by
    refine ⟨hPφ_ne, fun y hy hy0 => ?_⟩
    rw [OMA.P_mo_160194.cyclicSpace_eq_Sym2 hPφ_sym hPφ_ne] at hy ⊢
    exact OMA.P_mo_160194.cyclicSpace_eq_Sym2 hy hy0
  have hirr_ψ : OMA.S_mo_160194.cyclicIrreducible OMA.P_mo_160194.tau (OMA.P_mo_160194.Pmap ψ ψ) := by
    refine ⟨hPψ_ne, fun y hy hy0 => ?_⟩
    rw [OMA.P_mo_160194.cyclicSpace_eq_Sym2 hPψ_sym hPψ_ne] at hy ⊢
    exact OMA.P_mo_160194.cyclicSpace_eq_Sym2 hy hy0
  obtain ⟨g, c, hc, heq⟩ := hall (Fin 0 → ℝ) OMA.P_mo_160194.G2T
    OMA.P_mo_160194.H2 OMA.P_mo_160194.K4
    OMA.P_mo_160194.rho OMA.P_mo_160194.tau OMA.P_mo_160194.Pmap
    OMA.P_mo_160194.rho_norm
    (fun _ => continuous_of_discreteTopology)
    OMA.P_mo_160194.rho_irred
    OMA.P_mo_160194.Pmap_inner
    OMA.P_mo_160194.Pmap_dense
    OMA.P_mo_160194.tau_norm
    OMA.P_mo_160194.tau_Pmap
    φ ψ hirr_φ hirr_ψ
  exact OMA.P_mo_160194.not_in_orbit g c hc heq
