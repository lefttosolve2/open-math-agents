import OMAStatements.S_mo_475797

namespace OMA.S_mo_475797.Proof

noncomputable section

private lemma laurent_eq_zero {a b c : ℂ}
    (h : ∀ lam : ℂ, lam ≠ 0 → a * lam⁻¹ + b + c * lam = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h1 : a + b + c = 0 := by
    have := h 1 one_ne_zero
    simpa using this
  have hm1 : -a + b - c = 0 := by
    have := h (-1) (by norm_num)
    simpa [neg_mul, sub_eq_add_neg] using this
  have h2 : a * (2 : ℂ)⁻¹ + b + c * 2 = 0 := h 2 (by norm_num)
  have h2_mul : a + 2 * b + 4 * c = 0 := by
    have h2' : (2 : ℂ) * (a * (2 : ℂ)⁻¹ + b + c * 2) = 0 := by rw [h2, mul_zero]
    have hinv : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
    calc a + 2 * b + 4 * c
        = a * ((2 : ℂ) * (2 : ℂ)⁻¹) + 2 * b + 4 * c := by rw [hinv, mul_one]
      _ = (2 : ℂ) * (a * (2 : ℂ)⁻¹ + b + c * 2) := by ring
      _ = 0 := h2'
  have h2b : (2 : ℂ) * b = 0 := by
    calc (2 : ℂ) * b = (a + b + c) + (-a + b - c) := by ring
      _ = 0 := by rw [h1, hm1, add_zero]
  have hb : b = 0 := (mul_eq_zero.mp h2b).resolve_left (by norm_num)
  have h3c : (3 : ℂ) * c = 0 := by
    calc (3 : ℂ) * c = (a + 2 * b + 4 * c) - (a + b + c) - b := by ring
      _ = 0 := by rw [h2_mul, h1, hb]; ring
  have hc : c = 0 := (mul_eq_zero.mp h3c).resolve_left (by norm_num)
  have ha : a = 0 := by
    calc a = (a + b + c) - b - c := by ring
      _ = 0 := by rw [h1, hb, hc]; ring
  exact ⟨ha, hb, hc⟩

private lemma poly4_const_zero {c0 c1 c2 c3 c4 : ℂ}
    (h : ∀ lam : ℂ, lam ≠ 0 →
      c0 + c1 * lam + c2 * lam ^ 2 + c3 * lam ^ 3 + c4 * lam ^ 4 = 0) :
    c0 = 0 := by
  have h1 := h 1 (by norm_num)
  have hm1 := h (-1) (by norm_num)
  have h2 := h 2 (by norm_num)
  have hm2 := h (-2) (by norm_num)
  have h3 := h 3 (by norm_num)
  have hm3 := h (-3) (by norm_num)
  have h20 : (20 : ℂ) * c0 = 0 := by
    calc (20 : ℂ) * c0
        = 15 * ((c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 + c4 * 1 ^ 4) +
                (c0 + c1 * (-1) + c2 * (-1) ^ 2 + c3 * (-1) ^ 3 + c4 * (-1) ^ 4)) -
          6 * ((c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3 + c4 * 2 ^ 4) +
               (c0 + c1 * (-2) + c2 * (-2) ^ 2 + c3 * (-2) ^ 3 + c4 * (-2) ^ 4)) +
          ((c0 + c1 * 3 + c2 * 3 ^ 2 + c3 * 3 ^ 3 + c4 * 3 ^ 4) +
           (c0 + c1 * (-3) + c2 * (-3) ^ 2 + c3 * (-3) ^ 3 + c4 * (-3) ^ 4)) := by ring
      _ = 0 := by rw [h1, hm1, h2, hm2, h3, hm3]; ring
  exact (mul_eq_zero.mp h20).resolve_left (by norm_num)

private lemma part1 (α β γ δ B C : ℂ) :
    (-Matrix.det (diagSl2 α) = α ^ 2 ∧
     -Matrix.det (sl2Matrix β γ δ) = β ^ 2 + δ * γ ∧
     -Matrix.det (diagSl2 α + sl2Matrix β γ δ) = (α + β) ^ 2 + δ * γ) ∧
    (α ≠ 0 →
      ((β ^ 2 + δ * γ = B ^ 2 ∧ (α + β) ^ 2 + δ * γ = C ^ 2) ↔
        (β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) ∧
         δ * γ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) /
           (4 * α ^ 2)))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp [diagSl2, Matrix.det_fin_two_of]
    ring
  · simp [sl2Matrix, Matrix.det_fin_two_of]
    ring
  · simp [diagSl2, sl2Matrix, Matrix.det_fin_two]
    ring
  · intro hα
    have h2α : (2 : ℂ) * α ≠ 0 := mul_ne_zero (by norm_num) hα
    have h4α : (4 : ℂ) * α ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hα)
    constructor
    · rintro ⟨h1, h2⟩
      have h2αβ : 2 * α * β = C ^ 2 - B ^ 2 - α ^ 2 := by
        calc 2 * α * β = ((α + β) ^ 2 + δ * γ) - (β ^ 2 + δ * γ) - α ^ 2 := by ring
          _ = C ^ 2 - B ^ 2 - α ^ 2 := by rw [h2, h1]
      have hβ : β = (C ^ 2 - B ^ 2 - α ^ 2) / (2 * α) := by
        rw [eq_div_iff h2α]
        calc β * (2 * α) = 2 * α * β := by ring
          _ = C ^ 2 - B ^ 2 - α ^ 2 := h2αβ
      refine ⟨hβ, ?_⟩
      rw [eq_div_iff h4α]
      calc δ * γ * (4 * α ^ 2)
          = 4 * α ^ 2 * (β ^ 2 + δ * γ) - (2 * α * β) ^ 2 := by ring
        _ = 4 * α ^ 2 * B ^ 2 - (C ^ 2 - B ^ 2 - α ^ 2) ^ 2 := by rw [h1, h2αβ]
        _ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) := by ring
    · rintro ⟨hβ, hδγ⟩
      have h2αβ : 2 * α * β = C ^ 2 - B ^ 2 - α ^ 2 := by
        calc 2 * α * β = β * (2 * α) := by ring
          _ = C ^ 2 - B ^ 2 - α ^ 2 := (eq_div_iff h2α).mp hβ
      have h4αδγ : 4 * α ^ 2 * (δ * γ) =
          -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) := by
        calc 4 * α ^ 2 * (δ * γ) = δ * γ * (4 * α ^ 2) := by ring
          _ = -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) :=
            (eq_div_iff h4α).mp hδγ
      constructor
      · apply mul_left_cancel₀ h4α
        calc 4 * α ^ 2 * (β ^ 2 + δ * γ)
            = (2 * α * β) ^ 2 + 4 * α ^ 2 * (δ * γ) := by ring
          _ = (C ^ 2 - B ^ 2 - α ^ 2) ^ 2 +
              -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) := by rw [h2αβ, h4αδγ]
          _ = 4 * α ^ 2 * B ^ 2 := by ring
      · apply mul_left_cancel₀ h4α
        calc 4 * α ^ 2 * ((α + β) ^ 2 + δ * γ)
            = 4 * α ^ 4 + 4 * α ^ 2 * (2 * α * β) + (2 * α * β) ^ 2 + 4 * α ^ 2 * (δ * γ) := by
              ring
          _ = 4 * α ^ 4 + 4 * α ^ 2 * (C ^ 2 - B ^ 2 - α ^ 2) + (C ^ 2 - B ^ 2 - α ^ 2) ^ 2 +
              -((α + B + C) * (α + B - C) * (α - B + C) * (α - B - C)) := by rw [h2αβ, h4αδγ]
          _ = 4 * α ^ 2 * C ^ 2 := by ring

private lemma part2 (α β γ δ u : ℂ) (hu : u ≠ 0) :
    diagGauge u * diagSl2 α * diagGauge u⁻¹ = diagSl2 α ∧
    diagGauge u * sl2Matrix β γ δ * diagGauge u⁻¹ =
      sl2Matrix β (u ^ 2 * γ) (u⁻¹ ^ 2 * δ) ∧
    (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = δ * γ := by
  have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hu2 : u⁻¹ * u = 1 := inv_mul_cancel₀ hu
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, diagSl2, Matrix.mul_apply, Fin.sum_univ_two]
    · calc u * α * u⁻¹ = α * (u * u⁻¹) := by ring
        _ = α := by rw [hu1, mul_one]
    · calc u⁻¹ * α * u = α * (u⁻¹ * u) := by ring
        _ = α := by rw [hu2, mul_one]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGauge, sl2Matrix, Matrix.mul_apply, Fin.sum_univ_two]
    · calc u * β * u⁻¹ = β * (u * u⁻¹) := by ring
        _ = β := by rw [hu1, mul_one]
    · ring
    · ring
    · calc u⁻¹ * β * u = β * (u⁻¹ * u) := by ring
        _ = β := by rw [hu2, mul_one]
  · calc (u⁻¹ ^ 2 * δ) * (u ^ 2 * γ) = (u⁻¹ * u) ^ 2 * (δ * γ) := by ring
      _ = δ * γ := by rw [hu2]; ring

private lemma antipodal_involutive (lam : ℂ) (_hlam : lam ≠ 0) :
    antipodal (antipodal lam) = lam := by
  simp [antipodal]

private lemma scalar_laurent_reality (f : SimpleLaurent) :
    (∀ lam : ℂ, lam ≠ 0 → f.eval lam = starRingEnd ℂ (f.eval (antipodal lam))) ↔
      (f.c1 = -starRingEnd ℂ f.cNeg1 ∧ starRingEnd ℂ f.c0 = f.c0) := by
  have heval : ∀ lam : ℂ, lam ≠ 0 →
      starRingEnd ℂ (f.eval (antipodal lam)) =
        (-starRingEnd ℂ f.c1) * lam⁻¹ + starRingEnd ℂ f.c0 + (-starRingEnd ℂ f.cNeg1) * lam := by
    intro lam _
    simp [SimpleLaurent.eval, antipodal, map_add, map_mul, map_neg, map_inv₀]
    ring
  constructor
  · intro h
    have hzero : ∀ lam : ℂ, lam ≠ 0 →
        (f.cNeg1 + starRingEnd ℂ f.c1) * lam⁻¹ + (f.c0 - starRingEnd ℂ f.c0) +
          (f.c1 + starRingEnd ℂ f.cNeg1) * lam = 0 := by
      intro lam hlam
      have hlam_eq := h lam hlam
      rw [SimpleLaurent.eval, heval lam hlam] at hlam_eq
      calc (f.cNeg1 + starRingEnd ℂ f.c1) * lam⁻¹ + (f.c0 - starRingEnd ℂ f.c0) +
            (f.c1 + starRingEnd ℂ f.cNeg1) * lam
          = (f.cNeg1 * lam⁻¹ + f.c0 + f.c1 * lam) -
            ((-starRingEnd ℂ f.c1) * lam⁻¹ + starRingEnd ℂ f.c0 +
              (-starRingEnd ℂ f.cNeg1) * lam) := by ring
        _ = 0 := sub_eq_zero.mpr hlam_eq
    obtain ⟨_, h0, h1⟩ := laurent_eq_zero hzero
    exact ⟨eq_neg_of_add_eq_zero_left h1, (sub_eq_zero.mp h0).symm⟩
  · rintro ⟨hc1, hc0⟩ lam hlam
    rw [SimpleLaurent.eval, heval lam hlam]
    have hconj_c1 : starRingEnd ℂ f.c1 = -f.cNeg1 := by
      rw [hc1, map_neg]
      simp
    rw [hconj_c1, hc0, hc1]
    ring

private lemma j_conj_traceless (M : Matrix (Fin 2) (Fin 2) ℂ)
    (htr : M 0 0 + M 1 1 = 0) :
    JMat * conjMatrix M * JMatInv = -M.conjTranspose := by
  have h11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [JMat, JMatInv, conjMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, h11]

private lemma sl2_laurent_reality (A : Sl2Laurent)
    (hX : A.X 0 0 + A.X 1 1 = 0)
    (hY : A.Y 0 0 + A.Y 1 1 = 0)
    (hZ : A.Z 0 0 + A.Z 1 1 = 0) :
    (∀ lam : ℂ, lam ≠ 0 →
        JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv = A.eval lam) ↔
      (A.Z = A.X.conjTranspose ∧ A.Y = -A.Y.conjTranspose) := by
  have hform : ∀ lam : ℂ, lam ≠ 0 →
      JMat * conjMatrix (A.eval (antipodal lam)) * JMatInv =
        lam⁻¹ • A.Z.conjTranspose + (-A.Y.conjTranspose) + lam • A.X.conjTranspose := by
    intro lam _
    have hconj_eval : conjMatrix (A.eval (antipodal lam)) =
        (-lam) • conjMatrix A.X + conjMatrix A.Y + (-lam⁻¹) • conjMatrix A.Z := by
      ext i j
      simp [conjMatrix, Sl2Laurent.eval, antipodal]
    rw [hconj_eval]
    have hdist : JMat * ((-lam) • conjMatrix A.X + conjMatrix A.Y + (-lam⁻¹) • conjMatrix A.Z) *
        JMatInv =
        (-lam) • (JMat * conjMatrix A.X * JMatInv) +
        (JMat * conjMatrix A.Y * JMatInv) +
        (-lam⁻¹) • (JMat * conjMatrix A.Z * JMatInv) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hdist, j_conj_traceless A.X hX, j_conj_traceless A.Y hY, j_conj_traceless A.Z hZ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have hentry : ∀ i j : Fin 2,
        A.Z.conjTranspose i j - A.X i j = 0 ∧
        (-A.Y.conjTranspose i j) - A.Y i j = 0 ∧
        A.X.conjTranspose i j - A.Z i j = 0 := by
      intro i j
      refine laurent_eq_zero fun lam hlam => ?_
      have hlam_eq := congrFun (congrFun (h lam hlam) i) j
      rw [hform lam hlam, Sl2Laurent.eval] at hlam_eq
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul] at hlam_eq
      calc (A.Z.conjTranspose i j - A.X i j) * lam⁻¹ + (-A.Y.conjTranspose i j - A.Y i j) +
            (A.X.conjTranspose i j - A.Z i j) * lam
          = (lam⁻¹ * A.Z.conjTranspose i j + -A.Y.conjTranspose i j +
              lam * A.X.conjTranspose i j) -
            (lam⁻¹ * A.X i j + A.Y i j + lam * A.Z i j) := by ring
        _ = 0 := sub_eq_zero.mpr hlam_eq
    constructor
    · ext i j
      exact (sub_eq_zero.mp (hentry i j).2.2).symm
    · ext i j
      exact (sub_eq_zero.mp (hentry i j).2.1).symm
  · rintro ⟨hZeq, hYeq⟩ lam hlam
    rw [hform lam hlam, Sl2Laurent.eval, hZeq, Matrix.conjTranspose_conjTranspose, ← hYeq]

private lemma lam_mul_eval (f : SimpleLaurent) {lam : ℂ} (hlam : lam ≠ 0) :
    lam * f.eval lam = f.cNeg1 + f.c0 * lam + f.c1 * lam ^ 2 := by
  unfold SimpleLaurent.eval
  calc lam * (f.cNeg1 * lam⁻¹ + f.c0 + f.c1 * lam)
      = f.cNeg1 * (lam * lam⁻¹) + f.c0 * lam + f.c1 * lam ^ 2 := by ring
    _ = f.cNeg1 + f.c0 * lam + f.c1 * lam ^ 2 := by rw [mul_inv_cancel₀ hlam, mul_one]

private lemma part4 (α β γ δ B C : SimpleLaurent) (hα : α.cNeg1 ≠ 0)
    (h : ∀ lam : ℂ, lam ≠ 0 →
      (β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (B.eval lam) ^ 2 ∧
      (α.eval lam + β.eval lam) ^ 2 + δ.eval lam * γ.eval lam = (C.eval lam) ^ 2) :
    β.cNeg1 = (C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2) / (2 * α.cNeg1) ∧
    δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 - β.cNeg1 ^ 2 := by
  have h1 : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 - B.cNeg1 ^ 2 = 0 := by
    refine poly4_const_zero
      (c1 := 2 * β.cNeg1 * β.c0 + δ.cNeg1 * γ.c0 + δ.c0 * γ.cNeg1 - 2 * B.cNeg1 * B.c0)
      (c2 := β.c0 ^ 2 + 2 * β.cNeg1 * β.c1 + δ.cNeg1 * γ.c1 + δ.c0 * γ.c0 + δ.c1 * γ.cNeg1 -
        (B.c0 ^ 2 + 2 * B.cNeg1 * B.c1))
      (c3 := 2 * β.c0 * β.c1 + δ.c0 * γ.c1 + δ.c1 * γ.c0 - 2 * B.c0 * B.c1)
      (c4 := β.c1 ^ 2 + δ.c1 * γ.c1 - B.c1 ^ 2) fun lam hlam => ?_
    have heq := (h lam hlam).1
    have hmul : (lam * β.eval lam) ^ 2 + (lam * δ.eval lam) * (lam * γ.eval lam) -
        (lam * B.eval lam) ^ 2 = 0 := by
      calc (lam * β.eval lam) ^ 2 + (lam * δ.eval lam) * (lam * γ.eval lam) -
            (lam * B.eval lam) ^ 2
          = lam ^ 2 * ((β.eval lam) ^ 2 + δ.eval lam * γ.eval lam - (B.eval lam) ^ 2) := by ring
        _ = 0 := by rw [heq, sub_self, mul_zero]
    rw [lam_mul_eval β hlam, lam_mul_eval δ hlam, lam_mul_eval γ hlam, lam_mul_eval B hlam] at hmul
    rw [← hmul]
    ring
  have h2 : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 - C.cNeg1 ^ 2 = 0 := by
    refine poly4_const_zero
      (c1 := 2 * (α.cNeg1 + β.cNeg1) * (α.c0 + β.c0) + δ.cNeg1 * γ.c0 + δ.c0 * γ.cNeg1 -
        2 * C.cNeg1 * C.c0)
      (c2 := (α.c0 + β.c0) ^ 2 + 2 * (α.cNeg1 + β.cNeg1) * (α.c1 + β.c1) +
        δ.cNeg1 * γ.c1 + δ.c0 * γ.c0 + δ.c1 * γ.cNeg1 - (C.c0 ^ 2 + 2 * C.cNeg1 * C.c1))
      (c3 := 2 * (α.c0 + β.c0) * (α.c1 + β.c1) + δ.c0 * γ.c1 + δ.c1 * γ.c0 - 2 * C.c0 * C.c1)
      (c4 := (α.c1 + β.c1) ^ 2 + δ.c1 * γ.c1 - C.c1 ^ 2) fun lam hlam => ?_
    have heq := (h lam hlam).2
    have hmul : (lam * α.eval lam + lam * β.eval lam) ^ 2 +
        (lam * δ.eval lam) * (lam * γ.eval lam) - (lam * C.eval lam) ^ 2 = 0 := by
      calc (lam * α.eval lam + lam * β.eval lam) ^ 2 +
            (lam * δ.eval lam) * (lam * γ.eval lam) - (lam * C.eval lam) ^ 2
          = lam ^ 2 * ((α.eval lam + β.eval lam) ^ 2 + δ.eval lam * γ.eval lam -
              (C.eval lam) ^ 2) := by ring
        _ = 0 := by rw [heq, sub_self, mul_zero]
    rw [lam_mul_eval α hlam, lam_mul_eval β hlam, lam_mul_eval δ hlam,
      lam_mul_eval γ hlam, lam_mul_eval C hlam] at hmul
    rw [← hmul]
    ring
  have h1' : β.cNeg1 ^ 2 + δ.cNeg1 * γ.cNeg1 = B.cNeg1 ^ 2 := sub_eq_zero.mp h1
  have h2' : (α.cNeg1 + β.cNeg1) ^ 2 + δ.cNeg1 * γ.cNeg1 = C.cNeg1 ^ 2 := sub_eq_zero.mp h2
  have hβ : β.cNeg1 = (C.cNeg1 ^ 2 - B.cNeg1 ^ 2 - α.cNeg1 ^ 2) / (2 * α.cNeg1) :=
    ((part1 α.cNeg1 β.cNeg1 γ.cNeg1 δ.cNeg1 B.cNeg1 C.cNeg1).2 hα).mp ⟨h1', h2'⟩ |>.1
  exact ⟨hβ, eq_sub_of_add_eq' h1'⟩

end

end OMA.S_mo_475797.Proof

open OMA.S_mo_475797 in
theorem OMA.solution : type_of% @OMA.S_mo_475797.main :=
  ⟨OMA.S_mo_475797.Proof.part1,
   OMA.S_mo_475797.Proof.part2,
   ⟨OMA.S_mo_475797.Proof.antipodal_involutive,
    OMA.S_mo_475797.Proof.scalar_laurent_reality,
    OMA.S_mo_475797.Proof.sl2_laurent_reality⟩,
   OMA.S_mo_475797.Proof.part4⟩
