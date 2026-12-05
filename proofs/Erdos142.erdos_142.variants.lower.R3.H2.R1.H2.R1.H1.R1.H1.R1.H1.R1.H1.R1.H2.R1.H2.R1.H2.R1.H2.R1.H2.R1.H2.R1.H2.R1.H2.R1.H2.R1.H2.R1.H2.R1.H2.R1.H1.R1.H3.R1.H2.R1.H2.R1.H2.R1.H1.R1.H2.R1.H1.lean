import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/- Fourier lemmas adapted from main, proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H1.R2.H1.lean.
   Licensed under Apache-2.0. -/
namespace ShiftSpectrum
open scoped BigOperators ComplexConjugate
variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

noncomputable def fourierCoeff (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, conj (χ x) * f x

lemma fourierCoeff_eq_inner (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = ⟪(χ : G → ℂ), f⟫ₙ_[ℂ] := by
  simp only [fourierCoeff, RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]

lemma fourierCoeff_char (χ ψ : AddChar G ℂ) :
    fourierCoeff (fun x => ψ x) χ = if χ = ψ then 1 else 0 := by
  rw [fourierCoeff_eq_inner]
  exact AddChar.wInner_cWeight_eq_boole χ ψ

lemma fourierCoeff_mul (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => c * f x) χ = c * fourierCoeff f χ := by
  unfold fourierCoeff
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  ring

lemma fourierCoeff_sum (f : I → G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => ∑ i : I, f i x) χ = ∑ i : I, fourierCoeff (f i) χ := by
  simp only [fourierCoeff, Finset.mul_sum, Finset.expect_sum_comm]

lemma fourierCoeff_eq_repr (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (AddChar.complexBasis G).repr f χ := by
  classical
  let b := AddChar.complexBasis G
  have hsum : (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) = f := by
    funext x
    simpa only [b, Fintype.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddChar.complexBasis_apply] using congrFun (b.sum_repr f) x
  calc
    fourierCoeff f χ =
        fourierCoeff (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) χ :=
      congrArg (fun g => fourierCoeff g χ) hsum.symm
    _ = ∑ ψ : AddChar G ℂ, b.repr f ψ * (if χ = ψ then 1 else 0) := by
      rw [fourierCoeff_sum]
      simp only [fourierCoeff_mul, fourierCoeff_char]
    _ = b.repr f χ := by simp

lemma compactInner_sum_right (f : G → ℂ) (g : I → G → ℂ) :
    ⟪f, (∑ i : I, g i)⟫ₙ_[ℂ] = ∑ i : I, ⟪f, g i⟫ₙ_[ℂ] := by
  simp only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Fintype.sum_apply, Finset.sum_mul, Finset.expect_sum_comm]

lemma fourier_parseval_complex (f : G → ℂ) :
    ⟪f, f⟫ₙ_[ℂ] =
      ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
  classical
  have hs := congrArg (fun g : G → ℂ => ⟪f, g⟫ₙ_[ℂ])
    ((AddChar.complexBasis G).sum_repr f)
  rw [compactInner_sum_right] at hs
  simp only [RCLike.wInner_smul_right, smul_eq_mul,
    AddChar.complexBasis_apply, ← fourierCoeff_eq_repr] at hs
  calc
    ⟪f, f⟫ₙ_[ℂ] = ∑ χ : AddChar G ℂ, fourierCoeff f χ * ⟪f, χ⟫ₙ_[ℂ] := hs.symm
    _ = ∑ χ : AddChar G ℂ, conj (fourierCoeff f χ) * fourierCoeff f χ := by
      apply Finset.sum_congr rfl
      intro χ _
      have hc : ⟪f, (χ : G → ℂ)⟫ₙ_[ℂ] = conj (fourierCoeff f χ) := by
        rw [fourierCoeff_eq_inner, RCLike.conj_wInner_symm]
      rw [hc]
      ring

lemma fourier_parseval (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) =
      𝔼 x : G, Complex.normSq (f x) := by
  have h := congrArg Complex.re (fourier_parseval_complex f)
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_expect, Complex.re_sum, Complex.ofReal_re] using h.symm

lemma fourier_mass_le_one (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ)) ≤ 1 := by
  rw [fourier_parseval]
  have hb (x : G) : Complex.normSq (f x) ≤ 1 := by
    simpa only [Complex.normSq_eq_norm_sq, one_pow] using
      pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun x _ => hb x)

lemma complex_conj_expect (f : G → ℂ) :
    conj (𝔼 x : G, f x) = 𝔼 x : G, conj (f x) := by
  exact map_expect (starRingEnd ℂ) f Finset.univ

lemma character_mul_conj (χ : AddChar G ℂ) (x : G) :
    χ x * conj (χ x) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
    one_pow, Complex.ofReal_one]

lemma fourierCoeff_shift (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + a)) χ = χ a * fourierCoeff f χ := by
  have hp (x : G) : conj (χ x) * f (x + a) =
      χ a * (conj (χ (x + a)) * f (x + a)) := by
    symm
    calc
      χ a * (conj (χ (x + a)) * f (x + a)) =
          (χ a * conj (χ a)) * (conj (χ x) * f (x + a)) := by
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
      _ = conj (χ x) * f (x + a) := by rw [character_mul_conj, one_mul]
  calc
    fourierCoeff (fun x => f (x + a)) χ =
        𝔼 x : G, χ a * (conj (χ (x + a)) * f (x + a)) :=
      Finset.expect_congr rfl (fun x _ => hp x)
    _ = χ a * (𝔼 x : G, conj (χ (x + a)) * f (x + a)) :=
      (Finset.mul_expect _ _ _).symm
    _ = χ a * fourierCoeff f χ := by
      apply congrArg (fun z : ℂ => χ a * z)
      exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => rfl)

noncomputable def complexCorrelation (f g : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * g (x + h)

lemma fourierCoeff_correlation (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (complexCorrelation f g) χ =
      conj (fourierCoeff f χ) * fourierCoeff g χ := by
  calc
    fourierCoeff (complexCorrelation f g) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * g (x + h) := by
      simp only [fourierCoeff, complexCorrelation, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * g (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * fourierCoeff (fun h => g (h + x)) χ := by
      simp only [fourierCoeff, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * fourierCoeff g χ) := by
      simp_rw [fourierCoeff_shift]
    _ = (𝔼 x : G, conj (f x) * χ x) * fourierCoeff g χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (fourierCoeff f χ) * fourierCoeff g χ := by
      apply congrArg (fun z : ℂ => z * fourierCoeff g χ)
      rw [fourierCoeff, complex_conj_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]

lemma largest_coeff (f g : G → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ χ : AddChar G ℂ, (𝔼 h, Complex.normSq (complexCorrelation f g h)) ≤
      Complex.normSq (fourierCoeff f χ) := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ψ : AddChar G ℂ ↦ Complex.normSq (fourierCoeff f ψ)) Finset.univ_nonempty
  refine ⟨χ, ?_⟩
  rw [← fourier_parseval]
  simp_rw [fourierCoeff_correlation, map_mul, Complex.normSq_conj]
  calc
    _ ≤ ∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f χ) *
          Complex.normSq (fourierCoeff g ψ) := Finset.sum_le_sum fun ψ _ ↦
            mul_le_mul_of_nonneg_right (hmax ψ (Finset.mem_univ ψ)) (Complex.normSq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (fourier_mass_le_one g hg)

lemma character_phase {n : ℕ} [NeZero n] (χ : AddChar (ZMod n) ℂ) :
    ∃ θ : ℝ, ∀ x : ZMod n,
      conj (χ x) = Complex.exp ((2 * Real.pi * θ * x.val : ℝ) * Complex.I) := by
  let z := conj (χ 1)
  have hz : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa [z, χ.norm_apply] using Complex.norm_mul_exp_arg_mul_I z
  refine ⟨z.arg / (2 * Real.pi), fun x ↦ ?_⟩
  have hx : x.val • (1 : ZMod n) = x := by simp [nsmul_eq_mul]
  calc
    _ = z ^ x.val := by rw [← map_pow, ← χ.map_nsmul_eq_pow, hx]
    _ = _ := by
      conv_lhs => rw [← hz, ← Complex.exp_nat_mul]
      congr 1
      rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
      push_cast
      ring

end ShiftSpectrum

open scoped BigOperators ComplexConjugate
open ShiftSpectrum

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  intro n y F G S hF hG hS hc
  let d := Real.exp (-y)
  have hd : 0 < d := Real.exp_pos _
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hcard : (S.card : ℝ) ≤ (n : ℕ) := by exact_mod_cast (ZMod.card (n : ℕ)) ▸ S.card_le_univ
  have hd1 : d ≤ 1 := by change d * (n : ℕ) ≤ _ at hS; nlinarith
  obtain ⟨χ, hχ⟩ := largest_coeff F G hG
  have hlow (h) (hh : h ∈ S) : d ^ 2 ≤ Complex.normSq (complexCorrelation F G h) := by
    rw [Complex.normSq_eq_norm_sq]
    apply pow_le_pow_left₀ hd.le
    have he : conj (complexCorrelation F G h) = 𝔼 x, F x * star (G (x+h)) := by
      rw [complexCorrelation, complex_conj_expect]
      simp
    simpa only [← he, Complex.norm_conj] using hc h hh
  have henergy : d ^ 3 ≤ 𝔼 h, Complex.normSq (complexCorrelation F G h) := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, le_div_iff₀ hn]
    calc
      _ = (d * (n : ℕ)) * d ^ 2 := by ring
      _ ≤ (S.card : ℝ) * d ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg d)
      _ = ∑ _h ∈ S, d ^ 2 := by simp
      _ ≤ ∑ h ∈ S, Complex.normSq (complexCorrelation F G h) := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ Complex.normSq_nonneg _
  have hd3 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have hbound : d ^ 3 ≤ ‖fourierCoeff F χ‖ := by
    rw [Complex.normSq_eq_norm_sq] at hχ
    have hsq := henergy.trans hχ
    by_contra! h
    nlinarith [mul_self_lt_mul_self (norm_nonneg _) h, mul_nonneg (by positivity : 0 ≤ d ^ 3) (sub_nonneg.mpr hd3)]
  obtain ⟨θ, hθ⟩ := character_phase χ
  refine ⟨θ, ?_⟩
  have he : Real.exp (-(3*y)) = d ^ 3 := by
    simpa only [d, Nat.cast_ofNat, mul_neg] using Real.exp_nat_mul (-y) 3
  rw [he]
  convert hbound using 1
  congr 1
  apply Finset.expect_congr rfl
  intro x _
  rw [hθ, mul_comm]
