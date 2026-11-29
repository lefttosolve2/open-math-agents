import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2
import Mathlib

/-
Original formalization by the owner's e142 agent. The constants are deliberately
coarse: C₁ = 2^220, K = 12. This proves the registered local quadratic inverse
hypothesis; it does not claim the remaining lower-variant inputs or a new bound.

Mathematical sources (all refereed journal articles):
W. T. Gowers, A new proof of Szemerédi’s theorem (2001),
DOI 10.1007/s00039-001-0332-9.
E. Croot and O. Sisask, A probabilistic technique for finding almost-periods of
convolutions (2010), DOI 10.1007/s00039-010-0101-8.
M.-C. Chang, A polynomial bound in Freiman’s theorem (2002),
DOI 10.1215/S0012-7094-02-11331-3.
T. Sanders, On the Bogolyubov–Ruzsa lemma (2012),
DOI 10.2140/apde.2012.5.627.
B. Green and T. Tao, An equivalence between inverse sumset theorems and inverse
conjectures for the U³ norm (2010), DOI 10.1017/S0305004110000186.
All local proofs were independently written here; no rival proof implementation
was read or copied. Mathlib's existing results are used through their APIs.
-/

-- Own component AP4.GraphDefs
section assembled_AP4_GraphDefs
open scoped BigOperators

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz255 (H : Finset G) (φ : G → AddChar G ℂ)
    (u x : G) : ℂ := by
  classical
  exact if x ∈ H then φ x u else 0

noncomputable def zz307 (H : Finset G) (φ : G → AddChar G ℂ) : ℝ := by
  classical
  exact 𝔼 p : G × G × G,
    if p.2.1 ∈ H ∧ p.2.1 + p.1 ∈ H ∧ p.2.2 ∈ H ∧ p.2.2 + p.1 ∈ H ∧
        φ (p.2.1 + p.1) - φ p.2.1 = φ (p.2.2 + p.1) - φ p.2.2 then 1 else 0

end OMA.AP4Counting
end assembled_AP4_GraphDefs

-- Own component AP4.GraphOrthogonality
section assembled_AP4_GraphOrthogonality
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz72 (φ : G → AddChar G ℂ) (a b d : G) :
    (𝔼 u : G, (φ b u * conj (φ (b + a) u) * conj (φ d u) * φ (d + a) u).re) =
      if φ (b + a) - φ b = φ (d + a) - φ d then 1 else 0 := by
  classical
  let χ := φ (b + a) - φ b
  let ψ := φ (d + a) - φ d
  have hp (u : G) : φ b u * conj (φ (b + a) u) * conj (φ d u) * φ (d + a) u =
      conj (χ u) * ψ u := by
    dsimp [χ, ψ]
    simp [AddChar.sub_apply, AddChar.map_neg_eq_conj] <;> ring
  calc
    _ = (𝔼 u : G, conj (χ u) * ψ u).re := by
      rw [Complex.re_expect]
      apply Finset.expect_congr rfl
      intro u _
      exact congrArg Complex.re (hp u)
    _ = (if χ = ψ then (1 : ℂ) else 0).re := by
      have hc : (𝔼 u : G, conj (χ u) * ψ u) = if χ = ψ then 1 else 0 := by
        simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]
          using AddChar.wInner_cWeight_eq_boole (R := ℂ) χ ψ
      exact congrArg Complex.re hc
    _ = if χ = ψ then (1 : ℝ) else 0 := by split_ifs <;> rfl

lemma zz73 [DecidableEq G]
    (H : Finset G) (φ : G → AddChar G ℂ) (a b d : G) :
    (𝔼 u : G,
      (zz255 H φ u b * conj (zz255 H φ u (b + a)) *
        conj (zz255 H φ u d) * zz255 H φ u (d + a)).re) =
      if b ∈ H ∧ b + a ∈ H ∧ d ∈ H ∧ d + a ∈ H ∧
        φ (b + a) - φ b = φ (d + a) - φ d then 1 else 0 := by
  classical
  by_cases hb : b ∈ H
  · by_cases hba : b + a ∈ H
    · by_cases hd : d ∈ H
      · by_cases hda : d + a ∈ H
        · simpa only [zz255, hb, hba, hd, hda, if_true,
            true_and] using zz72 φ a b d
        · simp [zz255, hda]
      · simp [zz255, hd]
    · simp [zz255, hba]
  · simp [zz255, hb]

end OMA.AP4Counting
end assembled_AP4_GraphOrthogonality

-- Own component AP4.Characters
section assembled_AP4_Characters
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]

noncomputable def zz338 (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  𝔼 x : G, conj (χ x) * f x

lemma zz207 (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 f χ = ⟪(χ : G → ℂ), f⟫ₙ_[ℂ] := by
  simp only [zz338, RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply, mul_comm]

lemma zz273 (χ ψ : AddChar G ℂ) :
    zz338 (fun x => ψ x) χ = if χ = ψ then 1 else 0 := by
  rw [zz207]
  exact AddChar.wInner_cWeight_eq_boole χ ψ

lemma zz291 (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (fun x => c * f x) χ = c * zz338 f χ := by
  unfold zz338
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  ring

lemma zz292 (f : I → G → ℂ) (χ : AddChar G ℂ) :
    zz338 (fun x => ∑ i : I, f i x) χ = ∑ i : I, zz338 (f i) χ := by
  simp only [zz338, Finset.mul_sum, Finset.expect_sum_comm]

lemma zz225 (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 f χ = (AddChar.complexBasis G).repr f χ := by
  classical
  let b := AddChar.complexBasis G
  have hsum : (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) = f := by
    funext x
    simpa only [b, Fintype.sum_apply, Pi.smul_apply, smul_eq_mul,
      AddChar.complexBasis_apply] using congrFun (b.sum_repr f) x
  calc
    zz338 f χ =
        zz338 (fun x => ∑ ψ : AddChar G ℂ, b.repr f ψ * ψ x) χ :=
      congrArg (fun g => zz338 g χ) hsum.symm
    _ = ∑ ψ : AddChar G ℂ, b.repr f ψ * (if χ = ψ then 1 else 0) := by
      rw [zz292]
      simp only [zz291, zz273]
    _ = b.repr f χ := by simp

lemma zz274 (f : G → ℂ) (x : G) :
    (∑ χ : AddChar G ℂ, zz338 f χ * χ x) = f x := by
  classical
  simpa only [zz225, Fintype.sum_apply, Pi.smul_apply,
    smul_eq_mul, AddChar.complexBasis_apply] using
    congrFun ((AddChar.complexBasis G).sum_repr f) x

lemma zz181 (f : G → ℂ) (g : I → G → ℂ) :
    ⟪f, (∑ i : I, g i)⟫ₙ_[ℂ] = ∑ i : I, ⟪f, g i⟫ₙ_[ℂ] := by
  simp only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Fintype.sum_apply, Finset.sum_mul, Finset.expect_sum_comm]

lemma zz133 (f : G → ℂ) :
    ⟪f, f⟫ₙ_[ℂ] =
      ∑ χ : AddChar G ℂ, conj (zz338 f χ) * zz338 f χ := by
  classical
  have hs := congrArg (fun g : G → ℂ => ⟪f, g⟫ₙ_[ℂ])
    ((AddChar.complexBasis G).sum_repr f)
  rw [zz181] at hs
  simp only [RCLike.wInner_smul_right, smul_eq_mul,
    AddChar.complexBasis_apply, ← zz225] at hs
  calc
    ⟪f, f⟫ₙ_[ℂ] = ∑ χ : AddChar G ℂ, zz338 f χ * ⟪f, χ⟫ₙ_[ℂ] := hs.symm
    _ = ∑ χ : AddChar G ℂ, conj (zz338 f χ) * zz338 f χ := by
      apply Finset.sum_congr rfl
      intro χ _
      have hc : ⟪f, (χ : G → ℂ)⟫ₙ_[ℂ] = conj (zz338 f χ) := by
        rw [zz207, RCLike.conj_wInner_symm]
      rw [hc]
      ring

end OMA.AP4Counting
end assembled_AP4_Characters

-- Own component AP4.Parseval
section assembled_AP4_Parseval
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz293 (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ)) =
      𝔼 x : G, Complex.normSq (f x) := by
  have h := congrArg Complex.re (zz133 f)
  simpa only [RCLike.wInner_cWeight_eq_expect, RCLike.inner_apply,
    Complex.mul_conj, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_expect, Complex.re_sum, Complex.ofReal_re] using h.symm

lemma zz240 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ)) ≤ 1 := by
  rw [zz293]
  have hb (x : G) : Complex.normSq (f x) ≤ 1 := by
    simpa only [Complex.normSq_eq_norm_sq, one_pow] using
      pow_le_pow_left₀ (norm_nonneg (f x)) (hf x) 2
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun x _ => hb x)

lemma zz241 (f : G → ℂ) :
    conj (𝔼 x : G, f x) = 𝔼 x : G, conj (f x) := by
  exact map_expect (starRingEnd ℂ) f Finset.univ

end OMA.AP4Counting
end assembled_AP4_Parseval

-- Own component AP4.Autocorrelation
section assembled_AP4_Autocorrelation
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz256 (χ : AddChar G ℂ) (x : G) :
    χ x * conj (χ x) = 1 := by
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply,
    one_pow, Complex.ofReal_one]

lemma zz257 (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    zz338 (fun x => f (x + a)) χ = χ a * zz338 f χ := by
  have hp (x : G) : conj (χ x) * f (x + a) =
      χ a * (conj (χ (x + a)) * f (x + a)) := by
    symm
    calc
      χ a * (conj (χ (x + a)) * f (x + a)) =
          (χ a * conj (χ a)) * (conj (χ x) * f (x + a)) := by
        rw [AddChar.map_add_eq_mul, map_mul]
        ring
      _ = conj (χ x) * f (x + a) := by rw [zz256, one_mul]
  calc
    zz338 (fun x => f (x + a)) χ =
        𝔼 x : G, χ a * (conj (χ (x + a)) * f (x + a)) :=
      Finset.expect_congr rfl (fun x _ => hp x)
    _ = χ a * (𝔼 x : G, conj (χ (x + a)) * f (x + a)) :=
      (Finset.mul_expect _ _ _).symm
    _ = χ a * zz338 f χ := by
      apply congrArg (fun z : ℂ => χ a * z)
      exact Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => rfl)

noncomputable def zz258 (f : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * f (x + h)

lemma zz134 (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (zz258 f) χ =
      conj (zz338 f χ) * zz338 f χ := by
  calc
    zz338 (zz258 f) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * f (x + h) := by
      simp only [zz338, zz258, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * f (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * zz338 (fun h => f (h + x)) χ := by
      simp only [zz338, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * zz338 f χ) := by
      simp_rw [zz257]
    _ = (𝔼 x : G, conj (f x) * χ x) * zz338 f χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (zz338 f χ) * zz338 f χ := by
      apply congrArg (fun z : ℂ => z * zz338 f χ)
      rw [zz338, zz241]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]

lemma zz26 (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (zz258 f) χ = (Complex.normSq (zz338 f χ) : ℂ) := by
  rw [zz134, Complex.normSq_eq_conj_mul_self]

lemma zz114 (f : G → ℂ) :
    (𝔼 h : G, Complex.normSq (zz258 f h)) =
      ∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ) ^ 2 := by
  rw [← zz293]
  apply Finset.sum_congr rfl
  intro χ _
  rw [zz26, Complex.normSq_ofReal, pow_two]

end OMA.AP4Counting
end assembled_AP4_Autocorrelation

-- Own component AP4.ComplexCS
section assembled_AP4_ComplexCS
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I]

lemma zz294 {J : Type*} [Fintype J] (f : I → J → ℝ) :
    (𝔼 p : I × J, f p.1 p.2) = 𝔼 i : I, 𝔼 j : J, f i j := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset I) (Finset.univ : Finset J)
      (fun p : I × J => f p.1 p.2)

lemma zz182 (f : I → ℂ) :
    ‖𝔼 i : I, f i‖ ≤ 𝔼 i : I, ‖f i‖ := by
  have hn : ‖(Fintype.card I : ℂ)‖ = (Fintype.card I : ℝ) := by simp
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div, hn]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

lemma zz226 [Nonempty I] (w g : I → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ‖𝔼 i : I, w i * g i‖ ^ 2 ≤ 𝔼 i : I, ‖g i‖ ^ 2 := by
  have hb : ‖𝔼 i : I, w i * g i‖ ≤ 𝔼 i : I, ‖g i‖ := by
    calc
      _ ≤ 𝔼 i : I, ‖w i * g i‖ := zz182 _
      _ ≤ 𝔼 i : I, ‖g i‖ := by
        apply Finset.expect_le_expect
        intro i _
        rw [norm_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (hw i) (norm_nonneg (g i))
  have hcs : (𝔼 i : I, ‖g i‖) ^ 2 ≤ 𝔼 i : I, ‖g i‖ ^ 2 := by
    simpa only [one_mul, one_pow, Fintype.expect_const] using
      Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
        (fun i => ‖g i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans hcs

lemma zz259 [Nonempty I] (f : I → ℝ) :
    (𝔼 i : I, f i) ^ 2 ≤ 𝔼 i : I, f i ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_const] using
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ)) f

lemma zz208 (f : I → ℂ) :
    Complex.normSq (𝔼 i : I, f i) =
      𝔼 i : I, 𝔼 j : I, (conj (f i) * f j).re := by
  have h : (Complex.normSq (𝔼 i : I, f i) : ℂ) =
      𝔼 i : I, 𝔼 j : I, conj (f i) * f j := by
    have hc : conj (𝔼 i : I, f i) = 𝔼 i : I, conj (f i) :=
      map_expect (starRingEnd ℂ) f Finset.univ
    rw [Complex.normSq_eq_conj_mul_self, hc, Fintype.expect_mul_expect]
  have hr := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.re_expect] using hr

end OMA.AP4Counting
end assembled_AP4_ComplexCS

-- Own component AP4.MomentExpansion
section assembled_AP4_MomentExpansion
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz27 (g : G → ℂ) :
    (∑ χ : AddChar G ℂ, Complex.normSq (zz338 g χ) ^ 2) =
      𝔼 a : G, 𝔼 b : G, 𝔼 d : G, (g b * conj (g (b + a)) * conj (g d) * g (d + a)).re := by
  rw [← zz114]
  unfold zz258
  simp_rw [zz208]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  apply Finset.expect_congr rfl
  intro d _
  simp [map_mul, mul_assoc]

end OMA.AP4Counting
end assembled_AP4_MomentExpansion

-- Own component AP4.GraphSpectrum
section assembled_AP4_GraphSpectrum
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem zz156 (H : Finset G) (φ : G → AddChar G ℂ) :
    (𝔼 u : G,
      ∑ χ : AddChar G ℂ, Complex.normSq (zz338 (zz255 H φ u) χ) ^ 2) =
      zz307 H φ := by
  classical
  simp_rw [zz27]
  rw [Finset.expect_comm]
  have he : ∀ a : G,
      (𝔼 u : G, 𝔼 b : G, 𝔼 d : G,
        (zz255 H φ u b * conj (zz255 H φ u (b + a)) *
          conj (zz255 H φ u d) * zz255 H φ u (d + a)).re) =
      𝔼 b : G, 𝔼 d : G, 𝔼 u : G,
        (zz255 H φ u b * conj (zz255 H φ u (b + a)) *
          conj (zz255 H φ u d) * zz255 H φ u (d + a)).re := by
    intro a
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro b _
    exact Finset.expect_comm _ _ _
  simp_rw [he, zz73]
  unfold zz307
  simp only [← Finset.univ_product_univ, Finset.expect_product]

end OMA.AP4Counting
end assembled_AP4_GraphSpectrum

-- Own component AP4.CrossCorrelation
section assembled_AP4_CrossCorrelation
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz157 (f g : G → ℂ) (h : G) : ℂ :=
  𝔼 x : G, conj (f x) * g (x + h)

lemma zz46 (f g : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (zz157 f g) χ =
      conj (zz338 f χ) * zz338 g χ := by
  calc
    zz338 (zz157 f g) χ =
        𝔼 h : G, 𝔼 x : G, conj (χ h) * conj (f x) * g (x + h) := by
      simp only [zz338, zz157, Finset.mul_expect, mul_assoc]
    _ = 𝔼 x : G, 𝔼 h : G, conj (f x) * (conj (χ h) * g (h + x)) := by
      rw [Finset.expect_comm]
      apply Finset.expect_congr rfl
      intro x _
      apply Finset.expect_congr rfl
      intro h _
      rw [add_comm h x]
      ring
    _ = 𝔼 x : G, conj (f x) * zz338 (fun h => g (h + x)) χ := by
      simp only [zz338, Finset.mul_expect]
    _ = 𝔼 x : G, conj (f x) * (χ x * zz338 g χ) := by
      simp_rw [zz257]
    _ = (𝔼 x : G, conj (f x) * χ x) * zz338 g χ := by
      rw [Finset.expect_mul]
      apply Finset.expect_congr rfl
      intro x _
      ring
    _ = conj (zz338 f χ) * zz338 g χ := by
      apply congrArg (fun z : ℂ => z * zz338 g χ)
      rw [zz338, zz241]
      apply Finset.expect_congr rfl
      intro x _
      simp [mul_comm]

lemma zz28 (f g : G → ℂ) :
    (𝔼 h : G, Complex.normSq (zz157 f g h)) =
      ∑ χ : AddChar G ℂ,
        Complex.normSq (zz338 f χ) * Complex.normSq (zz338 g χ) := by
  rw [← zz293]
  apply Finset.sum_congr rfl
  intro χ _
  rw [zz46, Complex.normSq_mul, Complex.normSq_conj]

lemma zz95 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ) ^ 2) ≤ 1 := by
  have hmass := zz240 f hf
  have hsingle (χ : AddChar G ℂ) : Complex.normSq (zz338 f χ) ≤ 1 := by
    exact (Finset.single_le_sum (fun ψ _ => Complex.normSq_nonneg (zz338 f ψ))
      (Finset.mem_univ χ)).trans hmass
  calc
    _ ≤ ∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ) := by
      apply Finset.sum_le_sum
      intro χ _
      rw [pow_two]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (hsingle χ) (Complex.normSq_nonneg _)
    _ ≤ 1 := hmass

theorem zz47 (f g : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 h : G, Complex.normSq (zz157 f g h)) ^ 2 ≤
      ∑ χ : AddChar G ℂ, Complex.normSq (zz338 g χ) ^ 2 := by
  rw [zz28]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun χ : AddChar G ℂ => Complex.normSq (zz338 f χ))
    (fun χ : AddChar G ℂ => Complex.normSq (zz338 g χ))
  have hn : 0 ≤ ∑ χ : AddChar G ℂ, Complex.normSq (zz338 g χ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (∑ χ : AddChar G ℂ, Complex.normSq (zz338 f χ) ^ 2) *
        (∑ χ : AddChar G ℂ, Complex.normSq (zz338 g χ) ^ 2) := hcs
    _ ≤ 1 * (∑ χ : AddChar G ℂ, Complex.normSq (zz338 g χ) ^ 2) :=
      mul_le_mul_of_nonneg_right (zz95 f hf) hn
    _ = _ := one_mul _

end OMA.AP4Counting
end assembled_AP4_CrossCorrelation

-- Own component AP4.Signal
section assembled_AP4_Signal
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz318 (f : K → ℝ) (u x : K) : ℂ :=
  ((f x * f (x - u) : ℝ) : ℂ)

lemma zz242 (f : K → ℝ) (u x : K) :
    conj (zz318 f u x) = zz318 f u x := by
  simp only [zz318, Complex.conj_ofReal]

lemma zz183 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) (u x : K) :
    ‖zz318 f u x‖ ≤ 1 := by
  rw [zz318, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  simpa only [one_mul] using
    mul_le_mul (hf x) (hf (x - u)) (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)

noncomputable def zz295 (f : K → ℝ) (H : Finset K)
    (φ : K → AddChar K ℂ) : ℝ := by
  classical
  exact 𝔼 h : K,
    if h ∈ H then Complex.normSq
      (zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) (φ h)) else 0

lemma zz158 (f : K → ℝ) (H : Finset K) (φ : K → AddChar K ℂ) :
    0 ≤ zz295 f H φ := by
  classical
  unfold zz295
  apply Finset.expect_nonneg
  intro h _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

lemma zz22 (f : K → ℝ) (h : K) (χ : AddChar K ℂ) :
    Complex.normSq (zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) χ) =
      𝔼 x : K, 𝔼 y : K,
        (((f x : ℂ) * f (x + h) * f y * f (y + h)) * χ (x - y)).re := by
  unfold zz338
  rw [zz208]
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro y _
  apply congrArg Complex.re
  rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  simp [map_mul] <;> ring

lemma zz96 (f : K → ℝ) (H : Finset K) (φ : K → AddChar K ℂ) :
    zz295 f H φ =
      (𝔼 u : K, 𝔼 s : K, zz318 f u s *
        (𝔼 h : K, zz318 f u (s + h) * zz255 H φ u h)).re := by
  classical
  let F : K → K → K → ℂ := fun h x y =>
    if h ∈ H then ((f x : ℂ) * f (x + h) * f y * f (y + h)) * φ h (x - y) else 0
  have hfirst : zz295 f H φ = (𝔼 h : K, 𝔼 x : K, 𝔼 y : K, F h x y).re := by
    simp_rw [Complex.re_expect]
    unfold zz295
    apply Finset.expect_congr rfl
    intro h _
    by_cases hh : h ∈ H
    · simpa only [F, if_pos hh] using zz22 f h (φ h)
    · simp [F, hh]
  let e : K × K × K ≃ K × K × K :=
    { toFun := fun p => (p.2.1 - p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.2.1 - p.1)
      left_inv := by
        rintro ⟨h, x, y⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            ring
      right_inv := by
        rintro ⟨u, s, h⟩
        apply Prod.ext
        · dsimp
          ring
        · rfl }
  have hp : (𝔼 p : K × K × K, F p.1 p.2.1 p.2.2) =
      𝔼 p : K × K × K, zz318 f p.1 p.2.1 *
        (zz318 f p.1 (p.2.1 + p.2.2) * zz255 H φ p.1 p.2.2) := by
    refine Fintype.expect_equiv e _ _ ?_
    rintro ⟨h, x, y⟩
    dsimp [e]
    by_cases hh : h ∈ H
    · simp only [F, zz255, if_pos hh, zz318,
        show x - (x - y) = y by ring, show x + h - (x - y) = y + h by ring,
        Complex.ofReal_mul]
      ring
    · simp [F, zz255, hh]
  have hchange : (𝔼 h : K, 𝔼 x : K, 𝔼 y : K, F h x y) =
      𝔼 u : K, 𝔼 s : K, 𝔼 h : K, zz318 f u s *
        (zz318 f u (s + h) * zz255 H φ u h) := by
    simpa only [← Finset.univ_product_univ, Finset.expect_product] using hp
  calc
    zz295 f H φ = (𝔼 h : K, 𝔼 x : K, 𝔼 y : K, F h x y).re := hfirst
    _ = (𝔼 u : K, 𝔼 s : K, 𝔼 h : K, zz318 f u s *
        (zz318 f u (s + h) * zz255 H φ u h)).re :=
      congrArg Complex.re hchange
    _ = _ := by simp only [Finset.mul_expect]

lemma zz29 (f : K → ℝ) (u s : K) (g : K → ℂ) :
    (𝔼 h : K, zz318 f u (s + h) * g h) =
      zz157 (zz318 f u) g (-s) := by
  unfold zz157
  refine Fintype.expect_equiv (Equiv.addLeft s) _ _ ?_
  intro h
  change zz318 f u (s + h) * g h =
    conj (zz318 f u (s + h)) * g (s + h + -s)
  rw [zz242, show s + h + -s = h by ring]

lemma zz48 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (H : Finset K) (φ : K → AddChar K ℂ) :
    zz295 f H φ ^ 2 ≤
      𝔼 u : K, 𝔼 s : K,
        Complex.normSq (zz157 (zz318 f u)
          (zz255 H φ u) s) := by
  let W : K × K → ℂ := fun p => zz318 f p.1 p.2
  let Q : K × K → ℂ := fun p =>
    𝔼 h : K, zz318 f p.1 (p.2 + h) * zz255 H φ p.1 h
  have he : zz295 f H φ = (𝔼 p : K × K, W p * Q p).re := by
    simpa only [← Finset.univ_product_univ, Finset.expect_product, W, Q]
      using zz96 f H φ
  have hn : zz295 f H φ ≤ ‖𝔼 p : K × K, W p * Q p‖ := by
    rw [he]
    exact Complex.re_le_norm _
  calc
    zz295 f H φ ^ 2 ≤ ‖𝔼 p : K × K, W p * Q p‖ ^ 2 :=
      pow_le_pow_left₀ (zz158 f H φ) hn 2
    _ ≤ 𝔼 p : K × K, ‖Q p‖ ^ 2 :=
      zz226 W Q (fun p => zz183 f hf p.1 p.2)
    _ = 𝔼 u : K, 𝔼 s : K,
        Complex.normSq (zz157 (zz318 f u)
          (zz255 H φ u) (-s)) := by
      simp only [← Finset.univ_product_univ, Finset.expect_product]
      apply Finset.expect_congr rfl
      intro u _
      apply Finset.expect_congr rfl
      intro s _
      change ‖𝔼 h : K, zz318 f u (s + h) * zz255 H φ u h‖ ^ 2 = _
      rw [zz29, Complex.normSq_eq_norm_sq]
    _ = _ := by
      apply Finset.expect_congr rfl
      intro u _
      exact Fintype.expect_equiv (Equiv.neg K) _ _ (fun s => rfl)

theorem zz3 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (H : Finset K) (φ : K → AddChar K ℂ) :
    zz295 f H φ ^ 4 ≤ zz307 H φ := by
  let Q : K → ℝ := fun u =>
    𝔼 s : K, Complex.normSq (zz157 (zz318 f u)
      (zz255 H φ u) s)
  have hb : zz295 f H φ ^ 2 ≤ 𝔼 u : K, Q u :=
    zz48 f hf H φ
  calc
    zz295 f H φ ^ 4 = (zz295 f H φ ^ 2) ^ 2 := by ring
    _ ≤ (𝔼 u : K, Q u) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hb 2
    _ ≤ 𝔼 u : K, Q u ^ 2 := zz259 Q
    _ ≤ 𝔼 u : K,
        ∑ χ : AddChar K ℂ, Complex.normSq (zz338 (zz255 H φ u) χ) ^ 2 := by
      apply Finset.expect_le_expect
      intro u _
      exact zz47 (zz318 f u) (zz255 H φ u)
        (fun x => zz183 f hf u x)
    _ = zz307 H φ := zz156 H φ

theorem zz60 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (H : Finset K) (φ : K → AddChar K ℂ) (α : ℝ) (hα : 0 ≤ α)
    (hs : α ≤ zz295 f H φ) :
    α ^ 4 ≤ zz307 H φ :=
  (pow_le_pow_left₀ hα hs 4).trans (zz3 f hf H φ)

end OMA.AP4Counting
end assembled_AP4_Signal

-- Own component AP4.Counting
section assembled_AP4_Counting
   
                                                                          
                                                                         
                                                                       
                                           
  

open scoped BigOperators

namespace OMA.AP4Counting

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

lemma zz345 (f : X → Y → ℝ) :
    (𝔼 p : X × Y, f p.1 p.2) = 𝔼 x : X, 𝔼 y : Y, f x y := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (Finset.univ : Finset X) (Finset.univ : Finset Y)
      (fun p : X × Y => f p.1 p.2)

lemma zz346 (f : X → ℝ) :
    (𝔼 x : X, f x) ^ 2 = 𝔼 p : X × X, f p.1 * f p.2 := by
  calc
    (𝔼 x : X, f x) ^ 2 = 𝔼 x : X, 𝔼 y : X, f x * f y := by
      rw [pow_two, Fintype.expect_mul_expect]
    _ = 𝔼 p : X × X, f p.1 * f p.2 := (zz345 (fun x y => f x * f y)).symm

end OMA.AP4Counting
end assembled_AP4_Counting

-- Own component AP4.Box
section assembled_AP4_Box
open scoped BigOperators

namespace OMA.AP4Counting

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

noncomputable def zz355 (d : X → Y → Z → ℝ) : ℝ :=
  𝔼 t : (X × X) × (Y × Y),
    (𝔼 z : Z, d t.1.1 t.2.1 z * d t.1.2 t.2.1 z *
      d t.1.1 t.2.2 z * d t.1.2 t.2.2 z) ^ 2

lemma zz347 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  simpa using mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)

end OMA.AP4Counting
end assembled_AP4_Box

-- Own component AP4.Cyclic
section assembled_AP4_Cyclic
open scoped BigOperators

namespace OMA.AP4Counting

variable {R : Type*} [CommRing R] [Fintype R]

end OMA.AP4Counting
end assembled_AP4_Cyclic

-- Own component AP4.Invariance
section assembled_AP4_Invariance
open scoped BigOperators

namespace OMA.AP4Counting

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

variable {K : Type*} [Field K] [Fintype K]

                                                                                   
noncomputable def zz348 (f : K → ℝ) : ℝ :=
  zz355 (fun x y z => f (x + y + z))

end OMA.AP4Counting
end assembled_AP4_Invariance

-- Own component AP4.AllSlots
section assembled_AP4_AllSlots
open scoped BigOperators

namespace OMA.AP4Counting

variable {R : Type*} [CommRing R] [Fintype R]

variable {K : Type*} [Field K] [Fintype K]

end OMA.AP4Counting
end assembled_AP4_AllSlots

-- Own component AP4.StandardCube
section assembled_AP4_StandardCube
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz329 (f : K → ℝ) : ℝ :=
  𝔼 p : K × K × K × K,
    f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2.1) *
      f (p.1 + p.2.1 + p.2.2.1) * f (p.1 + p.2.2.2) *
      f (p.1 + p.2.1 + p.2.2.2) * f (p.1 + p.2.2.1 + p.2.2.2) *
      f (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)

lemma zz61 (f : K → ℝ) : zz348 f = zz329 f := by
  let e : ((K × K) × (K × K)) × (K × K) ≃ (K × K) × (K × K × K × K) :=
    { toFun := fun p =>
        ((p.1.1.1, p.1.2.1),
          (p.1.1.1 + p.1.2.1 + p.2.1, p.1.1.2 - p.1.1.1,
            p.1.2.2 - p.1.2.1, p.2.2 - p.2.1))
      invFun := fun p =>
        (((p.1.1, p.1.1 + p.2.2.1), (p.1.2, p.1.2 + p.2.2.2.1)),
          (p.2.1 - p.1.1 - p.1.2, p.2.1 - p.1.1 - p.1.2 + p.2.2.2.2))
      left_inv := by
        rintro ⟨⟨⟨x, x'⟩, ⟨y, y'⟩⟩, ⟨z, z'⟩⟩
        apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext <;> dsimp <;> ring
          · apply Prod.ext <;> dsimp <;> ring
        · apply Prod.ext <;> dsimp <;> ring
      right_inv := by
        rintro ⟨⟨x, y⟩, ⟨q, h₁, h₂, h₃⟩⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · dsimp
            ring
          · apply Prod.ext
            · dsimp
              ring
            · apply Prod.ext <;> dsimp <;> ring }
  have hm : (𝔼 _p : K × K, zz329 f) = zz329 f := Fintype.expect_const _
  rw [← hm]
  unfold zz348 zz355 zz329
  simp_rw [zz346]
  rw [← zz345, ← zz345]
  refine Fintype.expect_equiv e _ _ ?_
  rintro ⟨⟨⟨x, x'⟩, ⟨y, y'⟩⟩, ⟨z, z'⟩⟩
  dsimp [e]
  rw [show x + y + z + (x' - x) + (y' - y) + (z' - z) = x' + y' + z' by ring,
    show x + y + z + (x' - x) + (y' - y) = x' + y' + z by ring,
    show x + y + z + (x' - x) + (z' - z) = x' + y + z' by ring,
    show x + y + z + (y' - y) + (z' - z) = x + y' + z' by ring,
    show x + y + z + (x' - x) = x' + y + z by ring,
    show x + y + z + (y' - y) = x + y' + z by ring,
    show x + y + z + (z' - z) = x + y + z' by ring]
  ring

end OMA.AP4Counting
end assembled_AP4_StandardCube

-- Own component AP4.Defect
section assembled_AP4_Defect
open scoped BigOperators

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I] [Nonempty I]

variable {K : Type*} [Field K] [Fintype K]

end OMA.AP4Counting
end assembled_AP4_Defect

-- Own component AP4.Indicator
section assembled_AP4_Indicator
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz363 (S : Finset K) (x : K) : ℝ := by
  classical
  exact if x ∈ S then 1 else 0

noncomputable def zz365 (S : Finset K) : ℝ := 𝔼 x : K, zz363 S x

lemma zz296 (S : Finset K) (x : K) :
    0 ≤ zz363 S x ∧ zz363 S x ≤ 1 := by
  classical
  by_cases hx : x ∈ S <;> simp [zz363, hx]

lemma zz319 (S : Finset K) : 0 ≤ zz365 S ∧ zz365 S ≤ 1 := by
  unfold zz365
  constructor
  · exact Finset.expect_nonneg (fun x _ => (zz296 S x).1)
  · simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun x _ => (zz296 S x).2)

end OMA.AP4Counting
end assembled_AP4_Indicator

-- Own component AP4.Uniformity
section assembled_AP4_Uniformity
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

end OMA.AP4Counting
end assembled_AP4_Uniformity

-- Own component AP4.Derivative
section assembled_AP4_Derivative
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz356 (f : K → ℝ) (h x : K) : ℝ := f x * f (x + h)

noncomputable def zz308 (f : K → ℝ) : ℝ :=
  𝔼 p : K × K × K,
    f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2) * f (p.1 + p.2.1 + p.2.2)

lemma zz40 (f : K → ℝ) :
    zz308 f = 𝔼 h : K, (𝔼 x : K, f x * f (x + h)) ^ 2 := by
  let e : K × K × K ≃ K × (K × K) :=
    { toFun := fun p => (p.2.1, (p.1, p.1 + p.2.2))
      invFun := fun p => (p.2.1, p.1, p.2.2 - p.2.1)
      left_inv := by
        rintro ⟨x, a, b⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            ring
      right_inv := by
        rintro ⟨a, ⟨x, y⟩⟩
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · dsimp
            ring }
  unfold zz308
  simp_rw [zz346]
  rw [← zz345]
  refine Fintype.expect_equiv e _ _ ?_
  rintro ⟨x, a, b⟩
  dsimp [e]
  rw [show x + b + a = x + a + b by ring]
  ring

lemma zz260 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) (h : K) :
    ∀ x, |zz356 f h x| ≤ 1 := fun x => zz347 (hf x) (hf (x + h))

lemma zz184 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    zz308 f ≤ 1 := by
  unfold zz308
  have hp (p : K × K × K) :
      f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2) * f (p.1 + p.2.1 + p.2.2) ≤ 1 :=
    (le_abs_self _).trans
      (zz347 (zz347 (zz347 (hf _) (hf _)) (hf _)) (hf _))
  simpa only [Fintype.expect_const] using
    Finset.expect_le_expect (s := Finset.univ) (fun p _ => hp p)

lemma zz115 (f : K → ℝ) :
    zz348 f = 𝔼 h : K, zz308 (zz356 f h) := by
  let e : K × K × K × K ≃ K × (K × K × K) :=
    { toFun := fun p => (p.2.2.2, (p.1, p.2.1, p.2.2.1))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2, p.1)
      left_inv := by rintro ⟨x, a, b, h⟩; rfl
      right_inv := by rintro ⟨h, ⟨x, a, b⟩⟩; rfl }
  rw [zz61]
  unfold zz329 zz308 zz356
  rw [← zz345]
  refine Fintype.expect_equiv e _ _ ?_
  rintro ⟨x, a, b, h⟩
  dsimp [e]
  ring

end OMA.AP4Counting
end assembled_AP4_Derivative

-- Own component AP4.Density
section assembled_AP4_Density
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz309 (S : Finset K) : zz365 S = (S.card : ℝ) / (Fintype.card K : ℝ) := by
  classical
  have hsum : (∑ x : K, zz363 S x) = (S.card : ℝ) := by
    calc
      (∑ x : K, zz363 S x) = ∑ x ∈ S, zz363 S x := by
        symm
        apply Finset.sum_subset (Finset.subset_univ S)
        intro x _ hx
        simp [zz363, hx]
      _ = ∑ _x ∈ S, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [zz363, hx]
      _ = (S.card : ℝ) := by simp
  rw [zz365, Fintype.expect_eq_sum_div_card, hsum]

end OMA.AP4Counting
end assembled_AP4_Density

-- Own component AP4.ManyDerivatives
section assembled_AP4_ManyDerivatives
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz261 (f : K → ℝ) (α : ℝ) : Finset K := by
  classical
  exact Finset.univ.filter (fun h => α / 2 ≤ zz308 (zz356 f h))

lemma zz185 (f : K → ℝ) (α : ℝ) (h : K) :
    h ∈ zz261 f α ↔ α / 2 ≤ zz308 (zz356 f h) := by
  classical
  simp [zz261]

theorem zz186 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ zz348 f) :
    α / 2 ≤ zz365 (zz261 f α) := by
  classical
  have hp (h : K) : zz308 (zz356 f h) ≤
      α / 2 + zz363 (zz261 f α) h := by
    by_cases hh : α / 2 ≤ zz308 (zz356 f h)
    · have hm := (zz185 f α h).2 hh
      simp only [zz363, if_pos hm]
      have hb := zz184 (zz356 f h) (zz260 f hf h)
      linarith
    · have hm : h ∉ zz261 f α := by
        simpa only [zz185] using hh
      simp only [zz363, if_neg hm, add_zero]
      exact (lt_of_not_ge hh).le
  have hav := Finset.expect_le_expect (s := Finset.univ) (fun h _ => hp h)
  rw [Finset.expect_add_distrib, Fintype.expect_const,
    ← zz115] at hav
  change zz348 f ≤ α / 2 + zz365 (zz261 f α) at hav
  linarith

end OMA.AP4Counting
end assembled_AP4_ManyDerivatives

-- Own component AP4.SpectralInverse
section assembled_AP4_SpectralInverse
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem zz116 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (α : ℝ)
    (hE : α ≤ 𝔼 h : G, Complex.normSq (zz258 f h)) :
    ∃ χ : AddChar G ℂ, α ≤ Complex.normSq (zz338 f χ) := by
  classical
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun ψ : AddChar G ℂ => Complex.normSq (zz338 f ψ)) Finset.univ_nonempty
  have hmass := zz240 f hf
  have hb : (∑ ψ : AddChar G ℂ, Complex.normSq (zz338 f ψ) ^ 2) ≤
      Complex.normSq (zz338 f χ) := by
    calc
      _ ≤ ∑ ψ : AddChar G ℂ,
          Complex.normSq (zz338 f χ) * Complex.normSq (zz338 f ψ) := by
        apply Finset.sum_le_sum
        intro ψ hψ
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hmax ψ hψ) (Complex.normSq_nonneg _)
      _ = Complex.normSq (zz338 f χ) *
          (∑ ψ : AddChar G ℂ, Complex.normSq (zz338 f ψ)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ Complex.normSq (zz338 f χ) * 1 :=
        mul_le_mul_of_nonneg_left hmass (Complex.normSq_nonneg _)
      _ = _ := mul_one _
  rw [zz114] at hE
  exact ⟨χ, hE.trans hb⟩

lemma zz117 (f : G → ℝ) (h : G) :
    zz258 (fun x => (f x : ℂ)) h =
      ((𝔼 x : G, f x * f (x + h)) : ℝ) := by
  unfold zz258
  rw [Complex.ofReal_expect]
  apply Finset.expect_congr rfl
  intro x _
  simp only [Complex.conj_ofReal, Complex.ofReal_mul]

variable {K : Type*} [Field K] [Fintype K]

lemma zz97 (f : K → ℝ) :
    zz308 f =
      ∑ χ : AddChar K ℂ, Complex.normSq (zz338 (fun x => (f x : ℂ)) χ) ^ 2 := by
  calc
    zz308 f = 𝔼 h : K, (𝔼 x : K, f x * f (x + h)) ^ 2 :=
      zz40 f
    _ = 𝔼 h : K, Complex.normSq (zz258 (fun x => (f x : ℂ)) h) := by
      apply Finset.expect_congr rfl
      intro h _
      rw [zz117, Complex.normSq_ofReal, pow_two]
    _ = _ := zz114 _

theorem zz275 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1) (α : ℝ)
    (hE : α ≤ zz308 f) :
    ∃ χ : AddChar K ℂ, α ≤ Complex.normSq (zz338 (fun x => (f x : ℂ)) χ) := by
  have hc : ∀ x : K, ‖(f x : ℂ)‖ ≤ 1 := by
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hf x
  apply zz116 _ hc α
  rw [zz114, ← zz97]
  exact hE

theorem zz159 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ zz348 f) :
    ∃ H : Finset K, α / 2 ≤ zz365 H ∧
      ∀ h ∈ H, ∃ χ : AddChar K ℂ,
        α / 2 ≤ Complex.normSq (zz338 (fun x => (zz356 f h x : ℂ)) χ) := by
  refine ⟨zz261 f α, zz186 f hf α hα hE, ?_⟩
  intro h hh
  exact zz275 (zz356 f h) (zz260 f hf h) (α / 2)
    ((zz185 f α h).1 hh)

end OMA.AP4Counting
end assembled_AP4_SpectralInverse

-- Own component AP4.FrequencyGraph
section assembled_AP4_FrequencyGraph
open scoped BigOperators ComplexConjugate

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

theorem zz74 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (α : ℝ) (hα : 0 ≤ α) (hE : α ≤ zz348 f) :
    ∃ (H : Finset K) (φ : K → AddChar K ℂ), α / 2 ≤ zz365 H ∧
      (∀ h ∈ H, α / 2 ≤ Complex.normSq
        (zz338 (fun x => (zz356 f h x : ℂ)) (φ h))) ∧
      (α / 2) ^ 8 ≤ zz307 H φ := by
  classical
  obtain ⟨H, hH, hc⟩ := zz159 f hf α hα hE
  have hex (h : K) : ∃ χ : AddChar K ℂ,
      h ∈ H → α / 2 ≤ Complex.normSq
        (zz338 (fun x => (zz356 f h x : ℂ)) χ) := by
    by_cases hh : h ∈ H
    · obtain ⟨χ, hχ⟩ := hc h hh
      exact ⟨χ, fun _ => hχ⟩
    · exact ⟨0, fun hmem => False.elim (hh hmem)⟩
  choose φ hφ using hex
  have hs : (α / 2) * zz365 H ≤ zz295 f H φ := by
    unfold zz365 zz295
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro h _
    by_cases hh : h ∈ H
    · simpa only [zz363, if_pos hh, mul_one, zz356] using hφ h hh
    · simp [zz363, hh]
  have hsquare : (α / 2) ^ 2 ≤ zz295 f H φ := by
    calc
      (α / 2) ^ 2 = (α / 2) * (α / 2) := pow_two _
      _ ≤ (α / 2) * zz365 H := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ zz295 f H φ := hs
  have hg : (α / 2) ^ 8 ≤ zz307 H φ := by
    calc
      (α / 2) ^ 8 = ((α / 2) ^ 2) ^ 4 := by ring
      _ ≤ zz307 H φ :=
        zz60 f hf H φ ((α / 2) ^ 2) (sq_nonneg _) hsquare
  exact ⟨H, φ, hH, hφ, hg⟩

end OMA.AP4Counting
end assembled_AP4_FrequencyGraph

-- Own component AP4.GraphCount
section assembled_AP4_GraphCount
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz320 (H : Finset G) (φ : G → AddChar G ℂ) :
    Finset (G × AddChar G ℂ) := by
  classical
  exact H.image (fun x => (x, φ x))

lemma zz243 (H : Finset G) (φ : G → AddChar G ℂ) :
    (zz320 H φ).card = H.card := by
  classical
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

noncomputable def zz310 (H : Finset G) (φ : G → AddChar G ℂ) :
    Finset (G × G × G) := by
  classical
  exact Finset.univ.filter (fun p =>
    p.2.1 ∈ H ∧ p.2.1 + p.1 ∈ H ∧ p.2.2 ∈ H ∧ p.2.2 + p.1 ∈ H ∧
      φ (p.2.1 + p.1) - φ p.2.1 = φ (p.2.2 + p.1) - φ p.2.2)

lemma zz135 (H : Finset G) (φ : G → AddChar G ℂ) :
    zz307 H φ =
      ((zz310 H φ).card : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  classical
  unfold zz307 zz310
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  congr 1
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

lemma zz15
    (H : Finset G) (φ : G → AddChar G ℂ) :
    (zz310 H φ).card =
      Finset.addEnergy (zz320 H φ) (zz320 H φ) := by
  classical
  unfold Finset.addEnergy
  refine Finset.card_bij
    (fun p _ =>
      (((p.2.1, φ p.2.1), (p.2.2, φ p.2.2)),
        ((p.2.2 + p.1, φ (p.2.2 + p.1)), (p.2.1 + p.1, φ (p.2.1 + p.1))))) ?_ ?_ ?_
  · rintro ⟨a, b, d⟩ hp
    simp only [zz310, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hb, hba, hd, hda, hφ⟩ := hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_product.mpr
      constructor
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨b, hb, rfl⟩, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_image.mpr ⟨d + a, hda, rfl⟩,
            Finset.mem_image.mpr ⟨b + a, hba, rfl⟩⟩
    · apply Prod.ext
      · change b + (d + a) = d + (b + a)
        abel
      · change φ b + φ (d + a) = φ d + φ (b + a)
        have hdφ : φ (d + a) = (φ (b + a) - φ b) + φ d :=
          sub_eq_iff_eq_add.mp hφ.symm
        rw [hdφ]
        abel
  · rintro ⟨a, b, d⟩ hp ⟨a', b', d'⟩ hp' he
    have hb : b = b' := congrArg (fun q => q.1.1.1) he
    have hd : d = d' := congrArg (fun q => q.1.2.1) he
    have hba : b + a = b' + a' := congrArg (fun q => q.2.2.1) he
    rw [hb] at hba
    exact Prod.ext (add_left_cancel hba) (Prod.ext hb hd)
  · rintro ⟨⟨B, D⟩, E, C⟩ hq
    obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hBD, hEC⟩ := Finset.mem_product.mp hm
    obtain ⟨hB, hD⟩ := Finset.mem_product.mp hBD
    obtain ⟨hE, hC⟩ := Finset.mem_product.mp hEC
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hC
    have hv : b + e = d + c := congrArg Prod.fst heq
    have hφ : φ b + φ e = φ d + φ c := congrArg Prod.snd heq
    let a := c - b
    have hba : b + a = c := by dsimp [a]; abel
    have hda : d + a = e := by
      dsimp [a]
      calc
        d + (c - b) = (d + c) - b := by abel
        _ = (b + e) - b := by rw [hv]
        _ = e := by abel
    have hfreq : φ (b + a) - φ b = φ (d + a) - φ d := by
      rw [hba, hda, sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm] using hφ.symm
    refine ⟨(a, b, d), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hb, by simpa only [hba] using hc,
        hd, by simpa only [hda] using he, hfreq⟩
    · change (((b, φ b), (d, φ d)), ((d + a, φ (d + a)), (b + a, φ (b + a)))) = _
      rw [hba, hda]

theorem zz62
    (H : Finset G) (φ : G → AddChar G ℂ) :
    zz307 H φ =
      (Finset.addEnergy (zz320 H φ) (zz320 H φ) : ℝ) /
        (Fintype.card G : ℝ) ^ 3 := by
  rw [zz135, zz15]

end OMA.AP4Counting
end assembled_AP4_GraphCount

-- Own component AP4.Score
section assembled_AP4_Score
open scoped BigOperators

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I] [Nonempty I]

lemma zz63 (s b : I → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hs : ∀ i, 0 ≤ s i) (hb : ∀ i, 0 ≤ b i)
    (hav : d ≤ 𝔼 i : I, s i) (hbad : (𝔼 i : I, b i) ≤ d ^ 2 / 16) :
    ∃ i : I, d / 2 ≤ s i ∧ 8 * b i ≤ s i ^ 2 ∧
      d ^ 2 / 2 ≤ s i ^ 2 - 8 * b i := by
  have hmean : d ^ 2 ≤ 𝔼 i : I, s i ^ 2 :=
    (pow_le_pow_left₀ hd hav 2).trans (zz259 s)
  have hscore : d ^ 2 / 2 ≤ 𝔼 i : I, (s i ^ 2 - 8 * b i) := by
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
    linarith
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_le_of_le_expect (s := Finset.univ) Finset.univ_nonempty hscore
  have hsize : d / 2 ≤ s i := by
    by_contra! h
    have hp : 0 < (d / 2 - s i) * (d / 2 + s i) :=
      mul_pos (sub_pos.mpr h) (by linarith [hs i])
    nlinarith [hb i, sq_nonneg d]
  refine ⟨i, hsize, ?_, hi⟩
  nlinarith [sq_nonneg d]

end OMA.AP4Counting
end assembled_AP4_Score

-- Own component AP4.Neighborhood
section assembled_AP4_Neighborhood
open scoped BigOperators

namespace OMA.AP4Counting

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

noncomputable def zz357 (R : I → J → Prop) (i : I) : ℝ := by
  classical
  exact 𝔼 j : J, if R i j then 1 else 0

noncomputable def zz311 (R : I → J → Prop) : ℝ := 𝔼 i : I, zz357 R i

noncomputable def zz330 (R : I → J → Prop) (j k : J) : ℝ := by
  classical
  exact 𝔼 i : I, if R i j ∧ R i k then 1 else 0

noncomputable def zz321 (R : I → J → Prop) (t : ℝ) (i : I) : ℝ := by
  classical
  exact 𝔼 j : J, 𝔼 k : J,
    if R i j ∧ R i k ∧ zz330 R j k < t then 1 else 0

lemma zz276 (R : I → J → Prop) (i : I) : 0 ≤ zz357 R i := by
  classical
  apply Finset.expect_nonneg
  intro j _
  split_ifs <;> norm_num

lemma zz187 (R : I → J → Prop) : 0 ≤ zz311 R := by
  exact Finset.expect_nonneg (fun i _ => zz276 R i)

lemma zz209 (R : I → J → Prop) (t : ℝ) (i : I) :
    0 ≤ zz321 R t i := by
  classical
  apply Finset.expect_nonneg
  intro j _
  apply Finset.expect_nonneg
  intro k _
  split_ifs <;> norm_num

lemma zz188 (R : I → J → Prop) (t : ℝ) (ht : 0 ≤ t) :
    (𝔼 i : I, zz321 R t i) ≤ t := by
  classical
  unfold zz321
  have hchange :
      (𝔼 i : I, 𝔼 j : J, 𝔼 k : J,
        if R i j ∧ R i k ∧ zz330 R j k < t then (1 : ℝ) else 0) =
      𝔼 j : J, 𝔼 k : J, 𝔼 i : I,
        if R i j ∧ R i k ∧ zz330 R j k < t then (1 : ℝ) else 0 := by
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro j _
    exact Finset.expect_comm _ _ _
  rw [hchange]
  calc
    _ ≤ 𝔼 _j : J, 𝔼 _k : J, t := by
      apply Finset.expect_le_expect
      intro j _
      apply Finset.expect_le_expect
      intro k _
      by_cases hc : zz330 R j k < t
      · calc
          _ = zz330 R j k := by
            simp only [hc, and_true, if_true]
            rfl
          _ ≤ t := hc.le
      · simpa only [hc, and_false, if_false, Fintype.expect_const] using ht
    _ = t := by simp

                                                                                
theorem zz136 (R : I → J → Prop) :
    ∃ i : I, zz311 R / 2 ≤ zz357 R i ∧
      8 * zz321 R (zz311 R ^ 2 / 16) i ≤ zz357 R i ^ 2 := by
  obtain ⟨i, hlarge, hbad, _hscore⟩ :=
    zz63 (zz357 R)
      (zz321 R (zz311 R ^ 2 / 16)) (zz311 R)
      (zz187 R) (zz276 R)
      (zz209 R _) le_rfl
      (zz188 R _ (div_nonneg (sq_nonneg _) (by norm_num)))
  exact ⟨i, hlarge, hbad⟩

end OMA.AP4Counting
end assembled_AP4_Neighborhood

-- Own component AP4.NeighborhoodCounts
section assembled_AP4_NeighborhoodCounts
open scoped BigOperators

namespace OMA.AP4Counting

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

noncomputable def zz349 (R : I → J → Prop) (i : I) : Finset J := by
  classical
  exact Finset.univ.filter (R i)

noncomputable def zz277 (R : I → J → Prop) (j k : J) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => R i j ∧ R i k)

noncomputable def zz358 (R : I → J → Prop) (t : ℝ) (i : I) : Finset (J × J) := by
  classical
  exact Finset.univ.filter (fun p => R i p.1 ∧ R i p.2 ∧ zz330 R p.1 p.2 < t)

lemma zz262 (R : I → J → Prop) (i : I) :
    zz357 R i = ((zz349 R i).card : ℝ) / (Fintype.card J : ℝ) := by
  classical
  unfold zz357 zz349
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]

lemma zz210 (R : I → J → Prop) (j k : J) :
    zz330 R j k = ((zz277 R j k).card : ℝ) / (Fintype.card I : ℝ) := by
  classical
  unfold zz330 zz277
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]

lemma zz189 (R : I → J → Prop) (t : ℝ) (i : I) :
    zz321 R t i = ((zz358 R t i).card : ℝ) / (Fintype.card J : ℝ) ^ 2 := by
  classical
  unfold zz321 zz358
  have hp := zz294 (fun j k : J =>
    if R i j ∧ R i k ∧ zz330 R j k < t then (1 : ℝ) else 0)
  rw [← hp, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [Fintype.card_prod, Nat.cast_mul, pow_two]

lemma zz278 (B : Finset J) (Bad : J → J → Prop) [DecidableRel Bad] :
    ((B ×ˢ B).filter (fun p => Bad p.1 p.2)).card =
      ∑ u ∈ B, (B.filter (Bad u)).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

end OMA.AP4Counting
end assembled_AP4_NeighborhoodCounts

-- Own component AP4.Popular
section assembled_AP4_Popular
open scoped BigOperators

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I]

                                                              
noncomputable def zz331 (r : I → ℝ) (n ε : ℝ) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ε * n / 2 ≤ r i)

lemma zz263 (r : I → ℝ) (n ε : ℝ) (hn : 0 < n) (hε : 0 ≤ ε)
    (hr : ∀ i, 0 ≤ r i) (hupper : ∀ i, r i ≤ n)
    (htotal : (∑ i : I, r i) = n ^ 2)
    (henergy : ε * n ^ 3 ≤ ∑ i : I, r i ^ 2) :
    ε * n ^ 2 / 2 ≤ ∑ i ∈ zz331 r n ε, r i := by
  classical
  have hbound : (∑ i : I, r i ^ 2) ≤
      n * (∑ i ∈ zz331 r n ε, r i) + ε * n / 2 * (∑ i : I, r i) := by
    calc
      _ ≤ ∑ i : I, ((if ε * n / 2 ≤ r i then n * r i else 0) +
          ε * n / 2 * r i) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · have hprod := mul_le_mul_of_nonneg_right (hupper i) (hr i)
          have hpos : 0 ≤ ε * n / 2 * r i :=
            mul_nonneg (div_nonneg (mul_nonneg hε hn.le) (by norm_num)) (hr i)
          nlinarith
        · have hprod := mul_le_mul_of_nonneg_right (le_of_not_ge hi) (hr i)
          nlinarith
      _ = _ := by
        simp only [zz331, Finset.sum_filter, Finset.sum_add_distrib,
          Finset.mul_sum, mul_ite, mul_zero]
  rw [htotal] at hbound
  have hcancel : n * (ε * n ^ 2 / 2) ≤
      n * (∑ i ∈ zz331 r n ε, r i) := by
    nlinarith [henergy]
  exact (mul_le_mul_iff_right₀ hn).mp hcancel

lemma zz264 (r : I → ℝ) (n ε : ℝ) (hn : 0 < n) (hε : 0 < ε)
    (hr : ∀ i, 0 ≤ r i) (htotal : (∑ i : I, r i) = n ^ 2) :
    (zz331 r n ε).card ≤ 2 * n / ε := by
  classical
  have hlow : ((zz331 r n ε).card : ℝ) * (ε * n / 2) ≤
      ∑ i ∈ zz331 r n ε, r i := by
    calc
      _ = ∑ i ∈ zz331 r n ε, ε * n / 2 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Finset.mem_filter.mp hi).2
  have hmass : (∑ i ∈ zz331 r n ε, r i) ≤ n ^ 2 := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => hr i)
  apply (le_div_iff₀ hε).mpr
  have hcancel : n * (((zz331 r n ε).card : ℝ) * ε) ≤ n * (2 * n) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hn).mp hcancel

end OMA.AP4Counting
end assembled_AP4_Popular

-- Own component AP4.PopularSums
section assembled_AP4_PopularSums
open scoped BigOperators

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def zz350 (A : Finset G) (z : G) : ℕ := by
  classical
  exact ((A ×ˢ A).filter (fun p => p.1 + p.2 = z)).card

lemma zz279 (A : Finset G) :
    (∑ z : G, zz350 A z) = A.card ^ 2 := by
  classical
  simpa only [zz350, Finset.mem_univ, Finset.filter_true, Finset.card_product,
    pow_two] using
    Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) Finset.univ
      (fun p : G × G => p.1 + p.2)

lemma zz322 (A : Finset G) (z : G) : zz350 A z ≤ A.card := by
  classical
  unfold zz350
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq he
    apply Prod.ext he
    have hpz := (Finset.mem_filter.mp hp).2
    have hqz := (Finset.mem_filter.mp hq).2
    rw [he] at hpz
    exact add_left_cancel (hpz.trans hqz.symm)

lemma zz211 (A : Finset G) :
    Finset.addEnergy A A = ∑ z : G, zz350 A z ^ 2 := by
  classical
  simpa only [zz350] using Finset.addEnergy_eq_sum_sq A A

                                                                   
theorem zz244 (A : Finset G) (ε : ℝ) (hε : 0 < ε)
    (henergy : ε * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ D : Finset G, (D.card : ℝ) ≤ 2 * (A.card : ℝ) / ε ∧
      ε * (A.card : ℝ) ^ 2 / 2 ≤
        (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp⟩
  let n : ℝ := A.card
  let r : G → ℝ := fun z => zz350 A z
  let D := zz331 r n ε
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hA.card_pos
  have hr (z : G) : 0 ≤ r z := Nat.cast_nonneg _
  have hu (z : G) : r z ≤ n := by
    dsimp [r, n]
    exact_mod_cast zz322 A z
  have ht : (∑ z : G, r z) = n ^ 2 := by
    dsimp [r, n]
    exact_mod_cast zz279 A
  have he : ε * n ^ 3 ≤ ∑ z : G, r z ^ 2 := by
    calc
      _ ≤ (Finset.addEnergy A A : ℝ) := henergy
      _ = _ := by
        dsimp [r]
        exact_mod_cast zz211 A
  have hcount :
      (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) = ∑ z ∈ D, r z := by
    dsimp [r]
    exact_mod_cast
      (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ A) D
        (fun p : G × G => p.1 + p.2)).symm
  refine ⟨D, zz264 r n ε hn hε hr ht, ?_⟩
  rw [hcount]
  exact zz263 r n ε hn hε.le hr hu ht he

end OMA.AP4Counting
end assembled_AP4_PopularSums

-- Own component AP4.AdditiveGraph
section assembled_AP4_AdditiveGraph
open scoped BigOperators

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma zz137 (A D : Finset G) [Nonempty ↥A] :
    zz311 (fun a b : ↥A => (a : G) + (b : G) ∈ D) =
      (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card : ℝ) / (A.card : ℝ) ^ 2 := by
  classical
  have hp := zz294 (fun a b : ↥A =>
    if (a : G) + (b : G) ∈ D then (1 : ℝ) else 0)
  have hnorm : zz311 (fun a b : ↥A => (a : G) + (b : G) ∈ D) =
      𝔼 a : ↥A, 𝔼 b : ↥A, if (a : G) + (b : G) ∈ D then (1 : ℝ) else 0 := by
    unfold zz311 zz357
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    by_cases h : (a : G) + (b : G) ∈ D <;> simp only [h, if_true, if_false]
  rw [hnorm, ← hp, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  have hcard :
      ((Finset.univ : Finset (↥A × ↥A)).filter (fun p => (p.1 : G) + (p.2 : G) ∈ D)).card =
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ D)).card := by
    apply Finset.card_bij (fun p _ => ((p.1 : G), (p.2 : G)))
    · intro p hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨p.1.property, p.2.property⟩, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    · rintro ⟨a, b⟩ hp
      obtain ⟨hab, hD⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD⟩, rfl⟩
  rw [hcard]
  simp [Fintype.card_prod, Nat.cast_mul, pow_two]

end OMA.AP4Counting
end assembled_AP4_AdditiveGraph

-- Own component AP4.Prune
section assembled_AP4_Prune
open scoped BigOperators

namespace OMA.AP4Counting

variable {J : Type*}

noncomputable def zz339 (B : Finset J) (Bad : J → J → Prop) (u : J) : Finset J := by
  classical
  exact B.filter (Bad u)

noncomputable def zz323 (B : Finset J) (Bad : J → J → Prop) : Finset J := by
  classical
  exact B.filter (fun u => 4 * (zz339 B Bad u).card ≤ B.card)

lemma zz212 (B : Finset J) (Bad : J → J → Prop) :
    zz323 B Bad ⊆ B := by
  classical
  exact Finset.filter_subset _ _

lemma zz245 (B : Finset J) (Bad : J → J → Prop)
    (hbad : 8 * (∑ u ∈ B, (zz339 B Bad u).card) ≤ B.card ^ 2) :
    B.card ≤ 2 * (zz323 B Bad).card := by
  classical
  let C := zz323 B Bad
  let U := B \ C
  have hsub : C ⊆ B := zz212 B Bad
  have hcard : U.card + C.card = B.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hlow (u : J) (hu : u ∈ U) : B.card ≤ 4 * (zz339 B Bad u).card := by
    obtain ⟨huB, huC⟩ := Finset.mem_sdiff.mp hu
    have hn : ¬ 4 * (zz339 B Bad u).card ≤ B.card := by
      intro h
      exact huC (Finset.mem_filter.mpr ⟨huB, h⟩)
    exact (lt_of_not_ge hn).le
  have hsum : (∑ u ∈ U, (zz339 B Bad u).card) ≤
      ∑ u ∈ B, (zz339 B Bad u).card :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => Nat.zero_le _)
  have hprod : B.card * U.card ≤ 4 * ∑ u ∈ B, (zz339 B Bad u).card := by
    calc
      _ = ∑ _u ∈ U, B.card := by simp [Nat.mul_comm]
      _ ≤ ∑ u ∈ U, 4 * (zz339 B Bad u).card := Finset.sum_le_sum hlow
      _ = 4 * ∑ u ∈ U, (zz339 B Bad u).card := by rw [Finset.mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left 4 hsum
  by_cases hn : B.card = 0
  · simp [hn]
  · have hnpos : 0 < B.card := Nat.pos_of_ne_zero hn
    have hU : 2 * U.card ≤ B.card := by
      by_contra! h
      have hstrict : B.card * B.card < B.card * (2 * U.card) :=
        Nat.mul_lt_mul_of_pos_left h hnpos
      nlinarith [hbad]
    change B.card ≤ 2 * C.card
    omega

noncomputable def zz280 (B : Finset J) (Bad : J → J → Prop)
    (u v : J) : Finset J := by
  classical
  exact B.filter (fun w => ¬ Bad u w ∧ ¬ Bad v w)

lemma zz190 (B : Finset J) (Bad : J → J → Prop) (u v : J)
    (hu : u ∈ zz323 B Bad) (hv : v ∈ zz323 B Bad) :
    B.card ≤ 2 * (zz280 B Bad u v).card := by
  classical
  have hub : 4 * (zz339 B Bad u).card ≤ B.card := (Finset.mem_filter.mp hu).2
  have hvb : 4 * (zz339 B Bad v).card ≤ B.card := (Finset.mem_filter.mp hv).2
  have hcover : B ⊆ (zz280 B Bad u v ∪ zz339 B Bad u) ∪
      zz339 B Bad v := by
    intro w hw
    by_cases huw : Bad u w
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hw, huw⟩))
    · by_cases hvw : Bad v w
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, hvw⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hw, huw, hvw⟩))
  have hcard : B.card ≤ (zz280 B Bad u v).card +
      (zz339 B Bad u).card + (zz339 B Bad v).card := by
    calc
      _ ≤ ((zz280 B Bad u v ∪ zz339 B Bad u) ∪
          zz339 B Bad v).card := Finset.card_le_card hcover
      _ ≤ (zz280 B Bad u v ∪ zz339 B Bad u).card +
          (zz339 B Bad v).card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

end OMA.AP4Counting
end assembled_AP4_Prune

-- Own component AP4.NeighborhoodCard
section assembled_AP4_NeighborhoodCard
open scoped BigOperators

namespace OMA.AP4Counting

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

                                                                                     
theorem zz49 (R : I → J → Prop) :
    let δ := zz311 R
    let Bad := fun u v : J => zz330 R u v < δ ^ 2 / 16
    ∃ B C : Finset J, C ⊆ B ∧ δ * (Fintype.card J : ℝ) ≤ 4 * C.card ∧
      ∀ u ∈ C, ∀ v ∈ C,
        δ * (Fintype.card J : ℝ) ≤ 4 * (zz280 B Bad u v).card ∧
        ∀ w ∈ zz280 B Bad u v,
          δ ^ 2 * (Fintype.card I : ℝ) ≤ 16 * (zz277 R u w).card ∧
          δ ^ 2 * (Fintype.card I : ℝ) ≤ 16 * (zz277 R v w).card := by
  classical
  let δ := zz311 R
  let Bad := fun u v : J => zz330 R u v < δ ^ 2 / 16
  let m : ℝ := Fintype.card J
  let n : ℝ := Fintype.card I
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos (α := J)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := I)
  obtain ⟨i, hs, hq⟩ := zz136 R
  let B := zz349 R i
  let C := zz323 B Bad
  have hBmass : δ * m ≤ 2 * (B.card : ℝ) := by
    rw [zz262] at hs
    change δ / 2 ≤ (B.card : ℝ) / m at hs
    have hmul := (le_div_iff₀ hm).mp hs
    nlinarith [hmul]
  have hqclear : 8 * ((zz358 R (δ ^ 2 / 16) i).card : ℝ) ≤ (B.card : ℝ) ^ 2 := by
    rw [zz189, zz262] at hq
    have hdiv : (8 * ((zz358 R (δ ^ 2 / 16) i).card : ℝ)) / m ^ 2 ≤
        (B.card : ℝ) ^ 2 / m ^ 2 := by
      simpa only [div_pow, mul_div_assoc] using hq
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hm)).mp hdiv
  have hqsum : (∑ u ∈ B, (zz339 B Bad u).card) =
      (zz358 R (δ ^ 2 / 16) i).card := by
    have he : (B ×ˢ B).filter (fun p => Bad p.1 p.2) = zz358 R (δ ^ 2 / 16) i := by
      ext p
      simp [B, Bad, zz349, zz358, and_assoc]
    rw [← he]
    simpa only [zz339] using (zz278 B Bad).symm
  have hbad : 8 * (∑ u ∈ B, (zz339 B Bad u).card) ≤ B.card ^ 2 := by
    rw [hqsum]
    exact_mod_cast hqclear
  have hCsize : (B.card : ℝ) ≤ 2 * (C.card : ℝ) := by
    exact_mod_cast zz245 B Bad hbad
  have hcommon (u w : J) (huw : ¬ Bad u w) :
      δ ^ 2 * n ≤ 16 * ((zz277 R u w).card : ℝ) := by
    have hnormal : δ ^ 2 / 16 ≤ zz330 R u w := le_of_not_gt huw
    rw [zz210] at hnormal
    change δ ^ 2 / 16 ≤ ((zz277 R u w).card : ℝ) / n at hnormal
    have hmul := (le_div_iff₀ hn).mp hnormal
    nlinarith [hmul]
  refine ⟨B, C, zz212 B Bad, ?_, ?_⟩
  · linarith only [hBmass, hCsize]
  · intro u hu v hv
    refine ⟨?_, ?_⟩
    · have hWsize : (B.card : ℝ) ≤ 2 * ((zz280 B Bad u v).card : ℝ) := by
        exact_mod_cast zz190 B Bad u v hu hv
      linarith only [hBmass, hWsize]
    · intro w hw
      obtain ⟨huw, hvw⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨hcommon u w huw, hcommon v w hvw⟩

end OMA.AP4Counting
end assembled_AP4_NeighborhoodCard

-- Own component AP4.Labels
section assembled_AP4_Labels
open scoped BigOperators Pointwise

namespace OMA.AP4Counting

variable {I J G : Type*} [AddCommGroup G]

noncomputable def zz340 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) : Finset (J × I × I) := by
  classical
  exact (W ×ˢ A ×ˢ A).filter (fun p =>
    φ p.2.1 + ψ b ∈ D ∧ φ p.2.1 + ψ p.1 ∈ D ∧
      φ p.2.2 + ψ p.1 ∈ D ∧ φ p.2.2 + ψ c ∈ D)

noncomputable def zz332 (D : Finset G) : Finset ((G × G) × (G × G)) := by
  classical
  exact (D ×ˢ D) ×ˢ (D ×ˢ D)

def zz333 (q : (G × G) × (G × G)) : G :=
  q.1.1 - q.1.2 + q.2.1 - q.2.2

noncomputable def zz334 (D : Finset G) (z : G) : Finset ((G × G) × (G × G)) := by
  classical
  exact (zz332 D).filter (fun q => zz333 q = z)

lemma zz98 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (b c : J) :
    (zz340 A W D φ ψ b c).card ≤ (zz334 D (ψ b - ψ c)).card := by
  classical
  unfold zz340 zz334 zz332
  apply Finset.card_le_card_of_injOn
    (fun p : J × I × I =>
      ((φ p.2.1 + ψ b, φ p.2.1 + ψ p.1), (φ p.2.2 + ψ p.1, φ p.2.2 + ψ c)))
  · rintro ⟨w, a, a'⟩ hp
    obtain ⟨_hmem, hab, haw, ha'w, ha'c⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hab, haw⟩, Finset.mem_product.mpr ⟨ha'w, ha'c⟩⟩
    · change (φ a + ψ b) - (φ a + ψ w) + (φ a' + ψ w) - (φ a' + ψ c) = ψ b - ψ c
      abel
  · rintro ⟨w, a, a'⟩ _ ⟨v, d, d'⟩ _ he
    have ha : a = d := hφ (add_right_cancel (congrArg (fun q => q.1.1) he))
    have ha' : a' = d' := hφ (add_right_cancel (congrArg (fun q => q.2.2) he))
    have hw : φ a + ψ w = φ d + ψ v := congrArg (fun q => q.1.2) he
    rw [ha] at hw
    exact Prod.ext (hψ (add_left_cancel hw)) (Prod.ext ha ha')

lemma zz227 (D Z : Finset G) :
    (∑ z ∈ Z, (zz334 D z).card) ≤ D.card ^ 4 := by
  classical
  calc
    _ = ((zz332 D).filter (fun q => zz333 q ∈ Z)).card := by
      simpa only [zz334] using
        Finset.sum_card_fiberwise_eq_card_filter (zz332 D) Z zz333
    _ ≤ (zz332 D).card := Finset.card_filter_le _ _
    _ = D.card ^ 4 := by
      simp only [zz332, Finset.card_product]
      ring

                                                                    
theorem zz118 [DecidableEq G]
    (A : Finset I) (W C : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (L : ℝ)
    (hpaths : ∀ b ∈ C, ∀ c ∈ C, L ≤ ((zz340 A W D φ ψ b c).card : ℝ)) :
    ((C.image ψ - C.image ψ).card : ℝ) * L ≤ (D.card : ℝ) ^ 4 := by
  classical
  calc
    _ = ∑ _z ∈ C.image ψ - C.image ψ, L := by simp [mul_comm]
    _ ≤ ∑ z ∈ C.image ψ - C.image ψ, ((zz334 D z).card : ℝ) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨b', hb', c', hc', rfl⟩ := Finset.mem_sub.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      exact (hpaths b hb c hc).trans
        (by exact_mod_cast zz98 A W D φ ψ hφ hψ b c)
    _ ≤ (D.card : ℝ) ^ 4 := by
      exact_mod_cast zz227 D (C.image ψ - C.image ψ)

end OMA.AP4Counting
end assembled_AP4_Labels

-- Own component AP4.PathCounts
section assembled_AP4_PathCounts
open scoped BigOperators

namespace OMA.AP4Counting

variable {I J G : Type*} [AddCommGroup G]

noncomputable def zz265 (A : Finset I) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b w : J) : Finset I := by
  classical
  exact A.filter (fun a => φ a + ψ b ∈ D ∧ φ a + ψ w ∈ D)

lemma zz138 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) :
    (zz340 A W D φ ψ b c).card =
      ∑ w ∈ W, (zz265 A D φ ψ b w).card *
        (zz265 A D φ ψ c w).card := by
  classical
  simp only [zz340, zz265, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_product]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro a' _
  by_cases hab : φ a + ψ b ∈ D <;> by_cases haw : φ a + ψ w ∈ D <;>
    by_cases ha'w : φ a' + ψ w ∈ D <;> by_cases ha'c : φ a' + ψ c ∈ D <;>
    simp [hab, haw, ha'w, ha'c]

lemma zz160 (A : Finset I) (W : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) (t : ℝ) (ht : 0 ≤ t)
    (hb : ∀ w ∈ W, t ≤ ((zz265 A D φ ψ b w).card : ℝ))
    (hc : ∀ w ∈ W, t ≤ ((zz265 A D φ ψ c w).card : ℝ)) :
    (W.card : ℝ) * t ^ 2 ≤ ((zz340 A W D φ ψ b c).card : ℝ) := by
  classical
  rw [zz138]
  calc
    _ = ∑ _w ∈ W, t * t := by simp [pow_two]
    _ ≤ ∑ w ∈ W, ((zz265 A D φ ψ b w).card : ℝ) *
        ((zz265 A D φ ψ c w).card : ℝ) := by
      exact Finset.sum_le_sum (fun w hw => mul_le_mul (hb w hw) (hc w hw) ht (Nat.cast_nonneg _))
    _ = _ := by simp only [Nat.cast_sum, Nat.cast_mul]

lemma zz30 (A : Finset I) (W V : Finset J) (D : Finset G)
    (φ : I → G) (ψ : J → G) (b c : J) (hWV : W ⊆ V) :
    zz340 A W D φ ψ b c ⊆ zz340 A V D φ ψ b c := by
  classical
  intro p hp
  obtain ⟨hprod, hedges⟩ := Finset.mem_filter.mp hp
  obtain ⟨hw, haa⟩ := Finset.mem_product.mp hprod
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hWV hw, haa⟩, hedges⟩

end OMA.AP4Counting
end assembled_AP4_PathCounts

-- Own component AP4.DensePaths
section assembled_AP4_DensePaths
open scoped BigOperators

namespace OMA.AP4Counting

variable {I J G : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  [AddCommGroup G]

                                                                                                   
theorem zz99 (D : Finset G) (φ : I → G) (ψ : J → G) :
    let R := fun a b => φ a + ψ b ∈ D
    let δ := zz311 R
    ∃ B C : Finset J, C ⊆ B ∧ δ * (Fintype.card J : ℝ) ≤ 4 * C.card ∧
      ∀ b ∈ C, ∀ c ∈ C,
        δ ^ 5 * (Fintype.card J : ℝ) * (Fintype.card I : ℝ) ^ 2 / 1024 ≤
          ((zz340 Finset.univ B D φ ψ b c).card : ℝ) := by
  classical
  let R := fun a b => φ a + ψ b ∈ D
  let δ := zz311 R
  let Bad := fun u v : J => zz330 R u v < δ ^ 2 / 16
  let m : ℝ := Fintype.card J
  let n : ℝ := Fintype.card I
  have hcommon (u v : J) :
      zz277 R u v = zz265 Finset.univ D φ ψ u v := by
    ext i
    simp only [zz277, zz265, Finset.mem_filter,
      Finset.mem_univ, true_and, R]
  obtain ⟨B, C, hCB, hC, hpair⟩ := zz49 R
  refine ⟨B, C, hCB, hC, ?_⟩
  intro b hb c hc
  let W := zz280 B Bad b c
  have hdata := hpair b hb c hc
  have hW : δ * m / 4 ≤ (W.card : ℝ) := by
    have h := hdata.1
    change δ * m ≤ 4 * (W.card : ℝ) at h
    linarith
  have hleft (w : J) (hw : w ∈ W) :
      δ ^ 2 * n / 16 ≤ ((zz265 Finset.univ D φ ψ b w).card : ℝ) := by
    have h := (hdata.2 w hw).1
    rw [hcommon] at h
    change δ ^ 2 * n ≤ 16 * ((zz265 Finset.univ D φ ψ b w).card : ℝ) at h
    linarith
  have hright (w : J) (hw : w ∈ W) :
      δ ^ 2 * n / 16 ≤ ((zz265 Finset.univ D φ ψ c w).card : ℝ) := by
    have h := (hdata.2 w hw).2
    rw [hcommon] at h
    change δ ^ 2 * n ≤ 16 * ((zz265 Finset.univ D φ ψ c w).card : ℝ) at h
    linarith
  have hWB : W ⊆ B := Finset.filter_subset _ _
  calc
    _ = (δ * m / 4) * (δ ^ 2 * n / 16) ^ 2 := by ring
    _ ≤ (W.card : ℝ) * (δ ^ 2 * n / 16) ^ 2 :=
      mul_le_mul_of_nonneg_right hW (sq_nonneg _)
    _ ≤ ((zz340 Finset.univ W D φ ψ b c).card : ℝ) :=
      zz160 Finset.univ W D φ ψ b c _
        (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num)) hleft hright
    _ ≤ ((zz340 Finset.univ B D φ ψ b c).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (zz30 Finset.univ W B D φ ψ b c hWB)

end OMA.AP4Counting
end assembled_AP4_DensePaths

-- Own component AP4.BSG
section assembled_AP4_BSG
   
                                                                      
                                                                        
                                                                    
                                                                        
  

open scoped BigOperators Pointwise

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem zz50 (A : Finset G) (ε : ℝ) (hε : 0 < ε)
    (henergy : ε * (A.card : ℝ) ^ 3 ≤ (Finset.addEnergy A A : ℝ)) :
    ∃ C : Finset G, C ⊆ A ∧ ε * (A.card : ℝ) ≤ 8 * C.card ∧
      ε ^ 9 * ((C - C).card : ℝ) ≤ 524288 * (A.card : ℝ) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨∅, by simp, by simp, by simp⟩
  obtain ⟨a, ha⟩ := hA
  letI : Nonempty ↥A := ⟨⟨a, ha⟩⟩
  let n : ℝ := A.card
  let φ : ↥A → G := Subtype.val
  have hφ : Function.Injective φ := Subtype.val_injective
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast (Finset.card_pos.mpr ⟨a, ha⟩)
  obtain ⟨D, hD, hE⟩ := zz244 A ε hε henergy
  let R := fun x y : ↥A => φ x + φ y ∈ D
  let δ := zz311 R
  have hd : ε / 2 ≤ δ := by
    change ε / 2 ≤ zz311 (fun x y : ↥A => (x : G) + (y : G) ∈ D)
    rw [zz137]
    apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
    nlinarith only [hE]
  have heps : ε ≤ 2 * δ := by linarith only [hd]
  obtain ⟨B, C₀, _hCB, hC₀, hpaths⟩ := zz99 D φ φ
  let C := C₀.image φ
  have hCcard : C.card = C₀.card := Finset.card_image_of_injective _ hφ
  have hCsub : C ⊆ A := by
    intro x hx
    obtain ⟨y, _hy, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  have hCmass : ε * n ≤ 8 * (C.card : ℝ) := by
    have hdense : δ * n ≤ 4 * (C₀.card : ℝ) := by
      simpa only [Fintype.card_coe] using hC₀
    rw [hCcard]
    have hmul := mul_le_mul_of_nonneg_right heps hn.le
    nlinarith only [hdense, hmul]
  have hlabels : ((C - C).card : ℝ) * (δ ^ 5 * n ^ 3 / 1024) ≤ (D.card : ℝ) ^ 4 := by
    have h := zz118 Finset.univ B C₀ D φ φ hφ hφ
      (δ ^ 5 * n ^ 3 / 1024) (by
        intro b hb c hc
        have hbc := hpaths b hb c hc
        convert hbc using 1 <;> simp [n, Fintype.card_coe] <;> ring)
    exact h
  have hDmul : (D.card : ℝ) * ε ≤ 2 * n := (le_div_iff₀ hε).mp hD
  have hDfourth : (D.card : ℝ) ^ 4 * ε ^ 4 ≤ 16 * n ^ 4 := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hε.le) hDmul 4
    simpa only [mul_pow, show (2 : ℝ) ^ 4 = 16 by norm_num] using h
  have heps5 : ε ^ 5 ≤ 32 * δ ^ 5 := by
    have h := pow_le_pow_left₀ hε.le heps 5
    simpa only [mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num] using h
  let z : ℝ := (C - C).card
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hL : z * δ ^ 5 * n ^ 3 ≤ (D.card : ℝ) ^ 4 * 1024 := by
    have hf : (z * δ ^ 5 * n ^ 3) / 1024 ≤ (D.card : ℝ) ^ 4 := by
      convert hlabels using 1 <;> ring
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 1024)).mp hf
  have hweighted : (ε ^ 9 * z) * n ^ 3 ≤ (524288 * n) * n ^ 3 := by
    calc
      _ = (ε ^ 4 * z * n ^ 3) * ε ^ 5 := by ring
      _ ≤ (ε ^ 4 * z * n ^ 3) * (32 * δ ^ 5) :=
        mul_le_mul_of_nonneg_left heps5 (by positivity)
      _ = 32 * ε ^ 4 * (z * δ ^ 5 * n ^ 3) := by ring
      _ ≤ 32 * ε ^ 4 * ((D.card : ℝ) ^ 4 * 1024) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 32768 * ((D.card : ℝ) ^ 4 * ε ^ 4) := by ring
      _ ≤ 32768 * (16 * n ^ 4) := mul_le_mul_of_nonneg_left hDfourth (by norm_num)
      _ = (524288 * n) * n ^ 3 := by ring
  refine ⟨C, hCsub, hCmass, ?_⟩
  exact (mul_le_mul_iff_left₀ (pow_pos hn 3)).mp hweighted

end OMA.AP4Counting
end assembled_AP4_BSG

-- Own component AP4.Structure
section assembled_AP4_Structure
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

                                                                          
theorem zz23 (H : Finset G) (φ : G → AddChar G ℂ)
    (η : ℝ) (hη : 0 < η)
    (hH : η * (Fintype.card G : ℝ) ≤ H.card)
    (hE : η ^ 8 ≤ zz307 H φ) :
    ∃ C : Finset (G × AddChar G ℂ), C ⊆ zz320 H φ ∧
      η ^ 9 * (Fintype.card G : ℝ) ≤ 8 * C.card ∧
      η ^ 72 * ((C - C).card : ℝ) ≤ 524288 * (Fintype.card G : ℝ) := by
  have hq : (0 : ℝ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos
  have hcard : (H.card : ℝ) ≤ Fintype.card G := by
    exact_mod_cast Finset.card_le_univ H
  have henergy : η ^ 8 * ((zz320 H φ).card : ℝ) ^ 3 ≤
      (Finset.addEnergy (zz320 H φ) (zz320 H φ) : ℝ) := by
    rw [zz62] at hE
    have he := (le_div_iff₀ (pow_pos hq 3)).mp hE
    rw [zz243]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3) (by positivity)).trans he
  obtain ⟨C, hsub, hsize, hdiff⟩ := zz50
    (zz320 H φ) (η ^ 8) (pow_pos hη 8) henergy
  refine ⟨C, hsub, ?_, ?_⟩
  · calc
      η ^ 9 * (Fintype.card G : ℝ) = η ^ 8 * (η * Fintype.card G) := by ring
      _ ≤ η ^ 8 * H.card := mul_le_mul_of_nonneg_left hH (by positivity)
      _ ≤ 8 * C.card := by simpa only [zz243] using hsize
  · have hp : (η ^ 8) ^ 9 = η ^ 72 := by ring
    rw [hp, zz243] at hdiff
    exact hdiff.trans (mul_le_mul_of_nonneg_left hcard (by norm_num))

variable {K : Type*} [Field K] [Fintype K]

                                                                          
                                                                            
                                                              
theorem zz12 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (α : ℝ) (hα : 0 < α) (hE : α ≤ zz348 f) :
    ∃ (H : Finset K) (φ : K → AddChar K ℂ) (C : Finset (K × AddChar K ℂ)),
      C ⊆ zz320 H φ ∧
      (∀ h ∈ H, α / 2 ≤ Complex.normSq
        (zz338 (fun x => (zz356 f h x : ℂ)) (φ h))) ∧
      (α / 2) ^ 9 * (Fintype.card K : ℝ) ≤ 8 * C.card ∧
      (α / 2) ^ 72 * ((C - C).card : ℝ) ≤ 524288 * (Fintype.card K : ℝ) := by
  obtain ⟨H, φ, hH, hcoeff, hgraph⟩ := zz74 f hf α hα.le hE
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hmass : (α / 2) * (Fintype.card K : ℝ) ≤ H.card := by
    rw [zz309] at hH
    exact (le_div_iff₀ hq).mp hH
  obtain ⟨C, hC, hsize, hdiff⟩ :=
    zz23 H φ (α / 2) (by positivity) hmass hgraph
  exact ⟨H, φ, C, hC, hcoeff, hsize, hdiff⟩

end OMA.AP4Counting
end assembled_AP4_Structure

-- Own component AP4.Fibers
section assembled_AP4_Fibers
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

noncomputable def zz312 (F : Finset (G × H)) (x : G) : Finset H :=
  (F.filter (fun p => p.1 = x)).image Prod.snd

lemma zz246 (F : Finset (G × H)) (x : G) (y : H) :
    y ∈ zz312 F x ↔ (x, y) ∈ F := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hy⟩ := Finset.mem_image.mp h
    obtain ⟨hF, hx⟩ := Finset.mem_filter.mp hab
    dsimp at hx hy
    simpa only [hx, hy] using hF
  · intro h
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

                                                                            
lemma zz161 (B F : Finset (G × H)) (V : Finset H)
    (hB : Set.InjOn Prod.fst (B : Set (G × H)))
    (hV : ∀ y ∈ V, (0, y) ∈ F) :
    B.card * V.card ≤ (B + F).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn
    (fun p : (G × H) × H => (p.1.1, p.1.2 + p.2))
  · intro p hp
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hp
    have h := Finset.add_mem_add hleft (hV p.2 hright)
    have he : p.1 + (0, p.2) = (p.1.1, p.1.2 + p.2) := by ext <;> simp
    rwa [he] at h
  · rintro ⟨b, y⟩ hp ⟨c, z⟩ hq he
    have hb := (Finset.mem_product.mp hp).1
    have hc := (Finset.mem_product.mp hq).1
    change (b.1, b.2 + y) = (c.1, c.2 + z) at he
    have hcomponents := Prod.mk.inj he
    have hbc : b = c := hB hb hc hcomponents.1
    subst c
    have hyz : y = z := add_left_cancel hcomponents.2
    exact Prod.ext rfl hyz

lemma zz64 (B F : Finset (G × H))
    (hB : Set.InjOn Prod.fst (B : Set (G × H))) :
    B.card * (zz312 F 0).card ≤ (B + F).card :=
  zz161 B F _ hB (fun y hy => (zz246 _ _ _).mp hy)

                                                                                 
end OMA.AP4Counting
end assembled_AP4_Fibers

-- Own component AP4.Freiman
section assembled_AP4_Freiman
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

noncomputable def zz351 (A : Finset G) (φ : G → H) : Finset (G × H) :=
  A.image (fun x => (x, φ x))

lemma zz313 (A : Finset G) (φ : G → H) (x : G) (y : H) :
    (x, y) ∈ zz351 A φ ↔ x ∈ A ∧ φ x = y := by
  simp only [zz351, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, hy⟩
    exact ⟨ha, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, rfl, hy⟩

lemma zz247 (A : Finset G) (φ : G → H) :
    Set.InjOn Prod.fst (zz351 A φ : Set (G × H)) := by
  rintro ⟨x, y⟩ hp ⟨z, w⟩ hq he
  obtain ⟨_hx, hy⟩ := (zz313 A φ x y).mp hp
  obtain ⟨_hz, hw⟩ := (zz313 A φ z w).mp hq
  change x = z at he
  subst z
  exact Prod.ext rfl (hy.symm.trans hw)

lemma zz191 [DecidableEq G] (A : Finset G) (s : Multiset G)
    (hs : ∀ x ∈ s, x ∈ A) : s.sum ∈ s.card • A := by
  revert hs
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro hs
    rw [Multiset.sum_cons, Multiset.card_cons, succ_nsmul']
    exact Finset.add_mem_add (hs a (by simp))
      (ih (fun x hx => hs x (by simp only [Multiset.mem_cons, hx, or_true])))

lemma zz248 (s : Multiset G) (φ : G → H) :
    (s.map (fun x => (x, φ x))).sum = (s.sum, (s.map φ).sum) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    rfl

lemma zz192 (s : Multiset G) (φ : G → H) (a : H) :
    (s.map (fun x => φ x - a)).sum = (s.map φ).sum - s.card • a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, succ_nsmul, ih]
    abel

                                                                         
                                                              
theorem zz41 (A A₀ : Finset G) (hA : A ⊆ A₀)
    (φ : G → H) (k : ℕ) (Q : Finset H) (a : H)
    (hrange : ∀ x ∈ A, φ x - a ∈ Q)
    (hsep : ∀ y ∈ zz312 (k • zz351 A₀ φ - k • zz351 A₀ φ) 0,
      y ∈ k • Q - k • Q → y = 0) :
    IsAddFreimanHom k (A : Set G) Set.univ φ := by
  refine ⟨fun _ _ => Set.mem_univ _, ?_⟩
  intro s t hsA htA hs ht heq
  have hsm : ∀ z ∈ s.map (fun x => (x, φ x)), z ∈ zz351 A₀ φ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (zz313 _ _ _ _).mpr ⟨hA (hsA hx), rfl⟩
  have htm : ∀ z ∈ t.map (fun x => (x, φ x)), z ∈ zz351 A₀ φ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    exact (zz313 _ _ _ _).mpr ⟨hA (htA hx), rfl⟩
  have hsg := zz191 _ _ hsm
  have htg := zz191 _ _ htm
  rw [Multiset.card_map, hs, zz248] at hsg
  rw [Multiset.card_map, ht, zz248] at htg
  have hv : (s.map φ).sum - (t.map φ).sum ∈
      zz312 (k • zz351 A₀ φ - k • zz351 A₀ φ) 0 := by
    apply (zz246 _ _ _).mpr
    have hp : (s.sum, (s.map φ).sum) - (t.sum, (t.map φ).sum) =
        (0, (s.map φ).sum - (t.map φ).sum) := by
      apply Prod.ext
      · change s.sum - t.sum = 0
        rw [heq, sub_self]
      · rfl
    exact Finset.mem_sub.mpr
      ⟨(s.sum, (s.map φ).sum), hsg, (t.sum, (t.map φ).sum), htg, hp⟩
  have hsq : ∀ y ∈ s.map (fun x => φ x - a), y ∈ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hrange x (hsA hx)
  have htq : ∀ y ∈ t.map (fun x => φ x - a), y ∈ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
    exact hrange x (htA hx)
  have hsu := zz191 _ _ hsq
  have htu := zz191 _ _ htq
  simp only [Multiset.card_map, zz192, hs] at hsu
  simp only [Multiset.card_map, zz192, ht] at htu
  have hq : (s.map φ).sum - (t.map φ).sum ∈ k • Q - k • Q := by
    exact Finset.mem_sub.mpr
      ⟨(s.map φ).sum - k • a, hsu, (t.map φ).sum - k • a, htu, by abel⟩
  exact sub_eq_zero.mp (hsep _ hv hq)

end OMA.AP4Counting
end assembled_AP4_Freiman

-- Own component AP4.Avoidance
section assembled_AP4_Avoidance
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [Fintype G]

                                                                   
                                                       
lemma zz228 (D : Finset G) (d : ℕ)
    (h : Function.Bijective (fun x : G => d • x)) :
    (univ.filter (fun w : G => d • w ∈ D)).card = D.card := by
  let e : G ≃ G := Equiv.ofBijective (fun x : G => d • x) h
  calc
    _ = ∑ w : G, if d • w ∈ D then (1 : ℕ) else 0 := card_filter _ _
    _ = ∑ w : G, if w ∈ D then (1 : ℕ) else 0 :=
      Equiv.sum_comp e (fun w => if w ∈ D then (1 : ℕ) else 0)
    _ = _ := by simp

lemma zz119 (D : Finset G) (M : ℕ)
    (hbij : ∀ d : ℕ, 1 ≤ d → d ≤ M → Function.Bijective (fun x : G => d • x))
    (hbudget : M * D.card < Fintype.card G) :
    ∃ w : G, ∀ d ∈ Icc 1 M, d • w ∉ D := by
  let B := (Icc 1 M).biUnion (fun d => univ.filter (fun w : G => d • w ∈ D))
  have hB : B.card ≤ M * D.card := by
    calc
      _ ≤ ∑ d ∈ Icc 1 M, (univ.filter (fun w : G => d • w ∈ D)).card := card_biUnion_le
      _ = ∑ _d ∈ Icc 1 M, D.card := by
        apply sum_congr rfl
        intro d hd
        exact zz228 D d (hbij d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
      _ = _ := by simp
  by_contra! h
  have hall : (univ : Finset G) ⊆ B := by
    intro w hw
    obtain ⟨d, hd, hbad⟩ := h w
    exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨mem_univ _, hbad⟩⟩
  have hc := card_le_card hall
  simp only [card_univ] at hc
  omega

variable [AddCommGroup H] [Fintype H]

                                                                              
lemma zz213 (B : Finset (G × H)) (Q : Finset H) :
    (∑ a : H, (B.filter (fun p => p.2 - a ∈ Q)).card) = B.card * Q.card := by
  have hcount (y : H) : (∑ a : H, if y - a ∈ Q then (1 : ℕ) else 0) = Q.card := by
    calc
      _ = ∑ a : H, if a ∈ Q then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.subLeft y) (fun a => if a ∈ Q then (1 : ℕ) else 0)
      _ = _ := by simp
  simp only [card_filter]
  rw [sum_comm]
  simp only [hcount, sum_const, smul_eq_mul]

theorem zz51 (B : Finset (G × H)) (Q : Finset H) :
    ∃ a : H, B.card * Q.card ≤
      Fintype.card H * (B.filter (fun p => p.2 - a ∈ Q)).card := by
  obtain ⟨a, _ha, hmax⟩ := exists_max_image (univ : Finset H)
    (fun a => (B.filter (fun p => p.2 - a ∈ Q)).card) univ_nonempty
  refine ⟨a, ?_⟩
  calc
    _ = ∑ b : H, (B.filter (fun p => p.2 - b ∈ Q)).card :=
      (zz213 B Q).symm
    _ ≤ ∑ _b : H, (B.filter (fun p => p.2 - a ∈ Q)).card :=
      sum_le_sum (fun b hb => hmax b hb)
    _ = _ := by simp

end OMA.AP4Counting
end assembled_AP4_Avoidance

-- Own component AP4.CyclicSlices
section assembled_AP4_CyclicSlices
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G]

noncomputable def zz324 (w : G) (L : ℕ) : Finset G :=
  (range L).image (fun j => j • w)

lemma zz266 (w : G) (L : ℕ) (x : G) :
    x ∈ zz324 w L ↔ ∃ j < L, j • w = x := by
  simp only [zz324, mem_image, mem_range]

lemma zz139 (w : G) (L k : ℕ) (y : G)
    (hy : y ∈ k • zz324 w L) :
    ∃ n : ℕ, n ≤ k * (L - 1) ∧ y = n • w := by
  induction k generalizing y with
  | zero =>
    have hy0 : y = 0 := by simpa using hy
    exact ⟨0, by simp, by simpa using hy0⟩
  | succ k ih =>
    rw [succ_nsmul'] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hy
    obtain ⟨j, hj, rfl⟩ := (zz266 w L u).mp hu
    obtain ⟨n, hn, rfl⟩ := ih v hv
    refine ⟨j + n, ?_, ?_⟩
    · calc
        j + n ≤ (L - 1) + k * (L - 1) :=
          Nat.add_le_add (Nat.le_sub_one_of_lt hj) hn
        _ = (k + 1) * (L - 1) := by ring
    · rw [add_nsmul]

                                                                         
                                                        
lemma zz120 (D : Finset G) (w : G) (M k L : ℕ)
    (hneg : ∀ y ∈ D, -y ∈ D)
    (hbound : k * (L - 1) ≤ M)
    (havoid : ∀ d ∈ Icc 1 M, d • w ∉ D)
    (y : G) (hyD : y ∈ D) (hy : y ∈ k • zz324 w L - k • zz324 w L) :
    y = 0 := by
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
  obtain ⟨m, hm, rfl⟩ := zz139 w L k u hu
  obtain ⟨n, hn, rfl⟩ := zz139 w L k v hv
  have hmM := hm.trans hbound
  have hnM := hn.trans hbound
  rcases le_total m n with hmn | hnm
  · by_cases he : m = n
    · simp only [he, sub_self]
    · have hd : 1 ≤ n - m := by omega
      have hdM : n - m ≤ M := (Nat.sub_le _ _).trans hnM
      have hn' : n = m + (n - m) := (Nat.add_sub_of_le hmn).symm
      have hz : -(m • w - n • w) = (n - m) • w := by
        conv_lhs => rw [hn', add_nsmul]
        abel
      have hmem := hneg _ hyD
      rw [hz] at hmem
      exact (havoid (n - m) (mem_Icc.mpr ⟨hd, hdM⟩) hmem).elim
  · by_cases he : m = n
    · simp only [he, sub_self]
    · have hd : 1 ≤ m - n := by omega
      have hdM : m - n ≤ M := (Nat.sub_le _ _).trans hmM
      have hm' : m = n + (m - n) := (Nat.add_sub_of_le hnm).symm
      have hz : m • w - n • w = (m - n) • w := by
        conv_lhs => rw [hm', add_nsmul]
        abel
      rw [hz] at hyD
      exact (havoid (m - n) (mem_Icc.mpr ⟨hd, hdM⟩) hyD).elim

variable {p : ℕ} [Fact p.Prime]

noncomputable local instance assembled_AP4_CyclicSlices : DecidableEq (ZMod p) := Classical.decEq _

lemma zz75 (M : ℕ) (hMp : M < p) (d : ℕ)
    (hd : 1 ≤ d) (hdM : d ≤ M) :
    Function.Bijective (fun x : ZMod p => d • x) := by
  have hnd : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd (hdM.trans_lt hMp)
  have hc : d.Coprime p := ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 hnd).symm
  have hu : IsUnit (d : ZMod p) := (ZMod.isUnit_iff_coprime d p).2 hc
  simpa only [Nat.cast_smul_eq_nsmul] using
    (IsUnit.smul_bijective (β := ZMod p) hu)

lemma zz249 (w : ZMod p) (hw : w ≠ 0) (L : ℕ) (hL : L ≤ p) :
    (zz324 w L).card = L := by
  unfold zz324
  have hinj : Set.InjOn (fun j : ℕ => j • w) (range L : Set ℕ) := by
    intro i hi j hj he
    have hi' : i < p := (mem_range.mp hi).trans_le hL
    have hj' : j < p := (mem_range.mp hj).trans_le hL
    have hmul : (i : ZMod p) * w = (j : ZMod p) * w := by
      simpa only [nsmul_eq_mul] using he
    have hc := mul_right_cancel₀ hw hmul
    have hv := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using hv
  exact (card_image_of_injOn hinj).trans (card_range L)

theorem zz31 (D : Finset (ZMod p))
    (h0 : 0 ∈ D) (hneg : ∀ y ∈ D, -y ∈ D)
    (M k L : ℕ) (hM : 1 ≤ M) (hbudget : M * D.card < p)
    (hL : L ≤ p) (hbound : k * (L - 1) ≤ M) :
    ∃ w : ZMod p, w ≠ 0 ∧ (zz324 w L).card = L ∧
      ∀ y ∈ D, y ∈ k • zz324 w L - k • zz324 w L → y = 0 := by
  have hD : 1 ≤ D.card := card_pos.mpr ⟨0, h0⟩
  have hMp : M < p :=
    (calc M = M * 1 := by omega
          _ ≤ M * D.card := Nat.mul_le_mul_left M hD).trans_lt hbudget
  obtain ⟨w, hw⟩ := zz119 D M
    (zz75 M hMp) (by simpa only [ZMod.card] using hbudget)
  have hne : w ≠ 0 := by
    intro he
    have h := hw 1 (mem_Icc.mpr ⟨le_rfl, hM⟩)
    exact h (by simpa only [one_nsmul, he] using h0)
  exact ⟨w, hne, zz249 w hne L hL,
    fun y hy hyQ => zz120 D w M k L hneg hbound hw y hy hyQ⟩

end OMA.AP4Counting
end assembled_AP4_CyclicSlices

-- Own component AP4.Growth
section assembled_AP4_Growth
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

                                                                     
                                          
theorem zz76 (B : Finset (G × H))
    (hB : Set.InjOn Prod.fst (B : Set (G × H))) (hne : B.Nonempty)
    (K : ℚ≥0) (hsmall : ((B - B).card : ℚ≥0) ≤ K * B.card) (m : ℕ) :
    ((zz312 (m • B - m • B) 0).card : ℚ≥0) ≤ K ^ (m + m + 1) := by
  have hb : (0 : ℚ≥0) < B.card := by exact_mod_cast hne.card_pos
  have hr : ((B - B).card : ℚ≥0) / B.card ≤ K := (div_le_iff₀ hb).mpr hsmall
  have hpr := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hne B (m + 1) m
  have he : m + 1 + m = m + m + 1 := by omega
  rw [he] at hpr
  have hs : B + (m • B - m • B) = (m + 1) • B - m • B := by
    rw [succ_nsmul, add_comm (m • B) B, add_sub_assoc]
  have hg : ((B + (m • B - m • B)).card : ℚ≥0) ≤ K ^ (m + m + 1) * B.card := by
    rw [hs]
    exact hpr.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hr _) (by positivity))
  have hv : (B.card : ℚ≥0) * (zz312 (m • B - m • B) 0).card ≤
      ((B + (m • B - m • B)).card : ℚ≥0) := by
    exact_mod_cast zz64 B (m • B - m • B) hB
  apply (mul_le_mul_iff_right₀ hb).mp
  simpa only [mul_comm (K ^ (m + m + 1)) (B.card : ℚ≥0)] using hv.trans hg

end OMA.AP4Counting
end assembled_AP4_Growth

-- Own component AP4.FreimanSlice
section assembled_AP4_FreimanSlice
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma zz297 (A : Finset G) (φ : G → H) :
    (zz351 A φ).card = A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

lemma zz214 (F : Finset (G × H)) (y : H)
    (hy : y ∈ zz312 (F - F) 0) :
    -y ∈ zz312 (F - F) 0 := by
  apply (zz246 _ _ _).mpr
  have hmem := (zz246 (F - F) 0 y).mp hy
  obtain ⟨a, ha, b, hb, he⟩ := mem_sub.mp hmem
  have h := sub_mem_sub hb ha
  have he' : b - a = (0, -y) := by
    calc
      b - a = -(a - b) := by abel
      _ = -(0, y) := by rw [he]
      _ = (0, -y) := by ext <;> simp
  rwa [he'] at h

variable [Fintype G] {p : ℕ} [Fact p.Prime]

noncomputable local instance assembled_AP4_FreimanSlice : DecidableEq (ZMod p) := Classical.decEq _

                                                                      
                                                                         
theorem zz100 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k M L : ℕ)
    (hbudget : M * (zz312
      (k • zz351 A φ - k • zz351 A φ) 0).card < p)
    (hL : L ≤ p) (hbound : k * (L - 1) ≤ M) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      A.card * L ≤ p * C.card := by
  let B := zz351 A φ
  let D := zz312 (k • B - k • B) 0
  have hB : B.Nonempty := hA.image _
  have h0 : (0 : ZMod p) ∈ D := by
    apply (zz246 _ _ _).mpr
    obtain ⟨z, hz⟩ := (show (k • B).Nonempty from hB.nsmul)
    exact mem_sub.mpr ⟨z, hz, z, hz, by ext <;> simp⟩
  have hneg : ∀ y ∈ D, -y ∈ D :=
    fun y hy => zz214 (k • B) y hy
  have hex : ∃ w : ZMod p, (zz324 w L).card = L ∧
      ∀ y ∈ D, y ∈ k • zz324 w L - k • zz324 w L → y = 0 := by
    by_cases hM : M = 0
    · refine ⟨1, zz249 1 one_ne_zero L hL, ?_⟩
      intro y hy hyQ
      apply zz120 D 1 M k L hneg hbound ?_ y hy hyQ
      intro d hd
      have hds := mem_Icc.mp hd
      omega
    · obtain ⟨w, _hw, hcard, hsep⟩ := zz31 D h0 hneg
        M k L (by omega) hbudget hL hbound
      exact ⟨w, hcard, hsep⟩
  obtain ⟨w, hQcard, hsep⟩ := hex
  let Q := zz324 w L
  obtain ⟨a, ha⟩ := zz51 B Q
  let C := A.filter (fun x => φ x - a ∈ Q)
  have hCA : C ⊆ A := filter_subset _ _
  have hslice : (B.filter (fun v => v.2 - a ∈ Q)) = zz351 C φ := by
    dsimp [B]
    ext ⟨x, y⟩
    simp only [mem_filter, zz313, C]
    constructor
    · rintro ⟨⟨hx, hxy⟩, hyQ⟩
      exact ⟨⟨hx, by simpa only [hxy] using hyQ⟩, hxy⟩
    · rintro ⟨⟨hx, hxQ⟩, hxy⟩
      exact ⟨⟨hx, hxy⟩, by simpa only [← hxy] using hxQ⟩
  have hFreiman : IsAddFreimanHom k (C : Set G) Set.univ φ := by
    apply zz41 C A hCA φ k Q a
    · intro x hx
      exact (mem_filter.mp hx).2
    · intro y hy hyQ
      exact hsep y hy hyQ
  refine ⟨C, hCA, hFreiman, ?_⟩
  have hcardB : B.card = A.card := zz297 A φ
  have hcardQ : Q.card = L := hQcard
  have hcardC : (B.filter (fun v => v.2 - a ∈ Q)).card = C.card := by
    rw [hslice, zz297]
  simpa only [hcardB, hcardQ, hcardC, ZMod.card] using ha

                                                                        
                                                            
theorem zz13 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      A.card ≤ k * (zz312
        (k • zz351 A φ - k • zz351 A φ) 0).card * C.card := by
  let B := zz351 A φ
  let D := zz312 (k • B - k • B) 0
  have hB : B.Nonempty := hA.image _
  have h0 : (0 : ZMod p) ∈ D := by
    apply (zz246 _ _ _).mpr
    obtain ⟨z, hz⟩ := (show (k • B).Nonempty from hB.nsmul)
    exact mem_sub.mpr ⟨z, hz, z, hz, by ext <;> simp⟩
  let d := D.card
  have hd : 0 < d := card_pos.mpr ⟨0, h0⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let M := (p - 1) / d
  let L := M / k + 1
  have hrem : (p - 1) % d < d := Nat.mod_lt _ hd
  have hdiv : (p - 1) % d + d * M = p - 1 := Nat.mod_add_div _ _
  have hbudget : M * d < p := by
    rw [Nat.mul_comm M d]
    omega
  have hMle : M ≤ p - 1 := Nat.div_le_self _ _
  have hL : L ≤ p := by
    have h := Nat.div_le_self M k
    dsimp [L]
    omega
  have hbound : k * (L - 1) ≤ M := by
    dsimp [L]
    have h := Nat.mod_add_div M k
    omega
  have hcover : p ≤ k * d * L := by
    have hpcover : p ≤ d * (M + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hrk : M % k < k := Nat.mod_lt _ hk
    have hdk : M % k + k * (M / k) = M := Nat.mod_add_div _ _
    have hkcover : M + 1 ≤ k * L := by
      dsimp [L]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      p ≤ d * (M + 1) := hpcover
      _ ≤ d * (k * L) := Nat.mul_le_mul_left d hkcover
      _ = k * d * L := by ring
  obtain ⟨C, hCA, hFreiman, hmass⟩ :=
    zz100 A hA φ k M L hbudget hL hbound
  refine ⟨C, hCA, hFreiman, ?_⟩
  have hmass' : A.card * L ≤ (k * d * C.card) * L := by
    calc
      A.card * L ≤ p * C.card := hmass
      _ ≤ (k * d * L) * C.card := Nat.mul_le_mul_right C.card hcover
      _ = (k * d * C.card) * L := by ring
  have hLpos : 0 < L := Nat.succ_pos _
  exact (mul_le_mul_iff_left₀ hLpos).mp hmass'

                                                                    
                                                                    
theorem zz6 (A : Finset G) (hA : A.Nonempty)
    (φ : G → ZMod p) (k : ℕ) (hk : 1 ≤ k) (K : ℚ≥0)
    (hsmall : ((zz351 A φ - zz351 A φ).card : ℚ≥0) ≤
      K * (zz351 A φ).card) :
    ∃ C ⊆ A, IsAddFreimanHom k (C : Set G) Set.univ φ ∧
      (A.card : ℚ≥0) ≤ (k : ℚ≥0) * K ^ (k + k + 1) * C.card := by
  obtain ⟨C, hCA, hFreiman, hmass⟩ := zz13 A hA φ k hk
  have hvertical := zz76 (zz351 A φ)
    (zz247 A φ) (hA.image _) K hsmall k
  have hm : (A.card : ℚ≥0) ≤ (k : ℚ≥0) *
      (zz312 (k • zz351 A φ - k • zz351 A φ) 0).card * C.card := by
    exact_mod_cast hmass
  refine ⟨C, hCA, hFreiman, hm.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvertical (by positivity)) (by positivity)

end OMA.AP4Counting
end assembled_AP4_FreimanSlice

-- Own component AP4.GraphEquivalences
section assembled_AP4_GraphEquivalences
open Finset
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H J : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J]
variable [DecidableEq G] [DecidableEq H] [DecidableEq J]

lemma zz267 (e : G ≃+ H) (A B : Finset G) :
    (A - B).image e = A.image e - B.image e := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    exact mem_sub.mpr ⟨e a, mem_image.mpr ⟨a, ha, rfl⟩,
      e b, mem_image.mpr ⟨b, hb, rfl⟩, (map_sub e a b).symm⟩
  · intro hy
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨a - b, sub_mem_sub ha hb, map_sub e a b⟩

lemma zz162 (e : G ≃+ H) (A B : Finset G) :
    (A.image e - B.image e).card = (A - B).card := by
  rw [← zz267]
  exact card_image_of_injective _ e.injective

lemma zz77 (A : Finset G) (φ : G → H) (B : Finset (G × H))
    (hB : B ⊆ zz351 A φ) : B = zz351 (B.image Prod.fst) φ := by
  ext ⟨x, y⟩
  constructor
  · intro hp
    have hφ := ((zz313 A φ x y).mp (hB hp)).2
    exact (zz313 _ φ x y).mpr ⟨mem_image.mpr ⟨(x, y), hp, rfl⟩, hφ⟩
  · intro hp
    obtain ⟨hx, hφ⟩ := (zz313 _ φ x y).mp hp
    obtain ⟨⟨a, b⟩, hab, he⟩ := mem_image.mp hx
    change a = x at he
    subst a
    have hb := ((zz313 A φ x b).mp (hB hab)).2
    have heq : b = y := hb.symm.trans hφ
    simpa only [heq] using hab

lemma zz65 (A : Finset G) (φ : G → H) (B : Finset (G × H))
    (hB : B ⊆ zz351 A φ) : B.card = (B.image Prod.fst).card := by
  have h := congrArg Finset.card (zz77 A φ B hB)
  simpa only [zz297] using h

lemma zz163 (e : H ≃+ J) (A : Finset G) (φ : G → H) :
    (zz351 A φ).image (AddEquiv.prodCongr (AddEquiv.refl G) e) =
      zz351 A (fun x => e (φ x)) := by
  ext ⟨x, y⟩
  constructor
  · intro hp
    obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hp
    change (u, e v) = (x, y) at he
    have hx : u = x := congrArg Prod.fst he
    have hy : e v = y := congrArg Prod.snd he
    subst u
    obtain ⟨hu, hv⟩ := (zz313 A φ x v).mp huv
    exact (zz313 A (fun x => e (φ x)) x y).mpr ⟨hu, (congrArg e hv).trans hy⟩
  · intro hp
    obtain ⟨hx, hy⟩ := (zz313 A (fun x => e (φ x)) x y).mp hp
    refine mem_image.mpr ⟨(x, φ x), (zz313 A φ x (φ x)).mpr ⟨hx, rfl⟩, ?_⟩
    exact Prod.ext rfl hy

end OMA.AP4Counting
end assembled_AP4_GraphEquivalences

-- Own component AP4.FreimanSize
section assembled_AP4_FreimanSize
namespace OMA.AP4Counting

                                                                     
lemma zz42 (p a d c K η : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) (hK : 0 ≤ K) (hη : 0 ≤ η)
    (hsize : η ^ 9 * p ≤ 8 * a)
    (hdiff : η ^ 72 * d ≤ 524288 * p) (hquot : K * a = d)
    (hslice : a ≤ 6 * K ^ 13 * c) :
    η ^ 1062 * p ≤ 3 * (2 : ℝ) ^ 290 * c := by
  have hprod : (η ^ 81 * K) * a ≤ 4194304 * a := by
    calc
      _ = η ^ 9 * (η ^ 72 * d) := by rw [← hquot]; ring
      _ ≤ η ^ 9 * (524288 * p) := mul_le_mul_of_nonneg_left hdiff (pow_nonneg hη _)
      _ = 524288 * (η ^ 9 * p) := by ring
      _ ≤ 524288 * (8 * a) := mul_le_mul_of_nonneg_left hsize (by norm_num)
      _ = _ := by ring
  have hk : η ^ 81 * K ≤ 4194304 := (mul_le_mul_iff_left₀ ha).mp hprod
  have hpower : (η ^ 81 * K) ^ 13 ≤ (4194304 : ℝ) ^ 13 :=
    pow_le_pow_left₀ (mul_nonneg (pow_nonneg hη _) hK) hk 13
  calc
    _ = η ^ 1053 * (η ^ 9 * p) := by ring
    _ ≤ η ^ 1053 * (8 * a) := mul_le_mul_of_nonneg_left hsize (pow_nonneg hη _)
    _ ≤ η ^ 1053 * (8 * (6 * K ^ 13 * c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hslice (by norm_num))
        (pow_nonneg hη _)
    _ = 48 * (η ^ 81 * K) ^ 13 * c := by ring
    _ ≤ 48 * (4194304 : ℝ) ^ 13 * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower (by norm_num)) hc
    _ = _ := by
      rw [show (4194304 : ℝ) = (2 : ℝ) ^ 22 by norm_num, ← pow_mul]
      change 48 * (2 : ℝ) ^ 286 * c = 3 * (2 : ℝ) ^ 290 * c
      rw [show (290 : ℕ) = 286 + 4 by rfl, pow_add, show (2 : ℝ) ^ 4 = 16 by norm_num]
      ring

lemma zz32 (δ p c : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 0 < p) (hc : 0 ≤ c)
    (hmass : (δ ^ 8 / 2) ^ 1062 * p ≤ 3 * (2 : ℝ) ^ 290 * c) :
    (δ / 2) ^ 10000 ≤ c / p := by
  have hid : (δ ^ 8 / 2) ^ 1062 = δ ^ 8496 / (2 : ℝ) ^ 1062 := by
    rw [div_pow, ← pow_mul]
  have hclean : δ ^ 8496 * p ≤ (3 * (2 : ℝ) ^ 290 * c) * (2 : ℝ) ^ 1062 := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) 1062)).mp
    simpa only [hid, div_mul_eq_mul_div] using hmass
  have hcoeffeq : (3 * (2 : ℝ) ^ 290 * c) * (2 : ℝ) ^ 1062 =
      3 * (2 : ℝ) ^ 1352 * c := by
    rw [show (1352 : ℕ) = 290 + 1062 by rfl, pow_add]
    ring
  rw [hcoeffeq] at hclean
  have hsmall : δ ^ 1504 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hδ.le hδ1 1504
  have hexponent : δ ^ 10000 ≤ δ ^ 8496 := by
    calc
      _ = δ ^ 8496 * δ ^ 1504 := by rw [← pow_add]
      _ ≤ δ ^ 8496 * 1 := mul_le_mul_of_nonneg_left hsmall (pow_nonneg hδ.le _)
      _ = _ := mul_one _
  have hcoefficient : (3 : ℝ) * 2 ^ 1352 ≤ (2 : ℝ) ^ 10000 := by
    have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ 8648 := by
      exact (by norm_num : (3 : ℝ) ≤ 2 ^ 2).trans
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 2 ≤ 8648))
    calc
      _ ≤ (2 : ℝ) ^ 8648 * 2 ^ 1352 :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [← pow_add]
  have hmain : δ ^ 10000 * p ≤ (2 : ℝ) ^ 10000 * c :=
    (mul_le_mul_of_nonneg_right hexponent hp.le).trans
      (hclean.trans (mul_le_mul_of_nonneg_right hcoefficient hc))
  apply (le_div_iff₀ hp).mpr
  have hdiv : (δ ^ 10000 * p) / (2 : ℝ) ^ 10000 ≤ c := by
    apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) 10000)).mpr
    simpa only [mul_comm] using hmain
  simpa only [div_pow, div_mul_eq_mul_div] using hdiv

end OMA.AP4Counting
end assembled_AP4_FreimanSize

-- Own component AP4.PrimeCharacters
section assembled_AP4_PrimeCharacters
open scoped ComplexConjugate

namespace OMA.AP4Counting

variable {p : ℕ} [NeZero p]

lemma zz101 (ξ x : ZMod p) :
    (AddChar.zmodAddEquiv ξ) x = ZMod.stdAddChar (ξ * x) := by
  rfl

end OMA.AP4Counting
end assembled_AP4_PrimeCharacters

-- Own component AP4.NNRatCast
section assembled_AP4_NNRatCast
namespace OMA.AP4Counting

                                                                               
lemma zz102 (a c : ℕ) (K : ℚ≥0)
    (h : (a : ℚ≥0) ≤ 6 * K ^ 13 * c) :
    (a : ℝ) ≤ 6 * (K : ℝ) ^ 13 * c := by
  exact_mod_cast h

lemma zz103 (a d : ℕ) (K : ℚ≥0)
    (h : K * (a : ℚ≥0) = (d : ℚ≥0)) :
    (K : ℝ) * (a : ℝ) = (d : ℝ) := by
  exact_mod_cast h

end OMA.AP4Counting
end assembled_AP4_NNRatCast

-- Own component AP4.InverseFreimanStructure
section assembled_AP4_InverseFreimanStructure
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {p : ℕ} [Fact p.Prime]

noncomputable local instance inverseFreimanDecidableEq : DecidableEq (ZMod p) := Classical.decEq _

                                                                         
                                                                   
set_option maxHeartbeats 400000 in
theorem zz33 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE : δ ^ 8 ≤ zz348 f) :
    ∃ (ξ : ZMod p → ZMod p) (D : Finset (ZMod p)), D.Nonempty ∧
      (δ / 2) ^ 10000 ≤ zz365 D ∧
      IsAddFreimanHom 6 (D : Set (ZMod p)) Set.univ ξ ∧
      ∀ h ∈ D, δ ^ 8 / 2 ≤ Complex.normSq
        (zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) (AddChar.zmodAddEquiv (ξ h))) := by
  obtain ⟨H, φ, C, hCH, hcoeff, hsize, hdiff⟩ :=
    zz12 f hf (δ ^ 8) (pow_pos hδ 8) hE
  simp only [ZMod.card] at hsize hdiff
  let η : ℝ := δ ^ 8 / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hCgraph : C ⊆ zz351 H φ := hCH
  let A : Finset (ZMod p) := C.image Prod.fst
  have hcard : C.card = A.card := zz65 H φ C hCgraph
  have hCr : 0 < (C.card : ℝ) := by
    have hpos : 0 < (δ ^ 8 / 2) ^ 9 * (p : ℝ) := by positivity
    linarith only [hsize, hpos]
  have hC : C.Nonempty := card_pos.mp (by exact_mod_cast hCr)
  have hA : A.Nonempty := hC.image _
  have hAr : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hAn : 0 < (A.card : ℚ≥0) := by exact_mod_cast hA.card_pos
  let e : AddChar (ZMod p) ℂ ≃+ ZMod p := AddChar.zmodAddEquiv.symm
  let E : (ZMod p × AddChar (ZMod p) ℂ) ≃+ (ZMod p × ZMod p) :=
    AddEquiv.prodCongr (AddEquiv.refl (ZMod p)) e
  let ξ : ZMod p → ZMod p := fun h => e (φ h)
  have himage : C.image E = zz351 A ξ := by
    rw [zz77 H φ C hCgraph]
    exact zz163 e A φ
  have hdc : (zz351 A ξ - zz351 A ξ).card = (C - C).card := by
    rw [← himage]
    exact zz162 E C C
  let K : ℚ≥0 := ((zz351 A ξ - zz351 A ξ).card : ℚ≥0) / (A.card : ℚ≥0)
  have hsmall : ((zz351 A ξ - zz351 A ξ).card : ℚ≥0) ≤
      K * (zz351 A ξ).card := by
    rw [zz297]
    exact le_of_eq (div_mul_cancel₀ _ (ne_of_gt hAn)).symm
  obtain ⟨D, hDA, hFreiman, hmass⟩ :=
    zz6 A hA ξ 6 (by decide) K hsmall
  change (A.card : ℚ≥0) ≤ 6 * K ^ 13 * D.card at hmass
  have hmassR : (A.card : ℝ) ≤ 6 * (K : ℝ) ^ 13 * (D.card : ℝ) :=
    zz102 A.card D.card K hmass
  have hquotN : K * (A.card : ℚ≥0) = ((C - C).card : ℚ≥0) := by
    dsimp [K]
    rw [div_mul_cancel₀ _ (ne_of_gt hAn), hdc]
  have hquot : (K : ℝ) * (A.card : ℝ) = ((C - C).card : ℝ) :=
    zz103 A.card (C - C).card K hquotN
  have hraw : (δ ^ 8 / 2) ^ 1062 * (p : ℝ) ≤ 3 * (2 : ℝ) ^ 290 * (D.card : ℝ) :=
    zz42 (p : ℝ) (A.card : ℝ) ((C - C).card : ℝ) (D.card : ℝ)
      (K : ℝ) (δ ^ 8 / 2) hAr (Nat.cast_nonneg _) (by positivity) hη.le
      (by simpa only [hcard, ZMod.card] using hsize)
      (by simpa only [ZMod.card] using hdiff) hquot hmassR
  have hden := zz32 δ (p : ℝ) (D.card : ℝ) hδ hδ1 hp
    (Nat.cast_nonneg _) hraw
  have hDr : 0 < (D.card : ℝ) := lt_of_lt_of_le
    (mul_pos (pow_pos (div_pos hδ (by norm_num)) 10000) hp) ((le_div_iff₀ hp).mp hden)
  have hD : D.Nonempty := card_pos.mp (by exact_mod_cast hDr)
  refine ⟨ξ, D, hD, by simpa only [zz309, ZMod.card] using hden, hFreiman, ?_⟩
  intro h hh
  have hAH : A ⊆ H := by
    intro a ha
    obtain ⟨⟨x, y⟩, hxy, he⟩ := mem_image.mp ha
    have hx := ((zz313 H φ x y).mp (hCgraph hxy)).1
    change x = a at he
    simpa only [he] using hx
  have he : (AddChar.zmodAddEquiv (ξ h) : AddChar (ZMod p) ℂ) = φ h := by
    exact (AddChar.zmodAddEquiv : ZMod p ≃+ AddChar (ZMod p) ℂ).apply_symm_apply _
  rw [he]
  simpa only [zz356] using hcoeff h (hAH (hDA hh))

end OMA.AP4Counting
end assembled_AP4_InverseFreimanStructure

-- Own component AP4.FiniteSampling
section assembled_AP4_FiniteSampling
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I] [Nonempty I]

noncomputable def zz352 (g : I → ℝ) (m : ℕ) (s : Fin m → I) : ℝ :=
  ∑ i : Fin m, g (s i)

end OMA.AP4Counting
end assembled_AP4_FiniteSampling

-- Own component AP4.SamplingVariance
section assembled_AP4_SamplingVariance
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I] [Nonempty I]

lemma zz229 (g : I → ℝ) :
    (𝔼 a : I, (g a - (𝔼 b : I, g b))) = 0 := by
  rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]

lemma zz230 (g : I → ℝ) (m : ℕ) (s : Fin m → I) :
    zz352 (fun a => g a - (𝔼 b : I, g b)) m s =
      zz352 g m s - (m : ℝ) * (𝔼 b : I, g b) := by
  simp only [zz352, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

noncomputable def zz359 (g : I → ℝ) (m : ℕ) (s : Fin m → I) : ℝ :=
  𝔼 i : Fin m, g (s i)

lemma zz250 (g : I → ℝ) (m : ℕ) (hm : 0 < m) (s : Fin m → I) :
    zz359 g m s - (𝔼 b : I, g b) =
      zz352 (fun a => g a - (𝔼 b : I, g b)) m s / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  rw [zz230, zz359, Fintype.expect_eq_sum_div_card]
  simp only [Fintype.card_fin]
  change zz352 g m s / (m : ℝ) - _ = _
  field_simp
  <;> ring

                                                                                       
end OMA.AP4Counting
end assembled_AP4_SamplingVariance

-- Own component AP4.GoodSamples
section assembled_AP4_GoodSamples
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

                                                                      
                                                       
lemma zz43 {I : Type*} [Fintype I]
    (f : I → ℝ) (M : ℝ) (hM0 : 0 ≤ M) (hf : ∀ i, 0 ≤ f i)
    (hmean : (𝔼 i : I, f i) ≤ M) :
    Fintype.card I ≤ 2 * (univ.filter (fun i => f i ≤ 2 * M)).card := by
  by_cases hM : M = 0
  · have hzero : (𝔼 i : I, f i) = 0 := le_antisymm
      (by simpa only [hM] using hmean) (expect_nonneg (fun i _ => hf i))
    have hpoint : ∀ i : I, f i = 0 := fun i =>
      (expect_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp hzero i (mem_univ i)
    have hall : univ.filter (fun i => f i ≤ 2 * M) = (univ : Finset I) := by
      ext i
      simp [hM, hpoint]
    rw [hall, card_univ]
    omega
  · have hMpos : 0 < M := lt_of_le_of_ne hM0 (fun he => hM he.symm)
    let good := univ.filter (fun i => f i ≤ 2 * M)
    let bad := (univ : Finset I) \ good
    have hBlow : (bad.card : ℝ) * (2 * M) ≤ ∑ i : I, f i := by
      calc
        _ = ∑ _i ∈ bad, 2 * M := by simp
        _ ≤ ∑ i ∈ bad, f i := by
          apply sum_le_sum
          intro i hi
          have hnot : i ∉ good := (mem_sdiff.mp hi).2
          have hlt : 2 * M < f i := by
            simpa only [good, mem_filter, mem_univ, true_and, not_le] using hnot
          exact hlt.le
        _ ≤ ∑ i : I, f i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => hf i)
    have htotal : (∑ i : I, f i) ≤ M * Fintype.card I := by
      calc
        _ = (Fintype.card I : ℝ) * (𝔼 i : I, f i) := (Fintype.card_mul_expect f).symm
        _ ≤ (Fintype.card I : ℝ) * M :=
          mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
        _ = _ := by ring
    have hBbound : 2 * (bad.card : ℝ) ≤ Fintype.card I := by
      by_contra! hgap
      have hp : 0 < M * (2 * (bad.card : ℝ) - Fintype.card I) :=
        mul_pos hMpos (sub_pos.mpr hgap)
      nlinarith only [hBlow, htotal, hp]
    have hpartition : bad.card + good.card = Fintype.card I := by
      simpa only [bad, card_univ] using card_sdiff_add_card_eq_card (subset_univ good)
    have hpartitionR : (bad.card : ℝ) + (good.card : ℝ) = Fintype.card I := by
      exact_mod_cast hpartition
    have hgoodR : (Fintype.card I : ℝ) ≤ 2 * (good.card : ℝ) := by
      linarith only [hBbound, hpartitionR]
    change Fintype.card I ≤ 2 * good.card
    exact_mod_cast hgoodR

end OMA.AP4Counting
end assembled_AP4_GoodSamples

-- Own component AP4.SamplingConvolution
section assembled_AP4_SamplingConvolution
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz298 (A : Finset G) (g : G → ℝ) (x : G) : ℝ :=
  𝔼 a : ↥A, g (x - a.val)

noncomputable def zz268 (A : Finset G) (g : G → ℝ)
    (m : ℕ) (s : Fin m → ↥A) (x : G) : ℝ :=
  zz359 (fun a : ↥A => g (x - a.val)) m s

end OMA.AP4Counting
end assembled_AP4_SamplingConvolution

-- Own component AP4.CrootTupleCover
section assembled_AP4_CrootTupleCover
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

lemma zz164 {I J : Type*} [DecidableEq J]
    (D : Finset I) (Y : Finset J) (hY : Y.Nonempty) (f : I → J)
    (hf : ∀ x ∈ D, f x ∈ Y) :
    ∃ y ∈ Y, D.card ≤ Y.card * (D.filter (fun x => f x = y)).card := by
  obtain ⟨y, hy, hmax⟩ := exists_max_image Y
    (fun y => (D.filter (fun x => f x = y)).card) hY
  refine ⟨y, hy, ?_⟩
  calc
    D.card = ∑ y ∈ Y, (D.filter (fun x => f x = y)).card := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _y ∈ Y, (D.filter (fun x => f x = y)).card := sum_le_sum (fun z hz => hmax z hz)
    _ = _ := by simp

                                                                            
                                        
theorem zz44 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (m : ℕ) (F : Finset (Fin m → ↥A)) :
    ∃ (u : Fin m → G) (T : Finset G), T ⊆ S ∧
      S.card * F.card ≤ (S + A).card ^ m * T.card ∧
      ∀ t ∈ T, ∃ s ∈ F, ∀ i, u i = t + (s i).val := by
  let D := S ×ˢ F
  let Y := Fintype.piFinset (fun _ : Fin m => S + A)
  let shiftTuple : G × (Fin m → ↥A) → (Fin m → G) := fun p i => p.1 + (p.2 i).val
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨t₀, ht₀⟩ := hS
  have hY : Y.Nonempty := ⟨fun _ => t₀ + a₀,
    Fintype.mem_piFinset.mpr (fun _ => add_mem_add ht₀ ha₀)⟩
  have hmap : ∀ p ∈ D, shiftTuple p ∈ Y := by
    intro p hp
    apply Fintype.mem_piFinset.mpr
    intro i
    exact add_mem_add (mem_product.mp hp).1 (p.2 i).property
  obtain ⟨u, _huY, hcount⟩ := zz164 D Y hY shiftTuple hmap
  let K := D.filter (fun p => shiftTuple p = u)
  let T := K.image Prod.fst
  have hTS : T ⊆ S := by
    intro t ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    have h : p.1 ∈ S := (mem_product.mp (mem_filter.mp hp).1).1
    exact he ▸ h
  have hinj : Set.InjOn Prod.fst (K : Set (G × (Fin m → ↥A))) := by
    rintro ⟨t, s⟩ hp ⟨t', s'⟩ hq he
    change t = t' at he
    subst t'
    apply Prod.ext
    · rfl
    · funext i
      apply Subtype.ext
      have hp' := congrFun (mem_filter.mp hp).2 i
      have hq' := congrFun (mem_filter.mp hq).2 i
      change t + (s i).val = u i at hp'
      change t + (s' i).val = u i at hq'
      exact add_left_cancel (hp'.trans hq'.symm)
  have hKcard : T.card = K.card := card_image_of_injOn hinj
  refine ⟨u, T, hTS, ?_, ?_⟩
  · change D.card ≤ Y.card * K.card at hcount
    have hYcard : Y.card = (S + A).card ^ m := Fintype.card_piFinset_const _ _
    simpa only [D, card_product, hYcard, ← hKcard] using hcount
  · intro t ht
    obtain ⟨p, hp, he⟩ := mem_image.mp ht
    refine ⟨p.2, (mem_product.mp (mem_filter.mp hp).1).2, ?_⟩
    intro i
    have h := congrFun (mem_filter.mp hp).2 i
    change p.1 + (p.2 i).val = u i at h
    rw [he] at h
    exact h.symm

end OMA.AP4Counting
end assembled_AP4_CrootTupleCover

-- Own component AP4.CrootTransport
section assembled_AP4_CrootTransport
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

lemma zz281 (u v : ℝ) (r : ℕ) :
    (u - v) ^ (2 * r) ≤ (2 : ℝ) ^ (2 * r) * (u ^ (2 * r) + v ^ (2 * r)) := by
  have hnonneg (z : ℝ) : 0 ≤ z ^ (2 * r) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg z) r
  have habs (z : ℝ) : |z| ^ (2 * r) = z ^ (2 * r) := by
    simp only [pow_mul, sq_abs]
  have hdist : |u - v| ≤ 2 * max |u| |v| := by
    have htri : |u - v| ≤ |u| + |v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le u (-v)
    linarith only [htri, le_max_left |u| |v|, le_max_right |u| |v|]
  have hp := pow_le_pow_left₀ (abs_nonneg (u - v)) hdist (2 * r)
  rw [habs (u - v), mul_pow] at hp
  have hmax : (max |u| |v|) ^ (2 * r) ≤ u ^ (2 * r) + v ^ (2 * r) := by
    rcases le_total |u| |v| with h | h
    · rw [max_eq_right h, habs v]
      linarith only [hnonneg u]
    · rw [max_eq_left h, habs u]
      linarith only [hnonneg v]
  exact hp.trans (mul_le_mul_of_nonneg_left hmax (pow_nonneg (by norm_num) _))

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz325 (g : G → ℝ) {m : ℕ} (u : Fin m → G) (x : G) : ℝ :=
  𝔼 i : Fin m, g (x - u i)

lemma zz140 (A : Finset G) (g : G → ℝ) (m : ℕ)
    (s : Fin m → ↥A) (u : Fin m → G) (t : G)
    (hu : ∀ i, u i = t + (s i).val) (x : G) :
    zz325 g u (x + t) = zz268 A g m s x := by
  unfold zz325 zz268 zz359
  apply expect_congr rfl
  intro i _
  congr 1
  rw [hu i]
  abel

lemma zz104 (A : Finset G) (g : G → ℝ) (m n : ℕ)
    (s : Fin m → ↥A) (u : Fin m → G) (t : G)
    (hu : ∀ i, u i = t + (s i).val) :
    (𝔼 x : G, (zz325 g u x - zz298 A g (x - t)) ^ n) =
      𝔼 x : G, (zz268 A g m s x - zz298 A g x) ^ n := by
  calc
    _ = 𝔼 x : G, (zz325 g u (x + t) - zz298 A g ((x + t) - t)) ^ n :=
      (Fintype.expect_equiv (Equiv.addRight t)
        (fun x : G => (zz325 g u (x + t) - zz298 A g ((x + t) - t)) ^ n)
        (fun x : G => (zz325 g u x - zz298 A g (x - t)) ^ n)
        (fun _ => rfl)).symm
    _ = _ := by
      apply expect_congr rfl
      intro x _
      rw [zz140 A g m s u t hu]
      simp

variable [DecidableEq G]

                                                                                  
theorem zz231 (A S : Finset G) (hA : A.Nonempty) (hS : S.Nonempty)
    (g : G → ℝ) (m r : ℕ) (F : Finset (Fin m → ↥A)) (B : ℝ)
    (hF : ∀ s ∈ F,
      (𝔼 x : G, (zz268 A g m s x - zz298 A g x) ^ (2 * r)) ≤ B) :
    ∃ T ⊆ S, S.card * F.card ≤ (S + A).card ^ m * T.card ∧
      ∀ d ∈ T - T,
        (𝔼 x : G, (zz298 A g (x + d) - zz298 A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 1) * B := by
  obtain ⟨u, T, hTS, hcard, hwitness⟩ := zz44 A S hA hS m F
  have herror (t : G) (ht : t ∈ T) :
      (𝔼 x : G, (zz325 g u x - zz298 A g (x - t)) ^ (2 * r)) ≤ B := by
    obtain ⟨s, hs, hu⟩ := hwitness t ht
    rw [zz104 A g m (2 * r) s u t hu]
    exact hF s hs
  have hpair (t t' : G) (ht : t ∈ T) (ht' : t' ∈ T) :
      (𝔼 x : G, (zz298 A g (x - t') - zz298 A g (x - t)) ^ (2 * r)) ≤
        (2 : ℝ) ^ (2 * r + 1) * B := by
    calc
      _ ≤ 𝔼 x : G, (2 : ℝ) ^ (2 * r) *
          ((zz325 g u x - zz298 A g (x - t)) ^ (2 * r) +
            (zz325 g u x - zz298 A g (x - t')) ^ (2 * r)) := by
        apply expect_le_expect
        intro x _
        have he : zz298 A g (x - t') - zz298 A g (x - t) =
            (zz325 g u x - zz298 A g (x - t)) -
              (zz325 g u x - zz298 A g (x - t')) := by ring
        rw [he]
        exact zz281 _ _ r
      _ = (2 : ℝ) ^ (2 * r) *
          ((𝔼 x : G, (zz325 g u x - zz298 A g (x - t)) ^ (2 * r)) +
            (𝔼 x : G, (zz325 g u x - zz298 A g (x - t')) ^ (2 * r))) := by
        rw [← mul_expect, expect_add_distrib]
      _ ≤ (2 : ℝ) ^ (2 * r) * (B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add (herror t ht) (herror t' ht'))
          (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (2 * r + 1) * B := by rw [pow_succ]; ring
  refine ⟨T, hTS, hcard, ?_⟩
  intro d hd
  obtain ⟨t, ht, t', ht', rfl⟩ := mem_sub.mp hd
  have he :
      (𝔼 x : G, (zz298 A g (x + (t - t')) - zz298 A g x) ^ (2 * r)) =
        𝔼 x : G, (zz298 A g (x - t') - zz298 A g (x - t)) ^ (2 * r) := by
    apply Fintype.expect_equiv (Equiv.addRight t)
    intro x
    change (zz298 A g (x + (t - t')) - zz298 A g x) ^ (2 * r) =
      (zz298 A g ((x + t) - t') - zz298 A g ((x + t) - t)) ^ (2 * r)
    have hx : (x + t) - t' = x + (t - t') := by abel
    rw [hx]
    simp
  rw [he]
  exact hpair t t' ht ht'

end OMA.AP4Counting
end assembled_AP4_CrootTransport

-- Own component AP4.FiniteResampling
section assembled_AP4_FiniteResampling
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {I J : Type*} [DecidableEq J]

def zz232 (j : J) : ((J → I) × I) ≃ ((J → I) × I) where
  toFun p := (Function.update p.1 j p.2, p.1 j)
  invFun p := (Function.update p.1 j p.2, p.1 j)
  left_inv p := by
    obtain ⟨s, a⟩ := p
    apply Prod.ext
    · funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp only [Function.update_of_ne hk]
    · simp
  right_inv p := by
    obtain ⟨s, a⟩ := p
    apply Prod.ext
    · funext k
      by_cases hk : k = j
      · subst k
        simp
      · simp only [Function.update_of_ne hk]
    · simp

variable [Fintype I] [Nonempty I] [Fintype J]

lemma zz105 (j : J) (F : (J → I) → ℝ) :
    (𝔼 s : J → I, F s) = 𝔼 s : J → I, 𝔼 a : I, F (Function.update s j a) := by
  have he := Fintype.expect_equiv (zz232 (I := I) j)
    (fun p : (J → I) × I => F (Function.update p.1 j p.2))
    (fun p : (J → I) × I => F p.1) (fun _ => rfl)
  calc
    _ = 𝔼 p : (J → I) × I, F p.1 := by
      have hp := zz294 (fun (s : J → I) (_a : I) => F s)
      simpa only [Fintype.expect_const] using hp.symm
    _ = 𝔼 p : (J → I) × I, F (Function.update p.1 j p.2) := he.symm
    _ = _ := zz294 (fun s a => F (Function.update s j a))

lemma zz45 (j : J) (g : I → ℝ)
    (hg : (𝔼 a : I, g a) = 0) (F : (J → I) → ℝ)
    (hF : ∀ s a, F (Function.update s j a) = F s) :
    (𝔼 s : J → I, g (s j) * F s) = 0 := by
  rw [zz105 j]
  calc
    _ = 𝔼 s : J → I, 𝔼 a : I, g a * F s := by
      apply expect_congr rfl
      intro s _
      apply expect_congr rfl
      intro a _
      rw [Function.update_self, hF]
    _ = 𝔼 s : J → I, (𝔼 a : I, g a) * F s := by
      apply expect_congr rfl
      intro s _
      exact (expect_mul _ _ _).symm
    _ = 0 := by simp [hg]

                                                                                  
lemma zz16 {T : Type*} [Fintype T] [DecidableEq T]
    (η : T → J) (t : T) (hsingle : ∀ u, η u = η t → u = t)
    (g : I → ℝ) (hg : (𝔼 a : I, g a) = 0) :
    (𝔼 s : J → I, ∏ u : T, g (s (η u))) = 0 := by
  let F : (J → I) → ℝ := fun s => ∏ u ∈ (univ : Finset T).erase t, g (s (η u))
  have hfactor (s : J → I) : (∏ u : T, g (s (η u))) = g (s (η t)) * F s :=
    (mul_prod_erase univ (fun u => g (s (η u))) (mem_univ t)).symm
  have hF (s : J → I) (a : I) : F (Function.update s (η t) a) = F s := by
    apply prod_congr rfl
    intro u hu
    have hne : η u ≠ η t := fun he => (mem_erase.mp hu).1 (hsingle u he)
    rw [Function.update_of_ne hne]
  calc
    _ = 𝔼 s : J → I, g (s (η t)) * F s := by
      apply expect_congr rfl
      intro s _
      exact hfactor s
    _ = 0 := zz45 (η t) g hg F hF

end OMA.AP4Counting
end assembled_AP4_FiniteResampling

-- Own component AP4.EvenMomentCount
section assembled_AP4_EvenMomentCount
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

def zz269 {T J : Type*} (η : T → J) : Prop :=
  ¬ ∃ t, ∀ u, η u = η t → u = t

lemma zz141 (m r : ℕ) (η : Fin (2 * r) → Fin m)
    (hη : zz269 η) : (univ.image η).card ≤ r := by
  let R := (univ : Finset (Fin (2 * r))).image η
  have hother (t : Fin (2 * r)) : ∃ u, η u = η t ∧ u ≠ t := by
    by_contra h
    apply hη
    refine ⟨t, ?_⟩
    intro u hu
    by_contra hun
    exact h ⟨u, hu, hun⟩
  have hfiber (i : Fin m) (hi : i ∈ R) :
      2 ≤ ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card := by
    obtain ⟨t, _ht, rfl⟩ := mem_image.mp hi
    obtain ⟨u, hu, hne⟩ := hother t
    have hne' : t ≠ u := fun he => hne he.symm
    have hsub : ({t, u} : Finset (Fin (2 * r))) ⊆
        univ.filter (fun v => η v = η t) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, hu⟩
    have hc : ({t, u} : Finset (Fin (2 * r))).card = 2 := by simp [hne']
    exact hc.symm.trans_le (card_le_card hsub)
  have htotal : (∑ i ∈ R, ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card) =
      2 * r := by
    have h := card_eq_sum_card_fiberwise (f := η) (s := univ) (t := R)
      (fun t _ => mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    simpa only [card_univ, Fintype.card_fin] using h.symm
  have hbound : 2 * R.card ≤ 2 * r := by
    calc
      _ = ∑ _i ∈ R, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ i ∈ R, ((univ : Finset (Fin (2 * r))).filter (fun t => η t = i)).card :=
        sum_le_sum (fun i hi => hfiber i hi)
      _ = _ := htotal
  change R.card ≤ r
  omega

lemma zz24 {T J : Type*} [Fintype T] [Nonempty T]
    [DecidableEq J] (η : T → J) (r : ℕ) (hcard : (univ.image η).card ≤ r) :
    ∃ (ξ : Fin r → J) (κ : T → Fin r), ∀ t, ξ (κ t) = η t := by
  let R := (univ : Finset T).image η
  let t₀ : T := Classical.choice inferInstance
  letI : Nonempty ↥R := ⟨⟨η t₀, mem_image.mpr ⟨t₀, mem_univ _, rfl⟩⟩⟩
  obtain ⟨e⟩ : Nonempty (↥R ↪ Fin r) := Function.Embedding.nonempty_of_card_le
    (by simpa only [R, Fintype.card_coe, Fintype.card_fin] using hcard)
  let ξ : Fin r → J := fun j => (Function.invFun e j).val
  let κ : T → Fin r := fun t => e ⟨η t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩
  refine ⟨ξ, κ, ?_⟩
  intro t
  have hi := Function.leftInverse_invFun e.injective
    (⟨η t, mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩ : ↥R)
  exact congrArg Subtype.val hi

                                                                                         
theorem zz78 (m r : ℕ) (hr : 0 < r) :
    (univ.filter (fun η : Fin (2 * r) → Fin m => zz269 η)).card ≤
      m ^ r * r ^ (2 * r) := by
  letI : Nonempty (Fin (2 * r)) := ⟨⟨0, by omega⟩⟩
  let P := univ.filter (fun η : Fin (2 * r) → Fin m => zz269 η)
  let V := (univ : Finset ((Fin r → Fin m) × (Fin (2 * r) → Fin r)))
  let compose : ((Fin r → Fin m) × (Fin (2 * r) → Fin r)) → (Fin (2 * r) → Fin m) :=
    fun p => p.1 ∘ p.2
  have hsub : P ⊆ V.image compose := by
    intro η hη
    have hs : zz269 η := (mem_filter.mp hη).2
    obtain ⟨ξ, κ, hfac⟩ := zz24 η r
      (zz141 m r η hs)
    exact mem_image.mpr ⟨(ξ, κ), mem_univ _, funext hfac⟩
  calc
    P.card ≤ (V.image compose).card := card_le_card hsub
    _ ≤ V.card := card_image_le
    _ = m ^ r * r ^ (2 * r) := by simp only [V, card_univ, Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin]

end OMA.AP4Counting
end assembled_AP4_EvenMomentCount

-- Own component AP4.EvenMomentBound
section assembled_AP4_EvenMomentBound
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {I : Type*} [Fintype I] [Nonempty I]

lemma zz165 {T J : Type*} [Fintype T] [DecidableEq T]
    [Fintype J] [DecidableEq J] (η : T → J) (g : I → ℝ)
    (hg0 : (𝔼 a : I, g a) = 0) (hg : ∀ a, |g a| ≤ 1) :
    (𝔼 s : J → I, ∏ u : T, g (s (η u))) ≤ if zz269 η then 1 else 0 := by
  by_cases hs : zz269 η
  · rw [if_pos hs]
    apply expect_le univ_nonempty
    intro s _
    calc
      _ ≤ |∏ u : T, g (s (η u))| := le_abs_self _
      _ = ∏ u : T, |g (s (η u))| := abs_prod _ _
      _ ≤ 1 := prod_le_one (fun _ _ => abs_nonneg _) (fun u _ => hg (s (η u)))
  · have hex : ∃ t, ∀ u, η u = η t → u = t := by
      simpa only [zz269, not_not] using hs
    obtain ⟨t, ht⟩ := hex
    rw [if_neg hs]
    exact le_of_eq (zz16 η t ht g hg0)

                                                                                          
theorem zz106 (g : I → ℝ)
    (hg0 : (𝔼 a : I, g a) = 0) (hg : ∀ a, |g a| ≤ 1)
    (m r : ℕ) (hr : 0 < r) :
    (𝔼 s : Fin m → I, zz352 g m s ^ (2 * r)) ≤
      (m : ℝ) ^ r * (r : ℝ) ^ (2 * r) := by
  simp_rw [zz352, Fintype.sum_pow]
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ η : Fin (2 * r) → Fin m, if zz269 η then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro η _
      exact zz165 η g hg0 hg
    _ = ((univ.filter (fun η : Fin (2 * r) → Fin m => zz269 η)).card : ℝ) :=
      sum_boole _ _
    _ ≤ (m : ℝ) ^ r * (r : ℝ) ^ (2 * r) := by
      exact_mod_cast zz78 m r hr

lemma zz66 (g : I → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    ∀ a, |g a - (𝔼 b : I, g b)| ≤ 1 := by
  have h0 : 0 ≤ 𝔼 a : I, g a := expect_nonneg (fun a _ => (hg a).1)
  have h1 : (𝔼 a : I, g a) ≤ 1 := expect_le univ_nonempty (fun a _ => (hg a).2)
  intro a
  apply abs_le.mpr
  constructor <;> linarith only [h0, h1, (hg a).1, (hg a).2]

                                                                            
                                                                             
theorem zz142 (g : I → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (𝔼 s : Fin m → I, (zz359 g m s - (𝔼 a : I, g a)) ^ (2 * r)) ≤
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp_rw [zz250 g m hm, div_pow]
  rw [← expect_div]
  calc
    _ ≤ ((m : ℝ) ^ r * (r : ℝ) ^ (2 * r)) / (m : ℝ) ^ (2 * r) :=
      div_le_div_of_nonneg_right
        (zz106 (fun a => g a - (𝔼 b : I, g b))
          (zz229 g) (zz66 g hg) m r hr)
        (pow_nonneg (Nat.cast_nonneg m) _)
    _ = _ := by
      simp only [div_pow, ← pow_mul, two_mul, pow_add]
      field_simp
      <;> ring

end OMA.AP4Counting
end assembled_AP4_EvenMomentBound

-- Own component AP4.SamplingEvenConvolution
section assembled_AP4_SamplingEvenConvolution
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz282 (A : Finset G) (g : G → ℝ)
    (m r : ℕ) (s : Fin m → ↥A) : ℝ :=
  𝔼 x : G, (zz268 A g m s x - zz298 A g x) ^ (2 * r)

lemma zz143 (A : Finset G) (g : G → ℝ)
    (m r : ℕ) (s : Fin m → ↥A) : 0 ≤ zz282 A g m r s := by
  apply expect_nonneg
  intro x _
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) r

theorem zz121 (A : Finset G) (hA : A.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    (𝔼 s : Fin m → ↥A, zz282 A g m r s) ≤
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  unfold zz282 zz268 zz298
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro x _
  exact zz142 (fun a : ↥A => g (x - a.val))
    (fun a => hg (x - a.val)) m r hm hr

noncomputable def zz193 (A : Finset G) (g : G → ℝ) (m r : ℕ) :
    Finset (Fin m → ↥A) :=
  univ.filter (fun s => zz282 A g m r s ≤ 2 * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r)

theorem zz79 (A : Finset G) (hA : A.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    A.card ^ m ≤ 2 * (zz193 A g m r).card := by
  have hM0 : 0 ≤ ((r : ℝ) ^ 2 / (m : ℝ)) ^ r :=
    pow_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg m)) r
  have h := zz43 (zz282 A g m r)
    (((r : ℝ) ^ 2 / (m : ℝ)) ^ r) hM0 (zz143 A g m r)
    (zz121 A hA g hg m r hm hr)
  simpa only [zz193, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using h

end OMA.AP4Counting
end assembled_AP4_SamplingEvenConvolution

-- Own component AP4.CrootAlmostPeriods
section assembled_AP4_CrootAlmostPeriods
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

                                                                       
                                                                             
                                              
theorem zz34 (A S : Finset G)
    (hA : A.Nonempty) (hS : S.Nonempty) (g : G → ℝ)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    ∃ T ⊆ S, T.Nonempty ∧
      S.card * A.card ^ m ≤ 2 * (S + A).card ^ m * T.card ∧
      ∀ d ∈ T - T,
        (𝔼 x : G, (zz298 A g (x + d) - zz298 A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  let F := zz193 A g m r
  let D : ℝ := ((r : ℝ) ^ 2 / (m : ℝ)) ^ r
  have hF : ∀ s ∈ F,
      (𝔼 x : G, (zz268 A g m s x - zz298 A g x) ^ (2 * r)) ≤ 2 * D := by
    intro s hs
    exact (mem_filter.mp hs).2
  obtain ⟨T, hTS, hcard, hperiod⟩ := zz231 A S hA hS g m r F (2 * D) hF
  have hgood : A.card ^ m ≤ 2 * F.card := zz79 A hA g hg m r hm hr
  have hmass : S.card * A.card ^ m ≤ 2 * (S + A).card ^ m * T.card := by
    calc
      _ ≤ S.card * (2 * F.card) := Nat.mul_le_mul_left S.card hgood
      _ = 2 * (S.card * F.card) := by ring
      _ ≤ 2 * ((S + A).card ^ m * T.card) := Nat.mul_le_mul_left 2 hcard
      _ = _ := by ring
  have hT : T.Nonempty := by
    apply card_pos.mp
    by_contra h
    have hz : T.card = 0 := Nat.eq_zero_of_not_pos h
    have hh := hmass
    rw [hz, mul_zero] at hh
    have hp : 0 < S.card * A.card ^ m :=
      mul_pos (card_pos.mpr hS) (pow_pos (card_pos.mpr hA) m)
    exact (Nat.not_le_of_gt hp) hh
  refine ⟨T, hTS, hT, hmass, ?_⟩
  intro d hd
  have he : (2 : ℝ) ^ (2 * r + 1) * (2 * D) = (2 : ℝ) ^ (2 * r + 2) * D := by
    simp only [pow_succ]
    ring
  simpa only [he] using hperiod d hd

                                                                           
                                           
end OMA.AP4Counting
end assembled_AP4_CrootAlmostPeriods

-- Own component AP4.CrootDensity
section assembled_AP4_CrootDensity
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz166 (A : Finset K) (hA : A.Nonempty) : 0 < zz365 A := by
  rw [zz309]
  exact div_pos (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast Fintype.card_pos)

lemma zz215 (A T : Finset K) (m : ℕ)
    (hm : Fintype.card K * A.card ^ m ≤ 2 * (Fintype.card K) ^ m * T.card) :
    zz365 A ^ m ≤ 2 * zz365 T := by
  have hq : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  have hreal : (Fintype.card K : ℝ) * (A.card : ℝ) ^ m ≤
      2 * (Fintype.card K : ℝ) ^ m * (T.card : ℝ) := by exact_mod_cast hm
  have hqn : (Fintype.card K : ℝ) ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hq)
  have hleft : ((Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ m) * zz365 A ^ m =
      (Fintype.card K : ℝ) * (A.card : ℝ) ^ m := by
    rw [zz309, div_pow]
    calc
      _ = (Fintype.card K : ℝ) *
          (((A.card : ℝ) ^ m / (Fintype.card K : ℝ) ^ m) * (Fintype.card K : ℝ) ^ m) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hqn]
  have hright : ((Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ m) * (2 * zz365 T) =
      2 * (Fintype.card K : ℝ) ^ m * (T.card : ℝ) := by
    rw [zz309]
    calc
      _ = 2 * (Fintype.card K : ℝ) ^ m *
          (((T.card : ℝ) / (Fintype.card K : ℝ)) * (Fintype.card K : ℝ)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hq)]
  apply (mul_le_mul_iff_right₀ (mul_pos hq (pow_pos hq m))).mp
  rw [hleft, hright]
  exact hreal

                                                                     
theorem zz167 (A : Finset K) (hA : A.Nonempty)
    (g : K → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) :
    ∃ T : Finset K, T.Nonempty ∧ zz365 A ^ m ≤ 2 * zz365 T ∧
      ∀ d ∈ T - T,
        (𝔼 x : K, (zz298 A g (x + d) - zz298 A g x) ^ (2 * r)) ≤
          (2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r := by
  obtain ⟨T, _hTS, hT, hcard, hperiod⟩ := zz34
    A univ hA univ_nonempty g hg m r hm hr
  have hsum : (univ : Finset K) + A = univ := by
    ext x
    constructor
    · intro _; exact mem_univ _
    · intro _
      obtain ⟨a, ha⟩ := hA
      exact mem_add.mpr ⟨x - a, mem_univ _, a, ha, sub_add_cancel x a⟩
  simp only [hsum, card_univ] at hcard
  exact ⟨T, hT, zz215 A T m hcard, hperiod⟩

end OMA.AP4Counting
end assembled_AP4_CrootDensity

-- Own component AP4.RieszDefs
section assembled_AP4_RieszDefs
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz335 (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  𝔼 a : ↥A, χ a.val

noncomputable def zz360 (A : Finset G) (Λ : Finset (AddChar G ℂ)) (c : ℝ)
    (χ : AddChar G ℂ) : ℂ :=
  if χ ∈ Λ then (c : ℂ) * conj (zz335 A χ) else 0

noncomputable def zz341 (A : Finset G) (Λ : Finset (AddChar G ℂ)) (c : ℝ) (x : G) : ℝ :=
  ∏ χ : AddChar G ℂ, (1 + (zz360 A Λ c χ * χ x).re)

lemma zz122 (A : Finset G) (hA : A.Nonempty) (χ : AddChar G ℂ) :
    ‖zz335 A χ‖ ≤ 1 := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  calc
    _ ≤ 𝔼 a : ↥A, ‖χ a.val‖ := zz182 _
    _ = 1 := by simp only [χ.norm_apply, Fintype.expect_const]

lemma zz270 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (χ : AddChar G ℂ) :
    ‖zz360 A Λ c χ‖ ≤ c := by
  by_cases hχ : χ ∈ Λ
  · rw [zz360, if_pos hχ, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc, Complex.norm_conj]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (zz122 A hA χ) hc
  · simpa only [zz360, if_neg hχ, norm_zero] using hc

lemma zz299 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (χ : AddChar G ℂ) (x : G) :
    |(zz360 A Λ c χ * χ x).re| ≤ c := by
  calc
    _ ≤ ‖zz360 A Λ c χ * χ x‖ := Complex.abs_re_le_norm _
    _ = ‖zz360 A Λ c χ‖ := by rw [norm_mul, χ.norm_apply, mul_one]
    _ ≤ c := zz270 A hA Λ c hc χ

lemma zz300 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (x : G) :
    0 < zz341 A Λ c x := by
  apply prod_pos
  intro χ _
  have h := (abs_le.mp (zz299 A hA Λ c hc χ x)).1
  linarith only [h, hc1]

lemma zz283 (A : Finset G) (Λ : Finset (AddChar G ℂ))
    (hΛ : AddDissociated (Λ : Set (AddChar G ℂ))) (c : ℝ) :
    (𝔼 x : G, zz341 A Λ c x) = 1 := by
  have hsupport : {χ | zz360 A Λ c χ ≠ 0} ⊆ (Λ : Set (AddChar G ℂ)) := by
    intro χ hχ
    by_contra hn
    change χ ∉ Λ at hn
    change zz360 A Λ c χ ≠ 0 at hχ
    exact hχ (by simp only [zz360, if_neg hn])
  have hd := AddDissociated.subset hsupport hΛ
  have h := AddDissociated.randomisation (fun _ : AddChar G ℂ => (1 : ℝ))
    (zz360 A Λ c) hd
  simpa only [zz341, prod_const_one] using h

lemma zz326 (A : Finset G) (Λ : Finset (AddChar G ℂ))
    (c : ℝ) (χ : AddChar G ℂ) (hχ : χ ∈ Λ) :
    (𝔼 a : ↥A, (zz360 A Λ c χ * χ a.val).re) = c * Complex.normSq (zz335 A χ) := by
  rw [← Complex.re_expect, ← mul_expect]
  change (zz360 A Λ c χ * zz335 A χ).re = _
  rw [zz360, if_pos hχ, mul_assoc, ← Complex.normSq_eq_conj_mul_self]
  simp

end OMA.AP4Counting
end assembled_AP4_RieszDefs

-- Own component AP4.MeanLogs
section assembled_AP4_MeanLogs
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

lemma zz144 {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (hf : ∀ i, 0 < f i) :
    (𝔼 i : I, Real.log (f i)) ≤ Real.log (𝔼 i : I, f i) := by
  have hM : 0 < 𝔼 i : I, f i := expect_pos (fun i _ => hf i) univ_nonempty
  have hpoint (i : I) : Real.log (f i) - Real.log (𝔼 j : I, f j) ≤
      f i / (𝔼 j : I, f j) - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hM)
    rwa [Real.log_div (ne_of_gt (hf i)) (ne_of_gt hM)] at h
  have hav := expect_le_expect (s := univ) (fun i _ => hpoint i)
  simp only [expect_sub_distrib, Fintype.expect_const, ← expect_div,
    div_self (ne_of_gt hM), sub_self] at hav
  exact sub_nonpos.mp hav

lemma zz80 (z : ℝ) (hz : -(1 / 2 : ℝ) ≤ z) :
    z - 2 * z ^ 2 ≤ Real.log (1 + z) := by
  have hpos : 0 < 1 + z := by linarith only [hz]
  have hmul : 0 ≤ z ^ 2 * (1 + 2 * z) :=
    mul_nonneg (sq_nonneg z) (by linarith only [hz])
  have hfrac : z - 2 * z ^ 2 ≤ z / (1 + z) := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hmul]
  calc
    _ ≤ z / (1 + z) := hfrac
    _ = 1 - (1 + z)⁻¹ := by field_simp; ring
    _ ≤ _ := Real.one_sub_inv_le_log_of_pos hpos

lemma zz67 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (f : U → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hmean : (𝔼 x : U, f x) ≤ 1) :
    (𝔼 a : ↥A, f a.val) ≤ (Fintype.card U : ℝ) / (A.card : ℝ) := by
  have hApos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  have hsum : (∑ a : ↥A, f a.val) ≤ (Fintype.card U : ℝ) := by
    calc
      _ = ∑ x ∈ A, f x := sum_coe_sort _ _
      _ ≤ ∑ x : U, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => hf x)
      _ = (Fintype.card U : ℝ) * (𝔼 x : U, f x) := (Fintype.card_mul_expect f).symm
      _ ≤ (Fintype.card U : ℝ) * 1 := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)
      _ = _ := mul_one _
  apply (le_div_iff₀ hApos).mpr
  have he := Fintype.card_mul_expect (fun a : ↥A => f a.val)
  simp only [Fintype.card_coe] at he
  calc
    _ = (A.card : ℝ) * (𝔼 a : ↥A, f a.val) := mul_comm _ _
    _ = ∑ a : ↥A, f a.val := he
    _ ≤ _ := hsum

lemma zz81 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (f : U → ℝ)
    (hf : ∀ x, 0 < f x) (hmean : (𝔼 x : U, f x) ≤ 1) :
    (𝔼 a : ↥A, Real.log (f a.val)) ≤ Real.log ((Fintype.card U : ℝ) / (A.card : ℝ)) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have hpos : 0 < 𝔼 a : ↥A, f a.val := expect_pos (fun a _ => hf a.val) univ_nonempty
  exact (zz144 (fun a : ↥A => f a.val) (fun a => hf a.val)).trans
    (Real.log_le_log hpos (zz67 A hA f (fun x => (hf x).le) hmean))

end OMA.AP4Counting
end assembled_AP4_MeanLogs

-- Own component AP4.ChangSpectrum
section assembled_AP4_ChangSpectrum
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz145 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (χ : AddChar G ℂ) (hχ : χ ∈ Λ)
    (hlarge : (1 / 4 : ℝ) ≤ Complex.normSq (zz335 A χ)) :
    (1 / 128 : ℝ) ≤ 𝔼 a : ↥A,
      Real.log (1 + (zz360 A Λ (1 / 16) χ * χ a.val).re) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  let z : ↥A → ℝ := fun a => (zz360 A Λ (1 / 16) χ * χ a.val).re
  have habs (a : ↥A) : |z a| ≤ (1 / 16 : ℝ) :=
    zz299 A hA Λ (1 / 16) (by norm_num) χ a.val
  have hpoint (a : ↥A) : z a - 2 * (1 / 16 : ℝ) ^ 2 ≤ Real.log (1 + z a) := by
    have hz : -(1 / 2 : ℝ) ≤ z a := by linarith only [(abs_le.mp (habs a)).1]
    have hs : z a ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg (z a)) (habs a) 2
      simpa only [sq_abs] using h
    have hl := zz80 (z a) hz
    nlinarith only [hs, hl]
  have hav : (𝔼 a : ↥A, z a) - 2 * (1 / 16 : ℝ) ^ 2 ≤
      𝔼 a : ↥A, Real.log (1 + z a) := by
    have h := expect_le_expect (s := univ) (fun a _ => hpoint a)
    simpa only [expect_sub_distrib, Fintype.expect_const] using h
  have hm : (𝔼 a : ↥A, z a) = (1 / 16 : ℝ) * Complex.normSq (zz335 A χ) :=
    zz326 A Λ (1 / 16) χ hχ
  rw [hm] at hav
  have hlo : (1 / 128 : ℝ) ≤ (1 / 16 : ℝ) * Complex.normSq (zz335 A χ) -
      2 * (1 / 16 : ℝ) ^ 2 := by nlinarith only [hlarge]
  exact hlo.trans hav

lemma zz82 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ))
    (hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (zz335 A χ)) :
    (Λ.card : ℝ) / 128 ≤ 𝔼 a : ↥A, Real.log (zz341 A Λ (1 / 16) a.val) := by
  have hfactor (χ : AddChar G ℂ) (x : G) :
      0 < 1 + (zz360 A Λ (1 / 16) χ * χ x).re := by
    have h := (abs_le.mp (zz299 A hA Λ (1 / 16) (by norm_num) χ x)).1
    linarith only [h]
  have hlog (x : G) : Real.log (zz341 A Λ (1 / 16) x) =
      ∑ χ : AddChar G ℂ, Real.log (1 + (zz360 A Λ (1 / 16) χ * χ x).re) :=
    Real.log_prod (fun χ _ => ne_of_gt (hfactor χ x))
  have hconst : (Λ.card : ℝ) / 128 =
      ∑ χ : AddChar G ℂ, if χ ∈ Λ then (1 / 128 : ℝ) else 0 := by
    simp [div_eq_mul_inv]
  calc
    _ = ∑ χ : AddChar G ℂ, if χ ∈ Λ then (1 / 128 : ℝ) else 0 := hconst
    _ ≤ ∑ χ : AddChar G ℂ, 𝔼 a : ↥A,
        Real.log (1 + (zz360 A Λ (1 / 16) χ * χ a.val).re) := by
      apply sum_le_sum
      intro χ _
      by_cases hχ : χ ∈ Λ
      · rw [if_pos hχ]
        exact zz145 A hA Λ χ hχ (hlarge χ hχ)
      · rw [if_neg hχ]
        simp only [zz360, if_neg hχ, zero_mul, Complex.zero_re, add_zero,
          Real.log_one, expect_const_zero]
        exact le_rfl
    _ = _ := by
      simp_rw [hlog]
      rw [expect_sum_comm]

                                                                                          
theorem zz107 (A : Finset G) (hA : A.Nonempty)
    (Λ : Finset (AddChar G ℂ)) (hΛ : AddDissociated (Λ : Set (AddChar G ℂ)))
    (hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (zz335 A χ)) :
    (Λ.card : ℝ) ≤ 128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) := by
  have hl := zz82 A hA Λ hlarge
  have hu := zz81 A hA (zz341 A Λ (1 / 16))
    (fun x => zz300 A hA Λ (1 / 16) (by norm_num) (by norm_num) x)
    (le_of_eq (zz283 A Λ hΛ (1 / 16)))
  linarith only [hl, hu]

noncomputable def zz284 (A : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter (fun χ => (1 / 4 : ℝ) ≤ Complex.normSq (zz335 A χ))

theorem zz68 (A : Finset G) (hA : A.Nonempty) :
    ∃ Λ ⊆ zz284 A,
      Λ.card ≤ ⌈128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ))⌉₊ ∧
      zz284 A ⊆ addSpan Λ := by
  apply exists_subset_addSpan_card_le_of_forall_addDissociated
  intro Λ hsub hdis
  have hlarge : ∀ χ ∈ Λ, (1 / 4 : ℝ) ≤ Complex.normSq (zz335 A χ) := by
    intro χ hχ
    exact (mem_filter.mp (hsub hχ)).2
  have hreal := zz107 A hA Λ hdis hlarge
  have hceil : 128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ)) ≤
      (⌈128 * Real.log ((Fintype.card G : ℝ) / (A.card : ℝ))⌉₊ : ℝ) := Nat.le_ceil _
  exact_mod_cast hreal.trans hceil

end OMA.AP4Counting
end assembled_AP4_ChangSpectrum

-- Own component AP4.BogolyubovSpectrum
section assembled_AP4_BogolyubovSpectrum
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz285 (A : Finset K) (χ : AddChar K ℂ) : ℝ :=
  Complex.normSq (zz338 (fun x => (zz363 A x : ℂ)) χ)

lemma zz194 (A : Finset K) :
    (∑ χ : AddChar K ℂ, zz285 A χ) = zz365 A := by
  unfold zz285
  rw [zz293]
  unfold zz365
  apply Finset.expect_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [zz363, hx]

end OMA.AP4Counting
end assembled_AP4_BogolyubovSpectrum

-- Own component AP4.IndicatorMeanSpectrum
section assembled_AP4_IndicatorMeanSpectrum
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz83 (A : Finset K) (χ : AddChar K ℂ) :
    zz338 (fun x => (zz363 A x : ℂ)) χ =
      (zz365 A : ℂ) * conj (zz335 A χ) := by
  have hsum : (∑ x : K, (zz363 A x : ℂ) * conj (χ x)) =
      (A.card : ℂ) * conj (zz335 A χ) := by
    calc
      _ = ∑ x ∈ A, (zz363 A x : ℂ) * conj (χ x) :=
        (sum_subset (subset_univ A) (fun x _ hx => by simp [zz363, hx])).symm
      _ = ∑ x ∈ A, conj (χ x) := by
        apply sum_congr rfl
        intro x hx
        simp [zz363, hx]
      _ = ∑ a : ↥A, conj (χ a.val) := (sum_coe_sort _ _).symm
      _ = (A.card : ℂ) * (𝔼 a : ↥A, conj (χ a.val)) := by
        simpa only [Fintype.card_coe] using
          (Fintype.card_mul_expect (fun a : ↥A => conj (χ a.val))).symm
      _ = _ := by
        have hc : (𝔼 a : ↥A, conj (χ a.val)) = conj (zz335 A χ) :=
          (map_expect (starRingEnd ℂ) (fun a : ↥A => χ a.val) univ).symm
        rw [hc]
  have hsum' : (∑ x : K, conj (χ x) * (zz363 A x : ℂ)) =
      (A.card : ℂ) * conj (zz335 A χ) := by
    calc
      _ = ∑ x : K, (zz363 A x : ℂ) * conj (χ x) :=
        sum_congr rfl (fun x _ => mul_comm _ _)
      _ = _ := hsum
  rw [zz338, Fintype.expect_eq_sum_div_card, hsum', zz309]
  push_cast
  ring

lemma zz123 (A : Finset K) (χ : AddChar K ℂ) :
    zz285 A χ = zz365 A ^ 2 * Complex.normSq (zz335 A χ) := by
  rw [zz285, zz83, Complex.normSq_mul,
    Complex.normSq_conj, Complex.normSq_ofReal]
  ring

end OMA.AP4Counting
end assembled_AP4_IndicatorMeanSpectrum

-- Own component AP4.ConvolutionSpectrum
section assembled_AP4_ConvolutionSpectrum
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz251 {I : Type*} [Fintype I] (f : I → G → ℂ) (χ : AddChar G ℂ) :
    zz338 (fun x => 𝔼 i : I, f i x) χ = 𝔼 i : I, zz338 (f i) χ := by
  simp only [zz338, mul_expect]
  rw [expect_comm]

noncomputable def zz168 (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a : ↥A, f (x - a.val)

lemma zz52 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (zz168 A f) χ =
      conj (zz335 A χ) * zz338 f χ := by
  change zz338 (fun x => 𝔼 a : ↥A, f (x - a.val)) χ = _
  rw [zz251]
  have hshift (a : ↥A) : zz338 (fun x => f (x - a.val)) χ =
      conj (χ a.val) * zz338 f χ := by
    simpa only [sub_eq_add_neg, AddChar.map_neg_eq_conj] using zz257 f (-a.val) χ
  simp_rw [hshift]
  rw [← expect_mul]
  have hc : (𝔼 a : ↥A, conj (χ a.val)) = conj (zz335 A χ) :=
    (map_expect (starRingEnd ℂ) (fun a : ↥A => χ a.val) univ).symm
  rw [hc]

lemma zz108 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (fun x => 𝔼 a : ↥A, f (x + a.val)) χ =
      zz335 A χ * zz338 f χ := by
  rw [zz251]
  simp_rw [zz257]
  rw [← expect_mul]
  rfl

noncomputable def zz301 (A : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  𝔼 a : ↥A, zz168 A f (x + a.val)

lemma zz195 (A : Finset G) (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 (zz301 A f) χ =
      (Complex.normSq (zz335 A χ) : ℂ) * zz338 f χ := by
  change zz338 (fun x => 𝔼 a : ↥A, zz168 A f (x + a.val)) χ = _
  rw [zz108, zz52, ← mul_assoc, Complex.mul_conj]

lemma zz146 (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (χ : AddChar G ℂ) :
    ‖zz338 f χ‖ ≤ 1 := by
  unfold zz338
  calc
    _ ≤ 𝔼 x : G, ‖conj (χ x) * f x‖ := zz182 _
    _ ≤ 𝔼 _x : G, (1 : ℝ) := by
      apply expect_le_expect
      intro x _
      simpa only [norm_mul, Complex.norm_conj, χ.norm_apply, one_mul] using hf x
    _ = 1 := Fintype.expect_const _

end OMA.AP4Counting
end assembled_AP4_ConvolutionSpectrum

-- Own component AP4.FiniteEvenMeans
section assembled_AP4_FiniteEvenMeans
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

lemma zz233 {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℝ) (r : ℕ) :
    (𝔼 i : I, f i) ^ (2 * r) ≤ 𝔼 i : I, f i ^ (2 * r) := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := Real.pow_arith_mean_le_arith_mean_pow_of_even univ
    (fun _ : I => 1 / (Fintype.card I : ℝ)) f
    (fun _ _ => by positivity)
    (by simp [hc]) (show Even (2 * r) from ⟨r, by omega⟩)
  have hs (g : I → ℝ) :
      (∑ i : I, (1 / (Fintype.card I : ℝ)) * g i) = 𝔼 i : I, g i := by
    rw [← mul_sum, Fintype.expect_eq_sum_div_card]
    ring
  simpa only [hs] using h

lemma zz196 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (e : U ≃ U) (f : U → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 a : ↥A, f (e a.val)) ≤
      ((Fintype.card U : ℝ) / (A.card : ℝ)) * (𝔼 x : U, f x) := by
  have hsum : (∑ a : ↥A, f (e a.val)) ≤ ∑ x : U, f x := by
    calc
      _ = ∑ x ∈ A, f (e x) := sum_coe_sort _ _
      _ ≤ ∑ x : U, f (e x) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => hf (e x))
      _ = _ := Equiv.sum_comp e f
  have hden : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  calc
    _ = (∑ a : ↥A, f (e a.val)) / (A.card : ℝ) := by
      simp only [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
    _ ≤ (∑ x : U, f x) / (A.card : ℝ) := div_le_div_of_nonneg_right hsum hden
    _ = _ := by
      rw [← Fintype.card_mul_expect f]
      ring

lemma zz147 {U : Type*} [Fintype U]
    (A : Finset U) (hA : A.Nonempty) (e : U ≃ U) (f : U → ℝ) (r : ℕ) :
    (𝔼 a : ↥A, f (e a.val)) ^ (2 * r) ≤
      ((Fintype.card U : ℝ) / (A.card : ℝ)) * (𝔼 x : U, f x ^ (2 * r)) := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  exact (zz233 (fun a : ↥A => f (e a.val)) r).trans
    (zz196 A hA e (fun x => f x ^ (2 * r))
      (fun x => Even.pow_nonneg ⟨r, by omega⟩ _))

end OMA.AP4Counting
end assembled_AP4_FiniteEvenMeans

-- Own component AP4.LopezRossNorm
section assembled_AP4_LopezRossNorm
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz234 (A : Finset G) (f : G → ℝ) (h : G) : ℝ :=
  𝔼 a : ↥A, f (h + a.val)

lemma zz148 (A : Finset G) (f : G → ℝ) (h d : G) :
    zz234 A f (h + d) - zz234 A f h =
      𝔼 a : ↥A, (f ((h + a.val) + d) - f (h + a.val)) := by
  rw [zz234, zz234, ← expect_sub_distrib]
  apply expect_congr rfl
  intro a _
  rw [add_right_comm h d a.val]

lemma zz53 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (h d : G) (r : ℕ) :
    (zz234 A f (h + d) - zz234 A f h) ^ (2 * r) ≤
      ((Fintype.card G : ℝ) / (A.card : ℝ)) *
        (𝔼 x : G, (f (x + d) - f x) ^ (2 * r)) := by
  rw [zz148]
  exact zz147 A hA (Equiv.addLeft h)
    (fun x => f (x + d) - f x) r

lemma zz124 (A : Finset G) (hA : A.Nonempty)
    (f : G → ℝ) (d : G) (r : ℕ) (B : ℝ)
    (hB : (𝔼 x : G, (f (x + d) - f x) ^ (2 * r)) ≤ B) (h : G) :
    (zz234 A f (h + d) - zz234 A f h) ^ (2 * r) ≤
      ((Fintype.card G : ℝ) / (A.card : ℝ)) * B := by
  exact (zz53 A hA f h d r).trans
    (mul_le_mul_of_nonneg_left hB (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

end OMA.AP4Counting
end assembled_AP4_LopezRossNorm

-- Own component AP4.LopezRossSpectrum
section assembled_AP4_LopezRossSpectrum
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz197 (A : Finset K) (hA : 0 < zz365 A) :
    (∑ χ : AddChar K ℂ, Complex.normSq (zz335 A χ)) = 1 / zz365 A := by
  have hm := zz194 A
  simp_rw [zz123] at hm
  rw [← mul_sum] at hm
  have hp : zz365 A *
      (zz365 A * (∑ χ : AddChar K ℂ, Complex.normSq (zz335 A χ)) - 1) = 0 := by
    nlinarith only [hm]
  have he : zz365 A * (∑ χ : AddChar K ℂ, Complex.normSq (zz335 A χ)) = 1 := by
    have := (mul_eq_zero.mp hp).resolve_left (ne_of_gt hA)
    exact sub_eq_zero.mp this
  apply (eq_div_iff (ne_of_gt hA)).mpr
  simpa only [mul_comm] using he

lemma zz216 (A : Finset K) (hA : 0 < zz365 A)
    (f : K → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar K ℂ, ‖zz338 (zz301 A f) χ‖) ≤ 1 / zz365 A := by
  calc
    _ = ∑ χ : AddChar K ℂ,
        Complex.normSq (zz335 A χ) * ‖zz338 f χ‖ := by
      apply sum_congr rfl
      intro χ _
      rw [zz195, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Complex.normSq_nonneg _)]
    _ ≤ ∑ χ : AddChar K ℂ, Complex.normSq (zz335 A χ) := by
      apply sum_le_sum
      intro χ _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (zz146 f hf χ) (Complex.normSq_nonneg _)
    _ = _ := zz197 A hA

lemma zz252 (A : Finset K) (g : K → ℝ) (x : K) :
    zz301 A (fun y => (g y : ℂ)) x =
      (zz234 A (zz298 A g) x : ℂ) := by
  simp only [zz301, zz168, zz234,
    zz298, Complex.ofReal_expect]

end OMA.AP4Counting
end assembled_AP4_LopezRossSpectrum

-- Own component AP4.LopezRossDifference
section assembled_AP4_LopezRossDifference
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz253 (A : Finset K) : K → ℂ :=
  zz301 A (fun x => (zz363 (A - A) x : ℂ))

lemma zz84 (A : Finset K) (hA : A.Nonempty) :
    zz253 A 0 = 1 := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have he (a b : ↥A) : (zz363 (A - A) (a.val - b.val) : ℂ) = 1 := by
    simp only [zz363, if_pos (sub_mem_sub a.property b.property), Complex.ofReal_one]
  simp only [zz253, zz301, zz168, zero_add, he,
    Fintype.expect_const]

lemma zz8 (A : Finset K) (x : K)
    (hx : x ∉ (A - A) - (A - A)) : zz253 A x = 0 := by
  have hn (a b : ↥A) : x + a.val - b.val ∉ A - A := by
    intro hm
    have hh := sub_mem_sub hm (sub_mem_sub a.property b.property)
    have he : (x + a.val - b.val) - (a.val - b.val) = x := by abel
    rw [he] at hh
    exact hx hh
  simp only [zz253, zz301, zz168,
    zz363, if_neg (hn _ _), Complex.ofReal_zero, expect_const_zero]

lemma zz1 (A : Finset K) (x : K) :
    ‖(zz363 (A - A) x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zz296 _ _).1]
  exact (zz296 _ _).2

end OMA.AP4Counting
end assembled_AP4_LopezRossDifference

-- Own component AP4.CrootLopezPeriods
section assembled_AP4_CrootLopezPeriods
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

                                                                          
                                           
theorem zz85 (A : Finset K) (hA : A.Nonempty)
    (m r : ℕ) (hm : 0 < m) (hr : 0 < r) (ε : ℝ) (hε : 0 ≤ ε)
    (hbudget : (1 / zz365 A) * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r) ≤ ε ^ (2 * r)) :
    ∃ T : Finset K, T.Nonempty ∧ zz365 A ^ m ≤ 2 * zz365 T ∧
      ∀ d ∈ T - T, ∀ x,
        ‖zz253 A (x + d) - zz253 A x‖ ≤ ε := by
  let g : K → ℝ := zz363 (A - A)
  obtain ⟨T, hT, hcard, hperiod⟩ := zz167
    A hA g (fun x => zz296 _ x) m r hm hr
  refine ⟨T, hT, hcard, ?_⟩
  intro d hd x
  have hratio : (Fintype.card K : ℝ) / (A.card : ℝ) = 1 / zz365 A := by
    simp only [zz309, one_div, inv_div]
  have he := zz124 A hA (zz298 A g) d r
    ((2 : ℝ) ^ (2 * r + 2) * ((r : ℝ) ^ 2 / (m : ℝ)) ^ r) (hperiod d hd) x
  rw [hratio] at he
  change ‖zz301 A (fun y => (g y : ℂ)) (x + d) -
    zz301 A (fun y => (g y : ℂ)) x‖ ≤ ε
  rw [zz252, zz252, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  apply le_of_pow_le_pow_left₀ (show 2 * r ≠ 0 by omega) hε
  simpa only [pow_mul, sq_abs] using he.trans hbudget

end OMA.AP4Counting
end assembled_AP4_CrootLopezPeriods

-- Own component AP4.FourierSmoothing
section assembled_AP4_FourierSmoothing
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz86 (A : Finset K) (hA : A.Nonempty)
    (χ : AddChar K ℂ) : Complex.normSq (zz335 A χ) ≤ 1 := by
  simpa only [Complex.normSq_eq_norm_sq, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (zz122 A hA χ) 2

noncomputable def zz336 (A : Finset K) (f : K → ℂ) : ℕ → K → ℂ
  | 0 => f
  | k + 1 => zz301 A (zz336 A f k)

lemma zz254 (A : Finset K) (f : K → ℂ) (k : ℕ) (χ : AddChar K ℂ) :
    zz338 (zz336 A f k) χ =
      ((Complex.normSq (zz335 A χ) ^ k : ℝ) : ℂ) * zz338 f χ := by
  induction k with
  | zero => simp only [zz336, pow_zero, Complex.ofReal_one, one_mul]
  | succ k ih =>
    rw [zz336, zz195, ih, pow_succ, Complex.ofReal_mul]
    ring

lemma zz149 (A : Finset K) (f : K → ℂ) (k : ℕ) (χ : AddChar K ℂ) :
    ‖zz338 (zz336 A f k) χ‖ =
      Complex.normSq (zz335 A χ) ^ k * ‖zz338 f χ‖ := by
  rw [zz254, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Complex.normSq_nonneg _) _)]

lemma zz87 (A : Finset K) (hA : A.Nonempty)
    (f : K → ℂ) (k : ℕ) (χ : AddChar K ℂ) :
    ‖zz338 (zz336 A f k) χ‖ ≤ ‖zz338 f χ‖ := by
  rw [zz149]
  have hp : Complex.normSq (zz335 A χ) ^ k ≤ (1 : ℝ) ^ k :=
    pow_le_pow_left₀ (Complex.normSq_nonneg _) (zz86 A hA χ) k
  simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg _)

lemma zz150 (A : Finset K) (f : K → ℂ) (k : ℕ)
    (χ : AddChar K ℂ) (hχ : χ ∉ zz284 A) :
    ‖zz338 (zz336 A f k) χ‖ ≤
      (1 / 4 : ℝ) ^ k * ‖zz338 f χ‖ := by
  have hw : Complex.normSq (zz335 A χ) ≤ 1 / 4 := by
    by_contra! hw
    exact hχ (mem_filter.mpr ⟨mem_univ _, hw.le⟩)
  rw [zz149]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Complex.normSq_nonneg _) hw k) (norm_nonneg _)

lemma zz169 (f : K → ℂ) (x d : K) :
    ‖f (x + d) - f x‖ ≤
      ∑ χ : AddChar K ℂ, ‖zz338 f χ‖ * ‖χ d - 1‖ := by
  have he : f (x + d) - f x =
      ∑ χ : AddChar K ℂ, (zz338 f χ * χ x) * (χ d - 1) := by
    rw [← zz274 f (x + d), ← zz274 f x, ← sum_sub_distrib]
    apply sum_congr rfl
    intro χ _
    rw [AddChar.map_add_eq_mul]
    ring
  rw [he]
  calc
    _ ≤ ∑ χ : AddChar K ℂ, ‖(zz338 f χ * χ x) * (χ d - 1)‖ := norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl
      intro χ _
      rw [norm_mul, norm_mul, χ.norm_apply, mul_one]

end OMA.AP4Counting
end assembled_AP4_FourierSmoothing

-- Own component AP4.SmoothedVariation
section assembled_AP4_SmoothedVariation
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz125 (χ : AddChar K ℂ) (d : K) : ‖χ d - 1‖ ≤ 2 := by
  calc
    _ ≤ ‖χ d‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = _ := by rw [χ.norm_apply, norm_one]; norm_num

                                                                                    
theorem zz170 (A : Finset K) (hA : A.Nonempty)
    (f : K → ℂ) (k : ℕ) (x d : K) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : ∀ χ ∈ zz284 A, ‖χ d - 1‖ ≤ ρ) :
    ‖zz336 A f k (x + d) - zz336 A f k x‖ ≤
      (ρ + 2 * (1 / 4 : ℝ) ^ k) * (∑ χ : AddChar K ℂ, ‖zz338 f χ‖) := by
  have hq : 0 ≤ (1 / 4 : ℝ) ^ k := pow_nonneg (by norm_num) _
  have hterm (χ : AddChar K ℂ) :
      ‖zz338 (zz336 A f k) χ‖ * ‖χ d - 1‖ ≤
        (ρ + 2 * (1 / 4 : ℝ) ^ k) * ‖zz338 f χ‖ := by
    by_cases hχ : χ ∈ zz284 A
    · have h := mul_le_mul (zz87 A hA f k χ)
        (hd χ hχ) (norm_nonneg _) (norm_nonneg _)
      have he := mul_nonneg hq (norm_nonneg (zz338 f χ))
      nlinarith only [h, he]
    · have h := mul_le_mul (zz150 A f k χ hχ)
        (zz125 χ d) (norm_nonneg _)
        (mul_nonneg hq (norm_nonneg _))
      have he := mul_nonneg hρ (norm_nonneg (zz338 f χ))
      nlinarith only [h, he]
  calc
    _ ≤ ∑ χ : AddChar K ℂ,
        ‖zz338 (zz336 A f k) χ‖ * ‖χ d - 1‖ :=
      zz169 (zz336 A f k) x d
    _ ≤ ∑ χ : AddChar K ℂ,
        (ρ + 2 * (1 / 4 : ℝ) ^ k) * ‖zz338 f χ‖ :=
      sum_le_sum (fun χ _ => hterm χ)
    _ = _ := (mul_sum _ _ _).symm

end OMA.AP4Counting
end assembled_AP4_SmoothedVariation

-- Own component AP4.SmoothingUniform
section assembled_AP4_SmoothingUniform
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz54 (A : Finset K) (hA : A.Nonempty)
    (f g : K → ℂ) (ε : ℝ) (hε : ∀ x, ‖f x - g x‖ ≤ ε) (x : K) :
    ‖zz301 A f x - zz301 A g x‖ ≤ ε := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  unfold zz301 zz168
  rw [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 a : ↥A, ‖(𝔼 b : ↥A, f (x + a.val - b.val)) -
        (𝔼 b : ↥A, g (x + a.val - b.val))‖ := zz182 _
    _ ≤ 𝔼 _a : ↥A, ε := by
      apply expect_le_expect
      intro a _
      rw [← expect_sub_distrib]
      calc
        _ ≤ 𝔼 b : ↥A, ‖f (x + a.val - b.val) - g (x + a.val - b.val)‖ :=
          zz182 _
        _ ≤ 𝔼 _b : ↥A, ε := expect_le_expect (fun b _ => hε _)
        _ = ε := Fintype.expect_const _
    _ = ε := Fintype.expect_const _

lemma zz109 (A : Finset K) (hA : A.Nonempty)
    (f : K → ℂ) (ε : ℝ)
    (hperiod : ∀ d ∈ A - A, ∀ x, ‖f (x + d) - f x‖ ≤ ε) (x : K) :
    ‖zz301 A f x - f x‖ ≤ ε := by
  letI : Nonempty ↥A := ⟨⟨hA.choose, hA.choose_spec⟩⟩
  have he : zz301 A f x - f x =
      𝔼 a : ↥A, 𝔼 b : ↥A, (f (x + (a.val - b.val)) - f x) := by
    simp only [zz301, zz168, expect_sub_distrib,
      Fintype.expect_const, add_sub_assoc]
  rw [he]
  calc
    _ ≤ 𝔼 a : ↥A, ‖𝔼 b : ↥A, (f (x + (a.val - b.val)) - f x)‖ :=
      zz182 _
    _ ≤ 𝔼 _a : ↥A, ε := by
      apply expect_le_expect
      intro a _
      calc
        _ ≤ 𝔼 b : ↥A, ‖f (x + (a.val - b.val)) - f x‖ := zz182 _
        _ ≤ 𝔼 _b : ↥A, ε := expect_le_expect
          (fun b _ => hperiod _ (sub_mem_sub a.property b.property) x)
        _ = ε := Fintype.expect_const _
    _ = ε := Fintype.expect_const _

lemma zz88 (A : Finset K) (hA : A.Nonempty)
    (f : K → ℂ) (ε : ℝ)
    (hperiod : ∀ d ∈ A - A, ∀ x, ‖f (x + d) - f x‖ ≤ ε) (k : ℕ) :
    ∀ x, ‖zz336 A f k x - f x‖ ≤ (k : ℝ) * ε := by
  induction k with
  | zero => intro x; simp only [zz336, sub_self, norm_zero, Nat.cast_zero, zero_mul, le_refl]
  | succ k ih =>
    intro x
    change ‖zz301 A (zz336 A f k) x - f x‖ ≤ _
    calc
      _ = ‖(zz301 A (zz336 A f k) x - zz301 A f x) +
          (zz301 A f x - f x)‖ := by congr 1; ring
      _ ≤ ‖zz301 A (zz336 A f k) x - zz301 A f x‖ +
          ‖zz301 A f x - f x‖ := norm_add_le _ _
      _ ≤ (k : ℝ) * ε + ε := add_le_add
        (zz54 A hA (zz336 A f k) f _ ih x)
        (zz109 A hA f ε hperiod x)
      _ = ((k + 1 : ℕ) : ℝ) * ε := by push_cast; ring

end OMA.AP4Counting
end assembled_AP4_SmoothingUniform

-- Own component AP4.DoubleCorrelation
section assembled_AP4_DoubleCorrelation
open scoped BigOperators ComplexConjugate Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

end OMA.AP4Counting
end assembled_AP4_DoubleCorrelation

-- Own component AP4.Bogolyubov
section assembled_AP4_Bogolyubov
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz353 (S : Finset (AddChar K ℂ)) (ρ : ℝ) : Finset K :=
  Finset.univ.filter (fun h => ∀ χ ∈ S, ‖χ h - 1‖ ≤ ρ)

                                                                      
                              
end OMA.AP4Counting
end assembled_AP4_Bogolyubov

-- Own component AP4.PhaseBins
section assembled_AP4_PhaseBins
namespace OMA.AP4Counting

                                                                           
noncomputable def zz361 (m : ℕ) (r : ℝ) (hr : -1 ≤ r ∧ r ≤ 1) : Fin (m + 1) :=
  ⟨⌊(m : ℝ) * (r + 1) / 2⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hp := mul_le_mul_of_nonneg_left
      (show r + 1 ≤ (2 : ℝ) by linarith only [hr.2]) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith only [hp]⟩

lemma zz302 (m : ℕ) (hm : 0 < m) (r s : ℝ)
    (hr : -1 ≤ r ∧ r ≤ 1) (hs : -1 ≤ s ∧ s ≤ 1)
    (he : zz361 m r hr = zz361 m s hs) : |r - s| < 2 / (m : ℝ) := by
  have heq := congrArg Fin.val he
  change ⌊(m : ℝ) * (r + 1) / 2⌋₊ = ⌊(m : ℝ) * (s + 1) / 2⌋₊ at heq
  have heqR := congrArg (fun n : ℕ => (n : ℝ)) heq
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hr0 : 0 ≤ r + 1 := by linarith only [hr.1]
  have hs0 : 0 ≤ s + 1 := by linarith only [hs.1]
  have hx : 0 ≤ (m : ℝ) * (r + 1) / 2 := by positivity
  have hy : 0 ≤ (m : ℝ) * (s + 1) / 2 := by positivity
  have hxl := Nat.floor_le hx
  have hyl := Nat.floor_le hy
  have hxu := Nat.lt_floor_add_one ((m : ℝ) * (r + 1) / 2)
  have hyu := Nat.lt_floor_add_one ((m : ℝ) * (s + 1) / 2)
  have hp : |(m : ℝ) * (r - s)| < 2 := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [hxl, hyl, hxu, hyu, heqR]
  rw [abs_mul, abs_of_pos hmr] at hp
  apply (lt_div_iff₀ hmr).mpr
  simpa only [mul_comm] using hp

end OMA.AP4Counting
end assembled_AP4_PhaseBins

-- Own component AP4.BohrCard
section assembled_AP4_BohrCard
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz217 (χ : AddChar K ℂ) (x : K) :
    -1 ≤ (χ x).re ∧ (χ x).re ≤ 1 := by
  apply abs_le.mp
  simpa only [χ.norm_apply] using Complex.abs_re_le_norm (χ x)

lemma zz218 (χ : AddChar K ℂ) (x : K) :
    -1 ≤ (χ x).im ∧ (χ x).im ≤ 1 := by
  apply abs_le.mp
  simpa only [χ.norm_apply] using Complex.abs_im_le_norm (χ x)

abbrev zz314 (S : Finset (AddChar K ℂ)) (m : ℕ) :=
  ↥S → Fin (m + 1) × Fin (m + 1)

noncomputable def zz362 (S : Finset (AddChar K ℂ)) (m : ℕ) (x : K) :
    zz314 S m := fun χ =>
  (zz361 m (χ.val x).re (zz217 χ.val x),
    zz361 m (χ.val x).im (zz218 χ.val x))

lemma zz235 (S : Finset (AddChar K ℂ)) (m : ℕ) :
    Fintype.card (zz314 S m) = (m + 1) ^ (2 * S.card) := by
  simp only [zz314, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe]
  rw [← pow_two, ← pow_mul]

lemma zz271 (χ : AddChar K ℂ) (x y : K) :
    ‖χ (x - y) - 1‖ = ‖χ x - χ y‖ := by
  have he : χ (x - y) - 1 = (χ x - χ y) * conj (χ y) := by
    rw [AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj,
      sub_mul, zz256]
  rw [he, norm_mul, Complex.norm_conj, χ.norm_apply, mul_one]

lemma zz236 (S : Finset (AddChar K ℂ)) (m : ℕ) (hm : 0 < m)
    (x y : K) (he : zz362 S m x = zz362 S m y) :
    ∀ χ ∈ S, ‖χ (x - y) - 1‖ < 4 / (m : ℝ) := by
  intro χ hχ
  have hc := congrFun he (⟨χ, hχ⟩ : ↥S)
  have hparts := Prod.mk.inj hc
  have hr := zz302 m hm (χ x).re (χ y).re
    (zz217 χ x) (zz217 χ y) hparts.1
  have hi := zz302 m hm (χ x).im (χ y).im
    (zz218 χ x) (zz218 χ y) hparts.2
  rw [zz271]
  calc
    _ ≤ |(χ x).re - (χ y).re| + |(χ x).im - (χ y).im| := by
      simpa only [Complex.sub_re, Complex.sub_im] using
        Complex.norm_le_abs_re_add_abs_im (χ x - χ y)
    _ < 2 / (m : ℝ) + 2 / (m : ℝ) := add_lt_add hr hi
    _ = 4 / (m : ℝ) := by ring

                                                              
lemma zz286 {ι C : Type*} [DecidableEq ι] [Fintype C] [DecidableEq C]
    [Nonempty C] (V : Finset ι) (color : ι → C) :
    ∃ c : C, V.card ≤ Fintype.card C * (V.filter (fun x => color x = c)).card := by
  obtain ⟨c, _hc, hmax⟩ := exists_max_image (univ : Finset C)
    (fun c => (V.filter (fun x => color x = c)).card) univ_nonempty
  refine ⟨c, ?_⟩
  calc
    _ = ∑ c : C, (V.filter (fun x => color x = c)).card :=
      card_eq_sum_card_fiberwise (fun x _hx => mem_univ (color x))
    _ ≤ ∑ _c : C, (V.filter (fun x => color x = c)).card :=
      sum_le_sum (fun d hd => hmax d hd)
    _ = _ := by simp

                                                                               
theorem zz198 (S : Finset (AddChar K ℂ)) (m : ℕ) (hm : 0 < m) :
    Fintype.card K ≤ (m + 1) ^ (2 * S.card) * (zz353 S (4 / (m : ℝ))).card := by
  obtain ⟨c, hmass⟩ := zz286 (univ : Finset K) (zz362 S m)
  let B := univ.filter (fun x : K => zz362 S m x = c)
  change Fintype.card K ≤ Fintype.card (zz314 S m) * B.card at hmass
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hBpos : 0 < B.card := by
    by_contra! h
    have hz : B.card = 0 := Nat.eq_zero_of_le_zero h
    rw [hz, mul_zero] at hmass
    exact (Nat.not_le_of_gt hq) hmass
  obtain ⟨x₀, hx₀⟩ := card_pos.mp hBpos
  have hBcard : B.card ≤ (zz353 S (4 / (m : ℝ))).card := by
    apply card_le_card_of_injOn (fun x : K => x - x₀)
    · intro x hx
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      have hc : zz362 S m x = zz362 S m x₀ :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hx₀).2.symm
      intro χ hχ
      exact (zz236 S m hm x x₀ hc χ hχ).le
    · intro x _ y _ he
      have h := congrArg (fun z : K => z + x₀) he
      simpa only [sub_add_cancel] using h
  rw [zz235] at hmass
  exact hmass.trans (Nat.mul_le_mul_left _ hBcard)

theorem zz110 (S : Finset (AddChar K ℂ)) (m : ℕ) (hm : 0 < m)
    (hsize : (m + 1) ^ (2 * S.card) < Fintype.card K) :
    ∃ h ∈ zz353 S (4 / (m : ℝ)), h ≠ 0 := by
  by_contra! hh
  have hsub : zz353 S (4 / (m : ℝ)) ⊆ ({0} : Finset K) := by
    intro h hhB
    exact mem_singleton.mpr (hh h hhB)
  have hc : (zz353 S (4 / (m : ℝ))).card ≤ 1 := by
    simpa only [card_singleton] using card_le_card hsub
  have hb := zz198 S m hm
  have hmul := Nat.mul_le_mul_left ((m + 1) ^ (2 * S.card)) hc
  rw [mul_one] at hmul
  exact (Nat.not_lt_of_ge (hb.trans hmul)) hsize

end OMA.AP4Counting
end assembled_AP4_BohrCard

-- Own component AP4.BohrProgressions
section assembled_AP4_BohrProgressions
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz151 (χ : AddChar K ℂ) (h : K) (n : ℕ) :
    ‖χ (n • h) - 1‖ ≤ (n : ℝ) * ‖χ h - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, AddChar.map_add_eq_mul]
    have he : χ (n • h) * χ h - 1 =
        χ (n • h) * (χ h - 1) + (χ (n • h) - 1) := by ring
    calc
      _ = ‖χ (n • h) * (χ h - 1) + (χ (n • h) - 1)‖ := congrArg norm he
      _ ≤ ‖χ (n • h) * (χ h - 1)‖ + ‖χ (n • h) - 1‖ := norm_add_le _ _
      _ = ‖χ h - 1‖ + ‖χ (n • h) - 1‖ := by
        rw [norm_mul, χ.norm_apply, one_mul]
      _ ≤ ‖χ h - 1‖ + (n : ℝ) * ‖χ h - 1‖ := add_le_add le_rfl ih
      _ = ((n + 1 : ℕ) : ℝ) * ‖χ h - 1‖ := by push_cast; ring

lemma zz17 (S : Finset (AddChar K ℂ))
    (ε ρ : ℝ) (hε : 0 ≤ ε) (h : K) (hh : h ∈ zz353 S ε)
    (L : ℕ) (hscale : (L : ℝ) * ε ≤ ρ) :
    zz324 h L ⊆ zz353 S ρ := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := (zz266 h L x).mp hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro χ hχ
  have hbase : ‖χ h - 1‖ ≤ ε := (mem_filter.mp hh).2 χ hχ
  have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_of_lt hj)
  calc
    _ ≤ (j : ℝ) * ‖χ h - 1‖ := zz151 χ h j
    _ ≤ (j : ℝ) * ε := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg j)
    _ ≤ (L : ℝ) * ε := mul_le_mul_of_nonneg_right hjL hε
    _ ≤ ρ := hscale

variable {p : ℕ} [Fact p.Prime]

noncomputable local instance bohrProgressionsDecidableEq : DecidableEq (ZMod p) := Classical.decEq _

                                                                                     
end OMA.AP4Counting
end assembled_AP4_BohrProgressions

-- Own component AP4.LocalAdditivity
section assembled_AP4_LocalAdditivity
namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma zz199 (B : Set G) (ψ : G → H) (hzero : ψ 0 = 0)
    (hadd : ∀ x ∈ B, ∀ y ∈ B, x + y ∈ B → ψ (x + y) = ψ x + ψ y)
    (h : G) (L : ℕ) (hline : ∀ j < L, j • h ∈ B) :
    ∀ j < L, ψ (j • h) = j • ψ h := by
  intro j
  induction j with
  | zero => intro _; simpa only [zero_nsmul] using hzero
  | succ j ih =>
    intro hj
    have hj' : j < L := Nat.lt_trans (Nat.lt_succ_self j) hj
    have h1 : 1 < L := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le j)) hj
    have hh : h ∈ B := by simpa only [one_nsmul] using hline 1 h1
    calc
      ψ ((j + 1) • h) = ψ (j • h) + ψ h := by
        rw [succ_nsmul]
        exact hadd (j • h) (hline j hj') h hh
          (by simpa only [succ_nsmul] using hline (j + 1) hj)
      _ = j • ψ h + ψ h := by rw [ih hj']
      _ = (j + 1) • ψ h := (succ_nsmul (ψ h) j).symm

end OMA.AP4Counting
end assembled_AP4_LocalAdditivity

-- Own component AP4.BohrDifferences
section assembled_AP4_BohrDifferences
open Finset
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H]

lemma zz171 (S : Finset (AddChar K ℂ)) {ε ρ : ℝ} (hle : ε ≤ ρ) :
    zz353 S ε ⊆ zz353 S ρ := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, fun χ hχ => ((mem_filter.mp hx).2 χ hχ).trans hle⟩

lemma zz315 (S : Finset (AddChar K ℂ)) (ε σ : ℝ)
    (x y : K) (hx : x ∈ zz353 S ε) (hy : y ∈ zz353 S σ) :
    x - y ∈ zz353 S (ε + σ) := by
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro χ hχ
  have he : χ x - χ y = (χ x - 1) - (χ y - 1) := by ring
  calc
    ‖χ (x - y) - 1‖ = ‖χ x - χ y‖ := zz271 χ x y
    _ = ‖(χ x - 1) - (χ y - 1)‖ := congrArg norm he
    _ ≤ ‖χ x - 1‖ + ‖χ y - 1‖ := norm_sub_le _ _
    _ ≤ ε + σ := add_le_add ((mem_filter.mp hx).2 χ hχ) ((mem_filter.mp hy).2 χ hχ)

lemma zz5 (S : Finset (AddChar K ℂ))
    (ε ρ : ℝ) (hε : 0 ≤ ε) (h : K) (hh : h ∈ zz353 S ε)
    (L : ℕ) (hscale : 2 * (L : ℝ) * ε ≤ ρ) :
    zz324 h L - zz324 h L ⊆ zz353 S ρ := by
  have hline := zz17 S ε ((L : ℝ) * ε) hε h hh L le_rfl
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
  apply zz171 S (show (L : ℝ) * ε + (L : ℝ) * ε ≤ ρ by
    nlinarith only [hscale])
  exact zz315 S _ _ u v (hline hu) (hline hv)

lemma zz0 (S : Finset (AddChar K ℂ))
    (ε ρ : ℝ) (hε : 0 ≤ ε) (ψ : K → H) (hzero : ψ 0 = 0)
    (hadd : ∀ x ∈ zz353 S ρ, ∀ y ∈ zz353 S ρ,
      x + y ∈ zz353 S ρ → ψ (x + y) = ψ x + ψ y)
    (h : K) (hh : h ∈ zz353 S ε) (L : ℕ)
    (hscale : 2 * (L : ℝ) * ε ≤ ρ) :
    ∀ j < L, ∀ k < L, ψ (j • h - k • h) = j • ψ h - k • ψ h := by
  have hnonneg : 0 ≤ (L : ℝ) * ε := mul_nonneg (Nat.cast_nonneg L) hε
  have hscale' : (L : ℝ) * ε ≤ ρ := by nlinarith only [hnonneg, hscale]
  have hsub := zz17 S ε ρ hε h hh L hscale'
  have hdiff := zz5 S ε ρ hε h hh L hscale
  have hline : ∀ j < L, j • h ∈ (zz353 S ρ : Set K) := by
    intro j hj
    exact hsub ((zz266 h L (j • h)).mpr ⟨j, hj, rfl⟩)
  have hlinear := zz199 (zz353 S ρ : Set K) ψ hzero hadd h L hline
  intro j hj k hk
  have hjP := (zz266 h L (j • h)).mpr ⟨j, hj, rfl⟩
  have hkP := (zz266 h L (k • h)).mpr ⟨k, hk, rfl⟩
  have hd : j • h - k • h ∈ zz353 S ρ := hdiff (sub_mem_sub hjP hkP)
  have he := hadd (j • h - k • h) hd (k • h) (hline k hk)
    (by simpa only [sub_add_cancel] using hsub hjP)
  rw [sub_add_cancel, hlinear j hj, hlinear k hk] at he
  exact eq_sub_iff_add_eq.mpr he.symm

end OMA.AP4Counting
end assembled_AP4_BohrDifferences

-- Own component AP4.BohrSpan
section assembled_AP4_BohrSpan
open Finset
open scoped BigOperators Pointwise ComplexConjugate
open Classical

namespace OMA.AP4Counting

lemma zz200 {G I : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset I) (ψ : I → AddChar G ℂ) (x : G) :
    ‖(∑ i ∈ s, ψ i) x - 1‖ ≤ ∑ i ∈ s, ‖ψ i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, AddChar.add_apply, sum_insert ha]
    have he : ψ a x * (∑ i ∈ s, ψ i) x - 1 =
        (ψ a x - 1) + ψ a x * ((∑ i ∈ s, ψ i) x - 1) := by ring
    calc
      _ = ‖(ψ a x - 1) + ψ a x * ((∑ i ∈ s, ψ i) x - 1)‖ := congrArg norm he
      _ ≤ ‖ψ a x - 1‖ + ‖ψ a x * ((∑ i ∈ s, ψ i) x - 1)‖ := norm_add_le _ _
      _ = ‖ψ a x - 1‖ + ‖(∑ i ∈ s, ψ i) x - 1‖ := by
        rw [norm_mul, (ψ a).norm_apply, one_mul]
      _ ≤ _ := add_le_add le_rfl ih

lemma zz201 {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G ℂ) (x : G) : ‖(-χ) x - 1‖ = ‖χ x - 1‖ := by
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj]
  have he : conj (χ x) - 1 = conj (χ x - 1) := by simp
  rw [he, Complex.norm_conj]

                                                                            
theorem zz172 {K : Type*} [Field K] [Fintype K]
    (Λ : Finset (AddChar K ℂ)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    zz353 Λ ρ ⊆ zz353 (addSpan Λ) ((Λ.card : ℝ) * ρ) := by
  intro x hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro χ hχ
  obtain ⟨ε, hε, he⟩ := mem_addSpan.mp hχ
  rw [← he]
  calc
    _ ≤ ∑ ψ ∈ Λ, ‖(ε ψ • ψ) x - 1‖ := zz200 Λ (fun ψ => ε ψ • ψ) x
    _ ≤ ∑ _ψ ∈ Λ, ρ := by
      apply sum_le_sum
      intro ψ hψ
      have hb : ‖ψ x - 1‖ ≤ ρ := (mem_filter.mp hx).2 ψ hψ
      rcases hε ψ with hm | hz | ho
      · rw [hm, neg_one_zsmul, zz201]
        exact hb
      · simpa only [hz, zero_zsmul, AddChar.zero_apply, sub_self, norm_zero] using hρ
      · simpa only [ho, one_zsmul] using hb
    _ = _ := by simp

end OMA.AP4Counting
end assembled_AP4_BohrSpan

-- Own component AP4.DenseBogolyubovCore
section assembled_AP4_DenseBogolyubovCore
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

lemma zz35 (A : Finset K) (hA : A.Nonempty) :
    (∑ χ : AddChar K ℂ, ‖zz338 (zz253 A) χ‖) ≤ 1 / zz365 A :=
  zz216 A (zz166 A hA)
    (fun x => (zz363 (A - A) x : ℂ)) (zz1 A)

lemma zz202 (A T : Finset K) (hA : A.Nonempty) (hT : T.Nonempty)
    (ε ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ)
    (hperiod : ∀ d ∈ T - T, ∀ x,
      ‖zz253 A (x + d) - zz253 A x‖ ≤ ε)
    (hbudget : 2 * (k : ℝ) * ε +
      (ρ + 2 * (1 / 4 : ℝ) ^ k) / zz365 A < 1)
    (d : K) (hd : ∀ χ ∈ zz284 T, ‖χ d - 1‖ ≤ ρ) :
    d ∈ (A - A) - (A - A) := by
  let F := zz253 A
  have hclose := zz88 T hT F ε hperiod k
  have hvar := zz170 T hT F k 0 d ρ hρ hd
  simp only [zero_add] at hvar
  have hvar' : ‖zz336 T F k d - zz336 T F k 0‖ ≤
      (ρ + 2 * (1 / 4 : ℝ) ^ k) / zz365 A := by
    calc
      _ ≤ (ρ + 2 * (1 / 4 : ℝ) ^ k) *
          (∑ χ : AddChar K ℂ, ‖zz338 F χ‖) := hvar
      _ ≤ (ρ + 2 * (1 / 4 : ℝ) ^ k) * (1 / zz365 A) :=
        mul_le_mul_of_nonneg_left (zz35 A hA) (by positivity)
      _ = _ := by ring
  have hdiff : ‖F d - F 0‖ ≤ 2 * (k : ℝ) * ε +
      (ρ + 2 * (1 / 4 : ℝ) ^ k) / zz365 A := by
    calc
      _ = ‖((F d - zz336 T F k d) +
          (zz336 T F k d - zz336 T F k 0)) +
          (zz336 T F k 0 - F 0)‖ := by congr 1; ring
      _ ≤ (‖F d - zz336 T F k d‖ +
          ‖zz336 T F k d - zz336 T F k 0‖) +
          ‖zz336 T F k 0 - F 0‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((k : ℝ) * ε + (ρ + 2 * (1 / 4 : ℝ) ^ k) / zz365 A) + (k : ℝ) * ε :=
        add_le_add (add_le_add (by simpa only [norm_sub_rev] using hclose d) hvar') (hclose 0)
      _ = _ := by ring
  by_contra hn
  have hz : F d = 0 := zz8 A d hn
  have ho : F 0 = 1 := zz84 A hA
  rw [hz, ho] at hdiff
  norm_num at hdiff
  linarith only [hdiff, hbudget]

lemma zz25 (Λ S : Finset (AddChar K ℂ))
    (hS : S ⊆ addSpan Λ) (ρ : ℝ) (hρ : 0 ≤ ρ) (d : K)
    (hd : d ∈ zz353 Λ (ρ / max 1 (Λ.card : ℝ))) :
    ∀ χ ∈ S, ‖χ d - 1‖ ≤ ρ := by
  have hden : 0 < max (1 : ℝ) (Λ.card : ℝ) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrad : 0 ≤ ρ / max 1 (Λ.card : ℝ) := div_nonneg hρ hden.le
  have hs := zz172 Λ _ hrad hd
  have hfac : (Λ.card : ℝ) * (ρ / max 1 (Λ.card : ℝ)) ≤ ρ := by
    calc
      _ = ((Λ.card : ℝ) / max 1 (Λ.card : ℝ)) * ρ := by ring
      _ ≤ 1 * ρ := mul_le_mul_of_nonneg_right
        ((div_le_one hden).mpr (le_max_right _ _)) hρ
      _ = _ := one_mul _
  intro χ hχ
  exact ((mem_filter.mp hs).2 χ (hS hχ)).trans hfac

end OMA.AP4Counting
end assembled_AP4_DenseBogolyubovCore

-- Own component AP4.DyadicParameters
section assembled_AP4_DyadicParameters
namespace OMA.AP4Counting

lemma zz203 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) : 1 / δ ≤ (4 : ℝ) ^ r := by
  apply (div_le_iff₀ hδ).mpr
  simpa only [mul_comm] using hr

lemma zz219 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) : (1 / 4 : ℝ) ^ (r + 2) / δ ≤ 1 / 16 := by
  have hp : (1 / 4 : ℝ) ^ r * (4 : ℝ) ^ r = 1 := by
    rw [← mul_pow]
    norm_num
  have he : (1 / 4 : ℝ) ^ r ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) r)
    calc
      _ ≤ (1 / 4 : ℝ) ^ r * (δ * (4 : ℝ) ^ r) := by simpa only [mul_one] using h
      _ = δ := by calc
        _ = δ * ((1 / 4 : ℝ) ^ r * (4 : ℝ) ^ r) := by ring
        _ = δ := by rw [hp, mul_one]
  have hd : (1 / 4 : ℝ) ^ r / δ ≤ 1 := (div_le_one hδ).mpr he
  calc
    _ = (1 / 16 : ℝ) * ((1 / 4 : ℝ) ^ r / δ) := by rw [pow_add]; norm_num; ring
    _ ≤ (1 / 16 : ℝ) * 1 := mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = _ := mul_one _

lemma zz220 (δ : ℝ) (hδ : 0 < δ) (r k : ℕ)
    (hr : 1 ≤ r) (hk : 0 < k) (hd : 1 ≤ δ * (4 : ℝ) ^ r) :
    (1 / δ) * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) ≤
        (1 / (8 * (k : ℝ))) ^ (2 * r) := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hr
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ r := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hr
  have hpow : (2 : ℝ) ^ (2 * r + 2) = 4 * (4 : ℝ) ^ r := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have he : (4 : ℝ) ^ r * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) =
      4 * (1 / (256 * (k : ℝ) ^ 2)) ^ r := by
    rw [hpow]
    calc
      _ = 4 * ((4 : ℝ) * 4 *
          ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2))) ^ r := by
        rw [mul_pow, mul_pow]
        ring
      _ = _ := by
        congr 2
        field_simp
        ring
  calc
    _ ≤ (4 : ℝ) ^ r * ((2 : ℝ) ^ (2 * r + 2) *
        ((r : ℝ) ^ 2 / (4096 * (r : ℝ) ^ 2 * (k : ℝ) ^ 2)) ^ r) :=
      mul_le_mul_of_nonneg_right (zz203 δ hδ r hd) (by positivity)
    _ = 4 * (1 / (256 * (k : ℝ) ^ 2)) ^ r := he
    _ ≤ (4 : ℝ) ^ r * (1 / (256 * (k : ℝ) ^ 2)) ^ r :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (1 / (64 * (k : ℝ) ^ 2)) ^ r := by
      rw [← mul_pow]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [pow_mul]
      congr 1
      field_simp
      ring

end OMA.AP4Counting
end assembled_AP4_DyadicParameters

-- Own component AP4.DyadicBudget
section assembled_AP4_DyadicBudget
namespace OMA.AP4Counting

lemma zz152 (δ : ℝ) (hδ : 0 < δ) (r : ℕ)
    (hr : 1 ≤ δ * (4 : ℝ) ^ r) :
    2 * ((r + 2 : ℕ) : ℝ) * (1 / (8 * ((r + 2 : ℕ) : ℝ))) +
      (δ / 8 + 2 * (1 / 4 : ℝ) ^ (r + 2)) / δ < 1 := by
  have hk : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have he : 2 * ((r + 2 : ℕ) : ℝ) * (1 / (8 * ((r + 2 : ℕ) : ℝ))) = 1 / 4 := by
    field_simp <;> ring
  have hs : (δ / 8 + 2 * (1 / 4 : ℝ) ^ (r + 2)) / δ =
      1 / 8 + 2 * ((1 / 4 : ℝ) ^ (r + 2) / δ) := by
    field_simp <;> ring
  rw [he, hs]
  have htail := zz219 δ hδ r hr
  linarith only [htail]

lemma zz69 (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ)
    (m : ℕ) (hm : δ ^ m ≤ 2 * τ) :
    Real.log (1 / τ) ≤ Real.log 2 + (m : ℝ) * Real.log (1 / δ) := by
  have hp : 0 < δ ^ m := pow_pos hδ m
  have hdiv : 1 / τ ≤ 2 / δ ^ m :=
    (div_le_div_iff₀ hτ hp).mpr (by simpa only [one_mul] using hm)
  have hl := Real.log_le_log (one_div_pos.mpr hτ) hdiv
  have he : Real.log (2 / δ ^ m) = Real.log 2 + (m : ℝ) * Real.log (1 / δ) := by
    rw [Real.log_div (by norm_num) (ne_of_gt hp), Real.log_pow, one_div, Real.log_inv]
    ring
  rwa [he] at hl

end OMA.AP4Counting
end assembled_AP4_DyadicBudget

-- Own component AP4.DenseBogolyubovDyadic
section assembled_AP4_DenseBogolyubovDyadic
open Finset
open scoped BigOperators Pointwise
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

                                                                             
                                                                         
theorem zz173 (A : Finset K) (hA : A.Nonempty)
    (r : ℕ) (hr : 1 ≤ r) (hdyadic : 1 ≤ zz365 A * (4 : ℝ) ^ r) :
    ∃ Λ : Finset (AddChar K ℂ),
      Λ.card ≤ ⌈128 * (Real.log 2 +
        ((4096 * r ^ 2 * (r + 2) ^ 2 : ℕ) : ℝ) * Real.log (1 / zz365 A))⌉₊ ∧
      zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))) ⊆ (A - A) - (A - A) := by
  let k : ℕ := r + 2
  let m : ℕ := 4096 * r ^ 2 * k ^ 2
  let ε : ℝ := 1 / (8 * (k : ℝ))
  have hk : 0 < k := by dsimp [k]; omega
  have hm : 0 < m := by dsimp [m]; positivity
  have hδ : 0 < zz365 A := zz166 A hA
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hsample : (1 / zz365 A) * ((2 : ℝ) ^ (2 * r + 2) *
      ((r : ℝ) ^ 2 / (m : ℝ)) ^ r) ≤ ε ^ (2 * r) := by
    have h := zz220 (zz365 A) hδ r k hr hk hdyadic
    simpa only [m, ε, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
  obtain ⟨T, hT, hmass, hperiod⟩ := zz85 A hA m r hm
    (by omega) ε hε hsample
  obtain ⟨Λ, _hΛS, hcard, hspan⟩ := zz68 T hT
  have hratio : (Fintype.card K : ℝ) / (T.card : ℝ) = 1 / zz365 T := by
    simp only [zz309, one_div, inv_div]
  rw [hratio] at hcard
  have hlog := zz69 (zz365 A) (zz365 T) hδ
    (zz166 T hT) m hmass
  change ∃ Λ : Finset (AddChar K ℂ),
    Λ.card ≤ ⌈128 * (Real.log 2 + (m : ℝ) * Real.log (1 / zz365 A))⌉₊ ∧
    zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))) ⊆ (A - A) - (A - A)
  refine ⟨Λ, hcard.trans (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hlog (by norm_num))), ?_⟩
  intro d hd
  apply zz202 A T hA hT ε (zz365 A / 8) (by positivity) k hperiod
    (by simpa only [k, ε] using zz152 (zz365 A) hδ r hdyadic) d
  exact zz25 Λ (zz284 T) hspan (zz365 A / 8)
    (by positivity) d (by simpa only [div_div] using hd)

end OMA.AP4Counting
end assembled_AP4_DenseBogolyubovDyadic

-- Own component AP4.FreimanRelations
section assembled_AP4_FreimanRelations
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

lemma zz303 (A : Set G) (φ : G → H)
    (hf : IsAddFreimanHom 4 A Set.univ φ)
    (a b c d a' b' c' d' : G)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (he : a + b + (c + d) = a' + b' + (c' + d')) :
    φ a + φ b + (φ c + φ d) = φ a' + φ b' + (φ c' + φ d') := by
  have h := hf.map_sum_eq_map_sum
    (s := a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) (t := a' ::ₘ b' ::ₘ c' ::ₘ d' ::ₘ 0)
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd)
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha'
      · exact hb'
      · exact hc'
      · exact hd')
    (by simp) (by simp) (by simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero,
      add_assoc] using he)
  simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, add_zero, add_assoc] using h

lemma zz316 (A : Set G) (φ : G → H)
    (hf : IsAddFreimanHom 6 A Set.univ φ)
    (a b c d e f a' b' c' d' e' f' : G)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hf' : f ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (he' : e' ∈ A) (hff' : f' ∈ A)
    (heq : a + b + (c + d) + (e + f) = a' + b' + (c' + d') + (e' + f')) :
    φ a + φ b + (φ c + φ d) + (φ e + φ f) =
      φ a' + φ b' + (φ c' + φ d') + (φ e' + φ f') := by
  have h := hf.map_sum_eq_map_sum
    (s := a ::ₘ b ::ₘ c ::ₘ d ::ₘ e ::ₘ f ::ₘ 0)
    (t := a' ::ₘ b' ::ₘ c' ::ₘ d' ::ₘ e' ::ₘ f' ::ₘ 0)
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hd
      · exact he
      · exact hf')
    (by
      intro x hx
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ha'
      · exact hb'
      · exact hc'
      · exact hd'
      · exact he'
      · exact hff')
    (by simp) (by simp) (by simpa only [Multiset.sum_cons, Multiset.sum_zero, add_zero,
      add_assoc] using heq)
  simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, add_zero, add_assoc] using h

lemma zz36 (A : Set G) (φ : G → H)
    (hf : IsAddFreimanHom 4 A Set.univ φ)
    (a b c d a' b' c' d' : G)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A) (hd' : d' ∈ A)
    (he : a + b - (c + d) = a' + b' - (c' + d')) :
    φ a + φ b - (φ c + φ d) = φ a' + φ b' - (φ c' + φ d') := by
  apply sub_eq_sub_iff_add_eq_add.mpr
  exact zz303 A φ hf a b c' d' a' b' c d
    ha hb hc' hd' ha' hb' hc hd (sub_eq_sub_iff_add_eq_add.mp he)

end OMA.AP4Counting
end assembled_AP4_FreimanRelations

-- Own component AP4.FreimanExtension
section assembled_AP4_FreimanExtension
open Finset
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]

noncomputable def zz304 (A : Finset G) : Finset G := 2 • A - 2 • A

structure DifferenceWitness (A : Finset G) (x : G) where
  a : G
  b : G
  c : G
  d : G
  ha : a ∈ A
  hb : b ∈ A
  hc : c ∈ A
  hd : d ∈ A
  equation : x = a + b - (c + d)

lemma zz237 (A : Finset G) (x : G) :
    x ∈ zz304 A ↔ Nonempty (DifferenceWitness A x) := by
  constructor
  · intro hx
    have hx' : x ∈ (A + A) - (A + A) := by
      simpa only [zz304, two_nsmul] using hx
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_add.mp hv
    exact ⟨⟨a, b, c, d, ha, hb, hc, hd, he.symm⟩⟩
  · rintro ⟨w⟩
    have hx : x ∈ (A + A) - (A + A) := mem_sub.mpr
      ⟨w.a + w.b, add_mem_add w.ha w.hb, w.c + w.d,
        add_mem_add w.hc w.hd, w.equation.symm⟩
    simpa only [zz304, two_nsmul] using hx

noncomputable def zz174 (A : Finset G) (x : G)
    (hx : x ∈ zz304 A) : DifferenceWitness A x :=
  Classical.choice ((zz237 A x).mp hx)

noncomputable def zz221 (A : Finset G) (φ : G → H) (x : G) : H :=
  if hx : x ∈ zz304 A then
    let w := zz174 A x hx
    φ w.a + φ w.b - (φ w.c + φ w.d)
  else 0

lemma zz153 (A : Finset G) (φ : G → H)
    (hf : IsAddFreimanHom 4 (A : Set G) Set.univ φ)
    (x : G) (w : DifferenceWitness A x) :
    zz221 A φ x = φ w.a + φ w.b - (φ w.c + φ w.d) := by
  have hx : x ∈ zz304 A := (zz237 A x).mpr ⟨w⟩
  rw [zz221, dif_pos hx]
  let v := zz174 A x hx
  change φ v.a + φ v.b - (φ v.c + φ v.d) = _
  exact zz36 (A : Set G) φ hf
    v.a v.b v.c v.d w.a w.b w.c w.d
    v.ha v.hb v.hc v.hd w.ha w.hb w.hc w.hd
    (v.equation.symm.trans w.equation)

lemma zz126 (A : Finset G) (φ : G → H)
    (hf : IsAddFreimanHom 6 (A : Set G) Set.univ φ)
    (x y : G) (hx : x ∈ zz304 A) (hy : y ∈ zz304 A)
    (hxy : x + y ∈ zz304 A) :
    zz221 A φ x + zz221 A φ y =
      zz221 A φ (x + y) := by
  let u := zz174 A x hx
  let v := zz174 A y hy
  let w := zz174 A (x + y) hxy
  have he : (u.a + u.b - (u.c + u.d)) + (v.a + v.b - (v.c + v.d)) =
      w.a + w.b - (w.c + w.d) := by
    rw [← u.equation, ← v.equation, ← w.equation]
  have hs : u.a + u.b + (v.a + v.b) + (w.c + w.d) =
      w.a + w.b + (u.c + u.d) + (v.c + v.d) := by
    have he' := congrArg (fun z : G => z + (u.c + u.d) + (v.c + v.d) + (w.c + w.d)) he
    convert he' using 1 <;> abel
  have hm := zz316 (A : Set G) φ hf
    u.a u.b v.a v.b w.c w.d w.a w.b u.c u.d v.c v.d
    u.ha u.hb v.ha v.hb w.hc w.hd w.ha w.hb u.hc u.hd v.hc v.hd hs
  have h4 := IsAddFreimanHom.mono (by decide : 4 ≤ 6) hf
  rw [zz153 A φ h4 x u, zz153 A φ h4 y v,
    zz153 A φ h4 (x + y) w]
  have hm' := congrArg (fun z : H => z - (φ u.c + φ u.d) -
    (φ v.c + φ v.d) - (φ w.c + φ w.d)) hm
  convert hm' using 1 <;> abel

lemma zz127 (A : Finset G) (φ : G → H)
    (hf : IsAddFreimanHom 4 (A : Set G) Set.univ φ)
    (a b q : G) (ha : a ∈ A) (hb : b ∈ A) (hq : q ∈ A) :
    zz221 A φ (a - b) = φ a - φ b := by
  let w : DifferenceWitness A (a - b) :=
    ⟨a, q, b, q, ha, hq, hb, hq, by abel⟩
  calc
    _ = φ a + φ q - (φ b + φ q) := zz153 A φ hf (a - b) w
    _ = _ := by abel

lemma zz111 (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hf : IsAddFreimanHom 4 (A : Set G) Set.univ φ) :
    zz221 A φ 0 = 0 := by
  obtain ⟨a, ha⟩ := hA
  simpa only [sub_self] using zz127 A φ hf a a a ha ha ha

                                                                         
theorem zz175 (A : Finset G) (hA : A.Nonempty) (φ : G → H)
    (hf : IsAddFreimanHom 6 (A : Set G) Set.univ φ) :
    ∃ ψ : G → H, ψ 0 = 0 ∧
      (∀ x ∈ zz304 A, ∀ y ∈ zz304 A,
        x + y ∈ zz304 A → ψ (x + y) = ψ x + ψ y) ∧
      ∀ a ∈ A, ∀ b ∈ A, ψ (a - b) = φ a - φ b := by
  have h4 := IsAddFreimanHom.mono (by decide : 4 ≤ 6) hf
  refine ⟨zz221 A φ, zz111 A hA φ h4, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (zz126 A φ hf x y hx hy hxy).symm
  · obtain ⟨q, hq⟩ := hA
    intro a ha b hb
    exact zz127 A φ h4 a b q ha hb hq

end OMA.AP4Counting
end assembled_AP4_FreimanExtension

-- Own component AP4.FreimanBohr
section assembled_AP4_FreimanBohr
open Finset
open scoped Pointwise
open Classical

namespace OMA.AP4Counting

lemma zz89 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : zz304 A = (A - A) - (A - A) := by
  ext x
  constructor
  · intro hx
    obtain ⟨w⟩ := (zz237 A x).mp hx
    refine mem_sub.mpr ⟨w.a - w.c, sub_mem_sub w.ha w.hc,
      w.d - w.b, sub_mem_sub w.hd w.hb, ?_⟩
    calc
      w.a - w.c - (w.d - w.b) = w.a + w.b - (w.c + w.d) := by abel
      _ = x := w.equation.symm
  · intro hx
    obtain ⟨u, hu, v, hv, he⟩ := mem_sub.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hu
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_sub.mp hv
    apply (zz237 A x).mpr
    refine ⟨⟨a, d, b, c, ha, hd, hb, hc, ?_⟩⟩
    rw [← he]
    abel

variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H]

noncomputable local instance freimanBohrDecidableEq : DecidableEq K := Classical.decEq _

variable {p : ℕ} [Fact p.Prime]

                                                                      
                                                                              
end OMA.AP4Counting
end assembled_AP4_FreimanBohr

-- Own component AP4.TranslatedFreiman
section assembled_AP4_TranslatedFreiman
open Finset
open scoped Pointwise BigOperators
open Classical

namespace OMA.AP4Counting

lemma zz18 {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (A : Set G) (φ ψ : G → H)
    (hψ : ∀ a ∈ A, ∀ b ∈ A, ψ (a - b) = φ a - φ b)
    (h : G) (L : ℕ)
    (hlinear : ∀ j < L, ∀ k < L, ψ (j • h - k • h) = j • ψ h - k • ψ h)
    (a : G) :
    ∃ intercept : H, ∀ j < L, a + j • h ∈ A →
      φ (a + j • h) = intercept + j • ψ h := by
  by_cases hex : ∃ j < L, a + j • h ∈ A
  · obtain ⟨k, hk, hak⟩ := hex
    refine ⟨φ (a + k • h) - k • ψ h, ?_⟩
    intro j hj haj
    have hd := hψ (a + j • h) haj (a + k • h) hak
    have hc : (a + j • h) - (a + k • h) = j • h - k • h := by abel
    rw [hc, hlinear j hj k hk] at hd
    calc
      φ (a + j • h) = (j • ψ h - k • ψ h) + φ (a + k • h) :=
        sub_eq_iff_eq_add.mp hd.symm
      _ = (φ (a + k • h) - k • ψ h) + j • ψ h := by abel
  · refine ⟨0, ?_⟩
    intro j hj haj
    exact (hex ⟨j, hj, haj⟩).elim

lemma zz37 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (h : G) (L : ℕ) :
    (∑ a : G, ((range L).filter (fun j => a + j • h ∈ A)).card) = L * A.card := by
  have hcount (j : ℕ) : (∑ a : G, if a + j • h ∈ A then (1 : ℕ) else 0) = A.card := by
    calc
      _ = ∑ a : G, if a ∈ A then (1 : ℕ) else 0 :=
        Equiv.sum_comp (Equiv.addRight (j • h)) (fun a => if a ∈ A then (1 : ℕ) else 0)
      _ = _ := by simp
  simp only [card_filter]
  rw [sum_comm]
  simp only [hcount, sum_const, card_range, smul_eq_mul]

theorem zz9 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (h : G) (L : ℕ) :
    ∃ a : G, L * A.card ≤
      Fintype.card G * ((range L).filter (fun j => a + j • h ∈ A)).card := by
  obtain ⟨a, _ha, hmax⟩ := exists_max_image (univ : Finset G)
    (fun a => ((range L).filter (fun j => a + j • h ∈ A)).card) univ_nonempty
  refine ⟨a, ?_⟩
  calc
    L * A.card = ∑ b : G, ((range L).filter (fun j => b + j • h ∈ A)).card :=
      (zz37 A h L).symm
    _ ≤ ∑ _b : G, ((range L).filter (fun j => a + j • h ∈ A)).card :=
      sum_le_sum fun b hb => hmax b hb
    _ = _ := by simp

variable {p : ℕ} [Fact p.Prime] {H : Type*} [AddCommGroup H]

end OMA.AP4Counting
end assembled_AP4_TranslatedFreiman

-- Own component AP4.DenseFreimanBohr
section assembled_AP4_DenseFreimanBohr
open Finset
open scoped Pointwise BigOperators
open Classical

namespace OMA.AP4Counting

variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H]

noncomputable local instance denseFreimanBohrDecidableEq : DecidableEq K := Classical.decEq _

theorem zz55 (A : Finset K) (hA : A.Nonempty) (φ : K → H)
    (hf : IsAddFreimanHom 6 (A : Set K) Set.univ φ)
    (r : ℕ) (hr : 1 ≤ r) (hdyadic : 1 ≤ zz365 A * (4 : ℝ) ^ r) :
    ∃ (Λ : Finset (AddChar K ℂ)) (ψ : K → H),
      Λ.card ≤ ⌈128 * (Real.log 2 +
        ((4096 * r ^ 2 * (r + 2) ^ 2 : ℕ) : ℝ) * Real.log (1 / zz365 A))⌉₊ ∧
      ψ 0 = 0 ∧
      (∀ x ∈ zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))),
        ∀ y ∈ zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))),
        x + y ∈ zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))) →
          ψ (x + y) = ψ x + ψ y) ∧
      ∀ a ∈ A, ∀ b ∈ A, ψ (a - b) = φ a - φ b := by
  obtain ⟨Λ, hcard, hbohr⟩ := zz173 A hA r hr hdyadic
  obtain ⟨ψ, hzero, hadd, hdiff⟩ := zz175 A hA φ hf
  have hsub : zz353 Λ (zz365 A / (8 * max 1 (Λ.card : ℝ))) ⊆ zz304 A := by
    rw [zz89]
    exact hbohr
  refine ⟨Λ, ψ, hcard, hzero, ?_, hdiff⟩
  intro x hx y hy hxy
  exact hadd x (hsub hx) y (hsub hy) (hsub hxy)

variable {p : ℕ} [Fact p.Prime]

theorem zz90 (A : Finset (ZMod p)) (hA : A.Nonempty)
    (φ : ZMod p → H) (hf : IsAddFreimanHom 6 (A : Set (ZMod p)) Set.univ φ)
    (r : ℕ) (hr : 1 ≤ r) (hdyadic : 1 ≤ zz365 A * (4 : ℝ) ^ r) :
    ∃ Λ : Finset (AddChar (ZMod p) ℂ),
      Λ.card ≤ ⌈128 * (Real.log 2 +
        ((4096 * r ^ 2 * (r + 2) ^ 2 : ℕ) : ℝ) * Real.log (1 / zz365 A))⌉₊ ∧
      ∀ (m L : ℕ), 0 < m → L ≤ p → (m + 1) ^ (2 * Λ.card) < p →
        2 * (L : ℝ) * (4 / (m : ℝ)) ≤ zz365 A / (8 * max 1 (Λ.card : ℝ)) →
        ∃ (h a : ZMod p) (slope intercept : H), h ≠ 0 ∧
          (zz324 h L).card = L ∧
          L * A.card ≤ p * ((range L).filter (fun j => a + j • h ∈ A)).card ∧
          ∀ j < L, a + j • h ∈ A → φ (a + j • h) = intercept + j • slope := by
  obtain ⟨Λ, ψ, hcard, hzero, hadd, hdiff⟩ := zz55 A hA φ hf r hr hdyadic
  refine ⟨Λ, hcard, ?_⟩
  intro m L hm hL hsize hscale
  obtain ⟨h, hh, hn⟩ := zz110 Λ m hm
    (by simpa only [ZMod.card] using hsize)
  have hlinear := zz0 Λ (4 / (m : ℝ))
    (zz365 A / (8 * max 1 (Λ.card : ℝ))) (by positivity) ψ hzero hadd h hh L hscale
  obtain ⟨a, hcount⟩ := zz9 A h L
  obtain ⟨intercept, hint⟩ := zz18
    (A : Set (ZMod p)) φ ψ hdiff h L hlinear a
  refine ⟨h, a, ψ h, intercept, hn, zz249 h hn L hL, ?_, hint⟩
  simpa only [ZMod.card] using hcount

end OMA.AP4Counting
end assembled_AP4_DenseFreimanBohr

-- Own component AP4.RankBudgets
section assembled_AP4_RankBudgets
namespace OMA.AP4Counting

lemma zz204 (t r s u R : ℝ) (ht : 1 / 2 ≤ t)
    (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
    (hr : r ≤ 16384 * t) (hs : s ≤ 16384 * t) (hu : u ≤ 16384 * t)
    (hR : R ≤ 2 + 128 * (1 + 4096 * r ^ 2 * s ^ 2 * u)) :
    R ≤ (2 : ℝ) ^ 100 * t ^ 5 := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hb : 0 ≤ 16384 * t := by positivity
  have hr2 := pow_le_pow_left₀ hr0 hr 2
  have hs2 := pow_le_pow_left₀ hs0 hs 2
  have hpair : r ^ 2 * s ^ 2 ≤ (16384 * t) ^ 2 * (16384 * t) ^ 2 :=
    mul_le_mul hr2 hs2 (sq_nonneg _) (sq_nonneg _)
  have hprod : r ^ 2 * s ^ 2 * u ≤ (16384 * t) ^ 5 := by
    calc
      _ ≤ ((16384 * t) ^ 2 * (16384 * t) ^ 2) * (16384 * t) :=
        mul_le_mul hpair hu hu0 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring
  have hR' : R ≤ 130 + (2 : ℝ) ^ 89 * t ^ 5 := by
    calc
      _ ≤ 2 + 128 * (1 + 4096 * r ^ 2 * s ^ 2 * u) := hR
      _ ≤ 2 + 128 * (1 + 4096 * (16384 * t) ^ 5) := by
        have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 4096)
        nlinarith only [h]
      _ = _ := by rw [mul_pow]; norm_num <;> ring
  have ht5 : (1 / 32 : ℝ) ≤ t ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 5
    norm_num at h
    exact h
  have hc : (130 : ℝ) ≤ 8192 * t ^ 5 := by linarith only [ht5]
  calc
    _ ≤ 130 + (2 : ℝ) ^ 89 * t ^ 5 := hR'
    _ ≤ 8192 * t ^ 5 + (2 : ℝ) ^ 89 * t ^ 5 := add_le_add hc le_rfl
    _ = (8192 + (2 : ℝ) ^ 89) * t ^ 5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht0 _)

lemma zz128 (t R : ℝ) (ht : 1 / 2 ≤ t) (hR1 : 1 ≤ R)
    (hR : R ≤ (2 : ℝ) ^ 100 * t ^ 5) :
    16 * R * (16384 * t + 8 * R + 6) ≤ (2 : ℝ) ^ 220 * t ^ 12 ∧
      16 * R ≤ (2 : ℝ) ^ 220 * t ^ 12 ∧
      20010 * t ≤ (2 : ℝ) ^ 220 * t ^ 12 := by
  have ht0 : 0 ≤ t := by linarith only [ht]
  have hR0 : 0 ≤ R := by linarith only [hR1]
  have ht4 : (1 / 16 : ℝ) ≤ t ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 4
    norm_num at h
    exact h
  have ht5 : (1 / 32 : ℝ) ≤ t ^ 5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 5
    norm_num at h
    exact h
  have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 2
    norm_num at h
    exact h
  have hlinear : 16384 * t ≤ 262144 * t ^ 5 := by
    have h := mul_le_mul_of_nonneg_right ht4 ht0
    nlinarith only [h]
  have hconstant : (6 : ℝ) ≤ 192 * t ^ 5 := by linarith only [ht5]
  have hct : 16384 * t + 8 * R + 6 ≤ (2 : ℝ) ^ 104 * t ^ 5 := by
    calc
      _ ≤ 262144 * t ^ 5 + 8 * ((2 : ℝ) ^ 100 * t ^ 5) + 192 * t ^ 5 :=
        add_le_add (add_le_add hlinear (mul_le_mul_of_nonneg_left hR (by norm_num))) hconstant
      _ = (262144 + 8 * (2 : ℝ) ^ 100 + 192) * t ^ 5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht0 _)
  have hpre : 16 * R * (16384 * t + 8 * R + 6) ≤ (2 : ℝ) ^ 208 * t ^ 10 := by
    calc
      _ = 16 * (R * (16384 * t + 8 * R + 6)) := by ring
      _ ≤ 16 * (((2 : ℝ) ^ 100 * t ^ 5) * ((2 : ℝ) ^ 104 * t ^ 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR hct (by positivity) (by positivity)) (by norm_num)
      _ = _ := by norm_num <;> ring
  have hten : (1 / 4 : ℝ) * t ^ 10 ≤ t ^ 12 := by
    have h := mul_le_mul_of_nonneg_right ht2 (pow_nonneg ht0 10)
    nlinarith only [h]
  have htail : (2 : ℝ) ^ 208 * t ^ 10 ≤ (2 : ℝ) ^ 220 * t ^ 12 := by
    calc
      _ ≤ (2 : ℝ) ^ 218 * t ^ 10 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht0 _)
      _ = (2 : ℝ) ^ 220 * ((1 / 4 : ℝ) * t ^ 10) := by norm_num <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hten (by positivity)
  have hbig := hpre.trans htail
  have hone : (1 : ℝ) ≤ 16384 * t + 8 * R + 6 := by linarith only [ht, hR1]
  have hlen : 16 * R ≤ 16 * R * (16384 * t + 8 * R + 6) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 16 * R)
  have hctlow : 16384 * t ≤ 16384 * t + 8 * R + 6 := by linarith only [hR0]
  have hcprod : 16384 * t ≤ R * (16384 * t + 8 * R + 6) := by
    simpa only [one_mul] using mul_le_mul hR1 hctlow (by positivity) hR0
  have hcorr : 20010 * t ≤ 16 * R * (16384 * t + 8 * R + 6) := by
    have h := mul_le_mul_of_nonneg_left hcprod (by norm_num : (0 : ℝ) ≤ 16)
    nlinarith only [h, ht0]
  exact ⟨hbig, hlen.trans hbig, hcorr.trans hbig⟩

end OMA.AP4Counting
end assembled_AP4_RankBudgets

-- Own component AP4.InverseLogParameters
section assembled_AP4_InverseLogParameters
namespace OMA.AP4Counting

lemma zz222 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 / 2 ≤ Real.log (3 / δ) := by
  have h3 : (1 / 2 : ℝ) ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    linarith only [h]
  have hr : (3 : ℝ) ≤ 3 / δ := (le_div_iff₀ hδ).mpr (by linarith only [hδ1])
  exact h3.trans (Real.log_le_log (by norm_num) hr)

lemma zz129 (δ d : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 0 < d) (hmass : (δ / 2) ^ 10000 ≤ d) :
    Real.log (1 / d) ≤ 10000 * Real.log (3 / δ) := by
  have hl := Real.log_le_log (pow_pos (div_pos hδ (by norm_num)) 10000) hmass
  rw [Real.log_pow, Real.log_div (ne_of_gt hδ) (by norm_num : (2 : ℝ) ≠ 0)] at hl
  norm_num at hl
  have h23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  rw [one_div, Real.log_inv, Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hδ)]
  nlinarith only [hl, h23]

                                                                              
theorem zz130 (δ d : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hmass : (δ / 2) ^ 10000 ≤ d) :
    ∃ r : ℕ, 1 ≤ r ∧
      (r : ℝ) ≤ 16384 * Real.log (3 / δ) ∧
      ((r + 2 : ℕ) : ℝ) ≤ 16384 * Real.log (3 / δ) ∧
      Real.log (1 / d) ≤ 16384 * Real.log (3 / δ) ∧
      1 ≤ d * (4 : ℝ) ^ r := by
  let t : ℝ := Real.log (3 / δ)
  have ht : 1 / 2 ≤ t := zz222 δ hδ hδ1
  have ht0 : 0 ≤ t := by linarith only [ht]
  let r : ℕ := ⌈10000 * t⌉₊
  have hrlo : 10000 * t ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 10000 * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr1 : 1 ≤ r := by
    have h : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hrlo, ht]
    exact_mod_cast h
  have hlogd : Real.log (1 / d) ≤ 10000 * t := zz129 δ d hδ hδ1 hd hmass
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at h ⊢
    linarith only [h]
  have harg : Real.log (1 / d) ≤ (r : ℝ) * Real.log 4 := by
    have h := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    exact hlogd.trans (hrlo.trans (by simpa only [mul_one] using h))
  have hpow : 1 / d ≤ (4 : ℝ) ^ r := by
    have h := Real.exp_le_exp.mpr harg
    rw [Real.exp_log (div_pos (by norm_num) hd), Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    exact h
  refine ⟨r, hr1, ?_, ?_, ?_, ?_⟩
  · dsimp [t] at hrhi ht ⊢
    linarith only [hrhi, ht]
  · push_cast
    dsimp [t] at hrhi ht ⊢
    linarith only [hrhi, ht]
  · exact hlogd.trans (by dsimp [t]; nlinarith only [ht0])
  · simpa only [mul_comm] using (div_le_iff₀ hd).mp hpow

end OMA.AP4Counting
end assembled_AP4_InverseLogParameters

-- Own component AP4.InverseRank
section assembled_AP4_InverseRank
namespace OMA.AP4Counting

lemma zz154 (t u : ℝ) (r d : ℕ) (ht : 1 / 2 ≤ t) (hu : 0 ≤ u)
    (hr : (r : ℝ) ≤ 16384 * t) (hs : ((r + 2 : ℕ) : ℝ) ≤ 16384 * t)
    (hU : u ≤ 16384 * t)
    (hd : d ≤ ⌈128 * (Real.log 2 +
      ((4096 * r ^ 2 * (r + 2) ^ 2 : ℕ) : ℝ) * u)⌉₊) :
    max 1 (d : ℝ) ≤ (2 : ℝ) ^ 100 * t ^ 5 := by
  let Q : ℝ := 128 * (Real.log 2 + 4096 * (r : ℝ) ^ 2 *
    (((r + 2 : ℕ) : ℝ)) ^ 2 * u)
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hd' : d ≤ ⌈Q⌉₊ := by
    simpa only [Q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hd
  have hc : (d : ℝ) ≤ Q + 1 := by
    have he : (d : ℝ) ≤ (⌈Q⌉₊ : ℝ) := by exact_mod_cast hd'
    exact he.trans (Nat.ceil_lt_add_one hQ0).le
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hprod : 0 ≤ 4096 * (r : ℝ) ^ 2 * (((r + 2 : ℕ) : ℝ)) ^ 2 * u := by positivity
  have hpre : max 1 (d : ℝ) ≤
      2 + 128 * (1 + 4096 * (r : ℝ) ^ 2 * (((r + 2 : ℕ) : ℝ)) ^ 2 * u) := by
    apply max_le
    · nlinarith only [hprod]
    · dsimp [Q] at hc
      nlinarith only [hc, hlog2]
  exact zz204 t (r : ℝ) ((r + 2 : ℕ) : ℝ) u (max 1 (d : ℝ)) ht
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hu hr hs hU hpre

lemma zz238 (t d R : ℝ) (ht : 1 / 2 ≤ t) (hd : 0 < d) (hd1 : d ≤ 1)
    (hu : Real.log (1 / d) ≤ 16384 * t) (hR1 : 1 ≤ R)
    (hR : R ≤ (2 : ℝ) ^ 100 * t ^ 5) :
    0 < d / (8 * R) ∧ d / (8 * R) ≤ 1 ∧
      16 * R * Real.log (64 / (d / (8 * R))) ≤ (2 : ℝ) ^ 220 * t ^ 12 ∧
      16 * R ≤ (2 : ℝ) ^ 220 * t ^ 12 ∧
      20010 * t ≤ (2 : ℝ) ^ 220 * t ^ 12 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have h8 : 0 < 8 * R := by positivity
  have hρ : 0 < d / (8 * R) := div_pos hd h8
  have hρ1 : d / (8 * R) ≤ 1 := (div_le_one h8).mpr (by linarith only [hd1, hR1])
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog64 : Real.log 64 ≤ 6 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
    linarith only [hlog2]
  have hlog8 : Real.log (8 * R) ≤ 8 * R :=
    (Real.log_le_sub_one_of_pos h8).trans (by linarith)
  have he : (64 : ℝ) / (d / (8 * R)) = 64 * (8 * R) * (1 / d) := by
    field_simp
    <;> ring
  have hlog : Real.log (64 / (d / (8 * R))) =
      Real.log 64 + Real.log (8 * R) + Real.log (1 / d) := by
    rw [he, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  have hupper : Real.log (64 / (d / (8 * R))) ≤ 16384 * t + 8 * R + 6 := by
    rw [hlog]
    linarith only [hlog64, hlog8, hu]
  obtain ⟨hbudget, hlength, hcorrelation⟩ := zz128 t R ht hR1 hR
  exact ⟨hρ, hρ1, (mul_le_mul_of_nonneg_left hupper (by positivity)).trans hbudget,
    hlength, hcorrelation⟩

end OMA.AP4Counting
end assembled_AP4_InverseRank

-- Own component AP4.BohrParameters
section assembled_AP4_BohrParameters
namespace OMA.AP4Counting

                                                                           
                                       
theorem zz10 (P R ρ : ℝ) (d : ℕ)
    (hP : 1 < P) (hR : 1 ≤ R) (hd : (d : ℝ) ≤ R)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hbudget : 16 * R * Real.log (64 / ρ) ≤ Real.log P) :
    ∃ m L : ℕ, 0 < m ∧ 0 < L ∧
      (((m + 1 : ℕ) : ℝ) ^ (2 * d) < P) ∧ 2 * (L : ℝ) ≤ P ∧
      2 * (L : ℝ) * (4 / (m : ℝ)) ≤ ρ ∧
      Real.exp (Real.log P / (16 * R)) ≤ (L : ℝ) := by
  have hP0 : 0 < P := lt_trans (by norm_num) hP
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let v : ℝ := Real.log P / (16 * R)
  let Y : ℝ := Real.exp v
  let X : ℝ := Real.exp (2 * v)
  let m : ℕ := ⌈X⌉₊
  let x : ℝ := ρ * (m : ℝ) / 32
  let L : ℕ := ⌈x⌉₊
  have hV : Real.log (64 / ρ) ≤ v :=
    (le_div_iff₀ (by positivity : 0 < 16 * R)).mpr
      (by simpa only [mul_comm] using hbudget)
  have hratio : (2 : ℝ) ≤ 64 / ρ :=
    (le_div_iff₀ hρ).mpr (by linarith only [hρ1])
  have hlog2 : Real.log 2 ≤ v := (Real.log_le_log (by norm_num) hratio).trans hV
  have hv : 0 < v := lt_of_lt_of_le (Real.log_pos (by norm_num)) hlog2
  have hY : 64 / ρ ≤ Y := by
    have h := Real.exp_le_exp.mpr hV
    rw [Real.exp_log (by positivity : 0 < 64 / ρ)] at h
    exact h
  have hY2 : 2 ≤ Y := hratio.trans hY
  have hY0 : 0 ≤ Y := Real.exp_nonneg _
  have hYρ : 64 ≤ ρ * Y := by
    have h := (div_le_iff₀ hρ).mp hY
    simpa only [mul_comm] using h
  have hXeq : X = Y * Y := by
    dsimp [X, Y]
    rw [show 2 * v = v + v by ring, Real.exp_add]
  have hX4 : 4 ≤ X := by
    rw [hXeq]
    nlinarith only [hY2, sq_nonneg (Y - 2)]
  have hmlo : X ≤ (m : ℝ) := Nat.le_ceil X
  have hmhi : (m : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith only [hX4])
  have hmr : 0 < (m : ℝ) := by linarith only [hmlo, hX4]
  have hxlo : 2 * Y ≤ x := by
    dsimp [x]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have h1 := mul_le_mul_of_nonneg_left hmlo hρ.le
    have h2 := mul_le_mul_of_nonneg_right hYρ hY0
    rw [hXeq] at h1
    nlinarith only [h1, h2]
  have hx1 : 1 ≤ x := by linarith only [hxlo, hY2]
  have hLlo : x ≤ (L : ℝ) := Nat.le_ceil x
  have hLhi : (L : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith only [hx1])
  have hLupper : (L : ℝ) ≤ ρ * (m : ℝ) / 16 := by
    calc
      _ ≤ 2 * x := by linarith only [hLhi, hx1]
      _ = _ := by dsimp [x]; ring
  have hLlower : Y ≤ (L : ℝ) := by linarith only [hxlo, hLlo, hY2]
  have hmplus : ((m + 1 : ℕ) : ℝ) ≤ 2 * X := by
    push_cast
    linarith only [hmhi, hX4]
  have hRv : 16 * R * v = Real.log P := by
    calc
      _ = v * (16 * R) := by ring
      _ = _ := div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 16 * R))
  have hXupper : X ≤ P := by
    calc
      _ ≤ Real.exp (Real.log P) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hR hv.le
        nlinarith only [h, hRv, hv.le]
      _ = _ := Real.exp_log hP0
  have hmupper : (m : ℝ) ≤ 2 * P := by
    have h := mul_le_mul_of_nonneg_left hXupper (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hmhi, hX4, h]
  have hLM : (L : ℝ) ≤ (m : ℝ) / 16 := by
    have h := mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    exact hLupper.trans (div_le_div_of_nonneg_right (by simpa only [one_mul] using h) (by norm_num))
  have htwolen : 2 * (L : ℝ) ≤ P := by linarith only [hLM, hmupper, hP0.le]
  have hscale : 2 * (L : ℝ) * (4 / (m : ℝ)) ≤ ρ := by
    calc
      _ = (8 * (L : ℝ)) / (m : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hmr).mpr (by nlinarith only [hLupper, mul_nonneg hρ.le hmr.le])
  let b : ℝ := Real.log 2 + 2 * v
  have hb0 : 0 ≤ b := by dsimp [b]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hb : b ≤ 3 * v := by dsimp [b]; linarith only [hlog2]
  have hmexp : ((m + 1 : ℕ) : ℝ) ≤ Real.exp b := by
    calc
      _ ≤ 2 * X := hmplus
      _ = _ := by dsimp [X, b]; rw [Real.exp_add, Real.exp_log (by norm_num)]
  have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) hmexp (2 * d)
  have hpoweq : Real.exp b ^ (2 * d) = Real.exp (((2 * d : ℕ) : ℝ) * b) := by
    rw [Real.exp_nat_mul]
  have harg : (((2 * d : ℕ) : ℝ) * b) ≤ 6 * R * v := by
    have h2d : ((2 * d : ℕ) : ℝ) ≤ 2 * R := by
      push_cast
      exact mul_le_mul_of_nonneg_left hd (by norm_num)
    have h := mul_le_mul h2d hb hb0 (by positivity : (0 : ℝ) ≤ 2 * R)
    nlinarith only [h]
  have harglt : (((2 * d : ℕ) : ℝ) * b) < Real.log P := by
    have hpLog : 0 < Real.log P := Real.log_pos hP
    nlinarith only [harg, hRv, hpLog]
  have hgrid : ((m + 1 : ℕ) : ℝ) ^ (2 * d) < P := by
    calc
      _ ≤ Real.exp (((2 * d : ℕ) : ℝ) * b) := by simpa only [hpoweq] using hpow
      _ < Real.exp (Real.log P) := Real.exp_lt_exp.mpr harglt
      _ = _ := Real.exp_log hP0
  refine ⟨m, L, ?_, ?_, hgrid, htwolen, hscale, hLlower⟩
  · exact_mod_cast hmr
  · have h : 0 < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos v) hLlower
    exact_mod_cast h

end OMA.AP4Counting
end assembled_AP4_BohrParameters

-- Own component AP4.InverseErrorBudget
section assembled_AP4_InverseErrorBudget
namespace OMA.AP4Counting

lemma zz38 (δ d : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 0 ≤ d) (hmass : (δ / 2) ^ 10000 ≤ d) :
    Real.exp (-20010 * Real.log (3 / δ)) ≤ (δ ^ 8 / 2) * d / 2 := by
  have ht : Real.log (δ / 3) = -Real.log (3 / δ) := by
    rw [Real.log_div (ne_of_gt hδ) (by norm_num),
      Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hδ)]
    ring
  have hexp : Real.exp (-20010 * Real.log (3 / δ)) = (δ / 3) ^ 20010 := by
    calc
      _ = Real.exp (((20010 : ℕ) : ℝ) * Real.log (δ / 3)) := by rw [ht]; congr 1; ring
      _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (div_pos hδ (by norm_num))]
  have hb0 : 0 ≤ δ / 2 := by positivity
  have hb1 : δ / 2 ≤ 1 := by linarith only [hδ1]
  have hsmall : (δ / 2) ^ 10002 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hb0 hb1 10002
  have height : (δ / 2) ^ 8 ≤ δ ^ 8 / 4 := by
    rw [div_pow]
    norm_num
    nlinarith only [pow_nonneg hδ.le 8]
  calc
    _ = (δ / 3) ^ 20010 := hexp
    _ ≤ (δ / 2) ^ 20010 := pow_le_pow_left₀ (by positivity) (by linarith only [hδ.le]) _
    _ = (δ / 2) ^ 10008 * (δ / 2) ^ 10002 := by rw [← pow_add]
    _ ≤ (δ / 2) ^ 10008 * 1 := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = (δ / 2) ^ 8 * (δ / 2) ^ 10000 := by rw [mul_one, ← pow_add]
    _ ≤ (δ ^ 8 / 4) * d := mul_le_mul height hmass (by positivity) (by positivity)
    _ = _ := by ring

lemma zz4 (δ d B : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hd : 0 ≤ d) (hmass : (δ / 2) ^ 10000 ≤ d)
    (hB : 20010 * Real.log (3 / δ) ≤ B) :
    Real.exp (-B) ≤ (δ ^ 8 / 2) * d / 2 :=
  (Real.exp_le_exp.mpr (neg_le_neg hB)).trans
    (by simpa only [neg_mul] using zz38 δ d hδ hδ1 hd hmass)

end OMA.AP4Counting
end assembled_AP4_InverseErrorBudget

-- Own component AP4.QuadraticTwist
section assembled_AP4_QuadraticTwist
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {K : Type*} [CommRing K] [Fintype K]

noncomputable def zz327 (f : K → ℝ) (χ : AddChar K ℂ) (κ : K) (x : K) : ℂ :=
  (f x : ℂ) * conj (χ (κ * x ^ 2))

noncomputable def zz305 (f : K → ℝ) (χ : AddChar K ℂ) (κ c : K) (x : K) : ℂ :=
  (f x : ℂ) * χ (κ * x ^ 2 - c * x)

lemma zz112 (χ : AddChar K ℂ) (κ c h x : K) :
    χ (κ * h ^ 2) * conj (χ (κ * (x + h) ^ 2)) * χ (κ * x ^ 2 - c * x) =
      conj (χ ((2 * κ * h + c) * x)) := by
  calc
    _ = χ (κ * h ^ 2 - κ * (x + h) ^ 2 + (κ * x ^ 2 - c * x)) := by
      simp only [AddChar.map_add_eq_mul, AddChar.map_sub_eq_div, div_eq_mul_inv,
        AddChar.inv_apply_eq_conj] <;> ring
    _ = χ (-((2 * κ * h + c) * x)) := by congr 1; ring
    _ = _ := AddChar.map_neg_eq_conj χ _

lemma zz91 (f : K → ℝ) (χ : AddChar K ℂ) (κ c h x : K) :
    (f x : ℂ) * (f (x + h) : ℂ) * conj (χ ((2 * κ * h + c) * x)) =
      χ (κ * h ^ 2) * (zz327 f χ κ (x + h) * zz305 f χ κ c x) := by
  rw [← zz112 χ κ c h x]
  unfold zz327 zz305
  ring

lemma zz70 (f : K → ℝ) (χ : AddChar K ℂ) (κ c h : K) :
    (𝔼 x : K, (f x : ℂ) * (f (x + h) : ℂ) * conj (χ ((2 * κ * h + c) * x))) =
      χ (κ * h ^ 2) * (𝔼 x : K, zz327 f χ κ (x + h) * zz305 f χ κ c x) := by
  simp_rw [zz91]
  exact (mul_expect _ _ _).symm

lemma zz19 (f : K → ℝ) (χ ψ : AddChar K ℂ) (κ c h : K)
    (hψ : ∀ x, ψ x = χ ((2 * κ * h + c) * x)) :
    ‖zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) ψ‖ =
      ‖𝔼 x : K, zz327 f χ κ (x + h) * zz305 f χ κ c x‖ := by
  have he : zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) ψ =
      𝔼 x : K, (f x : ℂ) * (f (x + h) : ℂ) * conj (χ ((2 * κ * h + c) * x)) := by
    unfold zz338
    apply expect_congr rfl
    intro x _
    change conj (ψ x) * ((f x * f (x + h) : ℝ) : ℂ) = _
    rw [hψ, Complex.ofReal_mul]
    ring
  rw [he, zz70, norm_mul, χ.norm_apply, one_mul]

lemma zz155 (f : K → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (χ : AddChar K ℂ) (κ c : K) (x : K) : ‖zz305 f χ κ c x‖ ≤ 1 := by
  rw [zz305, norm_mul, χ.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact hf x

end OMA.AP4Counting
end assembled_AP4_QuadraticTwist

-- Own component AP4.AffineQuadratic
section assembled_AP4_AffineQuadratic
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

lemma zz14 {K : Type*} [Field K]
    (a q slope intercept : K) (hq : q ≠ 0) (h2 : (2 : K) ≠ 0) :
    ∃ κ c : K, ∀ j : ℕ,
      2 * κ * (a + j • q) + c = intercept + j • slope := by
  let κ : K := slope / (2 * q)
  let c : K := intercept - 2 * κ * a
  have hk : 2 * κ * q = slope := by
    calc
      _ = κ * (2 * q) := by ring
      _ = _ := div_mul_cancel₀ _ (mul_ne_zero h2 hq)
  refine ⟨κ, c, ?_⟩
  intro j
  simp only [nsmul_eq_mul]
  dsimp [c]
  calc
    _ = intercept + (j : K) * (2 * κ * q) := by ring
    _ = _ := by rw [hk]

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz71 (F Gf : G → ℂ) (a h : G) :
    (𝔼 x : G, F (x + (a + h)) * Gf x) =
      𝔼 y : G, F (y + h) * Gf (y - a) := by
  calc
    _ = 𝔼 x : G, F ((x + a) + h) * Gf ((x + a) - a) := by
      simp only [add_sub_cancel_right, add_assoc]
    _ = _ := Fintype.expect_equiv (Equiv.addRight a) _ _ (fun x => rfl)

end OMA.AP4Counting
end assembled_AP4_AffineQuadratic

-- Own component AP4.LocalFourier
section assembled_AP4_LocalFourier
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz131 (f : G → ℂ) (χ : AddChar G ℂ) :
    zz338 f (-χ) = 𝔼 x : G, χ x * f x := by
  unfold zz338
  apply expect_congr rfl
  intro x _
  rw [AddChar.neg_apply, AddChar.map_neg_eq_conj, Complex.conj_conj]

noncomputable def zz337 (f g w : G → ℂ) : ℂ :=
  𝔼 x : G, 𝔼 y : G, f (x + y) * g x * w y

lemma zz223 (f g w : G → ℂ) :
    zz337 f g w = ∑ χ : AddChar G ℂ,
      zz338 f χ * zz338 g (-χ) * zz338 w (-χ) := by
  have hpoint (x y : G) : f (x + y) * g x * w y =
      ∑ χ : AddChar G ℂ,
        (zz338 f χ * (χ x * g x)) * (χ y * w y) := by
    rw [← zz274 f (x + y), sum_mul, sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [AddChar.map_add_eq_mul]
    ring
  unfold zz337
  simp_rw [hpoint, expect_sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [← Fintype.expect_mul_expect, ← mul_expect,
    ← zz131, ← zz131]

lemma zz306 (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖zz338 f (-χ)‖ ^ 2) = 𝔼 x : G, ‖f x‖ ^ 2 := by
  calc
    _ = ∑ χ : AddChar G ℂ, ‖zz338 f χ‖ ^ 2 :=
      Equiv.sum_comp (Equiv.neg (AddChar G ℂ)) (fun χ => ‖zz338 f χ‖ ^ 2)
    _ = _ := by simpa only [Complex.normSq_eq_norm_sq] using zz293 f

                                                                       
theorem zz92 (f g w : G → ℂ) (M : ℝ)
    (hM : ∀ χ, ‖zz338 f χ‖ ≤ M) :
    ‖zz337 f g w‖ ^ 2 ≤
      M ^ 2 * (𝔼 x : G, ‖g x‖ ^ 2) * (𝔼 x : G, ‖w x‖ ^ 2) := by
  have hs : ‖zz337 f g w‖ ≤
      M * (∑ χ : AddChar G ℂ, ‖zz338 g (-χ)‖ * ‖zz338 w (-χ)‖) := by
    rw [zz223]
    calc
      _ ≤ ∑ χ : AddChar G ℂ,
          ‖zz338 f χ * zz338 g (-χ) * zz338 w (-χ)‖ := norm_sum_le _ _
      _ ≤ ∑ χ : AddChar G ℂ,
          M * (‖zz338 g (-χ)‖ * ‖zz338 w (-χ)‖) := by
        apply sum_le_sum
        intro χ _
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hM χ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := (mul_sum _ _ _).symm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [mul_pow] at hsq
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (AddChar G ℂ))
    (fun χ => ‖zz338 g (-χ)‖) (fun χ => ‖zz338 w (-χ)‖)
  calc
    _ ≤ M ^ 2 * (∑ χ : AddChar G ℂ,
        ‖zz338 g (-χ)‖ * ‖zz338 w (-χ)‖) ^ 2 := hsq
    _ ≤ M ^ 2 * ((∑ χ : AddChar G ℂ, ‖zz338 g (-χ)‖ ^ 2) *
        (∑ χ : AddChar G ℂ, ‖zz338 w (-χ)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
    _ = _ := by rw [zz306, zz306]; ring

theorem zz7 (f g w : G → ℂ) :
    ∃ χ : AddChar G ℂ, ‖zz337 f g w‖ ^ 2 ≤
      ‖zz338 f χ‖ ^ 2 * (𝔼 x : G, ‖g x‖ ^ 2) * (𝔼 x : G, ‖w x‖ ^ 2) := by
  obtain ⟨χ, _hχ, hmax⟩ := exists_max_image (univ : Finset (AddChar G ℂ))
    (fun χ => ‖zz338 f χ‖) univ_nonempty
  exact ⟨χ, zz92 f g w _ (fun ψ => hmax ψ (mem_univ _))⟩

theorem zz11 (f g w : G → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hg : (∑ x : G, ‖g x‖ ^ 2) ≤ L) (hw : (∑ x : G, ‖w x‖ ^ 2) ≤ L) :
    ∃ χ : AddChar G ℂ,
      ‖∑ x : G, ∑ y : G, f (x + y) * g x * w y‖ ≤
        L * ‖∑ x : G, conj (χ x) * f x‖ := by
  let n : ℝ := Fintype.card G
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hmean (v : G → ℂ) (hv : (∑ x : G, ‖v x‖ ^ 2) ≤ L) :
      (𝔼 x : G, ‖v x‖ ^ 2) ≤ L / n := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hv hn.le
  obtain ⟨χ, hχ⟩ := zz7 f g w
  have hprod : (𝔼 x : G, ‖g x‖ ^ 2) * (𝔼 x : G, ‖w x‖ ^ 2) ≤ (L / n) ^ 2 := by
    simpa only [pow_two] using mul_le_mul (hmean g hg) (hmean w hw)
      (expect_nonneg (fun _ _ => sq_nonneg _)) (div_nonneg hL hn.le)
  have hs : ‖zz337 f g w‖ ≤ (L / n) * ‖zz338 f χ‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (div_nonneg hL hn.le) (norm_nonneg _))
    calc
      _ ≤ ‖zz338 f χ‖ ^ 2 *
          ((𝔼 x : G, ‖g x‖ ^ 2) * (𝔼 x : G, ‖w x‖ ^ 2)) := by simpa only [mul_assoc] using hχ
      _ ≤ ‖zz338 f χ‖ ^ 2 * (L / n) ^ 2 := mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      _ = _ := by ring
  have htri : (∑ x : G, ∑ y : G, f (x + y) * g x * w y) =
      (Fintype.card G : ℂ) ^ 2 * zz337 f g w := by
    have hinner (x : G) : (∑ y : G, f (x + y) * g x * w y) =
        (Fintype.card G : ℂ) * (𝔼 y : G, f (x + y) * g x * w y) :=
      (Fintype.card_mul_expect _).symm
    have houter : (∑ x : G, 𝔼 y : G, f (x + y) * g x * w y) =
        (Fintype.card G : ℂ) * zz337 f g w :=
      (Fintype.card_mul_expect _).symm
    calc
      _ = ∑ x : G, (Fintype.card G : ℂ) * (𝔼 y : G, f (x + y) * g x * w y) :=
        sum_congr rfl (fun x _ => hinner x)
      _ = (Fintype.card G : ℂ) * (∑ x : G, 𝔼 y : G, f (x + y) * g x * w y) :=
        (mul_sum _ _ _).symm
      _ = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ) * zz337 f g w) :=
        congrArg (fun z : ℂ => (Fintype.card G : ℂ) * z) houter
      _ = _ := by ring
  have hfour : (∑ x : G, conj (χ x) * f x) =
      (Fintype.card G : ℂ) * zz338 f χ := by
    rw [zz338]
    exact (Fintype.card_mul_expect _).symm
  refine ⟨χ, ?_⟩
  rw [htri, hfour, norm_mul, norm_mul, norm_pow]
  have hnorm : ‖(Fintype.card G : ℂ)‖ = n := by simp [n]
  rw [hnorm]
  have hscaled := mul_le_mul_of_nonneg_left hs (sq_nonneg n)
  have he : n ^ 2 * ((L / n) * ‖zz338 f χ‖) = L * (n * ‖zz338 f χ‖) := by
    field_simp <;> ring
  rwa [he] at hscaled

end OMA.AP4Counting
end assembled_AP4_LocalFourier

-- Own component AP4.FiniteWindows
section assembled_AP4_FiniteWindows
open Finset
open scoped BigOperators
open Classical

namespace OMA.AP4Counting

lemma zz176 {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (L : ℕ) (hL : L ≤ n) (F : ZMod n → M) :
    (∑ x : ZMod n, if x.val < L then F x else 0) =
      ∑ j ∈ range L, F (j : ZMod n) := by
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · intro x _ y _ he
    exact ZMod.val_injective n he
  · intro j hj
    have hjL : j < L := mem_range.mp hj
    have hjn : j < n := lt_of_lt_of_le hjL hL
    refine ⟨(j : ZMod n), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [ZMod.val_natCast_of_lt hjn] using hjL
    · exact ZMod.val_natCast_of_lt hjn
  · intro x _
    rw [ZMod.natCast_zmod_val]

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def zz287 (F Gf : G → ℂ) (w : ℕ → ℂ) (q : G)
    (L : ℕ) (a : G) : ℂ :=
  ∑ i ∈ range L, ∑ j ∈ range L,
    F (a + (i + j) • q) * Gf (a + i • q) * w j

lemma zz224 (F Gf : G → ℂ) (w : ℕ → ℂ) (q : G) (L : ℕ) :
    (∑ a : G, zz287 F Gf w q L a) =
      (L : ℂ) * (∑ x : G, ∑ j ∈ range L, F (x + j • q) * Gf x * w j) := by
  have hshift (i : ℕ) :
      (∑ a : G, ∑ j ∈ range L,
        F (a + (i + j) • q) * Gf (a + i • q) * w j) =
      ∑ x : G, ∑ j ∈ range L, F (x + j • q) * Gf x * w j := by
    calc
      _ = ∑ a : G, ∑ j ∈ range L,
          F ((a + i • q) + j • q) * Gf (a + i • q) * w j := by
        simp only [add_nsmul, add_assoc]
      _ = _ := Equiv.sum_comp (Equiv.addRight (i • q))
        (fun x => ∑ j ∈ range L, F (x + j • q) * Gf x * w j)
  unfold zz287
  rw [sum_comm]
  simp only [hshift, sum_const, card_range, nsmul_eq_mul]

noncomputable def zz342 (F : G → ℂ) (a q : G) (n : ℕ) (x : ZMod n) : ℂ :=
  F (a + x.val • q)

noncomputable def zz288 (F : G → ℂ) (a q : G)
    (n L : ℕ) (x : ZMod n) : ℂ :=
  if x.val < L then F (a + x.val • q) else 0

noncomputable def zz289 (w : ℕ → ℂ) (n L : ℕ) (x : ZMod n) : ℂ :=
  if x.val < L then w x.val else 0

lemma zz205 (F Gf : G → ℂ) (w : ℕ → ℂ) (a q : G)
    (L : ℕ) [NeZero (2 * L)] (hL : 0 < L) :
    (∑ u : ZMod (2 * L), ∑ v : ZMod (2 * L),
      zz342 F a q (2 * L) (u + v) * zz288 Gf a q (2 * L) L u *
        zz289 w (2 * L) L v) = zz287 F Gf w q L a := by
  have hn : L ≤ 2 * L := by omega
  have he (u : ZMod (2 * L)) :
      (∑ v : ZMod (2 * L),
        zz342 F a q (2 * L) (u + v) * zz288 Gf a q (2 * L) L u *
          zz289 w (2 * L) L v) =
      if u.val < L then
        ∑ j ∈ range L, zz342 F a q (2 * L) (u + (j : ZMod (2 * L))) *
          Gf (a + u.val • q) * w j else 0 := by
    by_cases hu : u.val < L
    · rw [if_pos hu]
      calc
        _ = ∑ v : ZMod (2 * L), if v.val < L then
            zz342 F a q (2 * L) (u + v) * Gf (a + u.val • q) * w v.val else 0 := by
          apply sum_congr rfl
          intro v _
          by_cases hv : v.val < L <;> simp [zz288, zz289, hu, hv]
        _ = _ := by
          rw [zz176 L hn]
          apply sum_congr rfl
          intro j hj
          rw [ZMod.val_natCast_of_lt (show j < 2 * L from lt_of_lt_of_le (mem_range.mp hj) hn)]
    · simp only [zz288, if_neg hu, mul_zero, zero_mul, sum_const_zero]
  simp_rw [he]
  rw [zz176 L hn]
  unfold zz287
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hiL := mem_range.mp hi
  have hjL := mem_range.mp hj
  have hiv : (i : ZMod (2 * L)).val = i := ZMod.val_natCast_of_lt (by omega)
  have hs : ((i : ZMod (2 * L)) + (j : ZMod (2 * L))).val = i + j := by
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)]
  simp only [zz342, hiv, hs]

end OMA.AP4Counting
end assembled_AP4_FiniteWindows

-- Own component AP4.UnitDual
section assembled_AP4_UnitDual
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

noncomputable def zz364 (z : ℂ) : ℂ := conj z / (‖z‖ : ℂ)

lemma zz343 (z : ℂ) : zz364 z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [zz364, hz]
  · have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have hs : conj z * z = (‖z‖ : ℂ) * (‖z‖ : ℂ) := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, pow_two]
    calc
      _ = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) / (‖z‖ : ℂ) := by
        rw [zz364, div_mul_eq_mul_div, hs]
      _ = (‖z‖ : ℂ) * ((‖z‖ : ℂ) / (‖z‖ : ℂ)) := by ring
      _ = _ := by rw [div_self hn, mul_one]

lemma zz239 (z : ℂ) : ‖zz364 z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [zz364, hz]
  · rw [zz364, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]

lemma zz290 {I : Type*} (S : Finset I) (a : I → ℂ) :
    ‖∑ i ∈ S, zz364 (a i) * a i‖ = ∑ i ∈ S, ‖a i‖ := by
  simp_rw [zz343]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sum_nonneg (fun i _ => norm_nonneg (a i)))]

lemma zz272 {I : Type*} (S T : Finset I) (hST : S ⊆ T)
    (a : I → ℂ) (β : ℝ) (hβ : ∀ i ∈ S, β ≤ ‖a i‖) :
    β * (S.card : ℝ) ≤ ‖∑ i ∈ T, zz364 (a i) * a i‖ := by
  rw [zz290]
  calc
    _ = ∑ _i ∈ S, β := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, ‖a i‖ := sum_le_sum (fun i hi => hβ i hi)
    _ ≤ ∑ i ∈ T, ‖a i‖ := sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => norm_nonneg _)

end OMA.AP4Counting
end assembled_AP4_UnitDual

-- Own component AP4.IntervalExtraction
section assembled_AP4_IntervalExtraction
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

lemma zz177 {n : ℕ} [NeZero n] (L : ℕ) (hL : L ≤ n)
    (f : ℕ → ℂ) (hf : ∀ j, ‖f j‖ ≤ 1) :
    (∑ u : ZMod n, ‖if u.val < L then f u.val else 0‖ ^ 2) ≤ (L : ℝ) := by
  have he (u : ZMod n) : ‖if u.val < L then f u.val else 0‖ ^ 2 =
      if u.val < L then ‖f u.val‖ ^ 2 else 0 := by
    by_cases hu : u.val < L <;> simp [hu]
  simp_rw [he]
  rw [zz176 L hL]
  calc
    _ = ∑ j ∈ range L, ‖f j‖ ^ 2 := by
      apply sum_congr rfl
      intro j hj
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hj) hL)]
    _ ≤ ∑ _j ∈ range L, (1 : ℝ) := by
      apply sum_le_sum
      intro j _
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf j) 2
    _ = _ := by simp

variable {G : Type*} [AddCommGroup G] [Fintype G]

lemma zz20 (F Gf : G → ℂ) (w : ℕ → ℂ)
    (q a : G) (L : ℕ) [NeZero (2 * L)] (hL : 0 < L)
    (hG : ∀ x, ‖Gf x‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ χ : AddChar (ZMod (2 * L)) ℂ,
      ‖zz287 F Gf w q L a‖ ≤
        (L : ℝ) * ‖∑ u : ZMod (2 * L), conj (χ u) * zz342 F a q (2 * L) u‖ := by
  have hLn : L ≤ 2 * L := by omega
  have hgs : (∑ u : ZMod (2 * L), ‖zz288 Gf a q (2 * L) L u‖ ^ 2) ≤ (L : ℝ) := by
    simpa only [zz288] using
      zz177 L hLn (fun j => Gf (a + j • q)) (fun j => hG _)
  have hws : (∑ u : ZMod (2 * L), ‖zz289 w (2 * L) L u‖ ^ 2) ≤ (L : ℝ) := by
    simpa only [zz289] using zz177 L hLn w hw
  obtain ⟨χ, hχ⟩ := zz11 (zz342 F a q (2 * L))
    (zz288 Gf a q (2 * L) L) (zz289 w (2 * L) L)
    (L : ℝ) (Nat.cast_nonneg _) hgs hws
  rw [zz205 F Gf w a q L hL] at hχ
  exact ⟨χ, hχ⟩

                                                                           
theorem zz93 (F Gf : G → ℂ) (w : ℕ → ℂ) (q : G)
    (L : ℕ) [NeZero (2 * L)] (hL : 0 < L)
    (hG : ∀ x, ‖Gf x‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ χ : G → AddChar (ZMod (2 * L)) ℂ,
      ‖∑ x : G, ∑ j ∈ range L, F (x + j • q) * Gf x * w j‖ ≤
        ∑ a : G, ‖∑ u : ZMod (2 * L), conj (χ a u) * zz342 F a q (2 * L) u‖ := by
  choose χ hχ using fun a => zz20 F Gf w q a L hL hG hw
  let S : ℂ := ∑ x : G, ∑ j ∈ range L, F (x + j • q) * Gf x * w j
  have he : (∑ a : G, zz287 F Gf w q L a) = (L : ℂ) * S :=
    zz224 F Gf w q L
  have hbound : (L : ℝ) * ‖S‖ ≤
      (L : ℝ) * ∑ a : G, ‖∑ u : ZMod (2 * L), conj (χ a u) * zz342 F a q (2 * L) u‖ := by
    calc
      _ = ‖(L : ℂ) * S‖ := by simp [norm_mul]
      _ = ‖∑ a : G, zz287 F Gf w q L a‖ := congrArg norm he.symm
      _ ≤ ∑ a : G, ‖zz287 F Gf w q L a‖ := norm_sum_le _ _
      _ ≤ ∑ a : G, (L : ℝ) *
          ‖∑ u : ZMod (2 * L), conj (χ a u) * zz342 F a q (2 * L) u‖ :=
        sum_le_sum (fun a _ => hχ a)
      _ = _ := (mul_sum _ _ _).symm
  exact ⟨χ, (mul_le_mul_iff_right₀ (show (0 : ℝ) < L by exact_mod_cast hL)).mp hbound⟩

theorem zz39 (F Gf : G → ℂ) (q : G)
    (L : ℕ) [NeZero (2 * L)] (hL : 0 < L) (hG : ∀ x, ‖Gf x‖ ≤ 1)
    (J : Finset ℕ) (hJ : J ⊆ range L) (β : ℝ)
    (hβ : ∀ j ∈ J, β ≤ ‖𝔼 x : G, F (x + j • q) * Gf x‖) :
    ∃ χ : G → AddChar (ZMod (2 * L)) ℂ,
      β * (J.card : ℝ) * (Fintype.card G : ℝ) ≤
        ∑ a : G, ‖∑ u : ZMod (2 * L), conj (χ a u) * zz342 F a q (2 * L) u‖ := by
  let A : ℕ → ℂ := fun j => 𝔼 x : G, F (x + j • q) * Gf x
  let w : ℕ → ℂ := fun j => zz364 (A j)
  let S : ℂ := ∑ x : G, ∑ j ∈ range L, F (x + j • q) * Gf x * w j
  have hsum (j : ℕ) : (∑ x : G, F (x + j • q) * Gf x) =
      (Fintype.card G : ℂ) * A j := (Fintype.card_mul_expect _).symm
  have he : S = (Fintype.card G : ℂ) * (∑ j ∈ range L, w j * A j) := by
    dsimp [S]
    rw [sum_comm]
    simp_rw [← sum_mul, hsum]
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  obtain ⟨χ, hχ⟩ := zz93 F Gf w q L hL hG
    (fun j => zz239 (A j))
  refine ⟨χ, ?_⟩
  calc
    _ = (Fintype.card G : ℝ) * (β * (J.card : ℝ)) := by ring
    _ ≤ (Fintype.card G : ℝ) * ‖∑ j ∈ range L, w j * A j‖ :=
      mul_le_mul_of_nonneg_left (zz272 J (range L) hJ A β hβ) (Nat.cast_nonneg _)
    _ = ‖S‖ := by rw [he, norm_mul]; simp
    _ ≤ _ := hχ

end OMA.AP4Counting
end assembled_AP4_IntervalExtraction

-- Own component AP4.CharacterPhases
section assembled_AP4_CharacterPhases
open scoped ComplexConjugate

namespace OMA.AP4Counting

noncomputable def zz344 {n : ℕ} (b : ZMod n) : ℝ := (b.val : ℝ) / (n : ℝ)

variable {n : ℕ} [NeZero n]

lemma zz178 (b : ZMod n) :
    ZMod.stdAddChar b = Complex.exp (2 * Real.pi * Complex.I * (zz344 b : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold zz344
  push_cast
  congr 1
  ring

lemma zz179 (b : ZMod n) (j : ℕ) :
    ZMod.stdAddChar b ^ j =
      Complex.exp (2 * Real.pi * Complex.I * ((zz344 b * (j : ℝ) : ℝ) : ℂ)) := by
  rw [zz178, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma zz56 (χ : AddChar (ZMod n) ℂ) (j : ℕ) :
    conj (χ (j : ZMod n)) = Complex.exp (2 * Real.pi * Complex.I *
      ((zz344 (-(AddChar.zmodAddEquiv.symm χ)) * (j : ℝ) : ℝ) : ℂ)) := by
  let ξ : ZMod n := AddChar.zmodAddEquiv.symm χ
  have hχ : χ = AddChar.zmodAddEquiv ξ :=
    ((AddChar.zmodAddEquiv : ZMod n ≃+ AddChar (ZMod n) ℂ).apply_symm_apply χ).symm
  calc
    _ = ZMod.stdAddChar (j • (-ξ)) := by
      rw [hχ, zz101, ← AddChar.map_neg_eq_conj]
      congr 1
      simp only [nsmul_eq_mul]
      ring
    _ = ZMod.stdAddChar (-ξ) ^ j := AddChar.map_nsmul_eq_pow _ _ _
    _ = _ := zz179 (-ξ) j

noncomputable def zz328 (θ φ : ℝ) (j : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((θ * (j : ℝ) ^ 2 + φ * (j : ℝ) : ℝ) : ℂ))

lemma zz57 (k a q : ZMod n) (j : ℕ) :
    ZMod.stdAddChar (k * (a + j • q) ^ 2) =
      ZMod.stdAddChar (k * a ^ 2) *
        zz328 (zz344 (k * q ^ 2)) (zz344 (2 * k * a * q)) j := by
  have he : k * (a + j • q) ^ 2 =
      k * a ^ 2 + j • (2 * k * a * q) + (j ^ 2) • (k * q ^ 2) := by
    simp only [nsmul_eq_mul, Nat.cast_pow]
    ring
  rw [he, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow,
    zz179, zz179]
  unfold zz328
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma zz132 (θ φ ψ : ℝ) (j : ℕ) :
    zz328 θ φ j *
      Complex.exp (2 * Real.pi * Complex.I * ((ψ * (j : ℝ) : ℝ) : ℂ)) =
        zz328 θ (φ + ψ) j := by
  unfold zz328
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end OMA.AP4Counting
end assembled_AP4_CharacterPhases

-- Own component AP4.WindowQuadratic
section assembled_AP4_WindowQuadratic
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

lemma zz317 {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (F : ZMod n → M) : (∑ u : ZMod n, F u) = ∑ j ∈ range n, F (j : ZMod n) := by
  calc
    _ = ∑ u : ZMod n, if u.val < n then F u else 0 := by
      simp only [ZMod.val_lt, if_true]
    _ = _ := zz176 n le_rfl F

variable {p n : ℕ} [NeZero p] [NeZero n]

lemma zz113 (f : ZMod p → ℝ) (κ a q : ZMod p)
    (χ : AddChar (ZMod n) ℂ) (j : ℕ) :
    conj (χ (j : ZMod n)) * zz327 f ZMod.stdAddChar κ (a + j • q) =
      ZMod.stdAddChar ((-κ) * a ^ 2) * ((f (a + j • q) : ℂ) *
        zz328 (zz344 ((-κ) * q ^ 2))
          (zz344 (2 * (-κ) * a * q) +
            zz344 (-(AddChar.zmodAddEquiv.symm χ))) j) := by
  have hconj : conj (ZMod.stdAddChar (κ * (a + j • q) ^ 2)) =
      ZMod.stdAddChar ((-κ) * (a + j • q) ^ 2) := by
    rw [← AddChar.map_neg_eq_conj]
    congr 1
    ring
  unfold zz327
  rw [hconj, zz57, zz56]
  have hm := zz132
    (zz344 ((-κ) * q ^ 2)) (zz344 (2 * (-κ) * a * q))
    (zz344 (-(AddChar.zmodAddEquiv.symm χ))) j
  rw [← hm]
  ring

lemma zz58 (f : ZMod p → ℝ) (κ a q : ZMod p)
    (χ : AddChar (ZMod n) ℂ) :
    ‖∑ u : ZMod n, conj (χ u) * zz342 (zz327 f ZMod.stdAddChar κ) a q n u‖ =
      ‖∑ j ∈ range n, (f (a + j • q) : ℂ) *
        zz328 (zz344 ((-κ) * q ^ 2))
          (zz344 (2 * (-κ) * a * q) +
            zz344 (-(AddChar.zmodAddEquiv.symm χ))) j‖ := by
  have he : (∑ u : ZMod n, conj (χ u) *
      zz342 (zz327 f ZMod.stdAddChar κ) a q n u) =
      ZMod.stdAddChar ((-κ) * a ^ 2) *
        (∑ j ∈ range n, (f (a + j • q) : ℂ) *
          zz328 (zz344 ((-κ) * q ^ 2))
            (zz344 (2 * (-κ) * a * q) +
              zz344 (-(AddChar.zmodAddEquiv.symm χ))) j) := by
    rw [zz317, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [zz342, ZMod.val_natCast_of_lt (mem_range.mp hj)]
    exact zz113 f κ a q χ j
  rw [he, norm_mul, AddChar.norm_apply, one_mul]

end OMA.AP4Counting
end assembled_AP4_WindowQuadratic

-- Own component AP4.InverseCorrelation
section assembled_AP4_InverseCorrelation
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {p : ℕ} [Fact p.Prime]

lemma zz21 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (h : ZMod p) (χ : AddChar (ZMod p) ℂ) :
    Complex.normSq (zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) χ) ≤
      ‖zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) χ‖ := by
  have hb : ∀ x : ZMod p, ‖((f x * f (x + h) : ℝ) : ℂ)‖ ≤ 1 := by
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs, zz356] using zz260 f hf h x
  have hn := zz146 _ hb χ
  rw [Complex.normSq_eq_norm_sq]
  nlinarith only [hn, norm_nonneg (zz338 (fun x => ((f x * f (x + h) : ℝ) : ℂ)) χ)]

                                                                        
                                                              
theorem zz2 (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p)
    (a₀ q slope intercept : ZMod p) (hq : q ≠ 0) (h2 : (2 : ZMod p) ≠ 0)
    (L : ℕ) [NeZero (2 * L)] (hL : 0 < L) (J : Finset ℕ) (hJ : J ⊆ range L)
    (β : ℝ)
    (hfreq : ∀ j ∈ J, ξ (a₀ + j • q) = intercept + j • slope)
    (hcoeff : ∀ j ∈ J, β ≤ Complex.normSq
      (zz338 (fun x => ((f x * f (x + (a₀ + j • q)) : ℝ) : ℂ))
        (AddChar.zmodAddEquiv (ξ (a₀ + j • q))))) :
    ∃ θ φ : ZMod p → ℝ,
      β * (J.card : ℝ) * (p : ℝ) ≤
        ∑ a : ZMod p, ‖∑ j ∈ range (2 * L), (f (a + j • q) : ℂ) * zz328 (θ a) (φ a) j‖ := by
  obtain ⟨κ, c, hκ⟩ := zz14 a₀ q slope intercept hq h2
  let F : ZMod p → ℂ := zz327 f ZMod.stdAddChar κ
  let Gf : ZMod p → ℂ := fun x => zz305 f ZMod.stdAddChar κ c (x - a₀)
  have hG : ∀ x, ‖Gf x‖ ≤ 1 := fun x => zz155 f hf _ κ c _
  have hmean : ∀ j ∈ J, β ≤ ‖𝔼 x : ZMod p, F (x + j • q) * Gf x‖ := by
    intro j hj
    have he : ξ (a₀ + j • q) = 2 * κ * (a₀ + j • q) + c :=
      (hfreq j hj).trans (hκ j).symm
    have hχ (x : ZMod p) :
        (AddChar.zmodAddEquiv (ξ (a₀ + j • q))) x =
          ZMod.stdAddChar ((2 * κ * (a₀ + j • q) + c) * x) := by
      rw [zz101, he]
    have hn := zz19 f ZMod.stdAddChar
      (AddChar.zmodAddEquiv (ξ (a₀ + j • q))) κ c (a₀ + j • q) hχ
    have ht := zz71 F (zz305 f ZMod.stdAddChar κ c) a₀ (j • q)
    calc
      _ ≤ ‖zz338 (fun x => ((f x * f (x + (a₀ + j • q)) : ℝ) : ℂ))
          (AddChar.zmodAddEquiv (ξ (a₀ + j • q)))‖ :=
        (hcoeff j hj).trans (zz21 f hf _ _)
      _ = ‖𝔼 x : ZMod p, F (x + (a₀ + j • q)) * zz305 f ZMod.stdAddChar κ c x‖ := hn
      _ = _ := congrArg norm ht
  obtain ⟨χ, hχ⟩ := zz39 F Gf q L hL hG J hJ β hmean
  simp only [ZMod.card] at hχ
  let θ : ZMod p → ℝ := fun _ => zz344 ((-κ) * q ^ 2)
  let φ : ZMod p → ℝ := fun a => zz344 (2 * (-κ) * a * q) +
    zz344 (-(AddChar.zmodAddEquiv.symm (χ a)))
  refine ⟨θ, φ, hχ.trans_eq ?_⟩
  apply sum_congr rfl
  intro a _
  exact zz58 f κ a q (χ a)

end OMA.AP4Counting
end assembled_AP4_InverseCorrelation

-- Own component AP4.CubeNormalization
section assembled_AP4_CubeNormalization
open Finset
open scoped BigOperators

namespace OMA.AP4Counting

variable {K : Type*} [Field K] [Fintype K]

noncomputable def zz354 (f : K → ℝ) : ℝ :=
  ∑ x : K, ∑ h₁ : K, ∑ h₂ : K, ∑ h₃ : K,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
      f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

lemma zz180 (f : K → ℝ) :
    zz354 f = (Fintype.card K : ℝ) ^ 4 * zz348 f := by
  rw [zz61]
  have h := Fintype.card_mul_expect (fun p : K × K × K × K =>
    f p.1 * f (p.1 + p.2.1) * f (p.1 + p.2.2.1) *
      f (p.1 + p.2.1 + p.2.2.1) * f (p.1 + p.2.2.2) *
      f (p.1 + p.2.1 + p.2.2.2) * f (p.1 + p.2.2.1 + p.2.2.2) *
      f (p.1 + p.2.1 + p.2.2.1 + p.2.2.2))
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type] at h
  unfold zz354 zz329
  convert h.symm using 1 <;> ring

lemma zz206 (f : K → ℝ) (α : ℝ)
    (hraw : (Fintype.card K : ℝ) ^ 4 * α ≤ zz354 f) : α ≤ zz348 f := by
  rw [zz180] at hraw
  have hn : 0 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (mul_le_mul_iff_right₀ (pow_pos hn 4)).mp hraw

end OMA.AP4Counting
end assembled_AP4_CubeNormalization

-- Own component AP4.QuasipolynomialInverse
section assembled_AP4_QuasipolynomialInverse
open Finset
open scoped BigOperators ComplexConjugate
open Classical

namespace OMA.AP4Counting

variable {p : ℕ} [Fact p.Prime]

                                                                
theorem zz59 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsize : (2 : ℝ) ^ 220 * Real.log (3 / δ) ^ 12 ≤ Real.log (p : ℝ))
    (hE : δ ^ 8 ≤ zz348 f) :
    ∃ (N : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ), q ≠ 0 ∧
      Real.exp (Real.log (p : ℝ) / ((2 : ℝ) ^ 220 * Real.log (3 / δ) ^ 12)) ≤ (N : ℝ) ∧
      N ≤ p ∧ (p : ℝ) * (N : ℝ) * Real.exp (-((2 : ℝ) ^ 220 * Real.log (3 / δ) ^ 12)) ≤
        ∑ a : ZMod p, ‖∑ j ∈ range N, (f (a + j • q) : ℂ) * zz328 (θ a) (φ a) j‖ := by
  let t : ℝ := Real.log (3 / δ)
  let B : ℝ := (2 : ℝ) ^ 220 * t ^ 12
  have ht : 1 / 2 ≤ t := zz222 δ hδ hδ1
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  obtain ⟨ξ, D, hD, hden, hFreiman, hcoeff⟩ := zz33 f hf δ hδ hδ1 hE
  have hd : 0 < zz365 D := zz166 D hD
  have hd1 : zz365 D ≤ 1 := (zz319 D).2
  obtain ⟨r, hr, hrr, hrs, hu, hdyadic⟩ := zz130 δ (zz365 D) hδ hδ1 hd hd1 hden
  obtain ⟨Λ, hcard, hslice⟩ := zz90 D hD ξ hFreiman r hr hdyadic
  let R : ℝ := max 1 (Λ.card : ℝ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) hR1
  have hu0 : 0 ≤ Real.log (1 / zz365 D) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd1))
  have hR : R ≤ (2 : ℝ) ^ 100 * t ^ 5 :=
    zz154 t (Real.log (1 / zz365 D)) r Λ.card ht hu0 hrr hrs hu hcard
  obtain ⟨hρ, hρ1, hbudget, hlengthBudget, herrorBudget⟩ :=
    zz238 t (zz365 D) R ht hd hd1 hu hR1 hR
  obtain ⟨m, L, hm, hL, hgrid, htwolen, hscale, hlength⟩ :=
    zz10 (p : ℝ) R (zz365 D / (8 * R)) Λ.card
      hp1 hR1 (le_max_right _ _) hρ hρ1 (hbudget.trans hsize)
  have hLr : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hLp : L ≤ p := by
    have h : (L : ℝ) ≤ (p : ℝ) := (by linarith only [hLr] : (L : ℝ) ≤ 2 * L).trans htwolen
    exact_mod_cast h
  have hgridN : (m + 1) ^ (2 * Λ.card) < p := by exact_mod_cast hgrid
  obtain ⟨q, a₀, slope, intercept, hq, _hcard, hcount, hfreq⟩ := hslice m L hm hLp hgridN hscale
  have hlog16 : (16 : ℝ) ≤ Real.log (p : ℝ) := by
    have h16R : (16 : ℝ) ≤ 16 * R := by linarith only [hR1]
    exact h16R.trans (hlengthBudget.trans hsize)
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hlog16
    have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      exact h
    norm_num at hlog16
    linarith only [hlog16, hlog2]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    exact hp2 (Nat.le_antisymm hple (Fact.out : p.Prime).two_le)
  let J : Finset ℕ := (range L).filter (fun j => a₀ + j • q ∈ D)
  have hJ : J ⊆ range L := filter_subset _ _
  letI : NeZero (2 * L) := ⟨by omega⟩
  obtain ⟨θ, φ, hcorr⟩ := zz2 f hf ξ a₀ q slope intercept hq h2
    L hL J hJ (δ ^ 8 / 2)
    (fun j hj => hfreq j (mem_range.mp (hJ hj)) (mem_filter.mp hj).2)
    (fun j hj => hcoeff _ (mem_filter.mp hj).2)
  have hcountR : (L : ℝ) * (D.card : ℝ) ≤ (p : ℝ) * (J.card : ℝ) := by exact_mod_cast hcount
  have hid : (p : ℝ) * zz365 D = (D.card : ℝ) := by
    rw [zz309, ZMod.card, mul_comm]
    exact div_mul_cancel₀ _ (ne_of_gt hp)
  have hmassJ : zz365 D * (L : ℝ) ≤ (J.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = (L : ℝ) * ((p : ℝ) * zz365 D) := by ring
      _ = (L : ℝ) * (D.card : ℝ) := by rw [hid]
      _ ≤ _ := hcountR
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 16 * R) hlengthBudget
  have harg : Real.log (p : ℝ) / B ≤ Real.log (p : ℝ) / (16 * R) := by
    apply (div_le_div_iff₀ hB (by positivity : 0 < 16 * R)).mpr
    exact mul_le_mul_of_nonneg_left hlengthBudget hlogp.le
  have hexp : Real.exp (-B) ≤ (δ ^ 8 / 2) * zz365 D / 2 :=
    zz4 δ (zz365 D) B hδ hδ1 hd.le hden herrorBudget
  refine ⟨2 * L, q, θ, φ, hq, ?_, ?_, ?_⟩
  · calc
      _ ≤ Real.exp (Real.log (p : ℝ) / (16 * R)) := Real.exp_le_exp.mpr harg
      _ ≤ (L : ℝ) := hlength
      _ ≤ _ := by push_cast; linarith only [hLr]
  · exact_mod_cast htwolen
  · calc
      _ ≤ (p : ℝ) * ((2 * L : ℕ) : ℝ) * ((δ ^ 8 / 2) * zz365 D / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (δ ^ 8 / 2) * (p : ℝ) * (zz365 D * (L : ℝ)) := by push_cast; ring
      _ ≤ (δ ^ 8 / 2) * (p : ℝ) * (J.card : ℝ) :=
        mul_le_mul_of_nonneg_left hmassJ (by positivity)
      _ = (δ ^ 8 / 2) * (J.card : ℝ) * (p : ℝ) := by ring
      _ ≤ _ := hcorr

end OMA.AP4Counting
end assembled_AP4_QuasipolynomialInverse

-- Own component AP4.RawInverseTarget
section assembled_AP4_RawInverseTarget
open Finset
open scoped BigOperators

namespace OMA.AP4Counting

                                                                             
theorem zz94 :
    ∃ (C₁ : ℝ) (K : ℕ), 2 ≤ C₁ ∧ 1 ≤ K ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          C₁ * Real.log (3 / δ) ^ K ≤ Real.log (p : ℝ) →
          (p : ℝ) ^ 4 * δ ^ 8 ≤ zz354 f →
          ∃ (L : ℕ) (q : ZMod p) (θ φ : ZMod p → ℝ), q ≠ 0 ∧
            Real.exp (Real.log (p : ℝ) / (C₁ * Real.log (3 / δ) ^ K)) ≤ (L : ℝ) ∧ L ≤ p ∧
            (p : ℝ) * (L : ℝ) * Real.exp (-C₁ * Real.log (3 / δ) ^ K) ≤
              ∑ a : ZMod p, ‖∑ j ∈ range L, (f (a + j • q) : ℂ) * zz328 (θ a) (φ a) j‖ := by
  refine ⟨(2 : ℝ) ^ 220, 12, by norm_num, by decide, ?_⟩
  intro p inst f hf δ hδ hδ1 hsize hraw
  have hE : δ ^ 8 ≤ zz348 f :=
    zz206 f (δ ^ 8) (by simpa only [ZMod.card] using hraw)
  simpa only [neg_mul] using zz59 f hf δ hδ hδ1 hsize hE

end OMA.AP4Counting
end assembled_AP4_RawInverseTarget

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R2.H1
  simpa only [OMA.AP4Counting.zz354, OMA.AP4Counting.zz328, nsmul_eq_mul]
    using OMA.AP4Counting.zz94
