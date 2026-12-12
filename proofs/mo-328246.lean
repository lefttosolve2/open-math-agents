import OMAStatements.S_mo_328246

namespace OMA.P_mo_328246

open OMA.S_mo_328246

noncomputable section

private lemma complex_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma part1 (n : ℕ) (g gInv : Matrix (Fin n) (Fin n) ℂ)
    (nablaR nablaRhat : Tensor14 n) (Ψ : Tensor12 n)
    (normGradSq normBarGradSq : ℝ)
    (hBianchi : ∀ α i β p k, nablaR α i β p k = nablaR i α β p k) :
    (∀ i p k,
      lapPsiFromCurv gInv nablaR nablaRhat i p k =
        -nablaRicEndo gInv nablaR i p k +
          ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k) ∧
    ((∀ i p k, nablaRicEndo gInv nablaR i p k = 0) →
      (∀ α i β p k, nablaRhat α i β p k = 0) →
      (∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0) ∧
      calabiLaplacianS g gInv 0 Ψ (lapPsiFromCurv gInv nablaR nablaRhat)
        normGradSq normBarGradSq = normBarGradSq + normGradSq) := by
  have hlap : ∀ i p k,
      lapPsiFromCurv gInv nablaR nablaRhat i p k =
        -nablaRicEndo gInv nablaR i p k +
          ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k := by
    intro i p k
    unfold lapPsiFromCurv nablaRicEndo
    simp only [mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    rw [hBianchi α i β p k]
  refine ⟨hlap, ?_⟩
  intro hRic0 hRhat0
  have hlap0 : ∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0 := by
    intro i p k
    rw [hlap i p k, hRic0 i p k, neg_zero, zero_add]
    apply Finset.sum_eq_zero
    intro α _
    apply Finset.sum_eq_zero
    intro β _
    rw [hRhat0 α i β p k, mul_zero]
  refine ⟨hlap0, ?_⟩
  unfold calabiLaplacianS tensorInner ricciTerms raiseRicci
  simp [hlap0]

private lemma part2 (ρ S lapS lapRhoSq gradRhoSq normGradSq normBarGradSq innerGrad C R : ℝ)
    (hS : 0 ≤ S) (hG1 : 0 ≤ normGradSq) (hG2 : 0 ≤ normBarGradSq) (hC : 0 ≤ C) (_hR : 0 < R)
    (hlapS : lapS ≥ normGradSq + normBarGradSq)
    (hgradRho : gradRhoSq ≤ C * R⁻¹ ^ 2)
    (hlapRho : lapRhoSq ≥ -C * R⁻¹ ^ 2)
    (hcs : innerGrad ^ 2 ≤ 8 * ρ ^ 2 * gradRhoSq * S * (normGradSq + normBarGradSq)) :
    ρ ^ 2 * lapS + S * lapRhoSq + 2 * innerGrad ≥ -(9 * C) * R⁻¹ ^ 2 * S := by
  have h2_nn : (0 : ℝ) ≤ 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring]
    exact add_nonneg zero_le_one zero_le_one
  have h4_nn : (0 : ℝ) ≤ 4 := by
    rw [show (4 : ℝ) = 2 * 2 by ring]
    exact mul_nonneg h2_nn h2_nn
  have h8_nn : (0 : ℝ) ≤ 8 := by
    rw [show (8 : ℝ) = 2 * 4 by ring]
    exact mul_nonneg h2_nn h4_nn
  have h32_nn : (0 : ℝ) ≤ 32 := by
    rw [show (32 : ℝ) = 4 * 8 by ring]
    exact mul_nonneg h4_nn h8_nn
  let G := normGradSq + normBarGradSq
  have hG : 0 ≤ G := add_nonneg hG1 hG2
  let A := ρ ^ 2 * G
  let B := 8 * C * R⁻¹ ^ 2 * S
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg ρ) hG
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg h8_nn hC) (sq_nonneg R⁻¹)) hS
  have h4cs : (2 * innerGrad) ^ 2 ≤ (A + B) ^ 2 := by
    have h1 : 4 * innerGrad ^ 2 ≤ 32 * ρ ^ 2 * gradRhoSq * S * G := by
      calc 4 * innerGrad ^ 2 ≤ 4 * (8 * ρ ^ 2 * gradRhoSq * S * G) :=
            mul_le_mul_of_nonneg_left hcs h4_nn
        _ = 32 * ρ ^ 2 * gradRhoSq * S * G := by ring
    have h2 : 32 * ρ ^ 2 * gradRhoSq * S * G ≤ 32 * ρ ^ 2 * (C * R⁻¹ ^ 2) * S * G := by
      have hfac : 0 ≤ 32 * ρ ^ 2 * S * G :=
        mul_nonneg (mul_nonneg (mul_nonneg h32_nn (sq_nonneg ρ)) hS) hG
      calc 32 * ρ ^ 2 * gradRhoSq * S * G = gradRhoSq * (32 * ρ ^ 2 * S * G) := by ring
        _ ≤ (C * R⁻¹ ^ 2) * (32 * ρ ^ 2 * S * G) := mul_le_mul_of_nonneg_right hgradRho hfac
        _ = 32 * ρ ^ 2 * (C * R⁻¹ ^ 2) * S * G := by ring
    have h3 : 32 * ρ ^ 2 * (C * R⁻¹ ^ 2) * S * G = 4 * A * B := by
      dsimp only [A, B]; ring
    have h4 : 4 * A * B ≤ (A + B) ^ 2 := by
      have hd : 0 ≤ (A + B) ^ 2 - 4 * A * B := by
        rw [show (A + B) ^ 2 - 4 * A * B = (A - B) ^ 2 by ring]
        exact sq_nonneg (A - B)
      exact sub_nonneg.mp hd
    calc (2 * innerGrad) ^ 2 = 4 * innerGrad ^ 2 := by ring
      _ ≤ 32 * ρ ^ 2 * gradRhoSq * S * G := h1
      _ ≤ 32 * ρ ^ 2 * (C * R⁻¹ ^ 2) * S * G := h2
      _ = 4 * A * B := h3
      _ ≤ (A + B) ^ 2 := h4
  have hyoung : -(A + B) ≤ 2 * innerGrad := by
    by_contra hlt
    have hneg : 2 * innerGrad < -(A + B) := not_le.mp hlt
    have hpos : A + B < -(2 * innerGrad) := by
      simpa only [neg_neg] using neg_lt_neg hneg
    have hAB : 0 ≤ A + B := add_nonneg hA hB
    have hneg2 : 0 < -(2 * innerGrad) := lt_of_le_of_lt hAB hpos
    have hsq1 : (A + B) * (A + B) ≤ (A + B) * (-(2 * innerGrad)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hpos) hAB
    have hsq2 : (A + B) * (-(2 * innerGrad)) < (-(2 * innerGrad)) * (-(2 * innerGrad)) :=
      mul_lt_mul_of_pos_right hpos hneg2
    have hsq : (A + B) ^ 2 < (2 * innerGrad) ^ 2 := by
      have hlt' := lt_of_le_of_lt hsq1 hsq2
      have heq1 : (A + B) ^ 2 = (A + B) * (A + B) := by ring
      have heq2 : (2 * innerGrad) ^ 2 = (-(2 * innerGrad)) * (-(2 * innerGrad)) := by ring
      rw [heq1, heq2]
      exact hlt'
    exact not_le_of_gt hsq h4cs
  have hterm1 : A ≤ ρ ^ 2 * lapS := mul_le_mul_of_nonneg_left hlapS (sq_nonneg ρ)
  have hterm2 : -C * R⁻¹ ^ 2 * S ≤ S * lapRhoSq := by
    calc -C * R⁻¹ ^ 2 * S = S * (-C * R⁻¹ ^ 2) := by ring
      _ ≤ S * lapRhoSq := mul_le_mul_of_nonneg_left hlapRho hS
  have hsum := add_le_add (add_le_add hterm1 hterm2) hyoung
  have hsimp : A + -C * R⁻¹ ^ 2 * S + -(A + B) = -(9 * C) * R⁻¹ ^ 2 * S := by
    dsimp only [A, B]; ring
  rw [hsimp] at hsum
  exact hsum

private lemma part3 (n : ℕ) (g gInv h : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n)
    (hinvL : gInv * g = 1) (_hinvR : g * gInv = 1) :
    raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv ∧
    ricciTerms g gInv (-g + h) Ψ =
      -calabiS g gInv Ψ +
      ((∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (gInv * h * gInv) j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) +
       (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          gInv j i * (gInv * h * gInv) q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) -
       (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          gInv j i * gInv q p * h k l * Ψ i p k * starRingEnd ℂ (Ψ j q l))).re := by
  have hraise : raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv := by
    unfold raiseRicci
    rw [Matrix.mul_add, Matrix.mul_neg, Matrix.add_mul, Matrix.neg_mul, hinvL, Matrix.one_mul]
  refine ⟨hraise, ?_⟩
  unfold ricciTerms calabiS tensorInner
  rw [hraise]
  set S_c : ℂ := ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    gInv j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)
  set H1 : ℂ := ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    (gInv * h * gInv) j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)
  set H2 : ℂ := ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    gInv j i * (gInv * h * gInv) q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)
  set H3 : ℂ := ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    gInv j i * gInv q p * h k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)
  have hT1 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      (-gInv + gInv * h * gInv) j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      -S_c + H1 := by
    simp only [Matrix.add_apply, Matrix.neg_apply, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, S_c, H1]
  have hT2 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * (-gInv + gInv * h * gInv) q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      -S_c + H2 := by
    simp only [Matrix.add_apply, Matrix.neg_apply, mul_add, mul_neg, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, S_c, H2]
  have hT3 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      gInv j i * gInv q p * (-g + h) k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      -S_c + H3 := by
    simp only [Matrix.add_apply, Matrix.neg_apply, mul_add, mul_neg, add_mul, neg_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, S_c, H3]
  rw [hT1, hT2, hT3]
  have hcomb : (-S_c + H1) + (-S_c + H2) - (-S_c + H3) = -S_c + (H1 + H2 - H3) := by ring
  rw [hcomb, Complex.add_re, Complex.neg_re]

private lemma sum6_diag {n : ℕ} (d1 d2 d3 : Fin n → ℂ) (A B : Tensor12 n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Matrix.diagonal d1 j i * Matrix.diagonal d2 q p * Matrix.diagonal d3 k l *
        A i p k * starRingEnd ℂ (B j q l)) =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
      d1 i * d2 p * d3 k * A i p k * starRingEnd ℂ (B i p k) := by
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl; intro p _
    rw [Finset.sum_eq_single p]
    · apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_eq_single k]
      · simp [Matrix.diagonal_apply_eq]
      · intro l _ hlk
        simp [Matrix.diagonal_apply_ne _ (Ne.symm hlk)]
      · intro hmem; exact absurd (Finset.mem_univ k) hmem
    · intro q _ hqp
      apply Finset.sum_eq_zero; intro k _
      apply Finset.sum_eq_zero; intro l _
      simp [Matrix.diagonal_apply_ne _ hqp]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  · intro j _ hji
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro l _
    simp [Matrix.diagonal_apply_ne _ hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma one_eq_diag_one (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

private lemma complex_mul_conj_re (z : ℂ) : (z * starRingEnd ℂ z).re = Complex.normSq z := by
  simp [Complex.normSq_apply]

private lemma complex_ofReal_mul_re (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private lemma calabiS_id {n : ℕ} (Ψ : Tensor12 n) :
    calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (Ψ i p k) := by
  unfold calabiS tensorInner
  rw [one_eq_diag_one n, sum6_diag]
  simp only [one_mul, complex_re_sum, complex_mul_conj_re]

private lemma tensorInner_id {n : ℕ} (A B : Tensor12 n) :
    tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, A i p k * starRingEnd ℂ (B i p k) := by
  unfold tensorInner
  rw [one_eq_diag_one n, sum6_diag]
  simp only [one_mul]

private lemma ricciTerms_diag {n : ℕ} (μ : Fin n → ℝ) (Ψ : Tensor12 n) :
    let g : Matrix (Fin n) (Fin n) ℂ := 1;
    let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
    ricciTerms g g (-g + h) Ψ =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (-1 + μ i + μ p - μ k) * Complex.normSq (Ψ i p k) := by
  intro g h
  have hp3 := (part3 n g g h Ψ (Matrix.one_mul 1) (Matrix.one_mul 1)).2
  rw [hp3, calabiS_id]
  have hghg : g * h * g = h := by simp [g]
  rw [hghg]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      h j i * g q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ i : ℂ) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)) := by
    have hg : g = Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) := one_eq_diag_one n
    rw [hg, sum6_diag]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro k _
    ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      g j i * h q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ p : ℂ) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)) := by
    have hg : g = Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) := one_eq_diag_one n
    rw [hg, sum6_diag]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro k _
    ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      g j i * g q p * h k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ k : ℂ) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)) := by
    have hg : g = Matrix.diagonal (fun _ : Fin n => (1 : ℂ)) := one_eq_diag_one n
    rw [hg, sum6_diag]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro p _
    apply Finset.sum_congr rfl; intro k _
    ring
  rw [h1, h2, h3]
  simp only [Complex.sub_re, Complex.add_re, complex_re_sum, complex_ofReal_mul_re,
    complex_mul_conj_re, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro k _
  ring

private lemma part4 (n : ℕ) (μ : Fin n → ℝ) (Λ : ℝ) (Ψ lapΨ : Tensor12 n)
    (normGradSq normBarGradSq : ℝ)
    (hμ0 : ∀ i, 0 ≤ μ i) (hμΛ : ∀ i, μ i ≤ Λ) :
    let g : Matrix (Fin n) (Fin n) ℂ := 1;
    let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
    0 ≤ calabiS g g Ψ ∧
    0 ≤ calabiS g g lapΨ ∧
    ricciTerms g g (-g + h) Ψ ≥ -(1 + Λ) * calabiS g g Ψ ∧
    calabiLaplacianS g g (-g + h) Ψ lapΨ normGradSq normBarGradSq ≥
      normBarGradSq + normGradSq - (2 + Λ) * calabiS g g Ψ - calabiS g g lapΨ := by
  intro g h
  have hS_nn : 0 ≤ calabiS g g Ψ := by
    rw [calabiS_id]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hL_nn : 0 ≤ calabiS g g lapΨ := by
    rw [calabiS_id]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hRic : ricciTerms g g (-g + h) Ψ ≥ -(1 + Λ) * calabiS g g Ψ := by
    rw [ricciTerms_diag, calabiS_id, Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    have hcoeff : -(1 + Λ) ≤ -1 + μ i + μ p - μ k := by
      have h1 : 0 ≤ μ i + μ p := add_nonneg (hμ0 i) (hμ0 p)
      have h2 : 0 ≤ Λ - μ k := sub_nonneg.mpr (hμΛ k)
      have h3 : 0 ≤ (-1 + μ i + μ p - μ k) - (-(1 + Λ)) := by
        rw [show (-1 + μ i + μ p - μ k) - (-(1 + Λ)) = (μ i + μ p) + (Λ - μ k) by ring]
        exact add_nonneg h1 h2
      exact sub_nonneg.mp h3
    exact mul_le_mul_of_nonneg_right hcoeff (Complex.normSq_nonneg _)
  have hCS : 2 * (tensorInner g g lapΨ Ψ).re ≥ -calabiS g g Ψ - calabiS g g lapΨ := by
    have hsum : 0 ≤ calabiS g g lapΨ + calabiS g g Ψ + 2 * (tensorInner g g lapΨ Ψ).re := by
      rw [calabiS_id, calabiS_id, tensorInner_id]
      simp only [complex_re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_nonneg; intro i _
      apply Finset.sum_nonneg; intro p _
      apply Finset.sum_nonneg; intro k _
      have hsq : 0 ≤ Complex.normSq (lapΨ i p k + Ψ i p k) := Complex.normSq_nonneg _
      have hexp : Complex.normSq (lapΨ i p k + Ψ i p k) =
          Complex.normSq (lapΨ i p k) + Complex.normSq (Ψ i p k) +
            2 * (lapΨ i p k * starRingEnd ℂ (Ψ i p k)).re := by
        simp [Complex.normSq_apply]
        ring
      rw [← hexp]
      exact hsq
    have hdiff : 0 ≤ 2 * (tensorInner g g lapΨ Ψ).re - (-calabiS g g Ψ - calabiS g g lapΨ) := by
      rw [show 2 * (tensorInner g g lapΨ Ψ).re - (-calabiS g g Ψ - calabiS g g lapΨ) =
          calabiS g g lapΨ + calabiS g g Ψ + 2 * (tensorInner g g lapΨ Ψ).re by ring]
      exact hsum
    exact sub_nonneg.mp hdiff
  refine ⟨hS_nn, hL_nn, hRic, ?_⟩
  unfold calabiLaplacianS
  have h1 : (-calabiS g g Ψ - calabiS g g lapΨ) + (-(1 + Λ) * calabiS g g Ψ) ≤
      2 * (tensorInner g g lapΨ Ψ).re + ricciTerms g g (-g + h) Ψ :=
    add_le_add hCS hRic
  have h2 := add_le_add_left h1 (normBarGradSq + normGradSq)
  have hlhs : ((-calabiS g g Ψ - calabiS g g lapΨ) + -(1 + Λ) * calabiS g g Ψ) +
      (normBarGradSq + normGradSq) =
      normBarGradSq + normGradSq - (2 + Λ) * calabiS g g Ψ - calabiS g g lapΨ := by ring
  have hrhs : (2 * (tensorInner g g lapΨ Ψ).re + ricciTerms g g (-g + h) Ψ) +
      (normBarGradSq + normGradSq) =
      2 * (tensorInner g g lapΨ Ψ).re + normBarGradSq + normGradSq +
      ricciTerms g g (-g + h) Ψ := by ring
  rw [hlhs, hrhs] at h2
  exact h2

private lemma part5 (n : ℕ) (hn : 2 ≤ n) (C₁ : ℝ) :
    ∃ (μ : Fin n → ℝ) (Ψ : Tensor12 n),
      (∀ i, 0 < μ i) ∧
      let g : Matrix (Fin n) (Fin n) ℂ := 1;
      let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
      0 < calabiS g g Ψ ∧
      ricciTerms g g (-g + h) Ψ < -C₁ * calabiS g g Ψ := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    dsimp only [i0, i1] at this
    omega
  have h02 : (0 : ℝ) < 2 := by
    rw [show (2 : ℝ) = 1 + 1 by ring]
    exact add_pos zero_lt_one zero_lt_one
  let M : ℝ := max (C₁ + 3) 2
  have hM1 : C₁ + 3 ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_max_right _ _
  let μ : Fin n → ℝ := fun i => if i = i1 then M else 1
  let Ψ : Tensor12 n := fun i p k => if i = i0 ∧ p = i0 ∧ k = i1 then 1 else 0
  refine ⟨μ, Ψ, ?_, ?_, ?_⟩
  · intro i
    dsimp only [μ]
    split_ifs
    · exact lt_of_lt_of_le h02 hM2
    · exact zero_lt_one
  · rw [calabiS_id]
    rw [Finset.sum_eq_single i0]
    · rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i1]
        · simp [Ψ]
        · intro k _ hki1; simp [Ψ, hki1]
        · intro hmem; exact absurd (Finset.mem_univ i1) hmem
      · intro p _ hpi0
        apply Finset.sum_eq_zero; intro k _
        simp [Ψ, hpi0]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    · intro i _ hii0
      apply Finset.sum_eq_zero; intro p _
      apply Finset.sum_eq_zero; intro k _
      simp [Ψ, hii0]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  · rw [ricciTerms_diag, calabiS_id]
    have hS1 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (Ψ i p k)) = 1 := by
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i1]
          · simp [Ψ]
          · intro k _ hki1; simp [Ψ, hki1]
          · intro hmem; exact absurd (Finset.mem_univ i1) hmem
        · intro p _ hpi0
          apply Finset.sum_eq_zero; intro k _
          simp [Ψ, hpi0]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      · intro i _ hii0
        apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro k _
        simp [Ψ, hii0]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    have hR1 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-1 + μ i + μ p - μ k) * Complex.normSq (Ψ i p k)) = 1 - M := by
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single i0]
        · rw [Finset.sum_eq_single i1]
          · simp [Ψ, μ, h01]
          · intro k _ hki1; simp [Ψ, hki1]
          · intro hmem; exact absurd (Finset.mem_univ i1) hmem
        · intro p _ hpi0
          apply Finset.sum_eq_zero; intro k _
          simp [Ψ, hpi0]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem
      · intro i _ hii0
        apply Finset.sum_eq_zero; intro p _
        apply Finset.sum_eq_zero; intro k _
        simp [Ψ, hii0]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    rw [hS1, hR1]
    have hlt : 0 < (-C₁ * 1) - (1 - M) := by
      have hsub : 0 ≤ M - (C₁ + 3) := sub_nonneg.mpr hM1
      rw [show (-C₁ * 1) - (1 - M) = (M - (C₁ + 3)) + 2 by ring]
      exact add_pos_of_nonneg_of_pos hsub h02
    exact sub_pos.mp hlt

private theorem main_proved : type_of% @OMA.S_mo_328246.main :=
  ⟨part1, part2, part3, part4, part5⟩

end

end OMA.P_mo_328246

theorem OMA.solution : type_of% @OMA.S_mo_328246.main :=
  OMA.P_mo_328246.main_proved
