import OMAStatements.S_mo_328246
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_328246

theorem x5a_part1 : ∀ (n : ℕ) (g gInv : Matrix (Fin n) (Fin n) ℂ) (nablaR nablaRhat : Tensor14 n)
      (Ψ : Tensor12 n) (normGradSq normBarGradSq : ℝ),
      (∀ α i β p k, nablaR α i β p k = nablaR i α β p k) →
      (∀ i p k,
        lapPsiFromCurv gInv nablaR nablaRhat i p k =
          -nablaRicEndo gInv nablaR i p k +
            ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k) ∧
      ((∀ i p k, nablaRicEndo gInv nablaR i p k = 0) →
        (∀ α i β p k, nablaRhat α i β p k = 0) →
        (∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0) ∧
        calabiLaplacianS g gInv 0 Ψ (lapPsiFromCurv gInv nablaR nablaRhat)
          normGradSq normBarGradSq = normBarGradSq + normGradSq) := by
  intro n g gInv nablaR nablaRhat Ψ a b hsym
  have h1 : ∀ i p k,
        lapPsiFromCurv gInv nablaR nablaRhat i p k =
          -nablaRicEndo gInv nablaR i p k +
            ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k := by
    intro i p k
    simp only [lapPsiFromCurv, nablaRicEndo, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, hsym]
  refine ⟨h1, fun hR hRh => ?_⟩
  have h0 : ∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0 := by
    intro i p k
    rw [h1, hR]; simp [hRh]
  refine ⟨h0, ?_⟩
  have : lapPsiFromCurv gInv nablaR nablaRhat = 0 := by
    funext i p k; exact h0 i p k
  rw [this]
  simp [calabiLaplacianS, tensorInner, ricciTerms, raiseRicci]

theorem x5a_part2 : ∀ (ρ S lapS lapRhoSq gradRhoSq normGradSq normBarGradSq innerGrad C R : ℝ),
      0 ≤ S → 0 ≤ normGradSq → 0 ≤ normBarGradSq → 0 ≤ C → 0 < R →
      lapS ≥ normGradSq + normBarGradSq →
      gradRhoSq ≤ C * R⁻¹ ^ 2 →
      lapRhoSq ≥ -C * R⁻¹ ^ 2 →
      innerGrad ^ 2 ≤ 8 * ρ ^ 2 * gradRhoSq * S * (normGradSq + normBarGradSq) →
      ρ ^ 2 * lapS + S * lapRhoSq + 2 * innerGrad ≥ -(9 * C) * R⁻¹ ^ 2 * S := by
  intro ρ S lapS lapRhoSq gradRhoSq a b I C R hS ha hb hC hR hlap hgr hlr hI
  set G := a + b with hG
  set r := R⁻¹ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hρ : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hI2 : I ^ 2 ≤ 8 * ρ ^ 2 * (C * r) * S * G := by
    refine hI.trans ?_
    have : 0 ≤ 8 * ρ ^ 2 * S * G := by positivity
    nlinarith
  have hX : 0 ≤ ρ ^ 2 * G + 8 * C * r * S := by positivity
  have hsq : (2 * I) ^ 2 ≤ (ρ ^ 2 * G + 8 * C * r * S) ^ 2 := by
    nlinarith [sq_nonneg (ρ ^ 2 * G - 8 * C * r * S)]
  have h2I : -(ρ ^ 2 * G + 8 * C * r * S) ≤ 2 * I := by
    have := abs_le_of_sq_le_sq' hsq hX
    linarith [this.1]
  have h3 : ρ ^ 2 * G ≤ ρ ^ 2 * lapS := mul_le_mul_of_nonneg_left hlap hρ
  have h4 : S * (-C * r) ≤ S * lapRhoSq := mul_le_mul_of_nonneg_left hlr hS
  nlinarith

theorem x5a_part3 : ∀ (n : ℕ) (g gInv h : Matrix (Fin n) (Fin n) ℂ) (Ψ : Tensor12 n),
      gInv * g = 1 → g * gInv = 1 →
      raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv ∧
      ricciTerms g gInv (-g + h) Ψ =
        -calabiS g gInv Ψ +
        ((∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            (gInv * h * gInv) j i * gInv q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) +
         (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            gInv j i * (gInv * h * gInv) q p * g k l * Ψ i p k * starRingEnd ℂ (Ψ j q l)) -
         (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            gInv j i * gInv q p * h k l * Ψ i p k * starRingEnd ℂ (Ψ j q l))).re := by
  intro n g gInv h Ψ h1 h2
  have hR : raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv := by
    simp only [raiseRicci, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, h1,
      Matrix.one_mul]
  refine ⟨hR, ?_⟩
  rw [ricciTerms, hR, calabiS, tensorInner, ← Complex.neg_re, ← Complex.add_re]
  congr 1
  simp only [Matrix.add_apply, Matrix.neg_apply, add_mul, neg_mul, mul_add, mul_neg]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem x5a_diag6 {n : ℕ} (d1 d2 d3 : Fin n → ℂ) (A B : Tensor12 n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Matrix.diagonal d1 j i * Matrix.diagonal d2 q p * Matrix.diagonal d3 k l * A i p k *
        starRingEnd ℂ (B j q l)) =
    ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, d1 i * d2 p * d3 k * A i p k * starRingEnd ℂ (B i p k) := by
  simp [Matrix.diagonal_apply, ite_mul, Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem x5a_tI1 {n : ℕ} (A B : Tensor12 n) :
    tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, A i p k * starRingEnd ℂ (B i p k) := by
  have := x5a_diag6 (fun _ => (1:ℂ)) (fun _ => 1) (fun _ => 1) A B
  simp only [Matrix.diagonal_one, one_mul] at this
  exact this

theorem x5a_S1 {n : ℕ} (A : Tensor12 n) :
    calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 A =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (A i p k) := by
  rw [calabiS, x5a_tI1]
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

theorem x5a_ric {n : ℕ} (μ : Fin n → ℝ) (Ψ : Tensor12 n) :
    ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (μ i + μ p - μ k - 1) * Complex.normSq (Ψ i p k) := by
  have hD : (-1 + Matrix.diagonal (fun i => (μ i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => -1 + (μ i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hR : raiseRicci (1 : Matrix (Fin n) (Fin n) ℂ) (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) =
      Matrix.diagonal (fun i => -1 + (μ i : ℂ)) := by
    rw [raiseRicci, Matrix.one_mul, Matrix.mul_one, hD]
  rw [ricciTerms, hR, hD, ← Matrix.diagonal_one, x5a_diag6, x5a_diag6, x5a_diag6]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have e : ∀ c : ℂ, c * Ψ i p k * starRingEnd ℂ (Ψ i p k) = c * (Complex.normSq (Ψ i p k) : ℂ) := by
    intro c; rw [mul_assoc, Complex.mul_conj]
  simp only [e]
  simp [Complex.mul_re]
  ring

theorem x5a_part4 : ∀ (n : ℕ) (μ : Fin n → ℝ) (Λ : ℝ) (Ψ lapΨ : Tensor12 n)
      (normGradSq normBarGradSq : ℝ),
      (∀ i, 0 ≤ μ i) → (∀ i, μ i ≤ Λ) →
      let g : Matrix (Fin n) (Fin n) ℂ := 1;
      let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
      0 ≤ calabiS g g Ψ ∧
      0 ≤ calabiS g g lapΨ ∧
      ricciTerms g g (-g + h) Ψ ≥ -(1 + Λ) * calabiS g g Ψ ∧
      calabiLaplacianS g g (-g + h) Ψ lapΨ normGradSq normBarGradSq ≥
        normBarGradSq + normGradSq - (2 + Λ) * calabiS g g Ψ - calabiS g g lapΨ := by
  intro n μ Λ Ψ L a b h0 hΛ
  dsimp only
  have hS : ∀ A : Tensor12 n, 0 ≤ calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 A := by
    intro A; rw [x5a_S1]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hRic : ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1
      (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ ≥
      -(1 + Λ) * calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ := by
    rw [x5a_ric, x5a_S1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := Complex.normSq_nonneg (Ψ i p k)
    have := h0 i; have := h0 p; have := hΛ k
    nlinarith
  refine ⟨hS Ψ, hS L, hRic, ?_⟩
  have hI : 2 * (tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 L Ψ).re ≥
      -calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ - calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 L := by
    rw [x5a_tI1, x5a_S1, x5a_S1, Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    nlinarith [sq_nonneg ((L i p k).re + (Ψ i p k).re), sq_nonneg ((L i p k).im + (Ψ i p k).im)]
  rw [calabiLaplacianS]
  linarith

theorem x5a_part5 : ∀ (n : ℕ), 2 ≤ n → ∀ C₁ : ℝ,
      ∃ (μ : Fin n → ℝ) (Ψ : Tensor12 n),
        (∀ i, 0 < μ i) ∧
        let g : Matrix (Fin n) (Fin n) ℂ := 1;
        let h : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ i : ℂ));
        0 < calabiS g g Ψ ∧
        ricciTerms g g (-g + h) Ψ < -C₁ * calabiS g g Ψ := by
  intro n hn C
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  refine ⟨fun i => if i = i1 then |C| + 3 else 1,
    fun i p k => if i = i0 ∧ p = i0 ∧ k = i1 then 1 else 0, ?_, ?_⟩
  · intro i; dsimp only; split_ifs <;> positivity
  dsimp only
  have hS : calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1
      (fun i p k => if i = i0 ∧ p = i0 ∧ k = i1 then 1 else 0) = 1 := by
    rw [x5a_S1]
    simp [apply_ite Complex.normSq, ite_and, Finset.sum_ite_eq']
  rw [hS, x5a_ric]
  simp [apply_ite Complex.normSq, ite_and, Finset.sum_ite_eq', h01]
  have := le_abs_self C
  have := neg_abs_le C
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_328246.main :=
  ⟨x5a_part1, x5a_part2, x5a_part3, x5a_part4, x5a_part5⟩
