import OMAStatements.S_mo_328246
import Mathlib

open OMA.S_mo_328246

theorem OMA.collapse {n : ℕ} (d e f : Fin n → ℂ) (A B : Tensor12 n) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      Matrix.diagonal d j i * Matrix.diagonal e q p * Matrix.diagonal f k l * A i p k * starRingEnd ℂ (B j q l))
    = ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, d i * e p * f k * A i p k * starRingEnd ℂ (B i p k) := by
  simp [Matrix.diagonal_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel]

theorem OMA.resum {n : ℕ} (d e f : Fin n → ℝ) (A : Tensor12 n) :
    (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (d i : ℂ) * (e p : ℂ) * (f k : ℂ) * A i p k * starRingEnd ℂ (A i p k)).re
    = ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, d i * e p * f k * Complex.normSq (A i p k) := by
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, Complex.mul_conj]
  simp [Complex.mul_re]

theorem OMA.inner2 {n : ℕ} (A B : Tensor12 n) :
    2 * (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (1:ℂ) * 1 * 1 * A i p k * starRingEnd ℂ (B i p k)).re
    ≥ - (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (A i p k))
      - (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (B i p k)) := by
  simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
  simp only [one_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  nlinarith [sq_nonneg ((A i p k).re + (B i p k).re), sq_nonneg ((A i p k).im + (B i p k).im)]

theorem OMA.p2 : ∀ (ρ S lapS lapRhoSq gradRhoSq normGradSq normBarGradSq innerGrad C R : ℝ),
      0 ≤ S → 0 ≤ normGradSq → 0 ≤ normBarGradSq → 0 ≤ C → 0 < R →
      lapS ≥ normGradSq + normBarGradSq →
      gradRhoSq ≤ C * R⁻¹ ^ 2 →
      lapRhoSq ≥ -C * R⁻¹ ^ 2 →
      innerGrad ^ 2 ≤ 8 * ρ ^ 2 * gradRhoSq * S * (normGradSq + normBarGradSq) →
      ρ ^ 2 * lapS + S * lapRhoSq + 2 * innerGrad ≥ -(9 * C) * R⁻¹ ^ 2 * S := by
  intro ρ S lapS lapRhoSq gradRhoSq ng nbg I C R hS hng hnbg hC hR hlapS hgr hlapR hI
  set r := R⁻¹ ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  set G := ng + nbg with hG
  have hG0 : 0 ≤ G := by positivity
  have hI2 : I ^ 2 ≤ (ρ^2*G) * (8*C*r*S) := by
    have h1 : 0 ≤ ρ^2 * S * G := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hgr h1]
  have ha : 0 ≤ ρ^2*G := by positivity
  have hb : 0 ≤ 8*C*r*S := by positivity
  have h2 : 2 * I ≥ -(ρ^2*G + 8*C*r*S) := by
    nlinarith [sq_nonneg (ρ^2*G - 8*C*r*S), sq_nonneg (2*I + ρ^2*G + 8*C*r*S)]
  nlinarith [mul_le_mul_of_nonneg_left hlapS (sq_nonneg ρ), mul_le_mul_of_nonneg_left hlapR hS]

theorem OMA.tinner1 {n : ℕ} (A B : Tensor12 n) :
    tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 A B =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (1:ℂ) * 1 * 1 * A i p k * starRingEnd ℂ (B i p k) := by
  unfold tensorInner
  rw [← Matrix.diagonal_one]
  exact OMA.collapse _ _ _ A B

theorem OMA.S1 {n : ℕ} (A : Tensor12 n) :
    calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 A =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, Complex.normSq (A i p k) := by
  unfold calabiS
  rw [OMA.tinner1]
  have := OMA.resum (fun _ => (1:ℝ)) (fun _ => 1) (fun _ => 1) A
  simp only [Complex.ofReal_one, one_mul] at this
  simpa using this

theorem OMA.ric1 {n : ℕ} (μ : Fin n → ℝ) (A : Tensor12 n) :
    ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) A =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (-1 + μ i + μ p - μ k) * Complex.normSq (A i p k) := by
  have hR : (-1 + Matrix.diagonal (fun i => (μ i : ℂ)) : Matrix (Fin n) (Fin n) ℂ)
      = Matrix.diagonal (fun i => ((-1 + μ i : ℝ) : ℂ)) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_neg, Matrix.diagonal_add]
    congr 1; funext i; push_cast; ring
  unfold ricciTerms raiseRicci
  rw [Matrix.one_mul, Matrix.mul_one, hR, ← Matrix.diagonal_one, OMA.collapse, OMA.collapse, OMA.collapse]
  have e1 := OMA.resum (fun i => (-1 + μ i)) (fun _ => 1) (fun _ => 1) A
  have e2 := OMA.resum (fun _ => (1:ℝ)) (fun p => (-1 + μ p)) (fun _ => 1) A
  have e3 := OMA.resum (fun _ => (1:ℝ)) (fun _ => 1) (fun k => (-1 + μ k)) A
  simp only [Complex.ofReal_one] at e1 e2 e3
  rw [Complex.sub_re, Complex.add_re, e1, e2, e3]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem OMA.solution : type_of% @OMA.S_mo_328246.main := by
  refine ⟨?_, OMA.p2, ?_, ?_, ?_⟩
  · intro n g gInv nablaR nablaRhat Ψ ng nbg hsym
    have ha : ∀ i p k,
        lapPsiFromCurv gInv nablaR nablaRhat i p k =
          -nablaRicEndo gInv nablaR i p k +
            ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k := by
      intro i p k
      unfold lapPsiFromCurv nablaRicEndo
      simp only [hsym, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine ⟨ha, ?_⟩
    intro h1 h2
    have hz : ∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0 := by
      intro i p k; rw [ha, h1]; simp [h2]
    refine ⟨hz, ?_⟩
    have hz' : lapPsiFromCurv gInv nablaR nablaRhat = 0 := by
      funext i p k; exact hz i p k
    rw [hz']
    simp [calabiLaplacianS, tensorInner, ricciTerms, raiseRicci]
  · intro n g gInv h Ψ hL hR
    have hr : raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv := by
      unfold raiseRicci
      rw [Matrix.mul_add, Matrix.mul_neg, hL, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul]
    refine ⟨hr, ?_⟩
    unfold ricciTerms calabiS tensorInner
    rw [hr]
    simp only [Matrix.add_apply, Matrix.neg_apply, neg_mul, mul_neg, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, Complex.add_re, Complex.sub_re, Complex.neg_re]
    ring
  · intro n μ Λ Ψ lapΨ ng nbg h0 hΛ
    dsimp only
    have hS := OMA.S1 Ψ
    have hL := OMA.S1 lapΨ
    have hS0 : 0 ≤ calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ := by
      rw [hS]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have hL0 : 0 ≤ calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 lapΨ := by
      rw [hL]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
    have hric : ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ
        ≥ -(1 + Λ) * calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ := by
      rw [OMA.ric1, hS]
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun k _ => ?_
      have := Complex.normSq_nonneg (Ψ i p k)
      nlinarith [h0 i, h0 p, hΛ k]
    have hin := OMA.inner2 lapΨ Ψ
    rw [← OMA.tinner1] at hin
    refine ⟨hS0, hL0, hric, ?_⟩
    unfold calabiLaplacianS
    linarith [hS, hL]
  · intro n hn C₁
    obtain ⟨i0, i1, hne⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    refine ⟨fun i => if i = i1 then |C₁| + 2 else 1,
      fun i p k => if i = i0 then (if p = i0 then (if k = i1 then 1 else 0) else 0) else 0, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> positivity
    · dsimp only
      rw [OMA.S1, OMA.ric1]
      simp [apply_ite Complex.normSq, mul_ite, Finset.sum_ite_eq', hne]
      linarith [le_abs_self C₁]
