import OMAStatements.S_mo_328246
import Mathlib

/-!
Part 1 is the symmetry of the curvature derivative plus distributivity of the sums.
Part 2 is Young's inequality: the square of the inner product is bounded by the
product of the two nonnegative quantities, which gives the bound with constant 9.
Part 3 expands the Ricci tensor `-g + h` using `gInv * g = 1`.
Parts 4 and 5 use that for diagonal metrics the six-fold sums collapse to triple sums
weighted by the eigenvalues; then the Ricci terms are bounded termwise, and a tensor
supported at a single index gives the counterexample.
-/

open OMA.S_mo_328246 in
theorem OMA.solution : type_of% @OMA.S_mo_328246.main := by
  have key : ∀ (n : ℕ) (Φ Ξ : Fin n → Fin n → Fin n → ℂ) (a b c : Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        Matrix.diagonal (fun x => (a x : ℂ)) j i * Matrix.diagonal (fun x => (b x : ℂ)) q p *
          Matrix.diagonal (fun x => (c x : ℂ)) k l * Φ i p k * starRingEnd ℂ (Ξ j q l)).re =
      ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        a i * b p * c k * (Φ i p k * starRingEnd ℂ (Ξ i p k)).re := by
    intro n Φ Ξ a b c
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => by
        simp only [Matrix.diagonal_apply_ne _ hj, zero_mul, Complex.zero_re,
          Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ i) h)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p (fun q _ hq => by
        simp only [Matrix.diagonal_apply_ne _ hq, mul_zero, zero_mul, Complex.zero_re,
          Finset.sum_const_zero])
      (fun h => absurd (Finset.mem_univ p) h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k (fun l _ hl => by
        simp only [Matrix.diagonal_apply_ne' _ hl, mul_zero, zero_mul, Complex.zero_re])
      (fun h => absurd (Finset.mem_univ k) h)]
    simp only [Matrix.diagonal_apply_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h1 : ∀ n : ℕ, (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) := by
    intro n
    simp only [Complex.ofReal_one, Matrix.diagonal_one]
  have hS : ∀ (n : ℕ) (Φ : Fin n → Fin n → Fin n → ℂ),
      calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Φ =
        ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (Φ i p k * starRingEnd ℂ (Φ i p k)).re := by
    intro n Φ
    unfold calabiS tensorInner
    rw [h1 n, key]
    simp only [one_mul]
  have hR : ∀ (n : ℕ) (μ : Fin n → ℝ),
      (-1 + Matrix.diagonal (fun i => (μ i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal (fun i => ((-1 + μ i : ℝ) : ℂ)) := by
    intro n μ
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        Matrix.diagonal_apply_eq, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one]
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply_ne hij,
        Matrix.diagonal_apply_ne _ hij, neg_zero, add_zero]
  have hRic : ∀ (n : ℕ) (μ : Fin n → ℝ) (Ψ : Fin n → Fin n → Fin n → ℂ),
      ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1 (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ =
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ i) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) +
          (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ p) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) -
          (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ k) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) := by
    intro n μ Ψ
    unfold ricciTerms raiseRicci
    rw [hR n μ, Matrix.one_mul, Matrix.mul_one, Complex.sub_re, Complex.add_re, h1 n, key, key,
      key]
    simp only [mul_one, one_mul]
  have hmono : ∀ (n : ℕ) (u v : Fin n → Fin n → Fin n → ℝ), (∀ i p k, u i p k ≤ v i p k) →
      (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, u i p k) ≤
        ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, v i p k :=
    fun _ _ _ h => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ =>
      Finset.sum_le_sum fun k _ => h i p k
  have hnn : ∀ z : ℂ, 0 ≤ (z * starRingEnd ℂ z).re := by
    intro z
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hcs : ∀ w z : ℂ, -((z * starRingEnd ℂ z).re + (w * starRingEnd ℂ w).re) ≤
      2 * (w * starRingEnd ℂ z).re := by
    intro w z
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (w.re + z.re), sq_nonneg (w.im + z.im)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n g gInv nablaR nablaRhat Ψ nG nB hsym
    have hlap : ∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k =
        -nablaRicEndo gInv nablaR i p k +
          ∑ α : Fin n, ∑ β : Fin n, gInv β α * nablaRhat α i β p k := by
      intro i p k
      unfold lapPsiFromCurv nablaRicEndo
      simp only [hsym _ i, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine ⟨hlap, fun hR0 hRhat0 => ?_⟩
    have hz : ∀ i p k, lapPsiFromCurv gInv nablaR nablaRhat i p k = 0 := by
      intro i p k
      rw [hlap, hR0]
      simp only [hRhat0, mul_zero, Finset.sum_const_zero, neg_zero, add_zero]
    refine ⟨hz, ?_⟩
    have hfun : lapPsiFromCurv gInv nablaR nablaRhat = 0 :=
      funext fun i => funext fun p => funext fun k => hz i p k
    rw [hfun]
    unfold calabiLaplacianS ricciTerms tensorInner raiseRicci
    simp
  · intro ρ S lapS lapRhoSq gradRhoSq nG nB I C R hS0 hG hB hC _ hlap hgr hlapr hI
    have hN : 0 ≤ nG + nB := by linarith
    have hX : 0 ≤ 8 * ρ ^ 2 * S * (nG + nB) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg ρ)) hS0) hN
    have hA : 0 ≤ ρ ^ 2 * (nG + nB) := mul_nonneg (sq_nonneg ρ) hN
    have hB' : 0 ≤ 8 * C * R⁻¹ ^ 2 * S :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)) hS0
    have h1' : I ^ 2 ≤ (ρ ^ 2 * (nG + nB)) * (8 * C * R⁻¹ ^ 2 * S) := by
      have := mul_le_mul_of_nonneg_right hgr hX
      nlinarith [this]
    have h2 : -(ρ ^ 2 * (nG + nB) + 8 * C * R⁻¹ ^ 2 * S) ≤ 2 * I := by
      nlinarith [h1', hA, hB', sq_nonneg (ρ ^ 2 * (nG + nB) - 8 * C * R⁻¹ ^ 2 * S),
        mul_nonneg hA hB']
    have h3 : ρ ^ 2 * (nG + nB) ≤ ρ ^ 2 * lapS :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ρ)
    have h4 : S * (-C * R⁻¹ ^ 2) ≤ S * lapRhoSq := mul_le_mul_of_nonneg_left hlapr hS0
    linarith
  · intro n g gInv h Ψ hl _
    have hA : raiseRicci gInv (-g + h) = -gInv + gInv * h * gInv := by
      unfold raiseRicci
      rw [mul_add, add_mul, mul_neg, neg_mul, hl, one_mul]
    refine ⟨hA, ?_⟩
    unfold ricciTerms calabiS tensorInner
    rw [hA]
    simp only [Matrix.add_apply, Matrix.neg_apply, add_mul, mul_add, neg_mul, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [← Complex.neg_re, ← Complex.add_re]
    congr 1
    ring
  · intro n μ Λ Ψ lapΨ nG nB hμ0 hμΛ g h
    simp only [g, h]
    have hric : ricciTerms (1 : Matrix (Fin n) (Fin n) ℂ) 1
        (-1 + Matrix.diagonal (fun i => (μ i : ℂ))) Ψ ≥
          -(1 + Λ) * calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ := by
      rw [hRic n μ Ψ, hS n Ψ]
      have b1 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            -(Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) ≤
          ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ i) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re :=
        hmono n _ _ fun i p k => by nlinarith [hnn (Ψ i p k), hμ0 i]
      have b2 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            -(Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) ≤
          ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ p) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re :=
        hmono n _ _ fun i p k => by nlinarith [hnn (Ψ i p k), hμ0 p]
      have b3 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (-1 + μ k) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) ≤
          ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (Λ - 1) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re :=
        hmono n _ _ fun i p k => by nlinarith [hnn (Ψ i p k), hμΛ k]
      have e1 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            -(Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) =
          -∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n, (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re := by
        simp only [Finset.sum_neg_distrib]
      have e2 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (Λ - 1) * (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re) =
          (Λ - 1) * ∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
            (Ψ i p k * starRingEnd ℂ (Ψ i p k)).re := by
        simp only [Finset.mul_sum]
      linarith
    have hT : -(calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 Ψ +
          calabiS (1 : Matrix (Fin n) (Fin n) ℂ) 1 lapΨ) ≤
        2 * (tensorInner (1 : Matrix (Fin n) (Fin n) ℂ) 1 lapΨ Ψ).re := by
      rw [hS n Ψ, hS n lapΨ]
      unfold tensorInner
      rw [h1 n, key]
      simp only [one_mul]
      have hh := hmono n _ _ fun i p k => hcs (lapΨ i p k) (Ψ i p k)
      simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
      exact hh
    refine ⟨?_, ?_, hric, ?_⟩
    · rw [hS n Ψ]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun k _ => hnn _
    · rw [hS n lapΨ]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun p _ =>
        Finset.sum_nonneg fun k _ => hnn _
    · unfold calabiLaplacianS
      linarith
  · intro n hn C₁
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a ≠ b :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => absurd (Fin.mk.inj h) (by norm_num)⟩
    obtain ⟨μ0, hμ0⟩ : ∃ μ0 : Fin n → ℝ, μ0 = fun i => if i = b then |C₁| + 3 else 1 :=
      ⟨_, rfl⟩
    obtain ⟨Ψ0, hΨ0⟩ : ∃ Ψ0 : Fin n → Fin n → Fin n → ℂ,
        Ψ0 = fun i p k => if i = a ∧ p = a ∧ k = b then 1 else 0 := ⟨_, rfl⟩
    have hμa : μ0 a = 1 := by
      rw [hμ0]
      exact if_neg hab
    have hμb : μ0 b = |C₁| + 3 := by
      rw [hμ0]
      exact if_pos rfl
    have hpos : ∀ i, 0 < μ0 i := by
      intro i
      rw [hμ0]
      dsimp only
      split_ifs <;> positivity
    have hsing : ∀ f : Fin n → Fin n → Fin n → ℝ,
        (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
          f i p k * (Ψ0 i p k * starRingEnd ℂ (Ψ0 i p k)).re) = f a a b := by
      intro f
      rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun p _ =>
          Finset.sum_eq_zero fun k _ => by simp [hΨ0, hi])
        (fun h => absurd (Finset.mem_univ a) h)]
      rw [Finset.sum_eq_single a (fun p _ hp => Finset.sum_eq_zero fun k _ => by
          simp [hΨ0, hp])
        (fun h => absurd (Finset.mem_univ a) h)]
      rw [Finset.sum_eq_single b (fun k _ hk => by simp [hΨ0, hk])
        (fun h => absurd (Finset.mem_univ b) h)]
      simp [hΨ0]
    refine ⟨μ0, Ψ0, hpos, ?_⟩
    intro g h
    simp only [g, h]
    rw [hRic n μ0 Ψ0, hS n Ψ0]
    have e0 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (Ψ0 i p k * starRingEnd ℂ (Ψ0 i p k)).re) = 1 := by
      simpa only [one_mul] using hsing (fun _ _ _ => 1)
    have e1 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-1 + μ0 i) * (Ψ0 i p k * starRingEnd ℂ (Ψ0 i p k)).re) = -1 + μ0 a :=
      hsing (fun i _ _ => -1 + μ0 i)
    have e2 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-1 + μ0 p) * (Ψ0 i p k * starRingEnd ℂ (Ψ0 i p k)).re) = -1 + μ0 a :=
      hsing (fun _ p _ => -1 + μ0 p)
    have e3 : (∑ i : Fin n, ∑ p : Fin n, ∑ k : Fin n,
        (-1 + μ0 k) * (Ψ0 i p k * starRingEnd ℂ (Ψ0 i p k)).re) = -1 + μ0 b :=
      hsing (fun _ _ k => -1 + μ0 k)
    rw [e0, e1, e2, e3, hμa, hμb]
    constructor
    · norm_num
    · linarith [le_abs_self C₁]
