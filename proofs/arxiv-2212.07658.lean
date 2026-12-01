import OMAStatements.S_arxiv_2212_07658
import Mathlib

/-! Entrywise, `(a + ⟨x_i, x_j⟩)^p` expands by the binomial theorem and then the multinomial
theorem into `∑_{|ζ| ≤ p} p! a^(p-|ζ|) / ((p-|ζ|)! ζ!) · x_i^ζ x_j^ζ`; the terms with `|ζ| < p`
vanish when `a = 0`, so the sum runs over `I_a(p, d)`. This is `(V D Vᵀ)_{ij}`. All weights are
positive (`a ≥ 0`, and `|ζ| = p` when `a = 0`), so `A = (V S)(V S)ᵀ` with `S = D^(1/2)` invertible,
`rank A = rank (V S) = rank V`, and a square matrix is invertible iff it has full rank. -/

open OMA.S_arxiv_2212_07658 Finset

private theorem coeff_eq (p : ℕ) (a : ℝ) {d : ℕ} (ζ : Fin d → ℕ) (h : ∑ i, ζ i ≤ p) :
    ((p.choose (∑ i, ζ i) : ℕ) : ℝ) * (Nat.multinomial univ ζ : ℝ) =
      (p.factorial : ℝ) / (((p - ∑ i, ζ i).factorial : ℝ) * ∏ i, ((ζ i).factorial : ℝ)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial h
  have h2 := Nat.multinomial_spec univ ζ
  have hpos1 : (0 : ℝ) < ((p - ∑ i, ζ i).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ∏ i, ((ζ i).factorial : ℝ) := by
    apply Finset.prod_pos; intro i _; positivity
  rw [eq_div_iff (by positivity)]
  have e1 : ((p.choose (∑ i, ζ i) : ℕ) : ℝ) * ((∑ i, ζ i).factorial : ℝ) *
      ((p - ∑ i, ζ i).factorial : ℝ) = (p.factorial : ℝ) := by exact_mod_cast h1
  have e2 : (∏ i, ((ζ i).factorial : ℝ)) * (Nat.multinomial univ ζ : ℝ) =
      ((∑ i, ζ i).factorial : ℝ) := by exact_mod_cast h2
  calc ((p.choose (∑ i, ζ i) : ℕ) : ℝ) * (Nat.multinomial univ ζ : ℝ) *
        (((p - ∑ i, ζ i).factorial : ℝ) * ∏ i, ((ζ i).factorial : ℝ))
      = ((p.choose (∑ i, ζ i) : ℕ) : ℝ) * ((∏ i, ((ζ i).factorial : ℝ)) *
          (Nat.multinomial univ ζ : ℝ)) * ((p - ∑ i, ζ i).factorial : ℝ) := by ring
    _ = (p.factorial : ℝ) := by rw [e2, e1]

/-- The multinomial expansion of `(a + ∑ y)^p` over `{ζ : |ζ| ≤ p}`. -/
private theorem expand (p : ℕ) (a : ℝ) {d : ℕ} (y : Fin d → ℝ) :
    (a + ∑ k, y k) ^ p = ∑ ζ ∈ (Fintype.piFinset fun _ : Fin d => range (p + 1)).filter
      (fun ζ => ∑ i, ζ i ≤ p), weight p a ζ * ∏ k, y k ^ ζ k := by
  rw [add_comm a, add_pow]
  simp only [sum_pow_eq_sum_piAntidiag]
  have step : ∀ m ∈ range (p + 1),
      (∑ ζ ∈ univ.piAntidiag m, (Nat.multinomial univ ζ : ℝ) * ∏ k, y k ^ ζ k) *
          a ^ (p - m) * (p.choose m : ℝ) =
        ∑ ζ ∈ univ.piAntidiag m, weight p a ζ * ∏ k, y k ^ ζ k := by
    intro m hm
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ζ hζ => ?_
    have hs : ∑ i, ζ i = m := (Finset.mem_piAntidiag.1 hζ).1
    have hle : ∑ i, ζ i ≤ p := by rw [hs]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hw : weight p a ζ = ((p.choose (∑ i, ζ i) : ℕ) : ℝ) * (Nat.multinomial univ ζ : ℝ) *
        a ^ (p - ∑ i, ζ i) := by
      rw [coeff_eq p a ζ hle, weight]
      ring
    rw [hw, hs]
    ring
  rw [Finset.sum_congr rfl step, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext ζ
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_piAntidiag, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_univ, implies_true, and_true, ne_eq]
    have e : univ.sum ζ = ∑ i, ζ i := rfl
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨fun i => ?_, by omega⟩
      have : ζ i ≤ ∑ j, ζ j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
      omega
    · rintro ⟨-, h⟩
      exact ⟨_, by omega, rfl⟩
  · intro m _ n _ hmn
    refine Finset.disjoint_left.2 fun ζ h1 h2 => hmn ?_
    rw [← (Finset.mem_piAntidiag.1 h1).1, ← (Finset.mem_piAntidiag.1 h2).1]

private theorem det_ne_zero_iff_rank {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) :
    K.det ≠ 0 ↔ K.rank = N := by
  constructor
  · intro h
    simpa using Matrix.rank_of_det_ne_zero h
  · intro hr hdet
    obtain ⟨v, hv, hKv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1 := LinearMap.finrank_range_add_finrank_ker K.mulVecLin
    have h2 : 0 < Module.finrank ℝ (LinearMap.ker K.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.2
        ⟨⟨v, by simpa [LinearMap.mem_ker] using hKv⟩, by simpa using hv⟩
    have h3 : K.rank = Module.finrank ℝ (LinearMap.range K.mulVecLin) := rfl
    simp only [Module.finrank_fin_fun] at h1
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_07658.main := by
  intro d p N a x ha
  have hwpos : ∀ ζ : idx d p a, 0 < weight p a ζ.1 := by
    rintro ⟨ζ, hζ⟩
    simp only [idx, Finset.mem_filter] at hζ
    unfold weight
    apply div_pos
    · apply mul_pos (by positivity)
      rcases ha.lt_or_eq with h | h
      · positivity
      · rw [hζ.2.2 h.symm, Nat.sub_self, pow_zero]; norm_num
    · apply mul_pos (by positivity)
      exact Finset.prod_pos fun i _ => by positivity
  have hK : kernelMatrix p a x = vandermonde p a x *
      Matrix.diagonal (fun ζ : idx d p a => weight p a ζ.1) * (vandermonde p a x).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, vandermonde, kernelMatrix]
    rw [expand p a (fun k => x i k * x j k),
      Finset.sum_coe_sort (idx d p a)
        (fun ζ => (∏ k, x i k ^ ζ k) * weight p a ζ * ∏ k, x j k ^ ζ k)]
    symm
    have hterm : ∀ ζ : Fin d → ℕ, (∏ k, x i k ^ ζ k) * weight p a ζ * ∏ k, x j k ^ ζ k =
        weight p a ζ * ∏ k, (x i k * x j k) ^ ζ k := by
      intro ζ
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    apply Finset.sum_subset
    · intro ζ hζ
      simp only [idx, Finset.mem_filter] at hζ
      simp only [Finset.mem_filter]
      exact ⟨hζ.1, hζ.2.1⟩
    · intro ζ hζ hnot
      simp only [Finset.mem_filter] at hζ
      have ha0 : a = 0 ∧ ∑ i, ζ i < p := by
        by_contra hc
        apply hnot
        simp only [idx, Finset.mem_filter]
        refine ⟨hζ.1, hζ.2, fun h0 => ?_⟩
        by_contra hne
        exact hc ⟨h0, lt_of_le_of_ne hζ.2 hne⟩
      unfold weight
      rw [ha0.1, zero_pow (by omega)]
      simp
  refine ⟨hK, ?_⟩
  set V := vandermonde p a x
  set S : Matrix (idx d p a) (idx d p a) ℝ :=
    Matrix.diagonal (fun ζ => Real.sqrt (weight p a ζ.1)) with hS
  have hD : Matrix.diagonal (fun ζ : idx d p a => weight p a ζ.1) = S * S.transpose := by
    rw [hS, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext ζ
    rw [Real.mul_self_sqrt (hwpos ζ).le]
  have hKS : kernelMatrix p a x = (V * S) * (V * S).transpose := by
    rw [hK, hD, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hdetS : S.det ≠ 0 := by
    rw [hS, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun ζ _ => (Real.sqrt_pos.2 (hwpos ζ)).ne'
  rw [det_ne_zero_iff_rank, hKS, Matrix.rank_self_mul_transpose,
    Matrix.rank_mul_eq_left_of_det_ne_zero S V hdetS]
