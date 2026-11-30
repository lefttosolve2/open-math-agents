import OMAStatements.S_arxiv_2101_08090

/-!
Proof (Doğa Özden and Claude) of Proposition 10.5 of arXiv:2101.08090 (Lorenzini–Schröer).

Following the paper (via its Lemma 10.4): since `Φ_N` is killed by 2, for each `i` there is
`w ∈ ℤ^n` with `N w = 2 e_i`. By symmetry of `N`, `2 K_i = (N w)·K = w·(N K) = w·H_0`. Writing
`N = diag(c_jj) + M + Mᵀ` with `M` strictly upper triangular, `wᵀ N w = Σ_j c_jj w_j² + 2 wᵀ M w`,
and `wᵀ N w = 2 w_i`; hence `Σ_j c_jj w_j²` is even, and so is
`w·H_0 = −Σ_j c_jj w_j² + Σ_j (c_jj w_j (w_j − 1) − 2 w_j)`. Thus `K_i ∈ ℤ`.
-/

namespace OMA.P2101_08090

open Matrix in
theorem main_proof : ∀ (n : ℕ) (N : Matrix (Fin n) (Fin n) ℤ),
    N.transpose = N →
    (∀ x : Fin n → ℚ, x ≠ 0 → x ⬝ᵥ ((N.map (Int.cast : ℤ → ℚ)) *ᵥ x) < 0) →
    (∀ i, N i i < 0) →
    (∀ i j, i ≠ j → 0 ≤ N i j) →
    (∀ v : Fin n → ℤ, ∃ w : Fin n → ℤ, N *ᵥ w = 2 • v) →
    ∀ K : Fin n → ℚ, (N.map (Int.cast : ℤ → ℚ)) *ᵥ K = (fun i => ((-N i i - 2 : ℤ) : ℚ)) →
    ∀ i, ∃ z : ℤ, K i = z := by
  intro n N hsym _ _ _ h2 K hK i
  classical
  obtain ⟨w, hw⟩ := h2 (Pi.single i 1)
  set H : Fin n → ℤ := fun j => -N j j - 2 with hH
  -- parity: w ⬝ᵥ H is even
  have hpar : (2 : ℤ) ∣ w ⬝ᵥ H := by
    -- w ⬝ᵥ N *ᵥ w = 2 * w i
    have h1 : w ⬝ᵥ (N *ᵥ w) = 2 * w i := by
      rw [hw]; simp [dotProduct, Pi.single_apply]; ring
    -- split N
    set M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j k => if j < k then N j k else 0 with hM
    have hN : N = Matrix.diagonal (fun j => N j j) + M + M.transpose := by
      ext j k
      simp only [Matrix.add_apply, Matrix.diagonal_apply, hM, Matrix.transpose_apply, Matrix.of_apply]
      rcases lt_trichotomy j k with h | h | h
      · simp [h, h.ne, not_lt_of_gt h]
      · subst h; simp
      · have := congrFun (congrFun hsym j) k
        simp only [Matrix.transpose_apply] at this
        simp [h, h.ne', not_lt_of_gt h, this]
    have h2' : w ⬝ᵥ (N *ᵥ w) = (∑ j, N j j * w j * w j) + 2 * (w ⬝ᵥ (M *ᵥ w)) := by
      conv_lhs => rw [hN]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
      have ht : w ⬝ᵥ (M.transpose *ᵥ w) = w ⬝ᵥ (M *ᵥ w) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
      rw [ht]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      rw [add_assoc, ← two_mul, add_comm (∑ j, N j j * w j * w j)]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    have key : (2 : ℤ) ∣ ∑ j, N j j * w j * w j := by
      have : ∑ j, N j j * w j * w j = 2 * w i - 2 * (w ⬝ᵥ (M *ᵥ w)) := by linarith
      rw [this]; exact ⟨w i - w ⬝ᵥ (M *ᵥ w), by ring⟩
    have e : w ⬝ᵥ H = -(∑ j, N j j * w j * w j) + ∑ j, (N j j * w j * (w j - 1) - 2 * w j) := by
      simp only [dotProduct, hH, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    refine dvd_add (dvd_neg.mpr key) (Finset.dvd_sum fun j _ => ?_)
    refine dvd_sub ?_ (dvd_mul_right 2 _)
    rw [mul_assoc]
    exact Dvd.dvd.mul_left (Int.even_mul_pred_self (w j) |>.two_dvd) _
  obtain ⟨m, hm⟩ := hpar
  refine ⟨m, ?_⟩
  -- 2 K i = w ⬝ H
  set Nq := N.map (Int.cast : ℤ → ℚ)
  have hwq : Nq *ᵥ (fun j => (w j : ℚ)) = fun j => ((2 • Pi.single i (1:ℤ) : Fin n → ℤ) j : ℚ) := by
    rw [← hw]; ext j; simp [Nq, Matrix.mulVec, dotProduct]
  have hsymq : Nq.transpose = Nq := by
    ext j k; simp [Nq]; exact congrFun (congrFun hsym k) j ▸ rfl
  have hcalc : (Nq *ᵥ (fun j => (w j : ℚ))) ⬝ᵥ K = (fun j => (w j : ℚ)) ⬝ᵥ (fun j => (H j : ℚ)) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hsymq, Matrix.vecMul_transpose, hK,
      dotProduct_comm]
  rw [hwq] at hcalc
  have hl : ((fun j => ((2 • Pi.single i (1:ℤ) : Fin n → ℤ) j : ℚ)) ⬝ᵥ K) = 2 * K i := by
    simp [dotProduct, Pi.single_apply]
  have hr : ((fun j => (w j : ℚ)) ⬝ᵥ (fun j => (H j : ℚ))) = ((w ⬝ᵥ H : ℤ) : ℚ) := by
    simp [dotProduct]
  rw [hl, hr, hm] at hcalc
  push_cast at hcalc
  linarith

end OMA.P2101_08090

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := OMA.P2101_08090.main_proof
