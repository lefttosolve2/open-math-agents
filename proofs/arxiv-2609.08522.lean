import OMAStatements.S_arxiv_2609_08522

/-!
Proof. For `d > 0` and `n > 0`, `z ∈ Δ(x, d)` iff `z ≥ x - d` coordinatewise and
`∑ z = ∑ x` (solve `l = (z - x + d)/(n d)`). This gives (1) directly; (2) because
`x̄ - d̄ = max (x, d) - d` and `∑ x̄ = ∑ (max (x_i, d) + min (d, x_i)) - n d = 1`, with
`d̄ > 0` since some `x_i > 0`; and (3) since `|x_i - y_i| ≤ ‖x - y‖ ≤ d`.
For the spectral ball, `diag(1,0)` has eigenvalue vector `(1,0)` (take `P = Q = 1`), and the swap
matrix gives `diag(0,1)`. If `I/2 = Q diag(μ) Qᵀ`, then `diag(μ) = I/2`, while any admissible
`l` satisfies `l_i² = l_i`, `l_0 + l_1 = 1` (trace) and `l_1 ≤ l_0`, so `l = (1,0)` and
`μ_0 ≥ 1 - d > 1/2`, a contradiction.
-/

namespace OMA.S_arxiv_2609_08522

open Matrix

theorem mem_ball {n : ℕ} (x : Fin n → ℝ) (d : ℝ) (hd : 0 < d) (hn : 0 < n) (z : Fin n → ℝ) :
    z ∈ simplexBall x d ↔ (∀ i, x i - d ≤ z i) ∧ ∑ i, z i = ∑ i, x i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : (0 : ℝ) < n * d := by positivity
  constructor
  · rintro ⟨l, ⟨hl0, hl1⟩, rfl⟩
    refine ⟨fun i => by nlinarith [hl0 i], ?_⟩
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hl1]
    simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => (z i - x i + d) / (n * d), ⟨fun i => ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [h1 i]) hnd.le
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2]
      simp only [sub_self, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    · funext i
      field_simp
      ring

theorem orth_one {n : ℕ} : IsOrthogonal (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [IsOrthogonal]

end OMA.S_arxiv_2609_08522

open Matrix OMA.S_arxiv_2609_08522 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08522.main := by
  refine ⟨fun n x d hx hd => ?_, fun d hd => ?_⟩
  · obtain ⟨hx0, hx1⟩ := hx
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hx1
      · exact h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_⟩
    · ext z
      rw [mem_ball _ _ (by positivity) hn]
      simp only [simplex, Set.mem_setOf_eq, sub_self, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div_cancel hn'.ne']
    · -- the intersection
      set db := (∑ j, min d (x j)) / (n : ℝ) with hdb
      have hpos : 0 < ∑ j, min d (x j) := by
        obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
          by_contra h
          push_neg at h
          have : ∑ i, x i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
          linarith
        refine lt_of_lt_of_le (lt_min hd hi) ?_
        exact Finset.single_le_sum (f := fun j => min d (x j))
          (fun j _ => le_min hd.le (hx0 j)) (Finset.mem_univ i)
      have hdb0 : 0 < db := div_pos hpos hn'
      have hsum : ∑ i, (max (x i) d + (db - d)) = 1 := by
        have hmm : ∀ i, max (x i) d + min d (x i) = x i + d := fun i => by
          rw [min_comm]; exact max_add_min _ _
        have e1 : ∑ i, (max (x i) d + min d (x i)) = ∑ i, (x i + d) :=
          Finset.sum_congr rfl (fun i _ => hmm i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at e1
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e1 ⊢
        have : (n : ℝ) * db = ∑ j, min d (x j) := by rw [hdb]; field_simp
        rw [hx1] at e1
        nlinarith
      ext z
      rw [Set.mem_inter_iff, mem_ball _ _ hd hn, mem_ball _ _ hdb0 hn, hsum]
      simp only [simplex, Set.mem_setOf_eq, hx1]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2, -⟩
        refine ⟨fun i => ?_, h1⟩
        have := max_le (show x i ≤ z i + d by linarith [h2 i]) (show d ≤ z i + d by linarith [h0 i])
        linarith
      · rintro ⟨h2, h1⟩
        refine ⟨⟨fun i => ?_, h1⟩, fun i => ?_, h1⟩
        · have := h2 i; have := le_max_right (x i) d; linarith
        · have := h2 i; have := le_max_left (x i) d; linarith
    · intro y ⟨hy0, hy1⟩ hdist
      rw [mem_ball _ _ hd hn]
      refine ⟨fun i => ?_, by rw [hy1, hx1]⟩
      have hterm : (x i - y i) ^ 2 ≤ ∑ j, (x j - y j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (x j - y j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      have := (Real.abs_le_sqrt hterm).trans hdist
      linarith [neg_abs_le (x i - y i), le_abs_self (x i - y i)]
  · have hl : Antitone (![1, 0] : Fin 2 → ℝ) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hD : (diagonal ![1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ simplexBall ![1, 0] d := by
      rw [mem_ball _ _ hd (by norm_num)]
      exact ⟨fun i => by linarith, rfl⟩
    have hX : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 * diagonal ![1, 0] * (1 : Matrix (Fin 2) (Fin 2) ℝ).transpose := by
      rw [hD]; simp
    refine ⟨⟨![1, 0], hl, ⟨1, orth_one, hX⟩, 1, orth_one, ![1, 0], hmem, hX⟩,
      ⟨![1, 0], hl, ⟨1, orth_one, hX⟩, !![0, 1; 1, 0], ?_, ![1, 0], hmem, ?_⟩, ?_⟩
    · constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    · rw [hD]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · intro hd2
      rintro ⟨l, hl', ⟨P, ⟨hP1, hP2⟩, hPX⟩, Q, ⟨hQ1, hQ2⟩, μ, hμ, hQY⟩
      set X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0] with hXdef
      have hDl : diagonal l = P.transpose * X * P := by
        rw [hPX]
        calc diagonal l = (P.transpose * P) * diagonal l * (P.transpose * P) := by
              rw [hP1, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hXX : X * X = X := by
        rw [hXdef]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      have hDD : diagonal l * diagonal l = diagonal l := by
        rw [hDl]
        calc P.transpose * X * P * (P.transpose * X * P)
            = P.transpose * X * (P * P.transpose) * X * P := by simp only [Matrix.mul_assoc]
          _ = P.transpose * X * P := by rw [hP2, Matrix.mul_one, Matrix.mul_assoc P.transpose X X,
                hXX]
      rw [diagonal_mul_diagonal] at hDD
      have hsq : ∀ i, l i * l i = l i := fun i => congrFun (diagonal_injective hDD) i
      have htr : l 0 + l 1 = 1 := by
        have h1 : (diagonal l).trace = X.trace := by
          rw [hDl, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
        simpa [Matrix.trace, Fin.sum_univ_two, hXdef] using h1
      have hanti : l 1 ≤ l 0 := hl' (by decide)
      have hl0 : l 0 = 1 := by
        have h0 := hsq 0
        have h1 := hsq 1
        have : l 0 = 0 ∨ l 0 = 1 := by
          have : l 0 * (l 0 - 1) = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h
          · exact Or.inl h
          · exact Or.inr (by linarith)
        rcases this with h | h
        · have : l 1 = 1 := by linarith
          linarith
        · exact h
      have hDμ : diagonal μ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        calc diagonal μ = (Q.transpose * Q) * diagonal μ * (Q.transpose * Q) := by
              rw [hQ1, Matrix.one_mul, Matrix.mul_one]
          _ = Q.transpose * (Q * diagonal μ * Q.transpose) * Q := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hQY]; simp [hQ1]
      have hμ0 : μ 0 = 1 / 2 := by
        have := congrFun (congrFun hDμ 0) 0
        simpa using this
      rw [mem_ball _ _ hd (by norm_num)] at hμ
      have := hμ.1 0
      rw [hl0, hμ0] at this
      linarith
