import OMAStatements.S_mo_452110

/-!
# Proof of OMA.S_mo_452110.main

We construct an `m × n` totally nonsingular matrix over any infinite field `K` as a Cauchy matrix
`A i j = (a i - b j)⁻¹` for disjoint finite families `a : Fin m ↪ K` and `b : Fin n ↪ K`, and
prove every square Cauchy submatrix has nonzero determinant by induction on its size.
-/

open scoped BigOperators

private lemma cauchy_det_ne_zero {K : Type*} [Field K] :
    ∀ (k : ℕ) (x y : Fin k → K),
      Function.Injective x → Function.Injective y → (∀ i j, x i ≠ y j) →
      (Matrix.of fun i j => (x i - y j)⁻¹).det ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro x y _ _ _
    simp
  | succ k ih =>
    intro x y hx hy hxy
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i j => (x i - y j)⁻¹
    let xk : K := x (Fin.last k)
    let yk : K := y (Fin.last k)
    let L : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun i a =>
      if hi : i = Fin.last k then (if a = Fin.last k then 1 else 0)
      else
        if a = i then (xk - x i)⁻¹ * (x i - yk)
        else if a = Fin.last k then -((xk - x i)⁻¹ * (x i - yk))
        else 0
    let R : Matrix (Fin (k + 1)) (Fin (k + 1)) K := Matrix.of fun b j =>
      if hj : j = Fin.last k then (if b = Fin.last k then xk - yk else 0)
      else
        if b = j then (xk - y j) * (y j - yk)⁻¹
        else if b = Fin.last k then -(xk - yk) * (y j - yk)⁻¹
        else 0
    let P : Matrix (Fin (k + 1)) (Fin (k + 1)) K := L * M * R
    have hP_last_last : P (Fin.last k) (Fin.last k) = 1 := by
      have hLM : ∀ b : Fin (k + 1), (L * M) (Fin.last k) b = (xk - y b)⁻¹ := by
        intro b
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hsum : ∑ i : Fin k, L (Fin.last k) i.castSucc * M i.castSucc b = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [L, Fin.castSucc_ne_last]
        rw [hsum, zero_add]
        simp [L, M, xk]
      dsimp only [P]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ b : Fin k, (L * M) (Fin.last k) b.castSucc * R b.castSucc (Fin.last k) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [R, Fin.castSucc_ne_last]
      rw [hsum, zero_add, hLM (Fin.last k)]
      simp [R, yk]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hxy (Fin.last k) (Fin.last k)))
    have hP_last_cast : ∀ j₀ : Fin k, P (Fin.last k) j₀.castSucc = 0 := by
      intro j₀
      have hLM : ∀ b : Fin (k + 1), (L * M) (Fin.last k) b = (xk - y b)⁻¹ := by
        intro b
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hsum : ∑ i : Fin k, L (Fin.last k) i.castSucc * M i.castSucc b = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [L, Fin.castSucc_ne_last]
        rw [hsum, zero_add]
        simp [L, M, xk]
      dsimp only [P]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ b : Fin k, (L * M) (Fin.last k) b.castSucc * R b.castSucc j₀.castSucc =
          (xk - y j₀.castSucc)⁻¹ * ((xk - y j₀.castSucc) * (y j₀.castSucc - yk)⁻¹) := by
        rw [Finset.sum_eq_single j₀]
        · simp [hLM j₀.castSucc, R, Fin.castSucc_ne_last]
        · intro b _ hbj
          have hne : b.castSucc ≠ j₀.castSucc := fun h => hbj (Fin.castSucc_injective k h)
          simp [R, Fin.castSucc_ne_last, hne]
        · simp
      rw [hsum, hLM (Fin.last k)]
      simp [R, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j₀).symm, xk, yk]
      have h1 : x (Fin.last k) - y j₀.castSucc ≠ 0 := sub_ne_zero.mpr (hxy (Fin.last k) j₀.castSucc)
      have h2 : x (Fin.last k) - y (Fin.last k) ≠ 0 := sub_ne_zero.mpr (hxy (Fin.last k) (Fin.last k))
      have h3 : y j₀.castSucc - y (Fin.last k) ≠ 0 :=
        sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last j₀ (hy h))
      field_simp [h1, h2, h3]
      ring
    have hP_cast_cast : ∀ i₀ j₀ : Fin k,
        P i₀.castSucc j₀.castSucc = (x i₀.castSucc - y j₀.castSucc)⁻¹ := by
      intro i₀ j₀
      have hLM : ∀ b : Fin (k + 1),
          (L * M) i₀.castSucc b =
            (x i₀.castSucc - yk) / ((x i₀.castSucc - y b) * (xk - y b)) := by
        intro b
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hsum : ∑ a : Fin k, L i₀.castSucc a.castSucc * M a.castSucc b =
            (xk - x i₀.castSucc)⁻¹ * (x i₀.castSucc - yk) * (x i₀.castSucc - y b)⁻¹ := by
          rw [Finset.sum_eq_single i₀]
          · simp [L, M, Fin.castSucc_ne_last]
          · intro a _ hai
            have hne : a.castSucc ≠ i₀.castSucc := fun h => hai (Fin.castSucc_injective k h)
            simp [L, Fin.castSucc_ne_last, hne]
          · simp
        rw [hsum]
        simp [L, M, Fin.castSucc_ne_last, (Fin.castSucc_ne_last i₀).symm, xk, yk]
        have hxi : x (Fin.last k) - x i₀.castSucc ≠ 0 :=
          sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last i₀ (hx h).symm)
        have hxb1 : x i₀.castSucc - y b ≠ 0 := sub_ne_zero.mpr (hxy i₀.castSucc b)
        have hxb2 : x (Fin.last k) - y b ≠ 0 := sub_ne_zero.mpr (hxy (Fin.last k) b)
        field_simp [hxi, hxb1, hxb2]
        ring
      dsimp only [P]
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      have hsum : ∑ b : Fin k, (L * M) i₀.castSucc b.castSucc * R b.castSucc j₀.castSucc =
          (x i₀.castSucc - yk) / ((x i₀.castSucc - y j₀.castSucc) * (xk - y j₀.castSucc)) *
            ((xk - y j₀.castSucc) * (y j₀.castSucc - yk)⁻¹) := by
        rw [Finset.sum_eq_single j₀]
        · simp [hLM j₀.castSucc, R, Fin.castSucc_ne_last]
        · intro b _ hbj
          have hne : b.castSucc ≠ j₀.castSucc := fun h => hbj (Fin.castSucc_injective k h)
          simp [R, Fin.castSucc_ne_last, hne]
        · simp
      rw [hsum, hLM (Fin.last k)]
      simp [R, Fin.castSucc_ne_last, (Fin.castSucc_ne_last j₀).symm, xk, yk]
      have h1 : x i₀.castSucc - y j₀.castSucc ≠ 0 := sub_ne_zero.mpr (hxy i₀.castSucc j₀.castSucc)
      have h2 : x (Fin.last k) - y j₀.castSucc ≠ 0 := sub_ne_zero.mpr (hxy (Fin.last k) j₀.castSucc)
      have h3 : y j₀.castSucc - y (Fin.last k) ≠ 0 :=
        sub_ne_zero.mpr (fun h => Fin.castSucc_ne_last j₀ (hy h))
      have h4 : x i₀.castSucc - y (Fin.last k) ≠ 0 := sub_ne_zero.mpr (hxy i₀.castSucc (Fin.last k))
      have h5 : x (Fin.last k) - y (Fin.last k) ≠ 0 := sub_ne_zero.mpr (hxy (Fin.last k) (Fin.last k))
      field_simp [h1, h2, h3, h4, h5]
      ring
    have hP_det : P.det = (P.submatrix Fin.castSucc Fin.castSucc).det := by
      rw [Matrix.det_succ_row P (Fin.last k), Fin.sum_univ_castSucc]
      have hsum : ∑ j₀ : Fin k, (-1 : K) ^ ((Fin.last k : ℕ) + (j₀.castSucc : ℕ)) *
          P (Fin.last k) j₀.castSucc *
          (P.submatrix (Fin.last k).succAbove j₀.castSucc.succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun j₀ _ => ?_
        rw [hP_last_cast j₀, mul_zero, zero_mul]
      rw [hsum, zero_add, hP_last_last]
      simp [Fin.succAbove_last]
    have hsub_eq : P.submatrix Fin.castSucc Fin.castSucc =
        Matrix.of fun i₀ j₀ : Fin k => (x i₀.castSucc - y j₀.castSucc)⁻¹ := by
      ext i₀ j₀
      exact hP_cast_cast i₀ j₀
    have hsub_ne : (P.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
      rw [hsub_eq]
      exact ih (fun i => x i.castSucc) (fun j => y j.castSucc)
        (hx.comp (Fin.castSucc_injective k)) (hy.comp (Fin.castSucc_injective k))
        (fun i j => hxy i.castSucc j.castSucc)
    have hP_ne : P.det ≠ 0 := by
      rw [hP_det]
      exact hsub_ne
    have hmul : P.det = L.det * M.det * R.det := by
      dsimp [P]
      rw [Matrix.det_mul, Matrix.det_mul]
    intro hM0
    rw [hM0, mul_zero, zero_mul] at hmul
    exact hP_ne hmul

theorem OMA.solution : type_of% @OMA.S_mo_452110.main := by
  intro K _ _ m n
  let emb : ℕ ↪ K := Infinite.natEmbedding K
  let a : Fin m → K := fun i => emb i.1
  let b : Fin n → K := fun j => emb (m + j.1)
  refine ⟨Matrix.of fun i j => (a i - b j)⁻¹, ?_⟩
  intro k rows cols
  have ha_inj : Function.Injective a := fun i1 i2 h =>
    Fin.ext (emb.injective h)
  have hb_inj : Function.Injective b := fun j1 j2 h => by
    have hnat : m + j1.1 = m + j2.1 := emb.injective h
    exact Fin.ext (Nat.add_left_cancel hnat)
  have hab : ∀ i j, a i ≠ b j := fun i j h => by
    have hnat : i.1 = m + j.1 := emb.injective h
    omega
  change (Matrix.of fun i j => (a (rows i) - b (cols j))⁻¹).det ≠ 0
  exact cauchy_det_ne_zero k (fun i => a (rows i)) (fun j => b (cols j))
    (ha_inj.comp rows.injective) (hb_inj.comp cols.injective) (fun i j => hab (rows i) (cols j))
