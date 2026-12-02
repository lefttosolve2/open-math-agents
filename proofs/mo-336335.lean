import OMAStatements.S_mo_336335

-- Credit: @Oceanswave

/-!
Counterexample for `n = 2`. Given any `C ≥ 0` and `P`, choose distinct primes
`q₀ < q₁` above `max P (⌈2C⌉ + 2)` and Bézout integers `u, v` with
`q₀ * u + q₁ * v = 1`. The unimodular matrix `A = !![1, q₀; -u, v * q₁]` has
`det A = 1`, and for `p = ![q₀, q₁]` and `N = ![0, q₀ * q₁]`, every pair `(0, k)`
with `0 ≤ k ≤ q₀ * q₁` satisfies both congruences, giving at least `q₀ * q₁ + 1`
points. Meanwhile for every permutation `σ : Equiv.Perm (Fin 2)`, the proposed
upper bound equals `C * (q₀ * q₁ / p (σ 1) + 1) < q₀ * q₁ + 1`, a contradiction.
-/

open Matrix OMA.S_mo_336335

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  intro h
  rcases h 2 with ⟨C, P, hC, hbound⟩
  let B : ℕ := max P (Nat.ceil (2 * C) + 2) + 1
  rcases Nat.exists_infinite_primes B with ⟨q₀, hq₀B, hq₀p⟩
  rcases Nat.exists_infinite_primes (q₀ + 1) with ⟨q₁, hq₁q₀, hq₁p⟩
  have hlt : q₀ < q₁ := by omega
  have hcop : Nat.Coprime q₀ q₁ := (Nat.coprime_primes hq₀p hq₁p).mpr (ne_of_lt hlt)
  let u : ℤ := Nat.gcdA q₀ q₁
  let v : ℤ := Nat.gcdB q₀ q₁
  have hbez : (q₀ : ℤ) * u + (q₁ : ℤ) * v = 1 := by
    have hgcd := Nat.gcd_eq_gcd_ab q₀ q₁
    rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
    exact hgcd.symm
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![1, (q₀ : ℤ); -u, v * (q₁ : ℤ)]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [A]
    linarith
  let p : Fin 2 → ℕ := fun i => if i = 0 then q₀ else q₁
  have hp_prime : ∀ i : Fin 2, (p i).Prime ∧ P ≤ p i := by
    intro i
    fin_cases i
    · exact ⟨hq₀p, by simp [p]; omega⟩
    · exact ⟨hq₁p, by simp [p]; omega⟩
  have hp_inj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> omega
  let M : ℕ := q₀ * q₁
  let N : Fin 2 → ℕ := fun i => if i = 0 then 0 else M
  rcases hbound A p N (by rw [hdet]; decide) hp_prime hp_inj with ⟨σ, hle⟩
  let mkPt (k : Fin (M + 1)) (i : Fin 2) : Fin (N i + 1) :=
    if hi : i = 0 then ⟨0, by simp only [N, if_pos hi]; omega⟩
    else ⟨k.val, by simp only [N, if_neg hi]; exact k.isLt⟩
  let emb (k : Fin (M + 1)) : Points A p N :=
    ⟨mkPt k, by
      intro i
      fin_cases i
      · have hsum : ∑ j : Fin 2, A 0 j * ((mkPt k j).val : ℤ) = (q₀ : ℤ) * (k.val : ℤ) := by
          rw [Fin.sum_univ_two]
          simp [A, mkPt]
        change (q₀ : ℤ) ∣ ∑ j : Fin 2, A 0 j * ((mkPt k j).val : ℤ)
        rw [hsum]
        exact dvd_mul_right _ _
      · have hsum : ∑ j : Fin 2, A 1 j * ((mkPt k j).val : ℤ) =
            (q₁ : ℤ) * (v * (k.val : ℤ)) := by
          rw [Fin.sum_univ_two]
          simp [A, mkPt]
          ring
        change (q₁ : ℤ) ∣ ∑ j : Fin 2, A 1 j * ((mkPt k j).val : ℤ)
        rw [hsum]
        exact dvd_mul_right _ _⟩
  have hemb_inj : Function.Injective emb := by
    intro k₁ k₂ hk
    have h1 := congrArg (fun x => (x.val (1 : Fin 2)).val) hk
    simp [emb, mkPt] at h1
    exact Fin.ext h1
  have hcard_nat : M + 1 ≤ Nat.card (Points A p N) := by
    have _ : Finite (Points A p N) := by unfold Points; infer_instance
    have := Nat.card_le_card_of_injective emb hemb_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hcard_real : (M : ℝ) + 1 ≤ (Nat.card (Points A p N) : ℝ) := by
    exact_mod_cast hcard_nat
  have hprod : ∏ i : Fin 2, ((N i : ℝ) / (p (σ i) : ℝ) + 1) =
      (M : ℝ) / (p (σ 1) : ℝ) + 1 := by
    rw [Fin.prod_univ_two]
    simp [N]
  rw [hdet, hprod] at hle
  simp only [Int.natAbs_one, Nat.cast_one, mul_one] at hle
  have h2C_le : 2 * C < (p (σ 1) : ℝ) := by
    have hceil : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have hq_ge : Nat.ceil (2 * C) + 2 < p (σ 1) := by
      generalize σ 1 = idx
      fin_cases idx <;> simp [p] <;> omega
    have hq_ge' : (Nat.ceil (2 * C) : ℝ) + 2 < (p (σ 1) : ℝ) := by exact_mod_cast hq_ge
    linarith
  have hp_pos : (0 : ℝ) < (p (σ 1) : ℝ) := by linarith
  have hM_gt : 2 * C < (M : ℝ) := by
    have hq₀_ge : Nat.ceil (2 * C) + 2 < q₀ := by omega
    have hM_ge : q₀ ≤ M := Nat.le_mul_of_pos_right q₀ (by omega)
    have hceil : 2 * C ≤ (Nat.ceil (2 * C) : ℝ) := Nat.le_ceil (2 * C)
    have : (Nat.ceil (2 * C) : ℝ) + 2 < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le hq₀_ge hM_ge
    linarith
  have hterm1 : C * ((M : ℝ) / (p (σ 1) : ℝ)) ≤ (M : ℝ) / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 2)]
    have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
    nlinarith
  linarith
