import OMAStatements.S_mo_258536

/-!
Proof of `OMA.S_mo_258536.main`: `K 1 n = 1` for every `n : ℕ`.
We factor `X ^ (2 * n + 1) - 1` over `ℂ` into linear factors `X - ω ^ k`, evaluate at `-1`,
and pair conjugate factors `k` and `2 * n + 1 - k` to recover `4 * cos^2 (π * k / (2 * n + 1))`.
-/

open OMA.S_mo_258536
open Polynomial

private noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 * n + 1 : ℕ))

private lemma omega_pow (n : ℕ) : omega n ^ (2 * n + 1) = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  have hm : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * n + 1 : ℕ)) =
        2 * Real.pi * Complex.I := by
    field_simp [hm]
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma omega_inj_le (n : ℕ) {i j : ℕ} (hi : i < 2 * n + 1) (hj : j < 2 * n + 1)
    (hle : i ≤ j) (hij : omega n ^ i = omega n ^ j) : i = j := by
  have hj_eq : j = i + (j - i) := (Nat.add_sub_cancel' hle).symm
  have hpow : omega n ^ (j - i) = 1 := by
    rw [hj_eq, pow_add] at hij
    have hne : omega n ^ i ≠ 0 := pow_ne_zero i (Complex.exp_ne_zero _)
    exact mul_left_cancel₀ hne (by simpa using hij.symm)
  rw [omega, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at hpow
  rcases hpow with ⟨k, hk⟩
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hm : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((j - i : ℕ) : ℂ) / ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    calc ((j - i : ℕ) : ℂ) / ((2 * n + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I)
        = ((j - i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (2 * n + 1 : ℕ)) := by ring
      _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
  have h2 := mul_right_cancel₀ hpi h1
  have h3 : ((j - i : ℕ) : ℂ) = (k : ℂ) * ((2 * n + 1 : ℕ) : ℂ) := by
    calc ((j - i : ℕ) : ℂ) = ((j - i : ℕ) : ℂ) / ((2 * n + 1 : ℕ) : ℂ) * ((2 * n + 1 : ℕ) : ℂ) := by
          field_simp [hm]
      _ = (k : ℂ) * ((2 * n + 1 : ℕ) : ℂ) := by rw [h2]
  have h4 : (j - i : ℤ) = k * (2 * n + 1 : ℤ) := by exact_mod_cast h3
  have hk0 : k = 0 := by
    have hlo : (0 : ℤ) ≤ k * (2 * n + 1 : ℤ) := by omega
    have hhi : k * (2 * n + 1 : ℤ) < (2 * n + 1 : ℤ) := by omega
    nlinarith
  rw [hk0, zero_mul] at h4
  omega

private lemma omega_injOn (n : ℕ) :
    Set.InjOn (fun k : ℕ => omega n ^ k) (Finset.range (2 * n + 1)) := by
  intro i hi j hj hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  dsimp only at hij
  rcases le_total i j with hle | hle
  · exact omega_inj_le n hi hj hle hij
  · exact (omega_inj_le n hj hi hle hij.symm).symm

private lemma X_pow_sub_one_eq_prod (n : ℕ) :
    (X ^ (2 * n + 1) - 1 : ℂ[X]) =
      ∏ k ∈ Finset.range (2 * n + 1), (X - C (omega n ^ k)) := by
  let P : ℂ[X] := ∏ k ∈ Finset.range (2 * n + 1), (X - C (omega n ^ k))
  let Q : ℂ[X] := X ^ (2 * n + 1) - 1
  have hdiv : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hne
      have hω : omega n ^ i ≠ omega n ^ j := fun heq => hne (omega_injOn n hi hj heq)
      have hdiff : omega n ^ j - omega n ^ i ≠ 0 := sub_ne_zero.mpr hω.symm
      refine ⟨C ((omega n ^ j - omega n ^ i)⁻¹), C (-((omega n ^ j - omega n ^ i)⁻¹)), ?_⟩
      calc C ((omega n ^ j - omega n ^ i)⁻¹) * (X - C (omega n ^ i)) +
            C (-((omega n ^ j - omega n ^ i)⁻¹)) * (X - C (omega n ^ j))
          = C ((omega n ^ j - omega n ^ i)⁻¹ * (omega n ^ j - omega n ^ i)) := by
              simp only [map_sub, map_mul, map_neg]; ring
        _ = 1 := by rw [inv_mul_cancel₀ hdiff, map_one]
    · intro k _
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]
      rw [← pow_mul, mul_comm k (2 * n + 1), pow_mul, omega_pow, one_pow, sub_self]
  have hPmon : P.Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQmon : Q.Monic := monic_X_pow_sub_C _ (by omega)
  have hPdeg : P.natDegree = 2 * n + 1 := by
    rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hQdeg : Q.natDegree = 2 * n + 1 := natDegree_X_pow_sub_C
  rcases hdiv with ⟨R, hQR⟩
  have hP0 : P ≠ 0 := hPmon.ne_zero
  have hQ0 : Q ≠ 0 := hQmon.ne_zero
  have hR0 : R ≠ 0 := by rintro rfl; simp [hQ0] at hQR
  have hdeg := congrArg natDegree hQR
  rw [natDegree_mul hP0 hR0, hPdeg, hQdeg] at hdeg
  have hRdeg : R.natDegree = 0 := by omega
  have hRmon : R.Monic := by
    have hlc := congrArg leadingCoeff hQR
    rw [leadingCoeff_mul, hPmon.leadingCoeff, hQmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR1 : R = 1 := eq_one_of_monic_natDegree_zero hRmon hRdeg
  change Q = P
  rw [hQR, hR1, mul_one]

private lemma pair_factor_eq (n k : ℕ) (hk : k ≤ 2 * n + 1) :
    (-1 - omega n ^ k) * (-1 - omega n ^ (2 * n + 1 - k)) =
      ((4 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1)) ^ 2 : ℝ) : ℂ) := by
  have hprod : omega n ^ k * omega n ^ (2 * n + 1 - k) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hk, omega_pow]
  have hne : omega n ^ k ≠ 0 := pow_ne_zero k (Complex.exp_ne_zero _)
  have hinv : omega n ^ (2 * n + 1 - k) = (omega n ^ k)⁻¹ := by
    apply mul_left_cancel₀ hne
    rw [hprod, mul_inv_cancel₀ hne]
  let θ : ℝ := Real.pi * (k : ℝ) / (2 * n + 1)
  have hωk : omega n ^ k = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [omega, ← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
  have hcos : omega n ^ k + (omega n ^ k)⁻¹ = ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
    rw [hωk, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  have hid :
      (-1 - omega n ^ k) * (-1 - omega n ^ (2 * n + 1 - k)) =
        2 + (omega n ^ k + (omega n ^ k)⁻¹) := by
    rw [← hinv]
    calc (-1 - omega n ^ k) * (-1 - omega n ^ (2 * n + 1 - k))
        = 1 + (omega n ^ k + omega n ^ (2 * n + 1 - k)) +
            omega n ^ k * omega n ^ (2 * n + 1 - k) := by ring
      _ = 2 + (omega n ^ k + omega n ^ (2 * n + 1 - k)) := by rw [hprod]; ring
  rw [hid, hcos]
  have htrig : 2 + 2 * Real.cos (2 * θ) = 4 * Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  have htrigC : ((2 + 2 * Real.cos (2 * θ) : ℝ) : ℂ) = ((4 * Real.cos θ ^ 2 : ℝ) : ℂ) :=
    congrArg Complex.ofReal htrig
  simpa [θ] using htrigC

theorem OMA.solution : type_of% @OMA.S_mo_258536.main := by
  intro n
  have hK :
      K 1 n = ∏ k ∈ Finset.Icc 1 n, 4 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1)) ^ 2 := by
    unfold K
    refine Finset.prod_bij (fun l _ => l 0) ?_ ?_ ?_ ?_
    · intro l hl
      exact (Fintype.mem_piFinset.mp hl) 0
    · intro l₁ _ l₂ _ h
      ext j
      fin_cases j
      exact h
    · intro k hk
      exact ⟨fun _ => k, Fintype.mem_piFinset.mpr fun _ => hk, rfl⟩
    · intro l _
      simp
  rw [hK]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_prod, Complex.ofReal_one]
  have heval := congrArg (eval (-1 : ℂ)) (X_pow_sub_one_eq_prod n)
  rw [eval_sub, eval_pow, eval_X, eval_one, eval_prod] at heval
  have hlhs : (-1 : ℂ) ^ (2 * n + 1) - 1 = -2 := by
    rw [pow_succ, pow_mul]
    norm_num
  have hrange : Finset.range (2 * n + 1) = insert 0 (Finset.Icc 1 (2 * n)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hlhs, hrange, Finset.prod_insert (by simp)] at heval
  have h0 : eval (-1 : ℂ) (X - C (omega n ^ 0)) = -2 := by simp; norm_num
  rw [h0] at heval
  have hprod1 : ∏ k ∈ Finset.Icc 1 (2 * n), (-1 - omega n ^ k) = 1 := by
    have h2 : (-2 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h2
    simpa [eval_sub, eval_X, eval_C] using heval.symm
  have hsplit : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.prod_union hdisj] at hprod1
  have hbij :
      ∏ k ∈ Finset.Icc (n + 1) (2 * n), (-1 - omega n ^ k) =
        ∏ k ∈ Finset.Icc 1 n, (-1 - omega n ^ (2 * n + 1 - k)) := by
    refine Finset.prod_bij (fun k _ => 2 * n + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨2 * n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [show 2 * n + 1 - (2 * n + 1 - k) = k by omega]
  rw [hbij, ← Finset.prod_mul_distrib] at hprod1
  calc ∏ k ∈ Finset.Icc 1 n, ((4 * Real.cos (Real.pi * (k : ℝ) / (2 * n + 1)) ^ 2 : ℝ) : ℂ)
      = ∏ k ∈ Finset.Icc 1 n, ((-1 - omega n ^ k) * (-1 - omega n ^ (2 * n + 1 - k))) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk_le : k ≤ 2 * n + 1 := by
            simp only [Finset.mem_Icc] at hk
            omega
          exact (pair_factor_eq n k hk_le).symm
    _ = 1 := hprod1
