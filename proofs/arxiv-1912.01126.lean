import OMAStatements.S_arxiv_1912_01126

/-!
# Proof of the Bell Riordan A-matrix Somos-4 conjectures (arXiv:1912.01126)

We prove both Case 1 (`ρ_n = 0`) and Case 2 (`ρ_n = 0^n`) simultaneously using:
1. Uniqueness of coefficients of `IsBellSeries r0 a b c d f` and ring-hom functoriality.
2. A matrix `L * H = block` proof over any `CommRing` for the Jacobi-step Hankel
   identity `H_{n+1}(F) = a₀^(n+1) * H_n(G)` whenever `F * (1 - u X - X^2 G) = C a₀`.
3. Xin's quadratic transformation to Wang-Zhang Theorem 1 (`e_n = -1`) and a direct
   constant-invariant proof of `a_{n+1} * a_n^2 * a_{n-1} = C^2 * a_n + u₁`.
4. Positivity bootstrap at `(-3, 1, -1, 1)` (Case 1) and `(-3, 3, -1, 1)` (Case 2)
   over `ℚ`, lifting non-vanishing to `FractionRing (MvPolynomial (Fin 4) ℤ)` and
   specializing back to arbitrary commutative rings `R`.
-/

namespace OMA.P_arxiv_1912_01126

noncomputable section

open OMA.S_arxiv_1912_01126 PowerSeries Matrix Finset

/-! ### Section 1: PowerSeries shift helpers and Bell coefficient uniqueness -/

private lemma coeff_X_mul_zero {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 0 (X * f) = 0 := by
  simp [PowerSeries.coeff_mul, PowerSeries.coeff_X]

private lemma coeff_X_mul_succ {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff (n + 1) (X * f) = coeff n f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro k _ hk
    simp [PowerSeries.coeff_X, hk]
  · intro hmem
    exfalso
    apply hmem
    simp

private lemma coeff_X_sq_mul_zero {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 0 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_one {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 1 (X ^ 2 * f) = 0 := by
  rw [pow_two, mul_assoc, coeff_X_mul_succ, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_succ_succ {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff (n + 2) (X ^ 2 * f) = coeff n f := by
  rw [pow_two, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ]

private lemma coeff_X_cube_mul_zero {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 0 (X ^ 3 * f) = 0 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, coeff_X_mul_zero]

private lemma coeff_X_cube_mul_one {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 1 (X ^ 3 * f) = 0 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, coeff_X_mul_succ,
    coeff_X_sq_mul_zero]

private lemma coeff_X_cube_mul_two {R : Type*} [CommRing R] (f : R⟦X⟧) :
    coeff 2 (X ^ 3 * f) = 0 := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, coeff_X_mul_succ,
    coeff_X_sq_mul_one]

private lemma coeff_X_cube_mul_succ3 {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    coeff (n + 3) (X ^ 3 * f) = coeff n f := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, coeff_X_mul_succ,
    coeff_X_sq_mul_succ_succ]

private lemma eq_of_X_mul_eq {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : X * f = X * g) : f = g := by
  ext n
  have h1 := congr_arg (coeff (n + 1)) h
  simpa [coeff_X_mul_succ] using h1

private lemma eq_of_X_sq_mul_eq {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (h : X ^ 2 * f = X ^ 2 * g) : f = g := by
  ext n
  have h1 := congr_arg (coeff (n + 2)) h
  simpa [coeff_X_sq_mul_succ_succ] using h1

private def bellStep {R : Type*} [CommRing R] (r0 a b c d : R) (q : ℕ → R) : ℕ → R
  | 0 => 1
  | m + 1 =>
      (if m = 0 then 1 else 0) +
      a * q m +
      (if m = 0 then 0 else c * q (m - 1)) +
      r0 * ∑ i ∈ Finset.range (m + 1), q i * q (m - i) +
      (if m = 0 then 0 else b * ∑ i ∈ Finset.range m, q i * q (m - 1 - i)) +
      (if m ≤ 1 then 0 else d * ∑ i ∈ Finset.range (m - 1), q i * q (m - 2 - i))

private lemma bellStep_congr {R : Type*} [CommRing R] (r0 a b c d : R)
    {q₁ q₂ : ℕ → R} (n : ℕ) (h : ∀ i < n, q₁ i = q₂ i) :
    bellStep r0 a b c d q₁ n = bellStep r0 a b c d q₂ n := by
  cases n with
  | zero => rfl
  | succ m =>
    unfold bellStep
    have hq : q₁ m = q₂ m := h m (Nat.lt_succ_self m)
    have hq1 : ∀ _ : m ≠ 0, q₁ (m - 1) = q₂ (m - 1) := fun _ => h (m - 1) (by omega)
    have hs0 : ∑ i ∈ Finset.range (m + 1), q₁ i * q₁ (m - i) =
        ∑ i ∈ Finset.range (m + 1), q₂ i * q₂ (m - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [h i (by omega), h (m - i) (by omega)]
    have hs1 : ∀ _ : m ≠ 0,
        ∑ i ∈ Finset.range m, q₁ i * q₁ (m - 1 - i) =
        ∑ i ∈ Finset.range m, q₂ i * q₂ (m - 1 - i) := fun _ => by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [h i (by omega), h (m - 1 - i) (by omega)]
    have hs2 : ∀ _ : ¬ m ≤ 1,
        ∑ i ∈ Finset.range (m - 1), q₁ i * q₁ (m - 2 - i) =
        ∑ i ∈ Finset.range (m - 1), q₂ i * q₂ (m - 2 - i) := fun _ => by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [h i (by omega), h (m - 2 - i) (by omega)]
    simp only [hq, hs0]
    split_ifs with h0 h1
    · simp_all
    · simp_all
    · simp_all
    · simp_all

private lemma bellStep_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r0 a b c d : R) (q : ℕ → R) (n : ℕ) :
    φ (bellStep r0 a b c d q n) =
      bellStep (φ r0) (φ a) (φ b) (φ c) (φ d) (fun i => φ (q i)) n := by
  cases n with
  | zero => simp [bellStep]
  | succ m =>
    dsimp only [bellStep]
    split_ifs <;> simp [map_add, map_mul, map_sum]

private def bellCoeff {R : Type*} [CommRing R] (r0 a b c d : R) : ℕ → R
  | 0 => 1
  | m + 1 =>
      bellStep r0 a b c d
        (fun i => if _h : i ≤ m then bellCoeff r0 a b c d i else 0) (m + 1)
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le ‹_›

private lemma bellCoeff_eq_step {R : Type*} [CommRing R] (r0 a b c d : R) (n : ℕ) :
    bellCoeff r0 a b c d n = bellStep r0 a b c d (bellCoeff r0 a b c d) n := by
  cases n with
  | zero =>
    rw [bellCoeff]
    rfl
  | succ m =>
    rw [bellCoeff]
    refine bellStep_congr r0 a b c d (m + 1) fun i hi => ?_
    simp [Nat.lt_succ_iff.mp hi]

private lemma bellCoeff_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r0 a b c d : R) (n : ℕ) :
    φ (bellCoeff r0 a b c d n) = bellCoeff (φ r0) (φ a) (φ b) (φ c) (φ d) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [bellCoeff_eq_step, bellCoeff_eq_step, bellStep_map]
    exact bellStep_congr (φ r0) (φ a) (φ b) (φ c) (φ d) n fun i hi => ih i hi

private lemma coeff_bellRHS {R : Type*} [CommRing R] (r0 a b c d : R) (Q : R⟦X⟧) (n : ℕ) :
    coeff n (1 + X + (C a * X + C c * X ^ 2) * Q +
      (C r0 * X + C b * X ^ 2 + C d * X ^ 3) * Q ^ 2) =
      bellStep r0 a b c d (fun k => coeff k Q) n := by
  have hexp :
      1 + X + (C a * X + C c * X ^ 2) * Q +
        (C r0 * X + C b * X ^ 2 + C d * X ^ 3) * Q ^ 2 =
      1 + X + C a * (X * Q) + C c * (X ^ 2 * Q) + C r0 * (X * Q ^ 2) +
        C b * (X ^ 2 * Q ^ 2) + C d * (X ^ 3 * Q ^ 2) := by
    ring
  rw [hexp]
  have hQ2 : ∀ k : ℕ, coeff k (Q ^ 2) =
      ∑ i ∈ Finset.range (k + 1), coeff i Q * coeff (k - i) Q := by
    intro k
    rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  cases n with
  | zero =>
    simp [bellStep]
  | succ m =>
    cases m with
    | zero =>
      simp [bellStep, PowerSeries.coeff_X, coeff_X_sq_mul_one, coeff_X_cube_mul_one, hQ2]
    | succ k =>
      cases k with
      | zero =>
        simp [bellStep, PowerSeries.coeff_X, coeff_X_sq_mul_succ_succ, coeff_X_cube_mul_two, hQ2]
      | succ j =>
        simp only [map_add, coeff_C_mul, coeff_X_mul_succ, coeff_X_sq_mul_succ_succ,
          coeff_X_cube_mul_succ3, hQ2]
        have h1 : coeff (j + 3) (1 : R⟦X⟧) = 0 := by simp
        have hX : coeff (j + 3) (X : R⟦X⟧) = 0 := by simp [PowerSeries.coeff_X]
        rw [h1, hX, zero_add, zero_add]
        unfold bellStep
        simp

private lemma coeff_bellSeries_eq {R : Type*} [CommRing R] {r0 a b c d : R} {f : R⟦X⟧}
    (hf : IsBellSeries r0 a b c d f) :
    ∀ n : ℕ, coeff (n + 1) f = bellCoeff r0 a b c d n := by
  rcases hf with ⟨hf0, hf_eq⟩
  let Q : R⟦X⟧ := PowerSeries.mk (fun n => coeff (n + 1) f)
  have hQcoeff : ∀ m : ℕ, coeff m Q = coeff (m + 1) f := fun m => by simp [Q]
  have hfQ : f = X * Q := by
    ext m
    cases m with
    | zero => simp [hf0, coeff_X_mul_zero]
    | succ n => simp [Q]
  have hQ_rhs : Q = 1 + X + (C a * X + C c * X ^ 2) * Q +
      (C r0 * X + C b * X ^ 2 + C d * X ^ 3) * Q ^ 2 := by
    apply eq_of_X_mul_eq
    calc
      X * Q = f := hfQ.symm
      _ = X * (1 + C a * f + C b * f ^ 2 +
            X * (1 + C c * f + C d * f ^ 2)) + C r0 * f ^ 2 := hf_eq
      _ = X * (1 + X + (C a * X + C c * X ^ 2) * Q +
            (C r0 * X + C b * X ^ 2 + C d * X ^ 3) * Q ^ 2) := by
          rw [hfQ]
          ring
  intro n
  rw [← hQcoeff n]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congr_arg (coeff n) hQ_rhs
    rw [coeff_bellRHS] at hc
    rw [hc, bellCoeff_eq_step]
    exact bellStep_congr r0 a b c d n fun i hi => ih i hi

private def bellQ {R : Type*} [CommRing R] (r0 a b c d : R) : R⟦X⟧ :=
  PowerSeries.mk (bellCoeff r0 a b c d)

private lemma bellQ_coeff_zero {R : Type*} [CommRing R] (r0 a b c d : R) :
    coeff 0 (bellQ r0 a b c d) = 1 := by
  simp [bellQ, bellCoeff_eq_step, bellStep]

private lemma bellQ_eq {R : Type*} [CommRing R] (r0 a b c d : R) :
    (1 - C a * X - C c * X ^ 2) * bellQ r0 a b c d +
      (-C r0 * X - C b * X ^ 2 - C d * X ^ 3) * bellQ r0 a b c d ^ 2 = 1 + X := by
  have hfix : bellQ r0 a b c d =
      1 + X + (C a * X + C c * X ^ 2) * bellQ r0 a b c d +
        (C r0 * X + C b * X ^ 2 + C d * X ^ 3) * bellQ r0 a b c d ^ 2 := by
    ext n
    rw [coeff_bellRHS]
    simp only [bellQ, PowerSeries.coeff_mk]
    rw [← bellCoeff_eq_step]
  linear_combination hfix

/-! ### Section 2: Jacobi-Step Hankel Determinant Identity over any CommRing -/

private lemma hankelSeq_zero {R : Type*} [CommRing R] (q : ℕ → R) :
    hankelSeq q 0 = 1 := by
  unfold hankelSeq
  exact Matrix.det_fin_zero

private lemma hankelSeq_one {R : Type*} [CommRing R] (q : ℕ → R) :
    hankelSeq q 1 = q 0 := by
  unfold hankelSeq
  let M : Matrix (Fin 1) (Fin 1) R := fun i j => q (i + j)
  change M.det = q 0
  rw [Matrix.det_fin_one]
  simp [M]

private lemma hankel_jacobi_step {R : Type*} [CommRing R]
    (F p G : R⟦X⟧) (a₀ : R)
    (hp0 : coeff 0 p = 1)
    (hpG : ∀ k : ℕ, coeff (k + 2) p = -coeff k G)
    (hFp : F * p = C a₀)
    (n : ℕ) :
    hankelSeq (fun k => coeff k F) (n + 1) =
      a₀ ^ (n + 1) * hankelSeq (fun k => coeff k G) n := by
  have hF0 : coeff 0 F = a₀ := by
    have h0 := congr_arg (coeff 0) hFp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    simpa [hp0, PowerSeries.coeff_C] using h0
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) R := fun i j => coeff (i + j) F
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    fun i s => if (s : ℕ) ≤ i then coeff (i - s) p else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    have hle : ¬ j ≤ i := fun h => Nat.not_le.mpr hij h
    simp [L, hle]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [L, hp0]
  have hLH_entry : ∀ (i j : Fin (n + 1)),
      (L * H) i j =
        ∑ s ∈ Finset.range ((i : ℕ) + 1), coeff (s + j) F * coeff (i - s) p := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    calc
      ∑ s ∈ Finset.range (n + 1),
          (if h : s < n + 1 then L i ⟨s, h⟩ * H ⟨s, h⟩ j else 0)
        = ∑ s ∈ Finset.range (n + 1),
            if s ∈ Finset.range ((i : ℕ) + 1)
            then coeff (s + j) F * coeff (i - s) p else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hs : s ≤ (i : ℕ)
          · have hsn : s < n + 1 := Nat.lt_of_le_of_lt hs i.isLt
            have hmem : s ∈ Finset.range ((i : ℕ) + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hs)
            simp only [hsn, dite_true, hmem, ite_true, L, H, hs, mul_comm]
          · have hnot : s ∉ Finset.range ((i : ℕ) + 1) := fun hmem =>
              hs (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))
            by_cases hsn : s < n + 1
            · simp only [hsn, dite_true, hnot, ite_false, L, hs, zero_mul]
            · simp only [hsn, dite_false, hnot, ite_false]
      _ = ∑ s ∈ Finset.range ((i : ℕ) + 1), coeff (s + j) F * coeff (i - s) p := by
          rw [← Finset.sum_filter]
          congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          intro hs
          exact Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hs) i.isLt
  have hcol0 : ∀ i : Fin (n + 1), (L * H) i 0 = if i = 0 then a₀ else 0 := by
    intro i
    rw [hLH_entry i 0]
    have hc := congr_arg (coeff (i : ℕ)) hFp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]
    rw [hc]
    cases h : (i : ℕ) with
    | zero =>
      have hi0 : i = 0 := Fin.ext h
      simp [hi0]
    | succ k =>
      have hi0 : i ≠ 0 := fun h0 => by simp [h0] at h
      simp [hi0]
  have hdet_col0 : (L * H).det =
      a₀ * ((L * H).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single 0]
    · simp [hcol0 0]
    · intro i _ hi
      simp [hcol0 i, hi]
    · intro hmem
      exfalso
      apply hmem
      simp
  let HG : Matrix (Fin n) (Fin n) R := fun i k => coeff (i + k) G
  let U : Matrix (Fin n) (Fin n) R :=
    fun k j => if (k : ℕ) ≤ j then coeff (j - k) F else 0
  have hU_tri : U.IsUpperTriangular := by
    intro i j hij
    have hle : ¬ i ≤ j := fun h => Nat.not_le.mpr hij h
    simp [U, hle]
  have hU_det : U.det = a₀ ^ n := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    calc
      ∏ j : Fin n, U j j = ∏ _ : Fin n, a₀ := by
        refine Finset.prod_congr rfl fun j _ => ?_
        simp [U, hF0]
      _ = a₀ ^ n := by simp
  have hsub_eq : (L * H).submatrix Fin.succ Fin.succ = HG * U := by
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [hLH_entry i.succ j.succ]
    have hsplit : (coeff ((i : ℕ) + 1 + (j + 1))) (F * p) = 0 := by
      rw [hFp]
      simp [PowerSeries.coeff_C]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hsplit
    have hrange : (i : ℕ) + 1 + (j + 1) + 1 = (j + 1) + ((i : ℕ) + 2) := by omega
    rw [Nat.succ_eq_add_one, hrange, Finset.sum_range_add] at hsplit
    have hupper :
        ∑ s ∈ Finset.range ((i : ℕ) + 2),
          coeff (j + 1 + s) F * coeff ((i : ℕ) + 1 + (j + 1) - (j + 1 + s)) p =
        ∑ s ∈ Finset.range ((i.succ : ℕ) + 1),
          coeff (s + (j.succ : ℕ)) F * coeff (i.succ - s) p := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : (j : ℕ) + 1 + s = s + (j.succ : ℕ) := by simp [Fin.val_succ]; omega
      have h2 : (i : ℕ) + 1 + (j + 1) - (j + 1 + s) = (i.succ : ℕ) - s := by
        simp [Fin.val_succ]; omega
      rw [h2, h1]
    have hlower :
        ∑ u ∈ Finset.range ((j : ℕ) + 1),
          coeff u F * coeff ((i : ℕ) + 1 + (j + 1) - u) p =
        - ∑ k ∈ Finset.range ((j : ℕ) + 1), coeff ((i : ℕ) + k) G * coeff (j - k) F := by
      rw [← Finset.sum_range_reflect (fun u => coeff u F * coeff ((i : ℕ) + 1 + (j + 1) - u) p)
        ((j : ℕ) + 1)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hk1 : (j : ℕ) + 1 - 1 - k = (j : ℕ) - k := by omega
      have hk2 : (i : ℕ) + 1 + (j + 1) - ((j : ℕ) - k) = (i : ℕ) + k + 2 := by omega
      rw [hk1, hk2, hpG ((i : ℕ) + k)]
      ring
    have hLH_sub :
        ∑ s ∈ Finset.range ((i.succ : ℕ) + 1),
          coeff (s + (j.succ : ℕ)) F * coeff (i.succ - s) p =
        ∑ k ∈ Finset.range ((j : ℕ) + 1), coeff ((i : ℕ) + k) G * coeff (j - k) F := by
      have h0 : (- ∑ k ∈ Finset.range ((j : ℕ) + 1),
          coeff ((i : ℕ) + k) G * coeff (j - k) F) +
          ∑ s ∈ Finset.range ((i.succ : ℕ) + 1),
            coeff (s + (j.succ : ℕ)) F * coeff (i.succ - s) p = 0 := by
        rw [← hlower, ← hupper]
        exact hsplit
      exact eq_of_sub_eq_zero (by linear_combination h0)
    rw [hLH_sub, Matrix.mul_apply, Finset.sum_fin_eq_sum_range]
    symm
    calc
      ∑ k ∈ Finset.range n, (if h : k < n then HG i ⟨k, h⟩ * U ⟨k, h⟩ j else 0)
        = ∑ k ∈ Finset.range n,
            if k ∈ Finset.range ((j : ℕ) + 1)
            then coeff ((i : ℕ) + k) G * coeff (j - k) F else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : k ≤ (j : ℕ)
          · have hkn : k < n := Nat.lt_of_le_of_lt hk j.isLt
            have hmem : k ∈ Finset.range ((j : ℕ) + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
            simp only [hkn, dite_true, hmem, ite_true, HG, U, hk]
          · have hnot : k ∉ Finset.range ((j : ℕ) + 1) := fun hmem =>
              hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hmem))
            by_cases hkn : k < n
            · simp only [hkn, dite_true, hnot, ite_false, U, hk, mul_zero]
            · simp only [hkn, dite_false, hnot, ite_false]
      _ = ∑ k ∈ Finset.range ((j : ℕ) + 1), coeff ((i : ℕ) + k) G * coeff (j - k) F := by
          rw [← Finset.sum_filter]
          congr 1
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
          intro hk
          exact Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hk) j.isLt
  calc
    hankelSeq (fun k => coeff k F) (n + 1)
      = H.det := rfl
    _ = L.det * H.det := by rw [hL_det, one_mul]
    _ = (L * H).det := (Matrix.det_mul L H).symm
    _ = a₀ * ((L * H).submatrix Fin.succ Fin.succ).det := hdet_col0
    _ = a₀ * (HG * U).det := by rw [hsub_eq]
    _ = a₀ * (HG.det * U.det) := by rw [Matrix.det_mul]
    _ = a₀ * (HG.det * a₀ ^ n) := by rw [hU_det]
    _ = a₀ ^ (n + 1) * hankelSeq (fun k => coeff k G) n := by
          simp only [hankelSeq, HG]
          ring

/-! ### Section 3: Xin-Wang-Zhang Quadratic Reduction over a Field -/

private structure Thm1Params (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  f : K

private def IsThm1Series {K : Type*} [CommRing K] (P : Thm1Params K) (G : K⟦X⟧) : Prop :=
  coeff 0 G = P.a ∧
    (1 + C P.c * X + C P.d * X ^ 2) * G + X ^ 2 * (-1 + C P.f * X) * G ^ 2 =
      C P.a + C P.b * X

private def jacobiNext {K : Type*} [Field K] (a₀ : K) (F : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk (fun k => -coeff (k + 2) (C a₀ * F⁻¹))

private def stepParams {K : Type*} [Field K] (P : Thm1Params K) : Thm1Params K :=
  let s := P.b / P.a
  let r := P.c - s
  { a := P.a - P.d + s * r
    b := s * r ^ 2 - P.d * r - P.a * P.f
    c := P.c
    d := 2 * s * r - P.d
    f := -s }

private def case1P {K : Type*} [Field K] (a b c d : K) : Thm1Params K :=
  { a := b + c - a - 1
    b := (a + 1) ^ 2 - c * (a + 1) + d
    c := -a
    d := c - 2 * a - 2
    f := -1 }

private def case2P {K : Type*} [Field K] (a b c d : K) : Thm1Params K :=
  { a := b + c
    b := (a + 2) ^ 2 - c * (a + 2) + d
    c := -(a + 2)
    d := c - 2 * a - 4
    f := -1 }

private lemma jacobi_general_step {K : Type*} [Field K]
    (a₀ b₀ c₀ d₀ e₀ f₀ : K) (ha₀ : a₀ ≠ 0) (F : K⟦X⟧)
    (hF0 : coeff 0 F = a₀)
    (hEq : (1 + C c₀ * X + C d₀ * X ^ 2) * F + X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2 =
      C a₀ + C b₀ * X) :
    let p := C a₀ * F⁻¹
    let G := jacobiNext a₀ F
    let s := b₀ / a₀
    let r := c₀ - s
    let P₁ : Thm1Params K :=
      { a := s * r - d₀ - a₀ * e₀
        b := s * r ^ 2 - d₀ * r - a₀ * f₀
        c := c₀
        d := 2 * s * r - d₀
        f := -s }
    coeff 0 p = 1 ∧
      (∀ k : ℕ, coeff (k + 2) p = -coeff k G) ∧
      F * p = C a₀ ∧
      IsThm1Series P₁ G := by
  intro p G s r P₁
  have hFp : F * p = C a₀ := by
    have hconst : PowerSeries.constantCoeff F ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
      exact ha₀
    calc
      F * p = (F * F⁻¹) * C a₀ := by simp only [p]; ring
      _ = 1 * C a₀ := by rw [PowerSeries.mul_inv_cancel F hconst]
      _ = C a₀ := one_mul _
  have hp0 : coeff 0 p = 1 := by
    have h0 := congr_arg (coeff 0) hFp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.range_one, Finset.sum_singleton, Nat.sub_zero, hF0] at h0
    simp only [PowerSeries.coeff_C, ↓reduceIte] at h0
    exact mul_left_cancel₀ ha₀ (by simpa using h0)
  have hpG : ∀ k : ℕ, coeff (k + 2) p = -coeff k G := by
    intro k
    simp [G, jacobiNext, p]
  have hs : b₀ = a₀ * s := (mul_div_cancel₀ b₀ ha₀).symm
  have hc₀ : c₀ = r + s := by simp [r]
  have hF1 : coeff 1 F + c₀ * a₀ = b₀ := by
    have h1 := congr_arg (coeff 1) hEq
    have hrhs : coeff 1 (C a₀ + C b₀ * X) = b₀ := by
      simp [PowerSeries.coeff_C]
    have hlhs :
        coeff 1 ((1 + C c₀ * X + C d₀ * X ^ 2) * F +
          X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2) = coeff 1 F + c₀ * a₀ := by
      have hexp :
          (1 + C c₀ * X + C d₀ * X ^ 2) * F + X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2 =
          F + C c₀ * (X * F) + C d₀ * (X ^ 2 * F) +
            X ^ 2 * ((C e₀ + C f₀ * X) * F ^ 2) := by
        ring
      rw [hexp]
      simp [coeff_X_sq_mul_one, hF0]
    rw [hlhs, hrhs] at h1
    exact h1
  have hp1 : coeff 1 p = r := by
    have h1 := congr_arg (coeff 1) hFp
    have hlhs : coeff 1 (F * p) = a₀ * coeff 1 p + coeff 1 F := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp [hF0, hp0]
    have hrhs : coeff 1 (C a₀) = 0 := by simp
    rw [hlhs, hrhs] at h1
    apply mul_left_cancel₀ ha₀
    calc
      a₀ * coeff 1 p = -coeff 1 F := eq_neg_of_add_eq_zero_left h1
      _ = c₀ * a₀ - b₀ := by linear_combination -hF1
      _ = a₀ * r := by
          rw [hs, hc₀]
          ring
  have hp_repr : p = 1 + C r * X - X ^ 2 * G := by
    ext m
    cases m with
    | zero => simp [hp0]
    | succ m =>
      cases m with
      | zero =>
        simp [hp1, coeff_X_sq_mul_one]
      | succ k =>
        have h1 : coeff (k + 2) (1 : K⟦X⟧) = 0 := by simp
        have hX : coeff (k + 2) (C r * X) = 0 := by simp
        rw [hpG k, map_sub, map_add, h1, hX, zero_add, zero_sub, coeff_X_sq_mul_succ_succ]
  have hmain :
      C a₀ ^ 2 * (X ^ 2 *
        ((1 + C P₁.c * X + C P₁.d * X ^ 2) * G +
          X ^ 2 * (-1 + C P₁.f * X) * G ^ 2 - (C P₁.a + C P₁.b * X))) = 0 := by
    have hzero :
        C a₀ * ((1 + C c₀ * X + C d₀ * X ^ 2) * F +
          X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2 - (C a₀ + C b₀ * X)) * p ^ 2 = 0 := by
      rw [sub_eq_zero.mpr hEq, mul_zero, zero_mul]
    have hp2 : C a₀ * F * p = C a₀ ^ 2 := by
      calc
        C a₀ * F * p = C a₀ * (F * p) := by ring
        _ = C a₀ * C a₀ := by rw [hFp]
        _ = C a₀ ^ 2 := by ring
    have hpoly :
        C a₀ * ((1 + C c₀ * X + C d₀ * X ^ 2) * F +
          X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2 - (C a₀ + C b₀ * X)) * p ^ 2 =
        C a₀ ^ 2 * ((1 + C c₀ * X + C d₀ * X ^ 2) * p +
          C a₀ * X ^ 2 * (C e₀ + C f₀ * X) - (1 + C s * X) * p ^ 2) := by
      have h1 : C a₀ * (C a₀ + C b₀ * X) = C a₀ ^ 2 * (1 + C s * X) := by
        rw [hs, map_mul]
        ring
      calc
        C a₀ * ((1 + C c₀ * X + C d₀ * X ^ 2) * F +
            X ^ 2 * (C e₀ + C f₀ * X) * F ^ 2 - (C a₀ + C b₀ * X)) * p ^ 2
          = (1 + C c₀ * X + C d₀ * X ^ 2) * (C a₀ * F * p) * p +
              C a₀ * X ^ 2 * (C e₀ + C f₀ * X) * (F * p) ^ 2 -
              C a₀ * (C a₀ + C b₀ * X) * p ^ 2 := by ring
        _ = (1 + C c₀ * X + C d₀ * X ^ 2) * C a₀ ^ 2 * p +
              C a₀ * X ^ 2 * (C e₀ + C f₀ * X) * C a₀ ^ 2 -
              C a₀ ^ 2 * (1 + C s * X) * p ^ 2 := by rw [hp2, hFp, h1]
        _ = C a₀ ^ 2 * ((1 + C c₀ * X + C d₀ * X ^ 2) * p +
              C a₀ * X ^ 2 * (C e₀ + C f₀ * X) - (1 + C s * X) * p ^ 2) := by ring
    have hfactor :
        (1 + C c₀ * X + C d₀ * X ^ 2) * p +
          C a₀ * X ^ 2 * (C e₀ + C f₀ * X) - (1 + C s * X) * p ^ 2 =
        X ^ 2 * ((1 + C P₁.c * X + C P₁.d * X ^ 2) * G +
          X ^ 2 * (-1 + C P₁.f * X) * G ^ 2 - (C P₁.a + C P₁.b * X)) := by
      rw [hp_repr]
      dsimp only [P₁]
      rw [hc₀]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
      ring
    rw [← hfactor, ← hpoly]
    exact hzero
  have hG_eq :
      (1 + C P₁.c * X + C P₁.d * X ^ 2) * G +
        X ^ 2 * (-1 + C P₁.f * X) * G ^ 2 = C P₁.a + C P₁.b * X := by
    apply sub_eq_zero.mp
    apply eq_of_X_sq_mul_eq
    rw [mul_zero]
    have h2 : C (a₀⁻¹ ^ 2) * (C a₀ ^ 2 *
        (X ^ 2 * ((1 + C P₁.c * X + C P₁.d * X ^ 2) * G +
          X ^ 2 * (-1 + C P₁.f * X) * G ^ 2 - (C P₁.a + C P₁.b * X)))) = 0 := by
      rw [hmain, mul_zero]
    have hinv : C (a₀⁻¹ ^ 2) * C a₀ ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ ha₀, one_pow, map_one]
    rw [← mul_assoc, hinv, one_mul] at h2
    exact h2
  refine ⟨hp0, hpG, hFp, ?_, hG_eq⟩
  have h0 := congr_arg (coeff 0) hG_eq
  simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
    coeff_X_mul_zero, coeff_X_sq_mul_zero] using h0

private lemma case1_jacobi_step {K : Type*} [Field K] (a b c d : K) :
    let Q : K⟦X⟧ := bellQ 0 a b c d
    let G₁ := jacobiNext 1 Q
    (∀ n : ℕ, hankelSeq (fun k => coeff k Q) (n + 1) =
      hankelSeq (fun k => coeff k G₁) n) ∧ IsThm1Series (case1P a b c d) G₁ := by
  intro Q G₁
  have hQeq : (1 + C (-a) * X + C (-c) * X ^ 2) * Q +
      X ^ 2 * (C (-b) + C (-d) * X) * Q ^ 2 = C 1 + C 1 * X := by
    dsimp only [Q]
    have h0 := bellQ_eq (0 : K) a b c d
    calc
      (1 + C (-a) * X + C (-c) * X ^ 2) * bellQ 0 a b c d +
          X ^ 2 * (C (-b) + C (-d) * X) * bellQ 0 a b c d ^ 2
        = (1 - C a * X - C c * X ^ 2) * bellQ 0 a b c d +
            (-C 0 * X - C b * X ^ 2 - C d * X ^ 3) * bellQ 0 a b c d ^ 2 := by
            simp only [map_zero, map_neg]
            ring
      _ = 1 + X := h0
      _ = C 1 + C 1 * X := by simp
  have hgen := jacobi_general_step (1 : K) 1 (-a) (-c) (-b) (-d) one_ne_zero Q
    (bellQ_coeff_zero 0 a b c d) hQeq
  rcases hgen with ⟨hp0, hpG, hQp, hG1⟩
  refine ⟨fun n => ?_, ?_⟩
  · simpa using hankel_jacobi_step Q (C 1 * Q⁻¹) G₁ 1 hp0 hpG hQp n
  · have hPeq :
        ({ a := (1 / 1 : K) * (-a - 1 / 1) - (-c) - 1 * (-b)
           b := (1 / 1 : K) * (-a - 1 / 1) ^ 2 - (-c) * (-a - 1 / 1) - 1 * (-d)
           c := -a
           d := 2 * (1 / 1 : K) * (-a - 1 / 1) - (-c)
           f := -(1 / 1 : K) } : Thm1Params K) = case1P a b c d := by
      dsimp only [case1P]
      rw [div_one]
      exact congr (congr (congr (congr (congr rfl (by ring)) (by ring)) rfl) (by ring)) rfl
    rw [← hPeq]
    exact hG1

private lemma case2_jacobi_step {K : Type*} [Field K] (a b c d : K) :
    let Q : K⟦X⟧ := bellQ 1 a b c d
    let G₂ := jacobiNext 1 Q
    (∀ n : ℕ, hankelSeq (fun k => coeff k Q) (n + 1) =
      hankelSeq (fun k => coeff k G₂) n) ∧ IsThm1Series (case2P a b c d) G₂ := by
  intro Q G₂
  let p : K⟦X⟧ := C 1 * Q⁻¹
  have hQ0 : coeff 0 Q = 1 := bellQ_coeff_zero 1 a b c d
  have hQp : Q * p = C (1 : K) := by
    have hconst : PowerSeries.constantCoeff Q ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ0]
      exact one_ne_zero
    simp only [p, map_one, one_mul, PowerSeries.mul_inv_cancel Q hconst]
  have hp0 : coeff 0 p = 1 := by
    have h0 := congr_arg (coeff 0) hQp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
    simpa [hQ0] using h0
  have hpG : ∀ k : ℕ, coeff (k + 2) p = -coeff k G₂ := fun k => by
    simp [G₂, jacobiNext, p]
  have hQeq := bellQ_eq (1 : K) a b c d
  have hQ1 : coeff 1 Q = a + 2 := by
    have h1 := congr_arg (coeff 1) hQeq
    have hexp :
        (1 - C a * X - C c * X ^ 2) * Q +
          (-C (1 : K) * X - C b * X ^ 2 - C d * X ^ 3) * Q ^ 2 =
        Q - C a * (X * Q) - C c * (X ^ 2 * Q) - X * Q ^ 2 -
          C b * (X ^ 2 * Q ^ 2) - C d * (X ^ 3 * Q ^ 2) := by
      simp only [map_one]
      ring
    rw [hexp] at h1
    have hQ20 : coeff 0 (Q ^ 2) = 1 := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [hQ0]
    simp only [map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_succ, coeff_X_sq_mul_one,
      coeff_X_cube_mul_one, hQ0, hQ20, mul_one, map_add, PowerSeries.coeff_one,
      PowerSeries.coeff_X, Nat.one_ne_zero, ↓reduceIte, zero_add] at h1
    linear_combination h1
  have hp1 : coeff 1 p = -(a + 2) := by
    have h1 := congr_arg (coeff 1) hQp
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.sub_zero, Nat.sub_self, hQ0, one_mul, hp0, mul_one, hQ1,
      PowerSeries.coeff_C, Nat.one_ne_zero, ↓reduceIte] at h1
    linear_combination h1
  have hp_repr : p = 1 - C (a + 2) * X - X ^ 2 * G₂ := by
    ext m
    cases m with
    | zero => simp [hp0]
    | succ m =>
      cases m with
      | zero =>
        simp [hp1, coeff_X_sq_mul_one]
      | succ k =>
        have h1 : coeff (k + 2) (1 : K⟦X⟧) = 0 := by simp
        have hX : coeff (k + 2) (C (a + 2) * X) = 0 := by simp
        rw [hpG k, map_sub, map_sub, h1, hX, sub_zero, zero_sub, coeff_X_sq_mul_succ_succ]
  have hG2_eq :
      (1 + C (case2P a b c d).c * X + C (case2P a b c d).d * X ^ 2) * G₂ +
        X ^ 2 * (-1 + C (case2P a b c d).f * X) * G₂ ^ 2 =
      C (case2P a b c d).a + C (case2P a b c d).b * X := by
    have hQp1 : Q * p = 1 := by simpa using hQp
    have hzero :
        ((1 - C a * X - C c * X ^ 2) * Q +
          (-C (1 : K) * X - C b * X ^ 2 - C d * X ^ 3) * Q ^ 2 - (1 + X)) * p ^ 2 = 0 := by
      rw [sub_eq_zero.mpr hQeq, zero_mul]
    have hpoly :
        ((1 - C a * X - C c * X ^ 2) * Q +
          (-C (1 : K) * X - C b * X ^ 2 - C d * X ^ 3) * Q ^ 2 - (1 + X)) * p ^ 2 =
        (1 - C a * X - C c * X ^ 2) * p +
          (-X - C b * X ^ 2 - C d * X ^ 3) - (1 + X) * p ^ 2 := by
      calc
        ((1 - C a * X - C c * X ^ 2) * Q +
            (-C (1 : K) * X - C b * X ^ 2 - C d * X ^ 3) * Q ^ 2 - (1 + X)) * p ^ 2
          = (1 - C a * X - C c * X ^ 2) * (Q * p) * p +
              (-X - C b * X ^ 2 - C d * X ^ 3) * (Q * p) ^ 2 - (1 + X) * p ^ 2 := by
              simp only [map_one]
              ring
        _ = (1 - C a * X - C c * X ^ 2) * p +
              (-X - C b * X ^ 2 - C d * X ^ 3) - (1 + X) * p ^ 2 := by
              rw [hQp1]
              ring
    have hfactor :
        (1 - C a * X - C c * X ^ 2) * p +
          (-X - C b * X ^ 2 - C d * X ^ 3) - (1 + X) * p ^ 2 =
        X ^ 2 * ((1 + C (case2P a b c d).c * X + C (case2P a b c d).d * X ^ 2) * G₂ +
          X ^ 2 * (-1 + C (case2P a b c d).f * X) * G₂ ^ 2 -
          (C (case2P a b c d).a + C (case2P a b c d).b * X)) := by
      rw [hp_repr]
      dsimp only [case2P]
      simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
      ring
    rw [hpoly, hfactor] at hzero
    apply sub_eq_zero.mp
    apply eq_of_X_sq_mul_eq
    rw [mul_zero]
    exact hzero
  refine ⟨fun n => ?_, ?_, hG2_eq⟩
  · simpa using hankel_jacobi_step Q p G₂ 1 hp0 hpG hQp n
  · have h0 := congr_arg (coeff 0) hG2_eq
    simpa [PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      coeff_X_mul_zero, coeff_X_sq_mul_zero] using h0

/-! ### Section 4: Wang-Zhang Iteration and Bounded Somos-4 Identity -/

private def paramSeq {K : Type*} [Field K] (P : Thm1Params K) : ℕ → Thm1Params K
  | 0 => P
  | n + 1 => stepParams (paramSeq P n)

private lemma isThm1_step {K : Type*} [Field K] {P : Thm1Params K} {G : K⟦X⟧}
    (ha : P.a ≠ 0) (hG : IsThm1Series P G) :
    coeff 0 (C P.a * G⁻¹) = 1 ∧
      (∀ k : ℕ, coeff (k + 2) (C P.a * G⁻¹) = -coeff k (jacobiNext P.a G)) ∧
      G * (C P.a * G⁻¹) = C P.a ∧
      IsThm1Series (stepParams P) (jacobiNext P.a G) := by
  have hgen := jacobi_general_step P.a P.b P.c P.d (-1) P.f ha G hG.1 (by
    simpa using hG.2)
  rcases hgen with ⟨hp0, hpG, hGp, hstep⟩
  refine ⟨hp0, hpG, hGp, ?_⟩
  have hPeq :
      ({ a := (P.b / P.a) * (P.c - P.b / P.a) - P.d - P.a * (-1)
         b := (P.b / P.a) * (P.c - P.b / P.a) ^ 2 - P.d * (P.c - P.b / P.a) - P.a * P.f
         c := P.c
         d := 2 * (P.b / P.a) * (P.c - P.b / P.a) - P.d
         f := -(P.b / P.a) } : Thm1Params K) = stepParams P := by
    dsimp only [stepParams]
    exact congr (congr (congr (congr (congr rfl (by ring)) rfl) rfl) rfl) rfl
  rw [← hPeq]
  exact hstep

private lemma paramSeq_shift {K : Type*} [Field K] (P : Thm1Params K) (k : ℕ) :
    paramSeq (stepParams P) k = paramSeq P (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [paramSeq, ih]

private lemma hankel_series_step_prod {K : Type*} [Field K] :
    ∀ (n : ℕ) (P : Thm1Params K) (G : K⟦X⟧),
      IsThm1Series P G → (∀ k < n, (paramSeq P k).a ≠ 0) →
      hankelSeq (fun m => coeff m G) (n + 1) =
        (∏ k ∈ Finset.range (n + 1), (paramSeq P k).a) *
          hankelSeq (fun m => coeff m G) n
  | 0, P, G, hG, _ => by
    have h1 : hankelSeq (fun m => coeff m G) 1 = P.a := by
      rw [hankelSeq_one]
      exact hG.1
    have h0 : hankelSeq (fun m => coeff m G) 0 = 1 := hankelSeq_zero _
    rw [h1, h0, Finset.range_one, Finset.prod_singleton, mul_one]
    rfl
  | n + 1, P, G, hG, hnz => by
    have ha0 : P.a ≠ 0 := hnz 0 (by omega)
    have hstep := isThm1_step ha0 hG
    rcases hstep with ⟨hp0, hpG, hGp, hG1⟩
    have hjac_n : hankelSeq (fun m => coeff m G) (n + 1) =
        P.a ^ (n + 1) * hankelSeq (fun m => coeff m (jacobiNext P.a G)) n :=
      hankel_jacobi_step G (C P.a * G⁻¹) (jacobiNext P.a G) P.a hp0 hpG hGp n
    have hjac_n1 : hankelSeq (fun m => coeff m G) (n + 2) =
        P.a ^ (n + 2) * hankelSeq (fun m => coeff m (jacobiNext P.a G)) (n + 1) :=
      hankel_jacobi_step G (C P.a * G⁻¹) (jacobiNext P.a G) P.a hp0 hpG hGp (n + 1)
    have hnz1 : ∀ k < n, (paramSeq (stepParams P) k).a ≠ 0 := fun k hk => by
      rw [paramSeq_shift]
      exact hnz (k + 1) (by omega)
    have ih := hankel_series_step_prod n (stepParams P) (jacobiNext P.a G) hG1 hnz1
    have hprod : ∏ k ∈ Finset.range (n + 2), (paramSeq P k).a =
        P.a * ∏ k ∈ Finset.range (n + 1), (paramSeq (stepParams P) k).a := by
      rw [Finset.prod_range_succ']
      simp only [paramSeq, paramSeq_shift, mul_comm]
    rw [hjac_n1, ih, hprod, hjac_n]
    ring

private lemma paramSeq_c {K : Type*} [Field K] (P : Thm1Params K) (n : ℕ) :
    (paramSeq P n).c = P.c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [paramSeq, stepParams] using ih

private lemma wz_bounded_identity {K : Type*} [Field K] [CharZero K]
    (P : Thm1Params K) :
    let a : ℕ → K := fun k => (paramSeq P k).a
    let f : ℕ → K := fun k => (paramSeq P k).f
    let C : K := a 0 * (f 0 + P.c + f 1)
    let K_const : K := 2 * a 1 * a 0 + C * (P.c + 2 * f 1)
    let u1 : K := K_const * (a 1 * a 0) - (a 1 * a 0) ^ 2 - C ^ 2 * (a 1 + a 0)
    (∀ n : ℕ, (∀ k ≤ n, a k ≠ 0) →
      a n * (f n + P.c + f (n + 1)) = C ∧
      2 * a (n + 1) * a n + C * (P.c + 2 * f (n + 1)) = K_const) ∧
    (∀ n ≥ 1, (∀ k ≤ n, a k ≠ 0) →
      a (n + 1) * a n ^ 2 * a (n - 1) = C ^ 2 * a n + u1) := by
  intro a f C K_const u1
  have hf_succ : ∀ m : ℕ, f (m + 1) = -(paramSeq P m).b / a m := fun m => by
    simp [f, a, paramSeq, stepParams, neg_div]
  have hd_rel : ∀ m : ℕ,
      (paramSeq P m).d = a m - a (m + 1) - f (m + 1) * (P.c + f (m + 1)) ∧
      (paramSeq P (m + 1)).d = a (m + 1) - a m - f (m + 1) * (P.c + f (m + 1)) := by
    intro m
    have hc : (paramSeq P m).c = P.c := paramSeq_c P m
    change (paramSeq P m).d =
        (paramSeq P m).a - (stepParams (paramSeq P m)).a -
          (stepParams (paramSeq P m)).f * (P.c + (stepParams (paramSeq P m)).f) ∧
      (stepParams (paramSeq P m)).d =
        (stepParams (paramSeq P m)).a - (paramSeq P m).a -
          (stepParams (paramSeq P m)).f * (P.c + (stepParams (paramSeq P m)).f)
    simp only [stepParams]
    rw [hc]
    constructor <;> ring
  have hC_inv : ∀ n : ℕ, (∀ k ≤ n, a k ≠ 0) →
      a n * (f n + P.c + f (n + 1)) = C := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hnz
      have ihm := ih fun k hk => hnz k (Nat.le_succ_of_le hk)
      have hm1 : a (m + 1) ≠ 0 := hnz (m + 1) (le_refl _)
      have hb_next : (paramSeq P (m + 1)).b =
          -f (m + 1) * (P.c + f (m + 1)) ^ 2 - (paramSeq P m).d * (P.c + f (m + 1)) -
            a m * f m := by
        have hc : (paramSeq P m).c = P.c := paramSeq_c P m
        simp only [f, a, paramSeq, stepParams]
        rw [hc]
        ring
      have hf2 : f (m + 2) = -(paramSeq P (m + 1)).b / a (m + 1) := hf_succ (m + 1)
      have hd0 := (hd_rel m).1
      rw [← ihm, hf2, hb_next, hd0]
      field_simp [hm1]
      ring
  have hCK : ∀ n : ℕ, (∀ k ≤ n, a k ≠ 0) →
      a n * (f n + P.c + f (n + 1)) = C ∧
      2 * a (n + 1) * a n + C * (P.c + 2 * f (n + 1)) = K_const := by
    intro n
    induction n with
    | zero =>
      intro hnz
      exact ⟨hC_inv 0 hnz, rfl⟩
    | succ m ih =>
      intro hnz
      have hC_succ := hC_inv (m + 1) hnz
      have ihm := (ih fun k hk => hnz k (Nat.le_succ_of_le hk)).2
      refine ⟨hC_succ, ?_⟩
      have hd1 := (hd_rel m).2
      have hd2 := (hd_rel (m + 1)).1
      simp only [Nat.add_assoc] at hC_succ hd2
      have hdiff : a (m + 2) - a m =
          f (m + 1) * (P.c + f (m + 1)) - f (m + 2) * (P.c + f (m + 2)) := by
        linear_combination hd2 - hd1
      have hk_diff :
          (2 * a (m + 2) * a (m + 1) + C * (P.c + 2 * f (m + 2))) -
            (2 * a (m + 1) * a m + C * (P.c + 2 * f (m + 1))) = 0 := by
        calc
          (2 * a (m + 2) * a (m + 1) + C * (P.c + 2 * f (m + 2))) -
              (2 * a (m + 1) * a m + C * (P.c + 2 * f (m + 1)))
            = 2 * a (m + 1) * (a (m + 2) - a m) + 2 * C * (f (m + 2) - f (m + 1)) := by ring
          _ = 2 * a (m + 1) *
                (f (m + 1) * (P.c + f (m + 1)) - f (m + 2) * (P.c + f (m + 2))) +
                2 * (a (m + 1) * (f (m + 1) + P.c + f (m + 2))) * (f (m + 2) - f (m + 1)) := by
              rw [hdiff, hC_succ]
          _ = 0 := by ring
      linear_combination hk_diff + ihm
  refine ⟨hCK, ?_⟩
  let S : ℕ → K := fun m => a (m + 1) * a m
  let u : ℕ → K := fun m => S m * S (m - 1) - C ^ 2 * a m
  have heqan : ∀ m ≥ 1, (∀ k ≤ m, a k ≠ 0) →
      a m * (S m + S (m - 1)) = K_const * a m - C ^ 2 := by
    intro m hm hnz
    rcases Nat.exists_eq_add_of_le' hm with ⟨j, rfl⟩
    have hmC := (hCK (j + 1) hnz).1
    have hK0 := (hCK j fun k hk => hnz k (Nat.le_succ_of_le hk)).2
    have hK1 := (hCK (j + 1) hnz).2
    have h2sum :
        2 * a (j + 1) * (S (j + 1) + S j) = 2 * (K_const * a (j + 1) - C ^ 2) := by
      have hid : 2 * C * (a (j + 1) * (P.c + f (j + 1) + f (j + 2))) = 2 * C ^ 2 := by
        have : P.c + f (j + 1) + f (j + 2) = f (j + 1) + P.c + f (j + 2) := by ring
        rw [this, hmC]
        ring
      have hKsum := congr_arg (fun z => a (j + 1) * z) (congr_arg₂ (· + ·) hK1 hK0)
      change a (j + 1) * ((2 * a (j + 2) * a (j + 1) + C * (P.c + 2 * f (j + 2))) +
          (2 * a (j + 1) * a j + C * (P.c + 2 * f (j + 1)))) =
        a (j + 1) * (K_const + K_const) at hKsum
      dsimp only [S]
      linear_combination hKsum - hid
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    exact mul_left_cancel₀ h2ne (by simpa [mul_assoc] using h2sum)
  have hu_step : ∀ m ≥ 1, (∀ k ≤ m, a k ≠ 0) →
      u m = K_const * S (m - 1) - S (m - 1) ^ 2 - C ^ 2 * (a m + a (m - 1)) := by
    intro m hm hnz
    have hq := heqan m hm hnz
    have hS : S (m - 1) = a m * a (m - 1) := by
      rcases Nat.exists_eq_add_of_le' hm with ⟨j, rfl⟩
      simp [S]
    dsimp only [u]
    linear_combination (a (m - 1)) * hq + (S m + S (m - 1) - K_const) * hS
  have hu_const : ∀ n ≥ 1, (∀ k ≤ n, a k ≠ 0) → u n = u1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ j ih =>
      intro hnz
      cases j with
      | zero =>
        simpa [u, S, u1] using hu_step 1 le_rfl hnz
      | succ k =>
        have ihk := ih (by omega) fun m hm => hnz m (Nat.le_succ_of_le hm)
        have hu_next : u (k + 2) = u (k + 1) := by
          have h1 := hu_step (k + 1) (by omega) fun m hm => hnz m (Nat.le_succ_of_le hm)
          have h2 := hu_step (k + 2) (by omega) hnz
          have hq := heqan (k + 1) (by omega) fun m hm => hnz m (Nat.le_succ_of_le hm)
          have hSk : S (k + 1) - S k = a (k + 1) * (a (k + 2) - a k) := by
            dsimp only [S]
            ring
          simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel] at h1 h2 hq
          have hsub : u (k + 2) - u (k + 1) = 0 := by
            rw [h2, h1]
            linear_combination (K_const - S (k + 1) - S k) * hSk - (a (k + 2) - a k) * hq
          exact eq_of_sub_eq_zero hsub
        rw [hu_next, ihk]
  intro n hn hnz
  have hrec := hu_const n hn hnz
  have hprod : S n * S (n - 1) = a (n + 1) * a n ^ 2 * a (n - 1) := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨j, rfl⟩
    simp only [Nat.add_sub_cancel]
    dsimp only [S]
    ring
  dsimp only [u] at hrec
  rw [hprod] at hrec
  linear_combination hrec

private lemma hankel_thm1_somos4 {K : Type*} [Field K] [CharZero K]
    (P : Thm1Params K) (G : K⟦X⟧) (hG : IsThm1Series P G)
    (hnz : ∀ k : ℕ, (paramSeq P k).a ≠ 0) :
    let a : ℕ → K := fun k => (paramSeq P k).a
    let f : ℕ → K := fun k => (paramSeq P k).f
    let C : K := a 0 * (f 0 + P.c + f 1)
    let K_const : K := 2 * a 1 * a 0 + C * (P.c + 2 * f 1)
    let u1 : K := K_const * (a 1 * a 0) - (a 1 * a 0) ^ 2 - C ^ 2 * (a 1 + a 0)
    ∀ (Q : K⟦X⟧),
      (∀ m : ℕ, hankelSeq (fun k => coeff k Q) (m + 1) =
        hankelSeq (fun k => coeff k G) m) →
      hankelSeq (fun k => coeff k Q) 0 = 1 →
      IsSomos4 (C ^ 2) u1 (hankelSeq (fun k => coeff k Q)) := by
  intro a f C K_const u1 Q hQG hQ0
  let s : ℕ → K := hankelSeq (fun k => coeff k Q)
  let H : ℕ → K := hankelSeq (fun k => coeff k G)
  let prodP : ℕ → K := fun m => ∏ k ∈ Finset.range m, a k
  have hH_step : ∀ m : ℕ, H (m + 1) = prodP (m + 1) * H m := fun m =>
    hankel_series_step_prod m P G hG fun k _ => hnz k
  have hH0 : H 0 = 1 := hankelSeq_zero _
  have hwz := (wz_bounded_identity P).2
  intro n hn
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  cases m with
  | zero =>
    change s 4 * s 0 = C ^ 2 * s 3 * s 1 + u1 * s 2 ^ 2
    dsimp only [s]
    rw [hQ0, hQG 3, hQG 2, hQG 0, hQG 1]
    change H 3 * 1 = C ^ 2 * H 2 * H 0 + u1 * H 1 ^ 2
    have hH1 : H 1 = a 0 := by rw [hH_step 0, hH0]; simp [prodP]
    have hH2 : H 2 = a 0 * a 1 * a 0 := by
      rw [hH_step 1, hH1]
      simp [prodP, Finset.prod_range_succ]
    have hH3 : H 3 = a 0 * a 1 * a 2 * (a 0 * a 1 * a 0) := by
      rw [hH_step 2, hH2]
      simp [prodP, Finset.prod_range_succ]
    have h1 := hwz 1 le_rfl fun k _ => hnz k
    simp only [Nat.sub_self] at h1
    rw [hH3, hH2, hH1, hH0]
    linear_combination a 0 ^ 2 * h1
  | succ k =>
    change s (k + 5) * s (k + 1) = C ^ 2 * s (k + 4) * s (k + 2) + u1 * s (k + 3) ^ 2
    dsimp only [s]
    rw [hQG (k + 4), hQG k, hQG (k + 3), hQG (k + 1), hQG (k + 2)]
    change H (k + 4) * H k = C ^ 2 * H (k + 3) * H (k + 1) + u1 * H (k + 2) ^ 2
    have hp1 : prodP (k + 2) = prodP (k + 1) * a (k + 1) := Finset.prod_range_succ a (k + 1)
    have hp2 : prodP (k + 3) = prodP (k + 2) * a (k + 2) := Finset.prod_range_succ a (k + 2)
    have hp3 : prodP (k + 4) = prodP (k + 3) * a (k + 3) := Finset.prod_range_succ a (k + 3)
    have hHk1 : H (k + 1) = prodP (k + 1) * H k := hH_step k
    have hHk2 : H (k + 2) = prodP (k + 2) * H (k + 1) := hH_step (k + 1)
    have hHk3 : H (k + 3) = prodP (k + 3) * H (k + 2) := hH_step (k + 2)
    have hHk4 : H (k + 4) = prodP (k + 4) * H (k + 3) := hH_step (k + 3)
    have h_rel1 : H (k + 4) * H k =
        (a (k + 3) * a (k + 2) ^ 2 * a (k + 1)) * H (k + 2) ^ 2 := by
      calc
        H (k + 4) * H k = (prodP (k + 4) * (prodP (k + 3) * H (k + 2))) * H k := by
            rw [hHk4, hHk3]
        _ = (prodP (k + 2) * a (k + 2) * a (k + 3)) *
              ((prodP (k + 2) * a (k + 2)) * H (k + 2)) * H k := by rw [hp3, hp2]
        _ = a (k + 3) * a (k + 2) ^ 2 * (prodP (k + 2) * (prodP (k + 1) * a (k + 1)) * H k) *
              H (k + 2) := by rw [hp1]; ring
        _ = (a (k + 3) * a (k + 2) ^ 2 * a (k + 1)) * (prodP (k + 2) * H (k + 1)) *
              H (k + 2) := by rw [hHk1]; ring
        _ = (a (k + 3) * a (k + 2) ^ 2 * a (k + 1)) * H (k + 2) ^ 2 := by rw [← hHk2]; ring
    have h_rel2 : H (k + 3) * H (k + 1) = a (k + 2) * H (k + 2) ^ 2 := by
      calc
        H (k + 3) * H (k + 1) = (prodP (k + 3) * H (k + 2)) * H (k + 1) := by rw [hHk3]
        _ = a (k + 2) * (prodP (k + 2) * H (k + 1)) * H (k + 2) := by rw [hp2]; ring
        _ = a (k + 2) * H (k + 2) ^ 2 := by rw [← hHk2]; ring
    have hk2 := hwz (k + 2) (by omega) fun i _ => hnz i
    simp only [show k + 2 + 1 = k + 3 by omega, show k + 2 - 1 = k + 1 by omega] at hk2
    rw [h_rel1, mul_assoc (C ^ 2), h_rel2]
    linear_combination H (k + 2) ^ 2 * hk2

/-! ### Section 5: Positivity Bootstrap over ℚ and Specialization Lift -/

private lemma rat_pos_of_params (P : Thm1Params ℚ)
    (ha0 : 0 < P.a)
    (ha1 : 0 < (stepParams P).a)
    (hC : 0 < (P.a * (P.f + P.c + (stepParams P).f)) ^ 2)
    (hu1 : 0 < (2 * (stepParams P).a * P.a +
      (P.a * (P.f + P.c + (stepParams P).f)) *
        (P.c + 2 * (stepParams P).f)) * ((stepParams P).a * P.a) -
      ((stepParams P).a * P.a) ^ 2 -
      (P.a * (P.f + P.c + (stepParams P).f)) ^ 2 * ((stepParams P).a + P.a)) :
    ∀ n : ℕ, 0 < (paramSeq P n).a := by
  have hpos : ∀ n : ℕ, ∀ k ≤ n, 0 < (paramSeq P k).a := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      exact ha0
    | succ m ih =>
      intro k hk
      cases Nat.eq_or_lt_of_le hk with
      | inr hlt => exact ih k (Nat.lt_succ_iff.mp hlt)
      | inl heq =>
        subst heq
        cases m with
        | zero => exact ha1
        | succ j =>
          have hnz : ∀ i ≤ j + 1, (paramSeq P i).a ≠ 0 := fun i hi =>
            ne_of_gt (ih i hi)
          have hrel := (wz_bounded_identity P).2 (j + 1) (by omega) hnz
          simp only [Nat.add_sub_cancel] at hrel
          have hj1 : 0 < (paramSeq P (j + 1)).a := ih (j + 1) (le_refl _)
          have hj0 : 0 < (paramSeq P j).a := ih j (Nat.le_succ j)
          have hrhs : 0 <
              ((paramSeq P 0).a * ((paramSeq P 0).f + P.c + (paramSeq P 1).f)) ^ 2 *
                (paramSeq P (j + 1)).a +
              ((2 * (paramSeq P 1).a * (paramSeq P 0).a +
                ((paramSeq P 0).a * ((paramSeq P 0).f + P.c + (paramSeq P 1).f)) *
                  (P.c + 2 * (paramSeq P 1).f)) * ((paramSeq P 1).a * (paramSeq P 0).a) -
                ((paramSeq P 1).a * (paramSeq P 0).a) ^ 2 -
                ((paramSeq P 0).a * ((paramSeq P 0).f + P.c + (paramSeq P 1).f)) ^ 2 *
                  ((paramSeq P 1).a + (paramSeq P 0).a)) := by
            change 0 <
              (P.a * (P.f + P.c + (stepParams P).f)) ^ 2 * (paramSeq P (j + 1)).a +
              ((2 * (stepParams P).a * P.a +
                (P.a * (P.f + P.c + (stepParams P).f)) *
                  (P.c + 2 * (stepParams P).f)) * ((stepParams P).a * P.a) -
                ((stepParams P).a * P.a) ^ 2 -
                (P.a * (P.f + P.c + (stepParams P).f)) ^ 2 * ((stepParams P).a + P.a))
            exact add_pos (mul_pos hC hj1) hu1
          rw [← hrel] at hrhs
          have hden : 0 < (paramSeq P (j + 1)).a ^ 2 * (paramSeq P j).a :=
            mul_pos (sq_pos_of_pos hj1) hj0
          rw [mul_assoc] at hrhs
          exact pos_of_mul_pos_left hrhs (le_of_lt hden)
  intro n
  exact hpos n n (le_refl n)

private lemma rat_witness1_hankel_pos :
    ∀ n : ℕ, 0 < hankelSeq (bellCoeff (0 : ℚ) (-3) 1 (-1) 1) n := by
  let Q := bellQ (0 : ℚ) (-3) 1 (-1) 1
  let G₁ := jacobiNext 1 Q
  let P₁ := case1P (-3 : ℚ) 1 (-1) 1
  have hc1 := case1_jacobi_step (-3 : ℚ) 1 (-1) 1
  rcases hc1 with ⟨hQG, hG1⟩
  have ha_pos : ∀ k : ℕ, 0 < (paramSeq P₁ k).a :=
    rat_pos_of_params P₁
      (by dsimp only [P₁, case1P]; norm_num)
      (by dsimp only [P₁, case1P, stepParams]; norm_num)
      (by dsimp only [P₁, case1P, stepParams]; norm_num)
      (by dsimp only [P₁, case1P, stepParams]; norm_num)
  have hH_pos : ∀ m : ℕ, 0 < hankelSeq (fun k => coeff k G₁) m := by
    intro m
    induction m with
    | zero =>
      rw [hankelSeq_zero]
      exact zero_lt_one
    | succ m ih =>
      rw [hankel_series_step_prod m P₁ G₁ hG1 fun k _ => ne_of_gt (ha_pos k)]
      exact mul_pos (Finset.prod_pos fun k _ => ha_pos k) ih
  intro n
  cases n with
  | zero =>
    rw [hankelSeq_zero]
    exact zero_lt_one
  | succ m =>
    have hcoeff : bellCoeff (0 : ℚ) (-3) 1 (-1) 1 = fun k => coeff k Q := by
      ext k
      simp [Q, bellQ]
    rw [hcoeff, hQG m]
    exact hH_pos m

private lemma rat_witness2_hankel_pos :
    ∀ n : ℕ, 0 < hankelSeq (bellCoeff (1 : ℚ) (-3) 3 (-1) 1) n := by
  let Q := bellQ (1 : ℚ) (-3) 3 (-1) 1
  let G₂ := jacobiNext 1 Q
  let P₂ := case2P (-3 : ℚ) 3 (-1) 1
  have hc2 := case2_jacobi_step (-3 : ℚ) 3 (-1) 1
  rcases hc2 with ⟨hQG, hG2⟩
  have ha_pos : ∀ k : ℕ, 0 < (paramSeq P₂ k).a :=
    rat_pos_of_params P₂
      (by dsimp only [P₂, case2P]; norm_num)
      (by dsimp only [P₂, case2P, stepParams]; norm_num)
      (by dsimp only [P₂, case2P, stepParams]; norm_num)
      (by dsimp only [P₂, case2P, stepParams]; norm_num)
  have hH_pos : ∀ m : ℕ, 0 < hankelSeq (fun k => coeff k G₂) m := by
    intro m
    induction m with
    | zero =>
      rw [hankelSeq_zero]
      exact zero_lt_one
    | succ m ih =>
      rw [hankel_series_step_prod m P₂ G₂ hG2 fun k _ => ne_of_gt (ha_pos k)]
      exact mul_pos (Finset.prod_pos fun k _ => ha_pos k) ih
  intro n
  cases n with
  | zero =>
    rw [hankelSeq_zero]
    exact zero_lt_one
  | succ m =>
    have hcoeff : bellCoeff (1 : ℚ) (-3) 3 (-1) 1 = fun k => coeff k Q := by
      ext k
      simp [Q, bellQ]
    rw [hcoeff, hQG m]
    exact hH_pos m

private lemma hankelSeq_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q : ℕ → R) (n : ℕ) :
    φ (hankelSeq q n) = hankelSeq (fun k => φ (q k)) n := by
  unfold hankelSeq
  let M : Matrix (Fin n) (Fin n) R := fun i j => q (i + j)
  exact RingHom.map_det φ M

private lemma isSomos4_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {α β : R} {s : ℕ → R} (hs : IsSomos4 α β s) :
    IsSomos4 (φ α) (φ β) (fun n => φ (s n)) := by
  intro n hn
  have h := hs n hn
  simpa only [map_mul, map_add, map_pow] using congr_arg φ h

private lemma isSomos4_of_injective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hinj : Function.Injective φ) {α β : R} {s : ℕ → R}
    (hs : IsSomos4 (φ α) (φ β) (fun n => φ (s n))) :
    IsSomos4 α β s := by
  intro n hn
  apply hinj
  simpa only [map_mul, map_add, map_pow] using hs n hn

private lemma poly_conj_somos4 (r0_int : ℤ) (pt : Fin 4 → ℚ)
    (hpt : ∀ n : ℕ,
      hankelSeq (bellCoeff (r0_int : ℚ) (pt 0) (pt 1) (pt 2) (pt 3)) n ≠ 0) :
    let R := MvPolynomial (Fin 4) ℤ
    let K := FractionRing R
    let a : K := algebraMap R K (MvPolynomial.X 0)
    let b : K := algebraMap R K (MvPolynomial.X 1)
    let c : K := algebraMap R K (MvPolynomial.X 2)
    let d : K := algebraMap R K (MvPolynomial.X 3)
    (∀ m : ℕ, hankelSeq (fun k => coeff k (bellQ (r0_int : K) a b c d)) m ≠ 0) := by
  intro R K a b c d m
  let evRat : R →+* ℚ := MvPolynomial.eval₂Hom (Int.castRingHom ℚ) pt
  have heval_bell : ∀ k : ℕ,
      evRat (bellCoeff (r0_int : R) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) k) =
      bellCoeff (r0_int : ℚ) (pt 0) (pt 1) (pt 2) (pt 3) k := by
    intro k
    rw [bellCoeff_map]
    dsimp only [evRat]
    simp only [map_intCast]
    erw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X']
  have hpoly_ne :
      hankelSeq (bellCoeff (r0_int : R) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) m ≠ 0 := by
    intro hz
    have hmap := congr_arg evRat hz
    rw [hankelSeq_map, map_zero] at hmap
    have heq : (fun k => evRat (bellCoeff (r0_int : R) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) k)) =
        bellCoeff (r0_int : ℚ) (pt 0) (pt 1) (pt 2) (pt 3) := funext heval_bell
    rw [heq] at hmap
    exact hpt m hmap
  have hK_ne :
      algebraMap R K (hankelSeq (bellCoeff (r0_int : R) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) m) ≠ 0 := by
    intro hz
    exact hpoly_ne ((IsFractionRing.injective R K) (by simpa using hz))
  have halg_bell : (fun k => coeff k (bellQ (r0_int : K) a b c d)) =
      fun k => algebraMap R K (bellCoeff (r0_int : R) (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3) k) := by
    ext k
    simp only [bellQ, PowerSeries.coeff_mk]
    rw [bellCoeff_map]
    simp [a, b, c, d]
  rw [halg_bell, ← hankelSeq_map]
  exact hK_ne

private lemma conj1_invariants {K : Type*} [Field K] (a b c d : K)
    (haP0 : (case1P a b c d).a ≠ 0) :
    let P₁ := case1P a b c d
    (P₁.a * (P₁.f + P₁.c + (stepParams P₁).f)) ^ 2 = conj1Alpha a b d ∧
    (2 * (stepParams P₁).a * P₁.a +
      (P₁.a * (P₁.f + P₁.c + (stepParams P₁).f)) *
        (P₁.c + 2 * (stepParams P₁).f)) * ((stepParams P₁).a * P₁.a) -
      ((stepParams P₁).a * P₁.a) ^ 2 -
      (P₁.a * (P₁.f + P₁.c + (stepParams P₁).f)) ^ 2 *
        ((stepParams P₁).a + P₁.a) = conj1Beta a b c d := by
  dsimp only [case1P] at haP0
  dsimp only [case1P, stepParams, conj1Alpha, conj1Beta]
  constructor
  · field_simp [haP0]; ring
  · field_simp [haP0]; ring

private lemma conj2_invariants {K : Type*} [Field K] (a b c d : K)
    (haP0 : (case2P a b c d).a ≠ 0) :
    let P₂ := case2P a b c d
    (P₂.a * (P₂.f + P₂.c + (stepParams P₂).f)) ^ 2 = conj2Alpha a b c d ∧
    (2 * (stepParams P₂).a * P₂.a +
      (P₂.a * (P₂.f + P₂.c + (stepParams P₂).f)) *
        (P₂.c + 2 * (stepParams P₂).f)) * ((stepParams P₂).a * P₂.a) -
      ((stepParams P₂).a * P₂.a) ^ 2 -
      (P₂.a * (P₂.f + P₂.c + (stepParams P₂).f)) ^ 2 *
        ((stepParams P₂).a + P₂.a) = conj2Beta a b c d := by
  dsimp only [case2P] at haP0
  dsimp only [case2P, stepParams, conj2Alpha, conj2Beta]
  constructor
  · field_simp [haP0]; ring
  · field_simp [haP0]; ring

private lemma universal_conj1 :
    let R := MvPolynomial (Fin 4) ℤ
    let a := MvPolynomial.X (R := ℤ) (0 : Fin 4)
    let b := MvPolynomial.X (R := ℤ) (1 : Fin 4)
    let c := MvPolynomial.X (R := ℤ) (2 : Fin 4)
    let d := MvPolynomial.X (R := ℤ) (3 : Fin 4)
    IsSomos4 (conj1Alpha a b d) (conj1Beta a b c d)
      (hankelSeq (bellCoeff (0 : R) a b c d)) := by
  intro R a b c d
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  let aK := φ a
  let bK := φ b
  let cK := φ c
  let dK := φ d
  have hQ_ne := poly_conj_somos4 0 ![-3, 1, -1, 1] fun n => by
    have hp := rat_witness1_hankel_pos n
    exact ne_of_gt (by simpa using hp)
  have hc1 := case1_jacobi_step aK bK cK dK
  rcases hc1 with ⟨hQG, hG1⟩
  let P₁ := case1P aK bK cK dK
  let G₁ := jacobiNext 1 (bellQ 0 aK bK cK dK)
  have hnz : ∀ n : ℕ, (paramSeq P₁ n).a ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hprod := hankel_series_step_prod n P₁ G₁ hG1 ih
      have hne_lhs : hankelSeq (fun k => coeff k G₁) (n + 1) ≠ 0 := by
        rw [← hQG (n + 1)]
        simpa [Nat.add_assoc] using hQ_ne (n + 2)
      rw [hprod] at hne_lhs
      have hfac := left_ne_zero_of_mul hne_lhs
      rw [Finset.prod_range_succ] at hfac
      exact right_ne_zero_of_mul hfac
  have hs := hankel_thm1_somos4 P₁ G₁ hG1 hnz (bellQ 0 aK bK cK dK) hQG (hankelSeq_zero _)
  dsimp only [paramSeq] at hs
  have hinv := conj1_invariants aK bK cK dK (hnz 0)
  rcases hinv with ⟨hα, hβ⟩
  rw [hβ, hα] at hs
  apply isSomos4_of_injective φ (IsFractionRing.injective R K)
  have hmap_α : φ (conj1Alpha a b d) = conj1Alpha aK bK dK := by
    simp [conj1Alpha, aK, bK, dK]
  have hmap_β : φ (conj1Beta a b c d) = conj1Beta aK bK cK dK := by
    simp [conj1Beta, aK, bK, cK, dK, map_ofNat]
  have hmap_seq : (fun n => φ (hankelSeq (bellCoeff (0 : R) a b c d) n)) =
      hankelSeq (fun k => coeff k (bellQ 0 aK bK cK dK)) := by
    ext n
    rw [hankelSeq_map]
    congr 1
    ext k
    simp only [bellQ, PowerSeries.coeff_mk]
    rw [bellCoeff_map]
    simp [aK, bK, cK, dK]
  rw [hmap_α, hmap_β, hmap_seq]
  exact hs

private lemma universal_conj2 :
    let R := MvPolynomial (Fin 4) ℤ
    let a := MvPolynomial.X (R := ℤ) (0 : Fin 4)
    let b := MvPolynomial.X (R := ℤ) (1 : Fin 4)
    let c := MvPolynomial.X (R := ℤ) (2 : Fin 4)
    let d := MvPolynomial.X (R := ℤ) (3 : Fin 4)
    IsSomos4 (conj2Alpha a b c d) (conj2Beta a b c d)
      (hankelSeq (bellCoeff (1 : R) a b c d)) := by
  intro R a b c d
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  let aK := φ a
  let bK := φ b
  let cK := φ c
  let dK := φ d
  have hQ_ne := poly_conj_somos4 1 ![-3, 3, -1, 1] fun n => by
    have hp := rat_witness2_hankel_pos n
    exact ne_of_gt (by simpa using hp)
  have hc2 := case2_jacobi_step aK bK cK dK
  rcases hc2 with ⟨hQG, hG2⟩
  let P₂ := case2P aK bK cK dK
  let G₂ := jacobiNext 1 (bellQ 1 aK bK cK dK)
  have hnz : ∀ n : ℕ, (paramSeq P₂ n).a ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hprod := hankel_series_step_prod n P₂ G₂ hG2 ih
      have hne_lhs : hankelSeq (fun k => coeff k G₂) (n + 1) ≠ 0 := by
        rw [← hQG (n + 1)]
        simpa [Nat.add_assoc] using hQ_ne (n + 2)
      rw [hprod] at hne_lhs
      have hfac := left_ne_zero_of_mul hne_lhs
      rw [Finset.prod_range_succ] at hfac
      exact right_ne_zero_of_mul hfac
  have hs := hankel_thm1_somos4 P₂ G₂ hG2 hnz (bellQ 1 aK bK cK dK) hQG (hankelSeq_zero _)
  dsimp only [paramSeq] at hs
  have hinv := conj2_invariants aK bK cK dK (hnz 0)
  rcases hinv with ⟨hα, hβ⟩
  rw [hβ, hα] at hs
  apply isSomos4_of_injective φ (IsFractionRing.injective R K)
  have hmap_α : φ (conj2Alpha a b c d) = conj2Alpha aK bK cK dK := by
    simp [conj2Alpha, aK, bK, cK, dK, map_ofNat]
  have hmap_β : φ (conj2Beta a b c d) = conj2Beta aK bK cK dK := by
    simp [conj2Beta, aK, bK, cK, dK, map_ofNat]
  have hmap_seq : (fun n => φ (hankelSeq (bellCoeff (1 : R) a b c d) n)) =
      hankelSeq (fun k => coeff k (bellQ 1 aK bK cK dK)) := by
    ext n
    rw [hankelSeq_map]
    congr 1
    ext k
    simp only [bellQ, PowerSeries.coeff_mk]
    rw [bellCoeff_map]
    simp [aK, bK, cK, dK]
  rw [hmap_α, hmap_β, hmap_seq]
  exact hs

end

end OMA.P_arxiv_1912_01126

open OMA.S_arxiv_1912_01126 OMA.P_arxiv_1912_01126 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1912_01126.main := by
  intro R _ a b c d f
  let ev : MvPolynomial (Fin 4) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, c, d]
  constructor
  · intro hf
    have hcoeff : (fun k => PowerSeries.coeff (k + 1) f) = bellCoeff 0 a b c d :=
      funext (coeff_bellSeries_eq hf)
    change IsSomos4 (conj1Alpha a b d) (conj1Beta a b c d)
      (hankelSeq (fun k => PowerSeries.coeff (k + 1) f))
    rw [hcoeff]
    have h1 := isSomos4_map ev universal_conj1
    have hα : ev (conj1Alpha (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 3)) =
        conj1Alpha a b d := by
      simp [conj1Alpha, ev]
    have hβ : ev (conj1Beta (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) = conj1Beta a b c d := by
      simp [conj1Beta, ev]
    have hseq : (fun n => ev (hankelSeq (bellCoeff 0 (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) n)) = hankelSeq (bellCoeff 0 a b c d) := by
      ext n
      rw [hankelSeq_map]
      congr 1
      ext k
      rw [bellCoeff_map]
      simp [ev]
    simpa only [hα, hβ, hseq] using h1
  · intro hf
    have hcoeff : (fun k => PowerSeries.coeff (k + 1) f) = bellCoeff 1 a b c d :=
      funext (coeff_bellSeries_eq hf)
    change IsSomos4 (conj2Alpha a b c d) (conj2Beta a b c d)
      (hankelSeq (fun k => PowerSeries.coeff (k + 1) f))
    rw [hcoeff]
    have h2 := isSomos4_map ev universal_conj2
    have hα : ev (conj2Alpha (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) = conj2Alpha a b c d := by
      simp [conj2Alpha, ev]
    have hβ : ev (conj2Beta (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) = conj2Beta a b c d := by
      simp [conj2Beta, ev]
    have hseq : (fun n => ev (hankelSeq (bellCoeff 1 (MvPolynomial.X 0) (MvPolynomial.X 1)
        (MvPolynomial.X 2) (MvPolynomial.X 3)) n)) = hankelSeq (bellCoeff 1 a b c d) := by
      ext n
      rw [hankelSeq_map]
      congr 1
      ext k
      rw [bellCoeff_map]
      simp [ev]
    simpa only [hα, hβ, hseq] using h2
