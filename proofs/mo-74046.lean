import OMAStatements.S_mo_74046
import Mathlib

/-!
# Proof of MathOverflow 74046

For every `d ≥ 1`, there exist `k` orthogonal `d × d` real matrices `A_1, ..., A_k` such that
`{n^(1/d) A_1^n ⋯ A_k^n e_0 | n ∈ ℕ}` is a `B`-net in `ℝ^d`.

- For `d = 1`, `k = 1` and `A_0 = -1` suffices with radius `2`.
- For `d = m + 1 ≥ 2`, we take `k = m` coordinate-plane rotations `rotPlane m j (2π α_j)` with
  `α_j = 2^((j+1)/d)`. Eisenstein irreducibility of `X^d - 2` and a determinant argument yield
  bad approximability of `(1, α_0, ..., α_{m-1})`; Minkowski's first theorem gives simultaneous
  bad approximability; an inductive shortest-vector / Bezout-extension / Householder reduction
  bounds the covering radius of the rescaled lattice; and spherical coordinates lift this to `ℝ^d`.
-/

namespace OMA.P_mo_74046

open Matrix Polynomial MeasureTheory
open scoped BigOperators

section Euclidean

/-- Euclidean norm on `Fin d → ℝ`. -/
noncomputable def eucNorm {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)

lemma eucNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ eucNorm v :=
  Real.sqrt_nonneg _

lemma eucNorm_sq {d : ℕ} (v : Fin d → ℝ) : eucNorm v ^ 2 = ∑ i, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma eucDist_eq_eucNorm_sub {d : ℕ} (x y : Fin d → ℝ) :
    OMA.S_mo_74046.eucDist x y = eucNorm (x - y) := rfl

lemma eucNorm_zero {d : ℕ} : eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm]

lemma eucNorm_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) : eucNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : ∑ i, v i ^ 2 = 0 := by
      have := congrArg (· ^ 2) h
      rw [eucNorm_sq] at this
      simpa using this
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hsq
    ext i
    exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
  · rintro rfl
    exact eucNorm_zero

lemma eucNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    eucNorm (c • v) = |c| * eucNorm v := by
  unfold eucNorm
  have h : (∑ i, (c • v) i ^ 2) = c ^ 2 * ∑ i, v i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma eucNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    eucNorm (u + v) ≤ eucNorm u + eucNorm v := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (eucNorm_nonneg u) (eucNorm_nonneg v), ?_⟩
  have hcs : (∑ i : Fin d, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hmul : ∑ i : Fin d, u i * v i ≤ eucNorm u * eucNorm v := by
    have hsqrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsqrt
    exact (le_abs_self _).trans hsqrt
  calc
    ∑ i : Fin d, (u + v) i ^ 2
        = ∑ i, u i ^ 2 + 2 * ∑ i, u i * v i + ∑ i, v i ^ 2 := by
          simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
          ring_nf
    _ ≤ eucNorm u ^ 2 + 2 * (eucNorm u * eucNorm v) + eucNorm v ^ 2 := by
          rw [eucNorm_sq, eucNorm_sq]
          linarith
    _ = (eucNorm u + eucNorm v) ^ 2 := by ring

lemma eucNorm_sub_le {d : ℕ} (u v w : Fin d → ℝ) :
    eucNorm (u - w) ≤ eucNorm (u - v) + eucNorm (v - w) := by
  simpa [sub_eq_add_neg, add_assoc] using eucNorm_add_le (u - v) (v - w)

lemma abs_apply_le_eucNorm {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    |v i| ≤ eucNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)

lemma eucNorm_le_sqrt_mul_max {d : ℕ} (v : Fin d → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i, |v i| ≤ B) : eucNorm v ≤ Real.sqrt d * B := by
  unfold eucNorm
  calc
    Real.sqrt (∑ i : Fin d, v i ^ 2)
        ≤ Real.sqrt (∑ _i : Fin d, B ^ 2) := by
          apply Real.sqrt_le_sqrt
          apply Finset.sum_le_sum
          intro i _
          nlinarith [abs_le.mp (hB i)]
    _ = Real.sqrt (d * B ^ 2) := by simp
    _ = Real.sqrt d * B := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hB0]

lemma eucNorm_orthogonal_mulVec {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin d → ℝ) :
    eucNorm (Q.mulVec v) = eucNorm v := by
  unfold eucNorm
  congr 1
  rw [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have hdot : ∀ w : Fin d → ℝ, ∑ i, w i ^ 2 = w ⬝ᵥ w := fun w => by
    simp [dotProduct, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec]
  rw [show (Q.mulVec v) ᵥ* Q = Qᵀ.mulVec (Q.mulVec v) from by rw [Matrix.mulVec_transpose]]
  rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]

lemma eucNorm_listProd_orthogonal_mulVec {d : ℕ}
    (L : List (Matrix (Fin d) (Fin d) ℝ))
    (hL : ∀ Q ∈ L, Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Fin d → ℝ) :
    eucNorm (L.prod.mulVec v) = eucNorm v := by
  induction L generalizing v with
  | nil => simp
  | cons Q rest ih =>
    simp only [List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [eucNorm_orthogonal_mulVec (hL Q (by simp))]
    exact ih (fun M hM => hL M (by simp [hM])) v

lemma eucNorm_V {d : ℕ} (hd : 1 ≤ d) : eucNorm (OMA.S_mo_74046.V d) = 1 := by
  unfold eucNorm OMA.S_mo_74046.V
  have hsum : (∑ i : Fin d, (if i.val = 0 then (1 : ℝ) else 0) ^ 2) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum, Real.sqrt_one]

lemma exists_int_abs_sub_le_half (t : ℝ) : ∃ k : ℤ, |t - k| ≤ 1 / 2 := by
  refine ⟨⌊t + 1 / 2⌋, ?_⟩
  rw [abs_le]
  have h1 : (⌊t + 1 / 2⌋ : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have h2 : t + 1 / 2 < (⌊t + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  exact ⟨by linarith, by linarith⟩

end Euclidean

section PlanarRotations

/-- Planar rotation by angle `θ` in the `(0, j.succ)`-plane of `ℝ^(m+1)`. -/
noncomputable def rotPlane (m : ℕ) (j : Fin m) (θ : ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun r c =>
    if r = 0 ∧ c = 0 then Real.cos θ
    else if r = 0 ∧ c = j.succ then -Real.sin θ
    else if r = j.succ ∧ c = 0 then Real.sin θ
    else if r = j.succ ∧ c = j.succ then Real.cos θ
    else if r = c then 1
    else 0

lemma rotPlane_mulVec (m : ℕ) (j : Fin m) (θ : ℝ) (v : Fin (m + 1) → ℝ) :
    ((rotPlane m j θ).mulVec v) = fun i =>
      if i = 0 then Real.cos θ * v 0 - Real.sin θ * v j.succ
      else if i = j.succ then Real.sin θ * v 0 + Real.cos θ * v j.succ
      else v i := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rotPlane, Matrix.of_apply]
  have hj0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
  by_cases hi0 : i = 0
  · subst hi0
    rw [if_pos rfl]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hmem : j.succ ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem]
    have hrest : ∑ c ∈ (Finset.univ.erase 0).erase j.succ,
        (if (0 : Fin (m + 1)) = 0 ∧ c = 0 then Real.cos θ
          else if (0 : Fin (m + 1)) = 0 ∧ c = j.succ then -Real.sin θ
          else if (0 : Fin (m + 1)) = j.succ ∧ c = 0 then Real.sin θ
          else if (0 : Fin (m + 1)) = j.succ ∧ c = j.succ then Real.cos θ
          else if (0 : Fin (m + 1)) = c then 1 else 0) * v c = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rcases Finset.mem_erase.mp hc with ⟨hcj, hc0'⟩
      rcases Finset.mem_erase.mp hc0' with ⟨hc0, _⟩
      simp [hc0, hcj, hc0.symm]
    rw [hrest, add_zero]
    simp [hj0, sub_eq_add_neg]
  · by_cases hij : i = j.succ
    · subst hij
      rw [if_neg hi0, if_pos rfl]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      have hmem : j.succ ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
        Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem]
      have hrest : ∑ c ∈ (Finset.univ.erase 0).erase j.succ,
          (if j.succ = 0 ∧ c = 0 then Real.cos θ
            else if j.succ = 0 ∧ c = j.succ then -Real.sin θ
            else if j.succ = j.succ ∧ c = 0 then Real.sin θ
            else if j.succ = j.succ ∧ c = j.succ then Real.cos θ
            else if j.succ = c then 1 else 0) * v c = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        rcases Finset.mem_erase.mp hc with ⟨hcj, hc0'⟩
        rcases Finset.mem_erase.mp hc0' with ⟨hc0, _⟩
        simp [hj0, hc0, hcj, hcj.symm]
      rw [hrest, add_zero]
      simp [hj0]
    · rw [if_neg hi0, if_neg hij]
      rw [Finset.sum_eq_single i]
      · simp [hi0, hij]
      · intro c _ hci
        simp [hi0, hij, hci.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

lemma rotPlane_transpose (m : ℕ) (j : Fin m) (θ : ℝ) :
    (rotPlane m j θ)ᵀ = rotPlane m j (-θ) := by
  ext r c
  simp only [Matrix.transpose_apply, rotPlane, Matrix.of_apply, Real.cos_neg, Real.sin_neg]
  have hj0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
  by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0 <;>
    by_cases hrj : r = j.succ <;> by_cases hcj : c = j.succ <;>
    simp_all [eq_comm]

lemma rotPlane_zero (m : ℕ) (j : Fin m) : rotPlane m j 0 = 1 := by
  ext r c
  simp only [rotPlane, Matrix.of_apply, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  by_cases hr0 : r = 0 <;> by_cases hc0 : c = 0 <;>
    by_cases hrj : r = j.succ <;> by_cases hcj : c = j.succ <;>
    simp_all [eq_comm]

lemma rotPlane_mul (m : ℕ) (j : Fin m) (θ₁ θ₂ : ℝ) :
    rotPlane m j θ₁ * rotPlane m j θ₂ = rotPlane m j (θ₁ + θ₂) := by
  apply Matrix.ext_of_mulVec_single
  intro k
  change ((rotPlane m j θ₁ * rotPlane m j θ₂).mulVec (Pi.single k 1)) =
    ((rotPlane m j (θ₁ + θ₂)).mulVec (Pi.single k 1))
  rw [← Matrix.mulVec_mulVec, rotPlane_mulVec, rotPlane_mulVec, rotPlane_mulVec]
  ext i
  have hj0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
  by_cases hi0 : i = 0
  · simp [hi0, hj0, Real.cos_add, Real.sin_add]; ring
  · by_cases hij : i = j.succ
    · simp [hij, hj0, Real.cos_add, Real.sin_add]; ring
    · simp [hi0, hij]

lemma rotPlane_mem_orthogonalGroup (m : ℕ) (j : Fin m) (θ : ℝ) :
    rotPlane m j θ ∈ Matrix.orthogonalGroup (Fin (m + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, rotPlane_transpose, rotPlane_mul, add_neg_cancel,
    rotPlane_zero]

lemma rotPlane_pow (m : ℕ) (j : Fin m) (θ : ℝ) (n : ℕ) :
    (rotPlane m j θ) ^ n = rotPlane m j ((n : ℝ) * θ) := by
  induction n with
  | zero => simp [rotPlane_zero]
  | succ n ih =>
    rw [pow_succ, ih, rotPlane_mul]
    congr 1
    push_cast
    ring

lemma rotPlane_periodic (m : ℕ) (j : Fin m) (θ : ℝ) (p : ℤ) :
    rotPlane m j (θ + 2 * Real.pi * (p : ℝ)) = rotPlane m j θ := by
  have hc : Real.cos (θ + 2 * Real.pi * (p : ℝ)) = Real.cos θ := by
    simpa [mul_comm] using Real.cos_add_int_mul_two_pi θ p
  have hs : Real.sin (θ + 2 * Real.pi * (p : ℝ)) = Real.sin θ := by
    simpa [mul_comm] using Real.sin_add_int_mul_two_pi θ p
  ext r c
  simp only [rotPlane, Matrix.of_apply, hc, hs]

lemma eucNorm_rotPlane_sub_le (m : ℕ) (j : Fin m) (θ₁ θ₂ : ℝ) (v : Fin (m + 1) → ℝ) :
    eucNorm ((rotPlane m j θ₁).mulVec v - (rotPlane m j θ₂).mulVec v) ≤
      |θ₁ - θ₂| * eucNorm v := by
  have hj0 : (j.succ : Fin (m + 1)) ≠ 0 := Fin.succ_ne_zero j
  have hdiff : ∀ i, ((rotPlane m j θ₁).mulVec v - (rotPlane m j θ₂).mulVec v) i =
      if i = 0 then (Real.cos θ₁ - Real.cos θ₂) * v 0 - (Real.sin θ₁ - Real.sin θ₂) * v j.succ
      else if i = j.succ then
        (Real.sin θ₁ - Real.sin θ₂) * v 0 + (Real.cos θ₁ - Real.cos θ₂) * v j.succ
      else 0 := by
    intro i
    simp only [Pi.sub_apply, rotPlane_mulVec]
    split_ifs <;> ring
  have hsq_sum :
      ∑ i : Fin (m + 1), ((rotPlane m j θ₁).mulVec v - (rotPlane m j θ₂).mulVec v) i ^ 2 =
      ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) *
        (v 0 ^ 2 + v j.succ ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hmem : j.succ ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem]
    have hrest : ∑ i ∈ (Finset.univ.erase 0).erase j.succ,
        ((rotPlane m j θ₁).mulVec v - (rotPlane m j θ₂).mulVec v) i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hij, hi0'⟩
      rcases Finset.mem_erase.mp hi0' with ⟨hi0, _⟩
      rw [hdiff i]
      simp [hi0, hij]
    rw [hrest, add_zero, hdiff 0, hdiff j.succ]
    simp only [↓reduceIte, hj0]
    ring
  have htrig : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 ≤
      (θ₁ - θ₂) ^ 2 := by
    have h1 : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        2 - 2 * Real.cos (θ₁ - θ₂) := by
      have hcs := Real.cos_sub θ₁ θ₂
      have h1' := Real.cos_sq_add_sin_sq θ₁
      have h2' := Real.cos_sq_add_sin_sq θ₂
      nlinarith
    have h2 : 2 - 2 * Real.cos (θ₁ - θ₂) = 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
      have hcos : Real.cos (θ₁ - θ₂) = 1 - 2 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 := by
        have htm : Real.cos (θ₁ - θ₂) = Real.cos (2 * ((θ₁ - θ₂) / 2)) := by
          congr 1; ring
        rw [htm, Real.cos_two_mul]
        nlinarith [Real.cos_sq_add_sin_sq ((θ₁ - θ₂) / 2)]
      linarith
    have h3 : |Real.sin ((θ₁ - θ₂) / 2)| ≤ |(θ₁ - θ₂) / 2| := Real.abs_sin_le_abs
    have h4 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs ((θ₁ - θ₂) / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    linarith
  have hv2 : v 0 ^ 2 + v j.succ ^ 2 ≤ eucNorm v ^ 2 := by
    rw [eucNorm_sq]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have hmem : j.succ ∈ Finset.univ.erase (0 : Fin (m + 1)) :=
      Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase 0) _ hmem]
    have hnonneg : 0 ≤ ∑ i ∈ (Finset.univ.erase 0).erase j.succ, v i ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  unfold eucNorm
  rw [hsq_sum]
  calc
    Real.sqrt (((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) *
        (v 0 ^ 2 + v j.succ ^ 2))
        ≤ Real.sqrt ((θ₁ - θ₂) ^ 2 * eucNorm v ^ 2) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul htrig hv2 (by positivity) (sq_nonneg _)
    _ = |θ₁ - θ₂| * eucNorm v := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
            Real.sqrt_sq (eucNorm_nonneg v)]

lemma eucNorm_listProd_rotPlane_sub_le (m : ℕ) (θ φ : Fin m → ℝ) (v : Fin (m + 1) → ℝ) :
    eucNorm ((List.ofFn fun j => rotPlane m j (θ j)).prod.mulVec v -
        (List.ofFn fun j => rotPlane m j (φ j)).prod.mulVec v) ≤
      (∑ j : Fin m, |θ j - φ j|) * eucNorm v := by
  have aux : ∀ r : ℕ, ∀ hr : r ≤ m, ∀ (w : Fin (m + 1) → ℝ),
      eucNorm ((List.ofFn fun j : Fin r =>
          rotPlane m (Fin.castLE hr j) (θ (Fin.castLE hr j))).prod.mulVec w -
        (List.ofFn fun j : Fin r =>
          rotPlane m (Fin.castLE hr j) (φ (Fin.castLE hr j))).prod.mulVec w) ≤
      (∑ j : Fin r, |θ (Fin.castLE hr j) - φ (Fin.castLE hr j)|) * eucNorm w := by
    intro r
    induction r with
    | zero =>
      intro _ w
      simp [eucNorm_zero]
    | succ r ih =>
      intro hr w
      have hr' : r ≤ m := Nat.le_of_succ_le hr
      let j₀ : Fin m := ⟨r, hr⟩
      let L₁ := List.ofFn fun j : Fin r => rotPlane m (Fin.castLE hr' j) (θ (Fin.castLE hr' j))
      let L₂ := List.ofFn fun j : Fin r => rotPlane m (Fin.castLE hr' j) (φ (Fin.castLE hr' j))
      have hL₁ : (List.ofFn fun j : Fin (r + 1) =>
          rotPlane m (Fin.castLE hr j) (θ (Fin.castLE hr j))).prod =
          L₁.prod * rotPlane m j₀ (θ j₀) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        rfl
      have hL₂ : (List.ofFn fun j : Fin (r + 1) =>
          rotPlane m (Fin.castLE hr j) (φ (Fin.castLE hr j))).prod =
          L₂.prod * rotPlane m j₀ (φ j₀) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        rfl
      rw [hL₁, hL₂, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      set u₁ := (rotPlane m j₀ (θ j₀)).mulVec w
      set u₂ := (rotPlane m j₀ (φ j₀)).mulVec w
      calc
        eucNorm (L₁.prod.mulVec u₁ - L₂.prod.mulVec u₂)
            ≤ eucNorm (L₁.prod.mulVec u₁ - L₁.prod.mulVec u₂) +
              eucNorm (L₁.prod.mulVec u₂ - L₂.prod.mulVec u₂) :=
              eucNorm_sub_le _ _ _
        _ = eucNorm (u₁ - u₂) + eucNorm (L₁.prod.mulVec u₂ - L₂.prod.mulVec u₂) := by
              rw [← Matrix.mulVec_sub, eucNorm_listProd_orthogonal_mulVec L₁]
              intro M hM
              rcases List.mem_ofFn.mp hM with ⟨j, rfl⟩
              exact rotPlane_mem_orthogonalGroup _ _ _
        _ ≤ |θ j₀ - φ j₀| * eucNorm w +
              (∑ j : Fin r, |θ (Fin.castLE hr' j) - φ (Fin.castLE hr' j)|) * eucNorm u₂ := by
              exact add_le_add (eucNorm_rotPlane_sub_le m j₀ (θ j₀) (φ j₀) w) (ih hr' u₂)
        _ = (∑ j : Fin (r + 1), |θ (Fin.castLE hr j) - φ (Fin.castLE hr j)|) * eucNorm w := by
              have hu₂ : eucNorm u₂ = eucNorm w :=
                eucNorm_orthogonal_mulVec (rotPlane_mem_orthogonalGroup m j₀ (φ j₀)) w
              rw [hu₂, Fin.sum_univ_castSucc]
              have hcast : ∀ j : Fin r, Fin.castLE hr j.castSucc = Fin.castLE hr' j := fun j => rfl
              simp_rw [hcast]
              have hlast : Fin.castLE hr (Fin.last r) = j₀ := rfl
              rw [hlast]
              ring
  simpa using aux m (le_refl m) v

lemma exists_cos_eq_sin_eq {s y : ℝ} (hsy : s ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = s ∧ Real.sin θ = y := by
  let z : ℂ := ⟨s, y⟩
  have hz : z ≠ 0 := by
    intro h
    have hs0 : s = 0 := congrArg Complex.re h
    have hy0 : y = 0 := congrArg Complex.im h
    rw [hs0, hy0] at hsy
    norm_num at hsy
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : s * s + y * y = 1 := by linarith
    simp [z, this]
  refine ⟨z.arg, ?_, ?_⟩
  · have := Complex.cos_arg hz
    rw [hnorm, div_one] at this
    exact this
  · have := Complex.sin_arg z
    rw [hnorm, div_one] at this
    exact this

lemma rotPlane_castSucc_mulVec_snoc (r : ℕ) (j : Fin r) (θ : ℝ)
    (w : Fin (r + 1) → ℝ) (y_last : ℝ) :
    (rotPlane (r + 1) j.castSucc θ).mulVec (Fin.snoc w y_last) =
      Fin.snoc ((rotPlane r j θ).mulVec w) y_last := by
  ext i
  rw [rotPlane_mulVec]
  dsimp only
  refine Fin.lastCases ?_ ?_ i
  · have hlast0 : (Fin.last (r + 1) : Fin (r + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have hlastj : Fin.last (r + 1) ≠ j.castSucc.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    rw [if_neg hlast0, if_neg hlastj, Fin.snoc_last, Fin.snoc_last]
  · intro i'
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc, rotPlane_mulVec]
    dsimp only
    have h0 : (i'.castSucc : Fin (r + 2)) = 0 ↔ i' = 0 :=
      ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
    have hj : (i'.castSucc : Fin (r + 2)) = j.castSucc.succ ↔ i' = j.succ :=
      ⟨fun h => Fin.ext (by simpa using congrArg Fin.val h), fun h => by subst h; rfl⟩
    have h0eq : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := Fin.ext (by simp)
    have hjeq : (j.castSucc.succ : Fin (r + 2)) = j.succ.castSucc := Fin.ext (by simp)
    have h0val : (Fin.snoc w y_last : Fin (r + 2) → ℝ) 0 = w 0 := by
      rw [h0eq, Fin.snoc_castSucc]
    have hjval : (Fin.snoc w y_last : Fin (r + 2) → ℝ) j.castSucc.succ = w j.succ := by
      rw [hjeq, Fin.snoc_castSucc]
    by_cases hi0 : i' = 0
    · rw [if_pos (h0.mpr hi0), if_pos hi0, h0val, hjval]
    · by_cases hij : i' = j.succ
      · rw [if_neg (mt h0.mp hi0), if_pos (hj.mpr hij), if_neg hi0, if_pos hij, h0val, hjval]
      · rw [if_neg (mt h0.mp hi0), if_neg (mt hj.mp hij), if_neg hi0, if_neg hij]

lemma listProd_rotPlane_castSucc_mulVec_snoc (r : ℕ) (φ : Fin r → ℝ)
    (w : Fin (r + 1) → ℝ) (y_last : ℝ) :
    (List.ofFn fun j : Fin r => rotPlane (r + 1) j.castSucc (φ j)).prod.mulVec
        (Fin.snoc w y_last) =
      Fin.snoc ((List.ofFn fun j : Fin r => rotPlane r j (φ j)).prod.mulVec w) y_last := by
  have aux : ∀ k : ℕ, ∀ hk : k ≤ r, ∀ (w' : Fin (r + 1) → ℝ),
      (List.ofFn fun j : Fin k =>
          rotPlane (r + 1) (Fin.castLE hk j).castSucc (φ (Fin.castLE hk j))).prod.mulVec
        (Fin.snoc w' y_last) =
      Fin.snoc
        ((List.ofFn fun j : Fin k =>
            rotPlane r (Fin.castLE hk j) (φ (Fin.castLE hk j))).prod.mulVec w')
        y_last := by
    intro k
    induction k with
    | zero =>
      intro _ w'
      simp
    | succ k ih =>
      intro hk w'
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change (List.ofFn fun i : Fin k =>
          rotPlane (r + 1) (Fin.castLE hk' i).castSucc (φ (Fin.castLE hk' i))).prod.mulVec
          ((rotPlane (r + 1) (Fin.castLE hk (Fin.last k)).castSucc
            (φ (Fin.castLE hk (Fin.last k)))).mulVec (Fin.snoc w' y_last)) =
        Fin.snoc ((List.ofFn fun i : Fin k =>
          rotPlane r (Fin.castLE hk' i) (φ (Fin.castLE hk' i))).prod.mulVec
          ((rotPlane r (Fin.castLE hk (Fin.last k))
            (φ (Fin.castLE hk (Fin.last k)))).mulVec w')) y_last
      rw [rotPlane_castSucc_mulVec_snoc]
      exact ih hk' _
  simpa using aux r (le_refl r) w

lemma rotPlane_last_mulVec_V (r : ℕ) (θ : ℝ) :
    (rotPlane (r + 1) (Fin.last r) θ).mulVec (OMA.S_mo_74046.V (r + 2)) =
      Fin.snoc (Real.cos θ • OMA.S_mo_74046.V (r + 1)) (Real.sin θ) := by
  ext i
  rw [rotPlane_mulVec]
  dsimp only
  have hV0 : OMA.S_mo_74046.V (r + 2) 0 = 1 := rfl
  have hVj : OMA.S_mo_74046.V (r + 2) (Fin.last r).succ = 0 := by
    simp [OMA.S_mo_74046.V]
  refine Fin.lastCases ?_ ?_ i
  · have hlast0 : (Fin.last (r + 1) : Fin (r + 2)) ≠ 0 := by simp [Fin.ext_iff]
    have hlast_eq : (Fin.last (r + 1) : Fin (r + 2)) = (Fin.last r).succ := rfl
    rw [Fin.snoc_last, if_neg hlast0, if_pos hlast_eq, hV0, hVj]
    ring
  · intro i'
    rw [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    have hne : (i'.castSucc : Fin (r + 2)) ≠ (Fin.last r).succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    by_cases hi0 : i' = 0
    · subst hi0
      have hi0' : ((0 : Fin (r + 1)).castSucc : Fin (r + 2)) = 0 := rfl
      rw [if_pos hi0', hV0, hVj]
      simp [OMA.S_mo_74046.V]
    · have hi0' : (i'.castSucc : Fin (r + 2)) ≠ 0 := by
        intro h
        apply hi0
        exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [if_neg hi0', if_neg hne]
      have hV' : OMA.S_mo_74046.V (r + 2) i'.castSucc = 0 := by
        simp [OMA.S_mo_74046.V, show i'.val ≠ 0 from fun h => hi0 (Fin.ext h)]
      have hV'' : OMA.S_mo_74046.V (r + 1) i' = 0 := by
        simp [OMA.S_mo_74046.V, show i'.val ≠ 0 from fun h => hi0 (Fin.ext h)]
      rw [hV', hV'', mul_zero]

lemma rotPlane_surjective :
    ∀ r : ℕ, 1 ≤ r → ∀ x : Fin (r + 1) → ℝ, eucNorm x = 1 →
      ∃ φ : Fin r → ℝ,
        (List.ofFn fun j : Fin r => rotPlane r j (φ j)).prod.mulVec (OMA.S_mo_74046.V (r + 1)) = x := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro x hx
    by_cases hr0 : r = 0
    · subst hr0
      have hsq : x 0 ^ 2 + x 1 ^ 2 = 1 := by
        have := congrArg (· ^ 2) hx
        rw [eucNorm_sq, Fin.sum_univ_two] at this
        simpa using this
      obtain ⟨θ, hcos, hsin⟩ := exists_cos_eq_sin_eq hsq
      refine ⟨fun _ => θ, ?_⟩
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      ext i
      rw [rotPlane_mulVec]
      fin_cases i
      · simp [OMA.S_mo_74046.V, hcos]
      · simp [OMA.S_mo_74046.V, hsin]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      let x_init : Fin (r + 1) → ℝ := fun i => x i.castSucc
      let s : ℝ := eucNorm x_init
      let y_last : ℝ := x (Fin.last (r + 1))
      have hsq_split : s ^ 2 + y_last ^ 2 = 1 := by
        have h1 := congrArg (· ^ 2) hx
        rw [eucNorm_sq, Fin.sum_univ_castSucc] at h1
        rw [eucNorm_sq]
        linarith
      obtain ⟨φ_last, hcos, hsin⟩ := exists_cos_eq_sin_eq hsq_split
      have hbase : ∃ φ' : Fin r → ℝ,
          (List.ofFn fun j : Fin r => rotPlane r j (φ' j)).prod.mulVec
            (s • OMA.S_mo_74046.V (r + 1)) = x_init := by
        by_cases hs : s = 0
        · refine ⟨0, ?_⟩
          have hx0 : x_init = 0 := (eucNorm_eq_zero_iff x_init).mp hs
          rw [hs, zero_smul, Matrix.mulVec_zero, hx0]
        · let x' : Fin (r + 1) → ℝ := s⁻¹ • x_init
          have hx' : eucNorm x' = 1 := by
            rw [eucNorm_smul, abs_of_nonneg (inv_nonneg.mpr (eucNorm_nonneg _))]
            exact inv_mul_cancel₀ hs
          obtain ⟨φ', hφ'⟩ := ih hr1 x' hx'
          refine ⟨φ', ?_⟩
          rw [Matrix.mulVec_smul, hφ', smul_smul, mul_inv_cancel₀ hs, one_smul]
      obtain ⟨φ', hφ'⟩ := hbase
      refine ⟨Fin.snoc (α := fun _ => ℝ) φ' φ_last, ?_⟩
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
        ← Matrix.mulVec_mulVec]
      have hsnoc_eq : (List.ofFn fun i : Fin r =>
          rotPlane (r + 1) i.castSucc (Fin.snoc (α := fun _ => ℝ) φ' φ_last i.castSucc)).prod.mulVec
            ((rotPlane (r + 1) (Fin.last r)
              (Fin.snoc (α := fun _ => ℝ) φ' φ_last (Fin.last r))).mulVec
              (OMA.S_mo_74046.V (r + 2))) = x := by
        simp only [Fin.snoc_castSucc, Fin.snoc_last, rotPlane_last_mulVec_V, hcos, hsin,
          listProd_rotPlane_castSucc_mulVec_snoc, hφ']
        ext i
        refine Fin.lastCases ?_ (fun i' => by simp [x_init]) i
        simp [y_last]
      simpa using hsnoc_eq

end PlanarRotations

section EisensteinLinearForm

lemma irr_X_pow_sub_two_int (d : ℕ) (hd : 2 ≤ d) :
    Irreducible (X ^ d - C (2 : ℤ) : ℤ[X]) := by
  have hd0 : 0 < d := by omega
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have hdeg : (X ^ d - C (2 : ℤ) : ℤ[X]).degree = (d : WithBot ℕ) :=
    Polynomial.degree_X_pow_sub_C hd0 2
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [Polynomial.leadingCoeff_X_pow_sub_C hd0, Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [hdeg] at hn
    have hn' : n < d := WithBot.coe_lt_coe.mp hn
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega),
      zero_sub]
    by_cases hn0 : n = 0
    · subst hn0
      rw [if_pos rfl, Ideal.mem_span_singleton]
      exact ⟨-1, by ring⟩
    · rw [if_neg hn0, neg_zero]
      exact P.zero_mem
  · rw [hdeg]
    exact_mod_cast hd0
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C, if_neg (by omega),
      if_pos rfl, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide
  · exact (Polynomial.monic_X_pow_sub_C (2 : ℤ) (by omega)).isPrimitive

lemma irr_X_pow_sub_two_rat (d : ℕ) (hd : 2 ≤ d) :
    Irreducible (X ^ d - C (2 : ℚ) : ℚ[X]) := by
  have hirr := irr_X_pow_sub_two_int d hd
  have hprim : (X ^ d - C (2 : ℤ) : ℤ[X]).IsPrimitive :=
    (Polynomial.monic_X_pow_sub_C (2 : ℤ) (by omega)).isPrimitive
  have hrat := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp hirr
  have hmap : Polynomial.map (Int.castRingHom ℚ) (X ^ d - C (2 : ℤ) : ℤ[X]) =
      X ^ d - C (2 : ℚ) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    norm_num
  rwa [hmap] at hrat

/-- Multiplication-by-`Q` matrix modulo `X^d - 2`. -/
def mulModMatrix (d : ℕ) (q : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if h : i.val ≤ j.val then q ⟨j.val - i.val, by omega⟩
    else 2 * q ⟨j.val + d - i.val, by omega⟩

private def rotIdx (d : ℕ) (i j : Fin d) : Fin d :=
  if h : i.val ≤ j.val then ⟨j.val - i.val, by omega⟩
  else ⟨j.val + d - i.val, by omega⟩

private def shiftIdx (d : ℕ) (i k : Fin d) : Fin d :=
  if h : i.val + k.val < d then ⟨i.val + k.val, h⟩
  else ⟨i.val + k.val - d, by omega⟩

lemma sum_mulMod_eq {R : Type*} [CommRing R] (d : ℕ) (q : Fin d → ℤ) (g : ℕ → R)
    (hg : ∀ n, g (n + d) = 2 * g n) (i : Fin d) :
    ∑ j : Fin d, ((mulModMatrix d q i j : ℤ) : R) * g j.val =
      ∑ k : Fin d, (q k : R) * g (i.val + k.val) := by
  refine Finset.sum_bij (fun j _ => rotIdx d i j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro j₁ _ j₂ _ heq
    dsimp [rotIdx] at heq
    by_cases h1 : i.val ≤ j₁.val <;> by_cases h2 : i.val ≤ j₂.val
    · rw [dif_pos h1, dif_pos h2] at heq
      exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
    · rw [dif_pos h1, dif_neg h2] at heq
      exfalso; have := congrArg Fin.val heq; simp at this; omega
    · rw [dif_neg h1, dif_pos h2] at heq
      exfalso; have := congrArg Fin.val heq; simp at this; omega
    · rw [dif_neg h1, dif_neg h2] at heq
      exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
  · intro k _
    refine ⟨shiftIdx d i k, Finset.mem_univ _, ?_⟩
    dsimp [rotIdx, shiftIdx]
    by_cases h1 : i.val + k.val < d
    · rw [dif_pos h1]
      have hle : i.val ≤ (⟨i.val + k.val, h1⟩ : Fin d).val := by dsimp; omega
      rw [dif_pos hle]
      exact Fin.ext (by dsimp; omega)
    · rw [dif_neg h1]
      have hlt : ¬ (i.val ≤ (⟨i.val + k.val - d, by omega⟩ : Fin d).val) := by dsimp; omega
      rw [dif_neg hlt]
      exact Fin.ext (by dsimp; omega)
  · intro j _
    dsimp [mulModMatrix, rotIdx]
    split_ifs with hij
    · have hk : i.val + (j.val - i.val) = j.val := by omega
      simp [hk]
    · have hpow : g (i.val + (j.val + d - i.val)) = 2 * g j.val := by
        rw [show i.val + (j.val + d - i.val) = j.val + d by omega, hg]
      rw [hpow]
      push_cast
      ring

lemma mulModMatrix_mulVec_pow (d : ℕ) (q : Fin d → ℤ) (β : ℝ) (hβ : β ^ d = 2) :
    ((mulModMatrix d q).map Int.cast).mulVec (fun j : Fin d => β ^ (j : ℕ)) =
      (∑ k : Fin d, (q k : ℝ) * β ^ (k : ℕ)) • (fun j : Fin d => β ^ (j : ℕ)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  rw [sum_mulMod_eq d q (fun n => β ^ n) (fun n => by rw [pow_add, hβ]; ring) i]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_add]
  ring

lemma coeff_sum_fin {R : Type*} [CommRing R] (d : ℕ) (v : Fin d → R) (j : Fin d) :
    (∑ i : Fin d, C (v i) * X ^ i.val).coeff j.val = v j := by
  rw [Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (fun h => hij (Fin.ext h.symm))]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

lemma mulModMatrix_det_ne_zero (d : ℕ) (hd : 2 ≤ d) (q : Fin d → ℤ) (hq : q ≠ 0) :
    (mulModMatrix d q).det ≠ 0 := by
  intro hdet
  let M_rat : Matrix (Fin d) (Fin d) ℚ := (mulModMatrix d q).map (Int.castRingHom ℚ)
  have hdetT : M_ratᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    change ((Int.castRingHom ℚ).mapMatrix (mulModMatrix d q)).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hcol : ∀ j : Fin d, ∑ i : Fin d, v i * M_rat i j = 0 := by
    intro j
    have := congrFun hMv j
    simpa [M_rat, Matrix.mulVec, dotProduct, mul_comm] using this
  let P : ℚ[X] := X ^ d - C (2 : ℚ)
  have hirr : Irreducible P := irr_X_pow_sub_two_rat d hd
  let I : Ideal ℚ[X] := Ideal.span {P}
  have hIprime : I.IsPrime := (Ideal.span_singleton_prime hirr.ne_zero).mpr hirr.prime
  haveI : IsDomain (ℚ[X] ⧸ I) := Ideal.Quotient.isDomain I
  let mk := Ideal.Quotient.mk I
  have hg : ∀ n, mk (X ^ (n + d)) = 2 * mk (X ^ n) := by
    intro n
    have hdvd : X ^ (n + d) - C (2 : ℚ) * X ^ n ∈ I := by
      rw [Ideal.mem_span_singleton]
      refine ⟨X ^ n, ?_⟩
      rw [pow_add, mul_comm (X ^ n) (X ^ d)]
      simp [P, sub_mul]
    have h0 : mk (X ^ (n + d) - C (2 : ℚ) * X ^ n) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr hdvd
    rw [map_sub, map_mul, sub_eq_zero] at h0
    simpa [map_ofNat] using h0
  let V : ℚ[X] := ∑ i : Fin d, C (v i) * X ^ i.val
  let Q : ℚ[X] := ∑ k : Fin d, C (q k : ℚ) * X ^ k.val
  have hprod : mk V * mk Q = 0 := by
    rw [← map_mul]
    have hswap : mk (V * Q) =
        ∑ i : Fin d, mk (C (v i)) * ∑ k : Fin d, mk (C (q k : ℚ)) * mk (X ^ (i.val + k.val)) := by
      simp only [V, Q, map_sum, map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [pow_add, map_mul]
      ring
    rw [hswap]
    have hinner : ∀ i : Fin d,
        ∑ k : Fin d, (q k : ℚ[X] ⧸ I) * mk (X ^ (i.val + k.val)) =
          ∑ j : Fin d, ((mulModMatrix d q i j : ℤ) : ℚ[X] ⧸ I) * mk (X ^ j.val) := by
      intro i
      exact (sum_mulMod_eq d q (fun n => mk (X ^ n)) hg i).symm
    have hinner' : ∀ i : Fin d,
        ∑ k : Fin d, mk (C (q k : ℚ)) * mk (X ^ (i.val + k.val)) =
          ∑ j : Fin d, mk (C (M_rat i j)) * mk (X ^ j.val) := by
      intro i
      have hi := hinner i
      simpa [M_rat, Matrix.map_apply, eq_intCast] using hi
    simp_rw [hinner', Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    calc
      ∑ i : Fin d, mk (C (v i)) * (mk (C (M_rat i j)) * mk (X ^ j.val))
          = (∑ i : Fin d, mk (C (v i * M_rat i j))) * mk (X ^ j.val) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            simp only [map_mul]
            ring
      _ = mk (C (∑ i : Fin d, v i * M_rat i j)) * mk (X ^ j.val) := by
            simp only [map_sum]
      _ = 0 := by rw [hcol j, map_zero, map_zero, zero_mul]
  have hor : mk V = 0 ∨ mk Q = 0 := mul_eq_zero.mp hprod
  have hVne : V ≠ 0 := by
    intro hV0
    apply hv0
    ext i
    have hi := coeff_sum_fin d v i
    change V.coeff i.val = v i at hi
    rw [hV0, coeff_zero] at hi
    exact hi.symm
  have hQne : Q ≠ 0 := by
    intro hQ0
    apply hq
    ext k
    have hk := coeff_sum_fin d (fun j => (q j : ℚ)) k
    change Q.coeff k.val = (q k : ℚ) at hk
    rw [hQ0, coeff_zero] at hk
    exact Int.cast_injective hk.symm
  have hPdeg : P.natDegree = d := Polynomial.natDegree_X_pow_sub_C
  have hVdeg : V.natDegree < d := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le (v i) i.val).trans_lt i.isLt
  have hQdeg : Q.natDegree < d := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun k _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le (q k : ℚ) k.val).trans_lt k.isLt
  rcases hor with hV0 | hQ0
  · have hdvd : P ∣ V := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hV0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hVne
    omega
  · have hdvd : P ∣ Q := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hQ0)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hQne
    omega

lemma linear_form_lower_bound (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_lin : ℝ, 0 < c_lin ∧
      ∀ (q : Fin d → ℤ) (T : ℝ), q ≠ 0 → 0 < T → (∀ k, |(q k : ℝ)| ≤ T) →
        c_lin ≤ |∑ k : Fin d, (q k : ℝ) * ((2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ)))| *
          T ^ (d - 1) := by
  haveI : NeZero d := ⟨by omega⟩
  let β : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hβpos : 0 < β := Real.rpow_pos_of_pos (by norm_num) _
  have hβd : β ^ d = 2 := by
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [one_div_mul_cancel hd0, Real.rpow_one]
  have hβpow : ∀ k : Fin d, β ^ k.val = (2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ)) := by
    intro k
    dsimp [β]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_eq_div]
  let m : ℕ := d - 1
  have hm : d = m + 1 := by omega
  let S_β : ℝ := ∑ i : Fin d, β ^ i.val
  have hS_β : 0 < S_β := Finset.sum_pos (fun i _ => pow_pos hβpos i.val)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let C_den : ℝ := S_β * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m
  have hC_den : 0 < C_den :=
    mul_pos (mul_pos hS_β (Nat.cast_pos.mpr (Nat.factorial_pos m))) (by positivity)
  refine ⟨C_den⁻¹, inv_pos.mpr hC_den, ?_⟩
  intro q T hq hT hqT
  let M_int := mulModMatrix d q
  have hdet_ne : M_int.det ≠ 0 := mulModMatrix_det_ne_zero d hd q hq
  have hdet_one : (1 : ℝ) ≤ |(M_int.det : ℝ)| := by
    have : 1 ≤ |M_int.det| := Int.one_le_abs hdet_ne
    exact_mod_cast this
  let M_real : Matrix (Fin d) (Fin d) ℝ := M_int.map Int.cast
  have hMdet : (M_int.det : ℝ) = M_real.det := by
    change (Int.castRingHom ℝ) M_int.det = ((Int.castRingHom ℝ).mapMatrix M_int).det
    exact RingHom.map_det _ _
  let E : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j => if j = 0 then β ^ i.val else if i = j then 1 else 0
  have hE_tri : Eᵀ.BlockTriangular id := by
    intro i j hij
    change E j i = 0
    have hij' : j.val < i.val := hij
    have hi0 : i ≠ 0 := fun h => by subst h; simp at hij'
    have hji : j ≠ i := Fin.ne_of_lt hij'
    dsimp [E]
    simp [hi0, hji]
  have hE_det : E.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hE_tri]
    apply Finset.prod_eq_one
    intro i _
    change E i i = 1
    dsimp [E]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [hi0]
  let ME := M_real * E
  have hME_det : ME.det = M_real.det := by
    rw [Matrix.det_mul, hE_det, mul_one]
  let Qval : ℝ := ∑ k : Fin d, (q k : ℝ) * β ^ k.val
  have hME_col0 : ∀ i : Fin d, ME i 0 = Qval * β ^ i.val := by
    intro i
    have hmul := congrFun (mulModMatrix_mulVec_pow d q β hβd) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmul
    change ∑ j : Fin d, M_real i j * E j 0 = Qval * β ^ i.val
    have hE0 : ∀ j : Fin d, E j 0 = β ^ j.val := fun j => by simp [E]
    simp_rw [hE0]
    exact hmul
  have hME_col_succ : ∀ i : Fin d, ∀ j : Fin d, j ≠ 0 → ME i j = M_real i j := by
    intro i j hj0
    change ∑ k : Fin d, M_real i k * E k j = M_real i j
    rw [Finset.sum_eq_single j]
    · simp [E, hj0]
    · intro k _ hkj
      simp [E, hj0, hkj]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hMentry : ∀ i j : Fin d, |M_real i j| ≤ 2 * T := by
    intro i j
    simp only [M_real, Matrix.map_apply, M_int, mulModMatrix, Matrix.of_apply]
    split_ifs with h
    · exact (hqT _).trans (by linarith)
    · push_cast
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hqT _) (by norm_num)
  let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    ME.submatrix (Fin.cast hm.symm) (Fin.cast hm.symm)
  have hM'det : |M'.det| = |ME.det| := by
    have : M'.det = ME.det := by
      rw [← Matrix.det_reindex_self (Fin.castOrderIso hm).toEquiv ME]
      congr 1
    rw [this]
  rw [Matrix.det_succ_column_zero] at hM'det
  have hminor : ∀ i : Fin (m + 1),
      |(M'.submatrix i.succAbove Fin.succ).det| ≤ (Nat.factorial m : ℝ) * (2 * T) ^ m := by
    intro i
    rw [Matrix.det_apply']
    calc
      |∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, (M'.submatrix i.succAbove Fin.succ) (σ j) j|
          ≤ ∑ σ : Equiv.Perm (Fin m),
              |(Equiv.Perm.sign σ : ℝ) * ∏ j : Fin m, (M'.submatrix i.succAbove Fin.succ) (σ j) j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin m), (2 * T) ^ m := by
            apply Finset.sum_le_sum
            intro σ _
            rw [abs_mul, Finset.abs_prod]
            have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul]
            calc
              ∏ j : Fin m, |(M'.submatrix i.succAbove Fin.succ) (σ j) j|
                  ≤ ∏ _j : Fin m, (2 * T) := by
                    apply Finset.prod_le_prod (fun j _ => abs_nonneg _)
                    intro j _
                    dsimp [M']
                    have hj0 : (Fin.cast hm.symm j.succ : Fin d) ≠ 0 := by
                      intro h
                      have := congrArg Fin.val h
                      simp at this
                    rw [hME_col_succ _ _ hj0]
                    exact hMentry _ _
              _ = (2 * T) ^ m := by simp
      _ = (Nat.factorial m : ℝ) * (2 * T) ^ m := by
            simp [Fintype.card_perm]
  have hbound : |(M_int.det : ℝ)| ≤ |Qval| * C_den * T ^ m := by
    rw [hMdet, ← hME_det, ← hM'det]
    calc
      |∑ i : Fin (m + 1), (-1 : ℝ) ^ i.val * M' i 0 * (M'.submatrix i.succAbove Fin.succ).det|
          ≤ ∑ i : Fin (m + 1),
              |(-1 : ℝ) ^ i.val * M' i 0 * (M'.submatrix i.succAbove Fin.succ).det| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (m + 1), |Qval| * β ^ i.val * |(M'.submatrix i.succAbove Fin.succ).det| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have h0 : M' i 0 = Qval * β ^ i.val := by
              change ME (Fin.cast hm.symm i) (Fin.cast hm.symm 0) = Qval * β ^ i.val
              exact hME_col0 (Fin.cast hm.symm i)
            rw [h0, abs_mul, abs_of_nonneg (pow_nonneg hβpos.le _)]
      _ ≤ ∑ i : Fin (m + 1), |Qval| * β ^ i.val * ((Nat.factorial m : ℝ) * (2 * T) ^ m) := by
            apply Finset.sum_le_sum
            intro i _
            exact mul_le_mul_of_nonneg_left (hminor i) (mul_nonneg (abs_nonneg _) (pow_nonneg hβpos.le _))
      _ = |Qval| * (∑ i : Fin (m + 1), β ^ i.val) * ((Nat.factorial m : ℝ) * (2 * T) ^ m) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = |Qval| * C_den * T ^ m := by
            have hS : (∑ i : Fin (m + 1), β ^ i.val) = S_β := by
              simpa [S_β] using
                Equiv.sum_comp (Fin.castOrderIso hm.symm).toEquiv (fun j : Fin d => β ^ j.val)
            rw [hS, mul_pow]
            dsimp [C_den]
            ring
  have hQeq : Qval = ∑ k : Fin d, (q k : ℝ) * ((2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ))) := by
    dsimp [Qval]
    apply Finset.sum_congr rfl
    intro k _
    rw [hβpow k]
  change C_den⁻¹ ≤ |∑ k : Fin d, (q k : ℝ) * ((2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ)))| * T ^ m
  rw [← hQeq]
  have h1 : 1 ≤ |Qval| * C_den * T ^ m := hdet_one.trans hbound
  rw [inv_le_iff_one_le_mul₀ hC_den]
  linarith

end EisensteinLinearForm

section MinkowskiAndCovering

/-- Minkowski's first theorem on `ℤ^r` applied to `B.mulVecLin ⁻¹' box`. -/
lemma minkowski_Z_box (r : ℕ) (hr : 1 ≤ r) (B : Matrix (Fin r) (Fin r) ℝ) (hB : B.det ≠ 0)
    (bounds : Fin r → ℝ) (hbpos : ∀ i, 0 < bounds i)
    (hvol : |B.det| < ∏ i, bounds i) :
    ∃ z : Fin r → ℤ, z ≠ 0 ∧ ∀ i, |(B.mulVec (fun j => (z j : ℝ))) i| < bounds i := by
  haveI : NeZero r := ⟨by omega⟩
  let b := Pi.basisFun ℝ (Fin r)
  let L : AddSubgroup (Fin r → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
  haveI : Countable ↥L := by
    have hsurj : Function.Surjective (fun z : Fin r → ℤ =>
        (⟨∑ i : Fin r, z i • b i,
          Submodule.sum_smul_mem _ _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) := by
      rintro ⟨x, hx⟩
      change x ∈ Submodule.span ℤ (Set.range b) at hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨z, rfl⟩ := hx
      exact ⟨z, rfl⟩
    exact hsurj.countable
  have hfund : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hvolF : volume (ZSpan.fundamentalDomain b) = 1 := by
    rw [ZSpan.volume_fundamentalDomain b]
    have hmat : Matrix.of ⇑b = (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j
      simp [b, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hmat, Matrix.det_one]
    simp
  let box : Set (Fin r → ℝ) := Set.univ.pi fun i => Set.Ioo (-bounds i) (bounds i)
  let S : Set (Fin r → ℝ) := B.mulVecLin ⁻¹' box
  have h_symm : ∀ x ∈ S, -x ∈ S := by
    intro x hx i _
    simp only [S, Set.mem_preimage, box, Set.mem_univ_pi, Set.mem_Ioo] at hx ⊢
    rw [map_neg, Pi.neg_apply]
    have := hx i
    exact ⟨by linarith, by linarith⟩
  have h_conv : Convex ℝ S :=
    (convex_pi fun i _ => convex_Ioo (-bounds i) (bounds i)).linear_preimage B.mulVecLin
  have hbox_vol : volume box = ENNReal.ofReal (2 ^ r * ∏ i, bounds i) := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    have hpi : ∏ i : Fin r, volume (Set.Ioo (-bounds i) (bounds i)) =
        ∏ i : Fin r, ENNReal.ofReal (2 * bounds i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [hpi, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by linarith [hbpos i])]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbij : Function.Bijective B.mulVecLin := by
    have hinv1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)
    have hinv2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)
    refine ⟨fun x y hxy => ?_, fun y => ⟨B⁻¹.mulVec y, ?_⟩⟩
    · have := congrArg B⁻¹.mulVec hxy
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hinv1] using this
    · simp [Matrix.mulVec_mulVec, hinv2]
  have himage : B.mulVecLin '' S = box := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨x, hy, rfl⟩
  have hadd : volume box = ENNReal.ofReal |B.det| * volume S := by
    rw [← himage, MeasureTheory.Measure.addHaar_image_linearMap volume B.mulVecLin S]
    congr 2
    exact congrArg abs (LinearMap.det_toLin' B)
  have hstrict : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin r → ℝ) < volume S := by
    rw [hvolF, one_mul, Module.finrank_fin_fun]
    have hdet_pos : (0 : ℝ) < |B.det| := abs_pos.mpr hB
    have hprod_pos : 0 < ∏ i : Fin r, bounds i := Finset.prod_pos fun i _ => hbpos i
    have h2r : ENNReal.ofReal (2 ^ r * |B.det|) < ENNReal.ofReal (2 ^ r * ∏ i, bounds i) := by
      apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hprod_pos)).mpr
      exact mul_lt_mul_of_pos_left hvol (by positivity)
    rw [← hbox_vol, hadd, ENNReal.ofReal_mul (by positivity)] at h2r
    have hof2 : ENNReal.ofReal (2 ^ r) = (2 : ENNReal) ^ r := by norm_num
    rw [hof2, mul_comm ((2 : ENNReal) ^ r) _] at h2r
    exact lt_of_mul_lt_mul_left h2r (by simp)
  obtain ⟨⟨x, hxL⟩, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund h_symm h_conv hstrict
  have hxL' : x ∈ Submodule.span ℤ (Set.range b) := hxL
  rw [Submodule.mem_span_range_iff_exists_fun] at hxL'
  obtain ⟨z, rfl⟩ := hxL'
  have hz0 : z ≠ 0 := by
    intro hz
    apply hx0
    ext i
    simp [hz]
  refine ⟨z, hz0, ?_⟩
  have hcoord : (∑ i : Fin r, z i • b i) = fun i => (z i : ℝ) := by
    ext j
    simp [b, Pi.basisFun_apply, Pi.single_apply]
  change (∑ i : Fin r, z i • b i) ∈ S at hxS
  rw [hcoord] at hxS
  intro i
  have hmem := hxS i (Set.mem_univ i)
  rw [Set.mem_Ioo] at hmem
  exact abs_lt.mpr hmem

/-- Simultaneous badly approximable lower bound for `(2^((j+1)/d))_{j < m}`. -/
lemma sim_bad_approx (d : ℕ) (hd : 2 ≤ d) :
    ∃ c_sim : ℝ, 0 < c_sim ∧
      ∀ (n : ℤ), n ≠ 0 → ∀ (p : Fin (d - 1) → ℤ) (ε : ℝ), 0 ≤ ε →
        (∀ j : Fin (d - 1), |(n : ℝ) * (2 : ℝ) ^ ((j.val + 1 : ℝ) / (d : ℝ)) - (p j : ℝ)| ≤ ε) →
          c_sim ≤ |(n : ℝ)| * ε ^ (d - 1) := by
  let m : ℕ := d - 1
  have hm_pos : 1 ≤ m := by omega
  have hd_eq : d = m + 1 := by omega
  obtain ⟨c_lin, hc_lin, hlin⟩ := linear_form_lower_bound d hd
  let α : Fin m → ℝ := fun j => (2 : ℝ) ^ ((j.val + 1 : ℝ) / (d : ℝ))
  let c_sim : ℝ := min 1 ((c_lin / (2 * (m : ℝ) * (6 * (m : ℝ)) ^ m)) ^ m)
  have hc_sim : 0 < c_sim := by positivity
  refine ⟨c_sim, hc_sim, ?_⟩
  intro n hn0 p ε hε happrox
  have h1n : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  by_cases hε1 : 1 ≤ ε
  · calc
      c_sim ≤ 1 := min_le_left _ _
      _ ≤ |(n : ℝ)| * 1 ^ m := by simpa using h1n
      _ ≤ |(n : ℝ)| * ε ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hε1 m) (abs_nonneg _)
  · push_neg at hε1
    let T : ℝ := |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) + 1
    have hTpos : 0 < T := by positivity
    have hTm : |(n : ℝ)| < T ^ m := by
      have hpow : (|(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) ^ m = |(n : ℝ)| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [one_div_mul_cancel hm0, Real.rpow_one]
      calc
        |(n : ℝ)| = (|(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) ^ m := hpow.symm
        _ < T ^ m := by
          apply pow_lt_pow_left₀ (by linarith : |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) < T)
            (by positivity) (by omega)
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        if i = 0 then (Fin.cases (n : ℝ) (fun j' => (p j' : ℝ)) j)
        else if i = j then 1 else 0
    have hB_tri : B.BlockTriangular id := by
      intro i j hij
      dsimp [B]
      have hi0 : i ≠ 0 := by
        intro hi
        subst hi
        exact Nat.not_lt_zero _ hij
      have hij_ne : i ≠ j := ne_of_gt hij
      simp [hi0, hij_ne]
    have hB_det : B.det = (n : ℝ) := by
      rw [Matrix.det_of_upperTriangular hB_tri, Fin.prod_univ_succ]
      have h0 : B 0 0 = (n : ℝ) := by simp [B]
      have hrest : ∏ i : Fin m, B i.succ i.succ = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp [B, Fin.succ_ne_zero]
      rw [h0, hrest, mul_one]
    have hB_ne : B.det ≠ 0 := by
      rw [hB_det]
      exact Int.cast_ne_zero.mpr hn0
    let bounds : Fin (m + 1) → ℝ := Fin.cons 1 (fun _ => T)
    have hbounds : ∀ i, 0 < bounds i := fun i => by
      refine Fin.cases ?_ ?_ i <;> simp [bounds, hTpos]
    have hvol : |B.det| < ∏ i, bounds i := by
      rw [hB_det, Fin.prod_univ_succ]
      simpa [bounds] using hTm
    obtain ⟨z, hz0, hzbounds⟩ :=
      minkowski_Z_box (m + 1) (by omega) B hB_ne bounds hbounds hvol
    have hz0_int : (z 0 : ℤ) * n + ∑ j : Fin m, z j.succ * p j = 0 := by
      have h0 := hzbounds 0
      have hmul0 : (B.mulVec (fun j => (z j : ℝ))) 0 =
          (z 0 : ℝ) * (n : ℝ) + ∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, ↓reduceIte]
        rw [Fin.sum_univ_succ]
        simp [Fin.cases_zero, Fin.cases_succ, mul_comm]
      rw [hmul0, show bounds 0 = 1 from rfl] at h0
      have hint : |((z 0 * n + ∑ j : Fin m, z j.succ * p j : ℤ) : ℝ)| < 1 := by
        push_cast
        exact h0
      have hlt : |z 0 * n + ∑ j : Fin m, z j.succ * p j| < 1 := by exact_mod_cast hint
      exact Int.abs_lt_one_iff.mp hlt
    let q : Fin d → ℤ := fun i => z (Fin.cast hd_eq i)
    have hq0 : q ≠ 0 := by
      intro h
      apply hz0
      ext i
      have := congrFun h (Fin.cast hd_eq.symm i)
      simpa [q] using this
    have hrpow1 : 1 ≤ |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.one_le_rpow h1n (by positivity)
    have hq_tail : ∀ j : Fin m, |(z j.succ : ℝ)| ≤ 2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) := by
      intro j
      have hj := hzbounds j.succ
      have hmulj : (B.mulVec (fun k => (z k : ℝ))) j.succ = (z j.succ : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply]
        rw [Finset.sum_eq_single j.succ]
        · simp [Fin.succ_ne_zero]
        · intro k _ hkj
          simp [Fin.succ_ne_zero, hkj.symm]
        · intro hk
          exact False.elim (hk (Finset.mem_univ _))
      rw [hmulj, show bounds j.succ = T from rfl] at hj
      linarith
    have hα_le : ∀ j : Fin m, α j ≤ 2 := by
      intro j
      dsimp [α]
      calc
        (2 : ℝ) ^ ((j.val + 1 : ℝ) / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one (by positivity)]
          have : j.val + 1 ≤ d := by omega
          exact_mod_cast this
        _ = 2 := Real.rpow_one 2
    have hp_le : ∀ j : Fin m, |(p j : ℝ)| ≤ 3 * |(n : ℝ)| := by
      intro j
      have hα0 : 0 ≤ α j := Real.rpow_nonneg (by norm_num) _
      have hj := happrox j
      have hsub := abs_sub_abs_le_abs_sub (p j : ℝ) ((n : ℝ) * α j)
      rw [abs_sub_comm] at hj
      have hna : |(n : ℝ) * α j| ≤ 2 * |(n : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hα0]
        nlinarith [hα_le j, abs_nonneg (n : ℝ)]
      linarith
    let T_q : ℝ := 6 * (m : ℝ) * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))
    have hT_q : 0 < T_q := by positivity
    have hz0_le : |(z 0 : ℝ)| ≤ T_q := by
      have hmul : |(z 0 : ℝ)| * |(n : ℝ)| = |∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ)| := by
        rw [← abs_mul]
        have heq : (z 0 : ℝ) * (n : ℝ) = -∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ) := by
          have : ((z 0 * n + ∑ j : Fin m, z j.succ * p j : ℤ) : ℝ) = 0 := by
            exact_mod_cast hz0_int
          push_cast at this
          linarith
        rw [heq, abs_neg]
      have hsum_le : |∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ)| ≤ T_q * |(n : ℝ)| := by
        calc
          |∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ)|
              ≤ ∑ j : Fin m, |(z j.succ : ℝ) * (p j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin m, (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * (3 * |(n : ℝ)|) := by
                apply Finset.sum_le_sum
                intro j _
                rw [abs_mul]
                exact mul_le_mul (hq_tail j) (hp_le j) (abs_nonneg _) (by positivity)
          _ = T_q * |(n : ℝ)| := by
                simp [T_q]
                ring
      rw [← hmul] at hsum_le
      exact le_of_mul_le_mul_right hsum_le (by linarith)
    have hq_all : ∀ k : Fin d, |(q k : ℝ)| ≤ T_q := by
      intro k
      have hk_eq : Fin.cast hd_eq k = 0 ∨ ∃ j : Fin m, Fin.cast hd_eq k = j.succ :=
        Fin.eq_zero_or_eq_succ _
      rcases hk_eq with h0 | ⟨j, hj⟩
      · simp only [q, h0]
        exact hz0_le
      · simp only [q, hj]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
        exact (hq_tail j).trans (by nlinarith [Real.rpow_nonneg (abs_nonneg (n : ℝ)) ((1 : ℝ) / m)])
    have hlin_bound := hlin q T_q hq0 hT_q hq_all
    have hcancel : (∑ k : Fin d, (q k : ℝ) * (2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ))) =
        (n : ℝ)⁻¹ * ∑ j : Fin m, (z j.succ : ℝ) * ((n : ℝ) * α j - (p j : ℝ)) := by
      have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      have hz0_R : (z 0 : ℝ) * (n : ℝ) + ∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ) = 0 := by
        exact_mod_cast hz0_int
      have hsplit : (∑ k : Fin d, (q k : ℝ) * (2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ))) =
          (z 0 : ℝ) + ∑ j : Fin m, (z j.succ : ℝ) * α j := by
        rw [← Equiv.sum_comp (Fin.castOrderIso hd_eq).toEquiv.symm]
        rw [Fin.sum_univ_succ]
        congr 1
        · simp [q]
        · apply Finset.sum_congr rfl
          intro j _
          simp [q, α]
      rw [hsplit]
      have hz0_eq : (z 0 : ℝ) * (n : ℝ) = -∑ j : Fin m, (z j.succ : ℝ) * (p j : ℝ) := by linarith
      have hcomm : ∑ x : Fin m, (z x.succ : ℝ) * ((n : ℝ) * α x) =
          ∑ x : Fin m, (z x.succ : ℝ) * α x * (n : ℝ) := by
        apply Finset.sum_congr rfl
        intro x _; ring
      field_simp [hnR]
      rw [add_mul, hz0_eq, Finset.sum_mul, ← hcomm]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have hQbound : |∑ k : Fin d, (q k : ℝ) * (2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ))| ≤
        |(n : ℝ)|⁻¹ * ((m : ℝ) * (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε) := by
      rw [hcancel, abs_mul, abs_inv]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
      calc
        |∑ j : Fin m, (z j.succ : ℝ) * ((n : ℝ) * α j - (p j : ℝ))|
            ≤ ∑ j : Fin m, |(z j.succ : ℝ) * ((n : ℝ) * α j - (p j : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin m, (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε := by
              apply Finset.sum_le_sum
              intro j _
              rw [abs_mul]
              exact mul_le_mul (hq_tail j) (happrox j) (abs_nonneg _) (by positivity)
        _ = (m : ℝ) * (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε := by
              simp; ring
    have hTq_pow : T_q ^ m = (6 * (m : ℝ)) ^ m * |(n : ℝ)| := by
      dsimp [T_q]
      rw [mul_pow, ← Real.rpow_natCast (|(n : ℝ)| ^ _), ← Real.rpow_mul (abs_nonneg _)]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hm0, Real.rpow_one]
    have hcomb : c_lin ≤
        2 * (m : ℝ) * (6 * (m : ℝ)) ^ m * (|(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) * ε) := by
      have h1' : c_lin ≤
          (|(n : ℝ)|⁻¹ * ((m : ℝ) * (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε)) *
            ((6 * (m : ℝ)) ^ m * |(n : ℝ)|) := by
        calc
          c_lin ≤ |∑ k : Fin d, (q k : ℝ) * (2 : ℝ) ^ ((k.val : ℝ) / (d : ℝ))| * T_q ^ m := hlin_bound
          _ ≤ (|(n : ℝ)|⁻¹ * ((m : ℝ) * (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε)) *
                ((6 * (m : ℝ)) ^ m * |(n : ℝ)|) := by
              rw [← hTq_pow]
              exact mul_le_mul_of_nonneg_right hQbound (pow_nonneg hT_q.le m)
      have hn0' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn0)
      have hsimp : (|(n : ℝ)|⁻¹ * ((m : ℝ) * (2 * |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ))) * ε)) *
            ((6 * (m : ℝ)) ^ m * |(n : ℝ)|) =
          2 * (m : ℝ) * (6 * (m : ℝ)) ^ m * (|(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) * ε) := by
        field_simp [hn0']
      linarith
    have hbase : c_lin / (2 * (m : ℝ) * (6 * (m : ℝ)) ^ m) ≤
        |(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) * ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hbase m
    have hrpow : (|(n : ℝ)| ^ ((1 : ℝ) / (m : ℝ)) * ε) ^ m = |(n : ℝ)| * ε ^ m := by
      rw [mul_pow, ← Real.rpow_natCast (|(n : ℝ)| ^ _), ← Real.rpow_mul (abs_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    rw [hrpow] at hpow
    exact (min_le_right _ _).trans hpow

lemma bezout_extend :
    ∀ r : ℕ, 1 ≤ r → ∀ z : Fin r → ℤ,
      Finset.univ.gcd (fun i => (z i).natAbs) = 1 →
      ∃ U : Matrix (Fin r) (Fin r) ℤ,
        |U.det| = 1 ∧ U.mulVec (fun i => if i.val = 0 then 1 else 0) = z := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ z hgcd
    by_cases hr0 : r = 0
    · subst hr0
      have hz0 : |z 0| = 1 := by
        have h1 : (z 0).natAbs = 1 := by simpa using hgcd
        rcases Int.natAbs_eq (z 0) with hpos | hneg
        · rw [h1] at hpos; simp [hpos]
        · rw [h1] at hneg; simp [hneg]
      refine ⟨Matrix.of fun _ _ => z 0, ?_, ?_⟩
      · simpa [Matrix.det_fin_one] using hz0
      · ext i; fin_cases i; simp [Matrix.mulVec, dotProduct]
    · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      let g : ℕ := Finset.univ.gcd (fun i : Fin (m' + 1) => (z i.succ).natAbs)
      by_cases hg0 : g = 0
      · have hzs : ∀ i : Fin (m' + 1), z i.succ = 0 := by
          intro i
          have h0 := (Finset.gcd_eq_zero_iff).mp hg0 i (Finset.mem_univ i)
          exact Int.natAbs_eq_zero.mp h0
        have hz0 : |z 0| = 1 := by
          have h1 : (z 0).natAbs = 1 := by
            have h1div : Finset.univ.gcd (fun i => (z i).natAbs) ∣ (z 0).natAbs :=
              Finset.gcd_dvd (Finset.mem_univ (0 : Fin (m' + 2)))
            rw [hgcd] at h1div
            have hdiv1 : (z 0).natAbs ∣ Finset.univ.gcd (fun i => (z i).natAbs) := by
              refine Finset.dvd_gcd fun i _ => ?_
              refine Fin.cases (dvd_refl _) (fun i' => ?_) i
              rw [hzs i', Int.natAbs_zero]
              exact dvd_zero _
            rw [hgcd] at hdiv1
            exact Nat.dvd_antisymm hdiv1 h1div
          rcases Int.natAbs_eq (z 0) with hpos | hneg
          · rw [h1] at hpos; simp [hpos]
          · rw [h1] at hneg; simp [hneg]
        let U := Matrix.diagonal (Fin.cons (z 0) (fun _ : Fin (m' + 1) => (1 : ℤ)))
        refine ⟨U, ?_, ?_⟩
        · have hdet : U.det = z 0 := by
            rw [Matrix.det_diagonal, Fin.prod_univ_succ]
            simp
          rw [hdet, hz0]
        · ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp [U, Matrix.mulVec_diagonal]
          · simp [U, Matrix.mulVec_diagonal, hzs i']
      · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
        have hdvd_g : ∀ i : Fin (m' + 1), (g : ℤ) ∣ z i.succ := fun i =>
          Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
        let z' : Fin (m' + 1) → ℤ := fun i => z i.succ / (g : ℤ)
        have hgz' : ∀ i : Fin (m' + 1), (g : ℤ) * z' i = z i.succ := fun i =>
          Int.mul_ediv_cancel' (hdvd_g i)
        have hgcd' : Finset.univ.gcd (fun i => (z' i).natAbs) = 1 := by
          let t := Finset.univ.gcd (fun i => (z' i).natAbs)
          have htg : t * g ∣ g := by
            rw [show g = Finset.univ.gcd (fun i : Fin (m' + 1) => (z i.succ).natAbs) from rfl]
            refine Finset.dvd_gcd fun i _ => ?_
            have h1 : t ∣ (z' i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
            have h2 : (z' i).natAbs * g = (z i.succ).natAbs := by
              have := congrArg Int.natAbs (hgz' i)
              rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm] at this
              exact this
            rw [← h2]
            exact Nat.mul_dvd_mul_right h1 g
          have ht1 : t ∣ 1 := Nat.dvd_of_mul_dvd_mul_right hg_pos (by simpa using htg)
          exact Nat.dvd_one.mp ht1
        obtain ⟨U', hU'det, hU'mul⟩ := ih (by omega) z' hgcd'
        have hcop : (z 0).gcd (g : ℤ) = 1 := by
          let d₀ := (z 0).gcd (g : ℤ)
          have hd1 : d₀ ∣ 1 := by
            rw [← hgcd]
            refine Finset.dvd_gcd fun i _ => ?_
            refine Fin.cases ?_ (fun i' => ?_) i
            · exact Int.natCast_dvd.mp (Int.gcd_dvd_left (z 0) (g : ℤ))
            · have hg1 : d₀ ∣ (g : ℤ).natAbs :=
                Int.natCast_dvd.mp (Int.gcd_dvd_right (z 0) (g : ℤ))
              rw [Int.natAbs_natCast] at hg1
              exact hg1.trans (Finset.gcd_dvd (Finset.mem_univ i'))
          exact Nat.dvd_one.mp hd1
        have hbez : (1 : ℤ) = z 0 * (z 0).gcdA (g : ℤ) + (g : ℤ) * (z 0).gcdB (g : ℤ) := by
          have := Int.gcd_eq_gcd_ab (z 0) (g : ℤ)
          rw [hcop] at this
          exact this
        let a := (z 0).gcdA (g : ℤ)
        let b := (z 0).gcdB (g : ℤ)
        let U₁ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ :=
          Matrix.of (Fin.cases (Fin.cases 1 (fun _ => 0)) (fun i' => Fin.cases 0 (fun j' => U' i' j')))
        have hU₁_det : U₁.det = U'.det := by
          rw [Matrix.det_succ_column_zero]
          rw [Fin.sum_univ_succ]
          have h0 : (-1 : ℤ) ^ (0 : Fin (m' + 2)).val * U₁ 0 0 *
              (U₁.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ).det = U'.det := by
            have hsub : U₁.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ = U' := by
              ext i j
              simp [U₁]
            rw [hsub]
            simp [U₁]
          have hrest : ∑ i : Fin (m' + 1), (-1 : ℤ) ^ i.succ.val * U₁ i.succ 0 *
              (U₁.submatrix i.succ.succAbove Fin.succ).det = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            simp [U₁]
          rw [h0, hrest, add_zero]
        let U₂ : Matrix (Fin (m' + 2)) (Fin (m' + 2)) ℤ :=
          Matrix.of fun i j =>
            if i = 0 ∧ j = 0 then z 0
            else if i = 0 ∧ j = 1 then -b
            else if i = 1 ∧ j = 0 then (g : ℤ)
            else if i = 1 ∧ j = 1 then a
            else if i = j then 1
            else 0
        have h01 : (0 : Fin (m' + 2)) ≠ 1 := Fin.ne_of_lt (by simp [Fin.lt_def])
        have hU₂_det : U₂.det = 1 := by
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
          have hsub0 : U₂.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ =
              Matrix.diagonal (Fin.cases a (fun _ : Fin m' => (1 : ℤ))) := by
            ext i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · change U₂ 1 1 = a
              simp [U₂, h01.symm]
            · change U₂ 1 j'.succ.succ = 0
              have h1j : j'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [U₂, h01.symm, h1j, h1j.symm]
            · change U₂ i'.succ.succ 1 = 0
              have hi1 : i'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp [U₂, hi1, Fin.succ_ne_zero]
            · change U₂ i'.succ.succ j'.succ.succ = _
              have hi0 : i'.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
              have hi1 : i'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have heq : i'.succ.succ = j'.succ.succ ↔ i' = j' := by simp [Fin.ext_iff]
              simp [U₂, hi0, hi1, Matrix.diagonal, heq]
          have hsub1 : U₂.submatrix (1 : Fin (m' + 2)).succAbove Fin.succ =
              Matrix.diagonal (Fin.cases (-b) (fun _ : Fin m' => (1 : ℤ))) := by
            ext i j
            refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
            · have h0_sa : (1 : Fin (m' + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
              change U₂ ((1 : Fin (m' + 2)).succAbove 0) 1 = -b
              simp [U₂, h0_sa, h01]
            · have h0_sa : (1 : Fin (m' + 2)).succAbove 0 = 0 := by simp [Fin.succAbove]
              have h0j : (0 : Fin (m' + 2)) ≠ j'.succ.succ := (Fin.succ_ne_zero _).symm
              have h1j : j'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              change U₂ ((1 : Fin (m' + 2)).succAbove 0) j'.succ.succ = 0
              simp [U₂, h0_sa, h0j, h1j]
            · have hi_sa : (1 : Fin (m' + 2)).succAbove i'.succ = i'.succ.succ := by
                simp [Fin.succAbove, show ¬ (i'.succ.castSucc < (1 : Fin (m' + 2))) by
                  simp [Fin.lt_def]]
              have hi0 : i'.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
              have hi1 : i'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              change U₂ ((1 : Fin (m' + 2)).succAbove i'.succ) 1 = 0
              simp [U₂, hi_sa, hi0, hi1]
            · have hi_sa : (1 : Fin (m' + 2)).succAbove i'.succ = i'.succ.succ := by
                simp [Fin.succAbove, show ¬ (i'.succ.castSucc < (1 : Fin (m' + 2))) by
                  simp [Fin.lt_def]]
              have hi0 : i'.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
              have hi1 : i'.succ.succ ≠ (1 : Fin (m' + 2)) := by
                intro h; have := congrArg Fin.val h; simp at this
              have heq : i'.succ.succ = j'.succ.succ ↔ i' = j' := by simp [Fin.ext_iff]
              change U₂ ((1 : Fin (m' + 2)).succAbove i'.succ) j'.succ.succ = _
              simp [U₂, hi_sa, hi0, hi1, Matrix.diagonal, heq]
          have hd0 : (U₂.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ).det = a := by
            rw [hsub0, Matrix.det_diagonal, Fin.prod_univ_succ]
            simp
          have hd1 : (U₂.submatrix (1 : Fin (m' + 2)).succAbove Fin.succ).det = -b := by
            rw [hsub1, Matrix.det_diagonal, Fin.prod_univ_succ]
            simp
          have hrest : ∑ i : Fin m', (-1 : ℤ) ^ i.succ.succ.val * U₂ i.succ.succ 0 *
              (U₂.submatrix i.succ.succ.succAbove Fin.succ).det = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            have hi0 : i.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
            have hi1 : i.succ.succ ≠ (1 : Fin (m' + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [U₂, hi0, hi1]
          have h0val : U₂ 0 0 = z 0 := by simp [U₂]
          have h1val : U₂ 1 0 = (g : ℤ) := by simp [U₂, h01.symm]
          change (-1 : ℤ) ^ (0 : Fin (m' + 2)).val * U₂ 0 0 *
              (U₂.submatrix (0 : Fin (m' + 2)).succAbove Fin.succ).det +
            ((-1 : ℤ) ^ (1 : Fin (m' + 2)).val * U₂ 1 0 *
              (U₂.submatrix (1 : Fin (m' + 2)).succAbove Fin.succ).det +
              ∑ i : Fin m', (-1 : ℤ) ^ i.succ.succ.val * U₂ i.succ.succ 0 *
                (U₂.submatrix i.succ.succ.succAbove Fin.succ).det) = 1
          rw [h0val, h1val, hd0, hd1, hrest]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, add_zero]
          linarith
        refine ⟨U₁ * U₂, ?_, ?_⟩
        · rw [Matrix.det_mul, hU₁_det, hU₂_det, mul_one, hU'det]
        · rw [← Matrix.mulVec_mulVec]
          have hU₂mul : U₂.mulVec (fun i : Fin (m' + 2) => if i.val = 0 then 1 else 0) =
              Fin.cons (z 0) (fun i' : Fin (m' + 1) => if i'.val = 0 then (g : ℤ) else 0) := by
            ext i
            have hcol0 : ∀ i : Fin (m' + 2),
                U₂.mulVec (fun j => if j.val = 0 then 1 else 0) i = U₂ i 0 := by
              intro i
              simp only [Matrix.mulVec, dotProduct]
              rw [Finset.sum_eq_single (0 : Fin (m' + 2))]
              · simp
              · intro j _ hj0
                have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                simp [this]
              · intro h
                exact False.elim (h (Finset.mem_univ _))
            rw [hcol0]
            refine Fin.cases ?_ (fun i' => ?_) i
            · simp [U₂]
            · refine Fin.cases ?_ (fun i'' => ?_) i'
              · simp [U₂, h01.symm]
              · have hi0 : i''.succ.succ ≠ (0 : Fin (m' + 2)) := Fin.succ_ne_zero _
                have hi1 : i''.succ.succ ≠ (1 : Fin (m' + 2)) := by
                  intro h; have := congrArg Fin.val h; simp at this
                simp [U₂, hi0, hi1]
          rw [hU₂mul]
          ext i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, U₁, Matrix.of_apply,
              Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ]
            simp
          · simp only [Matrix.mulVec, dotProduct]
            rw [Fin.sum_univ_succ]
            simp only [U₁, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
              Fin.cons_succ, zero_mul, zero_add]
            have hU'i := congrFun hU'mul i'
            simp only [Matrix.mulVec, dotProduct] at hU'i
            have hcomm : ∑ x : Fin (m' + 1), U' i' x * (if x.val = 0 then (g : ℤ) else 0) =
                (g : ℤ) * ∑ x : Fin (m' + 1), U' i' x * (if x.val = 0 then 1 else 0) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              split_ifs <;> ring
            rw [hcomm, hU'i, hgz' i']

lemma householder {r : ℕ} (hr : 1 ≤ r) (v : Fin r → ℝ) (hv : v ≠ 0) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      Q.mulVec v = fun i => if i.val = 0 then eucNorm v else 0 := by
  haveI : NeZero r := ⟨by omega⟩
  let n : ℝ := eucNorm v
  have hn : 0 < n := lt_of_le_of_ne (eucNorm_nonneg v) (fun h => hv ((eucNorm_eq_zero_iff v).mp h.symm))
  let u : Fin r → ℝ := n⁻¹ • v
  have hu : eucNorm u = 1 := by
    rw [eucNorm_smul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'
  let e0 : Fin r → ℝ := fun i => if i.val = 0 then 1 else 0
  have he0 : eucNorm e0 = 1 := eucNorm_V hr
  by_cases hue : u = e0
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hv_eq : v = n • e0 := by
      rw [← hue, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rw [Matrix.one_mulVec]
    conv_lhs => rw [hv_eq]
    ext i
    by_cases hi : i = 0 <;> simp [e0, n, hi]
  · let w : Fin r → ℝ := u - e0
    have hw : w ≠ 0 := sub_ne_zero.mpr hue
    let nw2 : ℝ := eucNorm w ^ 2
    have hnw2 : 0 < nw2 := by
      have hnw : 0 < eucNorm w :=
        lt_of_le_of_ne (eucNorm_nonneg w) (fun h => hw ((eucNorm_eq_zero_iff w).mp h.symm))
      exact sq_pos_of_pos hnw
    let W : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => w i * w j
    let Q : Matrix (Fin r) (Fin r) ℝ := 1 - (2 / nw2) • W
    have hQT : Qᵀ = Q := by
      ext i j
      simp [Q, W, Matrix.one_apply, eq_comm, mul_comm]
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hQT]
      change (1 - (2 / nw2) • W) * (1 - (2 / nw2) • W) = 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, W, Matrix.of_apply]
      have hsum : (∑ k : Fin r, (w i * w k) * (w k * w j)) = nw2 * (w i * w j) := by
        have hnw : nw2 = ∑ k : Fin r, w k ^ 2 := eucNorm_sq w
        rw [hnw, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum]
      field_simp [hnw2.ne']
      ring
    refine ⟨Q, hQ, ?_⟩
    have hQu : Q.mulVec u = e0 := by
      have hwu : ∑ j : Fin r, w j * u j = 1 - u 0 := by
        have hu1 : ∑ j : Fin r, u j ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu
          rw [eucNorm_sq] at this
          simpa using this
        have he0u : ∑ j : Fin r, e0 j * u j = u 0 := by
          rw [Finset.sum_eq_single (0 : Fin r)]
          · simp [e0]
          · intro j _ hj0
            simp [e0, hj0]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        calc
          ∑ j : Fin r, w j * u j = ∑ j : Fin r, (u j ^ 2 - e0 j * u j) := by
            apply Finset.sum_congr rfl
            intro j _
            simp [w]
            ring
          _ = (∑ j : Fin r, u j ^ 2) - ∑ j : Fin r, e0 j * u j := by
            rw [Finset.sum_sub_distrib]
          _ = 1 - u 0 := by rw [hu1, he0u]
      have hnw_eq : nw2 = 2 * (1 - u 0) := by
        have hu1 : ∑ j : Fin r, u j ^ 2 = 1 := by
          have := congrArg (· ^ 2) hu
          rw [eucNorm_sq] at this
          simpa using this
        have he1 : ∑ j : Fin r, e0 j ^ 2 = 1 := by
          have := congrArg (· ^ 2) he0
          rw [eucNorm_sq] at this
          simpa using this
        have he0u : ∑ j : Fin r, e0 j * u j = u 0 := by
          rw [Finset.sum_eq_single (0 : Fin r)]
          · simp [e0]
          · intro j _ hj0
            simp [e0, hj0]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        calc
          nw2 = ∑ j : Fin r, (u j - e0 j) ^ 2 := eucNorm_sq w
          _ = ∑ j, (u j ^ 2 - 2 * (e0 j * u j) + e0 j ^ 2) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = ∑ j, u j ^ 2 - 2 * ∑ j, e0 j * u j + ∑ j, e0 j ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 1 - 2 * u 0 + 1 := by rw [hu1, he0u, he1]
          _ = 2 * (1 - u 0) := by ring
      have hQ_mul : Q.mulVec u = u - (2 / nw2) • (W.mulVec u) := by
        simp [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rw [hQ_mul]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, W,
        Matrix.of_apply]
      have hfact : ∑ j : Fin r, w i * w j * u j = w i * ∑ j : Fin r, w j * u j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hfact, hwu]
      have : (2 / nw2) * (w i * (1 - u 0)) = w i := by
        rw [hnw_eq]
        have h1u : 1 - u 0 ≠ 0 := by
          intro h
          rw [h, mul_zero] at hnw_eq
          linarith
        field_simp [h1u]
      rw [this]
      simp [w]
    have hv_eq : v = n • u := by
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hQsmul : Q.mulVec (n • u) = n • Q.mulVec u := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    conv_lhs => rw [hv_eq]
    rw [hQsmul, hQu]
    ext i
    by_cases hi : i = 0 <;> simp [e0, n, hi]

lemma cover_radius_bound :
    ∀ r : ℕ, 1 ≤ r → ∀ (c M : ℝ), 0 < c → 0 < M →
      ∃ R : ℝ, 0 < R ∧
        ∀ (B : Matrix (Fin r) (Fin r) ℝ), |B.det| ≤ M → B.det ≠ 0 →
          (∀ z : Fin r → ℤ, z ≠ 0 → c ≤ eucNorm (B.mulVec (fun j => (z j : ℝ)))) →
          ∀ y : Fin r → ℝ, ∃ z : Fin r → ℤ, eucNorm (y - B.mulVec (fun j => (z j : ℝ))) ≤ R := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ c M hc hM
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨M / 2 + 1, by positivity, ?_⟩
      intro B hBM hBdet _ y
      have hB00 : B 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using hBdet
      obtain ⟨k, hk⟩ := exists_int_abs_sub_le_half (y 0 / B 0 0)
      refine ⟨fun _ => k, ?_⟩
      have hdiff : eucNorm (y - B.mulVec (fun j => ((fun _ : Fin 1 => k) j : ℝ))) =
          |y 0 - B 0 0 * (k : ℝ)| := by
        unfold eucNorm
        simp [Matrix.mulVec, dotProduct, Real.sqrt_sq_eq_abs]
      rw [hdiff]
      have hmul : |y 0 - B 0 0 * (k : ℝ)| = |B 0 0| * |y 0 / B 0 0 - (k : ℝ)| := by
        rw [← abs_mul]
        congr 1
        field_simp [hB00]
      rw [hmul]
      have hBabs : |B 0 0| ≤ M := by simpa [Matrix.det_fin_one] using hBM
      nlinarith [abs_nonneg (B 0 0)]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      let S₀ : ℝ := M ^ ((1 : ℝ) / ((r + 1 : ℕ) : ℝ)) + 1
      have hS₀ : 0 < S₀ := by positivity
      let bound_short : ℝ := Real.sqrt (r + 1) * S₀
      let c' : ℝ := (Real.sqrt 3 / 2) * c
      let M' : ℝ := M / c
      have hc' : 0 < c' := by positivity
      have hM' : 0 < M' := by positivity
      obtain ⟨R', hR'pos, hR'⟩ := ih hr1 c' M' hc' hM'
      let R : ℝ := Real.sqrt (R' ^ 2 + (bound_short / 2) ^ 2) + 1
      refine ⟨R, by positivity, ?_⟩
      intro B hBM hBdet hBmin y
      -- Step 1: Minkowski gives nonzero `z₀` with `eucNorm (B *ᵥ z₀) ≤ bound_short`.
      have hvol : |B.det| < ∏ _i : Fin (r + 1), S₀ := by
        have hS₀pow : M < S₀ ^ (r + 1) := by
          have hpow : (M ^ ((1 : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) = M := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
            have h0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [one_div_mul_cancel h0, Real.rpow_one]
          calc
            M = (M ^ ((1 : ℝ) / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) := hpow.symm
            _ < S₀ ^ (r + 1) :=
              pow_lt_pow_left₀ (by linarith : M ^ ((1 : ℝ) / ((r + 1 : ℕ) : ℝ)) < S₀)
                (by positivity) (by omega)
        calc
          |B.det| ≤ M := hBM
          _ < S₀ ^ (r + 1) := hS₀pow
          _ = ∏ _i : Fin (r + 1), S₀ := by simp
      obtain ⟨z₀, hz₀_ne, hz₀_box⟩ :=
        minkowski_Z_box (r + 1) (by omega) B hBdet (fun _ => S₀) (fun _ => hS₀) hvol
      have hz₀_norm : eucNorm (B.mulVec (fun j => (z₀ j : ℝ))) ≤ bound_short := by
        dsimp [bound_short]
        simpa [Nat.cast_add, Nat.cast_one] using
          eucNorm_le_sqrt_mul_max (B.mulVec (fun j => (z₀ j : ℝ))) S₀ hS₀.le
            (fun i => (hz₀_box i).le)
      -- Step 2: Minimize `eucNorm (B *ᵥ z)` over a finite box in `ℤ^(r+1) \ {0}`.
      let C_inv : ℝ := ∑ i : Fin (r + 1), ∑ j : Fin (r + 1), |B⁻¹ i j|
      let K : ℤ := (Nat.ceil (C_inv * bound_short) : ℤ) + 1
      let boxZ : Finset (Fin (r + 1) → ℤ) :=
        Fintype.piFinset (fun _ => Finset.Icc (-K) K)
      let cand : Finset (Fin (r + 1) → ℤ) :=
        boxZ.filter (fun z => z ≠ 0 ∧ eucNorm (B.mulVec (fun j => (z j : ℝ))) ≤ bound_short)
      have hz_in_box : ∀ z : Fin (r + 1) → ℤ,
          eucNorm (B.mulVec (fun j => (z j : ℝ))) ≤ bound_short → z ∈ boxZ := by
        intro z hz
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_Icc]
        have hBi : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hBdet)
        have hzi : (z i : ℝ) = (B⁻¹.mulVec (B.mulVec (fun j => (z j : ℝ)))) i := by
          rw [Matrix.mulVec_mulVec, hBi, Matrix.one_mulVec]
        have hle : |(z i : ℝ)| ≤ (K : ℝ) := by
          rw [hzi]
          simp only [Matrix.mulVec, dotProduct]
          calc
            |∑ j : Fin (r + 1), B⁻¹ i j * (B.mulVec (fun k => (z k : ℝ))) j|
                ≤ ∑ j : Fin (r + 1), |B⁻¹ i j * (B.mulVec (fun k => (z k : ℝ))) j| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Fin (r + 1), |B⁻¹ i j| * bound_short := by
                  apply Finset.sum_le_sum
                  intro j _
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left ((abs_apply_le_eucNorm _ j).trans hz) (abs_nonneg _)
            _ = (∑ j : Fin (r + 1), |B⁻¹ i j|) * bound_short := by rw [Finset.sum_mul]
            _ ≤ C_inv * bound_short := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact Finset.single_le_sum
                    (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (B⁻¹ a b))
                    (Finset.mem_univ i)
            _ ≤ (K : ℝ) := by
                  have hceil := Nat.le_ceil (C_inv * bound_short)
                  have : (Nat.ceil (C_inv * bound_short) : ℝ) ≤ (K : ℝ) := by
                    dsimp [K]
                    push_cast
                    linarith
                  exact hceil.trans this
        have hleZ : |z i| ≤ K := by exact_mod_cast hle
        exact abs_le.mp hleZ
      have hcand_ne : cand.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨hz_in_box z₀ hz₀_norm, hz₀_ne, hz₀_norm⟩⟩
      obtain ⟨z₁, hz₁_mem, hz₁_min⟩ :=
        cand.exists_min_image (fun z => eucNorm (B.mulVec (fun j => (z j : ℝ)))) hcand_ne
      rcases Finset.mem_filter.mp hz₁_mem with ⟨_, hz₁_ne, hz₁_le⟩
      let v₁ : Fin (r + 1) → ℝ := B.mulVec (fun j => (z₁ j : ℝ))
      have hv₁_min : c ≤ eucNorm v₁ := hBmin z₁ hz₁_ne
      have hv₁_ne : v₁ ≠ 0 := by
        intro h
        have : c ≤ 0 := by simpa [v₁, h, eucNorm_zero] using hv₁_min
        linarith
      -- Step 3: `z₁` is primitive.
      have hz₁_gcd : Finset.univ.gcd (fun i => (z₁ i).natAbs) = 1 := by
        let g := Finset.univ.gcd (fun i => (z₁ i).natAbs)
        by_contra hg1
        have hg0 : g ≠ 0 := by
          intro h
          apply hz₁_ne
          ext i
          have h0 := (Finset.gcd_eq_zero_iff).mp h i (Finset.mem_univ i)
          exact Int.natAbs_eq_zero.mp h0
        have hg_gt1 : 1 < g := by omega
        let z₁' : Fin (r + 1) → ℤ := fun i => z₁ i / (g : ℤ)
        have hgz' : ∀ i, (g : ℤ) * z₁' i = z₁ i := fun i =>
          Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i)))
        have hz₁'_ne : z₁' ≠ 0 := by
          intro h
          apply hz₁_ne
          ext i
          rw [← hgz' i, h, Pi.zero_apply, mul_zero]
        have hv₁'_eq : B.mulVec (fun j => (z₁' j : ℝ)) = ((g : ℝ)⁻¹) • v₁ := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v₁]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hj : (z₁ j : ℝ) = (g : ℝ) * (z₁' j : ℝ) := by exact_mod_cast (hgz' j).symm
          rw [hj]
          have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
          field_simp [hgR]
        have hv₁'_norm : eucNorm (B.mulVec (fun j => (z₁' j : ℝ))) = eucNorm v₁ / (g : ℝ) := by
          rw [hv₁'_eq, eucNorm_smul, abs_of_nonneg (by positivity), div_eq_inv_mul]
        have hgR : (1 : ℝ) < (g : ℝ) := by exact_mod_cast hg_gt1
        have hv₁'_lt : eucNorm (B.mulVec (fun j => (z₁' j : ℝ))) < eucNorm v₁ := by
          rw [hv₁'_norm]
          exact div_lt_self (lt_of_lt_of_le hc hv₁_min) hgR
        have hv₁'_le : eucNorm (B.mulVec (fun j => (z₁' j : ℝ))) ≤ bound_short :=
          hv₁'_lt.le.trans hz₁_le
        have hmem' : z₁' ∈ cand := Finset.mem_filter.mpr ⟨hz_in_box z₁' hv₁'_le, hz₁'_ne, hv₁'_le⟩
        have hle := hz₁_min z₁' hmem'
        linarith
      -- Step 4 & 5: Bezout extension `U` and Householder `Q`.
      obtain ⟨U, hUdet, hUmul⟩ := bezout_extend (r + 1) (by omega) z₁ hz₁_gcd
      obtain ⟨Q, hQ, hQmul⟩ := householder (by omega : 1 ≤ r + 1) v₁ hv₁_ne
      let U_real : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := U.map Int.cast
      let B'' : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Q * B * U_real
      have hQdet : |Q.det| = 1 := by
        rw [Matrix.mem_orthogonalGroup_iff] at hQ
        have hsq : Q.det ^ 2 = 1 := by
          have := congrArg Matrix.det hQ
          rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
          linarith
        exact sq_eq_one_iff.mp hsq |> fun h => by rcases h with h | h <;> simp [h]
      have hUreal_det : |U_real.det| = 1 := by
        have : U_real.det = (U.det : ℝ) := by
          change ((Int.castRingHom ℝ).mapMatrix U).det = (Int.castRingHom ℝ) U.det
          exact (RingHom.map_det (Int.castRingHom ℝ) U).symm
        rw [this]
        exact_mod_cast hUdet
      have hB''det : |B''.det| = |B.det| := by
        simp only [B'', Matrix.det_mul, abs_mul, hQdet, hUreal_det, one_mul, mul_one]
      have hB''_col0 : ∀ i : Fin (r + 1), B'' i 0 = if i.val = 0 then eucNorm v₁ else 0 := by
        intro i
        have hcol : B'' i 0 = (B''.mulVec (fun j => if j.val = 0 then (1 : ℝ) else 0)) i := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single (0 : Fin (r + 1))]
          · simp
          · intro j _ hj0
            have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            simp [this]
          · intro h
            exact False.elim (h (Finset.mem_univ _))
        rw [hcol]
        have hUmul_real : U_real.mulVec (fun j => if j.val = 0 then (1 : ℝ) else 0) =
            fun j => (z₁ j : ℝ) := by
          ext j
          have := congrArg (fun x : ℤ => (x : ℝ)) (congrFun hUmul j)
          simpa [U_real, Matrix.mulVec, dotProduct] using this
        dsimp [B'']
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUmul_real]
        exact congrFun hQmul i
      let B_sub : Matrix (Fin r) (Fin r) ℝ := B''.submatrix Fin.succ Fin.succ
      have hB''_det_eq : B''.det = eucNorm v₁ * B_sub.det := by
        rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have h0 : (-1 : ℝ) ^ (0 : Fin (r + 1)).val * B'' 0 0 *
            (B''.submatrix (0 : Fin (r + 1)).succAbove Fin.succ).det = eucNorm v₁ * B_sub.det := by
          have hsub : B''.submatrix (0 : Fin (r + 1)).succAbove Fin.succ = B_sub := rfl
          rw [hB''_col0 0, hsub]
          simp
        have hrest : ∑ i : Fin r, (-1 : ℝ) ^ i.succ.val * B'' i.succ 0 *
            (B''.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hB''_col0 i.succ]
          simp
        rw [h0, hrest, add_zero]
      have hBsub_det_ne : B_sub.det ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hB''_det_eq
        have : |B.det| = 0 := by rw [← hB''det, hB''_det_eq, abs_zero]
        exact hBdet (abs_eq_zero.mp this)
      have hBsub_det_le : |B_sub.det| ≤ M' := by
        have h1 : |B.det| = eucNorm v₁ * |B_sub.det| := by
          rw [← hB''det, hB''_det_eq, abs_mul, abs_of_nonneg (eucNorm_nonneg v₁)]
        have hv1pos : 0 < eucNorm v₁ := lt_of_lt_of_le hc hv₁_min
        rw [le_div_iff₀ hc]
        calc
          |B_sub.det| * c ≤ |B_sub.det| * eucNorm v₁ :=
            mul_le_mul_of_nonneg_left hv₁_min (abs_nonneg _)
          _ = |B.det| := by rw [h1, mul_comm]
          _ ≤ M := hBM
      -- Step 6: Lower bound on `B_sub *ᵥ z'`.
      have hBsub_min : ∀ z' : Fin r → ℤ, z' ≠ 0 →
          c' ≤ eucNorm (B_sub.mulVec (fun j => (z' j : ℝ))) := by
        intro z' hz'0
        let tail0 : ℝ := ∑ j : Fin r, B'' 0 j.succ * (z' j : ℝ)
        obtain ⟨k, hk⟩ := exists_int_abs_sub_le_half (-(tail0 / eucNorm v₁))
        let z : Fin (r + 1) → ℤ := Fin.cons k z'
        have hz0 : z ≠ 0 := by
          intro h
          apply hz'0
          ext j
          have := congrFun h j.succ
          simpa [z] using this
        have hUz0 : U.mulVec z ≠ 0 := by
          intro hUz
          have hmul := congrArg (U.adjugate.mulVec) hUz
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero] at hmul
          have hdet_ne1 : U.det ≠ 0 := by
            intro h
            rw [h, abs_zero] at hUdet
            norm_num at hUdet
          apply hz0
          ext i
          have hi := congrFun hmul i
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply] at hi
          exact (mul_eq_zero.mp hi).resolve_left hdet_ne1
        have hlower : eucNorm v₁ ≤ eucNorm (B''.mulVec (fun j => (z j : ℝ))) := by
          have hnorm_eq : eucNorm (B''.mulVec (fun j => (z j : ℝ))) =
              eucNorm (B.mulVec (fun j => ((U.mulVec z) j : ℝ))) := by
            have hUzR : U_real.mulVec (fun j => (z j : ℝ)) = fun j => ((U.mulVec z) j : ℝ) := by
              ext i
              simp [U_real, Matrix.mulVec, dotProduct]
            dsimp [B'']
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUzR]
            exact eucNorm_orthogonal_mulVec hQ _
          rw [hnorm_eq]
          have hUz_norm_le : eucNorm (B.mulVec (fun j => ((U.mulVec z) j : ℝ))) < eucNorm v₁ →
              False := by
            intro hlt
            have hle_b : eucNorm (B.mulVec (fun j => ((U.mulVec z) j : ℝ))) ≤ bound_short :=
              hlt.le.trans hz₁_le
            have hmem : U.mulVec z ∈ cand :=
              Finset.mem_filter.mpr ⟨hz_in_box (U.mulVec z) hle_b, hUz0, hle_b⟩
            have hmin := hz₁_min (U.mulVec z) hmem
            linarith
          by_contra hlt
          push_neg at hlt
          exact hUz_norm_le hlt
        have hsplit_sq : eucNorm (B''.mulVec (fun j => (z j : ℝ))) ^ 2 =
            (eucNorm v₁ * (k : ℝ) + tail0) ^ 2 + eucNorm (B_sub.mulVec (fun j => (z' j : ℝ))) ^ 2 := by
          rw [eucNorm_sq, eucNorm_sq, Fin.sum_univ_succ]
          have h0 : (B''.mulVec (fun j => (z j : ℝ))) 0 = eucNorm v₁ * (k : ℝ) + tail0 := by
            simp only [Matrix.mulVec, dotProduct]
            rw [Fin.sum_univ_succ]
            simp only [z, Fin.cons_zero, Fin.cons_succ, hB''_col0 0, Fin.val_zero, ↓reduceIte,
              tail0]
          have hrest : ∀ i : Fin r,
              (B''.mulVec (fun j => (z j : ℝ))) i.succ =
                (B_sub.mulVec (fun j => (z' j : ℝ))) i := by
            intro i
            simp only [Matrix.mulVec, dotProduct]
            rw [Fin.sum_univ_succ]
            simp only [z, Fin.cons_zero, Fin.cons_succ, hB''_col0 i.succ]
            simp [B_sub]
          simp_rw [h0, hrest]
        have hk_bound : |eucNorm v₁ * (k : ℝ) + tail0| ≤ eucNorm v₁ / 2 := by
          have hv1pos : 0 < eucNorm v₁ := lt_of_lt_of_le hc hv₁_min
          have hmul : |eucNorm v₁ * (k : ℝ) + tail0| =
              eucNorm v₁ * |-(tail0 / eucNorm v₁) - (k : ℝ)| := by
            have hrew : eucNorm v₁ * (k : ℝ) + tail0 =
                -(eucNorm v₁ * (-(tail0 / eucNorm v₁) - (k : ℝ))) := by
              field_simp [hv1pos.ne']
              ring
            rw [hrew, abs_neg, abs_mul, abs_of_pos hv1pos]
          rw [hmul]
          nlinarith
        have hsq_bound : (eucNorm v₁ * (k : ℝ) + tail0) ^ 2 ≤ (eucNorm v₁ / 2) ^ 2 := by
          rw [← sq_abs (eucNorm v₁ * (k : ℝ) + tail0), ← sq_abs (eucNorm v₁ / 2)]
          rw [abs_of_nonneg (div_nonneg (eucNorm_nonneg v₁) (by norm_num))]
          exact pow_le_pow_left₀ (abs_nonneg _) hk_bound 2
        have hsub_sq : (Real.sqrt 3 / 2 * eucNorm v₁) ^ 2 ≤
            eucNorm (B_sub.mulVec (fun j => (z' j : ℝ))) ^ 2 := by
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have h1 : eucNorm v₁ ^ 2 ≤ eucNorm (B''.mulVec (fun j => (z j : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (eucNorm_nonneg _) hlower 2
          nlinarith [hsplit_sq, hsq_bound, hsq3]
        have hsub_le : Real.sqrt 3 / 2 * eucNorm v₁ ≤ eucNorm (B_sub.mulVec (fun j => (z' j : ℝ))) := by
          rw [← Real.sqrt_sq (mul_nonneg (by positivity) (eucNorm_nonneg v₁)),
            ← Real.sqrt_sq (eucNorm_nonneg (B_sub.mulVec (fun j => (z' j : ℝ))))]
          exact Real.sqrt_le_sqrt hsub_sq
        calc
          c' = (Real.sqrt 3 / 2) * c := rfl
          _ ≤ (Real.sqrt 3 / 2) * eucNorm v₁ :=
            mul_le_mul_of_nonneg_left hv₁_min (by positivity)
          _ ≤ eucNorm (B_sub.mulVec (fun j => (z' j : ℝ))) := hsub_le
      -- Step 7: Apply IH to `B_sub` and lift back.
      let Qy : Fin (r + 1) → ℝ := Q.mulVec y
      let y' : Fin r → ℝ := fun i => Qy i.succ
      obtain ⟨z', hz'⟩ := hR' B_sub hBsub_det_le hBsub_det_ne hBsub_min y'
      let tail_y : ℝ := ∑ j : Fin r, B'' 0 j.succ * (z' j : ℝ)
      obtain ⟨k, hk⟩ := exists_int_abs_sub_le_half ((Qy 0 - tail_y) / eucNorm v₁)
      let z_fin : Fin (r + 1) → ℤ := Fin.cons k z'
      refine ⟨U.mulVec z_fin, ?_⟩
      have hUzR : U_real.mulVec (fun j => (z_fin j : ℝ)) = fun j => ((U.mulVec z_fin) j : ℝ) := by
        ext i
        simp [U_real, Matrix.mulVec, dotProduct]
      have hnorm_Q : eucNorm (y - B.mulVec (fun j => ((U.mulVec z_fin) j : ℝ))) =
          eucNorm (Qy - B''.mulVec (fun j => (z_fin j : ℝ))) := by
        rw [← eucNorm_orthogonal_mulVec hQ]
        congr 1
        rw [Matrix.mulVec_sub]
        dsimp [Qy, B'']
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUzR]
      rw [hnorm_Q]
      have hcoord0 : |Qy 0 - (B''.mulVec (fun j => (z_fin j : ℝ))) 0| ≤ bound_short / 2 := by
        have h0 : (B''.mulVec (fun j => (z_fin j : ℝ))) 0 = eucNorm v₁ * (k : ℝ) + tail_y := by
          simp only [Matrix.mulVec, dotProduct]
          rw [Fin.sum_univ_succ]
          simp only [z_fin, Fin.cons_zero, Fin.cons_succ, hB''_col0 0, Fin.val_zero, ↓reduceIte,
            tail_y]
        rw [h0]
        have hv1pos : 0 < eucNorm v₁ := lt_of_lt_of_le hc hv₁_min
        have hmul : |Qy 0 - (eucNorm v₁ * (k : ℝ) + tail_y)| =
            eucNorm v₁ * |(Qy 0 - tail_y) / eucNorm v₁ - (k : ℝ)| := by
          have hrew : Qy 0 - (eucNorm v₁ * (k : ℝ) + tail_y) =
              eucNorm v₁ * ((Qy 0 - tail_y) / eucNorm v₁ - (k : ℝ)) := by
            field_simp [hv1pos.ne']
            ring
          rw [hrew, abs_mul, abs_of_pos hv1pos]
        rw [hmul]
        calc
          eucNorm v₁ * |(Qy 0 - tail_y) / eucNorm v₁ - (k : ℝ)|
              ≤ eucNorm v₁ * (1 / 2) := mul_le_mul_of_nonneg_left hk (eucNorm_nonneg _)
          _ ≤ bound_short / 2 := by linarith
      have htail_diff : ∀ i : Fin r,
          Qy i.succ - (B''.mulVec (fun j => (z_fin j : ℝ))) i.succ =
            (y' - B_sub.mulVec (fun j => (z' j : ℝ))) i := by
        intro i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_succ]
        simp only [z_fin, Fin.cons_zero, Fin.cons_succ, hB''_col0 i.succ]
        simp [B_sub, y']
      have hsq_total : eucNorm (Qy - B''.mulVec (fun j => (z_fin j : ℝ))) ^ 2 ≤
          R' ^ 2 + (bound_short / 2) ^ 2 := by
        rw [eucNorm_sq, Fin.sum_univ_succ]
        have hsq0 : (Qy 0 - (B''.mulVec (fun j => (z_fin j : ℝ))) 0) ^ 2 ≤ (bound_short / 2) ^ 2 := by
          have hbs : 0 ≤ bound_short / 2 := by linarith [eucNorm_nonneg v₁]
          rw [← sq_abs (Qy 0 - _), ← sq_abs (bound_short / 2), abs_of_nonneg hbs]
          exact pow_le_pow_left₀ (abs_nonneg _) hcoord0 2
        have hsq_tail : (∑ i : Fin r, (Qy i.succ - (B''.mulVec (fun j => (z_fin j : ℝ))) i.succ) ^ 2) ≤
            R' ^ 2 := by
          simp_rw [htail_diff]
          rw [← eucNorm_sq]
          exact pow_le_pow_left₀ (eucNorm_nonneg _) hz' 2
        have h0eq : (Qy - B''.mulVec (fun j => (z_fin j : ℝ))) 0 =
            Qy 0 - (B''.mulVec (fun j => (z_fin j : ℝ))) 0 := rfl
        have hieq : ∀ i : Fin r, (Qy - B''.mulVec (fun j => (z_fin j : ℝ))) i.succ =
            Qy i.succ - (B''.mulVec (fun j => (z_fin j : ℝ))) i.succ := fun _ => rfl
        simp_rw [h0eq, hieq]
        linarith
      calc
        eucNorm (Qy - B''.mulVec (fun j => (z_fin j : ℝ)))
            = Real.sqrt (eucNorm (Qy - B''.mulVec (fun j => (z_fin j : ℝ))) ^ 2) :=
              (Real.sqrt_sq (eucNorm_nonneg _)).symm
        _ ≤ Real.sqrt (R' ^ 2 + (bound_short / 2) ^ 2) := Real.sqrt_le_sqrt hsq_total
        _ ≤ R := by dsimp [R]; linarith

end MinkowskiAndCovering

section MainTheorem

lemma solve_dim_one :
    ∃ (k : ℕ) (A : Fin k → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ j, A j ∈ Matrix.orthogonalGroup (Fin 1) ℝ) ∧
      ∃ B : ℝ, ∀ x : Fin 1 → ℝ, ∃ n : ℕ,
        OMA.S_mo_74046.eucDist x (OMA.S_mo_74046.point A n) ≤ B := by
  refine ⟨1, fun _ => (-1 : Matrix (Fin 1) (Fin 1) ℝ), ?_, 2, ?_⟩
  · intro j
    rw [Matrix.mem_orthogonalGroup_iff]
    simp
  · intro x
    have hpt : ∀ n : ℕ,
        OMA.S_mo_74046.point (fun _ : Fin 1 => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) n 0 =
          (-1 : ℝ) ^ n * (n : ℝ) := by
      intro n
      simp only [OMA.S_mo_74046.point, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
        List.prod_nil, mul_one, Pi.smul_apply, smul_eq_mul]
      have hpow : ((-1 : Matrix (Fin 1) (Fin 1) ℝ) ^ n) = (-1 : ℝ) ^ n • 1 := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, pow_succ]
          ext i j
          simp
      rw [hpow, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [OMA.S_mo_74046.V]
      ring
    by_cases hx0 : 0 ≤ x 0
    · let k : ℕ := Nat.ceil (x 0 / 2)
      refine ⟨2 * k, ?_⟩
      rw [eucDist_eq_eucNorm_sub]
      have hdiff : eucNorm (x - OMA.S_mo_74046.point (fun _ : Fin 1 => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (2 * k)) =
          |x 0 - (2 * (k : ℝ))| := by
        unfold eucNorm
        have hp := hpt (2 * k)
        have heven : (-1 : ℝ) ^ (2 * k) = 1 := by
          rw [pow_mul]
          norm_num
        rw [heven, one_mul] at hp
        simp [hp, Real.sqrt_sq_eq_abs]
      rw [hdiff, abs_le]
      have h1 : x 0 / 2 ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : (k : ℝ) < x 0 / 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hx0 (by norm_num))
      exact ⟨by linarith, by linarith⟩
    · push_neg at hx0
      let k : ℕ := Nat.ceil ((-x 0 - 1) / 2)
      refine ⟨2 * k + 1, ?_⟩
      rw [eucDist_eq_eucNorm_sub]
      have hdiff : eucNorm (x - OMA.S_mo_74046.point (fun _ : Fin 1 => (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (2 * k + 1)) =
          |x 0 + (2 * (k : ℝ) + 1)| := by
        unfold eucNorm
        have hp := hpt (2 * k + 1)
        have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_add, pow_mul]
          norm_num
        rw [hodd] at hp
        simp only [Fin.sum_univ_one, Pi.sub_apply, hp, neg_one_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat, Nat.cast_one, sub_neg_eq_add, Real.sqrt_sq_eq_abs]
      rw [hdiff, abs_le]
      by_cases hx1 : -x 0 - 1 ≤ 0
      · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hx1 (by norm_num))
        rw [hk0]
        simp only [Nat.cast_zero, mul_zero, zero_add]
        exact ⟨by linarith, by linarith⟩
      · push_neg at hx1
        have h1 : (-x 0 - 1) / 2 ≤ (k : ℝ) := Nat.le_ceil _
        have h2 : (k : ℝ) < (-x 0 - 1) / 2 + 1 := Nat.ceil_lt_add_one (div_nonneg hx1.le (by norm_num))
        exact ⟨by linarith, by linarith⟩

lemma solve_dim_ge_two (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℝ),
      (∀ j, A j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
      ∃ B : ℝ, ∀ x : Fin d → ℝ, ∃ n : ℕ,
        OMA.S_mo_74046.eucDist x (OMA.S_mo_74046.point A n) ≤ B := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm_pos : 1 ≤ m := by omega
  let α : Fin m → ℝ := fun j => (2 : ℝ) ^ ((j.val + 1 : ℝ) / ((m + 1 : ℕ) : ℝ))
  let A : Fin m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun j => rotPlane m j (2 * Real.pi * α j)
  obtain ⟨c_sim, hc_sim, hsim⟩ := sim_bad_approx (m + 1) hd
  let c₂ : ℝ := min 1 (c_sim ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨R_cov, hRcov_pos, hRcov⟩ := cover_radius_bound (m + 1) (by omega) c₂ 1 hc₂ zero_lt_one
  let C₀ : ℝ := R_cov + 1
  have hC₀ : 0 < C₀ := by positivity
  let B : ℝ := max 1 (2 * C₀ + (1 + 2 * C₀) * (2 * Real.pi * (m : ℝ) * R_cov))
  refine ⟨m, A, fun j => rotPlane_mem_orthogonalGroup m j _, B, ?_⟩
  intro x
  let R : ℝ := eucNorm x
  by_cases hR1 : R ≤ 1
  · refine ⟨0, ?_⟩
    rw [eucDist_eq_eucNorm_sub]
    have hp0 : OMA.S_mo_74046.point A 0 = 0 := by
      simp only [OMA.S_mo_74046.point, Nat.cast_zero]
      rw [Real.zero_rpow (by positivity), zero_smul]
    rw [hp0, sub_zero]
    exact hR1.trans (le_max_left _ _)
  · push_neg at hR1
    have hRpos : 0 < R := by linarith
    let u : Fin (m + 1) → ℝ := R⁻¹ • x
    have hu : eucNorm u = 1 := by
      rw [eucNorm_smul, abs_of_nonneg (inv_nonneg.mpr hRpos.le)]
      exact inv_mul_cancel₀ hRpos.ne'
    obtain ⟨φ, hφ⟩ := rotPlane_surjective m hm_pos u hu
    let θ : Fin m → ℝ := fun j => φ j / (2 * Real.pi)
    let L : ℝ := R ^ m
    have hL1 : 1 ≤ L := one_le_pow₀ hR1.le
    have hLpos : 0 < L := by positivity
    have hLm_pow : L ^ ((1 : ℝ) / (m : ℝ)) = R := by
      dsimp [L]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_one_div_cancel hm0, Real.rpow_one]
    let B_lat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j =>
        if hi : i = 0 then (if j = 0 then L⁻¹ else 0)
        else if j = 0 then R * α (i.pred hi)
        else if i = j then -R else 0
    have hB_tri : B_latᵀ.BlockTriangular id := by
      intro i j hij
      change B_lat j i = 0
      have hij' : j.val < i.val := hij
      have hi0 : i ≠ 0 := fun h => by subst h; simp at hij'
      have hji : j ≠ i := Fin.ne_of_lt hij'
      dsimp [B_lat]
      by_cases hj0 : j = 0
      · simp [hj0, hi0]
      · simp [hj0, hi0, hji]
    have hB_det : B_lat.det = L⁻¹ * (-R) ^ m := by
      rw [← Matrix.det_transpose, Matrix.det_of_upperTriangular hB_tri, Fin.prod_univ_succ]
      have h0 : B_latᵀ 0 0 = L⁻¹ := by change B_lat 0 0 = L⁻¹; simp [B_lat]
      have hrest : ∏ i : Fin m, B_latᵀ i.succ i.succ = (-R) ^ m := by
        have hdiag : ∀ i : Fin m, B_lat i.succ i.succ = -R := fun i => by
          simp [B_lat, Fin.succ_ne_zero]
        change ∏ i : Fin m, B_lat i.succ i.succ = (-R) ^ m
        simp [hdiag]
      rw [h0, hrest]
    have hB_det_abs : |B_lat.det| = 1 := by
      rw [hB_det, abs_mul, abs_inv, abs_of_pos hLpos, abs_pow, abs_neg, abs_of_pos hRpos]
      dsimp [L]
      exact inv_mul_cancel₀ (pow_ne_zero m hRpos.ne')
    have hB_det_ne : B_lat.det ≠ 0 := by
      intro h
      rw [h, abs_zero] at hB_det_abs
      norm_num at hB_det_abs
    have hB_mul : ∀ (n : ℤ) (p : Fin m → ℤ),
        B_lat.mulVec (fun j => ((Fin.cons n p : Fin (m + 1) → ℤ) j : ℝ)) =
          Fin.cons (L⁻¹ * (n : ℝ)) (fun j : Fin m => R * ((n : ℝ) * α j - (p j : ℝ))) := by
      intro n p
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B_lat, Matrix.of_apply, ↓reduceIte,
          Fin.cons_zero, Fin.cons_succ]
        simp
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, B_lat, Matrix.of_apply,
          Fin.succ_ne_zero, ↓reduceIte, Fin.cons_zero, Fin.cons_succ, Fin.pred_succ]
        simp only [dif_neg not_false]
        have hrest : ∑ j : Fin m, (if i'.succ = j.succ then -R else 0) * (p j : ℝ) =
            -R * (p i' : ℝ) := by
          rw [Finset.sum_eq_single i']
          · simp
          · intro j _ hji
            have : i'.succ ≠ j.succ := fun h => hji (Fin.succ_inj.mp h).symm
            simp [this]
          · intro hi
            exact False.elim (hi (Finset.mem_univ _))
        rw [hrest]
        ring
    have hB_min : ∀ z : Fin (m + 1) → ℤ, z ≠ 0 →
        c₂ ≤ eucNorm (B_lat.mulVec (fun j => (z j : ℝ))) := by
      intro z hz0
      let n := z 0
      let p : Fin m → ℤ := fun j => z j.succ
      have hz_eq : z = Fin.cons n p := by
        ext i
        refine Fin.cases rfl (fun _ => rfl) i
      rw [hz_eq, hB_mul]
      set w : Fin (m + 1) → ℝ :=
        Fin.cons (L⁻¹ * (n : ℝ)) (fun j : Fin m => R * ((n : ℝ) * α j - (p j : ℝ)))
      by_cases hn0 : n = 0
      · have hp0 : p ≠ 0 := by
          intro hp
          apply hz0
          rw [hz_eq, hn0, hp]
          ext i
          refine Fin.cases rfl (fun _ => rfl) i
        obtain ⟨j, hj⟩ := Function.ne_iff.mp hp0
        have hpj : (1 : ℝ) ≤ |(p j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
        have hwj : |w j.succ| ≤ eucNorm w := abs_apply_le_eucNorm w j.succ
        have h1w : 1 ≤ |w j.succ| := by
          have : w j.succ = -R * (p j : ℝ) := by simp [w, hn0]
          rw [this, abs_mul, abs_neg, abs_of_pos hRpos]
          nlinarith
        exact (min_le_left _ _).trans (h1w.trans hwj)
      · have hw0 : |L⁻¹ * (n : ℝ)| ≤ eucNorm w := by
          simpa [w] using abs_apply_le_eucNorm w 0
        have hn_le : |(n : ℝ)| ≤ L * eucNorm w := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hLpos)] at hw0
          exact (inv_mul_le_iff₀ hLpos).mp hw0
        let ε : ℝ := R⁻¹ * eucNorm w
        have hε_nonneg : 0 ≤ ε := mul_nonneg (inv_nonneg.mpr hRpos.le) (eucNorm_nonneg w)
        have happrox : ∀ j : Fin m, |(n : ℝ) * α j - (p j : ℝ)| ≤ ε := by
          intro j
          have hwj : |w j.succ| ≤ eucNorm w := abs_apply_le_eucNorm w j.succ
          have : w j.succ = R * ((n : ℝ) * α j - (p j : ℝ)) := by simp [w]
          rw [this, abs_mul, abs_of_pos hRpos] at hwj
          dsimp [ε]
          calc
            |(n : ℝ) * α j - (p j : ℝ)|
                = R⁻¹ * (R * |(n : ℝ) * α j - (p j : ℝ)|) := by
                  field_simp [hRpos.ne']
            _ ≤ R⁻¹ * eucNorm w := mul_le_mul_of_nonneg_left hwj (inv_nonneg.mpr hRpos.le)
        have hsim_w := hsim n hn0 p ε hε_nonneg happrox
        have hpow_d : c_sim ≤ eucNorm w ^ (m + 1) := by
          calc
            c_sim ≤ |(n : ℝ)| * ε ^ m := hsim_w
            _ ≤ (L * eucNorm w) * (R⁻¹ * eucNorm w) ^ m := by
                exact mul_le_mul hn_le (pow_le_pow_left₀ hε_nonneg (le_refl _) m)
                  (pow_nonneg hε_nonneg m) (mul_nonneg hLpos.le (eucNorm_nonneg w))
            _ = (L * (R⁻¹) ^ m) * eucNorm w ^ (m + 1) := by ring
            _ = eucNorm w ^ (m + 1) := by
                have hinv : L * (R⁻¹) ^ m = 1 := by
                  dsimp [L]
                  rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero m hRpos.ne')]
                rw [hinv, one_mul]
        have hrpow_w : c_sim ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ eucNorm w := by
          have h1 : (c_sim ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ≤
              (eucNorm w ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow hc_sim.le hpow_d (by positivity)
          have h2 : (eucNorm w ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = eucNorm w := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (eucNorm_nonneg w)]
            have h0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [mul_one_div_cancel h0, Real.rpow_one]
          rwa [h2] at h1
        exact (min_le_right _ _).trans hrpow_w
    let y : Fin (m + 1) → ℝ := Fin.cons (R + C₀) (fun j => R * θ j)
    obtain ⟨z, hz⟩ := hRcov B_lat hB_det_abs.le hB_det_ne hB_min y
    let n_int : ℤ := z 0
    let p : Fin m → ℤ := fun j => z j.succ
    have hz_eq : z = Fin.cons n_int p := by
      ext i
      refine Fin.cases rfl (fun _ => rfl) i
    rw [hz_eq, hB_mul] at hz
    have h0_diff : |R + C₀ - L⁻¹ * (n_int : ℝ)| ≤ R_cov := by
      simpa [y] using (abs_apply_le_eucNorm _ 0).trans hz
    have hn_pos_real : R ^ (m + 1) ≤ (n_int : ℝ) := by
      have hsub := (abs_le.mp h0_diff).2
      have h1 : R + C₀ - R_cov ≤ L⁻¹ * (n_int : ℝ) := by linarith
      have h2 : R ≤ L⁻¹ * (n_int : ℝ) := by linarith [show C₀ - R_cov = 1 by dsimp [C₀]; ring]
      have h3 : R * L ≤ (n_int : ℝ) := by
        rw [← le_mul_inv_iff₀ hLpos]
        linarith
      simpa [L, pow_succ'] using h3
    have hn_le_real : (n_int : ℝ) ≤ R ^ (m + 1) + 2 * C₀ * L := by
      have hsub := (abs_le.mp h0_diff).1
      have h1 : L⁻¹ * (n_int : ℝ) ≤ R + C₀ + R_cov := by linarith
      have h2 : L⁻¹ * (n_int : ℝ) ≤ R + 2 * C₀ := by
        linarith [show C₀ + R_cov = 2 * C₀ - 1 by dsimp [C₀]; ring]
      have h3 : (n_int : ℝ) ≤ L * (R + 2 * C₀) := (inv_mul_le_iff₀ hLpos).mp h2
      have hpow : R ^ (m + 1) = R * L := by simp [L, pow_succ']
      linarith
    have hn_nonneg : 0 ≤ n_int := by
      have : (0 : ℝ) ≤ (n_int : ℝ) := le_trans (pow_nonneg hRpos.le _) hn_pos_real
      exact_mod_cast this
    let n : ℕ := n_int.toNat
    have hn_cast : (n : ℝ) = (n_int : ℝ) := by
      have : (n : ℤ) = n_int := Int.toNat_of_nonneg hn_nonneg
      exact_mod_cast this
    refine ⟨n, ?_⟩
    rw [eucDist_eq_eucNorm_sub]
    have hrad_lo : R ≤ (n : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      have h1 : R = (R ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
        have h0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_one_div_cancel h0, Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (pow_nonneg hRpos.le _) (by rwa [hn_cast]) (by positivity)
    have hrad_hi : (n : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ R + 2 * C₀ := by
      have hbinom : R ^ (m + 1) + 2 * C₀ * L ≤ (R + 2 * C₀) ^ (m + 1) := by
        have hpow_ineq : ∀ k : ℕ, 1 ≤ k → R ^ k + 2 * C₀ * R ^ (k - 1) ≤ (R + 2 * C₀) ^ k := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ih =>
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
              have ihk := ih hk1
              have hnonneg : 0 ≤ (R + 2 * C₀) ^ k := pow_nonneg (by positivity) k
              have hRk : R ^ k ≤ (R + 2 * C₀) ^ k :=
                pow_le_pow_left₀ hRpos.le (by linarith) k
              calc
                R ^ (k + 1) + 2 * C₀ * R ^ k
                    = R * R ^ k + 2 * C₀ * R ^ k := by rw [pow_succ']
                _ ≤ R * (R ^ k + 2 * C₀ * R ^ (k - 1)) + 2 * C₀ * R ^ k - 2 * C₀ * R * R ^ (k - 1) := by
                      linarith
                _ ≤ R * (R + 2 * C₀) ^ k + 2 * C₀ * (R + 2 * C₀) ^ k := by
                      have hterm : 2 * C₀ * R * R ^ (k - 1) = 2 * C₀ * R ^ k := by
                        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
                      nlinarith
                _ = (R + 2 * C₀) ^ (k + 1) := by rw [pow_succ']; ring
        simpa [L] using hpow_ineq (m + 1) (by omega)
      have hn_le' : (n : ℝ) ≤ (R + 2 * C₀) ^ (m + 1) := by
        rw [hn_cast]
        exact hn_le_real.trans hbinom
      have h1 : R + 2 * C₀ = ((R + 2 * C₀) ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have h0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [mul_one_div_cancel h0, Real.rpow_one]
      rw [h1]
      exact Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le' (by positivity)
    let r_n : ℝ := (n : ℝ) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))
    have hrn_diff : |R - r_n| ≤ 2 * C₀ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hrn_pos : 0 ≤ r_n := Real.rpow_nonneg (Nat.cast_nonneg n) _
    let u_n : Fin (m + 1) → ℝ :=
      (List.ofFn fun j => A j ^ n).prod.mulVec (OMA.S_mo_74046.V (m + 1))
    have hu_n_eq : u_n = (List.ofFn fun j => rotPlane m j ((n : ℝ) * (2 * Real.pi * α j) +
        2 * Real.pi * (-p j : ℝ))).prod.mulVec (OMA.S_mo_74046.V (m + 1)) := by
      have hlist : (List.ofFn fun j => A j ^ n) =
          List.ofFn fun j => rotPlane m j ((n : ℝ) * (2 * Real.pi * α j) + 2 * Real.pi * (-p j : ℝ)) := by
        congr 1
        ext j : 1
        dsimp [A]
        rw [rotPlane_pow]
        have hcast : -(p j : ℝ) = ((-p j : ℤ) : ℝ) := by push_cast; rfl
        rw [hcast, ← rotPlane_periodic]
      dsimp [u_n]
      rw [hlist]
    have hu_n_norm : eucNorm u_n = 1 := by
      dsimp [u_n]
      rw [eucNorm_listProd_orthogonal_mulVec]
      · exact eucNorm_V (by omega)
      · intro M hM
        rcases List.mem_ofFn.mp hM with ⟨j, rfl⟩
        exact Submonoid.pow_mem _ (rotPlane_mem_orthogonalGroup m j _) n
    have hθ_diff : ∀ j : Fin m,
        |(n : ℝ) * (2 * Real.pi * α j) + 2 * Real.pi * (-p j : ℝ) - φ j| ≤
          2 * Real.pi * R_cov / R := by
      intro j
      have hj := (abs_apply_le_eucNorm _ j.succ).trans hz
      have hyj : (y - (Fin.cons (L⁻¹ * (n_int : ℝ))
          (fun j' : Fin m => R * ((n_int : ℝ) * α j' - (p j' : ℝ))) : Fin (m + 1) → ℝ)) j.succ =
          R * θ j - R * ((n : ℝ) * α j - (p j : ℝ)) := by
        simp [y, hn_cast]
      rw [hyj] at hj
      have hdiv : |θ j - ((n : ℝ) * α j - (p j : ℝ))| ≤ R_cov / R := by
        have hmul : |R * θ j - R * ((n : ℝ) * α j - (p j : ℝ))| =
            R * |θ j - ((n : ℝ) * α j - (p j : ℝ))| := by
          rw [← mul_sub, abs_mul, abs_of_pos hRpos]
        rw [hmul] at hj
        exact (le_div_iff₀ hRpos).mpr (by linarith)
      have hring : (n : ℝ) * (2 * Real.pi * α j) + 2 * Real.pi * (-p j : ℝ) - φ j =
          -(2 * Real.pi) * (θ j - ((n : ℝ) * α j - (p j : ℝ))) := by
        dsimp [θ]
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi0]
        ring
      rw [hring, abs_mul, abs_neg, abs_of_pos (by positivity)]
      calc
        2 * Real.pi * |θ j - ((n : ℝ) * α j - (p j : ℝ))|
            ≤ 2 * Real.pi * (R_cov / R) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * Real.pi * R_cov / R := by ring
    have hu_diff : eucNorm (u_n - u) ≤ 2 * Real.pi * (m : ℝ) * R_cov / R := by
      rw [hu_n_eq, ← hφ]
      calc
        eucNorm ((List.ofFn fun j => rotPlane m j ((n : ℝ) * (2 * Real.pi * α j) +
            2 * Real.pi * (-p j : ℝ))).prod.mulVec (OMA.S_mo_74046.V (m + 1)) -
            (List.ofFn fun j => rotPlane m j (φ j)).prod.mulVec (OMA.S_mo_74046.V (m + 1)))
            ≤ (∑ j : Fin m, |(n : ℝ) * (2 * Real.pi * α j) +
                2 * Real.pi * (-p j : ℝ) - φ j|) * eucNorm (OMA.S_mo_74046.V (m + 1)) :=
              eucNorm_listProd_rotPlane_sub_le m _ _ _
        _ ≤ (∑ _j : Fin m, (2 * Real.pi * R_cov / R)) * 1 := by
              rw [eucNorm_V (by omega), mul_one, mul_one]
              exact Finset.sum_le_sum fun j _ => hθ_diff j
        _ = 2 * Real.pi * (m : ℝ) * R_cov / R := by
              simp; ring
    have hx_eq : x = R • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    have hpt_eq : OMA.S_mo_74046.point A n = r_n • u_n := rfl
    rw [hx_eq, hpt_eq]
    calc
      eucNorm (R • u - r_n • u_n)
          ≤ eucNorm (R • u - r_n • u) + eucNorm (r_n • u - r_n • u_n) :=
            eucNorm_sub_le _ _ _
      _ = eucNorm ((R - r_n) • u) + eucNorm (r_n • (u - u_n)) := by
            rw [sub_smul, smul_sub]
      _ = |R - r_n| * eucNorm u + |r_n| * eucNorm (u - u_n) := by
            rw [eucNorm_smul (R - r_n) u, eucNorm_smul r_n (u - u_n)]
      _ = |R - r_n| + r_n * eucNorm (u_n - u) := by
            have heuc_symm : eucNorm (u - u_n) = eucNorm (u_n - u) := by
              rw [← neg_sub u_n u, ← neg_one_smul ℝ (u_n - u), eucNorm_smul]
              simp
            rw [hu, mul_one, abs_of_nonneg hrn_pos, heuc_symm]
      _ ≤ 2 * C₀ + (R + 2 * C₀) * (2 * Real.pi * (m : ℝ) * R_cov / R) := by
            apply add_le_add hrn_diff
            exact mul_le_mul (by linarith) hu_diff (eucNorm_nonneg _) (by positivity)
      _ = 2 * C₀ + (1 + 2 * C₀ / R) * (2 * Real.pi * (m : ℝ) * R_cov) := by
            field_simp [hRpos.ne']
      _ ≤ 2 * C₀ + (1 + 2 * C₀) * (2 * Real.pi * (m : ℝ) * R_cov) := by
            have hdiv : 2 * C₀ / R ≤ 2 * C₀ := div_le_self (by positivity) hR1.le
            have hpi_m : 0 ≤ 2 * Real.pi * (m : ℝ) * R_cov := by positivity
            nlinarith
      _ ≤ B := le_max_right _ _

lemma main_proof :
    ∀ d : ℕ, 1 ≤ d →
      ∃ (k : ℕ) (A : Fin k → Matrix (Fin d) (Fin d) ℝ),
        (∀ j, A j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
        ∃ B : ℝ, ∀ x : Fin d → ℝ, ∃ n : ℕ,
          OMA.S_mo_74046.eucDist x (OMA.S_mo_74046.point A n) ≤ B := by
  intro d hd
  by_cases hd1 : d = 1
  · subst hd1
    exact solve_dim_one
  · exact solve_dim_ge_two d (by omega)

end MainTheorem

end OMA.P_mo_74046

theorem OMA.solution : type_of% @OMA.S_mo_74046.main := OMA.P_mo_74046.main_proof
