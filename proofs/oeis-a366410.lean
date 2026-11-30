import OMAStatements.S_oeis_a366410

/-!
# Proof of OEIS A366410

Let `m = 3 * n - 1` and `M = 6 * n`.
1. Spectral diagonalization: `N m + 1 = A ⊗ A ⊗ A` where `A` is the `m × m` tridiagonal
   `0/1` matrix for `Close`. The sine matrix `S j k = sin ((k + 1) * (j + 1) * π / (3 * n))`
   diagonalizes `A` with strictly decreasing eigenvalues `λ k = 1 + 2 * cos ((k + 1) * π / (3 * n))`,
   so `a n ≠ 0` forces `∃ a b c ∈ {1, ..., 3 * n - 1}` with `α a * α b * α c = 2`.
2. Mod-2 cyclotomic reduction: when `n` is odd, `cyclotomic (6 * n) F2 = cyclotomic (3 * n) F2`
   over `F2 = AlgebraicClosure (ZMod 2)`. Evaluating the polynomial divisibility `Φ_{6n} ∣ G` at a
   primitive `(3 * n)`-th root of unity in `F2` forces one of `a, b, c` to be a multiple of `n`,
   hence equal to `n` (where `α n = 2`), reducing to `α x * α y = 1`.
3. Conjugation and explicit witness: for `d = 6 * n / gcd x (6 * n)`, `¬ (2 ∣ n)` and `¬ (5 ∣ n)`
   rule out `4 ∣ d` and `5 ∣ d`, and mod-2 rules out `d = 6`, so either `d` is odd (`d ≥ 5`,
   take `r = d / 2`) or `d = 4 * q + 2` (`q ≥ 3`, take `r = 2 * q - 1`). In both cases
   `Nat.Coprime r d` with `2 * π / 3 < 2 * π * r / d < π`. Lifting `r * x0⁻¹ mod d` to a unit
   `k mod 6 * n` gives a Galois conjugate with `-1 < α (k * x) < 0` and `-1 ≤ α (k * y)`,
   contradicting `α (k * x) * α (k * y) = 1`.
-/

namespace OMA.OeisA366410Proof

open OMA.S_oeis_a366410 Matrix Polynomial
open scoped Classical

private noncomputable def adjA (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => if Close i j then 1 else 0

private noncomputable def sineMat (n : ℕ) : Matrix (Fin (3 * n - 1)) (Fin (3 * n - 1)) ℝ :=
  fun j k => Real.sin (((k : ℝ) + 1) * ((j : ℝ) + 1) * Real.pi / (3 * (n : ℝ)))

private noncomputable def eigVal (n : ℕ) (k : Fin (3 * n - 1)) : ℝ :=
  1 + 2 * Real.cos (((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ)))

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

private lemma sum_close_eq {m : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfm : f (m + 1) = 0)
    (j : Fin m) :
    (∑ i : Fin m, if Close j i then f (i.val + 1) else 0) =
      f j.val + f (j.val + 1) + f (j.val + 2) := by
  have hpart : ∀ jv : ℕ, jv < m →
      (∑ i : Fin m, if jv ≤ i.val + 1 ∧ i.val ≤ jv + 1 then f (i.val + 1) else 0) =
        f jv + f (jv + 1) + f (jv + 2) := by
    intro jv hjv
    rw [← Finset.sum_filter]
    by_cases h0 : 0 < jv <;> by_cases h1 : jv + 1 < m
    · let i0 : Fin m := ⟨jv - 1, by omega⟩
      let i1 : Fin m := ⟨jv, hjv⟩
      let i2 : Fin m := ⟨jv + 1, h1⟩
      have hset : Finset.univ.filter (fun i : Fin m => jv ≤ i.val + 1 ∧ i.val ≤ jv + 1) =
          {i0, i1, i2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]; omega
      rw [hset, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [i0, i1, i2]; rw [Nat.sub_add_cancel h0]; ring
      · simp [Fin.ext_iff, i1, i2]
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2]; omega
    · let i0 : Fin m := ⟨jv - 1, by omega⟩
      let i1 : Fin m := ⟨jv, hjv⟩
      have hset : Finset.univ.filter (fun i : Fin m => jv ≤ i.val + 1 ∧ i.val ≤ jv + 1) =
          {i0, i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
      have h2 : jv + 2 = m + 1 := by omega
      rw [hset, Finset.sum_insert, Finset.sum_singleton, h2, hfm]
      · simp only [i0, i1]; rw [Nat.sub_add_cancel h0]; ring
      · simp only [Finset.mem_singleton, Fin.ext_iff, i0, i1]; omega
    · let i1 : Fin m := ⟨jv, hjv⟩
      let i2 : Fin m := ⟨jv + 1, h1⟩
      have hset : Finset.univ.filter (fun i : Fin m => jv ≤ i.val + 1 ∧ i.val ≤ jv + 1) =
          {i1, i2} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, i1, i2]; omega
      have h0' : jv = 0 := by omega
      rw [hset, Finset.sum_insert, Finset.sum_singleton, h0', hf0]
      · simp only [i1, i2, h0']; ring
      · simp [Fin.ext_iff, i1, i2]
    · let i1 : Fin m := ⟨jv, hjv⟩
      have hset : Finset.univ.filter (fun i : Fin m => jv ≤ i.val + 1 ∧ i.val ≤ jv + 1) =
          {i1} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, i1]; omega
      have h0' : jv = 0 := by omega
      have h2 : jv + 2 = m + 1 := by omega
      rw [hset, Finset.sum_singleton, h2, hfm, h0', hf0]
      simp only [i1, h0']; ring
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (hpart j.val j.isLt)
  by_cases h : Close j i
  · rw [if_pos h, if_pos (show j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 from h)]
  · rw [if_neg h, if_neg (show ¬ (j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1) from h)]

private lemma adjA_mul_sineMat {n : ℕ} (hn : 1 ≤ n) :
    adjA (3 * n - 1) * sineMat n = sineMat n * Matrix.diagonal (eigVal n) := by
  ext j k
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [adjA, ite_mul, one_mul, zero_mul]
  let θ : ℝ := ((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ))
  let f : ℕ → ℝ := fun t => Real.sin ((t : ℝ) * θ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfm : f (3 * n - 1 + 1) = 0 := by
    have h1 : 3 * n - 1 + 1 = 3 * n := by omega
    rw [h1]
    simp only [f, θ]
    have h3n : (3 * (n : ℝ)) ≠ 0 := by positivity
    have harg : ((3 * n : ℕ) : ℝ) * (((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ))) =
        ((k.val + 1 : ℕ) : ℝ) * Real.pi := by push_cast; field_simp [h3n]
    rw [harg, Real.sin_nat_mul_pi]
  have hS : ∀ i : Fin (3 * n - 1), sineMat n i k = f (i.val + 1) := fun i => by
    simp only [sineMat, f, θ]; congr 1; push_cast; ring
  simp_rw [hS]
  rw [sum_close_eq f hf0 hfm j]
  simp only [f, eigVal]
  have hprev : (j.val : ℝ) * θ = (((j.val + 1 : ℕ) : ℝ) * θ) - θ := by push_cast; ring
  have hnext : ((j.val + 2 : ℕ) : ℝ) * θ = (((j.val + 1 : ℕ) : ℝ) * θ) + θ := by push_cast; ring
  rw [hprev, hnext, Real.sin_sub, Real.sin_add]
  dsimp only [θ]
  ring

private lemma sineMat_det_ne_zero {n : ℕ} (hn : 1 ≤ n) : (sineMat n).det ≠ 0 := by
  have h3n_pos : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  have harg_bounds : ∀ k : Fin (3 * n - 1),
      0 < ((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ)) ∧
        ((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ)) < Real.pi := fun k => by
    have hk : (k.val + 1 : ℝ) < 3 * (n : ℝ) := by
      have : k.val + 1 < 3 * n := by omega
      exact_mod_cast this
    constructor
    · positivity
    · rw [div_lt_iff₀ h3n_pos]
      nlinarith [Real.pi_pos]
  have hinj : Function.Injective (eigVal n) := by
    intro k₁ k₂ h
    by_contra hne
    have hlt_or : k₁ < k₂ ∨ k₂ < k₁ := lt_or_gt_of_ne hne
    have hstrict : ∀ a b : Fin (3 * n - 1), a < b → eigVal n b < eigVal n a := fun a b hab => by
      have ha := harg_bounds a
      have hb := harg_bounds b
      have harg_lt : ((a : ℝ) + 1) * Real.pi / (3 * (n : ℝ)) <
          ((b : ℝ) + 1) * Real.pi / (3 * (n : ℝ)) := by
        have hab' : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
        gcongr
      have hcos := Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ harg_lt
      simp only [eigVal]
      linarith
    rcases hlt_or with hlt | hlt
    · exact (hstrict k₁ k₂ hlt).ne h.symm
    · exact (hstrict k₂ k₁ hlt).ne h
  let T : Module.End ℝ (Fin (3 * n - 1) → ℝ) := Matrix.toLin' (adjA (3 * n - 1))
  have heig : ∀ k : Fin (3 * n - 1), T.HasEigenvector (eigVal n k) ((sineMat n)ᵀ k) := by
    intro k
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext j
      change (adjA (3 * n - 1) *ᵥ (sineMat n)ᵀ k) j = eigVal n k * sineMat n j k
      have hmul := congr_fun (congr_fun (adjA_mul_sineMat hn) j) k
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at hmul
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hmul
    · intro hzero
      have h0 : sineMat n ⟨0, by omega⟩ k = 0 := by
        have := congr_fun hzero ⟨0, by omega⟩
        simpa using this
      have hb := harg_bounds k
      have hpos : 0 < sineMat n ⟨0, by omega⟩ k := by
        simp only [sineMat]
        have harg : (((k : ℝ) + 1) * ((0 : ℕ) + 1) * Real.pi / (3 * (n : ℝ))) =
            ((k : ℝ) + 1) * Real.pi / (3 * (n : ℝ)) := by ring
        rw [harg]
        exact Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
      linarith
  have hli : LinearIndependent ℝ (fun k => (sineMat n)ᵀ k) :=
    T.eigenvectors_linearIndependent' (eigVal n) hinj _ heig
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  ext k
  have hsum : ∑ i : Fin (3 * n - 1), v i • (sineMat n)ᵀ i = 0 := by
    ext j
    have hj := congr_fun hv_zero j
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
  exact Fintype.linearIndependent_iff.mp hli v hsum k

private lemma sum_triple_mul {ι : Type*} [Fintype ι] (f g h : ι → ℝ) :
    (∑ r1 : ι, ∑ r2 : ι, ∑ r3 : ι, f r1 * g r2 * h r3) =
      (∑ r1 : ι, f r1) * (∑ r2 : ι, g r2) * (∑ r3 : ι, h r3) := by
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma exists_triple_prod_eq_two {n : ℕ} (hn : 1 ≤ n) (ha : a n ≠ 0) :
    ∃ a b c : ℕ, 1 ≤ a ∧ a < 3 * n ∧ 1 ≤ b ∧ b < 3 * n ∧ 1 ≤ c ∧ c < 3 * n ∧
      (1 + 2 * Real.cos ((a : ℝ) * Real.pi / (3 * (n : ℝ)))) *
        (1 + 2 * Real.cos ((b : ℝ) * Real.pi / (3 * (n : ℝ)))) *
        (1 + 2 * Real.cos ((c : ℝ) * Real.pi / (3 * (n : ℝ)))) = 2 := by
  let m := 3 * n - 1
  have hker : LinearMap.ker (Matrix.toLin' (N m - 1)) ≠ ⊥ := by
    intro h
    apply ha
    rw [a]
    change Module.finrank ℚ (LinearMap.ker (Matrix.toLin' (N m - 1))) = 0
    rw [h]
    exact finrank_bot ℚ _
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hdetQ : (N m - 1).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_mem⟩
  have hdetR : ((N m - 1).map (Rat.cast : ℚ → ℝ)).det = 0 := by
    have hmap := RingHom.map_det (Rat.castHom ℝ) (N m - 1)
    simpa [hdetQ] using hmap.symm
  let S := sineMat n
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (sineMat_det_ne_zero hn)
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  let P : Matrix (Fin m × Fin m × Fin m) (Fin m × Fin m × Fin m) ℝ :=
    fun p q => S p.1 q.1 * S p.2.1 q.2.1 * S p.2.2 q.2.2
  let Q : Matrix (Fin m × Fin m × Fin m) (Fin m × Fin m × Fin m) ℝ :=
    fun p q => S⁻¹ p.1 q.1 * S⁻¹ p.2.1 q.2.1 * S⁻¹ p.2.2 q.2.2
  have hPQ : P * Q = 1 := by
    ext p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hfac :
        (∑ r1 : Fin m, ∑ r2 : Fin m, ∑ r3 : Fin m, P p (r1, r2, r3) * Q (r1, r2, r3) q) =
        (∑ r1 : Fin m, S p.1 r1 * S⁻¹ r1 q.1) *
          (∑ r2 : Fin m, S p.2.1 r2 * S⁻¹ r2 q.2.1) *
          (∑ r3 : Fin m, S p.2.2 r3 * S⁻¹ r3 q.2.2) := by
      rw [← sum_triple_mul]
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ =>
        Finset.sum_congr rfl fun r3 _ => ?_
      simp only [P, Q]
      ring
    rw [hfac]
    have h1 := congr_fun (congr_fun hS_inv p.1) q.1
    have h2 := congr_fun (congr_fun hS_inv p.2.1) q.2.1
    have h3 := congr_fun (congr_fun hS_inv p.2.2) q.2.2
    simp only [Matrix.mul_apply] at h1 h2 h3
    rw [h1, h2, h3]
    by_cases hpq : p = q
    · subst hpq; simp
    · have : ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) := by
        rintro ⟨h1', h2', h3'⟩
        exact hpq (Prod.ext h1' (Prod.ext h2' h3'))
      simp only [Matrix.one_apply, hpq, ↓reduceIte]
      split_ifs <;> simp_all
  have hP_det : P.det ≠ 0 := by
    intro h0
    have := congr_arg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at this
    exact zero_ne_one this
  let D : (Fin m × Fin m × Fin m) → ℝ :=
    fun q => eigVal n q.1 * eigVal n q.2.1 * eigVal n q.2.2 - 2
  have hdiag : ((N m - 1).map (Rat.cast : ℚ → ℝ)) * P = P * Matrix.diagonal D := by
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp only [Matrix.map_apply, Matrix.sub_apply]
    have hentry : ∀ r : Fin m × Fin m × Fin m,
        (((N m) p r - (1 : Matrix _ _ ℚ) p r : ℚ) : ℝ) =
          adjA m p.1 r.1 * adjA m p.2.1 r.2.1 * adjA m p.2.2 r.2.2 - (if p = r then 2 else 0) := by
      intro r
      simp only [N, adjA, Matrix.one_apply]
      by_cases hpr : p = r
      · subst hpr
        have hc : Close p.1 p.1 ∧ Close p.2.1 p.2.1 ∧ Close p.2.2 p.2.2 := by
          simp [Close]
        simp [hc.1, hc.2.1, hc.2.2]; norm_num
      · simp only [hpr, ↓reduceIte, ne_eq, not_false_eq_true, true_and, sub_zero]
        split_ifs <;> simp_all
    simp_rw [hentry, sub_mul, Finset.sum_sub_distrib]
    have hfirst :
        (∑ r : Fin m × Fin m × Fin m,
          adjA m p.1 r.1 * adjA m p.2.1 r.2.1 * adjA m p.2.2 r.2.2 * P r q) =
        P p q * (eigVal n q.1 * eigVal n q.2.1 * eigVal n q.2.2) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hfac :
          (∑ r1 : Fin m, ∑ r2 : Fin m, ∑ r3 : Fin m,
            adjA m p.1 r1 * adjA m p.2.1 r2 * adjA m p.2.2 r3 * P (r1, r2, r3) q) =
          (∑ r1 : Fin m, adjA m p.1 r1 * S r1 q.1) *
            (∑ r2 : Fin m, adjA m p.2.1 r2 * S r2 q.2.1) *
            (∑ r3 : Fin m, adjA m p.2.2 r3 * S r3 q.2.2) := by
        rw [← sum_triple_mul]
        refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ =>
          Finset.sum_congr rfl fun r3 _ => ?_
        simp only [P]
        ring
      rw [hfac]
      have h1 := congr_fun (congr_fun (adjA_mul_sineMat hn) p.1) q.1
      have h2 := congr_fun (congr_fun (adjA_mul_sineMat hn) p.2.1) q.2.1
      have h3 := congr_fun (congr_fun (adjA_mul_sineMat hn) p.2.2) q.2.2
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at h1 h2 h3
      change (∑ r1 : Fin m, adjA m p.1 r1 * sineMat n r1 q.1) *
          (∑ r2 : Fin m, adjA m p.2.1 r2 * sineMat n r2 q.2.1) *
          (∑ r3 : Fin m, adjA m p.2.2 r3 * sineMat n r3 q.2.2) = _
      rw [h1, h2, h3]
      simp only [P, S]
      ring
    have hsecond : (∑ r : Fin m × Fin m × Fin m, (if p = r then (2 : ℝ) else 0) * P r q) =
        2 * P p q := by
      simp [ite_mul]
    rw [hfirst, hsecond]
    simp only [D]
    ring
  have hprod : ∏ q : Fin m × Fin m × Fin m, D q = 0 := by
    have hdet := congr_arg Matrix.det hdiag
    rw [Matrix.det_mul, Matrix.det_mul, hdetR, zero_mul, Matrix.det_diagonal] at hdet
    exact (mul_eq_zero.mp hdet.symm).resolve_left hP_det
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.mp hprod
  refine ⟨q.1.val + 1, q.2.1.val + 1, q.2.2.val + 1,
    by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have hq' : eigVal n q.1 * eigVal n q.2.1 * eigVal n q.2.2 = 2 := sub_eq_zero.mp hq
  simpa [eigVal] using hq'

private lemma omega_factor_eq_cos {n : ℕ} (hn : 1 ≤ n) (k t : ℕ) (ht : t ≤ 6 * n) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((6 * n : ℕ) : ℂ))
    (ω ^ k) ^ t + 1 + (ω ^ k) ^ (6 * n - t) =
      ((1 + 2 * Real.cos (((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ))) : ℝ) : ℂ) := by
  intro ω
  have hω : IsPrimitiveRoot ω (6 * n) := Complex.isPrimitiveRoot_exp (6 * n) (by omega)
  have h1 : (ω ^ k) ^ t =
      Complex.exp ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I) := by
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    have h3n : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [h3n]
    ring
  have h2 : (ω ^ k) ^ (6 * n - t) =
      Complex.exp (-((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I)) := by
    have hmul : (ω ^ k) ^ t * (ω ^ k) ^ (6 * n - t) = 1 := by
      rw [← pow_add, Nat.add_sub_of_le ht, pow_right_comm, hω.pow_eq_one, one_pow]
    have hne : (ω ^ k) ^ t ≠ 0 := by rw [h1]; exact Complex.exp_ne_zero _
    apply mul_left_cancel₀ hne
    rw [hmul, h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, h2]
  have hcos : Complex.exp ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I) +
      Complex.exp (-((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I)) =
      2 * Complex.cos ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ)) := by
    rw [Complex.cos]
    ring
  calc
    Complex.exp ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I) + 1 +
        Complex.exp (-((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I))
        = 1 + (Complex.exp ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I) +
            Complex.exp (-((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ) * Complex.I))) := by
          ring
    _ = 1 + 2 * Complex.cos ((((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) : ℂ)) := by rw [hcos]
    _ = ((1 + 2 * Real.cos (((k * t : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ))) : ℝ) : ℂ) := by
          simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_natCast]

private lemma cyclotomic_dvd_of_aeval_zero {M : ℕ} (hM : 0 < M) (P : ℤ[X])
    (hP : Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) P = 0) :
    Polynomial.cyclotomic M ℤ ∣ P := by
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))) M :=
    Complex.isPrimitiveRoot_exp M hM.ne'
  rw [Polynomial.cyclotomic_eq_minpoly hω hM]
  exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hM) hP

private lemma exists_primRoot_F2 {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n) :
    ∃ u : AlgebraicClosure (ZMod 2),
      IsPrimitiveRoot u (3 * n) ∧
        Polynomial.aeval u (Polynomial.cyclotomic (6 * n) ℤ) = 0 := by
  let F2 := AlgebraicClosure (ZMod 2)
  have hchar : CharP F2 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) F2).injective 2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3n_odd : ¬ 2 ∣ 3 * n := by omega
  have hcyc : Polynomial.cyclotomic (6 * n) F2 = Polynomial.cyclotomic (3 * n) F2 := by
    have h6 : 6 * n = (3 * n) * 2 := by ring
    rw [h6, Polynomial.cyclotomic_mul_prime_eq_pow_of_not_dvd F2 h3n_odd]
    simp
  have hdeg : (Polynomial.cyclotomic (3 * n) F2).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    have hpos : 0 < Nat.totient (3 * n) := Nat.totient_pos.mpr (by omega)
    exact_mod_cast hpos.ne'
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (3 * n) F2) hdeg
  have : NeZero ((3 * n : ℕ) : F2) := ⟨by
    intro h0
    exact h3n_odd ((CharP.cast_eq_zero_iff F2 2 (3 * n)).mp h0)⟩
  have hu_prim : IsPrimitiveRoot u (3 * n) := Polynomial.isRoot_cyclotomic_iff.mp hu
  refine ⟨u, hu_prim, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, hcyc]
  exact hu

private lemma factor_zero_in_F2_iff {n : ℕ} {u : AlgebraicClosure (ZMod 2)}
    (hu : IsPrimitiveRoot u (3 * n)) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t < 3 * n) :
    u ^ t + 1 + u ^ (6 * n - t) = 0 ↔ t = n ∨ t = 2 * n := by
  have hpow : u ^ (6 * n - t) * u ^ t = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega), show 6 * n = (3 * n) * 2 by ring,
      pow_mul, hu.pow_eq_one, one_pow]
  have hne : u ^ t ≠ 0 := fun h => by
    rw [h, mul_zero] at hpow
    exact zero_ne_one hpow
  constructor
  · intro hz
    have hquad : (u ^ t) ^ 2 + u ^ t + 1 = 0 := by
      have hmul := congr_arg (· * u ^ t) hz
      simp only [zero_mul, add_mul, one_mul, hpow] at hmul
      linear_combination hmul
    have hcube : u ^ (3 * t) = 1 := by
      rw [mul_comm, pow_mul]
      have h0 : (u ^ t) ^ 3 - 1 = 0 := by
        have : (u ^ t) ^ 3 - 1 = (u ^ t - 1) * ((u ^ t) ^ 2 + u ^ t + 1) := by ring
        rw [this, hquad, mul_zero]
      exact sub_eq_zero.mp h0
    have hdvd : 3 * n ∣ 3 * t := hu.dvd_of_pow_eq_one (3 * t) hcube
    have hnt : n ∣ t := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 3) hdvd
    obtain ⟨k, rfl⟩ := hnt
    have hk1 : 1 ≤ k := by nlinarith
    have hk3 : k < 3 := by nlinarith
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> [left; right] <;> ring
  · intro ht
    have hcube : (u ^ t) ^ 3 = 1 := by
      rcases ht with rfl | rfl
      · rw [← pow_mul, mul_comm, hu.pow_eq_one]
      · rw [← pow_mul, show 2 * n * 3 = 3 * n * 2 by ring, pow_mul, hu.pow_eq_one, one_pow]
    have hne1 : u ^ t ≠ 1 := fun h1 => by
      have := hu.dvd_of_pow_eq_one t h1
      have : 3 * n ≤ t := Nat.le_of_dvd (by omega) this
      omega
    have hquad : (u ^ t) ^ 2 + u ^ t + 1 = 0 := by
      have hfac : (u ^ t - 1) * ((u ^ t) ^ 2 + u ^ t + 1) = 0 := by
        linear_combination hcube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    apply mul_right_cancel₀ hne
    simp only [zero_mul, add_mul, one_mul, hpow]
    linear_combination hquad

private lemma exists_coprime_in_third_half {d : ℕ} (hd3 : 3 ≤ d) (hne3 : d ≠ 3) (hne6 : d ≠ 6)
    (h4 : ¬ 4 ∣ d) (h5 : ¬ 5 ∣ d) :
    ∃ r : ℕ, Nat.Coprime r d ∧ d < 3 * r ∧ 2 * r < d := by
  by_cases hodd : d % 2 = 1
  · refine ⟨d / 2, ?_, by omega, by omega⟩
    refine Nat.coprime_of_dvd fun p hp hpr hpd => ?_
    have h1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpd (dvd_mul_of_dvd_right hpr 2)
      have heq : d - 2 * (d / 2) = 1 := by omega
      rwa [heq] at hsub
    exact hp.not_dvd_one h1
  · have hmod4 : d % 4 = 2 := by omega
    let q := d / 4
    have hq : d = 4 * q + 2 := by omega
    have hq3 : 3 ≤ q := by omega
    refine ⟨2 * q - 1, ?_, by omega, by omega⟩
    refine Nat.coprime_of_dvd fun p hp hpr hpd => ?_
    have h4p : p ∣ 4 := by
      have hsub := Nat.dvd_sub hpd (dvd_mul_of_dvd_right hpr 2)
      have heq : d - 2 * (2 * q - 1) = 4 := by omega
      rwa [heq] at hsub
    have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4p)
    have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    rw [hpeq] at hpr
    omega

private lemma exists_pair_prod_eq_one {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n)
    {a b c : ℕ} (ha1 : 1 ≤ a) (ha2 : a < 3 * n) (hb1 : 1 ≤ b) (hb2 : b < 3 * n)
    (hc1 : 1 ≤ c) (hc2 : c < 3 * n)
    (hprod3 : (1 + 2 * Real.cos ((a : ℝ) * Real.pi / (3 * (n : ℝ)))) *
        (1 + 2 * Real.cos ((b : ℝ) * Real.pi / (3 * (n : ℝ)))) *
        (1 + 2 * Real.cos ((c : ℝ) * Real.pi / (3 * (n : ℝ)))) = 2) :
    ∃ x y : ℕ, 1 ≤ x ∧ x < 3 * n ∧ 1 ≤ y ∧ y < 3 * n ∧
      (1 + 2 * Real.cos ((x : ℝ) * Real.pi / (3 * (n : ℝ)))) *
        (1 + 2 * Real.cos ((y : ℝ) * Real.pi / (3 * (n : ℝ)))) = 1 := by
  let M := 6 * n
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  let α : ℕ → ℝ := fun t => 1 + 2 * Real.cos ((t : ℝ) * Real.pi / (3 * (n : ℝ)))
  have hα_2n : α (2 * n) = 0 := by
    simp only [α]
    have h3n : (n : ℝ) ≠ 0 := by positivity
    have harg : ((2 * n : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) = 2 * Real.pi / 3 := by
      push_cast; field_simp [h3n]
    rw [harg, cos_two_pi_div_three]; ring
  have hα_n : α n = 2 := by
    simp only [α]
    have h3n : (n : ℝ) ≠ 0 := by positivity
    have harg : (n : ℝ) * Real.pi / (3 * (n : ℝ)) = Real.pi / 3 := by field_simp [h3n]
    rw [harg, Real.cos_pi_div_three]; ring
  obtain ⟨u, hu_prim, hu_cyc⟩ := exists_primRoot_F2 hn hodd
  let G : Polynomial ℤ :=
    (Polynomial.X ^ a + 1 + Polynomial.X ^ (M - a)) *
      (Polynomial.X ^ b + 1 + Polynomial.X ^ (M - b)) *
      (Polynomial.X ^ c + 1 + Polynomial.X ^ (M - c)) - 2
  have hG_eval : Polynomial.aeval ω G = 0 := by
    simp only [G, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    have fa := omega_factor_eq_cos hn 1 a (by omega)
    have fb := omega_factor_eq_cos hn 1 b (by omega)
    have fc := omega_factor_eq_cos hn 1 c (by omega)
    simp only [pow_one, one_mul] at fa fb fc
    rw [fa, fb, fc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hprod3]
    norm_num
  obtain ⟨Q, hQ⟩ := cyclotomic_dvd_of_aeval_zero (by omega : 0 < M) G hG_eval
  have hGu : Polynomial.aeval u G = 0 := by rw [hQ, map_mul, hu_cyc, zero_mul]
  have hchar2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
    exact_mod_cast CharP.cast_eq_zero (AlgebraicClosure (ZMod 2)) 2
  simp only [G, map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, Polynomial.aeval_X,
    hchar2, sub_zero, mul_eq_zero] at hGu
  rcases hGu with (hz | hz) | hz
  · rcases (factor_zero_in_F2_iff hu_prim ha1 ha2).mp hz with ha_eq | ha_eq
    · refine ⟨b, c, hb1, hb2, hc1, hc2, ?_⟩
      change α a * α b * α c = 2 at hprod3; rw [ha_eq, hα_n] at hprod3; linarith
    · change α a * α b * α c = 2 at hprod3; rw [ha_eq, hα_2n] at hprod3; linarith
  · rcases (factor_zero_in_F2_iff hu_prim hb1 hb2).mp hz with hb_eq | hb_eq
    · refine ⟨a, c, ha1, ha2, hc1, hc2, ?_⟩
      change α a * α b * α c = 2 at hprod3; rw [hb_eq, hα_n] at hprod3; linarith
    · change α a * α b * α c = 2 at hprod3; rw [hb_eq, hα_2n] at hprod3; linarith
  · rcases (factor_zero_in_F2_iff hu_prim hc1 hc2).mp hz with hc_eq | hc_eq
    · refine ⟨a, b, ha1, ha2, hb1, hb2, ?_⟩
      change α a * α b * α c = 2 at hprod3; rw [hc_eq, hα_n] at hprod3; linarith
    · change α a * α b * α c = 2 at hprod3; rw [hc_eq, hα_2n] at hprod3; linarith

private lemma no_pair_prod_eq_one {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ 2 ∣ n) (h5 : ¬ 5 ∣ n)
    {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 3 * n) (hy2 : y < 3 * n)
    (hxy : (1 + 2 * Real.cos ((x : ℝ) * Real.pi / (3 * (n : ℝ)))) *
      (1 + 2 * Real.cos ((y : ℝ) * Real.pi / (3 * (n : ℝ)))) = 1) : False := by
  let M := 6 * n
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (M : ℂ))
  have hM_pos : 0 < M := by omega
  let α : ℕ → ℝ := fun t => 1 + 2 * Real.cos ((t : ℝ) * Real.pi / (3 * (n : ℝ)))
  have hα_2n : α (2 * n) = 0 := by
    simp only [α]
    have h3n : (n : ℝ) ≠ 0 := by positivity
    have harg : ((2 * n : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) = 2 * Real.pi / 3 := by
      push_cast; field_simp [h3n]
    rw [harg, cos_two_pi_div_three]; ring
  let H : Polynomial ℤ :=
    (Polynomial.X ^ x + 1 + Polynomial.X ^ (M - x)) *
      (Polynomial.X ^ y + 1 + Polynomial.X ^ (M - y)) - 1
  have hH_eval : Polynomial.aeval ω H = 0 := by
    simp only [H, map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X]
    have fx := omega_factor_eq_cos hn 1 x (by omega)
    have fy := omega_factor_eq_cos hn 1 y (by omega)
    simp only [pow_one, one_mul] at fx fy
    rw [fx, fy, ← Complex.ofReal_mul, hxy]
    norm_num
  obtain ⟨Q, hQ⟩ := cyclotomic_dvd_of_aeval_zero hM_pos H hH_eval
  have hconj : ∀ k : ℕ, Nat.Coprime k M → α (k * x) * α (k * y) = 1 := by
    intro k hk
    have hω_prim : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M hM_pos.ne'
    have hωk : IsPrimitiveRoot (ω ^ k) M := hω_prim.pow_of_coprime k hk
    have hcyc_k : Polynomial.aeval (ω ^ k) (Polynomial.cyclotomic M ℤ) = 0 := by
      have : NeZero (M : ℂ) := ⟨Nat.cast_ne_zero.mpr hM_pos.ne'⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hωk
    have hHk : Polynomial.aeval (ω ^ k) H = 0 := by rw [hQ, map_mul, hcyc_k, zero_mul]
    simp only [H, map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X] at hHk
    rw [omega_factor_eq_cos hn k x (by omega), omega_factor_eq_cos hn k y (by omega)] at hHk
    have hC : ((α (k * x) * α (k * y) : ℝ) : ℂ) = 1 := by
      have := sub_eq_zero.mp hHk
      simpa [α] using this
    exact_mod_cast hC
  let g := Nat.gcd x M
  let d := M / g
  let x0 := x / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left M (by omega)
  have hd_mul : d * g = 6 * n := Nat.div_mul_cancel (Nat.gcd_dvd_right x M)
  have hx_mul : x0 * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x M)
  have hdM : d ∣ M := ⟨g, hd_mul.symm⟩
  have hx0_cop : Nat.Coprime x0 d := by
    simpa [x0, d, g] using Nat.coprime_div_gcd_div_gcd hg_pos
  have h2x0_lt : 2 * x0 < d := by nlinarith
  have hd3 : 3 ≤ d := by
    have hx0_pos : 0 < x0 := by nlinarith
    omega
  have hne3 : d ≠ 3 := by
    intro hd_eq
    have hx0_eq : x0 = 1 := by
      have hx0_pos : 0 < x0 := by nlinarith
      omega
    have hx_eq : x = 2 * n := by nlinarith
    change α x * α y = 1 at hxy
    rw [hx_eq, hα_2n, zero_mul] at hxy
    norm_num at hxy
  have hne6 : d ≠ 6 := by
    intro hd_eq
    have hx0_eq : x0 = 1 := by
      have hcop6 : Nat.Coprime x0 6 := hd_eq ▸ hx0_cop
      have hx0_pos : 0 < x0 := by nlinarith
      have hx0_lt3 : x0 < 3 := by omega
      interval_cases x0
      · rfl
      · exfalso; norm_num at hcop6
    have hx_eq : x = n := by nlinarith
    obtain ⟨u, hu_prim, hu_cyc⟩ := exists_primRoot_F2 hn hodd
    have hHu : Polynomial.aeval u H = 0 := by rw [hQ, map_mul, hu_cyc, zero_mul]
    simp only [H, map_sub, map_mul, map_add, map_pow, map_one, Polynomial.aeval_X] at hHu
    have hux : u ^ x + 1 + u ^ (M - x) = 0 :=
      (factor_zero_in_F2_iff hu_prim hx1 hx2).mpr (Or.inl hx_eq)
    rw [hux, zero_mul, zero_sub, neg_eq_zero] at hHu
    exact one_ne_zero hHu
  have h4 : ¬ 4 ∣ d := fun h4d => hodd (by
    have h4M : 4 ∣ 6 * n := h4d.trans hdM
    omega)
  have h5d : ¬ 5 ∣ d := fun h5d => h5 (by
    have h5M : 5 ∣ 6 * n := h5d.trans hdM
    omega)
  obtain ⟨r, hr_cop, hdr1, hdr2⟩ := exists_coprime_in_third_half hd3 hne3 hne6 h4 h5d
  have : NeZero M := ⟨hM_pos.ne'⟩
  have : NeZero d := ⟨by omega⟩
  let u_x0 : (ZMod d)ˣ := ZMod.unitOfCoprime x0 hx0_cop
  let u_r : (ZMod d)ˣ := ZMod.unitOfCoprime r hr_cop
  obtain ⟨u_k, hu_k⟩ := ZMod.unitsMap_surjective hdM (u_x0⁻¹ * u_r)
  let k : ℕ := (u_k : ZMod M).val
  have hk_cop : Nat.Coprime k M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact u_k.isUnit
  have hmod : ((k * x0 : ℕ) : ZMod d) = (r : ZMod d) := by
    have h1 : ZMod.castHom hdM (ZMod d) (u_k : ZMod M) =
        ((u_x0⁻¹ : (ZMod d)ˣ) : ZMod d) * (u_r : ZMod d) := by
      have := congr_arg Units.val hu_k
      simpa only [ZMod.unitsMap, Units.coe_map, MonoidHom.coe_coe, Units.val_mul] using this
    have hk_cast : (k : ZMod d) = ZMod.castHom hdM (ZMod d) (u_k : ZMod M) := by
      have := map_natCast (ZMod.castHom hdM (ZMod d)) k
      rw [← this]
      simp [k]
    have hux0 : (u_x0 : ZMod d) = (x0 : ZMod d) := ZMod.coe_unitOfCoprime x0 hx0_cop
    have hur : (u_r : ZMod d) = (r : ZMod d) := ZMod.coe_unitOfCoprime r hr_cop
    have hinv : ((u_x0⁻¹ : (ZMod d)ˣ) : ZMod d) * (u_x0 : ZMod d) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    calc
      ((k * x0 : ℕ) : ZMod d) = (k : ZMod d) * (x0 : ZMod d) := Nat.cast_mul k x0
      _ = (((u_x0⁻¹ : (ZMod d)ˣ) : ZMod d) * (u_r : ZMod d)) * (u_x0 : ZMod d) := by
          rw [hk_cast, h1, hux0]
      _ = (u_r : ZMod d) * (((u_x0⁻¹ : (ZMod d)ˣ) : ZMod d) * (u_x0 : ZMod d)) := by ring
      _ = (r : ZMod d) := by rw [hinv, mul_one, hur]
  have hmod_nat : (k * x0) % d = r := by
    have hval := congr_arg ZMod.val hmod
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < d)] at hval
    exact hval
  have hcos_eq : Real.cos (((k * x : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ))) =
      Real.cos (2 * Real.pi * (r : ℝ) / (d : ℝ)) := by
    have hq : k * x0 = r + d * (k * x0 / d) := by
      rw [← hmod_nat, Nat.mod_add_div]
    have harg : ((k * x : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)) =
        2 * Real.pi * (r : ℝ) / (d : ℝ) + ((k * x0 / d : ℕ) : ℤ) * (2 * Real.pi) := by
      have hdR : (d : ℝ) ≠ 0 := by positivity
      have hnR : (n : ℝ) ≠ 0 := by positivity
      have hkx : ((k * x : ℕ) : ℝ) = ((k * x0 : ℕ) : ℝ) * (g : ℝ) := by
        have : k * x = k * x0 * g := by rw [← hx_mul]; ring
        exact_mod_cast this
      have hd_eq : (d : ℝ) * (g : ℝ) = 6 * (n : ℝ) := by exact_mod_cast hd_mul
      have hqR : ((k * x0 : ℕ) : ℝ) = (r : ℝ) + (d : ℝ) * ((k * x0 / d : ℕ) : ℝ) := by
        exact_mod_cast hq
      rw [hkx, hqR, Int.cast_natCast]
      field_simp [hdR, hnR]
      nlinarith [hd_eq]
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hrel := hconj k hk_cop
  have hangle1 : 2 * Real.pi / 3 < 2 * Real.pi * (r : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_lt_div_iff₀ (by norm_num) hdR]
    have : (d : ℝ) < 3 * (r : ℝ) := by exact_mod_cast hdr1
    nlinarith [Real.pi_pos]
  have hangle2 : 2 * Real.pi * (r : ℝ) / (d : ℝ) < Real.pi := by
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    rw [div_lt_iff₀ hdR]
    have : 2 * (r : ℝ) < (d : ℝ) := by exact_mod_cast hdr2
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (2 * Real.pi * (r : ℝ) / (d : ℝ)) < -1 / 2 := by
    rw [← cos_two_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hangle2.le⟩ hangle1
  have hcos_gt : -1 < Real.cos (2 * Real.pi * (r : ℝ) / (d : ℝ)) := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], hangle2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hangle2
  have hu_lt : α (k * x) < 0 := by simp only [α]; rw [hcos_eq]; linarith
  have hu_gt : -1 < α (k * x) := by simp only [α]; rw [hcos_eq]; linarith
  have hv_ge : -1 ≤ α (k * y) := by
    simp only [α]
    linarith [Real.neg_one_le_cos (((k * y : ℕ) : ℝ) * Real.pi / (3 * (n : ℝ)))]
  nlinarith

end OMA.OeisA366410Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a366410.main := by
  intro n hn ha
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hodd, h5⟩
  obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hprod3⟩ :=
    OMA.OeisA366410Proof.exists_triple_prod_eq_two hn ha
  obtain ⟨x, y, hx1, hx2, _, hy2, hxy⟩ :=
    OMA.OeisA366410Proof.exists_pair_prod_eq_one hn hodd ha1 ha2 hb1 hb2 hc1 hc2 hprod3
  exact OMA.OeisA366410Proof.no_pair_prod_eq_one hn hodd h5 hx1 hx2 hy2 hxy
