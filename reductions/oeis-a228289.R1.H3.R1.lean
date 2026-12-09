import OMAReductions.R_oeis_a228289_R1

/-! The determinant lift splits into divisibility of translated moments and a first-order trace identity. -/

namespace OMA.R_oeis_a228289_R1_H3_R1

open Finset Matrix OMA.S_oeis_a228289

private def shifted (n : ℕ) : ℤ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (-4 : ℤ) ^ (n - k) * domb k

private abbrev Residue (p : ℕ) := ZMod (p ^ 2)
private abbrev SquareMatrix (p : ℕ) := Matrix (Fin p) (Fin p) (Residue p)

private def middle (p : ℕ) : Residue p := shifted (p - 1)

private def lower (p : ℕ) : SquareMatrix p := fun i j =>
  if j < i then (shifted (i.val + j.rev.val) / (p : ℤ) : ℤ) else 0

private def strict (p : ℕ) : SquareMatrix p := fun i j =>
  if i < j then shifted (i.val + j.rev.val) else 0

private def step (p : ℕ) : SquareMatrix p := (-(middle p)⁻¹) • strict p

private def correction (p : ℕ) : SquareMatrix p :=
  ((middle p)⁻¹ • ∑ k ∈ range p, (step p) ^ k) * lower p

private theorem strict_pow_apply {p : ℕ} (M : SquareMatrix p)
    (hM : ∀ i j : Fin p, j ≤ i → M i j = 0) (k : ℕ) (i j : Fin p)
    (hij : j.val < i.val + k) : (M ^ k) i j = 0 := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply_ne]
    intro he
    subst j
    omega
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    apply sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih l hl, zero_mul]
    · rw [hM l j (show j.val ≤ l.val by omega), mul_zero]

private theorem strict_step (p : ℕ) (i j : Fin p) (h : j ≤ i) : step p i j = 0 := by
  simp [step, strict, not_lt_of_ge h]

private theorem step_nilpotent (p : ℕ) : step p ^ p = 0 := by
  ext i j
  exact strict_pow_apply (step p) (strict_step p) p i j (by omega)

private theorem shifted_det (p : ℕ) :
    (a p : Residue p) = (Matrix.of fun i j : Fin p => (shifted (i.val + j.val) : Residue p)).det := by
  let f : ℕ → Residue p := fun n => domb n
  have hcast (n : ℕ) : (shifted n : Residue p) =
      ∑ k ∈ range (n + 1), (n.choose k : Residue p) * (-4 : Residue p) ^ (n - k) * f k := by
    simp [shifted, f]
  simp_rw [hcast]
  rw [PascalHankel.raw_det_transform]
  change (Int.castRingHom (Residue p)) (hankelDet domb p) = _
  rw [hankelDet, RingHom.map_det]
  rfl

private theorem translated_det (p : ℕ) (hunit : IsUnit (middle p))
    (htail : ∀ n, p ≤ n → n ≤ 2 * p - 2 → (p : ℤ) ∣ shifted n) :
    (a p : Residue p) = (-1 : Residue p) ^ (p / 2) *
      (middle p ^ p * (1 + (p : Residue p) * (correction p).trace)) := by
  let A := Matrix.of fun i j : Fin p => (shifted (i.val + j.val) : Residue p)
  let U : SquareMatrix p := middle p • (1 - step p)
  have hu (i j : Fin p) : U i j =
      if j < i then 0 else (shifted (i.val + j.rev.val) : Residue p) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [U, step, strict, hij, ne_of_lt hij, not_lt_of_ge hij.le]
      rw [← mul_assoc, ZMod.mul_inv_of_unit _ hunit, one_mul]
    · have hsum : i.val + i.rev.val = p - 1 := by
        change i.val + (p - (i.val + 1)) = p - 1
        omega
      simp only [U, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
        strict_step _ _ _ le_rfl, sub_zero, smul_eq_mul, mul_one, lt_irrefl, if_false]
      rw [hsum]
      rfl
    · simp [U, step, strict, hji, ne_of_gt hji, not_lt_of_ge hji.le]
  have hdecomp : A.submatrix id Fin.rev = U + (p : Residue p) • lower p := by
    ext i j
    rw [Matrix.add_apply, hu]
    by_cases hji : j < i
    · have hi : j.val < i.val := hji
      have hd : (p : ℤ) ∣ shifted (i.val + j.rev.val) := by
        apply htail
        · change p ≤ i.val + (p - (j.val + 1))
          omega
        · change i.val + (p - (j.val + 1)) ≤ 2 * p - 2
          omega
      have hh : (p : ℤ) * (shifted (i.val + j.rev.val) / (p : ℤ)) =
          shifted (i.val + j.rev.val) := Int.mul_ediv_cancel' hd
      simp only [A, lower, hji, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        if_true, Matrix.smul_apply, smul_eq_mul, zero_add]
      simpa only [Int.cast_mul, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : Residue p)) hh.symm
    · simp [A, lower, hji]
  have hgeom : (1 - step p) * (∑ k ∈ range p, step p ^ k) = 1 := by
    have h := mul_geom_sum (step p) p
    rw [step_nilpotent] at h
    rw [← neg_sub, neg_mul, h]
    simp
  have hleft : U * ((middle p)⁻¹ • ∑ k ∈ range p, step p ^ k) = 1 := by
    change (middle p • (1 - step p)) * ((middle p)⁻¹ • ∑ k ∈ range p, step p ^ k) = 1
    rw [smul_mul_smul_comm, ZMod.mul_inv_of_unit _ hunit, one_smul, hgeom]
  have hfactor : A.submatrix id Fin.rev = U * (1 + (p : Residue p) • correction p) := by
    rw [hdecomp, mul_add, mul_one, mul_smul_comm, correction, ← mul_assoc, hleft, one_mul]
  have hdetU : U.det = middle p ^ p := by
    have htri : U.IsUpperTriangular := fun i j hij => by
      change j < i at hij
      rw [hu, if_pos hij]
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag (i : Fin p) : U i i = middle p := by
      rw [hu, if_neg (lt_irrefl i)]
      have heq : i.val + i.rev.val = p - 1 := by
        change i.val + (p - (i.val + 1)) = p - 1
        omega
      rw [heq]
      rfl
    simp [hdiag]
  have hsq : ((p : Residue p) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hunreverse : (A.submatrix id Fin.rev).submatrix id Fin.rev = A := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [shifted_det]
  change A.det = _
  rw [← hunreverse, A228289.det_reverse_columns, hfactor, Matrix.det_mul, hdetU,
    Matrix.det_one_add_smul, hsq, mul_zero, add_zero]
  rw [mul_comm (correction p).trace (p : Residue p)]

/-- The middle moment is a unit and all moments beyond it are divisible by the prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 1 →
  IsUnit (middle p) ∧ ∀ n, p ≤ n → n ≤ 2 * p - 2 → (p : ℤ) ∣ shifted n

/-- The trace of the first-order correction gives the Domb sum. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 1 →
  middle p ^ p * (1 + (p : Residue p) * (correction p).trace) =
    ∑ k ∈ range p, (domb k : Residue p) * ((4 : Residue p)⁻¹) ^ k

theorem main : H1 → H2 → OMA.R_oeis_a228289_R1.H3 := by
  intro h1 h2 p hp hm
  obtain ⟨hunit, htail⟩ := h1 p hp hm
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hhalf : p / 2 = (p - 1) / 2 := by omega
  rw [translated_det p hunit htail, hhalf, h2 p hp hm]

end OMA.R_oeis_a228289_R1_H3_R1
