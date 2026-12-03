import OMAStatements.S_mo_221918
import Mathlib

/-!
Apply the hypothesis to the all-ones matrix of size `n = 2 k`. Each of the two constant sign
vectors contributes `(n ^ 2 - n) ^ (2 k)` to the left side, while the right side equals
`2 ^ n * C * (2 * n ^ (2 k))`. Dividing by `2 * n ^ (2 k)` gives `(n - 1) ^ (2 k) ≤ 2 ^ n * C`.
-/

private lemma quad_ones (N : ℕ) (b : Bool) :
    OMA.S_mo_221918.quad (Matrix.of fun _ _ : Fin N => (1 : ℝ)) (fun _ => b) = (N : ℝ) * N := by
  have hb : OMA.S_mo_221918.sign b * OMA.S_mo_221918.sign b = 1 := by
    cases b <;> simp [OMA.S_mo_221918.sign]
  unfold OMA.S_mo_221918.quad
  simp only [Matrix.of_apply, mul_one, hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private lemma trace_ones (N : ℕ) :
    (Matrix.of fun _ _ : Fin N => (1 : ℝ)).trace = (N : ℝ) := by
  simp [Matrix.trace]

private lemma ones_mul_ones (N : ℕ) :
    (Matrix.of fun _ _ : Fin N => (1 : ℝ)) * (Matrix.of fun _ _ : Fin N => (1 : ℝ)) =
      (N : ℝ) • (Matrix.of fun _ _ : Fin N => (1 : ℝ)) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma ones_pow (N m : ℕ) :
    ((N : ℝ) • (Matrix.of fun _ _ : Fin N => (1 : ℝ))) ^ (m + 1) =
      (N : ℝ) ^ (2 * m + 1) • (Matrix.of fun _ _ : Fin N => (1 : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, ones_mul_ones, smul_smul, smul_smul]
    congr 1

theorem OMA.solution : type_of% @OMA.S_mo_221918.main := by
  intro k C hk hV
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hJt : (Matrix.of fun _ _ : Fin (2 * (m + 1)) => (1 : ℝ)).transpose =
      Matrix.of fun _ _ : Fin (2 * (m + 1)) => (1 : ℝ) := Matrix.ext fun _ _ => rfl
  have h := hV (2 * (m + 1)) (Matrix.of fun _ _ => (1 : ℝ))
  rw [hJt, ones_mul_ones, ones_pow, Matrix.trace_smul, Matrix.trace_smul, trace_ones] at h
  have hne : (fun _ : Fin (2 * (m + 1)) => true) ≠ (fun _ => false) := by
    intro h0
    have h1 := congrFun h0 ⟨0, by omega⟩
    simp at h1
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({fun _ => true, fun _ => false} : Finset (Fin (2 * (m + 1)) → Bool)))
    (f := fun s => |OMA.S_mo_221918.quad (Matrix.of fun _ _ : Fin (2 * (m + 1)) => (1 : ℝ)) s -
      ((2 * (m + 1) : ℕ) : ℝ)| ^ (2 * (m + 1)))
    (fun s _ _ => by positivity)
  rw [Finset.sum_pair hne, quad_ones, quad_ones] at h2
  have h3 := h2.trans h
  have hν : (2 : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    push_cast
    linarith
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = ((2 * (m + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hνdef] at h3 hν ⊢
  have hP : 0 < ν ^ (2 * (m + 1)) := pow_pos (by linarith) _
  have e1 : |ν * ν - ν| ^ (2 * (m + 1)) = ν ^ (2 * (m + 1)) * (ν - 1) ^ (2 * (m + 1)) := by
    rw [Even.pow_abs (⟨m + 1, by ring⟩ : Even (2 * (m + 1))), ← mul_pow]
    congr 1
    ring
  have e2 : (ν • ν) ^ (m + 1) + ν ^ (2 * m + 1) • ν = 2 * ν ^ (2 * (m + 1)) := by
    simp only [smul_eq_mul]
    ring
  rw [e1, e2] at h3
  have key : ν ^ (2 * (m + 1)) * (ν - 1) ^ (2 * (m + 1)) ≤
      ν ^ (2 * (m + 1)) * (2 ^ (2 * (m + 1)) * C) := by
    nlinarith [h3]
  exact le_of_mul_le_mul_left key hP
