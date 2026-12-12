import OMAStatements.S_mo_266531
import Mathlib

/-! Schur elimination reduces the rank after cutting all four-cycles through a pivot.
In the residual case every sufficiently large set avoiding a pivot contains the
other vertices of a four-cycle through it.
-- Credit: @sunidhiashtekar
-/


/-! Deleting a pivot and a transversal of its directed four-cycles. -/
namespace TriangleFreePivot

theorem rank_eliminated_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (hp : A p p ≠ 0) : (Matrix.of fun i j => A i j - (A p j / A p p) * A i p).rank < A.rank := by
  let V := Submodule.span ℝ (Set.range A.col)
  let W := Submodule.span ℝ (Set.range (Matrix.of fun i j => A i j - (A p j / A p p) * A i p).col)
  have hWV : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    have e : (Matrix.of fun i j => A i j - (A p j / A p p) * A i p).col j = A.col j - (A p j / A p p) • A.col p := by
      ext i
      rfl
    rw [e]
    exact V.sub_mem (Submodule.subset_span ⟨_, rfl⟩)
      (V.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  have vanish : W ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) p) := by
    apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    change A p j - (A p j / A p p) * A p p = 0
    rw [div_mul_cancel₀ _ hp, sub_self]
  have ne : W ≠ V := by
    intro h
    have hv : A.col p ∈ W := h ▸ (Submodule.subset_span ⟨p, rfl⟩ : A.col p ∈ V)
    have zero := vanish hv
    change A p p = 0 at zero
    exact hp zero
  simpa only [Matrix.rank_eq_finrank_span_cols] using
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hWV ne))

/-- If the kept indices meet no four-cycle through p, elimination keeps the triangle condition. -/
theorem preserves {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (f : Fin m ↪ Fin n) (off : ∀ i, f i ≠ p)
    (diag : ∀ i, A i i ≠ 0)
    (triangle : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i=j ∧ j=k)
    (cut : ∀ i j k, A p (f i) ≠ 0 → A (f i) (f j) ≠ 0 →
      A (f j) (f k) ≠ 0 → A (f k) p ≠ 0 → False) :
    let B := (Matrix.of fun i j => A i j - (A p j / A p p) * A i p).submatrix f f
    (∀ i, B i i ≠ 0) ∧
    (∀ i j k, B i j ≠ 0 → B j k ≠ 0 → B k i ≠ 0 → i=j ∧ j=k) ∧ B.rank < A.rank := by
  dsimp only
  have back (i : Fin m) (hi : A (f i) p ≠ 0) : A p (f i) = 0 := by
    by_contra h
    exact off i (triangle _ _ _ hi h (diag _)).1
  have edge (i j : Fin m) (h : (Matrix.of fun i j => A i j - (A p j / A p p) * A i p) (f i) (f j) ≠ 0) :
      A (f i) (f j) ≠ 0 ∨ A (f i) p ≠ 0 ∧ A p (f j) ≠ 0 := by
    by_contra! bad
    rcases eq_or_ne (A (f i) p) 0 with he|he
    · simp [Matrix.of_apply, bad.1, he] at h
    · simp [Matrix.of_apply, bad.1, bad.2 he] at h
  refine ⟨?_, ?_, (Matrix.rank_submatrix_le _ _ _).trans_lt (rank_eliminated_lt A p (diag p))⟩
  · intro i
    by_cases h : A (f i) p = 0
    · simpa [Matrix.submatrix, Matrix.of_apply, h] using diag (f i)
    · simpa [Matrix.submatrix, Matrix.of_apply, back i h] using diag (f i)
  · intro i j k e₁ e₂ e₃
    rcases edge i j e₁ with hij|⟨hip, hpj⟩ <;>
      rcases edge j k e₂ with hjk|⟨hjp, hpk⟩ <;>
      rcases edge k i e₃ with hki|⟨hkp, hpi⟩
    · exact ⟨f.injective (triangle _ _ _ hij hjk hki).1, f.injective (triangle _ _ _ hij hjk hki).2⟩
    all_goals first
      | exact (cut _ _ _ hpi hij hjk hkp).elim
      | exact (cut _ _ _ hpk hki hij hjp).elim
      | exact (cut _ _ _ hpj hjk hki hip).elim
      | exact (hpi (back i hip)).elim
      | exact (hpj (back j hjp)).elim
      | exact (hpk (back k hkp)).elim

/-- At the least counterexample rank, every system of retained indices avoiding
four-cycles through the pivot has this explicit size bound. -/
theorem cut_bound {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n)
    (f : Fin m ↪ Fin n) (off : ∀ i, f i ≠ p)
    (diag : ∀ i, A i i ≠ 0)
    (triangle : ∀ i j k, A i j ≠ 0 → A j k ≠ 0 → A k i ≠ 0 → i=j ∧ j=k)
    (cut : ∀ i j k, A p (f i) ≠ 0 → A (f i) (f j) ≠ 0 →
      A (f j) (f k) ≠ 0 → A (f k) p ≠ 0 → False)
    (smaller : ∀ (q : ℕ) (B : Matrix (Fin q) (Fin q) ℝ),
      B.rank < A.rank → (∀ i, B i i ≠ 0) →
      (∀ i j k, B i j ≠ 0 → B j k ≠ 0 → B k i ≠ 0 → i=j ∧ j=k) →
      q^2 ≤ B.rank^3) : m^2 ≤ (A.rank - 1)^3 := by
  let B := (Matrix.of fun i j => A i j - (A p j / A p p) * A i p).submatrix f f
  obtain ⟨hd, ht, hr⟩ := preserves A p f off diag triangle cut
  have ranklt : B.rank < A.rank := hr
  exact (smaller m B ranklt hd ht).trans (Nat.pow_le_pow_left (by omega) 3)

end TriangleFreePivot

namespace OMA.R_mo_266531_R2

def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ i j k, A i j * A j k * A k i ≠ 0 → i=j ∧ j=k) →
    (n ≤ 27 ∨ A.rank ≤ 8) → n^2 ≤ A.rank^3

def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ i j k, A i j * A j k * A k i ≠ 0 → i=j ∧ j=k) →
    28 ≤ n → 9 ≤ A.rank →
    (∀ (p : Fin n) (m : ℕ) (f : Fin m ↪ Fin n), (∀ i, f i ≠ p) →
      (A.rank-1)^3 < m^2 →
      ∃ i j k, A p (f i) ≠ 0 ∧ A (f i) (f j) ≠ 0 ∧
        A (f j) (f k) ≠ 0 ∧ A (f k) p ≠ 0) →
    n^2 ≤ A.rank^3

theorem main : H1 → H2 → type_of% @OMA.S_mo_266531.main := by
  intro cases cores n A hd ht
  suffices aux : ∀ r q (B : Matrix (Fin q) (Fin q) ℝ), B.rank = r →
      (∀ i, B i i ≠ 0) →
      (∀ i j k, B i j * B j k * B k i ≠ 0 → i=j ∧ j=k) → q^2 ≤ B.rank^3 by
    exact aux A.rank n A rfl hd ht
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro q B hr hdiag htri
    by_cases small : q ≤ 27 ∨ B.rank ≤ 8
    · exact cases q B hdiag htri small
    apply cores q B hdiag htri (by omega) (by omega)
    intro p m f off big
    by_contra! miss
    apply (not_lt_of_ge (TriangleFreePivot.cut_bound B p f off hdiag
      (fun i j k a b c => htri i j k (mul_ne_zero (mul_ne_zero a b) c)) ?_ ?_)) big
    · intro i j k a b c d
      exact d (miss i j k a b c)
    · intro z C ltRank dd tt
      apply ih C.rank (by omega) z C rfl dd
      intro i j k hprod
      obtain ⟨hab,hc⟩ := mul_ne_zero_iff.mp hprod
      obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hab
      exact tt i j k ha hb hc

end OMA.R_mo_266531_R2
