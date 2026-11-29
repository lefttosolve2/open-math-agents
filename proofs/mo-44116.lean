import OMAStatements.S_mo_44116
import Mathlib

namespace OMA.Proof_mo_44116

private abbrev M2 := Matrix (Fin 2) (Fin 2) (ZMod 2)

private def N : M2 := !![0, 1; 0, 0]

private lemma N_mul_N : N * N = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma lift_nilpotent (p : FreeAlgebra (ZMod 2) (Fin 2)) :
    ∃ c₀ c₁ c₂ : ZMod 2, ∀ a b : ZMod 2,
      FreeAlgebra.lift (ZMod 2) ![a • N, b • N] p =
        c₀ • (1 : M2) + (c₁ * a + c₂ * b) • N := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨r, 0, 0, fun a b => ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | grade1 i =>
    fin_cases i
    · refine ⟨0, 1, 0, fun a b => ?_⟩
      simp
    · refine ⟨0, 0, 1, fun a b => ?_⟩
      simp
  | add x y ihx ihy =>
    rcases ihx with ⟨c₀, c₁, c₂, hx⟩
    rcases ihy with ⟨d₀, d₁, d₂, hy⟩
    refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, fun a b => ?_⟩
    rw [map_add, hx a b, hy a b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N] <;> ring
  | mul x y ihx ihy =>
    rcases ihx with ⟨c₀, c₁, c₂, hx⟩
    rcases ihy with ⟨d₀, d₁, d₂, hy⟩
    refine ⟨c₀ * d₀, c₀ * d₁ + c₁ * d₀, c₀ * d₂ + c₂ * d₀, fun a b => ?_⟩
    rw [map_mul, hx a b, hy a b]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma main_proof :
    ¬ ∀ (k : Type) [Field k] [Fintype k], ∃ p : FreeAlgebra k (Fin 2),
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) k) (v : Fin n → k),
        (FreeAlgebra.lift k ![A, B] p).mulVec v = 0 ↔ (A.mulVec v = 0 ∧ B.mulVec v = 0) := by
  intro hall
  obtain ⟨p, hp⟩ := hall (ZMod 2)
  obtain ⟨c₀, c₁, c₂, hform⟩ := lift_nilpotent p
  let v : Fin 2 → ZMod 2 := ![0, 1]
  have hNv : N.mulVec v ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [N, v, Matrix.mulVec, dotProduct] at h0
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [v] at h1
  have h00 : (FreeAlgebra.lift (ZMod 2) ![(0 : ZMod 2) • N, (0 : ZMod 2) • N] p).mulVec v = 0 :=
    (hp 2 ((0 : ZMod 2) • N) ((0 : ZMod 2) • N) v).mpr (by simp)
  rw [hform 0 0] at h00
  simp only [mul_zero, add_zero, zero_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at h00
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    rintro ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr rfl
  have hc₀ : c₀ = 0 := by
    rcases hz2 c₀ with rfl | rfl
    · rfl
    · rw [one_smul] at h00
      exact absurd h00 hv_ne
  have h10 : (FreeAlgebra.lift (ZMod 2) ![(1 : ZMod 2) • N, (0 : ZMod 2) • N] p).mulVec v ≠ 0 := by
    intro h
    have h' := ((hp 2 ((1 : ZMod 2) • N) ((0 : ZMod 2) • N) v).mp h).1
    rw [one_smul] at h'
    exact hNv h'
  rw [hform 1 0, hc₀] at h10
  simp only [zero_smul, zero_add, mul_one, mul_zero, add_zero, Matrix.smul_mulVec] at h10
  have hc₁ : c₁ = 1 := by
    rcases hz2 c₁ with rfl | rfl
    · rw [zero_smul] at h10
      exact absurd rfl h10
    · rfl
  have h01 : (FreeAlgebra.lift (ZMod 2) ![(0 : ZMod 2) • N, (1 : ZMod 2) • N] p).mulVec v ≠ 0 := by
    intro h
    have h' := ((hp 2 ((0 : ZMod 2) • N) ((1 : ZMod 2) • N) v).mp h).2
    rw [one_smul] at h'
    exact hNv h'
  rw [hform 0 1, hc₀] at h01
  simp only [zero_smul, zero_add, mul_one, mul_zero, add_zero, Matrix.smul_mulVec] at h01
  have hc₂ : c₂ = 1 := by
    rcases hz2 c₂ with rfl | rfl
    · rw [zero_smul] at h01
      exact absurd rfl h01
    · rfl
  have h11 : (FreeAlgebra.lift (ZMod 2) ![(1 : ZMod 2) • N, (1 : ZMod 2) • N] p).mulVec v = 0 := by
    rw [hform 1 1, hc₀, hc₁, hc₂]
    have h2 : (1 : ZMod 2) * 1 + 1 * 1 = 0 := by decide
    rw [h2]
    simp
  have hbad := ((hp 2 ((1 : ZMod 2) • N) ((1 : ZMod 2) • N) v).mp h11).1
  rw [one_smul] at hbad
  exact hNv hbad

end OMA.Proof_mo_44116

theorem OMA.solution : type_of% @OMA.S_mo_44116.main :=
  OMA.Proof_mo_44116.main_proof
