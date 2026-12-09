import OMAStatements.S_mo_422031
import Mathlib

/-!
# Proof of MathOverflow 422031 (SL₂(𝔽₂) centralizer of maximal split torus)

Proves `OMA.S_mo_422031.main`: over `𝔽₂`, the element `g = !![1, 1; 0, 1] ∈ SL₂(𝔽₂)`
centralizes `S(𝔽₂) = {1}`, hence belongs to `{g | ∀ s ∈ Sk, g * s = s * g}`.
On the other hand, since `K = AlgebraicClosure (ZMod 2)` is algebraically closed,
`X^2 + X + 1` has a root `α ∈ Kˣ` with `α⁻¹ = α + 1 ≠ α`, and `g` does not commute
with `diag α`, so `g ∉ ZGSk`.
-/

open OMA.S_mo_422031

private def gMat : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![1, 1; 0, 1]

private def gElem : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2) :=
  ⟨gMat, by simp [gMat, Matrix.det_fin_two]⟩

private lemma zmod2_unit_eq_one (t : (ZMod 2)ˣ) : t = 1 := by
  ext
  fin_cases t
  rfl

private lemma gElem_mem_rhs : gElem ∈ {g | ∀ s ∈ Sk, g * s = s * g} := by
  intro s ⟨t, ht⟩
  have ht1 : t = 1 := zmod2_unit_eq_one t
  have hs1 : s = 1 := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) => M i j) ht
    fin_cases i <;> fin_cases j <;> simp [diag, ht1] at h ⊢ <;> exact h
  rw [hs1, mul_one, one_mul]

private lemma exists_nontrivial_unit : ∃ t : Kˣ, (t : K) ≠ ((t⁻¹ : Kˣ) : K) := by
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : p.degree = 2 := by
    dsimp [p]
    compute_degree!
  have hne : p.degree ≠ 0 := by rw [hdeg]; decide
  rcases IsAlgClosed.exists_root p hne with ⟨α, hα⟩
  have hα_eq : α ^ 2 + α + 1 = 0 := by
    simpa [p] using hα
  have hchar : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have hmul : α * (α + 1) = 1 := by
    have : α * (α + 1) - 1 = α ^ 2 + α + 1 - 2 := by ring
    rw [hα_eq, hchar] at this
    simpa [sub_eq_zero] using this
  let t : Kˣ := ⟨α, α + 1, hmul, by rw [mul_comm]; exact hmul⟩
  refine ⟨t, ?_⟩
  change α ≠ α + 1
  intro heq
  simpa using congrArg (· - α) heq.symm

private lemma gElem_not_mem_ZGSk : gElem ∉ ZGSk := by
  intro hg
  rcases exists_nontrivial_unit with ⟨t, ht⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) (hg t)
  simp only [gElem, gMat, diag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    map_one, one_mul, add_zero, mul_one, zero_add] at h01
  exact ht h01.symm


/-- Affirmative proof of `OMA.S_mo_422031.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_422031.main := fun h => gElem_not_mem_ZGSk (h ▸ gElem_mem_rhs)
