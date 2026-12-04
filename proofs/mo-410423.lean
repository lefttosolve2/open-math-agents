import OMAStatements.S_mo_410423
import Mathlib

open OMA.S_mo_410423
open scoped Matrix.Norms.Frobenius

private lemma hermDimMo (n : ℕ) : Module.finrank ℝ (HermitianSpace n) = n^2 := by
  let f : HermitianSpace n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun x i j => (x.val i j).re + (x.val i j).im
      map_add' := by intro x y; ext i j; change (x.val i j + y.val i j).re + (x.val i j + y.val i j).im = ((x.val i j).re + (x.val i j).im) + ((y.val i j).re + (y.val i j).im); simp; ring
      map_smul' := by intro r x; ext i j; change (r • x.val i j).re + (r • x.val i j).im = r * _; simp [mul_add] }
  have starH (x : HermitianSpace n) (i j : Fin n) : star (x.val j i) = x.val i j := congrFun (congrFun (x.property : star x.val = x.val) i) j
  have inj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    ext i j : 2
    have h1 := congrFun (congrFun h i) j
    have h2 := congrFun (congrFun h j) i
    change (x.val i j).re + (x.val i j).im = (y.val i j).re + (y.val i j).im at h1
    change (x.val j i).re + (x.val j i).im = (y.val j i).re + (y.val j i).im at h2
    rw [← starH x j i, ← starH y j i] at h2
    simp at h2
    apply Complex.ext <;> linarith
  have surj : Function.Surjective f := by
    intro m
    let a : Square n := fun i j => ⟨(m i j + m j i)/2, (m i j - m j i)/2⟩
    have ha : star a = a := by
      ext i j : 2
      change star (a j i) = a i j
      apply Complex.ext <;> simp [a] <;> ring
    refine ⟨⟨a, ha⟩, ?_⟩
    ext i j
    change (m i j + m j i)/2 + (m i j - m j i)/2 = _
    ring
  rw [(LinearEquiv.ofBijective f ⟨inj,surj⟩).finrank_eq]
  let e : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun m p => m p.1 p.2
      invFun := fun g i j => g (i,j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi]
  simp [pow_two]

private noncomputable def coord {n : ℕ} : Square n →ₗ[ℝ] Coordinates n :=
  { toFun := fun x => WithLp.toLp 2 fun p => if p.1 then (x p.2.1 p.2.2).re else (x p.2.1 p.2.2).im
    map_add' := by intro x y; ext ⟨b,i,j⟩; cases b <;> rfl
    map_smul' := by intro r x; ext ⟨b,i,j⟩; cases b <;> simp [Matrix.smul_apply] }

private lemma coord_norm {n : ℕ} (x : Square n) : ‖coord x‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def]
  simp [coord, Fintype.sum_prod_type, Complex.sq_norm]
  have hn : 0 ≤ ∑ i, ∑ j, Complex.normSq (x i j) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hh := Real.sq_sqrt hn
  rw [Real.sqrt_eq_rpow, one_div] at hh
  rw [hh]
  simp [Complex.normSq_apply, ← sq, Finset.sum_add_distrib]

private lemma prodN {n : ℕ} (v : Residual n) : ‖v‖^2 = ‖v.ofLp.1‖^2 + ‖v.ofLp.2‖^2 := by
  simp only [← real_inner_self_eq_norm_sq]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨hermDimMo n, ?_⟩
  let C : HermitianSpace n →ₗ[ℝ] Square n :=
    { toFun := fun x => x.val * B.val - B.val * x.val
      map_add' := by intro x y; simp [add_mul, mul_add]; abel
      map_smul' := by intro r x; simp [smul_mul_assoc, mul_smul_comm, smul_sub] }
  let F := (Real.sqrt α • coord.comp (selfAdjoint.submodule ℝ (Square n)).subtype).prod (Real.sqrt β • coord.comp C)
  refine ⟨(WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp F, WithLp.toLp 2 (Real.sqrt α • coord A.val, 0), ?_⟩
  intro X
  rw [prodN]
  change ‖Real.sqrt α • coord X.val - Real.sqrt α • coord A.val‖^2 + ‖Real.sqrt β • coord (X.val * B.val - B.val * X.val) - 0‖^2 = _
  rw [← smul_sub, ← map_sub, sub_zero, norm_smul, norm_smul, mul_pow, mul_pow, coord_norm, coord_norm]
  simp [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
