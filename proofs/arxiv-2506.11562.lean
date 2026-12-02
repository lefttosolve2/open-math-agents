import OMAStatements.S_arxiv_2506_11562
import Mathlib

namespace OMA.S_arxiv_2506_11562.W272

open OMA.S_arxiv_2506_11562

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

omit [LieAlgebra ℂ g] in

lemma coeff_cons_zero {k : ℕ} (y : Fin k → g) :
    coefficient (Fin.cons (0 : g) y : Fin (k + 1) → g) 0 = 0 := by
  simp [coefficient]

omit [LieAlgebra ℂ g] in
lemma coeff_cons_succ {k : ℕ} (y : Fin k → g) (j : ℕ) :
    coefficient (Fin.cons (0 : g) y : Fin (k + 1) → g) (j + 1) = coefficient y j := by
  by_cases hj : j < k
  · have h2 : j + 1 < k + 1 := by omega
    simp only [coefficient, hj, h2, dif_pos]
    exact Fin.cons_succ (α := fun _ => g) 0 y ⟨j, hj⟩
  · have h2 : ¬ j + 1 < k + 1 := by omega
    simp only [coefficient, hj, h2, dif_neg, not_false_eq_true]

lemma truncAdj_cons (x : ℕ → g) {k : ℕ} (y : Fin k → g) :
    truncAdj x (k + 1) (Fin.cons (0 : g) y) = Fin.cons (0 : g) (truncAdj x k y) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · show ∑ j ∈ Finset.range (0 + 1), _ = _
    simp [coeff_cons_zero]
  · intro i
    show ∑ j ∈ Finset.range (i.val + 1 + 1), _ = _
    rw [Finset.sum_range_succ', coeff_cons_zero, lie_zero, add_zero]
    simp only [Fin.cons_succ]
    show _ = ∑ j ∈ Finset.range (i.val + 1), _
    apply Finset.sum_congr rfl
    intro j _
    rw [coeff_cons_succ]
    congr 2
    simp only [Fin.val_succ]
    omega

lemma truncAdj_init (x : ℕ → g) {k : ℕ} (y : Fin (k + 1) → g) (i : Fin k) :
    truncAdj x k (Fin.init y) i = truncAdj x (k + 1) y (Fin.castSucc i) := by
  show ∑ j ∈ Finset.range (i.val + 1), _ = ∑ j ∈ Finset.range (i.val + 1), _
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j < k := by
    have := Finset.mem_range.mp hj
    have := i.isLt
    omega
  have hj'' : j < k + 1 := by omega
  simp only [coefficient, hj', hj'', dif_pos]
  rfl

/-- the shift map -/
def shiftL (k : ℕ) : (Fin k → g) →ₗ[ℂ] (Fin (k + 1) → g) where
  toFun y := Fin.cons (0 : g) y
  map_add' y z := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_smul' r y := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma shiftL_apply (k : ℕ) (y : Fin k → g) : shiftL k y = Fin.cons (0 : g) y := rfl

/-- shift restricted to kernels -/
def shiftK (x : ℕ → g) (k : ℕ) :
    LinearMap.ker (truncAdj x k) →ₗ[ℂ] LinearMap.ker (truncAdj x (k + 1)) :=
  ((shiftL k).comp (LinearMap.ker (truncAdj x k)).subtype).codRestrict _ (by
    intro y
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, shiftL_apply]
    rw [truncAdj_cons, LinearMap.mem_ker.mp y.2]
    funext i
    refine Fin.cases ?_ ?_ i <;> simp)

/-- head restricted to kernel -/
def headK (x : ℕ → g) (k : ℕ) : LinearMap.ker (truncAdj x (k + 1)) →ₗ[ℂ] g :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + 1) => g) 0).comp
    (LinearMap.ker (truncAdj x (k + 1))).subtype

lemma shiftK_inj (x : ℕ → g) (k : ℕ) : Function.Injective (shiftK x k) := by
  intro a b h
  have h2 := congrArg (fun v : LinearMap.ker (truncAdj x (k + 1)) => Fin.tail (v : Fin (k+1) → g)) h
  apply Subtype.ext
  simpa [shiftK, shiftL_apply] using h2

lemma range_shiftK (x : ℕ → g) (k : ℕ) :
    LinearMap.range (shiftK x k) = LinearMap.ker (headK x k) := by
  ext v
  constructor
  · rintro ⟨y, rfl⟩
    simp [headK, shiftK, shiftL_apply]
  · intro hv
    have h0 : (v : Fin (k + 1) → g) 0 = 0 := by
      simpa [headK] using hv
    have hcons : (Fin.cons (0 : g) (Fin.tail (v : Fin (k + 1) → g)) : Fin (k + 1) → g) = v := by
      rw [← h0]; exact Fin.cons_self_tail _
    have hmem : Fin.tail (v : Fin (k + 1) → g) ∈ LinearMap.ker (truncAdj x k) := by
      rw [LinearMap.mem_ker]
      funext i
      have := congrFun (truncAdj_cons x (Fin.tail (v : Fin (k + 1) → g))) i.succ
      rw [hcons, LinearMap.mem_ker.mp v.2] at this
      simpa using this.symm
    refine ⟨⟨_, hmem⟩, ?_⟩
    apply Subtype.ext
    simp only [shiftK, LinearMap.codRestrict_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, shiftL_apply]
    exact hcons

variable [FiniteDimensional ℂ g]

lemma rk (x : ℕ → g) (k : ℕ) :
    Module.finrank ℂ (LinearMap.ker (truncAdj x (k + 1))) =
      Module.finrank ℂ (LinearMap.range (headK x k)) +
        Module.finrank ℂ (LinearMap.ker (truncAdj x k)) := by
  rw [← (headK x k).finrank_range_add_finrank_ker, ← range_shiftK,
    LinearMap.finrank_range_of_inj (shiftK_inj x k)]

lemma mono (x : ℕ → g) (k : ℕ) :
    Module.finrank ℂ (LinearMap.range (headK x (k + 1))) ≤
      Module.finrank ℂ (LinearMap.range (headK x k)) := by
  apply Submodule.finrank_mono
  rintro z ⟨v, rfl⟩
  have hmem : Fin.init (v : Fin (k + 2) → g) ∈ LinearMap.ker (truncAdj x (k + 1)) := by
    rw [LinearMap.mem_ker]
    funext i
    rw [truncAdj_init, LinearMap.mem_ker.mp v.2]
    rfl
  exact ⟨⟨_, hmem⟩, rfl⟩

end OMA.S_arxiv_2506_11562.W272

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_11562.main := by
  intro g _ _ _ x m
  show Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2 + 1))) +
      Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 1))) ≤
    2 * Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2)))
  have h1 := OMA.S_arxiv_2506_11562.W272.rk x (m + 2)
  have h2 : Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 2))) =
      Module.finrank ℂ (LinearMap.range (OMA.S_arxiv_2506_11562.W272.headK x (m + 1))) +
        Module.finrank ℂ (LinearMap.ker (OMA.S_arxiv_2506_11562.truncAdj x (m + 1))) :=
    OMA.S_arxiv_2506_11562.W272.rk x (m + 1)
  have h3 : Module.finrank ℂ (LinearMap.range (OMA.S_arxiv_2506_11562.W272.headK x (m + 2))) ≤
      Module.finrank ℂ (LinearMap.range (OMA.S_arxiv_2506_11562.W272.headK x (m + 1))) :=
    OMA.S_arxiv_2506_11562.W272.mono x (m + 1)
  omega
