import OMAStatements.S_arxiv_1908_03714
import Mathlib

namespace OMA.P_arxiv_1908_03714

open Matrix

lemma pow_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.vecMulLinear_apply, vecMul_vecMul, ← pow_succ]

lemma proj_comm {E : Type*} [AddCommGroup E] [Module ℚ E] (p q : Submodule ℚ E) (h : IsCompl p q)
    (f : E →ₗ[ℚ] E) (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) (w : E) :
    p.projection q h (f w) = f (p.projection q h w) := by
  have hw := Submodule.projection_add_projection_eq_self h w
  rw [show f w = f (p.projection q h w) + f (q.projection p h.symm w) by rw [← map_add, hw],
    map_add, Submodule.projection_apply_of_mem_left h (hp _ (Submodule.projection_apply_mem h w)),
    Submodule.projection_apply_of_mem_right h (hq _ (Submodule.projection_apply_mem h.symm w)),
    add_zero]

lemma proj_comm_pow {E : Type*} [AddCommGroup E] [Module ℚ E] (p q : Submodule ℚ E)
    (h : IsCompl p q) (f : E →ₗ[ℚ] E) (hp : ∀ x ∈ p, f x ∈ p) (hq : ∀ x ∈ q, f x ∈ q) (m : ℕ)
    (w : E) : p.projection q h ((f ^ m) w) = (f ^ m) (p.projection q h w) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, proj_comm p q h f hp hq]

lemma comm_apply {E : Type*} [AddCommGroup E] [Module ℚ E] (f : E →ₗ[ℚ] E) (m : ℕ) (y : E) :
    (f ^ m) (f y) = f ((f ^ m) y) := by
  rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]

lemma kerK {n : ℕ} (f : Module.End ℚ (Fin n → ℚ)) :
    (⨆ m : ℕ, LinearMap.ker (f ^ m)) = LinearMap.ker (f ^ n) := by
  apply le_antisymm
  · refine iSup_le fun m => ?_
    have := Module.End.ker_pow_le_ker_pow_finrank f m
    rwa [Module.finrank_fin_fun] at this
  · exact le_iSup (fun m : ℕ => LinearMap.ker (f ^ m)) n

lemma key {n : ℕ} (f : Module.End ℚ (Fin n → ℚ))
    (h : IsCompl (⨅ m : ℕ, LinearMap.range (f ^ m)) (⨆ m : ℕ, LinearMap.ker (f ^ m)))
    (w : Fin n → ℚ) (m : ℕ) :
    (⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m)) h
        ((f ^ m) w) =
      (f ^ m) ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m)) h
        w) ∧
    (n ≤ m → (f ^ m) w = (f ^ m)
      ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m)) h w)) := by
  have hp : ∀ x ∈ (⨅ m : ℕ, LinearMap.range (f ^ m)), f x ∈ (⨅ m : ℕ, LinearMap.range (f ^ m)) := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro k
    obtain ⟨y, hy⟩ := hx k
    exact ⟨f y, by rw [comm_apply, hy]⟩
  have hq : ∀ x ∈ (⨆ m : ℕ, LinearMap.ker (f ^ m)), f x ∈ (⨆ m : ℕ, LinearMap.ker (f ^ m)) := by
    intro x hx
    rw [kerK] at hx ⊢
    rw [LinearMap.mem_ker] at hx ⊢
    rw [comm_apply, hx, map_zero]
  refine ⟨proj_comm_pow _ _ h f hp hq m w, fun hm => ?_⟩
  have h1 := (Submodule.projection_eq_self_sub_projection h w) ▸
    Submodule.projection_apply_mem h.symm w
  have h2 : w - (⨅ m : ℕ, LinearMap.range (f ^ m)).projection (⨆ m : ℕ, LinearMap.ker (f ^ m)) h w
      ∈ LinearMap.ker (f ^ m) := by
    rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (by rw [Module.finrank_fin_fun]; exact hm),
      Module.finrank_fin_fun, ← kerK]
    exact h1
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

lemma pow_nonneg' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    ∀ i j, 0 ≤ (A ^ k) i j := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

lemma castZQ_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) (k : ℕ) :
    (fun i => (z i : ℚ)) ᵥ* OMA.S_arxiv_1908_03714.rationalMatrix A ^ k =
      fun i => (((z ᵥ* A ^ k) i : ℤ) : ℚ) := by
  rw [OMA.S_arxiv_1908_03714.rationalMatrix, ← map_pow]
  ext i
  simp [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply]

end OMA.P_arxiv_1908_03714

open Matrix OMA.P_arxiv_1908_03714 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  dsimp only
  have k : ∀ (v : Fin n → ℚ) (m : ℕ),
      OMA.S_arxiv_1908_03714.rangeProjection A (v ᵥ* OMA.S_arxiv_1908_03714.rationalMatrix A ^ m) =
        OMA.S_arxiv_1908_03714.rangeProjection A v ᵥ* OMA.S_arxiv_1908_03714.rationalMatrix A ^ m ∧
      (n ≤ m → v ᵥ* OMA.S_arxiv_1908_03714.rationalMatrix A ^ m =
        OMA.S_arxiv_1908_03714.rangeProjection A v ᵥ* OMA.S_arxiv_1908_03714.rationalMatrix A ^ m) := by
    intro v m
    have := key (OMA.S_arxiv_1908_03714.rationalMatrix A).vecMulLinear
      (OMA.S_arxiv_1908_03714.rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm
      v m
    simp only [pow_apply] at this
    exact this
  refine ⟨fun v m => k v m, fun z => ⟨⟨Submodule.projection_apply_mem _ _, n, Matrix.vecMul z (A ^ n), ?_⟩,
    fun hz => ⟨Submodule.projection_apply_mem _ _, n, Matrix.vecMul z (A ^ n), ?_, ?_⟩⟩⟩
  · rw [← (k _ n).2 le_rfl, castZQ_eq]
  · intro i
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hz l) (pow_nonneg' A hA n l i)
  · rw [← (k _ n).2 le_rfl, castZQ_eq]
