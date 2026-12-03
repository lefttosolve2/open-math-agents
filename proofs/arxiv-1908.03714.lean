import OMAStatements.S_arxiv_1908_03714
import Mathlib

/-!
With `F = vecMulLinear B` we have `(F ^ m) v = v ᵥ* B ^ m`. The eventual range and the eventual
kernel are both `F`-invariant, so the projection commutes with `F ^ m`. The eventual kernel lies
in `ker (F ^ m)` for `m ≥ n = finrank`, which gives `v ᵥ* B ^ m = π v ᵥ* B ^ m`. For an integer row
`z`, `π z ᵥ* B ^ n = z ᵥ* A ^ n` is integral (and nonnegative when `z ≥ 0`, `A ≥ 0`).
-/

open Matrix in
open OMA.S_arxiv_1908_03714 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA
  dsimp only
  have hpow : ∀ (M : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ),
      (M.vecMulLinear ^ m) v = v ᵥ* M ^ m := by
    intro M m
    induction m with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ M.vecMulLinear k, Module.End.mul_apply, ih, Matrix.vecMulLinear_apply,
        Matrix.vecMul_vecMul, ← pow_succ']
  obtain ⟨F, hF⟩ : ∃ F, F = (rationalMatrix A).vecMulLinear := ⟨_, rfl⟩
  have hpowF : ∀ (m : ℕ) (v : Fin n → ℚ), (F ^ m) v = v ᵥ* rationalMatrix A ^ m := by
    rw [hF]; exact hpow _
  have hR : ∀ w, w ∈ eventualRange A ↔ ∀ k, w ∈ LinearMap.range (F ^ k) := by
    intro w; rw [hF]; exact Submodule.mem_iInf _
  have hKdef : eventualKernel A = ⨆ k, LinearMap.ker (F ^ k) := by rw [hF]; rfl
  have hKm : ∀ m, n ≤ m → eventualKernel A ≤ LinearMap.ker (F ^ m) := by
    intro m hm
    rw [hKdef]
    exact iSup_le fun j => (Module.End.ker_pow_le_ker_pow_finrank F j).trans
      (Module.End.ker_pow_eq_ker_pow_finrank_of_le (by rw [Module.finrank_fin_fun]; exact hm)).ge
  have hPmem : ∀ v, rangeProjection A v ∈ eventualRange A := fun v => by
    unfold rangeProjection; exact Submodule.projection_apply_mem _ v
  have hPsub : ∀ v, v - rangeProjection A v ∈ eventualKernel A := fun v => by
    unfold rangeProjection; exact Submodule.sub_projection_mem _ v
  have hPR : ∀ w ∈ eventualRange A, rangeProjection A w = w := fun w hw => by
    unfold rangeProjection; exact Submodule.projection_apply_of_mem_left _ hw
  have hPK : ∀ w ∈ eventualKernel A, rangeProjection A w = 0 := fun w hw => by
    unfold rangeProjection; exact Submodule.projection_apply_of_mem_right _ hw
  have hRinv : ∀ m, ∀ w ∈ eventualRange A, (F ^ m) w ∈ eventualRange A := by
    intro m w hw
    rw [hR] at hw ⊢
    intro k
    obtain ⟨u, hu⟩ := hw k
    refine ⟨(F ^ m) u, ?_⟩
    rw [← hu]
    exact LinearMap.congr_fun (pow_mul_comm F k m) u
  have hKinv : ∀ m, ∀ w ∈ eventualKernel A, (F ^ m) w ∈ eventualKernel A := by
    intro m w hw
    have h0 : (F ^ n) w = 0 := LinearMap.mem_ker.mp (hKm n le_rfl hw)
    rw [hKdef]
    refine Submodule.mem_iSup_of_mem n ?_
    rw [LinearMap.mem_ker, show (F ^ n) ((F ^ m) w) = (F ^ m) ((F ^ n) w) from
      LinearMap.congr_fun (pow_mul_comm F n m) w, h0, map_zero]
  have hfirst : ∀ (v : Fin n → ℚ) (m : ℕ), rangeProjection A (v ᵥ* rationalMatrix A ^ m) =
      rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m
    have hsplit : (F ^ m) v =
        (F ^ m) (rangeProjection A v) + (F ^ m) (v - rangeProjection A v) := by
      rw [← map_add]
      congr 1
      abel
    rw [← hpowF, ← hpowF, hsplit, map_add, hPR _ (hRinv m _ (hPmem v)),
      hPK _ (hKinv m _ (hPsub v)), add_zero]
  have hsecond : ∀ (v : Fin n → ℚ) (m : ℕ), n ≤ m →
      v ᵥ* rationalMatrix A ^ m = rangeProjection A v ᵥ* rationalMatrix A ^ m := by
    intro v m hm
    rw [← hpowF, ← hpowF, ← sub_eq_zero, ← map_sub]
    exact LinearMap.mem_ker.mp (hKm m hm (hPsub v))
  have hcast : ∀ (z : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℤ),
      (fun i => (z i : ℚ)) ᵥ* (Int.castRingHom ℚ).mapMatrix M = fun i => ((z ᵥ* M) i : ℚ) := by
    intro z M
    funext i
    simp [Matrix.vecMul, dotProduct]
  have hBn : rationalMatrix A ^ n = (Int.castRingHom ℚ).mapMatrix (A ^ n) := by
    rw [rationalMatrix, map_pow]
  have hApow : ∀ k i j, 0 ≤ (A ^ k) i j := by
    intro k
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)
  refine ⟨fun v m => ⟨hfirst v m, hsecond v m⟩, fun z => ⟨?_, fun hz => ?_⟩⟩
  · exact ⟨hPmem _, n, z ᵥ* A ^ n, by rw [← hsecond _ n le_rfl, hBn, hcast]⟩
  · refine ⟨hPmem _, n, z ᵥ* A ^ n, fun i => ?_, by rw [← hsecond _ n le_rfl, hBn, hcast]⟩
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hz j) (hApow n j i)
