import OMAStatements.S_arxiv_1908_03714

open Matrix OMA.S_arxiv_1908_03714

lemma OMA.aux_pow_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Fin n → ℚ) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.vecMulLinear_apply, vecMul_vecMul, pow_succ]

lemma OMA.aux_nonneg_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _ => mul_nonneg (ih i k) (hA k j))

lemma OMA.aux_cast {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (m : ℕ) (z : Fin n → ℤ) :
    (fun i => (z i : ℚ)) ᵥ* rationalMatrix A ^ m = fun i => (((z ᵥ* A ^ m) i : ℤ) : ℚ) := by
  have : rationalMatrix A ^ m = (A ^ m).map (Int.castRingHom ℚ) := by
    unfold rationalMatrix
    rw [← map_pow]; rfl
  rw [this]
  funext i
  exact (RingHom.map_vecMul (Int.castRingHom ℚ) (A ^ m) z i).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA B π
  set f := (rationalMatrix A).vecMulLinear with hf
  have hpow : ∀ m v, (f ^ m) v = v ᵥ* B ^ m := fun m v => OMA.aux_pow_apply _ m v
  have hc : IsCompl (eventualRange A) (eventualKernel A) :=
    f.isCompl_iSup_ker_pow_iInf_range_pow.symm
  have hπ : ∀ x, π x = (eventualRange A).projection (eventualKernel A) hc x := fun x => rfl
  -- invariance
  have hR : ∀ m x, x ∈ eventualRange A → (f ^ m) x ∈ eventualRange A := by
    intro m x hx
    simp only [eventualRange, Submodule.mem_iInf] at hx ⊢
    intro j
    obtain ⟨y, hy⟩ := hx j
    refine ⟨(f ^ m) y, ?_⟩
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, hy]
  have hKn : eventualKernel A ≤ LinearMap.ker (f ^ n) := by
    refine iSup_le fun j => ?_
    have h := Module.End.ker_pow_le_ker_pow_finrank f j
    simpa only [Module.finrank_fin_fun] using h
  have hK : ∀ m x, x ∈ eventualKernel A → (f ^ m) x ∈ eventualKernel A := by
    intro m x hx
    have h1 := hKn hx
    have h2 : (f ^ m) x ∈ LinearMap.ker (f ^ n) := by
      rw [LinearMap.mem_ker] at h1 ⊢
      rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, h1, map_zero]
    exact (le_iSup (fun j => LinearMap.ker (f ^ j)) n) h2
  have hsub : ∀ v, v - π v ∈ eventualKernel A := fun v =>
    Submodule.sub_projection_mem hc v
  have hmem : ∀ v, π v ∈ eventualRange A := fun v => Submodule.projection_apply_mem hc v
  have part1 : ∀ (v : Row n) (m : ℕ), π (v ᵥ* B ^ m) = π v ᵥ* B ^ m ∧
      (n ≤ m → v ᵥ* B ^ m = π v ᵥ* B ^ m) := by
    intro v m
    refine ⟨?_, ?_⟩
    · rw [← hpow, ← hpow]
      have : (f ^ m) v = (f ^ m) (π v) + (f ^ m) (v - π v) := by
        rw [← map_add]; congr 1; abel
      rw [this, map_add, hπ ((f ^ m) (π v)), hπ ((f ^ m) (v - π v)),
        Submodule.projection_apply_of_mem_left hc (hR m _ (hmem v))]
      have h0 := Submodule.projection_apply_right hc ⟨_, hK m _ (hsub v)⟩
      simp only at h0
      rw [h0, add_zero]
    · intro hm
      rw [← hpow, ← hpow]
      have h1 : (f ^ n) (v - π v) = 0 := hKn (hsub v)
      have h2 : (f ^ m) (v - π v) = 0 := by
        have : m = (m - n) + n := by omega
        rw [this, pow_add, Module.End.mul_apply, h1, map_zero]
      rw [map_sub, sub_eq_zero] at h2
      exact h2
  refine ⟨part1, ?_⟩
  intro z
  have key : π (fun i => (z i : ℚ)) ᵥ* B ^ n = fun i => (((z ᵥ* A ^ n) i : ℤ) : ℚ) := by
    rw [← (part1 _ n).2 le_rfl]
    exact OMA.aux_cast A n z
  refine ⟨⟨hmem _, n, _, key⟩, fun hz => ⟨hmem _, n, _, ?_, key⟩⟩
  intro i
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hz k) (OMA.aux_nonneg_pow A hA n k i)
