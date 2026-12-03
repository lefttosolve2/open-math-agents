import OMAStatements.S_mo_109175

namespace OMA.X_mo_109175

open Matrix OMA.S_mo_109175

/-- The successive Schur complements. -/
noncomputable def chain {d : ℕ} (A B : Block d) : Block d → ℕ → Block d
  | D, 0 => D
  | D, i + 1 => chain A B (A - Bᵀ * D⁻¹ * B) i

theorem sweep_prod {d : ℕ} (A B : Block d) (n : ℕ) (D : Block d) :
    sweep A B n D = ∏ i ∈ Finset.range n, (chain A B D i).det := by
  induction n generalizing D with
  | zero => simp [sweep]
  | succ n ih =>
    rw [sweep, ih, Finset.prod_range_succ']
    simp only [chain]
    ring

theorem tri_succ_det {d : ℕ} (A B D : Block d) (n : ℕ) (hD : IsUnit D.det) :
    (tridiag A B (n + 2) D).det = D.det * (tridiag A B (n + 1) (A - Bᵀ * D⁻¹ * B)).det := by
  let _ := D.invertibleOfIsUnitDet hD
  show (fromBlocks D (firstRow B (n + 1)) (firstRow B (n + 1))ᵀ (tridiag A B (n + 1) A)).det = _
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  show fromBlocks A (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A) -
      (fromCols B 0)ᵀ * D⁻¹ * fromCols B 0 =
    fromBlocks (A - Bᵀ * D⁻¹ * B) (firstRow B n) (firstRow B n)ᵀ (tridiag A B n A)
  rw [transpose_fromCols, fromRows_mul, fromRows_mul_fromCols]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [fromBlocks]

theorem tri_one_det {d : ℕ} (A B D : Block d) : (tridiag A B 1 D).det = D.det := by
  show (fromBlocks D (firstRow B 0) (firstRow B 0)ᵀ (tridiag A B 0 A)).det = _
  rw [show firstRow B 0 = 0 from rfl, transpose_zero, det_fromBlocks_zero₂₁]
  simp

theorem G {d : ℕ} (A B : Block d) (n : ℕ) (D : Block d)
    (h : ∀ i < n, IsUnit (chain A B D i).det) :
    (tridiag A B (n + 1) D).det = sweep A B (n + 1) D := by
  induction n generalizing D with
  | zero => rw [tri_one_det]; simp [sweep]
  | succ n ih =>
    rw [tri_succ_det A B D n (h 0 (by omega)), ih (A - Bᵀ * D⁻¹ * B)
      (fun i hi => h (i + 1) (by omega))]
    rfl

theorem hconv {d : ℕ} (A B : Block d) (t : ℝ) (j : ℕ) (D : Block d) :
    scalar (Blocks d j) t - tridiag A B j D =
      tridiag (scalar (Fin d) t - A) (-B) j (scalar (Fin d) t - D) := by
  induction j generalizing D with
  | zero => ext i; exact i.elim0
  | succ j ih =>
    show scalar _ t - fromBlocks D (firstRow B j) (firstRow B j)ᵀ (tridiag A B j A) =
      fromBlocks (scalar _ t - D) (firstRow (-B) j) (firstRow (-B) j)ᵀ
        (tridiag (scalar (Fin d) t - A) (-B) j (scalar (Fin d) t - A))
    rw [← ih A]
    have hf : firstRow (-B) j = -firstRow B j := by
      cases j with
      | zero => simp [firstRow]
      | succ j => simp [firstRow, fromCols_neg]
    rw [hf, transpose_neg]
    ext i k
    rcases i with i | i <;> rcases k with k | k <;> simp [fromBlocks, scalar_apply, diagonal_apply]

theorem X_main : ∀ (d n : ℕ) (A B : Block d),
      ∃ S : Finset ℝ, ∀ t ∉ S,
        (tridiag A B n A).charpoly.eval t =
          sweep (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - A) := by
  intro d n A B
  refine ⟨(Finset.range (n + 1)).biUnion (fun j => (tridiag A B j A).charpoly.roots.toFinset), ?_⟩
  intro t ht
  have hQ : ∀ j ≤ n, (tridiag (scalar (Fin d) t - A) (-B) j (scalar (Fin d) t - A)).det ≠ 0 := by
    intro j hj h0
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.2 (by omega), ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot,
      eval_charpoly, hconv]
    exact h0
  have hgood : ∀ i < n, IsUnit (chain (scalar (Fin d) t - A) (-B) (scalar (Fin d) t - A) i).det := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have h1 := G (scalar (Fin d) t - A) (-B) i (scalar (Fin d) t - A)
        (fun i' hi' => ih i' hi' (by omega))
      rw [sweep_prod] at h1
      have h2 := hQ (i + 1) hi
      rw [h1, Finset.prod_range_succ] at h2
      exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h2)
  rw [eval_charpoly, hconv]
  cases n with
  | zero => simp [sweep]
  | succ m => exact G _ _ m _ (fun i hi => hgood i (by omega))

end OMA.X_mo_109175

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := OMA.X_mo_109175.X_main
