import OMAStatements.S_mo_322204

open Matrix
open scoped MatrixOrder

lemma real_spectrum_complex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r : ℝ) (hr : r ∈ spectrum ℝ M) :
    (r : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr).map

lemma unstable_block {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ)
    (hH : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    ¬ (∀ μ ∈ spectrum ℂ ((Matrix.fromBlocks (-A) (-B) B.transpose D).map
      (algebraMap ℝ ℂ)), μ.re < 0) := by
  classical
  intro hs
  let H := Matrix.fromBlocks A B B.transpose D
  let T : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => -1))
  have hT : T.IsHermitian := Matrix.isHermitian_diagonal _
  have hTnot : ¬ T.PosSemidef := by
    intro hp
    have hh := Matrix.posSemidef_diagonal_iff.mp hp (Sum.inr ⟨0, hn⟩)
    norm_num at hh
  let R := CFC.sqrt H
  have hRpos : R.PosSemidef := (CFC.sqrt_nonneg H).posSemidef
  have hRstar : star R = R := hRpos.isHermitian
  have hR2 : R * R = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have hRu : IsUnit R := by
    have hh : IsUnit (R * R) := hR2.symm ▸ hH.isUnit
    exact ((Commute.refl R).isUnit_mul_iff.mp hh).1
  have hS : (R * T * R).IsHermitian := by
    simpa only [← star_eq_conjTranspose, hRstar] using
      Matrix.isHermitian_conjTranspose_mul_mul R hT
  have hSnot : ¬ (R * T * R).PosSemidef := by
    intro hp
    apply hTnot
    apply hRu.posSemidef_star_left_conjugate_iff.mp
    simpa only [hRstar] using hp
  have he : ¬ ∀ i, 0 ≤ hS.eigenvalues i := by
    intro he
    exact hSnot (hS.posSemidef_iff_eigenvalues_nonneg.mpr he)
  push Not at he
  obtain ⟨i, hi⟩ := he
  let r := hS.eigenvalues i
  have hr : r < 0 := hi
  have hr0 : r ≠ 0 := ne_of_lt hr
  have hmem : r ∈ spectrum ℝ (R * (T * R)) := by
    have hh : r ∈ spectrum ℝ (R * T * R) := hS.eigenvalues_mem_spectrum_real i
    rwa [mul_assoc] at hh
  have hmem' : r ∈ spectrum ℝ (T * H) := by
    have hh := (Set.ext_iff.mp (spectrum.nonzero_mul_comm R (T * R)) r).mp
      ⟨hmem, by simpa using hr0⟩
    simpa only [mul_assoc, hR2] using hh.1
  have hJ : Matrix.fromBlocks (-A) (-B) B.transpose D = -(T * H) := by
    ext i j
    cases i <;> cases j <;> simp [T, H, Matrix.diagonal_mul]
  have hmneg : -r ∈ spectrum ℝ (-(T * H)) := by
    rw [← spectrum.neg_eq]
    exact Set.neg_mem_neg.mpr hmem'
  rw [← hJ] at hmneg
  have hh := hs ((-r : ℝ) : ℂ) (real_spectrum_complex _ (-r) hmneg)
  simp only [Complex.ofReal_re] at hh
  linarith


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322204.main) := by
  rintro ⟨m, n, hm, hn, A, B, D, hH, hs⟩
  exact unstable_block hn A B D hH hs
