import OMAStatements.S_arxiv_2205_09213
import Mathlib

/-!
# Disproof for arXiv:2205.09213 (Lemma `l: bpm`, convex splitting `B = B⁺ - B⁻`)

The paper's Lemma `l: bpm` (and `OMA.S_arxiv_2205_09213.main`) claims `B⁻ = B⁺ - B` is positive
definite with `λ` equal to the spectral radius of `B` and `β = max(0, max_{i ≠ j} B i j)`, whereas
the proof in the paper only shows `vᵀ B⁻ v ≥ 0` (positive semidefiniteness). For `N = 2` and
`B = !![1, -1; -1, 1]`, we have `λ = 2`, `β = 0`, and `B⁻ = !![1, 1; 1, 1]`, which annihilates
`v = ![1, -1] ≠ 0` (`vᵀ B⁻ v = 0`), contradicting `Matrix.PosDef`.
-/

/-- Disproof of `OMA.S_arxiv_2205_09213.main`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2205_09213.main) := by
  intro hmain
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  have hsymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B]
  have hspec_iff : ∀ μ : ℝ, μ ∈ spectrum ℝ B ↔ μ = 0 ∨ μ = 2 := by
    intro μ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have hmat : (algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) μ - B) = !![μ - 1, 1; 1, μ - 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, Algebra.algebraMap_eq_smul_one] <;> ring
    rw [hmat, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [isUnit_iff_ne_zero, not_ne_iff]
    constructor
    · intro h
      have hfac : μ * (μ - 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (sub_eq_zero.mp h2)
    · rintro (rfl | rfl) <;> norm_num
  have hlam : IsGreatest ((fun μ => |μ|) '' spectrum ℝ B) 2 := by
    refine ⟨⟨2, (hspec_iff 2).mpr (Or.inr rfl), by norm_num⟩, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    rcases (hspec_iff μ).mp hμ with rfl | rfl <;> norm_num
  have hbeta : IsGreatest (insert (0 : ℝ) {x | ∃ i j : Fin 2, i ≠ j ∧ B i j = x}) 0 := by
    refine ⟨Set.mem_insert 0 _, ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨i, j, hij, rfl⟩
    · exact le_rfl
    · fin_cases i <;> fin_cases j <;> simp_all [B]
  have hres := hmain 2 B 2 0 hsymm hlam (by norm_num) hbeta
  have hPD : (OMA.S_arxiv_2205_09213.Bplus 2 2 0 - B).PosDef := hres.2.1
  rcases hPD with ⟨_, hpos⟩
  let v : Fin 2 → ℝ := ![1, -1]
  let x : Fin 2 →₀ ℝ := Finsupp.onFinset Finset.univ v (fun _ _ => Finset.mem_univ _)
  have hx0 : x ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun h 0
    norm_num [x, v] at h0
  have hlt := hpos (x := x) hx0
  have hsum_eq :
      (x.sum fun i xi => x.sum fun j xj =>
        star xi * (OMA.S_arxiv_2205_09213.Bplus 2 2 0 - B) i j * xj) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        star (x i) * (OMA.S_arxiv_2205_09213.Bplus 2 2 0 - B) i j * x j := by
    rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype x _ (fun _ => by simp)]
  rw [hsum_eq] at hlt
  simp [Fin.sum_univ_two, OMA.S_arxiv_2205_09213.Bplus, B, x, v] at hlt
  norm_num at hlt
