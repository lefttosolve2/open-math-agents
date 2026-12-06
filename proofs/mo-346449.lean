import OMAStatements.S_mo_346449

open Matrix
open OMA.S_mo_346449

private lemma leastEigenvalue_le_trace_div {k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    leastEigenvalue hk hM ≤ M.trace / (k : ℝ) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let a : ℝ := leastEigenvalue hk hM
  have hle : ∀ i : Fin k, a ≤ hM.eigenvalues i := by
    intro i
    dsimp [a, leastEigenvalue]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hsum : (∑ i : Fin k, a) ≤ ∑ i : Fin k, hM.eigenvalues i := by
    exact Finset.sum_le_sum (fun i _ => hle i)
  have hsuma : (∑ i : Fin k, a) = (k : ℝ) * a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h : a ≤ (∑ i : Fin k, hM.eigenvalues i) / (k : ℝ) := by
    rw [le_div_iff₀ hkR]
    calc
      a * (k : ℝ) = (k : ℝ) * a := by ring
      _ = ∑ i : Fin k, a := by rw [hsuma]
      _ ≤ ∑ i : Fin k, hM.eigenvalues i := hsum
  have htrace : M.trace = ∑ i, hM.eigenvalues i := hM.trace_eq_sum_eigenvalues
  simpa [a, htrace] using h

theorem OMA.solution : type_of% @OMA.S_mo_346449.main := by
  intro m n hm hn hmn A B hA hBrank htrace
  have h1 : leastEigenvalue hm (schurHermitian hA B) ≤
      (B * A⁻¹ * Bᵀ).trace / (m : ℝ) :=
    leastEigenvalue_le_trace_div hm (schurHermitian hA B)
  exact le_trans h1 htrace
