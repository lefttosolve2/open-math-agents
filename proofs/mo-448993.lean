import OMAStatements.S_mo_448993

namespace OMA.P_mo_448993

open OMA.S_mo_448993

theorem solution : ∃ f : K →ₗ[K] K →ₗ[K] K,
    (∀ x y, f x y - f y x = 0) ∧ IsEmpty (Module Aᵐᵒᵖ K) := by
  refine ⟨0, fun _ _ => by simp, ⟨fun hMod => ?_⟩⟩
  let : Module Aᵐᵒᵖ K := hMod
  let c : A → K := fun M => (MulOpposite.op M) • (1 : K)
  have hsmul : ∀ (M : A) (x : K), (MulOpposite.op M) • x = x * c M := by
    intro M x
    fin_cases x
    · change (MulOpposite.op M) • (0 : K) = (0 : K) * c M
      rw [smul_zero, zero_mul]
    · change (MulOpposite.op M) • (1 : K) = (1 : K) * c M
      rw [one_mul]
  have hmul : ∀ M N : A, c (M * N) = c N * c M := by
    intro M N
    dsimp only [c]
    rw [MulOpposite.op_mul, mul_smul, hsmul]
    exact mul_comm _ _
  have hadd : ∀ M N : A, c (M + N) = c M + c N := by
    intro M N
    dsimp only [c]
    rw [MulOpposite.op_add, add_smul]
  let E00 : A := !![1, 0; 0, 0]
  let E11 : A := !![0, 0; 0, 1]
  let E01 : A := !![0, 1; 0, 0]
  let E10 : A := !![0, 0; 1, 0]
  have h1 : E01 * E10 = E00 := by decide
  have h2 : E10 * E01 = E11 := by decide
  have h3 : E00 + E11 = 1 := by decide
  have hc00 : c E00 = c E11 := by
    rw [← h1, ← h2, hmul, hmul, mul_comm]
  have hc1 : c 1 = 1 := by
    dsimp only [c]
    rw [MulOpposite.op_one, one_smul]
  have hsum : (1 : K) = c E00 + c E00 := by
    calc (1 : K) = c 1 := hc1.symm
      _ = c (E00 + E11) := by rw [h3]
      _ = c E00 + c E11 := hadd E00 E11
      _ = c E00 + c E00 := by rw [hc00]
  have hzero : c E00 + c E00 = 0 := by
    generalize c E00 = z
    fin_cases z <;> decide
  rw [hzero] at hsum
  exact one_ne_zero hsum

end OMA.P_mo_448993

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := OMA.P_mo_448993.solution
