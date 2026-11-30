import OMAStatements.S_arxiv_2607_24637

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_24637.main := by
  intro X Y _ _ _ _ P Q f π _ _ _ lump hπ
  dsimp
  let μ : Y → ℝ := fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), π x
  change OMA.S_arxiv_2607_24637.Stationary Q μ ∧ _ ∧ _
  have hμ : OMA.S_arxiv_2607_24637.Stationary Q μ := by
    refine ⟨fun y => Finset.sum_nonneg fun x _ => hπ.1 x, ?_, ?_⟩
    · rw [show (∑ y, μ y) = ∑ x, π x from Finset.sum_fiberwise Finset.univ f π]
      exact hπ.2.1
    · ext y
      change (∑ v, μ v * Q v y) = μ y
      calc
        _ = ∑ x, π x * Q (f x) y := by
          simp only [μ, Finset.sum_mul]
          refine Eq.trans ?_
            (Finset.sum_fiberwise Finset.univ f (fun x => π x * Q (f x) y))
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
        _ = ∑ x, ∑ z ∈ Finset.univ.filter (fun z => f z = y), π x * P x z := by
          simp only [← lump, Finset.mul_sum]
        _ = ∑ z ∈ Finset.univ.filter (fun z => f z = y), (Matrix.vecMul π P) z :=
          Finset.sum_comm
        _ = μ y := by rw [hπ.2.2]
  refine ⟨hμ, ?_, fun ν _ unique => unique μ hμ⟩
  intro uniform y
  simp [uniform, div_eq_mul_inv]
