import OMAStatements.S_mo_172463

namespace OMA.P_mo_172463

open OMA.S_mo_172463
open scoped Matrix

theorem solution : (∀ a : ℝ,
      let p : Fin 2 → ℝ := ![0, 1]
      let K : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
        a * (p i - p j) / ((p i - p j)^2 + a^2)
      ∀ i j : Fin 2, (∑ k : Fin 2, K k i * K k j) = if i = j then (a / (1 + a^2))^2 else 0) ∧
    Filter.Tendsto (fun a : ℝ => (a / (1 + a^2))^2) (nhds 0) (nhds 0) := by
  refine ⟨?_, ?_⟩
  · intro a p K i j
    fin_cases i <;> fin_cases j <;> simp [p, K, Fin.sum_univ_two] <;> ring
  · have hcont : Continuous (fun a : ℝ => (a / (1 + a^2))^2) := by
      fun_prop (disch := intro x; positivity)
    simpa using hcont.tendsto 0

end OMA.P_mo_172463

theorem OMA.solution : type_of% @OMA.S_mo_172463.main := OMA.P_mo_172463.solution
