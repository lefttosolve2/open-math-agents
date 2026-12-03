import OMAStatements.S_mo_416694
import Mathlib.Tactic

namespace D8Isotopy
lemma whole : ¬ ∃ H : ℝ → Fin 2 → ℝ,
    (∀ i,ContinuousOn (fun t => H t i) (Set.Icc 0 1)) ∧
    H 0= ![0,1] ∧ H 1= ![1,0] ∧ ∀ t ∈ Set.Icc (0:ℝ) 1,Function.Injective (H t) := by
  rintro ⟨H,hc,h0,h1,hinj⟩
  let f : ℝ → ℝ := fun t => H t 0-H t 1
  have hcf : ContinuousOn f (Set.Icc 0 1) := (hc 0).sub (hc 1)
  have hf0 : f 0= -1 := by simp [f,h0]
  have hf1 : f 1=1 := by simp [f,h1]
  have hm : (0:ℝ) ∈ Set.Icc (f 0) (f 1) := by rw [hf0,hf1];constructor <;> norm_num
  obtain ⟨t,ht,hft⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcf hm
  have he : H t 0=H t 1 := sub_eq_zero.mp hft
  exact Fin.zero_ne_one (hinj t ht he)
end D8Isotopy
theorem OMA.solution : type_of% @OMA.S_mo_416694.main := D8Isotopy.whole
