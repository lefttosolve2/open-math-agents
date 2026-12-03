import OMAStatements.S_mo_256555

namespace D8BiasedParity
open OMA.S_mo_256555

lemma onebit : inner (1/4 : ℝ) (parity (∅ : Finset (Fin 1))) (parity {0})=1/2 := by
  let f0 : Fin 1 → Bool := fun _ => false
  let f1 : Fin 1 → Bool := fun _ => true
  have hne : f0≠f1 := by
    intro he
    have hh : (false : Bool)=true := congrFun he 0
    cases hh
  have hu : (Finset.univ : Finset (Fin 1 → Bool))={f0,f1} := by
    ext f
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    cases hf : f 0 with
    | false =>
      left
      funext i
      fin_cases i
      exact hf
    | true =>
      right
      funext i
      fin_cases i
      exact hf
  rw [OMA.S_mo_256555.inner,hu,Finset.sum_pair hne]
  norm_num [parity,f0,f1]

lemma refutation : ¬ (∀ p : ℝ, 0 < p → p < 1 → ∀ (n : ℕ) (S T : Finset (Fin n)),
    inner p (parity S) (parity T) = if S=T then 1 else 0) := by
  intro h
  have he := h (1/4) (by norm_num) (by norm_num) 1 ∅ {0}
  rw [onebit] at he
  norm_num at he

end D8BiasedParity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256555.main) := D8BiasedParity.refutation
