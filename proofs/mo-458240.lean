import OMAStatements.S_mo_458240

open OMA.S_mo_458240
open scoped BigOperators

open Topology unitInterval

private theorem contract_symmetric_power (n : ℕ) (X : Type*)
    [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (Quotient (permutationSetoid X n)) := by
  let _ : Setoid (Fin n → X) := permutationSetoid X n
  let Q := Quotient (permutationSetoid X n)
  let proj : (Fin n → X) → Q := Quotient.mk'
  obtain ⟨z, ⟨H⟩⟩ := id_nullhomotopic X
  let move : I × Q → Q := fun p =>
    Quotient.liftOn' p.2 (fun x => proj (fun i => H (p.1, x i))) (by
      rintro x y ⟨perm, h⟩
      apply Quotient.sound'
      exact ⟨perm, fun i => congrArg (fun z => H (p.1, z)) (h i)⟩)
  have hc : Continuous move := by
    apply isQuotientMap_quotient_mk'.continuous_lift_prod_right
    change Continuous fun p : I × (Fin n → X) => proj (fun i => H (p.1, p.2 i))
    apply continuous_quotient_mk'.comp
    exact continuous_pi fun i => H.continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  apply (contractible_iff_id_nullhomotopic Q).mpr
  refine ⟨proj (fun _ => z), ⟨⟨⟨move, hc⟩, ?_, ?_⟩⟩⟩
  · intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      change proj (fun i => H (0, a i)) = proj a
      congr 1
      funext i
      exact H.map_zero_left (a i)
  · intro x
    induction x using Quotient.inductionOn' with
    | h a =>
      change proj (fun i => H (1, a i)) = proj (fun _ => z)
      congr 1
      funext i
      exact H.map_one_left (a i)

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => contract_symmetric_power n X, fun x => ?_⟩
  let _ := contract_symmetric_power n (ℝ × ℝ)
  infer_instance
