import OMAStatements.S_mo_458240
import Mathlib

theorem OMA.contr458240 {X : Type*} [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid X n)) := by
  obtain ⟨x0, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  rw [contractible_iff_id_nullhomotopic]
  let s : Setoid (Fin n → X) := OMA.S_mo_458240.permutationSetoid X n
  let G : C((Fin n → X) × unitInterval, Quotient s) :=
    ⟨fun p => Quotient.mk s (fun i => H (p.2, p.1 i)), by
      refine continuous_quotient_mk'.comp ?_
      refine continuous_pi fun i => ?_
      exact H.continuous.comp (continuous_snd.prodMk ((continuous_apply i).comp continuous_fst))⟩
  have hG : ∀ a b : Fin n → X, s a b → G.curry a = G.curry b := by
    rintro a b ⟨σ, h⟩
    ext t
    simp only [ContinuousMap.curry_apply]
    exact Quotient.sound ⟨σ, fun i => by simp [h i]⟩
  let K : C(Quotient s, C(unitInterval, Quotient s)) :=
    ⟨Quotient.lift G.curry hG, G.curry.continuous.quotient_lift hG⟩
  refine ⟨Quotient.mk s (fun _ => x0), ⟨⟨K.uncurry.comp ContinuousMap.prodSwap, ?_, ?_⟩⟩⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk s (fun i => H (0, a i)) = Quotient.mk s a
      congr 1
      funext i
      exact H.apply_zero _
  · intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      change Quotient.mk s (fun i => H (1, a i)) = Quotient.mk s (fun _ => x0)
      congr 1
      funext i
      exact H.apply_one _

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => OMA.contr458240 n, fun x => ?_⟩
  haveI : ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid (ℝ × ℝ) n)) :=
    OMA.contr458240 n
  infer_instance
