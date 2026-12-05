import OMAStatements.S_mo_458240
import Mathlib

namespace OMA.P458240

open Topology

theorem contr (n : ℕ) (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    ContractibleSpace (Quotient (OMA.S_mo_458240.permutationSetoid X n)) := by
  obtain ⟨c, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let s := OMA.S_mo_458240.permutationSetoid X n
  let π : (Fin n → X) → Quotient s := Quotient.mk s
  have hπ : IsQuotientMap π := isQuotientMap_quotient_mk'
  let F : unitInterval × (Fin n → X) → Quotient s := fun p => π (fun i => H (p.1, p.2 i))
  have hF : Continuous F :=
    continuous_quotient_mk'.comp (continuous_pi fun i =>
      H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  let G : unitInterval × Quotient s → Quotient s := fun p =>
    Quotient.liftOn p.2 (fun x => F (p.1, x)) (by
      rintro x y ⟨σ, hσ⟩
      apply Quotient.sound
      exact ⟨σ, fun i => by simp only [hσ i]⟩)
  have hG : Continuous G := hπ.continuous_lift_prod_right (by
    have : (fun p : unitInterval × (Fin n → X) => G (p.1, π p.2)) = F := rfl
    rw [this]; exact hF)
  let Hq : ContinuousMap.Homotopy (ContinuousMap.id (Quotient s))
      (ContinuousMap.const _ (π fun _ => c)) :=
    { toFun := G
      continuous_toFun := hG
      map_zero_left := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          show π (fun i => H (0, x i)) = π x
          simp
      map_one_left := fun q => by
        induction q using Quotient.inductionOn with
        | h x =>
          show π (fun i => H (1, x i)) = π (fun _ => c)
          simp }
  haveI : Nonempty X := inferInstance
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨π fun _ => c, ⟨Hq⟩⟩

end OMA.P458240

theorem OMA.solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => OMA.P458240.contr n X, fun x => ?_⟩
  haveI := OMA.P458240.contr n (ℝ × ℝ)
  infer_instance
