import OMAStatements.S_mo_458240

namespace OMA.P_mo_458240

open OMA.S_mo_458240

private lemma contractible_quotient {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    (n : ℕ) : ContractibleSpace (Quotient (permutationSetoid X n)) := by
  obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let q : (Fin n → X) → Quotient (permutationSetoid X n) := Quotient.mk (permutationSetoid X n)
  let F : unitInterval × (Fin n → X) → Quotient (permutationSetoid X n) :=
    fun p => q (fun i => H (p.1, p.2 i))
  have hF_cont : Continuous F :=
    continuous_quotient_mk'.comp (continuous_pi fun i =>
      H.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)))
  have hF_resp : ∀ (t : unitInterval) (a b : Fin n → X),
      (permutationSetoid X n).r a b → F (t, a) = F (t, b) := by
    rintro t a b ⟨σ, hσ⟩
    apply Quotient.sound
    refine ⟨σ, fun i => ?_⟩
    dsimp only
    rw [hσ i]
  let G : unitInterval × Quotient (permutationSetoid X n) → Quotient (permutationSetoid X n) :=
    fun p => Quotient.liftOn p.2 (fun a => F (p.1, a)) (fun a b hab => hF_resp p.1 a b hab)
  have hG_cont : Continuous G :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_right hF_cont
  have hG_hom : ContinuousMap.Homotopy (ContinuousMap.id _)
      (ContinuousMap.const _ (q (fun _ => x₀))) :=
    { toFun := G
      continuous_toFun := hG_cont
      map_zero_left := fun y => by
        induction y using Quotient.inductionOn with
        | h a =>
          change q (fun i => H (0, a i)) = q a
          congr 1
          funext i
          exact H.map_zero_left (a i)
      map_one_left := fun y => by
        induction y using Quotient.inductionOn with
        | h a =>
          change q (fun i => H (1, a i)) = q (fun _ => x₀)
          congr 1
          funext i
          exact H.map_one_left (a i) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨q (fun _ => x₀), ⟨hG_hom⟩⟩

theorem solution : type_of% @OMA.S_mo_458240.main := by
  intro n _
  refine ⟨fun X _ _ => contractible_quotient n, fun x => ?_⟩
  let _ : ContractibleSpace (Quotient (permutationSetoid (ℝ × ℝ) n)) := contractible_quotient n
  infer_instance

end OMA.P_mo_458240

theorem OMA.solution : type_of% @OMA.S_mo_458240.main :=
  OMA.P_mo_458240.solution
