import OMAStatements.S_mo_180171

open Set Topology ContinuousMap OMA.S_mo_180171
open scoped ContinuousMap
namespace OMA.R_mo_180171_R1

/-- Novikov's contractibility obstruction on the connected-input promise.
Connectivity of a finite complex is decidable from its one-skeleton. -/
def H1 : Prop := ¬ ∃ q : Code → Bool, Computable q ∧
  ∀ K : Code, ConnectedSpace (Realization K) →
    (q K = true ↔ ContractibleSpace (Realization K))

/-- Realization compatibility on the explicit two-component instances.
Each component has a constant label in the two-point base; both possible
assignments of distinct labels are already simplicial. -/
def H2 : Prop := ∀ K : Code, ConnectedSpace (Realization K) →
  (accepts (withPoint K) twoPoints ↔
    ∃ p : C(Realization K ⊕ Unit, Bool),
      Nonempty (({z : Realization K ⊕ Unit | p z = false} : Set _) ≃ₕ
        ({z : Realization K ⊕ Unit | p z = true} : Set _)))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem splitFibs (p : C(X ⊕ Y, Bool)) {a b : Bool} (hne : a ≠ b)
    (hx : ∀ x : X, p (.inl x) = a) (hy : ∀ y : Y, p (.inr y) = b) :
    Nonempty (X ≃ₜ ({z : X ⊕ Y | p z = a} : Set (X ⊕ Y))) ∧ Nonempty (Y ≃ₜ ({z : X ⊕ Y | p z = b} : Set (X ⊕ Y))) := by
  have l : range (@Sum.inl X Y) = ({z : X ⊕ Y | p z = a} : Set (X ⊕ Y)) := by
    ext z
    cases z with
    | inl x => exact iff_of_true ⟨x,rfl⟩ (hx x)
    | inr y => simp [ hy y, Ne.symm hne]
  have r : range (@Sum.inr X Y) = ({z : X ⊕ Y | p z = b} : Set (X ⊕ Y)) := by
    ext z
    cases z with
    | inr y => exact iff_of_true ⟨y,rfl⟩ (hy y)
    | inl x => simp [ hx x, hne]
  exact ⟨⟨IsEmbedding.inl.toHomeomorph.trans (Homeomorph.setCongr l)⟩,
    ⟨IsEmbedding.inr.toHomeomorph.trans (Homeomorph.setCongr r)⟩⟩

theorem common_iff [ConnectedSpace X] [ConnectedSpace Y] :
    (∃ p : C(X ⊕ Y, Bool), Nonempty (({z : X ⊕ Y | p z = false} : Set (X ⊕ Y)) ≃ₕ ({z : X ⊕ Y | p z = true} : Set (X ⊕ Y)))) ↔
    Nonempty (X ≃ₕ Y) := by
  constructor
  · rintro ⟨p, ⟨h⟩⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    let a := p (.inl x₀)
    let b := p (.inr y₀)
    have hx (x : X) : p (.inl x) = a :=
      ((IsLocallyConstant.iff_continuous _).mpr (p.continuous.comp continuous_inl)).apply_eq_of_preconnectedSpace x x₀
    have hy (y : Y) : p (.inr y) = b :=
      ((IsLocallyConstant.iff_continuous _).mpr (p.continuous.comp continuous_inr)).apply_eq_of_preconnectedSpace y y₀
    have transport (u v : Bool) : ({z : X ⊕ Y | p z = u} : Set (X ⊕ Y)) → ({z : X ⊕ Y | p z = v} : Set (X ⊕ Y)) := by
      cases u <;> cases v
      · exact id
      · exact fun z => h z
      · exact fun z => h.symm z
      · exact id
    have diff : a ≠ b := by
      intro he
      obtain ⟨z,hz⟩ := transport a (!a) ⟨.inl x₀,rfl⟩
      change p z = !a at hz
      cases z with
      | inl x => rw [hx] at hz; exact (by decide : ∀ t : Bool, t ≠ !t) a hz
      | inr y => rw [hy, ← he] at hz; exact (by decide : ∀ t : Bool, t ≠ !t) a hz
    obtain ⟨⟨l⟩,⟨r⟩⟩ := splitFibs p diff hx hy
    have equiv (u v : Bool) : ({z : X ⊕ Y | p z = u} : Set (X ⊕ Y)) ≃ₕ ({z : X ⊕ Y | p z = v} : Set (X ⊕ Y)) := by
      cases u <;> cases v
      · exact ContinuousMap.HomotopyEquiv.refl _
      · exact h
      · exact h.symm
      · exact ContinuousMap.HomotopyEquiv.refl _
    exact ⟨(l.toHomotopyEquiv.trans (equiv a b)).trans r.symm.toHomotopyEquiv⟩
  · rintro ⟨h⟩
    let p : C(X ⊕ Y, Bool) := ⟨Sum.elim (fun _ => false) (fun _ => true),
      continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩⟩
    obtain ⟨⟨l⟩,⟨r⟩⟩ := splitFibs p Bool.false_ne_true (fun _ => rfl) (fun _ => rfl)
    exact ⟨p,⟨(l.symm.toHomotopyEquiv.trans h).trans r.toHomotopyEquiv⟩⟩


theorem point_test [ConnectedSpace X] :
    (∃ p : C(X ⊕ Unit, Bool), Nonempty (({z : X ⊕ Unit | p z = false} : Set (X ⊕ Unit)) ≃ₕ ({z : X ⊕ Unit | p z = true} : Set (X ⊕ Unit)))) ↔
      ContractibleSpace X :=
  common_iff.trans ⟨fun h => ⟨h⟩, fun h => h.hequiv_unit'⟩

theorem withPoint_computable : Computable withPoint := by
  have s : Primrec (List.map Nat.succ) :=
    Primrec.list_map Primrec.id ((Primrec.succ.comp Primrec.snd).to₂)
  have t : Primrec (List.map (List.map Nat.succ)) :=
    Primrec.list_map Primrec.id ((s.comp Primrec.snd).to₂)
  exact (Primrec.list_cons.comp (Primrec.const [0]) t).to_comp

theorem pull_decider {D T : Type} [Primcodable D] [Primcodable T] {P : T → Prop}
    {f : D → T} (hf : Computable f) (hp : ComputablePred P) :
    ComputablePred (fun d => P (f d)) := by
  obtain ⟨q,hq,hP⟩ := ComputablePred.computable_iff.mp hp
  exact ComputablePred.computable_iff.mpr ⟨q ∘ f, hq.comp hf, by rw [hP]; rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_180171.main := by
  intro undec compat
  have fixed : ¬ ComputablePred (fun E : Code => accepts E twoPoints) := by
    intro alg
    obtain ⟨q,hq,heq⟩ := ComputablePred.computable_iff.mp alg
    apply undec
    refine ⟨q ∘ withPoint, hq.comp withPoint_computable, ?_⟩
    intro K hK
    have hx : accepts (withPoint K) twoPoints = (q (withPoint K) = true) :=
      congrFun heq (withPoint K)
    exact (Iff.of_eq hx.symm).trans ((compat K hK).trans (point_test (X := Realization K)))
  refine ⟨fixed, fun alg => fixed ?_⟩
  exact pull_decider (P := fun p : Code × Code => accepts p.1 p.2)
    (f := fun E : Code => (E,twoPoints)) (Computable.id.pair (Computable.const _)) alg

end OMA.R_mo_180171_R1
