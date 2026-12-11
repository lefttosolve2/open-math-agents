import OMAStatements.S_mo_492129

-- Credit: @para1lel

namespace OMA.R_mo_492129_R1

open Set Topology

private abbrev Pointwise (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :=
  {f : X → Y // Continuous f}

private abbrev Normalized (A : Type) [TopologicalSpace A] [Zero A] :=
  {f : (ℕ → A) → A // Continuous f ∧ f 0 = 0}

private def samples {A : Type} [TopologicalSpace A] [Zero A]
    (s : ℕ → ℕ → A) (f : Normalized A) (n : ℕ) : A := f.val (s n)

private def coordinateMaps (A : Type) [TopologicalSpace A] :
    Pointwise (ℕ → A) (ℕ → A) ≃ₜ (ℕ → Pointwise (ℕ → A) A) where
  toFun f n := ⟨fun x => f.val x n, (continuous_apply n).comp f.property⟩
  invFun F := ⟨fun x n => (F n).val x, continuous_pi fun n => (F n).property⟩
  left_inv f := Subtype.ext rfl
  right_inv F := funext fun n => Subtype.ext rfl
  continuous_toFun := continuous_pi fun n =>
    (continuous_pi fun x => ((continuous_apply n).comp (continuous_apply x)).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    refine (continuous_pi fun x => continuous_pi fun n => ?_).subtype_mk _
    have h : Continuous (fun f : Pointwise (ℕ → A) A => f.val x) :=
      (continuous_apply x).comp continuous_subtype_val
    exact h.comp (continuous_apply n)

private def scalarSplit (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] :
    Pointwise (ℕ → A) A ≃ₜ A × Normalized A where
  toFun f := (f.val 0, ⟨fun x => f.val x - f.val 0, f.property.sub continuous_const, sub_self _⟩)
  invFun p := ⟨fun x => p.1 + p.2.val x, continuous_const.add p.2.property.1⟩
  left_inv f := Subtype.ext (funext fun _ => add_sub_cancel _ _)
  right_inv := by
    rintro ⟨a, f⟩
    apply Prod.ext
    · change a + f.val 0 = a
      rw [f.property.2, add_zero]
    · apply Subtype.ext
      funext x
      change a + f.val x - (a + f.val 0) = f.val x
      rw [f.property.2, add_zero, add_comm a, add_sub_cancel_right]
  continuous_toFun := by
    let ev (x : ℕ → A) : Pointwise (ℕ → A) A → A := fun f => f.val x
    have hev (x : ℕ → A) : Continuous (ev x) := (continuous_apply x).comp continuous_subtype_val
    exact (hev 0).prodMk ((continuous_pi fun x => (hev x).sub (hev 0)).subtype_mk _)
  continuous_invFun := by
    refine (continuous_pi fun x => continuous_fst.add ?_).subtype_mk _
    exact ((continuous_apply x).comp continuous_subtype_val).comp continuous_snd

private def powerProd (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    (ℕ → A × B) ≃ₜ (ℕ → A) × (ℕ → B) where
  toFun f := (fun n => (f n).1, fun n => (f n).2)
  invFun p n := (p.1 n, p.2 n)
  left_inv f := funext fun _ => Prod.ext rfl rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun n => (continuous_apply n).fst).prodMk
    (continuous_pi fun n => (continuous_apply n).snd)
  continuous_invFun := continuous_pi fun n =>
    ((continuous_apply n).comp continuous_fst).prodMk ((continuous_apply n).comp continuous_snd)

private def doublePower (A : Type) [TopologicalSpace A] :
    (ℕ → A) × (ℕ → A) ≃ₜ (ℕ → A) :=
  (Homeomorph.sumPiEquivProdPi ℕ ℕ (fun _ => A)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => A) Equiv.natSumNatEquivNat)

private def powerPower (A : Type) [TopologicalSpace A] : (ℕ → ℕ → A) ≃ₜ (ℕ → A) :=
  let e : (ℕ × ℕ) ≃ ℕ := Equiv.prodEquivOfEquivNat (Equiv.refl ℕ)
  let c : (ℕ → ℕ → A) ≃ₜ (ℕ × ℕ → A) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun f n m => f (n, m)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
      continuous_invFun := continuous_pi fun n => continuous_pi fun m => continuous_apply (n, m) }
  c.trans (Homeomorph.piCongrLeft (Y := fun _ => A) e)

private def projectionSplit {X : Type} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    (P : X →+ X) (hP : Continuous P) (hId : ∀ x, P (P x) = P x) :
    X ≃ₜ range P × {x : X // P x = 0} where
  toFun x := (⟨P x, mem_range_self x⟩, ⟨x - P x, by rw [map_sub, hId, sub_self]⟩)
  invFun p := p.1.val + p.2.val
  left_inv x := add_sub_cancel _ _
  right_inv := by
    rintro ⟨⟨_, x, rfl⟩, ⟨k, hk⟩⟩
    have hp : P (P x + k) = P x := by rw [map_add, hId, hk, add_zero]
    apply Prod.ext <;> apply Subtype.ext
    · exact hp
    · change P x + k - P (P x + k) = k
      rw [hp, add_comm (P x), add_sub_cancel_right]
  continuous_toFun := (hP.subtype_mk _).prodMk ((continuous_id.sub hP).subtype_mk _)
  continuous_invFun := (continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)

private def absorbFactor {X B K : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
    (e : X ≃ₜ (ℕ → B) × K) : X × (ℕ → B) ≃ₜ X :=
  (Homeomorph.prodComm _ _).trans <|
    (Homeomorph.prodCongr (Homeomorph.refl _) e).trans <|
      (Homeomorph.prodAssoc _ _ _).symm.trans <|
        (Homeomorph.prodCongr (doublePower B) (Homeomorph.refl _)).trans e.symm

/-- There is an infinite connected Hausdorff topological abelian group whose normalized
scalar maps on its countable power admit a topological embedding by countably many evaluations. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : TopologicalSpace A) (_ : AddCommGroup A),
    IsTopologicalAddGroup A ∧ T2Space A ∧ ConnectedSpace A ∧ Infinite A ∧
    ∃ s : ℕ → ℕ → A, IsEmbedding (samples s)

/-- The sample values of normalized scalar maps form the range of a continuous
additive projection whenever the sampling map is a topological embedding. -/
def H2 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
    [T2Space A] [ConnectedSpace A] [Infinite A] (s : ℕ → ℕ → A), IsEmbedding (samples s) →
    ∃ P : (ℕ → A) →+ (ℕ → A), Continuous P ∧ (∀ x, P (P x) = P x) ∧ range P = range (samples s)

theorem main : H1 → H2 → type_of% @OMA.S_mo_492129.main := by
  intro h₁ h₂
  obtain ⟨A, τ, g, hg, hT, hC, hI, s, hs⟩ := h₁
  letI := τ
  letI := g
  letI := hg
  letI := hT
  letI := hC
  letI := hI
  obtain ⟨P, hP, hId, hRange⟩ := h₂ A s hs
  let X := ℕ → A
  let K := {x : X // P x = 0}
  let f : Normalized A ≃ₜ range P := hs.toHomeomorph.trans (Homeomorph.setCongr hRange.symm)
  let e : X ≃ₜ Normalized A × K :=
    (projectionSplit P hP hId).trans (Homeomorph.prodCongr f.symm (Homeomorph.refl K))
  let ePower : X ≃ₜ (ℕ → Normalized A) × (ℕ → K) :=
    (powerPower A).symm.trans <| (Homeomorph.piCongrRight fun _ : ℕ => e).trans <|
      powerProd (Normalized A) K
  let eMaps : Pointwise X X ≃ₜ X × (ℕ → Normalized A) :=
    (coordinateMaps A).trans <| (Homeomorph.piCongrRight fun _ : ℕ => scalarSplit A).trans <|
      powerProd A (Normalized A)
  have hX : Infinite X := Infinite.of_injective (fun a : A => fun _ : ℕ => a)
    (fun _ _ he => congrFun he 0)
  exact ⟨X, inferInstance, inferInstance, inferInstance, hX,
    ⟨(eMaps.trans (absorbFactor ePower)).symm⟩⟩

end OMA.R_mo_492129_R1
