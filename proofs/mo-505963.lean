import OMAStatements.S_mo_505963
import Mathlib

-- Problem: mo-505963
-- Upstream: https://mathoverflow.net/questions/505963
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_505963

theorem OMA.tors_eq {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) {g h : G} {x : X}
    (e : T.act g x = T.act h x) : g = h :=
  (T.act_free_trans x (T.act h x)).unique e rfl

theorem OMA.tors_zero {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) {g : G} {x : X}
    (e : T.act g x = x) : g = 0 :=
  (T.act_free_trans x x).unique e (T.act_zero x)

theorem OMA.tors_card {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) :
    Nonempty (G ≃ X) := by
  obtain ⟨x₀⟩ := T.nonempty
  refine ⟨Equiv.ofBijective (fun g => T.act g x₀) ⟨fun g h e => OMA.tors_eq T e, fun y => ?_⟩⟩
  obtain ⟨g, hg, -⟩ := T.act_free_trans x₀ y
  exact ⟨g, hg⟩

theorem OMA.rk {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Nat.card_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker)),
    Nat.card_prod, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem OMA.p1 {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) :
    (Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0) ∧
      (∀ c₀ : CharLifts B w₂, Function.Bijective (translateCharLift c₀)) := by
  refine ⟨⟨fun ⟨c⟩ => ?_, fun h => ?_⟩, fun c₀ => ⟨?_, ?_⟩⟩
  · have : B.ρ₂ c.1 ∈ B.β₂.ker := by
      rw [B.exact_H2_2]; exact AddMonoidHom.mem_range.mpr ⟨c.1, rfl⟩
    rw [← c.2]; exact AddMonoidHom.mem_ker.mp this
  · have : w₂ ∈ B.ρ₂.range := by rw [← B.exact_H2_2]; exact AddMonoidHom.mem_ker.mpr h
    obtain ⟨c, hc⟩ := AddMonoidHom.mem_range.mp this
    exact ⟨⟨c, hc⟩⟩
  · intro x y hxy
    have h : c₀.1 + x.1 = c₀.1 + y.1 := congrArg Subtype.val hxy
    exact Subtype.ext (add_left_cancel h)
  · intro c
    have hmem : c.1 - c₀.1 ∈ (mul2 H2Z).range := by
      rw [← B.exact_H2Z_right]
      exact AddMonoidHom.mem_ker.mpr (by rw [map_sub, c.2, c₀.2, sub_self])
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    show c₀.1 + (c.1 - c₀.1) = c.1
    rw [add_comm, sub_add_cancel]

theorem OMA.p2 {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
    (S : SpinCSystem B w₂) (c : CharLifts B w₂) :
      (∀ s : S.SpinC, S.detClass s = c → ∃ ℓ : S.RigidLift c, S.forget c ℓ = s) ∧
      (∀ ℓ₁ ℓ₂ : S.RigidLift c,
        S.forget c ℓ₁ = S.forget c ℓ₂ ↔
          ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂) ∧
      (∀ (ℓ : S.RigidLift c) (η : H1_2),
        S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker) := by
  have key : ∀ (ℓ : S.RigidLift c) (η : H1_2),
      S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
    intro ℓ η
    rw [S.forget_equivariant]
    constructor
    · intro h; exact AddMonoidHom.mem_ker.mpr (OMA.tors_zero _ h)
    · intro h; rw [AddMonoidHom.mem_ker.mp h, S.spinCTorsor.act_zero]
  refine ⟨?_, ?_, key⟩
  · intro s hs
    obtain ⟨ℓ₀⟩ := (S.liftTorsor c).nonempty
    obtain ⟨α, hα, -⟩ := S.spinCTorsor.act_free_trans (S.forget c ℓ₀) s
    have h2 : mul2 H2Z α = 0 := by
      have := S.detClass_equivariant α (S.forget c ℓ₀)
      rw [hα, hs, S.forget_detClass] at this
      have h' : mul2 H2Z α + c.1 = 0 + c.1 := by rw [zero_add]; exact this.symm
      exact add_right_cancel h'
    have : α ∈ B.β₁.range := by rw [← B.exact_H2Z_left]; exact AddMonoidHom.mem_ker.mpr h2
    obtain ⟨η, rfl⟩ := AddMonoidHom.mem_range.mp this
    exact ⟨(S.liftTorsor c).act η ℓ₀, by rw [S.forget_equivariant, hα]⟩
  · intro ℓ₁ ℓ₂
    obtain ⟨η, hη, -⟩ := (S.liftTorsor c).act_free_trans ℓ₁ ℓ₂
    subst hη
    rw [eq_comm, key, B.exact_H1_2]
    constructor
    · intro h
      obtain ⟨α, hα⟩ := AddMonoidHom.mem_range.mp h
      exact ⟨α, by rw [hα]⟩
    · rintro ⟨α, hα⟩
      exact AddMonoidHom.mem_range.mpr ⟨α, OMA.tors_eq _ hα⟩

theorem OMA.p3 {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
    (S : SpinCSystem B w₂) :
      Function.Bijective (totalForgetQuot S) ∧
      (∀ (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
        (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s),
        Function.Bijective (fiberParam S s ℓ₀ hℓ₀)) := by
  refine ⟨⟨?_, ?_⟩, fun s ℓ₀ hℓ₀ => ⟨?_, ?_⟩⟩
  · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h
    obtain ⟨ℓ₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨ℓ₂, rfl⟩ := Quotient.exists_rep q₂
    change S.forget c₁ ℓ₁ = S.forget c₂ ℓ₂ at h
    have hc : c₁ = c₂ := by rw [← S.forget_detClass c₁ ℓ₁, h, S.forget_detClass]
    subst hc
    exact congrArg (Sigma.mk c₁) (Quotient.sound ((OMA.p2 B w₂ S c₁).2.1 ℓ₁ ℓ₂ |>.mp h))
  · intro s
    obtain ⟨ℓ, hℓ⟩ := (OMA.p2 B w₂ S (S.detClass s)).1 s rfl
    exact ⟨⟨S.detClass s, Quotient.mk _ ℓ⟩, hℓ⟩
  · intro η₁ η₂ h
    have h' := congrArg Subtype.val h
    simp only [fiberParam, Sigma.mk.injEq, heq_eq_eq, true_and] at h'
    exact Subtype.ext (OMA.tors_eq _ h')
  · rintro ⟨⟨c, ℓ⟩, hp⟩
    change S.forget c ℓ = s at hp
    have hc : S.detClass s = c := by rw [← hp, S.forget_detClass]
    subst hc
    obtain ⟨η, hη, -⟩ := (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ
    have hk : η ∈ B.β₁.ker :=
      ((OMA.p2 B w₂ S (S.detClass s)).2.2 ℓ₀ η).mp (by rw [hη, hp, hℓ₀])
    refine ⟨⟨η, hk⟩, Subtype.ext ?_⟩
    show (⟨S.detClass s, (S.liftTorsor _).act η ℓ₀⟩ : Σ c : CharLifts B w₂, S.RigidLift c) =
      ⟨S.detClass s, ℓ⟩
    rw [hη]

theorem OMA.p4 {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
    (S : SpinCSystem B w₂) :
      Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker ∧
      Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z ∧
      Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC ∧
      Nat.card S.SpinC = Nat.card H2Z := by
  have hA := OMA.rk B.β₁
  have hB := OMA.rk (mul2 H2Z)
  rw [B.exact_H2Z_left] at hB
  have hS : Nat.card S.SpinC = Nat.card H2Z :=
    (Nat.card_congr (Classical.choice (OMA.tors_card S.spinCTorsor))).symm
  obtain ⟨x₀⟩ := S.spinCTorsor.nonempty
  have hC : Nat.card (CharLifts B w₂) = Nat.card (mul2 H2Z).range :=
    (Nat.card_congr (Equiv.ofBijective _ ((OMA.p1 B w₂).2 (S.detClass x₀)))).symm
  refine ⟨?_, ?_, ?_, ?_, hS⟩
  · rw [hA, hB]; ac_rfl
  · rw [← B.exact_H1_2, Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv,
      hB]
    ac_rfl
  · rw [Nat.card_congr ((Equiv.sigmaCongrRight fun c =>
      (Classical.choice (OMA.tors_card (S.liftTorsor c))).symm).trans
      (Equiv.sigmaEquivProd _ _)), Nat.card_prod, hC, hS, hA, hB]
    ac_rfl
  · exact Nat.card_congr (Equiv.ofBijective _ (OMA.p3 B w₂ S).1)

def OMA.wf : ZMod 2 × ZMod 4 →+ ZMod 2 × ZMod 4 :=
  (0 : ZMod 2 →+ ZMod 2).prodMap (mul2 (ZMod 4))

def OMA.wg : ZMod 2 × ZMod 4 →+ ZMod 2 × ZMod 4 :=
  (AddMonoidHom.id (ZMod 2)).prodMap (mul2 (ZMod 4))

theorem OMA.e1 : OMA.wg.ker = OMA.wf.range := by
  ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide +kernel

theorem OMA.e2 : (mul2 (ZMod 2 × ZMod 4)).ker = OMA.wg.range := by
  ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide +kernel

theorem OMA.e3 : OMA.wg.ker = (mul2 (ZMod 2 × ZMod 4)).range := by
  ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide +kernel

theorem OMA.e4 : OMA.wf.ker = OMA.wg.range := by
  ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide +kernel

def OMA.wB : BocksteinData (ZMod 2 × ZMod 4) (ZMod 2 × ZMod 4) (ZMod 2 × ZMod 4)
    (ZMod 2 × ZMod 4) (ZMod 2 × ZMod 4) where
  ρ₁ := OMA.wf
  β₁ := OMA.wg
  ρ₂ := OMA.wg
  β₂ := OMA.wf
  exact_H1_2 := OMA.e1
  exact_H2Z_left := OMA.e2
  exact_H2Z_right := OMA.e3
  exact_H2_2 := OMA.e4

def OMA.trT : AddGroupTorsor (ZMod 2 × ZMod 4) (ZMod 2 × ZMod 4) where
  act g x := g + x
  nonempty := ⟨0⟩
  act_zero x := zero_add x
  act_add a b x := add_assoc a b x
  act_free_trans x y := ⟨y - x, sub_add_cancel y x, fun g h => eq_sub_of_add_eq h⟩

theorem OMA.c1 : Nat.card (mul2 (ZMod 2 × ZMod 4)).range = 2 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem OMA.c2 : Nat.card OMA.wg.ker = 2 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem OMA.c3 : Nat.card OMA.wg.range = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

theorem OMA.c4 : Nat.card (ZMod 2 × ZMod 4) = 8 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem OMA.p5 : (∃ (H1Z H1_2 H2Z H2_2 H3Z : Type)
      (_ : AddCommGroup H1Z) (_ : AddCommGroup H1_2) (_ : AddCommGroup H2Z)
      (_ : AddCommGroup H2_2) (_ : AddCommGroup H3Z)
      (_ : Fintype H1_2) (_ : Fintype H2Z)
      (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
      (S : SpinCSystem B w₂),
      Nat.card S.SpinC = 8 ∧
      Nat.card (mul2 H2Z).range = 2 ∧
      Nat.card B.β₁.ker = 2 ∧
      Nat.card B.β₁.range = 4 ∧
      Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = 16 ∧
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = 8) := by
  have hc : ∀ c : CharLifts OMA.wB 0, ∃ y, mul2 (ZMod 2 × ZMod 4) y = c.1 := fun c =>
    AddMonoidHom.mem_range.mp (OMA.e3 ▸ AddMonoidHom.mem_ker.mpr c.2)
  have hz : ∀ ℓ, mul2 (ZMod 2 × ZMod 4) (OMA.wg ℓ) = 0 := fun ℓ =>
    AddMonoidHom.mem_ker.mp (OMA.e2 ▸ AddMonoidHom.mem_range.mpr ⟨ℓ, rfl⟩)
  let S : SpinCSystem OMA.wB 0 :=
    { SpinC := ZMod 2 × ZMod 4
      spinCTorsor := OMA.trT
      detClass := fun s => ⟨mul2 _ s, AddMonoidHom.mem_ker.mp
        (OMA.e3 ▸ AddMonoidHom.mem_range.mpr ⟨s, rfl⟩)⟩
      detClass_equivariant := fun α s => map_add (mul2 (ZMod 2 × ZMod 4)) α s
      RigidLift := fun _ => ZMod 2 × ZMod 4
      liftTorsor := fun _ => OMA.trT
      forget := fun c ℓ => OMA.wg ℓ + Classical.choose (hc c)
      forget_detClass := fun c ℓ => Subtype.ext (by
        show mul2 _ (OMA.wg ℓ + Classical.choose (hc c)) = c.1
        rw [map_add, hz, zero_add, Classical.choose_spec (hc c)])
      forget_equivariant := fun c η ℓ => by
        show OMA.wg (η + ℓ) + Classical.choose (hc c) =
          OMA.wg η + (OMA.wg ℓ + Classical.choose (hc c))
        rw [map_add, add_assoc] }
  obtain ⟨-, -, h3, h4, -⟩ := OMA.p4 OMA.wB 0 S
  have hs : Nat.card S.SpinC = 8 := OMA.c4
  exact ⟨_, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, OMA.wB, 0, S,
    hs, OMA.c1, OMA.c2, OMA.c3, by rw [h3, hs, show Nat.card OMA.wB.β₁.ker = 2 from OMA.c2], by rw [h4, hs]⟩

theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA.p5⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂
    exact OMA.p1 B w₂
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S c
    exact OMA.p2 B w₂ S c
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S
    exact OMA.p3 B w₂ S
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ _ _ B w₂ S
    exact OMA.p4 B w₂ S
