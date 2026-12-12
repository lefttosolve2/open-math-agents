-- Upstream: statements/mo-505963.lean (declaration OMA.S_mo_505963.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_505963
import Mathlib

namespace OMA.S_mo_505963

theorem sb_fix {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) (g : G) (x : X) :
    T.act g x = x ↔ g = 0 := by
  constructor
  · intro h
    obtain ⟨u, -, hu⟩ := T.act_free_trans x x
    exact (hu g h).trans (hu 0 (T.act_zero x)).symm
  · rintro rfl; exact T.act_zero x

theorem sb_tbij {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) (x : X) :
    Function.Bijective (fun g => T.act g x) := by
  refine ⟨fun g h hgh => ?_, fun y => ?_⟩
  · obtain ⟨u, -, hu⟩ := T.act_free_trans x (T.act g x)
    exact (hu g rfl).trans (hu h hgh.symm).symm
  · obtain ⟨g, hg, -⟩ := T.act_free_trans x y
    exact ⟨g, hg⟩

noncomputable def sbTEquiv {G X : Type} [AddCommGroup G] (T : AddGroupTorsor G X) : G ≃ X :=
  Equiv.ofBijective _ (sb_tbij T (Classical.choice T.nonempty))

theorem sb_card {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Nat.card G = Nat.card f.ker * Nat.card f.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker, mul_comm,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

section SB
variable {H1Z H1_2 H2Z H2_2 H3Z : Type} [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
  [AddCommGroup H2_2] [AddCommGroup H3Z]

theorem sb_p1 (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) :
    (Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0) ∧
      (∀ c₀ : CharLifts B w₂, Function.Bijective (translateCharLift c₀)) := by
  refine ⟨⟨fun ⟨c⟩ => ?_, fun h => ?_⟩, fun c₀ => ⟨fun x y hxy => ?_, fun c => ?_⟩⟩
  · rw [← c.2, ← AddMonoidHom.mem_ker, B.exact_H2_2]; exact ⟨c.1, rfl⟩
  · rw [← AddMonoidHom.mem_ker, B.exact_H2_2] at h
    obtain ⟨c, hc⟩ := h
    exact ⟨⟨c, hc⟩⟩
  · have h := congrArg Subtype.val hxy
    change c₀.1 + x.1 = c₀.1 + y.1 at h
    exact Subtype.ext (add_left_cancel h)
  · have hm : c.1 - c₀.1 ∈ (mul2 H2Z).range := by
      rw [← B.exact_H2Z_right, AddMonoidHom.mem_ker, map_sub, c.2, c₀.2, sub_self]
    exact ⟨⟨_, hm⟩, Subtype.ext (show c₀.1 + (c.1 - c₀.1) = c.1 by abel)⟩

theorem sb_p2 (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
    (S : SpinCSystem B w₂) (c : CharLifts B w₂) :
      (∀ s : S.SpinC, S.detClass s = c → ∃ ℓ : S.RigidLift c, S.forget c ℓ = s) ∧
      (∀ ℓ₁ ℓ₂ : S.RigidLift c,
        S.forget c ℓ₁ = S.forget c ℓ₂ ↔
          ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂) ∧
      (∀ (ℓ : S.RigidLift c) (η : H1_2),
        S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker) := by
  have hcomm : ∀ (ℓ : S.RigidLift c) (η : H1_2),
      S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
    intro ℓ η
    rw [S.forget_equivariant, sb_fix, AddMonoidHom.mem_ker]
  refine ⟨?_, ?_, hcomm⟩
  · intro s hs
    obtain ⟨ℓ0⟩ := (S.liftTorsor c).nonempty
    obtain ⟨α, hα, -⟩ := S.spinCTorsor.act_free_trans (S.forget c ℓ0) s
    have h2 : mul2 H2Z α = 0 := by
      have := S.detClass_equivariant α (S.forget c ℓ0)
      rw [hα, hs, S.forget_detClass] at this
      simpa using this.symm
    have hk : α ∈ (mul2 H2Z).ker := h2
    rw [B.exact_H2Z_left] at hk
    obtain ⟨η, rfl⟩ := hk
    exact ⟨(S.liftTorsor c).act η ℓ0, by rw [S.forget_equivariant, hα]⟩
  · intro ℓ₁ ℓ₂
    obtain ⟨η, hη, -⟩ := (S.liftTorsor c).act_free_trans ℓ₁ ℓ₂
    subst hη
    rw [eq_comm, hcomm, B.exact_H1_2]
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨α, rfl⟩
    · rintro ⟨α, hα⟩
      obtain ⟨u, -, hu⟩ := (S.liftTorsor c).act_free_trans ℓ₁ ((S.liftTorsor c).act η ℓ₁)
      exact ⟨α, (hu _ hα).trans (hu η rfl).symm⟩

theorem sb_p3 (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) (S : SpinCSystem B w₂) :
      Function.Bijective (totalForgetQuot S) ∧
      (∀ (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
        (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s),
        Function.Bijective (fiberParam S s ℓ₀ hℓ₀)) := by
  refine ⟨⟨?_, ?_⟩, fun s ℓ₀ hℓ₀ => ⟨?_, ?_⟩⟩
  · rintro ⟨c1, q1⟩ ⟨c2, q2⟩ h
    induction q1 using Quotient.inductionOn with | h ℓ1 => ?_
    induction q2 using Quotient.inductionOn with | h ℓ2 => ?_
    change S.forget c1 ℓ1 = S.forget c2 ℓ2 at h
    have hc : c1 = c2 := by rw [← S.forget_detClass c1 ℓ1, h, S.forget_detClass]
    subst hc
    have := ((sb_p2 B w₂ S c1).2.1 ℓ1 ℓ2).1 h
    exact congrArg (Sigma.mk c1) (Quotient.sound (s := gaugeOrbitSetoid S c1) this)
  · intro s
    obtain ⟨ℓ, hℓ⟩ := (sb_p2 B w₂ S (S.detClass s)).1 s rfl
    exact ⟨⟨S.detClass s, Quotient.mk (gaugeOrbitSetoid S _) ℓ⟩, hℓ⟩
  · intro η1 η2 h
    have h1 := congrArg Subtype.val h
    simp only [fiberParam, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h1
    obtain ⟨u, -, hu⟩ := (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀
      ((S.liftTorsor (S.detClass s)).act η2.1 ℓ₀)
    exact Subtype.ext ((hu _ h1).trans (hu _ rfl).symm)
  · rintro ⟨⟨c, ℓ⟩, h⟩
    change S.forget c ℓ = s at h
    have hc : S.detClass s = c := by rw [← h, S.forget_detClass]
    subst hc
    obtain ⟨η, hη, -⟩ := (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ
    subst hη
    have hk : η ∈ B.β₁.ker := by
      rw [← (sb_p2 B w₂ S _).2.2 ℓ₀ η, h, hℓ₀]
    exact ⟨⟨η, hk⟩, rfl⟩

theorem sb_p4 [Fintype H1_2] [Fintype H2Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) (S : SpinCSystem B w₂) :
      Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker ∧
      Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z ∧
      Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC ∧
      Nat.card S.SpinC = Nat.card H2Z := by
  obtain ⟨s0⟩ := S.spinCTorsor.nonempty
  have hSp : Nat.card S.SpinC = Nat.card H2Z := (Nat.card_congr (sbTEquiv S.spinCTorsor)).symm
  have hCL : Nat.card (CharLifts B w₂) = Nat.card (mul2 H2Z).range :=
    (Nat.card_congr (Equiv.ofBijective _ ((sb_p1 B w₂).2 (S.detClass s0)))).symm
  have h2 := sb_card (mul2 H2Z)
  have hβ := sb_card B.β₁
  rw [← B.exact_H2Z_left] at hβ
  have hq : Nat.card (H1_2 ⧸ B.ρ₁.range) = Nat.card (mul2 H2Z).ker := by
    rw [← B.exact_H1_2, B.exact_H2Z_left]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv
  have hsig : Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) =
      Nat.card (CharLifts B w₂) * Nat.card H1_2 := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ((Equiv.sigmaCongrRight fun c => (sbTEquiv (S.liftTorsor c)).symm).trans
      (Equiv.sigmaEquivProd _ _))
  have hgq : Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC :=
    Nat.card_congr (Equiv.ofBijective _ (sb_p3 B w₂ S).1)
  refine ⟨?_, ?_, ?_, hgq, hSp⟩
  · rw [hβ, h2]; ring
  · rw [hq, h2]
  · rw [hsig, hCL, hSp, hβ, h2]; ring

end SB

abbrev G8 := ZMod 2 × ZMod 4

def wB : BocksteinData G8 G8 G8 (ZMod 2 × ZMod 2) (ZMod 2) where
  ρ₁ := AddMonoidHom.prodMap 0 (mul2 (ZMod 4))
  β₁ := AddMonoidHom.prodMap (AddMonoidHom.id _) (mul2 (ZMod 4))
  ρ₂ := AddMonoidHom.prodMap (AddMonoidHom.id _)
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  β₂ := 0
  exact_H1_2 := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide
  exact_H2Z_left := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide
  exact_H2Z_right := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide
  exact_H2_2 := by
    ext x; simp only [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]; revert x; decide

theorem wpre_mem (c : CharLifts wB 0) : c.1 ∈ (mul2 G8).range := by
  rw [← wB.exact_H2Z_right]; exact AddMonoidHom.mem_ker.2 c.2

noncomputable def wpre (c : CharLifts wB 0) : G8 := Classical.choose (wpre_mem c)

theorem wpre_spec (c : CharLifts wB 0) : mul2 G8 (wpre c) = c.1 := Classical.choose_spec (wpre_mem c)

def wT : AddGroupTorsor G8 G8 :=
  ⟨fun g x => g + x, ⟨0⟩, zero_add, add_assoc,
    fun x y => ⟨y - x, sub_add_cancel y x, fun _ hg => eq_sub_of_add_eq hg⟩⟩

noncomputable def wS : SpinCSystem wB 0 where
  SpinC := G8
  spinCTorsor := wT
  detClass s := ⟨mul2 G8 s, by
    rw [← AddMonoidHom.mem_ker, wB.exact_H2Z_right]; exact ⟨s, rfl⟩⟩
  detClass_equivariant α s := map_add _ α s
  RigidLift _ := G8
  liftTorsor _ := wT
  forget c ℓ := wpre c + wB.β₁ ℓ
  forget_detClass c ℓ := Subtype.ext (by
    have h : wB.β₁ ℓ ∈ (mul2 G8).ker := by rw [wB.exact_H2Z_left]; exact ⟨ℓ, rfl⟩
    show mul2 G8 (wpre c + wB.β₁ ℓ) = c.1
    rw [map_add, wpre_spec, AddMonoidHom.mem_ker.1 h, add_zero])
  forget_equivariant c η ℓ := by
    show wpre c + wB.β₁ (η + ℓ) = wB.β₁ η + (wpre c + wB.β₁ ℓ)
    rw [map_add]; abel

theorem sb_main : type_of% @main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂; exact sb_p1 B w₂
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S c; exact sb_p2 B w₂ S c
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S; exact sb_p3 B w₂ S
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ _ _ B w₂ S; exact sb_p4 B w₂ S
  · have h4 := sb_p4 wB 0 wS
    have hS : Nat.card wS.SpinC = 8 := by
      show Nat.card G8 = 8
      rw [Nat.card_eq_fintype_card]; rfl
    have hk : Nat.card wB.β₁.ker = 2 := by rw [Nat.card_eq_fintype_card]; decide
    refine ⟨G8, G8, G8, ZMod 2 × ZMod 2, ZMod 2, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, wB, 0, wS, hS, ?_, hk, ?_, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [← wB.exact_H2Z_left, Nat.card_eq_fintype_card]; decide
    · rw [h4.2.2.1, hS, hk]
    · rw [h4.2.2.2.1, hS]

end OMA.S_mo_505963

theorem OMA.solution : type_of% @OMA.S_mo_505963.main := OMA.S_mo_505963.sb_main
