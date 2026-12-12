import OMAStatements.S_mo_505963

namespace OMA.P_mo_505963

open OMA.S_mo_505963

/-! ## Part 1: Obstruction `β₂(w₂) = 0` and Characteristic Lifts `CharLifts B w₂` -/

private lemma nonempty_charLifts_iff {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2) :
    Nonempty (CharLifts B w₂) ↔ B.β₂ w₂ = 0 := by
  constructor
  · rintro ⟨⟨c, hc⟩⟩
    have hmem : w₂ ∈ B.β₂.ker := by
      rw [B.exact_H2_2]
      exact ⟨c, hc⟩
    exact hmem
  · intro hw
    have hmem : w₂ ∈ B.ρ₂.range := by
      rw [← B.exact_H2_2]
      exact hw
    rcases hmem with ⟨c, hc⟩
    exact ⟨⟨c, hc⟩⟩

private lemma translateCharLift_bijective {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (c₀ : CharLifts B w₂) :
    Function.Bijective (translateCharLift c₀) := by
  constructor
  · intro x y hxy
    have hval : c₀.1 + x.1 = c₀.1 + y.1 := congrArg Subtype.val hxy
    exact Subtype.ext (add_left_cancel hval)
  · intro c
    have hmem : c.1 - c₀.1 ∈ (mul2 H2Z).range := by
      rw [← B.exact_H2Z_right]
      change B.ρ₂ (c.1 - c₀.1) = 0
      rw [map_sub, c.2, c₀.2, sub_self]
    refine ⟨⟨c.1 - c₀.1, hmem⟩, ?_⟩
    apply Subtype.ext
    change c₀.1 + (c.1 - c₀.1) = c.1
    exact add_sub_cancel c₀.1 c.1

/-! ## Part 2: Fiber Surjectivity and Exact `H¹(X; ℤ)` Gauge-Orbit Kernel -/

private lemma torsor_act_eq_self_iff {G X : Type} [AddCommGroup G]
    (T : AddGroupTorsor G X) (g : G) (x : X) :
    T.act g x = x ↔ g = 0 := by
  constructor
  · intro h
    rcases T.act_free_trans x x with ⟨g₀, _, huniq⟩
    have hg := huniq g h
    have h0 := huniq 0 (T.act_zero x)
    exact hg.trans h0.symm
  · rintro rfl
    exact T.act_zero x

private lemma forget_surj_on_fiber {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (S : SpinCSystem B w₂) (c : CharLifts B w₂) :
    ∀ s : S.SpinC, S.detClass s = c → ∃ ℓ : S.RigidLift c, S.forget c ℓ = s := by
  intro s hs
  obtain ⟨ℓ₀⟩ := (S.liftTorsor c).nonempty
  rcases S.spinCTorsor.act_free_trans (S.forget c ℓ₀) s with ⟨α, hα, _⟩
  have hdet : mul2 H2Z α + c.1 = c.1 := by
    have h1 := congrArg (fun x => (S.detClass x).1) hα
    rw [S.detClass_equivariant, S.forget_detClass, hs] at h1
    exact h1
  have hmul : mul2 H2Z α = 0 := by
    have h2 : mul2 H2Z α + c.1 = 0 + c.1 := by rw [hdet, zero_add]
    exact add_right_cancel h2
  have hrange : α ∈ B.β₁.range := by
    rw [← B.exact_H2Z_left]
    exact hmul
  rcases hrange with ⟨η, hη⟩
  refine ⟨(S.liftTorsor c).act η ℓ₀, ?_⟩
  rw [S.forget_equivariant, hη, hα]

private lemma forget_eq_iff_gauge_orbit {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ₁ ℓ₂ : S.RigidLift c) :
    S.forget c ℓ₁ = S.forget c ℓ₂ ↔
      ∃ α : H1Z, (S.liftTorsor c).act (B.ρ₁ α) ℓ₁ = ℓ₂ := by
  constructor
  · intro h
    rcases (S.liftTorsor c).act_free_trans ℓ₁ ℓ₂ with ⟨η, hη, _⟩
    have hact : S.spinCTorsor.act (B.β₁ η) (S.forget c ℓ₁) = S.forget c ℓ₁ := by
      rw [← S.forget_equivariant, hη, h]
    have hβ : B.β₁ η = 0 := (torsor_act_eq_self_iff S.spinCTorsor (B.β₁ η) (S.forget c ℓ₁)).mp hact
    have hmem : η ∈ B.ρ₁.range := by
      rw [← B.exact_H1_2]
      exact hβ
    rcases hmem with ⟨α, hα⟩
    exact ⟨α, by rw [hα, hη]⟩
  · rintro ⟨α, hα⟩
    have hβ : B.β₁ (B.ρ₁ α) = 0 := by
      have hmem : B.ρ₁ α ∈ B.β₁.ker := by
        rw [B.exact_H1_2]
        exact ⟨α, rfl⟩
      exact hmem
    rw [← hα, S.forget_equivariant, hβ, S.spinCTorsor.act_zero]

private lemma forget_act_eq_iff_mem_ker {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (S : SpinCSystem B w₂) (c : CharLifts B w₂) (ℓ : S.RigidLift c) (η : H1_2) :
    S.forget c ((S.liftTorsor c).act η ℓ) = S.forget c ℓ ↔ η ∈ B.β₁.ker := by
  rw [S.forget_equivariant, torsor_act_eq_self_iff]
  rfl

/-! ## Part 3: Global Quotient Bijection and Exact Fiber Parameterization -/

private lemma totalForgetQuot_bijective {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (S : SpinCSystem B w₂) :
    Function.Bijective (totalForgetQuot S) := by
  constructor
  · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ hq
    refine Quotient.inductionOn₂ q₁ q₂ ?_ hq
    intro ℓ₁ ℓ₂ h
    change S.forget c₁ ℓ₁ = S.forget c₂ ℓ₂ at h
    have hc : c₁ = c₂ := by
      have hd := congrArg S.detClass h
      rw [S.forget_detClass, S.forget_detClass] at hd
      exact hd
    subst hc
    have horb : ∃ α : H1Z, (S.liftTorsor c₁).act (B.ρ₁ α) ℓ₁ = ℓ₂ :=
      (forget_eq_iff_gauge_orbit S c₁ ℓ₁ ℓ₂).mp h
    exact congrArg (Sigma.mk c₁) (Quotient.sound horb)
  · intro s
    rcases forget_surj_on_fiber S (S.detClass s) s rfl with ⟨ℓ, hℓ⟩
    exact ⟨⟨S.detClass s, Quotient.mk (gaugeOrbitSetoid S (S.detClass s)) ℓ⟩, hℓ⟩

private lemma fiberParam_bijective {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    {B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z} {w₂ : H2_2}
    (S : SpinCSystem B w₂) (s : S.SpinC) (ℓ₀ : S.RigidLift (S.detClass s))
    (hℓ₀ : S.forget (S.detClass s) ℓ₀ = s) :
    Function.Bijective (fiberParam S s ℓ₀ hℓ₀) := by
  constructor
  · intro η₁ η₂ h
    have h2 : (S.liftTorsor (S.detClass s)).act η₁.1 ℓ₀ =
        (S.liftTorsor (S.detClass s)).act η₂.1 ℓ₀ := by
      have hp := congrArg Subtype.val h
      exact eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    rcases (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀
        ((S.liftTorsor (S.detClass s)).act η₂.1 ℓ₀) with ⟨g, _, huniq⟩
    exact Subtype.ext ((huniq η₁.1 h2).trans (huniq η₂.1 rfl).symm)
  · rintro ⟨⟨c, ℓ⟩, hp⟩
    change S.forget c ℓ = s at hp
    have hc : c = S.detClass s := by
      rw [← hp, S.forget_detClass]
    subst hc
    rcases (S.liftTorsor (S.detClass s)).act_free_trans ℓ₀ ℓ with ⟨η, hη, _⟩
    have hker : η ∈ B.β₁.ker := by
      rw [← forget_act_eq_iff_mem_ker S (S.detClass s) ℓ₀ η, hη, hp, hℓ₀]
    refine ⟨⟨η, hker⟩, ?_⟩
    apply Subtype.ext
    change (⟨S.detClass s, (S.liftTorsor (S.detClass s)).act η ℓ₀⟩ :
      Σ c : CharLifts B w₂, S.RigidLift c) = ⟨S.detClass s, ℓ⟩
    rw [hη]

/-! ## Part 4: Exact Finite Cardinality Identities -/

private noncomputable def torsorEquiv {G X : Type} [AddCommGroup G]
    (T : AddGroupTorsor G X) : G ≃ X :=
  let x₀ : X := Classical.choice T.nonempty
  Equiv.ofBijective (fun g => T.act g x₀)
    ⟨fun g₁ g₂ h => by
      rcases T.act_free_trans x₀ (T.act g₂ x₀) with ⟨g, _, huniq⟩
      exact (huniq g₁ h).trans (huniq g₂ rfl).symm,
     fun y => by
      rcases T.act_free_trans x₀ y with ⟨g, hg, _⟩
      exact ⟨g, hg⟩⟩

private lemma card_ker_mul_card_range {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) :
    Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
  let sec : φ.range → G := fun y => Classical.choose y.2
  have hsec : ∀ y : φ.range, φ (sec y) = y.1 := fun y => Classical.choose_spec y.2
  let e : φ.ker × φ.range ≃ G :=
    { toFun := fun p => p.1.1 + sec p.2
      invFun := fun g =>
        (⟨g - sec ⟨φ g, ⟨g, rfl⟩⟩, by
          change φ (g - sec ⟨φ g, ⟨g, rfl⟩⟩) = 0
          rw [map_sub, hsec, sub_self]⟩,
         ⟨φ g, ⟨g, rfl⟩⟩)
      left_inv := fun ⟨⟨k, hk⟩, y⟩ => by
        have hφ : φ (k + sec y) = y.1 := by
          rw [map_add, show φ k = 0 from hk, zero_add, hsec]
        have hy : (⟨φ (k + sec y), ⟨k + sec y, rfl⟩⟩ : φ.range) = y := Subtype.ext hφ
        refine Prod.ext (Subtype.ext ?_) hy
        change (k + sec y) - sec ⟨φ (k + sec y), ⟨k + sec y, rfl⟩⟩ = k
        rw [hy]
        exact add_sub_cancel_right k (sec y)
      right_inv := fun g => sub_add_cancel g (sec ⟨φ g, ⟨g, rfl⟩⟩) }
  rw [← Nat.card_prod, Nat.card_congr e]

private lemma finite_card_identities {H1Z H1_2 H2Z H2_2 H3Z : Type}
    [AddCommGroup H1Z] [AddCommGroup H1_2] [AddCommGroup H2Z]
    [AddCommGroup H2_2] [AddCommGroup H3Z]
    [Fintype H1_2] [Fintype H2Z]
    (B : BocksteinData H1Z H1_2 H2Z H2_2 H3Z) (w₂ : H2_2)
    (S : SpinCSystem B w₂) :
    Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker ∧
    Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z ∧
    Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) = Nat.card S.SpinC * Nat.card B.β₁.ker ∧
    Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC ∧
    Nat.card S.SpinC = Nat.card H2Z := by
  have hβ₁ := card_ker_mul_card_range B.β₁
  have hmul2 := card_ker_mul_card_range (mul2 H2Z)
  have hker_eq : Nat.card (mul2 H2Z).ker = Nat.card B.β₁.range := by
    rw [B.exact_H2Z_left]
  have hrange_mul : Nat.card B.β₁.range * Nat.card (mul2 H2Z).range = Nat.card H2Z := by
    rw [← hker_eq]
    exact hmul2
  have hnaive : Nat.card H1_2 * Nat.card (mul2 H2Z).range = Nat.card H2Z * Nat.card B.β₁.ker := by
    calc
      Nat.card H1_2 * Nat.card (mul2 H2Z).range
          = (Nat.card B.β₁.ker * Nat.card B.β₁.range) * Nat.card (mul2 H2Z).range := by rw [hβ₁]
      _ = Nat.card B.β₁.ker * (Nat.card B.β₁.range * Nat.card (mul2 H2Z).range) :=
            Nat.mul_assoc _ _ _
      _ = Nat.card B.β₁.ker * Nat.card H2Z := by rw [hrange_mul]
      _ = Nat.card H2Z * Nat.card B.β₁.ker := Nat.mul_comm _ _
  have hquot_eq : Nat.card (H1_2 ⧸ B.ρ₁.range) = Nat.card B.β₁.range := by
    rw [← B.exact_H1_2]
    exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange B.β₁).toEquiv
  have hcorr : Nat.card (H1_2 ⧸ B.ρ₁.range) * Nat.card (mul2 H2Z).range = Nat.card H2Z := by
    rw [hquot_eq]
    exact hrange_mul
  have hSpinC : Nat.card S.SpinC = Nat.card H2Z :=
    (Nat.card_congr (torsorEquiv S.spinCTorsor)).symm
  have hQuotSigma : Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = Nat.card S.SpinC :=
    Nat.card_congr (Equiv.ofBijective (totalForgetQuot S) (totalForgetQuot_bijective S))
  have hRigidSigma : Nat.card (Σ c : CharLifts B w₂, S.RigidLift c) =
      Nat.card S.SpinC * Nat.card B.β₁.ker := by
    let s₀ : S.SpinC := Classical.choice S.spinCTorsor.nonempty
    let c₀ : CharLifts B w₂ := S.detClass s₀
    let eChar : (mul2 H2Z).range ≃ CharLifts B w₂ :=
      Equiv.ofBijective (translateCharLift c₀) (translateCharLift_bijective c₀)
    let e1 : (Σ c : CharLifts B w₂, S.RigidLift c) ≃ (Σ _c : CharLifts B w₂, H1_2) :=
      Equiv.sigmaCongrRight (fun c => (torsorEquiv (S.liftTorsor c)).symm)
    let e2 : (Σ _c : CharLifts B w₂, H1_2) ≃ CharLifts B w₂ × H1_2 :=
      Equiv.sigmaEquivProd (CharLifts B w₂) H1_2
    let e3 : CharLifts B w₂ × H1_2 ≃ (mul2 H2Z).range × H1_2 :=
      Equiv.prodCongr eChar.symm (Equiv.refl H1_2)
    rw [Nat.card_congr (e1.trans (e2.trans e3)), Nat.card_prod, Nat.mul_comm, hnaive, hSpinC]
  exact ⟨hnaive, hcorr, hRigidSigma, hQuotSigma, hSpinC⟩

/-! ## Part 5: Explicit Non-Trivial Finite Witness (`|SpinC| = 8`, `|ker(β₁)| = 2`) -/

private def witRho1 : Fin 2 →+ (Fin 2 × Fin 2 × Fin 2) where
  toFun a := (a, 0, 0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (Prod.ext (by simp) (by simp))

private def witMul2Fin4 (c : Fin 2) : Fin 4 :=
  if c = 0 then 0 else 2

private lemma witMul2Fin4_add (c₁ c₂ : Fin 2) :
    witMul2Fin4 (c₁ + c₂) = witMul2Fin4 c₁ + witMul2Fin4 c₂ := by
  revert c₁ c₂
  decide

private def witBeta1 : (Fin 2 × Fin 2 × Fin 2) →+ (Fin 2 × Fin 4) where
  toFun x := (x.2.1, witMul2Fin4 x.2.2)
  map_zero' := rfl
  map_add' x y := by
    refine Prod.ext rfl ?_
    exact witMul2Fin4_add x.2.2 y.2.2

private def witMod2Fin4 (v : Fin 4) : Fin 2 :=
  ⟨v.1 % 2, Nat.mod_lt _ (by decide)⟩

private lemma witMod2Fin4_add (v₁ v₂ : Fin 4) :
    witMod2Fin4 (v₁ + v₂) = witMod2Fin4 v₁ + witMod2Fin4 v₂ := by
  revert v₁ v₂
  decide

private def witRho2 : (Fin 2 × Fin 4) →+ (Fin 2 × Fin 2) where
  toFun x := (x.1, witMod2Fin4 x.2)
  map_zero' := rfl
  map_add' x y := by
    refine Prod.ext rfl ?_
    exact witMod2Fin4_add x.2 y.2

private def witBeta2 : (Fin 2 × Fin 2) →+ Fin 1 where
  toFun _ := 0
  map_zero' := rfl
  map_add' _ _ := rfl

private def witBockstein :
    BocksteinData (Fin 2) (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 4) (Fin 2 × Fin 2) (Fin 1) where
  ρ₁ := witRho1
  β₁ := witBeta1
  ρ₂ := witRho2
  β₂ := witBeta2
  exact_H1_2 := by
    ext ⟨a, b, c⟩
    change (b, witMul2Fin4 c) = (0, 0) ↔ ∃ t : Fin 2, (t, (0 : Fin 2), (0 : Fin 2)) = (a, b, c)
    revert a b c
    decide
  exact_H2Z_left := by
    ext ⟨u, v⟩
    change (u, v) + (u, v) = (0, 0) ↔
      ∃ x : Fin 2 × Fin 2 × Fin 2, (x.2.1, witMul2Fin4 x.2.2) = (u, v)
    revert u v
    decide
  exact_H2Z_right := by
    ext ⟨u, v⟩
    change (u, witMod2Fin4 v) = (0, 0) ↔ ∃ x : Fin 2 × Fin 4, x + x = (u, v)
    revert u v
    decide
  exact_H2_2 := by
    ext ⟨u, v⟩
    change (0 : Fin 1) = 0 ↔ ∃ x : Fin 2 × Fin 4, (x.1, witMod2Fin4 x.2) = (u, v)
    revert u v
    decide

private def stdTorsor (G : Type) [AddCommGroup G] : AddGroupTorsor G G where
  act := fun g x => g + x
  nonempty := ⟨0⟩
  act_zero := zero_add
  act_add := add_assoc
  act_free_trans := fun x y =>
    ⟨y - x, sub_add_cancel y x, fun _ hg => eq_sub_of_add_eq hg⟩

private def witHalf (v : Fin 4) : Fin 4 :=
  if v = 0 then 0 else 1

private lemma witHalf_mul2 (u : Fin 2) (v : Fin 4) (h : witRho2 (u, v) = (0, 0)) :
    mul2 (Fin 2 × Fin 4) (0, witHalf v) = (u, v) := by
  revert u v h
  decide

private def witSpinC : SpinCSystem witBockstein (0, 0) where
  SpinC := Fin 2 × Fin 4
  spinCTorsor := stdTorsor (Fin 2 × Fin 4)
  detClass s := ⟨mul2 (Fin 2 × Fin 4) s, by
    change witRho2 (mul2 (Fin 2 × Fin 4) s) = (0, 0)
    rcases s with ⟨u, v⟩
    revert u v
    decide⟩
  detClass_equivariant α s := by
    change mul2 (Fin 2 × Fin 4) (α + s) = mul2 (Fin 2 × Fin 4) α + mul2 (Fin 2 × Fin 4) s
    exact map_add (mul2 (Fin 2 × Fin 4)) α s
  RigidLift _ := Fin 2 × Fin 2 × Fin 2
  liftTorsor _ := stdTorsor (Fin 2 × Fin 2 × Fin 2)
  forget c η := witBeta1 η + (0, witHalf c.1.2)
  forget_detClass c η := by
    apply Subtype.ext
    change mul2 (Fin 2 × Fin 4) (witBeta1 η + (0, witHalf c.1.2)) = c.1
    rw [map_add]
    have hβ : mul2 (Fin 2 × Fin 4) (witBeta1 η) = 0 := by
      rcases η with ⟨a, b, d⟩
      revert a b d
      decide
    rw [hβ, zero_add]
    rcases c with ⟨⟨u, v⟩, hc⟩
    exact witHalf_mul2 u v hc
  forget_equivariant c η ℓ := by
    change witBeta1 (η + ℓ) + (0, witHalf c.1.2) =
      witBeta1 η + (witBeta1 ℓ + (0, witHalf c.1.2))
    rw [map_add, add_assoc]

private lemma wit_card_H2Z : Nat.card (Fin 2 × Fin 4) = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma wit_card_H1_2 : Nat.card (Fin 2 × Fin 2 × Fin 2) = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

private lemma wit_card_ker_beta1 : Nat.card witBockstein.β₁.ker = 2 := by
  let e : Fin 2 ≃ witBockstein.β₁.ker :=
    { toFun := fun a => ⟨(a, 0, 0), by
        change witBeta1 (a, 0, 0) = (0, 0)
        revert a
        decide⟩
      invFun := fun x => x.1.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨a, b, c⟩, hx⟩ => by
        apply Subtype.ext
        change witBeta1 (a, b, c) = (0, 0) at hx
        change (a, (0 : Fin 2), (0 : Fin 2)) = (a, b, c)
        revert a b c hx
        decide }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma wit_card_range_mul2 : Nat.card (mul2 (Fin 2 × Fin 4)).range = 2 := by
  let e : Fin 2 ≃ (mul2 (Fin 2 × Fin 4)).range :=
    { toFun := fun a => ⟨(0, witMul2Fin4 a), by
        change ∃ x : Fin 2 × Fin 4, mul2 (Fin 2 × Fin 4) x = (0, witMul2Fin4 a)
        revert a
        decide⟩
      invFun := fun x => if x.1.2 = 0 then 0 else 1
      left_inv := fun a => by
        revert a
        decide
      right_inv := fun ⟨⟨u, v⟩, hx⟩ => by
        apply Subtype.ext
        change ∃ x : Fin 2 × Fin 4, mul2 (Fin 2 × Fin 4) x = (u, v) at hx
        change ((0 : Fin 2), witMul2Fin4 (if v = 0 then 0 else 1)) = (u, v)
        revert u v hx
        decide }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

private lemma witness_exists :
    ∃ (H1Z H1_2 H2Z H2_2 H3Z : Type)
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
      Nat.card (Σ c : CharLifts B w₂, GaugeQuotient S c) = 8 := by
  refine ⟨Fin 2, Fin 2 × Fin 2 × Fin 2, Fin 2 × Fin 4, Fin 2 × Fin 2, Fin 1,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, witBockstein, (0, 0), witSpinC, ?_⟩
  rcases finite_card_identities witBockstein (0, 0) witSpinC with
    ⟨_, _, hRigid, hQuot, hSpinC⟩
  have h1 : Nat.card witSpinC.SpinC = 8 := by rw [hSpinC, wit_card_H2Z]
  have h2 : Nat.card (mul2 (Fin 2 × Fin 4)).range = 2 := wit_card_range_mul2
  have h3 : Nat.card witBockstein.β₁.ker = 2 := wit_card_ker_beta1
  have h4 : Nat.card witBockstein.β₁.range = 4 := by
    have hmul := card_ker_mul_card_range witBockstein.β₁
    rw [h3, wit_card_H1_2] at hmul
    omega
  have h5 : Nat.card (Σ c : CharLifts witBockstein (0, 0), witSpinC.RigidLift c) = 16 := by
    rw [hRigid, h1, h3]
  have h6 : Nat.card (Σ c : CharLifts witBockstein (0, 0), GaugeQuotient witSpinC c) = 8 := by
    rw [hQuot, h1]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end OMA.P_mo_505963

theorem OMA.solution : type_of% @OMA.S_mo_505963.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂
    exact ⟨OMA.P_mo_505963.nonempty_charLifts_iff B w₂,
      fun c₀ => OMA.P_mo_505963.translateCharLift_bijective c₀⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S c
    exact ⟨OMA.P_mo_505963.forget_surj_on_fiber S c,
      OMA.P_mo_505963.forget_eq_iff_gauge_orbit S c,
      OMA.P_mo_505963.forget_act_eq_iff_mem_ker S c⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ B w₂ S
    exact ⟨OMA.P_mo_505963.totalForgetQuot_bijective S,
      fun s ℓ₀ hℓ₀ => OMA.P_mo_505963.fiberParam_bijective S s ℓ₀ hℓ₀⟩
  · intro H1Z H1_2 H2Z H2_2 H3Z _ _ _ _ _ _ _ B w₂ S
    exact OMA.P_mo_505963.finite_card_identities B w₂ S
  · exact OMA.P_mo_505963.witness_exists
