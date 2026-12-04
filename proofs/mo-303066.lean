import OMAStatements.S_mo_303066
import Mathlib

-- Credit: @Oceanswave
/-! We refute the branching containment `σ' ↪ ρ1' ⊗ ρ2'` for finite-dimensional complex
representations using `G = D₈ × D₈` (`DihedralGroup 4 × DihedralGroup 4`) and its index-2
subgroup `G' = D₈ × C₄` (rotations in the second factor). Let `W` be the faithful 2-dimensional
irrep of `D₈`, with `detW : D₈ → {±1}` and `α : D₈ → {±1}` (`r k, sr k ↦ (-1)^k`) inside `Sym² W`.
Take the 4-dimensional irrep `ρ = W ⊠ W` and the 1-dimensional irrep `σ = detW ⊠ α` of `G`.
Then `σ` embeds into `Λ²(ρ) ⊇ Λ²(W) ⊗ Sym²(W)` via the explicit antisymmetric tensor
`(e₀₀ ⊗ e₁₀ - e₁₀ ⊗ e₀₀) + (e₀₁ ⊗ e₁₁ - e₁₁ ⊗ e₀₁)`. Upon restriction to `G'`, `σ` remains
irreducible (`σ'`), while `ρ` splits as `ρ1' ⊕ ρ2'` where `(1, r 1) ∈ G'` acts by `i` on `ρ1'`
and by `-i` on `ρ2'`. Hence `(1, r 1)` acts as `i · (-i) = 1` on `ρ1' ⊗ ρ2'` but as `-1` on `σ'`,
so no injective intertwiner `σ' → ρ1' ⊗ ρ2'` can exist. -/

namespace OMA.RefutB44_mo_303066

open scoped TensorProduct

private abbrev D8 := DihedralGroup 4
private abbrev G := D8 × D8
private abbrev V2 := ℂ × ℂ
private abbrev V4 := V2 × V2

private def iPow (k : ZMod 4) : ℂ :=
  match k.val with
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | _ => -Complex.I

private lemma iPow_zero : iPow 0 = 1 := rfl
private lemma iPow_one : iPow 1 = Complex.I := rfl

private lemma iPow_neg_one : iPow (-1) = -Complex.I := by
  have h : ((-1 : ZMod 4)).val = 3 := by decide
  simp only [iPow, h]

private lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  have hpow : ∀ k : ZMod 4, iPow k = Complex.I ^ k.val := by
    intro k
    fin_cases k
    · change (1 : ℂ) = Complex.I ^ 0; simp
    · change Complex.I = Complex.I ^ 1; simp
    · change (-1 : ℂ) = Complex.I ^ 2; exact Complex.I_sq.symm
    · change -Complex.I = Complex.I ^ 3; rw [pow_succ, Complex.I_sq]; ring
  rw [hpow, hpow, hpow, ← pow_add, ZMod.val_add]
  have hmod : ∀ n : ℕ, Complex.I ^ (n % 4) = Complex.I ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  exact hmod (a.val + b.val)

private lemma iPow_sub (a b : ZMod 4) : iPow (a - b) = iPow a * iPow (-b) := by
  rw [sub_eq_add_neg, iPow_add]

private lemma iPow_mul_neg (a : ZMod 4) : iPow a * iPow (-a) = 1 := by
  rw [← iPow_add, add_neg_cancel, iPow_zero]

private lemma iPow_neg_two_mul (a : ZMod 4) : iPow (-(2 * a)) = iPow (2 * a) := by
  congr 1
  fin_cases a <;> decide

private lemma iPow_two_mul_add (a b : ZMod 4) : iPow (2 * (a + b)) = iPow (2 * a) * iPow (2 * b) := by
  rw [mul_add, iPow_add]

private lemma iPow_two_mul_sub (a b : ZMod 4) : iPow (2 * (b - a)) = iPow (2 * a) * iPow (2 * b) := by
  have h : (2 : ZMod 4) * (b - a) = 2 * a + 2 * b := by
    fin_cases a <;> fin_cases b <;> decide
  rw [h, iPow_add]

private lemma iPow_add_self (a : ZMod 4) : iPow a * iPow a = iPow (2 * a) := by
  rw [← iPow_add, two_mul]

private lemma iPow_neg_add_self (a : ZMod 4) : iPow (-a) * iPow (-a) = iPow (2 * a) := by
  rw [← iPow_add, ← neg_add, ← two_mul, iPow_neg_two_mul]

private def detW : D8 → ℂ
  | .r _ => 1
  | .sr _ => -1

private lemma detW_mul (g h : D8) : detW (g * h) = detW g * detW h := by
  cases g <;> cases h <;> simp [detW]

private def alpha : D8 → ℂ
  | .r k => iPow (2 * k)
  | .sr k => iPow (2 * k)

private lemma alpha_mul (g h : D8) : alpha (g * h) = alpha g * alpha h := by
  cases g with
  | r a =>
    cases h with
    | r b => exact iPow_two_mul_add a b
    | sr b => exact iPow_two_mul_sub a b
  | sr a =>
    cases h with
    | r b => exact iPow_two_mul_add a b
    | sr b => exact iPow_two_mul_sub a b

private def wMap (g : D8) : V2 →ₗ[ℂ] V2 where
  toFun p :=
    match g with
    | .r k => (iPow k * p.1, iPow (-k) * p.2)
    | .sr k => (iPow (-k) * p.2, iPow k * p.1)
  map_add' p q := by
    cases g with
    | r k =>
      apply Prod.ext
      · change iPow k * (p.1 + q.1) = iPow k * p.1 + iPow k * q.1; ring
      · change iPow (-k) * (p.2 + q.2) = iPow (-k) * p.2 + iPow (-k) * q.2; ring
    | sr k =>
      apply Prod.ext
      · change iPow (-k) * (p.2 + q.2) = iPow (-k) * p.2 + iPow (-k) * q.2; ring
      · change iPow k * (p.1 + q.1) = iPow k * p.1 + iPow k * q.1; ring
  map_smul' c p := by
    cases g with
    | r k =>
      apply Prod.ext
      · change iPow k * (c * p.1) = c * (iPow k * p.1); ring
      · change iPow (-k) * (c * p.2) = c * (iPow (-k) * p.2); ring
    | sr k =>
      apply Prod.ext
      · change iPow (-k) * (c * p.2) = c * (iPow (-k) * p.2); ring
      · change iPow k * (c * p.1) = c * (iPow k * p.1); ring

private lemma wMap_one : wMap 1 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (iPow 0 * x, iPow (-0) * y) = (x, y)
  rw [neg_zero, iPow_zero, one_mul, one_mul]

private lemma wMap_mul (g h : D8) : wMap (g * h) = (wMap g).comp (wMap h) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  cases g with
  | r a =>
    cases h with
    | r b =>
      apply Prod.ext <;> dsimp only [wMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DihedralGroup.r_mul_r]
      · rw [iPow_add]; ring
      · rw [neg_add, iPow_add]; ring
    | sr b =>
      apply Prod.ext <;> dsimp only [wMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DihedralGroup.r_mul_sr]
      · rw [neg_sub, sub_eq_add_neg, iPow_add]; ring
      · rw [iPow_sub]; ring
  | sr a =>
    cases h with
    | r b =>
      apply Prod.ext <;> dsimp only [wMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DihedralGroup.sr_mul_r]
      · rw [neg_add, iPow_add]; ring
      · rw [iPow_add]; ring
    | sr b =>
      apply Prod.ext <;> dsimp only [wMap, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        DihedralGroup.sr_mul_sr]
      · rw [iPow_sub]; ring
      · rw [neg_sub, sub_eq_add_neg, iPow_add]; ring

private def rhoMap (g : G) : V4 →ₗ[ℂ] V4 where
  toFun p :=
    match g.2 with
    | .r k => (iPow k • wMap g.1 p.1, iPow (-k) • wMap g.1 p.2)
    | .sr k => (iPow (-k) • wMap g.1 p.2, iPow k • wMap g.1 p.1)
  map_add' p q := by
    cases g.2 with
    | r k =>
      apply Prod.ext
      · change iPow k • wMap g.1 (p.1 + q.1) = iPow k • wMap g.1 p.1 + iPow k • wMap g.1 q.1
        rw [map_add, smul_add]
      · change iPow (-k) • wMap g.1 (p.2 + q.2) =
          iPow (-k) • wMap g.1 p.2 + iPow (-k) • wMap g.1 q.2
        rw [map_add, smul_add]
    | sr k =>
      apply Prod.ext
      · change iPow (-k) • wMap g.1 (p.2 + q.2) =
          iPow (-k) • wMap g.1 p.2 + iPow (-k) • wMap g.1 q.2
        rw [map_add, smul_add]
      · change iPow k • wMap g.1 (p.1 + q.1) = iPow k • wMap g.1 p.1 + iPow k • wMap g.1 q.1
        rw [map_add, smul_add]
  map_smul' c p := by
    cases g.2 with
    | r k =>
      apply Prod.ext
      · change iPow k • wMap g.1 (c • p.1) = c • (iPow k • wMap g.1 p.1)
        rw [map_smul, smul_comm]
      · change iPow (-k) • wMap g.1 (c • p.2) = c • (iPow (-k) • wMap g.1 p.2)
        rw [map_smul, smul_comm]
    | sr k =>
      apply Prod.ext
      · change iPow (-k) • wMap g.1 (c • p.2) = c • (iPow (-k) • wMap g.1 p.2)
        rw [map_smul, smul_comm]
      · change iPow k • wMap g.1 (c • p.1) = c • (iPow k • wMap g.1 p.1)
        rw [map_smul, smul_comm]

private lemma rhoMap_one : rhoMap 1 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  change (iPow 0 • wMap 1 u, iPow (-0) • wMap 1 v) = (u, v)
  rw [neg_zero, iPow_zero, one_smul, one_smul, wMap_one, LinearMap.id_apply, LinearMap.id_apply]

private lemma rhoMap_mul (g h : G) : rhoMap (g * h) = (rhoMap g).comp (rhoMap h) := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  rcases g with ⟨g₁, g₂⟩
  rcases h with ⟨h₁, h₂⟩
  cases g₂ with
  | r a =>
    cases h₂ with
    | r b =>
      change (iPow (a + b) • wMap (g₁ * h₁) u, iPow (-(a + b)) • wMap (g₁ * h₁) v) =
        (iPow a • wMap g₁ (iPow b • wMap h₁ u), iPow (-a) • wMap g₁ (iPow (-b) • wMap h₁ v))
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, iPow_add]
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, neg_add, iPow_add]
    | sr b =>
      change (iPow (-(b - a)) • wMap (g₁ * h₁) v, iPow (b - a) • wMap (g₁ * h₁) u) =
        (iPow a • wMap g₁ (iPow (-b) • wMap h₁ v), iPow (-a) • wMap g₁ (iPow b • wMap h₁ u))
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, neg_sub, sub_eq_add_neg, iPow_add]
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, iPow_sub, mul_comm]
  | sr a =>
    cases h₂ with
    | r b =>
      change (iPow (-(a + b)) • wMap (g₁ * h₁) v, iPow (a + b) • wMap (g₁ * h₁) u) =
        (iPow (-a) • wMap g₁ (iPow (-b) • wMap h₁ v), iPow a • wMap g₁ (iPow b • wMap h₁ u))
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, neg_add, iPow_add]
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, iPow_add]
    | sr b =>
      change (iPow (b - a) • wMap (g₁ * h₁) u, iPow (-(b - a)) • wMap (g₁ * h₁) v) =
        (iPow (-a) • wMap g₁ (iPow b • wMap h₁ u), iPow a • wMap g₁ (iPow (-b) • wMap h₁ v))
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, iPow_sub, mul_comm]
      · rw [wMap_mul, LinearMap.comp_apply, map_smul, smul_smul, neg_sub, sub_eq_add_neg, iPow_add]

private def rho : Representation ℂ G V4 where
  toFun := rhoMap
  map_one' := rhoMap_one
  map_mul' := rhoMap_mul

private def sigma : Representation ℂ G ℂ where
  toFun g := (detW g.1 * alpha g.2) • LinearMap.id
  map_one' := by
    change (detW (DihedralGroup.r 0) * alpha (DihedralGroup.r 0)) •
      (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = LinearMap.id
    simp [detW, alpha, iPow_zero]
  map_mul' g h := by
    apply LinearMap.ext
    intro z
    change (detW (g.1 * h.1) * alpha (g.2 * h.2)) * z =
      (detW g.1 * alpha g.2) * ((detW h.1 * alpha h.2) * z)
    rw [detW_mul, alpha_mul]
    ring

private def G' : Subgroup G where
  carrier := {g | ∃ k : ZMod 4, g.2 = DihedralGroup.r k}
  mul_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    exact ⟨k₁ + k₂, rfl⟩
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro ⟨_, _⟩ ⟨k, rfl⟩
    exact ⟨-k, rfl⟩

private def rotIdx (g : G') : ZMod 4 :=
  match g.1.2 with
  | .r k => k
  | .sr _ => 0

private lemma snd_eq_r (g : G') : g.1.2 = DihedralGroup.r (rotIdx g) := by
  rcases g with ⟨⟨_, g₂⟩, ⟨k, hk⟩⟩
  dsimp only at hk
  subst hk
  rfl

private lemma rotIdx_one : rotIdx 1 = 0 := rfl

private lemma rotIdx_mul (g h : G') : rotIdx (g * h) = rotIdx g + rotIdx h := by
  have hg := snd_eq_r g
  have hh := snd_eq_r h
  have hmul : (g * h).1.2 = DihedralGroup.r (rotIdx g + rotIdx h) := by
    change g.1.2 * h.1.2 = _
    rw [hg, hh, DihedralGroup.r_mul_r]
  have hdef : rotIdx (g * h) =
      match (g * h).1.2 with
      | .r k => k
      | .sr _ => 0 := rfl
  rw [hdef, hmul]

private def sigma' : Representation ℂ G' ℂ := sigma.comp G'.subtype

private def rho1' : Representation ℂ G' V2 where
  toFun g := iPow (rotIdx g) • wMap g.1.1
  map_one' := by
    change iPow (rotIdx 1) • wMap 1 = LinearMap.id
    rw [rotIdx_one, iPow_zero, one_smul, wMap_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    change iPow (rotIdx (g * h)) • wMap (g.1.1 * h.1.1) u =
      iPow (rotIdx g) • wMap g.1.1 (iPow (rotIdx h) • wMap h.1.1 u)
    rw [rotIdx_mul, iPow_add, wMap_mul, LinearMap.comp_apply, map_smul, smul_smul]

private def rho2' : Representation ℂ G' V2 where
  toFun g := iPow (-(rotIdx g)) • wMap g.1.1
  map_one' := by
    change iPow (-(rotIdx 1)) • wMap 1 = LinearMap.id
    rw [rotIdx_one, neg_zero, iPow_zero, one_smul, wMap_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro u
    change iPow (-(rotIdx (g * h))) • wMap (g.1.1 * h.1.1) u =
      iPow (-(rotIdx g)) • wMap g.1.1 (iPow (-(rotIdx h)) • wMap h.1.1 u)
    rw [rotIdx_mul, neg_add, iPow_add, wMap_mul, LinearMap.comp_apply, map_smul, smul_smul]

private lemma irred_complex {H : Type*} [Group H] (τ : Representation ℂ H ℂ) :
    Representation.IsIrreducible τ :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation τ).toSubmodule := Submodule.mem_top
      rw [← h] at h1
      change (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) at h1
      exact one_ne_zero ((Submodule.mem_bot ℂ).mp h1)⟩
    eq_bot_or_eq_top := fun S => by
      by_cases hbot : S.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.ext hbot)
      · right
        apply Subrepresentation.ext
        change S.toSubmodule = ⊤
        rw [eq_top_iff]
        intro w _
        have hne : ∃ z ∈ S.toSubmodule, z ≠ 0 := by
          by_contra hall
          apply hbot
          rw [eq_bot_iff]
          intro z hz
          rw [Submodule.mem_bot]
          by_contra hz0
          exact hall ⟨z, hz, hz0⟩
        rcases hne with ⟨z, hz, hz0⟩
        have hw : (w * z⁻¹) • z = w := by
          simp only [smul_eq_mul]
          rw [mul_assoc, inv_mul_cancel₀ hz0, mul_one]
        rw [← hw]
        exact S.toSubmodule.smul_mem (w * z⁻¹) hz }

private lemma irred_V2_of_D8 (τ : Representation ℂ G' V2)
    (h1 : τ ⟨(DihedralGroup.r 1, DihedralGroup.r 0), ⟨0, rfl⟩⟩ = wMap (DihedralGroup.r 1))
    (h2 : τ ⟨(DihedralGroup.sr 0, DihedralGroup.r 0), ⟨0, rfl⟩⟩ = wMap (DihedralGroup.sr 0)) :
    Representation.IsIrreducible τ :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have hm : ((1 : ℂ), (0 : ℂ)) ∈ (⊤ : Subrepresentation τ).toSubmodule := Submodule.mem_top
      rw [← h] at hm
      change ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ V2) at hm
      have h0 : ((1 : ℂ), (0 : ℂ)) = (0, 0) := (Submodule.mem_bot ℂ).mp hm
      exact one_ne_zero (congrArg Prod.fst h0)⟩
    eq_bot_or_eq_top := fun S => by
      by_cases hbot : S.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.ext hbot)
      · right
        apply Subrepresentation.ext
        change S.toSubmodule = ⊤
        rw [eq_top_iff]
        have hne : ∃ p ∈ S.toSubmodule, p ≠ (0 : V2) := by
          by_contra hall
          apply hbot
          rw [eq_bot_iff]
          intro p hp
          rw [Submodule.mem_bot]
          by_contra hp0
          exact hall ⟨p, hp, hp0⟩
        rcases hne with ⟨⟨x, y⟩, hxy, hxy0⟩
        have hact1 : (Complex.I * x, -Complex.I * y) ∈ S.toSubmodule := by
          have := S.apply_mem_toSubmodule ⟨(DihedralGroup.r 1, DihedralGroup.r 0), ⟨0, rfl⟩⟩ hxy
          rw [h1] at this
          simp only [wMap, LinearMap.coe_mk, AddHom.coe_mk, iPow_one, iPow_neg_one] at this
          exact this
        have hswap : ∀ a b : ℂ, (a, b) ∈ S.toSubmodule → (b, a) ∈ S.toSubmodule := by
          intro a b hab
          have := S.apply_mem_toSubmodule ⟨(DihedralGroup.sr 0, DihedralGroup.r 0), ⟨0, rfl⟩⟩ hab
          rw [h2] at this
          simp only [wMap, LinearMap.coe_mk, AddHom.coe_mk, neg_zero, iPow_zero, one_mul] at this
          exact this
        have h2x : (2 * x, (0 : ℂ)) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem hxy (S.toSubmodule.smul_mem (-Complex.I) hact1)
          have heq : ((x, y) : V2) + (-Complex.I) • (Complex.I * x, -Complex.I * y) = (2 * x, 0) := by
            apply Prod.ext
            · change x + (-Complex.I) * (Complex.I * x) = 2 * x
              linear_combination -x * Complex.I_mul_I
            · change y + (-Complex.I) * (-Complex.I * y) = 0
              linear_combination y * Complex.I_mul_I
          rwa [heq] at hsum
        have h2y : ((0 : ℂ), 2 * y) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem hxy (S.toSubmodule.smul_mem Complex.I hact1)
          have heq : ((x, y) : V2) + Complex.I • (Complex.I * x, -Complex.I * y) = (0, 2 * y) := by
            apply Prod.ext
            · change x + Complex.I * (Complex.I * x) = 0
              linear_combination x * Complex.I_mul_I
            · change y + Complex.I * (-Complex.I * y) = 2 * y
              linear_combination -y * Complex.I_mul_I
          rwa [heq] at hsum
        have he1 : ((1 : ℂ), (0 : ℂ)) ∈ S.toSubmodule := by
          by_cases hx : x ≠ 0
          · have h2x0 : (2 * x : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hx
            have hs := S.toSubmodule.smul_mem (2 * x)⁻¹ h2x
            have heq : (2 * x)⁻¹ • ((2 * x, (0 : ℂ)) : V2) = (1, 0) := by
              apply Prod.ext
              · change (2 * x)⁻¹ * (2 * x) = 1
                exact inv_mul_cancel₀ h2x0
              · change (2 * x)⁻¹ * 0 = 0
                exact mul_zero _
            rwa [heq] at hs
          · push Not at hx
            have hy : y ≠ 0 := fun hy0 => hxy0 (Prod.ext hx hy0)
            have h2y0 : (2 * y : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hy
            have hs := S.toSubmodule.smul_mem (2 * y)⁻¹ h2y
            have heq : (2 * y)⁻¹ • (((0 : ℂ), 2 * y) : V2) = (0, 1) := by
              apply Prod.ext
              · change (2 * y)⁻¹ * 0 = 0
                exact mul_zero _
              · change (2 * y)⁻¹ * (2 * y) = 1
                exact inv_mul_cancel₀ h2y0
            rw [heq] at hs
            exact hswap 0 1 hs
        have he2 : ((0 : ℂ), (1 : ℂ)) ∈ S.toSubmodule := hswap 1 0 he1
        rintro ⟨a, b⟩ _
        have hcomb : a • (((1 : ℂ), (0 : ℂ)) : V2) + b • (((0 : ℂ), (1 : ℂ)) : V2) = (a, b) := by
          apply Prod.ext
          · change a * 1 + b * 0 = a; ring
          · change a * 0 + b * 1 = b; ring
        rw [← hcomb]
        exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem a he1) (S.toSubmodule.smul_mem b he2) }

private lemma irred_rho1' : Representation.IsIrreducible rho1' := by
  refine irred_V2_of_D8 rho1' ?_ ?_
  · change iPow 0 • wMap (DihedralGroup.r 1) = wMap (DihedralGroup.r 1)
    rw [iPow_zero, one_smul]
  · change iPow 0 • wMap (DihedralGroup.sr 0) = wMap (DihedralGroup.sr 0)
    rw [iPow_zero, one_smul]

private lemma irred_rho2' : Representation.IsIrreducible rho2' := by
  refine irred_V2_of_D8 rho2' ?_ ?_
  · change iPow (-0) • wMap (DihedralGroup.r 1) = wMap (DihedralGroup.r 1)
    rw [neg_zero, iPow_zero, one_smul]
  · change iPow (-0) • wMap (DihedralGroup.sr 0) = wMap (DihedralGroup.sr 0)
    rw [neg_zero, iPow_zero, one_smul]

private lemma irred_rho : Representation.IsIrreducible rho :=
  { exists_pair_ne := ⟨⊥, ⊤, fun h => by
      have hm : (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) ∈
          (⊤ : Subrepresentation rho).toSubmodule := Submodule.mem_top
      rw [← h] at hm
      change (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) ∈ (⊥ : Submodule ℂ V4) at hm
      have h0 : (((1 : ℂ), (0 : ℂ)), ((0 : ℂ), (0 : ℂ))) = (0, 0) := (Submodule.mem_bot ℂ).mp hm
      exact one_ne_zero (congrArg (fun p : V4 => p.1.1) h0)⟩
    eq_bot_or_eq_top := fun S => by
      by_cases hbot : S.toSubmodule = ⊥
      · exact Or.inl (Subrepresentation.ext hbot)
      · right
        apply Subrepresentation.ext
        change S.toSubmodule = ⊤
        rw [eq_top_iff]
        have hne : ∃ p ∈ S.toSubmodule, p ≠ (0 : V4) := by
          by_contra hall
          apply hbot
          rw [eq_bot_iff]
          intro p hp
          rw [Submodule.mem_bot]
          by_contra hp0
          exact hall ⟨p, hp, hp0⟩
        rcases hne with ⟨⟨u, v⟩, huv, huv0⟩
        have hswap2 : ∀ a b : V2, (a, b) ∈ S.toSubmodule → (b, a) ∈ S.toSubmodule := by
          intro a b hab
          have := S.apply_mem_toSubmodule (DihedralGroup.r 0, DihedralGroup.sr 0) hab
          change (iPow (-0) • wMap 1 b, iPow 0 • wMap 1 a) ∈ S.toSubmodule at this
          rw [neg_zero, iPow_zero, one_smul, one_smul, wMap_one, LinearMap.id_apply,
            LinearMap.id_apply] at this
          exact this
        have hact2 : (Complex.I • u, (-Complex.I) • v) ∈ S.toSubmodule := by
          have := S.apply_mem_toSubmodule (DihedralGroup.r 0, DihedralGroup.r 1) huv
          change (iPow 1 • wMap 1 u, iPow (-1) • wMap 1 v) ∈ S.toSubmodule at this
          rw [iPow_one, iPow_neg_one, wMap_one, LinearMap.id_apply, LinearMap.id_apply] at this
          exact this
        have hu_mem : ((2 : ℂ) • u, (0 : V2)) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem huv (S.toSubmodule.smul_mem (-Complex.I) hact2)
          have heq : ((u, v) : V4) + (-Complex.I) • (Complex.I • u, (-Complex.I) • v) =
              ((2 : ℂ) • u, 0) := by
            apply Prod.ext
            · change u + (-Complex.I) • (Complex.I • u) = (2 : ℂ) • u
              rw [smul_smul]
              have hc : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_mul_I
              rw [hc, one_smul, two_smul ℂ]
            · change v + (-Complex.I) • ((-Complex.I) • v) = 0
              rw [smul_smul]
              have hc : (-Complex.I) * (-Complex.I) = -1 := by linear_combination Complex.I_mul_I
              rw [hc, neg_one_smul, add_neg_cancel]
          rwa [heq] at hsum
        have hv_mem : ((0 : V2), (2 : ℂ) • v) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem huv (S.toSubmodule.smul_mem Complex.I hact2)
          have heq : ((u, v) : V4) + Complex.I • (Complex.I • u, (-Complex.I) • v) =
              (0, (2 : ℂ) • v) := by
            apply Prod.ext
            · change u + Complex.I • (Complex.I • u) = 0
              rw [smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]
            · change v + Complex.I • ((-Complex.I) • v) = (2 : ℂ) • v
              rw [smul_smul]
              have hc : Complex.I * (-Complex.I) = 1 := by linear_combination -Complex.I_mul_I
              rw [hc, one_smul, two_smul ℂ]
          rwa [heq] at hsum
        have hex_left : ∃ w : V2, w ≠ 0 ∧ (w, (0 : V2)) ∈ S.toSubmodule := by
          by_cases hu0 : u ≠ 0
          · exact ⟨(2 : ℂ) • u, smul_ne_zero (by norm_num) hu0, hu_mem⟩
          · push Not at hu0
            have hv0 : v ≠ 0 := fun hv => huv0 (Prod.ext hu0 hv)
            exact ⟨(2 : ℂ) • v, smul_ne_zero (by norm_num) hv0, hswap2 0 ((2 : ℂ) • v) hv_mem⟩
        rcases hex_left with ⟨⟨x, y⟩, hxy0, hxy_mem⟩
        have hswap1 : ∀ a b : ℂ, ((a, b), (0 : V2)) ∈ S.toSubmodule →
            ((b, a), (0 : V2)) ∈ S.toSubmodule := by
          intro a b hab
          have := S.apply_mem_toSubmodule (DihedralGroup.sr 0, DihedralGroup.r 0) hab
          change (iPow 0 • wMap (DihedralGroup.sr 0) (a, b),
            iPow (-0) • wMap (DihedralGroup.sr 0) 0) ∈ S.toSubmodule at this
          rw [neg_zero, iPow_zero, one_smul, one_smul, map_zero] at this
          simp only [wMap, LinearMap.coe_mk, AddHom.coe_mk, neg_zero, iPow_zero, one_mul] at this
          exact this
        have hact1 : ((Complex.I * x, -Complex.I * y), (0 : V2)) ∈ S.toSubmodule := by
          have := S.apply_mem_toSubmodule (DihedralGroup.r 1, DihedralGroup.r 0) hxy_mem
          change (iPow 0 • wMap (DihedralGroup.r 1) (x, y),
            iPow (-0) • wMap (DihedralGroup.r 1) 0) ∈ S.toSubmodule at this
          rw [neg_zero, iPow_zero, one_smul, one_smul, map_zero] at this
          simp only [wMap, LinearMap.coe_mk, AddHom.coe_mk, iPow_one, iPow_neg_one] at this
          exact this
        have h2x : ((2 * x, (0 : ℂ)), (0 : V2)) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem hxy_mem (S.toSubmodule.smul_mem (-Complex.I) hact1)
          have heq : (((x, y), (0 : V2)) : V4) +
              (-Complex.I) • ((Complex.I * x, -Complex.I * y), (0 : V2)) = ((2 * x, 0), 0) := by
            apply Prod.ext
            · apply Prod.ext
              · change x + (-Complex.I) * (Complex.I * x) = 2 * x
                linear_combination -x * Complex.I_mul_I
              · change y + (-Complex.I) * (-Complex.I * y) = 0
                linear_combination y * Complex.I_mul_I
            · simp
          rwa [heq] at hsum
        have h2y : (((0 : ℂ), 2 * y), (0 : V2)) ∈ S.toSubmodule := by
          have hsum := S.toSubmodule.add_mem hxy_mem (S.toSubmodule.smul_mem Complex.I hact1)
          have heq : (((x, y), (0 : V2)) : V4) +
              Complex.I • ((Complex.I * x, -Complex.I * y), (0 : V2)) = ((0, 2 * y), 0) := by
            apply Prod.ext
            · apply Prod.ext
              · change x + Complex.I * (Complex.I * x) = 0
                linear_combination x * Complex.I_mul_I
              · change y + Complex.I * (-Complex.I * y) = 2 * y
                linear_combination -y * Complex.I_mul_I
            · simp
          rwa [heq] at hsum
        have he00 : (((1 : ℂ), (0 : ℂ)), (0 : V2)) ∈ S.toSubmodule := by
          by_cases hx : x ≠ 0
          · have h2x0 : (2 * x : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hx
            have hs := S.toSubmodule.smul_mem (2 * x)⁻¹ h2x
            have heq : (2 * x)⁻¹ • (((2 * x, (0 : ℂ)), (0 : V2)) : V4) = ((1, 0), 0) := by
              apply Prod.ext
              · apply Prod.ext
                · change (2 * x)⁻¹ * (2 * x) = 1; exact inv_mul_cancel₀ h2x0
                · change (2 * x)⁻¹ * 0 = 0; exact mul_zero _
              · simp
            rwa [heq] at hs
          · push Not at hx
            have hy : y ≠ 0 := fun hy0 => hxy0 (Prod.ext hx hy0)
            have h2y0 : (2 * y : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hy
            have hs := S.toSubmodule.smul_mem (2 * y)⁻¹ h2y
            have heq : (2 * y)⁻¹ • ((((0 : ℂ), 2 * y), (0 : V2)) : V4) = ((0, 1), 0) := by
              apply Prod.ext
              · apply Prod.ext
                · change (2 * y)⁻¹ * 0 = 0; exact mul_zero _
                · change (2 * y)⁻¹ * (2 * y) = 1; exact inv_mul_cancel₀ h2y0
              · simp
            rw [heq] at hs
            exact hswap1 0 1 hs
        have he10 : (((0 : ℂ), (1 : ℂ)), (0 : V2)) ∈ S.toSubmodule := hswap1 1 0 he00
        have he01 : ((0 : V2), ((1 : ℂ), (0 : ℂ))) ∈ S.toSubmodule := hswap2 _ _ he00
        have he11 : ((0 : V2), ((0 : ℂ), (1 : ℂ))) ∈ S.toSubmodule := hswap2 _ _ he10
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
        have hcomb :
            a • ((((1 : ℂ), (0 : ℂ)), (0 : V2)) : V4) +
            b • ((((0 : ℂ), (1 : ℂ)), (0 : V2)) : V4) +
            c • (((0 : V2), ((1 : ℂ), (0 : ℂ))) : V4) +
            d • (((0 : V2), ((0 : ℂ), (1 : ℂ))) : V4) = ((a, b), (c, d)) := by
          apply Prod.ext <;> apply Prod.ext
          · change a * 1 + b * 0 + c * 0 + d * 0 = a; ring
          · change a * 0 + b * 1 + c * 0 + d * 0 = b; ring
          · change a * 0 + b * 0 + c * 1 + d * 0 = c; ring
          · change a * 0 + b * 0 + c * 0 + d * 1 = d; ring
        rw [← hcomb]
        exact S.toSubmodule.add_mem
          (S.toSubmodule.add_mem
            (S.toSubmodule.add_mem (S.toSubmodule.smul_mem a he00)
              (S.toSubmodule.smul_mem b he10))
            (S.toSubmodule.smul_mem c he01))
          (S.toSubmodule.smul_mem d he11) }

private noncomputable def rhoRestrictEquiv :
    Representation.Equiv (rho.comp G'.subtype) (rho1'.prod rho2') :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ V4) fun g => by
    apply LinearMap.ext
    rintro ⟨u, v⟩
    change rho g.1 (u, v) = (rho1' g u, rho2' g v)
    change rhoMap (g.1.1, g.1.2) (u, v) =
      (iPow (rotIdx g) • wMap g.1.1 u, iPow (-(rotIdx g)) • wMap g.1.1 v)
    rw [snd_eq_r g]
    rfl

private def e00 : V4 := ((1, 0), (0, 0))
private def e10 : V4 := ((0, 1), (0, 0))
private def e01 : V4 := ((0, 0), (1, 0))
private def e11 : V4 := ((0, 0), (0, 1))

private noncomputable def omega : V4 ⊗[ℂ] V4 :=
  (e00 ⊗ₜ[ℂ] e10 - e10 ⊗ₜ[ℂ] e00) + (e01 ⊗ₜ[ℂ] e11 - e11 ⊗ₜ[ℂ] e01)

private lemma omega_mem : omega ∈ (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule := by
  rw [OMA.S_mo_303066.antisymmSubrep, LinearMap.mem_ker, LinearMap.add_apply,
    LinearMap.id_apply, LinearEquiv.coe_coe]
  simp only [omega, map_add, map_sub, TensorProduct.comm_tmul]
  abel

private lemma smul_tmul_smul (a b : ℂ) (x y : V4) :
    (a • x) ⊗ₜ[ℂ] (b • y) = (a * b) • (x ⊗ₜ[ℂ] y) := by
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

private lemma coeff_prod_pos (a b : ZMod 4) :
    (iPow b * iPow a) * (iPow b * iPow (-a)) = iPow (2 * b) := by
  calc
    (iPow b * iPow a) * (iPow b * iPow (-a)) = (iPow b * iPow b) * (iPow a * iPow (-a)) := by ring
    _ = iPow (2 * b) * 1 := by rw [iPow_add_self, iPow_mul_neg]
    _ = iPow (2 * b) := mul_one _

private lemma coeff_prod_neg (a b : ZMod 4) :
    (iPow (-b) * iPow a) * (iPow (-b) * iPow (-a)) = iPow (2 * b) := by
  calc
    (iPow (-b) * iPow a) * (iPow (-b) * iPow (-a)) =
        (iPow (-b) * iPow (-b)) * (iPow a * iPow (-a)) := by ring
    _ = iPow (2 * b) * 1 := by rw [iPow_neg_add_self, iPow_mul_neg]
    _ = iPow (2 * b) := mul_one _

private lemma omega_act (g : G) :
    (rho.tprod rho) g omega = (detW g.1 * alpha g.2) • omega := by
  rcases g with ⟨g₁, g₂⟩
  simp only [Representation.tprod_apply, omega, map_add, map_sub, TensorProduct.map_tmul]
  cases g₁ with
  | r a =>
    cases g₂ with
    | r b =>
      have h00 : rho (DihedralGroup.r a, DihedralGroup.r b) e00 = (iPow b * iPow a) • e00 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e00]
      have h10 : rho (DihedralGroup.r a, DihedralGroup.r b) e10 = (iPow b * iPow (-a)) • e10 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e10]
      have h01 : rho (DihedralGroup.r a, DihedralGroup.r b) e01 = (iPow (-b) * iPow a) • e01 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e01]
      have h11 : rho (DihedralGroup.r a, DihedralGroup.r b) e11 = (iPow (-b) * iPow (-a)) • e11 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e11]
      rw [h00, h10, h01, h11, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul,
        coeff_prod_pos, mul_comm (iPow b * iPow (-a)), coeff_prod_pos,
        coeff_prod_neg, mul_comm (iPow (-b) * iPow (-a)), coeff_prod_neg]
      simp only [detW, alpha, one_mul, smul_add, smul_sub]
    | sr b =>
      have h00 : rho (DihedralGroup.r a, DihedralGroup.sr b) e00 = (iPow b * iPow a) • e01 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e00, e01]
      have h10 : rho (DihedralGroup.r a, DihedralGroup.sr b) e10 = (iPow b * iPow (-a)) • e11 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e10, e11]
      have h01 : rho (DihedralGroup.r a, DihedralGroup.sr b) e01 = (iPow (-b) * iPow a) • e00 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e01, e00]
      have h11 : rho (DihedralGroup.r a, DihedralGroup.sr b) e11 = (iPow (-b) * iPow (-a)) • e10 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e11, e10]
      rw [h00, h10, h01, h11, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul,
        coeff_prod_pos, mul_comm (iPow b * iPow (-a)), coeff_prod_pos,
        coeff_prod_neg, mul_comm (iPow (-b) * iPow (-a)), coeff_prod_neg]
      simp only [detW, alpha, one_mul, smul_add, smul_sub]
      rw [add_comm]
  | sr a =>
    cases g₂ with
    | r b =>
      have h00 : rho (DihedralGroup.sr a, DihedralGroup.r b) e00 = (iPow b * iPow a) • e10 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e00, e10]
      have h10 : rho (DihedralGroup.sr a, DihedralGroup.r b) e10 = (iPow b * iPow (-a)) • e00 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e10, e00]
      have h01 : rho (DihedralGroup.sr a, DihedralGroup.r b) e01 = (iPow (-b) * iPow a) • e11 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e01, e11]
      have h11 : rho (DihedralGroup.sr a, DihedralGroup.r b) e11 = (iPow (-b) * iPow (-a)) • e01 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e11, e01]
      rw [h00, h10, h01, h11, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul,
        coeff_prod_pos, mul_comm (iPow b * iPow (-a)), coeff_prod_pos,
        coeff_prod_neg, mul_comm (iPow (-b) * iPow (-a)), coeff_prod_neg]
      simp only [detW, alpha, neg_mul, one_mul, neg_smul, smul_add, smul_sub]
      abel
    | sr b =>
      have h00 : rho (DihedralGroup.sr a, DihedralGroup.sr b) e00 = (iPow b * iPow a) • e11 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e00, e11]
      have h10 : rho (DihedralGroup.sr a, DihedralGroup.sr b) e10 = (iPow b * iPow (-a)) • e01 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e10, e01]
      have h01 : rho (DihedralGroup.sr a, DihedralGroup.sr b) e01 = (iPow (-b) * iPow a) • e10 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e01, e10]
      have h11 : rho (DihedralGroup.sr a, DihedralGroup.sr b) e11 = (iPow (-b) * iPow (-a)) • e00 := by
        apply Prod.ext <;> apply Prod.ext <;> simp [rho, rhoMap, wMap, e11, e00]
      rw [h00, h10, h01, h11, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul, smul_tmul_smul,
        coeff_prod_pos, mul_comm (iPow b * iPow (-a)), coeff_prod_pos,
        coeff_prod_neg, mul_comm (iPow (-b) * iPow (-a)), coeff_prod_neg]
      simp only [detW, alpha, neg_mul, one_mul, neg_smul, smul_add, smul_sub]
      abel

private lemma omega_ne_zero : omega ≠ 0 := by
  let B : V4 →ₗ[ℂ] V4 →ₗ[ℂ] ℂ :=
    { toFun := fun u =>
        { toFun := fun v => u.1.1 * v.1.2
          map_add' := fun v₁ v₂ => by
            change u.1.1 * (v₁.1.2 + v₂.1.2) = u.1.1 * v₁.1.2 + u.1.1 * v₂.1.2; ring
          map_smul' := fun c v => by
            change u.1.1 * (c * v.1.2) = c * (u.1.1 * v.1.2); ring }
      map_add' := fun u₁ u₂ => by
        apply LinearMap.ext; intro v
        change (u₁.1.1 + u₂.1.1) * v.1.2 = u₁.1.1 * v.1.2 + u₂.1.1 * v.1.2; ring
      map_smul' := fun c u => by
        apply LinearMap.ext; intro v
        change (c * u.1.1) * v.1.2 = c * (u.1.1 * v.1.2); ring }
  intro h0
  have h1 := congrArg (TensorProduct.lift B) h0
  simp only [omega, map_add, map_sub, map_zero, TensorProduct.lift.tmul, B,
    LinearMap.coe_mk, AddHom.coe_mk, e00, e10, e01, e11] at h1
  norm_num at h1

private noncomputable def embedAntisymm :
    sigma.IntertwiningMap (OMA.S_mo_303066.antisymmSubrep rho).toRepresentation where
  toFun c := c • (⟨omega, omega_mem⟩ : (OMA.S_mo_303066.antisymmSubrep rho).toSubmodule)
  map_add' c₁ c₂ := add_smul c₁ c₂ _
  map_smul' c₁ c₂ := by simp only [RingHom.id_apply, smul_eq_mul, mul_smul]
  isIntertwining' g := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change ((detW g.1 * alpha g.2) * c) • omega = (rho.tprod rho) g (c • omega)
    rw [map_smul, omega_act, smul_smul, mul_comm]

private lemma embedAntisymm_injective : Function.Injective embedAntisymm := by
  intro c₁ c₂ h
  have hval : c₁ • omega = c₂ • omega := by
    have h' := congrArg Subtype.val h
    exact h'
  have hsub : (c₁ - c₂) • omega = 0 := by
    rw [sub_eq_add_neg, add_smul, neg_smul, hval, add_neg_cancel]
  rcases smul_eq_zero.mp hsub with hc | hw
  · exact sub_eq_zero.mp hc
  · exact absurd hw omega_ne_zero

private lemma no_injective_intertwiner :
    ¬ ∃ f : sigma'.IntertwiningMap (rho1'.tprod rho2'), Function.Injective f := by
  rintro ⟨f, hf⟩
  let g' : G' := ⟨(DihedralGroup.r 0, DihedralGroup.r 1), ⟨1, rfl⟩⟩
  have hsig : sigma' g' (1 : ℂ) = -1 := by
    change (1 * iPow (2 * (1 : ZMod 4))) * 1 = -1
    have h2 : iPow (2 * (1 : ZMod 4)) = -1 := by
      rw [mul_one]
      rfl
    rw [h2]
    ring
  have htprod : (rho1'.tprod rho2') g' = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change (rho1' g' x) ⊗ₜ[ℂ] (rho2' g' y) = x ⊗ₜ[ℂ] y
    have h1 : rho1' g' x = Complex.I • x := by
      change iPow 1 • wMap 1 x = Complex.I • x
      rw [iPow_one, wMap_one, LinearMap.id_apply]
    have h2 : rho2' g' y = (-Complex.I) • y := by
      change iPow (-1) • wMap 1 y = (-Complex.I) • y
      rw [iPow_neg_one, wMap_one, LinearMap.id_apply]
    rw [h1, h2, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    have hc : (-Complex.I) * Complex.I = 1 := by linear_combination -Complex.I_mul_I
    rw [hc, one_smul]
  have heq := LinearMap.congr_fun (f.isIntertwining' g') (1 : ℂ)
  change f (sigma' g' 1) = (rho1'.tprod rho2') g' (f 1) at heq
  rw [hsig, htprod, LinearMap.id_apply] at heq
  exact (by norm_num : (-1 : ℂ) ≠ 1) (hf heq)

private lemma refutation :
    ¬ (∀ (G : Type) [Group G] [Finite G] (G' : Subgroup G)
        (Vσ Vρ Vσ' Vρ1' Vρ2' : Type)
        [AddCommGroup Vσ] [Module ℂ Vσ] [FiniteDimensional ℂ Vσ]
        [AddCommGroup Vρ] [Module ℂ Vρ] [FiniteDimensional ℂ Vρ]
        [AddCommGroup Vσ'] [Module ℂ Vσ'] [FiniteDimensional ℂ Vσ']
        [AddCommGroup Vρ1'] [Module ℂ Vρ1'] [FiniteDimensional ℂ Vρ1']
        [AddCommGroup Vρ2'] [Module ℂ Vρ2'] [FiniteDimensional ℂ Vρ2']
        (σ : Representation ℂ G Vσ) (ρ : Representation ℂ G Vρ)
        (σ' : Representation ℂ G' Vσ') (ρ1' : Representation ℂ G' Vρ1')
        (ρ2' : Representation ℂ G' Vρ2'),
        Representation.IsIrreducible σ →
        Representation.IsIrreducible ρ →
        Representation.IsIrreducible σ' →
        Representation.IsIrreducible ρ1' →
        Representation.IsIrreducible ρ2' →
        Nonempty (Representation.Equiv (σ.comp G'.subtype) σ') →
        Nonempty (Representation.Equiv (ρ.comp G'.subtype) (ρ1'.prod ρ2')) →
        (∃ f : σ.IntertwiningMap (OMA.S_mo_303066.antisymmSubrep ρ).toRepresentation,
          Function.Injective f) →
        (∃ f : σ'.IntertwiningMap (ρ1'.tprod ρ2'), Function.Injective f)) := by
  intro H
  exact no_injective_intertwiner
    (H G G' ℂ V4 ℂ V2 V2 sigma rho sigma' rho1' rho2'
      (irred_complex sigma) irred_rho (irred_complex sigma') irred_rho1' irred_rho2'
      ⟨Representation.Equiv.refl sigma'⟩ ⟨rhoRestrictEquiv⟩
      ⟨embedAntisymm, embedAntisymm_injective⟩)

end OMA.RefutB44_mo_303066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) :=
  OMA.RefutB44_mo_303066.refutation
