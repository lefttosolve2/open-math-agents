import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1

/-!
# Splitting the one-level dyadic Sha cutoff into 2-torsion finiteness and an adjacent plateau

Assuming finiteness of the 2-torsion of the Tate-Shafarevich group (H1), every
finite dyadic layer Sha[2^n] is finite by induction on multiplication by 2.
Assuming a single adjacent-level plateau Sha[2^(N+1)] = Sha[2^N] (H2), all higher
dyadic layers stabilize at level N, so setting n = N + |Sha[2^N]| yields
|Sha[2^n]| <= |Sha[2^N]| < 2^n.
-/
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1_H2_R1
open WeierstrassCurve

private lemma card_fiber_le_mul {α β κ : Type*} [Finite β] [Finite κ]
    (proj : α → β) (diff : α → α → κ)
    (hdiff_inj : ∀ a₀ a₁ a₂, proj a₁ = proj a₀ → proj a₂ = proj a₀ →
      diff a₁ a₀ = diff a₂ a₀ → a₁ = a₂) :
    Finite α ∧ Nat.card α ≤ Nat.card β * Nat.card κ := by
  classical
  let f : α → β × κ := fun a =>
    (proj a, diff a (Classical.choose (⟨a, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a)))
  have hf : Function.Injective f := by
    intro a₁ a₂ h
    have hp : proj a₁ = proj a₂ := congrArg Prod.«fst» h
    have hd : diff a₁ (Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)) =
        diff a₂ (Classical.choose (⟨a₂, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₂)) :=
      congrArg Prod.snd h
    have hch : Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁) =
        Classical.choose (⟨a₂, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₂) := by
      congr 1; ext a₀; rw [hp]
    rw [← hch] at hd
    set a₀ := Classical.choose (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)
    have ha₀ : proj a₀ = proj a₁ := Classical.choose_spec (⟨a₁, rfl⟩ : ∃ a₀ : α, proj a₀ = proj a₁)
    exact hdiff_inj a₀ a₁ a₂ ha₀.symm (hp.symm.trans ha₀.symm) hd
  refine ⟨Finite.«of_injective» f hf, ?_⟩
  calc Nat.card α ≤ Nat.card (β × κ) := Nat.card_le_card_of_injective f hf
    _ = Nat.card β * Nat.card κ := Nat.card_prod β κ

private lemma dyadic_torsion_finite {K : Type*} [AddCommGroup K]
    (hfin2 : Finite {z : K // (2 : ℕ) • z = 0}) :
    ∀ n : ℕ, Finite {z : K // (2 ^ n : ℕ) • z = 0} := by
  intro n
  induction n with
  | zero =>
    have : Unique {z : K // (2 ^ 0 : ℕ) • z = 0} :=
      { default := ⟨0, by simp⟩
        uniq := fun ⟨z, hz⟩ => by
          apply Subtype.ext
          simpa using hz }
    exact inferInstance
  | succ n ih =>
    classical
    have : Finite {z : K // (2 ^ n : ℕ) • z = 0} := ih
    have : Finite {z : K // (2 : ℕ) • z = 0} := hfin2
    let proj : {z : K // (2 ^ (n + 1) : ℕ) • z = 0} → {z : K // (2 ^ n : ℕ) • z = 0} :=
      fun z => ⟨(2 : ℕ) • z.1, by
        rw [← mul_nsmul', ← pow_succ]
        exact z.2⟩
    let diff : {z : K // (2 ^ (n + 1) : ℕ) • z = 0} →
        {z : K // (2 ^ (n + 1) : ℕ) • z = 0} → {z : K // (2 : ℕ) • z = 0} :=
      fun z₁ z₂ =>
        if h : proj z₁ = proj z₂ then
          ⟨z₁.1 - z₂.1, by
            have h2 : (2 : ℕ) • z₁.1 = (2 : ℕ) • z₂.1 := congrArg Subtype.val h
            rw [smul_sub, h2, sub_self]⟩
        else
          ⟨0, by simp⟩
    exact (card_fiber_le_mul proj diff (by
      intro a₀ a₁ a₂ h₁ h₂ hd
      simp only [diff, h₁, h₂, ↓reduceDIte] at hd
      have hv : a₁.1 - a₀.1 = a₂.1 - a₀.1 := congrArg Subtype.val hd
      exact Subtype.ext (sub_left_inj.«mp» hv))).1

private lemma torsion_plateau_stable {K : Type*} [AddCommGroup K] {N : ℕ}
    (hN : ∀ x : K, (2 ^ (N + 1) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0) :
    ∀ (k : ℕ) (x : K), (2 ^ (N + k) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa using hx
  | succ k ih =>
    intro x hx
    have hy : (2 ^ (N + k) : ℕ) • ((2 : ℕ) • x) = 0 := by
      rw [← mul_nsmul', ← pow_succ]
      exact hx
    have h2x : (2 ^ N : ℕ) • ((2 : ℕ) • x) = 0 := ih ((2 : ℕ) • x) hy
    have hN1 : (2 ^ (N + 1) : ℕ) • x = 0 := by
      rw [pow_succ, mul_nsmul']
      exact h2x
    exact hN x hN1

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Finiteness of the 2-torsion of the Tate-Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- Existence of an adjacent-level dyadic torsion plateau in the Tate-Shafarevich group. -/
def H2 : Prop :=
  ∀ (E : Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, ∀ x : E.tateShafarevich,
      (2 ^ (N + 1) : ℕ) • x = 0 → (2 ^ N : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1.H2 := by
  intro hfin2 hplat E hE
  obtain ⟨N, hN⟩ := hplat E
  have hfinN : Finite {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} :=
    dyadic_torsion_finite (hfin2 E) N
  have : Finite {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} := hfinN
  let M : ℕ := Nat.card {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0}
  let f : {x : E.tateShafarevich // (2 ^ (N + M) : ℕ) • x = 0} →
      {x : E.tateShafarevich // (2 ^ N : ℕ) • x = 0} :=
    fun x => ⟨x.1, torsion_plateau_stable hN M x.1 x.2⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (congrArg Subtype.val hxy)
  refine ⟨N + M, Finite.«of_injective» f hf, ?_⟩
  have hcard : Nat.card {x : E.tateShafarevich // (2 ^ (N + M) : ℕ) • x = 0} ≤ M :=
    Nat.card_le_card_of_injective f hf
  have hlt : M < 2 ^ M := lt_two_pow_self M
  have hpow : 2 ^ M ≤ 2 ^ (N + M) := Nat.pow_le_pow_right (by decide) (Nat.«le_add_left» M N)
  exact lt_of_le_of_lt hcard (lt_of_lt_of_le hlt hpow)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R3_H2_R1_H2_R1
