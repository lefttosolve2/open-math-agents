import OMAStatements.S_mo_130950

/-!
Disproof (the pair-groupoid example from Mikhail Borovoi's answer). Let `X` be five objects with
exactly one arrow between any two, and let `Γ = Sym(X)` act on objects, and trivially on arrows.
If `X` were an action groupoid of some `G`, then for all `x, y` exactly one `g ∈ G` would send
`x` to `y`. Take `g₀` with `g₀ • 0 = 1`; the map `t = (g₀ • ·)` is injective with no fixed point
(a fixed point would force `g₀ = 1`). For `γ` fixing `0` and `1`, `ρ(γ) g₀` also sends `0` to
`1`, so it equals `g₀`, and `γ (g₀ • x) = g₀ • (γ x)`. With `γ = (2 3)` and `γ = (3 4)` this
forces `t 2 = 0 = t 3`, contradicting injectivity.
-/

open CategoryTheory

universe u

/-- Five objects. -/
structure PF5X : Type u where
  i : Fin 5
deriving DecidableEq

/-- The pair groupoid: exactly one arrow between any two objects. -/
instance PF5X.groupoid : Groupoid.{u} PF5X.{u} where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

lemma pf5_swap (a b i : Fin 5) :
    (Equiv.swap (PF5X.mk.{u} a) (PF5X.mk b)) (PF5X.mk i) = PF5X.mk (Equiv.swap a b i) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [PF5X.mk.injEq]
  split_ifs <;> rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130950.main) := by
  intro h
  obtain ⟨G, hG, a, ρ, e, hρ, -, -, -⟩ := h (Equiv.Perm PF5X) PF5X ⟨⟨0⟩⟩
    (fun _ _ => ⟨PUnit.unit⟩) (fun _ _ _ _ => PUnit.unit) (fun _ _ _ => HEq.rfl)
    (fun _ _ _ _ _ => HEq.rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  letI : Group G := hG
  letI : MulAction G PF5X := a
  have huniq : ∀ (x y : PF5X) (g₁ g₂ : G), g₁ • x = y → g₂ • x = y → g₁ = g₂ := by
    intro x y g₁ g₂ h₁ h₂
    have := (e x y).symm.injective (a₁ := ⟨g₁, h₁⟩) (a₂ := ⟨g₂, h₂⟩) rfl
    exact congrArg Subtype.val this
  obtain ⟨g₀, hg₀⟩ := e ⟨0⟩ ⟨1⟩ PUnit.unit
  have hcomm : ∀ γ : Equiv.Perm PF5X, γ ⟨0⟩ = ⟨0⟩ → γ ⟨1⟩ = ⟨1⟩ →
      ∀ x, γ (g₀ • x) = g₀ • γ x := by
    intro γ h0 h1 x
    have hr : ρ γ g₀ = g₀ := by
      apply huniq ⟨0⟩ ⟨1⟩ _ _ _ hg₀
      have := hρ γ g₀ ⟨0⟩
      rw [hg₀] at this
      change γ ⟨1⟩ = (ρ γ g₀) • γ ⟨0⟩ at this
      rw [h0, h1] at this
      exact this.symm
    have := hρ γ g₀ x
    rw [hr] at this
    exact this
  let t : Fin 5 → Fin 5 := fun j => (g₀ • (PF5X.mk j)).i
  have ht0 : t 0 = 1 := by simp only [t]; rw [hg₀]
  have htfix : ∀ j, t j ≠ j := by
    intro j hj
    have hfx : g₀ • (PF5X.mk j) = PF5X.mk j := by
      cases hx : g₀ • (PF5X.mk j) with
      | mk k => simp only [t, hx] at hj; rw [hj]
    have h1 : g₀ = 1 := huniq _ _ _ _ hfx (one_smul G _)
    rw [h1, one_smul] at hg₀
    exact absurd (congrArg PF5X.i hg₀) (by decide)
  have htinj : Function.Injective t := by
    intro j k hjk
    have : g₀ • (PF5X.mk j) = g₀ • (PF5X.mk k) := by
      cases hx : g₀ • (PF5X.mk j) with
      | mk p =>
        cases hy : g₀ • (PF5X.mk k) with
        | mk q => simp only [t, hx, hy] at hjk; rw [hjk]
    have := MulAction.injective g₀ this
    exact congrArg PF5X.i this
  have hsw : ∀ (p q : Fin 5), p ≠ 0 → p ≠ 1 → q ≠ 0 → q ≠ 1 →
      ∀ j, t (Equiv.swap p q j) = Equiv.swap p q (t j) := by
    intro p q hp0 hp1 hq0 hq1 j
    have h0 : (Equiv.swap (PF5X.mk p) (PF5X.mk q)) ⟨0⟩ = ⟨0⟩ := by
      rw [pf5_swap, Equiv.swap_apply_of_ne_of_ne hp0.symm hq0.symm]
    have h1 : (Equiv.swap (PF5X.mk p) (PF5X.mk q)) ⟨1⟩ = ⟨1⟩ := by
      rw [pf5_swap, Equiv.swap_apply_of_ne_of_ne hp1.symm hq1.symm]
    have := hcomm _ h0 h1 (PF5X.mk j)
    rw [show (Equiv.swap (PF5X.mk p) (PF5X.mk q)) (PF5X.mk j) = PF5X.mk (Equiv.swap p q j)
      from pf5_swap p q j] at this
    simp only [t]
    rw [← this]
    generalize g₀ • PF5X.mk j = y
    cases y with
    | mk k => rw [pf5_swap]
  have h34 := hsw 3 4 (by decide) (by decide) (by decide) (by decide) 2
  have h23 := hsw 2 3 (by decide) (by decide) (by decide) (by decide) 2
  rw [show Equiv.swap (3 : Fin 5) 4 2 = 2 by decide] at h34
  rw [show Equiv.swap (2 : Fin 5) 3 2 = 3 by decide] at h23
  have h21 : t 2 ≠ 1 := by
    rw [← ht0]; intro h; exact absurd (htinj h) (by decide)
  have ht2 : t 2 = 0 := (show ∀ v : Fin 5, v = Equiv.swap 3 4 v → v ≠ 2 → v ≠ 1 → v = 0 by decide)
    _ h34 (htfix 2) h21
  rw [ht2, show Equiv.swap (2 : Fin 5) 3 0 = 0 by decide, ← ht2] at h23
  exact absurd (htinj h23) (by decide)
