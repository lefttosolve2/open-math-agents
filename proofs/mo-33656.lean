import OMAStatements.S_mo_33656
import Mathlib

namespace Mo33656

structure JJ (C : Type) where
  g : C → Set C

def JJ.pre (C : Type) : Preorder (JJ C) where
  le a b := Set.range a.g ⊆ Set.range b.g
  le_refl a := subset_rfl
  le_trans a b c h1 h2 := Set.Subset.trans h1 h2

abbrev XX {C : Type} (j : JJ C) : Type := Option {u : Set C // u ∉ Set.range j.g}

def trXX {C : Type} {j₁ j₂ : JJ C} (h : Set.range j₁.g ⊆ Set.range j₂.g) : XX j₂ → XX j₁ :=
  Option.map (fun u => ⟨u.1, fun hu => u.2 (h hu)⟩)

def join {D : Type} (a b : JJ (ℕ × D)) : JJ (ℕ × D) :=
  ⟨fun c => if c.1 % 2 = 0 then a.g (c.1 / 2, c.2) else b.g (c.1 / 2, c.2)⟩

theorem le_join_left {D : Type} (a b : JJ (ℕ × D)) :
    Set.range a.g ⊆ Set.range (join a b).g := by
  rintro _ ⟨⟨n, s⟩, rfl⟩
  refine ⟨(2 * n, s), ?_⟩
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  show (if (2 * n) % 2 = 0 then a.g ((2 * n) / 2, s) else b.g ((2 * n) / 2, s)) = a.g (n, s)
  rw [if_pos h1, h2]

theorem le_join_right {D : Type} (a b : JJ (ℕ × D)) :
    Set.range b.g ⊆ Set.range (join a b).g := by
  rintro _ ⟨⟨n, s⟩, rfl⟩
  refine ⟨(2 * n + 1, s), ?_⟩
  have h1 : ¬ (2 * n + 1) % 2 = 0 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  show (if (2 * n + 1) % 2 = 0 then a.g ((2 * n + 1) / 2, s) else b.g ((2 * n + 1) / 2, s))
    = b.g (n, s)
  rw [if_neg h1, h2]

def kk {I : Type} {G : I → Type} {i₀ : I} {j₀ : JJ (ℕ × (Σ i, G i))}
    (f₀ : G i₀ → XX j₀) (z : G i₀) : Set (ℕ × (Σ i, G i)) :=
  match f₀ z with
  | some u => u.1
  | none => ∅

def esc {I : Type} {G : I → Type} {i₀ : I} {j₀ : JJ (ℕ × (Σ i, G i))}
    (f₀ : G i₀ → XX j₀) : JJ (ℕ × (Σ i, G i)) :=
  ⟨fun c => if c.1 = 0 then Function.extend (Sigma.mk i₀) (kk f₀) (fun _ => ∅) c.2
    else j₀.g (c.1 - 1, c.2)⟩

theorem le_esc {I : Type} {G : I → Type} {i₀ : I} {j₀ : JJ (ℕ × (Σ i, G i))}
    (f₀ : G i₀ → XX j₀) : Set.range j₀.g ⊆ Set.range (esc f₀).g := by
  rintro _ ⟨⟨n, s⟩, rfl⟩
  refine ⟨(n + 1, s), ?_⟩
  show (if n + 1 = 0 then Function.extend (Sigma.mk i₀) (kk f₀) (fun _ => ∅) s
    else j₀.g (n + 1 - 1, s)) = j₀.g (n, s)
  rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]

theorem esc_mem {I : Type} {G : I → Type} {i₀ : I} {j₀ : JJ (ℕ × (Σ i, G i))}
    (f₀ : G i₀ → XX j₀) (z : G i₀) (u : {u : Set (ℕ × (Σ i, G i)) // u ∉ Set.range j₀.g})
    (hz : f₀ z = some u) : u.1 ∈ Set.range (esc f₀).g := by
  refine ⟨(0, ⟨i₀, z⟩), ?_⟩
  show (if (0 : ℕ) = 0 then Function.extend (Sigma.mk i₀) (kk f₀) (fun _ => ∅) ⟨i₀, z⟩
    else j₀.g (0 - 1, ⟨i₀, z⟩)) = u.1
  rw [if_pos rfl, sigma_mk_injective.extend_apply]
  unfold kk
  rw [hz]

end Mo33656

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  rintro ⟨I, _, _, _, G, ptG, trG, _, _, _, huniv⟩
  obtain ⟨idx, f, hf1, hf2, j₀, hj₀⟩ := huniv (Mo33656.JJ (ℕ × (Σ i, G i))) (Mo33656.JJ.pre _)
    ⟨⟨fun _ => ∅⟩⟩
    (fun a b => ⟨Mo33656.join a b, Mo33656.le_join_left a b, Mo33656.le_join_right a b⟩)
    (fun j => Mo33656.XX j) (fun j => none) (fun {j₁ j₂} h => Mo33656.trXX h)
    (by
      intro j x
      cases x <;> rfl)
    (by
      intro j₁ j₂ j₃ h₁ h₂ x
      cases x <;> rfl)
    (by
      intro j₁ j₂ h
      rfl)
    (by
      refine ⟨⟨fun _ => ∅⟩, fun j' h => ?_⟩
      have hns : ¬ Function.Surjective j'.g := Function.cantor_surjective j'.g
      have hex : ∃ u, u ∉ Set.range j'.g := by
        by_contra hcon
        push_neg at hcon
        exact hns (fun u => hcon u)
      obtain ⟨u, hu⟩ := hex
      refine ⟨some ⟨u, hu⟩, ?_⟩
      intro hcon
      exact Option.some_ne_none _ hcon)
  obtain ⟨i, h₁, h₂, hz⟩ := @hf2 j₀ (Mo33656.esc (f j₀)) (Mo33656.le_esc (f j₀))
  obtain ⟨z, hzne⟩ := hj₀ i h₁
  apply hzne
  have key := hz z
  cases hfz : f j₀ (trG h₁ z) with
  | none => rfl
  | some u =>
    exfalso
    have hmem := Mo33656.esc_mem (f j₀) (trG h₁ z) u hfz
    rw [hfz] at key
    cases hx : f (Mo33656.esc (f j₀)) (trG h₂ z) with
    | none =>
      rw [hx] at key
      exact Option.some_ne_none u key.symm
    | some v =>
      rw [hx] at key
      have hv : v.1 = u.1 := congrArg Subtype.val (Option.some.inj key)
      exact v.2 (hv ▸ hmem)
