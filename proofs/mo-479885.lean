import OMAStatements.S_mo_479885
import Mathlib


namespace OMA.X_mo_479885
open OMA.S_mo_479885

lemma lift_map {X H : Type*} [Group H] (f : X ⊕ Unit → H) (r : FreeGroup X) :
    FreeGroup.lift f (FreeGroup.map Sum.inl r) = FreeGroup.lift (f ∘ Sum.inl) r := by
  have : (FreeGroup.lift f).comp (FreeGroup.map Sum.inl) = FreeGroup.lift (f ∘ Sum.inl) :=
    FreeGroup.ext_hom _ _ (fun a => by simp)
  exact DFunLike.congr_fun this r

lemma rel_ok {X H : Type*} [Group H] (R : Finset (FreeGroup X)) (f : X ⊕ Unit → H)
    (hf : ∀ r ∈ (R : Set (FreeGroup X)), FreeGroup.lift (f ∘ Sum.inl) r = 1) :
    ∀ r ∈ extendedRelators R, FreeGroup.lift f r = 1 := by
  intro r hr
  rcases hr with ⟨r0, hr0, rfl⟩ | ⟨r0, hr0, rfl⟩
  · rw [lift_map]; exact hf r0 hr0
  · exact absurd hr0 (Set.notMem_empty _)

/-- the map from `G` to `G * Z` -/
noncomputable def iota {X : Type*} (R : Finset (FreeGroup X)) :
    PresentedGroup (R : Set (FreeGroup X)) →* PresentedGroup (extendedRelators R) :=
  PresentedGroup.toGroup (f := fun x => PresentedGroup.of (Sum.inl x)) (rels := (R : Set (FreeGroup X)))
    (by
      intro r hr
      have : (FreeGroup.lift fun x => (PresentedGroup.of (Sum.inl x) :
          PresentedGroup (extendedRelators R))) =
          (PresentedGroup.mk (extendedRelators R)).comp (FreeGroup.map Sum.inl) :=
        FreeGroup.ext_hom _ _ (fun a => by simp [PresentedGroup.of])
      rw [DFunLike.congr_fun this r]
      exact PresentedGroup.one_of_mem (Or.inl ⟨r, hr, rfl⟩))

lemma lift_of_mk {X H : Type*} [Group H] (R : Finset (FreeGroup X))
    (φ : PresentedGroup (R : Set (FreeGroup X)) →* H) (r : FreeGroup X) :
    FreeGroup.lift (fun x => φ (PresentedGroup.of x)) r = φ (PresentedGroup.mk _ r) := by
  have : FreeGroup.lift (fun x => φ (PresentedGroup.of x)) = φ.comp (PresentedGroup.mk _) :=
    FreeGroup.ext_hom _ _ (fun a => by simp [PresentedGroup.of])
  exact DFunLike.congr_fun this r

theorem sol : ∀ (X : Type*) [Finite X] (R : Finset (FreeGroup X)),
  (∀ a b : PresentedGroup (extendedRelators R), a * b = b * a) ↔
  Subsingleton (PresentedGroup (R : Set (FreeGroup X))) := by
  intro X _ R
  constructor
  · intro hcomm
    classical
    refine ⟨fun g1 g2 => ?_⟩
    suffices h : ∀ g : PresentedGroup (R : Set (FreeGroup X)), g = 1 by rw [h g1, h g2]
    intro g
    let Gp := PresentedGroup (R : Set (FreeGroup X))
    let φ : Gp →* Equiv.Perm (Option Gp) := MulAction.toPermHom Gp (Option Gp)
    let h : Equiv.Perm (Option Gp) := Equiv.swap none (some 1)
    let f : X ⊕ Unit → Equiv.Perm (Option Gp) := fun s => Sum.elim (fun x => φ (PresentedGroup.of x)) (fun _ => h) s
    have hf : ∀ r ∈ (R : Set (FreeGroup X)), FreeGroup.lift (f ∘ Sum.inl) r = 1 := by
      intro r hr
      have e : f ∘ Sum.inl = fun x => φ (PresentedGroup.of x) := rfl
      rw [e, lift_of_mk R φ r, PresentedGroup.one_of_mem hr, map_one]
    let ψ := PresentedGroup.toGroup (rel_ok R f hf)
    have hψι : ψ.comp (iota R) = φ := PresentedGroup.ext (fun x => by
      simp [ψ, iota, f])
    have key := congrArg ψ (hcomm (iota R g) (PresentedGroup.of (Sum.inr ())))
    rw [map_mul, map_mul, ← MonoidHom.comp_apply ψ (iota R), hψι] at key
    have hψt : ψ (PresentedGroup.of (Sum.inr ())) = h := by simp [ψ, f]
    rw [hψt] at key
    have := congrArg (fun e : Equiv.Perm (Option Gp) => e none) key
    have e1 : φ g (some 1) = some (g * 1) := rfl
    have e2 : φ g none = none := rfl
    have e3 : h none = some 1 := Equiv.swap_apply_left _ _
    simp only [Equiv.Perm.mul_apply] at this
    rw [e3, e1, e2, e3, mul_one] at this
    exact Option.some_injective _ this
  · intro hsub
    let Gp := PresentedGroup (R : Set (FreeGroup X))
    let G' := PresentedGroup (extendedRelators R)
    let f : X ⊕ Unit → Multiplicative ℤ := fun s => Sum.elim (fun _ => 1) (fun _ => Multiplicative.ofAdd 1) s
    have hf : ∀ r ∈ (R : Set (FreeGroup X)), FreeGroup.lift (f ∘ Sum.inl) r = 1 := by
      intro r _
      have e : f ∘ Sum.inl = fun _ => 1 := rfl
      rw [e]
      have : FreeGroup.lift (fun _ : X => (1 : Multiplicative ℤ)) = 1 :=
        FreeGroup.ext_hom _ _ (fun a => by simp)
      rw [this]; rfl
    let ψ : G' →* Multiplicative ℤ := PresentedGroup.toGroup (rel_ok R f hf)
    let θ : Multiplicative ℤ →* G' := zpowersHom G' (PresentedGroup.of (Sum.inr ()))
    have hθψ : θ.comp ψ = MonoidHom.id G' := PresentedGroup.ext (fun s => by
      rcases s with x | u
      · have h1 : (PresentedGroup.of (Sum.inl x) : G') = iota R (PresentedGroup.of x) := by
          simp [iota]
        have h2 : (PresentedGroup.of x : Gp) = 1 := Subsingleton.elim _ _
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, h1, h2, map_one, map_one, map_one]
      · cases u
        simp [ψ, θ, f]
        rfl)
    intro a b
    have ha : θ (ψ a) = a := DFunLike.congr_fun hθψ a
    have hb : θ (ψ b) = b := DFunLike.congr_fun hθψ b
    calc a * b = θ (ψ a) * θ (ψ b) := by rw [ha, hb]
      _ = θ (ψ b * ψ a) := by rw [← map_mul, mul_comm]
      _ = b * a := by rw [map_mul, ha, hb]

end OMA.X_mo_479885

theorem OMA.solution : type_of% @OMA.S_mo_479885.main := OMA.X_mo_479885.sol
