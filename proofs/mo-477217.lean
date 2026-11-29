import OMAStatements.S_mo_477217
import Mathlib

open OMA.S_mo_477217

/-!
Counterexample: `C = ModuleCat (ℕ → ℚ)` and `F = restrictScalars σ`, where `σ` is the left shift
`(σ x) n = x (n + 1)`. Since `σ` is surjective, `F` is full; it is faithful by Mathlib. It is not
essentially surjective: if `F.obj N ≅ ℕ → ℚ`, then `e₀ = Pi.single 0 1` acts as `σ e₀ = 0` on
`F.obj N`, hence as zero on `ℕ → ℚ`, so `e₀ = e₀ • 1 = 0`, a contradiction.
This is the same idea as the comment by R. van Dobben de Bruyn (reindexing along an injective,
non-surjective map of index sets).
-/

open CategoryTheory

namespace OMA.P_mo_477217

/-- The left shift ring endomorphism of `ℕ → ℚ`. -/
noncomputable def shift : (ℕ → ℚ) →+* (ℕ → ℚ) :=
  RingHom.pi (fun n => Pi.evalRingHom (fun _ => ℚ) (n + 1))

lemma shift_apply (x : ℕ → ℚ) (n : ℕ) : shift x n = x (n + 1) := rfl

lemma shift_surjective : Function.Surjective shift := by
  intro y
  refine ⟨fun n => Nat.casesOn n 0 y, ?_⟩
  funext n
  rfl

lemma shift_single : shift (Pi.single 0 1) = 0 := by
  funext n
  simp [shift_apply]

lemma full_restrictScalars_of_surjective {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) : (ModuleCat.restrictScalars.{0} f).Full where
  map_surjective {M N} g := by
    refine ⟨ModuleCat.ofHom
      { toFun := fun m => g m
        map_add' := fun a b => g.hom.map_add a b
        map_smul' := fun s m => by
          obtain ⟨r, rfl⟩ := hf s
          exact g.hom.map_smul r m }, ?_⟩
    rfl

end OMA.P_mo_477217

open OMA.P_mo_477217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477217.main) := by
  intro h
  have := full_restrictScalars_of_surjective shift shift_surjective
  have hE := h (ModuleCat.{0} (ℕ → ℚ)) (ModuleCat.restrictScalars.{0} shift)
  let e := (ModuleCat.restrictScalars.{0} shift).objObjPreimageIso
    (ModuleCat.of (ℕ → ℚ) (ℕ → ℚ))
  set e0 : ℕ → ℚ := Pi.single 0 1
  have h1 : e.hom (e.inv 1) = 1 := by
    rw [← ModuleCat.comp_apply, e.inv_hom_id]; rfl
  have h2 : e0 • e.inv 1 = 0 := by
    rw [ModuleCat.restrictScalars.smul_def, shift_single, zero_smul]
    rfl
  have h3 : e.hom (e0 • e.inv 1) = e0 • e.hom (e.inv 1) := e.hom.hom.map_smul e0 _
  rw [h2, h1, map_zero] at h3
  have h4 : (0 : ℕ → ℚ) 0 = (e0 • (1 : ℕ → ℚ)) 0 := congrFun h3 0
  simp [e0] at h4
