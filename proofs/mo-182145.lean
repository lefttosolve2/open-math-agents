import OMAStatements.S_mo_182145
import Mathlib

open OMA.S_mo_182145

theorem OMA.solution : type_of% @OMA.S_mo_182145.main := by
  constructor
  · intro k _
    exact ⟨zpowersHom kˣ, fun _ _ => rfl⟩
  · let P := MvPolynomial (Set ℂ) ℚ
    let K := FractionRing P
    refine ⟨K, inferInstance, Kˣ, inferInstance, ⟨MonoidHom.id _, fun _ _ e => e⟩, ?_⟩
    intro χ hχ
    have hi : Function.Injective (algebraMap P K) := IsFractionRing.injective P K
    let u (s : Set ℂ) : Kˣ := Units.mk0
      (algebraMap P K (MvPolynomial.X s)) ((map_ne_zero_iff _ hi).2 (MvPolynomial.X_ne_zero s))
    have hu : Function.Injective u := by
      intro a b e
      have h := congrArg (fun v : Kˣ => (v : K)) e
      exact MvPolynomial.X_injective (hi h)
    exact Function.cantor_injective (fun s : Set ℂ => (χ (u s) : ℂ))
      (Units.val_injective.comp (hχ.comp hu))
