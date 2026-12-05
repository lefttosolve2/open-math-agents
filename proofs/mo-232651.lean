import OMAStatements.S_mo_232651
import Mathlib

/-!
Counterexample with A = PUnit, B = C = ℚ, D = ℚ × ℚ. G is zero, H has d z = (0, z), b = 0 and
r x u = (0, x * u.1); F has f = 0 and g u = (u, 0); w = 1. The hypothesis QI holds, but the
twisted differential of H kills 1 while no element of PUnit maps to 1.
-/

open OMA.S_mo_232651 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232651.main) := by
  intro h
  obtain ⟨G, hGd, hGr⟩ : ∃ G : Two PUnit ℚ, G.d = 0 ∧ G.r = 0 :=
    ⟨{ d := 0, b := 0, r := 0, alt := fun _ => rfl, jac := fun _ _ _ => Subsingleton.elim _ _,
       rep := fun _ _ _ => by simp, der := fun _ _ => by simp }, rfl, rfl⟩
  obtain ⟨H, hHd, hHb, hHr⟩ : ∃ H : Two ℚ (ℚ × ℚ), (∀ z, H.d z = ((0 : ℚ), z)) ∧ H.b = 0 ∧
      (∀ x u, H.r x u = ((0 : ℚ), x * u.1)) :=
    ⟨{ d := LinearMap.inr ℚ ℚ ℚ, b := 0,
       r := LinearMap.smulRight LinearMap.id ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)),
       alt := fun _ => rfl, jac := fun _ _ _ => by simp, rep := fun _ _ _ => by simp,
       der := fun _ _ => by simp }, fun _ => rfl, rfl, fun _ _ => by simp⟩
  obtain ⟨F, hFf, hFg⟩ : ∃ F : Strict G H, F.f = 0 ∧ (∀ u, F.g u = (u, (0 : ℚ))) :=
    ⟨{ f := 0, g := LinearMap.inl ℚ ℚ ℚ, chain := fun _ => by rw [hGd, hHd]; simp,
       br := fun _ _ => by rw [hHb]; simp, act := fun _ _ => by rw [hGr, hHr]; simp },
      rfl, fun _ => rfl⟩
  have hQI : QI G.d H.d F.f F.g := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun z hz => ⟨PUnit.unit, ?_, ?_⟩,
      fun u hu => ⟨PUnit.unit, ?_⟩, fun v => ⟨v.1, v.2, ?_⟩⟩
    · rw [hGd]
      exact LinearMap.zero_apply _
    · rw [hHd] at hz
      have hz0 : z = 0 := congrArg Prod.snd hz
      rw [hFf, hz0]
      exact LinearMap.zero_apply _
    · obtain ⟨z, hz⟩ := hu
      rw [hHd, hFg] at hz
      have h1 : (0 : ℚ) = u := congrArg Prod.fst hz
      rw [hGd, ← h1]
      exact LinearMap.zero_apply _
    · rw [hFg, hHd]
      simp
  obtain ⟨x, -, hx⟩ := (h PUnit ℚ ℚ (ℚ × ℚ) G H F 1 hQI).2.1 1 (by
    rw [tw, LinearMap.sub_apply, LinearMap.flip_apply, hHd, hHr, hFg]
    simp)
  rw [hFf, LinearMap.zero_apply] at hx
  exact zero_ne_one hx
