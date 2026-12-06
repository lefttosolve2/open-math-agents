import OMAStatements.S_mo_315932
import Mathlib
open OMA.S_mo_315932

theorem OMA.solution : type_of% @OMA.S_mo_315932.main := by
  have h (x v : Jet) : fderiv ℝ (fun y => contact y v) x = -(v.1 • dp) := by
    rw [show (fun y => contact y v) = fun y => v.2.1 - (v.1 • dp) y by ext; simp [contact, du, dx, dp, mul_comm]]
    exact ((hasFDerivAt_const _ x).sub (v.1 • dp).hasFDerivAt).fderiv.trans (zero_sub _)
  refine ⟨⟨collapse.contDiff, fun _ => rfl, fun x => ⟨(0, 1, 0), (1, 0, 0), (0, 0, 1), ?_⟩, ?_, fun x => ?_⟩, @fun U W _ _ _ _ T F G _ _ hmap hdim => ?_⟩
  · simp only [contactVolume, exterior, h]; norm_num [contact, du, dx, dp]
  · have : deriv lagrangian = id := by ext; show deriv (fun p : ℝ => p ^ 2 / 2) _ = _; simp
    simp [this]
  · ext <;> simp [contact, collapse, du, dx]
  let f : F →ₗ[ℝ] G := (T.dualMap.comp F.subtype).codRestrict G fun w => hmap ▸ Submodule.mem_map_of_mem w.2
  have hs : Function.Surjective f := by rintro ⟨g, hg⟩; rw [← hmap] at hg; obtain ⟨w, hw, rfl⟩ := hg; exact ⟨⟨w, hw⟩, rfl⟩
  exact ⟨.ofBijective f ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := F) (V₂ := G) hdim).2 hs, hs⟩, fun _ => rfl⟩
