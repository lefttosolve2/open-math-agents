import OMAStatements.S_mo_195905
import Mathlib
open OMA.S_mo_195905
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195905.main) := by
  intro h
  let p : Fin 5 → ℝ × ℝ := fun i => ((i.val : ℝ), 0)
  have hp : Function.Injective p := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg Prod.fst hij
    change (i.val : ℝ) = (j.val : ℝ) at hh
    exact_mod_cast hh
  obtain ⟨z,w,hs,-⟩ := h 5 p (by decide) hp
  let A : AffineSubspace ℝ (Fin 4 → ℝ) := {
    carrier := {v | v 1 = 0}
    smul_vsub_vadd_mem' := by
      intro c a b d ha hb hd
      change c * (a 1 - b 1) + d 1 = 0
      change a 1 = 0 at ha
      change b 1 = 0 at hb
      change d 1 = 0 at hd
      simp [ha,hb,hd] }
  have hle : affineSpan ℝ (Set.range fun i => lift (p i) (z i) (w i)) ≤ A := by
    apply affineSpan_le.mpr
    rintro _ ⟨i,rfl⟩
    change lift (p i) (z i) (w i) 1 = 0
    rfl
  rw [hs] at hle
  have hm := hle (show (fun _ : Fin 4 => (1:ℝ)) ∈ (⊤ : AffineSubspace ℝ (Fin 4 → ℝ)) from trivial)
  change (1:ℝ) = 0 at hm
  exact one_ne_zero hm