import OMAStatements.S_mo_322350
import Mathlib

/-!
The statement is false. Take the trivial group `G = Unit`, `K = ⊤`, `V = ℂ` and the trivial
representation. The projective line of `ℂ` is a single point, so the bundle condition holds,
but the trivial action on `ℂ` is not transitive (it never sends `0` to `1`).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  have hT := (h Unit ℂ (⊤ : Subgroup Unit) 1).1 (fun a b L M => ⟨1, 1, Subsingleton.elim _ _, by
    induction M using Projectivization.ind with
    | h v hv =>
      induction L using Projectivization.ind with
      | h w hw =>
        rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
        refine ⟨v / w, ?_⟩
        show (v / w) • w = v
        rw [smul_eq_mul, div_mul_cancel₀ v hw]⟩)
  obtain ⟨k, hk⟩ := hT 0 1
  rw [map_zero] at hk
  exact zero_ne_one hk
