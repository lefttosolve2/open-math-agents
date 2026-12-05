import OMAStatements.S_mo_323152
import Mathlib

/-!
Group cohomology of `ZMod 8` is killed by `8`: summing the cocycle identity over the first
variable shows that `8 * f` is the coboundary of `h a b c d = ∑ x, f x a b c d`. Hence
`8 * E g f = 0`, while choosing `g` with `X g = 1` gives `8 * E g f = 8 ≠ 0` in `ZMod 16`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
  intro X hX
  rintro ⟨f, E, hf, hadd, hdel, hval⟩
  have hcl : ∀ u v : OMA.S_mo_323152.C5, OMA.S_mo_323152.closed u →
      OMA.S_mo_323152.closed v → OMA.S_mo_323152.closed (u + v) := by
    intro u v hu hv x a b c d e
    simp only [Pi.add_apply]
    linear_combination hu x a b c d e + hv x a b c d e
  have c2 := hcl f f hf hf
  have c4 := hcl _ _ c2 c2
  have hF : f + f + (f + f) + (f + f + (f + f)) =
      OMA.S_mo_323152.delta (fun a b c d => ∑ x : ZMod 8, f x a b c d) := by
    funext a b c d e
    have hs := Finset.sum_eq_zero (s := (Finset.univ : Finset (ZMod 8)))
      (fun x _ => hf x a b c d e)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
    have hre : ∑ x : ZMod 8, f (x + a) b c d e = ∑ x : ZMod 8, f x b c d e :=
      Equiv.sum_comp (Equiv.addRight a) (fun x => f x b c d e)
    simp only [OMA.S_mo_323152.delta, Pi.add_apply]
    linear_combination hs + hre
  obtain ⟨g, hg⟩ := hX 1
  have hE : E g (f + f + (f + f) + (f + f + (f + f))) = 8 * E g f := by
    rw [hadd g _ _ c4 c4, hadd g _ _ c2 c2, hadd g _ _ hf hf]
    ring
  have h8 : E g (f + f + (f + f) + (f + f + (f + f))) = 0 := by
    rw [hF]
    exact hdel g _
  have key : (8 : ZMod 16) * ((X g).cast) = 0 := by
    rw [← hval g, ← hE, h8]
  rw [hg] at key
  exact absurd key (by decide)
