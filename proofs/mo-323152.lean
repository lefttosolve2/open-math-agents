import OMAStatements.S_mo_323152
import Mathlib
open OMA.S_mo_323152
private theorem cls (n : ℕ) {f : C5} (hf : closed f) : closed (n • f) := by
 intro x a b c d e
 have H := congrArg (fun t : A => (n : A) * t) (hf x a b c d e)
 simpa [Pi.smul_apply, nsmul_eq_mul, mul_add, mul_sub] using H
private theorem transfer {f : C5} (hf : closed f) : 8 • f = delta (fun a b c d => ∑ x : G, f x a b c d) := by
 funext a b c d e
 have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hf x a b c d e)
 have shift : (∑ x : G, f (x+a) b c d e) = ∑ x : G, f x b c d e := Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
 simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, shift, Finset.sum_const, Finset.card_univ, ZMod.card, smul_zero] at H
 change 8 • f a b c d e = _
 unfold delta
 simp only [nsmul_eq_mul] at H ⊢
 linear_combination H

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
 intro X hX ⟨f,E,hf,ha,hz,he⟩
 obtain ⟨g,hg⟩ := hX 1
 have dz : delta (0 : C4) = 0 := by funext a b c d e; simp [delta]
 have mult (n : ℕ) : E g (n • f) = n • E g f := by
  induction n with
  | zero => simpa [dz] using hz g (0 : C4)
  | succ n ih => rw [succ_nsmul, ha _ _ _ (cls n hf) hf, ih, succ_nsmul]
 have H := mult 8
 rw [transfer hf, hz, he, hg] at H
 revert H
 decide
