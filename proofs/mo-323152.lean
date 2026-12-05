import OMAStatements.S_mo_323152
import Mathlib
open OMA.S_mo_323152
namespace Proof323152
lemma closed_add {u v : C5} (hu : closed u) (hv : closed v) : closed (u+v) := by
  intro x a b c d e
  have h1 := hu x a b c d e
  have h2 := hv x a b c d e
  simp only [Pi.add_apply]
  linear_combination h1 + h2
lemma closed_mul {f : C5} (hf : closed f) (n : ℕ) : closed (n • f) := by
  induction n with
  | zero => simp [closed]
  | succ n ih =>
    rw [succ_nsmul]
    exact closed_add ih hf
lemma boundary {f : C5} (hf : closed f) :
    delta (fun a b c d => ∑ x : G, f x a b c d) = 8 • f := by
  funext a b c d e
  have h := congrArg (fun k : G → A => ∑ x, k x) (funext (fun x => hf x a b c d e))
  have shift : (∑ x : G, f (x+a) b c d e) = ∑ x : G, f x b c d e := by
    exact Equiv.sum_comp (Equiv.addRight a) (fun x => f x b c d e)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_const_zero, Finset.card_univ, ZMod.card] at h
  rw [shift] at h
  change (∑ x : G, f x b c d e) - (∑ x : G, f x (a+b) c d e) +
    (∑ x : G, f x a (b+c) d e) - (∑ x : G, f x a b (c+d) e) +
    (∑ x : G, f x a b c (d+e)) - (∑ x : G, f x a b c d) = 8 • f a b c d e
  linear_combination -h
end Proof323152

theorem OMA.solution : type_of% @OMA.S_mo_323152.main := by
  intro X hX
  rintro ⟨f, E, hf, hadd, hdelta, heval⟩
  obtain ⟨g, hg⟩ := hX 1
  have he (n : ℕ) : E g (n • f) = n • E g f := by
    induction n with
    | zero =>
      have hz := hdelta g 0
      have hd : OMA.S_mo_323152.delta (0 : C4) = (0 : C5) := by
        funext a b c d e
        simp [OMA.S_mo_323152.delta]
      rw [hd] at hz
      simpa only [zero_nsmul] using hz
    | succ n ih =>
      rw [succ_nsmul, hadd g _ _ (Proof323152.closed_mul hf n) hf, ih, succ_nsmul]
  have hz := hdelta g (fun a b c d => ∑ x : G, f x a b c d)
  rw [Proof323152.boundary hf, he, heval, hg] at hz
  norm_num at hz
  exact (by decide : (8 : A) ≠ 0) hz
