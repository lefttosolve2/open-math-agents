import OMAStatements.S_arxiv_2610_20182
import Mathlib

open OMA.S_arxiv_2610_20182

namespace OMA.P_arxiv_2610_20182

theorem e_eq (m : ℕ) [NeZero m] (t : ZMod m) : e m t = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem e_add (m : ℕ) [NeZero m] (s t : ZMod m) : e m (s + t) = e m s * e m t := by
  simp only [e_eq]
  exact AddChar.map_add_eq_mul _ _ _

theorem e_natCast (m : ℕ) [NeZero m] (k : ℕ) :
    e m (k : ZMod m) = Complex.exp (2 * Real.pi * Complex.I * k / m) := by
  rw [e_eq, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]

theorem e_reduce (n₁ q : ℕ) [NeZero n₁] [NeZero q] (y : ZMod (n₁ * q)) (x : ZMod q) :
    e q (ZMod.castHom (Dvd.intro_left n₁ rfl) (ZMod q) y * x) =
      e (n₁ * q) (y * ((n₁ : ZMod (n₁ * q)) * ((x.val : ℕ) : ZMod (n₁ * q)))) := by
  have h1 : ZMod.castHom (Dvd.intro_left n₁ rfl) (ZMod q) y * x =
      ((y.val * x.val : ℕ) : ZMod q) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, Nat.cast_mul, ZMod.natCast_zmod_val x]
  have h2 : y * ((n₁ : ZMod (n₁ * q)) * ((x.val : ℕ) : ZMod (n₁ * q))) =
      ((y.val * (n₁ * x.val) : ℕ) : ZMod (n₁ * q)) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [h1, h2, e_natCast, e_natCast]
  congr 1
  have hn : (n₁ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n₁
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp

end OMA.P_arxiv_2610_20182

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20182.main := by
  intro n₁ q _ _ h d n₂
  unfold charSum kl
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [OMA.P_arxiv_2610_20182.e_add q, OMA.P_arxiv_2610_20182.e_reduce n₁ q, ← mul_assoc,
    ← OMA.P_arxiv_2610_20182.e_add]
  congr 2
  ring
