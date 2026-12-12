import OMAReductions.R_oeis_a187757_R1_H2_R1
import Mathlib

/-
Sun's conjecture on sums of indices of twin and cousin primes.
Source: https://oeis.org/A187757
Credit: @thehalvo

We keep the three admissible classes on each side modulo five.
The letter r denotes the class of x, so the class of y is n minus r.
These sets always supply at least one compatible pair of classes.

The first two estimates concern only one prime pair at a time.
For the third, reflect y to n minus y and remove the common residue.
The resulting two sequences have support in a cyclic group of order
floor(n/5) + 1, with no wraparound. Character orthogonality makes the
constant mode on each compatible class equal to the product of its
two counts. The signed error is summed over the classes before taking
a lower bound. All three estimates are hypotheses.
-/

namespace OMA.R_oeis_a187757_R1_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Lower bounds for twin pairs in each admissible class. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → ∀ r ∈ ({0,2,3} : Finset ℕ),
    2 * (n : ℝ) ≤
      (((Ico 1 n).filter (fun x => x % 5 = r ∧ (6*x-1).Prime ∧ (6*x+1).Prime)).card : ℝ)
        * Real.log (n : ℝ) ^ 2

/-- Lower bounds for cousin pairs in each admissible class. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → ∀ s ∈ ({1,2,3} : Finset ℕ),
    2 * (n : ℝ) ≤
      (((Ico 1 n).filter (fun y => y % 5 = s ∧ (6*y+1).Prime ∧ (6*y+5).Prime)).card : ℝ)
        * Real.log (n : ℝ) ^ 2

/-- A lower bound for the combined contribution of the nonconstant
frequencies after splitting into residue classes modulo five. -/
def H3 : Prop :=
  ∀ n : ℕ, 4000 < n →
    let S := ({0,2,3} : Finset ℕ).filter (fun r => (n+5-r)%5 ∈ ({1,2,3} : Finset ℕ))
    let A := fun r => (Ico 1 n).filter (fun x => x % 5 = r ∧ (6*x-1).Prime ∧ (6*x+1).Prime)
    let B := fun r => (Ico 1 n).filter (fun y =>
      y % 5 = (n+5-r)%5 ∧ (6*y+1).Prime ∧ (6*y+5).Prime)
    (-(7 * (S.card : ℝ) * (n : ℝ)^2)) ≤
      2 * Real.log (n : ℝ)^4 * ∑ r ∈ S,
        (∑ χ ∈ (univ : Finset (AddChar (ZMod (n/5+1)) ℂ)).erase 0,
          (∑ x ∈ A r, χ ((x/5 : ℕ) : ZMod (n/5+1))) *
          (∑ y ∈ B r, χ (-(((n-y)/5 : ℕ) : ZMod (n/5+1))))).re

/-- If the supports are disjoint, the other modes cancel the entire
constant contribution. No injectivity is needed on either support. -/
theorem other_modes {m : ℕ} [NeZero m] (A B : Finset ℕ) (a b : ℕ → ZMod m)
    (avoid : ∀ x ∈ A, ∀ y ∈ B, a x ≠ b y) :
    (∑ χ ∈ (univ : Finset (AddChar (ZMod m) ℂ)).erase 0,
      (∑ x ∈ A, χ (a x)) * (∑ y ∈ B, χ (-b y))).re =
        -((A.card : ℝ) * (B.card : ℝ)) := by
  let F (χ : AddChar (ZMod m) ℂ) := (∑ x ∈ A, χ (a x)) * (∑ y ∈ B, χ (-b y))
  have all : ∑ χ, F χ = 0 := by
    simp only [F, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro y hy
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    have ne : a x + -b y ≠ 0 := by simpa only [sub_eq_add_neg] using sub_ne_zero.mpr (avoid x hx y hy)
    simp_rw [← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_ite, if_neg ne]
  have erase := sum_erase_add univ F (mem_univ 0)
  rw [all] at erase
  have hz : F 0 = (A.card : ℂ) * B.card := by simp [F]
  change (∑ χ ∈ univ.erase 0, F χ).re = _
  rw [eq_neg_of_add_eq_zero_left erase, hz]
  simp

theorem compatible (n : ℕ) (hn : 4000 < n) :
    (({0,2,3} : Finset ℕ).filter (fun r => (n+5-r)%5 ∈ ({1,2,3} : Finset ℕ))).Nonempty := by
  by_cases h : n%5 = 0
  · refine ⟨2,mem_filter.mpr ⟨by decide,?_⟩⟩
    simp only [mem_insert,mem_singleton]
    omega
  by_cases h' : n%5 = 4
  · refine ⟨2,mem_filter.mpr ⟨by decide,?_⟩⟩
    simp only [mem_insert,mem_singleton]
    omega
  refine ⟨0,mem_filter.mpr ⟨by decide,?_⟩⟩
  simp only [mem_insert,mem_singleton]
  omega

theorem exact_index {n r x y : ℕ} (hr : r < 5) (hx : x < n) (hy : y < n)
    (rx : x % 5 = r) (ry : y % 5 = (n+5-r)%5)
    (he : ((x/5 : ℕ) : ZMod (n/5+1)) = (((n-y)/5 : ℕ) : ZMod (n/5+1))) :
    x + y = n := by
  have eq := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : x/5 < n/5+1),
    ZMod.val_natCast_of_lt (by omega : (n-y)/5 < n/5+1)] at eq
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a187757_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n _ hn
  let S := ({0,2,3} : Finset ℕ).filter (fun r => (n+5-r)%5 ∈ ({1,2,3} : Finset ℕ))
  let A := fun r => (Ico 1 n).filter (fun x => x % 5 = r ∧ (6*x-1).Prime ∧ (6*x+1).Prime)
  let B := fun r => (Ico 1 n).filter (fun y =>
      y % 5 = (n+5-r)%5 ∧ (6*y+1).Prime ∧ (6*y+5).Prime)
  let a := fun x : ℕ => ((x/5 : ℕ) : ZMod (n/5+1))
  let b := fun y : ℕ => (((n-y)/5 : ℕ) : ZMod (n/5+1))
  let E (r : ℕ) : ℝ := (∑ χ ∈ (univ : Finset (AddChar (ZMod (n/5+1)) ℂ)).erase 0,
      (∑ x ∈ A r, χ (a x)) * (∑ y ∈ B r, χ (-b y))).re
  have lower : -(7 * (S.card : ℝ) * (n : ℝ)^2) ≤
      2 * Real.log (n : ℝ)^4 * ∑ r ∈ S, E r := h₃ n hn
  by_contra no
  have upper : 2 * Real.log (n : ℝ)^4 * ∑ r ∈ S, E r ≤
      ∑ _r ∈ S, -(8 * (n : ℝ)^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    have hr5 : r < 5 := by
      simp only [mem_insert,mem_singleton] at hr₁
      omega
    have avoid : ∀ x ∈ A r, ∀ y ∈ B r, a x ≠ b y := by
      intro x hx y hy eq
      obtain ⟨hxi,rx,px,qx⟩ := mem_filter.mp hx
      obtain ⟨hyi,ry,py,qy⟩ := mem_filter.mp hy
      obtain ⟨lx,ux⟩ := mem_Ico.mp hxi
      obtain ⟨ly,uy⟩ := mem_Ico.mp hyi
      exact no ⟨x,y,lx,ly,exact_index hr5 ux uy rx ry eq,px,qx,py,qy⟩
    have ea : 2 * (n : ℝ) ≤ ((A r).card : ℝ) * Real.log (n : ℝ)^2 := h₁ n hn r hr₁
    have eb : 2 * (n : ℝ) ≤ ((B r).card : ℝ) * Real.log (n : ℝ)^2 := h₂ n hn _ hr₂
    have prod := mul_le_mul ea eb (by positivity) (by positivity)
    have err : E r = -(((A r).card : ℝ) * (B r).card) := other_modes _ _ _ _ avoid
    rw [err]
    linarith only [prod]
  rw [sum_const,nsmul_eq_mul] at upper
  have sp : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (compatible n hn))
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [lower,upper,show 0 < (S.card : ℝ) * (n : ℝ)^2 by positivity]

end OMA.R_oeis_a187757_R1_H2_R1_H2_R1
