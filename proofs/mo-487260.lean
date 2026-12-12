import OMAStatements.S_mo_487260
import Mathlib

/-!
# Separating relative dualizing degree from rational self-intersection

Check the singular blow-up charts and solve the pullback equations
on the exceptional chain. The bilinear calculation gives the local
change for any pair of vertical divisors. Subdivision preserves the
relative dualizing degree of the strict transform.
-/

namespace OMA.P487260
open OMA.S_mo_487260

lemma solution (e : ℕ) (he : 2 ≤ e) (a b : ℚ) :
    interpolate a b e 0 = a ∧ interpolate a b e e = b ∧
    (∀ i, interpolate a b e i + interpolate a b e (i+2) =
      2*interpolate a b e (i+1)) ∧
    (∀ f : ℕ → ℚ, f 0 = a → f e = b →
      (∀ i, i+2 ≤ e → f i + f (i+2) = 2*f (i+1)) →
       ∀ i ≤ e, f i = interpolate a b e i) := by
  have he0 : (e:ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  refine ⟨by simp [interpolate],?_,?_,?_⟩
  · unfold interpolate
    field_simp
    ring
  · intro i
    simp only [interpolate,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
  · intro f h0 h1 hl
    have hlin (k : ℕ) (hk : k ≤ e) : f k = a + k * (f 1 - a) := by
      induction k using Nat.twoStepInduction with
      | zero => simp [h0]
      | one => simp
      | more k ih ij =>
        have hh := hl k hk
        have hw := ij (by omega)
        have hv := ih (by omega)
        push_cast at hw ⊢
        linear_combination hh + 2*hw - hv
    have hbase := hlin e le_rfl
    rw [h1] at hbase
    intro i hi
    rw [hlin i hi,interpolate,hbase]
    field_simp
    ring

lemma bilinear (e : ℕ) (he : 2 ≤ e) (a b c d : ℚ) :
    (∑ i ∈ Finset.range e,
      edge 1 (interpolate a b e i) (interpolate a b e (i+1))
        (interpolate c d e i) (interpolate c d e (i+1))) = edge e a b c d ∧
    edge 1 a 0 c 0 + edge 1 0 b 0 d - edge e a b c d =
      -c*interpolate a b e 1 - d*interpolate a b e (e-1) := by
  have he0 : (e:ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  constructor
  · have each (i : ℕ) : edge 1 (interpolate a b e i) (interpolate a b e (i+1))
        (interpolate c d e i) (interpolate c d e (i+1)) = edge e a b c d / e := by
      simp [edge,interpolate]
      ring
    simp_rw [each]
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp
  · simp only [edge,interpolate,Nat.cast_sub (by omega : 1 ≤ e),Nat.cast_one]
    field_simp
    ring
end OMA.P487260

open OMA.S_mo_487260

theorem OMA.solution : type_of% @OMA.S_mo_487260.main := by
  constructor
  · intro R _ n x y t u
    simp only [pow_add,mul_pow]
    exact ⟨by ring, by ring, by ring⟩
  intro e he
  have he0 : (e:ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  refine ⟨OMA.P487260.solution e he,OMA.P487260.bilinear e he,?_,?_,?_,?_⟩
  · intro V L a b old newL newV
    by_cases h : e = 2 <;>
      simp [newV,newL,old,subdivide,h,dual,selfInt,edge,change,List.replicate_succ] <;>
      constructor <;> ring
  · unfold change; field_simp; ring
  · unfold change; field_simp; ring
  · simp [change]; norm_num
