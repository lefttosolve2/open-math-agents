import OMAStatements.S_mo_484620
import Mathlib

/-! Disproof of aya's question on the ordinary Legendre curve, MO 484620.
Work in characteristic three with `i²=-1`, `l=i-1`. At `(l⁴,l)=(-1,l)`
the tangent has slope `i+1` and triple contact; this point has order three.
-/
open WeierstrassCurve WeierstrassCurve.Affine
open OMA.S_mo_484620 hiding main

private abbrev K := AlgebraicClosure (ZMod 3)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484620.main) := by
  classical
  intro universal
  have hc : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    apply one_ne_zero (α := K)
    linear_combination hc - hz
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  let l := i-1
  let W := (legendre l).toAffine
  have hl : l ≠ 0 := by dsimp [l]; intro e; apply h2; grobner
  have hl1 : l ≠ 1 := by dsimp [l]; intro e; apply h2; grobner
  have hn : W.Nonsingular (-1) l := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    dsimp [W, legendre, l]
    refine ⟨?_, Or.inr ?_⟩
    · grobner
    · intro e; apply h2; grobner
  let Q : W.Point := Point.some (-1) l hn
  have hy : l ≠ W.negY (-1) l := by
    dsimp [W,legendre,Affine.negY,l]; intro e; apply h2; grobner
  have hs : W.slope (-1) (-1) l l = i+1 := by
    rw [Affine.slope_of_Y_ne rfl hy]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    dsimp [W,legendre,l,Affine.negY]; grobner
  have hx : W.addX (-1) (-1) (i+1) = -1 := by
    dsimp [W,legendre,l,Affine.addX]; grobner
  have hdouble : Q + Q = -Q := by
    dsimp only [Q]
    rw [Point.add_self_of_Y_ne hy, Point.neg_some]
    simp only [Point.some.injEq, hs, hx, true_and]
    simp [Affine.addY,Affine.negAddY,W,legendre,l]
    grobner
  have hz : (3 : ℕ) • Q = 0 := by
    change (2+1 : ℕ) • Q = 0
    rw [add_smul, one_smul, two_nsmul, hdouble, neg_add_cancel]
  have hnz : Q ≠ 0 := Point.some_ne_zero _
  have he : addOrderOf Q = 3 := addOrderOf_eq_prime hz hnz
  have hp : (-1:K) = l ^ 4 := by dsimp [l]; grobner
  have hbad := universal 3 (by decide) l hl hl1 ⟨Q,hnz,hz⟩ 4 (-1) l hn (Or.inl hp)
  change Nat.Coprime 3 (addOrderOf Q) at hbad
  rw [he] at hbad
  norm_num at hbad
