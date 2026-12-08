import OMAStatements.S_mo_85267
import Mathlib

/-!
# MathOverflow 85267: the `x`-coordinate quotient of `y² = x³ - x` and a free involution

* `Δ = 64 ≠ 0`, so the curve is elliptic.
* Over `ℂ` every `x` has a square root of `x³ - x`, so the extended `x`-coordinate is onto.
* Two affine points have the same `x` iff they are equal or opposite (`Point.X_eq_iff`). The
  point at infinity is alone in its fiber. So the fibers are exactly the negation orbits, and the
  coordinate descends to a bijection from the quotient.
* `T = (0, 0)` has `T ≠ 0` and `2T = 0`. The map `(P, Q) ↦ (P + T, -Q)` is an involution, and a
  fixed point would force `P + T = P`, i.e. `T = 0`.
-/

namespace OMA.M85267

open OMA.S_mo_85267 WeierstrassCurve WeierstrassCurve.Affine

instance ell : curve.IsElliptic := by
  refine ⟨?_⟩
  have h : curve.Δ = 64 := by
    simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  rw [h]
  exact isUnit_iff_ne_zero.2 (by norm_num)

lemma eqn {x y : ℂ} (h : y ^ 2 = x ^ 3 - x) : curve.toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [curve]
  linear_combination h

theorem main_proof : type_of% @OMA.S_mo_85267.main := by
  have hsurj : Function.Surjective coordinate := by
    intro z
    refine OnePoint.rec ?_ (fun x => ?_) z
    · exact ⟨.zero, rfl⟩
    · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - x) (by norm_num : 0 < 2)
      exact ⟨.some x y (WeierstrassCurve.Affine.equation_iff_nonsingular.mp (eqn hy)), rfl⟩
  have hfib : ∀ P Q : Point, coordinate P = coordinate Q ↔ relation P Q := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · simp [coordinate, relation]
    · simp only [coordinate, relation]
      constructor
      · intro h; exact absurd h (OnePoint.infty_ne_coe x₂)
      · rintro (h | h)
        · cases h
        · change Point.some _ _ _ = Point.zero at h
          cases h
    · simp only [coordinate, relation]
      constructor
      · intro h; exact absurd h (OnePoint.coe_ne_infty x₁)
      · rintro (h | h)
        · cases h
        · rw [Point.neg_some] at h
          cases h
    · simp only [coordinate, relation]
      rw [OnePoint.coe_injective.eq_iff, Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)]
      exact or_congr eq_comm ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
  have hlift : ∀ a b, relation a b → coordinate a = coordinate b := fun a b h => (hfib a b).2 h
  let f : Quot relation → OnePoint ℂ := Quot.lift coordinate hlift
  have hinj : Function.Injective f := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.sound ((hfib a b).1 h)
  have hsurjf : Function.Surjective f := fun z => by
    obtain ⟨P, hP⟩ := hsurj z
    exact ⟨Quot.mk _ P, hP⟩
  refine ⟨ell, hsurj, hfib, ⟨Equiv.ofBijective f ⟨hinj, hsurjf⟩, fun P => rfl⟩, ?_⟩
  have hT : curve.toAffine.Nonsingular 0 0 :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp (eqn (by ring))
  set T : Point := .some 0 0 hT with hTdef
  have hT0 : T ≠ 0 := by rw [hTdef]; intro h; cases h
  have hTT : T + T = 0 := Point.add_self_of_Y_eq (by simp [curve, WeierstrassCurve.Affine.negY])
  refine ⟨T, hT0, hTT, ?_, ?_⟩
  · intro P
    simp [diagonal, add_assoc, hTT]
  · intro P h
    have h1 : P.1 + T = P.1 := congrArg Prod.fst h
    exact hT0 (add_eq_left.mp h1)

end OMA.M85267

theorem OMA.solution : type_of% @OMA.S_mo_85267.main := OMA.M85267.main_proof
