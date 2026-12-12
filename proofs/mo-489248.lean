import OMAStatements.S_mo_489248
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open OMA.S_mo_489248

namespace OMA.P_mo_489248

/-! ### Part 1: Group automorphisms of N = O × Im(O) from unit imaginary octonions -/

private lemma oct_mul_right_inv {u x : Oct} (hu0 : u.c0 = 0) (hun : octNormSq u = 1) :
    octMul (octMul x u) (octConj u) = x := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  change u0 = 0 at hu0
  subst hu0
  have h1 : u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 := by
    change 0 * 0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 at hun
    linarith
  dsimp only [octMul, octConj]
  congr 1
  · trans a0 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a1 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a2 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a3 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a4 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a5 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a6 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a7 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]

private lemma oct_mul_conj_right_inv {u x : Oct} (hu0 : u.c0 = 0) (hun : octNormSq u = 1) :
    octMul (octMul x (octConj u)) u = x := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  change u0 = 0 at hu0
  subst hu0
  have h1 : u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 := by
    change 0 * 0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 at hun
    linarith
  dsimp only [octMul, octConj]
  congr 1
  · trans a0 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a1 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a2 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a3 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a4 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a5 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a6 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]
  · trans a7 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7)
    · ring
    · rw [h1, mul_one]

private def imRefl (u : Oct) (t : ImOct) : ImOct :=
  let dot := u.c1 * t.v1 + u.c2 * t.v2 + u.c3 * t.v3 + u.c4 * t.v4 +
    u.c5 * t.v5 + u.c6 * t.v6 + u.c7 * t.v7
  let n2 := u.c1 * u.c1 + u.c2 * u.c2 + u.c3 * u.c3 + u.c4 * u.c4 +
    u.c5 * u.c5 + u.c6 * u.c6 + u.c7 * u.c7
  ⟨2 * dot * u.c1 - n2 * t.v1, 2 * dot * u.c2 - n2 * t.v2,
   2 * dot * u.c3 - n2 * t.v3, 2 * dot * u.c4 - n2 * t.v4,
   2 * dot * u.c5 - n2 * t.v5, 2 * dot * u.c6 - n2 * t.v6,
   2 * dot * u.c7 - n2 * t.v7⟩

private lemma imOct_conj_eq_refl {u : Oct} (hu0 : u.c0 = 0) (t : ImOct) :
    octIm (octMul (octMul u (imOctToOct t)) (octConj u)) = imRefl u t := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases t with ⟨t1, t2, t3, t4, t5, t6, t7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imOctToOct, imRefl]
  congr 1 <;> ring

private lemma imRefl_invol {u : Oct} (hu0 : u.c0 = 0) (hun : octNormSq u = 1) (t : ImOct) :
    imRefl u (imRefl u t) = t := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases t with ⟨t1, t2, t3, t4, t5, t6, t7⟩
  change u0 = 0 at hu0
  subst hu0
  have h1 : u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 := by
    change 0 * 0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 at hun
    linarith
  have hdot :
      u1 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u1 - 1 * t1) +
      u2 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u2 - 1 * t2) +
      u3 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u3 - 1 * t3) +
      u4 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u4 - 1 * t4) +
      u5 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u5 - 1 * t5) +
      u6 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u6 - 1 * t6) +
      u7 * (2 * (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) * u7 - 1 * t7) =
      u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7 := by
    trans (u1 * t1 + u2 * t2 + u3 * t3 + u4 * t4 + u5 * t5 + u6 * t6 + u7 * t7) *
        (2 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7) - 1)
    · ring
    · rw [h1]; ring
  dsimp only [imRefl]
  rw [h1, hdot]
  congr 1 <;> ring

private lemma oct_moufang_im_1 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v1 =
      (imRefl u (octIm (octMul (octConj x) y))).v1 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_2 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v2 =
      (imRefl u (octIm (octMul (octConj x) y))).v2 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_3 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v3 =
      (imRefl u (octIm (octMul (octConj x) y))).v3 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_4 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v4 =
      (imRefl u (octIm (octMul (octConj x) y))).v4 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_5 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v5 =
      (imRefl u (octIm (octMul (octConj x) y))).v5 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_6 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v6 =
      (imRefl u (octIm (octMul (octConj x) y))).v6 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im_7 {u x y : Oct} (hu0 : u.c0 = 0) :
    (octIm (octMul (octConj (octMul x u)) (octMul y u))).v7 =
      (imRefl u (octIm (octMul (octConj x) y))).v7 := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  change u0 = 0 at hu0
  subst hu0
  dsimp only [octIm, octMul, octConj, imRefl]
  ring

private lemma oct_moufang_im {u x y : Oct} (hu0 : u.c0 = 0) :
    octIm (octMul (octConj (octMul x u)) (octMul y u)) =
      imRefl u (octIm (octMul (octConj x) y)) := by
  cases hL : octIm (octMul (octConj (octMul x u)) (octMul y u))
  cases hR : imRefl u (octIm (octMul (octConj x) y))
  have h1 := oct_moufang_im_1 (x := x) (y := y) hu0
  have h2 := oct_moufang_im_2 (x := x) (y := y) hu0
  have h3 := oct_moufang_im_3 (x := x) (y := y) hu0
  have h4 := oct_moufang_im_4 (x := x) (y := y) hu0
  have h5 := oct_moufang_im_5 (x := x) (y := y) hu0
  have h6 := oct_moufang_im_6 (x := x) (y := y) hu0
  have h7 := oct_moufang_im_7 (x := x) (y := y) hu0
  rw [hL, hR] at h1 h2 h3 h4 h5 h6 h7
  congr 1

private lemma part1_unit_imag_aut :
    ∀ u : Oct, u.c0 = 0 → octNormSq u = 1 →
      (∃ Φ : OctHeis ≃* OctHeis,
        (∀ g : OctHeis,
          Φ g = ⟨octMul g.x u, octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩) ∧
        (∃ t : ImOct, Φ ⟨octZero, t⟩ ≠ ⟨octZero, t⟩)) := by
  intro u hu0 hun
  let Φ : OctHeis ≃* OctHeis :=
    { toFun := fun g =>
        ⟨octMul g.x u, octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩
      invFun := fun g =>
        ⟨octMul g.x (octConj u), octIm (octMul (octMul u (imOctToOct g.t)) (octConj u))⟩
      left_inv := fun g => by
        refine congrArg₂ OctHeis.mk (oct_mul_right_inv hu0 hun) ?_
        dsimp only
        rw [imOct_conj_eq_refl hu0, imOct_conj_eq_refl hu0, imRefl_invol hu0 hun]
      right_inv := fun g => by
        refine congrArg₂ OctHeis.mk (oct_mul_conj_right_inv hu0 hun) ?_
        dsimp only
        rw [imOct_conj_eq_refl hu0, imOct_conj_eq_refl hu0, imRefl_invol hu0 hun]
      map_mul' := fun g₁ g₂ => by
        rcases g₁ with ⟨x₁, t₁⟩
        rcases g₂ with ⟨x₂, t₂⟩
        change OctHeis.mk (octMul (octAdd x₁ x₂) u)
          (octIm (octMul (octMul u (imOctToOct
            (imOctAdd (imOctAdd t₁ t₂) (octIm (octMul (octConj x₁) x₂))))) (octConj u))) =
          OctHeis.mk (octAdd (octMul x₁ u) (octMul x₂ u))
            (imOctAdd
              (imOctAdd (octIm (octMul (octMul u (imOctToOct t₁)) (octConj u)))
                (octIm (octMul (octMul u (imOctToOct t₂)) (octConj u))))
              (octIm (octMul (octConj (octMul x₁ u)) (octMul x₂ u))))
        refine congrArg₂ OctHeis.mk ?_ ?_
        · rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
          rcases x₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
          rcases x₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
          dsimp only [octMul, octAdd]
          congr 1 <;> ring
        · rw [imOct_conj_eq_refl hu0, imOct_conj_eq_refl hu0, imOct_conj_eq_refl hu0,
            oct_moufang_im hu0]
          rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
          rcases t₁ with ⟨s1, s2, s3, s4, s5, s6, s7⟩
          rcases t₂ with ⟨r1, r2, r3, r4, r5, r6, r7⟩
          rcases octIm (octMul (octConj x₁) x₂) with ⟨w1, w2, w3, w4, w5, w6, w7⟩
          dsimp only [imRefl, imOctAdd]
          congr 1 <;> ring }
  refine ⟨Φ, fun _ => rfl, ?_⟩
  by_contra htriv
  push Not at htriv
  have hfix : ∀ t : ImOct, imRefl u t = t := fun t => by
    have h : octIm (octMul (octMul u (imOctToOct t)) (octConj u)) = t :=
      congrArg OctHeis.t (htriv t)
    rwa [imOct_conj_eq_refl hu0] at h
  rcases u with ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩
  change u0 = 0 at hu0
  subst hu0
  have h1 : u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 := by
    change 0 * 0 + u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6 + u7 * u7 = 1 at hun
    linarith
  have e1 := congrArg ImOct.v1 (hfix ⟨1, 0, 0, 0, 0, 0, 0⟩)
  have e2 := congrArg ImOct.v2 (hfix ⟨0, 1, 0, 0, 0, 0, 0⟩)
  have e3 := congrArg ImOct.v3 (hfix ⟨0, 0, 1, 0, 0, 0, 0⟩)
  have e4 := congrArg ImOct.v4 (hfix ⟨0, 0, 0, 1, 0, 0, 0⟩)
  have e5 := congrArg ImOct.v5 (hfix ⟨0, 0, 0, 0, 1, 0, 0⟩)
  have e6 := congrArg ImOct.v6 (hfix ⟨0, 0, 0, 0, 0, 1, 0⟩)
  have e7 := congrArg ImOct.v7 (hfix ⟨0, 0, 0, 0, 0, 0, 1⟩)
  dsimp only [imRefl] at e1 e2 e3 e4 e5 e6 e7
  linarith

/-! ### Part 2: Faithful infinitesimal Spin(7) ≅ so(7) action on O ⊕ Im(O) -/

private noncomputable def rhoRow0 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => 0
  | 1 => (1 / 2 : ℝ) * (-X 1 2 - X 3 4 + X 5 6)
  | 2 => (1 / 2 : ℝ) * (X 0 2 - X 3 5 - X 4 6)
  | 3 => (1 / 2 : ℝ) * (-X 0 1 - X 3 6 + X 4 5)
  | 4 => (1 / 2 : ℝ) * (X 0 4 + X 1 5 + X 2 6)
  | 5 => (1 / 2 : ℝ) * (-X 0 3 + X 1 6 - X 2 5)
  | 6 => (1 / 2 : ℝ) * (-X 0 6 - X 1 3 + X 2 4)
  | 7 => (1 / 2 : ℝ) * (X 0 5 - X 1 4 - X 2 3)

private noncomputable def rhoRow1 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (-X 1 2 - X 3 4 + X 5 6))
  | 1 => 0
  | 2 => (1 / 2 : ℝ) * (X 0 1 - X 3 6 + X 4 5)
  | 3 => (1 / 2 : ℝ) * (X 0 2 + X 3 5 + X 4 6)
  | 4 => (1 / 2 : ℝ) * (X 0 3 + X 1 6 - X 2 5)
  | 5 => (1 / 2 : ℝ) * (X 0 4 - X 1 5 - X 2 6)
  | 6 => (1 / 2 : ℝ) * (X 0 5 + X 1 4 + X 2 3)
  | 7 => (1 / 2 : ℝ) * (X 0 6 - X 1 3 + X 2 4)

private noncomputable def rhoRow2 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (X 0 2 - X 3 5 - X 4 6))
  | 1 => -((1 / 2 : ℝ) * (X 0 1 - X 3 6 + X 4 5))
  | 2 => 0
  | 3 => (1 / 2 : ℝ) * (X 1 2 - X 3 4 + X 5 6)
  | 4 => (1 / 2 : ℝ) * (-X 0 6 + X 1 3 + X 2 4)
  | 5 => (1 / 2 : ℝ) * (X 0 5 + X 1 4 - X 2 3)
  | 6 => (1 / 2 : ℝ) * (-X 0 4 + X 1 5 - X 2 6)
  | 7 => (1 / 2 : ℝ) * (X 0 3 + X 1 6 + X 2 5)

private noncomputable def rhoRow3 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (-X 0 1 - X 3 6 + X 4 5))
  | 1 => -((1 / 2 : ℝ) * (X 0 2 + X 3 5 + X 4 6))
  | 2 => -((1 / 2 : ℝ) * (X 1 2 - X 3 4 + X 5 6))
  | 3 => 0
  | 4 => (1 / 2 : ℝ) * (X 0 5 - X 1 4 + X 2 3)
  | 5 => (1 / 2 : ℝ) * (X 0 6 + X 1 3 + X 2 4)
  | 6 => (1 / 2 : ℝ) * (-X 0 3 + X 1 6 + X 2 5)
  | 7 => (1 / 2 : ℝ) * (-X 0 4 - X 1 5 + X 2 6)

private noncomputable def rhoRow4 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (X 0 4 + X 1 5 + X 2 6))
  | 1 => -((1 / 2 : ℝ) * (X 0 3 + X 1 6 - X 2 5))
  | 2 => -((1 / 2 : ℝ) * (-X 0 6 + X 1 3 + X 2 4))
  | 3 => -((1 / 2 : ℝ) * (X 0 5 - X 1 4 + X 2 3))
  | 4 => 0
  | 5 => (1 / 2 : ℝ) * (-X 1 2 + X 3 4 + X 5 6)
  | 6 => (1 / 2 : ℝ) * (X 0 2 + X 3 5 - X 4 6)
  | 7 => (1 / 2 : ℝ) * (-X 0 1 + X 3 6 + X 4 5)

private noncomputable def rhoRow5 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (-X 0 3 + X 1 6 - X 2 5))
  | 1 => -((1 / 2 : ℝ) * (X 0 4 - X 1 5 - X 2 6))
  | 2 => -((1 / 2 : ℝ) * (X 0 5 + X 1 4 - X 2 3))
  | 3 => -((1 / 2 : ℝ) * (X 0 6 + X 1 3 + X 2 4))
  | 4 => -((1 / 2 : ℝ) * (-X 1 2 + X 3 4 + X 5 6))
  | 5 => 0
  | 6 => (1 / 2 : ℝ) * (X 0 1 + X 3 6 + X 4 5)
  | 7 => (1 / 2 : ℝ) * (X 0 2 - X 3 5 + X 4 6)

private noncomputable def rhoRow6 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (-X 0 6 - X 1 3 + X 2 4))
  | 1 => -((1 / 2 : ℝ) * (X 0 5 + X 1 4 + X 2 3))
  | 2 => -((1 / 2 : ℝ) * (-X 0 4 + X 1 5 - X 2 6))
  | 3 => -((1 / 2 : ℝ) * (-X 0 3 + X 1 6 + X 2 5))
  | 4 => -((1 / 2 : ℝ) * (X 0 2 + X 3 5 - X 4 6))
  | 5 => -((1 / 2 : ℝ) * (X 0 1 + X 3 6 + X 4 5))
  | 6 => 0
  | 7 => (1 / 2 : ℝ) * (X 1 2 + X 3 4 + X 5 6)

private noncomputable def rhoRow7 (X : Matrix (Fin 7) (Fin 7) ℝ) : Fin 8 → ℝ
  | 0 => -((1 / 2 : ℝ) * (X 0 5 - X 1 4 - X 2 3))
  | 1 => -((1 / 2 : ℝ) * (X 0 6 - X 1 3 + X 2 4))
  | 2 => -((1 / 2 : ℝ) * (X 0 3 + X 1 6 + X 2 5))
  | 3 => -((1 / 2 : ℝ) * (-X 0 4 - X 1 5 + X 2 6))
  | 4 => -((1 / 2 : ℝ) * (-X 0 1 + X 3 6 + X 4 5))
  | 5 => -((1 / 2 : ℝ) * (X 0 2 - X 3 5 + X 4 6))
  | 6 => -((1 / 2 : ℝ) * (X 1 2 + X 3 4 + X 5 6))
  | 7 => 0

private noncomputable def rhoMat (X : Matrix (Fin 7) (Fin 7) ℝ) : Matrix (Fin 8) (Fin 8) ℝ
  | 0 => rhoRow0 X
  | 1 => rhoRow1 X
  | 2 => rhoRow2 X
  | 3 => rhoRow3 X
  | 4 => rhoRow4 X
  | 5 => rhoRow5 X
  | 6 => rhoRow6 X
  | 7 => rhoRow7 X

private lemma rhoMat_skew (X : Matrix (Fin 7) (Fin 7) ℝ) :
    Matrix.transpose (rhoMat X) = -(rhoMat X) := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply, rhoMat,
      rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7,
      neg_neg, neg_zero]

private lemma rhoMat_add (X Y : Matrix (Fin 7) (Fin 7) ℝ) :
    rhoMat (X + Y) = rhoMat X + rhoMat Y := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.add_apply, rhoMat,
      rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7] <;>
    ring

private lemma rhoMat_smul (a : ℝ) (X : Matrix (Fin 7) (Fin 7) ℝ) :
    rhoMat (a • X) = a • rhoMat X := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Matrix.smul_apply, smul_eq_mul, rhoMat,
      rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7] <;>
    ring

private lemma soLie_entry_symm {n : ℕ} (X : SoLie n) (i j : Fin n) :
    X.1 j i = -X.1 i j := by
  have h := congrFun (congrFun X.2 i) j
  simpa [Matrix.transpose_apply] using h

private lemma soLie_diag_zero {n : ℕ} (X : SoLie n) (i : Fin n) :
    X.1 i i = 0 := by
  have h := soLie_entry_symm X i i
  linarith

private lemma rhoMat_bracket (X Y : SoLie 7) :
    rhoMat (X.1 * Y.1 - Y.1 * X.1) = rhoMat X.1 * rhoMat Y.1 - rhoMat Y.1 * rhoMat X.1 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hYsym : ∀ i j : Fin 7, Y.1 j i = -Y.1 i j := soLie_entry_symm Y
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  have hYd : ∀ i : Fin 7, Y.1 i i = 0 := soLie_diag_zero Y
  let L : SoLie 8 := ⟨rhoMat (X.1 * Y.1 - Y.1 * X.1), rhoMat_skew _⟩
  let R : SoLie 8 := soBracket ⟨rhoMat X.1, rhoMat_skew X.1⟩ ⟨rhoMat Y.1, rhoMat_skew Y.1⟩
  have hlt : ∀ r c : Fin 8, r < c → L.1 r c = R.1 r c := by
    intro r c hrc
    fin_cases r <;> fin_cases c
    all_goals first
      | exact absurd hrc (by decide)
      | (simp only [L, R, soBracket, rhoMat,
          rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7,
          Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_seven, Fin.sum_univ_eight,
          hXd, hYd,
          hXsym 0 1, hXsym 0 2, hXsym 0 3, hXsym 0 4, hXsym 0 5,
          hXsym 1 2, hXsym 1 3, hXsym 1 4, hXsym 1 5, hXsym 1 6,
          hXsym 2 3, hXsym 2 4, hXsym 2 5, hXsym 2 6,
          hXsym 3 4, hXsym 3 5, hXsym 3 6,
          hXsym 4 5, hXsym 4 6, hXsym 5 6,
          hYsym 0 1, hYsym 0 2, hYsym 0 3, hYsym 0 4, hYsym 0 5,
          hYsym 1 2, hYsym 1 3, hYsym 1 4, hYsym 1 5, hYsym 1 6,
          hYsym 2 3, hYsym 2 4, hYsym 2 5, hYsym 2 6,
          hYsym 3 4, hYsym 3 5, hYsym 3 6,
          hYsym 4 5, hYsym 4 6, hYsym 5 6]; ring)
  ext r c
  change L.1 r c = R.1 r c
  rcases lt_trichotomy r c with h1 | rfl | h2
  · exact hlt r c h1
  · rw [soLie_diag_zero L r, soLie_diag_zero R r]
  · rw [soLie_entry_symm L c r, soLie_entry_symm R c r, hlt c r h2]

private noncomputable def spin7Hom : SoLieHom 7 8 where
  toLinearMap :=
    { toFun := fun X => ⟨rhoMat X.1, rhoMat_skew X.1⟩
      map_add' := fun X Y => Subtype.ext (rhoMat_add X.1 Y.1)
      map_smul' := fun a X => Subtype.ext (rhoMat_smul a X.1) }
  map_bracket := fun X Y => Subtype.ext (rhoMat_bracket X Y)

private lemma spin7Hom_deriv_1 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v1 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v1 := by
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd]
  ring

private lemma spin7Hom_deriv_2 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v2 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v2 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 1]
  ring

private lemma spin7Hom_deriv_3 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v3 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v3 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 2, hXsym 1 2]
  ring

private lemma spin7Hom_deriv_4 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v4 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v4 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 3, hXsym 1 3, hXsym 2 3]
  ring

private lemma spin7Hom_deriv_5 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v5 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v5 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 4, hXsym 1 4, hXsym 2 4, hXsym 3 4]
  ring

private lemma spin7Hom_deriv_6 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v6 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v6 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 5, hXsym 1 5, hXsym 2 5, hXsym 3 5, hXsym 4 5]
  ring

private lemma spin7Hom_deriv_7 (X : SoLie 7) (x y : Oct) :
    (matActImOct X.1 (octIm (octMul (octConj x) y))).v7 =
      (imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))).v7 := by
  have hXsym : ∀ i j : Fin 7, X.1 j i = -X.1 i j := soLie_entry_symm X
  have hXd : ∀ i : Fin 7, X.1 i i = 0 := soLie_diag_zero X
  rcases x with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases y with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [matActImOct, matActOct, vecToImOct, vecToOct, spin7Hom, LinearMap.coe_mk,
    AddHom.coe_mk, imOctAdd, octIm, octMul, octConj, Matrix.mulVec, dotProduct,
    Fin.sum_univ_seven, Fin.sum_univ_eight, imOctToVec, octToVec, rhoMat,
    rhoRow0, rhoRow1, rhoRow2, rhoRow3, rhoRow4, rhoRow5, rhoRow6, rhoRow7, hXd, hXsym 0 6, hXsym 1 6, hXsym 2 6, hXsym 3 6, hXsym 4 6, hXsym 5 6]
  ring

private lemma spin7Hom_deriv (X : SoLie 7) (x y : Oct) :
    matActImOct X.1 (octIm (octMul (octConj x) y)) =
      imOctAdd
        (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
        (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y))) := by
  cases hL : matActImOct X.1 (octIm (octMul (octConj x) y))
  cases hR : imOctAdd
      (octIm (octMul (octConj (matActOct (spin7Hom.toLinearMap X).1 x)) y))
      (octIm (octMul (octConj x) (matActOct (spin7Hom.toLinearMap X).1 y)))
  have h1 := spin7Hom_deriv_1 X x y
  have h2 := spin7Hom_deriv_2 X x y
  have h3 := spin7Hom_deriv_3 X x y
  have h4 := spin7Hom_deriv_4 X x y
  have h5 := spin7Hom_deriv_5 X x y
  have h6 := spin7Hom_deriv_6 X x y
  have h7 := spin7Hom_deriv_7 X x y
  rw [hL, hR] at h1 h2 h3 h4 h5 h6 h7
  congr 1

private lemma spin7Hom_injective : Function.Injective spin7Hom.toLinearMap := by
  intro X Y hXY
  have hdiff : spin7Hom.toLinearMap (X - Y) = 0 := by
    rw [map_sub, hXY, sub_self]
  have hzero : X - Y = 0 := by
    apply Subtype.ext
    ext i j
    have hact : ∀ t : ImOct, matActImOct (X - Y).1 t = imOctZero := by
      intro t
      have hd := spin7Hom_deriv (X - Y) ⟨1, 0, 0, 0, 0, 0, 0, 0⟩ (imOctToOct t)
      have him : octIm (octMul (octConj ⟨1, 0, 0, 0, 0, 0, 0, 0⟩) (imOctToOct t)) = t := by
        rcases t with ⟨t1, t2, t3, t4, t5, t6, t7⟩
        dsimp only [octIm, octMul, octConj, imOctToOct]
        congr 1 <;> ring
      rw [him, hdiff] at hd
      have h0act : ∀ z : Oct, matActOct (0 : SoLie 8).1 z = octZero := by
        intro z
        dsimp only [matActOct, vecToOct, octZero]
        change Oct.mk (Matrix.mulVec 0 (octToVec z) 0) _ _ _ _ _ _ _ = _
        simp [Matrix.zero_mulVec]
      rw [h0act, h0act] at hd
      have hzero_rhs : imOctAdd (octIm (octMul (octConj octZero) (imOctToOct t)))
          (octIm (octMul (octConj ⟨1, 0, 0, 0, 0, 0, 0, 0⟩) octZero)) = imOctZero := by
        rcases t with ⟨t1, t2, t3, t4, t5, t6, t7⟩
        dsimp only [imOctAdd, octIm, octMul, octConj, octZero, imOctToOct, imOctZero]
        congr 1 <;> ring
      rw [hzero_rhs] at hd
      exact hd
    let ej : ImOct := vecToImOct (fun k => if k = j then 1 else 0)
    have hvec := congrArg imOctToVec (hact ej)
    have hval := congrFun hvec i
    have hL : imOctToVec (matActImOct (X - Y).1 ej) i = (X - Y).1 i j := by
      have hcomp : ∀ v : Fin 7 → ℝ, imOctToVec (vecToImOct v) = v := by
        intro v
        funext k
        fin_cases k <;> rfl
      dsimp only [matActImOct, ej]
      rw [hcomp, hcomp]
      simp [Matrix.mulVec, dotProduct]
    have hR : imOctToVec imOctZero i = 0 := by
      fin_cases i <;> rfl
    rw [hL, hR] at hval
    exact hval
  exact sub_eq_zero.mp hzero

/-! ### Parts 3 & 4: Simplicity of so(9), finrank of so(n), and obstruction -/

private def soElem (n : ℕ) (a b : Fin n) : SoLie n :=
  ⟨Matrix.of fun i j =>
      if a = b then 0
      else (if i = a ∧ j = b then (1 : ℝ) else 0) - (if i = b ∧ j = a then 1 else 0),
    by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ↓reduceIte, and_comm (a := j = a), and_comm (a := j = b)]
        ring⟩

private lemma soElem_symm (n : ℕ) (a b : Fin n) : soElem n b a = -soElem n a b := by
  apply Subtype.ext
  ext i j
  simp only [soElem, Submodule.coe_neg, Matrix.neg_apply, Matrix.of_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · have hab : a ≠ b := Ne.symm hba
    simp only [hba, hab, ↓reduceIte]
    ring

private lemma soBracket_soElem_entry {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (X : SoLie n) (i j : Fin n) :
    (soBracket (soElem n a b) X).1 i j =
      (if i = a then X.1 b j else 0) - (if i = b then X.1 a j else 0) -
      (if j = b then X.1 i a else 0) + (if j = a then X.1 i b else 0) := by
  simp only [soBracket, Matrix.sub_apply, Matrix.mul_apply, soElem, Matrix.of_apply, hab,
    ↓reduceIte]
  have h1 : (∑ k : Fin n,
      ((if i = a ∧ k = b then (1 : ℝ) else 0) - (if i = b ∧ k = a then 1 else 0)) * X.1 k j) =
      (if i = a then X.1 b j else 0) - (if i = b then X.1 a j else 0) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    congr 1
    · by_cases hia : i = a
      · simp [hia]
      · simp [hia]
    · by_cases hib : i = b
      · simp [hib]
      · simp [hib]
  have h2 : (∑ k : Fin n,
      X.1 i k * ((if k = a ∧ j = b then (1 : ℝ) else 0) - (if k = b ∧ j = a then 1 else 0))) =
      (if j = b then X.1 i a else 0) - (if j = a then X.1 i b else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    · by_cases hjb : j = b
      · simp [hjb]
      · simp [hjb]
    · by_cases hja : j = a
      · simp [hja]
      · simp [hja]
  rw [h1, h2]
  ring

private lemma soBracket_soElem_adj {n : ℕ} (u v w : Fin n)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    soBracket (soElem n v w) (soElem n u v) = -soElem n u w := by
  apply Subtype.ext
  ext i j
  rw [soBracket_soElem_entry v w hvw (soElem n u v) i j]
  simp only [Submodule.coe_neg, Matrix.neg_apply, soElem, Matrix.of_apply, huv, huw, ↓reduceIte]
  by_cases hiw : i = w <;> by_cases hiv : i = v <;> by_cases hiu : i = u <;>
    by_cases hjw : j = w <;> by_cases hjv : j = v <;> by_cases hju : j = u <;>
    simp only [hiw, hiv, hiu, hjw, hjv, hju, huv, hvw, huw, huv.symm, hvw.symm, huw.symm,
      and_true, and_false, ↓reduceIte] <;> ring

private lemma soBracket_four_step {n : ℕ} (a b c d e f : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (_hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (X : SoLie n) :
    soBracket (soElem n d f)
      (soBracket (soElem n c e)
        (soBracket (soElem n a d)
          (soBracket (soElem n b c) X))) =
      (-X.1 a b) • soElem n e f := by
  let Y := soBracket (soElem n b c) X
  let Z := soBracket (soElem n a d) Y
  let W := soBracket (soElem n c e) Z
  have hY_ac : Y.1 a c = -X.1 a b := by
    change (soBracket (soElem n b c) X).1 a c = -X.1 a b
    rw [soBracket_soElem_entry b c hbc X a c]
    simp [hab, hac, hbc.symm]
  have hY_ca : Y.1 c a = X.1 a b := by
    rw [soLie_entry_symm Y a c, hY_ac, neg_neg]
  have hY_zero : ∀ p q : Fin n, p ≠ b → p ≠ c → q ≠ b → q ≠ c → Y.1 p q = 0 := by
    intro p q hpb hpc hqb hqc
    change (soBracket (soElem n b c) X).1 p q = 0
    rw [soBracket_soElem_entry b c hbc X p q]
    simp [hpb, hpc, hqb, hqc]
  have hZ_dc : Z.1 d c = X.1 a b := by
    change (soBracket (soElem n a d) Y).1 d c = X.1 a b
    rw [soBracket_soElem_entry a d had Y d c]
    simp [had.symm, hcd, hac.symm, hY_ac]
  have hZ_cd : Z.1 c d = -X.1 a b := by
    rw [soLie_entry_symm Z d c, hZ_dc]
  have hZ_e_left : ∀ q : Fin n, Z.1 e q = 0 := by
    intro q
    change (soBracket (soElem n a d) Y).1 e q = 0
    rw [soBracket_soElem_entry a d had Y e q]
    simp only [hae.symm, hde.symm, ↓reduceIte, zero_sub]
    rw [hY_zero e a hbe.symm hce.symm hab hac,
      hY_zero e d hbe.symm hce.symm hbd.symm hcd.symm]
    simp
  have hZ_e_right : ∀ p : Fin n, Z.1 p e = 0 := by
    intro p
    rw [soLie_entry_symm Z e p, hZ_e_left p, neg_zero]
  have hW_f_left : ∀ q : Fin n, W.1 f q = 0 := by
    intro q
    change (soBracket (soElem n c e) Z).1 f q = 0
    rw [soBracket_soElem_entry c e hce Z f q]
    simp only [hcf.symm, hef.symm, ↓reduceIte, zero_sub, hZ_e_right]
    have hZfc : Z.1 f c = 0 := by
      change (soBracket (soElem n a d) Y).1 f c = 0
      rw [soBracket_soElem_entry a d had Y f c]
      simp only [haf.symm, hdf.symm, hcd, hac.symm, ↓reduceIte]
      ring
    rw [hZfc]
    simp
  have hW_f_right : ∀ p : Fin n, W.1 p f = 0 := by
    intro p
    rw [soLie_entry_symm W f p, hW_f_left p, neg_zero]
  have hW_d : ∀ q : Fin n, W.1 d q = if q = e then -X.1 a b else 0 := by
    intro q
    change (soBracket (soElem n c e) Z).1 d q = _
    rw [soBracket_soElem_entry c e hce Z d q]
    simp only [hcd.symm, hde, ↓reduceIte, zero_sub, hZ_e_right]
    by_cases hqe : q = e
    · subst hqe
      simp [hce.symm, hZ_dc]
    · simp [hqe]
  have hW_d_right : ∀ p : Fin n, W.1 p d = if p = e then X.1 a b else 0 := by
    intro p
    rw [soLie_entry_symm W d p, hW_d p]
    split_ifs <;> ring
  apply Subtype.ext
  ext i j
  change (soBracket (soElem n d f) W).1 i j = ((-X.1 a b) • soElem n e f).1 i j
  rw [soBracket_soElem_entry d f hdf W i j]
  simp only [hW_f_left, hW_f_right, hW_d, hW_d_right, Submodule.coe_smul_of_tower,
    Matrix.smul_apply, smul_eq_mul, soElem, Matrix.of_apply, hef, ↓reduceIte]
  by_cases hif : i = f <;> by_cases hie : i = e <;>
    by_cases hjf : j = f <;> by_cases hje : j = e <;>
    simp_all

private lemma soLie_eq_sum_soElem {n : ℕ} (X : SoLie n) :
    X = ∑ i : Fin n, ∑ j : Fin n, ((1 / 2 : ℝ) * X.1 i j) • soElem n i j := by
  apply Subtype.ext
  ext r c
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, soElem, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    have hdiag : X.1 r r = 0 := soLie_diag_zero X r
    rw [hdiag]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : i = j
    · simp [h1]
    · have h2 : ¬(r = i ∧ r = j) := fun ⟨hri, hrj⟩ => h1 (hri.symm.trans hrj)
      have h3 : ¬(r = j ∧ r = i) := fun ⟨hrj, hri⟩ => h1 (hri.symm.trans hrj)
      simp [h1, h2, h3]
  · have h1 : ∀ i : Fin n, (∑ j : Fin n,
        (1 / 2 : ℝ) * X.1 i j *
          (if i = j then (0 : ℝ)
           else (if r = i ∧ c = j then 1 else 0) - (if r = j ∧ c = i then 1 else 0))) =
        (if i = r then (1 / 2 : ℝ) * X.1 r c else 0) -
        (if i = c then (1 / 2 : ℝ) * X.1 c r else 0) := by
      intro i
      by_cases hir : i = r
      · subst i
        rw [Finset.sum_eq_single c]
        · simp [hrc]
        · intro j _ hjc
          split_ifs <;> simp_all
        · intro hc
          exact absurd (Finset.mem_univ c) hc
      · by_cases hic : i = c
        · subst i
          rw [Finset.sum_eq_single r]
          · simp [hrc, Ne.symm hrc]
          · intro j _ hjr
            split_ifs <;> simp_all
          · intro hr
            exact absurd (Finset.mem_univ r) hr
        · simp only [hir, hic, ↓reduceIte, sub_self]
          apply Finset.sum_eq_zero
          intro j _
          split_ifs <;> simp_all
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [soLie_entry_symm X r c]
    ring

private lemma pick_fresh_fin9 (S : Finset (Fin 9)) (hS : S.card < 9) :
    ∃ x : Fin 9, x ∉ S := by
  have hpos : 0 < (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.card_pos.mp hpos with ⟨x, hx⟩
  exact ⟨x, (Finset.mem_sdiff.mp hx).2⟩

private lemma soLie9_simple (I : Submodule ℝ (SoLie 9)) (hI : IsSoLieIdeal I) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · right
    have hne : ∃ X ∈ I, X ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext X
      simp only [Submodule.mem_bot]
      exact ⟨fun hX => h X hX, fun hX => hX ▸ I.zero_mem⟩
    rcases hne with ⟨X, hXI, hXne⟩
    have hentry : ∃ a b : Fin 9, a ≠ b ∧ X.1 a b ≠ 0 := by
      by_contra h
      push Not at h
      apply hXne
      apply Subtype.ext
      ext a b
      by_cases hab : a = b
      · subst hab
        exact soLie_diag_zero X a
      · exact h a b hab
    rcases hentry with ⟨a, b, hab, hXab⟩
    have hc_ex : ∃ c : Fin 9, c ∉ ({a, b} : Finset (Fin 9)) :=
      pick_fresh_fin9 {a, b} (by
        have := Finset.card_le_two (a := a) (b := b)
        omega)
    rcases hc_ex with ⟨c, hc⟩
    have hd_ex : ∃ d : Fin 9, d ∉ ({a, b, c} : Finset (Fin 9)) :=
      pick_fresh_fin9 {a, b, c} (by
        have h1 : ({a, b, c} : Finset (Fin 9)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (by
            have := Finset.card_le_two (a := b) (b := c)
            omega)
        omega)
    rcases hd_ex with ⟨d, hd⟩
    have he_ex : ∃ e : Fin 9, e ∉ ({a, b, c, d} : Finset (Fin 9)) :=
      pick_fresh_fin9 {a, b, c, d} (by
        have h1 : ({a, b, c, d} : Finset (Fin 9)).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _) (by
            have h2 := Finset.card_insert_le b {c, d}
            have h3 := Finset.card_le_two (a := c) (b := d)
            omega)
        omega)
    rcases he_ex with ⟨e, he⟩
    have hf_ex : ∃ f : Fin 9, f ∉ ({a, b, c, d, e} : Finset (Fin 9)) :=
      pick_fresh_fin9 {a, b, c, d, e} (by
        have h1 : ({a, b, c, d, e} : Finset (Fin 9)).card ≤ 5 :=
          le_trans (Finset.card_insert_le _ _) (by
            have h2 := Finset.card_insert_le b {c, d, e}
            have h3 := Finset.card_insert_le c {d, e}
            have h4 := Finset.card_le_two (a := d) (b := e)
            omega)
        omega)
    rcases hf_ex with ⟨f, hf⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd he hf
    have h4mem : (-X.1 a b) • soElem 9 e f ∈ I := by
      rw [← soBracket_four_step a b c d e f hab (Ne.symm hc.1) (Ne.symm hd.1)
        (Ne.symm he.1) (Ne.symm hf.1) (Ne.symm hc.2) (Ne.symm hd.2.1)
        (Ne.symm he.2.1) (Ne.symm hf.2.1) (Ne.symm hd.2.2) (Ne.symm he.2.2.1)
        (Ne.symm hf.2.2.1) (Ne.symm he.2.2.2) (Ne.symm hf.2.2.2.1) (Ne.symm hf.2.2.2.2) X]
      exact hI _ _ (hI _ _ (hI _ _ (hI _ _ hXI)))
    have hef_mem : soElem 9 e f ∈ I := by
      have hsc := I.smul_mem ((-X.1 a b)⁻¹) h4mem
      rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hXab), one_smul] at hsc
      exact hsc
    have hstep : ∀ u v w : Fin 9, u ≠ v → soElem 9 u v ∈ I → soElem 9 u w ∈ I := by
      intro u v w huv huvI
      by_cases huw : u = w
      · subst huw
        have h0 : soElem 9 u u = 0 := by
          apply Subtype.ext
          ext i j
          simp [soElem]
        rw [h0]
        exact I.zero_mem
      · by_cases hvw : v = w
        · subst hvw
          exact huvI
        · have hbr := hI (soElem 9 v w) (soElem 9 u v) huvI
          rw [soBracket_soElem_adj u v w huv hvw huw] at hbr
          exact I.neg_mem_iff.mp hbr
    have hall : ∀ i j : Fin 9, soElem 9 i j ∈ I := by
      intro i j
      by_cases hij : i = j
      · subst hij
        have h0 : soElem 9 i i = 0 := by
          apply Subtype.ext
          ext r c
          simp [soElem]
        rw [h0]
        exact I.zero_mem
      · have he_any : ∀ w : Fin 9, soElem 9 e w ∈ I :=
          fun w => hstep e f w (Ne.symm hf.2.2.2.2) hef_mem
        by_cases hie : i = e
        · subst hie
          exact he_any j
        · have hei : soElem 9 e i ∈ I := he_any i
          have hie_mem : soElem 9 i e ∈ I := by
            rw [soElem_symm]
            exact I.neg_mem hei
          exact hstep i e j hie hie_mem
    ext Y
    simp only [Submodule.mem_top, iff_true]
    rw [soLie_eq_sum_soElem Y]
    exact I.sum_mem fun i _ => I.sum_mem fun j _ => I.smul_mem _ (hall i j)

private def soLieEquiv (n : ℕ) :
    SoLie n ≃ₗ[ℝ] ({ p : Fin n × Fin n // p.1 < p.2 } → ℝ) where
  toFun X p := X.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨Matrix.of fun i j =>
        if h : i < j then v ⟨(i, j), h⟩
        else if h' : j < i then -v ⟨(j, i), h'⟩
        else 0,
      by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
        by_cases h1 : i < j <;> by_cases h2 : j < i
        · exact absurd (lt_trans h1 h2) (lt_irrefl _)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · rfl
    · exact (soLie_entry_symm X j i).symm
    · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      subst hij
      exact (soLie_diag_zero X i).symm
  right_inv v := by
    funext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private lemma finrank_soLie (n : ℕ) :
    Module.finrank ℝ (SoLie n) = Fintype.card { p : Fin n × Fin n // p.1 < p.2 } := by
  rw [LinearEquiv.finrank_eq (soLieEquiv n), Module.finrank_fintype_fun_eq_card]

private lemma finrank_soLie_7 : Module.finrank ℝ (SoLie 7) = 21 := by
  rw [finrank_soLie]
  decide

private lemma finrank_soLie_8 : Module.finrank ℝ (SoLie 8) = 28 := by
  rw [finrank_soLie]
  decide

private lemma finrank_soLie_9 : Module.finrank ℝ (SoLie 9) = 36 := by
  rw [finrank_soLie]
  decide

private lemma finrank_soLie_le_28 (m : ℕ) (hm : m ≤ 8) :
    Module.finrank ℝ (SoLie m) ≤ 28 := by
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [finrank_soLie]; decide)

private lemma soLie9_hom_eq_zero (m : ℕ) (hm : m ≤ 8) (φ : SoLieHom 9 m) (X : SoLie 9) :
    φ.toLinearMap X = 0 := by
  let I : Submodule ℝ (SoLie 9) := LinearMap.ker φ.toLinearMap
  have hI : IsSoLieIdeal I := by
    intro A B hB
    change φ.toLinearMap (soBracket A B) = 0
    rw [φ.map_bracket, show φ.toLinearMap B = 0 from hB]
    apply Subtype.ext
    change (φ.toLinearMap A).1 * 0 - 0 * (φ.toLinearMap A).1 = 0
    simp
  rcases soLie9_simple I hI with hbot | htop
  · exfalso
    have hinj : Function.Injective φ.toLinearMap := LinearMap.ker_eq_bot.mp hbot
    have : Module.Finite ℝ (SoLie m) := Module.Finite.equiv (soLieEquiv m).symm
    have hle : Module.finrank ℝ (SoLie 9) ≤ Module.finrank ℝ (SoLie m) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    have h9 := finrank_soLie_9
    have hm28 := finrank_soLie_le_28 m hm
    omega
  · have hmem : X ∈ I := htop.symm ▸ Submodule.mem_top
    exact hmem

end OMA.P_mo_489248

theorem OMA.solution : type_of% @OMA.S_mo_489248.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_489248.part1_unit_imag_aut
  · exact ⟨OMA.P_mo_489248.spin7Hom, OMA.P_mo_489248.spin7Hom_injective,
      OMA.P_mo_489248.spin7Hom_deriv⟩
  · refine ⟨OMA.P_mo_489248.soLie9_simple, OMA.P_mo_489248.soLie9_hom_eq_zero, ?_⟩
    intro φ₁ φ₂ X
    exact ⟨OMA.P_mo_489248.soLie9_hom_eq_zero 8 le_rfl φ₁ X,
      OMA.P_mo_489248.soLie9_hom_eq_zero 7 (by omega) φ₂ X⟩
  · exact ⟨OMA.P_mo_489248.finrank_soLie_7, OMA.P_mo_489248.finrank_soLie_8,
      OMA.P_mo_489248.finrank_soLie_9⟩
