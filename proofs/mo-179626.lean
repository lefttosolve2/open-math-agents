import OMAStatements.S_mo_179626
import Mathlib.Tactic.Ring

/-!
# Proof of Cubic Fields, $3$-Torsion Ideal Classes, and Order-$3$ Characters

Purely constructive proof (zero `Classical.choice`) of `OMA.S_mo_179626.main`:
1. Transitive $\mathrm{GL}_2(\mathbb{F}_3)$-action and stabilizer shear/scaling automorphisms
   showing every $\mathrm{Aut}((\mathbb{Z}/3\mathbb{Z})^2)$-equivariant map to characters
   vanishes on all non-zero elements.
2. $\mathrm{SL}_2$-invariance of `cubicDisc` and `sympPairing`, and exact characterization
   of $V^*(\mathbb{Z})$ as the $3$-dual lattice under `sympPairing`.
3. Hessian discriminant reflection $\mathrm{Disc}(H_f) = -3\,\mathrm{Disc}(f)$ and the
   Cayley--Eisenstein syzygy $J_f^2 + 27 D(f) f^2 = 4 H_f^3$ proved coefficient-by-coefficient.
4. Dual-lattice primitive scaling and the primitive syzygy $(J^*)^2 + D^* (f^*)^2 = 4 (H^*)^3$.
-/

namespace OMA.P_mo_179626

open OMA.S_mo_179626

/-! ### Section 1: Non-Existence of $\mathrm{Aut}(A)$-Equivariant Bijection for $A = (\mathbb{Z}/3\mathbb{Z})^2$ -/

private def z0 : Z3 := ⟨0, by decide⟩
private def z1 : Z3 := ⟨1, by decide⟩
private def z2 : Z3 := ⟨2, by decide⟩

private def z3Mul (x y : Z3) : Z3 := ⟨(x.val * y.val) % 3, Nat.mod_lt _ (by decide)⟩

private def linMap (a b c d : Z3) (u : Z3 × Z3) : Z3 × Z3 :=
  (z3Add (z3Mul a u.1) (z3Mul b u.2), z3Add (z3Mul c u.1) (z3Mul d u.2))

private def autShear : Z3PairAut where
  toFun := linMap z1 z1 z0 z1
  invFun := linMap z1 z2 z0 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autDiag2 : Z3PairAut where
  toFun := linMap z1 z0 z0 z2
  invFun := linMap z1 z0 z0 z2
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autNeg1 : Z3PairAut where
  toFun := linMap z2 z0 z0 z1
  invFun := linMap z2 z0 z0 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autSwap : Z3PairAut where
  toFun := linMap z0 z1 z1 z0
  invFun := linMap z0 z1 z1 z0
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autSwapNeg : Z3PairAut where
  toFun := linMap z0 z1 z2 z0
  invFun := linMap z0 z2 z1 z0
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autLow1 : Z3PairAut where
  toFun := linMap z1 z0 z1 z1
  invFun := linMap z1 z0 z2 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autLow2 : Z3PairAut where
  toFun := linMap z1 z0 z2 z1
  invFun := linMap z1 z0 z1 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autBoth2 : Z3PairAut where
  toFun := linMap z2 z0 z1 z1
  invFun := linMap z2 z0 z1 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autBoth22 : Z3PairAut where
  toFun := linMap z2 z0 z2 z1
  invFun := linMap z2 z0 z2 z1
  left_inv := by rintro ⟨x, y⟩; revert x y; decide
  right_inv := by rintro ⟨x, y⟩; revert x y; decide
  map_add := by rintro ⟨x1, y1⟩ ⟨x2, y2⟩; revert x1 y1 x2 y2; decide

private def autId : Z3PairAut where
  toFun := fun u => u
  invFun := fun u => u
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl

private lemma z3Add_eq_right (a b : Z3) (h : z3Add a b = b) : a = z0 := by
  revert a b h
  decide

private lemma z3Add_eq_self (a : Z3) (h : z3Add a a = a) : a = z0 := by
  revert a h
  decide

private lemma char_zero_of_basis (χ : Z3 × Z3 → Z3) (hχ : IsZ3Char χ)
    (h1 : χ (z1, z0) = z0) (h2 : χ (z0, z1) = z0) :
    ∀ w : Z3 × Z3, χ w = z0 := by
  have h00 : χ (z0, z0) = z0 := by
    have h := hχ (z0, z0) (z0, z0)
    have hpair : z3PairAdd (z0, z0) (z0, z0) = (z0, z0) := by decide
    rw [hpair] at h
    exact z3Add_eq_self _ h.symm
  have h20 : χ (z2, z0) = z0 := by
    have hpair : (z2, z0) = z3PairAdd (z1, z0) (z1, z0) := by decide
    rw [hpair, hχ, h1]
    decide
  have h02 : χ (z0, z2) = z0 := by
    have hpair : (z0, z2) = z3PairAdd (z0, z1) (z0, z1) := by decide
    rw [hpair, hχ, h2]
    decide
  have hpair_all : ∀ a b : Z3, (a, b) = z3PairAdd (a, z0) (z0, b) := by decide
  have hcol : ∀ a b : Z3, χ (a, z0) = z0 → χ (z0, b) = z0 → χ (a, b) = z0 := by
    intro a b ha hb
    rw [hpair_all a b, hχ, ha, hb]
    rfl
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hA : χ (⟨i, hi⟩, z0) = z0 := by
    match i, hi with
    | 0, _ => exact h00
    | 1, _ => exact h1
    | 2, _ => exact h20
  have hB : χ (z0, ⟨j, hj⟩) = z0 := by
    match j, hj with
    | 0, _ => exact h00
    | 1, _ => exact h2
    | 2, _ => exact h02
  exact hcol ⟨i, hi⟩ ⟨j, hj⟩ hA hB

private lemma exists_aut_from_e1 (v : Z3 × Z3) (hv : v ≠ (z0, z0)) :
    ∃ g : Z3PairAut, g.toFun (z1, z0) = v := by
  rcases v with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  match i, hi, j, hj with
  | 0, _, 0, _ => exact False.elim (hv rfl)
  | 1, _, 0, _ => exact ⟨autId, rfl⟩
  | 2, _, 0, _ => exact ⟨autNeg1, rfl⟩
  | 0, _, 1, _ => exact ⟨autSwap, rfl⟩
  | 0, _, 2, _ => exact ⟨autSwapNeg, rfl⟩
  | 1, _, 1, _ => exact ⟨autLow1, rfl⟩
  | 1, _, 2, _ => exact ⟨autLow2, rfl⟩
  | 2, _, 1, _ => exact ⟨autBoth2, rfl⟩
  | 2, _, 2, _ => exact ⟨autBoth22, rfl⟩

private lemma no_equivariant_map
    (Φ : (Z3 × Z3) → (Z3 × Z3 → Z3))
    (hchar : ∀ v, IsZ3Char (Φ v))
    (heq : ∀ (g : Z3PairAut) (v w : Z3 × Z3), Φ (g.toFun v) (g.toFun w) = Φ v w) :
    ∀ v w : Z3 × Z3, v ≠ (z0, z0) → Φ v w = z0 := by
  have he1_10 : Φ (z1, z0) (z1, z0) = z0 := by
    have h1 := heq autShear (z1, z0) (z0, z1)
    have hs1 : autShear.toFun (z1, z0) = (z1, z0) := by decide
    have hs2 : autShear.toFun (z0, z1) = z3PairAdd (z1, z0) (z0, z1) := by decide
    rw [hs1, hs2, hchar (z1, z0)] at h1
    exact z3Add_eq_right _ _ h1
  have he1_01 : Φ (z1, z0) (z0, z1) = z0 := by
    have h1 := heq autDiag2 (z1, z0) (z0, z1)
    have hd1 : autDiag2.toFun (z1, z0) = (z1, z0) := by decide
    have hd2 : autDiag2.toFun (z0, z1) = z3PairAdd (z0, z1) (z0, z1) := by decide
    rw [hd1, hd2, hchar (z1, z0)] at h1
    exact z3Add_eq_self _ h1
  have he1_all : ∀ w : Z3 × Z3, Φ (z1, z0) w = z0 :=
    char_zero_of_basis (Φ (z1, z0)) (hchar (z1, z0)) he1_10 he1_01
  intro v w hv
  obtain ⟨g, hg⟩ := exists_aut_from_e1 v hv
  have hstep := heq g (z1, z0) (g.invFun w)
  rw [hg, g.right_inv] at hstep
  rw [hstep]
  exact he1_all (g.invFun w)

/-! ### Section 2: Coefficient-by-Coefficient Syzygy Helpers -/

private lemma poly6_eq {R : Type} [CommRing R]
    (p0 p1 p2 p3 p4 p5 p6 q0 q1 q2 q3 q4 q5 q6 x y : R)
    (h0 : p0 = q0) (h1 : p1 = q1) (h2 : p2 = q2) (h3 : p3 = q3)
    (h4 : p4 = q4) (h5 : p5 = q5) (h6 : p6 = q6) :
    p0 * x ^ 6 + p1 * x ^ 5 * y + p2 * x ^ 4 * y ^ 2 + p3 * x ^ 3 * y ^ 3 +
      p4 * x ^ 2 * y ^ 4 + p5 * x * y ^ 5 + p6 * y ^ 6 =
    q0 * x ^ 6 + q1 * x ^ 5 * y + q2 * x ^ 4 * y ^ 2 + q3 * x ^ 3 * y ^ 3 +
      q4 * x ^ 2 * y ^ 4 + q5 * x * y ^ 5 + q6 * y ^ 6 := by
  rw [h0, h1, h2, h3, h4, h5, h6]

private lemma cayley_eisenstein_syzygy {R : Type} [CommRing R] (f : BinCubic R) (x y : R) :
    (jacobian f).eval x y ^ 2 + 27 * cubicDisc f * f.eval x y ^ 2 =
      4 * (hessian f).eval x y ^ 3 := by
  rcases f with ⟨a, b, c, d⟩
  set j0 : R := 27 * a ^ 2 * d - 9 * a * b * c + 2 * b ^ 3
  set j1 : R := 27 * a * b * d - 18 * a * c ^ 2 + 3 * b ^ 2 * c
  set j2 : R := -27 * a * c * d + 18 * b ^ 2 * d - 3 * b * c ^ 2
  set j3 : R := -27 * a * d ^ 2 + 9 * b * c * d - 2 * c ^ 3
  set D : R := b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d
  set A : R := b ^ 2 - 3 * a * c
  set B : R := b * c - 9 * a * d
  set C : R := c ^ 2 - 3 * b * d
  have hL : (j0 * x ^ 3 + j1 * x ^ 2 * y + j2 * x * y ^ 2 + j3 * y ^ 3) ^ 2 +
      27 * D * (a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3) ^ 2 =
      (j0 ^ 2 + 27 * D * a ^ 2) * x ^ 6 +
      (2 * j0 * j1 + 54 * D * a * b) * x ^ 5 * y +
      (j1 ^ 2 + 2 * j0 * j2 + 27 * D * (b ^ 2 + 2 * a * c)) * x ^ 4 * y ^ 2 +
      (2 * j0 * j3 + 2 * j1 * j2 + 54 * D * (a * d + b * c)) * x ^ 3 * y ^ 3 +
      (j2 ^ 2 + 2 * j1 * j3 + 27 * D * (c ^ 2 + 2 * b * d)) * x ^ 2 * y ^ 4 +
      (2 * j2 * j3 + 54 * D * c * d) * x * y ^ 5 +
      (j3 ^ 2 + 27 * D * d ^ 2) * y ^ 6 := by ring
  have hR : 4 * (A * x ^ 2 + B * x * y + C * y ^ 2) ^ 3 =
      (4 * A ^ 3) * x ^ 6 +
      (12 * A ^ 2 * B) * x ^ 5 * y +
      (12 * A * B ^ 2 + 12 * A ^ 2 * C) * x ^ 4 * y ^ 2 +
      (4 * B ^ 3 + 24 * A * B * C) * x ^ 3 * y ^ 3 +
      (12 * B ^ 2 * C + 12 * A * C ^ 2) * x ^ 2 * y ^ 4 +
      (12 * B * C ^ 2) * x * y ^ 5 +
      (4 * C ^ 3) * y ^ 6 := by ring
  change (j0 * x ^ 3 + j1 * x ^ 2 * y + j2 * x * y ^ 2 + j3 * y ^ 3) ^ 2 +
      27 * D * (a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3) ^ 2 =
      4 * (A * x ^ 2 + B * x * y + C * y ^ 2) ^ 3
  rw [hL, hR]
  exact poly6_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

private lemma dual_primitive_syzygy {R : Type} [CommRing R] (a b c d x y : R) :
    (dualJacobian a b c d).eval x y ^ 2 +
        dualDisc a b c d * (dualForm a b c d).eval x y ^ 2 =
      4 * (dualHessian a b c d).eval x y ^ 3 := by
  set j0 : R := a ^ 2 * d - 3 * a * b * c + 2 * b ^ 3
  set j1 : R := 3 * a * b * d - 6 * a * c ^ 2 + 3 * b ^ 2 * c
  set j2 : R := -3 * a * c * d + 6 * b ^ 2 * d - 3 * b * c ^ 2
  set j3 : R := -a * d ^ 2 + 3 * b * c * d - 2 * c ^ 3
  set D : R := 3 * b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - a ^ 2 * d ^ 2 + 6 * a * b * c * d
  set A : R := b ^ 2 - a * c
  set B : R := b * c - a * d
  set C : R := c ^ 2 - b * d
  have hL : (j0 * x ^ 3 + j1 * x ^ 2 * y + j2 * x * y ^ 2 + j3 * y ^ 3) ^ 2 +
      D * (a * x ^ 3 + (3 * b) * x ^ 2 * y + (3 * c) * x * y ^ 2 + d * y ^ 3) ^ 2 =
      (j0 ^ 2 + D * a ^ 2) * x ^ 6 +
      (2 * j0 * j1 + 6 * D * a * b) * x ^ 5 * y +
      (j1 ^ 2 + 2 * j0 * j2 + D * (9 * b ^ 2 + 6 * a * c)) * x ^ 4 * y ^ 2 +
      (2 * j0 * j3 + 2 * j1 * j2 + D * (2 * a * d + 18 * b * c)) * x ^ 3 * y ^ 3 +
      (j2 ^ 2 + 2 * j1 * j3 + D * (9 * c ^ 2 + 6 * b * d)) * x ^ 2 * y ^ 4 +
      (2 * j2 * j3 + 6 * D * c * d) * x * y ^ 5 +
      (j3 ^ 2 + D * d ^ 2) * y ^ 6 := by ring
  have hR : 4 * (A * x ^ 2 + B * x * y + C * y ^ 2) ^ 3 =
      (4 * A ^ 3) * x ^ 6 +
      (12 * A ^ 2 * B) * x ^ 5 * y +
      (12 * A * B ^ 2 + 12 * A ^ 2 * C) * x ^ 4 * y ^ 2 +
      (4 * B ^ 3 + 24 * A * B * C) * x ^ 3 * y ^ 3 +
      (12 * B ^ 2 * C + 12 * A * C ^ 2) * x ^ 2 * y ^ 4 +
      (12 * B * C ^ 2) * x * y ^ 5 +
      (4 * C ^ 3) * y ^ 6 := by ring
  change (j0 * x ^ 3 + j1 * x ^ 2 * y + j2 * x * y ^ 2 + j3 * y ^ 3) ^ 2 +
      D * (a * x ^ 3 + (3 * b) * x ^ 2 * y + (3 * c) * x * y ^ 2 + d * y ^ 3) ^ 2 =
      4 * (A * x ^ 2 + B * x * y + C * y ^ 2) ^ 3
  rw [hL, hR]
  exact poly6_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ x y
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

end OMA.P_mo_179626

theorem OMA.solution : type_of% @OMA.S_mo_179626.main := by
  open OMA.S_mo_179626 OMA.P_mo_179626 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ hchar heq v w hv
    exact no_equivariant_map Φ hchar heq v w hv
  · intro R _ f g x y
    simp only [BinCubic.eval, BinCubic.actS, BinCubic.actT, cubicDisc, sympPairing]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro g
    constructor
    · rintro ⟨⟨b0, hb⟩, ⟨c0, hc⟩⟩ f
      refine ⟨f.a * g.d - f.d * g.a - f.b * c0 + f.c * b0, ?_⟩
      simp only [sympPairing, hb, hc]
      ring
    · intro hall
      constructor
      · obtain ⟨k, hk⟩ := hall ⟨0, 0, 1, 0⟩
        refine ⟨k, ?_⟩
        simp only [sympPairing] at hk
        have h : g.b = 3 * (0 * g.d - 0 * g.a) - (0 * g.c - 1 * g.b) := by ring
        rw [h, hk]
      · obtain ⟨k, hk⟩ := hall ⟨0, 1, 0, 0⟩
        refine ⟨-k, ?_⟩
        simp only [sympPairing] at hk
        have h : g.c = -(3 * (0 * g.d - 0 * g.a) - (1 * g.c - 0 * g.b)) := by ring
        rw [h, hk]
        ring
  · intro a b c d
    simp only [dualForm, BinCubic.actS, BinCubic.actT]
    exact ⟨⟨-c, b, by ring, by ring⟩, ⟨a + b, a + 2 * b + c, by ring, by ring⟩⟩
  · intro R _ f x y
    refine ⟨?_, cayley_eisenstein_syzygy f x y⟩
    simp only [quadDisc, hessian, cubicDisc]
    ring
  · intro R _ a b c d x y
    refine ⟨?_, ?_, ?_, ?_, dual_primitive_syzygy a b c d x y⟩
    · simp only [cubicDisc, dualForm, dualDisc]; ring
    · simp only [hessian, dualForm, dualHessian, BinQuad.eval]; ring
    · simp only [quadDisc, dualHessian, dualDisc]; ring
    · simp only [jacobian, dualForm, dualJacobian, BinCubic.eval]; ring
