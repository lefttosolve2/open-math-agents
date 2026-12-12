import OMAStatements.S_mo_83863
import Mathlib

-- Problem: mo-83863
-- Upstream: https://mathoverflow.net/questions/83863
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_83863

namespace OMA.Aux_mo_83863

theorem claim0 :
    ∀ {R : Type*} [CommRing R] (f g : R),
      let e1 : R × R × R × R := (1, 0, 0, 0)
      let ei : R × R × R × R := (0, 1, 0, 0)
      let ej : R × R × R × R := (0, 0, 1, 0)
      let ek : R × R × R × R := (0, 0, 0, 1)
      (∀ x y z, quatMul f g (quatMul f g x y) z = quatMul f g x (quatMul f g y z)) ∧
      (quatMul f g ei ei = (f, 0, 0, 0) ∧
       quatMul f g ej ej = (g, 0, 0, 0) ∧
       quatMul f g ei ej = ek ∧
       quatMul f g ej ei = (0, 0, 0, -1) ∧
       quatMul f g ek ek = (-(f * g), 0, 0, 0)) ∧
      (∀ x y, quatConj (quatMul f g x y) = quatMul f g (quatConj y) (quatConj x)) ∧
      (∀ x,
        let x2 := quatMul f g x x
        let tr := quatTrace x
        let nr := quatNorm f g x
        (x2.1 - tr * x.1 + nr, x2.2.1 - tr * x.2.1,
         x2.2.2.1 - tr * x.2.2.1, x2.2.2.2 - tr * x.2.2.2) = (0, 0, 0, 0)) ∧
      (∀ x y, quatNorm f g (quatMul f g x y) = quatNorm f g x * quatNorm f g y) ∧
      (quatTrace (quatMul f g e1 e1) * quatTrace (quatMul f g ei ei) *
       quatTrace (quatMul f g ej ej) * quatTrace (quatMul f g ek ek) = -16 * f ^ 2 * g ^ 2) := by
  intro R _ f g
  simp only [quatMul, quatConj, quatTrace, quatNorm, Prod.mk.injEq]
  repeat' first | constructor | (intro) | ring1

theorem claim1 :
    ∀ {R : Type*} [CommRing R] (u v g : R),
      (-16 * (v ^ 3 - u ^ 5) ^ 2 * g ^ 2 =
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (v ^ 3 - u ^ 5) g (0, 0, 0, 1) (0, 0, 0, 1))) ∧
      (-16 * (u - v) ^ 2 * (u + v) ^ 2 * (u ^ 2 + v ^ 2) ^ 2 * g ^ 2 =
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (1, 0, 0, 0) (1, 0, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 1, 0, 0) (0, 1, 0, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 1, 0) (0, 0, 1, 0)) *
        quatTrace (quatMul (u ^ 4 - v ^ 4) g (0, 0, 0, 1) (0, 0, 0, 1))) := by
  intro R _ u v g
  simp only [quatTrace, quatMul]
  constructor <;> ring

theorem claim2 :
    ∀ {R : Type*} [CommRing R] (f s : R),
      splitHom f s (1, 0, 0, 0) = (1, 0, 0, 1) ∧
      (∀ x y, splitHom f s (quatMul f (s ^ 2) x y) =
        mat2Mul (splitHom f s x) (splitHom f s y)) ∧
      (∀ x, mat2Trace (splitHom f s x) = quatTrace x) ∧
      (∀ x, mat2Det (splitHom f s x) = quatNorm f (s ^ 2) x) := by
  intro R _ f s
  simp only [splitHom, mat2Mul, mat2Trace, mat2Det, quatTrace, quatNorm, quatMul, Prod.mk.injEq]
  repeat' first | constructor | (intro) | ring1

theorem claim3 :
    ∀ {R : Type*} [CommRing R] (P P_inv : R × R × R × R) (φ : R → R),
      mat2Mul P P_inv = (1, 0, 0, 1) →
      mat2Mul P_inv P = (1, 0, 0, 1) →
      φ 1 = 1 →
      (∀ a b, φ (a + b) = φ a + φ b) →
      (∀ a b, φ (a * b) = φ a * φ b) →
      twistedConj P P_inv φ (1, 0, 0, 1) = (1, 0, 0, 1) ∧
      (∀ M N, twistedConj P P_inv φ M = M → twistedConj P P_inv φ N = N →
        twistedConj P P_inv φ (mat2Mul M N) = mat2Mul M N ∧
        twistedConj P P_inv φ (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2) =
          (M.1 + N.1, M.2.1 + N.2.1, M.2.2.1 + N.2.2.1, M.2.2.2 + N.2.2.2)) ∧
      (∀ M, twistedConj P P_inv φ M = M →
        φ (mat2Trace M) = mat2Trace M ∧ φ (mat2Det M) = mat2Det M) := by
  intro R _ P Q φ pq qp one add mul
  let F : R →+* R := { toFun := φ, map_one' := one, map_mul' := mul, map_add' := add, map_zero' := by simpa using (add 0 0).symm }
  let mapM (x : R × R × R × R) := (F x.1, F x.2.1, F x.2.2.1, F x.2.2.2)
  have assoc (x y z : R × R × R × R) :
      mat2Mul (mat2Mul x y) z = mat2Mul x (mat2Mul y z) := by
    simp only [mat2Mul, Prod.mk.injEq]
    repeat' first | constructor | ring1
  have left (x : R × R × R × R) : mat2Mul (1,0,0,1) x = x := by simp [mat2Mul]
  have right (x : R × R × R × R) : mat2Mul x (1,0,0,1) = x := by simp [mat2Mul]
  have det (x y : R × R × R × R) : mat2Det (mat2Mul x y) = mat2Det x * mat2Det y := by
    simp only [mat2Det, mat2Mul]
    ring
  have tr (x y : R × R × R × R) : mat2Trace (mat2Mul x y) = mat2Trace (mat2Mul y x) := by
    simp only [mat2Trace, mat2Mul]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change mat2Mul (mat2Mul P (F 1,F 0,F 0,F 1)) Q = _
    simp only [map_one, map_zero, right, pq]
  · intro M N hm hn
    constructor
    · have hmap : mapM (mat2Mul M N) = mat2Mul (mapM M) (mapM N) := by
        simp [mapM, mat2Mul]
      change mat2Mul (mat2Mul P (mapM (mat2Mul M N))) Q = _
      conv_rhs => rw [← hm, ← hn]
      change _ = mat2Mul (mat2Mul (mat2Mul P (mapM M)) Q)
        (mat2Mul (mat2Mul P (mapM N)) Q)
      rw [hmap, assoc (mat2Mul P (mapM M)) Q, ← assoc Q, ← assoc Q, qp, left]
      simp only [assoc]
    · change twistedConj P Q φ (M + N) = M + N
      calc
        _ = twistedConj P Q φ M + twistedConj P Q φ N := by
          simp only [twistedConj, mat2Mul, Prod.fst_add, Prod.snd_add, add,
            Prod.mk_add_mk, Prod.mk.injEq]
          repeat' first | constructor | ring1
        _ = _ := by rw [hm, hn]
  · intro M hm
    change mat2Mul (mat2Mul P (mapM M)) Q = M at hm
    constructor
    · calc
        _ = mat2Trace (mapM M) := add _ _
        _ = mat2Trace M := by
          conv_rhs => rw [← hm]
          rw [tr _ Q, ← assoc, qp, left]
    · calc
        _ = mat2Det (mapM M) := by
          change F (mat2Det M) = _
          simp [mapM, mat2Det]
        _ = mat2Det M := by
          conv_rhs => rw [← hm]
          rw [det, det, mul_right_comm, ← det, pq]
          simp [mat2Det]

theorem claim4 :
    ∀ {R : Type*} [CommRing R] (σ : R → R),
      σ 1 = 1 →
      (∀ a b, σ (a + b) = σ a + σ b) →
      (∀ a b, σ (a * b) = σ a * σ b) →
      (∀ M : R × R × R × R,
        twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ M = M ↔
          σ M.1 = M.1 ∧ σ M.2.1 = -M.2.1 ∧ σ M.2.2.1 = -M.2.2.1 ∧ σ M.2.2.2 = M.2.2.2) ∧
      (∀ (y f : R), σ y = -y → y ^ 2 = f →
        (∀ x w z, ramOrderMul f (ramOrderMul f x w) z = ramOrderMul f x (ramOrderMul f w z)) ∧
        (∀ x w : R × R × R × R,
          let emb (t : R × R × R × R) : R × R × R × R := (t.1, y * t.2.1, y * t.2.2.1, t.2.2.2)
          mat2Mul (emb x) (emb w) = emb (ramOrderMul f x w) ∧
          mat2Det (emb x) = x.1 * x.2.2.2 - f * x.2.1 * x.2.2.1 ∧
          (σ x.1 = x.1 → σ x.2.1 = x.2.1 → σ x.2.2.1 = x.2.2.1 → σ x.2.2.2 = x.2.2.2 →
            twistedConj (1, 0, 0, -1) (1, 0, 0, -1) σ (emb x) = emb x))) := by
  intro R _ σ _ _ mul
  constructor
  · rintro ⟨a,b,c,d⟩
    simp [twistedConj, mat2Mul, neg_eq_iff_eq_neg]
  intro y f hy hf
  subst f
  constructor
  · intro x w z
    simp only [ramOrderMul, Prod.mk.injEq]
    repeat' first | constructor | ring1
  intro x w
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [mat2Mul, ramOrderMul, Prod.mk.injEq]
    repeat' first | constructor | ring1
  · simp only [mat2Det]
    ring
  · intro a b c d
    simp [twistedConj, mat2Mul, mul, hy, a, b, c, d]

end OMA.Aux_mo_83863

open OMA.Aux_mo_83863

theorem OMA.solution : type_of% @OMA.S_mo_83863.main := by
  exact ⟨@claim0, @claim1, @claim2, @claim3, @claim4⟩
