import OMAStatements.S_mo_264451
import Mathlib

-- Problem: mo-264451
-- Upstream: https://mathoverflow.net/questions/264451
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_264451
open OMA.S_mo_264451
variable {K V : Type} (R : CommRingHalf K) (E : InnerProdSpace R V)

abbrev ringK : CommRing K :=
  letI : Add K := ⟨R.add⟩
  letI : Mul K := ⟨R.mul⟩
  letI : Neg K := ⟨R.neg⟩
  letI : Zero K := ⟨R.zero⟩
  letI : One K := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul R.left_distrib

abbrev groupV : AddCommGroup V :=
  letI : Add V := ⟨E.add⟩
  letI : Zero V := ⟨E.zero⟩
  letI : Neg V := ⟨E.neg⟩
  { 
  add := E.add
  zero := E.zero
  neg := E.neg
  add_assoc := E.add_assoc
  add_comm := E.add_comm
  zero_add := E.zero_add
  add_zero v := (E.add_comm _ _).trans (E.zero_add v)
  neg_add_cancel v := (E.add_comm _ _).trans (E.add_neg v)
  nsmul := nsmulRec
  zsmul := zsmulRec }

theorem cancel (a : K) (h : R.neg a = a) : a = R.zero := by
  let _ := ringK R
  have hh : (1 + 1 : K) * R.half = 1 := R.two_mul_half
  have ha : a + a = 0 := by exact (congrArg (R.add a) h.symm).trans (R.add_neg a)
  change a = 0
  calc
    a = (1 + 1) * R.half * a := by rw [hh, one_mul]
    _ = R.half * (a + a) := by ring
    _ = 0 := by rw [ha, mul_zero]

theorem sumZero {n : ℕ} (f : Fin n → K) (h : ∀ i, f i = R.zero) : ksum R f = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ksum, ih _ (fun i => h i.castSucc), R.zero_add, h]

theorem part1 : (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      reflect E X X = X ∧
      (∀ Y, IsPerp E X Y → reflect E X Y = E.neg Y) ∧
      (∀ u v, reflect E X (E.add u v) = E.add (reflect E X u) (reflect E X v)) ∧
      (∀ a v, reflect E X (E.smul a v) = E.smul a (reflect E X v)) ∧
      (∀ v, reflect E X (reflect E X v) = v) ∧
      (∀ u v, E.g (reflect E X u) (reflect E X v) = E.g u v) ∧
      (∀ v, reflect E X v = v ↔ v = E.smul (E.g v X) X) ∧
      (∀ v, reflect E X v = E.neg v ↔ IsPerp E X v)) := by
  intro K V R E X hx
  let _ := ringK R
  let _ := groupV R E
  let _ : SMul K V := ⟨E.smul⟩
  let _ : Module K V := Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one
  change E.g X X = 1 at hx
  have ga (u v w : V) : E.g (u + v) w = E.g u w + E.g v w := E.g_add_left _ _ _
  have gs (a : K) (u v : V) : E.g (a • u) v = a * E.g u v := E.g_smul_left _ _ _
  have gn (u v : V) : E.g (-u) v = -E.g u v := by
    simpa using gs (-1) u v
  have rf (v : V) : reflect E X v = ((1 + 1 : K) * E.g v X) • X + -v := rfl
  have proj (v : V) : E.g (reflect E X v) X = E.g v X := by
    rw [rf, ga, gs, hx, gn]
    ring
  have hh : (1 + 1 : K) * R.half = 1 := R.two_mul_half
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rf, hx, mul_one, add_smul, one_smul, add_assoc, add_neg_cancel, add_zero]
  · intro y hy
    change E.g y X = 0 at hy
    rw [rf, hy, mul_zero, zero_smul, zero_add]
    rfl
  · intro u v
    change reflect E X (u + v) = reflect E X u + reflect E X v
    rw [rf, rf, rf, ga]
    module
  · intro a v
    change reflect E X (a • v) = a • reflect E X v
    rw [rf, rf, gs]
    module
  · intro v
    rw [rf, proj, rf]
    abel
  · intro u v
    rw [rf u, ga, gs, gn, E.g_symm X, proj, E.g_symm u (reflect E X v), rf, ga, gs, gn,
      E.g_symm X, E.g_symm v u]
    ring
  · intro v
    change reflect E X v = v ↔ v = E.g v X • X
    rw [rf, mul_smul, ← eq_sub_iff_add_eq, sub_neg_eq_add, ← one_smul K v]
    constructor
    · intro h
      have q := congrArg (fun w : V => R.half • w) h
      rw [← mul_smul, mul_comm, hh, one_smul, one_smul, ← two_smul K, ← mul_smul,
        mul_comm, one_add_one_eq_two.symm, hh, one_smul] at q
      simpa using q.symm
    · intro h
      rw [one_smul] at h
      rw [one_smul, add_smul, one_smul, ← h]
  · intro v
    constructor
    · intro h
      change reflect E X v = -v at h
      apply cancel R
      change -E.g v X = E.g v X
      rw [← gn, ← h, proj]
    · intro h
      change E.g v X = 0 at h
      rw [rf, h, mul_zero, zero_smul, zero_add]
      rfl

theorem nn (a : K) : R.neg (R.neg a) = a := by
  let _ := ringK R
  exact neg_neg a

theorem part2 : (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X : V),
      E.g X X = R.one →
      (∀ (Rm : AlgCurvature E), CurvInv (reflect E X) Rm →
        -- (2a) All odd-X^⊥ curvature components vanish
        (∀ Y₁ Y₂ Y₃, IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ →
          Rm.eval Y₁ Y₂ Y₃ X = R.zero ∧
          Rm.eval Y₁ Y₂ X Y₃ = R.zero ∧
          Rm.eval Y₁ X Y₂ Y₃ = R.zero ∧
          Rm.eval X Y₁ Y₂ Y₃ = R.zero) ∧
        -- (2b) X is a Ricci eigenvector: Ric(X, Y) = 0 for all Y ∈ X^⊥
        (∀ (n : Nat) (e : Fin (n + 1) → V),
          e ⟨0, by omega⟩ = X →
          (∀ i : Fin n, IsPerp E X (e i.succ)) →
          ∀ Y, IsPerp E X Y → ricci e Rm X Y = R.zero)) ∧
      -- (2c) All odd-X^⊥ components of ∇R vanish
      (∀ (DR : CovCurvDeriv E), DerivInv (reflect E X) DR →
        ∀ Y₀ Y₁ Y₂ Y₃ Y₄,
          IsPerp E X Y₀ → IsPerp E X Y₁ → IsPerp E X Y₂ → IsPerp E X Y₃ → IsPerp E X Y₄ →
          DR.eval Y₀ Y₁ Y₂ Y₃ Y₄ = R.zero ∧
          DR.eval X Y₁ Y₂ Y₃ X = R.zero ∧
          DR.eval Y₀ Y₁ X X Y₂ = R.zero)) := by
  intro K V R E X hx
  obtain ⟨fx, fp, _⟩ := part1 K V R E X hx
  constructor
  · intro T ht
    have odd : ∀ a b c, IsPerp E X a → IsPerp E X b → IsPerp E X c →
        T.eval a X b c = R.zero := by
      intro a b c ha hb hc
      apply cancel R
      simpa only [fx, fp a ha, fp b hb, fp c hc, T.neg_1, T.neg_3, T.neg_4, nn]
        using ht a X b c
    constructor
    · intro a b c ha hb hc
      refine ⟨?_, ?_, odd a b c ha hb hc, ?_⟩
      · rw [T.pair_symm, odd c a b hc ha hb]
      · apply cancel R
        simpa only [fx, fp a ha, fp b hb, fp c hc, T.neg_1, T.neg_2, T.neg_4, nn]
          using ht a b X c
      · apply cancel R
        simpa only [fx, fp a ha, fp b hb, fp c hc, T.neg_2, T.neg_3, T.neg_4, nn]
          using ht X a b c
    · intro n e he hp y hy
      apply sumZero
      intro i
      refine Fin.cases ?_ (fun j => odd _ _ _ (hp j) hy (hp j)) i
      change T.eval (e ⟨0, _⟩) X y (e ⟨0, _⟩) = R.zero
      rw [he]
      apply cancel R
      simpa only [fx, fp y hy, T.neg_3] using ht X X y X
  · intro T ht a b c d e ha hb hc hd he
    refine ⟨?_, ?_, ?_⟩ <;> apply cancel R
    · simpa only [fp a ha, fp b hb, fp c hc, fp d hd, fp e he,
        T.neg_1, T.neg_2, T.neg_3, T.neg_4, T.neg_5, nn] using ht a b c d e
    · simpa only [fx, fp b hb, fp c hc, fp d hd, T.neg_2, T.neg_3, T.neg_4, nn]
        using ht X b c d X
    · simpa only [fx, fp a ha, fp b hb, fp c hc, T.neg_1, T.neg_2, T.neg_5, nn]
        using ht a b X X c

theorem part3 : (∀ (K V : Type) (R : CommRingHalf K) (E : InnerProdSpace R V) (X nablaXX : V),
      E.g X X = R.one →
      reflect E X nablaXX = nablaXX →
      IsPerp E X nablaXX →
      nablaXX = E.zero) := by
  intro K V R E X v hx hf hp
  have h := ((part1 K V R E X hx).2.2.2.2.2.2.1 v).mp hf
  unfold IsPerp at hp
  rw [hp] at h
  let _ := ringK R
  let _ := groupV R E
  let _ : SMul K V := ⟨E.smul⟩
  let _ : Module K V := Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one
  exact h.trans (zero_smul K X)

theorem build (F : V → V) (B : V → V → K)
    (s : ∀ u v, B u v = B v u)
    (n : ∀ u v, B (E.neg u) v = R.neg (B u v))
    (i : ∀ u v, B (F u) (F v) = B u v) :
    ∃ T : AlgCurvature E, CurvInv F T ∧ ∀ u v w z,
      T.eval u v w z = R.add (R.mul (B u z) (B v w)) (R.neg (R.mul (B u w) (B v z))) := by
  let _ := ringK R
  have nl (u v : V) : B (E.neg u) v = -B u v := n u v
  have nr (u v : V) : B u (E.neg v) = -B u v := by rw [s, nl, s v u]
  let t (u v w z : V) := B u z * B v w + -(B u w * B v z)
  have neg (x : K) : R.neg x = -x := rfl
  have add (x y : K) : R.add x y = x + y := rfl
  have zero : R.zero = 0 := rfl
  refine ⟨{ eval := t
            neg_1 := ?_
            neg_2 := ?_
            neg_3 := ?_
            neg_4 := ?_
            skew_12 := ?_
            skew_34 := ?_
            pair_symm := ?_
            bianchi := ?_ }, ?_, fun _ _ _ _ => rfl⟩
  · intro u v w z
    simp only [t, nl, neg]
    ring
  · intro u v w z
    simp only [t, nl, neg]
    ring
  · intro u v w z
    simp only [t, nr, neg]
    ring
  · intro u v w z
    simp only [t, nr, neg]
    ring
  · intro u v w z
    unfold t
    rw [neg]
    ring
  · intro u v w z
    unfold t
    rw [neg]
    ring
  · intro u v w z
    unfold t
    rw [s w v, s z u, s w u, s z v]
    ring
  · intro u v w z
    simp only [t, add, zero]
    rw [s w u, s v u, s w v]
    ring
  · intro u v w z
    change t (F u) (F v) (F w) (F z) = t u v w z
    simp only [t, i]

theorem exampleTensor (a b : K) :
    ∃ T : AlgCurvature (vec3Space R), CurvInv (reflect (vec3Space R) (vec3E0 R)) T ∧
      T.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.mul a b ∧
      T.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.mul b b := by
  let _ := ringK R
  let B (u v : Vec3 K) := a * u.x * v.x + b * (u.y * v.y + u.z * v.z)
  let F := reflect (vec3Space R) (vec3E0 R)
  have zero : R.zero = 0 := rfl
  have one : R.one = 1 := rfl
  have neg (x : K) : R.neg x = -x := rfl
  have add (x y : K) : R.add x y = x + y := rfl
  have mul (x y : K) : R.mul x y = x * y := rfl
  have fx (v : Vec3 K) : F v = ⟨v.x, -v.y, -v.z⟩ := by
    simp only [F, reflect, vsub, vec3Space, vec3E0, add, mul, neg, zero, one]
    congr 1 <;> ring
  have s (u v : Vec3 K) : B u v = B v u := by unfold B; ring
  have n (u v : Vec3 K) : B ((vec3Space R).neg u) v = R.neg (B u v) := by
    simp only [B, vec3Space, neg]
    ring
  have i (u v : Vec3 K) : B (F u) (F v) = B u v := by
    rw [fx, fx]
    dsimp [B]
    ring
  obtain ⟨T, hi, ht⟩ := build R (vec3Space R) F B s n i
  refine ⟨T, hi, ?_, ?_⟩ <;>
    simp [ht, B, vec3E0, vec3E1, vec3E2, zero, one, neg, add, mul]

theorem part4 : (∀ (K : Type) (R : CommRingHalf K),
      R.one ≠ R.zero →
      ∃ (Rm0 Rm1 RmProd : AlgCurvature (vec3Space R)),
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm0 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) Rm1 ∧
        CurvInv (reflect (vec3Space R) (vec3E0 R)) RmProd ∧
        Rm0.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        Rm0.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero ∧
        Rm1.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one ∧
        Rm1.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        RmProd.eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero ∧
        RmProd.eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one ∧
        Rm0 ≠ Rm1 ∧ Rm0 ≠ RmProd ∧ Rm1 ≠ RmProd) := by
  intro K R h
  obtain ⟨A, ia, a, b⟩ := exampleTensor R R.zero R.zero
  obtain ⟨B, ib, c, d⟩ := exampleTensor R R.one R.one
  obtain ⟨C, ic, e, f⟩ := exampleTensor R R.zero R.one
  have z (x : K) : R.mul R.zero x = R.zero := by
    let _ := ringK R
    exact zero_mul x
  rw [z] at a b e
  rw [R.one_mul] at c d f
  refine ⟨A, B, C, ia, ib, ic, a, b, c, d, e, f, ?_, ?_, ?_⟩
  · intro eq
    rw [eq] at a
    exact h (c.symm.trans a)
  · intro eq
    rw [eq] at b
    exact h (f.symm.trans b)
  · intro eq
    rw [eq] at c
    exact h (c.symm.trans e)

end OMA.Aux_mo_264451

theorem OMA.solution : type_of% @OMA.S_mo_264451.main := by
  exact ⟨OMA.Aux_mo_264451.part1, OMA.Aux_mo_264451.part2,
    OMA.Aux_mo_264451.part3, OMA.Aux_mo_264451.part4⟩
