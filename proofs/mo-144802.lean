import OMAStatements.S_mo_144802

open scoped TensorProduct

namespace OMA.P_mo_144802

private lemma part1 (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V]
    (S : Set (V × V)) :
    let rS : TensorAlgebra k V → TensorAlgebra k V → Prop :=
      fun x y => ∃ p ∈ S,
        x = TensorAlgebra.ι k p.1 * TensorAlgebra.ι k p.2 -
          TensorAlgebra.ι k p.2 * TensorAlgebra.ι k p.1 ∧ y = 0
    let AS := RingQuot rS
    let b1T : TensorAlgebra k V ⊗[k] TensorAlgebra k V →ₗ[k] TensorAlgebra k V :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => a * b - b * a
              map_add' := fun b1 b2 => by simp [mul_add, add_mul]; abel
              map_smul' := fun c b => by
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
          map_add' := fun a1 a2 => by
            ext b; simp [mul_add, add_mul]; abel
          map_smul' := fun c a => by
            ext b
            simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    let b1S : AS ⊗[k] AS →ₗ[k] AS :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => a * b - b * a
              map_add' := fun b1 b2 => by simp [mul_add, add_mul]; abel
              map_smul' := fun c b => by
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
          map_add' := fun a1 a2 => by
            ext b; simp [mul_add, add_mul]; abel
          map_smul' := fun c a => by
            ext b
            simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    (∃ f : (TensorAlgebra k V ⧸ LinearMap.range b1T) →ₗ[k]
        (AS ⧸ LinearMap.range b1S),
      Function.Surjective f ∧
      ∀ x : TensorAlgebra k V,
        f (Submodule.Quotient.mk x) =
          Submodule.Quotient.mk (RingQuot.mkAlgHom k rS x)) ∧
    (S = Set.univ →
      (∀ a b : AS, a * b = b * a) ∧
      (∀ z : AS ⊗[k] AS, b1S z = 0) ∧
      Nonempty ((AS ⧸ LinearMap.range b1S) ≃ₗ[k] AS)) := by
  intro rS AS b1T b1S
  let q : TensorAlgebra k V →ₐ[k] AS := RingQuot.mkAlgHom k rS
  have hqb1 : ∀ z : TensorAlgebra k V ⊗[k] TensorAlgebra k V,
      q (b1T z) = b1S (TensorProduct.map q.toLinearMap q.toLinearMap z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [b1T, b1S, map_sub, map_mul]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  have hle : LinearMap.range b1T ≤
      LinearMap.ker ((Submodule.mkQ (LinearMap.range b1S)).comp q.toLinearMap) := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hqb1 z,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨TensorProduct.map q.toLinearMap q.toLinearMap z, rfl⟩
  let f : (TensorAlgebra k V ⧸ LinearMap.range b1T) →ₗ[k] (AS ⧸ LinearMap.range b1S) :=
    Submodule.liftQ (LinearMap.range b1T)
      ((Submodule.mkQ (LinearMap.range b1S)).comp q.toLinearMap) hle
  have hfsurj : Function.Surjective f := by
    intro y
    rcases Submodule.Quotient.mk_surjective _ y with ⟨a, rfl⟩
    rcases RingQuot.mkAlgHom_surjective k rS a with ⟨x, rfl⟩
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  refine ⟨⟨f, hfsurj, fun x => rfl⟩, ?_⟩
  intro hSuniv
  have hι_comm : ∀ u v : V,
      q (TensorAlgebra.ι k u) * q (TensorAlgebra.ι k v) =
        q (TensorAlgebra.ι k v) * q (TensorAlgebra.ι k u) := by
    intro u v
    have hrel : rS (TensorAlgebra.ι k u * TensorAlgebra.ι k v -
        TensorAlgebra.ι k v * TensorAlgebra.ι k u) 0 :=
      ⟨(u, v), by rw [hSuniv]; trivial, rfl, rfl⟩
    have h0 := RingQuot.mkAlgHom_rel k hrel
    change q (TensorAlgebra.ι k u * TensorAlgebra.ι k v -
        TensorAlgebra.ι k v * TensorAlgebra.ι k u) = q 0 at h0
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h0
    exact h0
  have hι_right : ∀ (u : V) (y : TensorAlgebra k V),
      q (TensorAlgebra.ι k u) * q y = q y * q (TensorAlgebra.ι k u) := by
    intro u y
    induction y using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes c (q (TensorAlgebra.ι k u))).symm
    | ι v => exact hι_comm u v
    | mul y1 y2 hy1 hy2 =>
      rw [map_mul, ← mul_assoc, hy1, mul_assoc, hy2, ← mul_assoc]
    | add y1 y2 hy1 hy2 =>
      rw [map_add, mul_add, add_mul, hy1, hy2]
  have hcomm : ∀ a b : AS, a * b = b * a := by
    intro a b
    rcases RingQuot.mkAlgHom_surjective k rS a with ⟨x, rfl⟩
    rcases RingQuot.mkAlgHom_surjective k rS b with ⟨y, rfl⟩
    induction x using TensorAlgebra.induction with
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact Algebra.commutes c (q y)
    | ι u => exact hι_right u y
    | mul x1 x2 hx1 hx2 =>
      rw [map_mul, mul_assoc, hx2, ← mul_assoc, hx1, mul_assoc]
    | add x1 x2 hx1 hx2 =>
      rw [map_add, add_mul, mul_add, hx1, hx2]
  have hb1S : ∀ z : AS ⊗[k] AS, b1S z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [b1S, hcomm a b]
    | add x y hx hy =>
      simp [map_add, hx, hy]
  have hbot : LinearMap.range b1S = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨z, rfl⟩
    simp [hb1S z]
  exact ⟨hcomm, hb1S, ⟨Submodule.quotEquivOfEqBot _ hbot⟩⟩

private lemma single_1000_mul_coeff {k : Type} [Field k]
    (f : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) :
    (AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k) * f).coeff (a, b, c, d) =
      if a = 0 then 0 else f.coeff (a - 1, b, c, d) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2]
    cases a <;> simp
  | single t r =>
    rcases t with ⟨t1, t2, t3, t4⟩
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    cases a with
    | zero =>
      simp only [↓reduceIte, Prod.mk_add_mk, Prod.mk.injEq, zero_add]
      rw [if_neg]; intro h; omega
    | succ a' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq,
        zero_add]
      have hiff : (1 + t1 = a' + 1 ∧ t2 = b ∧ t3 = c ∧ t4 = d) ↔
          (t1 = a' ∧ t2 = b ∧ t3 = c ∧ t4 = d) := by omega
      simp [hiff]

private lemma single_0100_mul_coeff {k : Type} [Field k]
    (f : AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) :
    (AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k) * f).coeff (a, b, c, d) =
      if b = 0 then 0 else f.coeff (a, b - 1, c, d) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f1 f2 h1 h2 =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2]
    cases b <;> simp
  | single t r =>
    rcases t with ⟨t1, t2, t3, t4⟩
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    cases b with
    | zero =>
      simp only [↓reduceIte, Prod.mk_add_mk, Prod.mk.injEq, zero_add]
      rw [if_neg]; intro h; omega
    | succ b' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Prod.mk_add_mk, Prod.mk.injEq,
        zero_add]
      have hiff : (t1 = a ∧ 1 + t2 = b' + 1 ∧ t3 = c ∧ t4 = d) ↔
          (t1 = a ∧ t2 = b' ∧ t3 = c ∧ t4 = d) := by omega
      simp [hiff]

private lemma part2 (k : Type) [Field k] :
    let V2 := Fin 2 → k
    let e0 : V2 := Pi.single (0 : Fin 2) (1 : k)
    let e1 : V2 := Pi.single (1 : Fin 2) (1 : k)
    let r2 : TensorAlgebra k V2 → TensorAlgebra k V2 → Prop :=
      fun x y =>
        x = TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
          TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0 ∧ y = 0
    let P := AddMonoidAlgebra k (ℕ × ℕ)
    let Pe := AddMonoidAlgebra k (ℕ × ℕ × ℕ × ℕ)
    let μAlg : Pe →ₐ[k] P :=
      AddMonoidAlgebra.mapDomainAlgHom k k
        { toFun := fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.2.1, t.2.1 + t.2.2.2)
          map_zero' := rfl
          map_add' := fun x y => by ext <;> dsimp <;> omega }
    let μ : Pe →ₗ[k] P := μAlg.toLinearMap
    let sx : Pe :=
      AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k) -
        AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)
    let sy : Pe :=
      AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k) -
        AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)
    let d1 : Pe × Pe →ₗ[k] Pe :=
      { toFun := fun uv => sx * uv.1 + sy * uv.2
        map_add' := fun u v => by simp [mul_add]; abel
        map_smul' := fun c uv => by
          simp [Algebra.mul_smul_comm, smul_add] }
    let d2 : Pe →ₗ[k] Pe × Pe :=
      { toFun := fun w => (-sy * w, sx * w)
        map_add' := fun w1 w2 => by ext <;> simp [mul_add]
        map_smul' := fun c w => by
          ext <;> simp [Algebra.mul_smul_comm] }
    let d1bar : P × P →ₗ[k] P :=
      { toFun := fun uv => μ sx * uv.1 + μ sy * uv.2
        map_add' := fun u v => by simp [mul_add]; abel
        map_smul' := fun c uv => by
          simp [Algebra.mul_smul_comm, smul_add] }
    let d2bar : P →ₗ[k] P × P :=
      { toFun := fun w => (-μ sy * w, μ sx * w)
        map_add' := fun w1 w2 => by ext <;> simp [mul_add]
        map_smul' := fun c w => by
          ext <;> simp [Algebra.mul_smul_comm] }
    Nonempty (RingQuot r2 ≃ₐ[k] P) ∧
    Function.Surjective μ ∧
    LinearMap.ker μ = LinearMap.range d1 ∧
    LinearMap.ker d1 = LinearMap.range d2 ∧
    Function.Injective d2 ∧
    (∀ uv, d1bar uv = 0) ∧
    (∀ w, d2bar w = 0) ∧
    Nonempty ((P ⧸ LinearMap.range d1bar) ≃ₗ[k] P) ∧
    Nonempty ((LinearMap.ker d1bar ⧸
      (LinearMap.range d2bar).comap (LinearMap.ker d1bar).subtype) ≃ₗ[k] (P × P)) ∧
    Nonempty (LinearMap.ker d2bar ≃ₗ[k] P) := by
  intro V2 e0 e1 r2 P Pe μAlg μ sx sy d1 d2 d1bar d2bar
  -- 2a: RingQuot r2 ≃ₐ[k] P
  let X : P := AddMonoidAlgebra.single (1, 0) (1 : k)
  let Y : P := AddMonoidAlgebra.single (0, 1) (1 : k)
  let linToP : V2 →ₗ[k] P :=
    { toFun := fun v => v 0 • X + v 1 • Y
      map_add' := fun u v => by
        change (u 0 + v 0) • X + (u 1 + v 1) • Y = (u 0 • X + u 1 • Y) + (v 0 • X + v 1 • Y)
        rw [add_smul, add_smul]; abel
      map_smul' := fun c v => by
        change (c * v 0) • X + (c * v 1) • Y = c • (v 0 • X + v 1 • Y)
        rw [smul_add, mul_smul, mul_smul] }
  let φT : TensorAlgebra k V2 →ₐ[k] P := TensorAlgebra.lift k linToP
  have hφT_e0 : φT (TensorAlgebra.ι k e0) = X := by
    simp [φT, linToP, e0]
  have hφT_e1 : φT (TensorAlgebra.ι k e1) = Y := by
    simp [φT, linToP, e1]
  have hφT_rel : ∀ x y, r2 x y → φT x = φT y := by
    rintro x y ⟨rfl, rfl⟩
    rw [map_sub, map_mul, map_mul, map_zero, hφT_e0, hφT_e1, mul_comm X Y, sub_self]
  let toP : RingQuot r2 →ₐ[k] P := RingQuot.liftAlgHom k ⟨φT, hφT_rel⟩
  let q2 : TensorAlgebra k V2 →ₐ[k] RingQuot r2 := RingQuot.mkAlgHom k r2
  let xA : RingQuot r2 := q2 (TensorAlgebra.ι k e0)
  let yA : RingQuot r2 := q2 (TensorAlgebra.ι k e1)
  have hxyA : Commute xA yA := by
    have hrel : r2 (TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
        TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0) 0 := ⟨rfl, rfl⟩
    have h0 := RingQuot.mkAlgHom_rel k hrel
    change q2 (TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
      TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0) = q2 0 at h0
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h0
    exact h0
  let monFromP : Multiplicative (ℕ × ℕ) →* RingQuot r2 :=
    { toFun := fun m => xA ^ (Multiplicative.toAdd m).1 * yA ^ (Multiplicative.toAdd m).2
      map_one' := by simp
      map_mul' := fun m1 m2 => by
        change xA ^ ((Multiplicative.toAdd m1).1 + (Multiplicative.toAdd m2).1) *
            yA ^ ((Multiplicative.toAdd m1).2 + (Multiplicative.toAdd m2).2) =
          (xA ^ (Multiplicative.toAdd m1).1 * yA ^ (Multiplicative.toAdd m1).2) *
            (xA ^ (Multiplicative.toAdd m2).1 * yA ^ (Multiplicative.toAdd m2).2)
        rw [pow_add, pow_add]
        have hc := (hxyA.pow_left (Multiplicative.toAdd m2).1).pow_right
          (Multiplicative.toAdd m1).2
        calc
          xA ^ (Multiplicative.toAdd m1).1 * xA ^ (Multiplicative.toAdd m2).1 *
              (yA ^ (Multiplicative.toAdd m1).2 * yA ^ (Multiplicative.toAdd m2).2)
            = xA ^ (Multiplicative.toAdd m1).1 *
                (xA ^ (Multiplicative.toAdd m2).1 * yA ^ (Multiplicative.toAdd m1).2) *
                yA ^ (Multiplicative.toAdd m2).2 := by simp [mul_assoc]
          _ = xA ^ (Multiplicative.toAdd m1).1 *
                (yA ^ (Multiplicative.toAdd m1).2 * xA ^ (Multiplicative.toAdd m2).1) *
                yA ^ (Multiplicative.toAdd m2).2 := by rw [hc.eq]
          _ = (xA ^ (Multiplicative.toAdd m1).1 * yA ^ (Multiplicative.toAdd m1).2) *
                (xA ^ (Multiplicative.toAdd m2).1 * yA ^ (Multiplicative.toAdd m2).2) := by
                simp [mul_assoc] }
  let fromP : P →ₐ[k] RingQuot r2 := AddMonoidAlgebra.lift k (RingQuot r2) (ℕ × ℕ) monFromP
  have hfromP_single : ∀ (a b : ℕ) (r : k),
      fromP (AddMonoidAlgebra.single (a, b) r) = r • (xA ^ a * yA ^ b) := by
    intro a b r
    change AddMonoidAlgebra.lift k (RingQuot r2) (ℕ × ℕ) monFromP
      (AddMonoidAlgebra.single (a, b) r) = r • (xA ^ a * yA ^ b)
    rw [AddMonoidAlgebra.lift_single]
    rfl
  have hfromP_X : fromP X = xA := by
    dsimp [X]; rw [hfromP_single]; simp
  have hfromP_Y : fromP Y = yA := by
    dsimp [Y]; rw [hfromP_single]; simp
  have htoP_xA : toP xA = X := by
    change RingQuot.liftAlgHom k ⟨φT, hφT_rel⟩ (RingQuot.mkAlgHom k r2 (TensorAlgebra.ι k e0)) = X
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hφT_e0]
  have htoP_yA : toP yA = Y := by
    change RingQuot.liftAlgHom k ⟨φT, hφT_rel⟩ (RingQuot.mkAlgHom k r2 (TensorAlgebra.ι k e1)) = Y
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hφT_e1]
  have hleft : Function.LeftInverse fromP toP := by
    intro a
    rcases RingQuot.mkAlgHom_surjective k r2 a with ⟨t, rfl⟩
    change (fromP.comp (toP.comp q2)) t = q2 t
    have hcomp : fromP.comp (toP.comp q2) = q2 := by
      apply TensorAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i
        fin_cases i <;> change v _ = v 0 * e0 _ + v 1 * e1 _ <;> simp [e0, e1]
      rw [hv]
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        map_add, map_smul]
      rw [show q2 (TensorAlgebra.ι k e0) = xA from rfl,
        show q2 (TensorAlgebra.ι k e1) = yA from rfl,
        htoP_xA, htoP_yA, hfromP_X, hfromP_Y]
    exact congrFun (congrArg DFunLike.coe hcomp) t
  have hXa : ∀ a : ℕ, X ^ a = AddMonoidAlgebra.single (a, 0) (1 : k) := by
    intro a
    induction a with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
  have hYb : ∀ b : ℕ, Y ^ b = AddMonoidAlgebra.single (0, b) (1 : k) := by
    intro b
    induction b with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
  have hright : Function.RightInverse fromP toP := by
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p1 p2 h1 h2 => simp [map_add, h1, h2]
    | single t r =>
      rcases t with ⟨a, b⟩
      rw [hfromP_single, map_smul, map_mul, map_pow, map_pow, htoP_xA, htoP_yA, hXa a, hYb b,
        AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single]
      simp
  have hequivP : Nonempty (RingQuot r2 ≃ₐ[k] P) :=
    ⟨AlgEquiv.ofAlgHom toP fromP (AlgHom.ext hright) (AlgHom.ext hleft)⟩
  -- 2b: Exactness of Koszul resolution via change of variables Φ, Ψ : Pe →ₐ[k] Pe
  let X1 : Pe := AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k)
  let Y1 : Pe := AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k)
  let X2 : Pe := AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)
  let Y2 : Pe := AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)
  have hsingle_prod : ∀ (a b c d : ℕ),
      AddMonoidAlgebra.single (a, b, c, d) (1 : k) = X1 ^ a * Y1 ^ b * X2 ^ c * Y2 ^ d := by
    intro a b c d
    have h1 : X1 ^ a = AddMonoidAlgebra.single (a, 0, 0, 0) (1 : k) := by
      induction a with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
    have h2 : Y1 ^ b = AddMonoidAlgebra.single (0, b, 0, 0) (1 : k) := by
      induction b with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
    have h3 : X2 ^ c = AddMonoidAlgebra.single (0, 0, c, 0) (1 : k) := by
      induction c with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
    have h4 : Y2 ^ d = AddMonoidAlgebra.single (0, 0, 0, d) (1 : k) := by
      induction d with
      | zero => rfl
      | succ n ih => rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single]; simp
    rw [h1, h2, h3, h4, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single]
    simp
  let monΦ : Multiplicative (ℕ × ℕ × ℕ × ℕ) →* Pe :=
    { toFun := fun m =>
        let t := Multiplicative.toAdd m
        (X1 + X2) ^ t.1 * (Y1 + Y2) ^ t.2.1 * X2 ^ t.2.2.1 * Y2 ^ t.2.2.2
      map_one' := by simp
      map_mul' := fun m1 m2 => by
        dsimp
        rw [pow_add, pow_add, pow_add, pow_add]
        ring }
  let monΨ : Multiplicative (ℕ × ℕ × ℕ × ℕ) →* Pe :=
    { toFun := fun m =>
        let t := Multiplicative.toAdd m
        (X1 - X2) ^ t.1 * (Y1 - Y2) ^ t.2.1 * X2 ^ t.2.2.1 * Y2 ^ t.2.2.2
      map_one' := by simp
      map_mul' := fun m1 m2 => by
        dsimp
        rw [pow_add, pow_add, pow_add, pow_add]
        ring }
  let Φ : Pe →ₐ[k] Pe := AddMonoidAlgebra.lift k Pe (ℕ × ℕ × ℕ × ℕ) monΦ
  let Ψ : Pe →ₐ[k] Pe := AddMonoidAlgebra.lift k Pe (ℕ × ℕ × ℕ × ℕ) monΨ
  have hΦ_single : ∀ (a b c d : ℕ) (r : k),
      Φ (AddMonoidAlgebra.single (a, b, c, d) r) =
        r • ((X1 + X2) ^ a * (Y1 + Y2) ^ b * X2 ^ c * Y2 ^ d) := by
    intro a b c d r
    change AddMonoidAlgebra.lift k Pe (ℕ × ℕ × ℕ × ℕ) monΦ
      (AddMonoidAlgebra.single (a, b, c, d) r) = _
    rw [AddMonoidAlgebra.lift_single]
    rfl
  have hΨ_single : ∀ (a b c d : ℕ) (r : k),
      Ψ (AddMonoidAlgebra.single (a, b, c, d) r) =
        r • ((X1 - X2) ^ a * (Y1 - Y2) ^ b * X2 ^ c * Y2 ^ d) := by
    intro a b c d r
    change AddMonoidAlgebra.lift k Pe (ℕ × ℕ × ℕ × ℕ) monΨ
      (AddMonoidAlgebra.single (a, b, c, d) r) = _
    rw [AddMonoidAlgebra.lift_single]
    rfl
  have hΦX1 : Φ X1 = X1 + X2 := by
    change Φ (AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k)) = X1 + X2
    rw [hΦ_single]; simp
  have hΦY1 : Φ Y1 = Y1 + Y2 := by
    change Φ (AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k)) = Y1 + Y2
    rw [hΦ_single]; simp
  have hΦX2 : Φ X2 = X2 := by
    change Φ (AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)) = X2
    rw [hΦ_single]; simp
  have hΦY2 : Φ Y2 = Y2 := by
    change Φ (AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)) = Y2
    rw [hΦ_single]; simp
  have hΨX1 : Ψ X1 = X1 - X2 := by
    change Ψ (AddMonoidAlgebra.single (1, 0, 0, 0) (1 : k)) = X1 - X2
    rw [hΨ_single]; simp
  have hΨY1 : Ψ Y1 = Y1 - Y2 := by
    change Ψ (AddMonoidAlgebra.single (0, 1, 0, 0) (1 : k)) = Y1 - Y2
    rw [hΨ_single]; simp
  have hΨX2 : Ψ X2 = X2 := by
    change Ψ (AddMonoidAlgebra.single (0, 0, 1, 0) (1 : k)) = X2
    rw [hΨ_single]; simp
  have hΨY2 : Ψ Y2 = Y2 := by
    change Ψ (AddMonoidAlgebra.single (0, 0, 0, 1) (1 : k)) = Y2
    rw [hΨ_single]; simp
  have hΦsx : Φ sx = X1 := by
    change Φ (X1 - X2) = X1
    rw [map_sub, hΦX1, hΦX2, add_sub_cancel_right]
  have hΦsy : Φ sy = Y1 := by
    change Φ (Y1 - Y2) = Y1
    rw [map_sub, hΦY1, hΦY2, add_sub_cancel_right]
  have hΨX1_sx : Ψ X1 = sx := hΨX1
  have hΨY1_sy : Ψ Y1 = sy := hΨY1
  have hΨΦ : ∀ f : Pe, Ψ (Φ f) = f := by
    intro f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f1 f2 h1 h2 => simp [map_add, h1, h2]
    | single t r =>
      rcases t with ⟨a, b, c, d⟩
      rw [hΦ_single, map_smul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
        map_add, map_add, hΨX1, hΨY1, hΨX2, hΨY2, sub_add_cancel, sub_add_cancel,
        ← hsingle_prod a b c d, AddMonoidAlgebra.smul_single]
      simp
  have hμAlg_single : ∀ (a b c d : ℕ) (r : k),
      μAlg (AddMonoidAlgebra.single (a, b, c, d) r) = AddMonoidAlgebra.single (a + c, b + d) r := by
    intro a b c d r
    change AddMonoidAlgebra.mapDomain
      (fun t : ℕ × ℕ × ℕ × ℕ => (t.1 + t.2.2.1, t.2.1 + t.2.2.2))
      (AddMonoidAlgebra.single (a, b, c, d) r) = AddMonoidAlgebra.single (a + c, b + d) r
    exact AddMonoidAlgebra.mapDomain_single
  have hμsx : μ sx = 0 := by
    change μAlg (X1 - X2) = 0
    rw [map_sub]
    dsimp [X1, X2]
    rw [hμAlg_single, hμAlg_single]
    simp
  have hμsy : μ sy = 0 := by
    change μAlg (Y1 - Y2) = 0
    rw [map_sub]
    dsimp [Y1, Y2]
    rw [hμAlg_single, hμAlg_single]
    simp
  -- Surjectivity of μ
  have hμ_surj : Function.Surjective μ := by
    intro p
    refine ⟨AddMonoidAlgebra.mapDomain (fun t : ℕ × ℕ => (0, 0, t.1, t.2)) p, ?_⟩
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp [AddMonoidAlgebra.mapDomain_zero]
    | add p1 p2 h1 h2 =>
      rw [AddMonoidAlgebra.mapDomain_add, map_add, h1, h2]
    | single t r =>
      rcases t with ⟨a, b⟩
      rw [AddMonoidAlgebra.mapDomain_single]
      change μAlg (AddMonoidAlgebra.single (0, 0, a, b) r) = AddMonoidAlgebra.single (a, b) r
      rw [hμAlg_single]
      simp
  -- Evaluate μAlg (Ψ g) explicitly
  have hμΨ_single : ∀ (t : ℕ × ℕ × ℕ × ℕ) (r : k),
      μAlg (Ψ (AddMonoidAlgebra.single t r)) =
        if t.1 = 0 ∧ t.2.1 = 0 then AddMonoidAlgebra.single (t.2.2.1, t.2.2.2) r else 0 := by
    rintro ⟨a, b, c, d⟩ r
    rw [hΨ_single, map_smul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    change r • ((μ sx) ^ a * (μ sy) ^ b * (μAlg X2) ^ c * (μAlg Y2) ^ d) = _
    rw [hμsx, hμsy]
    cases a with
    | zero =>
      cases b with
      | zero =>
        simp only [pow_zero, one_mul, and_self, ↓reduceIte]
        have hX2 : μAlg X2 = X := by dsimp [X2, X]; rw [hμAlg_single]
        have hY2 : μAlg Y2 = Y := by dsimp [Y2, Y]; rw [hμAlg_single]
        rw [hX2, hY2, hXa c, hYb d, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single]
        simp
      | succ b' =>
        simp [zero_pow (Nat.succ_ne_zero b')]
    | succ a' =>
      simp [zero_pow (Nat.succ_ne_zero a')]
  have hμΨ_coeff : ∀ (g : Pe) (c d : ℕ), (μAlg (Ψ g)).coeff (c, d) = g.coeff (0, 0, c, d) := by
    intro g c d
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g1 g2 h1 h2 =>
      rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    | single t r =>
      rw [hμΨ_single t r]
      rcases t with ⟨a, b, c0, d0⟩
      by_cases hab : a = 0 ∧ b = 0
      · rcases hab with ⟨rfl, rfl⟩
        simp only [and_self, ↓reduceIte, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hcd : (c0, d0) = (c, d)
        · rcases hcd with ⟨rfl, rfl⟩; simp
        · have hne : (0, 0, c0, d0) ≠ (0, 0, c, d) := fun h => by
            apply hcd
            ext
            · exact congrArg (fun p => p.2.2.1) h
            · exact congrArg (fun p => p.2.2.2) h
          simp [hcd, hne]
      · simp only [hab, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
          AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        have hne : (a, b, c0, d0) ≠ (0, 0, c, d) := fun h => by
          apply hab
          exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        simp [hne]
  -- ker μ = range d1
  have hkerμ : LinearMap.ker μ = LinearMap.range d1 := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      let g : Pe := Φ f
      have hg0 : ∀ c d : ℕ, g.coeff (0, 0, c, d) = 0 := by
        intro c d
        rw [← hμΨ_coeff g c d, show Ψ g = f from hΨΦ f]
        change (μ f).coeff (c, d) = 0
        rw [hf]; rfl
      let u' : Pe := g.coeff.sum fun t r =>
        if 0 < t.1 then AddMonoidAlgebra.single (t.1 - 1, t.2.1, t.2.2.1, t.2.2.2) r else 0
      let v' : Pe := g.coeff.sum fun t r =>
        if t.1 = 0 ∧ 0 < t.2.1 then
          AddMonoidAlgebra.single (0, t.2.1 - 1, t.2.2.1, t.2.2.2) r
        else 0
      have hsplit : X1 * u' + Y1 * v' = g := by
        have hu1 : X1 * u' = g.coeff.sum fun t r =>
            if 0 < t.1 then AddMonoidAlgebra.single t r else 0 := by
          dsimp [u']
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun t _ => ?_
          by_cases ht1 : 0 < t.1
          · rw [if_pos ht1, if_pos ht1, AddMonoidAlgebra.single_mul_single, one_mul]
            congr 1
            rcases t with ⟨t1, t2, t3, t4⟩
            ext <;> dsimp at ht1 ⊢ <;> omega
          · rw [if_neg ht1, if_neg ht1, mul_zero]
        have hv1 : Y1 * v' = g.coeff.sum fun t r =>
            if t.1 = 0 ∧ 0 < t.2.1 then AddMonoidAlgebra.single t r else 0 := by
          dsimp [v']
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun t _ => ?_
          by_cases ht : t.1 = 0 ∧ 0 < t.2.1
          · rw [if_pos ht, if_pos ht, AddMonoidAlgebra.single_mul_single, one_mul]
            congr 1
            rcases t with ⟨t1, t2, t3, t4⟩
            rcases ht with ⟨ht1, ht2⟩
            ext <;> dsimp at ht1 ht2 ⊢ <;> omega
          · rw [if_neg ht, if_neg ht, mul_zero]
        rw [hu1, hv1]
        have hsum_add : (g.coeff.sum fun t r => if 0 < t.1 then AddMonoidAlgebra.single t r else 0) +
            (g.coeff.sum fun t r => if t.1 = 0 ∧ 0 < t.2.1 then AddMonoidAlgebra.single t r else 0) =
            g.coeff.sum AddMonoidAlgebra.single := by
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun t ht => ?_
          rcases t with ⟨t1, t2, t3, t4⟩
          dsimp
          cases t1 with
          | zero =>
            cases t2 with
            | zero =>
              exfalso
              exact Finsupp.mem_support_iff.mp ht (hg0 t3 t4)
            | succ b' => simp
          | succ a' => simp
        rw [hsum_add]
        exact AddMonoidAlgebra.sum_coeff_single g
      refine ⟨(Ψ u', Ψ v'), ?_⟩
      change sx * Ψ u' + sy * Ψ v' = f
      rw [← hΨX1_sx, ← hΨY1_sy, ← map_mul, ← map_mul, ← map_add, hsplit, hΨΦ f]
    · rintro _ ⟨⟨u, v⟩, rfl⟩
      rw [LinearMap.mem_ker]
      change μAlg (sx * u + sy * v) = 0
      rw [map_add, map_mul, map_mul]
      change μ sx * μAlg u + μ sy * μAlg v = 0
      rw [hμsx, hμsy, zero_mul, zero_mul, add_zero]
  -- ker d1 = range d2
  have hkerd1 : LinearMap.ker d1 = LinearMap.range d2 := by
    apply le_antisymm
    · rintro ⟨u, v⟩ huv
      rw [LinearMap.mem_ker] at huv
      change sx * u + sy * v = 0 at huv
      let u' : Pe := Φ u
      let v' : Pe := Φ v
      have hrel : X1 * u' + Y1 * v' = 0 := by
        have h := congrArg Φ huv
        rw [map_add, map_mul, map_mul, map_zero, hΦsx, hΦsy] at h
        exact h
      have hrel_pt : ∀ a b c d : ℕ,
          (if a = 0 then 0 else u'.coeff (a - 1, b, c, d)) +
          (if b = 0 then 0 else v'.coeff (a, b - 1, c, d)) = 0 := by
        intro a b c d
        have h := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hrel)) (a, b, c, d)
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, single_1000_mul_coeff,
          single_0100_mul_coeff] at h
        exact h
      have hu0 : ∀ a c d : ℕ, u'.coeff (a, 0, c, d) = 0 := by
        intro a c d
        have h := hrel_pt (a + 1) 0 c d
        simpa using h
      have hv0 : ∀ b c d : ℕ, v'.coeff (0, b, c, d) = 0 := by
        intro b c d
        have h := hrel_pt 0 (b + 1) c d
        simpa using h
      have huv_shift : ∀ a b c d : ℕ, u'.coeff (a, b + 1, c, d) + v'.coeff (a + 1, b, c, d) = 0 := by
        intro a b c d
        have h := hrel_pt (a + 1) (b + 1) c d
        simpa using h
      let w' : Pe := v'.coeff.sum fun t r =>
        if 0 < t.1 then AddMonoidAlgebra.single (t.1 - 1, t.2.1, t.2.2.1, t.2.2.2) r else 0
      have hX1w : X1 * w' = v' := by
        have hw1 : X1 * w' = v'.coeff.sum fun t r =>
            if 0 < t.1 then AddMonoidAlgebra.single t r else 0 := by
          dsimp [w']
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun t _ => ?_
          by_cases ht1 : 0 < t.1
          · rw [if_pos ht1, if_pos ht1, AddMonoidAlgebra.single_mul_single, one_mul]
            congr 1
            rcases t with ⟨t1, t2, t3, t4⟩
            ext <;> dsimp at ht1 ⊢ <;> omega
          · rw [if_neg ht1, if_neg ht1, mul_zero]
        rw [hw1]
        have hsum_eq : (v'.coeff.sum fun t r => if 0 < t.1 then AddMonoidAlgebra.single t r else 0) =
            v'.coeff.sum AddMonoidAlgebra.single := by
          refine Finsupp.sum_congr fun t ht => ?_
          rcases t with ⟨t1, t2, t3, t4⟩
          dsimp
          cases t1 with
          | zero =>
            exfalso
            exact Finsupp.mem_support_iff.mp ht (hv0 t2 t3 t4)
          | succ a' => simp
        rw [hsum_eq]
        exact AddMonoidAlgebra.sum_coeff_single v'
      have hw'_pt : ∀ a b c d : ℕ, w'.coeff (a, b, c, d) = v'.coeff (a + 1, b, c, d) := by
        intro a b c d
        have h := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hX1w))
          (a + 1, b, c, d)
        rw [single_1000_mul_coeff] at h
        simpa using h
      have hY1w : -Y1 * w' = u' := by
        apply AddMonoidAlgebra.coeff_injective
        ext ⟨a, b, c, d⟩
        rw [neg_mul, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, single_0100_mul_coeff]
        cases b with
        | zero =>
          simp [hu0 a c d]
        | succ b' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hw'_pt]
          have h := huv_shift a b' c d
          exact (eq_neg_of_add_eq_zero_left h).symm
      refine ⟨Ψ w', ?_⟩
      change (-sy * Ψ w', sx * Ψ w') = (u, v)
      ext1
      · change -sy * Ψ w' = u
        rw [← hΨY1_sy, ← map_neg, ← map_mul, hY1w, hΨΦ u]
      · change sx * Ψ w' = v
        rw [← hΨX1_sx, ← map_mul, hX1w, hΨΦ v]
    · rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change sx * (-sy * w) + sy * (sx * w) = 0
      ring
  -- Injectivity of d2
  have hd2_inj : Function.Injective d2 := by
    intro w1 w2 h
    have h2 : sx * w1 = sx * w2 := congrArg Prod.snd h
    have hΦeq : X1 * Φ w1 = X1 * Φ w2 := by
      have h' := congrArg Φ h2
      rw [map_mul, map_mul, hΦsx] at h'
      exact h'
    have hΦw : Φ w1 = Φ w2 := by
      apply AddMonoidAlgebra.coeff_injective
      ext ⟨a, b, c, d⟩
      have hpt := congrFun (congrArg DFunLike.coe (congrArg AddMonoidAlgebra.coeff hΦeq))
        (a + 1, b, c, d)
      rw [single_1000_mul_coeff, single_1000_mul_coeff] at hpt
      simpa using hpt
    have hΨw := congrArg Ψ hΦw
    rwa [hΨΦ w1, hΨΦ w2] at hΨw
  -- 2c: d1bar = 0, d2bar = 0, and HKR homology isomorphisms
  have hd1bar : ∀ uv, d1bar uv = 0 := by
    intro uv
    change μ sx * uv.1 + μ sy * uv.2 = 0
    rw [hμsx, hμsy, zero_mul, zero_mul, add_zero]
  have hd2bar : ∀ w, d2bar w = 0 := by
    intro w
    ext1
    · change -μ sy * w = 0; rw [hμsy]; simp
    · change μ sx * w = 0; rw [hμsx]; simp
  have hrd1bar : LinearMap.range d1bar = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨uv, rfl⟩; simp [hd1bar uv]
  have hkd1bar : LinearMap.ker d1bar = ⊤ := by
    rw [eq_top_iff]; intro uv _; rw [LinearMap.mem_ker]; exact hd1bar uv
  have hrd2bar : LinearMap.range d2bar = ⊥ := by
    rw [eq_bot_iff]; rintro _ ⟨w, rfl⟩; simp [hd2bar w]
  have hkd2bar : LinearMap.ker d2bar = ⊤ := by
    rw [eq_top_iff]; intro w _; rw [LinearMap.mem_ker]; exact hd2bar w
  have hcomap : (LinearMap.range d2bar).comap (LinearMap.ker d1bar).subtype = ⊥ := by
    rw [hrd2bar, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_comap, Submodule.mem_bot] at hx
    exact Subtype.ext hx
  have hHH0 : Nonempty ((P ⧸ LinearMap.range d1bar) ≃ₗ[k] P) :=
    ⟨Submodule.quotEquivOfEqBot _ hrd1bar⟩
  have hHH1 : Nonempty ((LinearMap.ker d1bar ⧸
      (LinearMap.range d2bar).comap (LinearMap.ker d1bar).subtype) ≃ₗ[k] (P × P)) :=
    ⟨(Submodule.quotEquivOfEqBot _ hcomap).trans
      ((LinearEquiv.ofEq _ _ hkd1bar).trans Submodule.topEquiv)⟩
  have hHH2 : Nonempty (LinearMap.ker d2bar ≃ₗ[k] P) :=
    ⟨(LinearEquiv.ofEq _ _ hkd2bar).trans Submodule.topEquiv⟩
  exact ⟨hequivP, hμ_surj, hkerμ, hkerd1, hd2_inj, hd1bar, hd2bar, hHH0, hHH1, hHH2⟩

private lemma part3 (k : Type) [Field k] :
    let V3 := Fin 3 → k
    let e0 : V3 := Pi.single (0 : Fin 3) (1 : k)
    let e1 : V3 := Pi.single (1 : Fin 3) (1 : k)
    let e2 : V3 := Pi.single (2 : Fin 3) (1 : k)
    let r3 : TensorAlgebra k V3 → TensorAlgebra k V3 → Prop :=
      fun x y =>
        x = TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
          TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0 ∧ y = 0
    let A3 := RingQuot r3
    let q3 : TensorAlgebra k V3 →ₐ[k] A3 := RingQuot.mkAlgHom k r3
    let b1A3 : A3 ⊗[k] A3 →ₗ[k] A3 :=
      TensorProduct.lift
        { toFun := fun a =>
            { toFun := fun b => a * b - b * a
              map_add' := fun b1 b2 => by simp [mul_add, add_mul]; abel
              map_smul' := fun c b => by
                simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
          map_add' := fun a1 a2 => by
            ext b; simp [mul_add, add_mul]; abel
          map_smul' := fun c a => by
            ext b
            simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }
    q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e1) =
      q3 (TensorAlgebra.ι k e1) * q3 (TensorAlgebra.ι k e0) ∧
    q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e2) ≠
      q3 (TensorAlgebra.ι k e2) * q3 (TensorAlgebra.ι k e0) ∧
    ¬ Function.Injective (Submodule.mkQ (LinearMap.range b1A3)) := by
  intro V3 e0 e1 e2 r3 A3 q3 b1A3
  have h01 : q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e1) =
      q3 (TensorAlgebra.ι k e1) * q3 (TensorAlgebra.ι k e0) := by
    have hrel : r3 (TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
        TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0) 0 := ⟨rfl, rfl⟩
    have h0 := RingQuot.mkAlgHom_rel k hrel
    change q3 (TensorAlgebra.ι k e0 * TensorAlgebra.ι k e1 -
      TensorAlgebra.ι k e1 * TensorAlgebra.ι k e0) = q3 0 at h0
    rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h0
    exact h0
  let E00 : Module.End k (Fin 2 → k) :=
    { toFun := fun v => Pi.single (0 : Fin 2) (v 0)
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let E01 : Module.End k (Fin 2 → k) :=
    { toFun := fun v => Pi.single (0 : Fin 2) (v 1)
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let linRep : V3 →ₗ[k] Module.End k (Fin 2 → k) :=
    { toFun := fun v => (v 0 + v 1) • E00 + v 2 • E01
      map_add' := fun u v => by
        change ((u 0 + v 0) + (u 1 + v 1)) • E00 + (u 2 + v 2) • E01 =
          ((u 0 + u 1) • E00 + u 2 • E01) + ((v 0 + v 1) • E00 + v 2 • E01)
        simp only [add_smul]; abel
      map_smul' := fun c v => by
        change (c * v 0 + c * v 1) • E00 + (c * v 2) • E01 =
          c • ((v 0 + v 1) • E00 + v 2 • E01)
        rw [← mul_add, smul_add, mul_smul, mul_smul] }
  let ρT : TensorAlgebra k V3 →ₐ[k] Module.End k (Fin 2 → k) := TensorAlgebra.lift k linRep
  have hρe0 : ρT (TensorAlgebra.ι k e0) = E00 := by
    simp [ρT, linRep, e0]
  have hρe1 : ρT (TensorAlgebra.ι k e1) = E00 := by
    simp [ρT, linRep, e1]
  have hρe2 : ρT (TensorAlgebra.ι k e2) = E01 := by
    simp [ρT, linRep, e2]
  have hρ_rel : ∀ x y, r3 x y → ρT x = ρT y := by
    rintro x y ⟨rfl, rfl⟩
    rw [map_sub, map_mul, map_mul, map_zero, hρe0, hρe1, sub_self]
  let ρ : A3 →ₐ[k] Module.End k (Fin 2 → k) := RingQuot.liftAlgHom k ⟨ρT, hρ_rel⟩
  have h02 : q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e2) ≠
      q3 (TensorAlgebra.ι k e2) * q3 (TensorAlgebra.ι k e0) := by
    intro heq
    have h1 := congrArg ρ heq
    rw [map_mul, map_mul] at h1
    have hq0 : ρ (q3 (TensorAlgebra.ι k e0)) = E00 := by
      change RingQuot.liftAlgHom k ⟨ρT, hρ_rel⟩ (RingQuot.mkAlgHom k r3 (TensorAlgebra.ι k e0)) = E00
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, hρe0]
    have hq2 : ρ (q3 (TensorAlgebra.ι k e2)) = E01 := by
      change RingQuot.liftAlgHom k ⟨ρT, hρ_rel⟩ (RingQuot.mkAlgHom k r3 (TensorAlgebra.ι k e2)) = E01
      rw [RingQuot.liftAlgHom_mkAlgHom_apply, hρe2]
    rw [hq0, hq2] at h1
    have h2 := congrFun (congrArg DFunLike.coe h1) (Pi.single (1 : Fin 2) (1 : k))
    have h3 := congrFun h2 (0 : Fin 2)
    have hL : (E00 * E01) (Pi.single (1 : Fin 2) (1 : k)) (0 : Fin 2) = 1 := by
      simp [E00, E01]
    have hR : (E01 * E00) (Pi.single (1 : Fin 2) (1 : k)) (0 : Fin 2) = 0 := by
      simp [E00, E01]
    rw [hL, hR] at h3
    exact one_ne_zero h3
  have hnot_inj : ¬ Function.Injective (Submodule.mkQ (LinearMap.range b1A3)) := by
    intro hinj
    let c : A3 := q3 (TensorAlgebra.ι k e0) * q3 (TensorAlgebra.ι k e2) -
      q3 (TensorAlgebra.ι k e2) * q3 (TensorAlgebra.ι k e0)
    have hmem : c ∈ LinearMap.range b1A3 :=
      ⟨q3 (TensorAlgebra.ι k e0) ⊗ₜ[k] q3 (TensorAlgebra.ι k e2), rfl⟩
    have hq0 : Submodule.mkQ (LinearMap.range b1A3) c = Submodule.mkQ (LinearMap.range b1A3) 0 := by
      rw [map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hmem
    have hc0 : c = 0 := hinj hq0
    exact h02 (sub_eq_zero.mp hc0)
  exact ⟨h01, h02, hnot_inj⟩

end OMA.P_mo_144802

theorem OMA.solution : type_of% @OMA.S_mo_144802.main :=
  ⟨OMA.P_mo_144802.part1, OMA.P_mo_144802.part2, OMA.P_mo_144802.part3⟩
