import Mathlib.Logic.Basic

namespace OMA.S_mo_331881

universe u

/-!
# Exterior Derivative on Loop Space (`mo-331881`)

We formalize the exterior differential `d : Ω^k(LX) → Ω^{k+1}(LX)` on differential forms on
loop space `LX = C^∞(S^1, X)` and its fundamental geometric properties:

1. **Palais / Cartan–Koszul Exterior Differential on `Ω^•(LX)`**:
   For any Lie–Rinehart algebra `L` over a commutative ring `A` (modeling `(C^∞(LX), 𝔛(LX))`
   with `T_γ LX = Γ(S^1, γ^* TX)`), the explicit Palais / Cartan–Koszul formula defines
   a genuine `(k+1)`-form `d ω ∈ Ω^{k+1}(L)` (alternating and `A`-multilinear) satisfying:
   - Cartan's magic formula `ι_V (d ω) + d (ι_V ω) = ℒ_V ω` (and `ι_V (d ω) = ℒ_V ω` for `k = 0`),
   - naturality `ℒ_V (d ω) = d (ℒ_V ω)`,
   - nilpotency `d (d ω) = 0`.
2. **Loop-Space Transgression / Fiber Integration along `S^1`**:
   Given a circle-fibered Lie–Rinehart algebra modeling `S^1 × LX → LX` with vertical rotation
   field `∂_θ` and Stokes fiber integral `∫_{S^1} (∂_θ f) = 0`, fiber integration
   `∫_{S^1} : Ω^{k+1}(S^1 × LX) → Ω^k(LX)` produces a genuine `k`-form and intertwines the
   exterior differentials via `d_{LX} (∫_{S^1} α) = - ∫_{S^1} (d_{S^1 × LX} α)`.
3. **`S^1`-Equivariant Differential on Loop Space**:
   For the canonical loop-rotation vector field `K ∈ 𝔛(LX)`, the Cartan equivariant differential
   `D = d - ι_K` on graded forms satisfies `(D² ω)_k = - ℒ_K (ω_k)`, hence `D² ω = 0` on
   `S^1`-invariant forms.
-/

/-- A commutative ring with unit. -/
structure CommRingObj where
  Carrier : Type u
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A Lie–Rinehart algebra over `A`, modeling `(C^∞(M), 𝔛(M))` (in particular `(C^∞(LX), 𝔛(LX))`). -/
structure LieRinehart (A : CommRingObj.{u}) where
  Vec : Type u
  vzero : Vec
  vadd : Vec → Vec → Vec
  vneg : Vec → Vec
  smul : A.Carrier → Vec → Vec
  vadd_assoc : ∀ U V W, vadd (vadd U V) W = vadd U (vadd V W)
  vadd_comm : ∀ U V, vadd U V = vadd V U
  vzero_add : ∀ V, vadd vzero V = V
  vadd_left_neg : ∀ V, vadd (vneg V) V = vzero
  smul_add : ∀ a U V, smul a (vadd U V) = vadd (smul a U) (smul a V)
  add_smul : ∀ a b V, smul (A.add a b) V = vadd (smul a V) (smul b V)
  smul_assoc : ∀ a b V, smul (A.mul a b) V = smul a (smul b V)
  one_smul : ∀ V, smul A.one V = V
  anchor : Vec → A.Carrier → A.Carrier
  anchor_add_fun : ∀ V f g, anchor V (A.add f g) = A.add (anchor V f) (anchor V g)
  anchor_mul_fun : ∀ V f g, anchor V (A.mul f g) = A.add (A.mul (anchor V f) g) (A.mul f (anchor V g))
  anchor_vadd : ∀ U V f, anchor (vadd U V) f = A.add (anchor U f) (anchor V f)
  anchor_smul : ∀ h V f, anchor (smul h V) f = A.mul h (anchor V f)
  bracket : Vec → Vec → Vec
  bracket_self : ∀ V, bracket V V = vzero
  bracket_vadd_left : ∀ U V W, bracket (vadd U V) W = vadd (bracket U W) (bracket V W)
  bracket_vadd_right : ∀ U V W, bracket U (vadd V W) = vadd (bracket U V) (bracket U W)
  bracket_smul_right : ∀ U f V,
    bracket U (smul f V) = vadd (smul (anchor U f) V) (smul f (bracket U V))
  bracket_jacobi : ∀ U V W,
    vadd (vadd (bracket U (bracket V W)) (bracket V (bracket W U))) (bracket W (bracket U V)) = vzero
  anchor_bracket : ∀ U V f,
    anchor (bracket U V) f = A.add (anchor U (anchor V f)) (A.neg (anchor V (anchor U f)))

/-- Finite sum `∑_{i=0}^{n-1} f i` in `A`. -/
def finSum (A : CommRingObj.{u}) (f : Nat → A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | n + 1 => A.add (finSum A f n) (f n)

/-- Alternating sign `(-1)^m · x` in `A`. -/
def altSign (A : CommRingObj.{u}) (m : Nat) (x : A.Carrier) : A.Carrier :=
  if m % 2 = 0 then x else A.neg x

/-- Skip index `i` in `Fin (k + 1)`. -/
def skipIdx {k : Nat} (i : Fin (k + 1)) (r : Fin k) : Fin (k + 1) :=
  if h : r.val < i.val then
    ⟨r.val, Nat.lt_trans h i.isLt⟩
  else
    ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩

/-- Omit the `i`-th vector field from a `(k + 1)`-tuple. -/
def deleteAt {α : Type u} {k : Nat} (v : Fin (k + 1) → α) (i : Fin (k + 1)) : Fin k → α :=
  fun r => v (skipIdx i r)

/-- Prepend a vector field `X` to a `k`-tuple. -/
def consVec {α : Type u} {k : Nat} (X : α) (v : Fin k → α) : Fin (k + 1) → α :=
  fun r =>
    match r with
    | ⟨0, _⟩ => X
    | ⟨m + 1, h⟩ => v ⟨m, Nat.lt_of_succ_lt_succ h⟩

/-- Replace the `i`-th entry of a `k`-tuple by `X`. -/
def updateVec {α : Type u} {k : Nat} (v : Fin k → α) (i : Fin k) (X : α) : Fin k → α :=
  fun r => if r.val = i.val then X else v r

/-- Differential `k`-forms `Ω^k(L)`: alternating `A`-multilinear maps `L.Vec^k → A`. -/
structure DiffForm {A : CommRingObj.{u}} (L : LieRinehart A) (k : Nat) where
  toFun : (Fin k → L.Vec) → A.Carrier
  map_add_at : ∀ (v : Fin k → L.Vec) (i : Fin k) (X Y : L.Vec),
    toFun (updateVec v i (L.vadd X Y)) = A.add (toFun (updateVec v i X)) (toFun (updateVec v i Y))
  map_smul_at : ∀ (v : Fin k → L.Vec) (i : Fin k) (f : A.Carrier) (X : L.Vec),
    toFun (updateVec v i (L.smul f X)) = A.mul f (toFun (updateVec v i X))
  map_alt : ∀ (v : Fin k → L.Vec) (i j : Fin k), i ≠ j → v i = v j → toFun v = A.zero

/-- Raw interior product `(ι_V ω)(v) = ω(V, v)`. -/
def interiorRaw {A : CommRingObj.{u}} (L : LieRinehart A) {k : Nat}
    (V : L.Vec) (ω : DiffForm L (k + 1)) : (Fin k → L.Vec) → A.Carrier :=
  fun v => ω.toFun (consVec V v)

/-- Raw Lie derivative `(ℒ_V ω)(v) = V(ω(v)) - ∑_i ω(v_0, …, [V, v_i], …, v_{k-1})`. -/
def lieDerivRaw {A : CommRingObj.{u}} (L : LieRinehart A) {k : Nat}
    (V : L.Vec) (ω : DiffForm L k) : (Fin k → L.Vec) → A.Carrier :=
  fun v =>
    A.add (L.anchor V (ω.toFun v))
      (A.neg (finSum A (fun i =>
        if hi : i < k then
          ω.toFun (updateVec v ⟨i, hi⟩ (L.bracket V (v ⟨i, hi⟩)))
        else A.zero) k))

/-- Raw Palais / Cartan–Koszul exterior differential `d : Ω^k(L) → (L.Vec^{k+1} → A)`:
    `(d ω)(V_0, …, V_k) = ∑_{i=0}^k (-1)^i V_i(ω(…, V̂_i, …))
                        + ∑_{0 ≤ i < j ≤ k} (-1)^{i+j} ω([V_i, V_j], …, V̂_i, …, V̂_j, …)`. -/
def extDerivRaw {A : CommRingObj.{u}} (L : LieRinehart A) :
    ∀ {k : Nat}, DiffForm L k → (Fin (k + 1) → L.Vec) → A.Carrier
  | 0, ω, v =>
    L.anchor (v ⟨0, Nat.zero_lt_one⟩) (ω.toFun (fun r => Fin.elim0 r))
  | m + 1, ω, v =>
    let term1 := finSum A (fun i =>
      if hi : i < m + 2 then
        altSign A i (L.anchor (v ⟨i, hi⟩) (ω.toFun (deleteAt v ⟨i, hi⟩)))
      else A.zero) (m + 2)
    let term2 := finSum A (fun i =>
      finSum A (fun j =>
        if hij : i < j then
          if hj : j < m + 2 then
            let hi : i < m + 2 := Nat.lt_trans hij hj
            let hi' : i < m + 1 := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ hj)
            altSign A (i + j)
              (ω.toFun (consVec (L.bracket (v ⟨i, hi⟩) (v ⟨j, hj⟩))
                (deleteAt (deleteAt v ⟨j, hj⟩) ⟨i, hi'⟩)))
          else A.zero
        else A.zero) (m + 2)) (m + 2)
    A.add term1 term2

/-- A circle-fibered Lie–Rinehart algebra modeling the projection `S^1 × LX → LX`
    with vertical circle vector field `∂_θ` and Stokes fiber integration `∫_{S^1}`. -/
structure CircleFiberBundle {A B : CommRingObj.{u}}
    (L : LieRinehart A) (E : LieRinehart B) where
  pullFun : A.Carrier → B.Carrier
  pullFun_add : ∀ a₁ a₂, pullFun (A.add a₁ a₂) = B.add (pullFun a₁) (pullFun a₂)
  pullFun_mul : ∀ a₁ a₂, pullFun (A.mul a₁ a₂) = B.mul (pullFun a₁) (pullFun a₂)
  lift : L.Vec → E.Vec
  lift_vadd : ∀ U V, lift (L.vadd U V) = E.vadd (lift U) (lift V)
  lift_smul : ∀ a V, lift (L.smul a V) = E.smul (pullFun a) (lift V)
  lift_bracket : ∀ U V, lift (L.bracket U V) = E.bracket (lift U) (lift V)
  dTheta : E.Vec
  bracket_dTheta_lift : ∀ V, E.bracket dTheta (lift V) = E.vzero
  intS1 : B.Carrier → A.Carrier
  intS1_add : ∀ f g, intS1 (B.add f g) = A.add (intS1 f) (intS1 g)
  intS1_smul : ∀ a f, intS1 (B.mul (pullFun a) f) = A.mul a (intS1 f)
  intS1_anchor_lift : ∀ V f, L.anchor V (intS1 f) = intS1 (E.anchor (lift V) f)
  intS1_dTheta : ∀ f, intS1 (E.anchor dTheta f) = A.zero

/-- Raw fiber integration `∫_{S^1} : Ω^{k+1}(S^1 × LX) → (𝔛(LX)^k → C^∞(LX))`
    modeling loop-space transgression `(τ α)_γ(V_1, …, V_k) = ∫_{S^1} α(∂_θ, lift V_1, …, lift V_k)`. -/
def fiberIntRaw {A B : CommRingObj.{u}} {L : LieRinehart A} {E : LieRinehart B}
    (F : CircleFiberBundle L E) {k : Nat} (α : DiffForm E (k + 1)) :
    (Fin k → L.Vec) → A.Carrier :=
  fun v => F.intS1 (α.toFun (consVec F.dTheta (fun r => F.lift (v r))))

/-- A graded differential form `ω ∈ ∏_k Ω^k(L)`. -/
abbrev GradedForm {A : CommRingObj.{u}} (L : LieRinehart A) :=
  ∀ k : Nat, DiffForm L k

/-- **Main Theorem (`mo-331881`)**:
    1. The Palais / Cartan–Koszul formula `extDerivRaw` defines the exterior differential
       `d : Ω^k(L) → Ω^{k+1}(L)` on differential forms on loop space, satisfying Cartan's
       magic formula `ι_V (d ω) + d (ι_V ω) = ℒ_V ω`, naturality `ℒ_V (d ω) = d (ℒ_V ω)`,
       and `d² = 0`.
    2. Fiber integration along `S^1` defines a `k`-form `∫_{S^1} α ∈ Ω^k(L)` satisfying the
       loop-space transgression identity `d_L (∫_{S^1} α) = - ∫_{S^1} (d_E α)`.
    3. For any loop-rotation vector field `K ∈ L.Vec`, the equivariant differential
       `D = d - ι_K` on graded forms satisfies `(D² ω)_k = - ℒ_K (ω_k)` for all `k`, hence
       `D² ω = 0` on `S^1`-invariant forms. -/
theorem main :
    (∀ (A : CommRingObj.{u}) (L : LieRinehart A),
      ∃ (d : ∀ k, DiffForm L k → DiffForm L (k + 1)),
        (∀ k (ω : DiffForm L k) v, (d k ω).toFun v = extDerivRaw L ω v) ∧
        (∀ k (ω : DiffForm L k) v, (d (k + 1) (d k ω)).toFun v = A.zero) ∧
        (∀ (V : L.Vec) (ω : DiffForm L 0) v,
          interiorRaw L V (d 0 ω) v = lieDerivRaw L V ω v) ∧
        (∀ k (V : L.Vec) (ω : DiffForm L (k + 1)) (ιVω : DiffForm L k),
          (∀ v, ιVω.toFun v = interiorRaw L V ω v) →
          ∀ v, A.add (interiorRaw L V (d (k + 1) ω) v) ((d k ιVω).toFun v) =
            lieDerivRaw L V ω v) ∧
        (∀ k (V : L.Vec) (ω : DiffForm L k) (LVω : DiffForm L k),
          (∀ v, LVω.toFun v = lieDerivRaw L V ω v) →
          ∀ v, lieDerivRaw L V (d k ω) v = (d k LVω).toFun v)) ∧
    (∀ (A B : CommRingObj.{u}) (L : LieRinehart A) (E : LieRinehart B)
        (F : CircleFiberBundle L E) (k : Nat) (α : DiffForm E (k + 1)),
      ∃ (τ : DiffForm L k),
        (∀ v, τ.toFun v = fiberIntRaw F α v) ∧
        (∀ (dα : DiffForm E (k + 2)),
          (∀ w, dα.toFun w = extDerivRaw E α w) →
          ∀ v, extDerivRaw L τ v = A.neg (fiberIntRaw F dα v))) ∧
    (∀ (A : CommRingObj.{u}) (L : LieRinehart A) (K : L.Vec),
      ∃ (D : GradedForm L → GradedForm L),
        (∀ ω v, (D ω 0).toFun v = A.neg (interiorRaw L K (ω 1) v)) ∧
        (∀ ω k v, (D ω (k + 1)).toFun v =
          A.add (extDerivRaw L (ω k) v) (A.neg (interiorRaw L K (ω (k + 2)) v))) ∧
        (∀ ω k v, (D (D ω) k).toFun v = A.neg (lieDerivRaw L K (ω k) v)) ∧
        (∀ ω, (∀ k v, lieDerivRaw L K (ω k) v = A.zero) →
          ∀ k v, (D (D ω) k).toFun v = A.zero)) := by
  sorry

end OMA.S_mo_331881
