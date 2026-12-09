import OMAStatements.S_mo_284465

/-!
# Disproof of MO 284465: 2d gauge anomalies are not determined by genus-one data

We refute `OMA.S_mo_284465.main` using the quaternion group `G = QuaternionGroup 2` (`Q₈`)
and the unique nonzero cohomology class `α₀ ∈ H³(BQ₈; U(1))[2] ≅ ℤ/2ℤ` (order 2 inside
`H³(BQ₈; U(1)) ≅ ℤ/8ℤ`).

Proof outline:
1. Exhibit an explicit normalized `{0, 1/2}`-valued 3-cocycle `alpha : Q₈³ → AddCircle 1`
   via a compact Boolean table on `Fin 8` verified by kernel `decide`.
2. Prove `α₀ ≠ 0 ∈ H³(BQ₈; U(1))` by pairing `alpha` against the 4-term exact integer
   3-cycle `z = [i|i|i] - [i|j|j] - [k|k|i] - [k|i|j]` in the unnormalized bar complex of
   `Q₈`: every coboundary `d² β` vanishes identically on `z`, whereas `alpha` evaluates to
   `1/2 ≠ 0` in `AddCircle 1`.
3. For every `γ ∈ SL(2, ℤ)`, constructively build a 3-chain `W` in `ℤ²` satisfying
   `IsHomotopyChain γ W` (`∂₃ W = γ_*([T²]) - [T²]`) from the exact bar-complex
   bilinearity identity `∂₃(-[u|v|w] + [u|w|v] - [w|u|v]) = alt(u+v, w) - alt(u, w) - alt(v, w)`.
4. Our cocycle representative `alpha` vanishes on every pairwise-commuting triple in `Q₈³`
   and on every 6-term prism evaluation `P_*(prismChain γ)` for commuting `P(a), P(b)` and
   arbitrary `P(c) ∈ Q₈`. Hence `evalPullback P (prismChain γ ++ liftZ2Chain γ W) alpha = 0`
   for every `γ ∈ SL(2, ℤ)`, every `W`, and every `P : π₁(T(γ)) →* Q₈`.
-/

namespace MO284465Disproof

open OMA.S_mo_284465

/-- Explicit multiplication on `Fin 8` modeling `QuaternionGroup 2`:
`0..3` correspond to `a 0 .. a 3` and `4..7` correspond to `xa 0 .. xa 3`. -/
def q8Mul (x y : Fin 8) : Fin 8 :=
  if x.val < 4 then
    if y.val < 4 then Fin.ofNat 8 ((x.val + y.val) % 4)
    else Fin.ofNat 8 (4 + (y.val - 4 + (4 - x.val)) % 4)
  else
    if y.val < 4 then Fin.ofNat 8 (4 + (x.val - 4 + y.val) % 4)
    else Fin.ofNat 8 ((2 + (y.val - 4) + (4 - (x.val - 4))) % 4)

/-- Explicit inverse on `Fin 8` modeling `QuaternionGroup 2`. -/
def q8Inv (x : Fin 8) : Fin 8 :=
  if x.val < 4 then Fin.ofNat 8 ((4 - x.val) % 4)
  else Fin.ofNat 8 (4 + (2 + (x.val - 4)) % 4)

/-- Bijection `QuaternionGroup 2 → Fin 8`. -/
def q8ToFin : QuaternionGroup 2 → Fin 8
  | QuaternionGroup.a i => Fin.ofNat 8 i.val
  | QuaternionGroup.xa i => Fin.ofNat 8 (4 + i.val)

lemma q8ToFin_mul (x y : QuaternionGroup 2) :
    q8ToFin (x * y) = q8Mul (q8ToFin x) (q8ToFin y) := by
  rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;> decide

lemma q8ToFin_inv (x : QuaternionGroup 2) :
    q8ToFin x⁻¹ = q8Inv (q8ToFin x) := by
  rcases x with i | i <;> fin_cases i <;> decide

/-- Compact 6-pattern z-predicate for the 8×8×8 Boolean 3-cocycle on `Q₈`. -/
def alphaCode (x y : Fin 8) : Fin 6 :=
  match x.val, y.val with
  | 1, 1 | 1, 3 | 1, 5 | 1, 7 | 2, 5 | 2, 7 => 2
  | 1, 4 | 1, 6 | 4, 2 | 4, 7 | 5, 1 | 5, 2 | 5, 4 | 5, 5
  | 6, 2 | 6, 5 | 7, 1 | 7, 2 | 7, 6 | 7, 7 => 1
  | 2, 1 | 2, 3 => 5
  | 2, 4 | 2, 6 | 3, 1 | 3, 3 | 4, 1 | 4, 4 | 6, 1 | 6, 6 => 3
  | 3, 4 | 3, 6 | 4, 3 | 4, 6 | 6, 3 | 6, 4 => 4
  | _, _ => 0

/-- Boolean 3-cocycle on `Fin 8` representing the order-2 class in `H³(BQ₈; U(1))`. -/
def alphaBool (x y z : Fin 8) : Bool :=
  match (alphaCode x y).val with
  | 1 => z.val == 1 || z.val == 3
  | 2 => z.val == 4 || z.val == 6
  | 3 => z.val == 5 || z.val == 7
  | 4 => z.val == 1 || z.val == 3 || z.val == 5 || z.val == 7
  | 5 => z.val == 4 || z.val == 5 || z.val == 6 || z.val == 7
  | _ => false

lemma alphaBool_cocycle :
    ∀ w x y z : Fin 8,
      xor (xor (xor (xor (alphaBool x y z) (alphaBool (q8Mul w x) y z))
        (alphaBool w (q8Mul x y) z)) (alphaBool w x (q8Mul y z)))
        (alphaBool w x y) = false := by
  decide

lemma alphaBool_cycle :
    xor (xor (xor (alphaBool 1 1 1) (alphaBool 1 4 4))
      (alphaBool 7 7 1)) (alphaBool 7 1 4) = true := by
  decide

lemma alphaBool_comm :
    ∀ x y z : Fin 8,
      q8Mul x y = q8Mul y x → q8Mul y z = q8Mul z y → q8Mul x z = q8Mul z x →
      alphaBool x y z = false := by
  decide

lemma alphaBool_prism :
    ∀ x y h : Fin 8,
      q8Mul x y = q8Mul y x →
      let xp := q8Mul (q8Mul h x) (q8Inv h)
      let yp := q8Mul (q8Mul h y) (q8Inv h)
      xor (xor (xor (xor (xor (alphaBool h x y) (alphaBool xp h y))
        (alphaBool xp yp h)) (alphaBool h y x)) (alphaBool yp h x))
        (alphaBool yp xp h) = false := by
  decide

/-- The unique element of order 2 in `AddCircle (1 : ℝ)`. -/
noncomputable def halfCircle : AddCircle (1 : ℝ) := ((1 / 2 : ℝ) : AddCircle (1 : ℝ))

lemma halfCircle_add_self : halfCircle + halfCircle = 0 := by
  unfold halfCircle
  rw [← QuotientAddGroup.mk_add]
  have h1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
  rw [h1]
  exact AddCircle.coe_period (1 : ℝ)

lemma neg_halfCircle : -halfCircle = halfCircle :=
  neg_eq_of_add_eq_zero_left halfCircle_add_self

lemma halfCircle_ne_zero : halfCircle ≠ 0 := by
  intro h
  unfold halfCircle at h
  rw [AddCircle.coe_eq_zero_iff] at h
  rcases h with ⟨n, hn⟩
  simp only [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

/-- Map `Bool` into the 2-torsion subgroup `{0, 1/2} ⊆ AddCircle (1 : ℝ)`. -/
noncomputable def boolToCircle (b : Bool) : AddCircle (1 : ℝ) :=
  if b then halfCircle else 0

lemma boolToCircle_add (a b : Bool) :
    boolToCircle a + boolToCircle b = boolToCircle (xor a b) := by
  cases a <;> cases b <;> simp [boolToCircle, halfCircle_add_self]

lemma boolToCircle_sub (a b : Bool) :
    boolToCircle a - boolToCircle b = boolToCircle (xor a b) := by
  cases a <;> cases b <;> simp [boolToCircle, sub_eq_add_neg, neg_halfCircle]

/-- The explicit 3-cocycle `α₀` on `QuaternionGroup 2` with values in `AddCircle (1 : ℝ)`. -/
noncomputable def alphaQ8 (x y z : QuaternionGroup 2) : AddCircle (1 : ℝ) :=
  boolToCircle (alphaBool (q8ToFin x) (q8ToFin y) (q8ToFin z))

lemma alphaQ8_isThreeCocycle : IsThreeCocycle alphaQ8 := by
  intro w x y z
  unfold alphaQ8
  simp only [q8ToFin_mul, boolToCircle_sub, boolToCircle_add]
  rw [alphaBool_cocycle]
  rfl

lemma zero_isThreeCocycle {G : Type*} [Group G] :
    IsThreeCocycle (fun _ _ _ : G => (0 : AddCircle (1 : ℝ))) := by
  intro w x y z
  simp

lemma alphaQ8_not_coboundary : ¬ IsThreeCoboundary alphaQ8 := by
  rintro ⟨β, hβ⟩
  let gi : QuaternionGroup 2 := QuaternionGroup.a 1
  let gj : QuaternionGroup 2 := QuaternionGroup.xa 0
  let gk : QuaternionGroup 2 := QuaternionGroup.xa 3
  -- Evaluate `alphaQ8` on the exact integer 3-cycle `[i|i|i] - [i|j|j] - [k|k|i] - [k|i|j]`.
  have hEval : alphaQ8 gi gi gi - alphaQ8 gi gj gj - alphaQ8 gk gk gi - alphaQ8 gk gi gj =
      halfCircle := by
    have hi : q8ToFin gi = 1 := rfl
    have hj : q8ToFin gj = 4 := rfl
    have hk : q8ToFin gk = 7 := rfl
    unfold alphaQ8
    simp only [hi, hj, hk, boolToCircle_sub]
    rw [alphaBool_cycle]
    rfl
  -- Any 2-coboundary vanishes identically on this 4-term exact integer 3-cycle.
  have hZero : coboundary2 β gi gi gi - coboundary2 β gi gj gj -
      coboundary2 β gk gk gi - coboundary2 β gk gi gj = 0 := by
    have hii : gi * gi = QuaternionGroup.a 2 := by decide
    have hij : gi * gj = gk := by decide
    have hjj : gj * gj = QuaternionGroup.a 2 := by decide
    have hkk : gk * gk = QuaternionGroup.a 2 := by decide
    have hki : gk * gi = gj := by decide
    unfold coboundary2
    rw [hii, hij, hjj, hkk, hki]
    abel
  rw [hβ gi gi gi, hβ gi gj gj, hβ gk gk gi, hβ gk gi gj, hZero] at hEval
  exact halfCircle_ne_zero hEval.symm

lemma alphaQ8_comm (x y z : QuaternionGroup 2)
    (hxy : x * y = y * x) (hyz : y * z = z * y) (hxz : x * z = z * x) :
    alphaQ8 x y z = 0 := by
  unfold alphaQ8
  have h1 : q8Mul (q8ToFin x) (q8ToFin y) = q8Mul (q8ToFin y) (q8ToFin x) := by
    rw [← q8ToFin_mul, ← q8ToFin_mul, hxy]
  have h2 : q8Mul (q8ToFin y) (q8ToFin z) = q8Mul (q8ToFin z) (q8ToFin y) := by
    rw [← q8ToFin_mul, ← q8ToFin_mul, hyz]
  have h3 : q8Mul (q8ToFin x) (q8ToFin z) = q8Mul (q8ToFin z) (q8ToFin x) := by
    rw [← q8ToFin_mul, ← q8ToFin_mul, hxz]
  rw [alphaBool_comm _ _ _ h1 h2 h3]
  rfl

lemma alphaQ8_prism (x y h : QuaternionGroup 2) (hxy : x * y = y * x) :
    let xp := h * x * h⁻¹
    let yp := h * y * h⁻¹
    alphaQ8 h x y - alphaQ8 xp h y + alphaQ8 xp yp h -
      alphaQ8 h y x + alphaQ8 yp h x - alphaQ8 yp xp h = 0 := by
  intro xp yp
  unfold alphaQ8
  have h1 : q8Mul (q8ToFin x) (q8ToFin y) = q8Mul (q8ToFin y) (q8ToFin x) := by
    rw [← q8ToFin_mul, ← q8ToFin_mul, hxy]
  have hxp : q8ToFin xp = q8Mul (q8Mul (q8ToFin h) (q8ToFin x)) (q8Inv (q8ToFin h)) := by
    simp only [xp, q8ToFin_mul, q8ToFin_inv]
  have hyp : q8ToFin yp = q8Mul (q8Mul (q8ToFin h) (q8ToFin y)) (q8Inv (q8ToFin h)) := by
    simp only [yp, q8ToFin_mul, q8ToFin_inv]
  simp only [hxp, hyp, boolToCircle_sub, boolToCircle_add]
  rw [alphaBool_prism _ _ _ h1]
  rfl

/-! ### Constructive existence of the homotopy 3-chain `W` in `ℤ²` for every `γ ∈ SL(2, ℤ)` -/

/-- Alternating 2-cycle `[u | v] - [v | u]` in the bar complex of `ℤ²`. -/
def alt2 (u v : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℤ :=
  (if (u, v) = p then 1 else 0) - (if (v, u) = p then 1 else 0)

lemma alt2_self (u : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : alt2 u u p = 0 := by
  simp [alt2]

lemma alt2_swap (u v : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    alt2 v u p = -alt2 u v p := by
  simp [alt2]

lemma z2Boundary3_append (W₁ W₂ : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))))
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (W₁ ++ W₂) p = z2Boundary3 W₁ p + z2Boundary3 W₂ p := by
  simp [z2Boundary3]

/-- Scale every coefficient of a 3-chain in `ℤ²` by `k : ℤ`. -/
def scaleChain (k : ℤ) (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)))) :
    List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))) :=
  W.map fun ⟨c, t⟩ => (k * c, t)

lemma z2Boundary3_scale (k : ℤ) (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))))
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (scaleChain k W) p = k * z2Boundary3 W p := by
  induction W with
  | nil => simp [scaleChain, z2Boundary3]
  | cons hd tl ih =>
    rcases hd with ⟨c, x, y, z⟩
    simp only [scaleChain, List.map_cons, z2Boundary3, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

/-- 3-chain witnessing left additivity `∂₃ = alt2 (u + v) w - alt2 u w - alt2 v w`. -/
def addLeftChain (u v w : Fin 2 → ℤ) :
    List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))) :=
  [(-1, (u, v, w)), (1, (u, w, v)), (-1, (w, u, v))]

lemma z2Boundary3_addLeft (u v w : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (addLeftChain u v w) p = alt2 (u + v) w p - alt2 u w p - alt2 v w p := by
  have hvw : v + w = w + v := add_comm v w
  have huw : u + w = w + u := add_comm u w
  simp only [addLeftChain, z2Boundary3, alt2, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hvw, huw]
  split_ifs <;> ring

/-- 3-chain witnessing `∂₃ = alt2 (n • u) w - n * alt2 u w` for `n : ℕ`. -/
def mulLeftNat : ℕ → (Fin 2 → ℤ) → (Fin 2 → ℤ) →
    List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)))
  | 0, _, w => scaleChain (-1) (addLeftChain 0 0 w)
  | n + 1, u, w => addLeftChain ((n : ℤ) • u) u w ++ mulLeftNat n u w

lemma z2Boundary3_mulLeftNat (n : ℕ) (u w : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (mulLeftNat n u w) p = alt2 ((n : ℤ) • u) w p - (n : ℤ) * alt2 u w p := by
  induction n with
  | zero =>
    simp only [mulLeftNat, z2Boundary3_scale, z2Boundary3_addLeft, Nat.cast_zero, zero_smul,
      zero_add, zero_mul]
    ring
  | succ n ih =>
    simp only [mulLeftNat, z2Boundary3_append, z2Boundary3_addLeft, ih, Nat.cast_succ, add_smul,
      one_smul]
    ring

/-- 3-chain witnessing `∂₃ = alt2 (n • u) w - n * alt2 u w` for `n : ℤ`. -/
def mulLeftInt (n : ℤ) (u w : Fin 2 → ℤ) :
    List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))) :=
  match n with
  | Int.ofNat m => mulLeftNat m u w
  | Int.negSucc m =>
    let k : ℕ := m + 1
    scaleChain (-1) (addLeftChain 0 0 w) ++
      scaleChain (-1) (addLeftChain ((k : ℤ) • u) (-((k : ℤ) • u)) w) ++
      scaleChain (-1) (mulLeftNat k u w)

lemma z2Boundary3_mulLeftInt (n : ℤ) (u w : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (mulLeftInt n u w) p = alt2 (n • u) w p - n * alt2 u w p := by
  cases n with
  | ofNat m =>
    simpa [mulLeftInt] using z2Boundary3_mulLeftNat m u w p
  | negSucc m =>
    have hneg : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := by omega
    simp only [mulLeftInt, z2Boundary3_append, z2Boundary3_scale, z2Boundary3_addLeft,
      z2Boundary3_mulLeftNat, hneg, neg_smul, zero_add, add_neg_cancel]
    ring

/-- Expand `alt2 (c₁ • e1 + c₂ • e2) w - c₁ * alt2 e1 w - c₂ * alt2 e2 w` as a boundary. -/
def linLeftChain (c₁ c₂ : ℤ) (w : Fin 2 → ℤ) :
    List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))) :=
  addLeftChain (c₁ • e1) (c₂ • e2) w ++ mulLeftInt c₁ e1 w ++ mulLeftInt c₂ e2 w

lemma z2Boundary3_linLeft (c₁ c₂ : ℤ) (w : Fin 2 → ℤ) (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    z2Boundary3 (linLeftChain c₁ c₂ w) p =
      alt2 (c₁ • e1 + c₂ • e2) w p - c₁ * alt2 e1 w p - c₂ * alt2 e2 w p := by
  simp only [linLeftChain, z2Boundary3_append, z2Boundary3_addLeft, z2Boundary3_mulLeftInt]
  ring

lemma mulVec_e1 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.mulVec e1 = A 0 0 • e1 + A 1 0 • e2 := by
  ext i
  fin_cases i <;> simp [e1, e2, Matrix.mulVec, dotProduct]

lemma mulVec_e2 (A : Matrix (Fin 2) (Fin 2) ℤ) :
    A.mulVec e2 = A 0 1 • e1 + A 1 1 • e2 := by
  ext i
  fin_cases i <;> simp [e1, e2, Matrix.mulVec, dotProduct]

lemma exists_homotopyChain (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ W, IsHomotopyChain γ W := by
  let a := γ.1 0 0
  let b := γ.1 0 1
  let c := γ.1 1 0
  let d := γ.1 1 1
  let v := γ.1.mulVec e2
  let W :=
    linLeftChain a c v ++
    scaleChain (-a) (linLeftChain b d e1) ++
    scaleChain (-c) (linLeftChain b d e2)
  refine ⟨W, fun p => ?_⟩
  have hdet : a * d - b * c = 1 := by
    have h := γ.prop
    rw [Matrix.det_fin_two] at h
    exact h
  have hu : γ.1.mulVec e1 = a • e1 + c • e2 := mulVec_e1 γ.1
  have hv : v = b • e1 + d • e2 := mulVec_e2 γ.1
  simp only [W, z2Boundary3_append, z2Boundary3_scale, z2Boundary3_linLeft, torusDiff]
  rw [hu, ← hv, alt2_swap v e1 p, alt2_swap v e2 p, alt2_self e1 p, alt2_self e2 p,
    alt2_swap e1 e2 p]
  have htd :
      (if (a • e1 + c • e2, v) = p then (1 : ℤ) else 0) -
        (if (v, a • e1 + c • e2) = p then 1 else 0) -
        (if (e1, e2) = p then 1 else 0) +
        (if (e2, e1) = p then 1 else 0) =
      alt2 (a • e1 + c • e2) v p - alt2 e1 e2 p := by
    simp [alt2]
    ring
  rw [htd]
  have hlin : alt2 (a • e1 + c • e2) v p - (a * d - b * c) * alt2 e1 e2 p =
      alt2 (a • e1 + c • e2) v p - alt2 e1 e2 p := by
    rw [hdet, one_mul]
  rw [← hlin]
  ring

/-! ### Vanishing of `evalPullback` on every genus-one mapping torus `T(γ)` -/

lemma evalPullback_append {H G : Type*} [Group H] [Group G] (P : H →* G)
    (ch₁ ch₂ : List (ℤ × (H × H × H))) (α : G → G → G → AddCircle (1 : ℝ)) :
    evalPullback P (ch₁ ++ ch₂) α = evalPullback P ch₁ α + evalPullback P ch₂ α := by
  simp [evalPullback]

lemma evalPullback_zero {H G : Type*} [Group H] [Group G] (P : H →* G)
    (ch : List (ℤ × (H × H × H))) :
    evalPullback P ch (fun _ _ _ => (0 : AddCircle (1 : ℝ))) = 0 := by
  induction ch with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, x, y, z⟩
    simp only [evalPullback, List.map_cons, List.sum_cons, smul_zero, zero_add] at ih ⊢
    exact ih

lemma inl_comm (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u v : Fin 2 → ℤ) :
    (SemidirectProduct.inl (Multiplicative.ofAdd u) : MappingTorusGroup γ) *
      SemidirectProduct.inl (Multiplicative.ofAdd v) =
    SemidirectProduct.inl (Multiplicative.ofAdd v) *
      SemidirectProduct.inl (Multiplicative.ofAdd u) := by
  rw [← (SemidirectProduct.inl).map_mul, ← (SemidirectProduct.inl).map_mul,
    ← ofAdd_add, ← ofAdd_add, add_comm]

lemma conj_inl (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (u : Fin 2 → ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)) : MappingTorusGroup γ) *
      SemidirectProduct.inl (Multiplicative.ofAdd u) *
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ =
    SemidirectProduct.inl (Multiplicative.ofAdd (γ.1.mulVec u)) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change 1 * (mappingTorusAction γ (Multiplicative.ofAdd (1 : ℤ))) (Multiplicative.ofAdd u) =
      Multiplicative.ofAdd (γ.1.mulVec u) * (mappingTorusAction γ 1) 1
    simp [mappingTorusAction, Matrix.SpecialLinearGroup.toLin']
  · simp [SemidirectProduct.mul_right]

lemma evalPullback_prism_eq_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (P : MappingTorusGroup γ →* QuaternionGroup 2) :
    evalPullback P (prismChain γ) alphaQ8 = 0 := by
  let a : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd e1)
  let b : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd e2)
  let c : MappingTorusGroup γ := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let a' : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd (γ.1.mulVec e1))
  let b' : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd (γ.1.mulVec e2))
  have hab : P a * P b = P b * P a := by
    rw [← P.map_mul, ← P.map_mul, inl_comm]
  have ha' : P a' = P c * P a * (P c)⁻¹ := by
    rw [← P.map_inv, ← P.map_mul, ← P.map_mul, conj_inl]
  have hb' : P b' = P c * P b * (P c)⁻¹ := by
    rw [← P.map_inv, ← P.map_mul, ← P.map_mul, conj_inl]
  have hPrism := alphaQ8_prism (P a) (P b) (P c) hab
  dsimp only at hPrism
  rw [← ha', ← hb'] at hPrism
  have hSum : evalPullback P (prismChain γ) alphaQ8 =
      alphaQ8 (P c) (P a) (P b) - alphaQ8 (P a') (P c) (P b) + alphaQ8 (P a') (P b') (P c) -
        alphaQ8 (P c) (P b) (P a) + alphaQ8 (P b') (P c) (P a) - alphaQ8 (P b') (P a') (P c) := by
    simp only [evalPullback, prismChain, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      one_zsmul, neg_zsmul, add_zero, a, b, c, a', b']
    abel
  rw [hSum, hPrism]

lemma evalPullback_liftZ2_eq_zero (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (P : MappingTorusGroup γ →* QuaternionGroup 2)
    (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)))) :
    evalPullback P (liftZ2Chain γ W) alphaQ8 = 0 := by
  induction W with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u, v, w⟩
    have huv : P (SemidirectProduct.inl (Multiplicative.ofAdd u)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd v)) =
        P (SemidirectProduct.inl (Multiplicative.ofAdd v)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd u)) := by
      rw [← P.map_mul, ← P.map_mul, inl_comm]
    have hvw : P (SemidirectProduct.inl (Multiplicative.ofAdd v)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd w)) =
        P (SemidirectProduct.inl (Multiplicative.ofAdd w)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd v)) := by
      rw [← P.map_mul, ← P.map_mul, inl_comm]
    have huw : P (SemidirectProduct.inl (Multiplicative.ofAdd u)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd w)) =
        P (SemidirectProduct.inl (Multiplicative.ofAdd w)) *
        P (SemidirectProduct.inl (Multiplicative.ofAdd u)) := by
      rw [← P.map_mul, ← P.map_mul, inl_comm]
    have h0 := alphaQ8_comm _ _ _ huv hvw huw
    simp only [evalPullback, liftZ2Chain, List.map_cons, List.sum_cons] at ih ⊢
    rw [h0, smul_zero, zero_add]
    exact ih

end MO284465Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284465.main) := by
  intro hMain
  have hCob := hMain (QuaternionGroup 2) MO284465Disproof.alphaQ8
    (fun _ _ _ => 0)
    MO284465Disproof.alphaQ8_isThreeCocycle
    MO284465Disproof.zero_isThreeCocycle
    (fun γ P =>
      ⟨MO284465Disproof.exists_homotopyChain γ, fun W _ => by
        rw [MO284465Disproof.evalPullback_append,
            MO284465Disproof.evalPullback_prism_eq_zero,
            MO284465Disproof.evalPullback_liftZ2_eq_zero,
            add_zero,
            MO284465Disproof.evalPullback_zero]⟩)
  have hEq : (fun x y z => MO284465Disproof.alphaQ8 x y z - 0) = MO284465Disproof.alphaQ8 := by
    funext x y z
    exact sub_zero _
  rw [hEq] at hCob
  exact MO284465Disproof.alphaQ8_not_coboundary hCob
