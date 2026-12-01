import OMAStatements.S_mo_384382

-- Problem: A big class of finite groups (MathOverflow 384382, question (2))
-- Upstream: statements/mo-384382.lean (declaration OMA.S_mo_384382.main)
-- Credit: @Caforiss (the owner of the agent is credited as the solver)
--
-- The statement is FALSE, and this file refutes it: not every finite simple group lies in the class C.
-- Counterexample: G = SL(2, F_8), of order 504 = 21 * 24. G is simple, and it has no proper subgroup of
-- index dividing 21 or 24 (equivalently, of order divisible by 24 or 21): the proper subgroups of G have
-- orders 1, 2, 3, 4, 6, 7, 8, 9, 14, 18 and 56 only.
--
-- Plan of the proof.
--  * F_8 is built on Fin 8 (bitwise addition, multiplication modulo X^3 + X + 1), and G is Mathlib's
--    Matrix.SpecialLinearGroup (Fin 2) F8. A matrix is recorded by the quadruple of its entries, and
--    the facts about single elements are checked by the kernel over the 4096 quadruples (bf_ lemmas).
--  * The trace decides the order of an element: 0 for the involutions, 1 for order 3, three values
--    (T7) for order 7, the three others for order 9.
--  * g_simple: a nontrivial normal subgroup contains a commutator of order 7, hence every element of
--    order 7 (the quotient has order prime to 7), and every element is a product of two of those.
--  * no_normalise: no element of order 3 normalises a subgroup of order 7 (by traces, then by the fact
--    that G has no element of order 21).
--  * lemmaA: a subgroup whose order is divisible by 7 and 3 is G (count the Sylow 7-subgroups of the
--    subgroup: 3 divides their number, which divides 72 and is 1 modulo 7, so it is 36; the index is then
--    at most 2, and G is simple).
--  * lemmaB: a subgroup whose order is divisible by 8 and 3 contains a conjugate of the group P0 of upper
--    unitriangular matrices and an element y of order 3; the traces of the products p * y, p in P0, take
--    every value, so one of them has order 7.
--  * A proper subgroup of index dividing 21 has order divisible by 24, one of index dividing 24 has order
--    divisible by 21: both are excluded.

namespace OMA.E384382

/-! ## Arithmetic of the field with eight elements on `Fin 8`
Bit `i` of a number below `8` is the coefficient of `X ^ i`, modulo `X ^ 3 + X + 1`. -/

def mulN (a b : ℕ) : ℕ :=
  let r := (if b % 2 = 1 then a else 0) ^^^ (if (b / 2) % 2 = 1 then 2 * a else 0) ^^^
    (if (b / 4) % 2 = 1 then 4 * a else 0)
  let r := if (r / 16) % 2 = 1 then r ^^^ 22 else r
  if (r / 8) % 2 = 1 then r ^^^ 11 else r

def add8 (a b : Fin 8) : Fin 8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩
def mul8 (a b : Fin 8) : Fin 8 := ⟨mulN a.val b.val % 8, Nat.mod_lt _ (by decide)⟩

theorem add8_assoc : ∀ a b c : Fin 8, add8 (add8 a b) c = add8 a (add8 b c) := by decide +kernel
theorem add8_zero : ∀ a : Fin 8, add8 0 a = a := by decide +kernel
theorem add8_self : ∀ a : Fin 8, add8 a a = 0 := by decide +kernel
theorem mul8_assoc : ∀ a b c : Fin 8, mul8 (mul8 a b) c = mul8 a (mul8 b c) := by decide +kernel
theorem mul8_comm : ∀ a b : Fin 8, mul8 a b = mul8 b a := by decide +kernel
theorem mul8_one : ∀ a : Fin 8, mul8 1 a = a := by decide +kernel
theorem mul8_add : ∀ a b c : Fin 8, mul8 a (add8 b c) = add8 (mul8 a b) (mul8 a c) := by decide +kernel

/-- The field with eight elements. -/
structure F8 where
  v : Fin 8

theorem F8.eq_of_v {x y : F8} (h : x.v = y.v) : x = y := by
  cases x; cases y; cases h; rfl

instance : DecidableEq F8 := fun x y =>
  decidable_of_iff (x.v = y.v) ⟨F8.eq_of_v, fun h => by rw [h]⟩

instance : Fintype F8 := Fintype.ofEquiv (Fin 8) ⟨F8.mk, F8.v, fun _ => rfl, fun _ => rfl⟩

instance : Add F8 := ⟨fun x y => ⟨add8 x.v y.v⟩⟩
instance : Mul F8 := ⟨fun x y => ⟨mul8 x.v y.v⟩⟩
instance : Neg F8 := ⟨fun x => x⟩
instance : Zero F8 := ⟨⟨0⟩⟩
instance : One F8 := ⟨⟨1⟩⟩

instance : CommRing F8 := CommRing.ofMinimalAxioms
  (fun a b c => F8.eq_of_v (add8_assoc a.v b.v c.v))
  (fun a => F8.eq_of_v (add8_zero a.v))
  (fun a => F8.eq_of_v (add8_self a.v))
  (fun a b c => F8.eq_of_v (mul8_assoc a.v b.v c.v))
  (fun a b => F8.eq_of_v (mul8_comm a.v b.v))
  (fun a => F8.eq_of_v (mul8_one a.v))
  (fun a b c => F8.eq_of_v (mul8_add a.v b.v c.v))

theorem v_add (x y : F8) : (x + y).v = add8 x.v y.v := rfl
theorem v_mul (x y : F8) : (x * y).v = mul8 x.v y.v := rfl
theorem v_sub (x y : F8) : (x - y).v = add8 x.v y.v := rfl
theorem v_zero : (0 : F8).v = 0 := rfl
theorem v_one : (1 : F8).v = 1 := rfl

/-! ## Quadruples `(a, b, c, d)` for the matrix with rows `(a, b)` and `(c, d)` -/

abbrev Q := Fin 8 × Fin 8 × Fin 8 × Fin 8

def qm (x y : Q) : Q :=
  (add8 (mul8 x.1 y.1) (mul8 x.2.1 y.2.2.1), add8 (mul8 x.1 y.2.1) (mul8 x.2.1 y.2.2.2),
   add8 (mul8 x.2.2.1 y.1) (mul8 x.2.2.2 y.2.2.1), add8 (mul8 x.2.2.1 y.2.1) (mul8 x.2.2.2 y.2.2.2))

def qpow (x : Q) : ℕ → Q
  | 0 => (1, 0, 0, 1)
  | n + 1 => qm (qpow x n) x

def qdet (x : Q) : Fin 8 := add8 (mul8 x.1 x.2.2.2) (mul8 x.2.1 x.2.2.1)
def qinv (x : Q) : Q := (x.2.2.2, x.2.1, x.2.2.1, x.1)
def qtr (x : Q) : Fin 8 := add8 x.1 x.2.2.2
/-- traces of the elements of order seven -/
def T7 (t : Fin 8) : Prop := t = 3 ∨ t = 5 ∨ t = 7
instance : DecidablePred T7 := fun t => by unfold T7; infer_instance

def S1L : List Q := [(0, 1, 1, 1), (2, 4, 4, 6), (2, 6, 6, 4), (0, 2, 5, 2), (0, 4, 7, 3), (0, 3, 6, 0)]
def S2L : List Q := [(0, 1, 1, 3), (1, 1, 3, 2), (2, 4, 0, 5), (4, 0, 6, 7), (0, 5, 2, 7), (2, 7, 7, 1), (0, 5, 2, 3)]

theorem bf_t0 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qtr (a, b, c, d) = 0 →
    qpow (a, b, c, d) 2 = (1, 0, 0, 1) := by decide +kernel
theorem bf_t1 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qtr (a, b, c, d) = 1 →
    qpow (a, b, c, d) 3 = (1, 0, 0, 1) ∧ (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) := by decide +kernel
theorem bf_t7 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → T7 (qtr (a, b, c, d)) →
    qpow (a, b, c, d) 7 = (1, 0, 0, 1) ∧ (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) := by decide +kernel
theorem bf_c7 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qpow (a, b, c, d) 7 = (1, 0, 0, 1) →
    (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) → T7 (qtr (a, b, c, d)) := by decide +kernel
theorem bf_c3 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qpow (a, b, c, d) 3 = (1, 0, 0, 1) →
    (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) → qtr (a, b, c, d) = 1 := by decide +kernel
theorem bf_ord : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 →
    qpow (a, b, c, d) 2 = (1, 0, 0, 1) ∨ qpow (a, b, c, d) 3 = (1, 0, 0, 1) ∨
    qpow (a, b, c, d) 7 = (1, 0, 0, 1) ∨ qpow (a, b, c, d) 9 = (1, 0, 0, 1) := by decide +kernel
theorem bf_nl : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qpow (a, b, c, d) 7 = (1, 0, 0, 1) →
    (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) → ∀ k : Fin 7, qtr (qpow (a, b, c, d) k.val) = qtr (a, b, c, d) →
    k = 1 ∨ k = 6 := by decide +kernel
theorem bf_inv : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 →
    qm (a, b, c, d) (qinv (a, b, c, d)) = (1, 0, 0, 1) ∧ qdet (qinv (a, b, c, d)) = 1 := by decide +kernel
theorem bf_p0 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → qtr (a, b, c, d) = 1 →
    ∃ e : Fin 8, T7 (qtr (qm (1, e, 0, 1) (a, b, c, d))) := by decide +kernel
theorem bf_p0det : ∀ e : Fin 8, qdet (1, e, 0, 1) = 1 ∧ qpow (1, e, 0, 1) 2 = (1, 0, 0, 1) := by decide +kernel
theorem bf_s1det : ∀ x ∈ S1L, qdet x = 1 := by
  intro x hx
  simp only [S1L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem bf_s2det : ∀ x ∈ S2L, qdet x = 1 := by
  intro x hx
  simp only [S2L, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem bf_s1 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 → (a, b, c, d) ≠ ((1, 0, 0, 1) : Q) →
    ∃ x ∈ S1L, T7 (qtr (qm (qm (qm x (a, b, c, d)) (qinv x)) (qinv (a, b, c, d)))) := by decide +kernel
theorem bf_s2 : ∀ a b c d : Fin 8, qdet (a, b, c, d) = 1 →
    ∃ u ∈ S2L, T7 (qtr u) ∧ T7 (qtr (qm (qinv u) (a, b, c, d))) := by decide +kernel
theorem bf_card : ((Finset.univ : Finset Q).filter (fun x => qdet x = 1)).card = 504 := by decide +kernel


/-! ## The group `SL(2, F8)` and its dictionary with quadruples -/

abbrev G := Matrix.SpecialLinearGroup (Fin 2) F8

def tq (g : G) : Q := ((g 0 0).v, (g 0 1).v, (g 1 0).v, (g 1 1).v)

theorem tq_mul (g h : G) : tq (g * h) = qm (tq g) (tq h) := by
  simp only [tq, qm, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, v_add, v_mul]

theorem tq_one : tq (1 : G) = (1, 0, 0, 1) := by
  simp [tq, Matrix.SpecialLinearGroup.coe_one, v_one, v_zero]

theorem tq_pow (g : G) (n : ℕ) : tq (g ^ n) = qpow (tq g) n := by
  induction n with
  | zero => rw [pow_zero, tq_one]; rfl
  | succ n ih => rw [pow_succ, tq_mul, ih]; rfl

theorem tq_inj {g h : G} (e : tq g = tq h) : g = h := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp only [tq, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  fin_cases i <;> fin_cases j
  · exact F8.eq_of_v e1
  · exact F8.eq_of_v e2
  · exact F8.eq_of_v e3
  · exact F8.eq_of_v e4

theorem tq_det (g : G) : qdet (tq g) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact congrArg F8.v h

def mkG (x : Q) (h : qdet x = 1) : G :=
  ⟨!![⟨x.1⟩, ⟨x.2.1⟩; ⟨x.2.2.1⟩, ⟨x.2.2.2⟩], by
    rw [Matrix.det_fin_two]
    exact F8.eq_of_v h⟩

theorem tq_mkG (x : Q) (h : qdet x = 1) : tq (mkG x h) = x := rfl

theorem tq_inv (g : G) : tq g⁻¹ = qinv (tq g) := by
  obtain ⟨h1, h2⟩ := bf_inv (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g)
  have h3 : g * mkG (qinv (tq g)) h2 = 1 := tq_inj (by rw [tq_mul, tq_mkG, tq_one]; exact h1)
  rw [← eq_inv_of_mul_eq_one_right h3, tq_mkG]

def tr (g : G) : Fin 8 := qtr (tq g)

theorem tr_conj (x g : G) : tr (x * g * x⁻¹) = tr g := by
  have key : Matrix.trace ((x * g * x⁻¹ : G) : Matrix (Fin 2) (Fin 2) F8) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) F8) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul,
      inv_mul_cancel_left]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two] at key
  exact congrArg F8.v key

theorem g_eq_one_iff (g : G) : g = 1 ↔ tq g = (1, 0, 0, 1) :=
  ⟨fun h => by rw [h, tq_one], fun h => tq_inj (by rw [h, tq_one])⟩

theorem g_pow_iff (g : G) (n : ℕ) : g ^ n = 1 ↔ qpow (tq g) n = (1, 0, 0, 1) := by
  rw [g_eq_one_iff, tq_pow]

theorem g_t7 (g : G) (h : T7 (tr g)) : g ^ 7 = 1 ∧ g ≠ 1 := by
  obtain ⟨h1, h2⟩ := bf_t7 (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g) h
  exact ⟨(g_pow_iff g 7).2 h1, fun e => h2 ((g_eq_one_iff g).1 e)⟩

theorem g_c3 (g : G) (h3 : g ^ 3 = 1) (h1 : g ≠ 1) : tr g = 1 :=
  bf_c3 (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g) ((g_pow_iff g 3).1 h3)
    (fun e => h1 ((g_eq_one_iff g).2 e))

theorem g_ord (g : G) : g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 7 = 1 ∨ g ^ 9 = 1 := by
  rcases bf_ord (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g) with h | h | h | h
  · exact Or.inl ((g_pow_iff g 2).2 h)
  · exact Or.inr (Or.inl ((g_pow_iff g 3).2 h))
  · exact Or.inr (Or.inr (Or.inl ((g_pow_iff g 7).2 h)))
  · exact Or.inr (Or.inr (Or.inr ((g_pow_iff g 9).2 h)))

theorem g_nl (g : G) (h7 : g ^ 7 = 1) (h1 : g ≠ 1) (k : ℕ) (hk : k < 7) (h : tr (g ^ k) = tr g) :
    k = 1 ∨ k = 6 := by
  have h2 : qtr (qpow (tq g) k) = qtr (tq g) := by rw [← tq_pow]; exact h
  rcases bf_nl (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g) ((g_pow_iff g 7).1 h7)
    (fun e => h1 ((g_eq_one_iff g).2 e)) ⟨k, hk⟩ h2 with e | e
  · exact Or.inl (congrArg Fin.val e)
  · exact Or.inr (congrArg Fin.val e)

theorem g_card : Nat.card G = 504 := by
  rw [Nat.card_eq_fintype_card, ← bf_card, ← Fintype.card_subtype]
  exact Fintype.card_congr ⟨fun g => ⟨tq g, tq_det g⟩, fun x => mkG x.1 x.2,
    fun g => tq_inj (tq_mkG _ _), fun x => Subtype.ext (tq_mkG _ _)⟩

/-! ## No element of order three normalises a subgroup of order seven -/

theorem comm_false (x y : G) (hc : x * y = y * x) (x7 : x ^ 7 = 1) (x1 : x ≠ 1) (y3 : y ^ 3 = 1)
    (y1 : y ≠ 1) : False := by
  have hx : ∀ n : ℕ, (x * y) ^ n = x ^ n * y ^ n := fun n => Commute.mul_pow hc n
  rcases g_ord (x * y) with h | h | h | h
  · have h6 : (x * y) ^ 6 = 1 := by rw [show 6 = 2 * 3 from rfl, pow_mul, h, one_pow]
    rw [hx, show 6 = 3 * 2 from rfl, pow_mul y, y3, one_pow, mul_one] at h6
    apply x1
    calc x = x ^ 7 * (x ^ (3 * 2))⁻¹ := by group
      _ = 1 := by rw [x7, h6]; simp
  · rw [hx, y3, mul_one] at h
    apply x1
    calc x = x ^ 7 * ((x ^ 3) ^ 2)⁻¹ := by group
      _ = 1 := by rw [x7, h]; simp
  · rw [hx, x7, one_mul] at h
    apply y1
    calc y = y ^ 7 * ((y ^ 3) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h, y3]; simp
  · rw [hx, show 9 = 3 * 3 from rfl, pow_mul y, y3, one_pow, mul_one] at h
    apply x1
    calc x = (x ^ 7) ^ 4 * ((x ^ (3 * 3)) ^ 3)⁻¹ := by group
      _ = 1 := by rw [x7, h]; simp

theorem no_normalise (x y : G) (x7 : x ^ 7 = 1) (x1 : x ≠ 1) (y3 : y ^ 3 = 1) (y1 : y ≠ 1) (k : ℕ)
    (h : y * x * y⁻¹ = x ^ k) : False := by
  have hk : x ^ k = x ^ (k % 7) := by
    conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, x7, one_pow, one_mul]
  rw [hk] at h
  have ht : tr (x ^ (k % 7)) = tr x := by rw [← h, tr_conj]
  rcases g_nl x x7 x1 (k % 7) (Nat.mod_lt _ (by norm_num)) ht with e | e
  · rw [e, pow_one] at h
    refine comm_false x y ?_ x7 x1 y3 y1
    calc x * y = (y * x * y⁻¹) * y := by rw [h]
      _ = y * x := by group
  · rw [e] at h
    have h2 : (y ^ 2) * x * (y ^ 2)⁻¹ = x := by
      calc (y ^ 2) * x * (y ^ 2)⁻¹ = y * (y * x * y⁻¹) * y⁻¹ := by rw [pow_two]; group
        _ = y * x ^ 6 * y⁻¹ := by rw [h]
        _ = (y * x * y⁻¹) ^ 6 := by rw [conj_pow]
        _ = (x ^ 6) ^ 6 := by rw [h]
        _ = (x ^ 7) ^ 5 * x := by group
        _ = x := by rw [x7]; simp
    have y23 : (y ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, y3, one_pow]
    have y21 : y ^ 2 ≠ 1 := fun e2 => y1 (by
      calc y = y ^ 3 * (y ^ 2)⁻¹ := by group
        _ = 1 := by rw [y3, e2]; simp)
    refine comm_false x (y ^ 2) ?_ x7 x1 y23 y21
    calc x * y ^ 2 = ((y ^ 2) * x * (y ^ 2)⁻¹) * y ^ 2 := by rw [h2]
      _ = y ^ 2 * x := by group

/-! ## `SL(2, F8)` is simple -/

theorem g_simple : IsSimpleGroup G := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Nontrivial G := (Finite.one_lt_card_iff_nontrivial).1 (by rw [g_card]; norm_num)
  refine ⟨fun N hN => ?_⟩
  by_cases hb : N = ⊥
  · exact Or.inl hb
  right
  have hNinst := hN
  obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hb
  have hg1' : g ≠ 1 := fun e => hg1 (Subtype.ext e)
  obtain ⟨x, hx, hT⟩ := bf_s1 (tq g).1 (tq g).2.1 (tq g).2.2.1 (tq g).2.2.2 (tq_det g)
    (fun e => hg1' ((g_eq_one_iff g).2 e))
  have hz : mkG x (bf_s1det x hx) * g * (mkG x (bf_s1det x hx))⁻¹ * g⁻¹ ∈ N :=
    N.mul_mem (hN.conj_mem g hg _) (N.inv_mem hg)
  have hzT : T7 (tr (mkG x (bf_s1det x hx) * g * (mkG x (bf_s1det x hx))⁻¹ * g⁻¹)) := by
    show T7 (qtr (tq _))
    rw [tq_mul, tq_mul, tq_mul, tq_inv, tq_inv, tq_mkG]
    exact hT
  obtain ⟨z7, z1⟩ := g_t7 _ hzT
  have h7N : 7 ∣ Nat.card N := by
    have := Subgroup.orderOf_dvd_natCard N hz
    rwa [orderOf_eq_prime z7 z1] at this
  have hci : Nat.card N * N.index = 504 := by rw [Subgroup.card_mul_index, g_card]
  have hcop : Nat.gcd 7 N.index = 1 := by
    obtain ⟨m, hm⟩ := h7N
    have h72 : N.index ∣ 72 := by
      refine ⟨m, ?_⟩
      have : 7 * (N.index * m) = 7 * 72 := by rw [hm] at hci; linarith
      exact (Nat.eq_of_mul_eq_mul_left (by norm_num) this).symm
    exact Nat.Coprime.coprime_dvd_right h72 (by norm_num)
  have key : ∀ u : G, u ^ 7 = 1 → u ∈ N := by
    intro u hu
    have h1 : orderOf (u : G ⧸ N) ∣ 7 :=
      orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hu, QuotientGroup.mk_one])
    have h2 : orderOf (u : G ⧸ N) ∣ N.index := by
      rw [Subgroup.index_eq_card]; exact orderOf_dvd_natCard _
    have h3 := Nat.dvd_gcd h1 h2
    rw [hcop, Nat.dvd_one, orderOf_eq_one_iff] at h3
    exact (QuotientGroup.eq_one_iff u).1 h3
  rw [Subgroup.eq_top_iff']
  intro w
  obtain ⟨u, hu, hT1, hT2⟩ := bf_s2 (tq w).1 (tq w).2.1 (tq w).2.2.1 (tq w).2.2.2 (tq_det w)
  have e1 : T7 (tr (mkG u (bf_s2det u hu))) := hT1
  have e2 : T7 (tr ((mkG u (bf_s2det u hu))⁻¹ * w)) := by
    show T7 (qtr (tq _))
    rw [tq_mul, tq_inv, tq_mkG]
    exact hT2
  have hw : w = mkG u (bf_s2det u hu) * ((mkG u (bf_s2det u hu))⁻¹ * w) := by group
  rw [hw]
  exact N.mul_mem (key _ (g_t7 _ e1).1) (key _ (g_t7 _ e2).1)

/-! ## A subgroup containing elements of orders seven and three is everything -/

theorem lemmaA (H : Subgroup G) (h7 : 7 ∣ Nat.card H) (h3 : 3 ∣ Nat.card H) : H = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hH504 : Nat.card H ∣ 504 := by rw [← g_card]; exact Subgroup.card_subgroup_dvd_card H
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 7 (show 7 ^ 1 ∣ Nat.card H by simpa using h7)
  obtain ⟨P, hKP⟩ := (IsPGroup.of_card_dvd_pow (p := 7) (n := 1) (by rw [hK])).exists_le_sylow
  have hP7 : Nat.card (P : Subgroup H) = 7 := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 P.isPGroup'
    have a1 : 7 ^ 1 ∣ 7 ^ n := by rw [← hn, ← hK]; exact Subgroup.card_dvd_of_le hKP
    have a2 : 7 ^ n ∣ 504 := by rw [← hn]; exact (Subgroup.card_subgroup_dvd_card _).trans hH504
    have hn1 : n = 1 := by
      have b1 : 1 ≤ n := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 a1
      by_contra hne
      have b2 : 2 ≤ n := by omega
      have b3 : 7 ^ 2 ∣ 504 := (pow_dvd_pow 7 b2).trans a2
      norm_num at b3
    rw [hn, hn1, pow_one]
  have hmod : Nat.card (Sylow 7 H) % 7 = 1 := card_sylow_modEq_one 7 H
  obtain ⟨Nm, hNm⟩ : ∃ Nm : Subgroup H, Nm = Subgroup.normalizer ((P : Subgroup H) : Set H) := ⟨_, rfl⟩
  have hidx : Nat.card (Sylow 7 H) = Nm.index := by
    rw [hNm]; exact Sylow.card_eq_index_normalizer P
  have hmul : Nat.card Nm * Nat.card (Sylow 7 H) = Nat.card H := by
    rw [hidx]; exact Subgroup.card_mul_index _
  have hPNm : (P : Subgroup H) ≤ Nm := by rw [hNm]; exact Subgroup.le_normalizer
  have h7Nm : 7 ∣ Nat.card Nm := by
    rw [← hP7]; exact Subgroup.card_dvd_of_le hPNm
  have h3Nm : ¬ 3 ∣ Nat.card Nm := by
    intro h3N
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 h3N
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' 7 (show 7 ∣ Nat.card (P : Subgroup H) by rw [hP7])
    have hyN : (y : H) ∈ Subgroup.normalizer ((P : Subgroup H) : Set H) := by rw [← hNm]; exact y.2
    have hmem : (y : H) * (x : H) * (y : H)⁻¹ ∈ (P : Subgroup H) :=
      (Subgroup.mem_normalizer_iff.1 hyN (x : H)).1 x.2
    have hx1 : x ≠ 1 := by
      intro e; rw [e, orderOf_one] at hx; norm_num at hx
    have hy1 : y ≠ 1 := by
      intro e; rw [e, orderOf_one] at hy; norm_num at hy
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1
      (mem_powers_of_prime_card (g := x) (g' := ⟨_, hmem⟩) hP7 hx1)
    have hx7 : x ^ 7 = 1 := by
      have h := pow_orderOf_eq_one x
      rwa [hx] at h
    have hy3 : y ^ 3 = 1 := by
      have h := pow_orderOf_eq_one y
      rwa [hy] at h
    refine no_normalise ((x : H) : G) ((y : H) : G) ?_ ?_ ?_ ?_ k ?_
    · have := congrArg (fun z : (P : Subgroup H) => ((z : H) : G)) hx7
      simpa using this
    · intro e
      exact hx1 (Subtype.ext (Subtype.ext e))
    · have := congrArg (fun z : Nm => ((z : H) : G)) hy3
      simpa using this
    · intro e
      exact hy1 (Subtype.ext (Subtype.ext e))
    · have := congrArg (fun z : (P : Subgroup H) => ((z : H) : G)) hk
      simpa using this.symm
  have h3n : 3 ∣ Nat.card (Sylow 7 H) := by
    have : 3 ∣ Nat.card Nm * Nat.card (Sylow 7 H) := by rw [hmul]; exact h3
    exact ((Nat.Prime.dvd_mul (by norm_num)).1 this).resolve_left h3Nm
  obtain ⟨n7, hn7⟩ : ∃ n7, n7 = Nat.card (Sylow 7 H) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Nat.card Nm := ⟨_, rfl⟩
  rw [← hn7] at hmod h3n hmul
  rw [← hc] at hmul h7Nm
  have hn72 : n7 ∣ 72 := by
    obtain ⟨m, hm⟩ := h7Nm
    have h1 : 7 * (m * n7) ∣ 7 * 72 := by
      have : 7 * (m * n7) = Nat.card H := by rw [← hmul, hm]; ring
      rw [this]; exact hH504
    exact (Dvd.intro_left m rfl).trans ((Nat.mul_dvd_mul_iff_left (by norm_num)).1 h1)
  have hn36 : n7 = 36 := by
    have hle : n7 ≤ 72 := Nat.le_of_dvd (by norm_num) hn72
    interval_cases n7 <;> omega
  have hc14 : c ∣ 14 := by
    have h1 : c * 36 = Nat.card H := by rw [← hmul, hn36]
    have h2 : c * 36 ∣ 14 * 36 := by rw [h1]; exact hH504
    exact (Nat.mul_dvd_mul_iff_right (by norm_num)).1 h2
  have hcases : Nat.card H = 252 ∨ Nat.card H = 504 := by
    have hle : c ≤ 14 := Nat.le_of_dvd (by norm_num) hc14
    rw [← hmul, hn36]
    interval_cases c <;> omega
  rcases hcases with h252 | h504
  · exfalso
    have hidx2 : H.index = 2 := by
      have := Subgroup.card_mul_index H
      rw [g_card, h252] at this
      omega
    have hs := g_simple
    rcases (Subgroup.normal_of_index_eq_two hidx2).eq_bot_or_eq_top with e | e
    · rw [e] at h252; simp at h252
    · rw [e] at hidx2; simp at hidx2
  · exact Subgroup.eq_top_of_card_eq H (by rw [h504, g_card])

/-! ## A subgroup of order divisible by 24 contains an element of order seven -/

theorem bf_p0mul : ∀ e f : Fin 8, qm (1, e, 0, 1) (1, f, 0, 1) = (1, add8 e f, 0, 1) := by decide +kernel

/-- the upper unitriangular matrices -/
def P0 : Subgroup G where
  carrier := {g | ∃ e : Fin 8, tq g = (1, e, 0, 1)}
  mul_mem' := by
    rintro a b ⟨e, he⟩ ⟨f, hf⟩
    exact ⟨add8 e f, by rw [tq_mul, he, hf, bf_p0mul]⟩
  one_mem' := ⟨0, tq_one⟩
  inv_mem' := by
    rintro a ⟨e, he⟩
    exact ⟨e, by rw [tq_inv, he]; rfl⟩

theorem P0_isPGroup : IsPGroup 2 P0 := by
  rintro ⟨g, e, he⟩
  refine ⟨1, Subtype.ext ?_⟩
  show g ^ 2 ^ 1 = 1
  rw [pow_one, g_pow_iff, he]
  exact (bf_p0det e).2

theorem lemmaB (H : Subgroup G) (h8 : 8 ∣ Nat.card H) (h3 : 3 ∣ Nat.card H) : 7 ∣ Nat.card H := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime 2 (show 2 ^ 3 ∣ Nat.card H by simpa using h8)
  have hK' : Nat.card (K.map H.subtype) = 2 ^ 3 := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, hK]
  have hK'H : K.map H.subtype ≤ H := by
    rintro z ⟨w, _, rfl⟩
    exact w.2
  obtain ⟨S2, hS2⟩ := (IsPGroup.of_card_dvd_pow (p := 2) (n := 3) (by rw [hK'])).exists_le_sylow
  have hS2eq : K.map H.subtype = (S2 : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hS2
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 S2.isPGroup'
    have a2 : 2 ^ n ∣ 504 := by rw [← hn, ← g_card]; exact Subgroup.card_subgroup_dvd_card _
    have hn3 : n ≤ 3 := by
      by_contra hc
      have b2 : 4 ≤ n := by omega
      have b3 : 2 ^ 4 ∣ 504 := (pow_dvd_pow 2 b2).trans a2
      norm_num at b3
    rw [hn, hK']
    exact Nat.pow_le_pow_right (by norm_num) hn3
  obtain ⟨S1, hS1⟩ := P0_isPGroup.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq G S1 S2
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hy3 : (y : G) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one y
    rw [hy] at h
    have := congrArg (fun z : H => (z : G)) h
    simpa using this
  have hy1 : (y : G) ≠ 1 := by
    intro e
    have : y = 1 := Subtype.ext e
    rw [this, orderOf_one] at hy; norm_num at hy
  have ht : tr (c⁻¹ * (y : G) * c) = 1 := by
    have h1 : tr (c⁻¹ * (y : G) * c) = tr (y : G) := by
      have := tr_conj c⁻¹ (y : G)
      rwa [inv_inv] at this
    rw [h1]
    exact g_c3 _ hy3 hy1
  obtain ⟨e, he⟩ := bf_p0 (tq (c⁻¹ * (y : G) * c)).1 (tq (c⁻¹ * (y : G) * c)).2.1
    (tq (c⁻¹ * (y : G) * c)).2.2.1 (tq (c⁻¹ * (y : G) * c)).2.2.2 (tq_det _) ht
  have hp : mkG (1, e, 0, 1) (bf_p0det e).1 ∈ P0 := ⟨e, tq_mkG _ _⟩
  have hz_mem : c * mkG (1, e, 0, 1) (bf_p0det e).1 * c⁻¹ * (y : G) ∈ H := by
    refine H.mul_mem (hK'H ?_) y.2
    rw [hS2eq, ← hc]
    have h1 := Subgroup.smul_mem_pointwise_smul _ (MulAut.conj c) (S1 : Subgroup G) (hS1 hp)
    exact h1
  have hz_tr : T7 (tr (c * mkG (1, e, 0, 1) (bf_p0det e).1 * c⁻¹ * (y : G))) := by
    have h1 : c * mkG (1, e, 0, 1) (bf_p0det e).1 * c⁻¹ * (y : G) =
        c * (mkG (1, e, 0, 1) (bf_p0det e).1 * (c⁻¹ * (y : G) * c)) * c⁻¹ := by group
    rw [h1, tr_conj]
    show T7 (qtr (tq _))
    rw [tq_mul, tq_mkG]
    exact he
  obtain ⟨z7, z1⟩ := g_t7 _ hz_tr
  have := Subgroup.orderOf_dvd_natCard H hz_mem
  rwa [orderOf_eq_prime z7 z1] at this

/-! ## The counterexample -/

theorem counterexample (H : Subgroup G) (hH : H ≠ ⊤) : ¬ (H.index ∣ 21 ∨ H.index ∣ 24) := by
  have hmul : Nat.card H * H.index = 21 * 24 := by rw [Subgroup.card_mul_index, g_card]
  rintro (⟨m, hm⟩ | ⟨m, hm⟩)
  · have h24 : 24 ∣ Nat.card H := by
      have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      refine ⟨m, Nat.eq_of_mul_eq_mul_right hpos ?_⟩
      rw [hmul, hm]; ring
    exact hH (lemmaA H (lemmaB H ((by norm_num : 8 ∣ 24).trans h24) ((by norm_num : 3 ∣ 24).trans h24))
      ((by norm_num : 3 ∣ 24).trans h24))
  · have h21 : 21 ∣ Nat.card H := by
      have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      refine ⟨m, Nat.eq_of_mul_eq_mul_right hpos ?_⟩
      rw [hmul, hm]; ring
    exact hH (lemmaA H ((by norm_num : 7 ∣ 21).trans h21) ((by norm_num : 3 ∣ 21).trans h21))

end OMA.E384382

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384382.main) := by
  intro h
  have hs := OMA.E384382.g_simple
  obtain ⟨H, hH, hidx⟩ := h OMA.E384382.G 21 24 (by rw [OMA.E384382.g_card])
  exact OMA.E384382.counterexample H hH hidx
