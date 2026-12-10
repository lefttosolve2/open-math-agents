import OMAStatements.S_mo_308851

namespace OMA.P_mo_308851

open OMA.S_mo_308851

/-!
# Constructive proof of mo-308851

Pure constructive proof ([propext, Quot.sound], zero Classical.choice) of:
1. Explicit Hilbert function H^0(X, L(a, b)(m)) ~= K^{nodalHilb a b m} on X = V(xy) in P^2_K;
2. Exact Picard classification L(a, b) ~= L(a', b') <-> a = a' /\ b = b' via constructive
   degree bounds on units of K[u] and K[s,t]/(st);
3. Positive witnesses L(1, -1), L(-1, 1), full Hilbert polynomial and Hilbert function
   classifications, and explicit zero-divisor mechanism;
4. Integral-domain obstruction via constructive pivot elimination over any FieldData K;
5. Concrete F_2 instantiation on Bool.
-/

-- ============================================================================
-- Section 1: Field arithmetic, natSum, and basic extensionality
-- ============================================================================

section FieldHelpers

variable {K : Type} (F : FieldData K)

private theorem f_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact f_add_left_cancel F h

private theorem f_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have h2 : F.add (F.mul a F.zero) F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [f_add_zero]; exact h
  exact (f_add_left_cancel F h2).symm

private theorem f_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm]; exact f_mul_zero F a

private theorem f_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_neg_unique {a b : K} (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 : F.add a b = F.add a (F.neg a) := by rw [h, f_add_right_neg]
  exact f_add_left_cancel F h1

private theorem f_neg_zero : F.neg F.zero = F.zero :=
  (f_neg_unique F (F.zero_add F.zero)).symm

private theorem f_neg_neg (a : K) : F.neg (F.neg a) = a :=
  (f_neg_unique F (F.add_left_neg a)).symm

private theorem f_mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply f_neg_unique F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_neg_one_mul (a : K) : F.mul (F.neg F.one) a = F.neg a := by
  rw [f_neg_mul, F.one_mul]

private theorem f_sub_eq_zero_iff (a b : K) : F.add a (F.neg b) = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    rw [F.add_assoc, F.add_left_neg, f_add_zero, F.zero_add] at h1
    exact h1
  · intro h; rw [h, f_add_right_neg]

private theorem f_inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm]; exact F.mul_inv_cancel ha

private theorem f_mul_ne_zero {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, f_inv_mul_cancel F ha, F.one_mul, f_mul_zero] at h1
  exact hb h1

private theorem natSum_zero (n : Nat) (g : Nat → K) (h : ∀ i, i < n → g i = F.zero) :
    natSum F n g = F.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), F.zero_add]

private theorem natSum_single (n j : Nat) (hj : j < n) (g : Nat → K)
    (h : ∀ i, i < n → i ≠ j → g i = F.zero) :
    natSum F n g = g j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    dsimp only [natSum]
    by_cases hjm : j = m
    · subst hjm
      rw [natSum_zero F j g (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), F.zero_add]
    · have hlt : j < m := by omega
      rw [ih hlt (fun i hi hne => h i (Nat.lt_succ_of_lt hi) hne),
          h m (Nat.lt_succ_self m) (Ne.symm hjm), f_add_zero]

private theorem natSum_congr (n : Nat) (g1 g2 : Nat → K) (h : ∀ i, i < n → g1 i = g2 i) :
    natSum F n g1 = natSum F n g2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem poly_ext {p q : Poly F} (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  cases p; cases q; congr 1; funext i; exact h i

private theorem laurent_ext {g1 g2 : Laurent F} (h : ∀ k, g1.coeff k = g2.coeff k) : g1 = g2 := by
  cases g1; cases g2; congr 1; funext k; exact h k

private theorem node_ext {f g : NodeRing F}
    (hc0 : f.c0 = g.c0) (hcs : f.cs = g.cs) (hct : f.ct = g.ct) : f = g := by
  cases f; cases g; simp only [NodeRing.mk.injEq]; exact ⟨hc0, hcs, hct⟩

private theorem gs_ext {a b m : Int} {σ τ : GlobalSection F a b m}
    (hx : σ.fx = τ.fx) (hy : σ.fy = τ.fy) (hz : σ.fz = τ.fz) : σ = τ := by
  cases σ; cases τ; simp only [GlobalSection.mk.injEq]; exact ⟨hx, hy, hz⟩

private theorem vec_ext {d : Nat} {v w : Fin d → K} (h : ∀ i, v i = w i) : v = w :=
  funext h

private def vecZero {d : Nat} : Fin d → K := fun _ => F.zero

private theorem vecAdd_zero_left {d : Nat} (v : Fin d → K) : vecAdd F (vecZero F) v = v :=
  funext (fun i => F.zero_add (v i))

private theorem vecAdd_zero_right {d : Nat} (v : Fin d → K) : vecAdd F v (vecZero F) = v :=
  funext (fun i => f_add_zero F (v i))

private theorem vecAdd_comm {d : Nat} (v w : Fin d → K) : vecAdd F v w = vecAdd F w v :=
  funext (fun i => F.add_comm (v i) (w i))

private theorem vecAdd_assoc {d : Nat} (u v w : Fin d → K) :
    vecAdd F (vecAdd F u v) w = vecAdd F u (vecAdd F v w) :=
  funext (fun i => F.add_assoc (u i) (v i) (w i))

private theorem vecSmul_zero {d : Nat} (c : K) : vecSmul F c (vecZero F (d := d)) = vecZero F :=
  funext (fun _ => f_mul_zero F c)

private theorem vecSmul_add {d : Nat} (c : K) (v w : Fin d → K) :
    vecSmul F c (vecAdd F v w) = vecAdd F (vecSmul F c v) (vecSmul F c w) :=
  funext (fun i => F.left_distrib c (v i) (w i))

private theorem vecAdd_smul {d : Nat} (c1 c2 : K) (v : Fin d → K) :
    vecSmul F (F.add c1 c2) v = vecAdd F (vecSmul F c1 v) (vecSmul F c2 v) :=
  funext (fun i => f_right_distrib F c1 c2 (v i))

private theorem vecSmul_smul {d : Nat} (c1 c2 : K) (v : Fin d → K) :
    vecSmul F c1 (vecSmul F c2 v) = vecSmul F (F.mul c1 c2) v :=
  funext (fun i => (F.mul_assoc c1 c2 (v i)).symm)

private theorem vecAdd_neg_one_smul {d : Nat} (v : Fin d → K) :
    vecAdd F v (vecSmul F (F.neg F.one) v) = vecZero F := by
  funext i
  dsimp only [vecAdd, vecSmul, vecZero]
  rw [f_neg_one_mul, f_add_right_neg]

end FieldHelpers

-- ============================================================================
-- Section 2: Units in Poly F and NodeRing F, and Picard classification
-- ============================================================================

section UnitsAndPicard

variable {K : Type} (F : FieldData K)

private theorem has_max_nonzero (f : Nat → K) (N : Nat) (hsupp : ∀ i, N ≤ i → f i = F.zero) :
    (∀ i, f i = F.zero) ∨ (∃ d, f d ≠ F.zero ∧ ∀ i, d < i → f i = F.zero) := by
  induction N with
  | zero => exact Or.inl (fun i => hsupp i (Nat.zero_le i))
  | succ m ih =>
    match F.decEq (f m) F.zero with
    | isFalse hne =>
      exact Or.inr ⟨m, hne, fun i hi => hsupp i hi⟩
    | isTrue heq =>
      apply ih
      intro i hi
      by_cases him : i = m
      · rw [him]; exact heq
      · exact hsupp i (by omega)

private theorem poly_unit_const {p : Poly F} (hp : IsPolyUnit F p) :
    p.coeff 0 ≠ F.zero ∧ ∀ i, 1 ≤ i → p.coeff i = F.zero := by
  rcases hp with ⟨q, hpq⟩
  rcases p.supp with ⟨Np, hNp⟩
  rcases q.supp with ⟨Nq, hNq⟩
  have hp_nz : ¬ (∀ i, p.coeff i = F.zero) := by
    intro hall
    have h0 := congrArg (fun r : Poly F => r.coeff 0) hpq
    dsimp only [polyMul, polyOne, natSum] at h0
    rw [hall 0, f_zero_mul, F.zero_add] at h0
    exact F.zero_ne_one h0
  have hq_nz : ¬ (∀ i, q.coeff i = F.zero) := by
    intro hall
    have h0 := congrArg (fun r : Poly F => r.coeff 0) hpq
    dsimp only [polyMul, polyOne, natSum] at h0
    rw [hall 0, f_mul_zero, F.zero_add] at h0
    exact F.zero_ne_one h0
  rcases (has_max_nonzero F p.coeff Np hNp).resolve_left hp_nz with ⟨dp, hdp_ne, hdp_max⟩
  rcases (has_max_nonzero F q.coeff Nq hNq).resolve_left hq_nz with ⟨dq, hdq_ne, hdq_max⟩
  have hlead : (polyMul F p q).coeff (dp + dq) = F.mul (p.coeff dp) (q.coeff dq) := by
    dsimp only [polyMul]
    rw [natSum_single F (dp + dq + 1) dp (by omega)
      (fun i => F.mul (p.coeff i) (q.coeff (dp + dq - i))) (fun i _ hne => by
        by_cases hlt : dp < i
        · rw [hdp_max i hlt, f_zero_mul]
        · have hgt : dq < dp + dq - i := by omega
          rw [hdq_max (dp + dq - i) hgt, f_mul_zero])]
    have hsub : dp + dq - dp = dq := by omega
    rw [hsub]
  have hlead_ne : (polyMul F p q).coeff (dp + dq) ≠ F.zero := by
    rw [hlead]; exact f_mul_ne_zero F hdp_ne hdq_ne
  rw [hpq] at hlead_ne
  dsimp only [polyOne] at hlead_ne
  have hsum0 : dp + dq = 0 := by
    by_cases h0 : dp + dq = 0
    · exact h0
    · rw [if_neg h0] at hlead_ne; exact absurd rfl hlead_ne
  have hdp0 : dp = 0 := by omega
  subst hdp0
  exact ⟨hdp_ne, fun i hi => hdp_max i hi⟩

private def nodeToPolyX (f : NodeRing F) : Poly F :=
  ⟨fun i => match i with | 0 => f.c0 | k + 1 => f.cs.coeff k, by
    rcases f.cs.supp with ⟨N, hN⟩
    refine ⟨N + 1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ k => exact hN k (by omega)⟩

private def nodeToPolyY (f : NodeRing F) : Poly F :=
  ⟨fun i => match i with | 0 => f.c0 | k + 1 => f.ct.coeff k, by
    rcases f.ct.supp with ⟨N, hN⟩
    refine ⟨N + 1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ k => exact hN k (by omega)⟩

private theorem natSum_succ_split (k : Nat) (g : Nat → K) :
    natSum F (k + 1) g = F.add (g 0) (natSum F k (fun i => g (i + 1))) := by
  induction k with
  | zero =>
    dsimp only [natSum]
    rw [F.zero_add, f_add_zero]
  | succ m ih =>
    change F.add (natSum F (m + 1) g) (g (m + 1)) =
      F.add (g 0) (F.add (natSum F m (fun i => g (i + 1))) (g (m + 1)))
    rw [ih, F.add_assoc]

private theorem nodeToPolyX_mul (f g : NodeRing F) :
    nodeToPolyX F (nodeMul F f g) = polyMul F (nodeToPolyX F f) (nodeToPolyX F g) := by
  apply poly_ext F
  intro k
  cases k with
  | zero =>
    dsimp only [nodeToPolyX, nodeMul, polyMul, natSum]
    rw [F.zero_add]; rfl
  | succ m =>
    dsimp only [nodeMul, polyMul]
    rw [natSum_succ_split F (m + 1)]
    dsimp only [natSum]
    have hcongr : natSum F m (fun i =>
        F.mul ((nodeToPolyX F f).coeff (i + 1)) ((nodeToPolyX F g).coeff (m + 1 - (i + 1)))) =
        natSum F m (fun i => F.mul (f.cs.coeff i) (g.cs.coeff (m - 1 - i))) := by
      apply natSum_congr F m
      intro i hi
      have hsub : m + 1 - (i + 1) = (m - 1 - i) + 1 := by omega
      rw [hsub]; rfl
    have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
    have hlast : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
    rw [hcongr, h0, hlast]
    dsimp only [nodeToPolyX]
    have h1 : F.add (F.mul f.c0 (g.cs.coeff m))
        (F.add (natSum F m (fun i => F.mul (f.cs.coeff i) (g.cs.coeff (m - 1 - i))))
               (F.mul (f.cs.coeff m) g.c0)) =
      F.add (F.add (F.mul f.c0 (g.cs.coeff m)) (F.mul (f.cs.coeff m) g.c0))
        (natSum F m (fun i => F.mul (f.cs.coeff i) (g.cs.coeff (m - 1 - i)))) := by
      rw [F.add_comm (natSum F m _) (F.mul (f.cs.coeff m) g.c0), ← F.add_assoc]
    exact h1.symm

private theorem nodeToPolyY_mul (f g : NodeRing F) :
    nodeToPolyY F (nodeMul F f g) = polyMul F (nodeToPolyY F f) (nodeToPolyY F g) := by
  apply poly_ext F
  intro k
  cases k with
  | zero =>
    dsimp only [nodeToPolyY, nodeMul, polyMul, natSum]
    rw [F.zero_add]; rfl
  | succ m =>
    dsimp only [nodeMul, polyMul]
    rw [natSum_succ_split F (m + 1)]
    dsimp only [natSum]
    have hcongr : natSum F m (fun i =>
        F.mul ((nodeToPolyY F f).coeff (i + 1)) ((nodeToPolyY F g).coeff (m + 1 - (i + 1)))) =
        natSum F m (fun i => F.mul (f.ct.coeff i) (g.ct.coeff (m - 1 - i))) := by
      apply natSum_congr F m
      intro i hi
      have hsub : m + 1 - (i + 1) = (m - 1 - i) + 1 := by omega
      rw [hsub]; rfl
    have h0 : m + 1 - 0 = m + 1 := Nat.sub_zero (m + 1)
    have hlast : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
    rw [hcongr, h0, hlast]
    dsimp only [nodeToPolyY]
    have h1 : F.add (F.mul f.c0 (g.ct.coeff m))
        (F.add (natSum F m (fun i => F.mul (f.ct.coeff i) (g.ct.coeff (m - 1 - i))))
               (F.mul (f.ct.coeff m) g.c0)) =
      F.add (F.add (F.mul f.c0 (g.ct.coeff m)) (F.mul (f.ct.coeff m) g.c0))
        (natSum F m (fun i => F.mul (f.ct.coeff i) (g.ct.coeff (m - 1 - i)))) := by
      rw [F.add_comm (natSum F m _) (F.mul (f.ct.coeff m) g.c0), ← F.add_assoc]
    exact h1.symm

private theorem nodeToPolyX_one : nodeToPolyX F (nodeOne F) = polyOne F := by
  apply poly_ext F
  intro i
  cases i with
  | zero => rfl
  | succ k => rfl

private theorem nodeToPolyY_one : nodeToPolyY F (nodeOne F) = polyOne F := by
  apply poly_ext F
  intro i
  cases i with
  | zero => rfl
  | succ k => rfl

private theorem node_unit_const {f : NodeRing F} (hf : IsNodeUnit F f) :
    f.c0 ≠ F.zero ∧ (∀ i, f.cs.coeff i = F.zero) ∧ (∀ i, f.ct.coeff i = F.zero) := by
  rcases hf with ⟨g, hfg⟩
  have hx : IsPolyUnit F (nodeToPolyX F f) := by
    refine ⟨nodeToPolyX F g, ?_⟩
    rw [← nodeToPolyX_mul, hfg, nodeToPolyX_one]
  have hy : IsPolyUnit F (nodeToPolyY F f) := by
    refine ⟨nodeToPolyY F g, ?_⟩
    rw [← nodeToPolyY_mul, hfg, nodeToPolyY_one]
  rcases poly_unit_const F hx with ⟨hc0, hcs⟩
  rcases poly_unit_const F hy with ⟨_, hct⟩
  exact ⟨hc0, fun i => hcs (i + 1) (by omega), fun i => hct (i + 1) (by omega)⟩

private theorem polyOne_unit : IsPolyUnit F (polyOne F) := by
  refine ⟨polyOne F, poly_ext F (fun k => ?_)⟩
  cases k with
  | zero =>
    dsimp only [polyMul, polyOne, natSum]
    rw [F.zero_add, if_pos rfl, F.one_mul]
  | succ m =>
    dsimp only [polyMul, polyOne]
    rw [if_neg (Nat.succ_ne_zero m)]
    apply natSum_zero F (m + 2)
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      rw [if_pos rfl, if_neg (by omega : m + 1 - 0 ≠ 0), f_mul_zero]
    · rw [if_neg h0, f_zero_mul]

private theorem nodeOne_unit : IsNodeUnit F (nodeOne F) := by
  refine ⟨nodeOne F, node_ext F ?_ ?_ ?_⟩
  · dsimp only [nodeMul, nodeOne]; exact F.one_mul F.one
  · apply poly_ext F; intro k
    dsimp only [nodeMul, nodeOne, polyZero]
    rw [f_mul_zero, f_zero_mul, F.zero_add,
        natSum_zero F k _ (fun _ _ => f_mul_zero F F.zero), F.zero_add]
  · apply poly_ext F; intro k
    dsimp only [nodeMul, nodeOne, polyZero]
    rw [f_mul_zero, f_zero_mul, F.zero_add,
        natSum_zero F k _ (fun _ _ => f_mul_zero F F.zero), F.zero_add]

private theorem picard_classification (a b a' b' : Int) :
    Nonempty (LineBundleIso F a b a' b') ↔ a = a' ∧ b = b' := by
  constructor
  · rintro ⟨iso⟩
    rcases node_unit_const F iso.uz_unit with ⟨huz0, _, _⟩
    rcases poly_unit_const F iso.ux_unit with ⟨_, hux_hi⟩
    rcases poly_unit_const F iso.uy_unit with ⟨_, huy_hi⟩
    have ha : a = a' := by
      have hx := congrArg (fun g : Laurent F => g.coeff a) iso.cocycle_x
      dsimp only [laurentShift, nodeResX, polyToLaurentInv] at hx
      rw [Int.sub_self] at hx
      have hlhs : (if (0 : Int) < 0 then F.zero else if (0 : Int) = 0 then iso.uz.c0
          else iso.uz.cs.coeff ((0 : Int) - 1).toNat) = iso.uz.c0 := by rfl
      rw [hlhs] at hx
      by_cases hle : a - a' ≤ 0
      · rw [if_pos hle] at hx
        by_cases heq : a = a'
        · exact heq
        · have hge : 1 ≤ (-(a - a')).toNat := by omega
          rw [hux_hi (-(a - a')).toNat hge] at hx
          exact absurd hx huz0
      · rw [if_neg hle] at hx
        exact absurd hx huz0
    have hb : b = b' := by
      have hy := congrArg (fun g : Laurent F => g.coeff b) iso.cocycle_y
      dsimp only [laurentShift, nodeResY, polyToLaurentInv] at hy
      rw [Int.sub_self] at hy
      have hlhs : (if (0 : Int) < 0 then F.zero else if (0 : Int) = 0 then iso.uz.c0
          else iso.uz.ct.coeff ((0 : Int) - 1).toNat) = iso.uz.c0 := by rfl
      rw [hlhs] at hy
      by_cases hle : b - b' ≤ 0
      · rw [if_pos hle] at hy
        by_cases heq : b = b'
        · exact heq
        · have hge : 1 ≤ (-(b - b')).toNat := by omega
          rw [huy_hi (-(b - b')).toNat hge] at hy
          exact absurd hy huz0
      · rw [if_neg hle] at hy
        exact absurd hy huz0
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨polyOne F, polyOne F, nodeOne F, polyOne_unit F, polyOne_unit F, nodeOne_unit F, ?_, ?_⟩⟩
    · apply laurent_ext F; intro k
      dsimp only [laurentShift, nodeResX, polyToLaurentInv, nodeOne, polyOne, polyZero]
      by_cases hlt : k - a < 0
      · rw [if_pos hlt]
        have hle : k - a ≤ 0 := by omega
        rw [if_pos hle]
        have hne : (-(k - a)).toNat ≠ 0 := by omega
        rw [if_neg hne]
      · rw [if_neg hlt]
        by_cases h0 : k - a = 0
        · rw [if_pos h0, if_pos (by omega : k - a ≤ 0)]
          have hz : (-(k - a)).toNat = 0 := by omega
          rw [hz, if_pos rfl]
        · rw [if_neg h0, if_neg (by omega : ¬(k - a ≤ 0))]
    · apply laurent_ext F; intro k
      dsimp only [laurentShift, nodeResY, polyToLaurentInv, nodeOne, polyOne, polyZero]
      by_cases hlt : k - b < 0
      · rw [if_pos hlt]
        have hle : k - b ≤ 0 := by omega
        rw [if_pos hle]
        have hne : (-(k - b)).toNat ≠ 0 := by omega
        rw [if_neg hne]
      · rw [if_neg hlt]
        by_cases h0 : k - b = 0
        · rw [if_pos h0, if_pos (by omega : k - b ≤ 0)]
          have hz : (-(k - b)).toNat = 0 := by omega
          rw [hz, if_pos rfl]
        · rw [if_neg h0, if_neg (by omega : ¬(k - b ≤ 0))]

end UnitsAndPicard

-- ============================================================================
-- Section 3: Exact Hilbert function dimension on X = V(xy)
-- ============================================================================

section HilbertFunction

variable {K : Type} (F : FieldData K)

private def kleSymm {V W : Type} {addV : V → V → V} {smulV : K → V → V}
    {addW : W → W → W} {smulW : K → W → W}
    (e : KLinearEquiv F addV smulV addW smulW) :
    KLinearEquiv F addW smulW addV smulV where
  toEquiv := e.toEquiv.symm
  map_add x y := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_add,
        e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]
  map_smul c x := by
    apply e.toEquiv.injective
    rw [e.toEquiv.apply_symm_apply, e.map_smul, e.toEquiv.apply_symm_apply]

private def kleTrans {U V W : Type}
    {addU : U → U → U} {smulU : K → U → U}
    {addV : V → V → V} {smulV : K → V → V}
    {addW : W → W → W} {smulW : K → W → W}
    (e1 : KLinearEquiv F addU smulU addV smulV)
    (e2 : KLinearEquiv F addV smulV addW smulW) :
    KLinearEquiv F addU smulU addW smulW where
  toEquiv := e1.toEquiv.trans e2.toEquiv
  map_add x y := by
    dsimp only [Equiv.trans_apply]
    rw [e1.map_add, e2.map_add]
  map_smul c x := by
    dsimp only [Equiv.trans_apply]
    rw [e1.map_smul, e2.map_smul]

private def vecCastEquiv {d1 d2 : Nat} (h : d1 = d2) :
    KLinearEquiv F (vecAdd F (d := d1)) (vecSmul F (d := d1))
                   (vecAdd F (d := d2)) (vecSmul F (d := d2)) where
  toEquiv := {
    toFun := fun v i => v ⟨i.val, h ▸ i.isLt⟩
    invFun := fun w i => w ⟨i.val, h.symm ▸ i.isLt⟩
    left_inv := fun _ => funext (fun _ => rfl)
    right_inv := fun _ => funext (fun _ => rfl)
  }
  map_add _ _ := funext (fun _ => rfl)
  map_smul _ _ := funext (fun _ => rfl)

-- Structural consequences of glue_x and glue_y on a GlobalSection

private theorem gs_fx_coeff {a b m : Int} (σ : GlobalSection F a b m) (j : Nat) :
    σ.fx.coeff j = (nodeResX F σ.fz).coeff ((a + m) - (j : Int)) := by
  have hx := congrArg (fun g : Laurent F => g.coeff ((a + m) - (j : Int))) σ.glue_x
  dsimp only [laurentShift, polyToLaurentInv] at hx
  have hsub : (a + m) - (j : Int) - (a + m) = -(j : Int) := by omega
  rw [hsub, if_pos (by omega : -(j : Int) ≤ 0)] at hx
  have hnat : (-(-(j : Int))).toNat = j := by omega
  rw [hnat] at hx
  exact hx.symm

private theorem gs_fy_coeff {a b m : Int} (σ : GlobalSection F a b m) (j : Nat) :
    σ.fy.coeff j = (nodeResY F σ.fz).coeff ((b + m) - (j : Int)) := by
  have hy := congrArg (fun g : Laurent F => g.coeff ((b + m) - (j : Int))) σ.glue_y
  dsimp only [laurentShift, polyToLaurentInv] at hy
  have hsub : (b + m) - (j : Int) - (b + m) = -(j : Int) := by omega
  rw [hsub, if_pos (by omega : -(j : Int) ≤ 0)] at hy
  have hnat : (-(-(j : Int))).toNat = j := by omega
  rw [hnat] at hy
  exact hy.symm

private theorem gs_cs_zero_of_ge {a b m : Int} (σ : GlobalSection F a b m) (i : Nat)
    (hi : a + m < (i : Int) + 1) : σ.fz.cs.coeff i = F.zero := by
  have hx := congrArg (fun g : Laurent F => g.coeff ((i : Int) + 1)) σ.glue_x
  dsimp only [laurentShift, nodeResX, polyToLaurentInv] at hx
  rw [if_neg (by omega : ¬((i : Int) + 1 < 0)),
      if_neg (by omega : ¬((i : Int) + 1 = 0)),
      if_neg (by omega : ¬((i : Int) + 1 - (a + m) ≤ 0))] at hx
  have hnat : ((i : Int) + 1 - 1).toNat = i := by omega
  rw [hnat] at hx
  exact hx

private theorem gs_ct_zero_of_ge {a b m : Int} (σ : GlobalSection F a b m) (i : Nat)
    (hi : b + m < (i : Int) + 1) : σ.fz.ct.coeff i = F.zero := by
  have hy := congrArg (fun g : Laurent F => g.coeff ((i : Int) + 1)) σ.glue_y
  dsimp only [laurentShift, nodeResY, polyToLaurentInv] at hy
  rw [if_neg (by omega : ¬((i : Int) + 1 < 0)),
      if_neg (by omega : ¬((i : Int) + 1 = 0)),
      if_neg (by omega : ¬((i : Int) + 1 - (b + m) ≤ 0))] at hy
  have hnat : ((i : Int) + 1 - 1).toNat = i := by omega
  rw [hnat] at hy
  exact hy

private theorem gs_c0_zero_of_neg_x {a b m : Int} (σ : GlobalSection F a b m)
    (hp : a + m < 0) : σ.fz.c0 = F.zero := by
  have hx := congrArg (fun g : Laurent F => g.coeff 0) σ.glue_x
  dsimp only [laurentShift, nodeResX, polyToLaurentInv] at hx
  rw [if_neg (by omega : ¬((0 : Int) < 0)), if_pos rfl,
      if_neg (by omega : ¬((0 : Int) - (a + m) ≤ 0))] at hx
  exact hx

private theorem gs_c0_zero_of_neg_y {a b m : Int} (σ : GlobalSection F a b m)
    (hq : b + m < 0) : σ.fz.c0 = F.zero := by
  have hy := congrArg (fun g : Laurent F => g.coeff 0) σ.glue_y
  dsimp only [laurentShift, nodeResY, polyToLaurentInv] at hy
  rw [if_neg (by omega : ¬((0 : Int) < 0)), if_pos rfl,
      if_neg (by omega : ¬((0 : Int) - (b + m) ≤ 0))] at hy
  exact hy

-- Helper to construct a GlobalSection from a NodeRing fz that vanishes above a+m and b+m
private def mkGlobalSection {a b m : Int} (fz : NodeRing F)
    (hx_hi : ∀ k : Int, a + m < k → (nodeResX F fz).coeff k = F.zero)
    (hy_hi : ∀ k : Int, b + m < k → (nodeResY F fz).coeff k = F.zero) :
    GlobalSection F a b m where
  fx := ⟨fun j => (nodeResX F fz).coeff ((a + m) - (j : Int)), by
    refine ⟨(a + m).natAbs + 1, fun j hj => ?_⟩
    dsimp only [nodeResX]
    rw [if_pos (by omega : (a + m) - (j : Int) < 0)]⟩
  fy := ⟨fun j => (nodeResY F fz).coeff ((b + m) - (j : Int)), by
    refine ⟨(b + m).natAbs + 1, fun j hj => ?_⟩
    dsimp only [nodeResY]
    rw [if_pos (by omega : (b + m) - (j : Int) < 0)]⟩
  fz := fz
  glue_x := by
    apply laurent_ext F; intro k
    dsimp only [laurentShift, polyToLaurentInv]
    by_cases hle : k - (a + m) ≤ 0
    · rw [if_pos hle]
      have harg : (a + m) - ((-(k - (a + m))).toNat : Int) = k := by omega
      rw [harg]
    · rw [if_neg hle]
      exact hx_hi k (by omega)
  glue_y := by
    apply laurent_ext F; intro k
    dsimp only [laurentShift, polyToLaurentInv]
    by_cases hle : k - (b + m) ≤ 0
    · rw [if_pos hle]
      have harg : (b + m) - ((-(k - (b + m))).toNat : Int) = k := by omega
      rw [harg]
    · rw [if_neg hle]
      exact hy_hi k (by omega)

-- Case 1: 0 <= a + m and 0 <= b + m, dim = P + Q + 1
private def gsEquivCase1 {a b m : Int} (hp : 0 ≤ a + m) (hq : 0 ≤ b + m) :
    KLinearEquiv F (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := (a + m).toNat + (b + m).toNat + 1))
      (vecSmul F (d := (a + m).toNat + (b + m).toNat + 1)) := by
  let P := (a + m).toNat
  let Q := (b + m).toNat
  refine {
    toEquiv := {
      toFun := fun σ idx =>
        if idx.val = 0 then σ.fz.c0
        else if idx.val ≤ P then σ.fz.cs.coeff (idx.val - 1)
        else σ.fz.ct.coeff (idx.val - 1 - P)
      invFun := fun v =>
        mkGlobalSection F
          { c0 := v ⟨0, by omega⟩
            cs := ⟨fun i => if h : i < P then v ⟨i + 1, by omega⟩ else F.zero,
              ⟨P, fun i hi => dif_neg (by omega)⟩⟩
            ct := ⟨fun j => if h : j < Q then v ⟨P + 1 + j, by omega⟩ else F.zero,
              ⟨Q, fun j hj => dif_neg (by omega)⟩⟩ }
          (fun k hk => by
            dsimp only [nodeResX]
            rw [if_neg (by omega : ¬(k < 0)), if_neg (by omega : ¬(k = 0))]
            exact dif_neg (by omega))
          (fun k hk => by
            dsimp only [nodeResY]
            rw [if_neg (by omega : ¬(k < 0)), if_neg (by omega : ¬(k = 0))]
            exact dif_neg (by omega))
      left_inv := fun σ => by
        have hfz : NodeRing.mk (if (0 : Nat) = 0 then σ.fz.c0 else if 0 ≤ P then σ.fz.cs.coeff (0 - 1) else σ.fz.ct.coeff (0 - 1 - P))
            ⟨fun i => if h : i < P then (if i + 1 = 0 then σ.fz.c0 else if i + 1 ≤ P then σ.fz.cs.coeff (i + 1 - 1) else σ.fz.ct.coeff (i + 1 - 1 - P)) else F.zero,
              ⟨P, fun i hi => dif_neg (by omega)⟩⟩
            ⟨fun j => if h : j < Q then (if P + 1 + j = 0 then σ.fz.c0 else if P + 1 + j ≤ P then σ.fz.cs.coeff (P + 1 + j - 1) else σ.fz.ct.coeff (P + 1 + j - 1 - P)) else F.zero,
              ⟨Q, fun j hj => dif_neg (by omega)⟩⟩ = σ.fz := by
          apply node_ext F
          · rfl
          · apply poly_ext F; intro i
            dsimp only
            by_cases hi : i < P
            · rw [dif_pos hi, if_neg (by omega), if_pos (by omega)]
              have hsub : i + 1 - 1 = i := by omega
              rw [hsub]
            · rw [dif_neg hi]
              exact (gs_cs_zero_of_ge F σ i (by omega)).symm
          · apply poly_ext F; intro j
            dsimp only
            by_cases hj : j < Q
            · rw [dif_pos hj, if_neg (by omega), if_neg (by omega)]
              have hsub : P + 1 + j - 1 - P = j := by omega
              rw [hsub]
            · rw [dif_neg hj]
              exact (gs_ct_zero_of_ge F σ j (by omega)).symm
        apply gs_ext F
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fx_coeff F σ j]
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fy_coeff F σ j]
        · exact hfz
      right_inv := fun v => by
        funext idx
        dsimp only [mkGlobalSection]
        by_cases h0 : idx.val = 0
        · rw [if_pos h0]
          congr 1; exact Fin.ext h0.symm
        · rw [if_neg h0]
          by_cases hP : idx.val ≤ P
          · rw [if_pos hP, dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
          · rw [if_neg hP, dif_pos (by omega)]
            congr 1; exact Fin.ext (by dsimp only; omega)
    }
    map_add := fun σ τ => by
      funext idx
      dsimp only [Equiv.coe_fn_mk, gsAdd, nodeAdd, polyAdd, vecAdd]
      by_cases h0 : idx.val = 0
      · simp only [if_pos h0]
      · by_cases hP : idx.val ≤ P
        · simp only [if_neg h0, if_pos hP]
        · simp only [if_neg h0, if_neg hP]
    map_smul := fun c σ => by
      funext idx
      dsimp only [Equiv.coe_fn_mk, gsSmul, nodeSmul, polySmul, vecSmul]
      by_cases h0 : idx.val = 0
      · simp only [if_pos h0]
      · by_cases hP : idx.val ≤ P
        · simp only [if_neg h0, if_pos hP]
        · simp only [if_neg h0, if_neg hP]
  }

-- Case 2: 0 <= a + m and b + m < 0, dim = P
private def gsEquivCase2 {a b m : Int} (hp : 0 ≤ a + m) (hq : ¬(0 ≤ b + m)) :
    KLinearEquiv F (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := (a + m).toNat)) (vecSmul F (d := (a + m).toNat)) := by
  let P := (a + m).toNat
  refine {
    toEquiv := {
      toFun := fun σ idx => σ.fz.cs.coeff idx.val
      invFun := fun v =>
        mkGlobalSection F
          { c0 := F.zero
            cs := ⟨fun i => if h : i < P then v ⟨i, h⟩ else F.zero,
              ⟨P, fun i hi => dif_neg (by omega)⟩⟩
            ct := polyZero F }
          (fun k hk => by
            dsimp only [nodeResX]
            rw [if_neg (by omega : ¬(k < 0)), if_neg (by omega : ¬(k = 0))]
            exact dif_neg (by omega))
          (fun k _ => by
            dsimp only [nodeResY, polyZero]
            by_cases hlt : k < 0
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              by_cases h0 : k = 0
              · rw [if_pos h0]
              · rw [if_neg h0])
      left_inv := fun σ => by
        have hfz : NodeRing.mk F.zero
            ⟨fun i => if h : i < P then σ.fz.cs.coeff i else F.zero,
              ⟨P, fun i hi => dif_neg (by omega)⟩⟩
            (polyZero F) = σ.fz := by
          apply node_ext F
          · exact (gs_c0_zero_of_neg_y F σ (by omega)).symm
          · apply poly_ext F; intro i
            dsimp only
            by_cases hi : i < P
            · rw [dif_pos hi]
            · rw [dif_neg hi]; exact (gs_cs_zero_of_ge F σ i (by omega)).symm
          · apply poly_ext F; intro j
            exact (gs_ct_zero_of_ge F σ j (by omega)).symm
        apply gs_ext F
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fx_coeff F σ j]
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fy_coeff F σ j]
        · exact hfz
      right_inv := fun v => by
        funext idx
        dsimp only [mkGlobalSection]
        rw [dif_pos idx.isLt]
    }
    map_add := fun _ _ => funext (fun _ => rfl)
    map_smul := fun _ _ => funext (fun _ => rfl)
  }

-- Case 3: a + m < 0 and 0 <= b + m, dim = Q
private def gsEquivCase3 {a b m : Int} (hp : ¬(0 ≤ a + m)) (hq : 0 ≤ b + m) :
    KLinearEquiv F (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := (b + m).toNat)) (vecSmul F (d := (b + m).toNat)) := by
  let Q := (b + m).toNat
  refine {
    toEquiv := {
      toFun := fun σ idx => σ.fz.ct.coeff idx.val
      invFun := fun v =>
        mkGlobalSection F
          { c0 := F.zero
            cs := polyZero F
            ct := ⟨fun j => if h : j < Q then v ⟨j, h⟩ else F.zero,
              ⟨Q, fun j hj => dif_neg (by omega)⟩⟩ }
          (fun k _ => by
            dsimp only [nodeResX, polyZero]
            by_cases hlt : k < 0
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              by_cases h0 : k = 0
              · rw [if_pos h0]
              · rw [if_neg h0])
          (fun k hk => by
            dsimp only [nodeResY]
            rw [if_neg (by omega : ¬(k < 0)), if_neg (by omega : ¬(k = 0))]
            exact dif_neg (by omega))
      left_inv := fun σ => by
        have hfz : NodeRing.mk F.zero (polyZero F)
            ⟨fun j => if h : j < Q then σ.fz.ct.coeff j else F.zero,
              ⟨Q, fun j hj => dif_neg (by omega)⟩⟩ = σ.fz := by
          apply node_ext F
          · exact (gs_c0_zero_of_neg_x F σ (by omega)).symm
          · apply poly_ext F; intro i
            exact (gs_cs_zero_of_ge F σ i (by omega)).symm
          · apply poly_ext F; intro j
            dsimp only
            by_cases hj : j < Q
            · rw [dif_pos hj]
            · rw [dif_neg hj]; exact (gs_ct_zero_of_ge F σ j (by omega)).symm
        apply gs_ext F
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fx_coeff F σ j]
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fy_coeff F σ j]
        · exact hfz
      right_inv := fun v => by
        funext idx
        dsimp only [mkGlobalSection]
        rw [dif_pos idx.isLt]
    }
    map_add := fun _ _ => funext (fun _ => rfl)
    map_smul := fun _ _ => funext (fun _ => rfl)
  }

-- Case 4: a + m < 0 and b + m < 0, dim = 0
private def gsEquivCase4 {a b m : Int} (hp : ¬(0 ≤ a + m)) (hq : ¬(0 ≤ b + m)) :
    KLinearEquiv F (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := 0)) (vecSmul F (d := 0)) := by
  refine {
    toEquiv := {
      toFun := fun _ => Fin.elim0
      invFun := fun _ =>
        mkGlobalSection F (nodeZero F)
          (fun k _ => by
            dsimp only [nodeResX, nodeZero, polyZero]
            by_cases hlt : k < 0
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              by_cases h0 : k = 0
              · rw [if_pos h0]
              · rw [if_neg h0])
          (fun k _ => by
            dsimp only [nodeResY, nodeZero, polyZero]
            by_cases hlt : k < 0
            · rw [if_pos hlt]
            · rw [if_neg hlt]
              by_cases h0 : k = 0
              · rw [if_pos h0]
              · rw [if_neg h0])
      left_inv := fun σ => by
        have hfz : nodeZero F = σ.fz := by
          apply node_ext F
          · exact (gs_c0_zero_of_neg_x F σ (by omega)).symm
          · apply poly_ext F; intro i; exact (gs_cs_zero_of_ge F σ i (by omega)).symm
          · apply poly_ext F; intro j; exact (gs_ct_zero_of_ge F σ j (by omega)).symm
        apply gs_ext F
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fx_coeff F σ j]
        · apply poly_ext F; intro j
          dsimp only [mkGlobalSection]
          rw [hfz, gs_fy_coeff F σ j]
        · exact hfz
      right_inv := fun v => funext (fun i => i.elim0)
    }
    map_add := fun _ _ => funext (fun i => i.elim0)
    map_smul := fun _ _ => funext (fun i => i.elim0)
  }

private def gs_dim_equiv (a b m : Int) :
    KLinearEquiv F
      (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
      (vecAdd F (d := nodalHilb a b m)) (vecSmul F (d := nodalHilb a b m)) :=
  if hp : 0 ≤ a + m then
    if hq : 0 ≤ b + m then
      have hd : (a + m).toNat + (b + m).toNat + 1 = nodalHilb a b m := by
        dsimp only [nodalHilb]
        rw [if_pos hp, if_pos hq]
        omega
      kleTrans F (gsEquivCase1 F hp hq) (vecCastEquiv F hd)
    else
      have hd : (a + m).toNat = nodalHilb a b m := by
        dsimp only [nodalHilb]
        rw [if_pos hp, if_neg hq]
      kleTrans F (gsEquivCase2 F hp hq) (vecCastEquiv F hd)
  else
    if hq : 0 ≤ b + m then
      have hd : (b + m).toNat = nodalHilb a b m := by
        dsimp only [nodalHilb]
        rw [if_neg hp, if_pos hq]
      kleTrans F (gsEquivCase3 F hp hq) (vecCastEquiv F hd)
    else
      have hd : 0 = nodalHilb a b m := by
        dsimp only [nodalHilb]
        rw [if_neg hp, if_neg hq]
      kleTrans F (gsEquivCase4 F hp hq) (vecCastEquiv F hd)

end HilbertFunction

-- ============================================================================
-- Section 4: Positive witnesses, classifications, and zero-divisor mechanism
-- ============================================================================

section ClassificationsAndZeroDivisor

private theorem hilb_1_neg1 (m : Int) : nodalHilb 1 (-1) m = nodalHilb 0 0 m := by
  dsimp only [nodalHilb]
  by_cases h1 : 0 ≤ 1 + m <;> by_cases h2 : 0 ≤ -1 + m <;> by_cases h3 : 0 ≤ 0 + m
  · rw [if_pos h1, if_pos h2, if_pos h3, if_pos h3]; omega
  · omega
  · rw [if_pos h1, if_neg h2, if_pos h3, if_pos h3]; omega
  · rw [if_pos h1, if_neg h2, if_neg h3, if_neg h3]; omega
  · omega
  · omega
  · omega
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h3]

private theorem hilb_neg1_1 (m : Int) : nodalHilb (-1) 1 m = nodalHilb 0 0 m := by
  dsimp only [nodalHilb]
  by_cases h1 : 0 ≤ -1 + m <;> by_cases h2 : 0 ≤ 1 + m <;> by_cases h3 : 0 ≤ 0 + m
  · rw [if_pos h1, if_pos h2, if_pos h3, if_pos h3]; omega
  · omega
  · omega
  · omega
  · rw [if_neg h1, if_pos h2, if_pos h3, if_pos h3]; omega
  · rw [if_neg h1, if_pos h2, if_neg h3, if_neg h3]; omega
  · omega
  · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h3]

private theorem same_hilb_poly_iff (a b : Int) :
    (∃ M : Int, ∀ m : Int, M ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔ a + b = 0 := by
  constructor
  · rintro ⟨M, hM⟩
    let m0 := max M (max (-a) (max (-b) 0))
    have hm0 : M ≤ m0 := by omega
    have ha : 0 ≤ a + m0 := by omega
    have hb : 0 ≤ b + m0 := by omega
    have h0 : 0 ≤ 0 + m0 := by omega
    have heq := hM m0 hm0
    dsimp only [nodalHilb] at heq
    rw [if_pos ha, if_pos hb, if_pos h0, if_pos h0] at heq
    omega
  · intro hab
    refine ⟨max (-a) (max (-b) 0), fun m hm => ?_⟩
    have ha : 0 ≤ a + m := by omega
    have hb : 0 ≤ b + m := by omega
    have h0 : 0 ≤ 0 + m := by omega
    dsimp only [nodalHilb]
    rw [if_pos ha, if_pos hb, if_pos h0, if_pos h0]
    omega

private theorem same_hilb_nonneg_iff (a b : Int) :
    (∀ m : Int, 0 ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  constructor
  · intro hall
    have hab : a + b = 0 := (same_hilb_poly_iff a b).mp ⟨0, hall⟩
    have h0 := hall 0 (Int.le_refl 0)
    dsimp only [nodalHilb] at h0
    have hz : (0 : Int) ≤ 0 + 0 := Int.le_refl 0
    rw [if_pos hz, if_pos hz] at h0
    by_cases ha : 0 ≤ a + 0
    · by_cases hb : 0 ≤ b + 0
      · rw [if_pos ha, if_pos hb] at h0
        left; omega
      · rw [if_pos ha, if_neg hb] at h0
        right; left; omega
    · by_cases hb : 0 ≤ b + 0
      · rw [if_neg ha, if_pos hb] at h0
        right; right; omega
      · omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro _ _; rfl
    · intro m _; exact hilb_1_neg1 m
    · intro m _; exact hilb_neg1_1 m

private theorem same_hilb_all_iff (a b : Int) :
    (∀ m : Int, nodalHilb a b m = nodalHilb 0 0 m) ↔
      (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1) := by
  constructor
  · intro hall
    exact (same_hilb_nonneg_iff a b).mp (fun m _ => hall m)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · intro _; rfl
    · intro m; exact hilb_1_neg1 m
    · intro m; exact hilb_neg1_1 m

private theorem zero_divisor_witness {K : Type} (F : FieldData K) :
    nodeS F ≠ nodeZero F ∧ nodeT F ≠ nodeZero F ∧
    nodeMul F (nodeS F) (nodeT F) = nodeZero F ∧
    ∃ σ : GlobalSection F 1 (-1) 0, σ.fz ≠ nodeZero F ∧ nodeMul F (nodeT F) σ.fz = nodeZero F := by
  have hS : nodeS F ≠ nodeZero F := by
    intro h
    have h0 := congrArg (fun f : NodeRing F => f.cs.coeff 0) h
    dsimp only [nodeS, nodeZero, polyOne, polyZero] at h0
    exact F.zero_ne_one h0.symm
  have hT : nodeT F ≠ nodeZero F := by
    intro h
    have h0 := congrArg (fun f : NodeRing F => f.ct.coeff 0) h
    dsimp only [nodeT, nodeZero, polyOne, polyZero] at h0
    exact F.zero_ne_one h0.symm
  have hST : nodeMul F (nodeS F) (nodeT F) = nodeZero F := by
    apply node_ext F
    · dsimp only [nodeMul, nodeS, nodeT, nodeZero]; exact f_mul_zero F F.zero
    · apply poly_ext F; intro k
      dsimp only [nodeMul, nodeS, nodeT, nodeZero, polyZero]
      rw [f_zero_mul, f_mul_zero, F.zero_add,
          natSum_zero F k _ (fun _ _ => f_mul_zero F _), F.zero_add]
    · apply poly_ext F; intro k
      dsimp only [nodeMul, nodeS, nodeT, nodeZero, polyZero]
      rw [f_zero_mul, f_mul_zero, F.zero_add,
          natSum_zero F k _ (fun _ _ => f_zero_mul F _), F.zero_add]
  have hTS : nodeMul F (nodeT F) (nodeS F) = nodeZero F := by
    apply node_ext F
    · dsimp only [nodeMul, nodeS, nodeT, nodeZero]; exact f_mul_zero F F.zero
    · apply poly_ext F; intro k
      dsimp only [nodeMul, nodeS, nodeT, nodeZero, polyZero]
      rw [f_zero_mul, f_mul_zero, F.zero_add,
          natSum_zero F k _ (fun _ _ => f_zero_mul F _), F.zero_add]
    · apply poly_ext F; intro k
      dsimp only [nodeMul, nodeS, nodeT, nodeZero, polyZero]
      rw [f_zero_mul, f_mul_zero, F.zero_add,
          natSum_zero F k _ (fun _ _ => f_mul_zero F _), F.zero_add]
  let σ : GlobalSection F 1 (-1) 0 := {
    fx := polyOne F
    fy := polyZero F
    fz := nodeS F
    glue_x := by
      apply laurent_ext F; intro k
      dsimp only [nodeResX, nodeS, laurentShift, polyToLaurentInv, polyOne]
      by_cases hlt : k < 0
      · rw [if_pos hlt, if_pos (by omega : k - (1 + 0) ≤ 0), if_neg (by omega : (-(k - (1 + 0))).toNat ≠ 0)]
      · rw [if_neg hlt]
        by_cases h0 : k = 0
        · rw [if_pos h0, if_pos (by omega : k - (1 + 0) ≤ 0), if_neg (by omega : (-(k - (1 + 0))).toNat ≠ 0)]
        · rw [if_neg h0]
          by_cases h1 : k = 1
          · subst h1
            rw [if_pos (by omega : (1 - (1 : Int)).toNat = 0),
                if_pos (by omega : (1 : Int) - (1 + 0) ≤ 0),
                if_pos (by omega : (-((1 : Int) - (1 + 0))).toNat = 0)]
          · rw [if_neg (by omega : (k - 1).toNat ≠ 0), if_neg (by omega : ¬(k - (1 + 0) ≤ 0))]
    glue_y := by
      apply laurent_ext F; intro k
      dsimp only [nodeResY, nodeS, laurentShift, polyToLaurentInv, polyZero]
      by_cases hlt : k < 0
      · rw [if_pos hlt]; split <;> rfl
      · rw [if_neg hlt]
        by_cases h0 : k = 0
        · rw [if_pos h0]; split <;> rfl
        · rw [if_neg h0]; split <;> rfl
  }
  exact ⟨hS, hT, hST, σ, hS, hTS⟩

end ClassificationsAndZeroDivisor

-- ============================================================================
-- Section 5: Constructive linear algebra and integral-domain obstruction
-- ============================================================================

section IntegralDomainObstruction

variable {K : Type}

private theorem vecEqOrNe (F : FieldData K) :
    ∀ {n : Nat} (v w : Fin n → K), v = w ∨ v ≠ w
  | 0, _, _ => Or.inl (funext (fun i => i.elim0))
  | n + 1, v, w =>
    match F.decEq (v 0) (w 0) with
    | isFalse hne => Or.inr (fun h => hne (congrFun h 0))
    | isTrue h0 =>
      match vecEqOrNe F (fun j : Fin n => v j.succ) (fun j : Fin n => w j.succ) with
      | Or.inl htail =>
        Or.inl (funext (fun i => Fin.cases h0 (fun j => congrFun htail j) i))
      | Or.inr htail =>
        Or.inr (fun h => htail (funext (fun j => congrFun h j.succ)))

private def findNonzero (F : FieldData K) :
    ∀ {n : Nat} (v : Fin n → K), v ≠ vecZero F → { p : Fin n // v p ≠ F.zero }
  | 0, _, hv =>
    False.elim (hv (funext (fun i => i.elim0)))
  | n + 1, v, hv =>
    match F.decEq (v 0) F.zero with
    | isFalse hne => ⟨0, hne⟩
    | isTrue hz =>
      have hv' : (fun j : Fin n => v j.succ) ≠ vecZero F := by
        intro h
        apply hv
        funext i
        refine Fin.cases ?_ ?_ i
        · exact hz
        · intro j; exact congrFun h j
      let r := findNonzero F (fun j : Fin n => v j.succ) hv'
      ⟨r.1.succ, r.2⟩

private def finSkip {n : Nat} (p : Fin (n + 1)) (j : Fin n) : Fin (n + 1) :=
  if j.val < p.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

private def finCons {n : Nat} (a : K) (u : Fin n → K) (i : Fin (n + 1)) : K :=
  if h : i.val = 0 then a else u ⟨i.val - 1, by omega⟩

private theorem finPredOrEq {n : Nat} (p i : Fin (n + 1)) :
    (i = p) ∨ ∃ j : Fin n, finSkip p j = i := by
  by_cases h : i = p
  · exact Or.inl h
  · right
    have hne : i.val ≠ p.val := fun heq => h (Fin.ext heq)
    by_cases hlt : i.val < p.val
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [finSkip]
      rw [if_pos hlt]
    · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [finSkip]
      rw [if_neg (by omega : ¬(i.val - 1 < p.val))]
      dsimp only; omega

private theorem linear_map_zero (F : FieldData K) {d : Nat} (L : (Fin d → K) → (Fin d → K))
    (hadd : ∀ v w, L (vecAdd F v w) = vecAdd F (L v) (L w)) :
    L (vecZero F) = vecZero F := by
  have h := hadd (vecZero F) (vecZero F)
  rw [vecAdd_zero_left] at h
  funext i
  have hi := congrFun h i
  dsimp only [vecAdd, vecZero] at hi ⊢
  have hi2 : F.add (L (vecZero F) i) F.zero = F.add (L (vecZero F) i) (L (vecZero F) i) := by
    rw [f_add_zero]; exact hi
  exact (f_add_left_cancel F hi2).symm

/-- Constructive Gaussian elimination: any injective K-linear endomorphism of K^d
    has an explicit two-sided inverse function (zero Classical.choice). -/
private def inj_linear_inv (F : FieldData K) :
    ∀ (d : Nat) (L : (Fin d → K) → (Fin d → K)),
      (∀ v w, L (vecAdd F v w) = vecAdd F (L v) (L w)) →
      (∀ c v, L (vecSmul F c v) = vecSmul F c (L v)) →
      (∀ v w, L v = L w → v = w) →
      { inv : (Fin d → K) → (Fin d → K) // (∀ x, inv (L x) = x) ∧ (∀ y, L (inv y) = y) }
  | 0, _, _, _, _ =>
    ⟨fun _ => Fin.elim0,
     fun _ => funext (fun i => i.elim0),
     fun _ => funext (fun i => i.elim0)⟩
  | d + 1, L, hadd, hsmul, hinj => by
    let e0 : Fin (d + 1) → K := fun i => if i.val = 0 then F.one else F.zero
    have he0_ne : e0 ≠ vecZero F := by
      intro h
      have h0 := congrFun h 0
      dsimp only [e0, vecZero] at h0
      rw [if_pos (by rfl : (0 : Fin (d + 1)).val = 0)] at h0
      exact F.zero_ne_one h0.symm
    have hLe0_ne : L e0 ≠ vecZero F := by
      intro h
      rw [← linear_map_zero F L hadd] at h
      exact he0_ne (hinj e0 (vecZero F) h)
    let piv := findNonzero F (L e0) hLe0_ne
    let p : Fin (d + 1) := piv.1
    let a : K := L e0 p
    have ha : a ≠ F.zero := piv.2
    let ainv : K := F.inv a
    let coeff (w : Fin (d + 1) → K) : K := F.neg (F.mul (w p) ainv)
    let elim (w : Fin (d + 1) → K) : Fin (d + 1) → K :=
      vecAdd F w (vecSmul F (coeff w) (L e0))
    have helim_p : ∀ w, elim w p = F.zero := fun w => by
      dsimp only [elim, vecAdd, vecSmul, coeff]
      rw [f_neg_mul, F.mul_assoc, f_inv_mul_cancel F ha, f_mul_one, f_add_right_neg]
    have helim_add : ∀ w1 w2, elim (vecAdd F w1 w2) = vecAdd F (elim w1) (elim w2) := fun w1 w2 => by
      funext i
      dsimp only [elim, vecAdd, vecSmul, coeff]
      have hneg_add : ∀ x y : K, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := fun x y => by
        symm
        apply f_neg_unique F
        rw [F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x), F.add_assoc (F.neg x),
            f_add_right_neg, f_add_zero, f_add_right_neg]
      rw [f_right_distrib, f_neg_mul, f_right_distrib, hneg_add, f_neg_mul, f_neg_mul]
      have hrearr : ∀ u1 u2 v1 v2 : K,
          F.add (F.add u1 u2) (F.add v1 v2) = F.add (F.add u1 v1) (F.add u2 v2) := fun u1 u2 v1 v2 => by
        rw [F.add_assoc, ← F.add_assoc u2, F.add_comm u2 v1, F.add_assoc v1, ← F.add_assoc]
      exact hrearr _ _ _ _
    have helim_smul : ∀ c w, elim (vecSmul F c w) = vecSmul F c (elim w) := fun c w => by
      funext i
      dsimp only [elim, vecAdd, vecSmul, coeff]
      rw [F.left_distrib, F.mul_assoc c (w p) ainv, f_neg_mul, f_neg_mul, f_mul_neg,
          F.mul_assoc c (F.mul (w p) ainv) (L e0 i)]
    let proj (w : Fin (d + 1) → K) : Fin d → K := fun j => w (finSkip p j)
    let lift0 (u : Fin d → K) : Fin (d + 1) → K := finCons F.zero u
    have hlift0_add : ∀ u v, lift0 (vecAdd F u v) = vecAdd F (lift0 u) (lift0 v) := fun u v => by
      funext i
      dsimp only [lift0, finCons, vecAdd]
      by_cases h0 : i.val = 0
      · rw [dif_pos h0, dif_pos h0, dif_pos h0]; exact (F.zero_add F.zero).symm
      · rw [dif_neg h0, dif_neg h0, dif_neg h0]
    have hlift0_smul : ∀ c u, lift0 (vecSmul F c u) = vecSmul F c (lift0 u) := fun c u => by
      funext i
      dsimp only [lift0, finCons, vecSmul]
      by_cases h0 : i.val = 0
      · rw [dif_pos h0, dif_pos h0]; exact (f_mul_zero F c).symm
      · rw [dif_neg h0, dif_neg h0]
    let L' : (Fin d → K) → (Fin d → K) := fun u => proj (elim (L (lift0 u)))
    have hL'_add : ∀ u v, L' (vecAdd F u v) = vecAdd F (L' u) (L' v) := fun u v => by
      dsimp only [L', proj]
      rw [hlift0_add, hadd, helim_add]; rfl
    have hL'_smul : ∀ c u, L' (vecSmul F c u) = vecSmul F c (L' u) := fun c u => by
      dsimp only [L', proj]
      rw [hlift0_smul, hsmul, helim_smul]; rfl
    have hL'_inj : ∀ u v, L' u = L' v → u = v := by
      intro u v huv
      let z := vecAdd F u (vecSmul F (F.neg F.one) v)
      have hLz : L' z = vecZero F := by
        dsimp only [z]
        rw [hL'_add, hL'_smul, huv, vecAdd_neg_one_smul]
      have helim_z : elim (L (lift0 z)) = vecZero F := by
        funext i
        rcases finPredOrEq p i with rfl | ⟨j, rfl⟩
        · exact helim_p (L (lift0 z))
        · exact congrFun hLz j
      have hLin : L (vecAdd F (lift0 z) (vecSmul F (coeff (L (lift0 z))) e0)) = L (vecZero F) := by
        rw [hadd, hsmul, linear_map_zero F L hadd]
        exact helim_z
      have harg := hinj _ _ hLin
      funext j
      have hj := congrFun harg ⟨j.val + 1, by omega⟩
      dsimp only [vecAdd, vecSmul, lift0, finCons, e0, vecZero] at hj
      rw [dif_neg (by omega : j.val + 1 ≠ 0), if_neg (by omega : j.val + 1 ≠ 0),
          f_mul_zero, f_add_zero] at hj
      have hidx : (⟨j.val + 1 - 1, by omega⟩ : Fin d) = j := Fin.ext (by dsimp only; omega)
      rw [hidx] at hj
      dsimp only [z, vecAdd, vecSmul] at hj
      rw [f_neg_one_mul] at hj
      exact (f_sub_eq_zero_iff F (u j) (v j)).mp hj
    let ih := inj_linear_inv F d L' hL'_add hL'_smul hL'_inj
    let inv' := ih.1
    let inv : (Fin (d + 1) → K) → (Fin (d + 1) → K) := fun y =>
      let u := inv' (proj (elim y))
      vecAdd F (lift0 u) (vecSmul F (F.add (coeff (L (lift0 u))) (F.neg (coeff y))) e0)
    have hright : ∀ y, L (inv y) = y := by
      intro y
      let u := inv' (proj (elim y))
      have hproj : proj (elim (L (lift0 u))) = proj (elim y) := ih.2.2 (proj (elim y))
      have helim_eq : elim (L (lift0 u)) = elim y := by
        funext i
        rcases finPredOrEq p i with rfl | ⟨j, rfl⟩
        · rw [helim_p, helim_p]
        · exact congrFun hproj j
      change L (vecAdd F (lift0 u) (vecSmul F (F.add (coeff (L (lift0 u))) (F.neg (coeff y))) e0)) = y
      rw [hadd, hsmul, vecAdd_smul, ← vecAdd_assoc]
      have hLHS : vecAdd F (L (lift0 u)) (vecSmul F (coeff (L (lift0 u))) (L e0)) = elim (L (lift0 u)) := rfl
      rw [hLHS, helim_eq]
      funext i
      dsimp only [elim, vecAdd, vecSmul]
      rw [F.add_assoc, ← f_right_distrib, f_add_right_neg, f_zero_mul, f_add_zero]
    have hleft : ∀ x, inv (L x) = x := fun x => hinj _ _ (hright (L x))
    exact ⟨inv, hleft, hright⟩

private theorem basis_zero (F : FieldData K) {V : Type} {addV : V → V → V} {smulV : K → V → V}
    {d : Nat} (e : KLinearEquiv F addV smulV (vecAdd F (d := d)) (vecSmul F (d := d)))
    (z : V) (hz : ∀ x, addV z x = x) :
    e.toEquiv z = vecZero F := by
  have h := e.map_add z z
  rw [hz z] at h
  funext i
  have hi := congrFun h i
  dsimp only [vecAdd, vecZero] at hi ⊢
  have hi2 : F.add (e.toEquiv z i) F.zero = F.add (e.toEquiv z i) (e.toEquiv z i) := by
    rw [f_add_zero]; exact hi
  exact (f_add_left_cancel F hi2).symm

private theorem act_cast (F : FieldData K) {R : GradedDomain F} {M : TorsionFreeGradedModule F R}
    {m k1 k2 : Int} (h : k1 = k2) (r : R.grade m) (y : M.grade k1) :
    M.act r (cast (congrArg M.grade h) y) =
      cast (congrArg M.grade (congrArg (m + ·) h)) (M.act r y) := by
  subst h; rfl

private theorem m_add_cast (F : FieldData K) {R : GradedDomain F} {M : TorsionFreeGradedModule F R}
    {k1 k2 : Int} (h : k1 = k2) (y1 y2 : M.grade k1) :
    M.add (cast (congrArg M.grade h) y1) (cast (congrArg M.grade h) y2) =
      cast (congrArg M.grade h) (M.add y1 y2) := by
  subst h; rfl

private theorem m_smul_cast (F : FieldData K) {R : GradedDomain F} {M : TorsionFreeGradedModule F R}
    {k1 k2 : Int} (h : k1 = k2) (c : K) (y : M.grade k1) :
    M.smul c (cast (congrArg M.grade h) y) =
      cast (congrArg M.grade h) (M.smul c y) := by
  subst h; rfl

private theorem cast_cast_grade (F : FieldData K) {R : GradedDomain F} {M : TorsionFreeGradedModule F R}
    {k1 k2 k3 : Int} (h1 : k1 = k2) (h2 : k2 = k3) (y : M.grade k1) :
    cast (congrArg M.grade h2) (cast (congrArg M.grade h1) y) =
      cast (congrArg M.grade (h1.trans h2)) y := by
  subst h1; subst h2; rfl

private def graded_mod_iso_of_same_dim (F : FieldData K) (R : GradedDomain F)
    (M : TorsionFreeGradedModule F R) (hdim : ∀ m : Int, M.dim m = R.dim m) :
    GradedModIso F R M := by
  have hR0_pos : 0 < R.dim 0 := by
    by_cases h0 : R.dim 0 = 0
    · exfalso
      apply R.one_ne_zero
      apply (R.basisEquiv 0).toEquiv.injective
      funext i
      exact absurd (h0 ▸ i.isLt) (Nat.not_lt_zero i.val)
    · omega
  have hM0_pos : 0 < M.dim 0 := by rw [hdim 0]; exact hR0_pos
  let x0Vec : Fin (M.dim 0) → K := fun i => if i.val = 0 then F.one else F.zero
  let x0 : M.grade 0 := (M.basisEquiv 0).toEquiv.symm x0Vec
  have hx0_ne : x0 ≠ M.zero 0 := by
    intro h
    have h1 := congrArg (M.basisEquiv 0).toEquiv h
    rw [(M.basisEquiv 0).toEquiv.apply_symm_apply,
        basis_zero F (M.basisEquiv 0) (M.zero 0) M.zero_add] at h1
    have h0 := congrFun h1 ⟨0, hM0_pos⟩
    dsimp only [x0Vec, vecZero] at h0
    rw [if_pos rfl] at h0
    exact F.zero_ne_one h0.symm
  let phi (m : Int) (r : R.grade m) : M.grade m :=
    cast (congrArg M.grade (Int.add_zero m)) (M.act r x0)
  have hphi_add : ∀ {m} (r1 r2 : R.grade m), phi m (R.add r1 r2) = M.add (phi m r1) (phi m r2) := by
    intro m r1 r2
    dsimp only [phi]
    rw [M.act_add_left, m_add_cast F (Int.add_zero m)]
  have hphi_smul : ∀ {m} (c : K) (r : R.grade m), phi m (R.smul c r) = M.smul c (phi m r) := by
    intro m c r
    dsimp only [phi]
    rw [M.act_smul_left, m_smul_cast F (Int.add_zero m)]
  have hphi_inj : ∀ {m} (r1 r2 : R.grade m), phi m r1 = phi m r2 → r1 = r2 := by
    intro m r1 r2 heq
    have hact_eq : M.act r1 x0 = M.act r2 x0 := by
      have h1 := congrArg (cast (congrArg M.grade (Int.add_zero m).symm)) heq
      dsimp only [phi] at h1
      rw [cast_cast_grade F (Int.add_zero m) (Int.add_zero m).symm,
          cast_cast_grade F (Int.add_zero m) (Int.add_zero m).symm] at h1
      exact h1
    let diff := R.add r1 (R.smul (F.neg F.one) r2)
    have hact_diff : M.act diff x0 = M.zero (m + 0) := by
      dsimp only [diff]
      rw [M.act_add_left, M.act_smul_left, hact_eq]
      apply (M.basisEquiv (m + 0)).toEquiv.injective
      rw [(M.basisEquiv (m + 0)).map_add, (M.basisEquiv (m + 0)).map_smul,
          vecAdd_neg_one_smul, basis_zero F (M.basisEquiv (m + 0)) (M.zero (m + 0)) M.zero_add]
    have hdiff_zero : diff = R.zero m := by
      rcases vecEqOrNe F ((R.basisEquiv m).toEquiv diff) (vecZero F) with hvec | hvec
      · apply (R.basisEquiv m).toEquiv.injective
        rw [hvec, basis_zero F (R.basisEquiv m) (R.zero m) R.zero_add]
      · have hd : diff ≠ R.zero m := by
          intro h
          apply hvec
          rw [h, basis_zero F (R.basisEquiv m) (R.zero m) R.zero_add]
        exact absurd hact_diff (M.torsion_free diff x0 hd hx0_ne)
    apply (R.basisEquiv m).toEquiv.injective
    have h2 := congrArg (R.basisEquiv m).toEquiv hdiff_zero
    dsimp only [diff] at h2
    rw [(R.basisEquiv m).map_add, (R.basisEquiv m).map_smul,
        basis_zero F (R.basisEquiv m) (R.zero m) R.zero_add] at h2
    funext i
    have hi := congrFun h2 i
    dsimp only [vecAdd, vecSmul, vecZero] at hi
    rw [f_neg_one_mul] at hi
    exact (f_sub_eq_zero_iff F _ _).mp hi
  let mkEquiv (m : Int) : R.grade m ≃ M.grade m := by
    let eR := R.basisEquiv m
    let eM := kleTrans F (M.basisEquiv m) (vecCastEquiv F (hdim m))
    let L : (Fin (R.dim m) → K) → (Fin (R.dim m) → K) :=
      fun v => eM.toEquiv (phi m (eR.toEquiv.symm v))
    have hL_add : ∀ v w, L (vecAdd F v w) = vecAdd F (L v) (L w) := fun v w => by
      dsimp only [L]
      have hs : eR.toEquiv.symm (vecAdd F v w) = R.add (eR.toEquiv.symm v) (eR.toEquiv.symm w) :=
        (kleSymm F eR).map_add v w
      rw [hs, hphi_add, eM.map_add]
    have hL_smul : ∀ c v, L (vecSmul F c v) = vecSmul F c (L v) := fun c v => by
      dsimp only [L]
      have hs : eR.toEquiv.symm (vecSmul F c v) = R.smul c (eR.toEquiv.symm v) :=
        (kleSymm F eR).map_smul c v
      rw [hs, hphi_smul, eM.map_smul]
    have hL_inj : ∀ v w, L v = L w → v = w := fun v w h => by
      have h1 := eM.toEquiv.injective h
      have h2 := hphi_inj _ _ h1
      exact eR.toEquiv.symm.injective h2
    let invData := inj_linear_inv F (R.dim m) L hL_add hL_smul hL_inj
    exact {
      toFun := phi m
      invFun := fun y => eR.toEquiv.symm (invData.1 (eM.toEquiv y))
      left_inv := fun r => by
        dsimp only
        have h1 : eM.toEquiv (phi m r) = L (eR.toEquiv r) := by
          dsimp only [L]; rw [eR.toEquiv.symm_apply_apply]
        rw [h1, invData.2.1 (eR.toEquiv r), eR.toEquiv.symm_apply_apply]
      right_inv := fun y => by
        dsimp only
        apply eM.toEquiv.injective
        exact invData.2.2 (eM.toEquiv y)
    }
  refine {
    toEquiv := mkEquiv
    map_add := fun r1 r2 => hphi_add r1 r2
    map_smul := fun c r => hphi_smul c r
    map_mul := fun {m k} r1 r2 => by
      change phi (m + k) (R.mul r1 r2) = M.act r1 (phi k r2)
      dsimp only [phi]
      rw [M.act_mul, act_cast F (Int.add_zero k) r1 (M.act r2 x0)]
      exact cast_cast_grade F (Int.add_assoc m k 0).symm (Int.add_zero (m + k)) (M.act r1 (M.act r2 x0))
  }

end IntegralDomainObstruction

-- ============================================================================
-- Section 6: Concrete F_2 instantiation and final theorem
-- ============================================================================

private def f2Data : FieldData Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  add_comm a b := by cases a <;> cases b <;> decide
  zero_add a := by cases a <;> decide
  add_left_neg a := by cases a <;> decide
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> decide
  mul_comm a b := by cases a <;> cases b <;> decide
  one_mul a := by cases a <;> decide
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> decide
  zero_ne_one := by decide
  mul_inv_cancel {a} ha := by cases a <;> simp_all
  decEq := inferInstance

theorem main :
    (∀ (K : Type) (F : FieldData K),
      (∀ (a b m : Int),
        Nonempty (KLinearEquiv F
          (gsAdd F (a := a) (b := b) (m := m)) (gsSmul F (a := a) (b := b) (m := m))
          (vecAdd F (d := nodalHilb a b m)) (vecSmul F (d := nodalHilb a b m)))) ∧
      (∀ (a b a' b' : Int), Nonempty (LineBundleIso F a b a' b') ↔ a = a' ∧ b = b') ∧
      (¬ Nonempty (LineBundleIso F 1 (-1) 0 0) ∧
        (∀ m : Int, nodalHilb 1 (-1) m = nodalHilb 0 0 m) ∧
        (∀ m : Int, Nonempty (KLinearEquiv F
          (gsAdd F (a := 1) (b := -1) (m := m)) (gsSmul F (a := 1) (b := -1) (m := m))
          (gsAdd F (a := 0) (b := 0) (m := m)) (gsSmul F (a := 0) (b := 0) (m := m))))) ∧
      (¬ Nonempty (LineBundleIso F (-1) 1 0 0) ∧
        (∀ m : Int, nodalHilb (-1) 1 m = nodalHilb 0 0 m)) ∧
      (∀ (a b : Int), (∃ M : Int, ∀ m : Int, M ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔ a + b = 0) ∧
      (∀ (a b : Int), (∀ m : Int, nodalHilb a b m = nodalHilb 0 0 m) ↔
        (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) ∧
      (∀ (a b : Int), (∀ m : Int, 0 ≤ m → nodalHilb a b m = nodalHilb 0 0 m) ↔
        (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = -1) ∨ (a = -1 ∧ b = 1)) ∧
      (nodeS F ≠ nodeZero F ∧ nodeT F ≠ nodeZero F ∧ nodeMul F (nodeS F) (nodeT F) = nodeZero F ∧
        ∃ σ : GlobalSection F 1 (-1) 0, σ.fz ≠ nodeZero F ∧ nodeMul F (nodeT F) σ.fz = nodeZero F) ∧
      (∀ (R : GradedDomain F) (M : TorsionFreeGradedModule F R),
        (∀ m : Int, M.dim m = R.dim m) → Nonempty (GradedModIso F R M))) ∧
    Nonempty (FieldData Bool) := by
  refine ⟨fun K F => ?_, ⟨f2Data⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b m
    exact ⟨gs_dim_equiv F a b m⟩
  · exact picard_classification F
  · refine ⟨?_, hilb_1_neg1, ?_⟩
    · intro h
      have h1 := ((picard_classification F 1 (-1) 0 0).mp h).1
      omega
    · intro m
      exact ⟨kleTrans F (gs_dim_equiv F 1 (-1) m)
        (kleTrans F (vecCastEquiv F (hilb_1_neg1 m)) (kleSymm F (gs_dim_equiv F 0 0 m)))⟩
  · refine ⟨?_, hilb_neg1_1⟩
    intro h
    have h1 := ((picard_classification F (-1) 1 0 0).mp h).1
    omega
  · exact same_hilb_poly_iff
  · exact same_hilb_all_iff
  · exact same_hilb_nonneg_iff
  · exact zero_divisor_witness F
  · intro R M hdim
    exact ⟨graded_mod_iso_of_same_dim F R M hdim⟩

end OMA.P_mo_308851

theorem OMA.solution : type_of% @OMA.S_mo_308851.main := OMA.P_mo_308851.main
