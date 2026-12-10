import OMAStatements.S_mo_114483

open OMA.S_mo_114483

namespace OMA.P_mo_114483

-- ============================================================================
-- Section 0: Elementary Integer Power & CommRing Helpers
-- ============================================================================

private theorem int_pow_eq_mul_pred (t : Int) (k : Nat) (hk : 1 ≤ k) :
    t ^ k = t * t ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ n =>
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      rw [hsub, Int.pow_succ, Int.mul_comm]

private theorem int_mul_const_sq (a b x : Int) : (a * x) * (b * x) = (a * b) * (x * x) := by
  calc (a * x) * (b * x)
      = a * (x * (b * x)) := Int.mul_assoc a x (b * x)
    _ = a * (b * (x * x)) := by
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm x b, Int.mul_assoc]
    _ = (a * b) * (x * x) := (Int.mul_assoc a b (x * x)).symm

private theorem int_mul_const_cube (a b x : Int) : (a * (x * x)) * (b * x) = (a * b) * (x * x * x) := by
  calc (a * (x * x)) * (b * x)
      = a * ((x * x) * (b * x)) := Int.mul_assoc a (x * x) (b * x)
    _ = a * (b * (x * x * x)) := by
        congr 1
        rw [← Int.mul_assoc, Int.mul_comm (x * x) b, Int.mul_assoc]
    _ = (a * b) * (x * x * x) := (Int.mul_assoc a b (x * x * x)).symm

private theorem int_sq_linear (a b x : Int) :
    (a * x + b) ^ 2 = (a * a) * (x * x) + (2 * a * b) * x + b * b := by
  rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add]
  rw [int_mul_const_sq a a x]
  have h1 : a * x * b = (a * b) * x := by rw [Int.mul_assoc, Int.mul_comm x b, ← Int.mul_assoc]
  have h2 : b * (a * x) = (a * b) * x := by rw [← Int.mul_assoc, Int.mul_comm b a]
  have h3 : (2 * a * b) * x = (a * b) * x + (a * b) * x := by
    rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) x]
    omega
  rw [h1, h2, h3]
  omega

private theorem int_cube_linear (a b x : Int) :
    (a * x + b) ^ 3 =
      (a * a * a) * (x * x * x) + (3 * a * a * b) * (x * x) + (3 * a * b * b) * x + b * b * b := by
  rw [Int.pow_succ, int_sq_linear a b x, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  rw [int_mul_const_cube (a * a) a x, int_mul_const_sq (2 * a * b) a x]
  have h1 : (a * a) * (x * x) * b = (a * a * b) * (x * x) := by
    rw [Int.mul_assoc (a * a) (x * x) b, Int.mul_comm (x * x) b, ← Int.mul_assoc]
  have h2 : (2 * a * b * a) * (x * x) = 2 * ((a * a * b) * (x * x)) := by
    have : 2 * a * b * a = 2 * (a * a * b) := by
      rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) a, Int.mul_comm (a * b) a,
          ← Int.mul_assoc a a b]
    rw [this, Int.mul_assoc]
  have h3 : (3 * a * a * b) * (x * x) = 3 * ((a * a * b) * (x * x)) := by
    rw [Int.mul_assoc 3 a a, Int.mul_assoc 3 (a * a) b, Int.mul_assoc 3 (a * a * b)]
  have h4 : (2 * a * b) * x * b = 2 * ((a * b * b) * x) := by
    rw [Int.mul_assoc (2 * a * b) x b, Int.mul_comm x b, ← Int.mul_assoc (2 * a * b) b x]
    have : 2 * a * b * b = 2 * (a * b * b) := by
      rw [Int.mul_assoc 2 a b, Int.mul_assoc 2 (a * b) b]
    rw [this, Int.mul_assoc]
  have h5 : b * b * (a * x) = (a * b * b) * x := by
    rw [← Int.mul_assoc (b * b) a x, Int.mul_comm (b * b) a, ← Int.mul_assoc a b b]
  have h6 : (3 * a * b * b) * x = 3 * ((a * b * b) * x) := by
    rw [Int.mul_assoc 3 a b, Int.mul_assoc 3 (a * b) b, Int.mul_assoc 3 (a * b * b)]
  rw [h1, h2, h3, h4, h5, h6]
  omega

-- ============================================================================
-- Section 1: Polynomial Arithmetic & Part 1 (Complete Intersection Koszul Formula)
-- ============================================================================

private def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, t => c + t * evalPoly cs t

private def addPoly : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: addPoly as bs

private def scalePoly (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: scalePoly c as

private def mulXPoly (p : List Int) : List Int :=
  0 :: p

private theorem evalPoly_add (p q : List Int) (t : Int) :
    evalPoly (addPoly p q) t = evalPoly p t + evalPoly q t := by
  induction p generalizing q with
  | nil => simp only [addPoly, evalPoly, Int.zero_add]
  | cons a as ih =>
      cases q with
      | nil => simp only [addPoly, evalPoly, Int.add_zero]
      | cons b bs =>
          simp only [addPoly, evalPoly, ih bs]
          rw [Int.mul_add]
          omega

private theorem addPoly_length_le (p q : List Int) :
    (addPoly p q).length ≤ max p.length q.length := by
  induction p generalizing q with
  | nil => simp only [addPoly, List.length_nil]; omega
  | cons a as ih =>
      cases q with
      | nil => simp only [addPoly, List.length_nil]; omega
      | cons b bs =>
          simp only [addPoly, List.length_cons]
          have h := ih bs
          omega

private theorem evalPoly_scale (c : Int) (p : List Int) (t : Int) :
    evalPoly (scalePoly c p) t = c * evalPoly p t := by
  induction p with
  | nil => simp only [scalePoly, evalPoly, Int.mul_zero]
  | cons a as ih =>
      simp only [scalePoly, evalPoly, ih]
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm t c, Int.mul_assoc]

private theorem scalePoly_length (c : Int) (p : List Int) :
    (scalePoly c p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ as ih => simp only [scalePoly, List.length_cons, ih]

private theorem evalPoly_mulX (p : List Int) (t : Int) :
    evalPoly (mulXPoly p) t = t * evalPoly p t := by
  simp only [mulXPoly, evalPoly, Int.zero_add]

private theorem mulXPoly_length (p : List Int) :
    (mulXPoly p).length = p.length + 1 := rfl

private theorem poly_monomial (k : Nat) (c : Int) :
    ∃ p : List Int, p.length ≤ k + 1 ∧ ∀ t : Int, evalPoly p t = c * t ^ k := by
  induction k with
  | zero =>
      refine ⟨[c], by simp only [List.length_cons, List.length_nil]; omega, fun t => ?_⟩
      simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.pow_zero, Int.mul_one]
  | succ k ih =>
      rcases ih with ⟨p, hlen, hev⟩
      refine ⟨mulXPoly p, by rw [mulXPoly_length]; omega, fun t => ?_⟩
      rw [evalPoly_mulX, hev t, Int.pow_succ]
      rw [← Int.mul_assoc, Int.mul_comm t c, Int.mul_assoc, Int.mul_comm t (t ^ k)]

private theorem poly_shift_pow (k : Nat) (d : Int) :
    ∃ p : List Int, p.length ≤ k + 1 ∧ ∀ t : Int, evalPoly p t = (t - d) ^ k := by
  induction k with
  | zero =>
      refine ⟨[1], by simp only [List.length_cons, List.length_nil]; omega, fun t => ?_⟩
      simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.pow_zero]
  | succ k ih =>
      rcases ih with ⟨p, hlen, hev⟩
      refine ⟨addPoly (mulXPoly p) (scalePoly (-d) p), ?_, fun t => ?_⟩
      · have h1 := addPoly_length_le (mulXPoly p) (scalePoly (-d) p)
        rw [mulXPoly_length, scalePoly_length] at h1
        omega
      · rw [evalPoly_add, evalPoly_mulX, evalPoly_scale, hev t, Int.pow_succ]
        rw [Int.mul_sub, Int.mul_comm ((t - d) ^ k) t, Int.mul_comm ((t - d) ^ k) d]
        rw [Int.neg_mul]
        omega

private theorem poly_diff_monomial (k : Nat) (d : Int) :
    ∃ p : List Int, p.length ≤ k ∧ ∀ t : Int, evalPoly p t = t ^ k - (t - d) ^ k := by
  induction k with
  | zero =>
      refine ⟨[], by simp only [List.length_nil]; omega, fun t => ?_⟩
      simp only [evalPoly, Int.pow_zero, Int.sub_self]
  | succ k ih =>
      rcases ih with ⟨p, hlen, hev⟩
      rcases poly_shift_pow k d with ⟨q, hqlen, hqev⟩
      refine ⟨addPoly (mulXPoly p) (scalePoly d q), ?_, fun t => ?_⟩
      · have h1 := addPoly_length_le (mulXPoly p) (scalePoly d q)
        rw [mulXPoly_length, scalePoly_length] at h1
        omega
      · rw [evalPoly_add, evalPoly_mulX, evalPoly_scale, hev t, hqev t]
        rw [Int.pow_succ, Int.pow_succ, Int.mul_sub, Int.mul_sub]
        rw [Int.mul_comm (t ^ k) t, Int.mul_comm ((t - d) ^ k) t, Int.mul_comm ((t - d) ^ k) d]
        omega

private theorem poly_diff_list (r : List Int) (d : Int) :
    ∃ q : List Int, q.length ≤ r.length - 1 ∧
      ∀ t : Int, evalPoly q t = evalPoly r t - evalPoly r (t - d) := by
  have hshift : ∀ (L : List Int), ∃ s : List Int, s.length ≤ L.length ∧
      ∀ t : Int, evalPoly s t = evalPoly L (t - d) := by
    intro L
    induction L with
    | nil => exact ⟨[], by simp only [List.length_nil]; omega, fun _ => rfl⟩
    | cons b bs ihL =>
        rcases ihL with ⟨s, hslen, hsev⟩
        refine ⟨addPoly [b] (addPoly (mulXPoly s) (scalePoly (-d) s)), ?_, fun t => ?_⟩
        · have h1 := addPoly_length_le (mulXPoly s) (scalePoly (-d) s)
          rw [mulXPoly_length, scalePoly_length] at h1
          have h2 := addPoly_length_le [b] (addPoly (mulXPoly s) (scalePoly (-d) s))
          simp only [List.length_cons, List.length_nil] at h2 ⊢
          omega
        · rw [evalPoly_add, evalPoly_add, evalPoly_mulX, evalPoly_scale, hsev t]
          simp only [evalPoly, Int.mul_zero, Int.add_zero]
          rw [Int.sub_mul, Int.neg_mul]
          omega
  induction r with
  | nil =>
      refine ⟨[], by simp only [List.length_nil]; omega, fun t => ?_⟩
      simp only [evalPoly, Int.sub_self]
  | cons a as ih =>
      cases as with
      | nil =>
          refine ⟨[], by simp only [List.length_nil, List.length_cons]; omega, fun t => ?_⟩
          simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.sub_self]
      | cons b bs =>
          rcases ih with ⟨q, hqlen, hqev⟩
          rcases hshift (b :: bs) with ⟨s, hslen, hsev⟩
          refine ⟨addPoly (mulXPoly q) (scalePoly d s), ?_, fun t => ?_⟩
          · have h1 := addPoly_length_le (mulXPoly q) (scalePoly d s)
            rw [mulXPoly_length, scalePoly_length] at h1
            simp only [List.length_cons] at hqlen hslen ⊢
            omega
          · rw [evalPoly_add, evalPoly_mulX, evalPoly_scale, hqev t, hsev t]
            change t * (evalPoly (b :: bs) t - evalPoly (b :: bs) (t - d)) + d * evalPoly (b :: bs) (t - d) =
              (a + t * evalPoly (b :: bs) t) - (a + (t - d) * evalPoly (b :: bs) (t - d))
            rw [Int.mul_sub, Int.sub_mul]
            omega

private theorem pow_diff_top_two (m : Nat) (hm : 2 ≤ m) (d : Int) :
    ∃ r : List Int, r.length ≤ m - 2 ∧
      ∀ t : Int,
        2 * (t ^ m - (t - d) ^ m) =
          2 * (m : Int) * d * t ^ (m - 1) - (m : Int) * ((m : Int) - 1) * d * d * t ^ (m - 2) +
            evalPoly r t := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => omega
      | succ k' =>
          cases k' with
          | zero =>
              refine ⟨[], by simp only [List.length_nil]; omega, fun t => ?_⟩
              have hsq : (t - d) ^ 2 = t * t - 2 * (d * t) + d * d := by
                have h1 := int_sq_linear 1 (-d) t
                rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul_neg,
                    Int.neg_mul, Int.mul_assoc 2 d t] at h1
                have hsub : t - d = t + -d := Int.sub_eq_add_neg
                rw [hsub, h1]
                omega
              have ht2 : t ^ 2 = t * t := by rw [Int.pow_succ, Int.pow_one]
              change 2 * (t ^ 2 - (t - d) ^ 2) =
                2 * 2 * d * t ^ 1 - 2 * (2 - 1) * d * d * t ^ 0 + evalPoly [] t
              rw [hsq, ht2, Int.pow_one, Int.pow_zero, Int.mul_one]
              simp only [evalPoly, Int.add_zero]
              have h4 : (2 : Int) * 2 * d * t = 4 * (d * t) := by
                have : (2 : Int) * 2 = 4 := rfl
                rw [this, Int.mul_assoc]
              have h2dd : (2 : Int) * (2 - 1) * d * d = 2 * (d * d) := by
                have : (2 : Int) * (2 - 1) = 2 := rfl
                rw [this, Int.mul_assoc]
              rw [h4, h2dd]
              omega
          | succ m0 =>
              have hk2 : 2 ≤ m0 + 2 := by omega
              rcases ih hk2 with ⟨r1, hr1len, hr1ev⟩
              let k : Nat := m0 + 2
              rcases poly_monomial (k - 2) (d * ((k : Int) * ((k : Int) - 1) * d * d)) with ⟨q1, hq1len, hq1ev⟩
              refine ⟨addPoly (mulXPoly r1) (addPoly q1 (scalePoly (-d) r1)), ?_, fun t => ?_⟩
              · have hlen1 := addPoly_length_le q1 (scalePoly (-d) r1)
                rw [scalePoly_length] at hlen1
                have hlen2 := addPoly_length_le (mulXPoly r1) (addPoly q1 (scalePoly (-d) r1))
                rw [mulXPoly_length] at hlen2
                omega
              · have hstep : ∀ (n : Nat), 2 * (t ^ (n + 1) - (t - d) ^ (n + 1)) =
                    t * (2 * (t ^ n - (t - d) ^ n)) + 2 * d * t ^ n - d * (2 * (t ^ n - (t - d) ^ n)) := by
                  intro n
                  rw [Int.pow_succ, Int.pow_succ]
                  have h1 : t ^ n * t = t * t ^ n := Int.mul_comm _ _
                  have h2 : (t - d) ^ n * (t - d) = t * (t - d) ^ n - d * (t - d) ^ n := by
                    rw [Int.mul_sub, Int.mul_comm ((t - d) ^ n) t, Int.mul_comm ((t - d) ^ n) d]
                  rw [h1, h2, Int.mul_sub 2, Int.mul_sub 2, Int.mul_sub 2, Int.mul_sub t, Int.mul_sub d]
                  have ha : t * (2 * t ^ n) = 2 * (t * t ^ n) := by
                    rw [← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc]
                  have hb : t * (2 * (t - d) ^ n) = 2 * (t * (t - d) ^ n) := by
                    rw [← Int.mul_assoc, Int.mul_comm t 2, Int.mul_assoc]
                  have hc : d * (2 * t ^ n) = 2 * d * t ^ n := by
                    rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
                  have hd : d * (2 * (t - d) ^ n) = 2 * (d * (t - d) ^ n) := by
                    rw [← Int.mul_assoc, Int.mul_comm d 2, Int.mul_assoc]
                  rw [ha, hb, hc, hd]
                  omega
                have hrev : 2 * (t ^ k - (t - d) ^ k) =
                    2 * (k : Int) * d * t ^ (k - 1) - (k : Int) * ((k : Int) - 1) * d * d * t ^ (k - 2) +
                    evalPoly r1 t := hr1ev t
                change 2 * (t ^ (k + 1) - (t - d) ^ (k + 1)) =
                  2 * ((k + 1 : Nat) : Int) * d * t ^ (k + 1 - 1) -
                  ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1) * d * d * t ^ (k + 1 - 2) +
                  evalPoly (addPoly (mulXPoly r1) (addPoly q1 (scalePoly (-d) r1))) t
                rw [hstep k, hrev]
                rw [evalPoly_add, evalPoly_mulX, evalPoly_add, hq1ev t, evalPoly_scale]
                have htk : t ^ k = t * t ^ (k - 1) := int_pow_eq_mul_pred t k (by omega)
                have htk1 : t ^ (k - 1) = t * t ^ (k - 2) := int_pow_eq_mul_pred t (k - 1) (by omega)
                have hk1_sub : k + 1 - 1 = k := by omega
                have hk2_sub : k + 1 - 2 = k - 1 := by omega
                rw [hk1_sub, hk2_sub]
                have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
                rw [hcast]
                have htA : t * (2 * (k : Int) * d * t ^ (k - 1)) = 2 * (k : Int) * d * t ^ k := by
                  rw [htk, ← Int.mul_assoc, Int.mul_comm t (2 * (k : Int) * d), Int.mul_assoc]
                have htB : t * ((k : Int) * ((k : Int) - 1) * d * d * t ^ (k - 2)) =
                    (k : Int) * ((k : Int) - 1) * d * d * t ^ (k - 1) := by
                  rw [htk1, ← Int.mul_assoc, Int.mul_comm t ((k : Int) * ((k : Int) - 1) * d * d), Int.mul_assoc]
                have hdA : d * (2 * (k : Int) * d * t ^ (k - 1)) =
                    2 * (k : Int) * d * d * t ^ (k - 1) := by
                  rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
                  have h1 : d * 2 * (k : Int) * d = 2 * (k : Int) * d * d := by
                    rw [Int.mul_comm d 2, Int.mul_assoc 2 d (k : Int), Int.mul_comm d (k : Int),
                        ← Int.mul_assoc 2 (k : Int) d]
                  rw [h1]
                have hdB : d * ((k : Int) * ((k : Int) - 1) * d * d * t ^ (k - 2)) =
                    d * ((k : Int) * ((k : Int) - 1) * d * d) * t ^ (k - 2) := by
                  rw [← Int.mul_assoc]
                have hlead : 2 * ((k : Int) + 1) * d * t ^ k =
                    2 * (k : Int) * d * t ^ k + 2 * d * t ^ k := by
                  rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
                have hsec : ((k : Int) + 1) * ((k : Int) + 1 - 1) * d * d * t ^ (k - 1) =
                    (k : Int) * ((k : Int) - 1) * d * d * t ^ (k - 1) +
                    2 * (k : Int) * d * d * t ^ (k - 1) := by
                  have hksub : (k : Int) + 1 - 1 = (k : Int) := by omega
                  rw [hksub]
                  have hcoeff : ((k : Int) + 1) * (k : Int) = (k : Int) * ((k : Int) - 1) + 2 * (k : Int) := by
                    rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
                    omega
                  rw [hcoeff, Int.add_mul, Int.add_mul, Int.add_mul]
                rw [Int.mul_add t, Int.mul_sub t, htA, htB, Int.mul_add d, Int.mul_sub d, hdA, hdB,
                    hlead, hsec, Int.neg_mul]
                omega

private theorem pow_diff_top_one (m : Nat) (hm : 1 ≤ m) (d : Int) :
    ∃ r : List Int, r.length ≤ m - 1 ∧
      ∀ t : Int, t ^ m - (t - d) ^ m = (m : Int) * d * t ^ (m - 1) + evalPoly r t := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          refine ⟨[], by simp only [List.length_nil]; omega, fun t => ?_⟩
          change t ^ 1 - (t - d) ^ 1 = 1 * d * t ^ 0 + evalPoly [] t
          rw [Int.pow_one, Int.pow_one, Int.pow_zero, Int.one_mul, Int.mul_one]
          simp only [evalPoly, Int.add_zero]
          omega
      | succ k' =>
          have hk1 : 1 ≤ k' + 1 := by omega
          rcases ih hk1 with ⟨r1, hr1len, hr1ev⟩
          let k : Nat := k' + 1
          rcases poly_diff_monomial k d with ⟨q1, hq1len, hq1ev⟩
          refine ⟨addPoly (mulXPoly r1) (scalePoly (-d) q1), ?_, fun t => ?_⟩
          · have h1 := addPoly_length_le (mulXPoly r1) (scalePoly (-d) q1)
            rw [mulXPoly_length, scalePoly_length] at h1
            omega
          · have hstep : ∀ (n : Nat), t ^ (n + 1) - (t - d) ^ (n + 1) =
                t * (t ^ n - (t - d) ^ n) + d * t ^ n - d * (t ^ n - (t - d) ^ n) := by
              intro n
              rw [Int.pow_succ, Int.pow_succ, Int.mul_sub]
              rw [Int.mul_comm (t ^ n) t, Int.mul_comm ((t - d) ^ n) t, Int.mul_comm ((t - d) ^ n) d]
              rw [Int.mul_sub, Int.mul_sub]
              omega
            have hrev : t ^ k - (t - d) ^ k = (k : Int) * d * t ^ (k - 1) + evalPoly r1 t := hr1ev t
            change t ^ (k + 1) - (t - d) ^ (k + 1) =
              ((k + 1 : Nat) : Int) * d * t ^ (k + 1 - 1) +
              evalPoly (addPoly (mulXPoly r1) (scalePoly (-d) q1)) t
            rw [hstep k]
            rw [evalPoly_add, evalPoly_mulX, evalPoly_scale, hq1ev t]
            have htk : t ^ k = t * t ^ (k - 1) := int_pow_eq_mul_pred t k (by omega)
            have hsub : k + 1 - 1 = k := by omega
            rw [hsub]
            have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hcast, Int.add_mul, Int.one_mul, Int.add_mul]
            have hfirst : t * (t ^ k - (t - d) ^ k) = (k : Int) * d * t ^ k + t * evalPoly r1 t := by
              rw [hrev, Int.mul_add, htk, ← Int.mul_assoc, Int.mul_comm t ((k : Int) * d), Int.mul_assoc]
            rw [hfirst, Int.neg_mul]
            omega

private def HasTopTwo (m : Nat) (A B : Int) (f : Int → Int) : Prop :=
  ∃ r : List Int, r.length ≤ m - 1 ∧
    ∀ t : Int, 2 * f t = 2 * A * t ^ m + B * t ^ (m - 1) + evalPoly r t

private theorem hasTopTwo_diff {m : Nat} (hm : 2 ≤ m) {A B : Int} {f : Int → Int}
    (hf : HasTopTwo m A B f) (d : Int) :
    HasTopTwo (m - 1) ((m : Int) * d * A)
      (((m : Int) - 1) * d * B - (m : Int) * ((m : Int) - 1) * d * d * A)
      (fun t => f t - f (t - d)) := by
  rcases hf with ⟨r, hrlen, hrev⟩
  rcases pow_diff_top_two m hm d with ⟨p1, hp1len, hp1ev⟩
  rcases pow_diff_top_one (m - 1) (by omega) d with ⟨p2, hp2len, hp2ev⟩
  rcases poly_diff_list r d with ⟨p3, hp3len, hp3ev⟩
  refine ⟨addPoly (scalePoly A p1) (addPoly (scalePoly B p2) p3), ?_, fun t => ?_⟩
  · have h1 := addPoly_length_le (scalePoly B p2) p3
    rw [scalePoly_length] at h1
    have h2 := addPoly_length_le (scalePoly A p1) (addPoly (scalePoly B p2) p3)
    rw [scalePoly_length] at h2
    omega
  · have hdiff : 2 * (f t - f (t - d)) =
        A * (2 * (t ^ m - (t - d) ^ m)) + B * (t ^ (m - 1) - (t - d) ^ (m - 1)) +
        (evalPoly r t - evalPoly r (t - d)) := by
      have h1 := hrev t
      have h2 := hrev (t - d)
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have ha1 : A * (2 * t ^ m) = 2 * A * t ^ m := by
        rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
      have ha2 : A * (2 * (t - d) ^ m) = 2 * A * (t - d) ^ m := by
        rw [← Int.mul_assoc, Int.mul_comm A 2, Int.mul_assoc]
      rw [ha1, ha2]
      omega
    rw [hdiff, hp1ev t, hp2ev t, ← hp3ev t]
    rw [evalPoly_add, evalPoly_scale, evalPoly_add, evalPoly_scale]
    have hsub : m - 1 - 1 = m - 2 := by omega
    rw [hsub]
    have hcast : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    rw [hcast]
    rw [Int.mul_add, Int.mul_sub, Int.mul_add]
    have hA : A * (2 * (m : Int) * d * t ^ (m - 1)) = 2 * ((m : Int) * d * A) * t ^ (m - 1) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : A * 2 * (m : Int) * d = 2 * ((m : Int) * d * A) := by
        rw [Int.mul_comm A 2, Int.mul_assoc 2 A (m : Int), Int.mul_comm A (m : Int),
            ← Int.mul_assoc 2 (m : Int) A, Int.mul_assoc (2 * (m : Int)) A d, Int.mul_comm A d,
            ← Int.mul_assoc, Int.mul_assoc 2, Int.mul_assoc 2]
      rw [h1]
    have hB1 : B * (((m : Int) - 1) * d * t ^ (m - 2)) =
        ((m : Int) - 1) * d * B * t ^ (m - 2) := by
      rw [← Int.mul_assoc, ← Int.mul_assoc]
      have h1 : B * ((m : Int) - 1) * d = ((m : Int) - 1) * d * B := by
        rw [Int.mul_comm B ((m : Int) - 1), Int.mul_assoc ((m : Int) - 1) B d, Int.mul_comm B d,
            ← Int.mul_assoc]
      rw [h1]
    have hB2 : A * ((m : Int) * ((m : Int) - 1) * d * d * t ^ (m - 2)) =
        (m : Int) * ((m : Int) - 1) * d * d * A * t ^ (m - 2) := by
      rw [← Int.mul_assoc, Int.mul_comm A ((m : Int) * ((m : Int) - 1) * d * d)]
    have hsubm : (((m : Int) - 1) * d * B - (m : Int) * ((m : Int) - 1) * d * d * A) * t ^ (m - 2) =
        ((m : Int) - 1) * d * B * t ^ (m - 2) - (m : Int) * ((m : Int) - 1) * d * d * A * t ^ (m - 2) :=
      Int.sub_mul _ _ _
    rw [hA, hB1, hB2, hsubm]
    omega

private theorem projBinom_succ (N : Nat) (t : Int) :
    projBinom (N + 1) t = (t + ((N : Int) + 1)) * projBinom N t := by
  have haux : ∀ (m : Nat) (x : Int), fallingProd (x + 1) m * (x + 1 - (m : Int)) =
      (x + 1) * fallingProd x m := by
    intro m
    induction m with
    | zero =>
        intro x
        simp only [fallingProd, Int.one_mul, Int.mul_one]
        omega
    | succ m ih =>
        intro x
        unfold fallingProd
        have h1 : x + 1 - ((m + 1 : Nat) : Int) = x - (m : Int) := by omega
        rw [h1]
        have hih := ih x
        calc (x + 1 - (m : Int)) * fallingProd (x + 1) m * (x - (m : Int))
            = (x - (m : Int)) * (fallingProd (x + 1) m * (x + 1 - (m : Int))) := by
                rw [Int.mul_comm (x + 1 - (m : Int)) (fallingProd (x + 1) m),
                    Int.mul_comm _ (x - (m : Int))]
          _ = (x - (m : Int)) * ((x + 1) * fallingProd x m) := by rw [hih]
          _ = (x + 1) * ((x - (m : Int)) * fallingProd x m) := by
                rw [← Int.mul_assoc, Int.mul_comm (x - (m : Int)) (x + 1), Int.mul_assoc]
  unfold projBinom
  have hcast : t + ((N + 1 : Nat) : Int) = (t + (N : Int)) + 1 := by omega
  rw [hcast]
  change (t + (N : Int) + 1 - (N : Int)) * fallingProd (t + (N : Int) + 1) N =
    (t + ((N : Int) + 1)) * fallingProd (t + (N : Int)) N
  rw [Int.mul_comm, haux N (t + (N : Int))]
  have hcomm : t + (N : Int) + 1 = t + ((N : Int) + 1) := by omega
  rw [hcomm]

private theorem projBinom_hasTopTwo (N : Nat) (hN : 1 ≤ N) :
    HasTopTwo N 1 ((N : Int) * ((N : Int) + 1)) (projBinom N) := by
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          refine ⟨[], by simp only [List.length_nil]; omega, fun t => ?_⟩
          change 2 * projBinom 1 t = 2 * 1 * t ^ 1 + 1 * (1 + 1) * t ^ 0 + evalPoly [] t
          have hp1 : projBinom 1 t = t + 1 := by
            unfold projBinom; unfold fallingProd; unfold fallingProd
            rw [Int.mul_one]; omega
          rw [hp1, Int.pow_one, Int.pow_zero, Int.mul_one]
          simp only [evalPoly, Int.add_zero]
          omega
      | succ k' =>
          have hk1 : 1 ≤ k' + 1 := by omega
          rcases ih hk1 with ⟨r, hrlen, hrev⟩
          let k : Nat := k' + 1
          rcases poly_monomial (k - 1) (((k : Int) + 1) * ((k : Int) * ((k : Int) + 1))) with ⟨q1, hq1len, hq1ev⟩
          refine ⟨addPoly (mulXPoly r) (addPoly q1 (scalePoly ((k : Int) + 1) r)), ?_, fun t => ?_⟩
          · have h1 := addPoly_length_le q1 (scalePoly ((k : Int) + 1) r)
            rw [scalePoly_length] at h1
            have h2 := addPoly_length_le (mulXPoly r) (addPoly q1 (scalePoly ((k : Int) + 1) r))
            rw [mulXPoly_length] at h2
            omega
          · have hrevk : 2 * projBinom k t =
                2 * 1 * t ^ k + (k : Int) * ((k : Int) + 1) * t ^ (k - 1) + evalPoly r t := hrev t
            change 2 * projBinom (k + 1) t =
              2 * 1 * t ^ (k + 1) + ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) + 1) * t ^ (k + 1 - 1) +
              evalPoly (addPoly (mulXPoly r) (addPoly q1 (scalePoly ((k : Int) + 1) r))) t
            rw [projBinom_succ k t]
            have hstep : 2 * ((t + ((k : Int) + 1)) * projBinom k t) =
                t * (2 * projBinom k t) + ((k : Int) + 1) * (2 * projBinom k t) := by
              rw [Int.add_mul, Int.mul_add]
              have h1 : 2 * (t * projBinom k t) = t * (2 * projBinom k t) := by
                rw [← Int.mul_assoc, Int.mul_comm 2 t, Int.mul_assoc]
              have h2 : 2 * (((k : Int) + 1) * projBinom k t) = ((k : Int) + 1) * (2 * projBinom k t) := by
                rw [← Int.mul_assoc, Int.mul_comm 2 ((k : Int) + 1), Int.mul_assoc]
              rw [h1, h2]
            rw [hstep, hrevk, evalPoly_add, evalPoly_mulX, evalPoly_add, hq1ev t, evalPoly_scale]
            have hsub : k + 1 - 1 = k := by omega
            rw [hsub]
            have htk1 : t ^ (k + 1) = t * t ^ k := by rw [Int.pow_succ, Int.mul_comm]
            have htk : t ^ k = t * t ^ (k - 1) := int_pow_eq_mul_pred t k (by omega)
            have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hcast]
            rw [Int.mul_add t, Int.mul_add t, Int.mul_add ((k : Int) + 1), Int.mul_add ((k : Int) + 1)]
            have ht1 : t * (2 * 1 * t ^ k) = 2 * 1 * t ^ (k + 1) := by
              rw [htk1, ← Int.mul_assoc, Int.mul_comm t (2 * 1), Int.mul_assoc]
            have ht2 : t * ((k : Int) * ((k : Int) + 1) * t ^ (k - 1)) =
                (k : Int) * ((k : Int) + 1) * t ^ k := by
              rw [htk, ← Int.mul_assoc, Int.mul_comm t ((k : Int) * ((k : Int) + 1)), Int.mul_assoc]
            have hk1' : ((k : Int) + 1) * (2 * 1 * t ^ k) = 2 * ((k : Int) + 1) * t ^ k := by
              rw [Int.mul_one, ← Int.mul_assoc, Int.mul_comm ((k : Int) + 1) 2]
            have hk2' : ((k : Int) + 1) * ((k : Int) * ((k : Int) + 1) * t ^ (k - 1)) =
                ((k : Int) + 1) * ((k : Int) * ((k : Int) + 1)) * t ^ (k - 1) := by
              rw [← Int.mul_assoc]
            have hsec : ((k : Int) + 1) * (((k : Int) + 1) + 1) * t ^ k =
                (k : Int) * ((k : Int) + 1) * t ^ k + 2 * ((k : Int) + 1) * t ^ k := by
              have hcoeff : ((k : Int) + 1) * (((k : Int) + 1) + 1) =
                  (k : Int) * ((k : Int) + 1) + 2 * ((k : Int) + 1) := by
                rw [Int.mul_comm ((k : Int) + 1) (((k : Int) + 1) + 1), ← Int.add_mul]
                have : (k : Int) + 1 + 1 = (k : Int) + 2 := by omega
                rw [this]
              rw [hcoeff, Int.add_mul]
            rw [ht1, ht2, hk1', hk2', hsec]
            omega

private def descFact (N : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (N - k) * descFact N k

private theorem descFact_succ (N k : Nat) : descFact N (k + 1) = (N - k) * descFact N k := rfl

private theorem descFact_self (N : Nat) : descFact N N = natFact N := by
  have haux : ∀ (M k : Nat), k ≤ M → descFact M k * natFact (M - k) = natFact M := by
    intro M k
    induction k with
    | zero =>
        intro _
        simp only [descFact, Nat.sub_zero, Nat.one_mul]
    | succ k ih =>
        intro hk
        rw [descFact_succ]
        have hstep : (M - k) * natFact (M - (k + 1)) = natFact (M - k) := by
          have heq : M - k = (M - (k + 1)) + 1 := by omega
          rw [heq]
          rfl
        calc (M - k) * descFact M k * natFact (M - (k + 1))
            = descFact M k * ((M - k) * natFact (M - (k + 1))) := by
                rw [Nat.mul_comm (M - k) (descFact M k), Nat.mul_assoc]
          _ = descFact M k * natFact (M - k) := by rw [hstep]
          _ = natFact M := ih (by omega)
  have h := haux N N (Nat.le_refl N)
  rw [Nat.sub_self] at h
  simp only [natFact, Nat.mul_one] at h
  exact h

private theorem descFact_pred (N : Nat) (hN : 1 ≤ N) : descFact N (N - 1) = natFact N := by
  have h1 := descFact_self N
  have heq : N = (N - 1) + 1 := by omega
  have h2 : descFact N ((N - 1) + 1) = natFact N := by
    rw [← heq]; exact h1
  rw [descFact_succ] at h2
  have hsub : N - (N - 1) = 1 := by omega
  rw [hsub, Nat.one_mul] at h2
  exact h2

private theorem iterDiff_hasTopTwo (N : Nat) (ds : List Nat) (hds : ds.length ≤ N - 1) (hN : 1 ≤ N) :
    HasTopTwo (N - ds.length)
      ((descFact N ds.length : Int) * (listProd ds : Int))
      ((descFact N (ds.length + 1) : Int) * (listProd ds : Int) * ((N : Int) + 1 - (listSum ds : Int)))
      (iterDiff ds (projBinom N)) := by
  induction ds with
  | nil =>
      simp only [List.length_nil, Nat.sub_zero, descFact, listProd, listSum, iterDiff]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [Nat.mul_one, h1, h0, Int.mul_one, Int.mul_one, Int.sub_zero]
      exact projBinom_hasTopTwo N hN
  | cons d ds ih =>
      simp only [List.length_cons] at hds ⊢
      have hih := ih (by omega)
      have hm2 : 2 ≤ N - ds.length := by omega
      have hstep := hasTopTwo_diff hm2 hih (d : Int)
      have hsub : N - (ds.length + 1) = N - ds.length - 1 := by omega
      rw [hsub]
      have hdf1 : (descFact N (ds.length + 1) : Int) =
          ((N - ds.length : Nat) : Int) * (descFact N ds.length : Int) := by
        rw [descFact_succ, Int.natCast_mul]
      have hdf2 : (descFact N (ds.length + 1 + 1) : Int) =
          (((N - ds.length : Nat) : Int) - 1) * (descFact N (ds.length + 1) : Int) := by
        rw [descFact_succ, Int.natCast_mul]
        have hsub' : ((N - (ds.length + 1) : Nat) : Int) = ((N - ds.length : Nat) : Int) - 1 := by omega
        rw [hsub']
      have hprod : (listProd (d :: ds) : Int) = (d : Int) * (listProd ds : Int) := by
        change ((d * listProd ds : Nat) : Int) = (d : Int) * (listProd ds : Int)
        exact Int.natCast_mul d (listProd ds)
      have hsum : (listSum (d :: ds) : Int) = (d : Int) + (listSum ds : Int) := by
        change ((d + listSum ds : Nat) : Int) = (d : Int) + (listSum ds : Int)
        exact Int.natCast_add d (listSum ds)
      have hA : ((N - ds.length : Nat) : Int) * (d : Int) *
          ((descFact N ds.length : Int) * (listProd ds : Int)) =
          (descFact N (ds.length + 1) : Int) * (listProd (d :: ds) : Int) := by
        rw [hdf1, hprod]
        rw [Int.mul_assoc ((N - ds.length : Nat) : Int) (d : Int),
            Int.mul_comm (d : Int) ((descFact N ds.length : Int) * (listProd ds : Int)),
            Int.mul_assoc (descFact N ds.length : Int) (listProd ds : Int) (d : Int),
            Int.mul_comm (listProd ds : Int) (d : Int),
            ← Int.mul_assoc ((N - ds.length : Nat) : Int)]
      have hB : (((N - ds.length : Nat) : Int) - 1) * (d : Int) *
            ((descFact N (ds.length + 1) : Int) * (listProd ds : Int) * ((N : Int) + 1 - (listSum ds : Int))) -
          ((N - ds.length : Nat) : Int) * (((N - ds.length : Nat) : Int) - 1) * (d : Int) * (d : Int) *
            ((descFact N ds.length : Int) * (listProd ds : Int)) =
          (descFact N (ds.length + 1 + 1) : Int) * (listProd (d :: ds) : Int) *
            ((N : Int) + 1 - (listSum (d :: ds) : Int)) := by
        rw [hdf2, hprod, hsum]
        let X : Int := ((N - ds.length : Nat) : Int) - 1
        let Y : Int := (descFact N (ds.length + 1) : Int)
        let P : Int := (listProd ds : Int)
        let S : Int := (listSum ds : Int)
        have hterm1 : X * (d : Int) * (Y * P * ((N : Int) + 1 - S)) =
            (X * Y * ((d : Int) * P)) * ((N : Int) + 1 - S) := by
          rw [← Int.mul_assoc (X * (d : Int)) (Y * P)]
          have : X * (d : Int) * (Y * P) = X * Y * ((d : Int) * P) := by
            rw [Int.mul_assoc X (d : Int), Int.mul_comm (d : Int) (Y * P),
                Int.mul_assoc Y P (d : Int), Int.mul_comm P (d : Int),
                ← Int.mul_assoc X Y]
          rw [this]
        have hterm2 : ((N - ds.length : Nat) : Int) * X * (d : Int) * (d : Int) *
            ((descFact N ds.length : Int) * P) =
            (X * Y * ((d : Int) * P)) * (d : Int) := by
          have hY : Y = ((N - ds.length : Nat) : Int) * (descFact N ds.length : Int) := hdf1
          rw [hY]
          let M : Int := ((N - ds.length : Nat) : Int)
          let F : Int := (descFact N ds.length : Int)
          calc M * X * (d : Int) * (d : Int) * (F * P)
              = X * (M * (d : Int)) * ((d : Int) * (F * P)) := by
                  rw [Int.mul_comm M X, Int.mul_assoc X M (d : Int),
                      Int.mul_assoc (X * (M * (d : Int))) (d : Int) (F * P)]
            _ = X * M * ((d : Int) * ((d : Int) * (F * P))) := by
                  rw [← Int.mul_assoc X M (d : Int), Int.mul_assoc (X * M) (d : Int)]
            _ = X * M * (F * (((d : Int) * P) * (d : Int))) := by
                  congr 1
                  calc (d : Int) * ((d : Int) * (F * P))
                      = (d : Int) * (F * ((d : Int) * P)) := by
                          congr 1
                          rw [← Int.mul_assoc, Int.mul_comm (d : Int) F, Int.mul_assoc]
                    _ = F * ((d : Int) * ((d : Int) * P)) := by
                          rw [← Int.mul_assoc, Int.mul_comm (d : Int) F, Int.mul_assoc]
                    _ = F * (((d : Int) * P) * (d : Int)) := by
                          rw [Int.mul_comm (d : Int) ((d : Int) * P)]
            _ = X * (M * F) * ((d : Int) * P) * (d : Int) := by
                  rw [← Int.mul_assoc (X * M) F, ← Int.mul_assoc (X * M * F), Int.mul_assoc X M F]
        change X * (d : Int) * (Y * P * ((N : Int) + 1 - S)) -
            ((N - ds.length : Nat) : Int) * X * (d : Int) * (d : Int) * ((descFact N ds.length : Int) * P) =
            X * Y * ((d : Int) * P) * ((N : Int) + 1 - ((d : Int) + S))
        rw [hterm1, hterm2, ← Int.mul_sub]
        have hsub2 : (N : Int) + 1 - S - (d : Int) = (N : Int) + 1 - ((d : Int) + S) := by omega
        rw [hsub2]
      rw [hA, hB] at hstep
      exact hstep

private theorem part1_complete_intersection (N : Nat) (ds : List Nat) (hN : 2 ≤ N) (hlen : ds.length = N - 1) :
    (∀ t : Int,
      2 * iterDiff ds (projBinom N) t =
        (natFact N : Int) *
          (2 * (listProd ds : Int) * t -
            (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) ∧
    2 * ((natFact N : Int) - iterDiff ds (projBinom N) 0) - 2 * (natFact N : Int) =
      (natFact N : Int) * ((listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1)) := by
  have htop := iterDiff_hasTopTwo N ds (by omega) (by omega)
  have hsub : N - ds.length = 1 := by omega
  have hdl1 : ds.length + 1 = N := by omega
  rw [hsub, hdl1, hlen, descFact_pred N (by omega), descFact_self N] at htop
  rcases htop with ⟨r, hrlen, hrev⟩
  have hr0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hr0
  have hpoly : ∀ t : Int,
      2 * iterDiff ds (projBinom N) t =
        (natFact N : Int) *
          (2 * (listProd ds : Int) * t -
            (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1)) := by
    intro t
    have h := hrev t
    simp only [evalPoly, Int.add_zero, Nat.sub_self, Int.pow_one, Int.pow_zero, Int.mul_one] at h
    have h1 : 2 * ((natFact N : Int) * (listProd ds : Int)) * t =
        (natFact N : Int) * (2 * (listProd ds : Int) * t) := by
      rw [← Int.mul_assoc 2 (natFact N : Int), Int.mul_comm 2 (natFact N : Int),
          Int.mul_assoc (natFact N : Int) 2, Int.mul_assoc (natFact N : Int)]
    have h2 : (natFact N : Int) * (listProd ds : Int) * ((N : Int) + 1 - (listSum ds : Int)) =
        -((natFact N : Int) * ((listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) := by
      rw [Int.mul_assoc (natFact N : Int) (listProd ds : Int)]
      have hneg : (N : Int) + 1 - (listSum ds : Int) = -((listSum ds : Int) - (N : Int) - 1) := by omega
      rw [hneg, Int.mul_neg, Int.mul_neg]
    rw [h, h1, h2]
    rw [Int.mul_sub (natFact N : Int) (2 * (listProd ds : Int) * t)
          ((listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))]
    omega
  refine ⟨hpoly, ?_⟩
  have h0 := hpoly 0
  rw [Int.mul_zero, Int.zero_sub, Int.mul_neg] at h0
  omega

-- ============================================================================
-- Section 2: Part 2 — Hilbert-Burch Resolution in P^3
-- ============================================================================

private theorem int_sq_mod2 (x : Int) : (x ^ 2 - x) % 2 = 0 := by
  have hsq : x ^ 2 = x * x := by rw [Int.pow_succ, Int.pow_one]
  rw [hsq]
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hmod with h | h
  · have hq : x = 2 * (x / 2) := by omega
    let q := x / 2
    have heq : (2 * q) * (2 * q) - 2 * q = 2 * (2 * (q * q) - q) := by
      rw [int_mul_const_sq 2 2 q, Int.mul_sub, ← Int.mul_assoc 2 2]
    rw [hq]
    change ((2 * q) * (2 * q) - 2 * q) % 2 = 0
    rw [heq]
    omega
  · have hq : x = 2 * (x / 2) + 1 := by omega
    let q := x / 2
    have heq : (2 * q + 1) * (2 * q + 1) - (2 * q + 1) = 2 * (2 * (q * q) + q) := by
      have h1 := int_sq_linear 2 1 q
      rw [Int.pow_succ, Int.pow_one] at h1
      rw [h1, Int.mul_add, ← Int.mul_assoc 2 2]
      omega
    rw [hq]
    change ((2 * q + 1) * (2 * q + 1) - (2 * q + 1)) % 2 = 0
    rw [heq]
    omega

private theorem int_cube_mod6 (x : Int) : (x ^ 3 - x) % 6 = 0 := by
  have hc : x ^ 3 - x = (x - 1) * x * (x + 1) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one,
        Int.sub_mul]
    omega
  rw [hc]
  have hdiv : ∀ r : Int, 0 ≤ r → r < 6 → ∀ q : Int,
      ((6 * q + r - 1) * (6 * q + r) * (6 * q + r + 1)) % 6 = 0 := by
    intro r hr0 hr6 q
    have hmod : ((6 * q + r - 1) * (6 * q + r) * (6 * q + r + 1)) % 6 =
        ((r - 1) * r * (r + 1)) % 6 := by
      have h1 : (6 * q + r - 1) % 6 = (r - 1) % 6 := by omega
      have h2 : (6 * q + r) % 6 = r % 6 := by omega
      have h3 : (6 * q + r + 1) % 6 = (r + 1) % 6 := by omega
      calc ((6 * q + r - 1) * (6 * q + r) * (6 * q + r + 1)) % 6
          = (((6 * q + r - 1) * (6 * q + r)) % 6 * ((6 * q + r + 1) % 6)) % 6 := Int.mul_emod _ _ 6
        _ = ((((6 * q + r - 1) % 6 * ((6 * q + r) % 6)) % 6) * ((6 * q + r + 1) % 6)) % 6 := by
            rw [Int.mul_emod (6 * q + r - 1)]
        _ = ((((r - 1) % 6 * (r % 6)) % 6) * ((r + 1) % 6)) % 6 := by rw [h1, h2, h3]
        _ = (((r - 1) * r) % 6 * ((r + 1) % 6)) % 6 := by rw [← Int.mul_emod (r - 1)]
        _ = ((r - 1) * r * (r + 1)) % 6 := (Int.mul_emod _ _ 6).symm
    rw [hmod]
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hdecomp : x = 6 * (x / 6) + x % 6 := by omega
  have hres := hdiv (x % 6) (by omega) (by omega) (x / 6)
  rw [← hdecomp] at hres
  exact hres

private theorem hb_div2 (d1 d2 d3 a1 a2 : Nat) (hbal : a1 + a2 = d1 + d2 + d3) :
    ((a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2) % 2 = 0 := by
  have ha1 := int_sq_mod2 (a1 : Int)
  have ha2 := int_sq_mod2 (a2 : Int)
  have hd1 := int_sq_mod2 (d1 : Int)
  have hd2 := int_sq_mod2 (d2 : Int)
  have hd3 := int_sq_mod2 (d3 : Int)
  have hsum : (a1 : Int) + (a2 : Int) = (d1 : Int) + (d2 : Int) + (d3 : Int) := by omega
  omega

private theorem hb_div6 (d1 d2 d3 a1 a2 : Nat) (hbal : a1 + a2 = d1 + d2 + d3) :
    (((a1 : Int) ^ 3 + (a2 : Int) ^ 3 - (d1 : Int) ^ 3 - (d2 : Int) ^ 3 - (d3 : Int) ^ 3) -
      6 * ((a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2)) % 6 = 0 := by
  have ha1 := int_cube_mod6 (a1 : Int)
  have ha2 := int_cube_mod6 (a2 : Int)
  have hd1 := int_cube_mod6 (d1 : Int)
  have hd2 := int_cube_mod6 (d2 : Int)
  have hd3 := int_cube_mod6 (d3 : Int)
  have hsum : (a1 : Int) + (a2 : Int) = (d1 : Int) + (d2 : Int) + (d3 : Int) := by omega
  omega

private theorem projBinom_three (x : Int) :
    projBinom 3 x = x ^ 3 + 6 * x ^ 2 + 11 * x + 6 := by
  unfold projBinom
  unfold fallingProd; unfold fallingProd; unfold fallingProd; unfold fallingProd
  have h1 : x + ((3 : Nat) : Int) - ((2 : Nat) : Int) = x + 1 := by omega
  have h2 : x + ((3 : Nat) : Int) - ((1 : Nat) : Int) = x + 2 := by omega
  have h3 : x + ((3 : Nat) : Int) - ((0 : Nat) : Int) = x + 3 := by omega
  rw [h1, h2, h3, Int.mul_one]
  have hx2 : x ^ 2 = x * x := by rw [Int.pow_succ, Int.pow_one]
  have hx3 : x ^ 3 = x * x * x := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  rw [hx2, hx3]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul]
  have hc1 : x * (x * 3) = 3 * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm (x * x) 3]
  have hc2 : x * (2 * x) = 2 * (x * x) := by rw [← Int.mul_assoc, Int.mul_comm x 2, Int.mul_assoc]
  have hc3 : x * (2 * 3) = 6 * x := by rw [Int.mul_comm x (2 * 3)]; rfl
  have hc4 : x * (x * x) = x * x * x := (Int.mul_assoc x x x).symm
  have hc5 : x * 3 = 3 * x := Int.mul_comm x 3
  rw [hc1, hc2, hc3, hc4, hc5]
  omega

private theorem projBinom_three_shift (t c : Int) :
    projBinom 3 (t - c) =
      (t ^ 3 + 6 * t ^ 2 + 11 * t + 6)
      - 3 * c * t ^ 2 + (3 * c ^ 2 - 12 * c) * t
      - (c ^ 3 - 6 * c ^ 2 + 11 * c) := by
  rw [projBinom_three]
  have ht2 : t ^ 2 = t * t := by rw [Int.pow_succ, Int.pow_one]
  have ht3 : t ^ 3 = t * t * t := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have hc2 : c ^ 2 = c * c := by rw [Int.pow_succ, Int.pow_one]
  have hc3 : c ^ 3 = c * c * c := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have hsub : t - c = 1 * t + (-c) := by rw [Int.one_mul, Int.sub_eq_add_neg]
  have hs2 : (t - c) ^ 2 = t * t - 2 * c * t + c * c := by
    rw [hsub, int_sq_linear 1 (-c) t]
    rw [Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_neg, Int.neg_mul_neg, Int.neg_mul]
    omega
  have hs3 : (t - c) ^ 3 = t * t * t - 3 * c * (t * t) + 3 * (c * c) * t - c * c * c := by
    rw [hsub, int_cube_linear 1 (-c) t]
    rw [Int.one_mul, Int.one_mul, Int.one_mul, Int.mul_one, Int.mul_one,
        Int.neg_mul_neg, Int.mul_neg 3 c, Int.neg_mul (3 * c) (t * t),
        Int.neg_mul (3 * c) (-c), Int.mul_neg (3 * c) c, Int.neg_neg,
        Int.mul_assoc 3 c c, Int.mul_neg (c * c) c]
    omega
  rw [hs3, hs2, ht2, ht3, hc2, hc3]
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.sub_mul]
  have k1 : 6 * (2 * c * t) = 12 * c * t := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
  rw [k1]
  omega

private theorem part2_hilbert_burch (d1 d2 d3 a1 a2 : Nat) (hbal : a1 + a2 = d1 + d2 + d3) (t : Int) :
    hbHilb6 d1 d2 d3 a1 a2 t =
      6 * hbDeg d1 d2 d3 a1 a2 * t + 6 * (1 - hbGenus d1 d2 d3 a1 a2) := by
  unfold hbHilb6 hbDeg hbGenus
  have h2 := hb_div2 d1 d2 d3 a1 a2 hbal
  have h6 := hb_div6 d1 d2 d3 a1 a2 hbal
  let Q2 : Int := (a1 : Int) ^ 2 + (a2 : Int) ^ 2 - (d1 : Int) ^ 2 - (d2 : Int) ^ 2 - (d3 : Int) ^ 2
  let Q3 : Int := (a1 : Int) ^ 3 + (a2 : Int) ^ 3 - (d1 : Int) ^ 3 - (d2 : Int) ^ 3 - (d3 : Int) ^ 3
  have hdiv2 : 6 * (Q2 / 2) = 3 * Q2 := by omega
  have hdiv6 : 6 * (1 - (1 + (Q3 - 6 * Q2) / 6)) = -(Q3 - 6 * Q2) := by omega
  change projBinom 3 t - projBinom 3 (t - (d1 : Int)) - projBinom 3 (t - (d2 : Int)) -
      projBinom 3 (t - (d3 : Int)) + projBinom 3 (t - (a1 : Int)) + projBinom 3 (t - (a2 : Int)) =
    6 * (Q2 / 2) * t + 6 * (1 - (1 + (Q3 - 6 * Q2) / 6))
  rw [hdiv2, hdiv6]
  rw [projBinom_three t,
      projBinom_three_shift t (d1 : Int),
      projBinom_three_shift t (d2 : Int),
      projBinom_three_shift t (d3 : Int),
      projBinom_three_shift t (a1 : Int),
      projBinom_three_shift t (a2 : Int)]
  have hsum : (a1 : Int) + (a2 : Int) = (d1 : Int) + (d2 : Int) + (d3 : Int) := by omega
  have ht2_coeff :
      3 * (d1 : Int) * t ^ 2 + 3 * (d2 : Int) * t ^ 2 + 3 * (d3 : Int) * t ^ 2
      - 3 * (a1 : Int) * t ^ 2 - 3 * (a2 : Int) * t ^ 2 = 0 := by
    have : (3 * (d1 : Int) + 3 * (d2 : Int) + 3 * (d3 : Int) - 3 * (a1 : Int) - 3 * (a2 : Int)) * t ^ 2 = 0 := by
      have hc : 3 * (d1 : Int) + 3 * (d2 : Int) + 3 * (d3 : Int) - 3 * (a1 : Int) - 3 * (a2 : Int) = 0 := by omega
      rw [hc, Int.zero_mul]
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul] at this
    exact this
  have ht1_coeff :
      ((3 * (a1 : Int) ^ 2 - 12 * (a1 : Int)) * t + (3 * (a2 : Int) ^ 2 - 12 * (a2 : Int)) * t)
      - ((3 * (d1 : Int) ^ 2 - 12 * (d1 : Int)) * t + (3 * (d2 : Int) ^ 2 - 12 * (d2 : Int)) * t +
         (3 * (d3 : Int) ^ 2 - 12 * (d3 : Int)) * t) = 3 * Q2 * t := by
    have hcoeff :
        (3 * (a1 : Int) ^ 2 - 12 * (a1 : Int)) + (3 * (a2 : Int) ^ 2 - 12 * (a2 : Int))
        - (3 * (d1 : Int) ^ 2 - 12 * (d1 : Int)) - (3 * (d2 : Int) ^ 2 - 12 * (d2 : Int))
        - (3 * (d3 : Int) ^ 2 - 12 * (d3 : Int)) = 3 * Q2 := by
      omega
    have hmul := congrArg (fun x => x * t) hcoeff
    rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.add_mul] at hmul
    omega
  omega

-- ============================================================================
-- Section 3: Part 3 — Concrete 3x2 Hilbert-Burch Matrices in P^3
-- ============================================================================

section HBMatrixSection

variable {R : Type} [CommRing R]

private theorem r_neg_eq (a b : R) (h : a + b = 0) : -a = b := by
  calc -a = -a + 0 := (add_zero (-a)).symm
    _ = -a + (a + b) := by rw [h]
    _ = (-a + a) + b := (add_assoc (-a) a b).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add b

private theorem r_neg_zero : -(0 : R) = 0 :=
  r_neg_eq 0 0 (add_zero 0)

private theorem r_sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, r_neg_zero, add_zero]

private theorem r_neg_add (a b : R) : -(a + b) = -a + -b := by
  apply r_neg_eq
  calc (a + b) + (-a + -b)
      = (a + -a) + (b + -b) := by
          rw [add_assoc a b (-a + -b), ← add_assoc b (-a) (-b), add_comm b (-a),
              add_assoc (-a) b (-b), ← add_assoc a (-a)]
    _ = 0 + 0 := by rw [add_comm a (-a), neg_add_cancel, add_comm b (-b), neg_add_cancel]
    _ = 0 := add_zero 0

private theorem r_neg_neg (a : R) : -(-a) = a :=
  r_neg_eq (-a) a (neg_add_cancel a)

private theorem r_neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, r_neg_add, r_neg_neg, add_comm, ← sub_eq_add_neg]

private theorem homog_mul_sub {a b c d deg : Nat} {f g u v : (Fin 4 → R) → R}
    (hf : IsHomogDeg a f) (hg : IsHomogDeg b g)
    (hu : IsHomogDeg c u) (hv : IsHomogDeg d v)
    (h1 : a + b = deg) (h2 : c + d = deg) :
    IsHomogDeg deg (fun p => f p * g p - u p * v p) := by
  intro lam p
  dsimp only
  rw [hf lam p, hg lam p, hu lam p, hv lam p]
  have e1 : lam ^ a * f p * (lam ^ b * g p) = lam ^ deg * (f p * g p) := by
    rw [← h1, pow_add]
    calc lam ^ a * f p * (lam ^ b * g p)
        = lam ^ a * (f p * lam ^ b) * g p := by rw [← mul_assoc, mul_assoc (lam ^ a)]
      _ = lam ^ a * (lam ^ b * f p) * g p := by rw [mul_comm (f p) (lam ^ b)]
      _ = lam ^ a * lam ^ b * (f p * g p) := by rw [← mul_assoc (lam ^ a), mul_assoc (lam ^ a * lam ^ b)]
  have e2 : lam ^ c * u p * (lam ^ d * v p) = lam ^ deg * (u p * v p) := by
    rw [← h2, pow_add]
    calc lam ^ c * u p * (lam ^ d * v p)
        = lam ^ c * (u p * lam ^ d) * v p := by rw [← mul_assoc, mul_assoc (lam ^ c)]
      _ = lam ^ c * (lam ^ d * u p) * v p := by rw [mul_comm (u p) (lam ^ d)]
      _ = lam ^ c * lam ^ d * (u p * v p) := by rw [← mul_assoc (lam ^ c), mul_assoc (lam ^ c * lam ^ d)]
  rw [e1, e2, ← mul_sub]

private theorem homog_neg {deg : Nat} {f : (Fin 4 → R) → R} (hf : IsHomogDeg deg f) :
    IsHomogDeg deg (fun p => -(f p)) := by
  intro lam p
  dsimp only
  rw [hf lam p, mul_neg]

private theorem hb_column_syzygy_identity (a b c d e f : R) :
    a * (b * f - c * e) + b * -(a * f - c * d) + c * (a * e - b * d) = 0 := by
  rw [mul_sub, mul_neg, mul_sub, mul_sub]
  have h1 : b * (a * f) = a * (b * f) := by rw [← mul_assoc, mul_comm b a, mul_assoc]
  have h2 : c * (a * e) = a * (c * e) := by rw [← mul_assoc, mul_comm c a, mul_assoc]
  have h3 : c * (b * d) = b * (c * d) := by rw [← mul_assoc, mul_comm c b, mul_assoc]
  rw [h1, h2, h3, r_neg_sub]
  have hcancel : ∀ X Y Z : R, (X - Y) + (Z - X) + (Y - Z) = 0 := by
    intro X Y Z
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    calc (X + -Y) + (Z + -X) + (Y + -Z)
        = (X + -X) + (Y + -Y) + (Z + -Z) := by
            have hreg : ∀ u v w p q r : R, (u + v) + (w + p) + (q + r) = (u + p) + (q + v) + (w + r) := by
              intro u v w p q r
              calc (u + v) + (w + p) + (q + r)
                  = (u + (v + (w + p))) + (q + r) := by rw [add_assoc u v (w + p)]
                _ = (u + (p + (w + v))) + (q + r) := by
                      congr 2; rw [add_comm w p, ← add_assoc v p w, add_comm v p, add_assoc p v w, add_comm v w]
                _ = ((u + p) + (w + v)) + (q + r) := by rw [← add_assoc u p (w + v)]
                _ = (u + p) + ((w + v) + (q + r)) := add_assoc (u + p) (w + v) (q + r)
                _ = (u + p) + ((q + v) + (w + r)) := by
                      congr 1
                      calc (w + v) + (q + r) = w + (v + (q + r)) := add_assoc w v (q + r)
                        _ = w + ((q + v) + r) := by
                              congr 1; rw [← add_assoc v q r, add_comm v q]
                        _ = (q + v) + (w + r) := by
                              rw [← add_assoc w (q + v) r, add_comm w (q + v), add_assoc (q + v) w r]
                _ = (u + p) + (q + v) + (w + r) := (add_assoc (u + p) (q + v) (w + r)).symm
            exact hreg X (-Y) Z (-X) Y (-Z)
      _ = 0 + 0 + 0 := by
            rw [add_comm X (-X), neg_add_cancel, add_comm Y (-Y), neg_add_cancel,
                add_comm Z (-Z), neg_add_cancel]
      _ = 0 := by rw [add_zero, add_zero]
  exact hcancel (a * (b * f)) (a * (c * e)) (b * (c * d))

private theorem part3a_hb_minors (d1 d2 d3 a1 a2 : Nat)
    (M : Fin 3 → Fin 2 → (Fin 4 → R) → R)
    (hM : IsHBMatrix d1 d2 d3 a1 a2 M) :
    IsHomogDeg d1 (hbMinor1 M) ∧
    IsHomogDeg d2 (hbMinor2 M) ∧
    IsHomogDeg d3 (hbMinor3 M) ∧
    (∀ p : Fin 4 → R,
      M ⟨0, by omega⟩ ⟨0, by omega⟩ p * hbMinor1 M p +
      M ⟨1, by omega⟩ ⟨0, by omega⟩ p * hbMinor2 M p +
      M ⟨2, by omega⟩ ⟨0, by omega⟩ p * hbMinor3 M p = 0) ∧
    (∀ p : Fin 4 → R,
      M ⟨0, by omega⟩ ⟨1, by omega⟩ p * hbMinor1 M p +
      M ⟨1, by omega⟩ ⟨1, by omega⟩ p * hbMinor2 M p +
      M ⟨2, by omega⟩ ⟨1, by omega⟩ p * hbMinor3 M p = 0) := by
  rcases hM with ⟨h11, h21, h31, h12, h22, h32, hbal, hm00, hm10, hm20, hm01, hm11, hm21⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact homog_mul_sub hm10 hm21 hm20 hm11 (by omega) (by omega)
  · exact homog_neg (homog_mul_sub hm00 hm21 hm20 hm01 (by omega) (by omega))
  · exact homog_mul_sub hm00 hm11 hm10 hm01 (by omega) (by omega)
  · intro p
    exact hb_column_syzygy_identity
      (M ⟨0, by omega⟩ ⟨0, by omega⟩ p)
      (M ⟨1, by omega⟩ ⟨0, by omega⟩ p)
      (M ⟨2, by omega⟩ ⟨0, by omega⟩ p)
      (M ⟨0, by omega⟩ ⟨1, by omega⟩ p)
      (M ⟨1, by omega⟩ ⟨1, by omega⟩ p)
      (M ⟨2, by omega⟩ ⟨1, by omega⟩ p)
  · intro p
    unfold hbMinor1 hbMinor2 hbMinor3
    let a := M ⟨0, by omega⟩ ⟨0, by omega⟩ p
    let b := M ⟨1, by omega⟩ ⟨0, by omega⟩ p
    let c := M ⟨2, by omega⟩ ⟨0, by omega⟩ p
    let d := M ⟨0, by omega⟩ ⟨1, by omega⟩ p
    let e := M ⟨1, by omega⟩ ⟨1, by omega⟩ p
    let f := M ⟨2, by omega⟩ ⟨1, by omega⟩ p
    have hneg := hb_column_syzygy_identity d e f a b c
    have h1 : b * f - c * e = -(e * c - f * b) := by
      rw [r_neg_sub, mul_comm b f, mul_comm c e]
    have h2 : e * -(a * f - c * d) = -(e * -(d * c - f * a)) := by
      have h2' : -(a * f - c * d) = -(-(d * c - f * a)) := by
        rw [r_neg_sub (d * c) (f * a), mul_comm a f, mul_comm c d]
      rw [h2', mul_neg]
    have h3 : a * e - b * d = -(d * b - e * a) := by
      rw [r_neg_sub, mul_comm a e, mul_comm b d]
    change d * (b * f - c * e) + e * -(a * f - c * d) + f * (a * e - b * d) = 0
    rw [h1, h2, h3, mul_neg d, mul_neg f]
    rw [← r_neg_add, ← r_neg_add, hneg, r_neg_zero]

private theorem homog_coord (i : Fin 4) :
    IsHomogDeg 1 (fun p : Fin 4 → R => p i) := by
  intro lam p; dsimp only; rw [pow_one]

private theorem homog_coord_pow (i : Fin 4) (k : Nat) :
    IsHomogDeg k (fun p : Fin 4 → R => p i ^ k) := by
  intro lam p
  dsimp only
  induction k with
  | zero => rw [pow_zero, pow_zero, pow_zero, mul_one]
  | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      calc lam ^ k * p i ^ k * (lam * p i)
          = lam ^ k * (p i ^ k * lam) * p i := by rw [← mul_assoc, mul_assoc (lam ^ k)]
        _ = lam ^ k * (lam * p i ^ k) * p i := by rw [mul_comm (p i ^ k) lam]
        _ = lam ^ k * lam * (p i ^ k * p i) := by rw [← mul_assoc (lam ^ k), mul_assoc (lam ^ k * lam)]

private def witnessPt (R : Type) [CommRing R] (i : Fin 4) : R :=
  if i.val = 1 ∨ i.val = 3 then 1 else 0

private theorem part3b_twisted_cubic (h10 : (1 : R) ≠ 0) :
    IsHBMatrix 2 2 2 3 3 (twistedCubicMat R) ∧
    (∃ p : Fin 4 → R, hbMinor1 (twistedCubicMat R) p ≠ 0) ∧
    hbDeg 2 2 2 3 3 = 3 ∧ hbGenus 2 2 2 3 3 = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      homog_coord ⟨0, by omega⟩, homog_coord ⟨1, by omega⟩, homog_coord ⟨2, by omega⟩,
      homog_coord ⟨1, by omega⟩, homog_coord ⟨2, by omega⟩, homog_coord ⟨3, by omega⟩⟩
  · refine ⟨witnessPt R, ?_⟩
    unfold hbMinor1 twistedCubicMat witnessPt
    dsimp only
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_neg (by omega), mul_one, mul_zero, r_sub_zero]
    exact h10

private theorem part3c_quartic66 (h10 : (1 : R) ≠ 0) :
    IsHBMatrix 4 4 4 6 6 (quarticMat66 R) ∧
    (∃ p : Fin 4 → R, hbMinor1 (quarticMat66 R) p ≠ 0) ∧
    hbDeg 4 4 4 6 6 = 12 ∧ hbGenus 4 4 4 6 6 = 17 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      homog_coord_pow ⟨0, by omega⟩ 2, homog_coord_pow ⟨1, by omega⟩ 2, homog_coord_pow ⟨2, by omega⟩ 2,
      homog_coord_pow ⟨1, by omega⟩ 2, homog_coord_pow ⟨2, by omega⟩ 2, homog_coord_pow ⟨3, by omega⟩ 2⟩
  · refine ⟨witnessPt R, ?_⟩
    unfold hbMinor1 quarticMat66 witnessPt
    dsimp only
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_neg (by omega),
        pow_succ, pow_one, mul_one, mul_one, pow_succ, pow_one, mul_zero, mul_zero, r_sub_zero]
    exact h10

private theorem part3c_quartic57 (h10 : (1 : R) ≠ 0) :
    IsHBMatrix 4 4 4 5 7 (quarticMat57 R) ∧
    (∃ p : Fin 4 → R, hbMinor1 (quarticMat57 R) p ≠ 0) ∧
    hbDeg 4 4 4 5 7 = 13 ∧ hbGenus 4 4 4 5 7 = 21 := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      homog_coord ⟨0, by omega⟩, homog_coord ⟨1, by omega⟩, homog_coord ⟨2, by omega⟩,
      homog_coord_pow ⟨1, by omega⟩ 3, homog_coord_pow ⟨2, by omega⟩ 3, homog_coord_pow ⟨3, by omega⟩ 3⟩
  · refine ⟨witnessPt R, ?_⟩
    unfold hbMinor1 quarticMat57 witnessPt
    dsimp only
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), if_neg (by omega),
        pow_succ, pow_succ, pow_one, mul_one, mul_one, mul_one,
        pow_succ, pow_succ, pow_one, mul_zero, mul_zero, r_sub_zero]
    exact h10

end HBMatrixSection

-- ============================================================================
-- Section 4: Part 4 — Negative Answer & Infinite d >= 4 Separation Family
-- ============================================================================

private theorem part4_negative_and_family :
    (¬ ∃ f : Nat → Nat → Nat → Int,
        ∀ d1 d2 d3 a1 a2 : Nat,
          d1 < a1 → d2 < a1 → d3 < a1 → d1 < a2 → d2 < a2 → d3 < a2 →
          a1 + a2 = d1 + d2 + d3 → f d1 d2 d3 = hbGenus d1 d2 d3 a1 a2) ∧
    (∀ d : Nat, 4 ≤ d →
        hbDeg d d d (d + 1) (2 * d - 1) - hbDeg d d d (d + 2) (2 * d - 2) = (d : Int) - 3 ∧
        2 * (hbGenus d d d (d + 1) (2 * d - 1) - hbGenus d d d (d + 2) (2 * d - 2)) =
          (3 * (d : Int) - 4) * ((d : Int) - 3)) := by
  constructor
  · rintro ⟨f, hf⟩
    have h1 := hf 4 4 4 6 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2 := hf 4 4 4 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hg1 : hbGenus 4 4 4 6 6 = 17 := rfl
    have hg2 : hbGenus 4 4 4 5 7 = 21 := rfl
    rw [hg1] at h1
    rw [hg2] at h2
    omega
  · intro d hd
    have hbal1 : (d + 1) + (2 * d - 1) = d + d + d := by omega
    have hbal2 : (d + 2) + (2 * d - 2) = d + d + d := by omega
    have h2_1 := hb_div2 d d d (d + 1) (2 * d - 1) hbal1
    have h2_2 := hb_div2 d d d (d + 2) (2 * d - 2) hbal2
    have h6_1 := hb_div6 d d d (d + 1) (2 * d - 1) hbal1
    have h6_2 := hb_div6 d d d (d + 2) (2 * d - 2) hbal2
    have hc1 : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
    have hc2 : ((2 * d - 1 : Nat) : Int) = 2 * (d : Int) - 1 := by omega
    have hc3 : ((d + 2 : Nat) : Int) = (d : Int) + 2 := by omega
    have hc4 : ((2 * d - 2 : Nat) : Int) = 2 * (d : Int) - 2 := by omega
    let x : Int := (d : Int)
    have s1 : (x + 1) ^ 2 = x * x + 2 * x + 1 := by
      have h := int_sq_linear 1 1 x
      rw [Int.one_mul] at h; rw [h]; omega
    have s2 : (2 * x - 1) ^ 2 = 4 * (x * x) - 4 * x + 1 := by
      have h := int_sq_linear 2 (-1) x
      have hsub : 2 * x - 1 = 2 * x + (-1) := Int.sub_eq_add_neg
      rw [hsub, h]; omega
    have s3 : (x + 2) ^ 2 = x * x + 4 * x + 4 := by
      have h := int_sq_linear 1 2 x
      rw [Int.one_mul] at h; rw [h]; omega
    have s4 : (2 * x - 2) ^ 2 = 4 * (x * x) - 8 * x + 4 := by
      have h := int_sq_linear 2 (-2) x
      have hsub : 2 * x - 2 = 2 * x + (-2) := Int.sub_eq_add_neg
      rw [hsub, h]; omega
    have hsq_diff :
        ((x + 1) ^ 2 + (2 * x - 1) ^ 2 - x ^ 2 - x ^ 2 - x ^ 2) -
        ((x + 2) ^ 2 + (2 * x - 2) ^ 2 - x ^ 2 - x ^ 2 - x ^ 2) = 2 * (x - 3) := by
      rw [s1, s2, s3, s4]; omega
    have c1 : (x + 1) ^ 3 = x * x * x + 3 * (x * x) + 3 * x + 1 := by
      have h := int_cube_linear 1 1 x
      rw [Int.one_mul] at h; rw [h]; omega
    have c2 : (2 * x - 1) ^ 3 = 8 * (x * x * x) - 12 * (x * x) + 6 * x - 1 := by
      have h := int_cube_linear 2 (-1) x
      have hsub : 2 * x - 1 = 2 * x + (-1) := Int.sub_eq_add_neg
      rw [hsub, h]; omega
    have c3 : (x + 2) ^ 3 = x * x * x + 6 * (x * x) + 12 * x + 8 := by
      have h := int_cube_linear 1 2 x
      rw [Int.one_mul] at h; rw [h]; omega
    have c4 : (2 * x - 2) ^ 3 = 8 * (x * x * x) - 24 * (x * x) + 24 * x - 8 := by
      have h := int_cube_linear 2 (-2) x
      have hsub : 2 * x - 2 = 2 * x + (-2) := Int.sub_eq_add_neg
      rw [hsub, h]; omega
    have hcube_diff :
        ((x + 1) ^ 3 + (2 * x - 1) ^ 3 - x ^ 3 - x ^ 3 - x ^ 3) -
        ((x + 2) ^ 3 + (2 * x - 2) ^ 3 - x ^ 3 - x ^ 3 - x ^ 3) =
        9 * (x * x) - 27 * x := by
      rw [c1, c2, c3, c4]; omega
    rw [hc1, hc2] at h2_1 h6_1
    rw [hc3, hc4] at h2_2 h6_2
    dsimp only [x] at hsq_diff hcube_diff
    constructor
    · unfold hbDeg
      rw [hc1, hc2, hc3, hc4]
      omega
    · unfold hbGenus
      rw [hc1, hc2, hc3, hc4]
      have hrhs : (3 * (d : Int) - 4) * ((d : Int) - 3) = 3 * ((d : Int) * (d : Int)) - 13 * (d : Int) + 12 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h1 : 3 * (d : Int) * (d : Int) = 3 * ((d : Int) * (d : Int)) := Int.mul_assoc 3 (d : Int) (d : Int)
        have h2 : 3 * (d : Int) * 3 = 9 * (d : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (d : Int) 3, ← Int.mul_assoc]; rfl
        rw [h1, h2]; omega
      rw [hrhs]
      omega

-- ============================================================================
-- Section 5: Final Assembly
-- ============================================================================

private theorem main_proof :
    (∀ (N : Nat) (ds : List Nat), 2 ≤ N → ds.length = N - 1 →
      (∀ t : Int,
        2 * iterDiff ds (projBinom N) t =
          (natFact N : Int) *
            (2 * (listProd ds : Int) * t -
              (listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) ∧
      2 * ((natFact N : Int) - iterDiff ds (projBinom N) 0) - 2 * (natFact N : Int) =
        (natFact N : Int) * ((listProd ds : Int) * ((listSum ds : Int) - (N : Int) - 1))) ∧
    (∀ (d1 d2 d3 a1 a2 : Nat), a1 + a2 = d1 + d2 + d3 →
      ∀ t : Int,
        hbHilb6 d1 d2 d3 a1 a2 t =
          6 * hbDeg d1 d2 d3 a1 a2 * t + 6 * (1 - hbGenus d1 d2 d3 a1 a2)) ∧
    (∀ (R : Type) [CommRing R], (1 : R) ≠ 0 →
      (∀ (d1 d2 d3 a1 a2 : Nat) (M : Fin 3 → Fin 2 → (Fin 4 → R) → R),
        IsHBMatrix d1 d2 d3 a1 a2 M →
        IsHomogDeg d1 (hbMinor1 M) ∧
        IsHomogDeg d2 (hbMinor2 M) ∧
        IsHomogDeg d3 (hbMinor3 M) ∧
        (∀ p : Fin 4 → R,
          M ⟨0, by omega⟩ ⟨0, by omega⟩ p * hbMinor1 M p +
          M ⟨1, by omega⟩ ⟨0, by omega⟩ p * hbMinor2 M p +
          M ⟨2, by omega⟩ ⟨0, by omega⟩ p * hbMinor3 M p = 0) ∧
        (∀ p : Fin 4 → R,
          M ⟨0, by omega⟩ ⟨1, by omega⟩ p * hbMinor1 M p +
          M ⟨1, by omega⟩ ⟨1, by omega⟩ p * hbMinor2 M p +
          M ⟨2, by omega⟩ ⟨1, by omega⟩ p * hbMinor3 M p = 0)) ∧
      (IsHBMatrix 2 2 2 3 3 (twistedCubicMat R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (twistedCubicMat R) p ≠ 0) ∧
       hbDeg 2 2 2 3 3 = 3 ∧ hbGenus 2 2 2 3 3 = 0) ∧
      (IsHBMatrix 4 4 4 6 6 (quarticMat66 R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (quarticMat66 R) p ≠ 0) ∧
       hbDeg 4 4 4 6 6 = 12 ∧ hbGenus 4 4 4 6 6 = 17) ∧
      (IsHBMatrix 4 4 4 5 7 (quarticMat57 R) ∧
       (∃ p : Fin 4 → R, hbMinor1 (quarticMat57 R) p ≠ 0) ∧
       hbDeg 4 4 4 5 7 = 13 ∧ hbGenus 4 4 4 5 7 = 21)) ∧
    ((¬ ∃ f : Nat → Nat → Nat → Int,
        ∀ d1 d2 d3 a1 a2 : Nat,
          d1 < a1 → d2 < a1 → d3 < a1 → d1 < a2 → d2 < a2 → d3 < a2 →
          a1 + a2 = d1 + d2 + d3 → f d1 d2 d3 = hbGenus d1 d2 d3 a1 a2) ∧
     (∀ d : Nat, 4 ≤ d →
        hbDeg d d d (d + 1) (2 * d - 1) - hbDeg d d d (d + 2) (2 * d - 2) = (d : Int) - 3 ∧
        2 * (hbGenus d d d (d + 1) (2 * d - 1) - hbGenus d d d (d + 2) (2 * d - 2)) =
          (3 * (d : Int) - 4) * ((d : Int) - 3))) := by
  refine ⟨part1_complete_intersection, part2_hilbert_burch, ?_, part4_negative_and_family⟩
  intro R _ h10
  exact ⟨part3a_hb_minors, part3b_twisted_cubic h10, part3c_quartic66 h10, part3c_quartic57 h10⟩

end OMA.P_mo_114483

theorem OMA.solution : type_of% @OMA.S_mo_114483.main :=
  OMA.P_mo_114483.main_proof
