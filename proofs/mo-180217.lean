import OMAStatements.S_mo_180217

open OMA.S_mo_180217

namespace OMA.P_mo_180217

-- ============================================================================
-- Section 1: Part 1 — Embedding-Dependence via Falling Factorial Curves
-- ============================================================================

private theorem part1_poly_iso (R : Type) [CommRing R] (d : Nat) :
    (∀ t : R, fallingCurve d (fallingEmbed d t)) ∧
    (∀ t : R, (fallingEmbed d t).1 = t) ∧
    (∀ p : R × R, fallingCurve d p → fallingEmbed d p.1 = p) := by
  refine ⟨fun t => rfl, fun t => rfl, ?_⟩
  intro p hp
  rcases p with ⟨x, y⟩
  unfold fallingCurve at hp
  dsimp only at hp
  unfold fallingEmbed
  rw [hp]

private theorem fallingPoly_int_eq_zero_iff (d : Nat) (x : Int) :
    fallingPoly d x = 0 ↔ ∃ k : Nat, k < d ∧ x = (k : Int) := by
  induction d with
  | zero =>
      unfold fallingPoly
      constructor
      · intro h; omega
      · rintro ⟨k, hk, _⟩; omega
  | succ d ih =>
      unfold fallingPoly
      rw [Int.mul_eq_zero, ih]
      constructor
      · rintro (⟨k, hk, hx⟩ | hsub)
        · exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
        · refine ⟨d, Nat.lt_succ_self d, ?_⟩
          have hsub' : x - (d : Int) = 0 := hsub
          omega
      · rintro ⟨k, hk, hx⟩
        by_cases hkd : k < d
        · exact Or.inl ⟨k, hkd, hx⟩
        · right
          have hkeq : k = d := by omega
          rw [hx, hkeq]
          exact Int.sub_self (d : Int)

private theorem part1_int_roots (d : Nat) (p : Int × Int) :
    (fallingCurve d p ∧ p.2 = 0) ↔ ∃ k : Nat, k < d ∧ p = ((k : Int), 0) := by
  rcases p with ⟨x, y⟩
  unfold fallingCurve
  dsimp only
  constructor
  · rintro ⟨h1, rfl⟩
    have h0 : fallingPoly d x = 0 := h1.symm
    rcases (fallingPoly_int_eq_zero_iff d x).mp h0 with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, heq⟩
    injection heq with hx hy
    subst hx; subst hy
    refine ⟨?_, rfl⟩
    exact ((fallingPoly_int_eq_zero_iff d (k : Int)).mpr ⟨k, hk, rfl⟩).symm

-- ============================================================================
-- Section 2: Part 2 — Non-Degeneracy & Sharp Minimal-Degree Hyperplane
-- ============================================================================

private theorem map_val_finRange : ∀ n : Nat, (List.finRange n).map Fin.val = List.range n
  | 0 => rfl
  | n + 1 => by
      rw [List.finRange_succ, List.map_cons, List.map_map, List.range_succ_eq_map]
      congr 1
      have hcomp : Fin.val ∘ Fin.succ = (Nat.succ ∘ Fin.val : Fin n → Nat) := rfl
      rw [hcomp, ← List.map_map, map_val_finRange n]

private theorem int_natAbs_pow (t : Int) : ∀ k : Nat, (t ^ k).natAbs = t.natAbs ^ k
  | 0 => by simp only [pow_zero, Nat.pow_zero]; rfl
  | k + 1 => by
      rw [pow_succ, Nat.pow_succ, Int.natAbs_mul, int_natAbs_pow t k]

private theorem nat_pow_le_pow_of_pos (B : Nat) (hB : 1 ≤ B) {i m : Nat} (him : i ≤ m) :
    B ^ i ≤ B ^ m := by
  induction him with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      calc B ^ i ≤ B ^ k := ih
        _ = B ^ k * 1 := (Nat.mul_one _).symm
        _ ≤ B ^ k * B := Nat.mul_le_mul_left (B ^ k) hB
        _ = B ^ (k + 1) := (Nat.pow_succ B k).symm

private theorem poly_tail_bound (f : Nat → Int) (m : Nat) (hm : 1 ≤ m) (t : Nat) (ht : 1 ≤ t) :
    ∀ k : Nat, k ≤ m →
      ((List.range k).foldl (fun acc i => acc + f i * (t : Int) ^ i) 0).natAbs ≤
      ((List.range k).foldl (fun acc i => acc + (f i).natAbs) 0) * t ^ (m - 1) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Int.natAbs_zero, Nat.zero_mul, Nat.le_refl]
  | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      have htri := Int.natAbs_add_le
        ((List.range j).foldl (fun acc i => acc + f i * (t : Int) ^ i) 0)
        (f j * (t : Int) ^ j)
      have hterm : (f j * (t : Int) ^ j).natAbs ≤ (f j).natAbs * t ^ (m - 1) := by
        rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left (f j).natAbs (nat_pow_le_pow_of_pos t ht (by omega))
      have hprev := ih (by omega)
      calc _ ≤ ((List.range j).foldl (fun acc i => acc + f i * (t : Int) ^ i) 0).natAbs +
               (f j * (t : Int) ^ j).natAbs := htri
        _ ≤ ((List.range j).foldl (fun acc i => acc + (f i).natAbs) 0) * t ^ (m - 1) +
            (f j).natAbs * t ^ (m - 1) := Nat.add_le_add hprev hterm
        _ = ((List.range j).foldl (fun acc i => acc + (f i).natAbs) 0 + (f j).natAbs) * t ^ (m - 1) :=
            (Nat.add_mul _ _ _).symm

private theorem poly_vanish_all_zero (f : Nat → Int) :
    ∀ m : Nat,
      (∀ t : Int, (List.range m).foldl (fun acc i => acc + f i * t ^ i) 0 = 0) →
      ∀ i < m, f i = 0 := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ k ih =>
      intro hvan
      have htop : f k = 0 := by
        cases k with
        | zero =>
            have h0 : 0 + f 0 * (1 : Int) ^ 0 = 0 := hvan 1
            rw [Int.zero_add, pow_zero, Int.mul_one] at h0
            exact h0
        | succ k' =>
            let B := (List.range (k' + 1)).foldl (fun acc i => acc + (f i).natAbs) 0
            let t : Nat := B + 1
            have ht_ge : 1 ≤ t := by dsimp only [t]; omega
            have heval := hvan (t : Int)
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at heval
            have hneg : f (k' + 1) * (t : Int) ^ (k' + 1) =
                -((List.range (k' + 1)).foldl (fun acc i => acc + f i * (t : Int) ^ i) 0) := by
              omega
            have habs_eq : (f (k' + 1)).natAbs * t ^ (k' + 1) =
                ((List.range (k' + 1)).foldl (fun acc i => acc + f i * (t : Int) ^ i) 0).natAbs := by
              have h1 := congrArg Int.natAbs hneg
              rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast, Int.natAbs_neg] at h1
              exact h1
            have hbound := poly_tail_bound f (k' + 1) (by omega) t ht_ge (k' + 1) (Nat.le_refl _)
            rw [← habs_eq] at hbound
            have hpow_pos : 1 ≤ t ^ k' := by
              have h1 : 1 ^ k' ≤ t ^ k' := Nat.pow_le_pow_left ht_ge k'
              rw [Nat.one_pow] at h1
              exact h1
            have hlt : B * t ^ k' < t ^ (k' + 1) := by
              have h1 : t ^ (k' + 1) = t ^ k' * t := Nat.pow_succ t k'
              have h2 : t ^ k' * t = B * t ^ k' + t ^ k' := by
                dsimp only [t]
                rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (t ^ k') B]
              omega
            have hfk_zero : (f (k' + 1)).natAbs = 0 := by
              by_cases hnz : (f (k' + 1)).natAbs = 0
              · exact hnz
              · have hge1 : 1 ≤ (f (k' + 1)).natAbs := by omega
                have hge_pow : t ^ (k' + 1) ≤ (f (k' + 1)).natAbs * t ^ (k' + 1) := by
                  calc t ^ (k' + 1) = 1 * t ^ (k' + 1) := (Nat.one_mul _).symm
                    _ ≤ (f (k' + 1)).natAbs * t ^ (k' + 1) := Nat.mul_le_mul_right _ hge1
                have hB_def : (List.range (k' + 1)).foldl (fun acc i => acc + (f i).natAbs) 0 = B := rfl
                rw [hB_def] at hbound
                have hsub : k' + 1 - 1 = k' := by omega
                rw [hsub] at hbound
                omega
            exact Int.natAbs_eq_zero.mp hfk_zero
      have hvan_prev : ∀ t : Int, (List.range k).foldl (fun acc i => acc + f i * t ^ i) 0 = 0 := by
        intro t
        have he := hvan t
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, htop,
            Int.zero_mul, Int.add_zero] at he
        exact he
      intro i hi
      by_cases hik : i < k
      · exact ih hvan_prev i hik
      · have hieq : i = k := by omega
        subst hieq
        exact htop

private theorem affineLinearEval_ratNormal_eq_range (n : Nat) (c0 : Int) (c : Fin n → Int) (t : Int) :
    affineLinearEval n c0 c (ratNormalEmbed n t) =
    (List.range (n + 1)).foldl
      (fun acc i => acc + (if i = 0 then c0 else if h2 : i - 1 < n then c ⟨i - 1, h2⟩ else 0) * t ^ i)
      0 := by
  unfold affineLinearEval ratNormalEmbed
  rw [List.range_succ_eq_map, List.foldl_cons, Int.zero_add, pow_zero, Int.mul_one]
  simp only [↓reduceIte]
  rw [List.foldl_map]
  rw [← map_val_finRange n, List.foldl_map]
  have hgen : ∀ (l : List (Fin n)) (acc : Int),
      l.foldl (fun a i => a + c i * t ^ (i.1 + 1)) acc =
      l.foldl (fun a i => a + (if i.1 + 1 = 0 then c0 else if h2 : i.1 + 1 - 1 < n then c ⟨i.1 + 1 - 1, h2⟩ else 0) * t ^ (i.1 + 1)) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons]
        have hne : x.1 + 1 ≠ 0 := Nat.succ_ne_zero x.1
        have hlt : x.1 + 1 - 1 < n := by omega
        rw [if_neg hne, dif_pos hlt]
        have hfin : (⟨x.1 + 1 - 1, hlt⟩ : Fin n) = x := Fin.ext (Nat.add_sub_cancel x.1 1)
        rw [hfin]
        exact ih _
  exact hgen (List.finRange n) c0

private theorem part2_nondegenerate (n : Nat) :
    IsAffineNonDegenerate n (fun p : Fin n → Int => ∃ t : Int, ratNormalEmbed n t = p) := by
  intro c0 c hvan
  let f : Nat → Int := fun i =>
    if i = 0 then c0 else if h2 : i - 1 < n then c ⟨i - 1, h2⟩ else 0
  have hf_van : ∀ t : Int, (List.range (n + 1)).foldl (fun acc i => acc + f i * t ^ i) 0 = 0 := by
    intro t
    have h1 := hvan (ratNormalEmbed n t) ⟨t, rfl⟩
    rw [affineLinearEval_ratNormal_eq_range] at h1
    exact h1
  have hall := poly_vanish_all_zero f (n + 1) hf_van
  constructor
  · have h0 := hall 0 (Nat.zero_lt_succ n)
    dsimp only [f] at h0
    simp only [↓reduceIte] at h0
    exact h0
  · intro i
    have hi := hall (i.1 + 1) (Nat.add_lt_add_right i.2 1)
    dsimp only [f] at hi
    have hne : i.1 + 1 ≠ 0 := Nat.succ_ne_zero i.1
    have hlt : i.1 + 1 - 1 < n := by omega
    rw [if_neg hne, dif_pos hlt] at hi
    have hfin : (⟨i.1 + 1 - 1, hlt⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.1 1)
    rw [hfin] at hi
    exact hi

/-- Coefficient list of fallingPoly d, length d + 1. -/
private def fallCoeffs : Nat → List Int
  | 0 => [1]
  | d + 1 =>
      let prev := fallCoeffs d
      List.zipWith (· + ·) (0 :: prev) (prev.map (fun a => -(d : Int) * a) ++ [0])

private def getCoeff : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: rest, k + 1 => getCoeff rest k

private theorem fallCoeffs_length : ∀ d : Nat, (fallCoeffs d).length = d + 1
  | 0 => rfl
  | d + 1 => by
      unfold fallCoeffs
      simp only [List.length_zipWith, List.length_cons, List.length_append, List.length_map,
                 List.length_nil, fallCoeffs_length d, Nat.min_self]

private theorem getCoeff_zipWith_add (l1 l2 : List Int) (hlen : l1.length = l2.length) :
    ∀ k : Nat, getCoeff (List.zipWith (· + ·) l1 l2) k = getCoeff l1 k + getCoeff l2 k := by
  induction l1 generalizing l2 with
  | nil =>
      cases l2 with
      | nil => intro k; simp only [List.zipWith_nil_left, getCoeff, Int.add_zero]
      | cons _ _ => simp only [List.length_nil, List.length_cons] at hlen; omega
  | cons a1 t1 ih =>
      cases l2 with
      | nil => simp only [List.length_nil, List.length_cons] at hlen; omega
      | cons a2 t2 =>
          intro k
          simp only [List.length_cons] at hlen
          cases k with
          | zero => rfl
          | succ k' => exact ih t2 (by omega) k'

private theorem getCoeff_append_zero (l : List Int) :
    ∀ k : Nat, getCoeff (l ++ [0]) k = getCoeff l k := by
  induction l with
  | nil =>
      intro k
      cases k with
      | zero => rfl
      | succ k' => rfl
  | cons a t ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

private theorem getCoeff_map_mul (c : Int) (l : List Int) :
    ∀ k : Nat, getCoeff (l.map (fun a => c * a)) k = c * getCoeff l k := by
  induction l with
  | nil => intro k; simp only [List.map_nil, getCoeff, Int.mul_zero]
  | cons a t ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k' => exact ih k'

private theorem getCoeff_of_ge (l : List Int) :
    ∀ k : Nat, l.length ≤ k → getCoeff l k = 0 := by
  induction l with
  | nil => intro k _; cases k <;> rfl
  | cons a t ih =>
      intro k hk
      cases k with
      | zero => simp only [List.length_cons] at hk; omega
      | succ k' => exact ih k' (by simp only [List.length_cons] at hk; omega)

private theorem fallCoeffs_lead : ∀ d : Nat, getCoeff (fallCoeffs d) d = 1
  | 0 => rfl
  | d + 1 => by
      unfold fallCoeffs
      have hlen : (0 :: fallCoeffs d).length =
          ((fallCoeffs d).map (fun a => -(d : Int) * a) ++ [0]).length := by
        simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
      rw [getCoeff_zipWith_add _ _ hlen (d + 1)]
      have h1 : getCoeff (0 :: fallCoeffs d) (d + 1) = getCoeff (fallCoeffs d) d := rfl
      rw [h1, getCoeff_append_zero, getCoeff_map_mul, fallCoeffs_lead d]
      have h2 : getCoeff (fallCoeffs d) (d + 1) = 0 :=
        getCoeff_of_ge (fallCoeffs d) (d + 1) (by rw [fallCoeffs_length d])
      rw [h2, Int.mul_zero, Int.add_zero]

private theorem eval_range_add (m : Nat) (F G : Nat → Int) :
    (List.range m).foldl (fun acc i => acc + (F i + G i)) 0 =
    (List.range m).foldl (fun acc i => acc + F i) 0 +
    (List.range m).foldl (fun acc i => acc + G i) 0 := by
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil, Int.add_zero]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      omega

private theorem eval_range_mul_left (m : Nat) (c : Int) (F : Nat → Int) :
    (List.range m).foldl (fun acc i => acc + c * F i) 0 =
    c * (List.range m).foldl (fun acc i => acc + F i) 0 := by
  induction m with
  | zero => simp only [List.range_zero, List.foldl_nil, Int.mul_zero]
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Int.mul_add]

private theorem fallCoeffs_eval (d : Nat) (t : Int) :
    (List.range (d + 1)).foldl (fun acc i => acc + getCoeff (fallCoeffs d) i * t ^ i) 0 =
    fallingPoly d t := by
  induction d with
  | zero =>
      change 0 + getCoeff [1] 0 * t ^ 0 = 1
      rw [Int.zero_add, pow_zero, Int.mul_one]
      rfl
  | succ k ih =>
      unfold fallCoeffs fallingPoly
      have hlen : (0 :: fallCoeffs k).length =
          ((fallCoeffs k).map (fun a => -(k : Int) * a) ++ [0]).length := by
        simp only [List.length_cons, List.length_append, List.length_map, List.length_nil]
      have hsplit : (List.range (k + 2)).foldl
          (fun acc i => acc + getCoeff (List.zipWith (· + ·) (0 :: fallCoeffs k)
            ((fallCoeffs k).map (fun a => -(k : Int) * a) ++ [0])) i * t ^ i) 0 =
          (List.range (k + 2)).foldl
            (fun acc i => acc + (getCoeff (0 :: fallCoeffs k) i * t ^ i +
              (-(k : Int)) * (getCoeff (fallCoeffs k) i * t ^ i))) 0 := by
        have hgen : ∀ (l : List Nat) (acc : Int),
            l.foldl (fun a i => a + getCoeff (List.zipWith (· + ·) (0 :: fallCoeffs k)
              ((fallCoeffs k).map (fun a => -(k : Int) * a) ++ [0])) i * t ^ i) acc =
            l.foldl (fun a i => a + (getCoeff (0 :: fallCoeffs k) i * t ^ i +
              (-(k : Int)) * (getCoeff (fallCoeffs k) i * t ^ i))) acc := by
          intro l
          induction l with
          | nil => intro acc; rfl
          | cons x xs ih_l =>
              intro acc
              simp only [List.foldl_cons]
              rw [getCoeff_zipWith_add _ _ hlen x, getCoeff_append_zero, getCoeff_map_mul,
                  Int.add_mul, Int.mul_assoc]
              exact ih_l _
        exact hgen (List.range (k + 2)) 0
      rw [hsplit, eval_range_add, eval_range_mul_left]
      have hshift : (List.range (k + 2)).foldl (fun acc i => acc + getCoeff (0 :: fallCoeffs k) i * t ^ i) 0 =
          t * (List.range (k + 1)).foldl (fun acc i => acc + getCoeff (fallCoeffs k) i * t ^ i) 0 := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        have h0 : getCoeff (0 :: fallCoeffs k) 0 = 0 := rfl
        rw [h0, Int.zero_mul, Int.zero_add]
        have hmul : (List.range (k + 1)).foldl
            (fun acc i => acc + getCoeff (0 :: fallCoeffs k) (i + 1) * t ^ (i + 1)) 0 =
            (List.range (k + 1)).foldl
            (fun acc i => acc + t * (getCoeff (fallCoeffs k) i * t ^ i)) 0 := by
          have hgen : ∀ (l : List Nat) (acc : Int),
              l.foldl (fun a i => a + getCoeff (0 :: fallCoeffs k) (i + 1) * t ^ (i + 1)) acc =
              l.foldl (fun a i => a + t * (getCoeff (fallCoeffs k) i * t ^ i)) acc := by
            intro l
            induction l with
            | nil => intro acc; rfl
            | cons x xs ih_l =>
                intro acc
                simp only [List.foldl_cons]
                have h1 : getCoeff (0 :: fallCoeffs k) (x + 1) = getCoeff (fallCoeffs k) x := rfl
                rw [h1, pow_succ, ← Int.mul_assoc, Int.mul_comm (getCoeff (fallCoeffs k) x * t ^ x) t]
                exact ih_l _
          exact hgen (List.range (k + 1)) 0
        rw [hmul, eval_range_mul_left]
      have htail : (List.range (k + 2)).foldl (fun acc i => acc + getCoeff (fallCoeffs k) i * t ^ i) 0 =
          (List.range (k + 1)).foldl (fun acc i => acc + getCoeff (fallCoeffs k) i * t ^ i) 0 := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hz : getCoeff (fallCoeffs k) (k + 1) = 0 :=
          getCoeff_of_ge (fallCoeffs k) (k + 1) (by rw [fallCoeffs_length k])
        rw [hz, Int.zero_mul, Int.add_zero]
      rw [hshift, htail, ih, Int.mul_comm t (fallingPoly k t), Int.neg_mul,
          Int.mul_comm (k : Int) (fallingPoly k t), ← Int.sub_eq_add_neg, ← Int.mul_sub]

private theorem part2_sharp_hyperplane (n : Nat) (hn : 1 ≤ n) :
    ∃ (c0 : Int) (c : Fin n → Int),
      (c0 ≠ 0 ∨ ∃ i : Fin n, c i ≠ 0) ∧
      ∀ t : Int,
        affineLinearEval n c0 c (ratNormalEmbed n t) = 0 ↔
        ∃ k : Nat, k < n ∧ t = (k : Int) := by
  let c0 := getCoeff (fallCoeffs n) 0
  let c : Fin n → Int := fun i => getCoeff (fallCoeffs n) (i.1 + 1)
  refine ⟨c0, c, Or.inr ⟨⟨n - 1, by omega⟩, ?_⟩, ?_⟩
  · dsimp only [c]
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, fallCoeffs_lead n]
    omega
  · intro t
    rw [affineLinearEval_ratNormal_eq_range]
    have heq : (List.range (n + 1)).foldl
        (fun acc i => acc + (if i = 0 then c0 else if h2 : i - 1 < n then c ⟨i - 1, h2⟩ else 0) * t ^ i) 0 =
        (List.range (n + 1)).foldl (fun acc i => acc + getCoeff (fallCoeffs n) i * t ^ i) 0 := by
      have hgen : ∀ (l : List Nat) (acc : Int),
          (∀ i ∈ l, i ≤ n) →
          l.foldl (fun a i => a + (if i = 0 then c0 else if h2 : i - 1 < n then c ⟨i - 1, h2⟩ else 0) * t ^ i) acc =
          l.foldl (fun a i => a + getCoeff (fallCoeffs n) i * t ^ i) acc := by
        intro l
        induction l with
        | nil => intro acc _; rfl
        | cons x xs ih =>
            intro acc hle
            simp only [List.foldl_cons]
            have hx_le : x ≤ n := hle x List.mem_cons_self
            have hcoeff : (if x = 0 then c0 else if h2 : x - 1 < n then c ⟨x - 1, h2⟩ else 0) =
                getCoeff (fallCoeffs n) x := by
              by_cases hx0 : x = 0
              · subst hx0; rfl
              · have hlt : x - 1 < n := by omega
                rw [if_neg hx0, dif_pos hlt]
                dsimp only [c]
                have hadd : x - 1 + 1 = x := by omega
                rw [hadd]
            rw [hcoeff]
            exact ih _ (fun y hy => hle y (List.mem_cons_of_mem x hy))
      exact hgen (List.range (n + 1)) 0 (fun i hi => Nat.lt_succ_iff.mp (List.mem_range.mp hi))
    rw [heq, fallCoeffs_eval n t]
    exact fallingPoly_int_eq_zero_iff n t

-- ============================================================================
-- Section 3: Part 3 — Escape to Infinity on the Plane Hyperbola
-- ============================================================================

private theorem part3_hyperbola_int (p : Int × Int) :
    ((planeHyperbola p ∧ p.2 = p.1) ↔ (p = (1, 1) ∨ p = (-1, -1))) ∧
    ((planeHyperbola p ∧ p.2 = 1) ↔ p = (1, 1)) := by
  rcases p with ⟨x, y⟩
  unfold planeHyperbola
  dsimp only
  constructor
  · constructor
    · rintro ⟨hxy, hy⟩
      subst y
      have hfac : (x - 1) * (x + 1) = 0 := by
        rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      rcases Int.mul_eq_zero.mp hfac with h1 | h2
      · left; have hx : x = 1 := (by omega); rw [hx]
      · right; have hx : x = -1 := (by omega); rw [hx]
    · rintro (h | h)
      · injection h with hx hy; subst hx; subst hy; exact ⟨rfl, rfl⟩
      · injection h with hx hy; subst hx; subst hy; exact ⟨rfl, rfl⟩
  · constructor
    · rintro ⟨hxy, hy⟩
      subst hy
      rw [Int.mul_one] at hxy
      rw [hxy]
    · intro h
      injection h with hx hy; subst hx; subst hy; exact ⟨rfl, rfl⟩

private theorem part3_hyperbola_asymptote (R : Type) [CommRing R] (h10 : (1 : R) ≠ 0)
    (p : R × R) : ¬ (planeHyperbola p ∧ p.2 = 0) := by
  rintro ⟨hxy, hy0⟩
  unfold planeHyperbola at hxy
  rw [hy0, mul_zero] at hxy
  exact h10 hxy.symm

-- ============================================================================
-- Section 4: Part 4 — Strict Bezout Drop on the Twisted Cubic
-- ============================================================================

private theorem part4_twisted_param (R : Type) [CommRing R] (p : R × R × R) :
    twistedCubicEqs p ↔ p = (p.1, p.1 ^ 2, p.1 ^ 3) := by
  rcases p with ⟨x, y, z⟩
  unfold twistedCubicEqs
  dsimp only
  have h3 : x ^ 3 = x ^ 2 * x := pow_succ x 2
  constructor
  · rintro ⟨hy, hz⟩
    have hz3 : z = x ^ 3 := by
      rw [hz, hy, h3, mul_comm]
    rw [hy, hz3]
  · intro heq
    injection heq with _ hyz
    injection hyz with hy hz
    refine ⟨hy, ?_⟩
    rw [hy, hz, h3, mul_comm]

private theorem part4_twisted_int (p : Int × Int × Int) :
    (twistedCubicEqs p ∧ p.2.2 - 3 * p.2.1 + 2 * p.1 = 0) ↔
    (p = (0, 0, 0) ∨ p = (1, 1, 1) ∨ p = (2, 4, 8)) := by
  rcases p with ⟨x, y, z⟩
  constructor
  · rintro ⟨htw, hpl⟩
    have hpar := (part4_twisted_param Int (x, y, z)).mp htw
    injection hpar with _ hyz
    injection hyz with hy hz
    dsimp only at hy hz hpl
    have hx2 : x ^ 2 = x * x := by rw [pow_succ, pow_one]
    have hx3 : x ^ 3 = x * x * x := by rw [pow_succ, pow_succ, pow_one]
    rw [hy, hz, hx2, hx3] at hpl
    have hfac : x * (x - 1) * (x - 2) = 0 := by
      have heq : x * (x - 1) * (x - 2) = x * x * x - 3 * (x * x) + 2 * x := by
        rw [Int.mul_sub x x 1, Int.mul_one, Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have h1 : x * x * 2 = 2 * (x * x) := Int.mul_comm _ _
        have h2 : x * 2 = 2 * x := Int.mul_comm _ _
        rw [h1, h2]
        omega
      rw [heq, hpl]
    rcases Int.mul_eq_zero.mp hfac with h12 | h3
    · rcases Int.mul_eq_zero.mp h12 with hx0 | hx1
      · left; rw [hy, hz, hx0]; rfl
      · right; left; have hx : x = 1 := (by omega); rw [hy, hz, hx]; rfl
    · right; right; have hx : x = 2 := (by omega); rw [hy, hz, hx]; rfl
  · rintro (h | h | h)
    · injection h with hx hyz; injection hyz with hy hz
      subst hx; subst hy; subst hz; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · injection h with hx hyz; injection hyz with hy hz
      subst hx; subst hy; subst hz; exact ⟨⟨rfl, rfl⟩, rfl⟩
    · injection h with hx hyz; injection hyz with hy hz
      subst hx; subst hy; subst hz; exact ⟨⟨rfl, rfl⟩, rfl⟩

private theorem part4_infinity_line (R : Type) [CommRing R] (y z : R) :
    homogQuadric1 (0, 0, y, z) ∧ homogQuadric2 (0, 0, y, z) := by
  unfold homogQuadric1 homogQuadric2
  dsimp only
  constructor
  · rw [mul_zero, pow_succ, pow_one, mul_zero]
  · rw [mul_zero, zero_mul]

end OMA.P_mo_180217

open OMA.P_mo_180217 in
theorem OMA.solution : type_of% @OMA.S_mo_180217.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ d; exact part1_poly_iso R d
  · intro d p; exact part1_int_roots d p
  · intro n hn; exact ⟨part2_nondegenerate n, part2_sharp_hyperplane n hn⟩
  · intro p; exact part3_hyperbola_int p
  · intro R _ h10 p; exact part3_hyperbola_asymptote R h10 p
  · intro R _ p; exact part4_twisted_param R p
  · intro p; exact part4_twisted_int p
  · intro R _ y z; exact part4_infinity_line R y z
