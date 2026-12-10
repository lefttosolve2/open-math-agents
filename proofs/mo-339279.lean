import OMAStatements.S_mo_339279
import Mathlib.Tactic.Ring

open OMA.S_mo_339279

-- ============================================================
-- Section 1: Finite sum helpers for Part 1
-- ============================================================

private theorem sumInt_eq_zero {n : Nat} {f : Nat -> Int}
    (hf : forall k, k < n -> f k = 0) : sumInt n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumInt
    rw [ih (fun k hk => hf k (by omega)), hf m (by omega)]
    rfl

private theorem sumInt_single {n : Nat} {f : Nat -> Int} {i0 : Nat}
    (hi0 : i0 < n) (hzero : forall k, k < n -> k ≠ i0 -> f k = 0) :
    sumInt n f = f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold sumInt
    by_cases h : i0 = m
    · subst h
      rw [sumInt_eq_zero (fun k hk => hzero k (by omega) (by omega))]
      omega
    · rw [ih (by omega) (fun k hk hne => hzero k (by omega) hne),
          hzero m (by omega) (fun heq => h heq.symm)]
      omega

private theorem sumInt_add {n : Nat} (f g : Nat -> Int) :
    sumInt n (fun k => f k + g k) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumInt]
    rw [ih]
    ring

-- ============================================================
-- Section 2: Part 1 (General B_n isotropy & linear independence)
-- ============================================================

private theorem splitForm_ogRow (n : Nat) (A : Fin n -> Fin n -> Int)
    (v : Fin n -> Int) (i j : Fin n) :
    splitForm n (ogRow n A v i) (ogRow n A v j) = A i j + A j i := by
  unfold splitForm ogRow
  dsimp only
  -- Split the sum into two single-index sums (at k = i.1 and k = j.1)
  have hsplit : sumInt n (fun k =>
      if hk : k < n then
        (if (⟨k, hk⟩ : Fin n) = i then (1 : Int) else 0) * (A j ⟨k, hk⟩ - v j * v ⟨k, hk⟩) +
        (A i ⟨k, hk⟩ - v i * v ⟨k, hk⟩) * (if (⟨k, hk⟩ : Fin n) = j then (1 : Int) else 0)
      else 0) =
    sumInt n (fun k =>
      if hk : k < n then
        (if (⟨k, hk⟩ : Fin n) = i then (1 : Int) else 0) * (A j ⟨k, hk⟩ - v j * v ⟨k, hk⟩)
      else 0) +
    sumInt n (fun k =>
      if hk : k < n then
        (A i ⟨k, hk⟩ - v i * v ⟨k, hk⟩) * (if (⟨k, hk⟩ : Fin n) = j then (1 : Int) else 0)
      else 0) := by
    rw [← sumInt_add]
    congr 1
    funext k
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
    · simp only [hk, ↓reduceDIte]; rfl
  rw [hsplit]
  have hs1 : sumInt n (fun k =>
      if hk : k < n then
        (if (⟨k, hk⟩ : Fin n) = i then (1 : Int) else 0) * (A j ⟨k, hk⟩ - v j * v ⟨k, hk⟩)
      else 0) = A j i - v j * v i := by
    rw [sumInt_single i.2]
    · simp only [i.2, ↓reduceDIte, Fin.eta, ↓reduceIte, Int.one_mul]
    · intro k hk hne
      have hneF : (⟨k, hk⟩ : Fin n) ≠ i := fun h => hne (congrArg Fin.val h)
      simp only [hk, ↓reduceDIte, hneF, ↓reduceIte, Int.zero_mul]
  have hs2 : sumInt n (fun k =>
      if hk : k < n then
        (A i ⟨k, hk⟩ - v i * v ⟨k, hk⟩) * (if (⟨k, hk⟩ : Fin n) = j then (1 : Int) else 0)
      else 0) = A i j - v i * v j := by
    rw [sumInt_single j.2]
    · simp only [j.2, ↓reduceDIte, Fin.eta, ↓reduceIte, Int.mul_one]
    · intro k hk hne
      have hneF : (⟨k, hk⟩ : Fin n) ≠ j := fun h => hne (congrArg Fin.val h)
      simp only [hk, ↓reduceDIte, hneF, ↓reduceIte, Int.mul_zero]
  rw [hs1, hs2]
  ring

private theorem part1_og_chart :
    forall (n : Nat) (A : Fin n -> Fin n -> Int) (v : Fin n -> Int),
      ((forall i j : Fin n, splitForm n (ogRow n A v i) (ogRow n A v j) = 0) <->
        IsSkewSymm n A) /\
      (forall c : Fin n -> Int,
        (forall j : Fin n, sumInt n (fun k =>
          if hk : k < n then c ⟨k, hk⟩ * (ogRow n A v ⟨k, hk⟩).1 j else 0) = 0) ->
        forall j : Fin n, c j = 0) := by
  intro n A v
  constructor
  · constructor
    · intro hiso i j
      rw [← splitForm_ogRow n A v i j]
      exact hiso i j
    · intro hskew i j
      rw [splitForm_ogRow n A v i j]
      exact hskew i j
  · intro c hc j
    have hj := hc j
    have hsingle : sumInt n (fun k =>
        if hk : k < n then c ⟨k, hk⟩ * (ogRow n A v ⟨k, hk⟩).1 j else 0) = c j := by
      rw [sumInt_single j.2]
      · unfold ogRow
        simp only [j.2, ↓reduceDIte, Fin.eta, ↓reduceIte, Int.mul_one]
      · intro k hk hne
        unfold ogRow
        have hneF : j ≠ (⟨k, hk⟩ : Fin n) := fun h => hne (congrArg Fin.val h).symm
        simp only [hk, ↓reduceDIte, hneF, ↓reduceIte, Int.mul_zero]
    rw [hsingle] at hj
    exact hj

-- ============================================================
-- Section 3: Part 2 (Type B_3 all 2^3 = 8 Pfaffian-square identities)
-- ============================================================

private theorem part2_type_b3 :
    forall (a01 a02 a12 : Int) (v : Fin 3 -> Int),
      let C := matC3 a01 a02 a12 v;
      let p123 := augPfaff3 a01 a02 a12 v;
      -(C 0 0) = v 0 * v 0 /\
      -(C 1 1) = v 1 * v 1 /\
      -(C 2 2) = v 2 * v 2 /\
      det2 (sub2of3 C 0 1) = a01 * a01 /\
      det2 (sub2of3 C 0 2) = a02 * a02 /\
      det2 (sub2of3 C 1 2) = a12 * a12 /\
      -(det3 C) = p123 * p123 /\
      1 * p123 + v 0 * a12 - v 1 * a02 + v 2 * a01 = 0 := by
  intro a01 a02 a12 v
  let w0 := v 0; let w1 := v 1; let w2 := v 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change -(0 - w0 * w0) = w0 * w0; ring
  · change -(0 - w1 * w1) = w1 * w1; ring
  · change -(0 - w2 * w2) = w2 * w2; ring
  · change (0 - w0 * w0) * (0 - w1 * w1) - (a01 - w0 * w1) * (-a01 - w1 * w0) = a01 * a01; ring
  · change (0 - w0 * w0) * (0 - w2 * w2) - (a02 - w0 * w2) * (-a02 - w2 * w0) = a02 * a02; ring
  · change (0 - w1 * w1) * (0 - w2 * w2) - (a12 - w1 * w2) * (-a12 - w2 * w1) = a12 * a12; ring
  · change -((0 - w0 * w0) * ((0 - w1 * w1) * (0 - w2 * w2) - (a12 - w1 * w2) * (-a12 - w2 * w1)) -
             (a01 - w0 * w1) * ((-a01 - w1 * w0) * (0 - w2 * w2) - (a12 - w1 * w2) * (-a02 - w2 * w0)) +
             (a02 - w0 * w2) * ((-a01 - w1 * w0) * (-a12 - w2 * w1) - (0 - w1 * w1) * (-a02 - w2 * w0))) =
           ((-w0) * a12 - (-w1) * a02 + (-w2) * a01) * ((-w0) * a12 - (-w1) * a02 + (-w2) * a01)
    ring
  · change 1 * ((-w0) * a12 - (-w1) * a02 + (-w2) * a01) + w0 * a12 - w1 * a02 + w2 * a01 = 0; ring

-- ============================================================
-- Section 4: Part 3 (Type B_4 4x4 10-variable Pfaffian-square identity)
-- ============================================================

private theorem part3_type_b4 :
    forall (a01 a02 a03 a12 a13 a23 : Int) (v : Fin 4 -> Int),
      det4 (matC4 a01 a02 a03 a12 a13 a23 v) =
        pfaff4 a01 a02 a03 a12 a13 a23 * pfaff4 a01 a02 a03 a12 a13 a23 := by
  intro a01 a02 a03 a12 a13 a23 v
  let w0 := v 0; let w1 := v 1; let w2 := v 2; let w3 := v 3
  let m0 := det3 (fun r c =>
    let row : Fin 4 := match r.1 with | 0 => 1 | 1 => 2 | _ => 3
    let col : Fin 4 := match c.1 with | 0 => 1 | 1 => 2 | _ => 3
    matC4 a01 a02 a03 a12 a13 a23 v row col)
  let m1 := det3 (fun r c =>
    let row : Fin 4 := match r.1 with | 0 => 1 | 1 => 2 | _ => 3
    let col : Fin 4 := match c.1 with | 0 => 0 | 1 => 2 | _ => 3
    matC4 a01 a02 a03 a12 a13 a23 v row col)
  let m2 := det3 (fun r c =>
    let row : Fin 4 := match r.1 with | 0 => 1 | 1 => 2 | _ => 3
    let col : Fin 4 := match c.1 with | 0 => 0 | 1 => 1 | _ => 3
    matC4 a01 a02 a03 a12 a13 a23 v row col)
  let m3 := det3 (fun r c =>
    let row : Fin 4 := match r.1 with | 0 => 1 | 1 => 2 | _ => 3
    let col : Fin 4 := match c.1 with | 0 => 0 | 1 => 1 | _ => 2
    matC4 a01 a02 a03 a12 a13 a23 v row col)
  have hm0 : m0 = -(w1 * a23 - w2 * a13 + w3 * a12) ^ 2 := by
    change (0 - w1 * w1) * ((0 - w2 * w2) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a23 - w3 * w2)) -
           (a12 - w1 * w2) * ((-a12 - w2 * w1) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a13 - w3 * w1)) +
           (a13 - w1 * w3) * ((-a12 - w2 * w1) * (-a23 - w3 * w2) - (0 - w2 * w2) * (-a13 - w3 * w1)) = _
    ring
  have hm1 : m1 = -(a01 * a23 - a02 * a13 + a03 * a12) * a23
      - (w0 * a23 - w2 * a03 + w3 * a02) * (w1 * a23 - w2 * a13 + w3 * a12) := by
    change (-a01 - w1 * w0) * ((0 - w2 * w2) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a23 - w3 * w2)) -
           (a12 - w1 * w2) * ((-a02 - w2 * w0) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a03 - w3 * w0)) +
           (a13 - w1 * w3) * ((-a02 - w2 * w0) * (-a23 - w3 * w2) - (0 - w2 * w2) * (-a03 - w3 * w0)) = _
    ring
  have hm2 : m2 = -(a01 * a23 - a02 * a13 + a03 * a12) * a13
      - (w0 * a13 - w1 * a03 + w3 * a01) * (w1 * a23 - w2 * a13 + w3 * a12) := by
    change (-a01 - w1 * w0) * ((-a12 - w2 * w1) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a13 - w3 * w1)) -
           (0 - w1 * w1) * ((-a02 - w2 * w0) * (0 - w3 * w3) - (a23 - w2 * w3) * (-a03 - w3 * w0)) +
           (a13 - w1 * w3) * ((-a02 - w2 * w0) * (-a13 - w3 * w1) - (-a12 - w2 * w1) * (-a03 - w3 * w0)) = _
    ring
  have hm3 : m3 = -(a01 * a23 - a02 * a13 + a03 * a12) * a12
      - (w0 * a12 - w1 * a02 + w2 * a01) * (w1 * a23 - w2 * a13 + w3 * a12) := by
    change (-a01 - w1 * w0) * ((-a12 - w2 * w1) * (-a23 - w3 * w2) - (0 - w2 * w2) * (-a13 - w3 * w1)) -
           (0 - w1 * w1) * ((-a02 - w2 * w0) * (-a23 - w3 * w2) - (0 - w2 * w2) * (-a03 - w3 * w0)) +
           (a12 - w1 * w2) * ((-a02 - w2 * w0) * (-a13 - w3 * w1) - (-a12 - w2 * w1) * (-a03 - w3 * w0)) = _
    ring
  have hdet : det4 (matC4 a01 a02 a03 a12 a13 a23 v) =
      (0 - w0 * w0) * m0 - (a01 - w0 * w1) * m1 + (a02 - w0 * w2) * m2 - (a03 - w0 * w3) * m3 := rfl
  rw [hdet, hm0, hm1, hm2, hm3]
  unfold pfaff4
  ring

theorem OMA.solution : type_of% @OMA.S_mo_339279.main :=
  ⟨part1_og_chart, part2_type_b3, part3_type_b4⟩
