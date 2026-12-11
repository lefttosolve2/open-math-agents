import OMAStatements.S_mo_264553

/-!
# Proof of mo-264553: Rational Effectiveness vs Effectiveness on Weak Del Pezzo and Del Pezzo Surfaces

Constructively proves all four parts of the statement with zero extra imports beyond
`OMAStatements.S_mo_264553` and zero `Classical.choice`:
1. Jun Yan's weak del Pezzo counterexample on `X = X_{4, 4A_1}`: `4A_1` intersection matrix,
   `2k · D ∈ N⟨R_1, R_2, R_3, R_4⟩`, `(2k + 1) · D ∉ Z⟨R_1, R_2, R_3, R_4⟩`, and Hodge index
   negativity & evenness on `(-K_X)^⊥ ⊂ Pic(X)`.
2. Non-saturation of the primitive monoid `N⟨(1, 0), (-1, 2)⟩ ⊂ Z^2`.
3. Universal Riemann-Roch parity (`2 ∣ D · (D - K_X)`) and positivity (`χ(D) ≥ 1`) on `Bl_r P^2`.
4. Saturation of effective monoids on `P^2`, `P^1 × P^1`, `F_1 = Bl_1 P^2`, and the general
   `(-1)`-curve peeling / Zariski decomposition theorem for genuine del Pezzo surfaces.
-/

namespace OMA.P_mo_264553

open OMA.S_mo_264553

-- ============================================================================
-- Section 1: Bilinearity of `finSumInt` and `inter` on `Pic r`
-- ============================================================================

private theorem finSumInt_add :
    ∀ {r : Nat} (f g : Fin r → Int),
      finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change (f 0 + g 0) + finSumInt (fun i => f i.succ + g i.succ) =
        (f 0 + finSumInt (fun i => f i.succ)) + (g 0 + finSumInt (fun i => g i.succ))
      rw [finSumInt_add]
      omega

private theorem finSumInt_sub :
    ∀ {r : Nat} (f g : Fin r → Int),
      finSumInt (fun i => f i - g i) = finSumInt f - finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      change (f 0 - g 0) + finSumInt (fun i => f i.succ - g i.succ) =
        (f 0 + finSumInt (fun i => f i.succ)) - (g 0 + finSumInt (fun i => g i.succ))
      rw [finSumInt_sub]
      omega

private theorem finSumInt_mul_left :
    ∀ {r : Nat} (a : Int) (f : Fin r → Int),
      finSumInt (fun i => a * f i) = a * finSumInt f
  | 0, a, _ => by
      change (0 : Int) = a * 0
      rw [Int.mul_zero]
  | _ + 1, a, f => by
      change a * f 0 + finSumInt (fun i => a * f i.succ) =
        a * (f 0 + finSumInt (fun i => f i.succ))
      rw [finSumInt_mul_left, Int.mul_add]

private theorem inter_comm (r : Nat) (D1 D2 : Pic r) :
    inter r D1 D2 = inter r D2 D1 := by
  unfold inter
  have h1 : D1.1 * D2.1 = D2.1 * D1.1 := Int.mul_comm D1.1 D2.1
  have h2 : (fun i => D1.2 i * D2.2 i) = (fun i => D2.2 i * D1.2 i) := by
    funext i
    exact Int.mul_comm (D1.2 i) (D2.2 i)
  rw [h1, h2]

private theorem inter_add_left (r : Nat) (D1 D2 D3 : Pic r) :
    inter r (picAdd D1 D2) D3 = inter r D1 D3 + inter r D2 D3 := by
  unfold inter picAdd
  have h1 : (D1.1 + D2.1) * D3.1 = D1.1 * D3.1 + D2.1 * D3.1 := Int.add_mul D1.1 D2.1 D3.1
  have h2 : (fun i => (D1.2 i + D2.2 i) * D3.2 i) =
      (fun i => D1.2 i * D3.2 i + D2.2 i * D3.2 i) := by
    funext i
    exact Int.add_mul (D1.2 i) (D2.2 i) (D3.2 i)
  rw [h1, h2, finSumInt_add]
  omega

private theorem inter_sub_left (r : Nat) (D1 D2 D3 : Pic r) :
    inter r (picSub D1 D2) D3 = inter r D1 D3 - inter r D2 D3 := by
  unfold inter picSub
  have h1 : (D1.1 - D2.1) * D3.1 = D1.1 * D3.1 - D2.1 * D3.1 := Int.sub_mul D1.1 D2.1 D3.1
  have h2 : (fun i => (D1.2 i - D2.2 i) * D3.2 i) =
      (fun i => D1.2 i * D3.2 i - D2.2 i * D3.2 i) := by
    funext i
    exact Int.sub_mul (D1.2 i) (D2.2 i) (D3.2 i)
  rw [h1, h2, finSumInt_sub]
  omega

private theorem inter_sub_right (r : Nat) (D1 D2 D3 : Pic r) :
    inter r D1 (picSub D2 D3) = inter r D1 D2 - inter r D1 D3 := by
  rw [inter_comm, inter_sub_left, inter_comm r D2 D1, inter_comm r D3 D1]

private theorem inter_scale_left (r : Nat) (a : Int) (D1 D2 : Pic r) :
    inter r (picScale a D1) D2 = a * inter r D1 D2 := by
  unfold inter picScale
  have h1 : (a * D1.1) * D2.1 = a * (D1.1 * D2.1) := Int.mul_assoc a D1.1 D2.1
  have h2 : (fun i => (a * D1.2 i) * D2.2 i) = (fun i => a * (D1.2 i * D2.2 i)) := by
    funext i
    exact Int.mul_assoc a (D1.2 i) (D2.2 i)
  rw [h1, h2, finSumInt_mul_left, Int.mul_sub]

private theorem inter_scale_right (r : Nat) (a : Int) (D1 D2 : Pic r) :
    inter r D1 (picScale a D2) = a * inter r D1 D2 := by
  rw [inter_comm, inter_scale_left, inter_comm]

private theorem pic_nonneg_of_pos_mul (n : Nat) (hn : 0 < n) (x : Int) (h : 0 ≤ (n : Int) * x) :
    0 ≤ x := by
  if hx : 0 ≤ x then
    exact hx
  else
    have hlt : x ≤ -1 := by omega
    have hn1 : (1 : Int) ≤ (n : Int) := by omega
    have hmul : (n : Int) * x ≤ (n : Int) * (-1) :=
      Int.mul_le_mul_of_nonneg_left hlt (by omega)
    omega

-- ============================================================================
-- Section 2: Universal Riemann-Roch Parity and Positivity on Bl_r P^2
-- ============================================================================

private theorem int_sq_plus_even (x : Int) : ∃ t : Int, x * x + x = 2 * t := by
  have hmod : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · refine ⟨(x / 2) * (x + 1), ?_⟩
    have hx : x = 2 * (x / 2) := by omega
    calc x * x + x = x * (x + 1) := by rw [Int.mul_add, Int.mul_one]
      _ = (2 * (x / 2)) * (x + 1) := by rw [← hx]
      _ = 2 * ((x / 2) * (x + 1)) := Int.mul_assoc 2 (x / 2) (x + 1)
  · refine ⟨x * (x / 2 + 1), ?_⟩
    have hx : x + 1 = 2 * (x / 2 + 1) := by omega
    calc x * x + x = x * (x + 1) := by rw [Int.mul_add, Int.mul_one]
      _ = x * (2 * (x / 2 + 1)) := by rw [← hx]
      _ = (x * 2) * (x / 2 + 1) := (Int.mul_assoc x 2 (x / 2 + 1)).symm
      _ = (2 * x) * (x / 2 + 1) := by rw [Int.mul_comm x 2]
      _ = 2 * (x * (x / 2 + 1)) := Int.mul_assoc 2 x (x / 2 + 1)

private theorem finSumInt_sq_add_even :
    ∀ {r : Nat} (c : Fin r → Int),
      ∃ t : Int, finSumInt (fun i => c i * c i + c i) = 2 * t
  | 0, _ => ⟨0, rfl⟩
  | _ + 1, c => by
      rcases int_sq_plus_even (c 0) with ⟨t0, ht0⟩
      rcases finSumInt_sq_add_even (fun i => c i.succ) with ⟨t1, ht1⟩
      refine ⟨t0 + t1, ?_⟩
      change (c 0 * c 0 + c 0) + finSumInt (fun i => c i.succ * c i.succ + c i.succ) =
        2 * (t0 + t1)
      rw [ht0, ht1]
      omega

private theorem riemann_roch_even (r : Nat) (D : Pic r) :
    ∃ t : Int, inter r D D + inter r (antiK r) D = 2 * t := by
  unfold inter antiK
  dsimp only
  rcases int_sq_plus_even D.1 with ⟨td, htd⟩
  rcases finSumInt_sq_add_even D.2 with ⟨tc, htc⟩
  have hcomb :
      finSumInt (fun i : Fin r => D.2 i * D.2 i) + finSumInt (fun i : Fin r => (-1 : Int) * D.2 i) =
        finSumInt (fun i : Fin r => D.2 i * D.2 i + D.2 i) - 2 * finSumInt D.2 := by
    have hsub :
        (fun i : Fin r => D.2 i * D.2 i + (-1 : Int) * D.2 i) =
          (fun i : Fin r => (D.2 i * D.2 i + D.2 i) - 2 * D.2 i) := by
      funext i
      omega
    rw [← finSumInt_add, hsub, finSumInt_sub, finSumInt_mul_left]
  refine ⟨td + D.1 - tc + finSumInt D.2, ?_⟩
  omega

private theorem riemann_roch_part (r : Nat) (D : Pic r) :
    (∃ t : Int, inter r D D + inter r (antiK r) D = 2 * t) ∧
    (0 ≤ inter r D D → 0 ≤ inter r (antiK r) D →
      1 ≤ 1 + (inter r D D + inter r (antiK r) D) / 2) := by
  refine ⟨riemann_roch_even r D, ?_⟩
  intro h1 h2
  omega

-- ============================================================================
-- Section 3: Jun Yan's Weak Del Pezzo Counterexample on X_{4, 4A_1}
-- ============================================================================

private theorem antiK5_self : inter 5 (antiK 5) (antiK 5) = 4 := rfl

private theorem root4A1_self_and_antiK (i : Fin 4) :
    inter 5 (root4A1 i) (root4A1 i) = -2 ∧ inter 5 (antiK 5) (root4A1 i) = 0 := by
  rcases i with ⟨iv, hi⟩
  match iv with
  | 0 => exact ⟨rfl, rfl⟩
  | 1 => exact ⟨rfl, rfl⟩
  | 2 => exact ⟨rfl, rfl⟩
  | 3 => exact ⟨rfl, rfl⟩

private theorem root4A1_disjoint (i j : Fin 4) (hne : i ≠ j) :
    inter 5 (root4A1 i) (root4A1 j) = 0 := by
  rcases i with ⟨iv, hi⟩
  rcases j with ⟨jv, hj⟩
  match iv, jv with
  | 0, 0 => exact False.elim (hne rfl)
  | 0, 1 => rfl
  | 0, 2 => rfl
  | 0, 3 => rfl
  | 1, 0 => rfl
  | 1, 1 => exact False.elim (hne rfl)
  | 1, 2 => rfl
  | 1, 3 => rfl
  | 2, 0 => rfl
  | 2, 1 => rfl
  | 2, 2 => exact False.elim (hne rfl)
  | 2, 3 => rfl
  | 3, 0 => rfl
  | 3, 1 => rfl
  | 3, 2 => rfl
  | 3, 3 => exact False.elim (hne rfl)

private theorem counterDiv_invariants :
    inter 5 (antiK 5) counterDiv = 0 ∧ inter 5 counterDiv counterDiv = -2 :=
  ⟨rfl, rfl⟩

private theorem counterDiv_even_in_cone (k : Nat) :
    In4A1Cone (picScale ((2 * k : Nat) : Int) counterDiv) := by
  refine ⟨k, k, k, k, ?_⟩
  apply Prod.ext
  · change ((2 * k : Nat) : Int) * 1 =
      ((k : Int) * 0 + (k : Int) * 1) + ((k : Int) * 0 + (k : Int) * 1)
    omega
  · funext ⟨iv, hi⟩
    match iv with
    | 0 =>
      change ((2 * k : Nat) : Int) * 0 =
        ((k : Int) * 1 + (k : Int) * (-1)) + ((k : Int) * 0 + (k : Int) * 0)
      omega
    | 1 =>
      change ((2 * k : Nat) : Int) * (-1) =
        ((k : Int) * (-1) + (k : Int) * (-1)) + ((k : Int) * 0 + (k : Int) * 0)
      omega
    | 2 =>
      change ((2 * k : Nat) : Int) * (-1) =
        ((k : Int) * 0 + (k : Int) * (-1)) + ((k : Int) * 0 + (k : Int) * (-1))
      omega
    | 3 =>
      change ((2 * k : Nat) : Int) * 0 =
        ((k : Int) * 0 + (k : Int) * 0) + ((k : Int) * 1 + (k : Int) * (-1))
      omega
    | 4 =>
      change ((2 * k : Nat) : Int) * (-1) =
        ((k : Int) * 0 + (k : Int) * 0) + ((k : Int) * (-1) + (k : Int) * (-1))
      omega

private theorem counterDiv_odd_not_in_span (k : Nat) :
    ¬ In4A1Span (picScale ((2 * k + 1 : Nat) : Int) counterDiv) := by
  rintro ⟨a0, a1, a2, a3, heq⟩
  have hinter := congrArg (fun X => inter 5 X (root4A1 ⟨0, by omega⟩)) heq
  rw [inter_scale_left] at hinter
  rw [inter_add_left, inter_add_left, inter_add_left] at hinter
  rw [inter_scale_left, inter_scale_left, inter_scale_left, inter_scale_left] at hinter
  have hD0 : inter 5 counterDiv (root4A1 ⟨0, by omega⟩) = -1 := rfl
  have h00 : inter 5 (root4A1 ⟨0, by omega⟩) (root4A1 ⟨0, by omega⟩) = -2 := rfl
  have h10 : inter 5 (root4A1 ⟨1, by omega⟩) (root4A1 ⟨0, by omega⟩) = 0 := rfl
  have h20 : inter 5 (root4A1 ⟨2, by omega⟩) (root4A1 ⟨0, by omega⟩) = 0 := rfl
  have h30 : inter 5 (root4A1 ⟨3, by omega⟩) (root4A1 ⟨0, by omega⟩) = 0 := rfl
  rw [hD0, h00, h10, h20, h30] at hinter
  omega

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [heq] at hmul
    exact hmul

private theorem cauchy_schwarz_5 (c0 c1 c2 c3 c4 : Int) :
    (c0 + c1 + c2 + c3 + c4) * (c0 + c1 + c2 + c3 + c4) ≤
      5 * (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) := by
  have h01 := int_sq_nonneg (c0 - c1)
  have h02 := int_sq_nonneg (c0 - c2)
  have h03 := int_sq_nonneg (c0 - c3)
  have h04 := int_sq_nonneg (c0 - c4)
  have h12 := int_sq_nonneg (c1 - c2)
  have h13 := int_sq_nonneg (c1 - c3)
  have h14 := int_sq_nonneg (c1 - c4)
  have h23 := int_sq_nonneg (c2 - c3)
  have h24 := int_sq_nonneg (c2 - c4)
  have h34 := int_sq_nonneg (c3 - c4)
  have hdiff : ∀ a b : Int, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    intro a b
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  rw [hdiff] at h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  have hexp :
      (c0 + c1 + c2 + c3 + c4) * (c0 + c1 + c2 + c3 + c4) =
        (c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4) +
        2 * (c0 * c1 + c0 * c2 + c0 * c3 + c0 * c4 +
             c1 * c2 + c1 * c3 + c1 * c4 + c2 * c3 + c2 * c4 + c3 * c4) := by
    repeat rw [Int.add_mul]
    repeat rw [Int.mul_add]
    rw [Int.mul_comm c1 c0, Int.mul_comm c2 c0, Int.mul_comm c3 c0, Int.mul_comm c4 c0,
        Int.mul_comm c2 c1, Int.mul_comm c3 c1, Int.mul_comm c4 c1,
        Int.mul_comm c3 c2, Int.mul_comm c4 c2, Int.mul_comm c4 c3]
    omega
  omega

private theorem hodge_index_orth_antiK5 (C : Pic 5)
    (hK : inter 5 (antiK 5) C = 0) (hne : C ≠ picZero 5) :
    inter 5 C C ≤ -2 ∧ ∃ t : Int, inter 5 C C = 2 * t := by
  rcases riemann_roch_even 5 C with ⟨t, ht⟩
  have heven : inter 5 C C = 2 * t := by omega
  refine ⟨?_, ⟨t, heven⟩⟩
  let d := C.1
  let c0 := C.2 ⟨0, by omega⟩
  let c1 := C.2 ⟨1, by omega⟩
  let c2 := C.2 ⟨2, by omega⟩
  let c3 := C.2 ⟨3, by omega⟩
  let c4 := C.2 ⟨4, by omega⟩
  have hK' : 3 * d - ((-1) * c0 + ((-1) * c1 + ((-1) * c2 + ((-1) * c3 + ((-1) * c4 + 0))))) = 0 := hK
  have h3d : 3 * d = -(c0 + c1 + c2 + c3 + c4) := by omega
  have hself : inter 5 C C = d * d - (c0 * c0 + (c1 * c1 + (c2 * c2 + (c3 * c3 + (c4 * c4 + 0))))) := rfl
  have h9d : 9 * (d * d) = (3 * d) * (3 * d) := by
    have h1 : (3 * d) * (3 * d) = 3 * (d * (3 * d)) := Int.mul_assoc 3 d (3 * d)
    have h2 : d * (3 * d) = 3 * (d * d) := by
      rw [Int.mul_comm d (3 * d), Int.mul_assoc]
    rw [h1, h2, ← Int.mul_assoc 3 3 (d * d)]
    rfl
  have hsq : (3 * d) * (3 * d) = (c0 + c1 + c2 + c3 + c4) * (c0 + c1 + c2 + c3 + c4) := by
    rw [h3d, Int.neg_mul_neg]
  have hcs := cauchy_schwarz_5 c0 c1 c2 c3 c4
  have hnn0 := int_sq_nonneg c0
  have hnn1 := int_sq_nonneg c1
  have hnn2 := int_sq_nonneg c2
  have hnn3 := int_sq_nonneg c3
  have hnn4 := int_sq_nonneg c4
  have hSpos : 1 ≤ c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 := by
    if hpos : 1 ≤ c0 * c0 + c1 * c1 + c2 * c2 + c3 * c3 + c4 * c4 then
      exact hpos
    else
      have hsq0 : c0 * c0 = 0 := by omega
      have hsq1 : c1 * c1 = 0 := by omega
      have hsq2 : c2 * c2 = 0 := by omega
      have hsq3 : c3 * c3 = 0 := by omega
      have hsq4 : c4 * c4 = 0 := by omega
      have hz0 : c0 = 0 := (Int.mul_eq_zero.mp hsq0).elim id id
      have hz1 : c1 = 0 := (Int.mul_eq_zero.mp hsq1).elim id id
      have hz2 : c2 = 0 := (Int.mul_eq_zero.mp hsq2).elim id id
      have hz3 : c3 = 0 := (Int.mul_eq_zero.mp hsq3).elim id id
      have hz4 : c4 = 0 := (Int.mul_eq_zero.mp hsq4).elim id id
      have hdz : d = 0 := by omega
      exfalso
      apply hne
      apply Prod.ext
      · exact hdz
      · funext ⟨iv, hi⟩
        match iv with
        | 0 => exact hz0
        | 1 => exact hz1
        | 2 => exact hz2
        | 3 => exact hz3
        | 4 => exact hz4
  omega

-- ============================================================================
-- Section 4: Non-Saturated Primitive Monoid in Z^2
-- ============================================================================

private theorem non_saturated_monoid_example :
    InNonSatMonoid (0, 2) ∧ ¬ InNonSatMonoid (0, 1) := by
  constructor
  · exact ⟨1, 1, by omega, by omega⟩
  · rintro ⟨a, b, _, hb⟩
    omega

-- ============================================================================
-- Section 5: Genuine Del Pezzo Saturation (P^2, P^1 × P^1, F_1, General Peeling)
-- ============================================================================

private theorem sat_P2 (d : Int) (n : Nat) (hn : 0 < n) (h : 0 ≤ (n : Int) * d) : 0 ≤ d :=
  pic_nonneg_of_pos_mul n hn d h

private theorem sat_P1P1 (D : Int × Int) (n : Nat) (hn : 0 < n)
    (h : IsEffP1P1 ((n : Int) * D.1, (n : Int) * D.2)) : IsEffP1P1 D :=
  ⟨pic_nonneg_of_pos_mul n hn D.1 h.1, pic_nonneg_of_pos_mul n hn D.2 h.2⟩

private theorem sat_F1 (D : Pic 1) (n : Nat) (hn : 0 < n)
    (h : IsEffF1 (picScale (n : Int) D)) : IsEffF1 D := by
  rcases h with ⟨a, b, heq⟩
  have h1 : (n : Int) * D.1 = (a : Int) * 0 + (b : Int) * 1 := congrArg Prod.fst heq
  have h2 : (n : Int) * D.2 ⟨0, by omega⟩ = (a : Int) * 1 + (b : Int) * (-1) :=
    congrFun (congrArg Prod.snd heq) ⟨0, by omega⟩
  have hD1_nn : 0 ≤ D.1 := pic_nonneg_of_pos_mul n hn D.1 (by omega)
  have hsum_nn : 0 ≤ D.1 + D.2 ⟨0, by omega⟩ := by
    have hmul : (n : Int) * (D.1 + D.2 ⟨0, by omega⟩) = (a : Int) := by
      rw [Int.mul_add]
      omega
    exact pic_nonneg_of_pos_mul n hn (D.1 + D.2 ⟨0, by omega⟩) (by omega)
  refine ⟨Int.toNat (D.1 + D.2 ⟨0, by omega⟩), Int.toNat D.1, ?_⟩
  apply Prod.ext
  · change D.1 = (Int.toNat (D.1 + D.2 ⟨0, by omega⟩) : Int) * 0 + (Int.toNat D.1 : Int) * 1
    omega
  · funext ⟨iv, hi⟩
    match iv with
    | 0 =>
      change D.2 ⟨0, by omega⟩ =
        (Int.toNat (D.1 + D.2 ⟨0, by omega⟩) : Int) * 1 + (Int.toNat D.1 : Int) * (-1)
      omega

private theorem list_dec_neg (r : Nat) (D : Pic r) :
    ∀ L : List (Pic r), (∃ E ∈ L, inter r D E < 0) ∨ (∀ E ∈ L, 0 ≤ inter r D E)
  | [] => Or.inr (fun _ h => nomatch h)
  | E :: rest =>
    if h : inter r D E < 0 then
      Or.inl ⟨E, List.Mem.head _, h⟩
    else
      match list_dec_neg r D rest with
      | Or.inl ⟨E', hmem, hlt⟩ => Or.inl ⟨E', List.Mem.tail _ hmem, hlt⟩
      | Or.inr hall => Or.inr (fun E' hmem => by
          cases hmem with
          | head => omega
          | tail _ hm => exact hall E' hm)

private theorem picSub_zero_scale (r : Nat) (D E : Pic r) :
    picSub D (picScale 0 E) = D := by
  apply Prod.ext
  · change D.1 - 0 * E.1 = D.1
    omega
  · funext i
    change D.2 i - 0 * E.2 i = D.2 i
    omega

private theorem picSub_succ_scale (r : Nat) (D E : Pic r) (j : Nat) :
    picSub (picSub D (picScale (j : Int) E)) E = picSub D (picScale ((j + 1 : Nat) : Int) E) := by
  apply Prod.ext
  · change (D.1 - (j : Int) * E.1) - E.1 = D.1 - ((j + 1 : Nat) : Int) * E.1
    have hj : ((j + 1 : Nat) : Int) * E.1 = (j : Int) * E.1 + E.1 := by
      have h1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := rfl
      rw [h1, Int.add_mul, Int.one_mul]
    omega
  · funext i
    change (D.2 i - (j : Int) * E.2 i) - E.2 i = D.2 i - ((j + 1 : Nat) : Int) * E.2 i
    have hj : ((j + 1 : Nat) : Int) * E.2 i = (j : Int) * E.2 i + E.2 i := by
      have h1 : ((j + 1 : Nat) : Int) = (j : Int) + 1 := rfl
      rw [h1, Int.add_mul, Int.one_mul]
    omega

private theorem picSub_scale_eq (r : Nat) (n : Int) (D E : Pic r) :
    picSub (picScale n D) (picScale n E) = picScale n (picSub D E) := by
  apply Prod.ext
  · change n * D.1 - n * E.1 = n * (D.1 - E.1)
    rw [Int.mul_sub]
  · funext i
    change n * D.2 i - n * E.2 i = n * (D.2 i - E.2 i)
    rw [Int.mul_sub]

private theorem picAdd_sub_cancel (r : Nat) (D E : Pic r) :
    picAdd (picSub D E) E = D := by
  apply Prod.ext
  · change (D.1 - E.1) + E.1 = D.1
    omega
  · funext i
    change (D.2 i - E.2 i) + E.2 i = D.2 i
    omega

private theorem peel_minus_one {r : Nat} {IsEff : Pic r → Prop} {minusOnes : List (Pic r)}
    (hBaseLocus : ∀ D E, IsEff D → E ∈ minusOnes → inter r D E < 0 → IsEff (picSub D E))
    {D E : Pic r} (hE_mem : E ∈ minusOnes) (hE_self : inter r E E = -1)
    (hDE : inter r D E < 0) {n : Nat} (hEff : IsEff (picScale (n : Int) D)) :
    ∀ j : Nat, j ≤ n → IsEff (picSub (picScale (n : Int) D) (picScale (j : Int) E))
  | 0, _ => by
      change IsEff (picSub (picScale (n : Int) D) (picScale 0 E))
      rw [picSub_zero_scale]
      exact hEff
  | j + 1, hj => by
      have ih := peel_minus_one hBaseLocus hE_mem hE_self hDE hEff j (by omega)
      have hneg : inter r (picSub (picScale (n : Int) D) (picScale (j : Int) E)) E < 0 := by
        rw [inter_sub_left, inter_scale_left, inter_scale_left, hE_self]
        have h1 : (n : Int) * inter r D E ≤ (n : Int) * (-1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have hstep := hBaseLocus _ E ih hE_mem hneg
      rw [picSub_succ_scale] at hstep
      exact hstep

private theorem del_pezzo_peeling_sat (r : Nat) (IsEff : Pic r → Prop)
    (minusOnes : List (Pic r))
    (hEff_add : ∀ D1 D2, IsEff D1 → IsEff D2 → IsEff (picAdd D1 D2))
    (hEff_antiK : ∀ D, IsEff D → 0 ≤ inter r (antiK r) D)
    (hMinusOne : ∀ E ∈ minusOnes, IsEff E ∧ inter r E E = -1 ∧ inter r (antiK r) E = 1)
    (hBaseLocus : ∀ D E, IsEff D → E ∈ minusOnes → inter r D E < 0 → IsEff (picSub D E))
    (hNefEff : ∀ D, (∀ E ∈ minusOnes, 0 ≤ inter r D E) →
      (∃ n : Nat, 0 < n ∧ IsEff (picScale (n : Int) D)) → IsEff D) :
    ∀ (D : Pic r) (n : Nat), 0 < n → IsEff (picScale (n : Int) D) → IsEff D := by
  have hstrong : ∀ k : Nat, ∀ D : Pic r, inter r (antiK r) D = (k : Int) →
      ∀ n : Nat, 0 < n → IsEff (picScale (n : Int) D) → IsEff D := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih D hk n hn hEff
    rcases list_dec_neg r D minusOnes with ⟨E, hEmem, hDE⟩ | hnef
    · rcases hMinusOne E hEmem with ⟨hE_eff, hE_self, hE_antiK⟩
      have hpeeled := peel_minus_one hBaseLocus hEmem hE_self hDE hEff n (Nat.le_refl n)
      rw [picSub_scale_eq] at hpeeled
      have hanti_sub : inter r (antiK r) (picSub D E) = (k : Int) - 1 := by
        rw [inter_sub_right, hk, hE_antiK]
      have hsub_nn : 0 ≤ inter r (antiK r) (picSub D E) := by
        have h1 := hEff_antiK _ hpeeled
        rw [inter_scale_right] at h1
        exact pic_nonneg_of_pos_mul n hn _ h1
      have hk_pos : 0 < k := by omega
      have hk_sub : inter r (antiK r) (picSub D E) = ((k - 1 : Nat) : Int) := by omega
      have hsub_eff : IsEff (picSub D E) := ih (k - 1) (by omega) (picSub D E) hk_sub n hn hpeeled
      have hadd := hEff_add (picSub D E) E hsub_eff hE_eff
      rw [picAdd_sub_cancel] at hadd
      exact hadd
    · exact hNefEff D hnef ⟨n, hn, hEff⟩
  intro D n hn hEff
  have hanti_nn : 0 ≤ inter r (antiK r) D := by
    have h1 := hEff_antiK _ hEff
    rw [inter_scale_right] at h1
    exact pic_nonneg_of_pos_mul n hn _ h1
  exact hstrong (Int.toNat (inter r (antiK r) D)) D (by omega) n hn hEff

-- ============================================================================
-- Section 6: Main Solution
-- ============================================================================

theorem solution :
    (inter 5 (antiK 5) (antiK 5) = 4 ∧
     (∀ i : Fin 4, inter 5 (root4A1 i) (root4A1 i) = -2 ∧
                   inter 5 (antiK 5) (root4A1 i) = 0) ∧
     (∀ i j : Fin 4, i ≠ j → inter 5 (root4A1 i) (root4A1 j) = 0) ∧
     (inter 5 (antiK 5) counterDiv = 0 ∧ inter 5 counterDiv counterDiv = -2) ∧
     (∀ k : Nat, In4A1Cone (picScale ((2 * k : Nat) : Int) counterDiv)) ∧
     (∀ k : Nat, ¬ In4A1Span (picScale ((2 * k + 1 : Nat) : Int) counterDiv)) ∧
     (∀ C : Pic 5, inter 5 (antiK 5) C = 0 → C ≠ picZero 5 →
       inter 5 C C ≤ -2 ∧ ∃ t : Int, inter 5 C C = 2 * t)) ∧
    (InNonSatMonoid (0, 2) ∧ ¬ InNonSatMonoid (0, 1)) ∧
    (∀ (r : Nat) (D : Pic r),
      (∃ t : Int, inter r D D + inter r (antiK r) D = 2 * t) ∧
      (0 ≤ inter r D D → 0 ≤ inter r (antiK r) D →
        1 ≤ 1 + (inter r D D + inter r (antiK r) D) / 2)) ∧
    ((∀ (d : Int) (n : Nat), 0 < n → 0 ≤ (n : Int) * d → 0 ≤ d) ∧
     (∀ (D : Int × Int) (n : Nat), 0 < n →
       IsEffP1P1 ((n : Int) * D.1, (n : Int) * D.2) → IsEffP1P1 D) ∧
     (∀ (D : Pic 1) (n : Nat), 0 < n → IsEffF1 (picScale (n : Int) D) → IsEffF1 D) ∧
     (∀ (r : Nat) (IsEff : Pic r → Prop) (minusOnes : List (Pic r)),
       (∀ D1 D2, IsEff D1 → IsEff D2 → IsEff (picAdd D1 D2)) →
       (∀ D, IsEff D → 0 ≤ inter r (antiK r) D) →
       (∀ E ∈ minusOnes, IsEff E ∧ inter r E E = -1 ∧ inter r (antiK r) E = 1) →
       (∀ D E, IsEff D → E ∈ minusOnes → inter r D E < 0 → IsEff (picSub D E)) →
       (∀ D, (∀ E ∈ minusOnes, 0 ≤ inter r D E) →
             (∃ n : Nat, 0 < n ∧ IsEff (picScale (n : Int) D)) → IsEff D) →
       ∀ (D : Pic r) (n : Nat), 0 < n → IsEff (picScale (n : Int) D) → IsEff D)) :=
  ⟨⟨antiK5_self, root4A1_self_and_antiK, root4A1_disjoint, counterDiv_invariants,
    counterDiv_even_in_cone, counterDiv_odd_not_in_span, hodge_index_orth_antiK5⟩,
   non_saturated_monoid_example,
   riemann_roch_part,
   ⟨sat_P2, sat_P1P1, sat_F1, del_pezzo_peeling_sat⟩⟩

end OMA.P_mo_264553

theorem OMA.solution : type_of% @OMA.S_mo_264553.main :=
  OMA.P_mo_264553.solution
