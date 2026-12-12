import OMAStatements.S_mo_351456
import Mathlib
-- Credit: @pankajarm

namespace OMA.X351456

open OMA.S_mo_351456

/-- Indicator of a vertex. -/
def dlt {R : Type} [DecidableEq R] (w v : Vertex R) : Int := if w = v then 1 else 0

lemma bdry1_nil {R : Type} [CommRing R] [DecidableEq R] (w : Vertex R) :
    bdry1 ([] : List (Int × (R × R × R))) w = 0 := rfl

lemma bdry1_cons {R : Type} [CommRing R] [DecidableEq R] (c : Int) (e : R × R × R)
    (l : List (Int × (R × R × R))) (w : Vertex R) :
    bdry1 ((c, e) :: l) w = c * dlt w (Sum.inl (d1Map e)) - c * dlt w (Sum.inr (d2Map e))
      + bdry1 l w := by
  simp only [bdry1, dlt]
  split_ifs <;> ring

lemma bdry1_append {R : Type} [CommRing R] [DecidableEq R]
    (l1 l2 : List (Int × (R × R × R))) (w : Vertex R) :
    bdry1 (l1 ++ l2) w = bdry1 l1 w + bdry1 l2 w := by
  induction l1 with
  | nil => simp [bdry1_nil]
  | cons p l ih =>
    obtain ⟨c, e⟩ := p
    rw [List.cons_append, bdry1_cons, bdry1_cons, ih]
    ring

/-- Scaling a 1-chain. -/
def scl {R : Type} (n : Int) (l : List (Int × (R × R × R))) : List (Int × (R × R × R)) :=
  l.map (fun p => (n * p.1, p.2))

lemma bdry1_scl {R : Type} [CommRing R] [DecidableEq R] (n : Int)
    (l : List (Int × (R × R × R))) (w : Vertex R) :
    bdry1 (scl n l) w = n * bdry1 l w := by
  induction l with
  | nil => simp [scl, bdry1_nil]
  | cons p l ih =>
    obtain ⟨c, e⟩ := p
    have : scl n ((c, e) :: l) = (n * c, e) :: scl n l := rfl
    rw [this, bdry1_cons, bdry1_cons, ih]
    ring

/-- Path from `inr (0, y)` to `inr (0, 0)`. -/
def qpath {R : Type} [CommRing R] (y : R) : List (Int × (R × R × R)) :=
  [(-1, (0, 0, y)), (1, (1, 0, y)), (-1, (1, y, y)), (1, (0, y, 0))]

/-- Path from a vertex to `inr (0, 0)`. -/
def vpath {R : Type} [CommRing R] : Vertex R → List (Int × (R × R × R))
  | Sum.inl (b, y) => (1, (0, b, y)) :: qpath y
  | Sum.inr (a, c) => (-1, (a, 0, c)) :: (1, (0, 0, c)) :: qpath c

lemma bdry1_qpath {R : Type} [CommRing R] [DecidableEq R] (y : R) (w : Vertex R) :
    bdry1 (qpath y) w = dlt w (Sum.inr (0, y)) - dlt w (Sum.inr (0, 0)) := by
  simp only [qpath, bdry1_cons, bdry1_nil, d1Map, d2Map]
  simp only [zero_mul, sub_zero, one_mul, sub_self]
  ring

lemma bdry1_vpath {R : Type} [CommRing R] [DecidableEq R] (v w : Vertex R) :
    bdry1 (vpath v) w = dlt w v - dlt w (Sum.inr (0, 0)) := by
  rcases v with ⟨b, y⟩ | ⟨a, c⟩
  · simp only [vpath, bdry1_cons, bdry1_qpath, d1Map, d2Map, zero_mul, sub_zero]
    ring
  · simp only [vpath, bdry1_cons, bdry1_qpath, d1Map, d2Map, sub_zero, mul_zero]
    ring

/-- Chain bounding a 0-chain (up to augmentation). -/
def chn {R : Type} [CommRing R] : List (Int × Vertex R) → List (Int × (R × R × R))
  | [] => []
  | (n, v) :: rest => scl n (vpath v) ++ chn rest

lemma bdry1_chn {R : Type} [CommRing R] [DecidableEq R] (z : List (Int × Vertex R))
    (w : Vertex R) :
    bdry1 (chn z) w = eval0 z w - aug0 z * dlt w (Sum.inr (0, 0)) := by
  induction z with
  | nil => simp [chn, bdry1_nil, eval0, aug0]
  | cons p z ih =>
    obtain ⟨n, v⟩ := p
    simp only [chn, bdry1_append, bdry1_scl, bdry1_vpath, ih, eval0, aug0, dlt]
    split_ifs <;> ring

lemma u12_00 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 0 0 = 1 := rfl

lemma u12_01 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 0 1 = 0 := rfl

lemma u12_02 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 0 2 = 0 := rfl

lemma u12_10 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 1 0 = a := rfl

lemma u12_11 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 1 1 = 1 := rfl

lemma u12_12 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 1 2 = 0 := rfl

lemma u12_20 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 2 0 = c := rfl

lemma u12_21 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 2 1 = b := rfl

lemma u12_22 {R : Type} [CommRing R] (a b c : R) : u12Mat a b c 2 2 = 1 := rfl

lemma part1 : ∀ (R : Type) [CommRing R] (a b c : R),
      mat3Mul (u1Mat b (c - a * b)) (p1Mat a) = u12Mat a b c ∧
      mat3Mul (u2Mat a c) (p2Mat b) = u12Mat a b c ∧
      (∀ (b' y' : R) (P : Mat3 R),
        P ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 →
        P ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 →
        P ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 →
        mat3Mul (u1Mat b' y') P = u12Mat a b c →
        b' = b ∧ y' = c - a * b) ∧
      (∀ (a' c' : R) (P : Mat3 R),
        P ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 →
        P ⟨0, by decide⟩ ⟨1, by decide⟩ = 0 →
        P ⟨0, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨1, by decide⟩ ⟨1, by decide⟩ = 1 →
        P ⟨1, by decide⟩ ⟨2, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨0, by decide⟩ = 0 →
        P ⟨2, by decide⟩ ⟨2, by decide⟩ = 1 →
        mat3Mul (u2Mat a' c') P = u12Mat a b c →
        a' = a ∧ c' = c) := by
  intro R _ a b c
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [mat3Mul, u1Mat, p1Mat, Fin.isValue, u12_00, u12_01, u12_02, u12_10, u12_11, u12_12, u12_20, u12_21, u12_22] <;> ring
  · funext i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> simp [mat3Mul, u2Mat, p2Mat, Fin.isValue, u12_00, u12_01, u12_02, u12_10, u12_11, u12_12, u12_20, u12_21, u12_22]
  · intro b' y' P h00 h01 h02 h11 h12 h20 h21 h22 h
    have e21 := congrFun (congrFun h ⟨2, by decide⟩) ⟨1, by decide⟩
    have e20 := congrFun (congrFun h ⟨2, by decide⟩) ⟨0, by decide⟩
    have e10 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    simp only [mat3Mul, u1Mat, u12Mat] at e21 e20 e10
    rw [h01, h11, h21] at e21
    rw [h00, h20] at e20
    rw [h00, h20] at e10
    simp at e21 e20 e10
    refine ⟨e21, ?_⟩
    rw [← e20, ← e10, e21]
    ring
  · intro a' c' P h00 h01 h02 h10 h11 h12 h20 h22 h
    have e20 := congrFun (congrFun h ⟨2, by decide⟩) ⟨0, by decide⟩
    have e10 := congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
    simp only [mat3Mul, u2Mat, u12Mat] at e20 e10
    rw [h00, h10, h20] at e20 e10
    simp at e20 e10
    exact ⟨e10, e20⟩

lemma part2 : ∀ (R : Type) [CommRing R] [DecidableEq R] (z : List (Int × Vertex R)),
      aug0 z = 0 →
      ∃ ch : List (Int × (R × R × R)), ∀ v : Vertex R, bdry1 ch v = eval0 z v := by
  intro R _ _ z hz
  refine ⟨chn z, fun v => ?_⟩
  rw [bdry1_chn, hz]
  ring

lemma girth : ∀ (R : Type) [CommRing R],
        (∀ x y : R, x * y = 0 → x = 0 ∨ y = 0) →
        ∀ (a₁ a₂ b₁ b₂ c₁ c₂ y₁ y₂ : R),
          y₁ = c₁ - a₁ * b₁ →
          y₂ = c₁ - a₁ * b₂ →
          y₂ = c₂ - a₂ * b₂ →
          y₁ = c₂ - a₂ * b₁ →
          a₁ = a₂ ∨ b₁ = b₂ := by
  intro R _ hd a₁ a₂ b₁ b₂ c₁ c₂ y₁ y₂ h1 h2 h3 h4
  have : (a₁ - a₂) * (b₂ - b₁) = 0 := by
    linear_combination h2 - h3 - h1 + h4
  rcases hd _ _ this with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact (sub_eq_zero.mp h).symm

lemma six : ∀ (R : Type) [CommRing R] [DecidableEq R],
        (1 : R) ≠ 0 → (2 : R) ≠ 0 →
        (∀ v : Vertex R, bdry1 (uniformSixCycle (R := R)) v = 0) ∧
        eval1 (uniformSixCycle (R := R)) (0, 0, 0) = 1 := by
  intro R _ _ h1 h2
  refine ⟨fun v => ?_, ?_⟩
  · simp only [uniformSixCycle, bdry1_cons, bdry1_nil, d1Map, d2Map]
    have e1 : (1 : R) - -1 = 2 := by ring
    have e2 : (0 : R) - 2 * -1 = 2 := by ring
    simp only [zero_mul, one_mul, mul_zero, sub_self, e1, e2]
    ring
  · have hm : (-1 : R) ≠ 0 := neg_ne_zero.mpr h1
    simp [uniformSixCycle, eval1, Prod.ext_iff, h1.symm, h2.symm, hm.symm]

theorem full : type_of% @OMA.S_mo_351456.main := by
  refine ⟨part1, part2, ⟨girth, six, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    revert v
    decide
  · decide
  · decide
  · intro q; ring
  · intro q hq; nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq)]
  · norm_num
  · norm_num

end OMA.X351456

theorem OMA.solution : type_of% @OMA.S_mo_351456.main := OMA.X351456.full
