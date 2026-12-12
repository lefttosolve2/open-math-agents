import OMAStatements.S_mo_89075

namespace OMA.P_mo_89075

open OMA.S_mo_89075

/-! ## Section 1: Basic Commutative Ring & `sum4` Lemmas -/

section RingLemmas

variable {R : Type} (r : CommRingData R)

private theorem r_add_zero (a : R) : r.add a r.zero = a := by
  rw [r.add_comm, r.zero_add]

private theorem r_add_right_neg (a : R) : r.add a (r.neg a) = r.zero := by
  rw [r.add_comm, r.add_left_neg]

private theorem r_add_left_cancel {a b c : R} (h : r.add a b = r.add a c) : b = c := by
  have h1 : r.add (r.neg a) (r.add a b) = r.add (r.neg a) (r.add a c) := by rw [h]
  rw [← r.add_assoc, ← r.add_assoc, r.add_left_neg, r.zero_add, r.zero_add] at h1
  exact h1

private theorem r_mul_one (a : R) : r.mul a r.one = a := by
  rw [r.mul_comm, r.one_mul]

private theorem r_right_distrib (a b c : R) :
    r.mul (r.add a b) c = r.add (r.mul a c) (r.mul b c) := by
  rw [r.mul_comm, r.left_distrib, r.mul_comm c a, r.mul_comm c b]

private theorem r_mul_zero (a : R) : r.mul a r.zero = r.zero := by
  apply r_add_left_cancel r (a := r.mul a r.zero)
  rw [← r.left_distrib, r.zero_add, r_add_zero]

private theorem r_zero_mul (a : R) : r.mul r.zero a = r.zero := by
  rw [r.mul_comm, r_mul_zero]

private theorem r_neg_unique {a b : R} (h : r.add a b = r.zero) : b = r.neg a := by
  apply r_add_left_cancel r (a := a)
  rw [h, r_add_right_neg]

private theorem r_neg_zero : r.neg r.zero = r.zero := by
  symm; exact r_neg_unique r (r.zero_add r.zero)

private theorem r_neg_neg (a : R) : r.neg (r.neg a) = a := by
  symm; exact r_neg_unique r (r.add_left_neg a)

private theorem r_neg_inj {a b : R} (h : r.neg a = r.neg b) : a = b := by
  have h1 : r.neg (r.neg a) = r.neg (r.neg b) := by rw [h]
  rw [r_neg_neg, r_neg_neg] at h1
  exact h1

private theorem r_mul_neg (a b : R) : r.mul a (r.neg b) = r.neg (r.mul a b) := by
  apply r_neg_unique r
  rw [← r.left_distrib, r_add_right_neg, r_mul_zero]

private theorem r_neg_mul (a b : R) : r.mul (r.neg a) b = r.neg (r.mul a b) := by
  rw [r.mul_comm, r_mul_neg, r.mul_comm]

private theorem r_neg_add (a b : R) : r.neg (r.add a b) = r.add (r.neg a) (r.neg b) := by
  symm
  apply r_neg_unique r
  rw [r.add_assoc, ← r.add_assoc b (r.neg a) (r.neg b), r.add_comm b (r.neg a),
      r.add_assoc (r.neg a) b (r.neg b), r_add_right_neg, r_add_zero, r_add_right_neg]

private theorem r_sub_self (a : R) : r.sub a a = r.zero :=
  r_add_right_neg r a

private theorem r_sub_zero (a : R) : r.sub a r.zero = a := by
  unfold CommRingData.sub
  rw [r_neg_zero, r_add_zero]

private theorem r_zero_sub (a : R) : r.sub r.zero a = r.neg a := by
  unfold CommRingData.sub
  rw [r.zero_add]

private theorem r_neg_sub (a b : R) : r.neg (r.sub a b) = r.sub b a := by
  unfold CommRingData.sub
  rw [r_neg_add, r_neg_neg, r.add_comm]

private theorem r_add4_swap (a b c d : R) :
    r.add (r.add a b) (r.add c d) = r.add (r.add a c) (r.add b d) := by
  rw [r.add_assoc, ← r.add_assoc b c d, r.add_comm b c, r.add_assoc c b d, ← r.add_assoc]

private theorem r_eq_zero_of_two_mul_zero (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    {x : R} (hx : r.add x x = r.zero) : x = r.zero := by
  have h1 : r.mul r.two x = r.zero := by
    unfold CommRingData.two
    rw [r_right_distrib, r.one_mul, hx]
  calc
    x = r.mul r.one x := (r.one_mul x).symm
    _ = r.mul (r.mul inv2 r.two) x := by rw [r.mul_comm inv2 r.two, h2]
    _ = r.mul inv2 (r.mul r.two x) := r.mul_assoc _ _ _
    _ = r.mul inv2 r.zero := by rw [h1]
    _ = r.zero := r_mul_zero r inv2

private theorem r_eq_of_neg_eq (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    {x : R} (hx : r.neg x = x) : x = r.zero := by
  apply r_eq_zero_of_two_mul_zero r inv2 h2
  have h : r.add (r.neg x) x = r.zero := r.add_left_neg x
  rw [hx] at h
  exact h

private theorem r_half_add_half (inv2 : R) (h2 : r.mul r.two inv2 = r.one) (x : R) :
    r.add (r.mul inv2 x) (r.mul inv2 x) = x := by
  calc
    r.add (r.mul inv2 x) (r.mul inv2 x)
        = r.mul (r.add inv2 inv2) x := (r_right_distrib r inv2 inv2 x).symm
    _ = r.mul (r.mul r.two inv2) x := by
          congr 1
          unfold CommRingData.two
          rw [r_right_distrib, r.one_mul]
    _ = x := by rw [h2, r.one_mul]

private theorem r_half_add_sub (inv2 : R) (h2 : r.mul r.two inv2 = r.one) (x y : R) :
    r.add (r.mul inv2 (r.add x y)) (r.mul inv2 (r.sub x y)) = x := by
  rw [← r.left_distrib]
  unfold CommRingData.sub
  rw [r_add4_swap, r_add_right_neg, r_add_zero, r.left_distrib]
  exact r_half_add_half r inv2 h2 x

private theorem r_two_mul_ne_zero (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    {x : R} (hx : x ≠ r.zero) : r.mul r.two x ≠ r.zero := by
  intro h
  apply hx
  calc
    x = r.mul r.one x := (r.one_mul x).symm
    _ = r.mul (r.mul inv2 r.two) x := by rw [r.mul_comm inv2 r.two, h2]
    _ = r.mul inv2 (r.mul r.two x) := r.mul_assoc _ _ _
    _ = r.zero := by rw [h, r_mul_zero]

private theorem sum4_add (f g : Fin 4 → R) :
    sum4 r (fun i => r.add (f i) (g i)) = r.add (sum4 r f) (sum4 r g) := by
  unfold sum4
  rw [r_add4_swap r (f ⟨0, by decide⟩) (g ⟨0, by decide⟩) (f ⟨1, by decide⟩) (g ⟨1, by decide⟩),
      r_add4_swap r (f ⟨2, by decide⟩) (g ⟨2, by decide⟩) (f ⟨3, by decide⟩) (g ⟨3, by decide⟩),
      r_add4_swap]

private theorem sum4_neg (f : Fin 4 → R) :
    sum4 r (fun i => r.neg (f i)) = r.neg (sum4 r f) := by
  unfold sum4
  rw [r_neg_add, r_neg_add, r_neg_add]

private theorem sum4_mul_left (c : R) (f : Fin 4 → R) :
    sum4 r (fun i => r.mul c (f i)) = r.mul c (sum4 r f) := by
  unfold sum4
  rw [← r.left_distrib, ← r.left_distrib, ← r.left_distrib]

private theorem sum4_mul_right (f : Fin 4 → R) (c : R) :
    sum4 r (fun i => r.mul (f i) c) = r.mul (sum4 r f) c := by
  unfold sum4
  rw [← r_right_distrib, ← r_right_distrib, ← r_right_distrib]

private theorem sum4_swap (F : Fin 4 → Fin 4 → R) :
    sum4 r (fun i => sum4 r (fun j => F i j)) =
    sum4 r (fun j => sum4 r (fun i => F i j)) := by
  unfold sum4
  dsimp only
  rw [r_add4_swap r (r.add (F ⟨0, by decide⟩ ⟨0, by decide⟩) (F ⟨0, by decide⟩ ⟨1, by decide⟩)),
      r_add4_swap r (r.add (F ⟨2, by decide⟩ ⟨0, by decide⟩) (F ⟨2, by decide⟩ ⟨1, by decide⟩)),
      r_add4_swap]
  congr 1
  · rw [r_add4_swap r (F ⟨0, by decide⟩ ⟨0, by decide⟩),
        r_add4_swap r (F ⟨2, by decide⟩ ⟨0, by decide⟩),
        r_add4_swap]
  · rw [r_add4_swap r (F ⟨0, by decide⟩ ⟨2, by decide⟩),
        r_add4_swap r (F ⟨2, by decide⟩ ⟨2, by decide⟩),
        r_add4_swap]

private theorem sum4_congr (f g : Fin 4 → R) (h : ∀ i, f i = g i) :
    sum4 r f = sum4 r g := by
  unfold sum4
  rw [h ⟨0, by decide⟩, h ⟨1, by decide⟩, h ⟨2, by decide⟩, h ⟨3, by decide⟩]

private theorem sum4_zero : sum4 r (fun _ => r.zero) = r.zero := by
  unfold sum4
  dsimp only
  rw [r.zero_add, r.zero_add]

private theorem fin4_cases {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i := by
  intro ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | _ + 4, hv => exact False.elim (by omega)

end RingLemmas

/-! ## Section 2: `4 × 4` Matrix Algebra & Symplectic Form `J` -/

section Mat4Lemmas

variable {R : Type} (r : CommRingData R)

private theorem mat4Add_comm (A B : Mat4 R) : mat4Add r A B = mat4Add r B A := by
  funext i j; exact r.add_comm _ _

private theorem mat4Add_zero_right (A : Mat4 R) : mat4Add r A (mat4Zero r) = A := by
  funext i j; exact r_add_zero r _

private theorem mat4Neg_neg (A : Mat4 R) : mat4Neg r (mat4Neg r A) = A := by
  funext i j; exact r_neg_neg r _

private theorem mat4Neg_add (A B : Mat4 R) :
    mat4Neg r (mat4Add r A B) = mat4Add r (mat4Neg r A) (mat4Neg r B) := by
  funext i j; exact r_neg_add r _ _

private theorem mat4Neg_sub (A B : Mat4 R) :
    mat4Neg r (mat4Sub r A B) = mat4Sub r B A := by
  funext i j; exact r_neg_sub r _ _

private theorem mat4Neg_smul (c : R) (A : Mat4 R) :
    mat4Neg r (mat4Smul r c A) = mat4Smul r c (mat4Neg r A) := by
  funext i j; exact (r_mul_neg r _ _).symm

private theorem mat4Trans_add (A B : Mat4 R) :
    mat4Trans (mat4Add r A B) = mat4Add r (mat4Trans A) (mat4Trans B) := rfl

private theorem mat4Trans_neg (A : Mat4 R) :
    mat4Trans (mat4Neg r A) = mat4Neg r (mat4Trans A) := rfl

private theorem mat4Trans_sub (A B : Mat4 R) :
    mat4Trans (mat4Sub r A B) = mat4Sub r (mat4Trans A) (mat4Trans B) := rfl

private theorem mat4Trans_smul (c : R) (A : Mat4 R) :
    mat4Trans (mat4Smul r c A) = mat4Smul r c (mat4Trans A) := rfl

private theorem mat4Mul_assoc (A B C : Mat4 R) :
    mat4Mul r (mat4Mul r A B) C = mat4Mul r A (mat4Mul r B C) := by
  funext i j
  unfold mat4Mul
  calc
    sum4 r (fun k => r.mul (sum4 r (fun l => r.mul (A i l) (B l k))) (C k j))
        = sum4 r (fun k => sum4 r (fun l => r.mul (r.mul (A i l) (B l k)) (C k j))) := by
          apply sum4_congr; intro k; exact (sum4_mul_right r _ _).symm
    _ = sum4 r (fun l => sum4 r (fun k => r.mul (r.mul (A i l) (B l k)) (C k j))) :=
          sum4_swap r _
    _ = sum4 r (fun l => sum4 r (fun k => r.mul (A i l) (r.mul (B l k) (C k j)))) := by
          apply sum4_congr; intro l; apply sum4_congr; intro k; exact r.mul_assoc _ _ _
    _ = sum4 r (fun l => r.mul (A i l) (sum4 r (fun k => r.mul (B l k) (C k j)))) := by
          apply sum4_congr; intro l; exact sum4_mul_left r _ _

private theorem mat4Mul_id_left (A : Mat4 R) : mat4Mul r (mat4Id r) A = A := by
  funext i j
  revert i
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [mat4Mul, mat4Id, sum4, r.one_mul, r_zero_mul, r.zero_add, r_add_zero]

private theorem mat4Mul_id_right (A : Mat4 R) : mat4Mul r A (mat4Id r) = A := by
  funext i j
  revert j
  refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [mat4Mul, mat4Id, sum4, r_mul_one, r_mul_zero, r.zero_add, r_add_zero]

private theorem mat4Mul_zero_left (A : Mat4 R) : mat4Mul r (mat4Zero r) A = mat4Zero r := by
  funext i j
  unfold mat4Mul mat4Zero
  simp only [r_zero_mul, sum4_zero]

private theorem mat4Mul_zero_right (A : Mat4 R) : mat4Mul r A (mat4Zero r) = mat4Zero r := by
  funext i j
  unfold mat4Mul mat4Zero
  simp only [r_mul_zero, sum4_zero]

private theorem mat4Mul_add_left (A B C : Mat4 R) :
    mat4Mul r (mat4Add r A B) C = mat4Add r (mat4Mul r A C) (mat4Mul r B C) := by
  funext i j
  unfold mat4Mul mat4Add
  rw [← sum4_add]
  apply sum4_congr; intro k; exact r_right_distrib r _ _ _

private theorem mat4Mul_add_right (A B C : Mat4 R) :
    mat4Mul r A (mat4Add r B C) = mat4Add r (mat4Mul r A B) (mat4Mul r A C) := by
  funext i j
  unfold mat4Mul mat4Add
  rw [← sum4_add]
  apply sum4_congr; intro k; exact r.left_distrib _ _ _

private theorem mat4Mul_neg_left (A B : Mat4 R) :
    mat4Mul r (mat4Neg r A) B = mat4Neg r (mat4Mul r A B) := by
  funext i j
  unfold mat4Mul mat4Neg
  rw [← sum4_neg]
  apply sum4_congr; intro k; exact r_neg_mul r _ _

private theorem mat4Mul_neg_right (A B : Mat4 R) :
    mat4Mul r A (mat4Neg r B) = mat4Neg r (mat4Mul r A B) := by
  funext i j
  unfold mat4Mul mat4Neg
  rw [← sum4_neg]
  apply sum4_congr; intro k; exact r_mul_neg r _ _

private theorem mat4Mul_sub_left (A B C : Mat4 R) :
    mat4Mul r (mat4Sub r A B) C = mat4Sub r (mat4Mul r A C) (mat4Mul r B C) := by
  change mat4Mul r (mat4Add r A (mat4Neg r B)) C =
    mat4Add r (mat4Mul r A C) (mat4Neg r (mat4Mul r B C))
  rw [mat4Mul_add_left, mat4Mul_neg_left]

private theorem mat4Mul_sub_right (A B C : Mat4 R) :
    mat4Mul r A (mat4Sub r B C) = mat4Sub r (mat4Mul r A B) (mat4Mul r A C) := by
  change mat4Mul r A (mat4Add r B (mat4Neg r C)) =
    mat4Add r (mat4Mul r A B) (mat4Neg r (mat4Mul r A C))
  rw [mat4Mul_add_right, mat4Mul_neg_right]

private theorem mat4Mul_smul_left (c : R) (A B : Mat4 R) :
    mat4Mul r (mat4Smul r c A) B = mat4Smul r c (mat4Mul r A B) := by
  funext i j
  unfold mat4Mul mat4Smul
  rw [← sum4_mul_left]
  apply sum4_congr; intro k; exact r.mul_assoc _ _ _

private theorem mat4Mul_smul_right (c : R) (A B : Mat4 R) :
    mat4Mul r A (mat4Smul r c B) = mat4Smul r c (mat4Mul r A B) := by
  funext i j
  unfold mat4Mul mat4Smul
  rw [← sum4_mul_left]
  apply sum4_congr; intro k
  rw [← r.mul_assoc, r.mul_comm (A i k) c, r.mul_assoc]

private theorem mat4Smul_smul (a b : R) (A : Mat4 R) :
    mat4Smul r a (mat4Smul r b A) = mat4Smul r (r.mul a b) A := by
  funext i j; exact (r.mul_assoc _ _ _).symm

private theorem mat4Smul_zero (c : R) : mat4Smul r c (mat4Zero r) = mat4Zero r := by
  funext i j; exact r_mul_zero r c

private theorem mat4Smul_zero_scalar (A : Mat4 R) : mat4Smul r r.zero A = mat4Zero r := by
  funext i j; exact r_zero_mul r (A i j)

private theorem mat4Trans_mul (A B : Mat4 R) :
    mat4Trans (mat4Mul r A B) = mat4Mul r (mat4Trans B) (mat4Trans A) := by
  funext i j
  unfold mat4Trans mat4Mul
  apply sum4_congr; intro k; exact r.mul_comm _ _

private theorem mat4Trace_add (A B : Mat4 R) :
    mat4Trace r (mat4Add r A B) = r.add (mat4Trace r A) (mat4Trace r B) :=
  sum4_add r (fun i => A i i) (fun i => B i i)

private theorem mat4Trace_neg (A : Mat4 R) :
    mat4Trace r (mat4Neg r A) = r.neg (mat4Trace r A) :=
  sum4_neg r (fun i => A i i)

private theorem mat4Trace_sub (A B : Mat4 R) :
    mat4Trace r (mat4Sub r A B) = r.sub (mat4Trace r A) (mat4Trace r B) := by
  change mat4Trace r (mat4Add r A (mat4Neg r B)) = r.add (mat4Trace r A) (r.neg (mat4Trace r B))
  rw [mat4Trace_add, mat4Trace_neg]

private theorem mat4Trace_smul (c : R) (A : Mat4 R) :
    mat4Trace r (mat4Smul r c A) = r.mul c (mat4Trace r A) :=
  sum4_mul_left r c (fun i => A i i)

private theorem mat4Trace_mul_comm (A B : Mat4 R) :
    mat4Trace r (mat4Mul r A B) = mat4Trace r (mat4Mul r B A) := by
  unfold mat4Trace mat4Mul
  rw [sum4_swap]
  apply sum4_congr; intro i
  apply sum4_congr; intro j
  exact r.mul_comm _ _

private theorem J4_trans : mat4Trans (J4 r) = mat4Neg r (J4 r) := by
  funext i j
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [mat4Trans, mat4Neg, J4, r_neg_zero, r_neg_neg]

private theorem J4_sq : mat4Mul r (J4 r) (J4 r) = mat4Neg r (mat4Id r) := by
  funext i j
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp [mat4Mul, mat4Neg, mat4Id, J4, sum4, r.one_mul, r_mul_zero, r_zero_mul,
          r.zero_add, r_add_zero, r_neg_mul, r_mul_neg, r_neg_zero]

end Mat4Lemmas

/-! ## Section 3: Part 1 — Exact `15 = 10 + 5` Decomposition `𝔰𝔩₄ = 𝔰𝔭₄ ⊕ 𝔪₅` -/

section Part1Decomp

variable {R : Type} (r : CommRingData R)

private theorem inSp4_iff_entries (X : Mat4 R) :
    InSp4 r X ↔
      X ⟨3, by decide⟩ ⟨3, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
      X ⟨2, by decide⟩ ⟨2, by decide⟩ = r.neg (X ⟨1, by decide⟩ ⟨1, by decide⟩) ∧
      X ⟨2, by decide⟩ ⟨3, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
      X ⟨1, by decide⟩ ⟨3, by decide⟩ = X ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      X ⟨3, by decide⟩ ⟨2, by decide⟩ = r.neg (X ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
      X ⟨3, by decide⟩ ⟨1, by decide⟩ = X ⟨2, by decide⟩ ⟨0, by decide⟩ := by
  unfold InSp4
  constructor
  · intro h
    have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
    have h02 := congrFun (congrFun h ⟨0, by decide⟩) ⟨2, by decide⟩
    have h03 := congrFun (congrFun h ⟨0, by decide⟩) ⟨3, by decide⟩
    have h12 := congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
    have h13 := congrFun (congrFun h ⟨1, by decide⟩) ⟨3, by decide⟩
    have h23 := congrFun (congrFun h ⟨2, by decide⟩) ⟨3, by decide⟩
    simp only [mat4Mul, mat4Trans, mat4Neg, J4, sum4, r_mul_zero, r_zero_mul, r.zero_add,
               r_add_zero, r_mul_one, r.one_mul, r_mul_neg, r_neg_mul, r_neg_neg] at h01 h02 h03 h12 h13 h23
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact r_neg_inj r (by rw [r_neg_neg]; exact h03.symm)
    · exact r_neg_inj r (by rw [r_neg_neg]; exact h12.symm)
    · exact r_neg_inj r (by rw [r_neg_neg]; exact h13.symm)
    · exact h23.symm
    · exact r_neg_inj r (by rw [r_neg_neg]; exact h02.symm)
    · exact r_neg_inj r h01.symm
  · intro ⟨h33, h22, h23, h13, h32, h31⟩
    funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [mat4Mul, mat4Trans, mat4Neg, J4, sum4, r_mul_zero, r_zero_mul, r.zero_add,
                 r_add_zero, r_mul_one, r.one_mul, r_mul_neg, r_neg_mul, r_neg_neg, r_neg_zero,
                 h33, h22, h23, h13, h32, h31]

private theorem part1_sp4_in_sl4 (X : Mat4 R) (hX : InSp4 r X) : InSl4 r X := by
  obtain ⟨h33, h22, _, _, _, _⟩ := (inSp4_iff_entries r X).mp hX
  unfold InSl4 mat4Trace sum4
  dsimp only
  rw [h33, h22]
  calc
    r.add (r.add (X ⟨0, by decide⟩ ⟨0, by decide⟩) (X ⟨1, by decide⟩ ⟨1, by decide⟩))
          (r.add (r.neg (X ⟨1, by decide⟩ ⟨1, by decide⟩)) (r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩)))
        = r.add (r.add (X ⟨0, by decide⟩ ⟨0, by decide⟩) (r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩)))
                (r.add (X ⟨1, by decide⟩ ⟨1, by decide⟩) (r.neg (X ⟨1, by decide⟩ ⟨1, by decide⟩))) := by
          rw [r.add_comm (r.neg (X ⟨1, by decide⟩ ⟨1, by decide⟩)) (r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩)),
              r_add4_swap]
    _ = r.zero := by rw [r_add_right_neg, r_add_right_neg, r.zero_add]

private theorem part1_sp4OfCoords_mem (c : Fin 10 → R) : InSp4 r (sp4OfCoords r c) := by
  rw [inSp4_iff_entries]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem part1_sp4OfCoords_surj (X : Mat4 R) (hX : InSp4 r X) :
    ∃ c : Fin 10 → R, sp4OfCoords r c = X := by
  obtain ⟨h33, h22, h23, h13, h32, h31⟩ := (inSp4_iff_entries r X).mp hX
  let c : Fin 10 → R := fun i =>
    match i.val with
    | 0 => X ⟨0, by decide⟩ ⟨0, by decide⟩
    | 1 => X ⟨1, by decide⟩ ⟨1, by decide⟩
    | 2 => X ⟨0, by decide⟩ ⟨1, by decide⟩
    | 3 => X ⟨0, by decide⟩ ⟨2, by decide⟩
    | 4 => X ⟨0, by decide⟩ ⟨3, by decide⟩
    | 5 => X ⟨1, by decide⟩ ⟨0, by decide⟩
    | 6 => X ⟨1, by decide⟩ ⟨2, by decide⟩
    | 7 => X ⟨2, by decide⟩ ⟨0, by decide⟩
    | 8 => X ⟨2, by decide⟩ ⟨1, by decide⟩
    | _ => X ⟨3, by decide⟩ ⟨0, by decide⟩
  refine ⟨c, ?_⟩
  funext i j
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [sp4OfCoords, c]
     first | rfl | exact h33.symm | exact h22.symm | exact h23.symm |
             exact h13.symm | exact h32.symm | exact h31.symm)

private theorem part1_sp4OfCoords_inj (c1 c2 : Fin 10 → R)
    (h : sp4OfCoords r c1 = sp4OfCoords r c2) : c1 = c2 := by
  funext ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
  | 1, _ => exact congrFun (congrFun h ⟨1, by decide⟩) ⟨1, by decide⟩
  | 2, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  | 3, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨2, by decide⟩
  | 4, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨3, by decide⟩
  | 5, _ => exact congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
  | 6, _ => exact congrFun (congrFun h ⟨1, by decide⟩) ⟨2, by decide⟩
  | 7, _ => exact congrFun (congrFun h ⟨2, by decide⟩) ⟨0, by decide⟩
  | 8, _ => exact congrFun (congrFun h ⟨2, by decide⟩) ⟨1, by decide⟩
  | 9, _ => exact congrFun (congrFun h ⟨3, by decide⟩) ⟨0, by decide⟩
  | _ + 10, hv => exact False.elim (by omega)

private theorem inM5_entries (inv2 : R) (h2 : r.mul r.two inv2 = r.one) (X : Mat4 R)
    (hX : InM5 r X) :
    X ⟨3, by decide⟩ ⟨3, by decide⟩ = X ⟨0, by decide⟩ ⟨0, by decide⟩ ∧
    X ⟨1, by decide⟩ ⟨1, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    X ⟨2, by decide⟩ ⟨2, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    X ⟨0, by decide⟩ ⟨3, by decide⟩ = r.zero ∧
    X ⟨1, by decide⟩ ⟨2, by decide⟩ = r.zero ∧
    X ⟨2, by decide⟩ ⟨1, by decide⟩ = r.zero ∧
    X ⟨3, by decide⟩ ⟨0, by decide⟩ = r.zero ∧
    X ⟨2, by decide⟩ ⟨3, by decide⟩ = X ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    X ⟨1, by decide⟩ ⟨3, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨2, by decide⟩) ∧
    X ⟨3, by decide⟩ ⟨2, by decide⟩ = X ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    X ⟨3, by decide⟩ ⟨1, by decide⟩ = r.neg (X ⟨2, by decide⟩ ⟨0, by decide⟩) := by
  obtain ⟨htr, hsym⟩ := hX
  have e := fun a b => congrFun (congrFun hsym a) b
  have h00 := e ⟨0, by decide⟩ ⟨0, by decide⟩
  have h01 := e ⟨0, by decide⟩ ⟨1, by decide⟩
  have h02 := e ⟨0, by decide⟩ ⟨2, by decide⟩
  have h03 := e ⟨0, by decide⟩ ⟨3, by decide⟩
  have h11 := e ⟨1, by decide⟩ ⟨1, by decide⟩
  have h12 := e ⟨1, by decide⟩ ⟨2, by decide⟩
  have h13 := e ⟨1, by decide⟩ ⟨3, by decide⟩
  have h22 := e ⟨2, by decide⟩ ⟨2, by decide⟩
  have h23 := e ⟨2, by decide⟩ ⟨3, by decide⟩
  have h33 := e ⟨3, by decide⟩ ⟨3, by decide⟩
  simp only [mat4Mul, mat4Trans, J4, sum4, r_mul_zero, r_zero_mul, r.zero_add,
             r_add_zero, r_mul_one, r.one_mul, r_mul_neg, r_neg_mul] at h00 h01 h02 h03 h11 h12 h13 h22 h23 h33
  have h33_eq : X ⟨3, by decide⟩ ⟨3, by decide⟩ = X ⟨0, by decide⟩ ⟨0, by decide⟩ := h03.symm
  have h22_tmp : X ⟨2, by decide⟩ ⟨2, by decide⟩ = X ⟨1, by decide⟩ ⟨1, by decide⟩ := h12.symm
  have h03z : X ⟨0, by decide⟩ ⟨3, by decide⟩ = r.zero :=
    r_eq_of_neg_eq r inv2 h2 h33.symm
  have h30z : X ⟨3, by decide⟩ ⟨0, by decide⟩ = r.zero :=
    r_eq_of_neg_eq r inv2 h2 h00
  have h12z : X ⟨1, by decide⟩ ⟨2, by decide⟩ = r.zero :=
    r_eq_of_neg_eq r inv2 h2 h22.symm
  have h21z : X ⟨2, by decide⟩ ⟨1, by decide⟩ = r.zero :=
    r_eq_of_neg_eq r inv2 h2 h11
  have h11_eq : X ⟨1, by decide⟩ ⟨1, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩) := by
    unfold InSl4 mat4Trace sum4 at htr
    dsimp only at htr
    rw [h33_eq, h22_tmp, r.add_comm (X ⟨1, by decide⟩ ⟨1, by decide⟩) (X ⟨0, by decide⟩ ⟨0, by decide⟩)] at htr
    have hsum : r.add (X ⟨0, by decide⟩ ⟨0, by decide⟩) (X ⟨1, by decide⟩ ⟨1, by decide⟩) = r.zero := by
      apply r_eq_zero_of_two_mul_zero r inv2 h2
      exact htr
    exact r_neg_unique r hsum
  have h22_eq : X ⟨2, by decide⟩ ⟨2, by decide⟩ = r.neg (X ⟨0, by decide⟩ ⟨0, by decide⟩) :=
    h22_tmp.trans h11_eq
  refine ⟨h33_eq, h11_eq, h22_eq, h03z, h12z, h21z, h30z, h13.symm, ?_, h02.symm, h01.symm⟩
  exact r_neg_inj r (by rw [r_neg_neg]; exact h23.symm)

private theorem part1_m5OfCoords_mem (c : Fin 5 → R) : InM5 r (m5OfCoords r c) := by
  constructor
  · change r.add (r.add (c ⟨0, by decide⟩) (r.neg (c ⟨0, by decide⟩)))
                 (r.add (r.neg (c ⟨0, by decide⟩)) (c ⟨0, by decide⟩)) = r.zero
    rw [r_add_right_neg, r.add_left_neg, r.zero_add]
  · funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [mat4Mul, mat4Trans, J4, sum4, m5OfCoords, r_mul_zero, r_zero_mul,
                 r.zero_add, r_add_zero, r_mul_one, r.one_mul, r_mul_neg, r_neg_mul,
                 r_neg_neg, r_neg_zero]

private theorem part1_m5OfCoords_surj (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (hX : InM5 r X) : ∃ c : Fin 5 → R, m5OfCoords r c = X := by
  obtain ⟨h33, h11, h22, h03, h12, h21, h30, h23, h13, h32, h31⟩ := inM5_entries r inv2 h2 X hX
  let c : Fin 5 → R := fun i =>
    match i.val with
    | 0 => X ⟨0, by decide⟩ ⟨0, by decide⟩
    | 1 => X ⟨0, by decide⟩ ⟨1, by decide⟩
    | 2 => X ⟨0, by decide⟩ ⟨2, by decide⟩
    | 3 => X ⟨1, by decide⟩ ⟨0, by decide⟩
    | _ => X ⟨2, by decide⟩ ⟨0, by decide⟩
  refine ⟨c, ?_⟩
  funext i j
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    (dsimp only [m5OfCoords, c]
     first | rfl | exact h33.symm | exact h11.symm | exact h22.symm | exact h03.symm |
             exact h12.symm | exact h21.symm | exact h30.symm | exact h23.symm |
             exact h13.symm | exact h32.symm | exact h31.symm)

private theorem part1_m5OfCoords_inj (c1 c2 : Fin 5 → R)
    (h : m5OfCoords r c1 = m5OfCoords r c2) : c1 = c2 := by
  funext ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
  | 1, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  | 2, _ => exact congrFun (congrFun h ⟨0, by decide⟩) ⟨2, by decide⟩
  | 3, _ => exact congrFun (congrFun h ⟨1, by decide⟩) ⟨0, by decide⟩
  | 4, _ => exact congrFun (congrFun h ⟨2, by decide⟩) ⟨0, by decide⟩
  | _ + 5, hv => exact False.elim (by omega)

private theorem part1_bracket_sp4_m5 (A B : Mat4 R) (hA : InSp4 r A) (hB : InM5 r B) :
    InM5 r (mat4Bracket r A B) := by
  constructor
  · unfold InSl4 mat4Bracket
    rw [mat4Trace_sub, mat4Trace_mul_comm r A B, r_sub_self]
  · unfold mat4Bracket
    rw [mat4Trans_sub, mat4Trans_mul, mat4Trans_mul, mat4Mul_sub_left, mat4Mul_sub_right,
        mat4Mul_assoc, mat4Mul_assoc, hA, hB.2,
        mat4Mul_neg_right, ← mat4Mul_assoc, hB.2,
        ← mat4Mul_assoc r (mat4Trans A) (J4 r) B, hA, mat4Mul_neg_left,
        mat4Mul_assoc, mat4Mul_assoc]
    change mat4Add r (mat4Neg r (mat4Mul r (J4 r) (mat4Mul r B A)))
                     (mat4Neg r (mat4Neg r (mat4Mul r (J4 r) (mat4Mul r A B)))) =
           mat4Add r (mat4Mul r (J4 r) (mat4Mul r A B))
                     (mat4Neg r (mat4Mul r (J4 r) (mat4Mul r B A)))
    rw [mat4Neg_neg, mat4Add_comm]

private theorem part1_sp4_sq_sym (A : Mat4 R) (hA : InSp4 r A) :
    mat4Mul r (mat4Trans (mat4Mul r A A)) (J4 r) = mat4Mul r (J4 r) (mat4Mul r A A) := by
  rw [mat4Trans_mul, mat4Mul_assoc, hA, mat4Mul_neg_right, ← mat4Mul_assoc, hA,
      mat4Mul_neg_left, mat4Neg_neg, mat4Mul_assoc]

private theorem part1_direct_sum (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (X : Mat4 R) (hX : InSl4 r X) :
    ∃ (A B : Mat4 R), InSp4 r A ∧ InM5 r B ∧ X = mat4Add r A B ∧
      ∀ (A' B' : Mat4 R), InSp4 r A' → InM5 r B' → X = mat4Add r A' B' →
        A' = A ∧ B' = B := by
  let Y : Mat4 R := mat4Mul r (J4 r) (mat4Mul r (mat4Trans X) (J4 r))
  have hYJ : mat4Mul r (mat4Trans Y) (J4 r) = mat4Neg r (mat4Mul r (J4 r) X) := by
    unfold Y
    have hXX : mat4Trans (mat4Trans X) = X := rfl
    rw [mat4Trans_mul, mat4Trans_mul, hXX, J4_trans,
        mat4Mul_neg_left, mat4Mul_neg_left, mat4Mul_neg_right, mat4Neg_neg,
        mat4Mul_assoc, J4_sq, mat4Mul_neg_right, mat4Mul_id_right]
  have hJY : mat4Mul r (J4 r) Y = mat4Neg r (mat4Mul r (mat4Trans X) (J4 r)) := by
    unfold Y
    rw [← mat4Mul_assoc, J4_sq, mat4Mul_neg_left, mat4Mul_id_left]
  let A : Mat4 R := mat4Smul r inv2 (mat4Add r X Y)
  let B : Mat4 R := mat4Smul r inv2 (mat4Sub r X Y)
  have hA : InSp4 r A := by
    unfold InSp4 A
    rw [mat4Trans_smul, mat4Trans_add, mat4Mul_smul_left, mat4Mul_add_left,
        mat4Mul_smul_right, mat4Mul_add_right, hYJ, hJY, mat4Neg_smul, mat4Neg_add,
        mat4Neg_neg, mat4Add_comm]
  have hAB : X = mat4Add r A B := by
    funext i j
    exact (r_half_add_sub r inv2 h2 (X i j) (Y i j)).symm
  have hB : InM5 r B := by
    constructor
    · unfold InSl4
      have htrX : mat4Trace r X = r.add (mat4Trace r A) (mat4Trace r B) := by
        rw [← mat4Trace_add, ← hAB]
      rw [hX, part1_sp4_in_sl4 r A hA, r.zero_add] at htrX
      exact htrX.symm
    · unfold B
      rw [mat4Trans_smul, mat4Trans_sub, mat4Mul_smul_left, mat4Mul_sub_left,
          mat4Mul_smul_right, mat4Mul_sub_right, hYJ, hJY]
      congr 1
      change mat4Add r (mat4Mul r (mat4Trans X) (J4 r)) (mat4Neg r (mat4Neg r (mat4Mul r (J4 r) X))) =
             mat4Add r (mat4Mul r (J4 r) X) (mat4Neg r (mat4Neg r (mat4Mul r (mat4Trans X) (J4 r))))
      rw [mat4Neg_neg, mat4Neg_neg, mat4Add_comm]
  refine ⟨A, B, hA, hB, hAB, ?_⟩
  intro A' B' hA' hB' hEq
  have hAB_eq : mat4Add r A' B' = mat4Add r A B := hEq.symm.trans hAB
  let D : Mat4 R := mat4Sub r A' A
  have hD_eq : D = mat4Sub r B B' := by
    funext i j
    have hij := congrFun (congrFun hAB_eq i) j
    unfold D mat4Sub CommRingData.sub
    apply r_add_left_cancel r (a := A i j)
    apply r_add_left_cancel r (a := B' i j)
    calc
      r.add (B' i j) (r.add (A i j) (r.add (A' i j) (r.neg (A i j))))
          = r.add (B' i j) (A' i j) := by
            rw [r.add_comm (A' i j) (r.neg (A i j)), ← r.add_assoc (A i j), r_add_right_neg, r.zero_add]
      _ = r.add (A i j) (B i j) := by rw [r.add_comm]; exact hij
      _ = r.add (B' i j) (r.add (A i j) (r.add (B i j) (r.neg (B' i j)))) := by
            rw [← r.add_assoc (B' i j) (A i j), r.add_comm (B' i j) (A i j),
                r.add_assoc (A i j) (B' i j), ← r.add_assoc (B' i j) (B i j),
                r.add_comm (B' i j) (B i j), r.add_assoc (B i j) (B' i j),
                r_add_right_neg, r_add_zero]
  have hDsp : InSp4 r D := by
    unfold InSp4 D
    rw [mat4Trans_sub, mat4Mul_sub_left, hA', hA, mat4Mul_sub_right]
    funext i j
    unfold mat4Sub mat4Neg CommRingData.sub
    rw [r_neg_add, r_neg_neg]
  have hDm5 : mat4Mul r (mat4Trans D) (J4 r) = mat4Mul r (J4 r) D := by
    rw [hD_eq, mat4Trans_sub, mat4Mul_sub_left, hB.2, hB'.2, mat4Mul_sub_right]
  have hJD0 : mat4Mul r (J4 r) D = mat4Zero r := by
    have hneg : mat4Neg r (mat4Mul r (J4 r) D) = mat4Mul r (J4 r) D := hDsp.symm.trans hDm5
    funext i j
    exact r_eq_of_neg_eq r inv2 h2 (congrFun (congrFun hneg i) j)
  have hD0 : D = mat4Zero r := by
    have h1 : mat4Mul r (J4 r) (mat4Mul r (J4 r) D) = mat4Zero r := by
      rw [hJD0, mat4Mul_zero_right]
    rw [← mat4Mul_assoc, J4_sq, mat4Mul_neg_left, mat4Mul_id_left] at h1
    funext i j
    exact r_neg_inj r (by unfold mat4Zero; rw [r_neg_zero]; exact congrFun (congrFun h1 i) j)
  have hAA : A' = A := by
    funext i j
    have hij : r.add (A' i j) (r.neg (A i j)) = r.zero := congrFun (congrFun hD0 i) j
    have := r_neg_unique r hij
    exact (r_neg_inj r this).symm
  have hBB : B' = B := by
    funext i j
    have hij := congrFun (congrFun hAB_eq i) j
    rw [hAA] at hij
    exact r_add_left_cancel r hij
  exact ⟨hAA, hBB⟩

end Part1Decomp

/-! ## Section 4: Part 2 — Levi Invariants `dim 𝔪₅^{𝔩'} = 1` vs `dim 𝔪₅^{𝔩} = 0` -/

section Part2Levi

variable {R : Type} (r : CommRingData R)

private theorem part2_alphas_mem :
    InLeviPrime r (alphaPrime r) ∧ InLevi r (alphaLevi r) := by
  constructor
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [inSp4_iff_entries]
    simp [alphaPrime, r_neg_zero]
  · refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [inSp4_iff_entries]
    simp [alphaLevi, r_neg_zero]

private theorem part2_leviPrime_invariants (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (B : Mat4 R) (hB : InM5 r B) :
    (∀ X : Mat4 R, InLeviPrime r X → mat4Bracket r X B = mat4Zero r) ↔
    ∃ c : R, B = m5OfCoords r (fun i => if i.val = 0 then c else r.zero) := by
  obtain ⟨c, rfl⟩ := part1_m5OfCoords_surj r inv2 h2 B hB
  constructor
  · intro hcomm
    have ha := hcomm (alphaPrime r) (part2_alphas_mem r).1
    have h01 := congrFun (congrFun ha ⟨0, by decide⟩) ⟨1, by decide⟩
    have h02 := congrFun (congrFun ha ⟨0, by decide⟩) ⟨2, by decide⟩
    have h10 := congrFun (congrFun ha ⟨1, by decide⟩) ⟨0, by decide⟩
    have h20 := congrFun (congrFun ha ⟨2, by decide⟩) ⟨0, by decide⟩
    simp only [mat4Bracket, mat4Sub, mat4Mul, mat4Zero, alphaPrime, m5OfCoords, sum4,
               r_mul_zero, r_zero_mul, r.zero_add, r_add_zero, r.one_mul, r_mul_one,
               r_sub_zero, r_zero_sub] at h01 h02 h10 h20
    have hc1 : c ⟨1, by decide⟩ = r.zero := h01
    have hc2 : c ⟨2, by decide⟩ = r.zero := h02
    have hc3 : c ⟨3, by decide⟩ = r.zero := r_neg_inj r (by rw [r_neg_zero]; exact h10)
    have hc4 : c ⟨4, by decide⟩ = r.zero := r_neg_inj r (by rw [r_neg_zero]; exact h20)
    refine ⟨c ⟨0, by decide⟩, ?_⟩
    congr 1
    funext ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => exact hc1
    | 2, _ => exact hc2
    | 3, _ => exact hc3
    | 4, _ => exact hc4
    | _ + 5, hv => exact False.elim (by omega)
  · rintro ⟨d, hBd⟩ X ⟨hXsp, h01, h02, h03, h10, h20, h30⟩
    rw [hBd]
    obtain ⟨h33, h22, h23, h13, h32, h31⟩ := (inSp4_iff_entries r X).mp hXsp
    have h23z : X ⟨2, by decide⟩ ⟨3, by decide⟩ = r.zero := by rw [h23, h01, r_neg_zero]
    have h13z : X ⟨1, by decide⟩ ⟨3, by decide⟩ = r.zero := by rw [h13, h02]
    have h32z : X ⟨3, by decide⟩ ⟨2, by decide⟩ = r.zero := by rw [h32, h10, r_neg_zero]
    have h31z : X ⟨3, by decide⟩ ⟨1, by decide⟩ = r.zero := by rw [h31, h20]
    have hdiag : m5OfCoords r (fun i => if i.val = 0 then d else r.zero) =
        fun i j =>
          match i.val, j.val with
          | 0, 0 => d
          | 1, 1 => r.neg d
          | 2, 2 => r.neg d
          | 3, 3 => d
          | _, _ => r.zero := by
      funext i j
      revert i j
      refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
        dsimp only [m5OfCoords] <;> first | rfl | exact r_neg_zero r
    rw [hdiag]
    funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp only [mat4Bracket, mat4Sub, mat4Mul, mat4Zero, sum4,
            h01, h02, h03, h10, h20, h30, h23z, h13z, h32z, h31z,
            r_mul_zero, r_zero_mul, r.zero_add, r_add_zero, r_sub_self,
            r_mul_neg, r_neg_zero, r.mul_comm]

private def leviH : Mat4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => r.one
    | 1, 1 => r.neg r.one
    | 2, 2 => r.one
    | 3, 3 => r.neg r.one
    | _, _ => r.zero

private def leviE : Mat4 R :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => r.one
    | 2, 3 => r.neg r.one
    | _, _ => r.zero

private theorem leviH_mem : InLevi r (leviH r) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [inSp4_iff_entries]
  simp [leviH, r_neg_zero, r_neg_neg]

private theorem leviE_mem : InLevi r (leviE r) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [inSp4_iff_entries]
  simp [leviE, r_neg_zero]

private theorem part2_levi_invariants (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (B : Mat4 R) (hB : InM5 r B)
    (hcomm : ∀ X : Mat4 R, InLevi r X → mat4Bracket r X B = mat4Zero r) :
    B = mat4Zero r := by
  obtain ⟨c, rfl⟩ := part1_m5OfCoords_surj r inv2 h2 B hB
  have ha := hcomm (alphaLevi r) (part2_alphas_mem r).2
  have hh := hcomm (leviH r) (leviH_mem r)
  have he := hcomm (leviE r) (leviE_mem r)
  have ha02 := congrFun (congrFun ha ⟨0, by decide⟩) ⟨2, by decide⟩
  have ha20 := congrFun (congrFun ha ⟨2, by decide⟩) ⟨0, by decide⟩
  have hh01 := congrFun (congrFun hh ⟨0, by decide⟩) ⟨1, by decide⟩
  have hh10 := congrFun (congrFun hh ⟨1, by decide⟩) ⟨0, by decide⟩
  have he01 := congrFun (congrFun he ⟨0, by decide⟩) ⟨1, by decide⟩
  simp only [mat4Bracket, mat4Sub, mat4Mul, mat4Zero, alphaLevi, leviH, leviE, m5OfCoords, sum4,
             CommRingData.sub, r_mul_zero, r_zero_mul, r.zero_add, r_add_zero, r.one_mul,
             r_mul_one, r_mul_neg, r_neg_mul, r_neg_neg, r_neg_zero] at ha02 ha20 hh01 hh10 he01
  have hc2 : c ⟨2, by decide⟩ = r.zero := r_eq_zero_of_two_mul_zero r inv2 h2 ha02
  have hc4 : c ⟨4, by decide⟩ = r.zero :=
    r_neg_inj r (by rw [r_neg_zero]; exact r_eq_zero_of_two_mul_zero r inv2 h2 ha20)
  have hc1 : c ⟨1, by decide⟩ = r.zero := r_eq_zero_of_two_mul_zero r inv2 h2 hh01
  have hc3 : c ⟨3, by decide⟩ = r.zero :=
    r_neg_inj r (by rw [r_neg_zero]; exact r_eq_zero_of_two_mul_zero r inv2 h2 hh10)
  have hc0 : c ⟨0, by decide⟩ = r.zero :=
    r_neg_inj r (by rw [r_neg_zero]; exact r_eq_zero_of_two_mul_zero r inv2 h2 he01)
  funext i j
  revert i j
  refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
    simp only [m5OfCoords, mat4Zero, hc0, hc1, hc2, hc3, hc4, r_neg_zero]

end Part2Levi

/-! ## Section 5: Part 3 — Explicit Double Cover `Y'_0 → Y_0` via `T*(ℙ³)` -/

section Part3DoubleCover

variable {R : Type} (r : CommRingData R)

private theorem sympPair_antisym (v w : Fin 4 → R) :
    sympPair r w v = r.neg (sympPair r v w) := by
  unfold sympPair
  have hswap :
      sum4 r (fun i => r.mul (w i) (sum4 r (fun j => r.mul (J4 r i j) (v j)))) =
      sum4 r (fun j => sum4 r (fun i => r.mul (w i) (r.mul (J4 r i j) (v j)))) := by
    rw [← sum4_swap]
    apply sum4_congr; intro i; exact (sum4_mul_left r _ _).symm
  rw [hswap, ← sum4_neg]
  apply sum4_congr; intro j
  rw [← sum4_mul_left, ← sum4_neg]
  apply sum4_congr; intro i
  have hJ : J4 r i j = r.neg (J4 r j i) := congrFun (congrFun (J4_trans r) j) i
  rw [hJ, r_neg_mul, r_mul_neg]
  congr 1
  rw [r.mul_comm (J4 r j i) (v j), ← r.mul_assoc, r.mul_comm (w i) (v j),
      r.mul_assoc, r.mul_comm (w i) (J4 r j i)]

private theorem sympPair_self (v : Fin 4 → R) : sympPair r v v = r.zero := by
  unfold sympPair sum4
  simp only [J4, r_zero_mul, r.zero_add, r_add_zero, r.one_mul, r_neg_mul, r_mul_neg]
  rw [r.mul_comm (v ⟨3, by decide⟩) (v ⟨0, by decide⟩),
      r.mul_comm (v ⟨2, by decide⟩) (v ⟨1, by decide⟩)]
  calc
    r.add (r.add (r.mul (v ⟨0, by decide⟩) (v ⟨3, by decide⟩))
                 (r.mul (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)))
          (r.add (r.neg (r.mul (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)))
                 (r.neg (r.mul (v ⟨0, by decide⟩) (v ⟨3, by decide⟩))))
        = r.add (r.add (r.mul (v ⟨0, by decide⟩) (v ⟨3, by decide⟩))
                       (r.neg (r.mul (v ⟨0, by decide⟩) (v ⟨3, by decide⟩))))
                (r.add (r.mul (v ⟨1, by decide⟩) (v ⟨2, by decide⟩))
                       (r.neg (r.mul (v ⟨1, by decide⟩) (v ⟨2, by decide⟩)))) := by
          rw [r.add_comm (r.neg (r.mul (v ⟨1, by decide⟩) (v ⟨2, by decide⟩))), r_add4_swap]
    _ = r.zero := by rw [r_add_right_neg, r_add_right_neg, r.zero_add]

private theorem rankOneMat_trace (v w : Fin 4 → R) :
    mat4Trace r (rankOneMat r v w) = sympPair r v w := rfl

private theorem rankOneMat_mul (v w u z : Fin 4 → R) :
    mat4Mul r (rankOneMat r v w) (rankOneMat r u z) =
    mat4Smul r (sympPair r u w) (rankOneMat r v z) := by
  funext i j
  unfold mat4Mul mat4Smul rankOneMat sympPair
  calc
    sum4 r (fun k => r.mul (r.mul (v i) (sum4 r (fun l => r.mul (J4 r k l) (w l))))
                           (r.mul (u k) (sum4 r (fun m => r.mul (J4 r j m) (z m)))))
        = sum4 r (fun k => r.mul (r.mul (u k) (sum4 r (fun l => r.mul (J4 r k l) (w l))))
                                 (r.mul (v i) (sum4 r (fun m => r.mul (J4 r j m) (z m))))) := by
          apply sum4_congr; intro k
          let a := v i
          let b := sum4 r (fun l => r.mul (J4 r k l) (w l))
          let c := u k
          let d := sum4 r (fun m => r.mul (J4 r j m) (z m))
          calc
            r.mul (r.mul a b) (r.mul c d)
                = r.mul a (r.mul (r.mul b c) d) := by rw [r.mul_assoc, ← r.mul_assoc b c d]
            _ = r.mul a (r.mul (r.mul c b) d) := by rw [r.mul_comm b c]
            _ = r.mul (r.mul a (r.mul c b)) d := by rw [← r.mul_assoc]
            _ = r.mul (r.mul (r.mul c b) a) d := by rw [r.mul_comm a (r.mul c b)]
            _ = r.mul (r.mul c b) (r.mul a d) := r.mul_assoc _ _ _
    _ = r.mul (sum4 r (fun k => r.mul (u k) (sum4 r (fun l => r.mul (J4 r k l) (w l)))))
              (r.mul (v i) (sum4 r (fun m => r.mul (J4 r j m) (z m)))) :=
          sum4_mul_right r _ _

private theorem rankOneMat_trans_J (v w : Fin 4 → R) :
    mat4Mul r (mat4Trans (rankOneMat r v w)) (J4 r) =
    mat4Neg r (mat4Mul r (J4 r) (rankOneMat r w v)) := by
  funext i j
  unfold mat4Mul mat4Trans mat4Neg rankOneMat
  calc
    sum4 r (fun k => r.mul (r.mul (v k) (sum4 r (fun l => r.mul (J4 r i l) (w l)))) (J4 r k j))
        = sum4 r (fun k => r.mul (sum4 r (fun l => r.mul (J4 r i l) (w l)))
                                 (r.mul (v k) (J4 r k j))) := by
          apply sum4_congr; intro k
          rw [r.mul_comm (v k), r.mul_assoc]
    _ = r.mul (sum4 r (fun l => r.mul (J4 r i l) (w l)))
              (sum4 r (fun k => r.mul (v k) (J4 r k j))) := sum4_mul_left r _ _
    _ = r.mul (sum4 r (fun l => r.mul (J4 r i l) (w l)))
              (r.neg (sum4 r (fun k => r.mul (J4 r j k) (v k)))) := by
          congr 1
          rw [← sum4_neg]
          apply sum4_congr; intro k
          have hJ : J4 r k j = r.neg (J4 r j k) := congrFun (congrFun (J4_trans r) j) k
          rw [hJ, r_mul_neg, r.mul_comm]
    _ = r.neg (r.mul (sum4 r (fun l => r.mul (J4 r i l) (w l)))
                     (sum4 r (fun k => r.mul (J4 r j k) (v k)))) := r_mul_neg r _ _
    _ = r.neg (sum4 r (fun l => r.mul (J4 r i l)
                  (r.mul (w l) (sum4 r (fun k => r.mul (J4 r j k) (v k)))))) := by
          congr 1
          rw [← sum4_mul_right]
          apply sum4_congr; intro l; exact r.mul_assoc _ _ _

private theorem part3_double_cover (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (v w : Fin 4 → R) (hvw : sympPair r v w = r.zero) :
    InSl4 r (rankOneMat r v w) ∧
    mat4Mul r (rankOneMat r v w) (rankOneMat r v w) = mat4Zero r ∧
    InSp4 r (coverProjSp4 r inv2 v w) ∧
    InM5 r (coverProjM5 r inv2 v w) ∧
    rankOneMat r v w = mat4Add r (coverProjSp4 r inv2 v w) (coverProjM5 r inv2 v w) ∧
    mat4Mul r (coverProjSp4 r inv2 v w) (coverProjSp4 r inv2 v w) = mat4Zero r ∧
    coverProjSp4 r inv2 w v = coverProjSp4 r inv2 v w ∧
    coverProjM5 r inv2 w v = mat4Neg r (coverProjM5 r inv2 v w) := by
  have hwv : sympPair r w v = r.zero := by
    rw [sympPair_antisym, hvw, r_neg_zero]
  have hsl : InSl4 r (rankOneMat r v w) := hvw
  have hsq : mat4Mul r (rankOneMat r v w) (rankOneMat r v w) = mat4Zero r := by
    rw [rankOneMat_mul, hvw, mat4Smul_zero_scalar]
  have hsp : InSp4 r (coverProjSp4 r inv2 v w) := by
    unfold InSp4 coverProjSp4
    rw [mat4Trans_smul, mat4Trans_add, mat4Mul_smul_left, mat4Mul_add_left,
        rankOneMat_trans_J, rankOneMat_trans_J, mat4Mul_smul_right, mat4Mul_add_right,
        mat4Neg_smul, mat4Neg_add, mat4Add_comm]
  have hm5 : InM5 r (coverProjM5 r inv2 v w) := by
    constructor
    · unfold InSl4 coverProjM5
      rw [mat4Trace_smul, mat4Trace_sub, rankOneMat_trace, rankOneMat_trace,
          hvw, hwv, r_sub_zero, r_mul_zero]
    · unfold coverProjM5
      rw [mat4Trans_smul, mat4Trans_sub, mat4Mul_smul_left, mat4Mul_sub_left,
          rankOneMat_trans_J, rankOneMat_trans_J, mat4Mul_smul_right, mat4Mul_sub_right]
      congr 1
      change mat4Add r (mat4Neg r (mat4Mul r (J4 r) (rankOneMat r w v)))
                       (mat4Neg r (mat4Neg r (mat4Mul r (J4 r) (rankOneMat r v w)))) =
             mat4Add r (mat4Mul r (J4 r) (rankOneMat r v w))
                       (mat4Neg r (mat4Mul r (J4 r) (rankOneMat r w v)))
      rw [mat4Neg_neg, mat4Add_comm]
  have hdecomp : rankOneMat r v w = mat4Add r (coverProjSp4 r inv2 v w) (coverProjM5 r inv2 v w) := by
    funext i j
    exact (r_half_add_sub r inv2 h2 _ _).symm
  have hAsq : mat4Mul r (coverProjSp4 r inv2 v w) (coverProjSp4 r inv2 v w) = mat4Zero r := by
    unfold coverProjSp4
    rw [mat4Mul_smul_left, mat4Mul_smul_right, mat4Mul_add_left, mat4Mul_add_right,
        mat4Mul_add_right, rankOneMat_mul, rankOneMat_mul, rankOneMat_mul, rankOneMat_mul,
        hvw, hwv, sympPair_self, sympPair_self,
        mat4Smul_zero_scalar, mat4Smul_zero_scalar, mat4Smul_zero_scalar, mat4Smul_zero_scalar,
        mat4Add_zero_right, mat4Add_zero_right,
        mat4Smul_zero, mat4Smul_zero]
  have hsymA : coverProjSp4 r inv2 w v = coverProjSp4 r inv2 v w := by
    unfold coverProjSp4
    rw [mat4Add_comm]
  have hantiB : coverProjM5 r inv2 w v = mat4Neg r (coverProjM5 r inv2 v w) := by
    unfold coverProjM5
    rw [mat4Neg_smul, mat4Neg_sub]
  exact ⟨hsl, hsq, hsp, hm5, hdecomp, hAsq, hsymA, hantiB⟩

private theorem part3_witness (inv2 : R) (h2 : r.mul r.two inv2 = r.one) (hne : r.one ≠ r.zero) :
    ∃ v0 w0 : Fin 4 → R,
      sympPair r v0 w0 = r.zero ∧
      coverProjSp4 r inv2 v0 w0 ≠ mat4Zero r ∧
      coverProjM5 r inv2 v0 w0 ≠ mat4Zero r ∧
      rankOneMat r v0 w0 ≠ rankOneMat r w0 v0 ∧
      coverProjSp4 r inv2 w0 v0 = coverProjSp4 r inv2 v0 w0 := by
  let v0 : Fin 4 → R := fun i => match i.val with | 0 => r.one | _ => r.zero
  let w0 : Fin 4 → R := fun i => match i.val with | 1 => r.one | _ => r.zero
  have hvw : sympPair r v0 w0 = r.zero := by
    dsimp only [sympPair, sum4, J4, v0, w0]
    simp only [r_mul_zero, r_zero_mul, r.zero_add, r_add_zero]
  have hinv2_ne : inv2 ≠ r.zero := by
    intro hz
    rw [hz, r_mul_zero] at h2
    exact hne h2.symm
  refine ⟨v0, w0, hvw, ?_, ?_, ?_, ?_⟩
  · intro hA0
    have h02 := congrFun (congrFun hA0 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [coverProjSp4, mat4Smul, mat4Add, rankOneMat, mat4Zero, sum4, J4, v0, w0] at h02
    simp only [r_mul_zero, r.zero_add, r_add_zero, r.one_mul, r_mul_neg, r_mul_one] at h02
    exact hinv2_ne (r_neg_inj r (by rw [r_neg_zero]; exact h02))
  · intro hB0
    have h02 := congrFun (congrFun hB0 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [coverProjM5, mat4Smul, mat4Sub, rankOneMat, mat4Zero, sum4, J4, v0, w0] at h02
    simp only [r_mul_zero, r.zero_add, r_add_zero, r.one_mul, r_mul_neg, r_mul_one, r_sub_zero] at h02
    exact hinv2_ne (r_neg_inj r (by rw [r_neg_zero]; exact h02))
  · intro hMeq
    have h02 := congrFun (congrFun hMeq ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [rankOneMat, sum4, J4, v0, w0] at h02
    simp only [r_mul_zero, r.zero_add, r_add_zero, r.one_mul, r_mul_one] at h02
    exact hne (r_neg_inj r (by rw [r_neg_zero]; exact h02))
  · unfold coverProjSp4; rw [mat4Add_comm]

end Part3DoubleCover

/-! ## Section 6: Part 4 — Semisimple Orbit `X'_{tα'}` & Non-Reduced Limit `Z'_0` -/

section Part4OrbitAndLimit

variable {R : Type} (r : CommRingData R)

private theorem alphaPrime_sq_cube :
    mat4Mul r (mat4Mul r (alphaPrime r) (alphaPrime r)) (alphaPrime r) = alphaPrime r ∧
    mat4Trace r (mat4Mul r (alphaPrime r) (alphaPrime r)) = r.two := by
  constructor
  · funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [mat4Mul, alphaPrime, sum4, r_mul_zero, r.zero_add, r_add_zero,
            r.one_mul, r_mul_one, r_mul_neg, r_neg_neg]
  · unfold mat4Trace mat4Mul sum4 alphaPrime CommRingData.two
    simp [r_mul_zero, r.zero_add, r_add_zero, r.one_mul, r_neg_mul, r_mul_neg, r_neg_neg]

private theorem part4_semisimple_orbit (t : R) (g gInv : Mat4 R)
    (hg : IsSp4Group r g gInv) :
    let Xt := mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv
    InSp4 r Xt ∧
    mat4Mul r (mat4Mul r Xt Xt) Xt = mat4Smul r (r.mul t t) Xt ∧
    mat4Trace r (mat4Mul r Xt Xt) = r.mul r.two (r.mul t t) := by
  obtain ⟨hggInv, hgInvg, hgJ⟩ := hg
  have hJgInv : mat4Mul r (J4 r) gInv = mat4Mul r (mat4Trans g) (J4 r) := by
    calc
      mat4Mul r (J4 r) gInv
          = mat4Mul r (mat4Mul r (mat4Mul r (mat4Trans g) (J4 r)) g) gInv := by rw [hgJ]
      _ = mat4Mul r (mat4Mul r (mat4Trans g) (J4 r)) (mat4Mul r g gInv) := mat4Mul_assoc r _ _ _
      _ = mat4Mul r (mat4Trans g) (J4 r) := by rw [hggInv, mat4Mul_id_right]
  have hgInvTJ : mat4Mul r (mat4Trans gInv) (J4 r) = mat4Mul r (J4 r) g := by
    have htr := congrArg mat4Trans hJgInv
    rw [mat4Trans_mul, mat4Trans_mul, J4_trans, mat4Mul_neg_right, mat4Mul_neg_left] at htr
    have h1 : mat4Mul r (mat4Trans gInv) (J4 r) = mat4Mul r (J4 r) g := by
      funext i j
      exact r_neg_inj r (congrFun (congrFun htr i) j)
    exact h1
  have hAp_sp : InSp4 r (alphaPrime r) := (part2_alphas_mem r).1.1
  have hconj_sp : InSp4 r (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) := by
    unfold InSp4
    calc
      mat4Mul r (mat4Trans (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)) (J4 r)
          = mat4Mul r (mat4Mul r (mat4Trans gInv)
                      (mat4Mul r (mat4Trans (mat4Smul r t (alphaPrime r))) (mat4Trans g))) (J4 r) := by
            rw [mat4Trans_mul, mat4Trans_mul]
      _ = mat4Mul r (mat4Trans gInv)
            (mat4Mul r (mat4Trans (mat4Smul r t (alphaPrime r))) (mat4Mul r (mat4Trans g) (J4 r))) := by
            rw [mat4Mul_assoc, mat4Mul_assoc]
      _ = mat4Mul r (mat4Trans gInv)
            (mat4Mul r (mat4Mul r (mat4Trans (mat4Smul r t (alphaPrime r))) (J4 r)) gInv) := by
            rw [← hJgInv, ← mat4Mul_assoc r (mat4Trans (mat4Smul r t (alphaPrime r))) (J4 r) gInv]
      _ = mat4Mul r (mat4Trans gInv)
            (mat4Mul r (mat4Neg r (mat4Mul r (J4 r) (mat4Smul r t (alphaPrime r)))) gInv) := by
            rw [mat4Trans_smul, mat4Mul_smul_left, hAp_sp, mat4Mul_smul_right, mat4Neg_smul]
      _ = mat4Neg r (mat4Mul r (mat4Mul r (mat4Trans gInv) (J4 r))
            (mat4Mul r (mat4Smul r t (alphaPrime r)) gInv)) := by
            rw [mat4Mul_neg_left, mat4Mul_neg_right]
            congr 1
            rw [mat4Mul_assoc r (J4 r), ← mat4Mul_assoc r (mat4Trans gInv)]
      _ = mat4Neg r (mat4Mul r (J4 r) (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)) := by
            rw [hgInvTJ, mat4Mul_assoc, ← mat4Mul_assoc r g]
  have hconj_mul : ∀ A B : Mat4 R,
      mat4Mul r (mat4Mul r (mat4Mul r g A) gInv) (mat4Mul r (mat4Mul r g B) gInv) =
      mat4Mul r (mat4Mul r g (mat4Mul r A B)) gInv := by
    intro A B
    calc
      mat4Mul r (mat4Mul r (mat4Mul r g A) gInv) (mat4Mul r (mat4Mul r g B) gInv)
          = mat4Mul r (mat4Mul r (mat4Mul r (mat4Mul r g A) gInv) (mat4Mul r g B)) gInv := by
            rw [← mat4Mul_assoc]
      _ = mat4Mul r (mat4Mul r (mat4Mul r g A) (mat4Mul r gInv (mat4Mul r g B))) gInv := by
            rw [mat4Mul_assoc r (mat4Mul r g A) gInv (mat4Mul r g B)]
      _ = mat4Mul r (mat4Mul r (mat4Mul r g A) B) gInv := by
            rw [← mat4Mul_assoc r gInv g B, hgInvg, mat4Mul_id_left]
      _ = mat4Mul r (mat4Mul r g (mat4Mul r A B)) gInv := by
            rw [mat4Mul_assoc r g A B]
  have hXt2 :
      mat4Mul r (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv)
                (mat4Mul r (mat4Mul r g (mat4Smul r t (alphaPrime r))) gInv) =
      mat4Smul r (r.mul t t)
        (mat4Mul r (mat4Mul r g (mat4Mul r (alphaPrime r) (alphaPrime r))) gInv) := by
    simp only [hconj_mul, mat4Mul_smul_left, mat4Mul_smul_right, mat4Smul_smul]
  refine ⟨hconj_sp, ?_, ?_⟩
  · rw [hXt2, mat4Mul_smul_left, hconj_mul, mat4Mul_smul_right,
        (alphaPrime_sq_cube r).1, mat4Mul_smul_right, mat4Mul_smul_left]
  · rw [hXt2, mat4Trace_smul, mat4Trace_mul_comm, ← mat4Mul_assoc, hgInvg, mat4Mul_id_left,
        (alphaPrime_sq_cube r).2, r.mul_comm]

private theorem part4_traceless_sq_nonzero (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (t : R) (ht2 : r.mul t t ≠ r.zero) :
    let Xt := mat4Smul r t (alphaPrime r)
    mat4Sub r (mat4Smul r (r.mul r.two r.two) (mat4Mul r Xt Xt))
              (mat4Smul r (mat4Trace r (mat4Mul r Xt Xt)) (mat4Id r)) ≠ mat4Zero r := by
  dsimp only
  intro h0
  have h00 := congrFun (congrFun h0 ⟨0, by decide⟩) ⟨0, by decide⟩
  simp only [mat4Sub, mat4Smul, mat4Mul, mat4Trace, mat4Id, mat4Zero, alphaPrime, sum4,
             r_mul_zero, r.zero_add, r_add_zero, r_mul_one,
             r_neg_mul, r_mul_neg, r_neg_neg, ↓reduceIte] at h00
  have hval :
      r.sub (r.mul (r.mul r.two r.two) (r.mul t t)) (r.add (r.mul t t) (r.mul t t)) =
      r.mul r.two (r.mul t t) := by
    have h2x : r.add (r.mul t t) (r.mul t t) = r.mul r.two (r.mul t t) := by
      unfold CommRingData.two; rw [r_right_distrib, r.one_mul]
    have h4x : r.mul (r.mul r.two r.two) (r.mul t t) =
        r.add (r.mul r.two (r.mul t t)) (r.mul r.two (r.mul t t)) := by
      rw [r.mul_assoc]
      change r.mul (r.add r.one r.one) (r.mul r.two (r.mul t t)) =
        r.add (r.mul r.two (r.mul t t)) (r.mul r.two (r.mul t t))
      rw [r_right_distrib, r.one_mul]
    rw [h2x, h4x]
    unfold CommRingData.sub
    rw [r.add_assoc, r_add_right_neg, r_add_zero]
  rw [hval] at h00
  exact r_two_mul_ne_zero r inv2 h2 ht2 h00

private def mkDualRing : CommRingData (DualNum R) where
  zero := ⟨r.zero, r.zero⟩
  one := ⟨r.one, r.zero⟩
  add := fun x y => ⟨r.add x.re y.re, r.add x.du y.du⟩
  neg := fun x => ⟨r.neg x.re, r.neg x.du⟩
  mul := fun x y => ⟨r.mul x.re y.re, r.add (r.mul x.re y.du) (r.mul x.du y.re)⟩
  add_assoc := fun a b c => by
    simp only [DualNum.mk.injEq]
    exact ⟨r.add_assoc _ _ _, r.add_assoc _ _ _⟩
  add_comm := fun a b => by
    simp only [DualNum.mk.injEq]
    exact ⟨r.add_comm _ _, r.add_comm _ _⟩
  zero_add := fun a => by
    cases a; simp only [DualNum.mk.injEq]; exact ⟨r.zero_add _, r.zero_add _⟩
  add_left_neg := fun a => by
    simp only [DualNum.mk.injEq]; exact ⟨r.add_left_neg _, r.add_left_neg _⟩
  mul_assoc := fun a b c => by
    simp only [DualNum.mk.injEq]
    refine ⟨r.mul_assoc _ _ _, ?_⟩
    rw [r.left_distrib, r_right_distrib, r.mul_assoc, r.mul_assoc, r.mul_assoc, r.add_assoc]
  mul_comm := fun a b => by
    simp only [DualNum.mk.injEq]
    exact ⟨r.mul_comm _ _, by rw [r.mul_comm a.re b.du, r.mul_comm a.du b.re, r.add_comm]⟩
  one_mul := fun a => by
    cases a; simp only [DualNum.mk.injEq]
    exact ⟨r.one_mul _, by rw [r.one_mul, r_zero_mul, r_add_zero]⟩
  left_distrib := fun a b c => by
    simp only [DualNum.mk.injEq]
    refine ⟨r.left_distrib _ _ _, ?_⟩
    rw [r.left_distrib, r.left_distrib, r_add4_swap]

private theorem part4_nonreduced_limit (inv2 : R) (h2 : r.mul r.two inv2 = r.one)
    (dr : CommRingData (DualNum R)) (hdr : IsDualRing r dr) (hne : r.one ≠ r.zero) :
    ∃ X : Mat4 (DualNum R),
      InSp4 dr X ∧
      mat4Mul dr (mat4Mul dr X X) X = mat4Zero dr ∧
      mat4Trace dr (mat4Mul dr X X) = dr.zero ∧
      InM5 dr (mat4Mul dr X X) ∧
      mat4Mul dr X X ≠ mat4Zero dr ∧
      mat4Mul dr (mat4Mul dr X X) (mat4Mul dr X X) = mat4Zero dr := by
  obtain ⟨h0, h1, hadd, hneg, hmul⟩ := hdr
  let eps : DualNum R := ⟨r.zero, r.one⟩
  let negEps : DualNum R := ⟨r.zero, r.neg r.one⟩
  have hnegEps : dr.neg eps = negEps := by
    rw [hneg]; simp [eps, negEps, r_neg_zero]
  have hnegNegEps : dr.neg negEps = eps := by
    rw [hneg]; simp [eps, negEps, r_neg_zero, r_neg_neg]
  have hepsSq : dr.mul eps eps = dr.zero := by
    rw [hmul, h0]; simp [eps, r_mul_zero, r_zero_mul, r.zero_add]
  have hepsNegEps : dr.mul eps negEps = dr.zero := by
    rw [hmul, h0]; simp [eps, negEps, r_mul_zero, r_zero_mul, r.zero_add]
  have hnegEpsSq : dr.mul negEps negEps = dr.zero := by
    rw [hmul, h0]; simp [negEps, r_mul_zero, r_zero_mul, r.zero_add]
  have hnegEpsEps : dr.mul negEps eps = dr.zero := by
    rw [dr.mul_comm, hepsNegEps]
  -- X_ε = (E_{0,2} + E_{1,3}) + ε * diag(1, -1, 1, -1) ∈ 𝔰𝔭₄(R[ε]/(ε²))
  let X : Mat4 (DualNum R) := fun i j =>
    match i.val, j.val with
    | 0, 0 => eps
    | 1, 1 => negEps
    | 2, 2 => eps
    | 3, 3 => negEps
    | 0, 2 => dr.one
    | 1, 3 => dr.one
    | _, _ => dr.zero
  have hXsp : InSp4 dr X := by
    rw [inSp4_iff_entries]
    refine ⟨hnegEps.symm, hnegNegEps.symm, (r_neg_zero dr).symm, rfl, (r_neg_zero dr).symm, rfl⟩
  -- Compute X² = 2 ε (E_{0,2} - E_{1,3})
  let twoEps : DualNum R := dr.add eps eps
  let negTwoEps : DualNum R := dr.neg twoEps
  have hX2 : mat4Mul dr X X = fun i j =>
      match i.val, j.val with
      | 0, 2 => twoEps
      | 1, 3 => negTwoEps
      | _, _ => dr.zero := by
    funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (dsimp only [mat4Mul, X, sum4];
       simp only [twoEps, negTwoEps, hepsSq, hnegEpsSq,
                  r_mul_zero, r_zero_mul, dr.zero_add, r_add_zero, dr.one_mul, r_mul_one,
                  r_neg_add, hnegEps])
  refine ⟨X, hXsp, ?_, ?_, ?_, ?_, ?_⟩
  · -- X³ = 0
    rw [hX2]
    funext i j
    revert i j
    have h2e : dr.mul twoEps eps = dr.zero := by
      unfold twoEps; rw [r_right_distrib, hepsSq, dr.zero_add]
    have h2ne : dr.mul twoEps negEps = dr.zero := by
      unfold twoEps; rw [r_right_distrib, hepsNegEps, dr.zero_add]
    have hn2ne : dr.mul negTwoEps negEps = dr.zero := by
      unfold negTwoEps; rw [r_neg_mul, h2ne, r_neg_zero]
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      (dsimp only [mat4Mul, mat4Zero, X, sum4];
       simp only [h2e, hn2ne, r_mul_zero, r_zero_mul, dr.zero_add])
  · -- tr(X²) = 0
    rw [hX2]
    simp [mat4Trace, sum4, dr.zero_add]
  · -- X² ∈ 𝔪₅
    refine ⟨?_, part1_sp4_sq_sym dr X hXsp⟩
    rw [hX2]
    simp [InSl4, mat4Trace, sum4, dr.zero_add]
  · -- X² ≠ 0
    intro hX2_0
    rw [hX2] at hX2_0
    have h02 := congrFun (congrFun hX2_0 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [twoEps, mat4Zero] at h02
    rw [hadd, h0] at h02
    have hdu := congrArg DualNum.du h02
    dsimp only [eps] at hdu
    exact r_two_mul_ne_zero r inv2 h2 hne (by unfold CommRingData.two; rw [r_mul_one]; exact hdu)
  · -- (X²)² = 0
    rw [hX2]
    funext i j
    revert i j
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      simp [mat4Mul, mat4Zero, sum4, r_mul_zero, r_zero_mul, dr.zero_add]

end Part4OrbitAndLimit

end OMA.P_mo_89075

theorem OMA.solution : type_of% @OMA.S_mo_89075.main := by
  intro R r inv2 h2
  refine ⟨OMA.P_mo_89075.part1_sp4_in_sl4 r,
          OMA.P_mo_89075.part1_sp4OfCoords_mem r,
          OMA.P_mo_89075.part1_sp4OfCoords_surj r,
          OMA.P_mo_89075.part1_sp4OfCoords_inj r,
          OMA.P_mo_89075.part1_m5OfCoords_mem r,
          OMA.P_mo_89075.part1_m5OfCoords_surj r inv2 h2,
          OMA.P_mo_89075.part1_m5OfCoords_inj r,
          OMA.P_mo_89075.part1_bracket_sp4_m5 r,
          OMA.P_mo_89075.part1_sp4_sq_sym r,
          OMA.P_mo_89075.part1_direct_sum r inv2 h2,
          OMA.P_mo_89075.part2_alphas_mem r,
          OMA.P_mo_89075.part2_leviPrime_invariants r inv2 h2,
          OMA.P_mo_89075.part2_levi_invariants r inv2 h2,
          OMA.P_mo_89075.part3_double_cover r inv2 h2,
          OMA.P_mo_89075.part3_witness r inv2 h2,
          OMA.P_mo_89075.part4_semisimple_orbit r,
          OMA.P_mo_89075.part4_traceless_sq_nonzero r inv2 h2,
          ⟨⟨OMA.P_mo_89075.mkDualRing r, ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩⟩,
           OMA.P_mo_89075.part4_nonreduced_limit r inv2 h2⟩⟩
