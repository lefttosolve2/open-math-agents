import OMAStatements.S_mo_89075
import Mathlib

namespace OMA.P_mo_89075
open OMA.S_mo_89075

def toCR {R : Type} (r : CommRingData R) : CommRing R :=
  letI : Add R := ⟨r.add⟩
  letI : Mul R := ⟨r.mul⟩
  letI : Neg R := ⟨r.neg⟩
  letI : Zero R := ⟨r.zero⟩
  letI : One R := ⟨r.one⟩
  CommRing.ofMinimalAxioms r.add_assoc r.zero_add r.add_left_neg r.mul_assoc r.mul_comm
    r.one_mul r.left_distrib

def ofCR (R : Type) [CommRing R] : CommRingData R where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := mul_add

theorem eq_ofCR {R : Type} (r : CommRingData R) : ∃ inst : CommRing R, r = @ofCR R inst :=
  ⟨toCR r, by cases r; rfl⟩

section
variable {R : Type} [CommRing R]

@[simp] lemma o_zero : (ofCR R).zero = 0 := rfl
@[simp] lemma o_one : (ofCR R).one = 1 := rfl
@[simp] lemma o_add (a b : R) : (ofCR R).add a b = a + b := rfl
@[simp] lemma o_neg (a : R) : (ofCR R).neg a = -a := rfl
@[simp] lemma o_mul (a b : R) : (ofCR R).mul a b = a * b := rfl
@[simp] lemma o_sub (a b : R) : (ofCR R).sub a b = a - b := (sub_eq_add_neg a b).symm
@[simp] lemma o_two : (ofCR R).two = 1 + 1 := rfl

lemma sum4_eq (f : Fin 4 → R) : sum4 (ofCR R) f = f 0 + f 1 + f 2 + f 3 :=
  (add_assoc _ _ _).symm

@[simp] lemma mul_ap (A B : Mat4 R) (i j : Fin 4) : mat4Mul (ofCR R) A B i j =
    A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j + A i 3 * B 3 j := sum4_eq _
@[simp] lemma tr_eq (A : Mat4 R) : mat4Trace (ofCR R) A = A 0 0 + A 1 1 + A 2 2 + A 3 3 :=
  sum4_eq _
@[simp] lemma add_ap (A B : Mat4 R) (i j : Fin 4) : mat4Add (ofCR R) A B i j = A i j + B i j := rfl
@[simp] lemma sub_ap (A B : Mat4 R) (i j : Fin 4) : mat4Sub (ofCR R) A B i j = A i j - B i j :=
  o_sub _ _
@[simp] lemma neg_ap (A : Mat4 R) (i j : Fin 4) : mat4Neg (ofCR R) A i j = -A i j := rfl
@[simp] lemma smul_ap (c : R) (A : Mat4 R) (i j : Fin 4) : mat4Smul (ofCR R) c A i j = c * A i j :=
  rfl
omit [CommRing R] in
@[simp] lemma trans_ap (A : Mat4 R) (i j : Fin 4) : mat4Trans A i j = A j i := rfl
@[simp] lemma zero_ap (i j : Fin 4) : mat4Zero (ofCR R) i j = 0 := rfl
@[simp] lemma id_ap (i j : Fin 4) : mat4Id (ofCR R) i j = if i = j then 1 else 0 := rfl
@[simp] lemma bracket_ap (A B : Mat4 R) (i j : Fin 4) : mat4Bracket (ofCR R) A B i j =
    mat4Mul (ofCR R) A B i j - mat4Mul (ofCR R) B A i j := o_sub _ _

def Jm : Mat4 R := ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]

@[simp] lemma J4_eq : J4 (ofCR R) = Jm := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

def SpM (d0 d1 a01 a02 a03 a10 a12 a20 a21 a30 : R) : Mat4 R :=
  ![![d0, a01, a02, a03], ![a10, d1, a12, a02], ![a20, a21, -d1, -a01], ![a30, a20, -a10, -d0]]

def M6 (c0 c1 p q s1 s2 : R) : Mat4 R :=
  ![![c0, p, q, 0], ![s1, c1, 0, -q], ![s2, 0, c1, p], ![0, -s2, s1, c0]]

lemma sp4c_eq (c : Fin 10 → R) :
    sp4OfCoords (ofCR R) c = SpM (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma m5c_eq (c : Fin 5 → R) :
    m5OfCoords (ofCR R) c = M6 (c 0) (-(c 0)) (c 1) (c 2) (c 3) (c 4) := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma m5_diag (c : R) :
    m5OfCoords (ofCR R) (fun i => if i.val = 0 then c else (ofCR R).zero) = M6 c (-c) 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma alphaPrime_eq : alphaPrime (ofCR R) =
    ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -1]] := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma alphaLevi_eq : alphaLevi (ofCR R) = SpM 1 1 0 0 0 0 0 0 0 0 := by
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | (simp [SpM]; rfl)

lemma sp4_SpM (d0 d1 a01 a02 a03 a10 a12 a20 a21 a30 : R) :
    InSp4 (ofCR R) (SpM d0 d1 a01 a02 a03 a10 a12 a20 a21 a30) := by
  unfold InSp4; funext i j; fin_cases i <;> fin_cases j <;> simp [Jm, SpM]

lemma sp4_ex {X : Mat4 R} (h : InSp4 (ofCR R) X) :
    ∃ d0 d1 a01 a02 a03 a10 a12 a20 a21 a30 : R, X = SpM d0 d1 a01 a02 a03 a10 a12 a20 a21 a30 := by
  have e : ∀ i j, mat4Mul (ofCR R) (mat4Trans X) (J4 (ofCR R)) i j =
      mat4Neg (ofCR R) (mat4Mul (ofCR R) (J4 (ofCR R)) X) i j := fun i j => by rw [h]
  have e1 := e 3 2; have e2 := e 2 1; have e3 := e 3 1; have e4 := e 1 0; have e5 := e 2 0
  have e6 := e 3 0
  simp [Jm] at e1 e2 e3 e4 e5 e6
  have g1 : X 1 3 = X 0 2 := by first | linear_combination e1
  have g2 : X 2 2 = -X 1 1 := by first | linear_combination e2 | linear_combination -e2
  have g3 : X 2 3 = -X 0 1 := by first | linear_combination e3 | linear_combination -e3
  have g4 : X 3 1 = X 2 0 := by first | linear_combination e4
  have g5 : X 3 2 = -X 1 0 := by first | linear_combination e5 | linear_combination -e5
  have g6 : X 3 3 = -X 0 0 := by first | linear_combination e6 | linear_combination -e6
  refine ⟨X 0 0, X 1 1, X 0 1, X 0 2, X 0 3, X 1 0, X 1 2, X 2 0, X 2 1, X 3 0, ?_⟩
  funext i j; fin_cases i <;> fin_cases j <;> simp [SpM, g1, g2, g3, g4, g5, g6]

lemma m5_M6 (c0 p q s1 s2 : R) : InM5 (ofCR R) (M6 c0 (-c0) p q s1 s2) := by
  refine ⟨?_, ?_⟩
  · unfold InSl4; simp [M6]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [Jm, M6]

lemma m5_ex (inv2 : R) (h2 : (1 + 1) * inv2 = 1) {X : Mat4 R} (h : InM5 (ofCR R) X) :
    ∃ c0 p q s1 s2 : R, X = M6 c0 (-c0) p q s1 s2 := by
  obtain ⟨htr, h⟩ := h
  unfold InSl4 at htr; simp at htr
  have e : ∀ i j, mat4Mul (ofCR R) (mat4Trans X) (J4 (ofCR R)) i j =
      mat4Mul (ofCR R) (J4 (ofCR R)) X i j := fun i j => by rw [h]
  have z1 := e 0 0; have z2 := e 3 3; have z3 := e 2 2; have z4 := e 1 1
  have f1 := e 3 2; have f2 := e 3 1; have f3 := e 1 0; have f4 := e 2 0; have f5 := e 3 0
  have f6 := e 2 1
  simp [Jm] at z1 z2 z3 z4 f1 f2 f3 f4 f5 f6
  have y1 : X 3 0 = 0 := by linear_combination -inv2 * z1 - X 3 0 * h2
  have y2 : X 0 3 = 0 := by linear_combination inv2 * z2 - X 0 3 * h2
  have y3 : X 1 2 = 0 := by linear_combination inv2 * z3 - X 1 2 * h2
  have y4 : X 2 1 = 0 := by linear_combination -inv2 * z4 - X 2 1 * h2
  have g1 : X 1 3 = -X 0 2 := by linear_combination f1
  have g2 : X 2 3 = X 0 1 := by linear_combination f2
  have g3 : X 3 1 = -X 2 0 := by linear_combination -f3
  have g4 : X 3 2 = X 1 0 := by linear_combination f4
  have g5 : X 3 3 = X 0 0 := by linear_combination f5
  have g6 : X 2 2 = X 1 1 := by linear_combination f6
  have g7 : X 1 1 = -X 0 0 := by
    linear_combination inv2 * htr - inv2 * g6 - inv2 * g5 - (X 0 0 + X 1 1) * h2
  refine ⟨X 0 0, X 0 1, X 0 2, X 1 0, X 2 0, ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [M6, y1, y2, y3, y4, g1, g2, g3, g4, g5, g6, g7]

/-! ### algebra lemmas -/

lemma mul_assoc4 (A B C : Mat4 R) : mat4Mul (ofCR R) (mat4Mul (ofCR R) A B) C =
    mat4Mul (ofCR R) A (mat4Mul (ofCR R) B C) := by
  funext i j; simp only [mul_ap]; ring

lemma id_mul4 (A : Mat4 R) : mat4Mul (ofCR R) (mat4Id (ofCR R)) A = A := by
  funext i j; fin_cases i <;> simp

lemma mul_id4 (A : Mat4 R) : mat4Mul (ofCR R) A (mat4Id (ofCR R)) = A := by
  funext i j; fin_cases j <;> simp

lemma trans_mul4 (A B : Mat4 R) : mat4Trans (mat4Mul (ofCR R) A B) =
    mat4Mul (ofCR R) (mat4Trans B) (mat4Trans A) := by
  funext i j; simp only [mul_ap, trans_ap]; ring

lemma trans_id4 : mat4Trans (mat4Id (ofCR R)) = mat4Id (ofCR R) := by
  funext i j; fin_cases i <;> fin_cases j <;> rfl

lemma mul_neg4 (A B : Mat4 R) : mat4Mul (ofCR R) A (mat4Neg (ofCR R) B) =
    mat4Neg (ofCR R) (mat4Mul (ofCR R) A B) := by
  funext i j; simp only [mul_ap, neg_ap]; ring

lemma mul_smul4 (A B : Mat4 R) (c : R) : mat4Mul (ofCR R) A (mat4Smul (ofCR R) c B) =
    mat4Smul (ofCR R) c (mat4Mul (ofCR R) A B) := by
  funext i j; simp only [mul_ap, smul_ap]; ring

lemma tr_comm4 (A B : Mat4 R) : mat4Trace (ofCR R) (mat4Mul (ofCR R) A B) =
    mat4Trace (ofCR R) (mat4Mul (ofCR R) B A) := by
  simp only [tr_eq, mul_ap]; ring

/-! ### part (1) -/

lemma p_a (X : Mat4 R) (hX : InSp4 (ofCR R) X) : InSl4 (ofCR R) X := by
  obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hX
  unfold InSl4; simp [SpM]

lemma p_c (X : Mat4 R) (hX : InSp4 (ofCR R) X) : ∃ c : Fin 10 → R, sp4OfCoords (ofCR R) c = X := by
  obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hX
  exact ⟨![d0, d1, a01, a02, a03, a10, a12, a20, a21, a30], by rw [sp4c_eq]; rfl⟩

lemma p_d (c1 c2 : Fin 10 → R) (h : sp4OfCoords (ofCR R) c1 = sp4OfCoords (ofCR R) c2) :
    c1 = c2 := by
  rw [sp4c_eq, sp4c_eq] at h
  funext k; fin_cases k
  · simpa [SpM] using congrFun (congrFun h 0) 0
  · simpa [SpM] using congrFun (congrFun h 1) 1
  · simpa [SpM] using congrFun (congrFun h 0) 1
  · simpa [SpM] using congrFun (congrFun h 0) 2
  · simpa [SpM] using congrFun (congrFun h 0) 3
  · simpa [SpM] using congrFun (congrFun h 1) 0
  · simpa [SpM] using congrFun (congrFun h 1) 2
  · simpa [SpM] using congrFun (congrFun h 2) 0
  · simpa [SpM] using congrFun (congrFun h 2) 1
  · simpa [SpM] using congrFun (congrFun h 3) 0

lemma p_f (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (X : Mat4 R) (hX : InM5 (ofCR R) X) :
    ∃ c : Fin 5 → R, m5OfCoords (ofCR R) c = X := by
  obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hX
  exact ⟨![c0, p, q, s1, s2], by rw [m5c_eq]; rfl⟩

lemma p_g (c1 c2 : Fin 5 → R) (h : m5OfCoords (ofCR R) c1 = m5OfCoords (ofCR R) c2) :
    c1 = c2 := by
  rw [m5c_eq, m5c_eq] at h
  funext k; fin_cases k
  · simpa [M6] using congrFun (congrFun h 0) 0
  · simpa [M6] using congrFun (congrFun h 0) 1
  · simpa [M6] using congrFun (congrFun h 0) 2
  · simpa [M6] using congrFun (congrFun h 1) 0
  · simpa [M6] using congrFun (congrFun h 2) 0

lemma brk (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (A B : Mat4 R) (hA : InSp4 (ofCR R) A)
    (hB : InM5 (ofCR R) B) : InM5 (ofCR R) (mat4Bracket (ofCR R) A B) := by
  obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hA
  obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hB
  refine ⟨?_, ?_⟩
  · unfold InSl4; simp [SpM, M6]; ring
  · funext i j; fin_cases i <;> fin_cases j <;> simp [SpM, M6, Jm] <;> ring

lemma sq_m5 (A : Mat4 R) (hA : InSp4 (ofCR R) A) :
    mat4Mul (ofCR R) (mat4Trans (mat4Mul (ofCR R) A A)) (J4 (ofCR R)) =
      mat4Mul (ofCR R) (J4 (ofCR R)) (mat4Mul (ofCR R) A A) := by
  obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hA
  funext i j; fin_cases i <;> fin_cases j <;> simp [SpM, Jm] <;> ring

def PX (X : Mat4 R) : Mat4 R :=
  mat4Add (ofCR R) X (mat4Mul (ofCR R) (J4 (ofCR R)) (mat4Mul (ofCR R) (mat4Trans X) (J4 (ofCR R))))
def QX (X : Mat4 R) : Mat4 R :=
  mat4Sub (ofCR R) X (mat4Mul (ofCR R) (J4 (ofCR R)) (mat4Mul (ofCR R) (mat4Trans X) (J4 (ofCR R))))

lemma decomp (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (X : Mat4 R) (hX : InSl4 (ofCR R) X) :
    ∃ (A B : Mat4 R), InSp4 (ofCR R) A ∧ InM5 (ofCR R) B ∧ X = mat4Add (ofCR R) A B ∧
      ∀ (A' B' : Mat4 R), InSp4 (ofCR R) A' → InM5 (ofCR R) B' → X = mat4Add (ofCR R) A' B' →
        A' = A ∧ B' = B := by
  unfold InSl4 at hX; simp at hX
  refine ⟨mat4Smul (ofCR R) inv2 (PX X), mat4Smul (ofCR R) inv2 (QX X), ?_, ?_, ?_, ?_⟩
  · unfold InSp4; funext i j; fin_cases i <;> fin_cases j <;> simp [PX, Jm] <;> ring
  · refine ⟨?_, ?_⟩
    · unfold InSl4; simp [QX, Jm]; linear_combination (1 + 1) * inv2 * hX
    · funext i j; fin_cases i <;> fin_cases j <;> simp [QX, Jm] <;> ring
  · funext i j; simp only [add_ap, smul_ap, PX, QX, sub_ap]
    linear_combination (-(X i j)) * h2
  · intro A' B' hA' hB' hXe
    have hkP : ∀ i j, PX X i j = (1 + 1) * A' i j := by
      obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hA'
      obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hB'
      subst hXe
      intro i j; fin_cases i <;> fin_cases j <;> simp [PX, SpM, M6, Jm] <;> ring
    have hkQ : ∀ i j, QX X i j = (1 + 1) * B' i j := by
      obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hA'
      obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hB'
      subst hXe
      intro i j; fin_cases i <;> fin_cases j <;> simp [QX, SpM, M6, Jm] <;> ring
    refine ⟨?_, ?_⟩
    · funext i j; rw [smul_ap, hkP]; linear_combination (-(A' i j)) * h2
    · funext i j; rw [smul_ap, hkQ]; linear_combination (-(B' i j)) * h2

/-! ### part (2) -/

lemma alphaPrime_in : InLeviPrime (ofCR R) (alphaPrime (ofCR R)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [alphaPrime_eq]; unfold InSp4
  funext i j; fin_cases i <;> fin_cases j <;> simp [Jm]

lemma alphaLevi_in : InLevi (ofCR R) (alphaLevi (ofCR R)) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [alphaLevi_eq]; exact sp4_SpM _ _ _ _ _ _ _ _ _ _

lemma lp_iff (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (B : Mat4 R) (hB : InM5 (ofCR R) B) :
    ((∀ X : Mat4 R, InLeviPrime (ofCR R) X → mat4Bracket (ofCR R) X B = mat4Zero (ofCR R)) ↔
      ∃ c : R, B = m5OfCoords (ofCR R) (fun i => if i.val = 0 then c else (ofCR R).zero)) := by
  constructor
  · obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hB
    intro H
    have hα := H _ alphaPrime_in
    have e1 := congrFun (congrFun hα 0) 1
    have e2 := congrFun (congrFun hα 0) 2
    have e3 := congrFun (congrFun hα 1) 0
    have e4 := congrFun (congrFun hα 2) 0
    simp [alphaPrime_eq, M6] at e1 e2 e3 e4
    refine ⟨c0, ?_⟩
    rw [m5_diag]
    funext i j; fin_cases i <;> fin_cases j <;> simp [M6, e1, e2, e3, e4]
  · rintro ⟨c, hc⟩ X ⟨hX, z1, z2, z3, z4, z5, z6⟩
    obtain ⟨d0, d1, a01, a02, a03, a10, a12, a20, a21, a30, rfl⟩ := sp4_ex hX
    rw [hc, m5_diag]
    simp [SpM] at z1 z2 z3 z4 z5 z6
    funext i j; fin_cases i <;> fin_cases j <;> simp [SpM, M6, z1, z2, z3, z4, z5, z6] <;> ring

lemma l_zero (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (B : Mat4 R) (hB : InM5 (ofCR R) B)
    (H : ∀ X : Mat4 R, InLevi (ofCR R) X → mat4Bracket (ofCR R) X B = mat4Zero (ofCR R)) :
    B = mat4Zero (ofCR R) := by
  obtain ⟨c0, p, q, s1, s2, rfl⟩ := m5_ex inv2 h2 hB
  have L : ∀ d0 d1 a01 a10 : R, InLevi (ofCR R) (SpM d0 d1 a01 0 0 a10 0 0 0 0) :=
    fun d0 d1 a01 a10 => ⟨sp4_SpM _ _ _ _ _ _ _ _ _ _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have H1 := H _ (L 1 1 0 0)
  have H2 := H _ (L 1 (-1) 0 0)
  have H3 := H _ (L 0 0 1 0)
  have e1 := congrFun (congrFun H1 0) 2
  have e2 := congrFun (congrFun H1 2) 0
  have e3 := congrFun (congrFun H2 0) 1
  have e4 := congrFun (congrFun H2 1) 0
  have e5 := congrFun (congrFun H3 0) 1
  simp [SpM, M6] at e1 e2 e3 e4 e5
  have hq : q = 0 := by
    linear_combination inv2 * e1 - q * h2
  have hs2 : s2 = 0 := by
    linear_combination -inv2 * e2 - s2 * h2
  have hp : p = 0 := by
    linear_combination inv2 * e3 - p * h2
  have hs1 : s1 = 0 := by
    linear_combination -inv2 * e4 - s1 * h2
  have hc : c0 = 0 := by
    linear_combination -inv2 * e5 - c0 * h2
  subst hq hs2 hp hs1 hc
  funext i j; fin_cases i <;> fin_cases j <;> simp [M6]

/-! ### part (3) -/

def Jv (w : Fin 4 → R) : Fin 4 → R := ![w 3, w 2, -w 1, -w 0]
@[simp] lemma Jv0 (w : Fin 4 → R) : Jv w 0 = w 3 := rfl
@[simp] lemma Jv1 (w : Fin 4 → R) : Jv w 1 = w 2 := rfl
@[simp] lemma Jv2 (w : Fin 4 → R) : Jv w 2 = -w 1 := rfl
@[simp] lemma Jv3 (w : Fin 4 → R) : Jv w 3 = -w 0 := rfl

lemma rk_ap (v w : Fin 4 → R) (i j : Fin 4) : rankOneMat (ofCR R) v w i j = v i * Jv w j := by
  simp only [rankOneMat, sum4_eq, o_mul, J4_eq]
  fin_cases j <;> simp [Jm]

lemma sp_eq (v w : Fin 4 → R) :
    sympPair (ofCR R) v w = v 0 * w 3 + v 1 * w 2 - v 2 * w 1 - v 3 * w 0 := by
  simp only [sympPair, sum4_eq, o_mul, J4_eq]
  simp [Jm]; ring

lemma covA_symm (inv2 : R) (v w : Fin 4 → R) :
    coverProjSp4 (ofCR R) inv2 w v = coverProjSp4 (ofCR R) inv2 v w := by
  funext i j; simp only [coverProjSp4, smul_ap, add_ap]; ring

lemma cover (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (v w : Fin 4 → R)
    (hs : sympPair (ofCR R) v w = (ofCR R).zero) :
    InSl4 (ofCR R) (rankOneMat (ofCR R) v w) ∧
    mat4Mul (ofCR R) (rankOneMat (ofCR R) v w) (rankOneMat (ofCR R) v w) = mat4Zero (ofCR R) ∧
    InSp4 (ofCR R) (coverProjSp4 (ofCR R) inv2 v w) ∧
    InM5 (ofCR R) (coverProjM5 (ofCR R) inv2 v w) ∧
    rankOneMat (ofCR R) v w = mat4Add (ofCR R) (coverProjSp4 (ofCR R) inv2 v w)
      (coverProjM5 (ofCR R) inv2 v w) ∧
    mat4Mul (ofCR R) (coverProjSp4 (ofCR R) inv2 v w) (coverProjSp4 (ofCR R) inv2 v w) =
      mat4Zero (ofCR R) ∧
    coverProjSp4 (ofCR R) inv2 w v = coverProjSp4 (ofCR R) inv2 v w ∧
    coverProjM5 (ofCR R) inv2 w v = mat4Neg (ofCR R) (coverProjM5 (ofCR R) inv2 v w) := by
  rw [sp_eq, o_zero] at hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, covA_symm inv2 v w, ?_⟩
  · unfold InSl4; simp only [tr_eq, rk_ap, Jv0, Jv1, Jv2, Jv3, o_zero]; linear_combination hs
  · funext i j; simp only [mul_ap, rk_ap, zero_ap, Jv0, Jv1, Jv2, Jv3]
    linear_combination (v i * Jv w j) * hs
  · unfold InSp4; funext i j
    fin_cases i <;> fin_cases j <;> simp [coverProjSp4, rk_ap, Jm] <;> ring
  · refine ⟨?_, ?_⟩
    · unfold InSl4
      simp only [coverProjM5, tr_eq, smul_ap, sub_ap, rk_ap, Jv0, Jv1, Jv2, Jv3, o_zero]
      linear_combination (1 + 1) * inv2 * hs
    · funext i j; fin_cases i <;> fin_cases j <;> simp [coverProjM5, rk_ap, Jm] <;> ring
  · funext i j; simp only [coverProjSp4, coverProjM5, add_ap, smul_ap, sub_ap]
    linear_combination (-(rankOneMat (ofCR R) v w i j)) * h2
  · funext i j
    simp only [coverProjSp4, mul_ap, smul_ap, add_ap, rk_ap, zero_ap, Jv0, Jv1, Jv2, Jv3]
    linear_combination inv2 ^ 2 * (v i * Jv w j - w i * Jv v j) * hs
  · funext i j; simp only [coverProjM5, smul_ap, sub_ap, neg_ap]; ring

lemma witness (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (h1 : (ofCR R).one ≠ (ofCR R).zero) :
    ∃ v0 w0 : Fin 4 → R,
      sympPair (ofCR R) v0 w0 = (ofCR R).zero ∧
      coverProjSp4 (ofCR R) inv2 v0 w0 ≠ mat4Zero (ofCR R) ∧
      coverProjM5 (ofCR R) inv2 v0 w0 ≠ mat4Zero (ofCR R) ∧
      rankOneMat (ofCR R) v0 w0 ≠ rankOneMat (ofCR R) w0 v0 ∧
      coverProjSp4 (ofCR R) inv2 w0 v0 = coverProjSp4 (ofCR R) inv2 v0 w0 := by
  have h1' : (1 : R) ≠ 0 := h1
  refine ⟨![1, 0, 0, 0], ![0, 1, 0, 0], ?_, ?_, ?_, ?_, covA_symm _ _ _⟩
  · rw [sp_eq]; simp
  · intro h; have e := congrFun (congrFun h 0) 2
    simp [coverProjSp4, rk_ap] at e
    apply h1'
    linear_combination -h2 + (1 + 1) * e
  · intro h; have e := congrFun (congrFun h 0) 2
    simp [coverProjM5, rk_ap] at e
    apply h1'
    linear_combination -h2 + (1 + 1) * e
  · intro h; have e := congrFun (congrFun h 0) 2
    simp [rk_ap] at e
    apply h1'
    linear_combination e

/-! ### part (4) -/

lemma orbit_gen (a g gInv : Mat4 R) (c : R)
    (hg1 : mat4Mul (ofCR R) g gInv = mat4Id (ofCR R))
    (hg2 : mat4Mul (ofCR R) gInv g = mat4Id (ofCR R))
    (hg3 : mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Trans g) (J4 (ofCR R))) g = J4 (ofCR R))
    (ka : ∀ Z, mat4Mul (ofCR R) (mat4Trans a) (mat4Mul (ofCR R) (J4 (ofCR R)) Z) =
      mat4Neg (ofCR R) (mat4Mul (ofCR R) (J4 (ofCR R)) (mat4Mul (ofCR R) a Z)))
    (haaa : ∀ Z, mat4Mul (ofCR R) a (mat4Mul (ofCR R) a (mat4Mul (ofCR R) a Z)) =
      mat4Smul (ofCR R) c (mat4Mul (ofCR R) a Z)) :
    InSp4 (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv) ∧
    mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv)
      (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv)) (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv)
      = mat4Smul (ofCR R) c (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv) ∧
    mat4Trace (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv)
      (mat4Mul (ofCR R) (mat4Mul (ofCR R) g a) gInv)) = mat4Trace (ofCR R) (mat4Mul (ofCR R) a a) := by
  have k : ∀ Z, mat4Mul (ofCR R) gInv (mat4Mul (ofCR R) g Z) = Z := fun Z => by
    rw [← mul_assoc4, hg2, id_mul4]
  have kA : mat4Mul (ofCR R) (mat4Trans g) (J4 (ofCR R)) = mat4Mul (ofCR R) (J4 (ofCR R)) gInv := by
    calc _ = mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Trans g) (J4 (ofCR R)))
            (mat4Mul (ofCR R) g gInv) := by rw [hg1, mul_id4]
      _ = mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Trans g) (J4 (ofCR R))) g)
            gInv := by rw [mul_assoc4 _ g gInv]
      _ = _ := by rw [hg3]
  have kB0 : mat4Mul (ofCR R) (mat4Trans gInv) (J4 (ofCR R)) = mat4Mul (ofCR R) (J4 (ofCR R)) g := by
    calc _ = mat4Mul (ofCR R) (mat4Trans gInv)
            (mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Trans g) (J4 (ofCR R))) g) := by rw [hg3]
      _ = mat4Mul (ofCR R) (mat4Trans (mat4Mul (ofCR R) g gInv))
            (mat4Mul (ofCR R) (J4 (ofCR R)) g) := by rw [trans_mul4]; simp only [mul_assoc4]
      _ = _ := by rw [hg1, trans_id4, id_mul4]
  have kB : ∀ Z, mat4Mul (ofCR R) (mat4Trans gInv) (mat4Mul (ofCR R) (J4 (ofCR R)) Z) =
      mat4Mul (ofCR R) (J4 (ofCR R)) (mat4Mul (ofCR R) g Z) := fun Z => by
    rw [← mul_assoc4, kB0, mul_assoc4]
  have e : ∀ P Q : Mat4 R, mat4Mul (ofCR R) (mat4Mul (ofCR R) (mat4Mul (ofCR R) g P) gInv)
      (mat4Mul (ofCR R) (mat4Mul (ofCR R) g Q) gInv) =
      mat4Mul (ofCR R) g (mat4Mul (ofCR R) (mat4Mul (ofCR R) P Q) gInv) := fun P Q => by
    simp only [mul_assoc4, k]
  refine ⟨?_, ?_, ?_⟩
  · show mat4Mul (ofCR R) (mat4Trans _) (J4 (ofCR R)) = mat4Neg (ofCR R) (mat4Mul (ofCR R) (J4 (ofCR R)) _)
    simp only [trans_mul4, mul_assoc4, kA, ka, mul_neg4, kB]
  · simp only [mul_assoc4, k, haaa, mul_smul4]
  · rw [e, tr_comm4, mul_assoc4, hg2, mul_id4]

lemma orbit (t : R) (g gInv : Mat4 R) (hg : IsSp4Group (ofCR R) g gInv) :
    let Xt := mat4Mul (ofCR R) (mat4Mul (ofCR R) g (mat4Smul (ofCR R) t (alphaPrime (ofCR R)))) gInv
    InSp4 (ofCR R) Xt ∧
    mat4Mul (ofCR R) (mat4Mul (ofCR R) Xt Xt) Xt = mat4Smul (ofCR R) ((ofCR R).mul t t) Xt ∧
    mat4Trace (ofCR R) (mat4Mul (ofCR R) Xt Xt) = (ofCR R).mul (ofCR R).two ((ofCR R).mul t t) := by
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have ka : ∀ Z, mat4Mul (ofCR R) (mat4Trans (mat4Smul (ofCR R) t (alphaPrime (ofCR R))))
      (mat4Mul (ofCR R) (J4 (ofCR R)) Z) = mat4Neg (ofCR R) (mat4Mul (ofCR R) (J4 (ofCR R))
        (mat4Mul (ofCR R) (mat4Smul (ofCR R) t (alphaPrime (ofCR R))) Z)) := fun Z => by
    funext i j; fin_cases i <;> simp [alphaPrime_eq, Jm]
  have haaa : ∀ Z, mat4Mul (ofCR R) (mat4Smul (ofCR R) t (alphaPrime (ofCR R)))
      (mat4Mul (ofCR R) (mat4Smul (ofCR R) t (alphaPrime (ofCR R)))
        (mat4Mul (ofCR R) (mat4Smul (ofCR R) t (alphaPrime (ofCR R))) Z)) =
      mat4Smul (ofCR R) (t * t) (mat4Mul (ofCR R) (mat4Smul (ofCR R) t (alphaPrime (ofCR R))) Z) :=
    fun Z => by funext i j; fin_cases i <;> simp [alphaPrime_eq] <;> ring
  obtain ⟨p1, p2, p3⟩ := orbit_gen _ g gInv (t * t) hg1 hg2 hg3 ka haaa
  intro Xt
  exact ⟨p1, p2, p3.trans (by simp [alphaPrime_eq]; ring)⟩

lemma tr_ne (inv2 : R) (h2 : (1 + 1) * inv2 = 1) (t : R) (ht : (ofCR R).mul t t ≠ (ofCR R).zero) :
    let Xt := mat4Smul (ofCR R) t (alphaPrime (ofCR R))
    mat4Sub (ofCR R) (mat4Smul (ofCR R) ((ofCR R).mul (ofCR R).two (ofCR R).two)
      (mat4Mul (ofCR R) Xt Xt))
      (mat4Smul (ofCR R) (mat4Trace (ofCR R) (mat4Mul (ofCR R) Xt Xt)) (mat4Id (ofCR R))) ≠
      mat4Zero (ofCR R) := by
  intro Xt h
  have e := congrFun (congrFun h 0) 0
  simp [Xt, alphaPrime_eq] at e
  apply ht
  show t * t = 0
  linear_combination inv2 * e - (t * t) * h2

def dualCR (R : Type) [CommRing R] : CommRingData (DualNum R) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.re + y.re, x.du + y.du⟩
  neg x := ⟨-x.re, -x.du⟩
  mul x y := ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩
  add_assoc a b c := by
    cases a; cases b; cases c; simp only [DualNum.mk.injEq]; constructor <;> ring
  add_comm a b := by cases a; cases b; simp only [DualNum.mk.injEq]; constructor <;> ring
  zero_add a := by cases a; simp only [DualNum.mk.injEq]; constructor <;> ring
  add_left_neg a := by cases a; simp only [DualNum.mk.injEq]; constructor <;> ring
  mul_assoc a b c := by
    cases a; cases b; cases c; simp only [DualNum.mk.injEq]; constructor <;> ring
  mul_comm a b := by cases a; cases b; simp only [DualNum.mk.injEq]; constructor <;> ring
  one_mul a := by cases a; simp only [DualNum.mk.injEq]; constructor <;> ring
  left_distrib a b c := by
    cases a; cases b; cases c; simp only [DualNum.mk.injEq]; constructor <;> ring

lemma dual_is : IsDualRing (ofCR R) (dualCR R) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

lemma dual_main (dr : CommRingData (DualNum R)) (hdr : IsDualRing (ofCR R) dr)
    (h1 : (ofCR R).one ≠ (ofCR R).zero) :
    ∃ X : Mat4 (DualNum R),
      InSp4 dr X ∧
      mat4Mul dr (mat4Mul dr X X) X = mat4Zero dr ∧
      mat4Trace dr (mat4Mul dr X X) = dr.zero ∧
      InM5 dr (mat4Mul dr X X) ∧
      mat4Mul dr X X ≠ mat4Zero dr ∧
      mat4Mul dr (mat4Mul dr X X) (mat4Mul dr X X) = mat4Zero dr := by
  obtain ⟨inst2, rfl⟩ := eq_ofCR dr
  obtain ⟨hz, -, -, -, hm⟩ := hdr
  have hz' : (0 : DualNum R) = ⟨0, 0⟩ := hz
  have hm' : ∀ x y : DualNum R, x * y = ⟨x.re * y.re, x.re * y.du + x.du * y.re⟩ := hm
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : DualNum R, ε * ε = 0 ∧ ε ≠ 0 :=
    ⟨⟨0, 1⟩, by rw [hm', hz']; simp, by
      rw [hz']; intro h; injection h with h3 h4; exact h1 h4⟩
  refine ⟨![![0, 0, 0, 1], ![ε, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, -ε, 0]], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold InSp4; funext i j; fin_cases i <;> fin_cases j <;> simp [Jm]
  · funext i j; fin_cases i <;> fin_cases j <;> simp [hε]
  · simp
  · refine ⟨?_, ?_⟩
    · unfold InSl4; simp
    · funext i j; fin_cases i <;> fin_cases j <;> simp [Jm]
  · intro h; have e := congrFun (congrFun h 1) 3
    simp at e; exact hε0 e
  · funext i j; fin_cases i <;> fin_cases j <;> simp

end
end OMA.P_mo_89075

theorem OMA.solution : type_of% @OMA.S_mo_89075.main := by
  intro R r inv2 h2
  obtain ⟨inst, rfl⟩ := OMA.P_mo_89075.eq_ofCR r
  have h2' : (1 + 1) * inv2 = (1 : R) := h2
  exact ⟨fun X hX => OMA.P_mo_89075.p_a X hX,
    fun c => by rw [OMA.P_mo_89075.sp4c_eq]; exact OMA.P_mo_89075.sp4_SpM _ _ _ _ _ _ _ _ _ _,
    fun X hX => OMA.P_mo_89075.p_c X hX,
    fun c1 c2 h => OMA.P_mo_89075.p_d c1 c2 h,
    fun c => by rw [OMA.P_mo_89075.m5c_eq]; exact OMA.P_mo_89075.m5_M6 _ _ _ _ _,
    fun X hX => OMA.P_mo_89075.p_f inv2 h2' X hX,
    fun c1 c2 h => OMA.P_mo_89075.p_g c1 c2 h,
    fun A B hA hB => OMA.P_mo_89075.brk inv2 h2' A B hA hB,
    fun A hA => OMA.P_mo_89075.sq_m5 A hA,
    fun X hX => OMA.P_mo_89075.decomp inv2 h2' X hX,
    ⟨OMA.P_mo_89075.alphaPrime_in, OMA.P_mo_89075.alphaLevi_in⟩,
    fun B hB => OMA.P_mo_89075.lp_iff inv2 h2' B hB,
    fun B hB H => OMA.P_mo_89075.l_zero inv2 h2' B hB H,
    fun v w hs => OMA.P_mo_89075.cover inv2 h2' v w hs,
    fun h1 => OMA.P_mo_89075.witness inv2 h2' h1,
    fun t g gInv hg => OMA.P_mo_89075.orbit t g gInv hg,
    fun t ht => OMA.P_mo_89075.tr_ne inv2 h2' t ht,
    ⟨⟨OMA.P_mo_89075.dualCR R, OMA.P_mo_89075.dual_is⟩,
      fun dr hdr h1 => OMA.P_mo_89075.dual_main dr hdr h1⟩⟩
