import OMAStatements.S_arxiv_1904_12797

/-!
Independent explicit thirteen-point counterexample to Ball--Pepe Conjecture 7.
The field is ZMod 131071; the points are (1,t,t²,t³,t⁴), t=1,...,12,
together with (1,0,1,0,2). Five independent quadrics vanish on these
points, but projection from the last point admits at most one quadric.

Own construction and proof: d8. Exact statement credit: @marcusbuffett,
formalization PR #98879. Source: S. Ball and V. Pepe, Discrete Mathematics
343 (2020), 112007, DOI 10.1016/j.disc.2020.112007, Conjecture 7.
-/

namespace D8Quadrics
open OMA.S_arxiv_1904_12797
open scoped BigOperators
abbrev K := ZMod 131071
instance : Fact (Nat.Prime 131071) := ⟨by norm_num⟩

def enum4 (i : Fin 10) : Monomial 4 :=
  match i.val with
  | 0 => ⟨(0, 0), by decide⟩
  | 1 => ⟨(0, 1), by decide⟩
  | 2 => ⟨(0, 2), by decide⟩
  | 3 => ⟨(0, 3), by decide⟩
  | 4 => ⟨(1, 1), by decide⟩
  | 5 => ⟨(1, 2), by decide⟩
  | 6 => ⟨(1, 3), by decide⟩
  | 7 => ⟨(2, 2), by decide⟩
  | 8 => ⟨(2, 3), by decide⟩
  | _ => ⟨(3, 3), by decide⟩

private theorem enum4_bijective : Function.Bijective enum4 := by decide

noncomputable def equiv4 : Fin 10 ≃ Monomial 4 :=
  Equiv.ofBijective enum4 enum4_bijective

def enum5 (i : Fin 15) : Monomial 5 :=
  match i.val with
  | 0 => ⟨(0, 0), by decide⟩
  | 1 => ⟨(0, 1), by decide⟩
  | 2 => ⟨(0, 2), by decide⟩
  | 3 => ⟨(0, 3), by decide⟩
  | 4 => ⟨(0, 4), by decide⟩
  | 5 => ⟨(1, 1), by decide⟩
  | 6 => ⟨(1, 2), by decide⟩
  | 7 => ⟨(1, 3), by decide⟩
  | 8 => ⟨(1, 4), by decide⟩
  | 9 => ⟨(2, 2), by decide⟩
  | 10 => ⟨(2, 3), by decide⟩
  | 11 => ⟨(2, 4), by decide⟩
  | 12 => ⟨(3, 3), by decide⟩
  | 13 => ⟨(3, 4), by decide⟩
  | _ => ⟨(4, 4), by decide⟩

private theorem enum5_bijective : Function.Bijective enum5 := by decide

noncomputable def equiv5 : Fin 15 ≃ Monomial 5 :=
  Equiv.ofBijective enum5 enum5_bijective

def curve (t : K) : Vec K 5 := ![1, t, t^2, t^3, t^4]
def center : Vec K 5 := ![1, 0, 1, 0, 2]
def projected (t : K) : Vec K 4 := ![t, t^2-1, t^3, t^4-2]
def time (i : Fin 13) : K := (i.val + 1 : ℕ)
def points (i : Fin 13) : Vec K 5 := if i.val < 12 then curve (time i) else center

private theorem time_injective : Function.Injective time := by decide

def evalMatrix : Matrix (Fin 9) (Fin 10) K :=
  Matrix.of ![![1, 0, 1, 131070, 0, 0, 0, 1, 131070, 1],
    ![4, 6, 16, 28, 9, 24, 42, 64, 112, 196],
    ![9, 24, 81, 237, 64, 216, 632, 729, 2133, 6241],
    ![16, 60, 256, 1016, 225, 960, 3810, 4096, 16256, 64516],
    ![25, 120, 625, 3115, 576, 3000, 14952, 15625, 77875, 125987],
    ![36, 210, 1296, 7764, 1225, 7560, 45290, 46656, 17362, 101584],
    ![49, 336, 2401, 16793, 2304, 16464, 115152, 117649, 36431, 119148],
    ![64, 504, 4096, 32752, 3969, 32256, 126851, 2, 130063, 114819],
    ![81, 720, 6561, 59031, 6400, 58320, 436, 7157, 62955, 29193]]

def reconstruct : Matrix (Fin 10) (Fin 9) K :=
  Matrix.of ![![90584, 21439, 27675, 83892, 107996, 85888, 31121, 16080, 59611],
    ![52999, 16332, 22517, 33815, 28408, 36541, 35098, 43694, 123809],
    ![79620, 58774, 19152, 84722, 8809, 82870, 81084, 64213, 45039],
    ![114176, 84478, 12876, 12421, 67881, 88659, 2160, 42272, 99361],
    ![17095, 62067, 59429, 4245, 43814, 51618, 12050, 7481, 4344],
    ![55852, 27298, 37909, 37468, 14938, 98125, 8941, 17075, 95607],
    ![69677, 64079, 128887, 8373, 79645, 50243, 87017, 25850, 10513],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![16917, 46473, 118510, 118146, 63715, 42052, 63533, 88759, 97250],
    ![91961, 50738, 84559, 93024, 14791, 93024, 84559, 50738, 91961]]

def kernelVector : Fin 10 → K := ![2, 0, -3, 0, 2, 0, -1, 1, 0, 0]

def remainderMatrix : Matrix (Fin 10) (Fin 10) K :=
  Matrix.of fun i j => (if j = i then 1 else 0) - (if j = 7 then kernelVector i else 0)

set_option maxRecDepth 4000 in
private theorem reconstruction_certificate : reconstruct * evalMatrix = remainderMatrix := by
  decide

private theorem eval_matrix_certificate :
    evalMatrix = Matrix.of (fun (i : Fin 9) (j : Fin 10) =>
      projected ((i.val + 1 : ℕ) : K) (enum4 j).val.1 *
        projected ((i.val + 1 : ℕ) : K) (enum4 j).val.2) := by
  decide

private theorem eval_entry_certificate (i : Fin 9) (j : Fin 10) :
    evalMatrix i j =
      projected ((i.val + 1 : ℕ) : K) (enum4 j).val.1 *
        projected ((i.val + 1 : ℕ) : K) (enum4 j).val.2 :=
  congrFun (congrFun eval_matrix_certificate i) j

lemma remainder_mulVec (v : Fin 10 → K) :
    remainderMatrix.mulVec v = fun i => v i - kernelVector i * v 7 := by
  funext i
  simp [remainderMatrix, Matrix.mulVec, dotProduct, sub_mul, ite_mul,
    Finset.sum_sub_distrib]

lemma eval_kernel (v : Fin 10 → K) (h : evalMatrix.mulVec v = 0) :
    v = v 7 • kernelVector := by
  have hr : remainderMatrix.mulVec v = 0 := by
    rw [← reconstruction_certificate, ← Matrix.mulVec_mulVec, h]
    exact Matrix.mulVec_zero _
  rw [remainder_mulVec] at hr
  funext i
  have hi := congrFun hr i
  simp only [Pi.zero_apply, sub_eq_zero] at hi
  simpa [Pi.smul_apply, smul_eq_mul, mul_comm] using hi

noncomputable def coords (q : Quadric K 4) : Fin 10 → K := fun i => q (enum4 i)

lemma eval_as_matrix (q : Quadric K 4) (i : Fin 9) :
    evalQuad (projected ((i.val + 1 : ℕ) : K)) q = (evalMatrix.mulVec (coords q)) i := by
  let x := projected ((i.val + 1 : ℕ) : K)
  calc
    evalQuad x q = ∑ j : Fin 10, q (enum4 j) *
        (x (enum4 j).val.1 * x (enum4 j).val.2) :=
      (Equiv.sum_comp equiv4 (fun m : Monomial 4 =>
        q m * (x m.val.1 * x m.val.2))).symm
    _ = (evalMatrix.mulVec (coords q)) i := by
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      exact (mul_comm (q (enum4 j)) (x (enum4 j).val.1 * x (enum4 j).val.2)).trans
        (congrArg (fun z : K => z * q (enum4 j)) (eval_entry_certificate i j).symm)

lemma eval_sum5 (x : Vec K 5) (q : Quadric K 5) :
    evalQuad x q = ∑ j : Fin 15, q (enum5 j) *
      (x (enum5 j).val.1 * x (enum5 j).val.2) :=
  (Equiv.sum_comp equiv5 (fun m : Monomial 5 =>
    q m * (x m.val.1 * x m.val.2))).symm

lemma eval_formula5 (x : Vec K 5) (q : Quadric K 5) :
    evalQuad x q =
      (q (⟨(0, 0), by decide⟩ : Monomial 5) * (x 0 * x 0) + (q (⟨(0, 1), by decide⟩ : Monomial 5) * (x 0 * x 1) + (q (⟨(0, 2), by decide⟩ : Monomial 5) * (x 0 * x 2) + (q (⟨(0, 3), by decide⟩ : Monomial 5) * (x 0 * x 3) + (q (⟨(0, 4), by decide⟩ : Monomial 5) * (x 0 * x 4) + (q (⟨(1, 1), by decide⟩ : Monomial 5) * (x 1 * x 1) + (q (⟨(1, 2), by decide⟩ : Monomial 5) * (x 1 * x 2) + (q (⟨(1, 3), by decide⟩ : Monomial 5) * (x 1 * x 3) + (q (⟨(1, 4), by decide⟩ : Monomial 5) * (x 1 * x 4) + (q (⟨(2, 2), by decide⟩ : Monomial 5) * (x 2 * x 2) + (q (⟨(2, 3), by decide⟩ : Monomial 5) * (x 2 * x 3) + (q (⟨(2, 4), by decide⟩ : Monomial 5) * (x 2 * x 4) + (q (⟨(3, 3), by decide⟩ : Monomial 5) * (x 3 * x 3) + (q (⟨(3, 4), by decide⟩ : Monomial 5) * (x 3 * x 4) + (q (⟨(4, 4), by decide⟩ : Monomial 5) * (x 4 * x 4) + 0))))))))))))))) := by
  rw [eval_sum5]
  simp only [Fin.sum_univ_succ]
  rfl

def basisQuad (i : Fin 5) (m : Monomial 5) : K :=
  match i.val, m.val.1.val, m.val.2.val with
  | 0, 0, 3 => 1
  | 0, 1, 2 => -1
  | 1, 1, 4 => 1
  | 1, 2, 3 => -1
  | 2, 0, 2 => -2
  | 2, 0, 4 => 1
  | 2, 1, 1 => 2
  | 2, 1, 3 => -1
  | 3, 0, 2 => 1
  | 3, 1, 1 => -1
  | 3, 1, 3 => 1
  | 3, 2, 2 => -1
  | 4, 0, 2 => -2
  | 4, 1, 1 => 2
  | 4, 2, 4 => 1
  | 4, 3, 3 => -1
  | _, _, _ => 0

set_option maxHeartbeats 600000 in
lemma basis_on_curve (i : Fin 5) (t : K) : evalQuad (curve t) (basisQuad i) = 0 := by
  rw [eval_formula5]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, enum5, basisQuad, curve,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] <;> ring

set_option maxHeartbeats 600000 in
lemma basis_on_center (i : Fin 5) : evalQuad center (basisQuad i) = 0 := by
  rw [eval_formula5]
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ, enum5, basisQuad, center,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma basis_mem (i : Fin 5) : basisQuad i ∈ quadricsThrough points := by
  simp only [quadricsThrough, Submodule.mem_iInf, LinearMap.mem_ker]
  intro j
  by_cases hj : j.val < 12
  · simpa only [points, if_pos hj] using basis_on_curve i (time j)
  · simpa only [points, if_neg hj] using basis_on_center i

lemma basis_independent : LinearIndependent K basisQuad := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro f hf i
  have h0 := congrFun hf (⟨(0, 3), by decide⟩ : Monomial 5)
  have h1 := congrFun hf (⟨(1, 4), by decide⟩ : Monomial 5)
  have h2 := congrFun hf (⟨(0, 4), by decide⟩ : Monomial 5)
  have h3 := congrFun hf (⟨(2, 2), by decide⟩ : Monomial 5)
  have h4 := congrFun hf (⟨(2, 4), by decide⟩ : Monomial 5)
  norm_num [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisQuad] at h0 h1 h2 h3 h4
  fin_cases i <;> assumption

lemma dimension_lower : 5 ≤ Module.finrank K (quadricsThrough points) := by
  let u : Fin 5 → quadricsThrough points := fun i => ⟨basisQuad i, basis_mem i⟩
  have hu : LinearIndependent K u :=
    LinearIndependent.of_comp (quadricsThrough points).subtype basis_independent
  simpa using hu.fintype_card_le_finrank

end D8Quadrics


namespace D8ArcAlgebra
variable {R : Type*} [CommRing R]

def d3 (a b c d e f g h i : R) : R :=
  a*e*i-a*f*h-b*d*i+b*f*g+c*d*h-c*e*g

def expansion4 (A : Matrix (Fin 4) (Fin 4) R) : R :=
  (((-1 : R)^0 * A 0 0 * d3 (A 1 1) (A 1 2) (A 1 3) (A 2 1) (A 2 2) (A 2 3) (A 3 1) (A 3 2) (A 3 3)) + (((-1 : R)^1 * A 0 1 * d3 (A 1 0) (A 1 2) (A 1 3) (A 2 0) (A 2 2) (A 2 3) (A 3 0) (A 3 2) (A 3 3)) + (((-1 : R)^2 * A 0 2 * d3 (A 1 0) (A 1 1) (A 1 3) (A 2 0) (A 2 1) (A 2 3) (A 3 0) (A 3 1) (A 3 3)) + (((-1 : R)^3 * A 0 3 * d3 (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1) (A 2 2) (A 3 0) (A 3 1) (A 3 2)) + 0))))

lemma determinant4 (A : Matrix (Fin 4) (Fin 4) R) : Matrix.det A = expansion4 A := by
  erw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three]
  rfl

def V4 (a b c d : R) : R := (b-a)*(c-a)*(d-a)*(c-b)*(d-b)*(d-c)
def E2 (a b c d : R) : R := a*b+a*c+a*d+b*c+b*d+c*d
def E4 (a b c d : R) : R := a*b*c*d

def minor0 (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![a, a^2, a^3, a^4], ![b, b^2, b^3, b^4], ![c, c^2, c^3, c^4], ![d, d^2, d^3, d^4]]

lemma determinant_minor0 (a b c d : R) :
    Matrix.det (minor0 a b c d) = E4 a b c d * V4 a b c d := by
  rw [determinant4]
  norm_num [expansion4, d3, minor0, Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [V4, E2, E4]
  ring

def minor2 (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, a, a^3, a^4], ![1, b, b^3, b^4], ![1, c, c^3, c^4], ![1, d, d^3, d^4]]

lemma determinant_minor2 (a b c d : R) :
    Matrix.det (minor2 a b c d) = E2 a b c d * V4 a b c d := by
  rw [determinant4]
  norm_num [expansion4, d3, minor2, Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [V4, E2, E4]
  ring

def minor4 (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of ![![1, a, a^2, a^3], ![1, b, b^2, b^3], ![1, c, c^2, c^3], ![1, d, d^2, d^3]]

lemma determinant_minor4 (a b c d : R) :
    Matrix.det (minor4 a b c d) = V4 a b c d := by
  rw [determinant4]
  norm_num [expansion4, d3, minor4, Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [V4, E2, E4]
  ring

def outlierMatrix (a b c d : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of ![![1, a, a^2, a^3, a^4], ![1, b, b^2, b^3, b^4], ![1, c, c^2, c^3, c^4], ![1, d, d^2, d^3, d^4], ![1, 0, 1, 0, 2]]

lemma outlier_minor0 (a b c d : R) :
    (outlierMatrix a b c d).submatrix (4 : Fin 5).succAbove (0 : Fin 5).succAbove =
      minor0 a b c d := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma outlier_minor2 (a b c d : R) :
    (outlierMatrix a b c d).submatrix (4 : Fin 5).succAbove (2 : Fin 5).succAbove =
      minor2 a b c d := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma outlier_minor4 (a b c d : R) :
    (outlierMatrix a b c d).submatrix (4 : Fin 5).succAbove (4 : Fin 5).succAbove =
      minor4 a b c d := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma determinant_outlier (a b c d : R) :
    Matrix.det (outlierMatrix a b c d) = V4 a b c d * (E4 a b c d + E2 a b c d + 2) := by
  erw [Matrix.det_succ_row _ (4 : Fin 5)]
  simp only [Fin.sum_univ_succ]
  erw [outlier_minor0, outlier_minor2, outlier_minor4]
  norm_num [outlierMatrix, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  rw [determinant_minor0, determinant_minor2, determinant_minor4]
  ring

end D8ArcAlgebra

namespace D8Quadrics
open OMA.S_arxiv_1904_12797 D8ArcAlgebra Set
open scoped BigOperators

def HNat (a b c d : ℕ) : ℕ := (a*b)*(c*d) + (a*b+a*c+a*d+b*c+b*d+c*d) + 2

lemma HNat_bound (a b c d : ℕ) (ha : a ≤ 12) (hb : b ≤ 12)
    (hc : c ≤ 12) (hd : d ≤ 12) : 0 < HNat a b c d ∧ HNat a b c d < 131071 := by
  have hab : a*b ≤ 144 := Nat.mul_le_mul ha hb
  have hac : a*c ≤ 144 := Nat.mul_le_mul ha hc
  have had : a*d ≤ 144 := Nat.mul_le_mul ha hd
  have hbc : b*c ≤ 144 := Nat.mul_le_mul hb hc
  have hbd : b*d ≤ 144 := Nat.mul_le_mul hb hd
  have hcd : c*d ≤ 144 := Nat.mul_le_mul hc hd
  have hp : (a*b)*(c*d) ≤ 20736 := Nat.mul_le_mul hab hcd
  unfold HNat
  omega

lemma H_nonzero (a b c d : ℕ) (ha : a ≤ 12) (hb : b ≤ 12)
    (hc : c ≤ 12) (hd : d ≤ 12) :
    E4 (a : K) b c d + E2 (a : K) b c d + 2 ≠ 0 := by
  have hbnd := HNat_bound a b c d ha hb hc hd
  have he : E4 (a : K) b c d + E2 (a : K) b c d + 2 = (HNat a b c d : K) := by
    simp [E4, E2, HNat, Nat.cast_add, Nat.cast_mul]
    ring
  rw [he]
  intro hz
  have hdvd : 131071 ∣ HNat a b c d :=
    (ZMod.natCast_eq_zero_iff (HNat a b c d) 131071).mp hz
  exact Nat.not_dvd_of_pos_of_lt hbnd.1 hbnd.2 hdvd

lemma points_isArc : IsArc points := by
  constructor
  · intro i hi
    have hz := congrFun hi (0 : Fin 5)
    by_cases hh : i.val < 12 <;>
      norm_num [points, hh, curve, center] at hz
  · intro f hf
    have ht : Function.Injective (fun i : Fin 5 => time (f i)) :=
      time_injective.comp hf.injective
    by_cases hh : (f 4).val < 12
    · have hall (i : Fin 5) : (f i).val < 12 := by
        have hi : i ≤ (4 : Fin 5) := by omega
        have hfi := hf.monotone hi
        change (f i).val ≤ (f 4).val at hfi
        omega
      have hm : Matrix.of (fun i j : Fin 5 => points (f i) j) =
          Matrix.vandermonde (fun i : Fin 5 => time (f i)) := by
        ext i j
        fin_cases j <;>
          simp [points, hall, curve, Matrix.vandermonde_apply,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      rw [hm]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
    · have he : (f 4).val = 12 := by have := (f 4).isLt; omega
      have hl : f 4 = 12 := Fin.ext he
      have h0 : (f 0).val < 12 := by
        have hh := hf (show (0 : Fin 5) < 4 by decide)
        change (f 0).val < (f 4).val at hh
        omega
      have h1 : (f 1).val < 12 := by
        have hh := hf (show (1 : Fin 5) < 4 by decide)
        change (f 1).val < (f 4).val at hh
        omega
      have h2 : (f 2).val < 12 := by
        have hh := hf (show (2 : Fin 5) < 4 by decide)
        change (f 2).val < (f 4).val at hh
        omega
      have h3 : (f 3).val < 12 := by
        have hh := hf (show (3 : Fin 5) < 4 by decide)
        change (f 3).val < (f 4).val at hh
        omega
      have hm : Matrix.of (fun i j : Fin 5 => points (f i) j) =
          outlierMatrix (time (f 0)) (time (f 1)) (time (f 2)) (time (f 3)) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [points, curve, center, outlierMatrix, h0, h1, h2, h3, hl,
            Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      rw [hm, determinant_outlier]
      apply mul_ne_zero
      · unfold V4
        repeat' apply mul_ne_zero
        all_goals exact sub_ne_zero.mpr (ht.ne (by decide))
      · exact H_nonzero _ _ _ _ (by omega) (by omega) (by omega) (by omega)

def projection : Vec K 5 →ₗ[K] Vec K 4 where
  toFun z := ![z 1, z 2 - z 0, z 3, z 4 - 2*z 0]
  map_add' z w := by
    funext i
    fin_cases i <;>
      simp [Pi.add_apply, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  map_smul' a z := by
    funext i
    fin_cases i <;>
      simp [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

lemma projection_curve (t : K) : projection (curve t) = projected t := by
  funext i
  fin_cases i <;>
    simp [projection, curve, projected,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma projection_center : projection center = 0 := by
  funext i
  fin_cases i <;>
    norm_num [projection, center,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma center_nonzero : center ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 5)
  norm_num [center] at hh

lemma projection_surjective : Function.Surjective projection := by
  intro y
  refine ⟨![0, y 0, y 1, y 2, y 3], ?_⟩
  funext i
  fin_cases i <;>
    simp [projection, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]

lemma projection_ker : LinearMap.ker projection =
    Submodule.span K (Set.range (fun _ : Fin 1 => center)) := by
  have hr : Set.range (fun _ : Fin 1 => center) = {center} := by simp
  rw [hr]
  apply le_antisymm
  · intro z hz
    change projection z = 0 at hz
    have h0 := congrFun hz (0 : Fin 4)
    have h1 := congrFun hz (1 : Fin 4)
    have h2 := congrFun hz (2 : Fin 4)
    have h3 := congrFun hz (3 : Fin 4)
    simp only [projection, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, sub_eq_zero] at h0 h1 h2 h3
    apply Submodule.mem_span_singleton.mpr
    refine ⟨z 0, ?_⟩
    funext i
    fin_cases i <;>
      simp [center, Pi.smul_apply, smul_eq_mul, h0, h1, h2, h3, mul_comm,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
  · apply Submodule.span_le.mpr
    intro z hz
    have hz' : z = center := Set.mem_singleton_iff.mp hz
    subst z
    exact projection_center

lemma point_common_zero (i : Fin 13) (q : quadricsThrough points) :
    evalQuad (points i) q.val = 0 := by
  have h := q.property
  simp only [quadricsThrough, Submodule.mem_iInf, LinearMap.mem_ker] at h
  exact h i

private def embed9 (i : Fin 9) : Fin 13 := ⟨i.val, by omega⟩

lemma projection_points (i : Fin 9) :
    projection (points (embed9 i)) = projected ((i.val + 1 : ℕ) : K) := by
  have hi : (embed9 i).val < 12 := by dsimp [embed9]; omega
  simp only [points, if_pos hi, projection_curve]
  rfl

private theorem smalltime_nonzero : ∀ i : Fin 13, time i ≠ 0 := by decide

lemma projected_nonzero (i : Fin 9) : projected ((i.val + 1 : ℕ) : K) ≠ 0 := by
  intro h
  have hh := congrFun h (0 : Fin 4)
  have hn := smalltime_nonzero (embed9 i)
  exact hn hh

noncomputable def coordsLinear : Quadric K 4 →ₗ[K] (Fin 10 → K) where
  toFun := coords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coords_injective : Function.Injective coordsLinear := by
  intro q r h
  funext m
  obtain ⟨i, rfl⟩ := enum4_bijective.2 m
  exact congrFun h i

lemma impossible : ¬ ∃ q : Fin 2 → Quadric K 4,
    LinearIndependent K q ∧
      ∀ z : Vec K 5, (∀ f : quadricsThrough points, evalQuad z f.val = 0) →
        projection z ≠ 0 → ∀ i, evalQuad (projection z) (q i) = 0 := by
  rintro ⟨q, hq, him⟩
  have hz (i : Fin 2) : evalMatrix.mulVec (coords (q i)) = 0 := by
    funext j
    have hp : projection (points (embed9 j)) ≠ 0 := by
      rw [projection_points]
      exact projected_nonzero j
    have he := him (points (embed9 j)) (point_common_zero (embed9 j)) hp i
    rw [projection_points] at he
    exact (eval_as_matrix (q i) j).symm.trans he
  have hk (i : Fin 2) : coords (q i) = coords (q i) 7 • kernelVector :=
    eval_kernel _ (hz i)
  let W := Submodule.span K ({kernelVector} : Set (Fin 10 → K))
  have hw (i : Fin 2) : coords (q i) ∈ W := by
    rw [hk]
    exact Submodule.smul_mem W _ (Submodule.subset_span (by simp))
  let u : Fin 2 → W := fun i => ⟨coords (q i), hw i⟩
  have hl : LinearIndependent K (fun i => coords (q i)) := hq.map' coordsLinear (LinearMap.ker_eq_bot.mpr coords_injective)
  have hu : LinearIndependent K u := LinearIndependent.of_comp W.subtype hl
  have hb : 2 ≤ Module.finrank K W := by simpa using hu.fintype_card_le_finrank
  have hw' : Module.finrank K W ≤ 1 := by
    simpa [W] using (finrank_span_le_card ({kernelVector} : Set (Fin 10 → K)))
  omega

def Target : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (k : ℕ), 4 ≤ k →
      ∀ (x : Fin (2*k+3) → Vec K k), IsArc x →
      let U := quadricsThrough x
      (k-1).choose 2 - 1 ≤ Module.finrank K U →
      ∀ (c : Fin (k-4) → Vec K k),
        (∀ i, c i ≠ 0 ∧ ∀ q : U, evalQuad (c i) q.1 = 0) →
        ∀ p : Vec K k →ₗ[K] Vec K 4,
          Function.Surjective p → LinearMap.ker p = Submodule.span K (range c) →
          ∃ q : Fin 2 → Quadric K 4, LinearIndependent K q ∧
            ∀ z : Vec K k, (∀ f : U, evalQuad z f.1 = 0) → p z ≠ 0 →
              ∀ i, evalQuad (p z) (q i) = 0

theorem literal_disproof : ¬ Target := by
  intro h
  apply impossible
  have hs := h K 5 (by decide) points points_isArc dimension_lower
  apply hs (fun _ : Fin 1 => center)
  · intro i
    refine ⟨center_nonzero, ?_⟩
    intro q
    simpa [points] using point_common_zero (12 : Fin 13) q
  · exact projection_surjective
  · exact projection_ker

end D8Quadrics

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_12797.main) :=
  D8Quadrics.literal_disproof
