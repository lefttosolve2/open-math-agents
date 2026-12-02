import OMAStatements.S_oeis_a172572

/-! Six-column binary arrays of Kauers, Koutschan and Bala. The q25 and permutation framework adapts the loop-allowed case by @0thomas in #113031. The squarefree correction excludes repeated column labels. -/

/-! The coefficient and permutation framework adapts @0thomas's A172671
formalization (#113031). The binary polynomial omits all loops. Its derivative
subtracts the q11 coordinate, which changes both the q25 equations
and the elimination. -/
namespace BalaMargins
open MvPolynomial

abbrev Col := Fin 6
abbrev Row := Finset Col
abbrev P := MvPolynomial Col ℚ

noncomputable def q : P :=
  X 0 * (X 1 + X 2 + X 3 + X 4 + X 5) +
  X 1 * (X 2 + X 3 + X 4 + X 5) +
  X 2 * (X 3 + X 4 + X 5) +
  X 3 * (X 4 + X 5) +
  X 4 * (X 5)

noncomputable def idx (b : ℕ) (u : Col → ℕ) : Col →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => b + u j)

lemma q7 (b : ℕ) (u : Col → ℕ) (i : Col) : idx b u i = b + u i := rfl

noncomputable def q10 (r b : ℕ) (u : Col → ℕ) : ℚ :=
  coeff (idx b u) (q ^ r)

lemma q60 (i j : Col) : rename (Equiv.swap i j) q = q := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [q, Equiv.swap_apply_def, Fin.ext_iff] <;> ring

lemma q66 (i : Col) : pderiv i q = (∑ k : Col, X k) - X i := by
  fin_cases i <;>
    simp (disch := decide) [q, Fin.sum_univ_succ, pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring

lemma q26 (r b : ℕ) (u v : Col → ℕ) (i j : Col)
    (h : ∀ k, v k = u ((Equiv.swap i j) k)) : q10 r b u = q10 r b v := by
  have hm : (idx b u).mapDomain (Equiv.swap i j) = idx b v := by
    ext k
    simp [q7, h]
  have hh := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective
    (q ^ r) (idx b u)
  simpa [q10, hm, q60] using hh.symm

def inc (u : Col → ℕ) (i : Col) : Col → ℕ := fun j => u j + if j = i then 1 else 0

lemma q50 (b : ℕ) (u : Col → ℕ) (i : Col) :
    idx b (inc u i) = idx b u + Finsupp.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [q7, inc, h, Nat.add_assoc]

noncomputable def q11 (r b : ℕ) (u : Col → ℕ) (i : Col) : ℚ :=
  coeff (idx b u) (q ^ r * X i)

lemma q67 (r b : ℕ) (u v : Col → ℕ) (i : Col)
    (h : inc v i = u) : q11 r b u i = q10 r b v := by
  subst u
  simp [q11, q10, q50]

lemma q25 (r b : ℕ) (u : Col → ℕ) (i : Col) :
    (b + (u i : ℚ) + 1) * q10 (r+1) b (inc u i) =
      (r+1 : ℚ) * ((∑ j : Col, q11 r b u j) - q11 r b u i) := by
  have hh := coeff_pderiv (i := i) (q^(r+1)) (idx b u)
  rw [pderiv_pow, q66] at hh
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  have hcast : (r+1 : P) = C ((r : ℚ)+1) := by simp
  rw [hcast, mul_assoc, coeff_C_mul, mul_sub, Finset.mul_sum, coeff_sub, coeff_sum] at hh
  simpa only [q10, q11, q50, q7, Nat.cast_add, mul_comm] using hh.symm

lemma q4 (r b : ℕ) (u v : Col → ℕ) (i j k : Col) (a : ℕ)
    (ha : u i = a) (hp : ∀ z, v z = inc u i ((Equiv.swap j k) z)) :
    (b + (a : ℚ) + 1) * q10 (r+1) b v =
      (r+1 : ℚ) * ((∑ z : Col, q11 r b u z) - q11 r b u i) := by
  rw [← ha, ← q26 r.succ b (inc u i) v j k hp]
  exact q25 r b u i

lemma q3 (r b : ℕ) (u v : Col → ℕ) (i j k : Col)
    (hp : ∀ z, u z = inc (fun a => v ((Equiv.swap j k) a)) i z) :
    q11 r b u i = q10 r b v := by
  rw [q67 r b u _ i (funext hp).symm]
  exact (q26 r b v _ j k (fun _ => rfl)).symm

def q1 (h l : ℕ) (i : Col) : ℕ :=
  if i.val < h then 2 else if i.val < 6-l then 1 else 0

/-- The high, middle and low margins are b+2, b+1 and b, respectively. -/
noncomputable def q2 (b h l : ℕ) : ℚ :=
  q10 (3*b + (6+h-l)/2) b (q1 h l)

lemma q9 (f : Col → ℚ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  <;> ring



def q65 : Fin 15 → Row := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]
def q20 : Fin 15 ↪ Row := ⟨q65, by decide⟩

lemma q61 : (Finset.univ : Finset Col).powersetCard 2 = Finset.univ.map q20 := by decide

noncomputable def q27 (x : Row) : P := ∏ j ∈ x, X j

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma q55 : (∑ x ∈ (Finset.univ : Finset Col).powersetCard 2, q27 x) = q := by
  rw [q61,Finset.sum_map]
  norm_num [q20,q65,q27,Fin.sum_univ_succ,q,Fin.ext_iff]
  ring

lemma q56 (r : Row) : q27 r = monomial (idx 0 (fun j => if j∈r then 1 else 0)) 1 := by
  classical
  have e : Finsupp.indicator r (fun _ _ => (1:ℕ)) = idx 0 (fun j => if j∈r then 1 else 0) := by
    ext j
    by_cases h : j ∈ r <;> simp [Finsupp.indicator,q7,h]
  simpa only [q27,pow_one] using (prod_X_pow (fun _ : Col => 1) r).trans (congrArg (fun v => monomial v (1:ℚ)) e)

lemma q21 (n : ℕ) : q10 (3*n) n (fun _ => 0) = OMA.S_oeis_a172572.a n := by
  classical
  unfold q10 OMA.S_oeis_a172572.a
  rw [←q55, Finset.sum_pow', coeff_sum, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [q56]
  rw [←monomial_sum_one,coeff_monomial]
  have eqn : (∑ i,idx 0 (fun j => if j∈f i then 1 else 0))=idx n (fun _=>0) ↔
      ∀ j, (Finset.univ.filter fun i=> j∈f i).card=n := by
    constructor
    · intro e j
      simpa only [Finset.sum_apply, Finsupp.finset_sum_apply,q7,Finset.card_filter,Nat.zero_add,Nat.add_zero] using DFunLike.congr_fun e j
    · intro h
      ext j
      simpa only [Finset.sum_apply, Finsupp.finset_sum_apply,q7,Finset.card_filter,Nat.zero_add,Nat.add_zero] using h j
  simp [eqn]


lemma q62 (n : ℕ) : (OMA.S_oeis_a172572.a n : ℚ) = q2 n 0 6 := by
  have hp : q1 0 6 = fun _ => 0 := by funext i; simp [q1]
  simpa [q2, hp] using (q21 n).symm



end BalaMargins

namespace BalaMargins
open MvPolynomial
lemma q63 (b : ℕ) :
    (0 : ℚ) * (b+2) * q2 b 1 1 + 1 * (b+1 : ℚ) * q2 b 0 0 = (3*b+3 : ℚ) * ( 5 * q2 b 0 2) := by
  have u0 := q4 (3*b+2) b (q1 0 1) (q1 1 1) 0 0 0 1 rfl (by decide)
  have u5 := q4 (3*b+2) b (q1 0 1) (q1 0 0) 5 5 5 0 rfl (by decide)
  have d0 := q3 (3*b+2) b (q1 0 1) (q1 0 2) 0 4 0 (by decide)
  have d1 := q3 (3*b+2) b (q1 0 1) (q1 0 2) 1 4 1 (by decide)
  have d2 := q3 (3*b+2) b (q1 0 1) (q1 0 2) 2 4 2 (by decide)
  have d3 := q3 (3*b+2) b (q1 0 1) (q1 0 2) 3 4 3 (by decide)
  have d4 := q3 (3*b+2) b (q1 0 1) (q1 0 2) 4 4 4 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u5
  unfold q2
  linear_combination (0 : ℚ) * u0 + u5


lemma q36 (b : ℕ) :
    (-2 : ℚ) * (b+2) * q2 b 1 3 + 3 * (b+1 : ℚ) * q2 b 0 2 = (3*b+2 : ℚ) * ( 5 * q2 b 0 4) := by
  have u0 := q4 (3*b+1) b (q1 0 3) (q1 1 3) 0 0 0 1 rfl (by decide)
  have u3 := q4 (3*b+1) b (q1 0 3) (q1 0 2) 3 3 3 0 rfl (by decide)
  have u4 := q4 (3*b+1) b (q1 0 3) (q1 0 2) 4 3 4 0 rfl (by decide)
  have u5 := q4 (3*b+1) b (q1 0 3) (q1 0 2) 5 3 5 0 rfl (by decide)
  have d0 := q3 (3*b+1) b (q1 0 3) (q1 0 4) 0 2 0 (by decide)
  have d1 := q3 (3*b+1) b (q1 0 3) (q1 0 4) 1 2 1 (by decide)
  have d2 := q3 (3*b+1) b (q1 0 3) (q1 0 4) 2 2 2 (by decide)
  simp only [q9, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u3 u4 u5
  unfold q2
  linear_combination (-2 : ℚ) * u0 + u3 + u4 + u5


lemma q37 (b : ℕ) :
    (-4 : ℚ) * (b+2) * q2 b 1 5 + 5 * (b+1 : ℚ) * q2 b 0 4 = (3*b+1 : ℚ) * ( 5 * q2 b 0 6) := by
  have u0 := q4 (3*b) b (q1 0 5) (q1 1 5) 0 0 0 1 rfl (by decide)
  have u1 := q4 (3*b) b (q1 0 5) (q1 0 4) 1 1 1 0 rfl (by decide)
  have u2 := q4 (3*b) b (q1 0 5) (q1 0 4) 2 1 2 0 rfl (by decide)
  have u3 := q4 (3*b) b (q1 0 5) (q1 0 4) 3 1 3 0 rfl (by decide)
  have u4 := q4 (3*b) b (q1 0 5) (q1 0 4) 4 1 4 0 rfl (by decide)
  have u5 := q4 (3*b) b (q1 0 5) (q1 0 4) 5 1 5 0 rfl (by decide)
  have d0 := q3 (3*b) b (q1 0 5) (q1 0 6) 0 0 0 (by decide)
  simp only [q9, d0, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u1 u2 u3 u4 u5
  unfold q2
  linear_combination (-4 : ℚ) * u0 + u1 + u2 + u3 + u4 + u5


lemma q38 (b : ℕ) :
    (1 : ℚ) * (b+2) * q2 b 2 0 = (3*b+4 : ℚ) * ( 1 * q2 b 0 0 + 4 * q2 b 1 1) := by
  have u1 := q4 (3*b+3) b (q1 1 0) (q1 2 0) 1 1 1 1 rfl (by decide)
  have d0 := q3 (3*b+3) b (q1 1 0) (q1 0 0) 0 0 0 (by decide)
  have d1 := q3 (3*b+3) b (q1 1 0) (q1 1 1) 1 5 1 (by decide)
  have d2 := q3 (3*b+3) b (q1 1 0) (q1 1 1) 2 5 2 (by decide)
  have d3 := q3 (3*b+3) b (q1 1 0) (q1 1 1) 3 5 3 (by decide)
  have d4 := q3 (3*b+3) b (q1 1 0) (q1 1 1) 4 5 4 (by decide)
  have d5 := q3 (3*b+3) b (q1 1 0) (q1 1 1) 5 5 5 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1
  unfold q2
  linear_combination (1 : ℚ) * u1


lemma q39 (b : ℕ) :
    (-1 : ℚ) * (b+2) * q2 b 2 2 + 2 * (b+1 : ℚ) * q2 b 1 1 = (3*b+3 : ℚ) * ( 1 * q2 b 0 2 + 4 * q2 b 1 3) := by
  have u1 := q4 (3*b+2) b (q1 1 2) (q1 2 2) 1 1 1 1 rfl (by decide)
  have u4 := q4 (3*b+2) b (q1 1 2) (q1 1 1) 4 4 4 0 rfl (by decide)
  have u5 := q4 (3*b+2) b (q1 1 2) (q1 1 1) 5 4 5 0 rfl (by decide)
  have d0 := q3 (3*b+2) b (q1 1 2) (q1 0 2) 0 0 0 (by decide)
  have d1 := q3 (3*b+2) b (q1 1 2) (q1 1 3) 1 3 1 (by decide)
  have d2 := q3 (3*b+2) b (q1 1 2) (q1 1 3) 2 3 2 (by decide)
  have d3 := q3 (3*b+2) b (q1 1 2) (q1 1 3) 3 3 3 (by decide)
  simp only [q9, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u4 u5
  unfold q2
  linear_combination (-1 : ℚ) * u1 + u4 + u5


lemma q40 (b : ℕ) :
    (-3 : ℚ) * (b+2) * q2 b 2 4 + 4 * (b+1 : ℚ) * q2 b 1 3 = (3*b+2 : ℚ) * ( 1 * q2 b 0 4 + 4 * q2 b 1 5) := by
  have u1 := q4 (3*b+1) b (q1 1 4) (q1 2 4) 1 1 1 1 rfl (by decide)
  have u2 := q4 (3*b+1) b (q1 1 4) (q1 1 3) 2 2 2 0 rfl (by decide)
  have u3 := q4 (3*b+1) b (q1 1 4) (q1 1 3) 3 2 3 0 rfl (by decide)
  have u4 := q4 (3*b+1) b (q1 1 4) (q1 1 3) 4 2 4 0 rfl (by decide)
  have u5 := q4 (3*b+1) b (q1 1 4) (q1 1 3) 5 2 5 0 rfl (by decide)
  have d0 := q3 (3*b+1) b (q1 1 4) (q1 0 4) 0 0 0 (by decide)
  have d1 := q3 (3*b+1) b (q1 1 4) (q1 1 5) 1 1 1 (by decide)
  simp only [q9, d0, d1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u2 u3 u4 u5
  unfold q2
  linear_combination (-3 : ℚ) * u1 + u2 + u3 + u4 + u5


lemma q41 (b : ℕ) :
    (0 : ℚ) * (b+2) * q2 b 3 1 + 1 * (b+1 : ℚ) * q2 b 2 0 = (3*b+4 : ℚ) * ( 2 * q2 b 1 1 + 3 * q2 b 2 2) := by
  have u2 := q4 (3*b+3) b (q1 2 1) (q1 3 1) 2 2 2 1 rfl (by decide)
  have u5 := q4 (3*b+3) b (q1 2 1) (q1 2 0) 5 5 5 0 rfl (by decide)
  have d0 := q3 (3*b+3) b (q1 2 1) (q1 1 1) 0 1 0 (by decide)
  have d1 := q3 (3*b+3) b (q1 2 1) (q1 1 1) 1 1 1 (by decide)
  have d2 := q3 (3*b+3) b (q1 2 1) (q1 2 2) 2 4 2 (by decide)
  have d3 := q3 (3*b+3) b (q1 2 1) (q1 2 2) 3 4 3 (by decide)
  have d4 := q3 (3*b+3) b (q1 2 1) (q1 2 2) 4 4 4 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u5
  unfold q2
  linear_combination (0 : ℚ) * u2 + u5


lemma q42 (b : ℕ) :
    (-2 : ℚ) * (b+2) * q2 b 3 3 + 3 * (b+1 : ℚ) * q2 b 2 2 = (3*b+3 : ℚ) * ( 2 * q2 b 1 3 + 3 * q2 b 2 4) := by
  have u2 := q4 (3*b+2) b (q1 2 3) (q1 3 3) 2 2 2 1 rfl (by decide)
  have u3 := q4 (3*b+2) b (q1 2 3) (q1 2 2) 3 3 3 0 rfl (by decide)
  have u4 := q4 (3*b+2) b (q1 2 3) (q1 2 2) 4 3 4 0 rfl (by decide)
  have u5 := q4 (3*b+2) b (q1 2 3) (q1 2 2) 5 3 5 0 rfl (by decide)
  have d0 := q3 (3*b+2) b (q1 2 3) (q1 1 3) 0 1 0 (by decide)
  have d1 := q3 (3*b+2) b (q1 2 3) (q1 1 3) 1 1 1 (by decide)
  have d2 := q3 (3*b+2) b (q1 2 3) (q1 2 4) 2 2 2 (by decide)
  simp only [q9, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u3 u4 u5
  unfold q2
  linear_combination (-2 : ℚ) * u2 + u3 + u4 + u5


lemma q43 (b : ℕ) :
    (1 : ℚ) * (b+2) * q2 b 4 0 = (3*b+5 : ℚ) * ( 3 * q2 b 2 0 + 2 * q2 b 3 1) := by
  have u3 := q4 (3*b+4) b (q1 3 0) (q1 4 0) 3 3 3 1 rfl (by decide)
  have d0 := q3 (3*b+4) b (q1 3 0) (q1 2 0) 0 2 0 (by decide)
  have d1 := q3 (3*b+4) b (q1 3 0) (q1 2 0) 1 2 1 (by decide)
  have d2 := q3 (3*b+4) b (q1 3 0) (q1 2 0) 2 2 2 (by decide)
  have d3 := q3 (3*b+4) b (q1 3 0) (q1 3 1) 3 5 3 (by decide)
  have d4 := q3 (3*b+4) b (q1 3 0) (q1 3 1) 4 5 4 (by decide)
  have d5 := q3 (3*b+4) b (q1 3 0) (q1 3 1) 5 5 5 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3
  unfold q2
  linear_combination (1 : ℚ) * u3


lemma q44 (b : ℕ) :
    (-1 : ℚ) * (b+2) * q2 b 4 2 + 2 * (b+1 : ℚ) * q2 b 3 1 = (3*b+4 : ℚ) * ( 3 * q2 b 2 2 + 2 * q2 b 3 3) := by
  have u3 := q4 (3*b+3) b (q1 3 2) (q1 4 2) 3 3 3 1 rfl (by decide)
  have u4 := q4 (3*b+3) b (q1 3 2) (q1 3 1) 4 4 4 0 rfl (by decide)
  have u5 := q4 (3*b+3) b (q1 3 2) (q1 3 1) 5 4 5 0 rfl (by decide)
  have d0 := q3 (3*b+3) b (q1 3 2) (q1 2 2) 0 2 0 (by decide)
  have d1 := q3 (3*b+3) b (q1 3 2) (q1 2 2) 1 2 1 (by decide)
  have d2 := q3 (3*b+3) b (q1 3 2) (q1 2 2) 2 2 2 (by decide)
  have d3 := q3 (3*b+3) b (q1 3 2) (q1 3 3) 3 3 3 (by decide)
  simp only [q9, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3 u4 u5
  unfold q2
  linear_combination (-1 : ℚ) * u3 + u4 + u5


lemma q45 (b : ℕ) :
    (0 : ℚ) * (b+2) * q2 b 5 1 + 1 * (b+1 : ℚ) * q2 b 4 0 = (3*b+5 : ℚ) * ( 4 * q2 b 3 1 + 1 * q2 b 4 2) := by
  have u4 := q4 (3*b+4) b (q1 4 1) (q1 5 1) 4 4 4 1 rfl (by decide)
  have u5 := q4 (3*b+4) b (q1 4 1) (q1 4 0) 5 5 5 0 rfl (by decide)
  have d0 := q3 (3*b+4) b (q1 4 1) (q1 3 1) 0 3 0 (by decide)
  have d1 := q3 (3*b+4) b (q1 4 1) (q1 3 1) 1 3 1 (by decide)
  have d2 := q3 (3*b+4) b (q1 4 1) (q1 3 1) 2 3 2 (by decide)
  have d3 := q3 (3*b+4) b (q1 4 1) (q1 3 1) 3 3 3 (by decide)
  have d4 := q3 (3*b+4) b (q1 4 1) (q1 4 2) 4 4 4 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u4 u5
  unfold q2
  linear_combination (0 : ℚ) * u4 + u5


lemma q46 (b : ℕ) :
    (1 : ℚ) * (b+2) * q2 b 6 0 = (3*b+6 : ℚ) * ( 5 * q2 b 4 0) := by
  have u5 := q4 (3*b+5) b (q1 5 0) (q1 6 0) 5 5 5 1 rfl (by decide)
  have d0 := q3 (3*b+5) b (q1 5 0) (q1 4 0) 0 4 0 (by decide)
  have d1 := q3 (3*b+5) b (q1 5 0) (q1 4 0) 1 4 1 (by decide)
  have d2 := q3 (3*b+5) b (q1 5 0) (q1 4 0) 2 4 2 (by decide)
  have d3 := q3 (3*b+5) b (q1 5 0) (q1 4 0) 3 4 3 (by decide)
  have d4 := q3 (3*b+5) b (q1 5 0) (q1 4 0) 4 4 4 (by decide)
  have d5 := q3 (3*b+5) b (q1 5 0) (q1 5 1) 5 5 5 (by decide)
  simp only [q9, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u5
  unfold q2
  linear_combination (1 : ℚ) * u5


lemma q31 (b : ℕ) : q2 (b+1) 0 0 = q2 b 6 0 := by
  unfold q2 q10
  have he : idx (b+1) (q1 0 0) = idx b (q1 6 0) := by
    ext k
    fin_cases k <;> norm_num [q7, q1] <;> omega
  rw [he]
  congr 2 <;> omega

lemma q32 (b : ℕ) : q2 (b+1) 0 2 = q2 b 4 0 := by
  unfold q2 q10
  have he : idx (b+1) (q1 0 2) = idx b (q1 4 0) := by
    ext k
    fin_cases k <;> norm_num [q7, q1] <;> omega
  rw [he]
  congr 2 <;> omega

lemma q33 (b : ℕ) : q2 (b+1) 0 4 = q2 b 2 0 := by
  unfold q2 q10
  have he : idx (b+1) (q1 0 4) = idx b (q1 2 0) := by
    ext k
    fin_cases k <;> norm_num [q7, q1] <;> omega
  rw [he]
  congr 2 <;> omega

lemma q34 (b : ℕ) : q2 (b+1) 0 6 = q2 b 0 0 := by
  unfold q2 q10
  have he : idx (b+1) (q1 0 6) = idx b (q1 0 0) := by
    ext k
    fin_cases k <;> norm_num [q7, q1] <;> omega
  rw [he]
  congr 2 <;> omega


end BalaMargins

namespace BalaMargins
open OMA.S_oeis_a172572
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem q53 : ∀ n : ℕ, 1 ≤ n →
      ((n : ℤ) + 2) * (n + 3) ^ 5 * (2 * n + 5) * (62 * n ^ 2 + 217 * n + 191) * a (n + 3) -
        9 * ((n : ℤ) + 2) * (3 * n + 7) * (3 * n + 8) *
          (5084 * n ^ 6 + 68634 * n ^ 5 + 383756 * n ^ 4 + 1137319 * n ^ 3 + 1884032 * n ^ 2 +
            1653960 * n + 601185) * a (n + 2) -
        9 * (3 * (n : ℤ) + 4) * (3 * n + 5) * (3 * n + 7) * (3 * n + 8) *
          (31372 * n ^ 5 + 313720 * n ^ 4 + 1227805 * n ^ 3 + 2354425 * n ^ 2 + 2220988 * n +
            827860) * a (n + 1) +
        20250 * ((n : ℤ) + 1) * (3 * n + 1) * (3 * n + 2) * (3 * n + 4) * (3 * n + 5) *
          (3 * n + 7) * (3 * n + 8) * (62 * n ^ 2 + 341 * n + 470) * a n = 0 := by
  intro n _
  apply (Int.cast_injective (α := ℚ))
  push_cast
  simp only [q62]
  have e011 := q63 (n+0)
  have e013 := q36 (n+0)
  have e015 := q37 (n+0)
  have e020 := q38 (n+0)
  have e022 := q39 (n+0)
  have e024 := q40 (n+0)
  have e031 := q41 (n+0)
  have e033 := q42 (n+0)
  have e040 := q43 (n+0)
  have e042 := q44 (n+0)
  have e051 := q45 (n+0)
  have e060 := q46 (n+0)
  have e113 := q36 (n+1)
  have e115 := q37 (n+1)
  have e120 := q38 (n+1)
  have e122 := q39 (n+1)
  have e124 := q40 (n+1)
  have e131 := q41 (n+1)
  have e133 := q42 (n+1)
  have e140 := q43 (n+1)
  have e142 := q44 (n+1)
  have e151 := q45 (n+1)
  have e160 := q46 (n+1)
  simp only [Nat.add_zero,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,add_zero] at *
  try simp only [show n+3 = (n+2)+1 by omega, q34 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, q33 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, q32 (n+2)] at *
  try simp only [show n+3 = (n+2)+1 by omega, q31 (n+2)] at *
  try simp only [show n+2 = (n+1)+1 by omega, q34 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, q33 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, q32 (n+1)] at *
  try simp only [show n+2 = (n+1)+1 by omega, q31 (n+1)] at *
  try simp only [q34 n] at *
  try simp only [q33 n] at *
  try simp only [q32 n] at *
  try simp only [q31 n] at *
  apply (mul_left_cancel₀ (show (1 : ℚ) ≠ 0 by positivity))
  rw [mul_zero]
  linear_combination (-81*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(19*(n:ℚ)^2 + 49*(n:ℚ) + 32)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e011 +
    (-810*((n:ℚ) + 1)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(6*(n:ℚ) + 7)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e013 +
    (-4050*((n:ℚ) + 1)*(3*(n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e015 +
    (405*((n:ℚ) + 2)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(16*(n:ℚ)^2 + 47*(n:ℚ) + 35)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)/2) * e020 +
    (405*((n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(7*(n:ℚ) + 9)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e022 +
    (4050*((n:ℚ) + 1)*((n:ℚ) + 2)*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e024 +
    (-405*((n:ℚ) + 2)^2*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(9*(n:ℚ) + 13)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e031 +
    (-1350*((n:ℚ) + 2)^2*(3*(n:ℚ) + 4)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e033 +
    (1350*((n:ℚ) + 2)^3*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e040 +
    (1350*((n:ℚ) + 2)^3*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e042 +
    (-1350*((n:ℚ) + 2)^4*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 341*(n:ℚ) + 470)) * e051 +
    (-9*((n:ℚ) + 2)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(5828*(n:ℚ)^5 + 63922*(n:ℚ)^4 + 277238*(n:ℚ)^3 + 594057*(n:ℚ)^2 + 628820*(n:ℚ) + 263115)/2) * e060 +
    (-45*((n:ℚ) + 2)^2*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)*(114*(n:ℚ)^2 + 625*(n:ℚ) + 859)/2) * e113 +
    (-45*((n:ℚ) + 2)^2*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e115 +
    (45*((n:ℚ) + 2)*((n:ℚ) + 3)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)*(14*(n:ℚ)^3 + 108*(n:ℚ)^2 + 277*(n:ℚ) + 236)/2) * e120 +
    (45*((n:ℚ) + 2)*((n:ℚ) + 3)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(20*(n:ℚ)^2 + 109*(n:ℚ) + 149)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e122 +
    (45*((n:ℚ) + 2)^2*((n:ℚ) + 3)*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e124 +
    (-45*((n:ℚ) + 2)*((n:ℚ) + 3)^2*(3*(n:ℚ) + 8)*(8*(n:ℚ)^2 + 43*(n:ℚ) + 58)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e131 +
    (-15*((n:ℚ) + 2)*((n:ℚ) + 3)^2*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 7)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e133 +
    (15*((n:ℚ) + 2)*((n:ℚ) + 3)^3*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e140 +
    (15*((n:ℚ) + 2)*((n:ℚ) + 3)^3*(2*(n:ℚ) + 5)*(3*(n:ℚ) + 8)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e142 +
    (-15*((n:ℚ) + 2)*((n:ℚ) + 3)^4*(2*(n:ℚ) + 5)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)/2) * e151 +
    (((n:ℚ) + 2)*((n:ℚ) + 3)^4*(2*(n:ℚ) + 5)*(62*(n:ℚ)^2 + 217*(n:ℚ) + 191)) * e160
end BalaMargins

namespace BalaMargins
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem one : OMA.S_oeis_a172572.a 1 = 90 := by decide +kernel
end BalaMargins

namespace BalaMargins
open MvPolynomial Finset
noncomputable section
def q6 : Finset Row := (univ : Finset Col).powersetCard 2
def q8 (n : ℕ) : Finset (Row → ℕ) :=
  (piAntidiag q6 (3*n)).filter fun v => ∀ c : Col, ∑ e ∈ q6.filter (c ∈ ·), v e = n

theorem q12 (v : Row → ℕ) (n : ℕ) : v ∈ q8 n ↔
    (∑ r ∈ q6,v r)=3*n ∧ (∀ e, v e≠0 → e∈q6) ∧
    ∀ c : Col, (∑ e ∈ q6.filter (c ∈ ·),v e)=n := by
  simp [q8,and_assoc]

theorem q13 (n : ℕ) :
    OMA.S_oeis_a172572.a n = ∑ v ∈ q8 n, Nat.multinomial q6 v := by
  classical
  apply Nat.cast_injective (R:=ℚ)
  rw [←q21, q10, ←q55, Finset.sum_pow_eq_sum_piAntidiag,coeff_sum]
  push_cast
  unfold q8
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  simp_rw [q56,monomial_pow,one_pow]
  rw [←monomial_sum_one]
  have cn : ((Nat.multinomial q6 v : ℕ) : P) = C (Nat.multinomial q6 v : ℚ) := by simp
  change coeff _ (((Nat.multinomial q6 v : ℕ) : P)*_)=_
  rw [cn,coeff_C_mul, coeff_monomial]
  have eqn : (∑ e ∈ q6, v e • idx 0 (fun j=>if j∈e then 1 else 0))=idx n (fun _=>0) ↔
      ∀ c : Col,(∑ e ∈ q6.filter (c ∈ ·),v e)=n := by
    constructor
    · intro eqn c
      have hh := DFunLike.congr_fun eqn c
      simpa only [Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,q7,zero_add,add_zero,
        mul_ite,mul_one,mul_zero,sum_filter] using hh
    · intro eqn
      ext c
      simpa only [Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,q7,zero_add,add_zero,
        mul_ite,mul_one,mul_zero,sum_filter] using eqn c
  change _*(if (∑ e ∈ q6, v e • idx 0 (fun j=>if j∈e then 1 else 0))=_ then _ else _) = _
  rw [if_congr eqn rfl rfl]
  split <;> simp
end
end BalaMargins

namespace BalaMargins
open Finset
noncomputable section

theorem q19 (p m : ℕ) (hp : 0<p) (v : Row → ℕ) :
    (fun e => p*v e) ∈ q8 (p*m) ↔ v∈q8 m := by
  rw [q12,q12]
  have nz (e : Row) : p*v e ≠ 0 ↔ v e ≠ 0 := by
    simp [hp.ne']
  simp only [← mul_sum, show 3*(p*m)=p*(3*m) by ring, Nat.mul_left_cancel_iff hp, nz]

theorem q35
    (off : ∀ (p r : ℕ) (v : Row → ℕ), p.Prime → p^r ∣ ∑ e ∈ q6,v e →
      (∀ c : Col,p^r ∣ ∑ e ∈ q6.filter (c ∈ ·),v e) →
      (∃ e∈q6, ¬p∣v e) → p^(2*r) ∣ Nat.multinomial q6 v)
    (scale : ∀ (p r : ℕ) (v : Row → ℕ), p.Prime → p^r ∣ ∑ e ∈ q6,v e →
      (∀ c : Col,p^r ∣ ∑ e ∈ q6.filter (c ∈ ·),v e) →
      Nat.multinomial q6 (fun e => p*v e) ≡ Nat.multinomial q6 v [MOD p^(2*(r+1))]) :
    type_of% @OMA.S_oeis_a172572.main := by
  classical
  have tower (p n r : ℕ) (pr : p.Prime) : OMA.S_oeis_a172572.a (n*p^(r+1)) ≡
      OMA.S_oeis_a172572.a (n*p^r) [MOD p^(2*(r+1))] := by
    let m := n*p^r
    let f (v : Row→ℕ) (e : Row) := p*v e
    let I := (q8 m).image f
    have unit : p^r∣m := dvd_mul_left _ _
    have succ : n*p^(r+1)=p*m := by rw [pow_succ]; dsimp [m]; ring
    have big : p^(r+1)∣p*m := succ ▸ dvd_mul_left _ _
    have incl : I⊆q8 (p*m) := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      exact (q19 p m pr.pos v).mpr hv
    have rest : ∀ w∈q8 (p*m)\I, ∃ e∈q6, ¬ p∣w e := by
      intro w hw
      obtain ⟨yes,no⟩:=mem_sdiff.mp hw
      by_contra! h
      have all (e : Row) : p∣w e := by
        by_cases he:e∈q6
        · exact h e he
        · have z : w e=0 := by
            by_contra nz
            exact he (((q12 w _).1 yes).2.1 e nz)
          simp [z]
      let v (e : Row) := w e /p
      have id : f v=w := funext (fun e => Nat.mul_div_cancel' (all e))
      apply no
      exact mem_image.mpr ⟨v,(q19 p m pr.pos v).mp (show f v ∈ q8 (p*m) by rw [id]; exact yes),id⟩
    rw [succ, q13, q13, ←sum_sdiff incl]
    change _ + _ ≡ ∑ v∈q8 m, _ [MOD _]
    have vanish : (∑ w∈q8 (p*m)\I,Nat.multinomial q6 w) ≡ 0 [MOD p^(2*(r+1))] := by
      apply Nat.ModEq.sum_zero
      intro w hw
      obtain ⟨sm,_,cm⟩ := (q12 w _).mp (mem_sdiff.mp hw).1
      apply Nat.modEq_zero_iff_dvd.mpr (off p (r+1) w pr (sm ▸ big.mul_left 3) (fun c=>cm c ▸ big) (rest w hw))
    have matched : (∑ w∈I,Nat.multinomial q6 w) ≡ ∑ v∈q8 m,Nat.multinomial q6 v [MOD p^(2*(r+1))] := by
      dsimp [I]
      rw [sum_image (fun a _ b _ heq => funext (fun e=> Nat.eq_of_mul_eq_mul_left pr.pos (congrFun heq e)))]
      apply Nat.ModEq.sum
      intro v hv
      obtain ⟨sm,_,cm⟩ := (q12 v _).mp hv
      exact scale p r v pr (sm ▸ unit.mul_left 3) (fun c=>cm c ▸ unit)
    simpa only [zero_add] using vanish.add matched
  refine ⟨q53,?_,?_⟩
  · intro p pr
    have h := Int.natCast_modEq_iff.mpr (tower p 1 0 pr)
    simpa [one] using h
  · intro p n r pr _ hr
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    simpa using Int.natCast_modEq_iff.mpr (tower p n s pr)
end
end BalaMargins

/-! Splitting the factorial into multiples of p and its complementary factors. -/
namespace BalaUnits

def q5 (p N : ℕ) : ℕ :=
  ∏ i ∈ Finset.range N, if p ∣ i+1 then 1 else i+1

theorem q28 {p : ℕ} (N : ℕ) :
    N.factorial = q5 p N * p^(N/p) * (N/p).factorial := by
  induction N with
  | zero => simp [q5]
  | succ n ih =>
    have step : q5 p (n+1)=q5 p n * (if p ∣ n+1 then 1 else n+1) := Finset.prod_range_succ ..
    rw [Nat.factorial_succ,ih,step]
    by_cases h : p ∣ n+1
    · have scale : p*(n/p+1)=n+1 := by rw [←Nat.succ_div_of_dvd h,Nat.mul_div_cancel' h]
      rw [if_pos h,Nat.succ_div_of_dvd h,Nat.factorial_succ,pow_succ]
      calc
        (n+1)*(q5 p n*p^(n/p)*(n/p).factorial)
          = (p*(n/p+1))*(q5 p n*p^(n/p)*(n/p).factorial) := by rw [scale]
        _ = _ := by ring
    · rw [if_neg h,Nat.succ_div_of_not_dvd h];ring

theorem q64 {α : Type*} (B : Finset α) (v : α → ℕ) {p : ℕ} (hp : p.Prime) :
    Nat.multinomial B (fun e => p*v e) * (∏ e ∈ B, q5 p (p*v e)) =
      Nat.multinomial B v * q5 p (p*(∑ e ∈ B, v e)) := by
  have split (k : ℕ) : (p*k).factorial = q5 p (p*k) * p^k * k.factorial := by
    simpa only [Nat.mul_div_cancel_left _ hp.pos] using q28 (p:=p) (p*k)
  have A := Nat.multinomial_spec B (fun e => p*v e)
  simp only [←Finset.mul_sum,split,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at A
  let D := (∏ i ∈ B, (v i).factorial)
  let T := (∑ i ∈ B, v i)
  have small : D * Nat.multinomial B v = T.factorial := Nat.multinomial_spec B v
  apply Nat.mul_right_cancel (m:=p^T * D)
  · exact Nat.mul_pos (pow_pos hp.pos _) (Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  calc
    _ = (∏ e ∈ B, q5 p (p*v e)) * p^T * D * Nat.multinomial B (fun e => p*v e) := by ac_rfl
    _ = q5 p (p*T)*p^T*T.factorial := A
    _ = _ := by rw [←small];ac_rfl

end BalaUnits

namespace BinaryTower

variable {κ : Type*} [DecidableEq κ]

private theorem q15 {α : Type*} (B : Finset α) (v : α → ℕ) (q : ℕ)
    (h : q ∣ ∑ e ∈ B, v e) : q ∣ ∑ e ∈ B, v e % q := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Finset.sum_nat_mod]
  exact Nat.mod_eq_zero_of_dvd h

theorem q17 (B : Finset (Finset κ)) (v : Finset κ → ℕ) {q : ℕ}
    (hq : 0 < q) (ht : q ∣ ∑ e ∈ B, v e)
    (hm : ∀ c : κ, q ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (bad : ∃ e ∈ B, ¬q ∣ v e) : 2 * q ≤ ∑ e ∈ B, v e % q := by
  classical
  obtain ⟨e, he, hbad⟩ := bad
  have hepos : 0 < v e % q := Nat.pos_of_ne_zero (fun h => hbad (Nat.dvd_of_mod_eq_zero h))
  obtain ⟨k, hk⟩ := q15 B v q ht
  have hle := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _) he
  suffices hk2 : 2 ≤ k by simpa [hk, Nat.mul_comm q] using Nat.mul_le_mul_right q hk2
  by_contra! hsmall
  have hk1 : k = 1 := by
    cases k with
    | zero => simp only [Nat.mul_zero] at hk; omega
    | succ k => omega
  subst k
  simp only [Nat.mul_one] at hk
  have exists_other : ∃ d ∈ B, d ≠ e ∧ 0 < v d % q := by
    by_contra! h
    have hone : (∑ i ∈ B, v i % q) = v e % q := by
      apply Finset.sum_eq_single e
      · intro d hd hne
        have := h d hd hne
        omega
      · simp [he]
    have := Nat.mod_lt (v e) hq
    omega
  obtain ⟨d, hd, hde, hdpos⟩ := exists_other
  have impossible (c : κ) (a b : Finset κ) (ha : a ∈ B) (hb : b ∈ B)
      (ha' : 0 < v a % q) (hb' : 0 < v b % q) (hc : c ∈ a) (hc' : c ∉ b) : False := by
    have haL := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨ha, hc⟩ : a ∈ B.filter (c ∈ ·))
    have hbL := Finset.single_le_sum (f := fun i => v i % q) (fun i _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨hb, hc'⟩ : b ∈ B.filter (c ∉ ·))
    have sumBoth := Finset.sum_filter_add_sum_filter_not B (fun i => c ∈ i) (fun i => v i % q)
    obtain ⟨u, hu⟩ := q15 _ v q (hm c)
    have hu0 : u ≠ 0 := by intro h; simp only [h, Nat.mul_zero] at hu; omega
    have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hu0)
    omega
  apply hde
  ext c
  constructor
  · intro hc
    by_contra h
    exact impossible c d e hd he hdpos hepos hc h
  · intro hc
    by_contra h
    exact impossible c e d he hd hepos hdpos hc h

end BinaryTower

namespace BinaryTower

open Finset

variable {α κ : Type*}

theorem q57 (B : Finset α) (v : α → ℕ) {p z : ℕ} (hp : p.Prime)
    (hz : Nat.log p (∑ e ∈ B, v e) < z) :
    (Nat.multinomial B v).factorization p =
      ∑ j ∈ Ico 1 z, (∑ e ∈ B, v e % p^j) / p^j := by
  classical
  have hs := congrArg (fun k : ℕ => k.factorization p) (Nat.multinomial_spec B v)
  simp only [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr (fun e _ => Nat.factorial_ne_zero _))
    (Nat.multinomial_pos B v).ne', Finsupp.add_apply, Nat.factorization_prod_apply
    (fun (e : α) (_ : e ∈ B) => Nat.factorial_ne_zero (v e)),
    Nat.factorization_factorial hp hz] at hs
  have he : ∀ e ∈ B, Nat.log p (v e) < z := fun e hem =>
    (Nat.log_mono_right (Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) hem)).trans_lt hz
  have hs' : (∑ j ∈ Ico 1 z, ∑ e ∈ B, v e / p^j) + (Nat.multinomial B v).factorization p =
      ∑ j ∈ Ico 1 z, (∑ e ∈ B, v e) / p^j := by
    rw [Finset.sum_comm]
    convert hs using 2
    exact Finset.sum_congr rfl (fun e hem => (Nat.factorization_factorial hp (he e hem)).symm)
  have hsplit (q : ℕ) (hq : 0 < q) : (∑ e ∈ B, v e) / q =
      (∑ e ∈ B, v e / q) + (∑ e ∈ B, v e % q) / q := by
    have h : (∑ e ∈ B, v e) = (∑ e ∈ B, v e % q) + q * (∑ e ∈ B, v e / q) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun e _ => (Nat.mod_add_div (v e) q).symm)
    conv_lhs => rw [h]
    rw [Nat.add_mul_div_left _ _ hq, Nat.add_comm]
  have htotal := Finset.sum_congr (s₁ := Ico 1 z) rfl
    (fun j _ => hsplit (p^j) (pow_pos hp.pos j))
  rw [htotal, Finset.sum_add_distrib] at hs'
  omega

theorem q14 [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p s R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hex : ∀ j, s < j → j ≤ R → ∃ e ∈ B, ¬p^j ∣ v e) :
    2 * (R - s) ≤ (Nat.multinomial B v).factorization p := by
  classical
  let z := Nat.log p (∑ e ∈ B, v e) + R + 1
  rw [q57 B v hp (show Nat.log p (∑ e ∈ B, v e) < z by dsimp [z]; omega)]
  calc
    2 * (R - s) = ∑ _j ∈ Ioc s R, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ Ioc s R, (∑ e ∈ B, v e % p^j) / p^j := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
      apply (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
      have hd : p^j ∣ p^R := pow_dvd_pow p h2
      exact q17 B v (pow_pos hp.pos j) (hd.trans hT) (fun c => hd.trans (hc c))
        (hex j h1 h2)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hj
      apply Finset.mem_Ico.mpr
      dsimp [z]
      omega

end BinaryTower

namespace BinaryTower

open Finset BalaUnits

private def q16 (p P : ℕ) := (Icc 1 P).filter fun t => ¬ p ∣ t

private theorem q58 {p P : ℕ} (hd : p ∣ P) (hm : ∀ t, 2*t=P → p ∣ t)
    (f : ℕ → ℕ) :
    (∏ t ∈ q16 p P, f t) =
      ∏ t ∈ (q16 p P).filter (fun t => 2*t < P), (f t * f (P-t)) := by
  classical
  let b := q16 p P
  have refl (t : ℕ) (ht : t ∈ b) : P-t ∈ b ∧ t < P ∧ 2*t ≠ P := by
    obtain ⟨ht', hu⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht'
    have h3 : t ≠ P := fun h => hu (h ▸ hd)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
       by omega, fun h => hu (hm t h)⟩
    exact fun h => hu ((Nat.dvd_sub_iff_right h2 hd).mp h)
  have hh : (∏ t ∈ b.filter (fun t => ¬ 2*t < P), f t) =
      ∏ t ∈ b.filter (fun t => 2*t < P), f (P-t) := by
    refine Finset.prod_bij' (fun t _ => P-t) (fun t _ => P-t) ?_ ?_ ?_ ?_ ?_
    all_goals intro t ht; obtain ⟨hb,h⟩ := Finset.mem_filter.mp ht; obtain ⟨hb',hle,hne⟩ := refl t hb
    · exact Finset.mem_filter.mpr ⟨hb', by omega⟩
    · exact Finset.mem_filter.mpr ⟨hb', by omega⟩
    · omega
    · omega
    · congr 1; omega
  change (∏ t ∈ b, f t) = _
  rw [← Finset.prod_filter_mul_prod_filter_not b (fun t => 2*t<P) f, hh, Finset.prod_mul_distrib]

private theorem q68 (p P h : ℕ) (hd : p ∣ P) (hm : ∀ t, 2*t=P → p ∣ t) :
    (∏ t ∈ q16 p P, (h*P+t)) ≡ ∏ t ∈ q16 p P, t [MOD P^2] := by
  rw [q58 hd hm, q58 hd hm (fun t => t)]
  apply Nat.ModEq.prod
  intro t ht
  have ht' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).2
  apply Nat.modEq_iff_dvd.mpr
  push_cast
  rw [Int.natCast_sub ht']
  refine ⟨-((h:ℤ)*(h+1)), ?_⟩
  ring

private theorem q23 (p P h : ℕ) (hd : p ∣ P) :
    (∏ i ∈ range P, if p ∣ h*P+i+1 then 1 else h*P+i+1) =
      ∏ t ∈ q16 p P, (h*P+t) := by
  rw [q16, Finset.prod_filter]
  rw [show Icc 1 P = Ico 1 (P+1) by ext; simp, Finset.prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro i _
  have hd' : p ∣ h * P := dvd_mul_of_dvd_right hd h
  simp only [Nat.add_assoc, Nat.dvd_add_right hd', Nat.add_comm 1 i]
  split <;> simp_all

theorem q24 {p s : ℕ} (hp : p.Prime) (hbig : 2 < p^(s+1)) (k : ℕ) :
    q5 p (p^(s+1)*k) ≡ (q5 p (p^(s+1)))^k [MOD (p^(s+1))^2] := by
  let P := p^(s+1)
  change q5 p (P*k) ≡ (q5 p P)^k [MOD P^2]
  have hd : p ∣ P := by dsimp [P]; exact dvd_pow_self p (by omega)
  have hm : ∀ t, 2*t=P → p ∣ t := by
    intro t ht
    by_contra! h
    have h2 : p ∣ 2 := ((hp.dvd_mul.mp (ht ▸ hd)).resolve_right h)
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
    subst p
    cases s with
    | zero => norm_num at hbig
    | succ s =>
      have he : P = 2^s*4 := by dsimp [P]; ring
      exact h ⟨2^s, by omega⟩
  have h0 : q5 p P = ∏ t ∈ q16 p P, t := by simpa [q5] using q23 p P 0 hd
  induction k with
  | zero => simp [q5, Nat.ModEq]
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    unfold q5 at ih ⊢
    rw [Finset.prod_range_add]
    apply ih.mul
    rw [mul_comm P k, q23 p P k hd]
    exact (q68 p P k hd hm).trans (by rw [← h0]; rfl)

end BinaryTower

namespace BinaryTower
open Finset BalaUnits

theorem q22 {p : ℕ} (hp : p.Prime) (n : ℕ) : p.Coprime (q5 p n) := by
  apply Nat.Coprime.prod_right
  intro i hi
  split_ifs with h
  · exact Nat.coprime_one_right _
  · exact hp.coprime_iff_not_dvd.mpr h

theorem q18 {α : Type*} (B : Finset α) (v : α → ℕ) {p k m : ℕ} (hp : p.Prime)
    (hk : p^k ∣ Nat.multinomial B v)
    (hD : q5 p (p*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B, q5 p (p*v e) [MOD p^m]) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(k+m)] := by
  let U := ∏ e ∈ B, q5 p (p*v e)
  have hcop : p.Coprime U := Nat.Coprime.prod_right (fun e _ => q22 hp (p*v e))
  apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_left (k+m))
  rw [mul_comm U, BalaUnits.q64 B v hp, mul_comm U]
  obtain ⟨t, ht⟩ := hk
  rw [ht, pow_add]
  simpa only [mul_assoc] using ((hD.mul_left t).mul_left' (p^k))

end BinaryTower

namespace BinaryTower

open Finset BalaUnits

theorem q51 {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p r : ℕ} (hp : p.Prime) (hT : p^r ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^r ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬p ∣ v e) : p^(2*r) ∣ Nat.multinomial B v := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr
  obtain ⟨e, he, h⟩ := hb
  simpa using q14 B v (s := 0) hp hT hc
    (fun j hj _ => ⟨e, he, fun hd => h ((dvd_pow_self p (by omega : j ≠ 0)).trans hd)⟩)

private theorem q29 {α : Type*} (B : Finset α) (v : α → ℕ) {p s : ℕ}
    (hp : p.Prime) (hbig : 2 < p^(s+1)) (hdiv : ∀ e ∈ B, p^s ∣ v e) :
    q5 p (p*(∑ e ∈ B, v e)) ≡ ∏ e ∈ B, q5 p (p*v e) [MOD p^(2*(s+1))] := by
  let w (e : α) := v e / p^s
  have scale (e : α) (he : e ∈ B) : v e = p^s*w e := (Nat.mul_div_cancel' (hdiv e he)).symm
  have scalep (e : α) (he : e ∈ B) : p*(v e) = p^(s+1)*w e := by rw [scale e he, pow_succ]; ring
  have sum_scale : p*(∑ e ∈ B, v e) = p^(s+1) * ∑ e ∈ B, w e := by
    simpa only [Finset.mul_sum] using Finset.sum_congr (s₁ := B) rfl scalep
  rw [show p^(2*(s+1)) = (p^(s+1))^2 by rw [← pow_mul]; congr 1; omega, sum_scale]
  apply (q24 hp hbig _).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Nat.ModEq.prod
  intro e he
  rw [scalep e he]
  exact (q24 hp hbig _).symm

theorem q48 {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (exceptional : p = 2 → (∃ e ∈ B, ¬2 ∣ v e) →
      Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))]) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))] := by
  let C := (Iic (R+1)).filter fun j => ∀ e ∈ B, p^j ∣ v e
  have hn : C.Nonempty := ⟨0, by simp [C]⟩
  let s := C.max' hn
  have hs : s ∈ C := C.max'_mem hn
  have hs0 := (Finset.mem_filter.mp hs).2
  have above (j : ℕ) (hjs : s < j) (hj : j ≤ R+1) : ∃ e ∈ B, ¬p^j ∣ v e := by
    by_contra! h
    have hm : j ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hj, h⟩
    have := C.le_max' j hm
    omega
  by_cases hbig : 2 < p^(s+1)
  · have hval := q14 B v (s := s) hp hT hc (fun j hj h => above j hj (by omega))
    have hd := (hp.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr hval
    exact (q18 B v hp hd (q29 B v hp hbig hs0)).of_dvd
      (pow_dvd_pow p (by omega))
  · have hp2 := hp.two_le
    have hle : p ≤ p^(s+1) := by simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 0 < p from hp.pos) (show 1 ≤ s + 1 by omega))
    have he : p=2 := by omega
    subst p
    have hsZ : s = 0 := by
      by_contra! hz
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ s+1 by omega)
      norm_num at this
      omega
    exact exceptional rfl (by simpa using above 1 (by omega) (by omega))
end BinaryTower

namespace BinaryTower
open Finset

theorem q47 {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hT : 2^R ∣ ∑ e ∈ B, v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬2 ∣ v e) (hodd : ((∑ e ∈ B, v e % 2)/2)%2 ≠ 0) :
    2^(2*R+1) ∣ Nat.multinomial B v := by
  classical
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.multinomial_pos B v).ne').mpr
  let z := Nat.log 2 (∑ e ∈ B, v e) + R + 2
  let F (j : ℕ) := (∑ e ∈ B,v e % 2^j)/2^j
  rw [q57 B v Nat.prime_two (z := z) (by dsimp [z]; omega)]
  change 2*R+1 ≤ ∑ j ∈ Ico 1 z,F j
  have ho : F 1 % 2 ≠ 0 := by simpa [F] using hodd
  have one : 1 ∈ Ico 1 z := by simp [z]
  have larger (j : ℕ) (hj : 0<j) (hR : j≤R) : 2≤F j := by
    apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0<2) j)).2
    have hd := pow_dvd_pow 2 hR
    obtain ⟨e,he,hn⟩ := hb
    exact q17 B v (pow_pos (by decide) j) (hd.trans hT) (fun c => hd.trans (hc c))
      ⟨e, he, fun hx => hn ((dvd_pow_self 2 (by omega : j≠0)).trans hx)⟩
  by_cases hR : R=0
  · have h := Finset.single_le_sum (f := F) (fun i _ => Nat.zero_le (F i)) one
    omega
  · have base := larger 1 (by decide) (by omega)
    have part : F 1 + ∑ j ∈ Ioc 1 R,F j ≤ ∑ j ∈ Ico 1 z,F j := by
      rw [← Finset.sum_insert (by simp : 1 ∉ Ioc 1 R)]
      apply Finset.sum_le_sum_of_subset
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hy
      · exact one
      · obtain ⟨_,_⟩ := Finset.mem_Ioc.mp hy
        apply Finset.mem_Ico.mpr
        dsimp [z]
        omega
    have rest : 2*(R-1) ≤ ∑ j ∈ Ioc 1 R,F j := by
      calc
        _ = ∑ _j ∈ Ioc 1 R, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨ha,hb'⟩ := Finset.mem_Ioc.mp hj
          exact larger j (by omega) hb'
    omega

end BinaryTower

namespace BinaryTower
open Finset BalaUnits
private theorem next (n : ℕ) :
    q5 2 (2*(n+1)) = q5 2 (2*n) * (2*n+1) := by
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  simp only [q5,prod_range_succ]
  rw [if_pos (by omega : 2 ∣ 2*n+1+1),if_neg (by omega : ¬ 2 ∣ 2*n+1),mul_one]
private theorem q52 (n : ℕ) : q5 2 (2*n) ≡ 3^(n/2) [MOD 4] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [next]
    by_cases h : n%2=0
    · rw [show (n+1)/2=n/2 by omega]
      simpa only [mul_one] using ih.mul (show 2*n+1 ≡ 1 [MOD 4] by change (2*n+1)%4 = 1; omega)
    · rw [show (n+1)/2=n/2+1 by omega,pow_succ]
      exact ih.mul (show 2*n+1 ≡ 3 [MOD 4] by change (2*n+1)%4=3; omega)
theorem q49 {α : Type*} (B : Finset α) (v : α→ℕ)
    (h : ((∑ e ∈ B,v e%2)/2)%2=0) :
    q5 2 (2*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B,q5 2 (2*v e) [MOD 4] := by
  have split : (∑ e ∈ B,v e)=(∑ e ∈ B,v e%2) + 2*∑ e ∈ B,v e/2 := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => (Nat.mod_add_div _ _).symm)
  have hval : (∑ e ∈ B,v e)/2 = (∑ e ∈ B,v e/2) + 2*(((∑ e ∈ B,v e%2)/2)/2) := by omega
  apply (q52 _).trans
  rw [hval,pow_add,pow_mul,←Finset.prod_pow_eq_pow_sum]
  have vanish : (3^2) ^ (((∑ e ∈ B,v e%2)/2)/2) ≡ 1 [MOD 4] := by
    simpa using (show 3^2 ≡ 1 [MOD 4] by decide).pow (((∑ e ∈ B,v e%2)/2)/2)
  have H := Nat.ModEq.prod (s:=B) (fun e _=> (q52 (v e)).symm)
  simpa only [mul_one] using H.mul vanish
theorem q54 {α : Type*} (B : Finset α) (v : α→ℕ) :
    q5 2 (2*(∑ e ∈ B,v e)) ≡ ∏ e ∈ B,q5 2 (2*v e) [MOD 2] := by
  have odd (n : ℕ) : q5 2 (2*n) ≡ 1 [MOD 2] := by
    have h := q22 Nat.prime_two (2*n)
    have hd := Nat.prime_two.coprime_iff_not_dvd.mp h
    change _%2=1
    omega
  apply (odd _).trans
  simpa using Nat.ModEq.prod (s:=B) (fun e _=> (odd (v e)).symm)
end BinaryTower

namespace BinaryTower
open Finset

theorem q30 {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {R : ℕ} (hT : 2^R ∣ ∑ e ∈ B,v e)
    (hc : ∀ c : κ, 2^R ∣ ∑ e ∈ B.filter (c ∈ ·), v e)
    (hb : ∃ e ∈ B, ¬2 ∣ v e) :
    Nat.multinomial B (fun e => 2*v e) ≡ Nat.multinomial B v [MOD 2^(2*(R+1))] := by
  by_cases h : ((∑ e ∈ B,v e%2)/2)%2=0
  · have hu := q49 B v h
    have hv := q51 B v Nat.prime_two hT hc hb
    rw [show 2*(R+1)=2*R+2 by omega]
    exact q18 B v Nat.prime_two hv (m:=2) hu
  · have hu := q54 B v
    have hv := q47 B v hT hc hb h
    rw [show 2*(R+1)=2*R+1+1 by omega]
    exact q18 B v Nat.prime_two hv (m:=1) hu

theorem q59 {κ : Type*} [DecidableEq κ] (B : Finset (Finset κ)) (v : Finset κ → ℕ)
    {p R : ℕ} (hp : p.Prime) (hT : p^R ∣ ∑ e ∈ B,v e)
    (hc : ∀ c : κ, p^R ∣ ∑ e ∈ B.filter (c ∈ ·),v e) :
    Nat.multinomial B (fun e => p*v e) ≡ Nat.multinomial B v [MOD p^(2*(R+1))] := by
  apply q48 B v hp hT hc
  rintro rfl hb
  exact q30 B v hT hc hb
end BinaryTower

theorem OMA.solution : type_of% @OMA.S_oeis_a172572.main :=
  BalaMargins.q35
    (fun _ _ v => BinaryTower.q51 BalaMargins.q6 v)
    (fun _ _ v => BinaryTower.q59 BalaMargins.q6 v)
