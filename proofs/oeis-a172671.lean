import OMAStatements.S_oeis_a172671

-- Problem: OEIS A172671, Koutschan's order-four recurrence.
-- Credit: @0thomas
-- The 21 allowed rows are the quadratic monomials in six column variables.
-- The proof extracts coefficients, then eliminates neighboring column margins.

namespace A172671Proof
open MvPolynomial

abbrev Col := Fin 6
abbrev Row := Col → Fin 3
abbrev P := MvPolynomial Col ℚ

noncomputable def q : P :=
  X 0 * (X 0 + X 1 + X 2 + X 3 + X 4 + X 5) +
  X 1 * (X 1 + X 2 + X 3 + X 4 + X 5) +
  X 2 * (X 2 + X 3 + X 4 + X 5) +
  X 3 * (X 3 + X 4 + X 5) + X 4 * (X 4 + X 5) + X 5 * X 5

noncomputable def idx (b : ℕ) (u : Col → ℕ) : Col →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => b + u j)

lemma idx_apply (b : ℕ) (u : Col → ℕ) (i : Col) : idx b u i = b + u i := rfl

noncomputable def count (r b : ℕ) (u : Col → ℕ) : ℚ :=
  coeff (idx b u) (q ^ r)

lemma rename_q (i j : Col) : rename (Equiv.swap i j) q = q := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [q, Equiv.swap_apply_def, Fin.ext_iff] <;> ring

lemma deriv_q (i : Col) : pderiv i q = (∑ k : Col, X k) + X i := by
  fin_cases i <;>
    simp (disch := decide) [q, Fin.sum_univ_succ, pderiv_mul, Pi.single_apply, Fin.ext_iff] <;> ring

lemma perm_count (r b : ℕ) (u v : Col → ℕ) (i j : Col)
    (h : ∀ k, v k = u ((Equiv.swap i j) k)) : count r b u = count r b v := by
  have hm : (idx b u).mapDomain (Equiv.swap i j) = idx b v := by
    ext k
    simp [idx_apply, h]
  have hh := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective
    (q ^ r) (idx b u)
  simpa [count, hm, rename_q] using hh.symm

def inc (u : Col → ℕ) (i : Col) : Col → ℕ := fun j => u j + if j = i then 1 else 0

lemma idx_inc (b : ℕ) (u : Col → ℕ) (i : Col) :
    idx b (inc u i) = idx b u + Finsupp.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [idx_apply, inc, h, Nat.add_assoc]

noncomputable def marked (r b : ℕ) (u : Col → ℕ) (i : Col) : ℚ :=
  coeff (idx b u) (q ^ r * X i)

lemma lower (r b : ℕ) (u v : Col → ℕ) (i : Col)
    (h : inc v i = u) : marked r b u i = count r b v := by
  subst u
  simp [marked, count, idx_inc]

lemma pointing (r b : ℕ) (u : Col → ℕ) (i : Col) :
    (b + (u i : ℚ) + 1) * count (r+1) b (inc u i) =
      (r+1 : ℚ) * ((∑ j : Col, marked r b u j) + marked r b u i) := by
  have hh := coeff_pderiv (i := i) (q^(r+1)) (idx b u)
  rw [pderiv_pow, deriv_q] at hh
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  have hcast : (r+1 : P) = C ((r : ℚ)+1) := by simp
  rw [hcast, mul_assoc, coeff_C_mul, mul_add, Finset.mul_sum, coeff_add, coeff_sum] at hh
  simpa only [count, marked, idx_inc, idx_apply, Nat.cast_add, mul_comm] using hh.symm

lemma point_to (r b : ℕ) (u v : Col → ℕ) (i j k : Col) (a : ℕ)
    (ha : u i = a) (hp : ∀ z, v z = inc u i ((Equiv.swap j k) z)) :
    (b + (a : ℚ) + 1) * count (r+1) b v =
      (r+1 : ℚ) * ((∑ z : Col, marked r b u z) + marked r b u i) := by
  rw [← ha, ← perm_count r.succ b (inc u i) v j k hp]
  exact pointing r b u i

lemma lower_to (r b : ℕ) (u v : Col → ℕ) (i j k : Col)
    (hp : ∀ z, u z = inc (fun a => v ((Equiv.swap j k) a)) i z) :
    marked r b u i = count r b v := by
  rw [lower r b u _ i (funext hp).symm]
  exact (perm_count r b v _ j k (fun _ => rfl)).symm

def profile (h l : ℕ) (i : Col) : ℕ :=
  if i.val < h then 2 else if i.val < 6-l then 1 else 0

/-- The high, middle and low margins are b+2, b+1 and b, respectively. -/
noncomputable def nearCount (b h l : ℕ) : ℚ :=
  count (3*b + (6+h-l)/2) b (profile h l)

lemma sum_six (f : Col → ℚ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ]
  <;> ring


/-- Each row is uniquely specified by an unordered pair of column positions. -/
def rowAt : Fin 21 → Row := ![
  ![2, 0, 0, 0, 0, 0],
  ![1, 1, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0],
  ![1, 0, 0, 1, 0, 0],
  ![1, 0, 0, 0, 1, 0],
  ![1, 0, 0, 0, 0, 1],
  ![0, 2, 0, 0, 0, 0],
  ![0, 1, 1, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0],
  ![0, 1, 0, 0, 1, 0],
  ![0, 1, 0, 0, 0, 1],
  ![0, 0, 2, 0, 0, 0],
  ![0, 0, 1, 1, 0, 0],
  ![0, 0, 1, 0, 1, 0],
  ![0, 0, 1, 0, 0, 1],
  ![0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 1, 0, 1],
  ![0, 0, 0, 0, 2, 0],
  ![0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 2]]

def rowEmbedding : Fin 21 ↪ Row := ⟨rowAt, by decide⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
lemma goodRows : (Finset.univ.filter (fun x : Row => ∑ j, (x j : ℕ) = 2)) =
    Finset.univ.map rowEmbedding := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  exact (by decide : ∀ y : Row, (∑ j, (y j : ℕ)) = 2 ↔ ∃ t : Fin 21, rowAt t = y) x

noncomputable def rowMon (x : Row) : P := ∏ j, X j ^ (x j : ℕ)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
lemma rowSum : (∑ x : Row, if ∑ j, (x j : ℕ) = 2 then rowMon x else 0) = q := by
  rw [← Finset.sum_filter, goodRows, Finset.sum_map]
  norm_num [rowEmbedding, rowAt, rowMon, Fin.sum_univ_succ, Fin.prod_univ_succ, q]
  simp only [show (Fin.succ (2 : Fin 5)) = (3 : Col) by rfl,
    show (Fin.succ (2 : Fin 4)).succ = (4 : Col) by rfl,
    show (Fin.succ (2 : Fin 3)).succ.succ = (5 : Col) by rfl]
  ring

lemma monRow (x : Row) : rowMon x = monomial (idx 0 (fun j => (x j : ℕ))) 1 := by
  have he : Finsupp.indicator (Finset.univ : Finset Col) (fun j _ => (x j : ℕ)) =
      idx 0 (fun j => (x j : ℕ)) := by
    ext k
    simp [Finsupp.indicator, idx_apply]
  rw [rowMon, prod_X_pow, he]

lemma count_arrays (n : ℕ) : count (3*n) n (fun _ => 0) = OMA.S_oeis_a172671.a n := by
  classical
  unfold count OMA.S_oeis_a172671.a
  rw [← rowSum, Fintype.sum_pow, coeff_sum, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.prod_ite_zero]
  by_cases hr : ∀ i, ∑ j, (f i j : ℕ) = 2
  · rw [if_pos hr]
    simp only [and_iff_right hr]
    simp_rw [monRow]
    rw [← monomial_sum_one, coeff_monomial]
    have he : (∑ i, idx 0 (fun j => (f i j : ℕ))) = idx n (fun _ => 0) ↔
        ∀ j, ∑ i, (f i j : ℕ) = n := by
      constructor
      · intro h j
        simpa [Finset.sum_apply, idx_apply] using DFunLike.congr_fun h j
      · intro h
        ext j
        simpa [Finset.sum_apply, idx_apply] using h j
    simp [he]
  · simp [hr]

lemma diagonal (n : ℕ) : (OMA.S_oeis_a172671.a n : ℚ) = nearCount n 0 6 := by
  have hp : profile 0 6 = fun _ => 0 := by funext i; simp [profile]
  simpa [nearCount, hp] using (count_arrays n).symm


/-
For a margin vector with h high entries and l low entries, mark a unit in a
column and delete its row. The coefficient identity pointing is the generating
function form of this operation. Take (l+1) times the identity for a middle
column, then subtract the identities for the l low columns. All terms with a
margin below the low value cancel. The twelve possible profiles give the
following integer-coefficient equations. They express every new balanced
profile in terms of the four profiles at the previous level.
-/
lemma step_1_1 (b : ℕ) :
    2 * (b+2 : ℚ) * nearCount b 1 1 =
      (3*b+3 : ℚ) * (7 * nearCount b 0 2) + 1 * (b+1 : ℚ) * nearCount b 0 0 := by
  have u0 := point_to (3*b+2) b (profile 0 1) (profile 1 1) 0 0 0 1 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 0 1) (profile 0 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 0 4 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 1 4 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 2 4 2 (by decide)
  have d3 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 3 4 3 (by decide)
  have d4 := lower_to (3*b+2) b (profile 0 1) (profile 0 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u5
  unfold nearCount
  linear_combination 2 * u0 - u5

lemma step_1_3 (b : ℕ) :
    4 * (b+2 : ℚ) * nearCount b 1 3 =
      (3*b+2 : ℚ) * (7 * nearCount b 0 4) + 3 * (b+1 : ℚ) * nearCount b 0 2 := by
  have u0 := point_to (3*b+1) b (profile 0 3) (profile 1 3) 0 0 0 1 rfl (by decide)
  have u3 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 3 3 3 0 rfl (by decide)
  have u4 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 4 3 4 0 rfl (by decide)
  have u5 := point_to (3*b+1) b (profile 0 3) (profile 0 2) 5 3 5 0 rfl (by decide)
  have d0 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 0 2 0 (by decide)
  have d1 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 1 2 1 (by decide)
  have d2 := lower_to (3*b+1) b (profile 0 3) (profile 0 4) 2 2 2 (by decide)
  simp only [sum_six, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u3 u4 u5
  unfold nearCount
  linear_combination 4 * u0 - u3 - u4 - u5

lemma step_1_5 (b : ℕ) :
    6 * (b+2 : ℚ) * nearCount b 1 5 =
      (3*b+1 : ℚ) * (7 * nearCount b 0 6) + 5 * (b+1 : ℚ) * nearCount b 0 4 := by
  have u0 := point_to (3*b) b (profile 0 5) (profile 1 5) 0 0 0 1 rfl (by decide)
  have u1 := point_to (3*b) b (profile 0 5) (profile 0 4) 1 1 1 0 rfl (by decide)
  have u2 := point_to (3*b) b (profile 0 5) (profile 0 4) 2 1 2 0 rfl (by decide)
  have u3 := point_to (3*b) b (profile 0 5) (profile 0 4) 3 1 3 0 rfl (by decide)
  have u4 := point_to (3*b) b (profile 0 5) (profile 0 4) 4 1 4 0 rfl (by decide)
  have u5 := point_to (3*b) b (profile 0 5) (profile 0 4) 5 1 5 0 rfl (by decide)
  have d0 := lower_to (3*b) b (profile 0 5) (profile 0 6) 0 0 0 (by decide)
  simp only [sum_six, d0, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u0 u1 u2 u3 u4 u5
  unfold nearCount
  linear_combination 6 * u0 - u1 - u2 - u3 - u4 - u5

lemma step_2_0 (b : ℕ) :
    1 * (b+2 : ℚ) * nearCount b 2 0 =
      (3*b+4 : ℚ) * (1 * nearCount b 0 0 + 6 * nearCount b 1 1) := by
  have u1 := point_to (3*b+3) b (profile 1 0) (profile 2 0) 1 1 1 1 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 1 0) (profile 0 0) 0 0 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 1 5 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 2 5 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 3 5 3 (by decide)
  have d4 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 4 5 4 (by decide)
  have d5 := lower_to (3*b+3) b (profile 1 0) (profile 1 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1
  unfold nearCount
  linear_combination 1 * u1

lemma step_2_2 (b : ℕ) :
    3 * (b+2 : ℚ) * nearCount b 2 2 =
      (3*b+3 : ℚ) * (1 * nearCount b 0 2 + 6 * nearCount b 1 3) + 2 * (b+1 : ℚ) * nearCount b 1 1 := by
  have u1 := point_to (3*b+2) b (profile 1 2) (profile 2 2) 1 1 1 1 rfl (by decide)
  have u4 := point_to (3*b+2) b (profile 1 2) (profile 1 1) 4 4 4 0 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 1 2) (profile 1 1) 5 4 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 1 2) (profile 0 2) 0 0 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 1 3 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 2 3 2 (by decide)
  have d3 := lower_to (3*b+2) b (profile 1 2) (profile 1 3) 3 3 3 (by decide)
  simp only [sum_six, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u4 u5
  unfold nearCount
  linear_combination 3 * u1 - u4 - u5

lemma step_2_4 (b : ℕ) :
    5 * (b+2 : ℚ) * nearCount b 2 4 =
      (3*b+2 : ℚ) * (1 * nearCount b 0 4 + 6 * nearCount b 1 5) + 4 * (b+1 : ℚ) * nearCount b 1 3 := by
  have u1 := point_to (3*b+1) b (profile 1 4) (profile 2 4) 1 1 1 1 rfl (by decide)
  have u2 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 2 2 2 0 rfl (by decide)
  have u3 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 3 2 3 0 rfl (by decide)
  have u4 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 4 2 4 0 rfl (by decide)
  have u5 := point_to (3*b+1) b (profile 1 4) (profile 1 3) 5 2 5 0 rfl (by decide)
  have d0 := lower_to (3*b+1) b (profile 1 4) (profile 0 4) 0 0 0 (by decide)
  have d1 := lower_to (3*b+1) b (profile 1 4) (profile 1 5) 1 1 1 (by decide)
  simp only [sum_six, d0, d1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u1 u2 u3 u4 u5
  unfold nearCount
  linear_combination 5 * u1 - u2 - u3 - u4 - u5

lemma step_3_1 (b : ℕ) :
    2 * (b+2 : ℚ) * nearCount b 3 1 =
      (3*b+4 : ℚ) * (2 * nearCount b 1 1 + 5 * nearCount b 2 2) + 1 * (b+1 : ℚ) * nearCount b 2 0 := by
  have u2 := point_to (3*b+3) b (profile 2 1) (profile 3 1) 2 2 2 1 rfl (by decide)
  have u5 := point_to (3*b+3) b (profile 2 1) (profile 2 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 2 1) (profile 1 1) 0 1 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 2 1) (profile 1 1) 1 1 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 2 4 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 3 4 3 (by decide)
  have d4 := lower_to (3*b+3) b (profile 2 1) (profile 2 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u5
  unfold nearCount
  linear_combination 2 * u2 - u5

lemma step_3_3 (b : ℕ) :
    4 * (b+2 : ℚ) * nearCount b 3 3 =
      (3*b+3 : ℚ) * (2 * nearCount b 1 3 + 5 * nearCount b 2 4) + 3 * (b+1 : ℚ) * nearCount b 2 2 := by
  have u2 := point_to (3*b+2) b (profile 2 3) (profile 3 3) 2 2 2 1 rfl (by decide)
  have u3 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 3 3 3 0 rfl (by decide)
  have u4 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 4 3 4 0 rfl (by decide)
  have u5 := point_to (3*b+2) b (profile 2 3) (profile 2 2) 5 3 5 0 rfl (by decide)
  have d0 := lower_to (3*b+2) b (profile 2 3) (profile 1 3) 0 1 0 (by decide)
  have d1 := lower_to (3*b+2) b (profile 2 3) (profile 1 3) 1 1 1 (by decide)
  have d2 := lower_to (3*b+2) b (profile 2 3) (profile 2 4) 2 2 2 (by decide)
  simp only [sum_six, d0, d1, d2, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u2 u3 u4 u5
  unfold nearCount
  linear_combination 4 * u2 - u3 - u4 - u5

lemma step_4_0 (b : ℕ) :
    1 * (b+2 : ℚ) * nearCount b 4 0 =
      (3*b+5 : ℚ) * (3 * nearCount b 2 0 + 4 * nearCount b 3 1) := by
  have u3 := point_to (3*b+4) b (profile 3 0) (profile 4 0) 3 3 3 1 rfl (by decide)
  have d0 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 0 2 0 (by decide)
  have d1 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 1 2 1 (by decide)
  have d2 := lower_to (3*b+4) b (profile 3 0) (profile 2 0) 2 2 2 (by decide)
  have d3 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 3 5 3 (by decide)
  have d4 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 4 5 4 (by decide)
  have d5 := lower_to (3*b+4) b (profile 3 0) (profile 3 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3
  unfold nearCount
  linear_combination 1 * u3

lemma step_4_2 (b : ℕ) :
    3 * (b+2 : ℚ) * nearCount b 4 2 =
      (3*b+4 : ℚ) * (3 * nearCount b 2 2 + 4 * nearCount b 3 3) + 2 * (b+1 : ℚ) * nearCount b 3 1 := by
  have u3 := point_to (3*b+3) b (profile 3 2) (profile 4 2) 3 3 3 1 rfl (by decide)
  have u4 := point_to (3*b+3) b (profile 3 2) (profile 3 1) 4 4 4 0 rfl (by decide)
  have u5 := point_to (3*b+3) b (profile 3 2) (profile 3 1) 5 4 5 0 rfl (by decide)
  have d0 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 0 2 0 (by decide)
  have d1 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 1 2 1 (by decide)
  have d2 := lower_to (3*b+3) b (profile 3 2) (profile 2 2) 2 2 2 (by decide)
  have d3 := lower_to (3*b+3) b (profile 3 2) (profile 3 3) 3 3 3 (by decide)
  simp only [sum_six, d0, d1, d2, d3, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u3 u4 u5
  unfold nearCount
  linear_combination 3 * u3 - u4 - u5

lemma step_5_1 (b : ℕ) :
    2 * (b+2 : ℚ) * nearCount b 5 1 =
      (3*b+5 : ℚ) * (4 * nearCount b 3 1 + 3 * nearCount b 4 2) + 1 * (b+1 : ℚ) * nearCount b 4 0 := by
  have u4 := point_to (3*b+4) b (profile 4 1) (profile 5 1) 4 4 4 1 rfl (by decide)
  have u5 := point_to (3*b+4) b (profile 4 1) (profile 4 0) 5 5 5 0 rfl (by decide)
  have d0 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 0 3 0 (by decide)
  have d1 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 1 3 1 (by decide)
  have d2 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 2 3 2 (by decide)
  have d3 := lower_to (3*b+4) b (profile 4 1) (profile 3 1) 3 3 3 (by decide)
  have d4 := lower_to (3*b+4) b (profile 4 1) (profile 4 2) 4 4 4 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u4 u5
  unfold nearCount
  linear_combination 2 * u4 - u5

lemma step_6_0 (b : ℕ) :
    1 * (b+2 : ℚ) * nearCount b 6 0 =
      (3*b+6 : ℚ) * (5 * nearCount b 4 0 + 2 * nearCount b 5 1) := by
  have u5 := point_to (3*b+5) b (profile 5 0) (profile 6 0) 5 5 5 1 rfl (by decide)
  have d0 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 0 4 0 (by decide)
  have d1 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 1 4 1 (by decide)
  have d2 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 2 4 2 (by decide)
  have d3 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 3 4 3 (by decide)
  have d4 := lower_to (3*b+5) b (profile 5 0) (profile 4 0) 4 4 4 (by decide)
  have d5 := lower_to (3*b+5) b (profile 5 0) (profile 5 1) 5 5 5 (by decide)
  simp only [sum_six, d0, d1, d2, d3, d4, d5, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, add_zero] at u5
  unfold nearCount
  linear_combination 1 * u5

lemma shift_0 (b : ℕ) : nearCount (b+1) 0 0 = nearCount b 6 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 0) = idx b (profile 6 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_2 (b : ℕ) : nearCount (b+1) 0 2 = nearCount b 4 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 2) = idx b (profile 4 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_4 (b : ℕ) : nearCount (b+1) 0 4 = nearCount b 2 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 4) = idx b (profile 2 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

lemma shift_6 (b : ℕ) : nearCount (b+1) 0 6 = nearCount b 0 0 := by
  unfold nearCount count
  have he : idx (b+1) (profile 0 6) = idx b (profile 0 0) := by
    ext k
    fin_cases k <;> norm_num [idx_apply, profile] <;> omega
  rw [he]
  congr 2 <;> omega

end A172671Proof

open A172671Proof

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172671.main := by
  intro n _
  apply (Int.cast_injective (α := ℚ))
  push_cast
  simp only [diagonal]
  have e260 := step_6_0 (n+2)
  have e251 := step_5_1 (n+2)
  have e242 := step_4_2 (n+2)
  have e240 := step_4_0 (n+2)
  have e233 := step_3_3 (n+2)
  have e231 := step_3_1 (n+2)
  have e224 := step_2_4 (n+2)
  have e222 := step_2_2 (n+2)
  have e220 := step_2_0 (n+2)
  have e215 := step_1_5 (n+2)
  have e213 := step_1_3 (n+2)
  have e211 := step_1_1 (n+2)
  have e160 := step_6_0 (n+1)
  have e151 := step_5_1 (n+1)
  have e142 := step_4_2 (n+1)
  have e140 := step_4_0 (n+1)
  have e133 := step_3_3 (n+1)
  have e131 := step_3_1 (n+1)
  have e124 := step_2_4 (n+1)
  have e122 := step_2_2 (n+1)
  have e120 := step_2_0 (n+1)
  have e115 := step_1_5 (n+1)
  have e113 := step_1_3 (n+1)
  have e111 := step_1_1 (n+1)
  have e060 := step_6_0 n
  have e051 := step_5_1 n
  have e042 := step_4_2 n
  have e040 := step_4_0 n
  have e033 := step_3_3 n
  have e031 := step_3_1 n
  have e024 := step_2_4 n
  have e022 := step_2_2 n
  have e020 := step_2_0 n
  have e015 := step_1_5 n
  have e013 := step_1_3 n
  have e011 := step_1_1 n
  simp only [shift_6, shift_4, shift_2, shift_0, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at *
  -- Eliminate the three successive levels by a polynomial linear combination.
  linear_combination
    (((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^4*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e260 +
    (3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^4*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e251 +
    (3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^3*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e242 +
    (3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^3*(6*(n : ℚ) + 23)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e240 +
    (3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^2*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e233 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)^2*(3*(n : ℚ) + 11)*(5*(n : ℚ) + 19)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e231 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^4*((n : ℚ) + 4)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e224 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(9*(n : ℚ) + 34)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e222 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^3*((n : ℚ) + 4)*(3*(n : ℚ) + 11)*(11*(n : ℚ)^2 + 81*(n : ℚ) + 149)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e220 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^4*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e215 +
    (18*((n : ℚ) + 2)*((n : ℚ) + 3)^4*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(21*(n : ℚ) + 79)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e213 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)^3*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(47*(n : ℚ)^2 + 343*(n : ℚ) + 625)*(3784*(n : ℚ)^4 + 32164*(n : ℚ)^3 + 100749*(n : ℚ)^2 + 137862*(n : ℚ) + 69678)) * e211 +
    (-((n : ℚ) + 2)*((n : ℚ) + 3)^4*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e160 +
    (-3*((n : ℚ) + 2)*((n : ℚ) + 3)^4*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e151 +
    (-3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e142 +
    (3*((n : ℚ) + 2)*((n : ℚ) + 3)^3*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1997952*(n : ℚ)^6 + 30555800*(n : ℚ)^5 + 190601972*(n : ℚ)^4 + 620781975*(n : ℚ)^3 + 1114245914*(n : ℚ)^2 + 1046368343*(n : ℚ) + 402293430)) * e140 +
    (-3*((n : ℚ) + 2)*((n : ℚ) + 3)^2*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e133 +
    (-9*((n : ℚ) + 2)*((n : ℚ) + 3)^2*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(491920*(n : ℚ)^6 + 8203712*(n : ℚ)^5 + 55852786*(n : ℚ)^4 + 198165805*(n : ℚ)^3 + 385436885*(n : ℚ)^2 + 388940374*(n : ℚ) + 159068700)) * e131 +
    (-9*((n : ℚ) + 2)^2*((n : ℚ) + 3)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e124 +
    (-9*((n : ℚ) + 2)*((n : ℚ) + 3)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(2035792*(n : ℚ)^6 + 32519696*(n : ℚ)^5 + 212400650*(n : ℚ)^4 + 724990795*(n : ℚ)^3 + 1362035354*(n : ℚ)^2 + 1333984505*(n : ℚ) + 532154700)) * e122 +
    (9*((n : ℚ) + 2)*((n : ℚ) + 3)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(2641232*(n : ℚ)^7 + 48079504*(n : ℚ)^6 + 370072362*(n : ℚ)^5 + 1561028739*(n : ℚ)^4 + 3896711644*(n : ℚ)^3 + 5755979616*(n : ℚ)^2 + 4658758861*(n : ℚ) + 1594232640)) * e120 +
    (-9*((n : ℚ) + 2)^2*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(1823888*(n : ℚ)^5 + 23710544*(n : ℚ)^4 + 119692650*(n : ℚ)^3 + 292840055*(n : ℚ)^2 + 347360681*(n : ℚ) + 160224120)) * e115 +
    (-9*((n : ℚ) + 2)^2*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(11896896*(n : ℚ)^6 + 188288056*(n : ℚ)^5 + 1218328804*(n : ℚ)^4 + 4120642935*(n : ℚ)^3 + 7675140307*(n : ℚ)^2 + 7459028836*(n : ℚ) + 2955480570)) * e113 +
    (9*((n : ℚ) + 2)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(5395984*(n : ℚ)^7 + 97967760*(n : ℚ)^6 + 752313122*(n : ℚ)^5 + 3167569959*(n : ℚ)^4 + 7898183688*(n : ℚ)^3 + 11664632606*(n : ℚ)^2 + 9450263051*(n : ℚ) + 3241182420)) * e111 +
    (-6615*((n : ℚ) + 2)^4*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e060 +
    (-19845*((n : ℚ) + 2)^4*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e051 +
    (-19845*((n : ℚ) + 2)^3*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e042 +
    (5670*((n : ℚ) + 2)^3*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(9*(n : ℚ) + 14)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e040 +
    (-19845*((n : ℚ) + 2)^2*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e033 +
    (8505*((n : ℚ) + 2)^2*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(5*(n : ℚ) + 7)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e031 +
    (-59535*((n : ℚ) + 1)*((n : ℚ) + 2)*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e024 +
    (2835*((n : ℚ) + 2)*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(11*(n : ℚ) + 14)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e022 +
    (-135*((n : ℚ) + 2)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(211*(n : ℚ)^2 + 607*(n : ℚ) + 441)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e020 +
    (-59535*((n : ℚ) + 1)*(3*(n : ℚ) + 2)*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e015 +
    (8505*((n : ℚ) + 1)*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(6*(n : ℚ) + 7)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e013 +
    (-405*(3*(n : ℚ) + 4)*(3*(n : ℚ) + 5)*(3*(n : ℚ) + 7)*(3*(n : ℚ) + 8)*(3*(n : ℚ) + 10)*(3*(n : ℚ) + 11)*(29*(n : ℚ)^2 + 75*(n : ℚ) + 49)*(3784*(n : ℚ)^4 + 47300*(n : ℚ)^3 + 219945*(n : ℚ)^2 + 450988*(n : ℚ) + 344237)) * e011
