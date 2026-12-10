import OMAStatements.S_mo_512386
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.IntervalCases
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Defs
-- The general determinant formula uses the following Left to Solve contributions.
-- uses note #1470737
-- uses note #1470740
-- uses note #1470743
-- The finite certificate uses the determinant identification from the checker.
-- uses note #2241803
-- Statement source: https://github.com/lefttosolve2/open-math-agents/pull/149142
namespace DiscriminantCount

open MvPolynomial Finset

variable {ι σ τ : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_mono (s : Finset τ) (e : τ → σ →₀ ℕ) (w : τ → ℤ) :
    (∏ i ∈ s, monomial (e i) (w i)) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, monomial_mul]

theorem count_monomial_sum (s : Finset τ) (e : τ → σ →₀ ℕ) (w : τ → ℤ) [DecidableEq σ] :
    (∑ i ∈ s, monomial (e i) (w i)).support =
      (s.image e).filter (fun m => (∑ i ∈ s.filter (fun i => e i = m), w i) ≠ 0) := by
  classical
  ext m
  simp only [mem_support_iff, coeff_sum, coeff_monomial, mem_filter, sum_filter]
  by_cases hm : m ∈ s.image e
  · simp [hm, eq_comm]
  · have hz : ∀ i ∈ s, e i ≠ m := by simpa using hm
    simp only [hm, false_and, iff_false, not_not]
    apply Finset.sum_eq_zero
    intro i hi
    exact if_neg (hz i hi)

theorem determinant_support (e : ι → ι → σ →₀ ℕ) (w : ι → ι → ℤ) [DecidableEq σ] :
    let A : Matrix ι ι (MvPolynomial σ ℤ) := Matrix.of fun i j => monomial (e i j) (w i j)
    let v := fun p : Equiv.Perm ι => ∑ i, e (p i) i
    let c := fun p : Equiv.Perm ι => (Equiv.Perm.sign p : ℤ) * ∏ i, w (p i) i
    A.det.support = (univ.image v).filter (fun m => (∑ p ∈ univ.filter (fun p => v p = m), c p) ≠ 0) := by
  classical
  dsimp only
  rw [Matrix.det_apply]
  simp only [Matrix.of_apply, prod_mono, Units.smul_def, smul_monomial, zsmul_eq_mul]
  exact count_monomial_sum _ _ _

end DiscriminantCount
namespace DiscBridge
open OMA.S_mo_512386 Finset

theorem coeff_generic (n k : ℕ) :
    (genericPolynomial n).coeff k = if k ≤ n then MvPolynomial.X (n-k) else 0 := by
  classical
  simp only [genericPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split_ifs with hk
  · rw [Finset.sum_eq_single_of_mem (n-k) (Finset.mem_range.mpr (by omega))]
    · simp [show n-(n-k)=k by omega]
    · intro i hi he
      have := Finset.mem_range.mp hi
      exact if_neg (by omega)
  · apply Finset.sum_eq_zero
    intro i _
    exact if_neg (by omega)

theorem degree_generic (n : ℕ) : (genericPolynomial n).natDegree = n := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_generic, if_neg (by omega)]
  · apply Polynomial.le_natDegree_of_ne_zero
    simp [coeff_generic]

def blockPerm (n : ℕ) : Equiv.Perm (Index n) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)).trans finSumFinEquiv

theorem block_left (n : ℕ) (r : Fin (n-1)) :
    blockPerm n (Fin.castAdd n r) = Fin.castAdd n r.rev := by simp [blockPerm]

theorem block_right (n : ℕ) (r : Fin n) :
    blockPerm n (Fin.natAdd (n-1) r) = Fin.natAdd (n-1) r.rev := by simp [blockPerm]

private noncomputable def expo (n : ℕ) (r c : Index n) : ℕ →₀ ℕ :=
  if c.val = 0 then 0 else Finsupp.single (c.val - rowShift n r) 1

private noncomputable def simplified (n : ℕ) : Matrix (Index n) (Index n) Coefficients :=
  Matrix.of fun c r => MvPolynomial.monomial (expo n r c) (entryWeight n r c)

theorem simplified_count (n : ℕ) : (simplified n).det.support.card = countFormula n := by
  classical
  unfold simplified countFormula
  rw [DiscriminantCount.determinant_support]
  rfl


private noncomputable def naturalMat (n : ℕ) (f : Polynomial Coefficients) :
    Matrix (Index n) (Index n) Coefficients :=
  if hn : n = 0 then 0
  else (f.derivative.sylvester f (n-1) n).updateRow ⟨2*n-2, by omega⟩
    (fun j => if j.val = n-2 then 1 else if j.val = 2*n-2 then n else 0)

theorem original_count (n : ℕ) :
    monomialCount n = (naturalMat n (genericPolynomial n)).det.support.card := by
  have h (f : Polynomial Coefficients) : f.sylvesterDeriv = naturalMat f.natDegree f := rfl
  rw [monomialCount, h, degree_generic]

private theorem left_entry (n : ℕ) (hn : 0 < n) (c : Index n) (r : Fin (n-1)) :
    naturalMat n (genericPolynomial n) c.rev (Fin.castAdd n r.rev) =
      simplified n c (Fin.castAdd n r) := by
  have hr := r.isLt
  have hc := c.isLt
  simp only [naturalMat, dif_neg (Nat.ne_of_gt hn), Matrix.updateRow_apply,
    Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc, coeff_generic,
    simplified, expo, entryWeight, rowShift, Fin.val_castAdd, if_pos hr, Fin.val_rev,
    Fin.ext_iff]
  split_ifs <;> try omega
  all_goals simp only [MvPolynomial.monomial_zero, ← MvPolynomial.C_mul_X_eq_monomial,
    ← MvPolynomial.C_apply, map_one, one_mul]
  congr 1
  omega
private theorem right_entry (n : ℕ) (hn : 0 < n) (c : Index n) (r : Fin n) :
    naturalMat n (genericPolynomial n) c.rev (Fin.natAdd (n-1) r.rev) =
      simplified n c (Fin.natAdd (n-1) r) := by
  have hr := r.isLt
  have hc := c.isLt
  simp only [naturalMat, dif_neg (Nat.ne_of_gt hn), Matrix.updateRow_apply,
    Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc,
    Polynomial.coeff_derivative, coeff_generic, simplified, expo, entryWeight, rowShift,
    Fin.val_natAdd, Nat.not_lt_of_ge (Nat.le_add_right _ _), if_false, Nat.add_sub_cancel_left,
    Fin.val_rev, Fin.ext_iff]
  split_ifs <;> try omega
  all_goals simp only [MvPolynomial.monomial_zero, ← MvPolynomial.C_mul_X_eq_monomial,
    ← MvPolynomial.C_apply, map_one, one_mul, map_natCast, Int.cast_natCast]
  all_goals first
    | rfl
    | solve | congr 1 <;> omega
    | rw [show n - (c.val - r.val) = 1 by omega]; norm_num
    | rw [show n - (c.val - r.val) = 0 by omega]; simp
    | rw [mul_comm]; congr 1
      · rw [← Nat.cast_succ]; congr 1; omega
      · congr 1; omega

private theorem perm_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι Coefficients) (p q : Equiv.Perm ι) :
    (A.submatrix p q).det.support = A.det.support := by
  have h : A.submatrix p q = (A.submatrix id q).submatrix p id := rfl
  rw [h, Matrix.det_permute, Matrix.det_permute']
  rcases Int.isUnit_eq_one_or (Equiv.Perm.sign p).isUnit with hp | hp <;>
    rcases Int.isUnit_eq_one_or (Equiv.Perm.sign q).isUnit with hq | hq <;>
    simp [hp, hq]

theorem formula_all (n : ℕ) (hn : 0 < n) : monomialCount n = countFormula n := by
  have h : (naturalMat n (genericPolynomial n)).submatrix Fin.revPerm (blockPerm n) =
      simplified n := by
    apply Matrix.ext
    intro c r
    induction r using Fin.addCases with
    | left r => simpa only [Matrix.submatrix_apply, block_left, Fin.revPerm_apply] using
                  left_entry n hn c r
    | right r => simpa only [Matrix.submatrix_apply, block_right, Fin.revPerm_apply] using
                   right_entry n hn c r
  rw [original_count, ← simplified_count, ← h, perm_support]
end DiscBridge

namespace DiscriminantCertificate

abbrev Term := Nat × Int
abbrev Sparse := List Term

def addHead (a : Term) (rest : Sparse → Sparse) : Sparse → Sparse
  | [] => a :: rest []
  | b :: bs =>
    if a.1 < b.1 then a :: rest (b :: bs)
    else if b.1 < a.1 then b :: addHead a rest bs
    else if a.2 + b.2 = 0 then rest bs
    else (a.1, a.2 + b.2) :: rest bs

def plus : Sparse → Sparse → Sparse
  | [], ys => ys
  | a :: xs, ys => addHead a (plus xs) ys

def scale (key : Nat) (weight : Int) (xs : Sparse) : Sparse :=
  xs.map fun t => (key * t.1, weight * t.2)

noncomputable def termValue (t : Term) : MvPolynomial Nat Int :=
  MvPolynomial.monomial t.1.factorization t.2

noncomputable def value (xs : Sparse) : MvPolynomial Nat Int :=
  (xs.map termValue).sum

theorem value_nil : value [] = 0 := rfl

theorem value_cons (t : Term) (ts : Sparse) :
    value (t :: ts) = termValue t + value ts := by simp [value]

theorem value_addHead (a : Term) (xs : Sparse) (rest : Sparse → Sparse)
    (hr : ∀ ys, value (rest ys) = value xs + value ys) (ys : Sparse) :
    value (addHead a rest ys) = termValue a + (value xs + value ys) := by
  induction ys with
  | nil => simp [addHead, value_cons, hr, value_nil]
  | cons b bs ih =>
    by_cases hlt : a.1 < b.1
    · simp [addHead, hlt, value_cons, hr]
    by_cases hgt : b.1 < a.1
    · simp [addHead, hlt, hgt, value_cons, ih, add_left_comm]
    have heq : b.1 = a.1 := Nat.le_antisymm (Nat.le_of_not_gt hlt) (Nat.le_of_not_gt hgt)
    have hsum : termValue a + termValue b =
        termValue (a.1, a.2 + b.2) := by
      simp [termValue, heq]
    by_cases hz : a.2 + b.2 = 0
    · have hcancel : termValue a + termValue b = 0 := by
        rw [hsum]; simp [termValue, hz]
      simp only [addHead, hlt, hgt, hz, ↓reduceIte, hr, value_cons]
      rw [show termValue a + (value xs + (termValue b + value bs)) =
          (termValue a + termValue b) + (value xs + value bs) by ac_rfl, hcancel, zero_add]
    · simp only [addHead, hlt, hgt, hz, ↓reduceIte, hr, value_cons]
      rw [← hsum]
      ac_rfl

theorem value_plus (xs ys : Sparse) : value (plus xs ys) = value xs + value ys := by
  induction xs generalizing ys with
  | nil => simp [plus, value_nil]
  | cons t ts ih => rw [plus, value_addHead t ts (plus ts) ih, value_cons, add_assoc]

theorem value_scale (key : Nat) (weight : Int) (xs : Sparse)
    (hk : key ≠ 0) (hn : ∀ t ∈ xs, t.1 ≠ 0) :
    value (scale key weight xs) = termValue (key, weight) * value xs := by
  induction xs with
  | nil => simp [scale, value]
  | cons t ts ih =>
    change value ((key * t.1, weight * t.2) :: scale key weight ts) = _
    rw [value_cons, value_cons, mul_add, ih (fun v hv => hn v (List.mem_cons_of_mem _ hv))]
    simp [termValue, MvPolynomial.monomial_mul,
      Nat.factorization_mul hk (hn t List.mem_cons_self)]


theorem support_of_terms (xs : Sparse)
    (hd : (xs.map (fun t => t.1.factorization)).Nodup)
    (hn : ∀ t ∈ xs, t.2 ≠ 0) :
    (value xs).support = (xs.map (fun t => t.1.factorization)).toFinset := by
  classical
  induction xs with
  | nil => simp [value]
  | cons t ts ih =>
    simp only [List.map_cons, List.nodup_cons] at hd
    have ht := ih hd.2 (fun u hu => hn u (List.mem_cons_of_mem _ hu))
    have hkey : t.1.factorization ∉ (value ts).support := by simpa [ht] using hd.1
    have hcoeff := MvPolynomial.notMem_support_iff.mp hkey
    rw [value_cons]
    ext d
    by_cases he : d = t.1.factorization
    · subst d
      simp [MvPolynomial.mem_support_iff, termValue, MvPolynomial.coeff_monomial,
        hcoeff, hn t List.mem_cons_self]
    · have hc : MvPolynomial.coeff d (termValue t) = 0 := by
        simp [termValue, MvPolynomial.coeff_monomial, Ne.symm he]
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, hc, zero_add,
        ← MvPolynomial.mem_support_iff, ht]
      simp [he]


theorem support_card (xs : Sparse)
    (hd : (xs.map Prod.fst).Nodup)
    (hp : ∀ t ∈ xs, t.1 ≠ 0)
    (hn : ∀ t ∈ xs, t.2 ≠ 0) :
    (value xs).support.card = xs.length := by
  have hfact : (xs.map (fun t => t.1.factorization)).Nodup := by
    change (xs.map (Nat.factorization ∘ Prod.fst)).Nodup
    rw [← List.map_map]
    apply hd.map_on
    intro a ha b hb hab
    have hpos : ∀ k ∈ xs.map Prod.fst, k ≠ 0 := by
      intro k hk
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
      exact hp t ht
    exact Nat.eq_of_factorization_eq' (hpos a ha) (hpos b hb) hab
  rw [support_of_terms xs hfact hn, List.toFinset_card_of_nodup hfact, List.length_map]

def validAfter (prev : Nat) : Sparse → Bool
  | [] => true
  | t :: ts => decide (prev < t.1) && decide (t.2 ≠ 0) && validAfter t.1 ts

theorem validAfter_spec (prev : Nat) (xs : Sparse) (h : validAfter prev xs = true) :
    (∀ t ∈ xs, prev < t.1 ∧ t.2 ≠ 0) ∧ (xs.map Prod.fst).Nodup := by
  induction xs generalizing prev with
  | nil => simp
  | cons t ts ih =>
    simp only [validAfter, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlt, hn⟩, htail⟩ := h
    obtain ⟨hb, hd⟩ := ih t.1 htail
    constructor
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hlt, hn⟩
      exact ⟨Nat.lt_trans hlt (hb u hu).1, (hb u hu).2⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hd⟩
      intro hm
      obtain ⟨u, hu, he⟩ := List.mem_map.mp hm
      exact (Nat.ne_of_lt (hb u hu).1) he.symm

theorem support_card_of_valid (xs : Sparse) (h : validAfter 0 xs = true) :
    (value xs).support.card = xs.length := by
  obtain ⟨hs, hd⟩ := validAfter_spec 0 xs h
  exact support_card xs hd (fun t ht => Nat.ne_of_gt (hs t ht).1) (fun t ht => (hs t ht).2)

def safeScale (key : Nat) (weight : Int) (xs : Sparse) : Sparse :=
  xs.map fun t => (max 1 key * max 1 t.1, weight * t.2)

theorem factorization_posKey (k : Nat) : (max 1 k).factorization = k.factorization := by
  cases k with
  | zero => simp
  | succ k => rw [max_eq_right (by omega)]

theorem value_safeScale (key : Nat) (weight : Int) (xs : Sparse) :
    value (safeScale key weight xs) = termValue (key, weight) * value xs := by
  induction xs with
  | nil => simp [safeScale, value]
  | cons t ts ih =>
    change value ((max 1 key * max 1 t.1, weight * t.2) :: safeScale key weight ts) = _
    rw [value_cons, value_cons, mul_add, ih]
    simp [termValue, MvPolynomial.monomial_mul,
      Nat.factorization_mul (by omega : max 1 key ≠ 0) (by omega : max 1 t.1 ≠ 0),
      factorization_posKey]

def sumTerms (xs : List Sparse) : Sparse := xs.foldr plus []

theorem value_sumTerms (xs : List Sparse) : value (sumTerms xs) = (xs.map value).sum := by
  induction xs with
  | nil => rfl
  | cons t ts ih => simpa [sumTerms, value_plus, List.foldr] using congrArg (value t + ·) ih

def signedTerm (t : Term) (sign : Int) (child : Unit → Sparse) : Sparse :=
  if t.2 = 0 then [] else safeScale t.1 (sign * t.2) (child ())

theorem value_signedTerm (t : Term) (sign : Int) (child : Unit → Sparse) :
    value (signedTerm t sign child) =
      MvPolynomial.C sign * termValue t * value (child ()) := by
  by_cases hz : t.2 = 0
  · simp [signedTerm, hz, termValue, value_nil]
  · simp only [signedTerm, hz, ↓reduceIte, value_safeScale, termValue, MvPolynomial.C_mul_monomial]

def laplace (entry : Nat → Nat → Term) : (k : Nat) → (Fin k → Nat) → Sparse
  | 0, _ => [(1, 1)]
  | k+1, rows =>
    sumTerms (List.ofFn fun i : Fin (k+1) =>
      signedTerm (entry (rows i) k) ((-1 : Int) ^ (i.val + k))
        (fun _ => laplace entry k (rows ∘ i.succAbove)))

theorem laplace_sound (entry : Nat → Nat → Term) (k : Nat) (rows : Fin k → Nat) :
    value (laplace entry k rows) =
      Matrix.det (Matrix.of fun (i j : Fin k) => termValue (entry (rows i) j.val)) := by
  induction k with
  | zero => simp [laplace, value, termValue, ← MvPolynomial.C_apply]
  | succ k ih =>
    rw [laplace, value_sumTerms, List.map_ofFn, Fin.sum_ofFn,
      Matrix.det_succ_column _ (Fin.last k)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Function.comp_apply, value_signedTerm, ih]
    simp [Matrix.submatrix]
 abbrev Rows := List Nat

def listLaplace (entry : Nat → Nat → Term) : Nat → Rows → Sparse
  | 0 => fun _ => [(1, 1)]
  | k+1 => fun rows =>
      sumTerms (List.ofFn fun i : Fin (k+1) =>
        signedTerm (entry (rows[i.val]?.getD 0) k) ((-1 : Int) ^ (i.val + k))
          (fun _ => listLaplace entry k (rows.eraseIdx i.val)))

theorem erase_ofFn {k : Nat} (rows : Fin (k+1) → Nat) (i : Fin (k+1)) :
    (List.ofFn rows).eraseIdx i.val = List.ofFn (rows ∘ i.succAbove) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, i.isLt]
  · intro j h₁ h₂
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn, Function.comp_apply]
    split
    · rename_i h
      congr 1
      symm
      exact Fin.succAbove_of_castSucc_lt i _ (by exact h)
    · rename_i h
      congr 1
      symm
      exact Fin.succAbove_of_le_castSucc i _ (by exact Nat.le_of_not_gt h)

theorem listLaplace_eq (entry : Nat → Nat → Term)
    (k : Nat) (rows : Fin k → Nat) :
    listLaplace entry k (List.ofFn rows) = laplace entry k rows := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [listLaplace, laplace]
    apply congrArg sumTerms
    apply congrArg List.ofFn
    funext i
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some,
      erase_ofFn, ih]

def primeKey (i : Nat) : Nat := [2,3,5,7,11,13,17,19][i]?.getD 1

def sylEntry (n row col : Nat) : Term :=
  let shift := if row < n-1 then row else row-(n-1)
  let i := col-shift
  let weight : Nat :=
    if col < shift then 0 else if row < n-1 then (if i ≤ n then 1 else 0) else n-i
  (if col = 0 then 1 else primeKey i, weight)

def numericMinor (n : Nat) : Sparse :=
  let size := n-1+n
  listLaplace (sylEntry n) size (List.ofFn fun i : Fin size => i.val)

open OMA.S_mo_512386

def renameIndex : Equiv.Perm Nat :=
  (Equiv.swap 7 19).trans ((Equiv.swap 6 17).trans ((Equiv.swap 5 13).trans
    ((Equiv.swap 4 11).trans ((Equiv.swap 3 7).trans ((Equiv.swap 2 5).trans
      ((Equiv.swap 1 3).trans (Equiv.swap 0 2)))))))

theorem primeKey_spec (i : Nat) (h : i ≤ 7) :
    (primeKey i).factorization = Finsupp.single (renameIndex i) 1 := by
  have hprime : (primeKey i).Prime := by interval_cases i <;> decide
  rw [hprime.factorization]
  have he : primeKey i = renameIndex i := by interval_cases i <;> decide
  rw [he]

theorem entry_weight (n : Nat) (r c : Index n) :
    (sylEntry n r.val c.val).2 = entryWeight n r c := by
  unfold sylEntry entryWeight rowShift
  dsimp only
  split_ifs <;> simp_all

theorem column_key (n : Nat) (r c : Index n) (hn : n ≤ 7) :
    termValue (sylEntry n r.val c.val) =
      MvPolynomial.rename renameIndex (DiscBridge.simplified n c r) := by
  change MvPolynomial.monomial _ _ =
    MvPolynomial.rename renameIndex (MvPolynomial.monomial (DiscBridge.expo n r c) _)
  rw [entry_weight, MvPolynomial.rename_monomial]
  by_cases hz : c.val = 0
  · simp [sylEntry, DiscBridge.expo, hz]
  by_cases hi : c.val - rowShift n r ≤ 7
  · have hk := primeKey_spec (c.val - rowShift n r) hi
    simpa only [sylEntry, DiscBridge.expo, hz, ↓reduceIte, Finsupp.mapDomain_single,
      rowShift] using congrArg (fun e => MvPolynomial.monomial e (entryWeight n r c)) hk
  · have hw : entryWeight n r c = 0 := by
      unfold entryWeight
      split_ifs <;> simp_all <;> omega
    simp [hw]

theorem root_numeric_eq (n : Nat) (hpos : 0 < n) (hn : n ≤ 7) :
    (value (numericMinor n)).support.card = monomialCount n := by
  rw [numericMinor, listLaplace_eq, laplace_sound]
  have hm : (Matrix.of fun (i j : Index n) => termValue (sylEntry n i.val j.val)) =
      (MvPolynomial.rename (R := Int) renameIndex).mapMatrix (DiscBridge.simplified n).transpose := by
    ext i j : 1
    exact column_key n i j hn
  rw [hm, ← AlgHom.map_det, Matrix.det_transpose,
      MvPolynomial.support_rename_of_injective renameIndex.injective,
      Finset.card_image_of_injective _ (Finsupp.mapDomain_injective renameIndex.injective),
      DiscBridge.simplified_count, ← DiscBridge.formula_all n hpos]

structure MinorNode (entry : Nat → Nat → Term) (k : Nat) where
  rows : Rows
  terms : Sparse
  correct : terms = listLaplace entry k rows

def firstNode (entry : Nat → Nat → Term) : MinorNode entry 0 :=
  ⟨[], [(1,1)], rfl⟩

def readNode {entry : Nat → Nat → Term} {k : Nat}
    (rows : Rows) (o : Option (MinorNode entry k)) : Sparse :=
  match o with
  | some node =>
    if node.rows = rows then node.terms else listLaplace entry k rows
  | none => listLaplace entry k rows

theorem readNode_correct {entry : Nat → Nat → Term} {k : Nat}
    (rows : Rows) (o : Option (MinorNode entry k)) :
    readNode rows o = listLaplace entry k rows := by
  cases o with
  | none => rfl
  | some node =>
    by_cases h : node.rows = rows
    · simpa only [readNode, h, ↓reduceIte] using node.correct
    · simp [readNode, h]

def nextNode {entry : Nat → Nat → Term} {k : Nat}
    (rows : Rows) (children : Array (MinorNode entry k)) : MinorNode entry (k+1) :=
  let terms := sumTerms (List.ofFn fun i : Fin (k+1) =>
    signedTerm (entry (rows[i.val]?.getD 0) k) ((-1 : Int) ^ (i.val + k))
      (fun _ => readNode (rows.eraseIdx i.val) children[i.val]?))
  ⟨rows, terms, by
    rw [listLaplace]
    simp only [terms, readNode_correct]⟩

theorem finalNode {n : Nat} (node : MinorNode (sylEntry n) (n-1+n))
    (h : node.rows = (List.ofFn fun i : Index n => i.val)) :
    node.terms = numericMinor n := by
  rw [node.correct, h, numericMinor]

def sealNode {entry : Nat → Nat → Term} {k : Nat} (node : MinorNode entry k)
    (terms : Sparse) (h : terms = node.terms) : MinorNode entry k :=
  ⟨node.rows, terms, h.trans node.correct⟩

namespace N1
def a0 := firstNode (sylEntry 1)
def a1 := nextNode [0] #[a0]
def root := a1
end N1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked1 : validAfter 0 N1.root.terms = true ∧ N1.root.terms.length = 1 := by decide +kernel
theorem degree1 : monomialCount 1 = 1 := by
  have hroot : N1.root.terms = numericMinor 1 := finalNode N1.root (by decide)
  rw [← root_numeric_eq 1 (by decide) (by decide), ← hroot, support_card_of_valid _ checked1.1, checked1.2]
namespace N2
def a0 := firstNode (sylEntry 2)
def a1 := nextNode [0] #[a0]
def a2 := nextNode [1] #[a0]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode (entry := sylEntry 2) (k := 0) [2] #[]
def a6 := nextNode [1,2] #[a4,a2]
def a7 := nextNode [0,1,2] #[a6,a6,a3]
def root := a7
end N2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked2 : validAfter 0 N2.root.terms = true ∧ N2.root.terms.length = 2 := by decide +kernel
theorem degree2 : monomialCount 2 = 2 := by
  have hroot : N2.root.terms = numericMinor 2 := finalNode N2.root (by decide)
  rw [← root_numeric_eq 2 (by decide) (by decide), ← hroot, support_card_of_valid _ checked2.1, checked2.2]
namespace N3
def a0 := firstNode (sylEntry 3)
def a1 := nextNode [0] #[a0]
def a2 := nextNode (entry := sylEntry 3) (k := 0) [1] #[]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode [2] #[a0]
def a5 := nextNode [0,2] #[a4,a1]
def a6 := nextNode [1,2] #[a4,a2]
def a7 := nextNode [0,1,2] #[a6,a5,a3]
def a8 := nextNode (entry := sylEntry 3) (k := 0) [3] #[]
def a9 := nextNode [0,3] #[a8,a1]
def a10 := nextNode [1,3] #[a8,a2]
def a12 := nextNode [2,3] #[a8,a4]
def a13 := nextNode [0,2,3] #[a12,a9,a5]
def a14 := nextNode [1,2,3] #[a12,a10,a6]
def a15 := nextNode [0,1,2,3] #[a14,a13,a14,a7]
def a16 := nextNode (entry := sylEntry 3) (k := 0) [4] #[]
def a17 := nextNode [0,4] #[a16,a16]
def a20 := nextNode [2,4] #[a16,a16]
def a21 := nextNode [0,2,4] #[a20,a17,a5]
def a24 := nextNode [3,4] #[a16,a16]
def a28 := nextNode [2,3,4] #[a24,a20,a12]
def a29 := nextNode [0,2,3,4] #[a28,a28,a21,a13]
def a31 := nextNode [0,1,2,3,4] #[a29,a29,a29,a29,a15]
def root := a31
end N3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked3 : validAfter 0 N3.root.terms = true ∧ N3.root.terms.length = 5 := by decide +kernel
theorem degree3 : monomialCount 3 = 5 := by
  have hroot : N3.root.terms = numericMinor 3 := finalNode N3.root (by decide)
  rw [← root_numeric_eq 3 (by decide) (by decide), ← hroot, support_card_of_valid _ checked3.1, checked3.2]
namespace N4
def a0 := firstNode (sylEntry 4)
def a1 := nextNode [0] #[a0]
def a2 := nextNode (entry := sylEntry 4) (k := 0) [1] #[]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode (entry := sylEntry 4) (k := 0) [2] #[]
def a5 := nextNode [0,2] #[a4,a4]
def a6 := nextNode [1,2] #[a4,a4]
def a7 := nextNode [0,1,2] #[a6,a5,a3]
def a8 := nextNode [3] #[a0]
def a9 := nextNode [0,3] #[a8,a1]
def a10 := nextNode [1,3] #[a8,a2]
def a11 := nextNode [0,1,3] #[a10,a9,a3]
def a12 := nextNode [2,3] #[a4,a4]
def a13 := nextNode [0,2,3] #[a12,a9,a5]
def a14 := nextNode [1,2,3] #[a12,a10,a6]
def a15 := nextNode [0,1,2,3] #[a14,a13,a11,a7]
def a16 := nextNode (entry := sylEntry 4) (k := 0) [4] #[]
def a17 := nextNode [0,4] #[a16,a1]
def a18 := nextNode [1,4] #[a16,a2]
def a19 := nextNode [0,1,4] #[a18,a17,a3]
def a20 := nextNode [2,4] #[a4,a4]
def a21 := nextNode [0,2,4] #[a20,a17,a5]
def a22 := nextNode [1,2,4] #[a20,a18,a6]
def a24 := nextNode [3,4] #[a16,a8]
def a25 := nextNode [0,3,4] #[a24,a17,a9]
def a26 := nextNode [1,3,4] #[a24,a18,a10]
def a27 := nextNode [0,1,3,4] #[a26,a25,a19,a11]
def a28 := nextNode [2,3,4] #[a24,a20,a12]
def a29 := nextNode [0,2,3,4] #[a28,a25,a21,a13]
def a30 := nextNode [1,2,3,4] #[a28,a26,a22,a14]
def a31 := nextNode [0,1,2,3,4] #[a30,a29,a27,a30,a15]
def a32 := nextNode (entry := sylEntry 4) (k := 0) [5] #[]
def a33 := nextNode [0,5] #[a32,a32]
def a34 := nextNode [1,5] #[a32,a32]
def a35 := nextNode [0,1,5] #[a34,a33,a3]
def a36 := nextNode (entry := sylEntry 4) (k := 1) [2,5] #[]
def a37 := nextNode [0,2,5] #[a36,a33,a5]
def a40 := nextNode [3,5] #[a32,a32]
def a41 := nextNode [0,3,5] #[a40,a33,a9]
def a42 := nextNode [1,3,5] #[a40,a34,a10]
def a43 := nextNode [0,1,3,5] #[a42,a41,a35,a11]
def a44 := nextNode [2,3,5] #[a40,a36,a12]
def a45 := nextNode [0,2,3,5] #[a44,a41,a37,a13]
def a48 := nextNode [4,5] #[a32,a32]
def a49 := nextNode [0,4,5] #[a48,a33,a17]
def a50 := nextNode [1,4,5] #[a48,a34,a18]
def a52 := nextNode [2,4,5] #[a48,a36,a20]
def a56 := nextNode [3,4,5] #[a48,a40,a24]
def a57 := nextNode [0,3,4,5] #[a56,a49,a41,a25]
def a58 := nextNode [1,3,4,5] #[a56,a50,a42,a26]
def a59 := nextNode [0,1,3,4,5] #[a58,a57,a58,a43,a27]
def a60 := nextNode [2,3,4,5] #[a56,a52,a44,a28]
def a61 := nextNode [0,2,3,4,5] #[a60,a57,a60,a45,a29]
def a63 := nextNode [0,1,2,3,4,5] #[a61,a61,a59,a61,a61,a31]
def a64 := nextNode (entry := sylEntry 4) (k := 0) [6] #[]
def a65 := nextNode [0,6] #[a64,a64]
def a66 := nextNode [1,6] #[a64,a64]
def a67 := nextNode [0,1,6] #[a66,a65,a66]
def a72 := nextNode [3,6] #[a64,a64]
def a73 := nextNode [0,3,6] #[a72,a65,a72]
def a74 := nextNode [1,3,6] #[a72,a66,a72]
def a75 := nextNode [0,1,3,6] #[a74,a73,a67,a11]
def a80 := nextNode [4,6] #[a64,a64]
def a81 := nextNode [0,4,6] #[a80,a65,a80]
def a82 := nextNode [1,4,6] #[a80,a66,a80]
def a88 := nextNode [3,4,6] #[a80,a72,a80]
def a89 := nextNode [0,3,4,6] #[a88,a81,a73,a25]
def a90 := nextNode [1,3,4,6] #[a88,a82,a74,a26]
def a91 := nextNode [0,1,3,4,6] #[a90,a89,a90,a75,a27]
def a96 := nextNode (entry := sylEntry 4) (k := 1) [5,6] #[]
def a97 := nextNode [0,5,6] #[a96,a65,a96]
def a104 := nextNode [3,5,6] #[a96,a72,a96]
def a105 := nextNode [0,3,5,6] #[a104,a97,a73,a41]
def a112 := nextNode [4,5,6] #[a96,a80,a96]
def a120 := nextNode [3,4,5,6] #[a112,a104,a88,a56]
def a121 := nextNode [0,3,4,5,6] #[a120,a120,a105,a89,a57]
def a123 := nextNode [0,1,3,4,5,6] #[a121,a121,a121,a121,a91,a59]
def a127 := nextNode [0,1,2,3,4,5,6] #[a123,a123,a123,a123,a123,a123,a63]
def root := a127
end N4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked4 : validAfter 0 N4.root.terms = true ∧ N4.root.terms.length = 16 := by decide +kernel
theorem degree4 : monomialCount 4 = 16 := by
  have hroot : N4.root.terms = numericMinor 4 := finalNode N4.root (by decide)
  rw [← root_numeric_eq 4 (by decide) (by decide), ← hroot, support_card_of_valid _ checked4.1, checked4.2]
namespace N5
def a0 := firstNode (sylEntry 5)
def a1 := nextNode [0] #[a0]
def a2 := nextNode (entry := sylEntry 5) (k := 0) [1] #[]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode (entry := sylEntry 5) (k := 0) [2] #[]
def a5 := nextNode [0,2] #[a4,a4]
def a6 := nextNode [1,2] #[a4,a4]
def a7 := nextNode [0,1,2] #[a6,a5,a3]
def a8 := nextNode (entry := sylEntry 5) (k := 0) [3] #[]
def a9 := nextNode [0,3] #[a8,a8]
def a10 := nextNode [1,3] #[a8,a8]
def a11 := nextNode [0,1,3] #[a10,a9,a10]
def a12 := nextNode (entry := sylEntry 5) (k := 1) [2,3] #[]
def a13 := nextNode [0,2,3] #[a12,a9,a12]
def a14 := nextNode [1,2,3] #[a12,a10,a12]
def a15 := nextNode [0,1,2,3] #[a14,a13,a11,a7]
def a16 := nextNode [4] #[a0]
def a17 := nextNode [0,4] #[a16,a1]
def a18 := nextNode [1,4] #[a16,a2]
def a19 := nextNode [0,1,4] #[a18,a17,a3]
def a20 := nextNode [2,4] #[a4,a4]
def a21 := nextNode [0,2,4] #[a20,a17,a5]
def a22 := nextNode [1,2,4] #[a20,a18,a6]
def a23 := nextNode [0,1,2,4] #[a22,a21,a19,a7]
def a24 := nextNode [3,4] #[a8,a8]
def a25 := nextNode [0,3,4] #[a24,a24,a9]
def a26 := nextNode [1,3,4] #[a24,a24,a10]
def a27 := nextNode [0,1,3,4] #[a26,a25,a19,a11]
def a28 := nextNode [2,3,4] #[a24,a24,a12]
def a29 := nextNode [0,2,3,4] #[a28,a25,a21,a13]
def a30 := nextNode [1,2,3,4] #[a28,a26,a22,a14]
def a31 := nextNode [0,1,2,3,4] #[a30,a29,a27,a23,a15]
def a32 := nextNode (entry := sylEntry 5) (k := 0) [5] #[]
def a33 := nextNode [0,5] #[a32,a1]
def a34 := nextNode [1,5] #[a32,a2]
def a35 := nextNode [0,1,5] #[a34,a33,a3]
def a36 := nextNode [2,5] #[a4,a4]
def a37 := nextNode [0,2,5] #[a36,a33,a5]
def a38 := nextNode [1,2,5] #[a36,a34,a6]
def a39 := nextNode [0,1,2,5] #[a38,a37,a35,a7]
def a40 := nextNode [3,5] #[a8,a8]
def a41 := nextNode [0,3,5] #[a40,a40,a9]
def a42 := nextNode [1,3,5] #[a40,a40,a10]
def a43 := nextNode [0,1,3,5] #[a42,a41,a35,a11]
def a44 := nextNode [2,3,5] #[a40,a40,a12]
def a45 := nextNode [0,2,3,5] #[a44,a41,a37,a13]
def a46 := nextNode [1,2,3,5] #[a44,a42,a38,a14]
def a48 := nextNode [4,5] #[a32,a16]
def a49 := nextNode [0,4,5] #[a48,a33,a17]
def a50 := nextNode [1,4,5] #[a48,a34,a18]
def a51 := nextNode [0,1,4,5] #[a50,a49,a35,a19]
def a52 := nextNode [2,4,5] #[a48,a36,a20]
def a53 := nextNode [0,2,4,5] #[a52,a49,a37,a21]
def a54 := nextNode [1,2,4,5] #[a52,a50,a38,a22]
def a55 := nextNode [0,1,2,4,5] #[a54,a53,a51,a39,a23]
def a56 := nextNode [3,4,5] #[a40,a40,a24]
def a57 := nextNode [0,3,4,5] #[a56,a49,a41,a25]
def a58 := nextNode [1,3,4,5] #[a56,a50,a42,a26]
def a59 := nextNode [0,1,3,4,5] #[a58,a57,a51,a43,a27]
def a60 := nextNode [2,3,4,5] #[a56,a52,a44,a28]
def a61 := nextNode [0,2,3,4,5] #[a60,a57,a53,a45,a29]
def a62 := nextNode [1,2,3,4,5] #[a60,a58,a54,a46,a30]
def a63 := nextNode [0,1,2,3,4,5] #[a62,a61,a59,a55,a62,a31]
def a64 := nextNode (entry := sylEntry 5) (k := 0) [6] #[]
def a65 := nextNode [0,6] #[a64,a64]
def a66 := nextNode [1,6] #[a64,a64]
def a67 := nextNode [0,1,6] #[a66,a65,a3]
def a68 := nextNode (entry := sylEntry 5) (k := 1) [2,6] #[]
def a69 := nextNode [0,2,6] #[a68,a65,a5]
def a70 := nextNode [1,2,6] #[a68,a66,a6]
def a71 := nextNode [0,1,2,6] #[a70,a69,a67,a7]
def a72 := nextNode (entry := sylEntry 5) (k := 1) [3,6] #[]
def a73 := nextNode [0,3,6] #[a72,a72,a9]
def a74 := nextNode [1,3,6] #[a72,a72,a10]
def a75 := nextNode [0,1,3,6] #[a74,a73,a67,a11]
def a76 := nextNode [2,3,6] #[a72,a72,a12]
def a77 := nextNode [0,2,3,6] #[a76,a73,a69,a13]
def a80 := nextNode [4,6] #[a64,a64]
def a81 := nextNode [0,4,6] #[a80,a65,a17]
def a82 := nextNode [1,4,6] #[a80,a66,a18]
def a83 := nextNode [0,1,4,6] #[a82,a81,a67,a19]
def a84 := nextNode [2,4,6] #[a80,a68,a20]
def a85 := nextNode [0,2,4,6] #[a84,a81,a69,a21]
def a86 := nextNode [1,2,4,6] #[a84,a82,a70,a22]
def a87 := nextNode [0,1,2,4,6] #[a86,a85,a83,a71,a23]
def a88 := nextNode [3,4,6] #[a72,a72,a24]
def a89 := nextNode [0,3,4,6] #[a88,a81,a73,a25]
def a90 := nextNode [1,3,4,6] #[a88,a82,a74,a26]
def a91 := nextNode [0,1,3,4,6] #[a90,a89,a83,a75,a27]
def a92 := nextNode [2,3,4,6] #[a88,a84,a76,a28]
def a93 := nextNode [0,2,3,4,6] #[a92,a89,a85,a77,a29]
def a96 := nextNode [5,6] #[a64,a64]
def a97 := nextNode [0,5,6] #[a96,a65,a33]
def a98 := nextNode [1,5,6] #[a96,a66,a34]
def a99 := nextNode [0,1,5,6] #[a98,a97,a67,a35]
def a100 := nextNode [2,5,6] #[a96,a68,a36]
def a101 := nextNode [0,2,5,6] #[a100,a97,a69,a37]
def a102 := nextNode [1,2,5,6] #[a100,a98,a70,a38]
def a104 := nextNode [3,5,6] #[a72,a72,a40]
def a105 := nextNode [0,3,5,6] #[a104,a97,a73,a41]
def a106 := nextNode [1,3,5,6] #[a104,a98,a74,a42]
def a108 := nextNode [2,3,5,6] #[a104,a100,a76,a44]
def a112 := nextNode [4,5,6] #[a96,a80,a48]
def a113 := nextNode [0,4,5,6] #[a112,a97,a81,a49]
def a114 := nextNode [1,4,5,6] #[a112,a98,a82,a50]
def a115 := nextNode [0,1,4,5,6] #[a114,a113,a99,a83,a51]
def a116 := nextNode [2,4,5,6] #[a112,a100,a84,a52]
def a117 := nextNode [0,2,4,5,6] #[a116,a113,a101,a85,a53]
def a118 := nextNode [1,2,4,5,6] #[a116,a114,a102,a86,a54]
def a119 := nextNode [0,1,2,4,5,6] #[a118,a117,a115,a118,a87,a55]
def a120 := nextNode [3,4,5,6] #[a112,a104,a88,a56]
def a121 := nextNode [0,3,4,5,6] #[a120,a113,a105,a89,a57]
def a122 := nextNode [1,3,4,5,6] #[a120,a114,a106,a90,a58]
def a123 := nextNode [0,1,3,4,5,6] #[a122,a121,a115,a122,a91,a59]
def a124 := nextNode [2,3,4,5,6] #[a120,a116,a108,a92,a60]
def a125 := nextNode [0,2,3,4,5,6] #[a124,a121,a117,a124,a93,a61]
def a127 := nextNode [0,1,2,3,4,5,6] #[a125,a125,a123,a119,a125,a125,a63]
def a128 := nextNode (entry := sylEntry 5) (k := 0) [7] #[]
def a129 := nextNode [0,7] #[a128,a128]
def a130 := nextNode [1,7] #[a128,a128]
def a131 := nextNode [0,1,7] #[a130,a129,a130]
def a132 := nextNode (entry := sylEntry 5) (k := 1) [2,7] #[]
def a133 := nextNode [0,2,7] #[a132,a129,a132]
def a134 := nextNode [1,2,7] #[a132,a130,a132]
def a135 := nextNode [0,1,2,7] #[a134,a133,a131,a7]
def a136 := nextNode (entry := sylEntry 5) (k := 1) [3,7] #[]
def a137 := nextNode [0,3,7] #[a136,a136,a136]
def a138 := nextNode [1,3,7] #[a136,a136,a136]
def a139 := nextNode [0,1,3,7] #[a138,a137,a131,a11]
def a144 := nextNode [4,7] #[a128,a128]
def a145 := nextNode [0,4,7] #[a144,a129,a144]
def a146 := nextNode [1,4,7] #[a144,a130,a144]
def a147 := nextNode [0,1,4,7] #[a146,a145,a131,a19]
def a148 := nextNode [2,4,7] #[a144,a132,a144]
def a149 := nextNode [0,2,4,7] #[a148,a145,a133,a21]
def a150 := nextNode [1,2,4,7] #[a148,a146,a134,a22]
def a151 := nextNode [0,1,2,4,7] #[a150,a149,a147,a135,a23]
def a152 := nextNode [3,4,7] #[a136,a136,a136]
def a153 := nextNode [0,3,4,7] #[a152,a145,a137,a25]
def a154 := nextNode [1,3,4,7] #[a152,a146,a138,a26]
def a155 := nextNode [0,1,3,4,7] #[a154,a153,a147,a139,a27]
def a160 := nextNode [5,7] #[a128,a128]
def a161 := nextNode [0,5,7] #[a160,a129,a160]
def a162 := nextNode [1,5,7] #[a160,a130,a160]
def a163 := nextNode [0,1,5,7] #[a162,a161,a131,a35]
def a164 := nextNode [2,5,7] #[a160,a132,a160]
def a165 := nextNode [0,2,5,7] #[a164,a161,a133,a37]
def a166 := nextNode [1,2,5,7] #[a164,a162,a134,a38]
def a168 := nextNode [3,5,7] #[a136,a136,a136]
def a169 := nextNode [0,3,5,7] #[a168,a161,a137,a41]
def a170 := nextNode [1,3,5,7] #[a168,a162,a138,a42]
def a176 := nextNode [4,5,7] #[a160,a144,a160]
def a177 := nextNode [0,4,5,7] #[a176,a161,a145,a49]
def a178 := nextNode [1,4,5,7] #[a176,a162,a146,a50]
def a179 := nextNode [0,1,4,5,7] #[a178,a177,a163,a147,a51]
def a180 := nextNode [2,4,5,7] #[a176,a164,a148,a52]
def a181 := nextNode [0,2,4,5,7] #[a180,a177,a165,a149,a53]
def a182 := nextNode [1,2,4,5,7] #[a180,a178,a166,a150,a54]
def a183 := nextNode [0,1,2,4,5,7] #[a182,a181,a179,a182,a151,a55]
def a184 := nextNode [3,4,5,7] #[a176,a168,a152,a56]
def a185 := nextNode [0,3,4,5,7] #[a184,a177,a169,a153,a57]
def a186 := nextNode [1,3,4,5,7] #[a184,a178,a170,a154,a58]
def a187 := nextNode [0,1,3,4,5,7] #[a186,a185,a179,a186,a155,a59]
def a192 := nextNode (entry := sylEntry 5) (k := 1) [6,7] #[]
def a193 := nextNode [0,6,7] #[a192,a129,a192]
def a194 := nextNode [1,6,7] #[a192,a130,a192]
def a195 := nextNode [0,1,6,7] #[a194,a193,a131,a67]
def a196 := nextNode [2,6,7] #[a192,a132,a192]
def a197 := nextNode [0,2,6,7] #[a196,a193,a133,a69]
def a200 := nextNode [3,6,7] #[a136,a136,a136]
def a201 := nextNode [0,3,6,7] #[a200,a193,a137,a73]
def a208 := nextNode [4,6,7] #[a192,a144,a192]
def a209 := nextNode [0,4,6,7] #[a208,a193,a145,a81]
def a210 := nextNode [1,4,6,7] #[a208,a194,a146,a82]
def a211 := nextNode [0,1,4,6,7] #[a210,a209,a195,a147,a83]
def a212 := nextNode [2,4,6,7] #[a208,a196,a148,a84]
def a213 := nextNode [0,2,4,6,7] #[a212,a209,a197,a149,a85]
def a216 := nextNode [3,4,6,7] #[a208,a200,a152,a88]
def a217 := nextNode [0,3,4,6,7] #[a216,a209,a201,a153,a89]
def a224 := nextNode [5,6,7] #[a192,a160,a192]
def a225 := nextNode [0,5,6,7] #[a224,a193,a161,a97]
def a226 := nextNode [1,5,6,7] #[a224,a194,a162,a98]
def a228 := nextNode [2,5,6,7] #[a224,a196,a164,a100]
def a232 := nextNode [3,5,6,7] #[a224,a200,a168,a104]
def a240 := nextNode [4,5,6,7] #[a224,a208,a176,a112]
def a241 := nextNode [0,4,5,6,7] #[a240,a225,a209,a177,a113]
def a242 := nextNode [1,4,5,6,7] #[a240,a226,a210,a178,a114]
def a243 := nextNode [0,1,4,5,6,7] #[a242,a241,a242,a211,a179,a115]
def a244 := nextNode [2,4,5,6,7] #[a240,a228,a212,a180,a116]
def a245 := nextNode [0,2,4,5,6,7] #[a244,a241,a244,a213,a181,a117]
def a247 := nextNode [0,1,2,4,5,6,7] #[a245,a245,a243,a245,a245,a183,a119]
def a248 := nextNode [3,4,5,6,7] #[a240,a232,a216,a184,a120]
def a249 := nextNode [0,3,4,5,6,7] #[a248,a241,a248,a217,a185,a121]
def a251 := nextNode [0,1,3,4,5,6,7] #[a249,a249,a243,a249,a249,a187,a123]
def a255 := nextNode [0,1,2,3,4,5,6,7] #[a251,a251,a251,a247,a251,a251,a251,a127]
def a256 := nextNode (entry := sylEntry 5) (k := 0) [8] #[]
def a257 := nextNode [0,8] #[a256,a256]
def a258 := nextNode [1,8] #[a256,a256]
def a259 := nextNode [0,1,8] #[a258,a257,a258]
def a260 := nextNode (entry := sylEntry 5) (k := 1) [2,8] #[]
def a261 := nextNode [0,2,8] #[a260,a257,a260]
def a262 := nextNode [1,2,8] #[a260,a258,a260]
def a263 := nextNode [0,1,2,8] #[a262,a261,a259,a262]
def a272 := nextNode [4,8] #[a256,a256]
def a273 := nextNode [0,4,8] #[a272,a257,a272]
def a274 := nextNode [1,4,8] #[a272,a258,a272]
def a275 := nextNode [0,1,4,8] #[a274,a273,a259,a274]
def a276 := nextNode [2,4,8] #[a272,a260,a272]
def a277 := nextNode [0,2,4,8] #[a276,a273,a261,a276]
def a278 := nextNode [1,2,4,8] #[a276,a274,a262,a276]
def a279 := nextNode [0,1,2,4,8] #[a278,a277,a275,a263,a23]
def a288 := nextNode [5,8] #[a256,a256]
def a289 := nextNode [0,5,8] #[a288,a257,a288]
def a290 := nextNode [1,5,8] #[a288,a258,a288]
def a291 := nextNode [0,1,5,8] #[a290,a289,a259,a290]
def a292 := nextNode [2,5,8] #[a288,a260,a288]
def a293 := nextNode [0,2,5,8] #[a292,a289,a261,a292]
def a294 := nextNode [1,2,5,8] #[a292,a290,a262,a292]
def a304 := nextNode [4,5,8] #[a288,a272,a288]
def a305 := nextNode [0,4,5,8] #[a304,a289,a273,a304]
def a306 := nextNode [1,4,5,8] #[a304,a290,a274,a304]
def a307 := nextNode [0,1,4,5,8] #[a306,a305,a291,a275,a51]
def a308 := nextNode [2,4,5,8] #[a304,a292,a276,a304]
def a309 := nextNode [0,2,4,5,8] #[a308,a305,a293,a277,a53]
def a310 := nextNode [1,2,4,5,8] #[a308,a306,a294,a278,a54]
def a311 := nextNode [0,1,2,4,5,8] #[a310,a309,a307,a310,a279,a55]
def a320 := nextNode (entry := sylEntry 5) (k := 1) [6,8] #[]
def a321 := nextNode [0,6,8] #[a320,a257,a320]
def a322 := nextNode [1,6,8] #[a320,a258,a320]
def a323 := nextNode [0,1,6,8] #[a322,a321,a259,a322]
def a324 := nextNode [2,6,8] #[a320,a260,a320]
def a325 := nextNode [0,2,6,8] #[a324,a321,a261,a324]
def a336 := nextNode [4,6,8] #[a320,a272,a320]
def a337 := nextNode [0,4,6,8] #[a336,a321,a273,a336]
def a338 := nextNode [1,4,6,8] #[a336,a322,a274,a336]
def a339 := nextNode [0,1,4,6,8] #[a338,a337,a323,a275,a83]
def a340 := nextNode [2,4,6,8] #[a336,a324,a276,a336]
def a341 := nextNode [0,2,4,6,8] #[a340,a337,a325,a277,a85]
def a352 := nextNode [5,6,8] #[a320,a288,a320]
def a353 := nextNode [0,5,6,8] #[a352,a321,a289,a352]
def a354 := nextNode [1,5,6,8] #[a352,a322,a290,a352]
def a356 := nextNode [2,5,6,8] #[a352,a324,a292,a352]
def a368 := nextNode [4,5,6,8] #[a352,a336,a304,a352]
def a369 := nextNode [0,4,5,6,8] #[a368,a353,a337,a305,a113]
def a370 := nextNode [1,4,5,6,8] #[a368,a354,a338,a306,a114]
def a371 := nextNode [0,1,4,5,6,8] #[a370,a369,a370,a339,a307,a115]
def a372 := nextNode [2,4,5,6,8] #[a368,a356,a340,a308,a116]
def a373 := nextNode [0,2,4,5,6,8] #[a372,a369,a372,a341,a309,a117]
def a375 := nextNode [0,1,2,4,5,6,8] #[a373,a373,a371,a373,a373,a311,a119]
def a384 := nextNode (entry := sylEntry 5) (k := 1) [7,8] #[]
def a385 := nextNode [0,7,8] #[a384,a384,a384]
def a386 := nextNode [1,7,8] #[a384,a384,a384]
def a387 := nextNode [0,1,7,8] #[a386,a385,a259,a386]
def a400 := nextNode [4,7,8] #[a384,a384,a384]
def a401 := nextNode [0,4,7,8] #[a400,a385,a273,a400]
def a402 := nextNode [1,4,7,8] #[a400,a386,a274,a400]
def a403 := nextNode [0,1,4,7,8] #[a402,a401,a387,a275,a147]
def a416 := nextNode [5,7,8] #[a384,a384,a384]
def a417 := nextNode [0,5,7,8] #[a416,a385,a289,a416]
def a418 := nextNode [1,5,7,8] #[a416,a386,a290,a416]
def a432 := nextNode [4,5,7,8] #[a416,a400,a304,a416]
def a433 := nextNode [0,4,5,7,8] #[a432,a417,a401,a305,a177]
def a434 := nextNode [1,4,5,7,8] #[a432,a418,a402,a306,a178]
def a435 := nextNode [0,1,4,5,7,8] #[a434,a433,a434,a403,a307,a179]
def a448 := nextNode [6,7,8] #[a384,a384,a384]
def a449 := nextNode [0,6,7,8] #[a448,a385,a321,a448]
def a464 := nextNode [4,6,7,8] #[a448,a400,a336,a448]
def a465 := nextNode [0,4,6,7,8] #[a464,a449,a401,a337,a209]
def a480 := nextNode [5,6,7,8] #[a448,a416,a352,a448]
def a496 := nextNode [4,5,6,7,8] #[a480,a464,a432,a368,a240]
def a497 := nextNode [0,4,5,6,7,8] #[a496,a496,a465,a433,a369,a241]
def a499 := nextNode [0,1,4,5,6,7,8] #[a497,a497,a497,a497,a435,a371,a243]
def a503 := nextNode [0,1,2,4,5,6,7,8] #[a499,a499,a499,a499,a499,a499,a375,a247]
def a511 := nextNode [0,1,2,3,4,5,6,7,8] #[a503,a503,a503,a503,a503,a503,a503,a503,a255]
def root := a511
end N5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked5 : validAfter 0 N5.root.terms = true ∧ N5.root.terms.length = 59 := by decide +kernel
theorem degree5 : monomialCount 5 = 59 := by
  have hroot : N5.root.terms = numericMinor 5 := finalNode N5.root (by decide)
  rw [← root_numeric_eq 5 (by decide) (by decide), ← hroot, support_card_of_valid _ checked5.1, checked5.2]
namespace N6
def a0 := firstNode (sylEntry 6)
def a1 := nextNode [0] #[a0]
def a2 := nextNode (entry := sylEntry 6) (k := 0) [1] #[]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode (entry := sylEntry 6) (k := 0) [2] #[]
def a5 := nextNode [0,2] #[a4,a4]
def a6 := nextNode [1,2] #[a4,a4]
def a7 := nextNode [0,1,2] #[a6,a5,a3]
def a8 := nextNode (entry := sylEntry 6) (k := 0) [3] #[]
def a9 := nextNode [0,3] #[a8,a8]
def a10 := nextNode [1,3] #[a8,a8]
def a11 := nextNode [0,1,3] #[a10,a9,a10]
def a12 := nextNode (entry := sylEntry 6) (k := 1) [2,3] #[]
def a13 := nextNode [0,2,3] #[a12,a9,a12]
def a14 := nextNode [1,2,3] #[a12,a10,a12]
def a15 := nextNode [0,1,2,3] #[a14,a13,a11,a7]
def a16 := nextNode (entry := sylEntry 6) (k := 0) [4] #[]
def a17 := nextNode [0,4] #[a16,a16]
def a18 := nextNode [1,4] #[a16,a16]
def a19 := nextNode [0,1,4] #[a18,a17,a18]
def a20 := nextNode (entry := sylEntry 6) (k := 1) [2,4] #[]
def a21 := nextNode [0,2,4] #[a20,a17,a20]
def a22 := nextNode [1,2,4] #[a20,a18,a20]
def a23 := nextNode [0,1,2,4] #[a22,a21,a19,a22]
def a24 := nextNode (entry := sylEntry 6) (k := 1) [3,4] #[]
def a25 := nextNode [0,3,4] #[a24,a24,a24]
def a26 := nextNode [1,3,4] #[a24,a24,a24]
def a27 := nextNode [0,1,3,4] #[a26,a25,a19,a26]
def a28 := nextNode [2,3,4] #[a24,a24,a24]
def a29 := nextNode [0,2,3,4] #[a28,a25,a21,a28]
def a30 := nextNode [1,2,3,4] #[a28,a26,a22,a28]
def a31 := nextNode [0,1,2,3,4] #[a30,a29,a27,a23,a15]
def a32 := nextNode [5] #[a0]
def a33 := nextNode [0,5] #[a32,a1]
def a34 := nextNode [1,5] #[a32,a2]
def a35 := nextNode [0,1,5] #[a34,a33,a3]
def a36 := nextNode [2,5] #[a4,a4]
def a37 := nextNode [0,2,5] #[a36,a33,a5]
def a38 := nextNode [1,2,5] #[a36,a34,a6]
def a39 := nextNode [0,1,2,5] #[a38,a37,a35,a7]
def a40 := nextNode [3,5] #[a8,a8]
def a41 := nextNode [0,3,5] #[a40,a40,a9]
def a42 := nextNode [1,3,5] #[a40,a40,a10]
def a43 := nextNode [0,1,3,5] #[a42,a41,a35,a11]
def a44 := nextNode [2,3,5] #[a40,a40,a12]
def a45 := nextNode [0,2,3,5] #[a44,a41,a37,a13]
def a46 := nextNode [1,2,3,5] #[a44,a42,a38,a14]
def a47 := nextNode [0,1,2,3,5] #[a46,a45,a43,a39,a15]
def a48 := nextNode [4,5] #[a16,a16]
def a49 := nextNode [0,4,5] #[a48,a48,a17]
def a50 := nextNode [1,4,5] #[a48,a48,a18]
def a51 := nextNode [0,1,4,5] #[a50,a49,a50,a19]
def a52 := nextNode [2,4,5] #[a48,a48,a20]
def a53 := nextNode [0,2,4,5] #[a52,a49,a52,a21]
def a54 := nextNode [1,2,4,5] #[a52,a50,a52,a22]
def a55 := nextNode [0,1,2,4,5] #[a54,a53,a51,a39,a23]
def a56 := nextNode [3,4,5] #[a24,a24,a24]
def a57 := nextNode [0,3,4,5] #[a56,a49,a56,a25]
def a58 := nextNode [1,3,4,5] #[a56,a50,a56,a26]
def a59 := nextNode [0,1,3,4,5] #[a58,a57,a51,a43,a27]
def a60 := nextNode [2,3,4,5] #[a56,a52,a56,a28]
def a61 := nextNode [0,2,3,4,5] #[a60,a57,a53,a45,a29]
def a62 := nextNode [1,2,3,4,5] #[a60,a58,a54,a46,a30]
def a63 := nextNode [0,1,2,3,4,5] #[a62,a61,a59,a55,a47,a31]
def a64 := nextNode (entry := sylEntry 6) (k := 0) [6] #[]
def a65 := nextNode [0,6] #[a64,a1]
def a66 := nextNode [1,6] #[a64,a2]
def a67 := nextNode [0,1,6] #[a66,a65,a3]
def a68 := nextNode [2,6] #[a4,a4]
def a69 := nextNode [0,2,6] #[a68,a65,a5]
def a70 := nextNode [1,2,6] #[a68,a66,a6]
def a71 := nextNode [0,1,2,6] #[a70,a69,a67,a7]
def a72 := nextNode [3,6] #[a8,a8]
def a73 := nextNode [0,3,6] #[a72,a72,a9]
def a74 := nextNode [1,3,6] #[a72,a72,a10]
def a75 := nextNode [0,1,3,6] #[a74,a73,a67,a11]
def a76 := nextNode [2,3,6] #[a72,a72,a12]
def a77 := nextNode [0,2,3,6] #[a76,a73,a69,a13]
def a78 := nextNode [1,2,3,6] #[a76,a74,a70,a14]
def a79 := nextNode [0,1,2,3,6] #[a78,a77,a75,a71,a15]
def a80 := nextNode [4,6] #[a16,a16]
def a81 := nextNode [0,4,6] #[a80,a80,a17]
def a82 := nextNode [1,4,6] #[a80,a80,a18]
def a83 := nextNode [0,1,4,6] #[a82,a81,a82,a19]
def a84 := nextNode [2,4,6] #[a80,a80,a20]
def a85 := nextNode [0,2,4,6] #[a84,a81,a84,a21]
def a86 := nextNode [1,2,4,6] #[a84,a82,a84,a22]
def a87 := nextNode [0,1,2,4,6] #[a86,a85,a83,a71,a23]
def a88 := nextNode [3,4,6] #[a24,a24,a24]
def a89 := nextNode [0,3,4,6] #[a88,a81,a88,a25]
def a90 := nextNode [1,3,4,6] #[a88,a82,a88,a26]
def a91 := nextNode [0,1,3,4,6] #[a90,a89,a83,a75,a27]
def a92 := nextNode [2,3,4,6] #[a88,a84,a88,a28]
def a93 := nextNode [0,2,3,4,6] #[a92,a89,a85,a77,a29]
def a94 := nextNode [1,2,3,4,6] #[a92,a90,a86,a78,a30]
def a96 := nextNode [5,6] #[a64,a32]
def a97 := nextNode [0,5,6] #[a96,a65,a33]
def a98 := nextNode [1,5,6] #[a96,a66,a34]
def a99 := nextNode [0,1,5,6] #[a98,a97,a67,a35]
def a100 := nextNode [2,5,6] #[a96,a68,a36]
def a101 := nextNode [0,2,5,6] #[a100,a97,a69,a37]
def a102 := nextNode [1,2,5,6] #[a100,a98,a70,a38]
def a103 := nextNode [0,1,2,5,6] #[a102,a101,a99,a71,a39]
def a104 := nextNode [3,5,6] #[a72,a72,a40]
def a105 := nextNode [0,3,5,6] #[a104,a97,a73,a41]
def a106 := nextNode [1,3,5,6] #[a104,a98,a74,a42]
def a107 := nextNode [0,1,3,5,6] #[a106,a105,a99,a75,a43]
def a108 := nextNode [2,3,5,6] #[a104,a100,a76,a44]
def a109 := nextNode [0,2,3,5,6] #[a108,a105,a101,a77,a45]
def a110 := nextNode [1,2,3,5,6] #[a108,a106,a102,a78,a46]
def a111 := nextNode [0,1,2,3,5,6] #[a110,a109,a107,a103,a79,a47]
def a112 := nextNode [4,5,6] #[a80,a80,a48]
def a113 := nextNode [0,4,5,6] #[a112,a112,a81,a49]
def a114 := nextNode [1,4,5,6] #[a112,a112,a82,a50]
def a115 := nextNode [0,1,4,5,6] #[a114,a113,a99,a83,a51]
def a116 := nextNode [2,4,5,6] #[a112,a112,a84,a52]
def a117 := nextNode [0,2,4,5,6] #[a116,a113,a101,a85,a53]
def a118 := nextNode [1,2,4,5,6] #[a116,a114,a102,a86,a54]
def a119 := nextNode [0,1,2,4,5,6] #[a118,a117,a115,a103,a87,a55]
def a120 := nextNode [3,4,5,6] #[a112,a112,a88,a56]
def a121 := nextNode [0,3,4,5,6] #[a120,a113,a105,a89,a57]
def a122 := nextNode [1,3,4,5,6] #[a120,a114,a106,a90,a58]
def a123 := nextNode [0,1,3,4,5,6] #[a122,a121,a115,a107,a91,a59]
def a124 := nextNode [2,3,4,5,6] #[a120,a116,a108,a92,a60]
def a125 := nextNode [0,2,3,4,5,6] #[a124,a121,a117,a109,a93,a61]
def a126 := nextNode [1,2,3,4,5,6] #[a124,a122,a118,a110,a94,a62]
def a127 := nextNode [0,1,2,3,4,5,6] #[a126,a125,a123,a119,a111,a126,a63]
def a128 := nextNode (entry := sylEntry 6) (k := 0) [7] #[]
def a129 := nextNode [0,7] #[a128,a128]
def a130 := nextNode [1,7] #[a128,a128]
def a131 := nextNode [0,1,7] #[a130,a129,a3]
def a132 := nextNode (entry := sylEntry 6) (k := 1) [2,7] #[]
def a133 := nextNode [0,2,7] #[a132,a129,a5]
def a134 := nextNode [1,2,7] #[a132,a130,a6]
def a135 := nextNode [0,1,2,7] #[a134,a133,a131,a7]
def a136 := nextNode (entry := sylEntry 6) (k := 1) [3,7] #[]
def a137 := nextNode [0,3,7] #[a136,a136,a9]
def a138 := nextNode [1,3,7] #[a136,a136,a10]
def a139 := nextNode [0,1,3,7] #[a138,a137,a131,a11]
def a140 := nextNode [2,3,7] #[a136,a136,a12]
def a141 := nextNode [0,2,3,7] #[a140,a137,a133,a13]
def a142 := nextNode [1,2,3,7] #[a140,a138,a134,a14]
def a143 := nextNode [0,1,2,3,7] #[a142,a141,a139,a135,a15]
def a144 := nextNode (entry := sylEntry 6) (k := 1) [4,7] #[]
def a145 := nextNode [0,4,7] #[a144,a144,a17]
def a146 := nextNode [1,4,7] #[a144,a144,a18]
def a147 := nextNode [0,1,4,7] #[a146,a145,a146,a19]
def a148 := nextNode [2,4,7] #[a144,a144,a20]
def a149 := nextNode [0,2,4,7] #[a148,a145,a148,a21]
def a150 := nextNode [1,2,4,7] #[a148,a146,a148,a22]
def a151 := nextNode [0,1,2,4,7] #[a150,a149,a147,a135,a23]
def a152 := nextNode [3,4,7] #[a24,a24,a24]
def a153 := nextNode [0,3,4,7] #[a152,a145,a152,a25]
def a154 := nextNode [1,3,4,7] #[a152,a146,a152,a26]
def a155 := nextNode [0,1,3,4,7] #[a154,a153,a147,a139,a27]
def a156 := nextNode [2,3,4,7] #[a152,a148,a152,a28]
def a157 := nextNode [0,2,3,4,7] #[a156,a153,a149,a141,a29]
def a160 := nextNode [5,7] #[a128,a128]
def a161 := nextNode [0,5,7] #[a160,a129,a33]
def a162 := nextNode [1,5,7] #[a160,a130,a34]
def a163 := nextNode [0,1,5,7] #[a162,a161,a131,a35]
def a164 := nextNode [2,5,7] #[a160,a132,a36]
def a165 := nextNode [0,2,5,7] #[a164,a161,a133,a37]
def a166 := nextNode [1,2,5,7] #[a164,a162,a134,a38]
def a167 := nextNode [0,1,2,5,7] #[a166,a165,a163,a135,a39]
def a168 := nextNode [3,5,7] #[a136,a136,a40]
def a169 := nextNode [0,3,5,7] #[a168,a161,a137,a41]
def a170 := nextNode [1,3,5,7] #[a168,a162,a138,a42]
def a171 := nextNode [0,1,3,5,7] #[a170,a169,a163,a139,a43]
def a172 := nextNode [2,3,5,7] #[a168,a164,a140,a44]
def a173 := nextNode [0,2,3,5,7] #[a172,a169,a165,a141,a45]
def a174 := nextNode [1,2,3,5,7] #[a172,a170,a166,a142,a46]
def a175 := nextNode [0,1,2,3,5,7] #[a174,a173,a171,a167,a143,a47]
def a176 := nextNode [4,5,7] #[a144,a144,a48]
def a177 := nextNode [0,4,5,7] #[a176,a176,a145,a49]
def a178 := nextNode [1,4,5,7] #[a176,a176,a146,a50]
def a179 := nextNode [0,1,4,5,7] #[a178,a177,a163,a147,a51]
def a180 := nextNode [2,4,5,7] #[a176,a176,a148,a52]
def a181 := nextNode [0,2,4,5,7] #[a180,a177,a165,a149,a53]
def a182 := nextNode [1,2,4,5,7] #[a180,a178,a166,a150,a54]
def a183 := nextNode [0,1,2,4,5,7] #[a182,a181,a179,a167,a151,a55]
def a184 := nextNode [3,4,5,7] #[a176,a176,a152,a56]
def a185 := nextNode [0,3,4,5,7] #[a184,a177,a169,a153,a57]
def a186 := nextNode [1,3,4,5,7] #[a184,a178,a170,a154,a58]
def a187 := nextNode [0,1,3,4,5,7] #[a186,a185,a179,a171,a155,a59]
def a188 := nextNode [2,3,4,5,7] #[a184,a180,a172,a156,a60]
def a189 := nextNode [0,2,3,4,5,7] #[a188,a185,a181,a173,a157,a61]
def a192 := nextNode [6,7] #[a128,a128]
def a193 := nextNode [0,6,7] #[a192,a129,a65]
def a194 := nextNode [1,6,7] #[a192,a130,a66]
def a195 := nextNode [0,1,6,7] #[a194,a193,a131,a67]
def a196 := nextNode [2,6,7] #[a192,a132,a68]
def a197 := nextNode [0,2,6,7] #[a196,a193,a133,a69]
def a198 := nextNode [1,2,6,7] #[a196,a194,a134,a70]
def a199 := nextNode [0,1,2,6,7] #[a198,a197,a195,a135,a71]
def a200 := nextNode [3,6,7] #[a136,a136,a72]
def a201 := nextNode [0,3,6,7] #[a200,a193,a137,a73]
def a202 := nextNode [1,3,6,7] #[a200,a194,a138,a74]
def a203 := nextNode [0,1,3,6,7] #[a202,a201,a195,a139,a75]
def a204 := nextNode [2,3,6,7] #[a200,a196,a140,a76]
def a205 := nextNode [0,2,3,6,7] #[a204,a201,a197,a141,a77]
def a206 := nextNode [1,2,3,6,7] #[a204,a202,a198,a142,a78]
def a208 := nextNode [4,6,7] #[a144,a144,a80]
def a209 := nextNode [0,4,6,7] #[a208,a208,a145,a81]
def a210 := nextNode [1,4,6,7] #[a208,a208,a146,a82]
def a211 := nextNode [0,1,4,6,7] #[a210,a209,a195,a147,a83]
def a212 := nextNode [2,4,6,7] #[a208,a208,a148,a84]
def a213 := nextNode [0,2,4,6,7] #[a212,a209,a197,a149,a85]
def a214 := nextNode [1,2,4,6,7] #[a212,a210,a198,a150,a86]
def a216 := nextNode [3,4,6,7] #[a208,a208,a152,a88]
def a217 := nextNode [0,3,4,6,7] #[a216,a209,a201,a153,a89]
def a218 := nextNode [1,3,4,6,7] #[a216,a210,a202,a154,a90]
def a220 := nextNode [2,3,4,6,7] #[a216,a212,a204,a156,a92]
def a224 := nextNode [5,6,7] #[a192,a160,a96]
def a225 := nextNode [0,5,6,7] #[a224,a193,a161,a97]
def a226 := nextNode [1,5,6,7] #[a224,a194,a162,a98]
def a227 := nextNode [0,1,5,6,7] #[a226,a225,a195,a163,a99]
def a228 := nextNode [2,5,6,7] #[a224,a196,a164,a100]
def a229 := nextNode [0,2,5,6,7] #[a228,a225,a197,a165,a101]
def a230 := nextNode [1,2,5,6,7] #[a228,a226,a198,a166,a102]
def a231 := nextNode [0,1,2,5,6,7] #[a230,a229,a227,a199,a167,a103]
def a232 := nextNode [3,5,6,7] #[a224,a200,a168,a104]
def a233 := nextNode [0,3,5,6,7] #[a232,a225,a201,a169,a105]
def a234 := nextNode [1,3,5,6,7] #[a232,a226,a202,a170,a106]
def a235 := nextNode [0,1,3,5,6,7] #[a234,a233,a227,a203,a171,a107]
def a236 := nextNode [2,3,5,6,7] #[a232,a228,a204,a172,a108]
def a237 := nextNode [0,2,3,5,6,7] #[a236,a233,a229,a205,a173,a109]
def a238 := nextNode [1,2,3,5,6,7] #[a236,a234,a230,a206,a174,a110]
def a239 := nextNode [0,1,2,3,5,6,7] #[a238,a237,a235,a231,a238,a175,a111]
def a240 := nextNode [4,5,6,7] #[a208,a208,a176,a112]
def a241 := nextNode [0,4,5,6,7] #[a240,a225,a209,a177,a113]
def a242 := nextNode [1,4,5,6,7] #[a240,a226,a210,a178,a114]
def a243 := nextNode [0,1,4,5,6,7] #[a242,a241,a227,a211,a179,a115]
def a244 := nextNode [2,4,5,6,7] #[a240,a228,a212,a180,a116]
def a245 := nextNode [0,2,4,5,6,7] #[a244,a241,a229,a213,a181,a117]
def a246 := nextNode [1,2,4,5,6,7] #[a244,a242,a230,a214,a182,a118]
def a247 := nextNode [0,1,2,4,5,6,7] #[a246,a245,a243,a231,a246,a183,a119]
def a248 := nextNode [3,4,5,6,7] #[a240,a232,a216,a184,a120]
def a249 := nextNode [0,3,4,5,6,7] #[a248,a241,a233,a217,a185,a121]
def a250 := nextNode [1,3,4,5,6,7] #[a248,a242,a234,a218,a186,a122]
def a251 := nextNode [0,1,3,4,5,6,7] #[a250,a249,a243,a235,a250,a187,a123]
def a252 := nextNode [2,3,4,5,6,7] #[a248,a244,a236,a220,a188,a124]
def a253 := nextNode [0,2,3,4,5,6,7] #[a252,a249,a245,a237,a252,a189,a125]
set_option maxRecDepth 100000 in
def a255 := sealNode (nextNode [0,1,2,3,4,5,6,7] #[a253,a253,a251,a247,a239,a253,a253,a127]) [(31212,-36),(32368,-108),(34680,108),(35152,-125),(35802,-23),(37128,-129),(38896,240),(39780,129),(41067,-16),(42588,-138),(44200,-120),(44616,135),(44982,19),(45441,15),(45630,103),(46648,108),(47124,145),(47320,270),(48195,-15),(49368,-128),(49980,-195),(50490,-73),(50700,-150),(51597,16),(52360,-24),(53508,117),(53550,58),(54054,-15),(56056,-225),(56100,32),(56628,-7),(57330,-68),(57375,5),(57915,17),(59500,48),(60060,190),(61425,-17),(62920,-128),(63700,-105),(63750,-20),(64350,-93),(64827,-4),(67228,-27),(67914,-6),(68250,74),(68607,-15),(71148,-111),(71500,88),(71874,-3),(72030,18),(72765,14),(73125,3),(74536,112),(75460,117),(76230,84),(77175,1),(79860,16),(80850,-62),(81250,-12),(81675,-1),(84700,-92),(85750,-4),(86625,-3),(90750,4),(96250,12)] (by decide +kernel)
def a256 := nextNode (entry := sylEntry 6) (k := 0) [8] #[]
def a257 := nextNode [0,8] #[a256,a256]
def a258 := nextNode [1,8] #[a256,a256]
def a259 := nextNode [0,1,8] #[a258,a257,a258]
def a260 := nextNode (entry := sylEntry 6) (k := 1) [2,8] #[]
def a261 := nextNode [0,2,8] #[a260,a257,a260]
def a262 := nextNode [1,2,8] #[a260,a258,a260]
def a263 := nextNode [0,1,2,8] #[a262,a261,a259,a7]
def a264 := nextNode (entry := sylEntry 6) (k := 1) [3,8] #[]
def a265 := nextNode [0,3,8] #[a264,a264,a264]
def a266 := nextNode [1,3,8] #[a264,a264,a264]
def a267 := nextNode [0,1,3,8] #[a266,a265,a259,a11]
def a268 := nextNode [2,3,8] #[a264,a264,a264]
def a269 := nextNode [0,2,3,8] #[a268,a265,a261,a13]
def a270 := nextNode [1,2,3,8] #[a268,a266,a262,a14]
def a271 := nextNode [0,1,2,3,8] #[a270,a269,a267,a263,a15]
def a272 := nextNode (entry := sylEntry 6) (k := 1) [4,8] #[]
def a273 := nextNode [0,4,8] #[a272,a272,a272]
def a274 := nextNode [1,4,8] #[a272,a272,a272]
def a275 := nextNode [0,1,4,8] #[a274,a273,a274,a19]
def a276 := nextNode [2,4,8] #[a272,a272,a272]
def a277 := nextNode [0,2,4,8] #[a276,a273,a276,a21]
def a278 := nextNode [1,2,4,8] #[a276,a274,a276,a22]
def a279 := nextNode [0,1,2,4,8] #[a278,a277,a275,a263,a23]
def a280 := nextNode (entry := sylEntry 6) (k := 2) [3,4,8] #[]
def a281 := nextNode [0,3,4,8] #[a280,a273,a280,a25]
def a282 := nextNode [1,3,4,8] #[a280,a274,a280,a26]
def a283 := nextNode [0,1,3,4,8] #[a282,a281,a275,a267,a27]
def a288 := nextNode [5,8] #[a256,a256]
def a289 := nextNode [0,5,8] #[a288,a257,a288]
def a290 := nextNode [1,5,8] #[a288,a258,a288]
def a291 := nextNode [0,1,5,8] #[a290,a289,a259,a35]
def a292 := nextNode [2,5,8] #[a288,a260,a288]
def a293 := nextNode [0,2,5,8] #[a292,a289,a261,a37]
def a294 := nextNode [1,2,5,8] #[a292,a290,a262,a38]
def a295 := nextNode [0,1,2,5,8] #[a294,a293,a291,a263,a39]
def a296 := nextNode [3,5,8] #[a264,a264,a264]
def a297 := nextNode [0,3,5,8] #[a296,a289,a265,a41]
def a298 := nextNode [1,3,5,8] #[a296,a290,a266,a42]
def a299 := nextNode [0,1,3,5,8] #[a298,a297,a291,a267,a43]
def a300 := nextNode [2,3,5,8] #[a296,a292,a268,a44]
def a301 := nextNode [0,2,3,5,8] #[a300,a297,a293,a269,a45]
def a302 := nextNode [1,2,3,5,8] #[a300,a298,a294,a270,a46]
def a303 := nextNode [0,1,2,3,5,8] #[a302,a301,a299,a295,a271,a47]
def a304 := nextNode [4,5,8] #[a272,a272,a272]
def a305 := nextNode [0,4,5,8] #[a304,a304,a273,a49]
def a306 := nextNode [1,4,5,8] #[a304,a304,a274,a50]
def a307 := nextNode [0,1,4,5,8] #[a306,a305,a291,a275,a51]
def a308 := nextNode [2,4,5,8] #[a304,a304,a276,a52]
def a309 := nextNode [0,2,4,5,8] #[a308,a305,a293,a277,a53]
def a310 := nextNode [1,2,4,5,8] #[a308,a306,a294,a278,a54]
def a311 := nextNode [0,1,2,4,5,8] #[a310,a309,a307,a295,a279,a55]
def a312 := nextNode [3,4,5,8] #[a304,a304,a280,a56]
def a313 := nextNode [0,3,4,5,8] #[a312,a305,a297,a281,a57]
def a314 := nextNode [1,3,4,5,8] #[a312,a306,a298,a282,a58]
def a315 := nextNode [0,1,3,4,5,8] #[a314,a313,a307,a299,a283,a59]
def a320 := nextNode [6,8] #[a256,a256]
def a321 := nextNode [0,6,8] #[a320,a257,a320]
def a322 := nextNode [1,6,8] #[a320,a258,a320]
def a323 := nextNode [0,1,6,8] #[a322,a321,a259,a67]
def a324 := nextNode [2,6,8] #[a320,a260,a320]
def a325 := nextNode [0,2,6,8] #[a324,a321,a261,a69]
def a326 := nextNode [1,2,6,8] #[a324,a322,a262,a70]
def a327 := nextNode [0,1,2,6,8] #[a326,a325,a323,a263,a71]
def a328 := nextNode [3,6,8] #[a264,a264,a264]
def a329 := nextNode [0,3,6,8] #[a328,a321,a265,a73]
def a330 := nextNode [1,3,6,8] #[a328,a322,a266,a74]
def a331 := nextNode [0,1,3,6,8] #[a330,a329,a323,a267,a75]
def a332 := nextNode [2,3,6,8] #[a328,a324,a268,a76]
def a333 := nextNode [0,2,3,6,8] #[a332,a329,a325,a269,a77]
def a334 := nextNode [1,2,3,6,8] #[a332,a330,a326,a270,a78]
def a336 := nextNode [4,6,8] #[a272,a272,a272]
def a337 := nextNode [0,4,6,8] #[a336,a336,a273,a81]
def a338 := nextNode [1,4,6,8] #[a336,a336,a274,a82]
def a339 := nextNode [0,1,4,6,8] #[a338,a337,a323,a275,a83]
def a340 := nextNode [2,4,6,8] #[a336,a336,a276,a84]
def a341 := nextNode [0,2,4,6,8] #[a340,a337,a325,a277,a85]
def a342 := nextNode [1,2,4,6,8] #[a340,a338,a326,a278,a86]
def a344 := nextNode [3,4,6,8] #[a336,a336,a280,a88]
def a345 := nextNode [0,3,4,6,8] #[a344,a337,a329,a281,a89]
def a346 := nextNode [1,3,4,6,8] #[a344,a338,a330,a282,a90]
def a352 := nextNode [5,6,8] #[a320,a288,a320]
def a353 := nextNode [0,5,6,8] #[a352,a321,a289,a97]
def a354 := nextNode [1,5,6,8] #[a352,a322,a290,a98]
def a355 := nextNode [0,1,5,6,8] #[a354,a353,a323,a291,a99]
def a356 := nextNode [2,5,6,8] #[a352,a324,a292,a100]
def a357 := nextNode [0,2,5,6,8] #[a356,a353,a325,a293,a101]
def a358 := nextNode [1,2,5,6,8] #[a356,a354,a326,a294,a102]
def a359 := nextNode [0,1,2,5,6,8] #[a358,a357,a355,a327,a295,a103]
def a360 := nextNode [3,5,6,8] #[a352,a328,a296,a104]
def a361 := nextNode [0,3,5,6,8] #[a360,a353,a329,a297,a105]
def a362 := nextNode [1,3,5,6,8] #[a360,a354,a330,a298,a106]
def a363 := nextNode [0,1,3,5,6,8] #[a362,a361,a355,a331,a299,a107]
def a364 := nextNode [2,3,5,6,8] #[a360,a356,a332,a300,a108]
def a365 := nextNode [0,2,3,5,6,8] #[a364,a361,a357,a333,a301,a109]
def a366 := nextNode [1,2,3,5,6,8] #[a364,a362,a358,a334,a302,a110]
def a367 := nextNode [0,1,2,3,5,6,8] #[a366,a365,a363,a359,a366,a303,a111]
def a368 := nextNode [4,5,6,8] #[a336,a336,a304,a112]
def a369 := nextNode [0,4,5,6,8] #[a368,a353,a337,a305,a113]
def a370 := nextNode [1,4,5,6,8] #[a368,a354,a338,a306,a114]
def a371 := nextNode [0,1,4,5,6,8] #[a370,a369,a355,a339,a307,a115]
def a372 := nextNode [2,4,5,6,8] #[a368,a356,a340,a308,a116]
def a373 := nextNode [0,2,4,5,6,8] #[a372,a369,a357,a341,a309,a117]
def a374 := nextNode [1,2,4,5,6,8] #[a372,a370,a358,a342,a310,a118]
def a375 := nextNode [0,1,2,4,5,6,8] #[a374,a373,a371,a359,a374,a311,a119]
def a376 := nextNode [3,4,5,6,8] #[a368,a360,a344,a312,a120]
def a377 := nextNode [0,3,4,5,6,8] #[a376,a369,a361,a345,a313,a121]
def a378 := nextNode [1,3,4,5,6,8] #[a376,a370,a362,a346,a314,a122]
def a379 := nextNode [0,1,3,4,5,6,8] #[a378,a377,a371,a363,a378,a315,a123]
def a384 := nextNode (entry := sylEntry 6) (k := 1) [7,8] #[]
def a385 := nextNode [0,7,8] #[a384,a257,a384]
def a386 := nextNode [1,7,8] #[a384,a258,a384]
def a387 := nextNode [0,1,7,8] #[a386,a385,a259,a131]
def a388 := nextNode [2,7,8] #[a384,a260,a384]
def a389 := nextNode [0,2,7,8] #[a388,a385,a261,a133]
def a390 := nextNode [1,2,7,8] #[a388,a386,a262,a134]
def a391 := nextNode [0,1,2,7,8] #[a390,a389,a387,a263,a135]
def a392 := nextNode [3,7,8] #[a264,a264,a264]
def a393 := nextNode [0,3,7,8] #[a392,a385,a265,a137]
def a394 := nextNode [1,3,7,8] #[a392,a386,a266,a138]
def a395 := nextNode [0,1,3,7,8] #[a394,a393,a387,a267,a139]
def a396 := nextNode [2,3,7,8] #[a392,a388,a268,a140]
def a397 := nextNode [0,2,3,7,8] #[a396,a393,a389,a269,a141]
def a400 := nextNode [4,7,8] #[a272,a272,a272]
def a401 := nextNode [0,4,7,8] #[a400,a400,a273,a145]
def a402 := nextNode [1,4,7,8] #[a400,a400,a274,a146]
def a403 := nextNode [0,1,4,7,8] #[a402,a401,a387,a275,a147]
def a404 := nextNode [2,4,7,8] #[a400,a400,a276,a148]
def a405 := nextNode [0,2,4,7,8] #[a404,a401,a389,a277,a149]
def a408 := nextNode [3,4,7,8] #[a400,a400,a280,a152]
def a409 := nextNode [0,3,4,7,8] #[a408,a401,a393,a281,a153]
def a416 := nextNode [5,7,8] #[a384,a288,a384]
def a417 := nextNode [0,5,7,8] #[a416,a385,a289,a161]
def a418 := nextNode [1,5,7,8] #[a416,a386,a290,a162]
def a419 := nextNode [0,1,5,7,8] #[a418,a417,a387,a291,a163]
def a420 := nextNode [2,5,7,8] #[a416,a388,a292,a164]
def a421 := nextNode [0,2,5,7,8] #[a420,a417,a389,a293,a165]
def a422 := nextNode [1,2,5,7,8] #[a420,a418,a390,a294,a166]
def a423 := nextNode [0,1,2,5,7,8] #[a422,a421,a419,a391,a295,a167]
def a424 := nextNode [3,5,7,8] #[a416,a392,a296,a168]
def a425 := nextNode [0,3,5,7,8] #[a424,a417,a393,a297,a169]
def a426 := nextNode [1,3,5,7,8] #[a424,a418,a394,a298,a170]
def a427 := nextNode [0,1,3,5,7,8] #[a426,a425,a419,a395,a299,a171]
def a428 := nextNode [2,3,5,7,8] #[a424,a420,a396,a300,a172]
def a429 := nextNode [0,2,3,5,7,8] #[a428,a425,a421,a397,a301,a173]
def a432 := nextNode [4,5,7,8] #[a400,a400,a304,a176]
def a433 := nextNode [0,4,5,7,8] #[a432,a417,a401,a305,a177]
def a434 := nextNode [1,4,5,7,8] #[a432,a418,a402,a306,a178]
def a435 := nextNode [0,1,4,5,7,8] #[a434,a433,a419,a403,a307,a179]
def a436 := nextNode [2,4,5,7,8] #[a432,a420,a404,a308,a180]
def a437 := nextNode [0,2,4,5,7,8] #[a436,a433,a421,a405,a309,a181]
def a440 := nextNode [3,4,5,7,8] #[a432,a424,a408,a312,a184]
def a441 := nextNode [0,3,4,5,7,8] #[a440,a433,a425,a409,a313,a185]
def a448 := nextNode [6,7,8] #[a384,a320,a384]
def a449 := nextNode [0,6,7,8] #[a448,a385,a321,a193]
def a450 := nextNode [1,6,7,8] #[a448,a386,a322,a194]
def a451 := nextNode [0,1,6,7,8] #[a450,a449,a387,a323,a195]
def a452 := nextNode [2,6,7,8] #[a448,a388,a324,a196]
def a453 := nextNode [0,2,6,7,8] #[a452,a449,a389,a325,a197]
def a454 := nextNode [1,2,6,7,8] #[a452,a450,a390,a326,a198]
def a456 := nextNode [3,6,7,8] #[a448,a392,a328,a200]
def a457 := nextNode [0,3,6,7,8] #[a456,a449,a393,a329,a201]
def a458 := nextNode [1,3,6,7,8] #[a456,a450,a394,a330,a202]
def a460 := nextNode [2,3,6,7,8] #[a456,a452,a396,a332,a204]
def a464 := nextNode [4,6,7,8] #[a400,a400,a336,a208]
def a465 := nextNode [0,4,6,7,8] #[a464,a449,a401,a337,a209]
def a466 := nextNode [1,4,6,7,8] #[a464,a450,a402,a338,a210]
def a468 := nextNode [2,4,6,7,8] #[a464,a452,a404,a340,a212]
def a472 := nextNode [3,4,6,7,8] #[a464,a456,a408,a344,a216]
def a480 := nextNode [5,6,7,8] #[a448,a416,a352,a224]
def a481 := nextNode [0,5,6,7,8] #[a480,a449,a417,a353,a225]
def a482 := nextNode [1,5,6,7,8] #[a480,a450,a418,a354,a226]
def a483 := nextNode [0,1,5,6,7,8] #[a482,a481,a451,a419,a355,a227]
def a484 := nextNode [2,5,6,7,8] #[a480,a452,a420,a356,a228]
def a485 := nextNode [0,2,5,6,7,8] #[a484,a481,a453,a421,a357,a229]
def a486 := nextNode [1,2,5,6,7,8] #[a484,a482,a454,a422,a358,a230]
def a487 := nextNode [0,1,2,5,6,7,8] #[a486,a485,a483,a486,a423,a359,a231]
def a488 := nextNode [3,5,6,7,8] #[a480,a456,a424,a360,a232]
def a489 := nextNode [0,3,5,6,7,8] #[a488,a481,a457,a425,a361,a233]
def a490 := nextNode [1,3,5,6,7,8] #[a488,a482,a458,a426,a362,a234]
def a491 := nextNode [0,1,3,5,6,7,8] #[a490,a489,a483,a490,a427,a363,a235]
def a492 := nextNode [2,3,5,6,7,8] #[a488,a484,a460,a428,a364,a236]
def a493 := nextNode [0,2,3,5,6,7,8] #[a492,a489,a485,a492,a429,a365,a237]
set_option maxRecDepth 100000 in
def a495 := sealNode (nextNode [0,1,2,3,5,6,7,8] #[a493,a493,a491,a487,a493,a493,a367,a239]) [(48552,-108),(52020,-36),(52728,-125),(55692,51),(57800,144),(58344,240),(59670,-23),(61880,-360),(63882,32),(66248,225),(66300,92),(66924,-65),(67473,-20),(68445,-16),(69972,-135),(70686,37),(70980,-220),(73304,432),(74052,64),(74360,400),(74970,90),(75735,15),(76050,79),(78540,-96),(80325,5),(81081,48),(82280,-384),(84084,333),(84150,-84),(84500,-60),(84942,-39),(85995,-12),(88088,-720),(89180,-81),(89250,-20),(90090,-230),(93500,96),(94380,176),(95550,54),(96525,-7),(100100,84),(101871,-4),(102375,3),(105644,-27),(106722,-6),(107250,28),(107811,-27),(111804,-192),(113190,18),(113750,-12),(114345,18),(117128,256),(118580,144),(119790,144),(121275,1),(127050,-80),(133100,-128),(134750,-4),(136125,-4),(151250,16)] (by decide +kernel)
def a496 := nextNode [4,5,6,7,8] #[a480,a464,a432,a368,a240]
def a497 := nextNode [0,4,5,6,7,8] #[a496,a481,a465,a433,a369,a241]
def a498 := nextNode [1,4,5,6,7,8] #[a496,a482,a466,a434,a370,a242]
def a499 := nextNode [0,1,4,5,6,7,8] #[a498,a497,a483,a498,a435,a371,a243]
def a500 := nextNode [2,4,5,6,7,8] #[a496,a484,a468,a436,a372,a244]
def a501 := nextNode [0,2,4,5,6,7,8] #[a500,a497,a485,a500,a437,a373,a245]
set_option maxRecDepth 100000 in
def a503 := sealNode (nextNode [0,1,2,4,5,6,7,8] #[a501,a501,a499,a487,a501,a501,a375,a247]) [(31212,-180),(32368,-648),(34680,576),(35152,-750),(35802,-115),(37128,-684),(38896,1440),(39780,638),(41067,-80),(42588,-668),(44200,-600),(44616,710),(44982,81),(45441,75),(45630,511),(46648,486),(47124,672),(47320,1320),(48195,-65),(49368,-672),(49980,-828),(50490,-378),(50700,-740),(51597,64),(52360,-144),(53508,459),(53550,258),(54054,-67),(56056,-990),(56100,232),(56628,-18),(57330,-276),(57375,20),(57915,73),(59500,168),(60060,824),(61425,-67),(62920,-608),(63700,-396),(63750,-80),(64350,-394),(64827,-12),(67228,-81),(67914,-18),(68250,292),(68607,-57),(71148,-414),(71500,360),(71874,-6),(72030,54),(72765,46),(73125,12),(74536,480),(75460,378),(76230,312),(77175,3),(79860,32),(80850,-204),(81250,-48),(81675,-2),(84700,-312),(85750,-12),(86625,-10),(90750,8),(96250,40)] (by decide +kernel)
def a504 := nextNode [3,4,5,6,7,8] #[a496,a488,a472,a440,a376,a248]
def a505 := nextNode [0,3,4,5,6,7,8] #[a504,a497,a489,a504,a441,a377,a249]
set_option maxRecDepth 100000 in
def a507 := sealNode (nextNode [0,1,3,4,5,6,7,8] #[a505,a505,a499,a491,a505,a505,a379,a251]) [(20808,216),(23120,-432),(23868,-12),(24752,540),(26520,-156),(27378,-4),(28392,135),(28917,50),(29744,-600),(29988,333),(30294,-80),(30420,23),(31416,-1116),(32130,-238),(32912,576),(33660,340),(33800,-20),(34398,-38),(34425,-25),(34749,-60),(35672,-270),(36036,-404),(36855,18),(37400,192),(37752,544),(38220,249),(38250,124),(38610,386),(40040,504),(40950,-92),(42500,-96),(42900,-572),(43659,-20),(43875,1),(45276,-135),(45500,88),(45738,1),(46305,16),(47432,216),(47916,-8),(48020,108),(48510,114),(48750,-4),(49005,51),(50820,360),(51450,-72),(51975,-35),(53240,-448),(53900,-360),(54450,-272),(55125,-4),(57750,156),(60500,240),(61250,16),(61875,8),(68750,-32)] (by decide +kernel)
def a511 := nextNode [0,1,2,3,4,5,6,7,8] #[a507,a507,a507,a503,a495,a507,a507,a507,a255]
def a512 := nextNode (entry := sylEntry 6) (k := 0) [9] #[]
def a513 := nextNode [0,9] #[a512,a512]
def a514 := nextNode [1,9] #[a512,a512]
def a515 := nextNode [0,1,9] #[a514,a513,a514]
def a516 := nextNode (entry := sylEntry 6) (k := 1) [2,9] #[]
def a517 := nextNode [0,2,9] #[a516,a513,a516]
def a518 := nextNode [1,2,9] #[a516,a514,a516]
def a519 := nextNode [0,1,2,9] #[a518,a517,a515,a518]
def a520 := nextNode (entry := sylEntry 6) (k := 1) [3,9] #[]
def a521 := nextNode [0,3,9] #[a520,a520,a520]
def a522 := nextNode [1,3,9] #[a520,a520,a520]
def a523 := nextNode [0,1,3,9] #[a522,a521,a515,a522]
def a524 := nextNode [2,3,9] #[a520,a520,a520]
def a525 := nextNode [0,2,3,9] #[a524,a521,a517,a524]
def a526 := nextNode [1,2,3,9] #[a524,a522,a518,a524]
def a527 := nextNode [0,1,2,3,9] #[a526,a525,a523,a519,a15]
def a528 := nextNode (entry := sylEntry 6) (k := 1) [4,9] #[]
def a529 := nextNode [0,4,9] #[a528,a528,a528]
def a530 := nextNode [1,4,9] #[a528,a528,a528]
def a531 := nextNode [0,1,4,9] #[a530,a529,a530,a530]
def a532 := nextNode [2,4,9] #[a528,a528,a528]
def a533 := nextNode [0,2,4,9] #[a532,a529,a532,a532]
def a534 := nextNode [1,2,4,9] #[a532,a530,a532,a532]
def a535 := nextNode [0,1,2,4,9] #[a534,a533,a531,a519,a23]
def a544 := nextNode [5,9] #[a512,a512]
def a545 := nextNode [0,5,9] #[a544,a513,a544]
def a546 := nextNode [1,5,9] #[a544,a514,a544]
def a547 := nextNode [0,1,5,9] #[a546,a545,a515,a546]
def a548 := nextNode [2,5,9] #[a544,a516,a544]
def a549 := nextNode [0,2,5,9] #[a548,a545,a517,a548]
def a550 := nextNode [1,2,5,9] #[a548,a546,a518,a548]
def a551 := nextNode [0,1,2,5,9] #[a550,a549,a547,a519,a39]
def a552 := nextNode [3,5,9] #[a520,a520,a520]
def a553 := nextNode [0,3,5,9] #[a552,a545,a521,a552]
def a554 := nextNode [1,3,5,9] #[a552,a546,a522,a552]
def a555 := nextNode [0,1,3,5,9] #[a554,a553,a547,a523,a43]
def a556 := nextNode [2,3,5,9] #[a552,a548,a524,a552]
def a557 := nextNode [0,2,3,5,9] #[a556,a553,a549,a525,a45]
def a558 := nextNode [1,2,3,5,9] #[a556,a554,a550,a526,a46]
def a559 := nextNode [0,1,2,3,5,9] #[a558,a557,a555,a551,a527,a47]
def a560 := nextNode [4,5,9] #[a528,a528,a528]
def a561 := nextNode [0,4,5,9] #[a560,a560,a529,a560]
def a562 := nextNode [1,4,5,9] #[a560,a560,a530,a560]
def a563 := nextNode [0,1,4,5,9] #[a562,a561,a547,a531,a51]
def a564 := nextNode [2,4,5,9] #[a560,a560,a532,a560]
def a565 := nextNode [0,2,4,5,9] #[a564,a561,a549,a533,a53]
def a566 := nextNode [1,2,4,5,9] #[a564,a562,a550,a534,a54]
def a567 := nextNode [0,1,2,4,5,9] #[a566,a565,a563,a551,a535,a55]
def a576 := nextNode [6,9] #[a512,a512]
def a577 := nextNode [0,6,9] #[a576,a513,a576]
def a578 := nextNode [1,6,9] #[a576,a514,a576]
def a579 := nextNode [0,1,6,9] #[a578,a577,a515,a578]
def a580 := nextNode [2,6,9] #[a576,a516,a576]
def a581 := nextNode [0,2,6,9] #[a580,a577,a517,a580]
def a582 := nextNode [1,2,6,9] #[a580,a578,a518,a580]
def a583 := nextNode [0,1,2,6,9] #[a582,a581,a579,a519,a71]
def a584 := nextNode [3,6,9] #[a520,a520,a520]
def a585 := nextNode [0,3,6,9] #[a584,a577,a521,a584]
def a586 := nextNode [1,3,6,9] #[a584,a578,a522,a584]
def a587 := nextNode [0,1,3,6,9] #[a586,a585,a579,a523,a75]
def a588 := nextNode [2,3,6,9] #[a584,a580,a524,a584]
def a589 := nextNode [0,2,3,6,9] #[a588,a585,a581,a525,a77]
def a590 := nextNode [1,2,3,6,9] #[a588,a586,a582,a526,a78]
def a592 := nextNode [4,6,9] #[a528,a528,a528]
def a593 := nextNode [0,4,6,9] #[a592,a592,a529,a592]
def a594 := nextNode [1,4,6,9] #[a592,a592,a530,a592]
def a595 := nextNode [0,1,4,6,9] #[a594,a593,a579,a531,a83]
def a596 := nextNode [2,4,6,9] #[a592,a592,a532,a592]
def a597 := nextNode [0,2,4,6,9] #[a596,a593,a581,a533,a85]
def a598 := nextNode [1,2,4,6,9] #[a596,a594,a582,a534,a86]
def a608 := nextNode [5,6,9] #[a576,a544,a576]
def a609 := nextNode [0,5,6,9] #[a608,a577,a545,a608]
def a610 := nextNode [1,5,6,9] #[a608,a578,a546,a608]
def a611 := nextNode [0,1,5,6,9] #[a610,a609,a579,a547,a99]
def a612 := nextNode [2,5,6,9] #[a608,a580,a548,a608]
def a613 := nextNode [0,2,5,6,9] #[a612,a609,a581,a549,a101]
def a614 := nextNode [1,2,5,6,9] #[a612,a610,a582,a550,a102]
def a615 := nextNode [0,1,2,5,6,9] #[a614,a613,a611,a583,a551,a103]
def a616 := nextNode [3,5,6,9] #[a608,a584,a552,a608]
def a617 := nextNode [0,3,5,6,9] #[a616,a609,a585,a553,a105]
def a618 := nextNode [1,3,5,6,9] #[a616,a610,a586,a554,a106]
def a619 := nextNode [0,1,3,5,6,9] #[a618,a617,a611,a587,a555,a107]
def a620 := nextNode [2,3,5,6,9] #[a616,a612,a588,a556,a108]
def a621 := nextNode [0,2,3,5,6,9] #[a620,a617,a613,a589,a557,a109]
def a622 := nextNode [1,2,3,5,6,9] #[a620,a618,a614,a590,a558,a110]
def a623 := nextNode [0,1,2,3,5,6,9] #[a622,a621,a619,a615,a622,a559,a111]
def a624 := nextNode [4,5,6,9] #[a592,a592,a560,a592]
def a625 := nextNode [0,4,5,6,9] #[a624,a609,a593,a561,a113]
def a626 := nextNode [1,4,5,6,9] #[a624,a610,a594,a562,a114]
def a627 := nextNode [0,1,4,5,6,9] #[a626,a625,a611,a595,a563,a115]
def a628 := nextNode [2,4,5,6,9] #[a624,a612,a596,a564,a116]
def a629 := nextNode [0,2,4,5,6,9] #[a628,a625,a613,a597,a565,a117]
def a630 := nextNode [1,2,4,5,6,9] #[a628,a626,a614,a598,a566,a118]
def a631 := nextNode [0,1,2,4,5,6,9] #[a630,a629,a627,a615,a630,a567,a119]
def a640 := nextNode (entry := sylEntry 6) (k := 1) [7,9] #[]
def a641 := nextNode [0,7,9] #[a640,a513,a640]
def a642 := nextNode [1,7,9] #[a640,a514,a640]
def a643 := nextNode [0,1,7,9] #[a642,a641,a515,a642]
def a644 := nextNode [2,7,9] #[a640,a516,a640]
def a645 := nextNode [0,2,7,9] #[a644,a641,a517,a644]
def a646 := nextNode [1,2,7,9] #[a644,a642,a518,a644]
def a647 := nextNode [0,1,2,7,9] #[a646,a645,a643,a519,a135]
def a648 := nextNode [3,7,9] #[a520,a520,a520]
def a649 := nextNode [0,3,7,9] #[a648,a641,a521,a648]
def a650 := nextNode [1,3,7,9] #[a648,a642,a522,a648]
def a651 := nextNode [0,1,3,7,9] #[a650,a649,a643,a523,a139]
def a652 := nextNode [2,3,7,9] #[a648,a644,a524,a648]
def a653 := nextNode [0,2,3,7,9] #[a652,a649,a645,a525,a141]
def a656 := nextNode [4,7,9] #[a528,a528,a528]
def a657 := nextNode [0,4,7,9] #[a656,a656,a529,a656]
def a658 := nextNode [1,4,7,9] #[a656,a656,a530,a656]
def a659 := nextNode [0,1,4,7,9] #[a658,a657,a643,a531,a147]
def a660 := nextNode [2,4,7,9] #[a656,a656,a532,a656]
def a661 := nextNode [0,2,4,7,9] #[a660,a657,a645,a533,a149]
def a672 := nextNode [5,7,9] #[a640,a544,a640]
def a673 := nextNode [0,5,7,9] #[a672,a641,a545,a672]
def a674 := nextNode [1,5,7,9] #[a672,a642,a546,a672]
def a675 := nextNode [0,1,5,7,9] #[a674,a673,a643,a547,a163]
def a676 := nextNode [2,5,7,9] #[a672,a644,a548,a672]
def a677 := nextNode [0,2,5,7,9] #[a676,a673,a645,a549,a165]
def a678 := nextNode [1,2,5,7,9] #[a676,a674,a646,a550,a166]
def a679 := nextNode [0,1,2,5,7,9] #[a678,a677,a675,a647,a551,a167]
def a680 := nextNode [3,5,7,9] #[a672,a648,a552,a672]
def a681 := nextNode [0,3,5,7,9] #[a680,a673,a649,a553,a169]
def a682 := nextNode [1,3,5,7,9] #[a680,a674,a650,a554,a170]
def a683 := nextNode [0,1,3,5,7,9] #[a682,a681,a675,a651,a555,a171]
def a684 := nextNode [2,3,5,7,9] #[a680,a676,a652,a556,a172]
def a685 := nextNode [0,2,3,5,7,9] #[a684,a681,a677,a653,a557,a173]
def a688 := nextNode [4,5,7,9] #[a656,a656,a560,a656]
def a689 := nextNode [0,4,5,7,9] #[a688,a673,a657,a561,a177]
def a690 := nextNode [1,4,5,7,9] #[a688,a674,a658,a562,a178]
def a691 := nextNode [0,1,4,5,7,9] #[a690,a689,a675,a659,a563,a179]
def a692 := nextNode [2,4,5,7,9] #[a688,a676,a660,a564,a180]
def a693 := nextNode [0,2,4,5,7,9] #[a692,a689,a677,a661,a565,a181]
def a704 := nextNode [6,7,9] #[a640,a576,a640]
def a705 := nextNode [0,6,7,9] #[a704,a641,a577,a704]
def a706 := nextNode [1,6,7,9] #[a704,a642,a578,a704]
def a707 := nextNode [0,1,6,7,9] #[a706,a705,a643,a579,a195]
def a708 := nextNode [2,6,7,9] #[a704,a644,a580,a704]
def a709 := nextNode [0,2,6,7,9] #[a708,a705,a645,a581,a197]
def a710 := nextNode [1,2,6,7,9] #[a708,a706,a646,a582,a198]
def a712 := nextNode [3,6,7,9] #[a704,a648,a584,a704]
def a713 := nextNode [0,3,6,7,9] #[a712,a705,a649,a585,a201]
def a714 := nextNode [1,3,6,7,9] #[a712,a706,a650,a586,a202]
def a716 := nextNode [2,3,6,7,9] #[a712,a708,a652,a588,a204]
def a720 := nextNode [4,6,7,9] #[a656,a656,a592,a656]
def a721 := nextNode [0,4,6,7,9] #[a720,a705,a657,a593,a209]
def a722 := nextNode [1,4,6,7,9] #[a720,a706,a658,a594,a210]
def a724 := nextNode [2,4,6,7,9] #[a720,a708,a660,a596,a212]
def a736 := nextNode [5,6,7,9] #[a704,a672,a608,a704]
def a737 := nextNode [0,5,6,7,9] #[a736,a705,a673,a609,a225]
def a738 := nextNode [1,5,6,7,9] #[a736,a706,a674,a610,a226]
def a739 := nextNode [0,1,5,6,7,9] #[a738,a737,a707,a675,a611,a227]
def a740 := nextNode [2,5,6,7,9] #[a736,a708,a676,a612,a228]
def a741 := nextNode [0,2,5,6,7,9] #[a740,a737,a709,a677,a613,a229]
def a742 := nextNode [1,2,5,6,7,9] #[a740,a738,a710,a678,a614,a230]
def a743 := nextNode [0,1,2,5,6,7,9] #[a742,a741,a739,a742,a679,a615,a231]
def a744 := nextNode [3,5,6,7,9] #[a736,a712,a680,a616,a232]
def a745 := nextNode [0,3,5,6,7,9] #[a744,a737,a713,a681,a617,a233]
def a746 := nextNode [1,3,5,6,7,9] #[a744,a738,a714,a682,a618,a234]
def a747 := nextNode [0,1,3,5,6,7,9] #[a746,a745,a739,a746,a683,a619,a235]
def a748 := nextNode [2,3,5,6,7,9] #[a744,a740,a716,a684,a620,a236]
def a749 := nextNode [0,2,3,5,6,7,9] #[a748,a745,a741,a748,a685,a621,a237]
set_option maxRecDepth 100000 in
def a751 := sealNode (nextNode [0,1,2,3,5,6,7,9] #[a749,a749,a747,a743,a749,a749,a623,a239]) [(31212,180),(32368,648),(34680,-576),(35152,750),(35802,115),(37128,684),(38896,-1440),(39780,-638),(41067,80),(42588,668),(44200,600),(44616,-710),(44982,-81),(45441,-75),(45630,-511),(46648,-486),(47124,-672),(47320,-1320),(48195,65),(49368,672),(49980,828),(50490,378),(50700,740),(51597,-64),(52360,144),(53508,-459),(53550,-258),(54054,67),(56056,990),(56100,-232),(56628,18),(57330,276),(57375,-20),(57915,-73),(59500,-168),(60060,-824),(61425,67),(62920,608),(63700,396),(63750,80),(64350,394),(64827,12),(67228,81),(67914,18),(68250,-292),(68607,57),(71148,414),(71500,-360),(71874,6),(72030,-54),(72765,-46),(73125,-12),(74536,-480),(75460,-378),(76230,-312),(77175,-3),(79860,-32),(80850,204),(81250,48),(81675,2),(84700,312),(85750,12),(86625,10),(90750,-8),(96250,-40)] (by decide +kernel)
def a752 := nextNode [4,5,6,7,9] #[a736,a720,a688,a624,a240]
def a753 := nextNode [0,4,5,6,7,9] #[a752,a737,a721,a689,a625,a241]
def a754 := nextNode [1,4,5,6,7,9] #[a752,a738,a722,a690,a626,a242]
def a755 := nextNode [0,1,4,5,6,7,9] #[a754,a753,a739,a754,a691,a627,a243]
def a756 := nextNode [2,4,5,6,7,9] #[a752,a740,a724,a692,a628,a244]
def a757 := nextNode [0,2,4,5,6,7,9] #[a756,a753,a741,a756,a693,a629,a245]
set_option maxRecDepth 100000 in
def a759 := sealNode (nextNode [0,1,2,4,5,6,7,9] #[a757,a757,a755,a743,a757,a757,a631,a247]) [(20808,-36),(23868,-23),(26520,120),(27378,-16),(28392,-150),(30294,15),(30420,95),(31416,144),(32130,-29),(33320,-216),(33660,-80),(33800,-100),(34398,20),(34425,5),(35672,135),(35700,156),(36036,1),(36855,-16),(38220,-189),(38250,-20),(38610,9),(40040,240),(40950,71),(42900,-48),(43659,12),(43875,3),(45276,81),(45500,-4),(45738,-3),(46305,-4),(47432,-144),(48020,-27),(48510,-60),(48750,-12),(50820,16),(51450,18),(51975,-1),(53900,36),(55125,1),(57750,4),(61250,-4)] (by decide +kernel)
def a768 := nextNode (entry := sylEntry 6) (k := 1) [8,9] #[]
def a769 := nextNode [0,8,9] #[a768,a768,a768]
def a770 := nextNode [1,8,9] #[a768,a768,a768]
def a771 := nextNode [0,1,8,9] #[a770,a769,a515,a770]
def a772 := nextNode [2,8,9] #[a768,a768,a768]
def a773 := nextNode [0,2,8,9] #[a772,a769,a517,a772]
def a774 := nextNode [1,2,8,9] #[a772,a770,a518,a772]
def a775 := nextNode [0,1,2,8,9] #[a774,a773,a771,a519,a263]
def a776 := nextNode (entry := sylEntry 6) (k := 2) [3,8,9] #[]
def a777 := nextNode [0,3,8,9] #[a776,a769,a521,a776]
def a778 := nextNode [1,3,8,9] #[a776,a770,a522,a776]
def a779 := nextNode [0,1,3,8,9] #[a778,a777,a771,a523,a267]
def a784 := nextNode (entry := sylEntry 6) (k := 2) [4,8,9] #[]
def a785 := nextNode [0,4,8,9] #[a784,a784,a529,a784]
def a786 := nextNode [1,4,8,9] #[a784,a784,a530,a784]
def a787 := nextNode [0,1,4,8,9] #[a786,a785,a771,a531,a275]
def a800 := nextNode [5,8,9] #[a768,a768,a768]
def a801 := nextNode [0,5,8,9] #[a800,a769,a545,a800]
def a802 := nextNode [1,5,8,9] #[a800,a770,a546,a800]
def a803 := nextNode [0,1,5,8,9] #[a802,a801,a771,a547,a291]
def a804 := nextNode [2,5,8,9] #[a800,a772,a548,a800]
def a805 := nextNode [0,2,5,8,9] #[a804,a801,a773,a549,a293]
def a806 := nextNode [1,2,5,8,9] #[a804,a802,a774,a550,a294]
def a807 := nextNode [0,1,2,5,8,9] #[a806,a805,a803,a775,a551,a295]
def a808 := nextNode [3,5,8,9] #[a800,a776,a552,a800]
def a809 := nextNode [0,3,5,8,9] #[a808,a801,a777,a553,a297]
def a810 := nextNode [1,3,5,8,9] #[a808,a802,a778,a554,a298]
def a811 := nextNode [0,1,3,5,8,9] #[a810,a809,a803,a779,a555,a299]
def a816 := nextNode [4,5,8,9] #[a784,a784,a560,a784]
def a817 := nextNode [0,4,5,8,9] #[a816,a801,a785,a561,a305]
def a818 := nextNode [1,4,5,8,9] #[a816,a802,a786,a562,a306]
def a819 := nextNode [0,1,4,5,8,9] #[a818,a817,a803,a787,a563,a307]
def a832 := nextNode [6,8,9] #[a768,a768,a768]
def a833 := nextNode [0,6,8,9] #[a832,a769,a577,a832]
def a834 := nextNode [1,6,8,9] #[a832,a770,a578,a832]
def a835 := nextNode [0,1,6,8,9] #[a834,a833,a771,a579,a323]
def a836 := nextNode [2,6,8,9] #[a832,a772,a580,a832]
def a837 := nextNode [0,2,6,8,9] #[a836,a833,a773,a581,a325]
def a838 := nextNode [1,2,6,8,9] #[a836,a834,a774,a582,a326]
def a840 := nextNode [3,6,8,9] #[a832,a776,a584,a832]
def a841 := nextNode [0,3,6,8,9] #[a840,a833,a777,a585,a329]
def a842 := nextNode [1,3,6,8,9] #[a840,a834,a778,a586,a330]
def a848 := nextNode [4,6,8,9] #[a784,a784,a592,a784]
def a849 := nextNode [0,4,6,8,9] #[a848,a833,a785,a593,a337]
def a850 := nextNode [1,4,6,8,9] #[a848,a834,a786,a594,a338]
def a864 := nextNode [5,6,8,9] #[a832,a800,a608,a832]
def a865 := nextNode [0,5,6,8,9] #[a864,a833,a801,a609,a353]
def a866 := nextNode [1,5,6,8,9] #[a864,a834,a802,a610,a354]
def a867 := nextNode [0,1,5,6,8,9] #[a866,a865,a835,a803,a611,a355]
def a868 := nextNode [2,5,6,8,9] #[a864,a836,a804,a612,a356]
def a869 := nextNode [0,2,5,6,8,9] #[a868,a865,a837,a805,a613,a357]
def a870 := nextNode [1,2,5,6,8,9] #[a868,a866,a838,a806,a614,a358]
def a871 := nextNode [0,1,2,5,6,8,9] #[a870,a869,a867,a870,a807,a615,a359]
def a872 := nextNode [3,5,6,8,9] #[a864,a840,a808,a616,a360]
def a873 := nextNode [0,3,5,6,8,9] #[a872,a865,a841,a809,a617,a361]
def a874 := nextNode [1,3,5,6,8,9] #[a872,a866,a842,a810,a618,a362]
def a875 := nextNode [0,1,3,5,6,8,9] #[a874,a873,a867,a874,a811,a619,a363]
def a880 := nextNode [4,5,6,8,9] #[a864,a848,a816,a624,a368]
def a881 := nextNode [0,4,5,6,8,9] #[a880,a865,a849,a817,a625,a369]
def a882 := nextNode [1,4,5,6,8,9] #[a880,a866,a850,a818,a626,a370]
def a883 := nextNode [0,1,4,5,6,8,9] #[a882,a881,a867,a882,a819,a627,a371]
def a896 := nextNode [7,8,9] #[a768,a768,a768]
def a897 := nextNode [0,7,8,9] #[a896,a769,a641,a896]
def a898 := nextNode [1,7,8,9] #[a896,a770,a642,a896]
def a899 := nextNode [0,1,7,8,9] #[a898,a897,a771,a643,a387]
def a900 := nextNode [2,7,8,9] #[a896,a772,a644,a896]
def a901 := nextNode [0,2,7,8,9] #[a900,a897,a773,a645,a389]
def a904 := nextNode [3,7,8,9] #[a896,a776,a648,a896]
def a905 := nextNode [0,3,7,8,9] #[a904,a897,a777,a649,a393]
def a912 := nextNode [4,7,8,9] #[a784,a784,a656,a784]
def a913 := nextNode [0,4,7,8,9] #[a912,a897,a785,a657,a401]
def a928 := nextNode [5,7,8,9] #[a896,a800,a672,a896]
def a929 := nextNode [0,5,7,8,9] #[a928,a897,a801,a673,a417]
def a930 := nextNode [1,5,7,8,9] #[a928,a898,a802,a674,a418]
def a931 := nextNode [0,1,5,7,8,9] #[a930,a929,a899,a803,a675,a419]
def a932 := nextNode [2,5,7,8,9] #[a928,a900,a804,a676,a420]
def a933 := nextNode [0,2,5,7,8,9] #[a932,a929,a901,a805,a677,a421]
def a936 := nextNode [3,5,7,8,9] #[a928,a904,a808,a680,a424]
def a937 := nextNode [0,3,5,7,8,9] #[a936,a929,a905,a809,a681,a425]
def a944 := nextNode [4,5,7,8,9] #[a928,a912,a816,a688,a432]
def a945 := nextNode [0,4,5,7,8,9] #[a944,a929,a913,a817,a689,a433]
def a960 := nextNode [6,7,8,9] #[a896,a832,a704,a896]
def a961 := nextNode [0,6,7,8,9] #[a960,a897,a833,a705,a449]
def a962 := nextNode [1,6,7,8,9] #[a960,a898,a834,a706,a450]
def a964 := nextNode [2,6,7,8,9] #[a960,a900,a836,a708,a452]
def a968 := nextNode [3,6,7,8,9] #[a960,a904,a840,a712,a456]
def a976 := nextNode [4,6,7,8,9] #[a960,a912,a848,a720,a464]
def a992 := nextNode [5,6,7,8,9] #[a960,a928,a864,a736,a480]
def a993 := nextNode [0,5,6,7,8,9] #[a992,a961,a929,a865,a737,a481]
def a994 := nextNode [1,5,6,7,8,9] #[a992,a962,a930,a866,a738,a482]
def a995 := nextNode [0,1,5,6,7,8,9] #[a994,a993,a994,a931,a867,a739,a483]
def a996 := nextNode [2,5,6,7,8,9] #[a992,a964,a932,a868,a740,a484]
def a997 := nextNode [0,2,5,6,7,8,9] #[a996,a993,a996,a933,a869,a741,a485]
set_option maxRecDepth 100000 in
def a999 := sealNode (nextNode [0,1,2,5,6,7,8,9] #[a997,a997,a995,a997,a997,a871,a743,a487]) [(31212,-900),(32368,-3888),(34680,3024),(35152,-4500),(35802,-575),(37128,-3564),(38896,8640),(39780,3132),(41067,-400),(42588,-3198),(44200,-2880),(44616,3660),(44982,315),(45441,375),(45630,2519),(46648,1944),(47124,3132),(47320,6120),(48195,-275),(49368,-3456),(49980,-3348),(50490,-1940),(50700,-3580),(51597,240),(52360,-864),(53508,1701),(53550,1116),(54054,-247),(56056,-3780),(56100,1440),(56628,-44),(57330,-1044),(57375,80),(57915,305),(59500,576),(60060,3288),(61425,-261),(62920,-2688),(63700,-1512),(63750,-320),(64350,-1636),(64827,-36),(67228,-243),(67914,-54),(68250,1140),(68607,-195),(71148,-1404),(71500,1472),(71874,-12),(72030,162),(72765,146),(73125,48),(74536,1728),(75460,1188),(76230,1056),(77175,9),(79860,64),(80850,-648),(81250,-192),(81675,-4),(84700,-1008),(85750,-36),(86625,-32),(90750,16),(96250,128)] (by decide +kernel)
def a1000 := nextNode [3,5,6,7,8,9] #[a992,a968,a936,a872,a744,a488]
def a1001 := nextNode [0,3,5,6,7,8,9] #[a1000,a993,a1000,a937,a873,a745,a489]
set_option maxRecDepth 100000 in
def a1003 := sealNode (nextNode [0,1,3,5,6,7,8,9] #[a1001,a1001,a995,a1001,a1001,a875,a747,a491]) [(20808,1080),(23120,-2592),(23868,-60),(24752,3240),(26520,-576),(27378,-20),(28392,360),(28917,250),(29744,-3600),(29988,1674),(30294,-400),(30420,118),(31416,-5400),(32130,-1260),(32912,3456),(33320,-648),(33660,1728),(33800,-120),(34398,-114),(34425,-100),(34749,-300),(35672,-810),(35700,432),(36036,-2070),(36855,50),(37400,576),(37752,2784),(38220,720),(38250,496),(38610,1892),(40040,3024),(40950,-258),(42500,-384),(42900,-2720),(43659,-40),(43875,4),(45276,-270),(45500,264),(45738,2),(46305,48),(47432,432),(47916,-16),(48020,324),(48510,252),(48750,-16),(49005,210),(50820,1488),(51450,-216),(51975,-142),(53240,-1920),(53900,-1296),(54450,-1120),(55125,-12),(57750,632),(60500,992),(61250,48),(61875,32),(68750,-128)] (by decide +kernel)
def a1007 := nextNode [0,1,2,3,5,6,7,8,9] #[a1003,a1003,a1003,a999,a1003,a1003,a1003,a751,a495]
def a1008 := nextNode [4,5,6,7,8,9] #[a992,a976,a944,a880,a752,a496]
def a1009 := nextNode [0,4,5,6,7,8,9] #[a1008,a993,a1008,a945,a881,a753,a497]
set_option maxRecDepth 100000 in
def a1011 := sealNode (nextNode [0,1,4,5,6,7,8,9] #[a1009,a1009,a995,a1009,a1009,a883,a755,a499]) [(13872,-1296),(15912,72),(17680,2160),(18252,24),(18928,-2700),(19278,-225),(19992,-1296),(20196,-120),(20280,-120),(20655,125),(20944,2592),(21420,1944),(22113,-200),(22440,-720),(22932,-1494),(22950,-740),(23166,-40),(23800,-2160),(24024,1548),(24570,1231),(25480,2700),(25500,960),(25740,224),(26325,-5),(27300,-1716),(27783,60),(28600,-144),(28812,405),(29106,-3),(29250,28),(30184,-648),(30492,24),(30870,-270),(31185,75),(32340,576),(32500,-32),(32670,24),(33075,-79),(33880,-576),(34300,-432),(34650,-432),(36300,-128),(36750,348),(37125,8),(38500,528),(39375,16),(41250,-32),(43750,-64)] (by decide +kernel)
def a1015 := nextNode [0,1,2,4,5,6,7,8,9] #[a1011,a1011,a1011,a999,a1011,a1011,a1011,a759,a503]
def a1023 := nextNode [0,1,2,3,4,5,6,7,8,9] #[a1015,a1015,a1015,a1015,a1007,a1015,a1015,a1015,a1015,a511]
def a1024 := nextNode (entry := sylEntry 6) (k := 0) [10] #[]
def a1025 := nextNode [0,10] #[a1024,a1024]
def a1026 := nextNode [1,10] #[a1024,a1024]
def a1027 := nextNode [0,1,10] #[a1026,a1025,a1026]
def a1028 := nextNode (entry := sylEntry 6) (k := 1) [2,10] #[]
def a1029 := nextNode [0,2,10] #[a1028,a1025,a1028]
def a1030 := nextNode [1,2,10] #[a1028,a1026,a1028]
def a1031 := nextNode [0,1,2,10] #[a1030,a1029,a1027,a1030]
def a1032 := nextNode (entry := sylEntry 6) (k := 1) [3,10] #[]
def a1033 := nextNode [0,3,10] #[a1032,a1032,a1032]
def a1034 := nextNode [1,3,10] #[a1032,a1032,a1032]
def a1035 := nextNode [0,1,3,10] #[a1034,a1033,a1027,a1034]
def a1036 := nextNode [2,3,10] #[a1032,a1032,a1032]
def a1037 := nextNode [0,2,3,10] #[a1036,a1033,a1029,a1036]
def a1038 := nextNode [1,2,3,10] #[a1036,a1034,a1030,a1036]
def a1039 := nextNode [0,1,2,3,10] #[a1038,a1037,a1035,a1031,a1038]
def a1056 := nextNode [5,10] #[a1024,a1024]
def a1057 := nextNode [0,5,10] #[a1056,a1025,a1056]
def a1058 := nextNode [1,5,10] #[a1056,a1026,a1056]
def a1059 := nextNode [0,1,5,10] #[a1058,a1057,a1027,a1058]
def a1060 := nextNode [2,5,10] #[a1056,a1028,a1056]
def a1061 := nextNode [0,2,5,10] #[a1060,a1057,a1029,a1060]
def a1062 := nextNode [1,2,5,10] #[a1060,a1058,a1030,a1060]
def a1063 := nextNode [0,1,2,5,10] #[a1062,a1061,a1059,a1031,a1062]
def a1064 := nextNode [3,5,10] #[a1032,a1032,a1032]
def a1065 := nextNode [0,3,5,10] #[a1064,a1057,a1033,a1064]
def a1066 := nextNode [1,3,5,10] #[a1064,a1058,a1034,a1064]
def a1067 := nextNode [0,1,3,5,10] #[a1066,a1065,a1059,a1035,a1066]
def a1068 := nextNode [2,3,5,10] #[a1064,a1060,a1036,a1064]
def a1069 := nextNode [0,2,3,5,10] #[a1068,a1065,a1061,a1037,a1068]
def a1070 := nextNode [1,2,3,5,10] #[a1068,a1066,a1062,a1038,a1068]
def a1071 := nextNode [0,1,2,3,5,10] #[a1070,a1069,a1067,a1063,a1039,a47]
def a1088 := nextNode [6,10] #[a1024,a1024]
def a1089 := nextNode [0,6,10] #[a1088,a1025,a1088]
def a1090 := nextNode [1,6,10] #[a1088,a1026,a1088]
def a1091 := nextNode [0,1,6,10] #[a1090,a1089,a1027,a1090]
def a1092 := nextNode [2,6,10] #[a1088,a1028,a1088]
def a1093 := nextNode [0,2,6,10] #[a1092,a1089,a1029,a1092]
def a1094 := nextNode [1,2,6,10] #[a1092,a1090,a1030,a1092]
def a1095 := nextNode [0,1,2,6,10] #[a1094,a1093,a1091,a1031,a1094]
def a1096 := nextNode [3,6,10] #[a1032,a1032,a1032]
def a1097 := nextNode [0,3,6,10] #[a1096,a1089,a1033,a1096]
def a1098 := nextNode [1,3,6,10] #[a1096,a1090,a1034,a1096]
def a1099 := nextNode [0,1,3,6,10] #[a1098,a1097,a1091,a1035,a1098]
def a1100 := nextNode [2,3,6,10] #[a1096,a1092,a1036,a1096]
def a1101 := nextNode [0,2,3,6,10] #[a1100,a1097,a1093,a1037,a1100]
def a1102 := nextNode [1,2,3,6,10] #[a1100,a1098,a1094,a1038,a1100]
def a1120 := nextNode [5,6,10] #[a1088,a1056,a1088]
def a1121 := nextNode [0,5,6,10] #[a1120,a1089,a1057,a1120]
def a1122 := nextNode [1,5,6,10] #[a1120,a1090,a1058,a1120]
def a1123 := nextNode [0,1,5,6,10] #[a1122,a1121,a1091,a1059,a1122]
def a1124 := nextNode [2,5,6,10] #[a1120,a1092,a1060,a1120]
def a1125 := nextNode [0,2,5,6,10] #[a1124,a1121,a1093,a1061,a1124]
def a1126 := nextNode [1,2,5,6,10] #[a1124,a1122,a1094,a1062,a1124]
def a1127 := nextNode [0,1,2,5,6,10] #[a1126,a1125,a1123,a1095,a1063,a103]
def a1128 := nextNode [3,5,6,10] #[a1120,a1096,a1064,a1120]
def a1129 := nextNode [0,3,5,6,10] #[a1128,a1121,a1097,a1065,a1128]
def a1130 := nextNode [1,3,5,6,10] #[a1128,a1122,a1098,a1066,a1128]
def a1131 := nextNode [0,1,3,5,6,10] #[a1130,a1129,a1123,a1099,a1067,a107]
def a1132 := nextNode [2,3,5,6,10] #[a1128,a1124,a1100,a1068,a1128]
def a1133 := nextNode [0,2,3,5,6,10] #[a1132,a1129,a1125,a1101,a1069,a109]
def a1134 := nextNode [1,2,3,5,6,10] #[a1132,a1130,a1126,a1102,a1070,a110]
def a1135 := nextNode [0,1,2,3,5,6,10] #[a1134,a1133,a1131,a1127,a1134,a1071,a111]
def a1152 := nextNode (entry := sylEntry 6) (k := 1) [7,10] #[]
def a1153 := nextNode [0,7,10] #[a1152,a1025,a1152]
def a1154 := nextNode [1,7,10] #[a1152,a1026,a1152]
def a1155 := nextNode [0,1,7,10] #[a1154,a1153,a1027,a1154]
def a1156 := nextNode [2,7,10] #[a1152,a1028,a1152]
def a1157 := nextNode [0,2,7,10] #[a1156,a1153,a1029,a1156]
def a1158 := nextNode [1,2,7,10] #[a1156,a1154,a1030,a1156]
def a1159 := nextNode [0,1,2,7,10] #[a1158,a1157,a1155,a1031,a1158]
def a1160 := nextNode [3,7,10] #[a1032,a1032,a1032]
def a1161 := nextNode [0,3,7,10] #[a1160,a1153,a1033,a1160]
def a1162 := nextNode [1,3,7,10] #[a1160,a1154,a1034,a1160]
def a1163 := nextNode [0,1,3,7,10] #[a1162,a1161,a1155,a1035,a1162]
def a1164 := nextNode [2,3,7,10] #[a1160,a1156,a1036,a1160]
def a1165 := nextNode [0,2,3,7,10] #[a1164,a1161,a1157,a1037,a1164]
def a1184 := nextNode [5,7,10] #[a1152,a1056,a1152]
def a1185 := nextNode [0,5,7,10] #[a1184,a1153,a1057,a1184]
def a1186 := nextNode [1,5,7,10] #[a1184,a1154,a1058,a1184]
def a1187 := nextNode [0,1,5,7,10] #[a1186,a1185,a1155,a1059,a1186]
def a1188 := nextNode [2,5,7,10] #[a1184,a1156,a1060,a1184]
def a1189 := nextNode [0,2,5,7,10] #[a1188,a1185,a1157,a1061,a1188]
def a1190 := nextNode [1,2,5,7,10] #[a1188,a1186,a1158,a1062,a1188]
def a1191 := nextNode [0,1,2,5,7,10] #[a1190,a1189,a1187,a1159,a1063,a167]
def a1192 := nextNode [3,5,7,10] #[a1184,a1160,a1064,a1184]
def a1193 := nextNode [0,3,5,7,10] #[a1192,a1185,a1161,a1065,a1192]
def a1194 := nextNode [1,3,5,7,10] #[a1192,a1186,a1162,a1066,a1192]
def a1195 := nextNode [0,1,3,5,7,10] #[a1194,a1193,a1187,a1163,a1067,a171]
def a1196 := nextNode [2,3,5,7,10] #[a1192,a1188,a1164,a1068,a1192]
def a1197 := nextNode [0,2,3,5,7,10] #[a1196,a1193,a1189,a1165,a1069,a173]
def a1216 := nextNode [6,7,10] #[a1152,a1088,a1152]
def a1217 := nextNode [0,6,7,10] #[a1216,a1153,a1089,a1216]
def a1218 := nextNode [1,6,7,10] #[a1216,a1154,a1090,a1216]
def a1219 := nextNode [0,1,6,7,10] #[a1218,a1217,a1155,a1091,a1218]
def a1220 := nextNode [2,6,7,10] #[a1216,a1156,a1092,a1216]
def a1221 := nextNode [0,2,6,7,10] #[a1220,a1217,a1157,a1093,a1220]
def a1222 := nextNode [1,2,6,7,10] #[a1220,a1218,a1158,a1094,a1220]
def a1224 := nextNode [3,6,7,10] #[a1216,a1160,a1096,a1216]
def a1225 := nextNode [0,3,6,7,10] #[a1224,a1217,a1161,a1097,a1224]
def a1226 := nextNode [1,3,6,7,10] #[a1224,a1218,a1162,a1098,a1224]
def a1228 := nextNode [2,3,6,7,10] #[a1224,a1220,a1164,a1100,a1224]
def a1248 := nextNode [5,6,7,10] #[a1216,a1184,a1120,a1216]
def a1249 := nextNode [0,5,6,7,10] #[a1248,a1217,a1185,a1121,a1248]
def a1250 := nextNode [1,5,6,7,10] #[a1248,a1218,a1186,a1122,a1248]
def a1251 := nextNode [0,1,5,6,7,10] #[a1250,a1249,a1219,a1187,a1123,a227]
def a1252 := nextNode [2,5,6,7,10] #[a1248,a1220,a1188,a1124,a1248]
def a1253 := nextNode [0,2,5,6,7,10] #[a1252,a1249,a1221,a1189,a1125,a229]
def a1254 := nextNode [1,2,5,6,7,10] #[a1252,a1250,a1222,a1190,a1126,a230]
def a1255 := nextNode [0,1,2,5,6,7,10] #[a1254,a1253,a1251,a1254,a1191,a1127,a231]
def a1256 := nextNode [3,5,6,7,10] #[a1248,a1224,a1192,a1128,a1248]
def a1257 := nextNode [0,3,5,6,7,10] #[a1256,a1249,a1225,a1193,a1129,a233]
def a1258 := nextNode [1,3,5,6,7,10] #[a1256,a1250,a1226,a1194,a1130,a234]
def a1259 := nextNode [0,1,3,5,6,7,10] #[a1258,a1257,a1251,a1258,a1195,a1131,a235]
def a1260 := nextNode [2,3,5,6,7,10] #[a1256,a1252,a1228,a1196,a1132,a236]
def a1261 := nextNode [0,2,3,5,6,7,10] #[a1260,a1257,a1253,a1260,a1197,a1133,a237]
set_option maxRecDepth 100000 in
def a1263 := sealNode (nextNode [0,1,2,3,5,6,7,10] #[a1261,a1261,a1259,a1255,a1261,a1261,a1135,a239]) [(20808,216),(23120,-432),(23868,-12),(24752,540),(26520,-156),(27378,-4),(28392,135),(28917,50),(29744,-600),(29988,333),(30294,-80),(30420,23),(31416,-1116),(32130,-238),(32912,576),(33660,340),(33800,-20),(34398,-38),(34425,-25),(34749,-60),(35672,-270),(36036,-404),(36855,18),(37400,192),(37752,544),(38220,249),(38250,124),(38610,386),(40040,504),(40950,-92),(42500,-96),(42900,-572),(43659,-20),(43875,1),(45276,-135),(45500,88),(45738,1),(46305,16),(47432,216),(47916,-8),(48020,108),(48510,114),(48750,-4),(49005,51),(50820,360),(51450,-72),(51975,-35),(53240,-448),(53900,-360),(54450,-272),(55125,-4),(57750,156),(60500,240),(61250,16),(61875,8),(68750,-32)] (by decide +kernel)
def a1280 := nextNode (entry := sylEntry 6) (k := 1) [8,10] #[]
def a1281 := nextNode [0,8,10] #[a1280,a1280,a1280]
def a1282 := nextNode [1,8,10] #[a1280,a1280,a1280]
def a1283 := nextNode [0,1,8,10] #[a1282,a1281,a1027,a1282]
def a1284 := nextNode [2,8,10] #[a1280,a1280,a1280]
def a1285 := nextNode [0,2,8,10] #[a1284,a1281,a1029,a1284]
def a1286 := nextNode [1,2,8,10] #[a1284,a1282,a1030,a1284]
def a1287 := nextNode [0,1,2,8,10] #[a1286,a1285,a1283,a1031,a1286]
def a1288 := nextNode (entry := sylEntry 6) (k := 2) [3,8,10] #[]
def a1289 := nextNode [0,3,8,10] #[a1288,a1281,a1033,a1288]
def a1290 := nextNode [1,3,8,10] #[a1288,a1282,a1034,a1288]
def a1291 := nextNode [0,1,3,8,10] #[a1290,a1289,a1283,a1035,a1290]
def a1312 := nextNode [5,8,10] #[a1280,a1280,a1280]
def a1313 := nextNode [0,5,8,10] #[a1312,a1281,a1057,a1312]
def a1314 := nextNode [1,5,8,10] #[a1312,a1282,a1058,a1312]
def a1315 := nextNode [0,1,5,8,10] #[a1314,a1313,a1283,a1059,a1314]
def a1316 := nextNode [2,5,8,10] #[a1312,a1284,a1060,a1312]
def a1317 := nextNode [0,2,5,8,10] #[a1316,a1313,a1285,a1061,a1316]
def a1318 := nextNode [1,2,5,8,10] #[a1316,a1314,a1286,a1062,a1316]
def a1319 := nextNode [0,1,2,5,8,10] #[a1318,a1317,a1315,a1287,a1063,a295]
def a1320 := nextNode [3,5,8,10] #[a1312,a1288,a1064,a1312]
def a1321 := nextNode [0,3,5,8,10] #[a1320,a1313,a1289,a1065,a1320]
def a1322 := nextNode [1,3,5,8,10] #[a1320,a1314,a1290,a1066,a1320]
def a1323 := nextNode [0,1,3,5,8,10] #[a1322,a1321,a1315,a1291,a1067,a299]
def a1344 := nextNode [6,8,10] #[a1280,a1280,a1280]
def a1345 := nextNode [0,6,8,10] #[a1344,a1281,a1089,a1344]
def a1346 := nextNode [1,6,8,10] #[a1344,a1282,a1090,a1344]
def a1347 := nextNode [0,1,6,8,10] #[a1346,a1345,a1283,a1091,a1346]
def a1348 := nextNode [2,6,8,10] #[a1344,a1284,a1092,a1344]
def a1349 := nextNode [0,2,6,8,10] #[a1348,a1345,a1285,a1093,a1348]
def a1350 := nextNode [1,2,6,8,10] #[a1348,a1346,a1286,a1094,a1348]
def a1352 := nextNode [3,6,8,10] #[a1344,a1288,a1096,a1344]
def a1353 := nextNode [0,3,6,8,10] #[a1352,a1345,a1289,a1097,a1352]
def a1354 := nextNode [1,3,6,8,10] #[a1352,a1346,a1290,a1098,a1352]
def a1376 := nextNode [5,6,8,10] #[a1344,a1312,a1120,a1344]
def a1377 := nextNode [0,5,6,8,10] #[a1376,a1345,a1313,a1121,a1376]
def a1378 := nextNode [1,5,6,8,10] #[a1376,a1346,a1314,a1122,a1376]
def a1379 := nextNode [0,1,5,6,8,10] #[a1378,a1377,a1347,a1315,a1123,a355]
def a1380 := nextNode [2,5,6,8,10] #[a1376,a1348,a1316,a1124,a1376]
def a1381 := nextNode [0,2,5,6,8,10] #[a1380,a1377,a1349,a1317,a1125,a357]
def a1382 := nextNode [1,2,5,6,8,10] #[a1380,a1378,a1350,a1318,a1126,a358]
def a1383 := nextNode [0,1,2,5,6,8,10] #[a1382,a1381,a1379,a1382,a1319,a1127,a359]
def a1384 := nextNode [3,5,6,8,10] #[a1376,a1352,a1320,a1128,a1376]
def a1385 := nextNode [0,3,5,6,8,10] #[a1384,a1377,a1353,a1321,a1129,a361]
def a1386 := nextNode [1,3,5,6,8,10] #[a1384,a1378,a1354,a1322,a1130,a362]
def a1387 := nextNode [0,1,3,5,6,8,10] #[a1386,a1385,a1379,a1386,a1323,a1131,a363]
def a1408 := nextNode [7,8,10] #[a1280,a1280,a1280]
def a1409 := nextNode [0,7,8,10] #[a1408,a1281,a1153,a1408]
def a1410 := nextNode [1,7,8,10] #[a1408,a1282,a1154,a1408]
def a1411 := nextNode [0,1,7,8,10] #[a1410,a1409,a1283,a1155,a1410]
def a1412 := nextNode [2,7,8,10] #[a1408,a1284,a1156,a1408]
def a1413 := nextNode [0,2,7,8,10] #[a1412,a1409,a1285,a1157,a1412]
def a1416 := nextNode [3,7,8,10] #[a1408,a1288,a1160,a1408]
def a1417 := nextNode [0,3,7,8,10] #[a1416,a1409,a1289,a1161,a1416]
def a1440 := nextNode [5,7,8,10] #[a1408,a1312,a1184,a1408]
def a1441 := nextNode [0,5,7,8,10] #[a1440,a1409,a1313,a1185,a1440]
def a1442 := nextNode [1,5,7,8,10] #[a1440,a1410,a1314,a1186,a1440]
def a1443 := nextNode [0,1,5,7,8,10] #[a1442,a1441,a1411,a1315,a1187,a419]
def a1444 := nextNode [2,5,7,8,10] #[a1440,a1412,a1316,a1188,a1440]
def a1445 := nextNode [0,2,5,7,8,10] #[a1444,a1441,a1413,a1317,a1189,a421]
def a1448 := nextNode [3,5,7,8,10] #[a1440,a1416,a1320,a1192,a1440]
def a1449 := nextNode [0,3,5,7,8,10] #[a1448,a1441,a1417,a1321,a1193,a425]
def a1472 := nextNode [6,7,8,10] #[a1408,a1344,a1216,a1408]
def a1473 := nextNode [0,6,7,8,10] #[a1472,a1409,a1345,a1217,a1472]
def a1474 := nextNode [1,6,7,8,10] #[a1472,a1410,a1346,a1218,a1472]
def a1476 := nextNode [2,6,7,8,10] #[a1472,a1412,a1348,a1220,a1472]
def a1480 := nextNode [3,6,7,8,10] #[a1472,a1416,a1352,a1224,a1472]
def a1504 := nextNode [5,6,7,8,10] #[a1472,a1440,a1376,a1248,a1472]
def a1505 := nextNode [0,5,6,7,8,10] #[a1504,a1473,a1441,a1377,a1249,a481]
def a1506 := nextNode [1,5,6,7,8,10] #[a1504,a1474,a1442,a1378,a1250,a482]
def a1507 := nextNode [0,1,5,6,7,8,10] #[a1506,a1505,a1506,a1443,a1379,a1251,a483]
def a1508 := nextNode [2,5,6,7,8,10] #[a1504,a1476,a1444,a1380,a1252,a484]
def a1509 := nextNode [0,2,5,6,7,8,10] #[a1508,a1505,a1508,a1445,a1381,a1253,a485]
set_option maxRecDepth 100000 in
def a1511 := sealNode (nextNode [0,1,2,5,6,7,8,10] #[a1509,a1509,a1507,a1509,a1509,a1383,a1255,a487]) [(20808,-1080),(23120,2592),(23868,60),(24752,-3240),(26520,576),(27378,20),(28392,-360),(28917,-250),(29744,3600),(29988,-1674),(30294,400),(30420,-118),(31416,5400),(32130,1260),(32912,-3456),(33320,648),(33660,-1728),(33800,120),(34398,114),(34425,100),(34749,300),(35672,810),(35700,-432),(36036,2070),(36855,-50),(37400,-576),(37752,-2784),(38220,-720),(38250,-496),(38610,-1892),(40040,-3024),(40950,258),(42500,384),(42900,2720),(43659,40),(43875,-4),(45276,270),(45500,-264),(45738,-2),(46305,-48),(47432,-432),(47916,16),(48020,-324),(48510,-252),(48750,16),(49005,-210),(50820,-1488),(51450,216),(51975,142),(53240,1920),(53900,1296),(54450,1120),(55125,12),(57750,-632),(60500,-992),(61250,-48),(61875,-32),(68750,128)] (by decide +kernel)
def a1512 := nextNode [3,5,6,7,8,10] #[a1504,a1480,a1448,a1384,a1256,a488]
def a1513 := nextNode [0,3,5,6,7,8,10] #[a1512,a1505,a1512,a1449,a1385,a1257,a489]
set_option maxRecDepth 100000 in
def a1515 := sealNode (nextNode [0,1,3,5,6,7,8,10] #[a1513,a1513,a1507,a1513,a1513,a1387,a1259,a491]) [(13872,1296),(15912,-972),(18252,1),(19278,225),(19992,1620),(20196,-420),(20280,660),(20655,-125),(20944,-5184),(21420,-1836),(22440,2592),(22950,740),(23166,30),(23800,1728),(24024,-36),(24570,-169),(25168,2880),(25480,-1188),(25500,-960),(25740,164),(26325,85),(27300,1164),(28600,-1920),(29106,45),(29250,-420),(29403,225),(30184,324),(30492,1572),(31185,-265),(31944,-2112),(32340,-1980),(32500,320),(32670,-1208),(33075,64),(33880,1152),(34300,432),(34650,1284),(36300,1104),(36750,-288),(37125,32),(38500,-576),(39375,-16),(41250,-128),(43750,64)] (by decide +kernel)
def a1519 := nextNode [0,1,2,3,5,6,7,8,10] #[a1515,a1515,a1515,a1511,a1515,a1515,a1515,a1263,a495]
def a1536 := nextNode (entry := sylEntry 6) (k := 1) [9,10] #[]
def a1537 := nextNode [0,9,10] #[a1536,a1536,a1536]
def a1538 := nextNode [1,9,10] #[a1536,a1536,a1536]
def a1539 := nextNode [0,1,9,10] #[a1538,a1537,a1538,a1538]
def a1540 := nextNode [2,9,10] #[a1536,a1536,a1536]
def a1541 := nextNode [0,2,9,10] #[a1540,a1537,a1540,a1540]
def a1542 := nextNode [1,2,9,10] #[a1540,a1538,a1540,a1540]
def a1543 := nextNode [0,1,2,9,10] #[a1542,a1541,a1539,a1031,a1542]
def a1568 := nextNode [5,9,10] #[a1536,a1536,a1536]
def a1569 := nextNode [0,5,9,10] #[a1568,a1537,a1568,a1568]
def a1570 := nextNode [1,5,9,10] #[a1568,a1538,a1568,a1568]
def a1571 := nextNode [0,1,5,9,10] #[a1570,a1569,a1539,a1059,a1570]
def a1572 := nextNode [2,5,9,10] #[a1568,a1540,a1568,a1568]
def a1573 := nextNode [0,2,5,9,10] #[a1572,a1569,a1541,a1061,a1572]
def a1574 := nextNode [1,2,5,9,10] #[a1572,a1570,a1542,a1062,a1572]
def a1575 := nextNode [0,1,2,5,9,10] #[a1574,a1573,a1571,a1543,a1063,a551]
def a1600 := nextNode [6,9,10] #[a1536,a1536,a1536]
def a1601 := nextNode [0,6,9,10] #[a1600,a1537,a1600,a1600]
def a1602 := nextNode [1,6,9,10] #[a1600,a1538,a1600,a1600]
def a1603 := nextNode [0,1,6,9,10] #[a1602,a1601,a1539,a1091,a1602]
def a1604 := nextNode [2,6,9,10] #[a1600,a1540,a1600,a1600]
def a1605 := nextNode [0,2,6,9,10] #[a1604,a1601,a1541,a1093,a1604]
def a1606 := nextNode [1,2,6,9,10] #[a1604,a1602,a1542,a1094,a1604]
def a1632 := nextNode [5,6,9,10] #[a1600,a1568,a1600,a1600]
def a1633 := nextNode [0,5,6,9,10] #[a1632,a1601,a1569,a1121,a1632]
def a1634 := nextNode [1,5,6,9,10] #[a1632,a1602,a1570,a1122,a1632]
def a1635 := nextNode [0,1,5,6,9,10] #[a1634,a1633,a1603,a1571,a1123,a611]
def a1636 := nextNode [2,5,6,9,10] #[a1632,a1604,a1572,a1124,a1632]
def a1637 := nextNode [0,2,5,6,9,10] #[a1636,a1633,a1605,a1573,a1125,a613]
def a1638 := nextNode [1,2,5,6,9,10] #[a1636,a1634,a1606,a1574,a1126,a614]
def a1639 := nextNode [0,1,2,5,6,9,10] #[a1638,a1637,a1635,a1638,a1575,a1127,a615]
def a1664 := nextNode [7,9,10] #[a1536,a1536,a1536]
def a1665 := nextNode [0,7,9,10] #[a1664,a1537,a1664,a1664]
def a1666 := nextNode [1,7,9,10] #[a1664,a1538,a1664,a1664]
def a1667 := nextNode [0,1,7,9,10] #[a1666,a1665,a1539,a1155,a1666]
def a1668 := nextNode [2,7,9,10] #[a1664,a1540,a1664,a1664]
def a1669 := nextNode [0,2,7,9,10] #[a1668,a1665,a1541,a1157,a1668]
def a1696 := nextNode [5,7,9,10] #[a1664,a1568,a1664,a1664]
def a1697 := nextNode [0,5,7,9,10] #[a1696,a1665,a1569,a1185,a1696]
def a1698 := nextNode [1,5,7,9,10] #[a1696,a1666,a1570,a1186,a1696]
def a1699 := nextNode [0,1,5,7,9,10] #[a1698,a1697,a1667,a1571,a1187,a675]
def a1700 := nextNode [2,5,7,9,10] #[a1696,a1668,a1572,a1188,a1696]
def a1701 := nextNode [0,2,5,7,9,10] #[a1700,a1697,a1669,a1573,a1189,a677]
def a1728 := nextNode [6,7,9,10] #[a1664,a1600,a1664,a1664]
def a1729 := nextNode [0,6,7,9,10] #[a1728,a1665,a1601,a1217,a1728]
def a1730 := nextNode [1,6,7,9,10] #[a1728,a1666,a1602,a1218,a1728]
def a1732 := nextNode [2,6,7,9,10] #[a1728,a1668,a1604,a1220,a1728]
def a1760 := nextNode [5,6,7,9,10] #[a1728,a1696,a1632,a1248,a1728]
def a1761 := nextNode [0,5,6,7,9,10] #[a1760,a1729,a1697,a1633,a1249,a737]
def a1762 := nextNode [1,5,6,7,9,10] #[a1760,a1730,a1698,a1634,a1250,a738]
def a1763 := nextNode [0,1,5,6,7,9,10] #[a1762,a1761,a1762,a1699,a1635,a1251,a739]
def a1764 := nextNode [2,5,6,7,9,10] #[a1760,a1732,a1700,a1636,a1252,a740]
def a1765 := nextNode [0,2,5,6,7,9,10] #[a1764,a1761,a1764,a1701,a1637,a1253,a741]
set_option maxRecDepth 100000 in
def a1767 := sealNode (nextNode [0,1,2,5,6,7,9,10] #[a1765,a1765,a1763,a1765,a1765,a1639,a1255,a743]) [(13872,-1296),(15912,72),(17680,2160),(18252,24),(18928,-2700),(19278,-225),(19992,-1296),(20196,-120),(20280,-120),(20655,125),(20944,2592),(21420,1944),(22113,-200),(22440,-720),(22932,-1494),(22950,-740),(23166,-40),(23800,-2160),(24024,1548),(24570,1231),(25480,2700),(25500,960),(25740,224),(26325,-5),(27300,-1716),(27783,60),(28600,-144),(28812,405),(29106,-3),(29250,28),(30184,-648),(30492,24),(30870,-270),(31185,75),(32340,576),(32500,-32),(32670,24),(33075,-79),(33880,-576),(34300,-432),(34650,-432),(36300,-128),(36750,348),(37125,8),(38500,528),(39375,16),(41250,-32),(43750,-64)] (by decide +kernel)
def a1792 := nextNode (entry := sylEntry 6) (k := 2) [8,9,10] #[]
def a1793 := nextNode [0,8,9,10] #[a1792,a1537,a1792,a1792]
def a1794 := nextNode [1,8,9,10] #[a1792,a1538,a1792,a1792]
def a1795 := nextNode [0,1,8,9,10] #[a1794,a1793,a1539,a1283,a1794]
def a1824 := nextNode [5,8,9,10] #[a1792,a1568,a1792,a1792]
def a1825 := nextNode [0,5,8,9,10] #[a1824,a1793,a1569,a1313,a1824]
def a1826 := nextNode [1,5,8,9,10] #[a1824,a1794,a1570,a1314,a1824]
def a1827 := nextNode [0,1,5,8,9,10] #[a1826,a1825,a1795,a1571,a1315,a803]
def a1856 := nextNode [6,8,9,10] #[a1792,a1600,a1792,a1792]
def a1857 := nextNode [0,6,8,9,10] #[a1856,a1793,a1601,a1345,a1856]
def a1858 := nextNode [1,6,8,9,10] #[a1856,a1794,a1602,a1346,a1856]
def a1888 := nextNode [5,6,8,9,10] #[a1856,a1824,a1632,a1376,a1856]
def a1889 := nextNode [0,5,6,8,9,10] #[a1888,a1857,a1825,a1633,a1377,a865]
def a1890 := nextNode [1,5,6,8,9,10] #[a1888,a1858,a1826,a1634,a1378,a866]
def a1891 := nextNode [0,1,5,6,8,9,10] #[a1890,a1889,a1890,a1827,a1635,a1379,a867]
def a1920 := nextNode [7,8,9,10] #[a1792,a1664,a1792,a1792]
def a1921 := nextNode [0,7,8,9,10] #[a1920,a1793,a1665,a1409,a1920]
def a1952 := nextNode [5,7,8,9,10] #[a1920,a1824,a1696,a1440,a1920]
def a1953 := nextNode [0,5,7,8,9,10] #[a1952,a1921,a1825,a1697,a1441,a929]
def a1984 := nextNode [6,7,8,9,10] #[a1920,a1856,a1728,a1472,a1920]
def a2016 := nextNode [5,6,7,8,9,10] #[a1984,a1952,a1888,a1760,a1504,a992]
def a2017 := nextNode [0,5,6,7,8,9,10] #[a2016,a2016,a1953,a1889,a1761,a1505,a993]
set_option maxRecDepth 100000 in
def a2019 := sealNode (nextNode [0,1,5,6,7,8,9,10] #[a2017,a2017,a2017,a2017,a1891,a1763,a1507,a995]) [(9248,46656),(10608,-34992),(12168,36),(12393,-3125),(12852,-24300),(13328,-23328),(13464,28080),(13520,23760),(13770,22500),(14280,68688),(14742,150),(14960,-51840),(15288,-972),(15300,-43200),(15444,-120),(15795,2125),(16016,19440),(16380,16092),(17000,13824),(17160,-18864),(17550,-13380),(18200,-31536),(18522,405),(18711,1625),(19208,2916),(19404,11448),(19500,19008),(19602,100),(19845,-1425),(20328,-14256),(20580,-11340),(20790,-8940),(21560,1296),(21780,-288),(22050,6372),(22275,-1600),(23100,-2592),(23625,1360),(24200,14400),(24500,6912),(24750,8576),(26250,-5952),(27500,-7680),(28125,-256),(31250,1024)] (by decide +kernel)
def a2023 := nextNode [0,1,2,5,6,7,8,9,10] #[a2019,a2019,a2019,a2019,a2019,a2019,a1767,a1511,a999]
def a2031 := nextNode [0,1,2,3,5,6,7,8,9,10] #[a2023,a2023,a2023,a2023,a2023,a2023,a2023,a2023,a1519,a1007]
def a2047 := nextNode [0,1,2,3,4,5,6,7,8,9,10] #[a2031,a2031,a2031,a2031,a2031,a2031,a2031,a2031,a2031,a2031,a1023]
def root := a2047
end N6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked6 : validAfter 0 N6.root.terms = true ∧ N6.root.terms.length = 246 := by decide +kernel
theorem degree6 : monomialCount 6 = 246 := by
  have hroot : N6.root.terms = numericMinor 6 := finalNode N6.root (by decide)
  rw [← root_numeric_eq 6 (by decide) (by decide), ← hroot, support_card_of_valid _ checked6.1, checked6.2]
namespace N7
def a0 := firstNode (sylEntry 7)
def a1 := nextNode [0] #[a0]
def a2 := nextNode (entry := sylEntry 7) (k := 0) [1] #[]
def a3 := nextNode [0,1] #[a2,a1]
def a4 := nextNode (entry := sylEntry 7) (k := 0) [2] #[]
def a5 := nextNode [0,2] #[a4,a4]
def a6 := nextNode [1,2] #[a4,a4]
def a7 := nextNode [0,1,2] #[a6,a5,a3]
def a8 := nextNode (entry := sylEntry 7) (k := 0) [3] #[]
def a9 := nextNode [0,3] #[a8,a8]
def a10 := nextNode [1,3] #[a8,a8]
def a11 := nextNode [0,1,3] #[a10,a9,a10]
def a12 := nextNode (entry := sylEntry 7) (k := 1) [2,3] #[]
def a13 := nextNode [0,2,3] #[a12,a9,a12]
def a14 := nextNode [1,2,3] #[a12,a10,a12]
def a15 := nextNode [0,1,2,3] #[a14,a13,a11,a7]
def a16 := nextNode (entry := sylEntry 7) (k := 0) [4] #[]
def a17 := nextNode [0,4] #[a16,a16]
def a18 := nextNode [1,4] #[a16,a16]
def a19 := nextNode [0,1,4] #[a18,a17,a18]
def a20 := nextNode (entry := sylEntry 7) (k := 1) [2,4] #[]
def a21 := nextNode [0,2,4] #[a20,a17,a20]
def a22 := nextNode [1,2,4] #[a20,a18,a20]
def a23 := nextNode [0,1,2,4] #[a22,a21,a19,a22]
def a24 := nextNode (entry := sylEntry 7) (k := 1) [3,4] #[]
def a25 := nextNode [0,3,4] #[a24,a24,a24]
def a26 := nextNode [1,3,4] #[a24,a24,a24]
def a27 := nextNode [0,1,3,4] #[a26,a25,a19,a26]
def a28 := nextNode [2,3,4] #[a24,a24,a24]
def a29 := nextNode [0,2,3,4] #[a28,a25,a21,a28]
def a30 := nextNode [1,2,3,4] #[a28,a26,a22,a28]
def a31 := nextNode [0,1,2,3,4] #[a30,a29,a27,a23,a15]
def a32 := nextNode (entry := sylEntry 7) (k := 0) [5] #[]
def a33 := nextNode [0,5] #[a32,a32]
def a34 := nextNode [1,5] #[a32,a32]
def a35 := nextNode [0,1,5] #[a34,a33,a34]
def a36 := nextNode (entry := sylEntry 7) (k := 1) [2,5] #[]
def a37 := nextNode [0,2,5] #[a36,a33,a36]
def a38 := nextNode [1,2,5] #[a36,a34,a36]
def a39 := nextNode [0,1,2,5] #[a38,a37,a35,a38]
def a40 := nextNode (entry := sylEntry 7) (k := 1) [3,5] #[]
def a41 := nextNode [0,3,5] #[a40,a40,a40]
def a42 := nextNode [1,3,5] #[a40,a40,a40]
def a43 := nextNode [0,1,3,5] #[a42,a41,a35,a42]
def a44 := nextNode [2,3,5] #[a40,a40,a40]
def a45 := nextNode [0,2,3,5] #[a44,a41,a37,a44]
def a46 := nextNode [1,2,3,5] #[a44,a42,a38,a44]
def a47 := nextNode [0,1,2,3,5] #[a46,a45,a43,a39,a46]
def a48 := nextNode (entry := sylEntry 7) (k := 1) [4,5] #[]
def a49 := nextNode [0,4,5] #[a48,a48,a48]
def a50 := nextNode [1,4,5] #[a48,a48,a48]
def a51 := nextNode [0,1,4,5] #[a50,a49,a50,a50]
def a52 := nextNode [2,4,5] #[a48,a48,a48]
def a53 := nextNode [0,2,4,5] #[a52,a49,a52,a52]
def a54 := nextNode [1,2,4,5] #[a52,a50,a52,a52]
def a55 := nextNode [0,1,2,4,5] #[a54,a53,a51,a39,a54]
def a56 := nextNode (entry := sylEntry 7) (k := 2) [3,4,5] #[]
def a57 := nextNode [0,3,4,5] #[a56,a49,a56,a56]
def a58 := nextNode [1,3,4,5] #[a56,a50,a56,a56]
def a59 := nextNode [0,1,3,4,5] #[a58,a57,a51,a43,a58]
def a60 := nextNode [2,3,4,5] #[a56,a52,a56,a56]
def a61 := nextNode [0,2,3,4,5] #[a60,a57,a53,a45,a60]
def a62 := nextNode [1,2,3,4,5] #[a60,a58,a54,a46,a60]
def a63 := nextNode [0,1,2,3,4,5] #[a62,a61,a59,a55,a47,a31]
def a64 := nextNode [6] #[a0]
def a65 := nextNode [0,6] #[a64,a1]
def a66 := nextNode [1,6] #[a64,a2]
def a67 := nextNode [0,1,6] #[a66,a65,a3]
def a68 := nextNode [2,6] #[a4,a4]
def a69 := nextNode [0,2,6] #[a68,a65,a5]
def a70 := nextNode [1,2,6] #[a68,a66,a6]
def a71 := nextNode [0,1,2,6] #[a70,a69,a67,a7]
def a72 := nextNode [3,6] #[a8,a8]
def a73 := nextNode [0,3,6] #[a72,a72,a9]
def a74 := nextNode [1,3,6] #[a72,a72,a10]
def a75 := nextNode [0,1,3,6] #[a74,a73,a67,a11]
def a76 := nextNode [2,3,6] #[a72,a72,a12]
def a77 := nextNode [0,2,3,6] #[a76,a73,a69,a13]
def a78 := nextNode [1,2,3,6] #[a76,a74,a70,a14]
def a79 := nextNode [0,1,2,3,6] #[a78,a77,a75,a71,a15]
def a80 := nextNode [4,6] #[a16,a16]
def a81 := nextNode [0,4,6] #[a80,a80,a17]
def a82 := nextNode [1,4,6] #[a80,a80,a18]
def a83 := nextNode [0,1,4,6] #[a82,a81,a82,a19]
def a84 := nextNode [2,4,6] #[a80,a80,a20]
def a85 := nextNode [0,2,4,6] #[a84,a81,a84,a21]
def a86 := nextNode [1,2,4,6] #[a84,a82,a84,a22]
def a87 := nextNode [0,1,2,4,6] #[a86,a85,a83,a71,a23]
def a88 := nextNode [3,4,6] #[a24,a24,a24]
def a89 := nextNode [0,3,4,6] #[a88,a81,a88,a25]
def a90 := nextNode [1,3,4,6] #[a88,a82,a88,a26]
def a91 := nextNode [0,1,3,4,6] #[a90,a89,a83,a75,a27]
def a92 := nextNode [2,3,4,6] #[a88,a84,a88,a28]
def a93 := nextNode [0,2,3,4,6] #[a92,a89,a85,a77,a29]
def a94 := nextNode [1,2,3,4,6] #[a92,a90,a86,a78,a30]
def a95 := nextNode [0,1,2,3,4,6] #[a94,a93,a91,a87,a79,a31]
def a96 := nextNode [5,6] #[a32,a32]
def a97 := nextNode [0,5,6] #[a96,a96,a33]
def a98 := nextNode [1,5,6] #[a96,a96,a34]
def a99 := nextNode [0,1,5,6] #[a98,a97,a98,a35]
def a100 := nextNode [2,5,6] #[a96,a96,a36]
def a101 := nextNode [0,2,5,6] #[a100,a97,a100,a37]
def a102 := nextNode [1,2,5,6] #[a100,a98,a100,a38]
def a103 := nextNode [0,1,2,5,6] #[a102,a101,a99,a102,a39]
def a104 := nextNode [3,5,6] #[a40,a40,a40]
def a105 := nextNode [0,3,5,6] #[a104,a97,a104,a41]
def a106 := nextNode [1,3,5,6] #[a104,a98,a104,a42]
def a107 := nextNode [0,1,3,5,6] #[a106,a105,a99,a106,a43]
def a108 := nextNode [2,3,5,6] #[a104,a100,a104,a44]
def a109 := nextNode [0,2,3,5,6] #[a108,a105,a101,a108,a45]
def a110 := nextNode [1,2,3,5,6] #[a108,a106,a102,a108,a46]
def a111 := nextNode [0,1,2,3,5,6] #[a110,a109,a107,a103,a79,a47]
def a112 := nextNode [4,5,6] #[a48,a48,a48]
def a113 := nextNode [0,4,5,6] #[a112,a112,a112,a49]
def a114 := nextNode [1,4,5,6] #[a112,a112,a112,a50]
def a115 := nextNode [0,1,4,5,6] #[a114,a113,a99,a114,a51]
def a116 := nextNode [2,4,5,6] #[a112,a112,a112,a52]
def a117 := nextNode [0,2,4,5,6] #[a116,a113,a101,a116,a53]
def a118 := nextNode [1,2,4,5,6] #[a116,a114,a102,a116,a54]
def a119 := nextNode [0,1,2,4,5,6] #[a118,a117,a115,a103,a87,a55]
def a120 := nextNode [3,4,5,6] #[a112,a112,a112,a56]
def a121 := nextNode [0,3,4,5,6] #[a120,a113,a105,a120,a57]
def a122 := nextNode [1,3,4,5,6] #[a120,a114,a106,a120,a58]
def a123 := nextNode [0,1,3,4,5,6] #[a122,a121,a115,a107,a91,a59]
def a124 := nextNode [2,3,4,5,6] #[a120,a116,a108,a120,a60]
def a125 := nextNode [0,2,3,4,5,6] #[a124,a121,a117,a109,a93,a61]
def a126 := nextNode [1,2,3,4,5,6] #[a124,a122,a118,a110,a94,a62]
set_option maxRecDepth 100000 in
def a127 := sealNode (nextNode [0,1,2,3,4,5,6] #[a126,a125,a123,a119,a111,a95,a63]) [(544,-6),(624,6),(729,1),(756,6),(784,3),(792,-6),(810,-6),(840,-12),(880,6),(900,9),(1000,-2)] (by decide +kernel)
def a128 := nextNode (entry := sylEntry 7) (k := 0) [7] #[]
def a129 := nextNode [0,7] #[a128,a1]
def a130 := nextNode [1,7] #[a128,a2]
def a131 := nextNode [0,1,7] #[a130,a129,a3]
def a132 := nextNode [2,7] #[a4,a4]
def a133 := nextNode [0,2,7] #[a132,a129,a5]
def a134 := nextNode [1,2,7] #[a132,a130,a6]
def a135 := nextNode [0,1,2,7] #[a134,a133,a131,a7]
def a136 := nextNode [3,7] #[a8,a8]
def a137 := nextNode [0,3,7] #[a136,a136,a9]
def a138 := nextNode [1,3,7] #[a136,a136,a10]
def a139 := nextNode [0,1,3,7] #[a138,a137,a131,a11]
def a140 := nextNode [2,3,7] #[a136,a136,a12]
def a141 := nextNode [0,2,3,7] #[a140,a137,a133,a13]
def a142 := nextNode [1,2,3,7] #[a140,a138,a134,a14]
def a143 := nextNode [0,1,2,3,7] #[a142,a141,a139,a135,a15]
def a144 := nextNode [4,7] #[a16,a16]
def a145 := nextNode [0,4,7] #[a144,a144,a17]
def a146 := nextNode [1,4,7] #[a144,a144,a18]
def a147 := nextNode [0,1,4,7] #[a146,a145,a146,a19]
def a148 := nextNode [2,4,7] #[a144,a144,a20]
def a149 := nextNode [0,2,4,7] #[a148,a145,a148,a21]
def a150 := nextNode [1,2,4,7] #[a148,a146,a148,a22]
def a151 := nextNode [0,1,2,4,7] #[a150,a149,a147,a135,a23]
def a152 := nextNode [3,4,7] #[a24,a24,a24]
def a153 := nextNode [0,3,4,7] #[a152,a145,a152,a25]
def a154 := nextNode [1,3,4,7] #[a152,a146,a152,a26]
def a155 := nextNode [0,1,3,4,7] #[a154,a153,a147,a139,a27]
def a156 := nextNode [2,3,4,7] #[a152,a148,a152,a28]
def a157 := nextNode [0,2,3,4,7] #[a156,a153,a149,a141,a29]
def a158 := nextNode [1,2,3,4,7] #[a156,a154,a150,a142,a30]
def a159 := nextNode [0,1,2,3,4,7] #[a158,a157,a155,a151,a143,a31]
def a160 := nextNode [5,7] #[a32,a32]
def a161 := nextNode [0,5,7] #[a160,a160,a33]
def a162 := nextNode [1,5,7] #[a160,a160,a34]
def a163 := nextNode [0,1,5,7] #[a162,a161,a162,a35]
def a164 := nextNode [2,5,7] #[a160,a160,a36]
def a165 := nextNode [0,2,5,7] #[a164,a161,a164,a37]
def a166 := nextNode [1,2,5,7] #[a164,a162,a164,a38]
def a167 := nextNode [0,1,2,5,7] #[a166,a165,a163,a166,a39]
def a168 := nextNode [3,5,7] #[a40,a40,a40]
def a169 := nextNode [0,3,5,7] #[a168,a161,a168,a41]
def a170 := nextNode [1,3,5,7] #[a168,a162,a168,a42]
def a171 := nextNode [0,1,3,5,7] #[a170,a169,a163,a170,a43]
def a172 := nextNode [2,3,5,7] #[a168,a164,a168,a44]
def a173 := nextNode [0,2,3,5,7] #[a172,a169,a165,a172,a45]
def a174 := nextNode [1,2,3,5,7] #[a172,a170,a166,a172,a46]
def a175 := nextNode [0,1,2,3,5,7] #[a174,a173,a171,a167,a143,a47]
def a176 := nextNode [4,5,7] #[a48,a48,a48]
def a177 := nextNode [0,4,5,7] #[a176,a176,a176,a49]
def a178 := nextNode [1,4,5,7] #[a176,a176,a176,a50]
def a179 := nextNode [0,1,4,5,7] #[a178,a177,a163,a178,a51]
def a180 := nextNode [2,4,5,7] #[a176,a176,a176,a52]
def a181 := nextNode [0,2,4,5,7] #[a180,a177,a165,a180,a53]
def a182 := nextNode [1,2,4,5,7] #[a180,a178,a166,a180,a54]
def a183 := nextNode [0,1,2,4,5,7] #[a182,a181,a179,a167,a151,a55]
def a184 := nextNode [3,4,5,7] #[a176,a176,a176,a56]
def a185 := nextNode [0,3,4,5,7] #[a184,a177,a169,a184,a57]
def a186 := nextNode [1,3,4,5,7] #[a184,a178,a170,a184,a58]
def a187 := nextNode [0,1,3,4,5,7] #[a186,a185,a179,a171,a155,a59]
def a188 := nextNode [2,3,4,5,7] #[a184,a180,a172,a184,a60]
def a189 := nextNode [0,2,3,4,5,7] #[a188,a185,a181,a173,a157,a61]
def a190 := nextNode [1,2,3,4,5,7] #[a188,a186,a182,a174,a158,a62]
def a192 := nextNode [6,7] #[a128,a64]
def a193 := nextNode [0,6,7] #[a192,a129,a65]
def a194 := nextNode [1,6,7] #[a192,a130,a66]
def a195 := nextNode [0,1,6,7] #[a194,a193,a131,a67]
def a196 := nextNode [2,6,7] #[a192,a132,a68]
def a197 := nextNode [0,2,6,7] #[a196,a193,a133,a69]
def a198 := nextNode [1,2,6,7] #[a196,a194,a134,a70]
def a199 := nextNode [0,1,2,6,7] #[a198,a197,a195,a135,a71]
def a200 := nextNode [3,6,7] #[a136,a136,a72]
def a201 := nextNode [0,3,6,7] #[a200,a193,a137,a73]
def a202 := nextNode [1,3,6,7] #[a200,a194,a138,a74]
def a203 := nextNode [0,1,3,6,7] #[a202,a201,a195,a139,a75]
def a204 := nextNode [2,3,6,7] #[a200,a196,a140,a76]
def a205 := nextNode [0,2,3,6,7] #[a204,a201,a197,a141,a77]
def a206 := nextNode [1,2,3,6,7] #[a204,a202,a198,a142,a78]
def a207 := nextNode [0,1,2,3,6,7] #[a206,a205,a203,a199,a143,a79]
def a208 := nextNode [4,6,7] #[a144,a144,a80]
def a209 := nextNode [0,4,6,7] #[a208,a208,a145,a81]
def a210 := nextNode [1,4,6,7] #[a208,a208,a146,a82]
def a211 := nextNode [0,1,4,6,7] #[a210,a209,a195,a147,a83]
def a212 := nextNode [2,4,6,7] #[a208,a208,a148,a84]
def a213 := nextNode [0,2,4,6,7] #[a212,a209,a197,a149,a85]
def a214 := nextNode [1,2,4,6,7] #[a212,a210,a198,a150,a86]
def a215 := nextNode [0,1,2,4,6,7] #[a214,a213,a211,a199,a151,a87]
def a216 := nextNode [3,4,6,7] #[a208,a208,a152,a88]
def a217 := nextNode [0,3,4,6,7] #[a216,a209,a201,a153,a89]
def a218 := nextNode [1,3,4,6,7] #[a216,a210,a202,a154,a90]
def a219 := nextNode [0,1,3,4,6,7] #[a218,a217,a211,a203,a155,a91]
def a220 := nextNode [2,3,4,6,7] #[a216,a212,a204,a156,a92]
def a221 := nextNode [0,2,3,4,6,7] #[a220,a217,a213,a205,a157,a93]
def a222 := nextNode [1,2,3,4,6,7] #[a220,a218,a214,a206,a158,a94]
set_option maxRecDepth 100000 in
def a223 := sealNode (nextNode [0,1,2,3,4,6,7] #[a222,a221,a219,a215,a207,a159,a95]) [(2704,25),(2754,6),(2856,24),(2992,-24),(3060,-24),(3159,4),(3276,26),(3400,12),(3432,-26),(3510,-26),(3640,-50),(3900,38),(3969,-2),(4116,-12),(4158,-2),(4312,12),(4356,1),(4410,10),(4455,-4),(4620,-22),(4725,4),(4840,24),(4900,19),(4950,22),(5250,-18),(5500,-20),(5625,-1),(6250,4)] (by decide +kernel)
def a224 := nextNode [5,6,7] #[a160,a160,a96]
def a225 := nextNode [0,5,6,7] #[a224,a224,a161,a97]
def a226 := nextNode [1,5,6,7] #[a224,a224,a162,a98]
def a227 := nextNode [0,1,5,6,7] #[a226,a225,a226,a163,a99]
def a228 := nextNode [2,5,6,7] #[a224,a224,a164,a100]
def a229 := nextNode [0,2,5,6,7] #[a228,a225,a228,a165,a101]
def a230 := nextNode [1,2,5,6,7] #[a228,a226,a228,a166,a102]
def a231 := nextNode [0,1,2,5,6,7] #[a230,a229,a227,a199,a167,a103]
def a232 := nextNode [3,5,6,7] #[a224,a224,a168,a104]
def a233 := nextNode [0,3,5,6,7] #[a232,a225,a232,a169,a105]
def a234 := nextNode [1,3,5,6,7] #[a232,a226,a232,a170,a106]
def a235 := nextNode [0,1,3,5,6,7] #[a234,a233,a227,a203,a171,a107]
def a236 := nextNode [2,3,5,6,7] #[a232,a228,a232,a172,a108]
def a237 := nextNode [0,2,3,5,6,7] #[a236,a233,a229,a205,a173,a109]
def a238 := nextNode [1,2,3,5,6,7] #[a236,a234,a230,a206,a174,a110]
set_option maxRecDepth 100000 in
def a239 := sealNode (nextNode [0,1,2,3,5,6,7] #[a238,a237,a235,a231,a207,a175,a111]) [(1836,6),(1904,18),(2040,-18),(2106,-1),(2184,2),(2288,-20),(2340,-2),(2600,10),(2646,-1),(2673,-3),(2744,-9),(2772,-22),(2835,3),(2904,20),(2940,25),(2970,16),(3080,2),(3150,-13),(3300,-12),(3375,-1),(3500,-4),(3750,4)] (by decide +kernel)
def a240 := nextNode [4,5,6,7] #[a176,a176,a176,a112]
def a241 := nextNode [0,4,5,6,7] #[a240,a225,a240,a177,a113]
def a242 := nextNode [1,4,5,6,7] #[a240,a226,a240,a178,a114]
def a243 := nextNode [0,1,4,5,6,7] #[a242,a241,a227,a211,a179,a115]
def a244 := nextNode [2,4,5,6,7] #[a240,a228,a240,a180,a116]
def a245 := nextNode [0,2,4,5,6,7] #[a244,a241,a229,a213,a181,a117]
def a246 := nextNode [1,2,4,5,6,7] #[a244,a242,a230,a214,a182,a118]
set_option maxRecDepth 100000 in
def a247 := sealNode (nextNode [0,1,2,4,5,6,7] #[a246,a245,a243,a231,a215,a183,a119]) [(1224,6),(1360,-12),(1404,-1),(1456,15),(1560,-3),(1701,2),(1764,12),(1782,1),(1848,-15),(1890,-11),(1960,-9),(1980,-3),(2025,-1),(2100,6),(2200,12),(2250,5),(2500,-4)] (by decide +kernel)
def a248 := nextNode [3,4,5,6,7] #[a240,a232,a240,a184,a120]
def a249 := nextNode [0,3,4,5,6,7] #[a248,a241,a233,a217,a185,a121]
def a250 := nextNode [1,3,4,5,6,7] #[a248,a242,a234,a218,a186,a122]
set_option maxRecDepth 100000 in
def a251 := sealNode (nextNode [0,1,3,4,5,6,7] #[a250,a249,a243,a235,a219,a187,a123]) [(816,6),(936,-1),(1040,-10),(1134,-1),(1176,-3),(1188,1),(1215,-1),(1260,-3),(1320,4),(1350,6),(1400,10),(1500,-8)] (by decide +kernel)
def a252 := nextNode [2,3,4,5,6,7] #[a248,a244,a236,a220,a188,a124]
set_option maxRecDepth 100000 in
def a253 := sealNode (nextNode [0,2,3,4,5,6,7] #[a252,a249,a245,a237,a221,a189,a125]) [(544,42),(624,-37),(729,-6),(756,-37),(784,-21),(792,37),(810,37),(840,79),(880,-42),(900,-58),(1000,14)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a254 := sealNode (nextNode [1,2,3,4,5,6,7] #[a252,a250,a246,a238,a222,a190,a126]) [(416,35),(486,7),(504,35),(528,-35),(540,-35),(560,-35),(600,35)] (by decide +kernel)
def a255 := nextNode [0,1,2,3,4,5,6,7] #[a254,a253,a251,a247,a239,a223,a254,a127]
def a256 := nextNode (entry := sylEntry 7) (k := 0) [8] #[]
def a257 := nextNode [0,8] #[a256,a256]
def a258 := nextNode [1,8] #[a256,a256]
def a259 := nextNode [0,1,8] #[a258,a257,a3]
def a260 := nextNode (entry := sylEntry 7) (k := 1) [2,8] #[]
def a261 := nextNode [0,2,8] #[a260,a257,a5]
def a262 := nextNode [1,2,8] #[a260,a258,a6]
def a263 := nextNode [0,1,2,8] #[a262,a261,a259,a7]
def a264 := nextNode (entry := sylEntry 7) (k := 1) [3,8] #[]
def a265 := nextNode [0,3,8] #[a264,a264,a9]
def a266 := nextNode [1,3,8] #[a264,a264,a10]
def a267 := nextNode [0,1,3,8] #[a266,a265,a259,a11]
def a268 := nextNode [2,3,8] #[a264,a264,a12]
def a269 := nextNode [0,2,3,8] #[a268,a265,a261,a13]
def a270 := nextNode [1,2,3,8] #[a268,a266,a262,a14]
def a271 := nextNode [0,1,2,3,8] #[a270,a269,a267,a263,a15]
def a272 := nextNode (entry := sylEntry 7) (k := 1) [4,8] #[]
def a273 := nextNode [0,4,8] #[a272,a272,a17]
def a274 := nextNode [1,4,8] #[a272,a272,a18]
def a275 := nextNode [0,1,4,8] #[a274,a273,a274,a19]
def a276 := nextNode [2,4,8] #[a272,a272,a20]
def a277 := nextNode [0,2,4,8] #[a276,a273,a276,a21]
def a278 := nextNode [1,2,4,8] #[a276,a274,a276,a22]
def a279 := nextNode [0,1,2,4,8] #[a278,a277,a275,a263,a23]
def a280 := nextNode [3,4,8] #[a24,a24,a24]
def a281 := nextNode [0,3,4,8] #[a280,a273,a280,a25]
def a282 := nextNode [1,3,4,8] #[a280,a274,a280,a26]
def a283 := nextNode [0,1,3,4,8] #[a282,a281,a275,a267,a27]
def a284 := nextNode [2,3,4,8] #[a280,a276,a280,a28]
def a285 := nextNode [0,2,3,4,8] #[a284,a281,a277,a269,a29]
def a286 := nextNode [1,2,3,4,8] #[a284,a282,a278,a270,a30]
def a287 := nextNode [0,1,2,3,4,8] #[a286,a285,a283,a279,a271,a31]
def a288 := nextNode (entry := sylEntry 7) (k := 1) [5,8] #[]
def a289 := nextNode [0,5,8] #[a288,a288,a33]
def a290 := nextNode [1,5,8] #[a288,a288,a34]
def a291 := nextNode [0,1,5,8] #[a290,a289,a290,a35]
def a292 := nextNode [2,5,8] #[a288,a288,a36]
def a293 := nextNode [0,2,5,8] #[a292,a289,a292,a37]
def a294 := nextNode [1,2,5,8] #[a292,a290,a292,a38]
def a295 := nextNode [0,1,2,5,8] #[a294,a293,a291,a294,a39]
def a296 := nextNode [3,5,8] #[a40,a40,a40]
def a297 := nextNode [0,3,5,8] #[a296,a289,a296,a41]
def a298 := nextNode [1,3,5,8] #[a296,a290,a296,a42]
def a299 := nextNode [0,1,3,5,8] #[a298,a297,a291,a298,a43]
def a300 := nextNode [2,3,5,8] #[a296,a292,a296,a44]
def a301 := nextNode [0,2,3,5,8] #[a300,a297,a293,a300,a45]
def a302 := nextNode [1,2,3,5,8] #[a300,a298,a294,a300,a46]
def a303 := nextNode [0,1,2,3,5,8] #[a302,a301,a299,a295,a271,a47]
def a304 := nextNode [4,5,8] #[a48,a48,a48]
def a305 := nextNode [0,4,5,8] #[a304,a304,a304,a49]
def a306 := nextNode [1,4,5,8] #[a304,a304,a304,a50]
def a307 := nextNode [0,1,4,5,8] #[a306,a305,a291,a306,a51]
def a308 := nextNode [2,4,5,8] #[a304,a304,a304,a52]
def a309 := nextNode [0,2,4,5,8] #[a308,a305,a293,a308,a53]
def a310 := nextNode [1,2,4,5,8] #[a308,a306,a294,a308,a54]
def a311 := nextNode [0,1,2,4,5,8] #[a310,a309,a307,a295,a279,a55]
def a312 := nextNode [3,4,5,8] #[a304,a304,a304,a56]
def a313 := nextNode [0,3,4,5,8] #[a312,a305,a297,a312,a57]
def a314 := nextNode [1,3,4,5,8] #[a312,a306,a298,a312,a58]
def a315 := nextNode [0,1,3,4,5,8] #[a314,a313,a307,a299,a283,a59]
def a316 := nextNode [2,3,4,5,8] #[a312,a308,a300,a312,a60]
def a317 := nextNode [0,2,3,4,5,8] #[a316,a313,a309,a301,a285,a61]
def a320 := nextNode [6,8] #[a256,a256]
def a321 := nextNode [0,6,8] #[a320,a257,a65]
def a322 := nextNode [1,6,8] #[a320,a258,a66]
def a323 := nextNode [0,1,6,8] #[a322,a321,a259,a67]
def a324 := nextNode [2,6,8] #[a320,a260,a68]
def a325 := nextNode [0,2,6,8] #[a324,a321,a261,a69]
def a326 := nextNode [1,2,6,8] #[a324,a322,a262,a70]
def a327 := nextNode [0,1,2,6,8] #[a326,a325,a323,a263,a71]
def a328 := nextNode [3,6,8] #[a264,a264,a72]
def a329 := nextNode [0,3,6,8] #[a328,a321,a265,a73]
def a330 := nextNode [1,3,6,8] #[a328,a322,a266,a74]
def a331 := nextNode [0,1,3,6,8] #[a330,a329,a323,a267,a75]
def a332 := nextNode [2,3,6,8] #[a328,a324,a268,a76]
def a333 := nextNode [0,2,3,6,8] #[a332,a329,a325,a269,a77]
def a334 := nextNode [1,2,3,6,8] #[a332,a330,a326,a270,a78]
def a335 := nextNode [0,1,2,3,6,8] #[a334,a333,a331,a327,a271,a79]
def a336 := nextNode [4,6,8] #[a272,a272,a80]
def a337 := nextNode [0,4,6,8] #[a336,a336,a273,a81]
def a338 := nextNode [1,4,6,8] #[a336,a336,a274,a82]
def a339 := nextNode [0,1,4,6,8] #[a338,a337,a323,a275,a83]
def a340 := nextNode [2,4,6,8] #[a336,a336,a276,a84]
def a341 := nextNode [0,2,4,6,8] #[a340,a337,a325,a277,a85]
def a342 := nextNode [1,2,4,6,8] #[a340,a338,a326,a278,a86]
def a343 := nextNode [0,1,2,4,6,8] #[a342,a341,a339,a327,a279,a87]
def a344 := nextNode [3,4,6,8] #[a336,a336,a280,a88]
def a345 := nextNode [0,3,4,6,8] #[a344,a337,a329,a281,a89]
def a346 := nextNode [1,3,4,6,8] #[a344,a338,a330,a282,a90]
def a347 := nextNode [0,1,3,4,6,8] #[a346,a345,a339,a331,a283,a91]
def a348 := nextNode [2,3,4,6,8] #[a344,a340,a332,a284,a92]
def a349 := nextNode [0,2,3,4,6,8] #[a348,a345,a341,a333,a285,a93]
def a350 := nextNode [1,2,3,4,6,8] #[a348,a346,a342,a334,a286,a94]
set_option maxRecDepth 100000 in
def a351 := sealNode (nextNode [0,1,2,3,4,6,8] #[a350,a349,a347,a343,a335,a287,a95]) [(1836,-6),(1904,-18),(2040,18),(2106,1),(2184,-2),(2288,20),(2340,2),(2600,-10),(2646,1),(2673,3),(2744,9),(2772,22),(2835,-3),(2904,-20),(2940,-25),(2970,-16),(3080,-2),(3150,13),(3300,12),(3375,1),(3500,4),(3750,-4)] (by decide +kernel)
def a352 := nextNode [5,6,8] #[a288,a288,a96]
def a353 := nextNode [0,5,6,8] #[a352,a352,a289,a97]
def a354 := nextNode [1,5,6,8] #[a352,a352,a290,a98]
def a355 := nextNode [0,1,5,6,8] #[a354,a353,a354,a291,a99]
def a356 := nextNode [2,5,6,8] #[a352,a352,a292,a100]
def a357 := nextNode [0,2,5,6,8] #[a356,a353,a356,a293,a101]
def a358 := nextNode [1,2,5,6,8] #[a356,a354,a356,a294,a102]
def a359 := nextNode [0,1,2,5,6,8] #[a358,a357,a355,a327,a295,a103]
def a360 := nextNode [3,5,6,8] #[a352,a352,a296,a104]
def a361 := nextNode [0,3,5,6,8] #[a360,a353,a360,a297,a105]
def a362 := nextNode [1,3,5,6,8] #[a360,a354,a360,a298,a106]
def a363 := nextNode [0,1,3,5,6,8] #[a362,a361,a355,a331,a299,a107]
def a364 := nextNode [2,3,5,6,8] #[a360,a356,a360,a300,a108]
def a365 := nextNode [0,2,3,5,6,8] #[a364,a361,a357,a333,a301,a109]
def a366 := nextNode [1,2,3,5,6,8] #[a364,a362,a358,a334,a302,a110]
set_option maxRecDepth 100000 in
def a367 := sealNode (nextNode [0,1,2,3,5,6,8] #[a366,a365,a363,a359,a335,a303,a111]) [(1224,-6),(1360,12),(1404,6),(1560,-12),(1701,-2),(1764,-13),(1782,2),(1848,32),(1890,8),(1936,-16),(1960,-6),(1980,-14),(2025,1),(2100,8),(2200,4),(2250,-4)] (by decide +kernel)
def a368 := nextNode [4,5,6,8] #[a304,a304,a304,a112]
def a369 := nextNode [0,4,5,6,8] #[a368,a353,a368,a305,a113]
def a370 := nextNode [1,4,5,6,8] #[a368,a354,a368,a306,a114]
def a371 := nextNode [0,1,4,5,6,8] #[a370,a369,a355,a339,a307,a115]
def a372 := nextNode [2,4,5,6,8] #[a368,a356,a368,a308,a116]
def a373 := nextNode [0,2,4,5,6,8] #[a372,a369,a357,a341,a309,a117]
def a374 := nextNode [1,2,4,5,6,8] #[a372,a370,a358,a342,a310,a118]
set_option maxRecDepth 100000 in
def a375 := sealNode (nextNode [0,1,2,4,5,6,8] #[a374,a373,a371,a359,a343,a311,a119]) [(816,-6),(936,6),(1134,-1),(1176,-9),(1188,-2),(1215,1),(1232,12),(1260,12),(1320,-6),(1350,-5),(1400,-6),(1500,4)] (by decide +kernel)
def a376 := nextNode [3,4,5,6,8] #[a368,a360,a368,a312,a120]
def a377 := nextNode [0,3,4,5,6,8] #[a376,a369,a361,a345,a313,a121]
def a378 := nextNode [1,3,4,5,6,8] #[a376,a370,a362,a346,a314,a122]
set_option maxRecDepth 100000 in
def a379 := sealNode (nextNode [0,1,3,4,5,6,8] #[a378,a377,a371,a363,a347,a315,a123]) [(544,-42),(624,42),(729,6),(756,38),(784,21),(792,-38),(810,-36),(840,-76),(880,34),(900,53),(1000,-10)] (by decide +kernel)
def a380 := nextNode [2,3,4,5,6,8] #[a376,a372,a364,a348,a316,a124]
set_option maxRecDepth 100000 in
def a381 := sealNode (nextNode [0,2,3,4,5,6,8] #[a380,a377,a373,a365,a349,a317,a125]) [(486,-1),(504,-4),(528,4),(540,4),(600,-2)] (by decide +kernel)
def a384 := nextNode [7,8] #[a256,a256]
def a385 := nextNode [0,7,8] #[a384,a257,a129]
def a386 := nextNode [1,7,8] #[a384,a258,a130]
def a387 := nextNode [0,1,7,8] #[a386,a385,a259,a131]
def a388 := nextNode [2,7,8] #[a384,a260,a132]
def a389 := nextNode [0,2,7,8] #[a388,a385,a261,a133]
def a390 := nextNode [1,2,7,8] #[a388,a386,a262,a134]
def a391 := nextNode [0,1,2,7,8] #[a390,a389,a387,a263,a135]
def a392 := nextNode [3,7,8] #[a264,a264,a136]
def a393 := nextNode [0,3,7,8] #[a392,a385,a265,a137]
def a394 := nextNode [1,3,7,8] #[a392,a386,a266,a138]
def a395 := nextNode [0,1,3,7,8] #[a394,a393,a387,a267,a139]
def a396 := nextNode [2,3,7,8] #[a392,a388,a268,a140]
def a397 := nextNode [0,2,3,7,8] #[a396,a393,a389,a269,a141]
def a398 := nextNode [1,2,3,7,8] #[a396,a394,a390,a270,a142]
def a399 := nextNode [0,1,2,3,7,8] #[a398,a397,a395,a391,a271,a143]
def a400 := nextNode [4,7,8] #[a272,a272,a144]
def a401 := nextNode [0,4,7,8] #[a400,a400,a273,a145]
def a402 := nextNode [1,4,7,8] #[a400,a400,a274,a146]
def a403 := nextNode [0,1,4,7,8] #[a402,a401,a387,a275,a147]
def a404 := nextNode [2,4,7,8] #[a400,a400,a276,a148]
def a405 := nextNode [0,2,4,7,8] #[a404,a401,a389,a277,a149]
def a406 := nextNode [1,2,4,7,8] #[a404,a402,a390,a278,a150]
def a407 := nextNode [0,1,2,4,7,8] #[a406,a405,a403,a391,a279,a151]
def a408 := nextNode [3,4,7,8] #[a400,a400,a280,a152]
def a409 := nextNode [0,3,4,7,8] #[a408,a401,a393,a281,a153]
def a410 := nextNode [1,3,4,7,8] #[a408,a402,a394,a282,a154]
def a411 := nextNode [0,1,3,4,7,8] #[a410,a409,a403,a395,a283,a155]
def a412 := nextNode [2,3,4,7,8] #[a408,a404,a396,a284,a156]
def a413 := nextNode [0,2,3,4,7,8] #[a412,a409,a405,a397,a285,a157]
def a414 := nextNode [1,2,3,4,7,8] #[a412,a410,a406,a398,a286,a158]
def a416 := nextNode [5,7,8] #[a288,a288,a160]
def a417 := nextNode [0,5,7,8] #[a416,a416,a289,a161]
def a418 := nextNode [1,5,7,8] #[a416,a416,a290,a162]
def a419 := nextNode [0,1,5,7,8] #[a418,a417,a418,a291,a163]
def a420 := nextNode [2,5,7,8] #[a416,a416,a292,a164]
def a421 := nextNode [0,2,5,7,8] #[a420,a417,a420,a293,a165]
def a422 := nextNode [1,2,5,7,8] #[a420,a418,a420,a294,a166]
def a423 := nextNode [0,1,2,5,7,8] #[a422,a421,a419,a391,a295,a167]
def a424 := nextNode [3,5,7,8] #[a416,a416,a296,a168]
def a425 := nextNode [0,3,5,7,8] #[a424,a417,a424,a297,a169]
def a426 := nextNode [1,3,5,7,8] #[a424,a418,a424,a298,a170]
def a427 := nextNode [0,1,3,5,7,8] #[a426,a425,a419,a395,a299,a171]
def a428 := nextNode [2,3,5,7,8] #[a424,a420,a424,a300,a172]
def a429 := nextNode [0,2,3,5,7,8] #[a428,a425,a421,a397,a301,a173]
def a430 := nextNode [1,2,3,5,7,8] #[a428,a426,a422,a398,a302,a174]
def a432 := nextNode [4,5,7,8] #[a304,a304,a304,a176]
def a433 := nextNode [0,4,5,7,8] #[a432,a417,a432,a305,a177]
def a434 := nextNode [1,4,5,7,8] #[a432,a418,a432,a306,a178]
def a435 := nextNode [0,1,4,5,7,8] #[a434,a433,a419,a403,a307,a179]
def a436 := nextNode [2,4,5,7,8] #[a432,a420,a432,a308,a180]
def a437 := nextNode [0,2,4,5,7,8] #[a436,a433,a421,a405,a309,a181]
def a438 := nextNode [1,2,4,5,7,8] #[a436,a434,a422,a406,a310,a182]
def a440 := nextNode [3,4,5,7,8] #[a432,a424,a432,a312,a184]
def a441 := nextNode [0,3,4,5,7,8] #[a440,a433,a425,a409,a313,a185]
def a442 := nextNode [1,3,4,5,7,8] #[a440,a434,a426,a410,a314,a186]
def a444 := nextNode [2,3,4,5,7,8] #[a440,a436,a428,a412,a316,a188]
def a448 := nextNode [6,7,8] #[a384,a320,a192]
def a449 := nextNode [0,6,7,8] #[a448,a385,a321,a193]
def a450 := nextNode [1,6,7,8] #[a448,a386,a322,a194]
def a451 := nextNode [0,1,6,7,8] #[a450,a449,a387,a323,a195]
def a452 := nextNode [2,6,7,8] #[a448,a388,a324,a196]
def a453 := nextNode [0,2,6,7,8] #[a452,a449,a389,a325,a197]
def a454 := nextNode [1,2,6,7,8] #[a452,a450,a390,a326,a198]
def a455 := nextNode [0,1,2,6,7,8] #[a454,a453,a451,a391,a327,a199]
def a456 := nextNode [3,6,7,8] #[a448,a392,a328,a200]
def a457 := nextNode [0,3,6,7,8] #[a456,a449,a393,a329,a201]
def a458 := nextNode [1,3,6,7,8] #[a456,a450,a394,a330,a202]
def a459 := nextNode [0,1,3,6,7,8] #[a458,a457,a451,a395,a331,a203]
def a460 := nextNode [2,3,6,7,8] #[a456,a452,a396,a332,a204]
def a461 := nextNode [0,2,3,6,7,8] #[a460,a457,a453,a397,a333,a205]
def a462 := nextNode [1,2,3,6,7,8] #[a460,a458,a454,a398,a334,a206]
set_option maxRecDepth 100000 in
def a463 := sealNode (nextNode [0,1,2,3,6,7,8] #[a462,a461,a459,a455,a399,a335,a207]) [(6084,25),(6426,-12),(6664,-54),(6732,-24),(6760,-50),(7140,60),(7371,-8),(7480,48),(7644,-66),(7650,6),(7722,14),(8008,120),(8190,30),(8500,-24),(8580,-68),(8775,4),(9100,40),(9261,4),(9604,27),(9702,6),(9750,-16),(9801,9),(10164,72),(10290,-18),(10395,-10),(10648,-64),(10780,-90),(10890,-50),(11025,-1),(11550,44),(12100,48),(12250,4),(12375,2),(13750,-8)] (by decide +kernel)
def a464 := nextNode [4,6,7,8] #[a400,a400,a336,a208]
def a465 := nextNode [0,4,6,7,8] #[a464,a449,a401,a337,a209]
def a466 := nextNode [1,4,6,7,8] #[a464,a450,a402,a338,a210]
def a467 := nextNode [0,1,4,6,7,8] #[a466,a465,a451,a403,a339,a211]
def a468 := nextNode [2,4,6,7,8] #[a464,a452,a404,a340,a212]
def a469 := nextNode [0,2,4,6,7,8] #[a468,a465,a453,a405,a341,a213]
def a470 := nextNode [1,2,4,6,7,8] #[a468,a466,a454,a406,a342,a214]
set_option maxRecDepth 100000 in
def a471 := sealNode (nextNode [0,1,2,4,6,7,8] #[a470,a469,a467,a455,a407,a343,a215]) [(4056,25),(4284,6),(4488,-24),(4590,6),(4760,36),(4914,-6),(5096,-45),(5100,-24),(5148,-6),(5265,4),(5460,44),(5720,-40),(5850,-21),(6237,-6),(6468,-39),(6500,20),(6534,-3),(6615,4),(6776,48),(6860,27),(6930,34),(7260,16),(7350,-18),(7425,-1),(7700,-44),(7875,-1),(8250,4),(8750,4)] (by decide +kernel)
def a472 := nextNode [3,4,6,7,8] #[a464,a456,a408,a344,a216]
def a473 := nextNode [0,3,4,6,7,8] #[a472,a465,a457,a409,a345,a217]
def a474 := nextNode [1,3,4,6,7,8] #[a472,a466,a458,a410,a346,a218]
set_option maxRecDepth 100000 in
def a475 := sealNode (nextNode [0,1,3,4,6,7,8] #[a474,a473,a467,a459,a411,a347,a219]) [(2704,175),(2754,36),(2856,150),(2992,-168),(3060,-150),(3159,24),(3276,165),(3400,84),(3432,-162),(3510,-155),(3640,-320),(3900,226),(3969,-12),(4116,-75),(4158,-9),(4312,84),(4356,3),(4410,58),(4455,-21),(4620,-122),(4725,21),(4840,136),(4900,103),(4950,116),(5250,-94),(5500,-108),(5625,-5),(6250,20)] (by decide +kernel)
def a476 := nextNode [2,3,4,6,7,8] #[a472,a468,a460,a412,a348,a220]
set_option maxRecDepth 100000 in
def a477 := sealNode (nextNode [0,2,3,4,6,7,8] #[a476,a473,a469,a461,a413,a349,a221]) [(1836,-42),(1904,-126),(2040,126),(2106,2),(2184,-29),(2288,140),(2340,29),(2600,-70),(2646,8),(2673,18),(2744,63),(2772,137),(2835,-18),(2904,-124),(2940,-160),(2970,-95),(3080,-14),(3150,77),(3300,68),(3375,6),(3500,28),(3750,-24)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a478 := sealNode (nextNode [1,2,3,4,6,7,8] #[a476,a474,a470,a462,a414,a350,a222]) [(1404,-35),(1456,-105),(1560,105),(1764,7),(1782,-21),(1848,-119),(1890,21),(1936,112),(1960,105),(1980,119),(2100,-98),(2200,-112),(2250,-7),(2500,28)] (by decide +kernel)
def a479 := nextNode [0,1,2,3,4,6,7,8] #[a478,a477,a475,a471,a463,a478,a351,a223]
def a480 := nextNode [5,6,7,8] #[a416,a416,a352,a224]
def a481 := nextNode [0,5,6,7,8] #[a480,a480,a417,a353,a225]
def a482 := nextNode [1,5,6,7,8] #[a480,a480,a418,a354,a226]
def a483 := nextNode [0,1,5,6,7,8] #[a482,a481,a451,a419,a355,a227]
def a484 := nextNode [2,5,6,7,8] #[a480,a480,a420,a356,a228]
def a485 := nextNode [0,2,5,6,7,8] #[a484,a481,a453,a421,a357,a229]
def a486 := nextNode [1,2,5,6,7,8] #[a484,a482,a454,a422,a358,a230]
set_option maxRecDepth 100000 in
def a487 := sealNode (nextNode [0,1,2,5,6,7,8] #[a486,a485,a483,a455,a423,a359,a231]) [(2856,18),(3060,6),(3276,-13),(3400,-24),(3432,-20),(3510,-1),(3640,30),(3900,4),(3969,4),(4116,27),(4158,1),(4312,-36),(4356,4),(4410,-18),(4455,-3),(4620,-20),(4725,-1),(4840,32),(4950,14),(5250,4),(5500,-8)] (by decide +kernel)
def a488 := nextNode [3,5,6,7,8] #[a480,a480,a424,a360,a232]
def a489 := nextNode [0,3,5,6,7,8] #[a488,a481,a457,a425,a361,a233]
def a490 := nextNode [1,3,5,6,7,8] #[a488,a482,a458,a426,a362,a234]
set_option maxRecDepth 100000 in
def a491 := sealNode (nextNode [0,1,3,5,6,7,8] #[a490,a489,a483,a459,a427,a363,a235]) [(1836,36),(1904,126),(2040,-114),(2106,-6),(2184,14),(2288,-140),(2340,-6),(2600,50),(2646,-8),(2673,-18),(2744,-63),(2772,-134),(2835,16),(2904,124),(2940,145),(2970,98),(3080,38),(3150,-69),(3300,-84),(3375,-5),(3500,-20),(3750,20)] (by decide +kernel)
def a492 := nextNode [2,3,5,6,7,8] #[a488,a484,a460,a428,a364,a236]
set_option maxRecDepth 100000 in
def a493 := sealNode (nextNode [0,2,3,5,6,7,8] #[a492,a489,a485,a461,a429,a365,a237]) [(1224,-42),(1360,84),(1404,37),(1560,-74),(1701,-12),(1764,-79),(1782,15),(1848,212),(1890,47),(1936,-112),(1960,-42),(1980,-96),(2025,6),(2100,52),(2200,28),(2250,-24)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a494 := sealNode (nextNode [1,2,3,5,6,7,8] #[a492,a490,a486,a462,a430,a366,a238]) [(936,-35),(1040,70),(1134,14),(1176,84),(1188,7),(1232,-84),(1260,-63),(1320,14),(1350,-7),(1400,-28),(1500,28)] (by decide +kernel)
def a495 := nextNode [0,1,2,3,5,6,7,8] #[a494,a493,a491,a487,a463,a494,a367,a239]
def a496 := nextNode [4,5,6,7,8] #[a480,a480,a432,a368,a240]
def a497 := nextNode [0,4,5,6,7,8] #[a496,a481,a465,a433,a369,a241]
def a498 := nextNode [1,4,5,6,7,8] #[a496,a482,a466,a434,a370,a242]
set_option maxRecDepth 100000 in
def a499 := sealNode (nextNode [0,1,4,5,6,7,8] #[a498,a497,a483,a467,a435,a371,a243]) [(1224,36),(1360,-84),(1404,-6),(1456,105),(1560,-11),(1701,12),(1764,75),(1782,6),(1848,-93),(1890,-66),(1960,-63),(1980,-21),(2025,-5),(2100,42),(2200,68),(2250,25),(2500,-20)] (by decide +kernel)
def a500 := nextNode [2,4,5,6,7,8] #[a496,a484,a468,a436,a372,a244]
set_option maxRecDepth 100000 in
def a501 := sealNode (nextNode [0,2,4,5,6,7,8] #[a500,a497,a485,a469,a437,a373,a245]) [(816,-42),(936,37),(1134,-8),(1176,-63),(1188,-13),(1215,6),(1232,84),(1260,81),(1320,-34),(1350,-30),(1400,-42),(1500,24)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a502 := sealNode (nextNode [1,2,4,5,6,7,8] #[a500,a498,a486,a470,a438,a374,a246]) [(624,-35),(756,-7),(792,7),(810,-7),(840,-21),(880,56),(900,35),(1000,-28)] (by decide +kernel)
def a503 := nextNode [0,1,2,4,5,6,7,8] #[a502,a501,a499,a487,a471,a502,a375,a247]
def a504 := nextNode [3,4,5,6,7,8] #[a496,a488,a472,a440,a376,a248]
set_option maxRecDepth 100000 in
def a505 := sealNode (nextNode [0,3,4,5,6,7,8] #[a504,a497,a489,a473,a441,a377,a249]) [(544,-294),(624,259),(729,36),(756,235),(784,147),(792,-235),(810,-221),(840,-497),(880,238),(900,338),(1000,-70)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a506 := sealNode (nextNode [1,3,4,5,6,7,8] #[a504,a498,a490,a474,a442,a378,a250]) [(416,-245),(486,-42),(504,-217),(528,217),(540,217),(560,245),(600,-231)] (by decide +kernel)
def a507 := nextNode [0,1,3,4,5,6,7,8] #[a506,a505,a499,a491,a475,a506,a379,a251]
set_option maxRecDepth 100000 in
def a508 := sealNode (nextNode [2,3,4,5,6,7,8] #[a504,a500,a492,a476,a444,a380,a252]) [(324,49),(336,196),(352,-196),(360,-196),(400,98)] (by decide +kernel)
def a509 := nextNode [0,2,3,4,5,6,7,8] #[a508,a505,a501,a493,a477,a508,a381,a253]
def a511 := nextNode [0,1,2,3,4,5,6,7,8] #[a509,a509,a507,a503,a495,a479,a509,a509,a255]
def a512 := nextNode (entry := sylEntry 7) (k := 0) [9] #[]
def a513 := nextNode [0,9] #[a512,a512]
def a514 := nextNode [1,9] #[a512,a512]
def a515 := nextNode [0,1,9] #[a514,a513,a514]
def a516 := nextNode (entry := sylEntry 7) (k := 1) [2,9] #[]
def a517 := nextNode [0,2,9] #[a516,a513,a516]
def a518 := nextNode [1,2,9] #[a516,a514,a516]
def a519 := nextNode [0,1,2,9] #[a518,a517,a515,a7]
def a520 := nextNode (entry := sylEntry 7) (k := 1) [3,9] #[]
def a521 := nextNode [0,3,9] #[a520,a520,a520]
def a522 := nextNode [1,3,9] #[a520,a520,a520]
def a523 := nextNode [0,1,3,9] #[a522,a521,a515,a11]
def a524 := nextNode [2,3,9] #[a520,a520,a520]
def a525 := nextNode [0,2,3,9] #[a524,a521,a517,a13]
def a526 := nextNode [1,2,3,9] #[a524,a522,a518,a14]
def a527 := nextNode [0,1,2,3,9] #[a526,a525,a523,a519,a15]
def a528 := nextNode (entry := sylEntry 7) (k := 1) [4,9] #[]
def a529 := nextNode [0,4,9] #[a528,a528,a528]
def a530 := nextNode [1,4,9] #[a528,a528,a528]
def a531 := nextNode [0,1,4,9] #[a530,a529,a530,a19]
def a532 := nextNode [2,4,9] #[a528,a528,a528]
def a533 := nextNode [0,2,4,9] #[a532,a529,a532,a21]
def a534 := nextNode [1,2,4,9] #[a532,a530,a532,a22]
def a535 := nextNode [0,1,2,4,9] #[a534,a533,a531,a519,a23]
def a536 := nextNode (entry := sylEntry 7) (k := 2) [3,4,9] #[]
def a537 := nextNode [0,3,4,9] #[a536,a529,a536,a25]
def a538 := nextNode [1,3,4,9] #[a536,a530,a536,a26]
def a539 := nextNode [0,1,3,4,9] #[a538,a537,a531,a523,a27]
def a540 := nextNode [2,3,4,9] #[a536,a532,a536,a28]
def a541 := nextNode [0,2,3,4,9] #[a540,a537,a533,a525,a29]
def a542 := nextNode [1,2,3,4,9] #[a540,a538,a534,a526,a30]
def a543 := nextNode [0,1,2,3,4,9] #[a542,a541,a539,a535,a527,a31]
def a544 := nextNode (entry := sylEntry 7) (k := 1) [5,9] #[]
def a545 := nextNode [0,5,9] #[a544,a544,a544]
def a546 := nextNode [1,5,9] #[a544,a544,a544]
def a547 := nextNode [0,1,5,9] #[a546,a545,a546,a35]
def a548 := nextNode [2,5,9] #[a544,a544,a544]
def a549 := nextNode [0,2,5,9] #[a548,a545,a548,a37]
def a550 := nextNode [1,2,5,9] #[a548,a546,a548,a38]
def a551 := nextNode [0,1,2,5,9] #[a550,a549,a547,a550,a39]
def a552 := nextNode (entry := sylEntry 7) (k := 2) [3,5,9] #[]
def a553 := nextNode [0,3,5,9] #[a552,a545,a552,a41]
def a554 := nextNode [1,3,5,9] #[a552,a546,a552,a42]
def a555 := nextNode [0,1,3,5,9] #[a554,a553,a547,a554,a43]
def a556 := nextNode [2,3,5,9] #[a552,a548,a552,a44]
def a557 := nextNode [0,2,3,5,9] #[a556,a553,a549,a556,a45]
def a558 := nextNode [1,2,3,5,9] #[a556,a554,a550,a556,a46]
def a559 := nextNode [0,1,2,3,5,9] #[a558,a557,a555,a551,a527,a47]
def a560 := nextNode (entry := sylEntry 7) (k := 2) [4,5,9] #[]
def a561 := nextNode [0,4,5,9] #[a560,a560,a560,a49]
def a562 := nextNode [1,4,5,9] #[a560,a560,a560,a50]
def a563 := nextNode [0,1,4,5,9] #[a562,a561,a547,a562,a51]
def a564 := nextNode [2,4,5,9] #[a560,a560,a560,a52]
def a565 := nextNode [0,2,4,5,9] #[a564,a561,a549,a564,a53]
def a566 := nextNode [1,2,4,5,9] #[a564,a562,a550,a564,a54]
def a567 := nextNode [0,1,2,4,5,9] #[a566,a565,a563,a551,a535,a55]
def a568 := nextNode [3,4,5,9] #[a560,a560,a560,a56]
def a569 := nextNode [0,3,4,5,9] #[a568,a561,a553,a568,a57]
def a570 := nextNode [1,3,4,5,9] #[a568,a562,a554,a568,a58]
def a571 := nextNode [0,1,3,4,5,9] #[a570,a569,a563,a555,a539,a59]
def a576 := nextNode [6,9] #[a512,a512]
def a577 := nextNode [0,6,9] #[a576,a513,a576]
def a578 := nextNode [1,6,9] #[a576,a514,a576]
def a579 := nextNode [0,1,6,9] #[a578,a577,a515,a67]
def a580 := nextNode [2,6,9] #[a576,a516,a576]
def a581 := nextNode [0,2,6,9] #[a580,a577,a517,a69]
def a582 := nextNode [1,2,6,9] #[a580,a578,a518,a70]
def a583 := nextNode [0,1,2,6,9] #[a582,a581,a579,a519,a71]
def a584 := nextNode [3,6,9] #[a520,a520,a520]
def a585 := nextNode [0,3,6,9] #[a584,a577,a521,a73]
def a586 := nextNode [1,3,6,9] #[a584,a578,a522,a74]
def a587 := nextNode [0,1,3,6,9] #[a586,a585,a579,a523,a75]
def a588 := nextNode [2,3,6,9] #[a584,a580,a524,a76]
def a589 := nextNode [0,2,3,6,9] #[a588,a585,a581,a525,a77]
def a590 := nextNode [1,2,3,6,9] #[a588,a586,a582,a526,a78]
def a591 := nextNode [0,1,2,3,6,9] #[a590,a589,a587,a583,a527,a79]
def a592 := nextNode [4,6,9] #[a528,a528,a528]
def a593 := nextNode [0,4,6,9] #[a592,a592,a529,a81]
def a594 := nextNode [1,4,6,9] #[a592,a592,a530,a82]
def a595 := nextNode [0,1,4,6,9] #[a594,a593,a579,a531,a83]
def a596 := nextNode [2,4,6,9] #[a592,a592,a532,a84]
def a597 := nextNode [0,2,4,6,9] #[a596,a593,a581,a533,a85]
def a598 := nextNode [1,2,4,6,9] #[a596,a594,a582,a534,a86]
def a599 := nextNode [0,1,2,4,6,9] #[a598,a597,a595,a583,a535,a87]
def a600 := nextNode [3,4,6,9] #[a592,a592,a536,a88]
def a601 := nextNode [0,3,4,6,9] #[a600,a593,a585,a537,a89]
def a602 := nextNode [1,3,4,6,9] #[a600,a594,a586,a538,a90]
def a603 := nextNode [0,1,3,4,6,9] #[a602,a601,a595,a587,a539,a91]
def a604 := nextNode [2,3,4,6,9] #[a600,a596,a588,a540,a92]
def a605 := nextNode [0,2,3,4,6,9] #[a604,a601,a597,a589,a541,a93]
def a606 := nextNode [1,2,3,4,6,9] #[a604,a602,a598,a590,a542,a94]
set_option maxRecDepth 100000 in
def a607 := sealNode (nextNode [0,1,2,3,4,6,9] #[a606,a605,a603,a599,a591,a543,a95]) [(1224,6),(1360,-12),(1404,-1),(1456,15),(1560,-3),(1701,2),(1764,12),(1782,1),(1848,-15),(1890,-11),(1960,-9),(1980,-3),(2025,-1),(2100,6),(2200,12),(2250,5),(2500,-4)] (by decide +kernel)
def a608 := nextNode [5,6,9] #[a544,a544,a544]
def a609 := nextNode [0,5,6,9] #[a608,a608,a545,a97]
def a610 := nextNode [1,5,6,9] #[a608,a608,a546,a98]
def a611 := nextNode [0,1,5,6,9] #[a610,a609,a610,a547,a99]
def a612 := nextNode [2,5,6,9] #[a608,a608,a548,a100]
def a613 := nextNode [0,2,5,6,9] #[a612,a609,a612,a549,a101]
def a614 := nextNode [1,2,5,6,9] #[a612,a610,a612,a550,a102]
def a615 := nextNode [0,1,2,5,6,9] #[a614,a613,a611,a583,a551,a103]
def a616 := nextNode [3,5,6,9] #[a608,a608,a552,a104]
def a617 := nextNode [0,3,5,6,9] #[a616,a609,a616,a553,a105]
def a618 := nextNode [1,3,5,6,9] #[a616,a610,a616,a554,a106]
def a619 := nextNode [0,1,3,5,6,9] #[a618,a617,a611,a587,a555,a107]
def a620 := nextNode [2,3,5,6,9] #[a616,a612,a616,a556,a108]
def a621 := nextNode [0,2,3,5,6,9] #[a620,a617,a613,a589,a557,a109]
def a622 := nextNode [1,2,3,5,6,9] #[a620,a618,a614,a590,a558,a110]
set_option maxRecDepth 100000 in
def a623 := sealNode (nextNode [0,1,2,3,5,6,9] #[a622,a621,a619,a615,a591,a559,a111]) [(816,6),(936,-6),(1134,1),(1176,9),(1188,2),(1215,-1),(1232,-12),(1260,-12),(1320,6),(1350,5),(1400,6),(1500,-4)] (by decide +kernel)
def a624 := nextNode [4,5,6,9] #[a560,a560,a560,a112]
def a625 := nextNode [0,4,5,6,9] #[a624,a609,a624,a561,a113]
def a626 := nextNode [1,4,5,6,9] #[a624,a610,a624,a562,a114]
def a627 := nextNode [0,1,4,5,6,9] #[a626,a625,a611,a595,a563,a115]
def a628 := nextNode [2,4,5,6,9] #[a624,a612,a624,a564,a116]
def a629 := nextNode [0,2,4,5,6,9] #[a628,a625,a613,a597,a565,a117]
def a630 := nextNode [1,2,4,5,6,9] #[a628,a626,a614,a598,a566,a118]
set_option maxRecDepth 100000 in
def a631 := sealNode (nextNode [0,1,2,4,5,6,9] #[a630,a629,a627,a615,a599,a567,a119]) [(544,42),(624,-42),(729,-6),(756,-36),(784,-12),(792,42),(810,36),(840,66),(880,-42),(900,-54),(1000,14)] (by decide +kernel)
def a632 := nextNode [3,4,5,6,9] #[a624,a616,a624,a568,a120]
def a633 := nextNode [0,3,4,5,6,9] #[a632,a625,a617,a601,a569,a121]
def a634 := nextNode [1,3,4,5,6,9] #[a632,a626,a618,a602,a570,a122]
set_option maxRecDepth 100000 in
def a635 := sealNode (nextNode [0,1,3,4,5,6,9] #[a634,a633,a627,a619,a603,a571,a123]) [(486,1),(504,3),(540,-5),(560,-6),(600,6)] (by decide +kernel)
def a640 := nextNode [7,9] #[a512,a512]
def a641 := nextNode [0,7,9] #[a640,a513,a640]
def a642 := nextNode [1,7,9] #[a640,a514,a640]
def a643 := nextNode [0,1,7,9] #[a642,a641,a515,a131]
def a644 := nextNode [2,7,9] #[a640,a516,a640]
def a645 := nextNode [0,2,7,9] #[a644,a641,a517,a133]
def a646 := nextNode [1,2,7,9] #[a644,a642,a518,a134]
def a647 := nextNode [0,1,2,7,9] #[a646,a645,a643,a519,a135]
def a648 := nextNode [3,7,9] #[a520,a520,a520]
def a649 := nextNode [0,3,7,9] #[a648,a641,a521,a137]
def a650 := nextNode [1,3,7,9] #[a648,a642,a522,a138]
def a651 := nextNode [0,1,3,7,9] #[a650,a649,a643,a523,a139]
def a652 := nextNode [2,3,7,9] #[a648,a644,a524,a140]
def a653 := nextNode [0,2,3,7,9] #[a652,a649,a645,a525,a141]
def a654 := nextNode [1,2,3,7,9] #[a652,a650,a646,a526,a142]
def a655 := nextNode [0,1,2,3,7,9] #[a654,a653,a651,a647,a527,a143]
def a656 := nextNode [4,7,9] #[a528,a528,a528]
def a657 := nextNode [0,4,7,9] #[a656,a656,a529,a145]
def a658 := nextNode [1,4,7,9] #[a656,a656,a530,a146]
def a659 := nextNode [0,1,4,7,9] #[a658,a657,a643,a531,a147]
def a660 := nextNode [2,4,7,9] #[a656,a656,a532,a148]
def a661 := nextNode [0,2,4,7,9] #[a660,a657,a645,a533,a149]
def a662 := nextNode [1,2,4,7,9] #[a660,a658,a646,a534,a150]
def a663 := nextNode [0,1,2,4,7,9] #[a662,a661,a659,a647,a535,a151]
def a664 := nextNode [3,4,7,9] #[a656,a656,a536,a152]
def a665 := nextNode [0,3,4,7,9] #[a664,a657,a649,a537,a153]
def a666 := nextNode [1,3,4,7,9] #[a664,a658,a650,a538,a154]
def a667 := nextNode [0,1,3,4,7,9] #[a666,a665,a659,a651,a539,a155]
def a668 := nextNode [2,3,4,7,9] #[a664,a660,a652,a540,a156]
def a669 := nextNode [0,2,3,4,7,9] #[a668,a665,a661,a653,a541,a157]
def a670 := nextNode [1,2,3,4,7,9] #[a668,a666,a662,a654,a542,a158]
def a672 := nextNode [5,7,9] #[a544,a544,a544]
def a673 := nextNode [0,5,7,9] #[a672,a672,a545,a161]
def a674 := nextNode [1,5,7,9] #[a672,a672,a546,a162]
def a675 := nextNode [0,1,5,7,9] #[a674,a673,a674,a547,a163]
def a676 := nextNode [2,5,7,9] #[a672,a672,a548,a164]
def a677 := nextNode [0,2,5,7,9] #[a676,a673,a676,a549,a165]
def a678 := nextNode [1,2,5,7,9] #[a676,a674,a676,a550,a166]
def a679 := nextNode [0,1,2,5,7,9] #[a678,a677,a675,a647,a551,a167]
def a680 := nextNode [3,5,7,9] #[a672,a672,a552,a168]
def a681 := nextNode [0,3,5,7,9] #[a680,a673,a680,a553,a169]
def a682 := nextNode [1,3,5,7,9] #[a680,a674,a680,a554,a170]
def a683 := nextNode [0,1,3,5,7,9] #[a682,a681,a675,a651,a555,a171]
def a684 := nextNode [2,3,5,7,9] #[a680,a676,a680,a556,a172]
def a685 := nextNode [0,2,3,5,7,9] #[a684,a681,a677,a653,a557,a173]
def a686 := nextNode [1,2,3,5,7,9] #[a684,a682,a678,a654,a558,a174]
def a688 := nextNode [4,5,7,9] #[a560,a560,a560,a176]
def a689 := nextNode [0,4,5,7,9] #[a688,a673,a688,a561,a177]
def a690 := nextNode [1,4,5,7,9] #[a688,a674,a688,a562,a178]
def a691 := nextNode [0,1,4,5,7,9] #[a690,a689,a675,a659,a563,a179]
def a692 := nextNode [2,4,5,7,9] #[a688,a676,a688,a564,a180]
def a693 := nextNode [0,2,4,5,7,9] #[a692,a689,a677,a661,a565,a181]
def a694 := nextNode [1,2,4,5,7,9] #[a692,a690,a678,a662,a566,a182]
def a696 := nextNode [3,4,5,7,9] #[a688,a680,a688,a568,a184]
def a697 := nextNode [0,3,4,5,7,9] #[a696,a689,a681,a665,a569,a185]
def a698 := nextNode [1,3,4,5,7,9] #[a696,a690,a682,a666,a570,a186]
def a704 := nextNode [6,7,9] #[a640,a576,a640]
def a705 := nextNode [0,6,7,9] #[a704,a641,a577,a193]
def a706 := nextNode [1,6,7,9] #[a704,a642,a578,a194]
def a707 := nextNode [0,1,6,7,9] #[a706,a705,a643,a579,a195]
def a708 := nextNode [2,6,7,9] #[a704,a644,a580,a196]
def a709 := nextNode [0,2,6,7,9] #[a708,a705,a645,a581,a197]
def a710 := nextNode [1,2,6,7,9] #[a708,a706,a646,a582,a198]
def a711 := nextNode [0,1,2,6,7,9] #[a710,a709,a707,a647,a583,a199]
def a712 := nextNode [3,6,7,9] #[a704,a648,a584,a200]
def a713 := nextNode [0,3,6,7,9] #[a712,a705,a649,a585,a201]
def a714 := nextNode [1,3,6,7,9] #[a712,a706,a650,a586,a202]
def a715 := nextNode [0,1,3,6,7,9] #[a714,a713,a707,a651,a587,a203]
def a716 := nextNode [2,3,6,7,9] #[a712,a708,a652,a588,a204]
def a717 := nextNode [0,2,3,6,7,9] #[a716,a713,a709,a653,a589,a205]
def a718 := nextNode [1,2,3,6,7,9] #[a716,a714,a710,a654,a590,a206]
set_option maxRecDepth 100000 in
def a719 := sealNode (nextNode [0,1,2,3,6,7,9] #[a718,a717,a715,a711,a655,a591,a207]) [(4056,-25),(4284,-6),(4488,24),(4590,-6),(4760,-36),(4914,6),(5096,45),(5100,24),(5148,6),(5265,-4),(5460,-44),(5720,40),(5850,21),(6237,6),(6468,39),(6500,-20),(6534,3),(6615,-4),(6776,-48),(6860,-27),(6930,-34),(7260,-16),(7350,18),(7425,1),(7700,44),(7875,1),(8250,-4),(8750,-4)] (by decide +kernel)
def a720 := nextNode [4,6,7,9] #[a656,a656,a592,a208]
def a721 := nextNode [0,4,6,7,9] #[a720,a705,a657,a593,a209]
def a722 := nextNode [1,4,6,7,9] #[a720,a706,a658,a594,a210]
def a723 := nextNode [0,1,4,6,7,9] #[a722,a721,a707,a659,a595,a211]
def a724 := nextNode [2,4,6,7,9] #[a720,a708,a660,a596,a212]
def a725 := nextNode [0,2,4,6,7,9] #[a724,a721,a709,a661,a597,a213]
def a726 := nextNode [1,2,4,6,7,9] #[a724,a722,a710,a662,a598,a214]
set_option maxRecDepth 100000 in
def a727 := sealNode (nextNode [0,1,2,4,6,7,9] #[a726,a725,a723,a711,a663,a599,a215]) [(2704,-175),(2754,-36),(2856,-168),(2992,168),(3060,144),(3159,-24),(3276,-152),(3400,-60),(3432,182),(3510,156),(3640,290),(3900,-230),(3969,8),(4116,48),(4158,8),(4312,-48),(4356,-7),(4410,-40),(4455,24),(4620,142),(4725,-20),(4840,-168),(4900,-103),(4950,-130),(5250,90),(5500,116),(5625,5),(6250,-20)] (by decide +kernel)
def a728 := nextNode [3,4,6,7,9] #[a720,a712,a664,a600,a216]
def a729 := nextNode [0,3,4,6,7,9] #[a728,a721,a713,a665,a601,a217]
def a730 := nextNode [1,3,4,6,7,9] #[a728,a722,a714,a666,a602,a218]
set_option maxRecDepth 100000 in
def a731 := sealNode (nextNode [0,1,3,4,6,7,9] #[a730,a729,a723,a715,a667,a603,a219]) [(1836,6),(2040,-12),(2106,4),(2184,15),(2340,-23),(2600,20),(2772,-3),(2835,2),(2940,15),(2970,-3),(3080,-24),(3150,-8),(3300,16),(3375,-1),(3500,-8),(3750,4)] (by decide +kernel)
def a732 := nextNode [2,3,4,6,7,9] #[a728,a724,a716,a668,a604,a220]
set_option maxRecDepth 100000 in
def a733 := sealNode (nextNode [0,2,3,4,6,7,9] #[a732,a729,a725,a717,a669,a605,a221]) [(1224,42),(1360,-84),(1404,-2),(1456,105),(1560,-31),(1701,12),(1764,72),(1782,6),(1848,-93),(1890,-68),(1960,-63),(1980,-23),(2025,-6),(2100,46),(2200,84),(2250,31),(2500,-28)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a734 := sealNode (nextNode [1,2,3,4,6,7,9] #[a732,a730,a726,a718,a670,a606,a222]) [(936,35),(1040,-70),(1134,-14),(1176,-84),(1188,-7),(1232,84),(1260,63),(1320,-14),(1350,7),(1400,28),(1500,-28)] (by decide +kernel)
def a735 := nextNode [0,1,2,3,4,6,7,9] #[a734,a733,a731,a727,a719,a734,a607,a223]
def a736 := nextNode [5,6,7,9] #[a672,a672,a608,a224]
def a737 := nextNode [0,5,6,7,9] #[a736,a736,a673,a609,a225]
def a738 := nextNode [1,5,6,7,9] #[a736,a736,a674,a610,a226]
def a739 := nextNode [0,1,5,6,7,9] #[a738,a737,a707,a675,a611,a227]
def a740 := nextNode [2,5,6,7,9] #[a736,a736,a676,a612,a228]
def a741 := nextNode [0,2,5,6,7,9] #[a740,a737,a709,a677,a613,a229]
def a742 := nextNode [1,2,5,6,7,9] #[a740,a738,a710,a678,a614,a230]
set_option maxRecDepth 100000 in
def a743 := sealNode (nextNode [0,1,2,5,6,7,9] #[a742,a741,a739,a711,a679,a615,a231]) [(1836,-36),(1904,-126),(2040,114),(2106,6),(2184,1),(2288,140),(2340,11),(2600,-70),(2646,4),(2673,18),(2744,36),(2772,127),(2835,-16),(2904,-140),(2940,-127),(2970,-95),(3080,10),(3150,70),(3300,72),(3375,5),(3500,16),(3750,-20)] (by decide +kernel)
def a744 := nextNode [3,5,6,7,9] #[a736,a736,a680,a616,a232]
def a745 := nextNode [0,3,5,6,7,9] #[a744,a737,a713,a681,a617,a233]
def a746 := nextNode [1,3,5,6,7,9] #[a744,a738,a714,a682,a618,a234]
set_option maxRecDepth 100000 in
def a747 := sealNode (nextNode [0,1,3,5,6,7,9] #[a746,a745,a739,a715,a683,a619,a235]) [(1224,6),(1404,-1),(1560,-10),(1782,-3),(1848,-12),(1890,3),(1960,18),(1980,16),(2025,-1),(2100,-20),(2250,4)] (by decide +kernel)
def a748 := nextNode [2,3,5,6,7,9] #[a744,a740,a716,a684,a620,a236]
set_option maxRecDepth 100000 in
def a749 := sealNode (nextNode [0,2,3,5,6,7,9] #[a748,a745,a741,a717,a685,a621,a237]) [(816,42),(936,-37),(1134,6),(1176,54),(1188,9),(1215,-6),(1232,-84),(1260,-71),(1320,42),(1350,31),(1400,42),(1500,-28)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a750 := sealNode (nextNode [1,2,3,5,6,7,9] #[a748,a746,a742,a718,a686,a622,a238]) [(624,35),(756,-7),(784,-63),(792,-35),(810,7),(840,91),(900,-28)] (by decide +kernel)
def a751 := nextNode [0,1,2,3,5,6,7,9] #[a750,a749,a747,a743,a719,a750,a623,a239]
def a752 := nextNode [4,5,6,7,9] #[a736,a736,a688,a624,a240]
def a753 := nextNode [0,4,5,6,7,9] #[a752,a737,a721,a689,a625,a241]
def a754 := nextNode [1,4,5,6,7,9] #[a752,a738,a722,a690,a626,a242]
set_option maxRecDepth 100000 in
def a755 := sealNode (nextNode [0,1,4,5,6,7,9] #[a754,a753,a739,a723,a691,a627,a243]) [(816,42),(936,-7),(1040,-70),(1134,-4),(1176,-12),(1188,7),(1215,-6),(1260,-27),(1320,28),(1350,35),(1400,58),(1500,-44)] (by decide +kernel)
def a756 := nextNode [2,4,5,6,7,9] #[a752,a740,a724,a692,a628,a244]
set_option maxRecDepth 100000 in
def a757 := sealNode (nextNode [0,2,4,5,6,7,9] #[a756,a753,a741,a725,a693,a629,a245]) [(544,294),(624,-259),(729,-36),(756,-220),(784,-84),(792,259),(810,222),(840,433),(880,-294),(900,-349),(1000,98)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a758 := sealNode (nextNode [1,2,4,5,6,7,9] #[a756,a754,a742,a726,a694,a630,a246]) [(416,245),(486,42),(504,224),(528,-245),(540,-210),(560,-203),(600,203)] (by decide +kernel)
def a759 := nextNode [0,1,2,4,5,6,7,9] #[a758,a757,a755,a743,a727,a758,a631,a247]
def a760 := nextNode [3,4,5,6,7,9] #[a752,a744,a728,a696,a632,a248]
set_option maxRecDepth 100000 in
def a761 := sealNode (nextNode [0,3,4,5,6,7,9] #[a760,a753,a745,a729,a697,a633,a249]) [(486,6),(504,18),(540,-32),(560,-42),(600,42)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a762 := sealNode (nextNode [1,3,4,5,6,7,9] #[a760,a754,a746,a730,a698,a634,a250]) [(324,-7),(336,-21),(360,21)] (by decide +kernel)
def a763 := nextNode [0,1,3,4,5,6,7,9] #[a762,a761,a755,a747,a731,a762,a635,a251]
def a768 := nextNode (entry := sylEntry 7) (k := 1) [8,9] #[]
def a769 := nextNode [0,8,9] #[a768,a513,a768]
def a770 := nextNode [1,8,9] #[a768,a514,a768]
def a771 := nextNode [0,1,8,9] #[a770,a769,a515,a259]
def a772 := nextNode [2,8,9] #[a768,a516,a768]
def a773 := nextNode [0,2,8,9] #[a772,a769,a517,a261]
def a774 := nextNode [1,2,8,9] #[a772,a770,a518,a262]
def a775 := nextNode [0,1,2,8,9] #[a774,a773,a771,a519,a263]
def a776 := nextNode [3,8,9] #[a520,a520,a520]
def a777 := nextNode [0,3,8,9] #[a776,a769,a521,a265]
def a778 := nextNode [1,3,8,9] #[a776,a770,a522,a266]
def a779 := nextNode [0,1,3,8,9] #[a778,a777,a771,a523,a267]
def a780 := nextNode [2,3,8,9] #[a776,a772,a524,a268]
def a781 := nextNode [0,2,3,8,9] #[a780,a777,a773,a525,a269]
def a782 := nextNode [1,2,3,8,9] #[a780,a778,a774,a526,a270]
def a783 := nextNode [0,1,2,3,8,9] #[a782,a781,a779,a775,a527,a271]
def a784 := nextNode [4,8,9] #[a528,a528,a528]
def a785 := nextNode [0,4,8,9] #[a784,a784,a529,a273]
def a786 := nextNode [1,4,8,9] #[a784,a784,a530,a274]
def a787 := nextNode [0,1,4,8,9] #[a786,a785,a771,a531,a275]
def a788 := nextNode [2,4,8,9] #[a784,a784,a532,a276]
def a789 := nextNode [0,2,4,8,9] #[a788,a785,a773,a533,a277]
def a790 := nextNode [1,2,4,8,9] #[a788,a786,a774,a534,a278]
def a791 := nextNode [0,1,2,4,8,9] #[a790,a789,a787,a775,a535,a279]
def a792 := nextNode [3,4,8,9] #[a784,a784,a536,a280]
def a793 := nextNode [0,3,4,8,9] #[a792,a785,a777,a537,a281]
def a794 := nextNode [1,3,4,8,9] #[a792,a786,a778,a538,a282]
def a795 := nextNode [0,1,3,4,8,9] #[a794,a793,a787,a779,a539,a283]
def a796 := nextNode [2,3,4,8,9] #[a792,a788,a780,a540,a284]
def a797 := nextNode [0,2,3,4,8,9] #[a796,a793,a789,a781,a541,a285]
def a800 := nextNode [5,8,9] #[a544,a544,a544]
def a801 := nextNode [0,5,8,9] #[a800,a800,a545,a289]
def a802 := nextNode [1,5,8,9] #[a800,a800,a546,a290]
def a803 := nextNode [0,1,5,8,9] #[a802,a801,a802,a547,a291]
def a804 := nextNode [2,5,8,9] #[a800,a800,a548,a292]
def a805 := nextNode [0,2,5,8,9] #[a804,a801,a804,a549,a293]
def a806 := nextNode [1,2,5,8,9] #[a804,a802,a804,a550,a294]
def a807 := nextNode [0,1,2,5,8,9] #[a806,a805,a803,a775,a551,a295]
def a808 := nextNode [3,5,8,9] #[a800,a800,a552,a296]
def a809 := nextNode [0,3,5,8,9] #[a808,a801,a808,a553,a297]
def a810 := nextNode [1,3,5,8,9] #[a808,a802,a808,a554,a298]
def a811 := nextNode [0,1,3,5,8,9] #[a810,a809,a803,a779,a555,a299]
def a812 := nextNode [2,3,5,8,9] #[a808,a804,a808,a556,a300]
def a813 := nextNode [0,2,3,5,8,9] #[a812,a809,a805,a781,a557,a301]
def a816 := nextNode [4,5,8,9] #[a560,a560,a560,a304]
def a817 := nextNode [0,4,5,8,9] #[a816,a801,a816,a561,a305]
def a818 := nextNode [1,4,5,8,9] #[a816,a802,a816,a562,a306]
def a819 := nextNode [0,1,4,5,8,9] #[a818,a817,a803,a787,a563,a307]
def a820 := nextNode [2,4,5,8,9] #[a816,a804,a816,a564,a308]
def a821 := nextNode [0,2,4,5,8,9] #[a820,a817,a805,a789,a565,a309]
def a824 := nextNode [3,4,5,8,9] #[a816,a808,a816,a568,a312]
def a825 := nextNode [0,3,4,5,8,9] #[a824,a817,a809,a793,a569,a313]
def a832 := nextNode [6,8,9] #[a768,a576,a768]
def a833 := nextNode [0,6,8,9] #[a832,a769,a577,a321]
def a834 := nextNode [1,6,8,9] #[a832,a770,a578,a322]
def a835 := nextNode [0,1,6,8,9] #[a834,a833,a771,a579,a323]
def a836 := nextNode [2,6,8,9] #[a832,a772,a580,a324]
def a837 := nextNode [0,2,6,8,9] #[a836,a833,a773,a581,a325]
def a838 := nextNode [1,2,6,8,9] #[a836,a834,a774,a582,a326]
def a839 := nextNode [0,1,2,6,8,9] #[a838,a837,a835,a775,a583,a327]
def a840 := nextNode [3,6,8,9] #[a832,a776,a584,a328]
def a841 := nextNode [0,3,6,8,9] #[a840,a833,a777,a585,a329]
def a842 := nextNode [1,3,6,8,9] #[a840,a834,a778,a586,a330]
def a843 := nextNode [0,1,3,6,8,9] #[a842,a841,a835,a779,a587,a331]
def a844 := nextNode [2,3,6,8,9] #[a840,a836,a780,a588,a332]
def a845 := nextNode [0,2,3,6,8,9] #[a844,a841,a837,a781,a589,a333]
def a846 := nextNode [1,2,3,6,8,9] #[a844,a842,a838,a782,a590,a334]
set_option maxRecDepth 100000 in
def a847 := sealNode (nextNode [0,1,2,3,6,8,9] #[a846,a845,a843,a839,a783,a591,a335]) [(2856,18),(3060,6),(3276,-13),(3400,-24),(3432,-20),(3510,-1),(3640,30),(3900,4),(3969,4),(4116,27),(4158,1),(4312,-36),(4356,4),(4410,-18),(4455,-3),(4620,-20),(4725,-1),(4840,32),(4950,14),(5250,4),(5500,-8)] (by decide +kernel)
def a848 := nextNode [4,6,8,9] #[a784,a784,a592,a336]
def a849 := nextNode [0,4,6,8,9] #[a848,a833,a785,a593,a337]
def a850 := nextNode [1,4,6,8,9] #[a848,a834,a786,a594,a338]
def a851 := nextNode [0,1,4,6,8,9] #[a850,a849,a835,a787,a595,a339]
def a852 := nextNode [2,4,6,8,9] #[a848,a836,a788,a596,a340]
def a853 := nextNode [0,2,4,6,8,9] #[a852,a849,a837,a789,a597,a341]
def a854 := nextNode [1,2,4,6,8,9] #[a852,a850,a838,a790,a598,a342]
set_option maxRecDepth 100000 in
def a855 := sealNode (nextNode [0,1,2,4,6,8,9] #[a854,a853,a851,a839,a791,a599,a343]) [(1836,36),(1904,126),(2040,-114),(2106,-6),(2184,-1),(2288,-140),(2340,-11),(2600,70),(2646,-4),(2673,-18),(2744,-36),(2772,-127),(2835,16),(2904,140),(2940,127),(2970,95),(3080,-10),(3150,-70),(3300,-72),(3375,-5),(3500,-16),(3750,20)] (by decide +kernel)
def a856 := nextNode [3,4,6,8,9] #[a848,a840,a792,a600,a344]
def a857 := nextNode [0,3,4,6,8,9] #[a856,a849,a841,a793,a601,a345]
def a858 := nextNode [1,3,4,6,8,9] #[a856,a850,a842,a794,a602,a346]
set_option maxRecDepth 100000 in
def a859 := sealNode (nextNode [0,1,3,4,6,8,9] #[a858,a857,a851,a843,a795,a603,a347]) [(1224,-42),(1360,84),(1404,7),(1456,-105),(1560,21),(1701,-12),(1764,-75),(1782,-3),(1848,105),(1890,63),(1960,45),(1980,5),(2025,6),(2100,-22),(2200,-68),(2250,-29),(2500,20)] (by decide +kernel)
def a860 := nextNode [2,3,4,6,8,9] #[a856,a852,a844,a796,a604,a348]
set_option maxRecDepth 100000 in
def a861 := sealNode (nextNode [0,2,3,4,6,8,9] #[a860,a857,a853,a845,a797,a605,a349]) [(1134,2),(1176,9),(1188,4),(1260,-10),(1320,-8),(1350,-1),(1500,4)] (by decide +kernel)
def a864 := nextNode [5,6,8,9] #[a800,a800,a608,a352]
def a865 := nextNode [0,5,6,8,9] #[a864,a864,a801,a609,a353]
def a866 := nextNode [1,5,6,8,9] #[a864,a864,a802,a610,a354]
def a867 := nextNode [0,1,5,6,8,9] #[a866,a865,a835,a803,a611,a355]
def a868 := nextNode [2,5,6,8,9] #[a864,a864,a804,a612,a356]
def a869 := nextNode [0,2,5,6,8,9] #[a868,a865,a837,a805,a613,a357]
def a870 := nextNode [1,2,5,6,8,9] #[a868,a866,a838,a806,a614,a358]
set_option maxRecDepth 100000 in
def a871 := sealNode (nextNode [0,1,2,5,6,8,9] #[a870,a869,a867,a839,a807,a615,a359]) [(1224,36),(1360,-84),(1404,-36),(1560,84),(1701,12),(1764,79),(1782,-12),(1848,-200),(1890,-50),(1936,112),(1960,24),(1980,80),(2025,-5),(2100,-32),(2200,-28),(2250,20)] (by decide +kernel)
def a872 := nextNode [3,5,6,8,9] #[a864,a864,a808,a616,a360]
def a873 := nextNode [0,3,5,6,8,9] #[a872,a865,a841,a809,a617,a361]
def a874 := nextNode [1,3,5,6,8,9] #[a872,a866,a842,a810,a618,a362]
set_option maxRecDepth 100000 in
def a875 := sealNode (nextNode [0,1,3,5,6,8,9] #[a874,a873,a867,a843,a811,a619,a363]) [(816,-42),(936,42),(1134,-8),(1176,-63),(1188,-10),(1215,6),(1232,84),(1260,80),(1320,-50),(1350,-29),(1400,-30),(1500,20)] (by decide +kernel)
def a876 := nextNode [2,3,5,6,8,9] #[a872,a868,a844,a812,a620,a364]
set_option maxRecDepth 100000 in
def a877 := sealNode (nextNode [0,2,3,5,6,8,9] #[a876,a873,a869,a845,a813,a621,a365]) [(756,-1),(792,4),(810,-1),(840,-6),(900,4)] (by decide +kernel)
def a880 := nextNode [4,5,6,8,9] #[a864,a864,a816,a624,a368]
def a881 := nextNode [0,4,5,6,8,9] #[a880,a865,a849,a817,a625,a369]
def a882 := nextNode [1,4,5,6,8,9] #[a880,a866,a850,a818,a626,a370]
set_option maxRecDepth 100000 in
def a883 := sealNode (nextNode [0,1,4,5,6,8,9] #[a882,a881,a867,a851,a819,a627,a371]) [(544,-294),(624,294),(729,36),(756,227),(784,84),(792,-266),(810,-215),(840,-412),(880,238),(900,314),(1000,-70)] (by decide +kernel)
def a884 := nextNode [2,4,5,6,8,9] #[a880,a868,a852,a820,a628,a372]
set_option maxRecDepth 100000 in
def a885 := sealNode (nextNode [0,2,4,5,6,8,9] #[a884,a881,a869,a853,a821,a629,a373]) [(486,-6),(504,-25),(528,28),(540,25),(600,-14)] (by decide +kernel)
def a888 := nextNode [3,4,5,6,8,9] #[a880,a872,a856,a824,a632,a376]
set_option maxRecDepth 100000 in
def a889 := sealNode (nextNode [0,3,4,5,6,8,9] #[a888,a881,a873,a857,a825,a633,a377]) [(324,7),(336,21),(360,-21)] (by decide +kernel)
def a896 := nextNode [7,8,9] #[a768,a640,a768]
def a897 := nextNode [0,7,8,9] #[a896,a769,a641,a385]
def a898 := nextNode [1,7,8,9] #[a896,a770,a642,a386]
def a899 := nextNode [0,1,7,8,9] #[a898,a897,a771,a643,a387]
def a900 := nextNode [2,7,8,9] #[a896,a772,a644,a388]
def a901 := nextNode [0,2,7,8,9] #[a900,a897,a773,a645,a389]
def a902 := nextNode [1,2,7,8,9] #[a900,a898,a774,a646,a390]
def a903 := nextNode [0,1,2,7,8,9] #[a902,a901,a899,a775,a647,a391]
def a904 := nextNode [3,7,8,9] #[a896,a776,a648,a392]
def a905 := nextNode [0,3,7,8,9] #[a904,a897,a777,a649,a393]
def a906 := nextNode [1,3,7,8,9] #[a904,a898,a778,a650,a394]
def a907 := nextNode [0,1,3,7,8,9] #[a906,a905,a899,a779,a651,a395]
def a908 := nextNode [2,3,7,8,9] #[a904,a900,a780,a652,a396]
def a909 := nextNode [0,2,3,7,8,9] #[a908,a905,a901,a781,a653,a397]
def a910 := nextNode [1,2,3,7,8,9] #[a908,a906,a902,a782,a654,a398]
def a912 := nextNode [4,7,8,9] #[a784,a784,a656,a400]
def a913 := nextNode [0,4,7,8,9] #[a912,a897,a785,a657,a401]
def a914 := nextNode [1,4,7,8,9] #[a912,a898,a786,a658,a402]
def a915 := nextNode [0,1,4,7,8,9] #[a914,a913,a899,a787,a659,a403]
def a916 := nextNode [2,4,7,8,9] #[a912,a900,a788,a660,a404]
def a917 := nextNode [0,2,4,7,8,9] #[a916,a913,a901,a789,a661,a405]
def a918 := nextNode [1,2,4,7,8,9] #[a916,a914,a902,a790,a662,a406]
def a920 := nextNode [3,4,7,8,9] #[a912,a904,a792,a664,a408]
def a921 := nextNode [0,3,4,7,8,9] #[a920,a913,a905,a793,a665,a409]
def a922 := nextNode [1,3,4,7,8,9] #[a920,a914,a906,a794,a666,a410]
def a924 := nextNode [2,3,4,7,8,9] #[a920,a916,a908,a796,a668,a412]
def a928 := nextNode [5,7,8,9] #[a800,a800,a672,a416]
def a929 := nextNode [0,5,7,8,9] #[a928,a928,a801,a673,a417]
def a930 := nextNode [1,5,7,8,9] #[a928,a928,a802,a674,a418]
def a931 := nextNode [0,1,5,7,8,9] #[a930,a929,a899,a803,a675,a419]
def a932 := nextNode [2,5,7,8,9] #[a928,a928,a804,a676,a420]
def a933 := nextNode [0,2,5,7,8,9] #[a932,a929,a901,a805,a677,a421]
def a934 := nextNode [1,2,5,7,8,9] #[a932,a930,a902,a806,a678,a422]
def a936 := nextNode [3,5,7,8,9] #[a928,a928,a808,a680,a424]
def a937 := nextNode [0,3,5,7,8,9] #[a936,a929,a905,a809,a681,a425]
def a938 := nextNode [1,3,5,7,8,9] #[a936,a930,a906,a810,a682,a426]
def a940 := nextNode [2,3,5,7,8,9] #[a936,a932,a908,a812,a684,a428]
def a944 := nextNode [4,5,7,8,9] #[a928,a928,a816,a688,a432]
def a945 := nextNode [0,4,5,7,8,9] #[a944,a929,a913,a817,a689,a433]
def a946 := nextNode [1,4,5,7,8,9] #[a944,a930,a914,a818,a690,a434]
def a948 := nextNode [2,4,5,7,8,9] #[a944,a932,a916,a820,a692,a436]
def a952 := nextNode [3,4,5,7,8,9] #[a944,a936,a920,a824,a696,a440]
def a960 := nextNode [6,7,8,9] #[a896,a832,a704,a448]
def a961 := nextNode [0,6,7,8,9] #[a960,a897,a833,a705,a449]
def a962 := nextNode [1,6,7,8,9] #[a960,a898,a834,a706,a450]
def a963 := nextNode [0,1,6,7,8,9] #[a962,a961,a899,a835,a707,a451]
def a964 := nextNode [2,6,7,8,9] #[a960,a900,a836,a708,a452]
def a965 := nextNode [0,2,6,7,8,9] #[a964,a961,a901,a837,a709,a453]
def a966 := nextNode [1,2,6,7,8,9] #[a964,a962,a902,a838,a710,a454]
set_option maxRecDepth 100000 in
def a967 := sealNode (nextNode [0,1,2,6,7,8,9] #[a966,a965,a963,a903,a839,a711,a455]) [(6084,-150),(6426,72),(6664,378),(6732,144),(6760,350),(7140,-348),(7371,48),(7480,-336),(7644,372),(7650,-30),(7722,-84),(8008,-840),(8190,-192),(8500,120),(8580,396),(8775,-20),(9100,-160),(9261,-16),(9604,-108),(9702,-24),(9750,80),(9801,-54),(10164,-408),(10290,72),(10395,48),(10648,448),(10780,414),(10890,294),(11025,4),(11550,-212),(12100,-272),(12250,-16),(12375,-10),(13750,40)] (by decide +kernel)
def a968 := nextNode [3,6,7,8,9] #[a960,a904,a840,a712,a456]
def a969 := nextNode [0,3,6,7,8,9] #[a968,a961,a905,a841,a713,a457]
def a970 := nextNode [1,3,6,7,8,9] #[a968,a962,a906,a842,a714,a458]
set_option maxRecDepth 100000 in
def a971 := sealNode (nextNode [0,1,3,6,7,8,9] #[a970,a969,a963,a907,a843,a715,a459]) [(4056,175),(4284,24),(4488,-168),(4590,36),(4760,252),(4914,-44),(5096,-315),(5100,-144),(5148,-22),(5265,24),(5460,308),(5720,-280),(5850,-121),(6237,-36),(6468,-237),(6500,100),(6534,-9),(6615,20),(6776,336),(6860,135),(6930,196),(7260,48),(7350,-90),(7425,-3),(7700,-212),(7875,-5),(8250,12),(8750,20)] (by decide +kernel)
def a972 := nextNode [2,3,6,7,8,9] #[a968,a964,a908,a844,a716,a460]
set_option maxRecDepth 100000 in
def a973 := sealNode (nextNode [0,2,3,6,7,8,9] #[a972,a969,a965,a909,a845,a717,a461]) [(2856,-126),(3060,-42),(3276,76),(3400,168),(3432,140),(3510,2),(3640,-210),(3900,-8),(3969,-24),(4116,-162),(4312,252),(4356,-12),(4410,108),(4455,18),(4620,92),(4725,6),(4840,-224),(4950,-86),(5250,-24),(5500,56)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a974 := sealNode (nextNode [1,2,3,6,7,8,9] #[a972,a970,a966,a910,a846,a718,a462]) [(2184,-105),(2340,-35),(2600,140),(2646,28),(2744,189),(2772,49),(2904,112),(2940,-126),(2970,-21),(3080,-336),(3150,-7),(3300,84),(3500,28)] (by decide +kernel)
def a975 := nextNode [0,1,2,3,6,7,8,9] #[a974,a973,a971,a967,a974,a847,a719,a463]
def a976 := nextNode [4,6,7,8,9] #[a960,a912,a848,a720,a464]
def a977 := nextNode [0,4,6,7,8,9] #[a976,a961,a913,a849,a721,a465]
def a978 := nextNode [1,4,6,7,8,9] #[a976,a962,a914,a850,a722,a466]
set_option maxRecDepth 100000 in
def a979 := sealNode (nextNode [0,1,4,6,7,8,9] #[a978,a977,a963,a915,a851,a723,a467]) [(2704,1225),(2754,216),(2856,1050),(2992,-1176),(3060,-894),(3159,144),(3276,960),(3400,420),(3432,-1134),(3510,-926),(3640,-1820),(3900,1350),(3969,-48),(4116,-300),(4158,-36),(4312,336),(4356,21),(4410,232),(4455,-126),(4620,-770),(4725,104),(4840,952),(4900,547),(4950,684),(5250,-466),(5500,-620),(5625,-25),(6250,100)] (by decide +kernel)
def a980 := nextNode [2,4,6,7,8,9] #[a976,a964,a916,a852,a724,a468]
set_option maxRecDepth 100000 in
def a981 := sealNode (nextNode [0,2,4,6,7,8,9] #[a980,a977,a965,a917,a853,a725,a469]) [(1836,-252),(1904,-882),(2040,798),(2106,12),(2184,-98),(2288,980),(2340,172),(2600,-490),(2646,32),(2673,108),(2744,252),(2772,782),(2835,-96),(2904,-868),(2940,-802),(2970,-564),(3080,70),(3150,416),(3300,408),(3375,30),(3500,112),(3750,-120)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a982 := sealNode (nextNode [1,2,4,6,7,8,9] #[a980,a978,a966,a918,a854,a726,a470]) [(1404,-210),(1456,-735),(1560,665),(1764,28),(1782,-126),(1848,-749),(1890,112),(1936,784),(1960,609),(1980,707),(2100,-518),(2200,-672),(2250,-35),(2500,140)] (by decide +kernel)
def a983 := nextNode [0,1,2,4,6,7,8,9] #[a982,a981,a979,a967,a982,a855,a727,a471]
def a984 := nextNode [3,4,6,7,8,9] #[a976,a968,a920,a856,a728,a472]
set_option maxRecDepth 100000 in
def a985 := sealNode (nextNode [0,3,4,6,7,8,9] #[a984,a977,a969,a921,a857,a729,a473]) [(1224,294),(1360,-588),(1404,-14),(1456,735),(1560,-217),(1701,72),(1764,450),(1782,18),(1848,-651),(1890,-388),(1960,-315),(1980,-57),(2025,-36),(2100,182),(2200,476),(2250,179),(2500,-140)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a986 := sealNode (nextNode [1,3,4,6,7,8,9] #[a984,a978,a970,a922,a858,a730,a474]) [(936,245),(1040,-490),(1134,-84),(1176,-525),(1188,-21),(1232,588),(1260,371),(1320,-154),(1350,42),(1400,196),(1500,-168)] (by decide +kernel)
def a987 := nextNode [0,1,3,4,6,7,8,9] #[a986,a985,a979,a971,a986,a859,a731,a475]
set_option maxRecDepth 100000 in
def a988 := sealNode (nextNode [2,3,4,6,7,8,9] #[a984,a980,a972,a924,a860,a732,a476]) [(756,98),(784,441),(792,196),(840,-490),(880,-392),(900,-49),(1000,196)] (by decide +kernel)
def a989 := nextNode [0,2,3,4,6,7,8,9] #[a988,a985,a981,a973,a988,a861,a733,a477]
def a991 := nextNode [0,1,2,3,4,6,7,8,9] #[a989,a989,a987,a983,a975,a989,a989,a735,a479]
def a992 := nextNode [5,6,7,8,9] #[a928,a928,a864,a736,a480]
def a993 := nextNode [0,5,6,7,8,9] #[a992,a961,a929,a865,a737,a481]
def a994 := nextNode [1,5,6,7,8,9] #[a992,a962,a930,a866,a738,a482]
set_option maxRecDepth 100000 in
def a995 := sealNode (nextNode [0,1,5,6,7,8,9] #[a994,a993,a963,a931,a867,a739,a483]) [(1836,216),(1904,882),(2040,-714),(2106,-36),(2184,-7),(2288,-980),(2340,-31),(2600,350),(2646,-32),(2673,-108),(2744,-252),(2772,-773),(2835,84),(2904,868),(2940,715),(2970,579),(3080,98),(3150,-366),(3300,-488),(3375,-25),(3500,-80),(3750,100)] (by decide +kernel)
def a996 := nextNode [2,5,6,7,8,9] #[a992,a964,a932,a868,a740,a484]
set_option maxRecDepth 100000 in
def a997 := sealNode (nextNode [0,2,5,6,7,8,9] #[a996,a993,a965,a933,a869,a741,a485]) [(1224,-252),(1360,588),(1404,222),(1560,-518),(1701,-72),(1764,-478),(1782,90),(1848,1316),(1890,296),(1936,-784),(1960,-168),(1980,-554),(2025,30),(2100,208),(2200,196),(2250,-120)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a998 := sealNode (nextNode [1,2,5,6,7,8,9] #[a996,a994,a966,a934,a870,a742,a486]) [(936,-210),(1040,490),(1134,84),(1176,525),(1188,42),(1232,-588),(1260,-378),(1320,42),(1350,-35),(1400,-112),(1500,140)] (by decide +kernel)
def a999 := nextNode [0,1,2,5,6,7,8,9] #[a998,a997,a995,a967,a998,a871,a743,a487]
def a1000 := nextNode [3,5,6,7,8,9] #[a992,a968,a936,a872,a744,a488]
set_option maxRecDepth 100000 in
def a1001 := sealNode (nextNode [0,3,5,6,7,8,9] #[a1000,a993,a969,a937,a873,a745,a489]) [(816,294),(936,-259),(1134,48),(1176,378),(1188,39),(1215,-36),(1232,-588),(1260,-475),(1320,350),(1350,179),(1400,210),(1500,-140)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1002 := sealNode (nextNode [1,3,5,6,7,8,9] #[a1000,a994,a970,a938,a874,a746,a490]) [(624,245),(756,-56),(784,-441),(792,-217),(810,42),(840,595),(900,-168)] (by decide +kernel)
def a1003 := nextNode [0,1,3,5,6,7,8,9] #[a1002,a1001,a995,a971,a1002,a875,a747,a491]
set_option maxRecDepth 100000 in
def a1004 := sealNode (nextNode [2,3,5,6,7,8,9] #[a1000,a996,a972,a940,a876,a748,a492]) [(504,-49),(528,196),(540,-49),(560,-294),(600,196)] (by decide +kernel)
def a1005 := nextNode [0,2,3,5,6,7,8,9] #[a1004,a1001,a997,a973,a1004,a877,a749,a493]
def a1007 := nextNode [0,1,2,3,5,6,7,8,9] #[a1005,a1005,a1003,a999,a975,a1005,a1005,a751,a495]
def a1008 := nextNode [4,5,6,7,8,9] #[a992,a976,a944,a880,a752,a496]
set_option maxRecDepth 100000 in
def a1009 := sealNode (nextNode [0,4,5,6,7,8,9] #[a1008,a993,a977,a945,a881,a753,a497]) [(544,2058),(624,-1813),(729,-216),(756,-1390),(784,-588),(792,1645),(810,1320),(840,2681),(880,-1666),(900,-2009),(1000,490)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1010 := sealNode (nextNode [1,4,5,6,7,8,9] #[a1008,a994,a978,a946,a882,a754,a498]) [(416,1715),(486,252),(504,1393),(528,-1519),(540,-1295),(560,-1421),(600,1323)] (by decide +kernel)
def a1011 := nextNode [0,1,4,5,6,7,8,9] #[a1010,a1009,a995,a979,a1010,a883,a755,a499]
set_option maxRecDepth 100000 in
def a1012 := sealNode (nextNode [2,4,5,6,7,8,9] #[a1008,a996,a980,a948,a884,a756,a500]) [(324,-294),(336,-1225),(352,1372),(360,1225),(400,-686)] (by decide +kernel)
def a1013 := nextNode [0,2,4,5,6,7,8,9] #[a1012,a1009,a997,a981,a1012,a885,a757,a501]
def a1015 := nextNode [0,1,2,4,5,6,7,8,9] #[a1013,a1013,a1011,a999,a983,a1013,a1013,a759,a503]
set_option maxRecDepth 100000 in
def a1016 := sealNode (nextNode [3,4,5,6,7,8,9] #[a1008,a1000,a984,a952,a888,a760,a504]) [(216,343),(224,1029),(240,-1029)] (by decide +kernel)
def a1017 := nextNode [0,3,4,5,6,7,8,9] #[a1016,a1009,a1001,a985,a1016,a889,a761,a505]
def a1019 := nextNode [0,1,3,4,5,6,7,8,9] #[a1017,a1017,a1011,a1003,a987,a1017,a1017,a763,a507]
def a1023 := nextNode [0,1,2,3,4,5,6,7,8,9] #[a1019,a1019,a1019,a1015,a1007,a991,a1019,a1019,a1019,a511]
def a1024 := nextNode (entry := sylEntry 7) (k := 0) [10] #[]
def a1025 := nextNode [0,10] #[a1024,a1024]
def a1026 := nextNode [1,10] #[a1024,a1024]
def a1027 := nextNode [0,1,10] #[a1026,a1025,a1026]
def a1028 := nextNode (entry := sylEntry 7) (k := 1) [2,10] #[]
def a1029 := nextNode [0,2,10] #[a1028,a1025,a1028]
def a1030 := nextNode [1,2,10] #[a1028,a1026,a1028]
def a1031 := nextNode [0,1,2,10] #[a1030,a1029,a1027,a1030]
def a1032 := nextNode (entry := sylEntry 7) (k := 1) [3,10] #[]
def a1033 := nextNode [0,3,10] #[a1032,a1032,a1032]
def a1034 := nextNode [1,3,10] #[a1032,a1032,a1032]
def a1035 := nextNode [0,1,3,10] #[a1034,a1033,a1027,a1034]
def a1036 := nextNode [2,3,10] #[a1032,a1032,a1032]
def a1037 := nextNode [0,2,3,10] #[a1036,a1033,a1029,a1036]
def a1038 := nextNode [1,2,3,10] #[a1036,a1034,a1030,a1036]
def a1039 := nextNode [0,1,2,3,10] #[a1038,a1037,a1035,a1031,a15]
def a1040 := nextNode (entry := sylEntry 7) (k := 1) [4,10] #[]
def a1041 := nextNode [0,4,10] #[a1040,a1040,a1040]
def a1042 := nextNode [1,4,10] #[a1040,a1040,a1040]
def a1043 := nextNode [0,1,4,10] #[a1042,a1041,a1042,a1042]
def a1044 := nextNode [2,4,10] #[a1040,a1040,a1040]
def a1045 := nextNode [0,2,4,10] #[a1044,a1041,a1044,a1044]
def a1046 := nextNode [1,2,4,10] #[a1044,a1042,a1044,a1044]
def a1047 := nextNode [0,1,2,4,10] #[a1046,a1045,a1043,a1031,a23]
def a1048 := nextNode (entry := sylEntry 7) (k := 2) [3,4,10] #[]
def a1049 := nextNode [0,3,4,10] #[a1048,a1041,a1048,a1048]
def a1050 := nextNode [1,3,4,10] #[a1048,a1042,a1048,a1048]
def a1051 := nextNode [0,1,3,4,10] #[a1050,a1049,a1043,a1035,a27]
def a1052 := nextNode [2,3,4,10] #[a1048,a1044,a1048,a1048]
def a1053 := nextNode [0,2,3,4,10] #[a1052,a1049,a1045,a1037,a29]
def a1054 := nextNode [1,2,3,4,10] #[a1052,a1050,a1046,a1038,a30]
def a1055 := nextNode [0,1,2,3,4,10] #[a1054,a1053,a1051,a1047,a1039,a31]
def a1056 := nextNode (entry := sylEntry 7) (k := 1) [5,10] #[]
def a1057 := nextNode [0,5,10] #[a1056,a1056,a1056]
def a1058 := nextNode [1,5,10] #[a1056,a1056,a1056]
def a1059 := nextNode [0,1,5,10] #[a1058,a1057,a1058,a1058]
def a1060 := nextNode [2,5,10] #[a1056,a1056,a1056]
def a1061 := nextNode [0,2,5,10] #[a1060,a1057,a1060,a1060]
def a1062 := nextNode [1,2,5,10] #[a1060,a1058,a1060,a1060]
def a1063 := nextNode [0,1,2,5,10] #[a1062,a1061,a1059,a1062,a39]
def a1064 := nextNode (entry := sylEntry 7) (k := 2) [3,5,10] #[]
def a1065 := nextNode [0,3,5,10] #[a1064,a1057,a1064,a1064]
def a1066 := nextNode [1,3,5,10] #[a1064,a1058,a1064,a1064]
def a1067 := nextNode [0,1,3,5,10] #[a1066,a1065,a1059,a1066,a43]
def a1068 := nextNode [2,3,5,10] #[a1064,a1060,a1064,a1064]
def a1069 := nextNode [0,2,3,5,10] #[a1068,a1065,a1061,a1068,a45]
def a1070 := nextNode [1,2,3,5,10] #[a1068,a1066,a1062,a1068,a46]
def a1071 := nextNode [0,1,2,3,5,10] #[a1070,a1069,a1067,a1063,a1039,a47]
def a1072 := nextNode (entry := sylEntry 7) (k := 2) [4,5,10] #[]
def a1073 := nextNode [0,4,5,10] #[a1072,a1072,a1072,a1072]
def a1074 := nextNode [1,4,5,10] #[a1072,a1072,a1072,a1072]
def a1075 := nextNode [0,1,4,5,10] #[a1074,a1073,a1059,a1074,a51]
def a1076 := nextNode [2,4,5,10] #[a1072,a1072,a1072,a1072]
def a1077 := nextNode [0,2,4,5,10] #[a1076,a1073,a1061,a1076,a53]
def a1078 := nextNode [1,2,4,5,10] #[a1076,a1074,a1062,a1076,a54]
def a1079 := nextNode [0,1,2,4,5,10] #[a1078,a1077,a1075,a1063,a1047,a55]
def a1088 := nextNode [6,10] #[a1024,a1024]
def a1089 := nextNode [0,6,10] #[a1088,a1025,a1088]
def a1090 := nextNode [1,6,10] #[a1088,a1026,a1088]
def a1091 := nextNode [0,1,6,10] #[a1090,a1089,a1027,a1090]
def a1092 := nextNode [2,6,10] #[a1088,a1028,a1088]
def a1093 := nextNode [0,2,6,10] #[a1092,a1089,a1029,a1092]
def a1094 := nextNode [1,2,6,10] #[a1092,a1090,a1030,a1092]
def a1095 := nextNode [0,1,2,6,10] #[a1094,a1093,a1091,a1031,a71]
def a1096 := nextNode [3,6,10] #[a1032,a1032,a1032]
def a1097 := nextNode [0,3,6,10] #[a1096,a1089,a1033,a1096]
def a1098 := nextNode [1,3,6,10] #[a1096,a1090,a1034,a1096]
def a1099 := nextNode [0,1,3,6,10] #[a1098,a1097,a1091,a1035,a75]
def a1100 := nextNode [2,3,6,10] #[a1096,a1092,a1036,a1096]
def a1101 := nextNode [0,2,3,6,10] #[a1100,a1097,a1093,a1037,a77]
def a1102 := nextNode [1,2,3,6,10] #[a1100,a1098,a1094,a1038,a78]
def a1103 := nextNode [0,1,2,3,6,10] #[a1102,a1101,a1099,a1095,a1039,a79]
def a1104 := nextNode [4,6,10] #[a1040,a1040,a1040]
def a1105 := nextNode [0,4,6,10] #[a1104,a1104,a1041,a1104]
def a1106 := nextNode [1,4,6,10] #[a1104,a1104,a1042,a1104]
def a1107 := nextNode [0,1,4,6,10] #[a1106,a1105,a1091,a1043,a83]
def a1108 := nextNode [2,4,6,10] #[a1104,a1104,a1044,a1104]
def a1109 := nextNode [0,2,4,6,10] #[a1108,a1105,a1093,a1045,a85]
def a1110 := nextNode [1,2,4,6,10] #[a1108,a1106,a1094,a1046,a86]
def a1111 := nextNode [0,1,2,4,6,10] #[a1110,a1109,a1107,a1095,a1047,a87]
def a1112 := nextNode [3,4,6,10] #[a1104,a1104,a1048,a1104]
def a1113 := nextNode [0,3,4,6,10] #[a1112,a1105,a1097,a1049,a89]
def a1114 := nextNode [1,3,4,6,10] #[a1112,a1106,a1098,a1050,a90]
def a1115 := nextNode [0,1,3,4,6,10] #[a1114,a1113,a1107,a1099,a1051,a91]
def a1116 := nextNode [2,3,4,6,10] #[a1112,a1108,a1100,a1052,a92]
def a1117 := nextNode [0,2,3,4,6,10] #[a1116,a1113,a1109,a1101,a1053,a93]
def a1118 := nextNode [1,2,3,4,6,10] #[a1116,a1114,a1110,a1102,a1054,a94]
set_option maxRecDepth 100000 in
def a1119 := sealNode (nextNode [0,1,2,3,4,6,10] #[a1118,a1117,a1115,a1111,a1103,a1055,a95]) [(816,-6),(936,1),(1040,10),(1134,1),(1176,3),(1188,-1),(1215,1),(1260,3),(1320,-4),(1350,-6),(1400,-10),(1500,8)] (by decide +kernel)
def a1120 := nextNode [5,6,10] #[a1056,a1056,a1056]
def a1121 := nextNode [0,5,6,10] #[a1120,a1120,a1057,a1120]
def a1122 := nextNode [1,5,6,10] #[a1120,a1120,a1058,a1120]
def a1123 := nextNode [0,1,5,6,10] #[a1122,a1121,a1122,a1059,a99]
def a1124 := nextNode [2,5,6,10] #[a1120,a1120,a1060,a1120]
def a1125 := nextNode [0,2,5,6,10] #[a1124,a1121,a1124,a1061,a101]
def a1126 := nextNode [1,2,5,6,10] #[a1124,a1122,a1124,a1062,a102]
def a1127 := nextNode [0,1,2,5,6,10] #[a1126,a1125,a1123,a1095,a1063,a103]
def a1128 := nextNode [3,5,6,10] #[a1120,a1120,a1064,a1120]
def a1129 := nextNode [0,3,5,6,10] #[a1128,a1121,a1128,a1065,a105]
def a1130 := nextNode [1,3,5,6,10] #[a1128,a1122,a1128,a1066,a106]
def a1131 := nextNode [0,1,3,5,6,10] #[a1130,a1129,a1123,a1099,a1067,a107]
def a1132 := nextNode [2,3,5,6,10] #[a1128,a1124,a1128,a1068,a108]
def a1133 := nextNode [0,2,3,5,6,10] #[a1132,a1129,a1125,a1101,a1069,a109]
def a1134 := nextNode [1,2,3,5,6,10] #[a1132,a1130,a1126,a1102,a1070,a110]
set_option maxRecDepth 100000 in
def a1135 := sealNode (nextNode [0,1,2,3,5,6,10] #[a1134,a1133,a1131,a1127,a1103,a1071,a111]) [(544,-42),(624,42),(729,6),(756,38),(784,21),(792,-38),(810,-36),(840,-76),(880,34),(900,53),(1000,-10)] (by decide +kernel)
def a1136 := nextNode [4,5,6,10] #[a1072,a1072,a1072,a1072]
def a1137 := nextNode [0,4,5,6,10] #[a1136,a1121,a1136,a1073,a113]
def a1138 := nextNode [1,4,5,6,10] #[a1136,a1122,a1136,a1074,a114]
def a1139 := nextNode [0,1,4,5,6,10] #[a1138,a1137,a1123,a1107,a1075,a115]
def a1140 := nextNode [2,4,5,6,10] #[a1136,a1124,a1136,a1076,a116]
def a1141 := nextNode [0,2,4,5,6,10] #[a1140,a1137,a1125,a1109,a1077,a117]
def a1142 := nextNode [1,2,4,5,6,10] #[a1140,a1138,a1126,a1110,a1078,a118]
set_option maxRecDepth 100000 in
def a1143 := sealNode (nextNode [0,1,2,4,5,6,10] #[a1142,a1141,a1139,a1127,a1111,a1079,a119]) [(486,-1),(504,-3),(540,5),(560,6),(600,-6)] (by decide +kernel)
def a1152 := nextNode [7,10] #[a1024,a1024]
def a1153 := nextNode [0,7,10] #[a1152,a1025,a1152]
def a1154 := nextNode [1,7,10] #[a1152,a1026,a1152]
def a1155 := nextNode [0,1,7,10] #[a1154,a1153,a1027,a1154]
def a1156 := nextNode [2,7,10] #[a1152,a1028,a1152]
def a1157 := nextNode [0,2,7,10] #[a1156,a1153,a1029,a1156]
def a1158 := nextNode [1,2,7,10] #[a1156,a1154,a1030,a1156]
def a1159 := nextNode [0,1,2,7,10] #[a1158,a1157,a1155,a1031,a135]
def a1160 := nextNode [3,7,10] #[a1032,a1032,a1032]
def a1161 := nextNode [0,3,7,10] #[a1160,a1153,a1033,a1160]
def a1162 := nextNode [1,3,7,10] #[a1160,a1154,a1034,a1160]
def a1163 := nextNode [0,1,3,7,10] #[a1162,a1161,a1155,a1035,a139]
def a1164 := nextNode [2,3,7,10] #[a1160,a1156,a1036,a1160]
def a1165 := nextNode [0,2,3,7,10] #[a1164,a1161,a1157,a1037,a141]
def a1166 := nextNode [1,2,3,7,10] #[a1164,a1162,a1158,a1038,a142]
def a1167 := nextNode [0,1,2,3,7,10] #[a1166,a1165,a1163,a1159,a1039,a143]
def a1168 := nextNode [4,7,10] #[a1040,a1040,a1040]
def a1169 := nextNode [0,4,7,10] #[a1168,a1168,a1041,a1168]
def a1170 := nextNode [1,4,7,10] #[a1168,a1168,a1042,a1168]
def a1171 := nextNode [0,1,4,7,10] #[a1170,a1169,a1155,a1043,a147]
def a1172 := nextNode [2,4,7,10] #[a1168,a1168,a1044,a1168]
def a1173 := nextNode [0,2,4,7,10] #[a1172,a1169,a1157,a1045,a149]
def a1174 := nextNode [1,2,4,7,10] #[a1172,a1170,a1158,a1046,a150]
def a1175 := nextNode [0,1,2,4,7,10] #[a1174,a1173,a1171,a1159,a1047,a151]
def a1176 := nextNode [3,4,7,10] #[a1168,a1168,a1048,a1168]
def a1177 := nextNode [0,3,4,7,10] #[a1176,a1169,a1161,a1049,a153]
def a1178 := nextNode [1,3,4,7,10] #[a1176,a1170,a1162,a1050,a154]
def a1179 := nextNode [0,1,3,4,7,10] #[a1178,a1177,a1171,a1163,a1051,a155]
def a1180 := nextNode [2,3,4,7,10] #[a1176,a1172,a1164,a1052,a156]
def a1181 := nextNode [0,2,3,4,7,10] #[a1180,a1177,a1173,a1165,a1053,a157]
def a1182 := nextNode [1,2,3,4,7,10] #[a1180,a1178,a1174,a1166,a1054,a158]
def a1184 := nextNode [5,7,10] #[a1056,a1056,a1056]
def a1185 := nextNode [0,5,7,10] #[a1184,a1184,a1057,a1184]
def a1186 := nextNode [1,5,7,10] #[a1184,a1184,a1058,a1184]
def a1187 := nextNode [0,1,5,7,10] #[a1186,a1185,a1186,a1059,a163]
def a1188 := nextNode [2,5,7,10] #[a1184,a1184,a1060,a1184]
def a1189 := nextNode [0,2,5,7,10] #[a1188,a1185,a1188,a1061,a165]
def a1190 := nextNode [1,2,5,7,10] #[a1188,a1186,a1188,a1062,a166]
def a1191 := nextNode [0,1,2,5,7,10] #[a1190,a1189,a1187,a1159,a1063,a167]
def a1192 := nextNode [3,5,7,10] #[a1184,a1184,a1064,a1184]
def a1193 := nextNode [0,3,5,7,10] #[a1192,a1185,a1192,a1065,a169]
def a1194 := nextNode [1,3,5,7,10] #[a1192,a1186,a1192,a1066,a170]
def a1195 := nextNode [0,1,3,5,7,10] #[a1194,a1193,a1187,a1163,a1067,a171]
def a1196 := nextNode [2,3,5,7,10] #[a1192,a1188,a1192,a1068,a172]
def a1197 := nextNode [0,2,3,5,7,10] #[a1196,a1193,a1189,a1165,a1069,a173]
def a1198 := nextNode [1,2,3,5,7,10] #[a1196,a1194,a1190,a1166,a1070,a174]
def a1200 := nextNode [4,5,7,10] #[a1072,a1072,a1072,a1072]
def a1201 := nextNode [0,4,5,7,10] #[a1200,a1185,a1200,a1073,a177]
def a1202 := nextNode [1,4,5,7,10] #[a1200,a1186,a1200,a1074,a178]
def a1203 := nextNode [0,1,4,5,7,10] #[a1202,a1201,a1187,a1171,a1075,a179]
def a1204 := nextNode [2,4,5,7,10] #[a1200,a1188,a1200,a1076,a180]
def a1205 := nextNode [0,2,4,5,7,10] #[a1204,a1201,a1189,a1173,a1077,a181]
def a1206 := nextNode [1,2,4,5,7,10] #[a1204,a1202,a1190,a1174,a1078,a182]
def a1216 := nextNode [6,7,10] #[a1152,a1088,a1152]
def a1217 := nextNode [0,6,7,10] #[a1216,a1153,a1089,a1216]
def a1218 := nextNode [1,6,7,10] #[a1216,a1154,a1090,a1216]
def a1219 := nextNode [0,1,6,7,10] #[a1218,a1217,a1155,a1091,a195]
def a1220 := nextNode [2,6,7,10] #[a1216,a1156,a1092,a1216]
def a1221 := nextNode [0,2,6,7,10] #[a1220,a1217,a1157,a1093,a197]
def a1222 := nextNode [1,2,6,7,10] #[a1220,a1218,a1158,a1094,a198]
def a1223 := nextNode [0,1,2,6,7,10] #[a1222,a1221,a1219,a1159,a1095,a199]
def a1224 := nextNode [3,6,7,10] #[a1216,a1160,a1096,a1216]
def a1225 := nextNode [0,3,6,7,10] #[a1224,a1217,a1161,a1097,a201]
def a1226 := nextNode [1,3,6,7,10] #[a1224,a1218,a1162,a1098,a202]
def a1227 := nextNode [0,1,3,6,7,10] #[a1226,a1225,a1219,a1163,a1099,a203]
def a1228 := nextNode [2,3,6,7,10] #[a1224,a1220,a1164,a1100,a204]
def a1229 := nextNode [0,2,3,6,7,10] #[a1228,a1225,a1221,a1165,a1101,a205]
def a1230 := nextNode [1,2,3,6,7,10] #[a1228,a1226,a1222,a1166,a1102,a206]
set_option maxRecDepth 100000 in
def a1231 := sealNode (nextNode [0,1,2,3,6,7,10] #[a1230,a1229,a1227,a1223,a1167,a1103,a207]) [(2704,175),(2754,36),(2856,150),(2992,-168),(3060,-150),(3159,24),(3276,165),(3400,84),(3432,-162),(3510,-155),(3640,-320),(3900,226),(3969,-12),(4116,-75),(4158,-9),(4312,84),(4356,3),(4410,58),(4455,-21),(4620,-122),(4725,21),(4840,136),(4900,103),(4950,116),(5250,-94),(5500,-108),(5625,-5),(6250,20)] (by decide +kernel)
def a1232 := nextNode [4,6,7,10] #[a1168,a1168,a1104,a1168]
def a1233 := nextNode [0,4,6,7,10] #[a1232,a1217,a1169,a1105,a209]
def a1234 := nextNode [1,4,6,7,10] #[a1232,a1218,a1170,a1106,a210]
def a1235 := nextNode [0,1,4,6,7,10] #[a1234,a1233,a1219,a1171,a1107,a211]
def a1236 := nextNode [2,4,6,7,10] #[a1232,a1220,a1172,a1108,a212]
def a1237 := nextNode [0,2,4,6,7,10] #[a1236,a1233,a1221,a1173,a1109,a213]
def a1238 := nextNode [1,2,4,6,7,10] #[a1236,a1234,a1222,a1174,a1110,a214]
set_option maxRecDepth 100000 in
def a1239 := sealNode (nextNode [0,1,2,4,6,7,10] #[a1238,a1237,a1235,a1223,a1175,a1111,a215]) [(1836,-6),(2040,12),(2106,-4),(2184,-15),(2340,23),(2600,-20),(2772,3),(2835,-2),(2940,-15),(2970,3),(3080,24),(3150,8),(3300,-16),(3375,1),(3500,8),(3750,-4)] (by decide +kernel)
def a1240 := nextNode [3,4,6,7,10] #[a1232,a1224,a1176,a1112,a216]
def a1241 := nextNode [0,3,4,6,7,10] #[a1240,a1233,a1225,a1177,a1113,a217]
def a1242 := nextNode [1,3,4,6,7,10] #[a1240,a1234,a1226,a1178,a1114,a218]
set_option maxRecDepth 100000 in
def a1243 := sealNode (nextNode [0,1,3,4,6,7,10] #[a1242,a1241,a1235,a1227,a1179,a1115,a219]) [(1224,-6),(1404,-4),(1560,20),(1764,3),(1890,2),(1980,2),(2025,1),(2100,-4),(2200,-16),(2250,-6),(2500,8)] (by decide +kernel)
def a1244 := nextNode [2,3,4,6,7,10] #[a1240,a1236,a1228,a1180,a1116,a220]
set_option maxRecDepth 100000 in
def a1245 := sealNode (nextNode [0,2,3,4,6,7,10] #[a1244,a1241,a1237,a1229,a1181,a1117,a221]) [(816,-42),(936,2),(1040,70),(1134,6),(1176,21),(1188,-6),(1215,6),(1260,18),(1320,-20),(1350,-37),(1400,-70),(1500,52)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1246 := sealNode (nextNode [1,2,3,4,6,7,10] #[a1244,a1242,a1238,a1230,a1182,a1118,a222]) [(624,-35),(756,-7),(792,7),(810,-7),(840,-21),(880,56),(900,35),(1000,-28)] (by decide +kernel)
def a1247 := nextNode [0,1,2,3,4,6,7,10] #[a1246,a1245,a1243,a1239,a1231,a1246,a1119,a223]
def a1248 := nextNode [5,6,7,10] #[a1184,a1184,a1120,a1184]
def a1249 := nextNode [0,5,6,7,10] #[a1248,a1248,a1185,a1121,a225]
def a1250 := nextNode [1,5,6,7,10] #[a1248,a1248,a1186,a1122,a226]
def a1251 := nextNode [0,1,5,6,7,10] #[a1250,a1249,a1219,a1187,a1123,a227]
def a1252 := nextNode [2,5,6,7,10] #[a1248,a1248,a1188,a1124,a228]
def a1253 := nextNode [0,2,5,6,7,10] #[a1252,a1249,a1221,a1189,a1125,a229]
def a1254 := nextNode [1,2,5,6,7,10] #[a1252,a1250,a1222,a1190,a1126,a230]
set_option maxRecDepth 100000 in
def a1255 := sealNode (nextNode [0,1,2,5,6,7,10] #[a1254,a1253,a1251,a1223,a1191,a1127,a231]) [(1224,-42),(1360,84),(1404,7),(1456,-105),(1560,21),(1701,-12),(1764,-75),(1782,-3),(1848,105),(1890,63),(1960,45),(1980,5),(2025,6),(2100,-22),(2200,-68),(2250,-29),(2500,20)] (by decide +kernel)
def a1256 := nextNode [3,5,6,7,10] #[a1248,a1248,a1192,a1128,a232]
def a1257 := nextNode [0,3,5,6,7,10] #[a1256,a1249,a1225,a1193,a1129,a233]
def a1258 := nextNode [1,3,5,6,7,10] #[a1256,a1250,a1226,a1194,a1130,a234]
set_option maxRecDepth 100000 in
def a1259 := sealNode (nextNode [0,1,3,5,6,7,10] #[a1258,a1257,a1251,a1227,a1195,a1131,a235]) [(816,-42),(936,7),(1040,70),(1134,6),(1176,21),(1188,-3),(1215,6),(1260,17),(1320,-36),(1350,-36),(1400,-58),(1500,48)] (by decide +kernel)
def a1260 := nextNode [2,3,5,6,7,10] #[a1256,a1252,a1228,a1196,a1132,a236]
set_option maxRecDepth 100000 in
def a1261 := sealNode (nextNode [0,2,3,5,6,7,10] #[a1260,a1257,a1253,a1229,a1197,a1133,a237]) [(544,-294),(624,259),(729,36),(756,234),(784,147),(792,-231),(810,-222),(840,-503),(880,238),(900,342),(1000,-70)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1262 := sealNode (nextNode [1,2,3,5,6,7,10] #[a1260,a1258,a1254,a1230,a1198,a1134,a238]) [(416,-245),(486,-42),(504,-224),(528,245),(540,210),(560,203),(600,-203)] (by decide +kernel)
def a1263 := nextNode [0,1,2,3,5,6,7,10] #[a1262,a1261,a1259,a1255,a1231,a1262,a1135,a239]
def a1264 := nextNode [4,5,6,7,10] #[a1248,a1248,a1200,a1136,a240]
def a1265 := nextNode [0,4,5,6,7,10] #[a1264,a1249,a1233,a1201,a1137,a241]
def a1266 := nextNode [1,4,5,6,7,10] #[a1264,a1250,a1234,a1202,a1138,a242]
set_option maxRecDepth 100000 in
def a1267 := sealNode (nextNode [0,1,4,5,6,7,10] #[a1266,a1265,a1251,a1235,a1203,a1139,a243]) [(756,-3),(810,-1),(840,6),(900,6),(1000,-8)] (by decide +kernel)
def a1268 := nextNode [2,4,5,6,7,10] #[a1264,a1252,a1236,a1204,a1140,a244]
set_option maxRecDepth 100000 in
def a1269 := sealNode (nextNode [0,2,4,5,6,7,10] #[a1268,a1265,a1253,a1237,a1205,a1141,a245]) [(486,-6),(504,-21),(540,31),(560,42),(600,-38)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1270 := sealNode (nextNode [1,2,4,5,6,7,10] #[a1268,a1266,a1254,a1238,a1206,a1142,a246]) [(324,7),(360,-28),(400,28)] (by decide +kernel)
def a1271 := nextNode [0,1,2,4,5,6,7,10] #[a1270,a1269,a1267,a1255,a1239,a1270,a1143,a247]
def a1280 := nextNode (entry := sylEntry 7) (k := 1) [8,10] #[]
def a1281 := nextNode [0,8,10] #[a1280,a1025,a1280]
def a1282 := nextNode [1,8,10] #[a1280,a1026,a1280]
def a1283 := nextNode [0,1,8,10] #[a1282,a1281,a1027,a1282]
def a1284 := nextNode [2,8,10] #[a1280,a1028,a1280]
def a1285 := nextNode [0,2,8,10] #[a1284,a1281,a1029,a1284]
def a1286 := nextNode [1,2,8,10] #[a1284,a1282,a1030,a1284]
def a1287 := nextNode [0,1,2,8,10] #[a1286,a1285,a1283,a1031,a263]
def a1288 := nextNode [3,8,10] #[a1032,a1032,a1032]
def a1289 := nextNode [0,3,8,10] #[a1288,a1281,a1033,a1288]
def a1290 := nextNode [1,3,8,10] #[a1288,a1282,a1034,a1288]
def a1291 := nextNode [0,1,3,8,10] #[a1290,a1289,a1283,a1035,a267]
def a1292 := nextNode [2,3,8,10] #[a1288,a1284,a1036,a1288]
def a1293 := nextNode [0,2,3,8,10] #[a1292,a1289,a1285,a1037,a269]
def a1294 := nextNode [1,2,3,8,10] #[a1292,a1290,a1286,a1038,a270]
def a1295 := nextNode [0,1,2,3,8,10] #[a1294,a1293,a1291,a1287,a1039,a271]
def a1296 := nextNode [4,8,10] #[a1040,a1040,a1040]
def a1297 := nextNode [0,4,8,10] #[a1296,a1296,a1041,a1296]
def a1298 := nextNode [1,4,8,10] #[a1296,a1296,a1042,a1296]
def a1299 := nextNode [0,1,4,8,10] #[a1298,a1297,a1283,a1043,a275]
def a1300 := nextNode [2,4,8,10] #[a1296,a1296,a1044,a1296]
def a1301 := nextNode [0,2,4,8,10] #[a1300,a1297,a1285,a1045,a277]
def a1302 := nextNode [1,2,4,8,10] #[a1300,a1298,a1286,a1046,a278]
def a1303 := nextNode [0,1,2,4,8,10] #[a1302,a1301,a1299,a1287,a1047,a279]
def a1304 := nextNode [3,4,8,10] #[a1296,a1296,a1048,a1296]
def a1305 := nextNode [0,3,4,8,10] #[a1304,a1297,a1289,a1049,a281]
def a1306 := nextNode [1,3,4,8,10] #[a1304,a1298,a1290,a1050,a282]
def a1307 := nextNode [0,1,3,4,8,10] #[a1306,a1305,a1299,a1291,a1051,a283]
def a1308 := nextNode [2,3,4,8,10] #[a1304,a1300,a1292,a1052,a284]
def a1309 := nextNode [0,2,3,4,8,10] #[a1308,a1305,a1301,a1293,a1053,a285]
def a1312 := nextNode [5,8,10] #[a1056,a1056,a1056]
def a1313 := nextNode [0,5,8,10] #[a1312,a1312,a1057,a1312]
def a1314 := nextNode [1,5,8,10] #[a1312,a1312,a1058,a1312]
def a1315 := nextNode [0,1,5,8,10] #[a1314,a1313,a1314,a1059,a291]
def a1316 := nextNode [2,5,8,10] #[a1312,a1312,a1060,a1312]
def a1317 := nextNode [0,2,5,8,10] #[a1316,a1313,a1316,a1061,a293]
def a1318 := nextNode [1,2,5,8,10] #[a1316,a1314,a1316,a1062,a294]
def a1319 := nextNode [0,1,2,5,8,10] #[a1318,a1317,a1315,a1287,a1063,a295]
def a1320 := nextNode [3,5,8,10] #[a1312,a1312,a1064,a1312]
def a1321 := nextNode [0,3,5,8,10] #[a1320,a1313,a1320,a1065,a297]
def a1322 := nextNode [1,3,5,8,10] #[a1320,a1314,a1320,a1066,a298]
def a1323 := nextNode [0,1,3,5,8,10] #[a1322,a1321,a1315,a1291,a1067,a299]
def a1324 := nextNode [2,3,5,8,10] #[a1320,a1316,a1320,a1068,a300]
def a1325 := nextNode [0,2,3,5,8,10] #[a1324,a1321,a1317,a1293,a1069,a301]
def a1328 := nextNode [4,5,8,10] #[a1072,a1072,a1072,a1072]
def a1329 := nextNode [0,4,5,8,10] #[a1328,a1313,a1328,a1073,a305]
def a1330 := nextNode [1,4,5,8,10] #[a1328,a1314,a1328,a1074,a306]
def a1331 := nextNode [0,1,4,5,8,10] #[a1330,a1329,a1315,a1299,a1075,a307]
def a1332 := nextNode [2,4,5,8,10] #[a1328,a1316,a1328,a1076,a308]
def a1333 := nextNode [0,2,4,5,8,10] #[a1332,a1329,a1317,a1301,a1077,a309]
def a1344 := nextNode [6,8,10] #[a1280,a1088,a1280]
def a1345 := nextNode [0,6,8,10] #[a1344,a1281,a1089,a1344]
def a1346 := nextNode [1,6,8,10] #[a1344,a1282,a1090,a1344]
def a1347 := nextNode [0,1,6,8,10] #[a1346,a1345,a1283,a1091,a323]
def a1348 := nextNode [2,6,8,10] #[a1344,a1284,a1092,a1344]
def a1349 := nextNode [0,2,6,8,10] #[a1348,a1345,a1285,a1093,a325]
def a1350 := nextNode [1,2,6,8,10] #[a1348,a1346,a1286,a1094,a326]
def a1351 := nextNode [0,1,2,6,8,10] #[a1350,a1349,a1347,a1287,a1095,a327]
def a1352 := nextNode [3,6,8,10] #[a1344,a1288,a1096,a1344]
def a1353 := nextNode [0,3,6,8,10] #[a1352,a1345,a1289,a1097,a329]
def a1354 := nextNode [1,3,6,8,10] #[a1352,a1346,a1290,a1098,a330]
def a1355 := nextNode [0,1,3,6,8,10] #[a1354,a1353,a1347,a1291,a1099,a331]
def a1356 := nextNode [2,3,6,8,10] #[a1352,a1348,a1292,a1100,a332]
def a1357 := nextNode [0,2,3,6,8,10] #[a1356,a1353,a1349,a1293,a1101,a333]
def a1358 := nextNode [1,2,3,6,8,10] #[a1356,a1354,a1350,a1294,a1102,a334]
set_option maxRecDepth 100000 in
def a1359 := sealNode (nextNode [0,1,2,3,6,8,10] #[a1358,a1357,a1355,a1351,a1295,a1103,a335]) [(1836,-36),(1904,-126),(2040,114),(2106,6),(2184,-14),(2288,140),(2340,6),(2600,-50),(2646,8),(2673,18),(2744,63),(2772,134),(2835,-16),(2904,-124),(2940,-145),(2970,-98),(3080,-38),(3150,69),(3300,84),(3375,5),(3500,20),(3750,-20)] (by decide +kernel)
def a1360 := nextNode [4,6,8,10] #[a1296,a1296,a1104,a1296]
def a1361 := nextNode [0,4,6,8,10] #[a1360,a1345,a1297,a1105,a337]
def a1362 := nextNode [1,4,6,8,10] #[a1360,a1346,a1298,a1106,a338]
def a1363 := nextNode [0,1,4,6,8,10] #[a1362,a1361,a1347,a1299,a1107,a339]
def a1364 := nextNode [2,4,6,8,10] #[a1360,a1348,a1300,a1108,a340]
def a1365 := nextNode [0,2,4,6,8,10] #[a1364,a1361,a1349,a1301,a1109,a341]
def a1366 := nextNode [1,2,4,6,8,10] #[a1364,a1362,a1350,a1302,a1110,a342]
set_option maxRecDepth 100000 in
def a1367 := sealNode (nextNode [0,1,2,4,6,8,10] #[a1366,a1365,a1363,a1351,a1303,a1111,a343]) [(1224,6),(1404,-1),(1560,-10),(1782,-3),(1848,-12),(1890,3),(1960,18),(1980,16),(2025,-1),(2100,-20),(2250,4)] (by decide +kernel)
def a1368 := nextNode [3,4,6,8,10] #[a1360,a1352,a1304,a1112,a344]
def a1369 := nextNode [0,3,4,6,8,10] #[a1368,a1361,a1353,a1305,a1113,a345]
def a1370 := nextNode [1,3,4,6,8,10] #[a1368,a1362,a1354,a1306,a1114,a346]
set_option maxRecDepth 100000 in
def a1371 := sealNode (nextNode [0,1,3,4,6,8,10] #[a1370,a1369,a1363,a1355,a1307,a1115,a347]) [(816,42),(936,-7),(1040,-70),(1134,-6),(1176,-21),(1188,3),(1215,-6),(1260,-17),(1320,36),(1350,36),(1400,58),(1500,-48)] (by decide +kernel)
def a1372 := nextNode [2,3,4,6,8,10] #[a1368,a1364,a1356,a1308,a1116,a348]
set_option maxRecDepth 100000 in
def a1373 := sealNode (nextNode [0,2,3,4,6,8,10] #[a1372,a1369,a1365,a1357,a1309,a1117,a349]) [(756,1),(792,-4),(810,1),(840,6),(900,-4)] (by decide +kernel)
def a1376 := nextNode [5,6,8,10] #[a1312,a1312,a1120,a1312]
def a1377 := nextNode [0,5,6,8,10] #[a1376,a1376,a1313,a1121,a353]
def a1378 := nextNode [1,5,6,8,10] #[a1376,a1376,a1314,a1122,a354]
def a1379 := nextNode [0,1,5,6,8,10] #[a1378,a1377,a1347,a1315,a1123,a355]
def a1380 := nextNode [2,5,6,8,10] #[a1376,a1376,a1316,a1124,a356]
def a1381 := nextNode [0,2,5,6,8,10] #[a1380,a1377,a1349,a1317,a1125,a357]
def a1382 := nextNode [1,2,5,6,8,10] #[a1380,a1378,a1350,a1318,a1126,a358]
set_option maxRecDepth 100000 in
def a1383 := sealNode (nextNode [0,1,2,5,6,8,10] #[a1382,a1381,a1379,a1351,a1319,a1127,a359]) [(816,42),(936,-42),(1134,8),(1176,63),(1188,10),(1215,-6),(1232,-84),(1260,-80),(1320,50),(1350,29),(1400,30),(1500,-20)] (by decide +kernel)
def a1384 := nextNode [3,5,6,8,10] #[a1376,a1376,a1320,a1128,a360]
def a1385 := nextNode [0,3,5,6,8,10] #[a1384,a1377,a1353,a1321,a1129,a361]
def a1386 := nextNode [1,3,5,6,8,10] #[a1384,a1378,a1354,a1322,a1130,a362]
set_option maxRecDepth 100000 in
def a1387 := sealNode (nextNode [0,1,3,5,6,8,10] #[a1386,a1385,a1379,a1355,a1323,a1131,a363]) [(544,294),(624,-294),(729,-36),(756,-238),(784,-147),(792,238),(810,216),(840,476),(880,-182),(900,-313),(1000,50)] (by decide +kernel)
def a1388 := nextNode [2,3,5,6,8,10] #[a1384,a1380,a1356,a1324,a1132,a364]
set_option maxRecDepth 100000 in
def a1389 := sealNode (nextNode [0,2,3,5,6,8,10] #[a1388,a1385,a1381,a1357,a1325,a1133,a365]) [(486,6),(504,28),(528,-28),(540,-24),(600,10)] (by decide +kernel)
def a1392 := nextNode [4,5,6,8,10] #[a1376,a1376,a1328,a1136,a368]
def a1393 := nextNode [0,4,5,6,8,10] #[a1392,a1377,a1361,a1329,a1137,a369]
def a1394 := nextNode [1,4,5,6,8,10] #[a1392,a1378,a1362,a1330,a1138,a370]
set_option maxRecDepth 100000 in
def a1395 := sealNode (nextNode [0,1,4,5,6,8,10] #[a1394,a1393,a1379,a1363,a1331,a1139,a371]) [(486,6),(504,21),(540,-31),(560,-42),(600,38)] (by decide +kernel)
def a1396 := nextNode [2,4,5,6,8,10] #[a1392,a1380,a1364,a1332,a1140,a372]
set_option maxRecDepth 100000 in
def a1397 := sealNode (nextNode [0,2,4,5,6,8,10] #[a1396,a1393,a1381,a1365,a1333,a1141,a373]) [(324,-1),(360,2)] (by decide +kernel)
def a1408 := nextNode [7,8,10] #[a1280,a1152,a1280]
def a1409 := nextNode [0,7,8,10] #[a1408,a1281,a1153,a1408]
def a1410 := nextNode [1,7,8,10] #[a1408,a1282,a1154,a1408]
def a1411 := nextNode [0,1,7,8,10] #[a1410,a1409,a1283,a1155,a387]
def a1412 := nextNode [2,7,8,10] #[a1408,a1284,a1156,a1408]
def a1413 := nextNode [0,2,7,8,10] #[a1412,a1409,a1285,a1157,a389]
def a1414 := nextNode [1,2,7,8,10] #[a1412,a1410,a1286,a1158,a390]
def a1415 := nextNode [0,1,2,7,8,10] #[a1414,a1413,a1411,a1287,a1159,a391]
def a1416 := nextNode [3,7,8,10] #[a1408,a1288,a1160,a1408]
def a1417 := nextNode [0,3,7,8,10] #[a1416,a1409,a1289,a1161,a393]
def a1418 := nextNode [1,3,7,8,10] #[a1416,a1410,a1290,a1162,a394]
def a1419 := nextNode [0,1,3,7,8,10] #[a1418,a1417,a1411,a1291,a1163,a395]
def a1420 := nextNode [2,3,7,8,10] #[a1416,a1412,a1292,a1164,a396]
def a1421 := nextNode [0,2,3,7,8,10] #[a1420,a1417,a1413,a1293,a1165,a397]
def a1422 := nextNode [1,2,3,7,8,10] #[a1420,a1418,a1414,a1294,a1166,a398]
def a1424 := nextNode [4,7,8,10] #[a1296,a1296,a1168,a1296]
def a1425 := nextNode [0,4,7,8,10] #[a1424,a1409,a1297,a1169,a401]
def a1426 := nextNode [1,4,7,8,10] #[a1424,a1410,a1298,a1170,a402]
def a1427 := nextNode [0,1,4,7,8,10] #[a1426,a1425,a1411,a1299,a1171,a403]
def a1428 := nextNode [2,4,7,8,10] #[a1424,a1412,a1300,a1172,a404]
def a1429 := nextNode [0,2,4,7,8,10] #[a1428,a1425,a1413,a1301,a1173,a405]
def a1430 := nextNode [1,2,4,7,8,10] #[a1428,a1426,a1414,a1302,a1174,a406]
def a1432 := nextNode [3,4,7,8,10] #[a1424,a1416,a1304,a1176,a408]
def a1433 := nextNode [0,3,4,7,8,10] #[a1432,a1425,a1417,a1305,a1177,a409]
def a1434 := nextNode [1,3,4,7,8,10] #[a1432,a1426,a1418,a1306,a1178,a410]
def a1436 := nextNode [2,3,4,7,8,10] #[a1432,a1428,a1420,a1308,a1180,a412]
def a1440 := nextNode [5,7,8,10] #[a1312,a1312,a1184,a1312]
def a1441 := nextNode [0,5,7,8,10] #[a1440,a1440,a1313,a1185,a417]
def a1442 := nextNode [1,5,7,8,10] #[a1440,a1440,a1314,a1186,a418]
def a1443 := nextNode [0,1,5,7,8,10] #[a1442,a1441,a1411,a1315,a1187,a419]
def a1444 := nextNode [2,5,7,8,10] #[a1440,a1440,a1316,a1188,a420]
def a1445 := nextNode [0,2,5,7,8,10] #[a1444,a1441,a1413,a1317,a1189,a421]
def a1446 := nextNode [1,2,5,7,8,10] #[a1444,a1442,a1414,a1318,a1190,a422]
def a1448 := nextNode [3,5,7,8,10] #[a1440,a1440,a1320,a1192,a424]
def a1449 := nextNode [0,3,5,7,8,10] #[a1448,a1441,a1417,a1321,a1193,a425]
def a1450 := nextNode [1,3,5,7,8,10] #[a1448,a1442,a1418,a1322,a1194,a426]
def a1452 := nextNode [2,3,5,7,8,10] #[a1448,a1444,a1420,a1324,a1196,a428]
def a1456 := nextNode [4,5,7,8,10] #[a1440,a1440,a1328,a1200,a432]
def a1457 := nextNode [0,4,5,7,8,10] #[a1456,a1441,a1425,a1329,a1201,a433]
def a1458 := nextNode [1,4,5,7,8,10] #[a1456,a1442,a1426,a1330,a1202,a434]
def a1460 := nextNode [2,4,5,7,8,10] #[a1456,a1444,a1428,a1332,a1204,a436]
def a1472 := nextNode [6,7,8,10] #[a1408,a1344,a1216,a1408]
def a1473 := nextNode [0,6,7,8,10] #[a1472,a1409,a1345,a1217,a449]
def a1474 := nextNode [1,6,7,8,10] #[a1472,a1410,a1346,a1218,a450]
def a1475 := nextNode [0,1,6,7,8,10] #[a1474,a1473,a1411,a1347,a1219,a451]
def a1476 := nextNode [2,6,7,8,10] #[a1472,a1412,a1348,a1220,a452]
def a1477 := nextNode [0,2,6,7,8,10] #[a1476,a1473,a1413,a1349,a1221,a453]
def a1478 := nextNode [1,2,6,7,8,10] #[a1476,a1474,a1414,a1350,a1222,a454]
set_option maxRecDepth 100000 in
def a1479 := sealNode (nextNode [0,1,2,6,7,8,10] #[a1478,a1477,a1475,a1415,a1351,a1223,a455]) [(4056,-175),(4284,-24),(4488,168),(4590,-36),(4760,-252),(4914,44),(5096,315),(5100,144),(5148,22),(5265,-24),(5460,-308),(5720,280),(5850,121),(6237,36),(6468,237),(6500,-100),(6534,9),(6615,-20),(6776,-336),(6860,-135),(6930,-196),(7260,-48),(7350,90),(7425,3),(7700,212),(7875,5),(8250,-12),(8750,-20)] (by decide +kernel)
def a1480 := nextNode [3,6,7,8,10] #[a1472,a1416,a1352,a1224,a456]
def a1481 := nextNode [0,3,6,7,8,10] #[a1480,a1473,a1417,a1353,a1225,a457]
def a1482 := nextNode [1,3,6,7,8,10] #[a1480,a1474,a1418,a1354,a1226,a458]
set_option maxRecDepth 100000 in
def a1483 := sealNode (nextNode [0,1,3,6,7,8,10] #[a1482,a1481,a1475,a1419,a1355,a1227,a459]) [(2704,-1225),(2754,-216),(2856,-924),(2992,1176),(3060,936),(3159,-144),(3276,-1036),(3400,-588),(3432,994),(3510,924),(3640,2030),(3900,-1342),(3969,72),(4116,462),(4158,36),(4312,-588),(4356,-9),(4410,-340),(4455,108),(4620,678),(4725,-110),(4840,-728),(4900,-547),(4950,-598),(5250,490),(5500,564),(5625,25),(6250,-100)] (by decide +kernel)
def a1484 := nextNode [2,3,6,7,8,10] #[a1480,a1476,a1420,a1356,a1228,a460]
set_option maxRecDepth 100000 in
def a1485 := sealNode (nextNode [0,2,3,6,7,8,10] #[a1484,a1481,a1477,a1421,a1357,a1229,a461]) [(1836,252),(1904,882),(2040,-798),(2106,-12),(2184,203),(2288,-980),(2340,-137),(2600,350),(2646,-60),(2673,-108),(2744,-441),(2772,-831),(2835,96),(2904,756),(2940,928),(2970,585),(3080,266),(3150,-409),(3300,-492),(3375,-30),(3500,-140),(3750,120)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1486 := sealNode (nextNode [1,2,3,6,7,8,10] #[a1484,a1482,a1478,a1422,a1358,a1230,a462]) [(1404,210),(1456,735),(1560,-665),(1764,-28),(1782,126),(1848,749),(1890,-112),(1936,-784),(1960,-609),(1980,-707),(2100,518),(2200,672),(2250,35),(2500,-140)] (by decide +kernel)
def a1487 := nextNode [0,1,2,3,6,7,8,10] #[a1486,a1485,a1483,a1479,a1486,a1359,a1231,a463]
def a1488 := nextNode [4,6,7,8,10] #[a1472,a1424,a1360,a1232,a464]
def a1489 := nextNode [0,4,6,7,8,10] #[a1488,a1473,a1425,a1361,a1233,a465]
def a1490 := nextNode [1,4,6,7,8,10] #[a1488,a1474,a1426,a1362,a1234,a466]
set_option maxRecDepth 100000 in
def a1491 := sealNode (nextNode [0,1,4,6,7,8,10] #[a1490,a1489,a1475,a1427,a1363,a1235,a467]) [(1836,36),(2040,-84),(2106,24),(2184,105),(2340,-141),(2600,140),(2772,-9),(2835,12),(2940,87),(2970,-15),(3080,-168),(3150,-50),(3300,80),(3375,-5),(3500,-32),(3750,20)] (by decide +kernel)
def a1492 := nextNode [2,4,6,7,8,10] #[a1488,a1476,a1428,a1364,a1236,a468]
set_option maxRecDepth 100000 in
def a1493 := sealNode (nextNode [0,2,4,6,7,8,10] #[a1492,a1489,a1477,a1429,a1365,a1237,a469]) [(1224,-42),(1404,2),(1560,70),(1782,18),(1848,84),(1890,-20),(1960,-126),(1980,-96),(2025,6),(2100,128),(2250,-24)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1494 := sealNode (nextNode [1,2,4,6,7,8,10] #[a1492,a1490,a1478,a1430,a1366,a1238,a470]) [(936,-35),(1188,-21),(1260,7),(1320,112),(1350,-7),(1400,-84),(1500,28)] (by decide +kernel)
def a1495 := nextNode [0,1,2,4,6,7,8,10] #[a1494,a1493,a1491,a1479,a1494,a1367,a1239,a471]
def a1496 := nextNode [3,4,6,7,8,10] #[a1488,a1480,a1432,a1368,a1240,a472]
set_option maxRecDepth 100000 in
def a1497 := sealNode (nextNode [0,3,4,6,7,8,10] #[a1496,a1489,a1481,a1433,a1369,a1241,a473]) [(816,-294),(936,14),(1040,490),(1134,36),(1176,147),(1188,-18),(1215,36),(1260,104),(1320,-196),(1350,-221),(1400,-406),(1500,308)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1498 := sealNode (nextNode [1,3,4,6,7,8,10] #[a1496,a1490,a1482,a1434,a1370,a1242,a474]) [(624,-245),(756,-42),(792,21),(810,-42),(840,-105),(880,392),(900,217),(1000,-196)] (by decide +kernel)
def a1499 := nextNode [0,1,3,4,6,7,8,10] #[a1498,a1497,a1491,a1483,a1498,a1371,a1243,a475]
set_option maxRecDepth 100000 in
def a1500 := sealNode (nextNode [2,3,4,6,7,8,10] #[a1496,a1492,a1484,a1436,a1372,a1244,a476]) [(504,49),(528,-196),(540,49),(560,294),(600,-196)] (by decide +kernel)
def a1501 := nextNode [0,2,3,4,6,7,8,10] #[a1500,a1497,a1493,a1485,a1500,a1373,a1245,a477]
def a1503 := nextNode [0,1,2,3,4,6,7,8,10] #[a1501,a1501,a1499,a1495,a1487,a1501,a1501,a1247,a479]
def a1504 := nextNode [5,6,7,8,10] #[a1440,a1440,a1376,a1248,a480]
def a1505 := nextNode [0,5,6,7,8,10] #[a1504,a1473,a1441,a1377,a1249,a481]
def a1506 := nextNode [1,5,6,7,8,10] #[a1504,a1474,a1442,a1378,a1250,a482]
set_option maxRecDepth 100000 in
def a1507 := sealNode (nextNode [0,1,5,6,7,8,10] #[a1506,a1505,a1475,a1443,a1379,a1251,a483]) [(1224,252),(1360,-588),(1404,-42),(1456,735),(1560,-77),(1701,72),(1764,462),(1782,18),(1848,-651),(1890,-380),(1960,-315),(1980,-43),(2025,-30),(2100,178),(2200,364),(2250,145),(2500,-100)] (by decide +kernel)
def a1508 := nextNode [2,5,6,7,8,10] #[a1504,a1476,a1444,a1380,a1252,a484]
set_option maxRecDepth 100000 in
def a1509 := sealNode (nextNode [0,2,5,6,7,8,10] #[a1508,a1505,a1477,a1445,a1381,a1253,a485]) [(816,-294),(936,259),(1134,-60),(1176,-441),(1188,-63),(1215,36),(1232,588),(1260,533),(1320,-294),(1350,-174),(1400,-210),(1500,120)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1510 := sealNode (nextNode [1,2,5,6,7,8,10] #[a1508,a1506,a1478,a1446,a1382,a1254,a486]) [(624,-245),(756,-28),(792,49),(810,-42),(840,-189),(880,392),(900,203),(1000,-140)] (by decide +kernel)
def a1511 := nextNode [0,1,2,5,6,7,8,10] #[a1510,a1509,a1507,a1479,a1510,a1383,a1255,a487]
def a1512 := nextNode [3,5,6,7,8,10] #[a1504,a1480,a1448,a1384,a1256,a488]
set_option maxRecDepth 100000 in
def a1513 := sealNode (nextNode [0,3,5,6,7,8,10] #[a1512,a1505,a1481,a1449,a1385,a1257,a489]) [(544,-2058),(624,1813),(729,216),(756,1470),(784,1029),(792,-1449),(810,-1326),(840,-3129),(880,1274),(900,1998),(1000,-350)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1514 := sealNode (nextNode [1,3,5,6,7,8,10] #[a1512,a1506,a1482,a1450,a1386,a1258,a490]) [(416,-1715),(486,-252),(504,-1372),(528,1519),(540,1302),(560,1421),(600,-1351)] (by decide +kernel)
def a1515 := nextNode [0,1,3,5,6,7,8,10] #[a1514,a1513,a1507,a1483,a1514,a1387,a1259,a491]
set_option maxRecDepth 100000 in
def a1516 := sealNode (nextNode [2,3,5,6,7,8,10] #[a1512,a1508,a1484,a1452,a1388,a1260,a492]) [(324,294),(336,1372),(352,-1372),(360,-1176),(400,490)] (by decide +kernel)
def a1517 := nextNode [0,2,3,5,6,7,8,10] #[a1516,a1513,a1509,a1485,a1516,a1389,a1261,a493]
def a1519 := nextNode [0,1,2,3,5,6,7,8,10] #[a1517,a1517,a1515,a1511,a1487,a1517,a1517,a1263,a495]
def a1520 := nextNode [4,5,6,7,8,10] #[a1504,a1488,a1456,a1392,a1264,a496]
set_option maxRecDepth 100000 in
def a1521 := sealNode (nextNode [0,4,5,6,7,8,10] #[a1520,a1505,a1489,a1457,a1393,a1265,a497]) [(486,-36),(504,-147),(540,191),(560,294),(600,-238)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1522 := sealNode (nextNode [1,4,5,6,7,8,10] #[a1520,a1506,a1490,a1458,a1394,a1266,a498]) [(324,42),(360,-182),(400,196)] (by decide +kernel)
def a1523 := nextNode [0,1,4,5,6,7,8,10] #[a1522,a1521,a1507,a1491,a1522,a1395,a1267,a499]
set_option maxRecDepth 100000 in
def a1524 := sealNode (nextNode [2,4,5,6,7,8,10] #[a1520,a1508,a1492,a1460,a1396,a1268,a500]) [(216,-49),(240,98)] (by decide +kernel)
def a1525 := nextNode [0,2,4,5,6,7,8,10] #[a1524,a1521,a1509,a1493,a1524,a1397,a1269,a501]
def a1527 := nextNode [0,1,2,4,5,6,7,8,10] #[a1525,a1525,a1523,a1511,a1495,a1525,a1525,a1271,a503]
def a1536 := nextNode (entry := sylEntry 7) (k := 1) [9,10] #[]
def a1537 := nextNode [0,9,10] #[a1536,a1536,a1536]
def a1538 := nextNode [1,9,10] #[a1536,a1536,a1536]
def a1539 := nextNode [0,1,9,10] #[a1538,a1537,a1027,a1538]
def a1540 := nextNode [2,9,10] #[a1536,a1536,a1536]
def a1541 := nextNode [0,2,9,10] #[a1540,a1537,a1029,a1540]
def a1542 := nextNode [1,2,9,10] #[a1540,a1538,a1030,a1540]
def a1543 := nextNode [0,1,2,9,10] #[a1542,a1541,a1539,a1031,a519]
def a1544 := nextNode (entry := sylEntry 7) (k := 2) [3,9,10] #[]
def a1545 := nextNode [0,3,9,10] #[a1544,a1537,a1033,a1544]
def a1546 := nextNode [1,3,9,10] #[a1544,a1538,a1034,a1544]
def a1547 := nextNode [0,1,3,9,10] #[a1546,a1545,a1539,a1035,a523]
def a1548 := nextNode [2,3,9,10] #[a1544,a1540,a1036,a1544]
def a1549 := nextNode [0,2,3,9,10] #[a1548,a1545,a1541,a1037,a525]
def a1550 := nextNode [1,2,3,9,10] #[a1548,a1546,a1542,a1038,a526]
def a1551 := nextNode [0,1,2,3,9,10] #[a1550,a1549,a1547,a1543,a1039,a527]
def a1552 := nextNode (entry := sylEntry 7) (k := 2) [4,9,10] #[]
def a1553 := nextNode [0,4,9,10] #[a1552,a1552,a1041,a1552]
def a1554 := nextNode [1,4,9,10] #[a1552,a1552,a1042,a1552]
def a1555 := nextNode [0,1,4,9,10] #[a1554,a1553,a1539,a1043,a531]
def a1556 := nextNode [2,4,9,10] #[a1552,a1552,a1044,a1552]
def a1557 := nextNode [0,2,4,9,10] #[a1556,a1553,a1541,a1045,a533]
def a1558 := nextNode [1,2,4,9,10] #[a1556,a1554,a1542,a1046,a534]
def a1559 := nextNode [0,1,2,4,9,10] #[a1558,a1557,a1555,a1543,a1047,a535]
def a1560 := nextNode [3,4,9,10] #[a1552,a1552,a1048,a1552]
def a1561 := nextNode [0,3,4,9,10] #[a1560,a1553,a1545,a1049,a537]
def a1562 := nextNode [1,3,4,9,10] #[a1560,a1554,a1546,a1050,a538]
def a1563 := nextNode [0,1,3,4,9,10] #[a1562,a1561,a1555,a1547,a1051,a539]
def a1568 := nextNode (entry := sylEntry 7) (k := 2) [5,9,10] #[]
def a1569 := nextNode [0,5,9,10] #[a1568,a1568,a1057,a1568]
def a1570 := nextNode [1,5,9,10] #[a1568,a1568,a1058,a1568]
def a1571 := nextNode [0,1,5,9,10] #[a1570,a1569,a1570,a1059,a547]
def a1572 := nextNode [2,5,9,10] #[a1568,a1568,a1060,a1568]
def a1573 := nextNode [0,2,5,9,10] #[a1572,a1569,a1572,a1061,a549]
def a1574 := nextNode [1,2,5,9,10] #[a1572,a1570,a1572,a1062,a550]
def a1575 := nextNode [0,1,2,5,9,10] #[a1574,a1573,a1571,a1543,a1063,a551]
def a1576 := nextNode [3,5,9,10] #[a1568,a1568,a1064,a1568]
def a1577 := nextNode [0,3,5,9,10] #[a1576,a1569,a1576,a1065,a553]
def a1578 := nextNode [1,3,5,9,10] #[a1576,a1570,a1576,a1066,a554]
def a1579 := nextNode [0,1,3,5,9,10] #[a1578,a1577,a1571,a1547,a1067,a555]
def a1584 := nextNode [4,5,9,10] #[a1072,a1072,a1072,a1072]
def a1585 := nextNode [0,4,5,9,10] #[a1584,a1569,a1584,a1073,a561]
def a1586 := nextNode [1,4,5,9,10] #[a1584,a1570,a1584,a1074,a562]
def a1587 := nextNode [0,1,4,5,9,10] #[a1586,a1585,a1571,a1555,a1075,a563]
def a1600 := nextNode [6,9,10] #[a1536,a1536,a1536]
def a1601 := nextNode [0,6,9,10] #[a1600,a1537,a1089,a1600]
def a1602 := nextNode [1,6,9,10] #[a1600,a1538,a1090,a1600]
def a1603 := nextNode [0,1,6,9,10] #[a1602,a1601,a1539,a1091,a579]
def a1604 := nextNode [2,6,9,10] #[a1600,a1540,a1092,a1600]
def a1605 := nextNode [0,2,6,9,10] #[a1604,a1601,a1541,a1093,a581]
def a1606 := nextNode [1,2,6,9,10] #[a1604,a1602,a1542,a1094,a582]
def a1607 := nextNode [0,1,2,6,9,10] #[a1606,a1605,a1603,a1543,a1095,a583]
def a1608 := nextNode [3,6,9,10] #[a1600,a1544,a1096,a1600]
def a1609 := nextNode [0,3,6,9,10] #[a1608,a1601,a1545,a1097,a585]
def a1610 := nextNode [1,3,6,9,10] #[a1608,a1602,a1546,a1098,a586]
def a1611 := nextNode [0,1,3,6,9,10] #[a1610,a1609,a1603,a1547,a1099,a587]
def a1612 := nextNode [2,3,6,9,10] #[a1608,a1604,a1548,a1100,a588]
def a1613 := nextNode [0,2,3,6,9,10] #[a1612,a1609,a1605,a1549,a1101,a589]
def a1614 := nextNode [1,2,3,6,9,10] #[a1612,a1610,a1606,a1550,a1102,a590]
set_option maxRecDepth 100000 in
def a1615 := sealNode (nextNode [0,1,2,3,6,9,10] #[a1614,a1613,a1611,a1607,a1551,a1103,a591]) [(1224,36),(1360,-84),(1404,-6),(1456,105),(1560,-11),(1701,12),(1764,75),(1782,6),(1848,-93),(1890,-66),(1960,-63),(1980,-21),(2025,-5),(2100,42),(2200,68),(2250,25),(2500,-20)] (by decide +kernel)
def a1616 := nextNode [4,6,9,10] #[a1552,a1552,a1104,a1552]
def a1617 := nextNode [0,4,6,9,10] #[a1616,a1601,a1553,a1105,a593]
def a1618 := nextNode [1,4,6,9,10] #[a1616,a1602,a1554,a1106,a594]
def a1619 := nextNode [0,1,4,6,9,10] #[a1618,a1617,a1603,a1555,a1107,a595]
def a1620 := nextNode [2,4,6,9,10] #[a1616,a1604,a1556,a1108,a596]
def a1621 := nextNode [0,2,4,6,9,10] #[a1620,a1617,a1605,a1557,a1109,a597]
def a1622 := nextNode [1,2,4,6,9,10] #[a1620,a1618,a1606,a1558,a1110,a598]
set_option maxRecDepth 100000 in
def a1623 := sealNode (nextNode [0,1,2,4,6,9,10] #[a1622,a1621,a1619,a1607,a1559,a1111,a599]) [(816,-42),(936,7),(1040,70),(1134,4),(1176,12),(1188,-7),(1215,6),(1260,27),(1320,-28),(1350,-35),(1400,-58),(1500,44)] (by decide +kernel)
def a1624 := nextNode [3,4,6,9,10] #[a1616,a1608,a1560,a1112,a600]
def a1625 := nextNode [0,3,4,6,9,10] #[a1624,a1617,a1609,a1561,a1113,a601]
def a1626 := nextNode [1,3,4,6,9,10] #[a1624,a1618,a1610,a1562,a1114,a602]
set_option maxRecDepth 100000 in
def a1627 := sealNode (nextNode [0,1,3,4,6,9,10] #[a1626,a1625,a1619,a1611,a1563,a1115,a603]) [(756,-3),(810,-1),(840,6),(900,6),(1000,-8)] (by decide +kernel)
def a1632 := nextNode [5,6,9,10] #[a1568,a1568,a1120,a1568]
def a1633 := nextNode [0,5,6,9,10] #[a1632,a1632,a1569,a1121,a609]
def a1634 := nextNode [1,5,6,9,10] #[a1632,a1632,a1570,a1122,a610]
def a1635 := nextNode [0,1,5,6,9,10] #[a1634,a1633,a1603,a1571,a1123,a611]
def a1636 := nextNode [2,5,6,9,10] #[a1632,a1632,a1572,a1124,a612]
def a1637 := nextNode [0,2,5,6,9,10] #[a1636,a1633,a1605,a1573,a1125,a613]
def a1638 := nextNode [1,2,5,6,9,10] #[a1636,a1634,a1606,a1574,a1126,a614]
set_option maxRecDepth 100000 in
def a1639 := sealNode (nextNode [0,1,2,5,6,9,10] #[a1638,a1637,a1635,a1607,a1575,a1127,a615]) [(544,-294),(624,294),(729,36),(756,227),(784,84),(792,-266),(810,-215),(840,-412),(880,238),(900,314),(1000,-70)] (by decide +kernel)
def a1640 := nextNode [3,5,6,9,10] #[a1632,a1632,a1576,a1128,a616]
def a1641 := nextNode [0,3,5,6,9,10] #[a1640,a1633,a1609,a1577,a1129,a617]
def a1642 := nextNode [1,3,5,6,9,10] #[a1640,a1634,a1610,a1578,a1130,a618]
set_option maxRecDepth 100000 in
def a1643 := sealNode (nextNode [0,1,3,5,6,9,10] #[a1642,a1641,a1635,a1611,a1579,a1131,a619]) [(486,-6),(504,-21),(540,31),(560,42),(600,-38)] (by decide +kernel)
def a1648 := nextNode [4,5,6,9,10] #[a1632,a1632,a1584,a1136,a624]
def a1649 := nextNode [0,4,5,6,9,10] #[a1648,a1633,a1617,a1585,a1137,a625]
def a1650 := nextNode [1,4,5,6,9,10] #[a1648,a1634,a1618,a1586,a1138,a626]
set_option maxRecDepth 100000 in
def a1651 := sealNode (nextNode [0,1,4,5,6,9,10] #[a1650,a1649,a1635,a1619,a1587,a1139,a627]) [(324,7),(360,-28),(400,28)] (by decide +kernel)
def a1664 := nextNode [7,9,10] #[a1536,a1536,a1536]
def a1665 := nextNode [0,7,9,10] #[a1664,a1537,a1153,a1664]
def a1666 := nextNode [1,7,9,10] #[a1664,a1538,a1154,a1664]
def a1667 := nextNode [0,1,7,9,10] #[a1666,a1665,a1539,a1155,a643]
def a1668 := nextNode [2,7,9,10] #[a1664,a1540,a1156,a1664]
def a1669 := nextNode [0,2,7,9,10] #[a1668,a1665,a1541,a1157,a645]
def a1670 := nextNode [1,2,7,9,10] #[a1668,a1666,a1542,a1158,a646]
def a1671 := nextNode [0,1,2,7,9,10] #[a1670,a1669,a1667,a1543,a1159,a647]
def a1672 := nextNode [3,7,9,10] #[a1664,a1544,a1160,a1664]
def a1673 := nextNode [0,3,7,9,10] #[a1672,a1665,a1545,a1161,a649]
def a1674 := nextNode [1,3,7,9,10] #[a1672,a1666,a1546,a1162,a650]
def a1675 := nextNode [0,1,3,7,9,10] #[a1674,a1673,a1667,a1547,a1163,a651]
def a1676 := nextNode [2,3,7,9,10] #[a1672,a1668,a1548,a1164,a652]
def a1677 := nextNode [0,2,3,7,9,10] #[a1676,a1673,a1669,a1549,a1165,a653]
def a1678 := nextNode [1,2,3,7,9,10] #[a1676,a1674,a1670,a1550,a1166,a654]
def a1680 := nextNode [4,7,9,10] #[a1552,a1552,a1168,a1552]
def a1681 := nextNode [0,4,7,9,10] #[a1680,a1665,a1553,a1169,a657]
def a1682 := nextNode [1,4,7,9,10] #[a1680,a1666,a1554,a1170,a658]
def a1683 := nextNode [0,1,4,7,9,10] #[a1682,a1681,a1667,a1555,a1171,a659]
def a1684 := nextNode [2,4,7,9,10] #[a1680,a1668,a1556,a1172,a660]
def a1685 := nextNode [0,2,4,7,9,10] #[a1684,a1681,a1669,a1557,a1173,a661]
def a1686 := nextNode [1,2,4,7,9,10] #[a1684,a1682,a1670,a1558,a1174,a662]
def a1688 := nextNode [3,4,7,9,10] #[a1680,a1672,a1560,a1176,a664]
def a1689 := nextNode [0,3,4,7,9,10] #[a1688,a1681,a1673,a1561,a1177,a665]
def a1690 := nextNode [1,3,4,7,9,10] #[a1688,a1682,a1674,a1562,a1178,a666]
def a1696 := nextNode [5,7,9,10] #[a1568,a1568,a1184,a1568]
def a1697 := nextNode [0,5,7,9,10] #[a1696,a1696,a1569,a1185,a673]
def a1698 := nextNode [1,5,7,9,10] #[a1696,a1696,a1570,a1186,a674]
def a1699 := nextNode [0,1,5,7,9,10] #[a1698,a1697,a1667,a1571,a1187,a675]
def a1700 := nextNode [2,5,7,9,10] #[a1696,a1696,a1572,a1188,a676]
def a1701 := nextNode [0,2,5,7,9,10] #[a1700,a1697,a1669,a1573,a1189,a677]
def a1702 := nextNode [1,2,5,7,9,10] #[a1700,a1698,a1670,a1574,a1190,a678]
def a1704 := nextNode [3,5,7,9,10] #[a1696,a1696,a1576,a1192,a680]
def a1705 := nextNode [0,3,5,7,9,10] #[a1704,a1697,a1673,a1577,a1193,a681]
def a1706 := nextNode [1,3,5,7,9,10] #[a1704,a1698,a1674,a1578,a1194,a682]
def a1712 := nextNode [4,5,7,9,10] #[a1696,a1696,a1584,a1200,a688]
def a1713 := nextNode [0,4,5,7,9,10] #[a1712,a1697,a1681,a1585,a1201,a689]
def a1714 := nextNode [1,4,5,7,9,10] #[a1712,a1698,a1682,a1586,a1202,a690]
def a1728 := nextNode [6,7,9,10] #[a1664,a1600,a1216,a1664]
def a1729 := nextNode [0,6,7,9,10] #[a1728,a1665,a1601,a1217,a705]
def a1730 := nextNode [1,6,7,9,10] #[a1728,a1666,a1602,a1218,a706]
def a1731 := nextNode [0,1,6,7,9,10] #[a1730,a1729,a1667,a1603,a1219,a707]
def a1732 := nextNode [2,6,7,9,10] #[a1728,a1668,a1604,a1220,a708]
def a1733 := nextNode [0,2,6,7,9,10] #[a1732,a1729,a1669,a1605,a1221,a709]
def a1734 := nextNode [1,2,6,7,9,10] #[a1732,a1730,a1670,a1606,a1222,a710]
set_option maxRecDepth 100000 in
def a1735 := sealNode (nextNode [0,1,2,6,7,9,10] #[a1734,a1733,a1731,a1671,a1607,a1223,a711]) [(2704,1225),(2754,216),(2856,1050),(2992,-1176),(3060,-894),(3159,144),(3276,960),(3400,420),(3432,-1134),(3510,-926),(3640,-1820),(3900,1350),(3969,-48),(4116,-300),(4158,-36),(4312,336),(4356,21),(4410,232),(4455,-126),(4620,-770),(4725,104),(4840,952),(4900,547),(4950,684),(5250,-466),(5500,-620),(5625,-25),(6250,100)] (by decide +kernel)
def a1736 := nextNode [3,6,7,9,10] #[a1728,a1672,a1608,a1224,a712]
def a1737 := nextNode [0,3,6,7,9,10] #[a1736,a1729,a1673,a1609,a1225,a713]
def a1738 := nextNode [1,3,6,7,9,10] #[a1736,a1730,a1674,a1610,a1226,a714]
set_option maxRecDepth 100000 in
def a1739 := sealNode (nextNode [0,1,3,6,7,9,10] #[a1738,a1737,a1731,a1675,a1611,a1227,a715]) [(1836,-36),(2040,84),(2106,-24),(2184,-105),(2340,141),(2600,-140),(2772,9),(2835,-12),(2940,-87),(2970,15),(3080,168),(3150,50),(3300,-80),(3375,5),(3500,32),(3750,-20)] (by decide +kernel)
def a1740 := nextNode [2,3,6,7,9,10] #[a1736,a1732,a1676,a1612,a1228,a716]
set_option maxRecDepth 100000 in
def a1741 := sealNode (nextNode [0,2,3,6,7,9,10] #[a1740,a1737,a1733,a1677,a1613,a1229,a717]) [(1224,-252),(1360,588),(1404,12),(1456,-735),(1560,147),(1701,-72),(1764,-450),(1782,-36),(1848,567),(1890,408),(1960,441),(1980,153),(2025,30),(2100,-310),(2200,-476),(2250,-155),(2500,140)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1742 := sealNode (nextNode [1,2,3,6,7,9,10] #[a1740,a1738,a1734,a1678,a1614,a1230,a718]) [(936,-210),(1040,490),(1134,84),(1176,525),(1188,42),(1232,-588),(1260,-378),(1320,42),(1350,-35),(1400,-112),(1500,140)] (by decide +kernel)
def a1743 := nextNode [0,1,2,3,6,7,9,10] #[a1742,a1741,a1739,a1735,a1742,a1615,a1231,a719]
def a1744 := nextNode [4,6,7,9,10] #[a1728,a1680,a1616,a1232,a720]
def a1745 := nextNode [0,4,6,7,9,10] #[a1744,a1729,a1681,a1617,a1233,a721]
def a1746 := nextNode [1,4,6,7,9,10] #[a1744,a1730,a1682,a1618,a1234,a722]
set_option maxRecDepth 100000 in
def a1747 := sealNode (nextNode [0,1,4,6,7,9,10] #[a1746,a1745,a1731,a1683,a1619,a1235,a723]) [(1224,42),(1404,28),(1560,-140),(1764,-12),(1890,-8),(1980,-14),(2025,-6),(2100,4),(2200,112),(2250,34),(2500,-40)] (by decide +kernel)
def a1748 := nextNode [2,4,6,7,9,10] #[a1744,a1732,a1684,a1620,a1236,a724]
set_option maxRecDepth 100000 in
def a1749 := sealNode (nextNode [0,2,4,6,7,9,10] #[a1748,a1745,a1733,a1685,a1621,a1237,a725]) [(816,294),(936,-14),(1040,-490),(1134,-24),(1176,-84),(1188,42),(1215,-36),(1260,-162),(1320,140),(1350,216),(1400,406),(1500,-288)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1750 := sealNode (nextNode [1,2,4,6,7,9,10] #[a1748,a1746,a1734,a1686,a1622,a1238,a726]) [(624,245),(756,28),(792,-49),(810,42),(840,189),(880,-392),(900,-203),(1000,140)] (by decide +kernel)
def a1751 := nextNode [0,1,2,4,6,7,9,10] #[a1750,a1749,a1747,a1735,a1750,a1623,a1239,a727]
def a1752 := nextNode [3,4,6,7,9,10] #[a1744,a1736,a1688,a1624,a1240,a728]
set_option maxRecDepth 100000 in
def a1753 := sealNode (nextNode [0,3,4,6,7,9,10] #[a1752,a1745,a1737,a1689,a1625,a1241,a729]) [(756,18),(810,6),(840,-42),(900,-38),(1000,56)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1754 := sealNode (nextNode [1,3,4,6,7,9,10] #[a1752,a1746,a1738,a1690,a1626,a1242,a730]) [(504,-21),(540,-7),(600,28)] (by decide +kernel)
def a1755 := nextNode [0,1,3,4,6,7,9,10] #[a1754,a1753,a1747,a1739,a1754,a1627,a1243,a731]
def a1760 := nextNode [5,6,7,9,10] #[a1696,a1696,a1632,a1248,a736]
def a1761 := nextNode [0,5,6,7,9,10] #[a1760,a1729,a1697,a1633,a1249,a737]
def a1762 := nextNode [1,5,6,7,9,10] #[a1760,a1730,a1698,a1634,a1250,a738]
set_option maxRecDepth 100000 in
def a1763 := sealNode (nextNode [0,1,5,6,7,9,10] #[a1762,a1761,a1731,a1699,a1635,a1251,a739]) [(816,294),(936,-49),(1040,-490),(1134,-24),(1176,-84),(1188,21),(1215,-36),(1260,-155),(1320,252),(1350,209),(1400,322),(1500,-260)] (by decide +kernel)
def a1764 := nextNode [2,5,6,7,9,10] #[a1760,a1732,a1700,a1636,a1252,a740]
set_option maxRecDepth 100000 in
def a1765 := sealNode (nextNode [0,2,5,6,7,9,10] #[a1764,a1761,a1733,a1701,a1637,a1253,a741]) [(544,2058),(624,-1813),(729,-216),(756,-1386),(784,-588),(792,1617),(810,1326),(840,2723),(880,-1666),(900,-2033),(1000,490)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1766 := sealNode (nextNode [1,2,5,6,7,9,10] #[a1764,a1762,a1734,a1702,a1638,a1254,a742]) [(416,1715),(486,252),(504,1421),(528,-1715),(540,-1253),(560,-1127),(600,1155)] (by decide +kernel)
def a1767 := nextNode [0,1,2,5,6,7,9,10] #[a1766,a1765,a1763,a1735,a1766,a1639,a1255,a743]
def a1768 := nextNode [3,5,6,7,9,10] #[a1760,a1736,a1704,a1640,a1256,a744]
set_option maxRecDepth 100000 in
def a1769 := sealNode (nextNode [0,3,5,6,7,9,10] #[a1768,a1761,a1737,a1705,a1641,a1257,a745]) [(486,36),(504,126),(540,-198),(560,-294),(600,266)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1770 := sealNode (nextNode [1,3,5,6,7,9,10] #[a1768,a1762,a1738,a1706,a1642,a1258,a746]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
def a1771 := nextNode [0,1,3,5,6,7,9,10] #[a1770,a1769,a1763,a1739,a1770,a1643,a1259,a747]
def a1776 := nextNode [4,5,6,7,9,10] #[a1760,a1744,a1712,a1648,a1264,a752]
set_option maxRecDepth 100000 in
def a1777 := sealNode (nextNode [0,4,5,6,7,9,10] #[a1776,a1761,a1745,a1713,a1649,a1265,a753]) [(324,-42),(360,182),(400,-196)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1778 := sealNode (nextNode [1,4,5,6,7,9,10] #[a1776,a1762,a1746,a1714,a1650,a1266,a754]) [(216,49),(240,-98)] (by decide +kernel)
def a1779 := nextNode [0,1,4,5,6,7,9,10] #[a1778,a1777,a1763,a1747,a1778,a1651,a1267,a755]
def a1792 := nextNode [8,9,10] #[a1536,a1536,a1536]
def a1793 := nextNode [0,8,9,10] #[a1792,a1537,a1281,a1792]
def a1794 := nextNode [1,8,9,10] #[a1792,a1538,a1282,a1792]
def a1795 := nextNode [0,1,8,9,10] #[a1794,a1793,a1539,a1283,a771]
def a1796 := nextNode [2,8,9,10] #[a1792,a1540,a1284,a1792]
def a1797 := nextNode [0,2,8,9,10] #[a1796,a1793,a1541,a1285,a773]
def a1798 := nextNode [1,2,8,9,10] #[a1796,a1794,a1542,a1286,a774]
def a1799 := nextNode [0,1,2,8,9,10] #[a1798,a1797,a1795,a1543,a1287,a775]
def a1800 := nextNode [3,8,9,10] #[a1792,a1544,a1288,a1792]
def a1801 := nextNode [0,3,8,9,10] #[a1800,a1793,a1545,a1289,a777]
def a1802 := nextNode [1,3,8,9,10] #[a1800,a1794,a1546,a1290,a778]
def a1803 := nextNode [0,1,3,8,9,10] #[a1802,a1801,a1795,a1547,a1291,a779]
def a1804 := nextNode [2,3,8,9,10] #[a1800,a1796,a1548,a1292,a780]
def a1805 := nextNode [0,2,3,8,9,10] #[a1804,a1801,a1797,a1549,a1293,a781]
def a1808 := nextNode [4,8,9,10] #[a1552,a1552,a1296,a1552]
def a1809 := nextNode [0,4,8,9,10] #[a1808,a1793,a1553,a1297,a785]
def a1810 := nextNode [1,4,8,9,10] #[a1808,a1794,a1554,a1298,a786]
def a1811 := nextNode [0,1,4,8,9,10] #[a1810,a1809,a1795,a1555,a1299,a787]
def a1812 := nextNode [2,4,8,9,10] #[a1808,a1796,a1556,a1300,a788]
def a1813 := nextNode [0,2,4,8,9,10] #[a1812,a1809,a1797,a1557,a1301,a789]
def a1816 := nextNode [3,4,8,9,10] #[a1808,a1800,a1560,a1304,a792]
def a1817 := nextNode [0,3,4,8,9,10] #[a1816,a1809,a1801,a1561,a1305,a793]
def a1824 := nextNode [5,8,9,10] #[a1568,a1568,a1312,a1568]
def a1825 := nextNode [0,5,8,9,10] #[a1824,a1824,a1569,a1313,a801]
def a1826 := nextNode [1,5,8,9,10] #[a1824,a1824,a1570,a1314,a802]
def a1827 := nextNode [0,1,5,8,9,10] #[a1826,a1825,a1795,a1571,a1315,a803]
def a1828 := nextNode [2,5,8,9,10] #[a1824,a1824,a1572,a1316,a804]
def a1829 := nextNode [0,2,5,8,9,10] #[a1828,a1825,a1797,a1573,a1317,a805]
def a1832 := nextNode [3,5,8,9,10] #[a1824,a1824,a1576,a1320,a808]
def a1833 := nextNode [0,3,5,8,9,10] #[a1832,a1825,a1801,a1577,a1321,a809]
def a1840 := nextNode [4,5,8,9,10] #[a1824,a1824,a1584,a1328,a816]
def a1841 := nextNode [0,4,5,8,9,10] #[a1840,a1825,a1809,a1585,a1329,a817]
def a1856 := nextNode [6,8,9,10] #[a1792,a1600,a1344,a1792]
def a1857 := nextNode [0,6,8,9,10] #[a1856,a1793,a1601,a1345,a833]
def a1858 := nextNode [1,6,8,9,10] #[a1856,a1794,a1602,a1346,a834]
def a1859 := nextNode [0,1,6,8,9,10] #[a1858,a1857,a1795,a1603,a1347,a835]
def a1860 := nextNode [2,6,8,9,10] #[a1856,a1796,a1604,a1348,a836]
def a1861 := nextNode [0,2,6,8,9,10] #[a1860,a1857,a1797,a1605,a1349,a837]
def a1862 := nextNode [1,2,6,8,9,10] #[a1860,a1858,a1798,a1606,a1350,a838]
set_option maxRecDepth 100000 in
def a1863 := sealNode (nextNode [0,1,2,6,8,9,10] #[a1862,a1861,a1859,a1799,a1607,a1351,a839]) [(1836,-216),(1904,-882),(2040,714),(2106,36),(2184,7),(2288,980),(2340,31),(2600,-350),(2646,32),(2673,108),(2744,252),(2772,773),(2835,-84),(2904,-868),(2940,-715),(2970,-579),(3080,-98),(3150,366),(3300,488),(3375,25),(3500,80),(3750,-100)] (by decide +kernel)
def a1864 := nextNode [3,6,8,9,10] #[a1856,a1800,a1608,a1352,a840]
def a1865 := nextNode [0,3,6,8,9,10] #[a1864,a1857,a1801,a1609,a1353,a841]
def a1866 := nextNode [1,3,6,8,9,10] #[a1864,a1858,a1802,a1610,a1354,a842]
set_option maxRecDepth 100000 in
def a1867 := sealNode (nextNode [0,1,3,6,8,9,10] #[a1866,a1865,a1859,a1803,a1611,a1355,a843]) [(1224,252),(1360,-588),(1404,-42),(1456,735),(1560,-77),(1701,72),(1764,462),(1782,18),(1848,-651),(1890,-380),(1960,-315),(1980,-43),(2025,-30),(2100,178),(2200,364),(2250,145),(2500,-100)] (by decide +kernel)
def a1868 := nextNode [2,3,6,8,9,10] #[a1864,a1860,a1804,a1612,a1356,a844]
set_option maxRecDepth 100000 in
def a1869 := sealNode (nextNode [0,2,3,6,8,9,10] #[a1868,a1865,a1861,a1805,a1613,a1357,a845]) [(1134,-12),(1176,-63),(1188,-24),(1260,58),(1320,56),(1350,5),(1500,-20)] (by decide +kernel)
def a1872 := nextNode [4,6,8,9,10] #[a1856,a1808,a1616,a1360,a848]
def a1873 := nextNode [0,4,6,8,9,10] #[a1872,a1857,a1809,a1617,a1361,a849]
def a1874 := nextNode [1,4,6,8,9,10] #[a1872,a1858,a1810,a1618,a1362,a850]
set_option maxRecDepth 100000 in
def a1875 := sealNode (nextNode [0,1,4,6,8,9,10] #[a1874,a1873,a1859,a1811,a1619,a1363,a851]) [(816,-294),(936,49),(1040,490),(1134,24),(1176,84),(1188,-21),(1215,36),(1260,155),(1320,-252),(1350,-209),(1400,-322),(1500,260)] (by decide +kernel)
def a1876 := nextNode [2,4,6,8,9,10] #[a1872,a1860,a1812,a1620,a1364,a852]
set_option maxRecDepth 100000 in
def a1877 := sealNode (nextNode [0,2,4,6,8,9,10] #[a1876,a1873,a1861,a1813,a1621,a1365,a853]) [(756,-4),(792,28),(810,-6),(840,-42),(900,24)] (by decide +kernel)
def a1880 := nextNode [3,4,6,8,9,10] #[a1872,a1864,a1816,a1624,a1368,a856]
set_option maxRecDepth 100000 in
def a1881 := sealNode (nextNode [0,3,4,6,8,9,10] #[a1880,a1873,a1865,a1817,a1625,a1369,a857]) [(504,21),(540,7),(600,-28)] (by decide +kernel)
def a1888 := nextNode [5,6,8,9,10] #[a1824,a1824,a1632,a1376,a864]
def a1889 := nextNode [0,5,6,8,9,10] #[a1888,a1857,a1825,a1633,a1377,a865]
def a1890 := nextNode [1,5,6,8,9,10] #[a1888,a1858,a1826,a1634,a1378,a866]
set_option maxRecDepth 100000 in
def a1891 := sealNode (nextNode [0,1,5,6,8,9,10] #[a1890,a1889,a1859,a1827,a1635,a1379,a867]) [(544,-2058),(624,2058),(729,216),(756,1414),(784,588),(792,-1666),(810,-1284),(840,-2534),(880,1274),(900,1830),(1000,-350)] (by decide +kernel)
def a1892 := nextNode [2,5,6,8,9,10] #[a1888,a1860,a1828,a1636,a1380,a868]
set_option maxRecDepth 100000 in
def a1893 := sealNode (nextNode [0,2,5,6,8,9,10] #[a1892,a1889,a1861,a1829,a1637,a1381,a869]) [(486,-36),(504,-175),(528,196),(540,149),(600,-70)] (by decide +kernel)
def a1896 := nextNode [3,5,6,8,9,10] #[a1888,a1864,a1832,a1640,a1384,a872]
set_option maxRecDepth 100000 in
def a1897 := sealNode (nextNode [0,3,5,6,8,9,10] #[a1896,a1889,a1865,a1833,a1641,a1385,a873]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
def a1904 := nextNode [4,5,6,8,9,10] #[a1888,a1872,a1840,a1648,a1392,a880]
set_option maxRecDepth 100000 in
def a1905 := sealNode (nextNode [0,4,5,6,8,9,10] #[a1904,a1889,a1873,a1841,a1649,a1393,a881]) [(216,-49),(240,98)] (by decide +kernel)
def a1920 := nextNode [7,8,9,10] #[a1792,a1664,a1408,a1792]
def a1921 := nextNode [0,7,8,9,10] #[a1920,a1793,a1665,a1409,a897]
def a1922 := nextNode [1,7,8,9,10] #[a1920,a1794,a1666,a1410,a898]
def a1923 := nextNode [0,1,7,8,9,10] #[a1922,a1921,a1795,a1667,a1411,a899]
def a1924 := nextNode [2,7,8,9,10] #[a1920,a1796,a1668,a1412,a900]
def a1925 := nextNode [0,2,7,8,9,10] #[a1924,a1921,a1797,a1669,a1413,a901]
def a1926 := nextNode [1,2,7,8,9,10] #[a1924,a1922,a1798,a1670,a1414,a902]
def a1928 := nextNode [3,7,8,9,10] #[a1920,a1800,a1672,a1416,a904]
def a1929 := nextNode [0,3,7,8,9,10] #[a1928,a1921,a1801,a1673,a1417,a905]
def a1930 := nextNode [1,3,7,8,9,10] #[a1928,a1922,a1802,a1674,a1418,a906]
def a1932 := nextNode [2,3,7,8,9,10] #[a1928,a1924,a1804,a1676,a1420,a908]
def a1936 := nextNode [4,7,8,9,10] #[a1920,a1808,a1680,a1424,a912]
def a1937 := nextNode [0,4,7,8,9,10] #[a1936,a1921,a1809,a1681,a1425,a913]
def a1938 := nextNode [1,4,7,8,9,10] #[a1936,a1922,a1810,a1682,a1426,a914]
def a1940 := nextNode [2,4,7,8,9,10] #[a1936,a1924,a1812,a1684,a1428,a916]
def a1944 := nextNode [3,4,7,8,9,10] #[a1936,a1928,a1816,a1688,a1432,a920]
def a1952 := nextNode [5,7,8,9,10] #[a1824,a1824,a1696,a1440,a928]
def a1953 := nextNode [0,5,7,8,9,10] #[a1952,a1921,a1825,a1697,a1441,a929]
def a1954 := nextNode [1,5,7,8,9,10] #[a1952,a1922,a1826,a1698,a1442,a930]
def a1956 := nextNode [2,5,7,8,9,10] #[a1952,a1924,a1828,a1700,a1444,a932]
def a1960 := nextNode [3,5,7,8,9,10] #[a1952,a1928,a1832,a1704,a1448,a936]
def a1968 := nextNode [4,5,7,8,9,10] #[a1952,a1936,a1840,a1712,a1456,a944]
def a1984 := nextNode [6,7,8,9,10] #[a1920,a1856,a1728,a1472,a960]
def a1985 := nextNode [0,6,7,8,9,10] #[a1984,a1921,a1857,a1729,a1473,a961]
def a1986 := nextNode [1,6,7,8,9,10] #[a1984,a1922,a1858,a1730,a1474,a962]
set_option maxRecDepth 100000 in
def a1987 := sealNode (nextNode [0,1,6,7,8,9,10] #[a1986,a1985,a1923,a1859,a1731,a1475,a963]) [(2704,8575),(2754,1296),(2856,6468),(2992,-8232),(3060,-5544),(3159,864),(3276,5992),(3400,2940),(3432,-6958),(3510,-5496),(3640,-11270),(3900,7910),(3969,-288),(4116,-1848),(4158,-144),(4312,2352),(4356,63),(4410,1360),(4455,-648),(4620,-4158),(4725,540),(4840,5096),(4900,2863),(4950,3522),(5250,-2410),(5500,-3220),(5625,-125),(6250,500)] (by decide +kernel)
def a1988 := nextNode [2,6,7,8,9,10] #[a1984,a1924,a1860,a1732,a1476,a964]
set_option maxRecDepth 100000 in
def a1989 := sealNode (nextNode [0,2,6,7,8,9,10] #[a1988,a1985,a1925,a1861,a1733,a1477,a965]) [(1836,-1512),(1904,-6174),(2040,4998),(2106,72),(2184,-686),(2288,6860),(2340,812),(2600,-2450),(2646,240),(2673,648),(2744,1764),(2772,4746),(2835,-504),(2904,-5292),(2940,-4522),(2970,-3456),(3080,-686),(3150,2176),(3300,2856),(3375,150),(3500,560),(3750,-600)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1990 := sealNode (nextNode [1,2,6,7,8,9,10] #[a1988,a1986,a1926,a1862,a1734,a1478,a966]) [(1404,-1260),(1456,-5145),(1560,4165),(1764,112),(1782,-756),(1848,-4655),(1890,588),(1936,5488),(1960,3381),(1980,4179),(2100,-2702),(2200,-3920),(2250,-175),(2500,700)] (by decide +kernel)
def a1991 := nextNode [0,1,2,6,7,8,9,10] #[a1990,a1989,a1987,a1990,a1863,a1735,a1479,a967]
def a1992 := nextNode [3,6,7,8,9,10] #[a1984,a1928,a1864,a1736,a1480,a968]
set_option maxRecDepth 100000 in
def a1993 := sealNode (nextNode [0,3,6,7,8,9,10] #[a1992,a1985,a1929,a1865,a1737,a1481,a969]) [(1224,1764),(1360,-4116),(1404,-84),(1456,5145),(1560,-1029),(1701,432),(1764,2772),(1782,108),(1848,-3969),(1890,-2340),(1960,-2205),(1980,-399),(2025,-180),(2100,1358),(2200,2548),(2250,895),(2500,-700)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a1994 := sealNode (nextNode [1,3,6,7,8,9,10] #[a1992,a1986,a1930,a1866,a1738,a1482,a970]) [(936,1470),(1040,-3430),(1134,-504),(1176,-3234),(1188,-126),(1232,4116),(1260,2240),(1320,-686),(1350,210),(1400,784),(1500,-840)] (by decide +kernel)
def a1995 := nextNode [0,1,3,6,7,8,9,10] #[a1994,a1993,a1987,a1994,a1867,a1739,a1483,a971]
set_option maxRecDepth 100000 in
def a1996 := sealNode (nextNode [2,3,6,7,8,9,10] #[a1992,a1988,a1932,a1868,a1740,a1484,a972]) [(756,588),(784,3087),(792,1176),(840,-2842),(880,-2744),(900,-245),(1000,980)] (by decide +kernel)
def a1997 := nextNode [0,2,3,6,7,8,9,10] #[a1996,a1993,a1989,a1996,a1869,a1741,a1485,a973]
def a1999 := nextNode [0,1,2,3,6,7,8,9,10] #[a1997,a1997,a1995,a1991,a1997,a1997,a1743,a1487,a975]
def a2000 := nextNode [4,6,7,8,9,10] #[a1984,a1936,a1872,a1744,a1488,a976]
set_option maxRecDepth 100000 in
def a2001 := sealNode (nextNode [0,4,6,7,8,9,10] #[a2000,a1985,a1937,a1873,a1745,a1489,a977]) [(816,-2058),(936,98),(1040,3430),(1134,144),(1176,588),(1188,-126),(1215,216),(1260,938),(1320,-1372),(1350,-1284),(1400,-2254),(1500,1680)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2002 := sealNode (nextNode [1,4,6,7,8,9,10] #[a2000,a1986,a1938,a1874,a1746,a1490,a978]) [(624,-1715),(756,-168),(792,147),(810,-252),(840,-1029),(880,2744),(900,1253),(1000,-980)] (by decide +kernel)
def a2003 := nextNode [0,1,4,6,7,8,9,10] #[a2002,a2001,a1987,a2002,a1875,a1747,a1491,a979]
set_option maxRecDepth 100000 in
def a2004 := sealNode (nextNode [2,4,6,7,8,9,10] #[a2000,a1988,a1940,a1876,a1748,a1492,a980]) [(504,196),(528,-1372),(540,294),(560,2058),(600,-1176)] (by decide +kernel)
def a2005 := nextNode [0,2,4,6,7,8,9,10] #[a2004,a2001,a1989,a2004,a1877,a1749,a1493,a981]
def a2007 := nextNode [0,1,2,4,6,7,8,9,10] #[a2005,a2005,a2003,a1991,a2005,a2005,a1751,a1495,a983]
set_option maxRecDepth 100000 in
def a2008 := sealNode (nextNode [3,4,6,7,8,9,10] #[a2000,a1992,a1944,a1880,a1752,a1496,a984]) [(336,-1029),(360,-343),(400,1372)] (by decide +kernel)
def a2009 := nextNode [0,3,4,6,7,8,9,10] #[a2008,a2001,a1993,a2008,a1881,a1753,a1497,a985]
def a2011 := nextNode [0,1,3,4,6,7,8,9,10] #[a2009,a2009,a2003,a1995,a2009,a2009,a1755,a1499,a987]
def a2015 := nextNode [0,1,2,3,4,6,7,8,9,10] #[a2011,a2011,a2011,a2007,a1999,a2011,a2011,a2011,a1503,a991]
def a2016 := nextNode [5,6,7,8,9,10] #[a1984,a1952,a1888,a1760,a1504,a992]
set_option maxRecDepth 100000 in
def a2017 := sealNode (nextNode [0,5,6,7,8,9,10] #[a2016,a1985,a1953,a1889,a1761,a1505,a993]) [(544,-14406),(624,12691),(729,1296),(756,8652),(784,4116),(792,-10143),(810,-7884),(840,-16611),(880,8918),(900,11725),(1000,-2450)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2018 := sealNode (nextNode [1,5,6,7,8,9,10] #[a2016,a1986,a1954,a1890,a1762,a1506,a994]) [(416,-12005),(486,-1512),(504,-8722),(528,10633),(540,7728),(560,7889),(600,-7595)] (by decide +kernel)
def a2019 := nextNode [0,1,5,6,7,8,9,10] #[a2018,a2017,a1987,a2018,a1891,a1763,a1507,a995]
set_option maxRecDepth 100000 in
def a2020 := sealNode (nextNode [2,5,6,7,8,9,10] #[a2016,a1988,a1956,a1892,a1764,a1508,a996]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
def a2021 := nextNode [0,2,5,6,7,8,9,10] #[a2020,a2017,a1989,a2020,a1893,a1765,a1509,a997]
def a2023 := nextNode [0,1,2,5,6,7,8,9,10] #[a2021,a2021,a2019,a1991,a2021,a2021,a1767,a1511,a999]
set_option maxRecDepth 100000 in
def a2024 := sealNode (nextNode [3,5,6,7,8,9,10] #[a2016,a1992,a1960,a1896,a1768,a1512,a1000]) [(216,-2058),(224,-7203),(240,6517)] (by decide +kernel)
def a2025 := nextNode [0,3,5,6,7,8,9,10] #[a2024,a2017,a1993,a2024,a1897,a1769,a1513,a1001]
def a2027 := nextNode [0,1,3,5,6,7,8,9,10] #[a2025,a2025,a2019,a1995,a2025,a2025,a1771,a1515,a1003]
def a2031 := nextNode [0,1,2,3,5,6,7,8,9,10] #[a2027,a2027,a2027,a2023,a1999,a2027,a2027,a2027,a1519,a1007]
set_option maxRecDepth 100000 in
def a2032 := sealNode (nextNode [4,5,6,7,8,9,10] #[a2016,a2000,a1968,a1904,a1776,a1520,a1008]) [(144,2401),(160,-4802)] (by decide +kernel)
def a2033 := nextNode [0,4,5,6,7,8,9,10] #[a2032,a2017,a2001,a2032,a1905,a1777,a1521,a1009]
def a2035 := nextNode [0,1,4,5,6,7,8,9,10] #[a2033,a2033,a2019,a2003,a2033,a2033,a1779,a1523,a1011]
def a2039 := nextNode [0,1,2,4,5,6,7,8,9,10] #[a2035,a2035,a2035,a2023,a2007,a2035,a2035,a2035,a1527,a1015]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def a2047 := sealNode (nextNode [0,1,2,3,4,5,6,7,8,9,10] #[a2039,a2039,a2039,a2039,a2031,a2015,a2039,a2039,a2039,a2039,a1023]) [(18766224,2401),(20851360,-4802),(25186248,1568),(26119072,12348),(27984720,-7252),(28890108,-1008),(29960112,-14308),(31386784,13720),(32100120,3878),(33188896,-22050),(33802596,1086),(35001477,-432),(35054544,8316),(35666800,3528),(36297828,-3260),(36668214,648),(36723808,-21168),(37558440,-5952),(37642192,-1764),(38026296,8008),(38069616,8050),(38773566,-1512),(38832352,30240),(38890530,2496),(39837072,-7448),(40209624,-11106),(40330920,5446),(40742460,-3102),(41668425,216),(41731600,5544),(42124368,31836),(42251440,-196),(43081740,8440),(43211700,-1498),(44475561,576),(44542992,-25020),(44677360,4284),(45269400,364),(45366642,800),(45435424,-7776),(46122804,5600),(46298250,-1284),(47046888,6588),(47831056,14490),(47868600,-8692),(48013000,-2744),(48319128,-4328),(48715506,856),(49212603,1080),(49287216,-8640),(49417290,-3368),(50407380,-5092),(50519784,5454),(51035292,7006),(51093432,-1280),(51247560,-11714),(51442500,1680),(52038207,-1800),(52117104,8640),(52195185,-624),(52274320,-12960),(52925488,-10962),(53465544,-11210),(53687920,-17290),(53965548,-15048),(54128340,-8130),(54680670,-7020),(54908100,3719),(55879551,336),(55964272,-10368),(56008200,7344),(56535336,18624),(56705880,-6060),(56770480,20800),(57820230,12214),(57949164,2460),(57994650,3292),(58540482,576),(58607172,-440),(59406160,13440),(59781384,630),(59961720,36792),(60142600,5202),(60708648,606),(60756300,11746),(60777808,-13000),(60886809,625),(61009000,1508),(61328124,-390),(61901658,-408),(62088390,-2744),(62137125,132),(62721945,-1224),(62817040,-18432),(63141876,5580),(63599536,-7224),(64194312,-2124),(64244700,-20808),(64387960,-8820),(64438500,-2388),(64849356,552),(65044980,-12278),(65119080,1950),(65381337,460),(65480464,7776),(66148632,-6912),(66323205,1328),(66423760,-10800),(66523275,304),(67251184,9720),(67507000,-5576),(67652010,-4550),(67802868,3132),(68142360,12556),(68494734,-2084),(68572764,430),(68779620,12374),(68987100,7978),(69041250,-658),(69691050,7134),(70157640,-16416),(70207641,-96),(71004843,-832),(71031576,-18684),(71112496,13500),(71383000,4192),(71756388,1084),(72054840,-14516),(72272200,13892),(72427446,790),(72645930,-1674),(72807924,-648),(73387215,690),(73498480,13824),(73550862,80),(73634652,-6328),(73692450,-8312),(73914750,-1178),(74386026,-336),(74414032,25920),(75109944,5184),(75168900,8856),(75336520,2700),(75876372,-964),(76105260,14964),(76191960,-1900),(76274968,1512),(76421800,-21552),(76712500,520),(77053284,114),(77141064,5480),(77228944,3125),(77434500,-8532),(77600835,-700),(77773878,176),(77834925,-486),(77839542,-324),(78008490,432),(78567489,264),(78656994,320),(78686608,-25920),(78894270,5224),(79194375,-80),(79729320,-10944),(80474940,-9468),(80654392,1080),(80717700,-4248),(80722488,-1992),(80814448,11200),(81477396,2148),(81541350,-3616),(81570216,2250),(81723180,-468),(81816280,11910),(81880500,11760),(82127500,-792),(82308798,1248),(82557090,108),(82651140,2118),(83078541,880),(83329155,-680),(83521000,-2880),(83580525,124),(84307080,10656),(84529575,56),(84561400,-5616),(84566416,3136),(85357272,5760),(85454512,-16250),(85614760,126),(86155524,6651),(86223150,4348),(86415420,-5544),(86483250,2052),(86488380,1710),(86676100,675),(87034662,-1036),(87297210,-1152),(87396660,-1700),(87560550,118),(87660300,-7208),(87993750,320),(88454025,333),(89211213,336),(89416600,13392),(89421904,-19712),(90224199,256),(90258168,-15660),(90530440,5688),(90601500,3072),(90998586,-378),(91454220,-7048),(91730100,1904),(91834600,-3280),(91927143,-1050),(92309490,-5326),(92515332,2340),(92587950,2940),(92660625,88),(92867250,-546),(93459366,-232),(93532725,-880),(93565836,2000),(93814875,-238),(93921750,-326),(94368904,-2430),(94413033,648),(94556176,21600),(95331852,-7722),(95728360,-11070),(95803500,-6064),(96092500,272),(96098200,-4624),(96304626,510),(96705180,5194),(96920824,-4716),(96996900,-5960),(97107400,1500),(97289500,-2026),(97498485,590),(97909812,4772),(98021352,-2500),(98282250,-1822),(98712999,-32),(98825454,-208),(98903025,-54),(99123570,-1480),(99201375,668),(99500625,-25),(99833877,-1088),(99871464,13824),(100135035,264),(100249110,-1600),(101109540,5724),(101615800,15680),(102141270,5524),(102369036,-216),(102485656,-1350),(102566100,6756),(102572184,-6208),(102875500,3864),(102956250,-352),(103413618,-216),(103531428,-8330),(103843740,3038),(103925250,4776),(103962040,-3750),(104238750,1052),(104357500,408),(104380731,-332),(104468859,-648),(104627248,-4608),(104695605,56),(104903370,-3798),(105884415,160),(105924280,1296),(106203825,-356),(107005140,-2160),(107243752,-1080),(107450200,-3240),(108246684,-2322),(108331650,-2538),(108338076,-4728),(108461496,10600),(108573220,378),(108788680,-9376),(109202500,1760),(109351242,828),(109437075,530),(109681110,228),(109806060,1980),(109892250,270),(110137300,-1974),(110223750,-2912),(110467071,990),(110556250,100),(110800305,882),(110926530,6568),(111261150,-1560),(111387900,2250),(111684375,50),(112085883,-32),(113358609,-128),(113401288,8532),(113490300,-1152),(113497032,6272),(114558444,7404),(114904020,7044),(115034920,12300),(115472500,-4544),(115978590,1458),(116069625,-408),(116076510,3420),(116237212,-216),(116328450,-252),(116559300,4592),(117162045,-854),(117423306,-48),(117515475,-292),(117557076,-900),(117649350,-682),(118004250,1556),(118096875,-120),(118621503,-360),(118756638,160),(118894600,-4608),(119208375,38),(120013608,-9664),(120368500,-2232),(120375640,-4160),(121501380,-9576),(121596750,-2792),(121867900,-2340),(122102500,-216),(122741190,-5656),(123014892,-2544),(123111450,-4296),(123155032,2250),(123251700,-8540),(123623500,2056),(124093750,-200),(124262775,380),(124270146,144),(124411716,-50),(124539870,144),(124637625,-14),(125432307,304),(125810685,136),(125954010,560),(126052875,-36),(126433125,66),(127239255,-192),(127287160,-1728),(128865100,2160),(128872744,4352),(128966250,1760),(128973900,-2912),(130077948,2142),(130180050,4152),(130470340,1098),(130572750,1304),(130721500,-120),(131145021,36),(131218750,480),(131405274,-362),(131801670,1772),(131905125,-100),(131951820,-2050),(132453750,-152),(133034265,24),(133146585,-270),(133435575,8),(134950725,144),(135107500,2432),(136002244,243),(136272136,-5220),(136379100,6352),(136790500,2000),(137390022,54),(137662668,148),(137961460,162),(138069750,-1664),(138077940,-2560),(138178125,64),(138235240,2000),(138486250,56),(138791961,291),(139369230,-1292),(139478625,84),(139789650,-604),(139899375,68),(139948900,825),(140058750,144),(140481250,-264),(140791365,636),(141216075,204),(141376950,1020),(142424919,16),(143932404,2052),(144644500,-1984),(144653080,2560),(145401102,-60),(145716690,-162),(146005860,6052),(146446300,224),(146561250,400),(147203595,-218),(147699916,108),(147815850,-108),(147931875,-72),(147940650,1440),(148261750,-32),(149037273,16),(149207058,24),(149324175,-458),(149774625,-30),(149945250,-630),(150729579,144),(150786328,-3168),(152324964,-96),(152655580,-1674),(152958520,-6560),(153531250,-256),(154213290,-1596),(154557172,108),(154854700,-2886),(154976250,-336),(155443750,-272),(155786895,-342),(156125025,-9),(156134286,24),(156312156,1020),(156434850,-3388),(156906750,-896),(157085500,-900),(157594437,-40),(157727493,108),(157907178,-36),(158249910,-72),(158374125,-6),(159864705,-80),(160655625,-27),(161556780,-2112),(163431268,-270),(163559550,972),(163569252,768),(163755592,-1600),(164368750,288),(164378500,-1280),(165098934,-60),(165228525,208),(165596970,-72),(165785620,-630),(165915750,2012),(166416250,120),(166783617,-342),(167286735,-72),(167477310,-746),(168114375,-40),(169249960,3584),(169553475,-4),(171348100,2952),(171358264,-1024),(172960788,-2424),(173096550,1832),(173472250,36),(173482540,-576),(173816500,3016),(174725694,72),(175104930,180),(175242375,50),(175252770,-576),(175452420,160),(175971250,24),(176891715,196),(177425325,-4),(177627450,356),(177766875,90),(178506250,108),(179439975,-6),(181197016,3712),(183443260,1548),(183587250,-928),(185315130,1780),(185874150,320),(186085900,560),(186793750,160),(187612425,10),(188392750,16),(189378189,-4),(190315125,18),(192329500,-1664),(194139660,-320),(194713750,-200),(194725300,512),(196392196,-27),(196546350,-872),(196700625,-48),(197139250,16),(197518750,-360),(198396198,-6),(198551925,12),(199150875,16),(199377750,24),(200420649,-27),(205905700,-1376),(207843636,-192),(208458250,-40),(209548647,8),(210420210,18),(210585375,-44),(211461250,-72),(212567355,18),(217309708,54),(217740952,256),(218556250,192),(219527154,12),(220440220,144),(220613250,-48),(221278750,-64),(221767227,54),(222689610,144),(225450225,1),(229980828,384),(232831830,-36),(233983750,176),(235207665,-36),(236185950,-80),(240932296,-512),(243919060,-288),(246408030,-288),(247432900,-128),(249462675,-2),(250500250,-4),(253056375,-4),(261341850,160),(273786700,256),(277180750,8),(280009125,8),(281173750,16),(311121250,-32)] (by decide +kernel)
def a2048 := nextNode (entry := sylEntry 7) (k := 0) [11] #[]
def a2049 := nextNode [0,11] #[a2048,a2048]
def a2050 := nextNode [1,11] #[a2048,a2048]
def a2051 := nextNode [0,1,11] #[a2050,a2049,a2050]
def a2052 := nextNode (entry := sylEntry 7) (k := 1) [2,11] #[]
def a2053 := nextNode [0,2,11] #[a2052,a2049,a2052]
def a2054 := nextNode [1,2,11] #[a2052,a2050,a2052]
def a2055 := nextNode [0,1,2,11] #[a2054,a2053,a2051,a2054]
def a2056 := nextNode (entry := sylEntry 7) (k := 1) [3,11] #[]
def a2057 := nextNode [0,3,11] #[a2056,a2056,a2056]
def a2058 := nextNode [1,3,11] #[a2056,a2056,a2056]
def a2059 := nextNode [0,1,3,11] #[a2058,a2057,a2051,a2058]
def a2060 := nextNode [2,3,11] #[a2056,a2056,a2056]
def a2061 := nextNode [0,2,3,11] #[a2060,a2057,a2053,a2060]
def a2062 := nextNode [1,2,3,11] #[a2060,a2058,a2054,a2060]
def a2063 := nextNode [0,1,2,3,11] #[a2062,a2061,a2059,a2055,a2062]
def a2064 := nextNode (entry := sylEntry 7) (k := 1) [4,11] #[]
def a2065 := nextNode [0,4,11] #[a2064,a2064,a2064]
def a2066 := nextNode [1,4,11] #[a2064,a2064,a2064]
def a2067 := nextNode [0,1,4,11] #[a2066,a2065,a2066,a2066]
def a2068 := nextNode [2,4,11] #[a2064,a2064,a2064]
def a2069 := nextNode [0,2,4,11] #[a2068,a2065,a2068,a2068]
def a2070 := nextNode [1,2,4,11] #[a2068,a2066,a2068,a2068]
def a2071 := nextNode [0,1,2,4,11] #[a2070,a2069,a2067,a2055,a2070]
def a2072 := nextNode (entry := sylEntry 7) (k := 2) [3,4,11] #[]
def a2073 := nextNode [0,3,4,11] #[a2072,a2065,a2072,a2072]
def a2074 := nextNode [1,3,4,11] #[a2072,a2066,a2072,a2072]
def a2075 := nextNode [0,1,3,4,11] #[a2074,a2073,a2067,a2059,a2074]
def a2076 := nextNode [2,3,4,11] #[a2072,a2068,a2072,a2072]
def a2077 := nextNode [0,2,3,4,11] #[a2076,a2073,a2069,a2061,a2076]
def a2078 := nextNode [1,2,3,4,11] #[a2076,a2074,a2070,a2062,a2076]
def a2079 := nextNode [0,1,2,3,4,11] #[a2078,a2077,a2075,a2071,a2063,a31]
def a2080 := nextNode (entry := sylEntry 7) (k := 1) [5,11] #[]
def a2081 := nextNode [0,5,11] #[a2080,a2080,a2080]
def a2082 := nextNode [1,5,11] #[a2080,a2080,a2080]
def a2083 := nextNode [0,1,5,11] #[a2082,a2081,a2082,a2082]
def a2084 := nextNode [2,5,11] #[a2080,a2080,a2080]
def a2085 := nextNode [0,2,5,11] #[a2084,a2081,a2084,a2084]
def a2086 := nextNode [1,2,5,11] #[a2084,a2082,a2084,a2084]
def a2087 := nextNode [0,1,2,5,11] #[a2086,a2085,a2083,a2086,a2086]
def a2088 := nextNode (entry := sylEntry 7) (k := 2) [3,5,11] #[]
def a2089 := nextNode [0,3,5,11] #[a2088,a2081,a2088,a2088]
def a2090 := nextNode [1,3,5,11] #[a2088,a2082,a2088,a2088]
def a2091 := nextNode [0,1,3,5,11] #[a2090,a2089,a2083,a2090,a2090]
def a2092 := nextNode [2,3,5,11] #[a2088,a2084,a2088,a2088]
def a2093 := nextNode [0,2,3,5,11] #[a2092,a2089,a2085,a2092,a2092]
def a2094 := nextNode [1,2,3,5,11] #[a2092,a2090,a2086,a2092,a2092]
def a2095 := nextNode [0,1,2,3,5,11] #[a2094,a2093,a2091,a2087,a2063,a47]
def a2112 := nextNode [6,11] #[a2048,a2048]
def a2113 := nextNode [0,6,11] #[a2112,a2049,a2112]
def a2114 := nextNode [1,6,11] #[a2112,a2050,a2112]
def a2115 := nextNode [0,1,6,11] #[a2114,a2113,a2051,a2114]
def a2116 := nextNode [2,6,11] #[a2112,a2052,a2112]
def a2117 := nextNode [0,2,6,11] #[a2116,a2113,a2053,a2116]
def a2118 := nextNode [1,2,6,11] #[a2116,a2114,a2054,a2116]
def a2119 := nextNode [0,1,2,6,11] #[a2118,a2117,a2115,a2055,a2118]
def a2120 := nextNode [3,6,11] #[a2056,a2056,a2056]
def a2121 := nextNode [0,3,6,11] #[a2120,a2113,a2057,a2120]
def a2122 := nextNode [1,3,6,11] #[a2120,a2114,a2058,a2120]
def a2123 := nextNode [0,1,3,6,11] #[a2122,a2121,a2115,a2059,a2122]
def a2124 := nextNode [2,3,6,11] #[a2120,a2116,a2060,a2120]
def a2125 := nextNode [0,2,3,6,11] #[a2124,a2121,a2117,a2061,a2124]
def a2126 := nextNode [1,2,3,6,11] #[a2124,a2122,a2118,a2062,a2124]
def a2127 := nextNode [0,1,2,3,6,11] #[a2126,a2125,a2123,a2119,a2063,a79]
def a2128 := nextNode [4,6,11] #[a2064,a2064,a2064]
def a2129 := nextNode [0,4,6,11] #[a2128,a2128,a2065,a2128]
def a2130 := nextNode [1,4,6,11] #[a2128,a2128,a2066,a2128]
def a2131 := nextNode [0,1,4,6,11] #[a2130,a2129,a2115,a2067,a2130]
def a2132 := nextNode [2,4,6,11] #[a2128,a2128,a2068,a2128]
def a2133 := nextNode [0,2,4,6,11] #[a2132,a2129,a2117,a2069,a2132]
def a2134 := nextNode [1,2,4,6,11] #[a2132,a2130,a2118,a2070,a2132]
def a2135 := nextNode [0,1,2,4,6,11] #[a2134,a2133,a2131,a2119,a2071,a87]
def a2136 := nextNode [3,4,6,11] #[a2128,a2128,a2072,a2128]
def a2137 := nextNode [0,3,4,6,11] #[a2136,a2129,a2121,a2073,a2136]
def a2138 := nextNode [1,3,4,6,11] #[a2136,a2130,a2122,a2074,a2136]
def a2139 := nextNode [0,1,3,4,6,11] #[a2138,a2137,a2131,a2123,a2075,a91]
def a2140 := nextNode [2,3,4,6,11] #[a2136,a2132,a2124,a2076,a2136]
def a2141 := nextNode [0,2,3,4,6,11] #[a2140,a2137,a2133,a2125,a2077,a93]
def a2142 := nextNode [1,2,3,4,6,11] #[a2140,a2138,a2134,a2126,a2078,a94]
set_option maxRecDepth 100000 in
def a2143 := sealNode (nextNode [0,1,2,3,4,6,11] #[a2142,a2141,a2139,a2135,a2127,a2079,a95]) [(544,42),(624,-37),(729,-6),(756,-37),(784,-21),(792,37),(810,37),(840,79),(880,-42),(900,-58),(1000,14)] (by decide +kernel)
def a2144 := nextNode [5,6,11] #[a2080,a2080,a2080]
def a2145 := nextNode [0,5,6,11] #[a2144,a2144,a2081,a2144]
def a2146 := nextNode [1,5,6,11] #[a2144,a2144,a2082,a2144]
def a2147 := nextNode [0,1,5,6,11] #[a2146,a2145,a2146,a2083,a2146]
def a2148 := nextNode [2,5,6,11] #[a2144,a2144,a2084,a2144]
def a2149 := nextNode [0,2,5,6,11] #[a2148,a2145,a2148,a2085,a2148]
def a2150 := nextNode [1,2,5,6,11] #[a2148,a2146,a2148,a2086,a2148]
def a2151 := nextNode [0,1,2,5,6,11] #[a2150,a2149,a2147,a2119,a2087,a103]
def a2152 := nextNode [3,5,6,11] #[a2144,a2144,a2088,a2144]
def a2153 := nextNode [0,3,5,6,11] #[a2152,a2145,a2152,a2089,a2152]
def a2154 := nextNode [1,3,5,6,11] #[a2152,a2146,a2152,a2090,a2152]
def a2155 := nextNode [0,1,3,5,6,11] #[a2154,a2153,a2147,a2123,a2091,a107]
def a2156 := nextNode [2,3,5,6,11] #[a2152,a2148,a2152,a2092,a2152]
def a2157 := nextNode [0,2,3,5,6,11] #[a2156,a2153,a2149,a2125,a2093,a109]
def a2158 := nextNode [1,2,3,5,6,11] #[a2156,a2154,a2150,a2126,a2094,a110]
set_option maxRecDepth 100000 in
def a2159 := sealNode (nextNode [0,1,2,3,5,6,11] #[a2158,a2157,a2155,a2151,a2127,a2095,a111]) [(486,1),(504,4),(528,-4),(540,-4),(600,2)] (by decide +kernel)
def a2176 := nextNode [7,11] #[a2048,a2048]
def a2177 := nextNode [0,7,11] #[a2176,a2049,a2176]
def a2178 := nextNode [1,7,11] #[a2176,a2050,a2176]
def a2179 := nextNode [0,1,7,11] #[a2178,a2177,a2051,a2178]
def a2180 := nextNode [2,7,11] #[a2176,a2052,a2176]
def a2181 := nextNode [0,2,7,11] #[a2180,a2177,a2053,a2180]
def a2182 := nextNode [1,2,7,11] #[a2180,a2178,a2054,a2180]
def a2183 := nextNode [0,1,2,7,11] #[a2182,a2181,a2179,a2055,a2182]
def a2184 := nextNode [3,7,11] #[a2056,a2056,a2056]
def a2185 := nextNode [0,3,7,11] #[a2184,a2177,a2057,a2184]
def a2186 := nextNode [1,3,7,11] #[a2184,a2178,a2058,a2184]
def a2187 := nextNode [0,1,3,7,11] #[a2186,a2185,a2179,a2059,a2186]
def a2188 := nextNode [2,3,7,11] #[a2184,a2180,a2060,a2184]
def a2189 := nextNode [0,2,3,7,11] #[a2188,a2185,a2181,a2061,a2188]
def a2190 := nextNode [1,2,3,7,11] #[a2188,a2186,a2182,a2062,a2188]
def a2191 := nextNode [0,1,2,3,7,11] #[a2190,a2189,a2187,a2183,a2063,a143]
def a2192 := nextNode [4,7,11] #[a2064,a2064,a2064]
def a2193 := nextNode [0,4,7,11] #[a2192,a2192,a2065,a2192]
def a2194 := nextNode [1,4,7,11] #[a2192,a2192,a2066,a2192]
def a2195 := nextNode [0,1,4,7,11] #[a2194,a2193,a2179,a2067,a2194]
def a2196 := nextNode [2,4,7,11] #[a2192,a2192,a2068,a2192]
def a2197 := nextNode [0,2,4,7,11] #[a2196,a2193,a2181,a2069,a2196]
def a2198 := nextNode [1,2,4,7,11] #[a2196,a2194,a2182,a2070,a2196]
def a2199 := nextNode [0,1,2,4,7,11] #[a2198,a2197,a2195,a2183,a2071,a151]
def a2200 := nextNode [3,4,7,11] #[a2192,a2192,a2072,a2192]
def a2201 := nextNode [0,3,4,7,11] #[a2200,a2193,a2185,a2073,a2200]
def a2202 := nextNode [1,3,4,7,11] #[a2200,a2194,a2186,a2074,a2200]
def a2203 := nextNode [0,1,3,4,7,11] #[a2202,a2201,a2195,a2187,a2075,a155]
def a2204 := nextNode [2,3,4,7,11] #[a2200,a2196,a2188,a2076,a2200]
def a2205 := nextNode [0,2,3,4,7,11] #[a2204,a2201,a2197,a2189,a2077,a157]
def a2206 := nextNode [1,2,3,4,7,11] #[a2204,a2202,a2198,a2190,a2078,a158]
def a2208 := nextNode [5,7,11] #[a2080,a2080,a2080]
def a2209 := nextNode [0,5,7,11] #[a2208,a2208,a2081,a2208]
def a2210 := nextNode [1,5,7,11] #[a2208,a2208,a2082,a2208]
def a2211 := nextNode [0,1,5,7,11] #[a2210,a2209,a2210,a2083,a2210]
def a2212 := nextNode [2,5,7,11] #[a2208,a2208,a2084,a2208]
def a2213 := nextNode [0,2,5,7,11] #[a2212,a2209,a2212,a2085,a2212]
def a2214 := nextNode [1,2,5,7,11] #[a2212,a2210,a2212,a2086,a2212]
def a2215 := nextNode [0,1,2,5,7,11] #[a2214,a2213,a2211,a2183,a2087,a167]
def a2216 := nextNode [3,5,7,11] #[a2208,a2208,a2088,a2208]
def a2217 := nextNode [0,3,5,7,11] #[a2216,a2209,a2216,a2089,a2216]
def a2218 := nextNode [1,3,5,7,11] #[a2216,a2210,a2216,a2090,a2216]
def a2219 := nextNode [0,1,3,5,7,11] #[a2218,a2217,a2211,a2187,a2091,a171]
def a2220 := nextNode [2,3,5,7,11] #[a2216,a2212,a2216,a2092,a2216]
def a2221 := nextNode [0,2,3,5,7,11] #[a2220,a2217,a2213,a2189,a2093,a173]
def a2222 := nextNode [1,2,3,5,7,11] #[a2220,a2218,a2214,a2190,a2094,a174]
def a2240 := nextNode [6,7,11] #[a2176,a2112,a2176]
def a2241 := nextNode [0,6,7,11] #[a2240,a2177,a2113,a2240]
def a2242 := nextNode [1,6,7,11] #[a2240,a2178,a2114,a2240]
def a2243 := nextNode [0,1,6,7,11] #[a2242,a2241,a2179,a2115,a2242]
def a2244 := nextNode [2,6,7,11] #[a2240,a2180,a2116,a2240]
def a2245 := nextNode [0,2,6,7,11] #[a2244,a2241,a2181,a2117,a2244]
def a2246 := nextNode [1,2,6,7,11] #[a2244,a2242,a2182,a2118,a2244]
def a2247 := nextNode [0,1,2,6,7,11] #[a2246,a2245,a2243,a2183,a2119,a199]
def a2248 := nextNode [3,6,7,11] #[a2240,a2184,a2120,a2240]
def a2249 := nextNode [0,3,6,7,11] #[a2248,a2241,a2185,a2121,a2248]
def a2250 := nextNode [1,3,6,7,11] #[a2248,a2242,a2186,a2122,a2248]
def a2251 := nextNode [0,1,3,6,7,11] #[a2250,a2249,a2243,a2187,a2123,a203]
def a2252 := nextNode [2,3,6,7,11] #[a2248,a2244,a2188,a2124,a2248]
def a2253 := nextNode [0,2,3,6,7,11] #[a2252,a2249,a2245,a2189,a2125,a205]
def a2254 := nextNode [1,2,3,6,7,11] #[a2252,a2250,a2246,a2190,a2126,a206]
set_option maxRecDepth 100000 in
def a2255 := sealNode (nextNode [0,1,2,3,6,7,11] #[a2254,a2253,a2251,a2247,a2191,a2127,a207]) [(1836,42),(1904,126),(2040,-126),(2106,-2),(2184,29),(2288,-140),(2340,-29),(2600,70),(2646,-8),(2673,-18),(2744,-63),(2772,-137),(2835,18),(2904,124),(2940,160),(2970,95),(3080,14),(3150,-77),(3300,-68),(3375,-6),(3500,-28),(3750,24)] (by decide +kernel)
def a2256 := nextNode [4,6,7,11] #[a2192,a2192,a2128,a2192]
def a2257 := nextNode [0,4,6,7,11] #[a2256,a2241,a2193,a2129,a2256]
def a2258 := nextNode [1,4,6,7,11] #[a2256,a2242,a2194,a2130,a2256]
def a2259 := nextNode [0,1,4,6,7,11] #[a2258,a2257,a2243,a2195,a2131,a211]
def a2260 := nextNode [2,4,6,7,11] #[a2256,a2244,a2196,a2132,a2256]
def a2261 := nextNode [0,2,4,6,7,11] #[a2260,a2257,a2245,a2197,a2133,a213]
def a2262 := nextNode [1,2,4,6,7,11] #[a2260,a2258,a2246,a2198,a2134,a214]
set_option maxRecDepth 100000 in
def a2263 := sealNode (nextNode [0,1,2,4,6,7,11] #[a2262,a2261,a2259,a2247,a2199,a2135,a215]) [(1224,42),(1360,-84),(1404,-2),(1456,105),(1560,-31),(1701,12),(1764,72),(1782,6),(1848,-93),(1890,-68),(1960,-63),(1980,-23),(2025,-6),(2100,46),(2200,84),(2250,31),(2500,-28)] (by decide +kernel)
def a2264 := nextNode [3,4,6,7,11] #[a2256,a2248,a2200,a2136,a2256]
def a2265 := nextNode [0,3,4,6,7,11] #[a2264,a2257,a2249,a2201,a2137,a217]
def a2266 := nextNode [1,3,4,6,7,11] #[a2264,a2258,a2250,a2202,a2138,a218]
set_option maxRecDepth 100000 in
def a2267 := sealNode (nextNode [0,1,3,4,6,7,11] #[a2266,a2265,a2259,a2251,a2203,a2139,a219]) [(816,42),(936,-2),(1040,-70),(1134,-6),(1176,-21),(1188,6),(1215,-6),(1260,-18),(1320,20),(1350,37),(1400,70),(1500,-52)] (by decide +kernel)
def a2268 := nextNode [2,3,4,6,7,11] #[a2264,a2260,a2252,a2204,a2140,a220]
set_option maxRecDepth 100000 in
def a2269 := sealNode (nextNode [0,2,3,4,6,7,11] #[a2268,a2265,a2261,a2253,a2205,a2141,a221]) [(544,294),(624,-224),(729,-36),(756,-228),(784,-147),(792,228),(810,228),(840,518),(880,-294),(900,-373),(1000,98)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2270 := sealNode (nextNode [1,2,3,4,6,7,11] #[a2268,a2266,a2262,a2254,a2206,a2142,a222]) [(416,245),(486,42),(504,217),(528,-217),(540,-217),(560,-245),(600,231)] (by decide +kernel)
def a2271 := nextNode [0,1,2,3,4,6,7,11] #[a2270,a2269,a2267,a2263,a2255,a2270,a2143,a223]
def a2272 := nextNode [5,6,7,11] #[a2208,a2208,a2144,a2208]
def a2273 := nextNode [0,5,6,7,11] #[a2272,a2272,a2209,a2145,a2272]
def a2274 := nextNode [1,5,6,7,11] #[a2272,a2272,a2210,a2146,a2272]
def a2275 := nextNode [0,1,5,6,7,11] #[a2274,a2273,a2243,a2211,a2147,a227]
def a2276 := nextNode [2,5,6,7,11] #[a2272,a2272,a2212,a2148,a2272]
def a2277 := nextNode [0,2,5,6,7,11] #[a2276,a2273,a2245,a2213,a2149,a229]
def a2278 := nextNode [1,2,5,6,7,11] #[a2276,a2274,a2246,a2214,a2150,a230]
set_option maxRecDepth 100000 in
def a2279 := sealNode (nextNode [0,1,2,5,6,7,11] #[a2278,a2277,a2275,a2247,a2215,a2151,a231]) [(1134,-2),(1176,-9),(1188,-4),(1260,10),(1320,8),(1350,1),(1500,-4)] (by decide +kernel)
def a2280 := nextNode [3,5,6,7,11] #[a2272,a2272,a2216,a2152,a2272]
def a2281 := nextNode [0,3,5,6,7,11] #[a2280,a2273,a2249,a2217,a2153,a233]
def a2282 := nextNode [1,3,5,6,7,11] #[a2280,a2274,a2250,a2218,a2154,a234]
set_option maxRecDepth 100000 in
def a2283 := sealNode (nextNode [0,1,3,5,6,7,11] #[a2282,a2281,a2275,a2251,a2219,a2155,a235]) [(756,1),(792,-4),(810,1),(840,6),(900,-4)] (by decide +kernel)
def a2284 := nextNode [2,3,5,6,7,11] #[a2280,a2276,a2252,a2220,a2156,a236]
set_option maxRecDepth 100000 in
def a2285 := sealNode (nextNode [0,2,3,5,6,7,11] #[a2284,a2281,a2277,a2253,a2221,a2157,a237]) [(486,6),(504,25),(528,-28),(540,-25),(600,14)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2286 := sealNode (nextNode [1,2,3,5,6,7,11] #[a2284,a2282,a2278,a2254,a2222,a2158,a238]) [(324,-7),(336,-21),(360,21)] (by decide +kernel)
def a2287 := nextNode [0,1,2,3,5,6,7,11] #[a2286,a2285,a2283,a2279,a2255,a2286,a2159,a239]
def a2304 := nextNode (entry := sylEntry 7) (k := 1) [8,11] #[]
def a2305 := nextNode [0,8,11] #[a2304,a2049,a2304]
def a2306 := nextNode [1,8,11] #[a2304,a2050,a2304]
def a2307 := nextNode [0,1,8,11] #[a2306,a2305,a2051,a2306]
def a2308 := nextNode [2,8,11] #[a2304,a2052,a2304]
def a2309 := nextNode [0,2,8,11] #[a2308,a2305,a2053,a2308]
def a2310 := nextNode [1,2,8,11] #[a2308,a2306,a2054,a2308]
def a2311 := nextNode [0,1,2,8,11] #[a2310,a2309,a2307,a2055,a2310]
def a2312 := nextNode [3,8,11] #[a2056,a2056,a2056]
def a2313 := nextNode [0,3,8,11] #[a2312,a2305,a2057,a2312]
def a2314 := nextNode [1,3,8,11] #[a2312,a2306,a2058,a2312]
def a2315 := nextNode [0,1,3,8,11] #[a2314,a2313,a2307,a2059,a2314]
def a2316 := nextNode [2,3,8,11] #[a2312,a2308,a2060,a2312]
def a2317 := nextNode [0,2,3,8,11] #[a2316,a2313,a2309,a2061,a2316]
def a2318 := nextNode [1,2,3,8,11] #[a2316,a2314,a2310,a2062,a2316]
def a2319 := nextNode [0,1,2,3,8,11] #[a2318,a2317,a2315,a2311,a2063,a271]
def a2320 := nextNode [4,8,11] #[a2064,a2064,a2064]
def a2321 := nextNode [0,4,8,11] #[a2320,a2320,a2065,a2320]
def a2322 := nextNode [1,4,8,11] #[a2320,a2320,a2066,a2320]
def a2323 := nextNode [0,1,4,8,11] #[a2322,a2321,a2307,a2067,a2322]
def a2324 := nextNode [2,4,8,11] #[a2320,a2320,a2068,a2320]
def a2325 := nextNode [0,2,4,8,11] #[a2324,a2321,a2309,a2069,a2324]
def a2326 := nextNode [1,2,4,8,11] #[a2324,a2322,a2310,a2070,a2324]
def a2327 := nextNode [0,1,2,4,8,11] #[a2326,a2325,a2323,a2311,a2071,a279]
def a2328 := nextNode [3,4,8,11] #[a2320,a2320,a2072,a2320]
def a2329 := nextNode [0,3,4,8,11] #[a2328,a2321,a2313,a2073,a2328]
def a2330 := nextNode [1,3,4,8,11] #[a2328,a2322,a2314,a2074,a2328]
def a2331 := nextNode [0,1,3,4,8,11] #[a2330,a2329,a2323,a2315,a2075,a283]
def a2332 := nextNode [2,3,4,8,11] #[a2328,a2324,a2316,a2076,a2328]
def a2333 := nextNode [0,2,3,4,8,11] #[a2332,a2329,a2325,a2317,a2077,a285]
def a2336 := nextNode [5,8,11] #[a2080,a2080,a2080]
def a2337 := nextNode [0,5,8,11] #[a2336,a2336,a2081,a2336]
def a2338 := nextNode [1,5,8,11] #[a2336,a2336,a2082,a2336]
def a2339 := nextNode [0,1,5,8,11] #[a2338,a2337,a2338,a2083,a2338]
def a2340 := nextNode [2,5,8,11] #[a2336,a2336,a2084,a2336]
def a2341 := nextNode [0,2,5,8,11] #[a2340,a2337,a2340,a2085,a2340]
def a2342 := nextNode [1,2,5,8,11] #[a2340,a2338,a2340,a2086,a2340]
def a2343 := nextNode [0,1,2,5,8,11] #[a2342,a2341,a2339,a2311,a2087,a295]
def a2344 := nextNode [3,5,8,11] #[a2336,a2336,a2088,a2336]
def a2345 := nextNode [0,3,5,8,11] #[a2344,a2337,a2344,a2089,a2344]
def a2346 := nextNode [1,3,5,8,11] #[a2344,a2338,a2344,a2090,a2344]
def a2347 := nextNode [0,1,3,5,8,11] #[a2346,a2345,a2339,a2315,a2091,a299]
def a2348 := nextNode [2,3,5,8,11] #[a2344,a2340,a2344,a2092,a2344]
def a2349 := nextNode [0,2,3,5,8,11] #[a2348,a2345,a2341,a2317,a2093,a301]
def a2368 := nextNode [6,8,11] #[a2304,a2112,a2304]
def a2369 := nextNode [0,6,8,11] #[a2368,a2305,a2113,a2368]
def a2370 := nextNode [1,6,8,11] #[a2368,a2306,a2114,a2368]
def a2371 := nextNode [0,1,6,8,11] #[a2370,a2369,a2307,a2115,a2370]
def a2372 := nextNode [2,6,8,11] #[a2368,a2308,a2116,a2368]
def a2373 := nextNode [0,2,6,8,11] #[a2372,a2369,a2309,a2117,a2372]
def a2374 := nextNode [1,2,6,8,11] #[a2372,a2370,a2310,a2118,a2372]
def a2375 := nextNode [0,1,2,6,8,11] #[a2374,a2373,a2371,a2311,a2119,a327]
def a2376 := nextNode [3,6,8,11] #[a2368,a2312,a2120,a2368]
def a2377 := nextNode [0,3,6,8,11] #[a2376,a2369,a2313,a2121,a2376]
def a2378 := nextNode [1,3,6,8,11] #[a2376,a2370,a2314,a2122,a2376]
def a2379 := nextNode [0,1,3,6,8,11] #[a2378,a2377,a2371,a2315,a2123,a331]
def a2380 := nextNode [2,3,6,8,11] #[a2376,a2372,a2316,a2124,a2376]
def a2381 := nextNode [0,2,3,6,8,11] #[a2380,a2377,a2373,a2317,a2125,a333]
def a2382 := nextNode [1,2,3,6,8,11] #[a2380,a2378,a2374,a2318,a2126,a334]
set_option maxRecDepth 100000 in
def a2383 := sealNode (nextNode [0,1,2,3,6,8,11] #[a2382,a2381,a2379,a2375,a2319,a2127,a335]) [(1224,-42),(1360,84),(1404,37),(1560,-74),(1701,-12),(1764,-79),(1782,15),(1848,212),(1890,47),(1936,-112),(1960,-42),(1980,-96),(2025,6),(2100,52),(2200,28),(2250,-24)] (by decide +kernel)
def a2384 := nextNode [4,6,8,11] #[a2320,a2320,a2128,a2320]
def a2385 := nextNode [0,4,6,8,11] #[a2384,a2369,a2321,a2129,a2384]
def a2386 := nextNode [1,4,6,8,11] #[a2384,a2370,a2322,a2130,a2384]
def a2387 := nextNode [0,1,4,6,8,11] #[a2386,a2385,a2371,a2323,a2131,a339]
def a2388 := nextNode [2,4,6,8,11] #[a2384,a2372,a2324,a2132,a2384]
def a2389 := nextNode [0,2,4,6,8,11] #[a2388,a2385,a2373,a2325,a2133,a341]
def a2390 := nextNode [1,2,4,6,8,11] #[a2388,a2386,a2374,a2326,a2134,a342]
set_option maxRecDepth 100000 in
def a2391 := sealNode (nextNode [0,1,2,4,6,8,11] #[a2390,a2389,a2387,a2375,a2327,a2135,a343]) [(816,-42),(936,37),(1134,-6),(1176,-54),(1188,-9),(1215,6),(1232,84),(1260,71),(1320,-42),(1350,-31),(1400,-42),(1500,28)] (by decide +kernel)
def a2392 := nextNode [3,4,6,8,11] #[a2384,a2376,a2328,a2136,a2384]
def a2393 := nextNode [0,3,4,6,8,11] #[a2392,a2385,a2377,a2329,a2137,a345]
def a2394 := nextNode [1,3,4,6,8,11] #[a2392,a2386,a2378,a2330,a2138,a346]
set_option maxRecDepth 100000 in
def a2395 := sealNode (nextNode [0,1,3,4,6,8,11] #[a2394,a2393,a2387,a2379,a2331,a2139,a347]) [(544,-294),(624,259),(729,36),(756,234),(784,147),(792,-231),(810,-222),(840,-503),(880,238),(900,342),(1000,-70)] (by decide +kernel)
def a2396 := nextNode [2,3,4,6,8,11] #[a2392,a2388,a2380,a2332,a2140,a348]
set_option maxRecDepth 100000 in
def a2397 := sealNode (nextNode [0,2,3,4,6,8,11] #[a2396,a2393,a2389,a2381,a2333,a2141,a349]) [(486,-6),(504,-25),(528,28),(540,25),(600,-14)] (by decide +kernel)
def a2400 := nextNode [5,6,8,11] #[a2336,a2336,a2144,a2336]
def a2401 := nextNode [0,5,6,8,11] #[a2400,a2400,a2337,a2145,a2400]
def a2402 := nextNode [1,5,6,8,11] #[a2400,a2400,a2338,a2146,a2400]
def a2403 := nextNode [0,1,5,6,8,11] #[a2402,a2401,a2371,a2339,a2147,a355]
def a2404 := nextNode [2,5,6,8,11] #[a2400,a2400,a2340,a2148,a2400]
def a2405 := nextNode [0,2,5,6,8,11] #[a2404,a2401,a2373,a2341,a2149,a357]
def a2406 := nextNode [1,2,5,6,8,11] #[a2404,a2402,a2374,a2342,a2150,a358]
set_option maxRecDepth 100000 in
def a2407 := sealNode (nextNode [0,1,2,5,6,8,11] #[a2406,a2405,a2403,a2375,a2343,a2151,a359]) [(756,-1),(792,4),(810,-1),(840,-6),(900,4)] (by decide +kernel)
def a2408 := nextNode [3,5,6,8,11] #[a2400,a2400,a2344,a2152,a2400]
def a2409 := nextNode [0,3,5,6,8,11] #[a2408,a2401,a2377,a2345,a2153,a361]
def a2410 := nextNode [1,3,5,6,8,11] #[a2408,a2402,a2378,a2346,a2154,a362]
set_option maxRecDepth 100000 in
def a2411 := sealNode (nextNode [0,1,3,5,6,8,11] #[a2410,a2409,a2403,a2379,a2347,a2155,a363]) [(486,-6),(504,-28),(528,28),(540,24),(600,-10)] (by decide +kernel)
def a2412 := nextNode [2,3,5,6,8,11] #[a2408,a2404,a2380,a2348,a2156,a364]
set_option maxRecDepth 100000 in
def a2413 := sealNode (nextNode [0,2,3,5,6,8,11] #[a2412,a2409,a2405,a2381,a2349,a2157,a365]) [(324,1),(360,-2)] (by decide +kernel)
def a2432 := nextNode [7,8,11] #[a2304,a2176,a2304]
def a2433 := nextNode [0,7,8,11] #[a2432,a2305,a2177,a2432]
def a2434 := nextNode [1,7,8,11] #[a2432,a2306,a2178,a2432]
def a2435 := nextNode [0,1,7,8,11] #[a2434,a2433,a2307,a2179,a2434]
def a2436 := nextNode [2,7,8,11] #[a2432,a2308,a2180,a2432]
def a2437 := nextNode [0,2,7,8,11] #[a2436,a2433,a2309,a2181,a2436]
def a2438 := nextNode [1,2,7,8,11] #[a2436,a2434,a2310,a2182,a2436]
def a2439 := nextNode [0,1,2,7,8,11] #[a2438,a2437,a2435,a2311,a2183,a391]
def a2440 := nextNode [3,7,8,11] #[a2432,a2312,a2184,a2432]
def a2441 := nextNode [0,3,7,8,11] #[a2440,a2433,a2313,a2185,a2440]
def a2442 := nextNode [1,3,7,8,11] #[a2440,a2434,a2314,a2186,a2440]
def a2443 := nextNode [0,1,3,7,8,11] #[a2442,a2441,a2435,a2315,a2187,a395]
def a2444 := nextNode [2,3,7,8,11] #[a2440,a2436,a2316,a2188,a2440]
def a2445 := nextNode [0,2,3,7,8,11] #[a2444,a2441,a2437,a2317,a2189,a397]
def a2446 := nextNode [1,2,3,7,8,11] #[a2444,a2442,a2438,a2318,a2190,a398]
def a2448 := nextNode [4,7,8,11] #[a2320,a2320,a2192,a2320]
def a2449 := nextNode [0,4,7,8,11] #[a2448,a2433,a2321,a2193,a2448]
def a2450 := nextNode [1,4,7,8,11] #[a2448,a2434,a2322,a2194,a2448]
def a2451 := nextNode [0,1,4,7,8,11] #[a2450,a2449,a2435,a2323,a2195,a403]
def a2452 := nextNode [2,4,7,8,11] #[a2448,a2436,a2324,a2196,a2448]
def a2453 := nextNode [0,2,4,7,8,11] #[a2452,a2449,a2437,a2325,a2197,a405]
def a2454 := nextNode [1,2,4,7,8,11] #[a2452,a2450,a2438,a2326,a2198,a406]
def a2456 := nextNode [3,4,7,8,11] #[a2448,a2440,a2328,a2200,a2448]
def a2457 := nextNode [0,3,4,7,8,11] #[a2456,a2449,a2441,a2329,a2201,a409]
def a2458 := nextNode [1,3,4,7,8,11] #[a2456,a2450,a2442,a2330,a2202,a410]
def a2460 := nextNode [2,3,4,7,8,11] #[a2456,a2452,a2444,a2332,a2204,a412]
def a2464 := nextNode [5,7,8,11] #[a2336,a2336,a2208,a2336]
def a2465 := nextNode [0,5,7,8,11] #[a2464,a2464,a2337,a2209,a2464]
def a2466 := nextNode [1,5,7,8,11] #[a2464,a2464,a2338,a2210,a2464]
def a2467 := nextNode [0,1,5,7,8,11] #[a2466,a2465,a2435,a2339,a2211,a419]
def a2468 := nextNode [2,5,7,8,11] #[a2464,a2464,a2340,a2212,a2464]
def a2469 := nextNode [0,2,5,7,8,11] #[a2468,a2465,a2437,a2341,a2213,a421]
def a2470 := nextNode [1,2,5,7,8,11] #[a2468,a2466,a2438,a2342,a2214,a422]
def a2472 := nextNode [3,5,7,8,11] #[a2464,a2464,a2344,a2216,a2464]
def a2473 := nextNode [0,3,5,7,8,11] #[a2472,a2465,a2441,a2345,a2217,a425]
def a2474 := nextNode [1,3,5,7,8,11] #[a2472,a2466,a2442,a2346,a2218,a426]
def a2476 := nextNode [2,3,5,7,8,11] #[a2472,a2468,a2444,a2348,a2220,a428]
def a2496 := nextNode [6,7,8,11] #[a2432,a2368,a2240,a2432]
def a2497 := nextNode [0,6,7,8,11] #[a2496,a2433,a2369,a2241,a2496]
def a2498 := nextNode [1,6,7,8,11] #[a2496,a2434,a2370,a2242,a2496]
def a2499 := nextNode [0,1,6,7,8,11] #[a2498,a2497,a2435,a2371,a2243,a451]
def a2500 := nextNode [2,6,7,8,11] #[a2496,a2436,a2372,a2244,a2496]
def a2501 := nextNode [0,2,6,7,8,11] #[a2500,a2497,a2437,a2373,a2245,a453]
def a2502 := nextNode [1,2,6,7,8,11] #[a2500,a2498,a2438,a2374,a2246,a454]
set_option maxRecDepth 100000 in
def a2503 := sealNode (nextNode [0,1,2,6,7,8,11] #[a2502,a2501,a2499,a2439,a2375,a2247,a455]) [(2856,-126),(3060,-42),(3276,76),(3400,168),(3432,140),(3510,2),(3640,-210),(3900,-8),(3969,-24),(4116,-162),(4312,252),(4356,-12),(4410,108),(4455,18),(4620,92),(4725,6),(4840,-224),(4950,-86),(5250,-24),(5500,56)] (by decide +kernel)
def a2504 := nextNode [3,6,7,8,11] #[a2496,a2440,a2376,a2248,a2496]
def a2505 := nextNode [0,3,6,7,8,11] #[a2504,a2497,a2441,a2377,a2249,a457]
def a2506 := nextNode [1,3,6,7,8,11] #[a2504,a2498,a2442,a2378,a2250,a458]
set_option maxRecDepth 100000 in
def a2507 := sealNode (nextNode [0,1,3,6,7,8,11] #[a2506,a2505,a2499,a2443,a2379,a2251,a459]) [(1836,-252),(1904,-882),(2040,798),(2106,12),(2184,-203),(2288,980),(2340,137),(2600,-350),(2646,60),(2673,108),(2744,441),(2772,831),(2835,-96),(2904,-756),(2940,-928),(2970,-585),(3080,-266),(3150,409),(3300,492),(3375,30),(3500,140),(3750,-120)] (by decide +kernel)
def a2508 := nextNode [2,3,6,7,8,11] #[a2504,a2500,a2444,a2380,a2252,a460]
set_option maxRecDepth 100000 in
def a2509 := sealNode (nextNode [0,2,3,6,7,8,11] #[a2508,a2505,a2501,a2445,a2381,a2253,a461]) [(1224,294),(1360,-588),(1404,-224),(1560,448),(1701,72),(1764,478),(1782,-108),(1848,-1400),(1890,-276),(1936,784),(1960,294),(1980,650),(2025,-36),(2100,-336),(2200,-196),(2250,144)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2510 := sealNode (nextNode [1,2,3,6,7,8,11] #[a2508,a2506,a2502,a2446,a2382,a2254,a462]) [(936,245),(1040,-490),(1134,-84),(1176,-525),(1188,-21),(1232,588),(1260,371),(1320,-154),(1350,42),(1400,196),(1500,-168)] (by decide +kernel)
def a2511 := nextNode [0,1,2,3,6,7,8,11] #[a2510,a2509,a2507,a2503,a2510,a2383,a2255,a463]
def a2512 := nextNode [4,6,7,8,11] #[a2496,a2448,a2384,a2256,a2496]
def a2513 := nextNode [0,4,6,7,8,11] #[a2512,a2497,a2449,a2385,a2257,a465]
def a2514 := nextNode [1,4,6,7,8,11] #[a2512,a2498,a2450,a2386,a2258,a466]
set_option maxRecDepth 100000 in
def a2515 := sealNode (nextNode [0,1,4,6,7,8,11] #[a2514,a2513,a2499,a2451,a2387,a2259,a467]) [(1224,-252),(1360,588),(1404,12),(1456,-735),(1560,147),(1701,-72),(1764,-450),(1782,-36),(1848,567),(1890,408),(1960,441),(1980,153),(2025,30),(2100,-310),(2200,-476),(2250,-155),(2500,140)] (by decide +kernel)
def a2516 := nextNode [2,4,6,7,8,11] #[a2512,a2500,a2452,a2388,a2260,a468]
set_option maxRecDepth 100000 in
def a2517 := sealNode (nextNode [0,2,4,6,7,8,11] #[a2516,a2513,a2501,a2453,a2389,a2261,a469]) [(816,294),(936,-224),(1134,48),(1176,378),(1188,60),(1215,-36),(1232,-588),(1260,-482),(1320,238),(1350,186),(1400,294),(1500,-168)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2518 := sealNode (nextNode [1,2,4,6,7,8,11] #[a2516,a2514,a2502,a2454,a2390,a2262,a470]) [(624,245),(756,42),(792,-21),(810,42),(840,105),(880,-392),(900,-217),(1000,196)] (by decide +kernel)
def a2519 := nextNode [0,1,2,4,6,7,8,11] #[a2518,a2517,a2515,a2503,a2518,a2391,a2263,a471]
def a2520 := nextNode [3,4,6,7,8,11] #[a2512,a2504,a2456,a2392,a2264,a472]
set_option maxRecDepth 100000 in
def a2521 := sealNode (nextNode [0,3,4,6,7,8,11] #[a2520,a2513,a2505,a2457,a2393,a2265,a473]) [(544,2058),(624,-1568),(729,-216),(756,-1446),(784,-1029),(792,1428),(810,1362),(840,3276),(880,-1666),(900,-2177),(1000,490)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2522 := sealNode (nextNode [1,3,4,6,7,8,11] #[a2520,a2514,a2506,a2458,a2394,a2266,a474]) [(416,1715),(486,252),(504,1344),(528,-1323),(540,-1344),(560,-1715),(600,1519)] (by decide +kernel)
def a2523 := nextNode [0,1,3,4,6,7,8,11] #[a2522,a2521,a2515,a2507,a2522,a2395,a2267,a475]
set_option maxRecDepth 100000 in
def a2524 := sealNode (nextNode [2,3,4,6,7,8,11] #[a2520,a2516,a2508,a2460,a2396,a2268,a476]) [(324,-294),(336,-1225),(352,1372),(360,1225),(400,-686)] (by decide +kernel)
def a2525 := nextNode [0,2,3,4,6,7,8,11] #[a2524,a2521,a2517,a2509,a2524,a2397,a2269,a477]
def a2527 := nextNode [0,1,2,3,4,6,7,8,11] #[a2525,a2525,a2523,a2519,a2511,a2525,a2525,a2271,a479]
def a2528 := nextNode [5,6,7,8,11] #[a2464,a2464,a2400,a2272,a2464]
def a2529 := nextNode [0,5,6,7,8,11] #[a2528,a2497,a2465,a2401,a2273,a481]
def a2530 := nextNode [1,5,6,7,8,11] #[a2528,a2498,a2466,a2402,a2274,a482]
set_option maxRecDepth 100000 in
def a2531 := sealNode (nextNode [0,1,5,6,7,8,11] #[a2530,a2529,a2499,a2467,a2403,a2275,a483]) [(1134,12),(1176,63),(1188,24),(1260,-58),(1320,-56),(1350,-5),(1500,20)] (by decide +kernel)
def a2532 := nextNode [2,5,6,7,8,11] #[a2528,a2500,a2468,a2404,a2276,a484]
set_option maxRecDepth 100000 in
def a2533 := sealNode (nextNode [0,2,5,6,7,8,11] #[a2532,a2529,a2501,a2469,a2405,a2277,a485]) [(756,4),(792,-28),(810,6),(840,42),(900,-24)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2534 := sealNode (nextNode [1,2,5,6,7,8,11] #[a2532,a2530,a2502,a2470,a2406,a2278,a486]) [(504,-21),(540,-7),(600,28)] (by decide +kernel)
def a2535 := nextNode [0,1,2,5,6,7,8,11] #[a2534,a2533,a2531,a2503,a2534,a2407,a2279,a487]
def a2536 := nextNode [3,5,6,7,8,11] #[a2528,a2504,a2472,a2408,a2280,a488]
set_option maxRecDepth 100000 in
def a2537 := sealNode (nextNode [0,3,5,6,7,8,11] #[a2536,a2529,a2505,a2473,a2409,a2281,a489]) [(486,36),(504,175),(528,-196),(540,-149),(600,70)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2538 := sealNode (nextNode [1,3,5,6,7,8,11] #[a2536,a2530,a2506,a2474,a2410,a2282,a490]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
def a2539 := nextNode [0,1,3,5,6,7,8,11] #[a2538,a2537,a2531,a2507,a2538,a2411,a2283,a491]
set_option maxRecDepth 100000 in
def a2540 := sealNode (nextNode [2,3,5,6,7,8,11] #[a2536,a2532,a2508,a2476,a2412,a2284,a492]) [(216,49),(240,-98)] (by decide +kernel)
def a2541 := nextNode [0,2,3,5,6,7,8,11] #[a2540,a2537,a2533,a2509,a2540,a2413,a2285,a493]
def a2543 := nextNode [0,1,2,3,5,6,7,8,11] #[a2541,a2541,a2539,a2535,a2511,a2541,a2541,a2287,a495]
def a2560 := nextNode (entry := sylEntry 7) (k := 1) [9,11] #[]
def a2561 := nextNode [0,9,11] #[a2560,a2560,a2560]
def a2562 := nextNode [1,9,11] #[a2560,a2560,a2560]
def a2563 := nextNode [0,1,9,11] #[a2562,a2561,a2051,a2562]
def a2564 := nextNode [2,9,11] #[a2560,a2560,a2560]
def a2565 := nextNode [0,2,9,11] #[a2564,a2561,a2053,a2564]
def a2566 := nextNode [1,2,9,11] #[a2564,a2562,a2054,a2564]
def a2567 := nextNode [0,1,2,9,11] #[a2566,a2565,a2563,a2055,a2566]
def a2568 := nextNode (entry := sylEntry 7) (k := 2) [3,9,11] #[]
def a2569 := nextNode [0,3,9,11] #[a2568,a2561,a2057,a2568]
def a2570 := nextNode [1,3,9,11] #[a2568,a2562,a2058,a2568]
def a2571 := nextNode [0,1,3,9,11] #[a2570,a2569,a2563,a2059,a2570]
def a2572 := nextNode [2,3,9,11] #[a2568,a2564,a2060,a2568]
def a2573 := nextNode [0,2,3,9,11] #[a2572,a2569,a2565,a2061,a2572]
def a2574 := nextNode [1,2,3,9,11] #[a2572,a2570,a2566,a2062,a2572]
def a2575 := nextNode [0,1,2,3,9,11] #[a2574,a2573,a2571,a2567,a2063,a527]
def a2576 := nextNode (entry := sylEntry 7) (k := 2) [4,9,11] #[]
def a2577 := nextNode [0,4,9,11] #[a2576,a2576,a2065,a2576]
def a2578 := nextNode [1,4,9,11] #[a2576,a2576,a2066,a2576]
def a2579 := nextNode [0,1,4,9,11] #[a2578,a2577,a2563,a2067,a2578]
def a2580 := nextNode [2,4,9,11] #[a2576,a2576,a2068,a2576]
def a2581 := nextNode [0,2,4,9,11] #[a2580,a2577,a2565,a2069,a2580]
def a2582 := nextNode [1,2,4,9,11] #[a2580,a2578,a2566,a2070,a2580]
def a2583 := nextNode [0,1,2,4,9,11] #[a2582,a2581,a2579,a2567,a2071,a535]
def a2584 := nextNode [3,4,9,11] #[a2576,a2576,a2072,a2576]
def a2585 := nextNode [0,3,4,9,11] #[a2584,a2577,a2569,a2073,a2584]
def a2586 := nextNode [1,3,4,9,11] #[a2584,a2578,a2570,a2074,a2584]
def a2587 := nextNode [0,1,3,4,9,11] #[a2586,a2585,a2579,a2571,a2075,a539]
def a2592 := nextNode (entry := sylEntry 7) (k := 2) [5,9,11] #[]
def a2593 := nextNode [0,5,9,11] #[a2592,a2592,a2081,a2592]
def a2594 := nextNode [1,5,9,11] #[a2592,a2592,a2082,a2592]
def a2595 := nextNode [0,1,5,9,11] #[a2594,a2593,a2594,a2083,a2594]
def a2596 := nextNode [2,5,9,11] #[a2592,a2592,a2084,a2592]
def a2597 := nextNode [0,2,5,9,11] #[a2596,a2593,a2596,a2085,a2596]
def a2598 := nextNode [1,2,5,9,11] #[a2596,a2594,a2596,a2086,a2596]
def a2599 := nextNode [0,1,2,5,9,11] #[a2598,a2597,a2595,a2567,a2087,a551]
def a2600 := nextNode [3,5,9,11] #[a2592,a2592,a2088,a2592]
def a2601 := nextNode [0,3,5,9,11] #[a2600,a2593,a2600,a2089,a2600]
def a2602 := nextNode [1,3,5,9,11] #[a2600,a2594,a2600,a2090,a2600]
def a2603 := nextNode [0,1,3,5,9,11] #[a2602,a2601,a2595,a2571,a2091,a555]
def a2624 := nextNode [6,9,11] #[a2560,a2560,a2560]
def a2625 := nextNode [0,6,9,11] #[a2624,a2561,a2113,a2624]
def a2626 := nextNode [1,6,9,11] #[a2624,a2562,a2114,a2624]
def a2627 := nextNode [0,1,6,9,11] #[a2626,a2625,a2563,a2115,a2626]
def a2628 := nextNode [2,6,9,11] #[a2624,a2564,a2116,a2624]
def a2629 := nextNode [0,2,6,9,11] #[a2628,a2625,a2565,a2117,a2628]
def a2630 := nextNode [1,2,6,9,11] #[a2628,a2626,a2566,a2118,a2628]
def a2631 := nextNode [0,1,2,6,9,11] #[a2630,a2629,a2627,a2567,a2119,a583]
def a2632 := nextNode [3,6,9,11] #[a2624,a2568,a2120,a2624]
def a2633 := nextNode [0,3,6,9,11] #[a2632,a2625,a2569,a2121,a2632]
def a2634 := nextNode [1,3,6,9,11] #[a2632,a2626,a2570,a2122,a2632]
def a2635 := nextNode [0,1,3,6,9,11] #[a2634,a2633,a2627,a2571,a2123,a587]
def a2636 := nextNode [2,3,6,9,11] #[a2632,a2628,a2572,a2124,a2632]
def a2637 := nextNode [0,2,3,6,9,11] #[a2636,a2633,a2629,a2573,a2125,a589]
def a2638 := nextNode [1,2,3,6,9,11] #[a2636,a2634,a2630,a2574,a2126,a590]
set_option maxRecDepth 100000 in
def a2639 := sealNode (nextNode [0,1,2,3,6,9,11] #[a2638,a2637,a2635,a2631,a2575,a2127,a591]) [(816,42),(936,-37),(1134,8),(1176,63),(1188,13),(1215,-6),(1232,-84),(1260,-81),(1320,34),(1350,30),(1400,42),(1500,-24)] (by decide +kernel)
def a2640 := nextNode [4,6,9,11] #[a2576,a2576,a2128,a2576]
def a2641 := nextNode [0,4,6,9,11] #[a2640,a2625,a2577,a2129,a2640]
def a2642 := nextNode [1,4,6,9,11] #[a2640,a2626,a2578,a2130,a2640]
def a2643 := nextNode [0,1,4,6,9,11] #[a2642,a2641,a2627,a2579,a2131,a595]
def a2644 := nextNode [2,4,6,9,11] #[a2640,a2628,a2580,a2132,a2640]
def a2645 := nextNode [0,2,4,6,9,11] #[a2644,a2641,a2629,a2581,a2133,a597]
def a2646 := nextNode [1,2,4,6,9,11] #[a2644,a2642,a2630,a2582,a2134,a598]
set_option maxRecDepth 100000 in
def a2647 := sealNode (nextNode [0,1,2,4,6,9,11] #[a2646,a2645,a2643,a2631,a2583,a2135,a599]) [(544,294),(624,-259),(729,-36),(756,-220),(784,-84),(792,259),(810,222),(840,433),(880,-294),(900,-349),(1000,98)] (by decide +kernel)
def a2648 := nextNode [3,4,6,9,11] #[a2640,a2632,a2584,a2136,a2640]
def a2649 := nextNode [0,3,4,6,9,11] #[a2648,a2641,a2633,a2585,a2137,a601]
def a2650 := nextNode [1,3,4,6,9,11] #[a2648,a2642,a2634,a2586,a2138,a602]
set_option maxRecDepth 100000 in
def a2651 := sealNode (nextNode [0,1,3,4,6,9,11] #[a2650,a2649,a2643,a2635,a2587,a2139,a603]) [(486,6),(504,21),(540,-31),(560,-42),(600,38)] (by decide +kernel)
def a2656 := nextNode [5,6,9,11] #[a2592,a2592,a2144,a2592]
def a2657 := nextNode [0,5,6,9,11] #[a2656,a2656,a2593,a2145,a2656]
def a2658 := nextNode [1,5,6,9,11] #[a2656,a2656,a2594,a2146,a2656]
def a2659 := nextNode [0,1,5,6,9,11] #[a2658,a2657,a2627,a2595,a2147,a611]
def a2660 := nextNode [2,5,6,9,11] #[a2656,a2656,a2596,a2148,a2656]
def a2661 := nextNode [0,2,5,6,9,11] #[a2660,a2657,a2629,a2597,a2149,a613]
def a2662 := nextNode [1,2,5,6,9,11] #[a2660,a2658,a2630,a2598,a2150,a614]
set_option maxRecDepth 100000 in
def a2663 := sealNode (nextNode [0,1,2,5,6,9,11] #[a2662,a2661,a2659,a2631,a2599,a2151,a615]) [(486,6),(504,25),(528,-28),(540,-25),(600,14)] (by decide +kernel)
def a2664 := nextNode [3,5,6,9,11] #[a2656,a2656,a2600,a2152,a2656]
def a2665 := nextNode [0,3,5,6,9,11] #[a2664,a2657,a2633,a2601,a2153,a617]
def a2666 := nextNode [1,3,5,6,9,11] #[a2664,a2658,a2634,a2602,a2154,a618]
set_option maxRecDepth 100000 in
def a2667 := sealNode (nextNode [0,1,3,5,6,9,11] #[a2666,a2665,a2659,a2635,a2603,a2155,a619]) [(324,-1),(360,2)] (by decide +kernel)
def a2688 := nextNode [7,9,11] #[a2560,a2560,a2560]
def a2689 := nextNode [0,7,9,11] #[a2688,a2561,a2177,a2688]
def a2690 := nextNode [1,7,9,11] #[a2688,a2562,a2178,a2688]
def a2691 := nextNode [0,1,7,9,11] #[a2690,a2689,a2563,a2179,a2690]
def a2692 := nextNode [2,7,9,11] #[a2688,a2564,a2180,a2688]
def a2693 := nextNode [0,2,7,9,11] #[a2692,a2689,a2565,a2181,a2692]
def a2694 := nextNode [1,2,7,9,11] #[a2692,a2690,a2566,a2182,a2692]
def a2695 := nextNode [0,1,2,7,9,11] #[a2694,a2693,a2691,a2567,a2183,a647]
def a2696 := nextNode [3,7,9,11] #[a2688,a2568,a2184,a2688]
def a2697 := nextNode [0,3,7,9,11] #[a2696,a2689,a2569,a2185,a2696]
def a2698 := nextNode [1,3,7,9,11] #[a2696,a2690,a2570,a2186,a2696]
def a2699 := nextNode [0,1,3,7,9,11] #[a2698,a2697,a2691,a2571,a2187,a651]
def a2700 := nextNode [2,3,7,9,11] #[a2696,a2692,a2572,a2188,a2696]
def a2701 := nextNode [0,2,3,7,9,11] #[a2700,a2697,a2693,a2573,a2189,a653]
def a2702 := nextNode [1,2,3,7,9,11] #[a2700,a2698,a2694,a2574,a2190,a654]
def a2704 := nextNode [4,7,9,11] #[a2576,a2576,a2192,a2576]
def a2705 := nextNode [0,4,7,9,11] #[a2704,a2689,a2577,a2193,a2704]
def a2706 := nextNode [1,4,7,9,11] #[a2704,a2690,a2578,a2194,a2704]
def a2707 := nextNode [0,1,4,7,9,11] #[a2706,a2705,a2691,a2579,a2195,a659]
def a2708 := nextNode [2,4,7,9,11] #[a2704,a2692,a2580,a2196,a2704]
def a2709 := nextNode [0,2,4,7,9,11] #[a2708,a2705,a2693,a2581,a2197,a661]
def a2710 := nextNode [1,2,4,7,9,11] #[a2708,a2706,a2694,a2582,a2198,a662]
def a2712 := nextNode [3,4,7,9,11] #[a2704,a2696,a2584,a2200,a2704]
def a2713 := nextNode [0,3,4,7,9,11] #[a2712,a2705,a2697,a2585,a2201,a665]
def a2714 := nextNode [1,3,4,7,9,11] #[a2712,a2706,a2698,a2586,a2202,a666]
def a2720 := nextNode [5,7,9,11] #[a2592,a2592,a2208,a2592]
def a2721 := nextNode [0,5,7,9,11] #[a2720,a2720,a2593,a2209,a2720]
def a2722 := nextNode [1,5,7,9,11] #[a2720,a2720,a2594,a2210,a2720]
def a2723 := nextNode [0,1,5,7,9,11] #[a2722,a2721,a2691,a2595,a2211,a675]
def a2724 := nextNode [2,5,7,9,11] #[a2720,a2720,a2596,a2212,a2720]
def a2725 := nextNode [0,2,5,7,9,11] #[a2724,a2721,a2693,a2597,a2213,a677]
def a2726 := nextNode [1,2,5,7,9,11] #[a2724,a2722,a2694,a2598,a2214,a678]
def a2728 := nextNode [3,5,7,9,11] #[a2720,a2720,a2600,a2216,a2720]
def a2729 := nextNode [0,3,5,7,9,11] #[a2728,a2721,a2697,a2601,a2217,a681]
def a2730 := nextNode [1,3,5,7,9,11] #[a2728,a2722,a2698,a2602,a2218,a682]
def a2752 := nextNode [6,7,9,11] #[a2688,a2624,a2240,a2688]
def a2753 := nextNode [0,6,7,9,11] #[a2752,a2689,a2625,a2241,a2752]
def a2754 := nextNode [1,6,7,9,11] #[a2752,a2690,a2626,a2242,a2752]
def a2755 := nextNode [0,1,6,7,9,11] #[a2754,a2753,a2691,a2627,a2243,a707]
def a2756 := nextNode [2,6,7,9,11] #[a2752,a2692,a2628,a2244,a2752]
def a2757 := nextNode [0,2,6,7,9,11] #[a2756,a2753,a2693,a2629,a2245,a709]
def a2758 := nextNode [1,2,6,7,9,11] #[a2756,a2754,a2694,a2630,a2246,a710]
set_option maxRecDepth 100000 in
def a2759 := sealNode (nextNode [0,1,2,6,7,9,11] #[a2758,a2757,a2755,a2695,a2631,a2247,a711]) [(1836,252),(1904,882),(2040,-798),(2106,-12),(2184,98),(2288,-980),(2340,-172),(2600,490),(2646,-32),(2673,-108),(2744,-252),(2772,-782),(2835,96),(2904,868),(2940,802),(2970,564),(3080,-70),(3150,-416),(3300,-408),(3375,-30),(3500,-112),(3750,120)] (by decide +kernel)
def a2760 := nextNode [3,6,7,9,11] #[a2752,a2696,a2632,a2248,a2752]
def a2761 := nextNode [0,3,6,7,9,11] #[a2760,a2753,a2697,a2633,a2249,a713]
def a2762 := nextNode [1,3,6,7,9,11] #[a2760,a2754,a2698,a2634,a2250,a714]
set_option maxRecDepth 100000 in
def a2763 := sealNode (nextNode [0,1,3,6,7,9,11] #[a2762,a2761,a2755,a2699,a2635,a2251,a715]) [(1224,-42),(1404,2),(1560,70),(1782,18),(1848,84),(1890,-20),(1960,-126),(1980,-96),(2025,6),(2100,128),(2250,-24)] (by decide +kernel)
def a2764 := nextNode [2,3,6,7,9,11] #[a2760,a2756,a2700,a2636,a2252,a716]
set_option maxRecDepth 100000 in
def a2765 := sealNode (nextNode [0,2,3,6,7,9,11] #[a2764,a2761,a2757,a2701,a2637,a2253,a717]) [(816,-294),(936,224),(1134,-48),(1176,-378),(1188,-60),(1215,36),(1232,588),(1260,482),(1320,-238),(1350,-186),(1400,-294),(1500,168)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2766 := sealNode (nextNode [1,2,3,6,7,9,11] #[a2764,a2762,a2758,a2702,a2638,a2254,a718]) [(624,-245),(756,56),(784,441),(792,217),(810,-42),(840,-595),(900,168)] (by decide +kernel)
def a2767 := nextNode [0,1,2,3,6,7,9,11] #[a2766,a2765,a2763,a2759,a2766,a2639,a2255,a719]
def a2768 := nextNode [4,6,7,9,11] #[a2752,a2704,a2640,a2256,a2752]
def a2769 := nextNode [0,4,6,7,9,11] #[a2768,a2753,a2705,a2641,a2257,a721]
def a2770 := nextNode [1,4,6,7,9,11] #[a2768,a2754,a2706,a2642,a2258,a722]
set_option maxRecDepth 100000 in
def a2771 := sealNode (nextNode [0,1,4,6,7,9,11] #[a2770,a2769,a2755,a2707,a2643,a2259,a723]) [(816,-294),(936,14),(1040,490),(1134,24),(1176,84),(1188,-42),(1215,36),(1260,162),(1320,-140),(1350,-216),(1400,-406),(1500,288)] (by decide +kernel)
def a2772 := nextNode [2,4,6,7,9,11] #[a2768,a2756,a2708,a2644,a2260,a724]
set_option maxRecDepth 100000 in
def a2773 := sealNode (nextNode [0,2,4,6,7,9,11] #[a2772,a2769,a2757,a2709,a2645,a2261,a725]) [(544,-2058),(624,1568),(729,216),(756,1344),(784,588),(792,-1596),(810,-1368),(840,-2828),(880,2058),(900,2250),(1000,-686)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2774 := sealNode (nextNode [1,2,4,6,7,9,11] #[a2772,a2770,a2758,a2710,a2646,a2262,a726]) [(416,-1715),(486,-252),(504,-1372),(528,1519),(540,1302),(560,1421),(600,-1351)] (by decide +kernel)
def a2775 := nextNode [0,1,2,4,6,7,9,11] #[a2774,a2773,a2771,a2759,a2774,a2647,a2263,a727]
def a2776 := nextNode [3,4,6,7,9,11] #[a2768,a2760,a2712,a2648,a2264,a728]
set_option maxRecDepth 100000 in
def a2777 := sealNode (nextNode [0,3,4,6,7,9,11] #[a2776,a2769,a2761,a2713,a2649,a2265,a729]) [(486,-36),(504,-126),(540,198),(560,294),(600,-266)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2778 := sealNode (nextNode [1,3,4,6,7,9,11] #[a2776,a2770,a2762,a2714,a2650,a2266,a730]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
def a2779 := nextNode [0,1,3,4,6,7,9,11] #[a2778,a2777,a2771,a2763,a2778,a2651,a2267,a731]
def a2784 := nextNode [5,6,7,9,11] #[a2720,a2720,a2656,a2272,a2720]
def a2785 := nextNode [0,5,6,7,9,11] #[a2784,a2753,a2721,a2657,a2273,a737]
def a2786 := nextNode [1,5,6,7,9,11] #[a2784,a2754,a2722,a2658,a2274,a738]
set_option maxRecDepth 100000 in
def a2787 := sealNode (nextNode [0,1,5,6,7,9,11] #[a2786,a2785,a2755,a2723,a2659,a2275,a739]) [(756,-4),(792,28),(810,-6),(840,-42),(900,24)] (by decide +kernel)
def a2788 := nextNode [2,5,6,7,9,11] #[a2784,a2756,a2724,a2660,a2276,a740]
set_option maxRecDepth 100000 in
def a2789 := sealNode (nextNode [0,2,5,6,7,9,11] #[a2788,a2785,a2757,a2725,a2661,a2277,a741]) [(486,-36),(504,-154),(528,196),(540,156),(600,-98)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2790 := sealNode (nextNode [1,2,5,6,7,9,11] #[a2788,a2786,a2758,a2726,a2662,a2278,a742]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
def a2791 := nextNode [0,1,2,5,6,7,9,11] #[a2790,a2789,a2787,a2759,a2790,a2663,a2279,a743]
def a2792 := nextNode [3,5,6,7,9,11] #[a2784,a2760,a2728,a2664,a2280,a744]
set_option maxRecDepth 100000 in
def a2793 := sealNode (nextNode [0,3,5,6,7,9,11] #[a2792,a2785,a2761,a2729,a2665,a2281,a745]) [(324,6),(360,-14)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a2794 := sealNode (nextNode [1,3,5,6,7,9,11] #[a2792,a2786,a2762,a2730,a2666,a2282,a746]) [(216,-7)] (by decide +kernel)
def a2795 := nextNode [0,1,3,5,6,7,9,11] #[a2794,a2793,a2787,a2763,a2794,a2667,a2283,a747]
def a2816 := nextNode [8,9,11] #[a2560,a2560,a2560]
def a2817 := nextNode [0,8,9,11] #[a2816,a2561,a2305,a2816]
def a2818 := nextNode [1,8,9,11] #[a2816,a2562,a2306,a2816]
def a2819 := nextNode [0,1,8,9,11] #[a2818,a2817,a2563,a2307,a2818]
def a2820 := nextNode [2,8,9,11] #[a2816,a2564,a2308,a2816]
def a2821 := nextNode [0,2,8,9,11] #[a2820,a2817,a2565,a2309,a2820]
def a2822 := nextNode [1,2,8,9,11] #[a2820,a2818,a2566,a2310,a2820]
def a2823 := nextNode [0,1,2,8,9,11] #[a2822,a2821,a2819,a2567,a2311,a775]
def a2824 := nextNode [3,8,9,11] #[a2816,a2568,a2312,a2816]
def a2825 := nextNode [0,3,8,9,11] #[a2824,a2817,a2569,a2313,a2824]
def a2826 := nextNode [1,3,8,9,11] #[a2824,a2818,a2570,a2314,a2824]
def a2827 := nextNode [0,1,3,8,9,11] #[a2826,a2825,a2819,a2571,a2315,a779]
def a2828 := nextNode [2,3,8,9,11] #[a2824,a2820,a2572,a2316,a2824]
def a2829 := nextNode [0,2,3,8,9,11] #[a2828,a2825,a2821,a2573,a2317,a781]
def a2832 := nextNode [4,8,9,11] #[a2576,a2576,a2320,a2576]
def a2833 := nextNode [0,4,8,9,11] #[a2832,a2817,a2577,a2321,a2832]
def a2834 := nextNode [1,4,8,9,11] #[a2832,a2818,a2578,a2322,a2832]
def a2835 := nextNode [0,1,4,8,9,11] #[a2834,a2833,a2819,a2579,a2323,a787]
def a2836 := nextNode [2,4,8,9,11] #[a2832,a2820,a2580,a2324,a2832]
def a2837 := nextNode [0,2,4,8,9,11] #[a2836,a2833,a2821,a2581,a2325,a789]
def a2840 := nextNode [3,4,8,9,11] #[a2832,a2824,a2584,a2328,a2832]
def a2841 := nextNode [0,3,4,8,9,11] #[a2840,a2833,a2825,a2585,a2329,a793]
def a2848 := nextNode [5,8,9,11] #[a2592,a2592,a2336,a2592]
def a2849 := nextNode [0,5,8,9,11] #[a2848,a2848,a2593,a2337,a2848]
def a2850 := nextNode [1,5,8,9,11] #[a2848,a2848,a2594,a2338,a2848]
def a2851 := nextNode [0,1,5,8,9,11] #[a2850,a2849,a2819,a2595,a2339,a803]
def a2852 := nextNode [2,5,8,9,11] #[a2848,a2848,a2596,a2340,a2848]
def a2853 := nextNode [0,2,5,8,9,11] #[a2852,a2849,a2821,a2597,a2341,a805]
def a2856 := nextNode [3,5,8,9,11] #[a2848,a2848,a2600,a2344,a2848]
def a2857 := nextNode [0,3,5,8,9,11] #[a2856,a2849,a2825,a2601,a2345,a809]
def a2880 := nextNode [6,8,9,11] #[a2816,a2624,a2368,a2816]
def a2881 := nextNode [0,6,8,9,11] #[a2880,a2817,a2625,a2369,a2880]
def a2882 := nextNode [1,6,8,9,11] #[a2880,a2818,a2626,a2370,a2880]
def a2883 := nextNode [0,1,6,8,9,11] #[a2882,a2881,a2819,a2627,a2371,a835]
def a2884 := nextNode [2,6,8,9,11] #[a2880,a2820,a2628,a2372,a2880]
def a2885 := nextNode [0,2,6,8,9,11] #[a2884,a2881,a2821,a2629,a2373,a837]
def a2886 := nextNode [1,2,6,8,9,11] #[a2884,a2882,a2822,a2630,a2374,a838]
set_option maxRecDepth 100000 in
def a2887 := sealNode (nextNode [0,1,2,6,8,9,11] #[a2886,a2885,a2883,a2823,a2631,a2375,a839]) [(1224,-252),(1360,588),(1404,222),(1560,-518),(1701,-72),(1764,-478),(1782,90),(1848,1316),(1890,296),(1936,-784),(1960,-168),(1980,-554),(2025,30),(2100,208),(2200,196),(2250,-120)] (by decide +kernel)
def a2888 := nextNode [3,6,8,9,11] #[a2880,a2824,a2632,a2376,a2880]
def a2889 := nextNode [0,3,6,8,9,11] #[a2888,a2881,a2825,a2633,a2377,a841]
def a2890 := nextNode [1,3,6,8,9,11] #[a2888,a2882,a2826,a2634,a2378,a842]
set_option maxRecDepth 100000 in
def a2891 := sealNode (nextNode [0,1,3,6,8,9,11] #[a2890,a2889,a2883,a2827,a2635,a2379,a843]) [(816,294),(936,-259),(1134,60),(1176,441),(1188,63),(1215,-36),(1232,-588),(1260,-533),(1320,294),(1350,174),(1400,210),(1500,-120)] (by decide +kernel)
def a2892 := nextNode [2,3,6,8,9,11] #[a2888,a2884,a2828,a2636,a2380,a844]
set_option maxRecDepth 100000 in
def a2893 := sealNode (nextNode [0,2,3,6,8,9,11] #[a2892,a2889,a2885,a2829,a2637,a2381,a845]) [(756,4),(792,-28),(810,6),(840,42),(900,-24)] (by decide +kernel)
def a2896 := nextNode [4,6,8,9,11] #[a2880,a2832,a2640,a2384,a2880]
def a2897 := nextNode [0,4,6,8,9,11] #[a2896,a2881,a2833,a2641,a2385,a849]
def a2898 := nextNode [1,4,6,8,9,11] #[a2896,a2882,a2834,a2642,a2386,a850]
set_option maxRecDepth 100000 in
def a2899 := sealNode (nextNode [0,1,4,6,8,9,11] #[a2898,a2897,a2883,a2835,a2643,a2387,a851]) [(544,2058),(624,-1813),(729,-216),(756,-1386),(784,-588),(792,1617),(810,1326),(840,2723),(880,-1666),(900,-2033),(1000,490)] (by decide +kernel)
def a2900 := nextNode [2,4,6,8,9,11] #[a2896,a2884,a2836,a2644,a2388,a852]
set_option maxRecDepth 100000 in
def a2901 := sealNode (nextNode [0,2,4,6,8,9,11] #[a2900,a2897,a2885,a2837,a2645,a2389,a853]) [(486,36),(504,154),(528,-196),(540,-156),(600,98)] (by decide +kernel)
def a2904 := nextNode [3,4,6,8,9,11] #[a2896,a2888,a2840,a2648,a2392,a856]
set_option maxRecDepth 100000 in
def a2905 := sealNode (nextNode [0,3,4,6,8,9,11] #[a2904,a2897,a2889,a2841,a2649,a2393,a857]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
def a2912 := nextNode [5,6,8,9,11] #[a2848,a2848,a2656,a2400,a2848]
def a2913 := nextNode [0,5,6,8,9,11] #[a2912,a2881,a2849,a2657,a2401,a865]
def a2914 := nextNode [1,5,6,8,9,11] #[a2912,a2882,a2850,a2658,a2402,a866]
set_option maxRecDepth 100000 in
def a2915 := sealNode (nextNode [0,1,5,6,8,9,11] #[a2914,a2913,a2883,a2851,a2659,a2403,a867]) [(486,36),(504,175),(528,-196),(540,-149),(600,70)] (by decide +kernel)
def a2916 := nextNode [2,5,6,8,9,11] #[a2912,a2884,a2852,a2660,a2404,a868]
set_option maxRecDepth 100000 in
def a2917 := sealNode (nextNode [0,2,5,6,8,9,11] #[a2916,a2913,a2885,a2853,a2661,a2405,a869]) [(324,-6),(360,14)] (by decide +kernel)
def a2920 := nextNode [3,5,6,8,9,11] #[a2912,a2888,a2856,a2664,a2408,a872]
set_option maxRecDepth 100000 in
def a2921 := sealNode (nextNode [0,3,5,6,8,9,11] #[a2920,a2913,a2889,a2857,a2665,a2409,a873]) [(216,7)] (by decide +kernel)
def a2944 := nextNode [7,8,9,11] #[a2816,a2688,a2432,a2816]
def a2945 := nextNode [0,7,8,9,11] #[a2944,a2817,a2689,a2433,a2944]
def a2946 := nextNode [1,7,8,9,11] #[a2944,a2818,a2690,a2434,a2944]
def a2947 := nextNode [0,1,7,8,9,11] #[a2946,a2945,a2819,a2691,a2435,a899]
def a2948 := nextNode [2,7,8,9,11] #[a2944,a2820,a2692,a2436,a2944]
def a2949 := nextNode [0,2,7,8,9,11] #[a2948,a2945,a2821,a2693,a2437,a901]
def a2950 := nextNode [1,2,7,8,9,11] #[a2948,a2946,a2822,a2694,a2438,a902]
def a2952 := nextNode [3,7,8,9,11] #[a2944,a2824,a2696,a2440,a2944]
def a2953 := nextNode [0,3,7,8,9,11] #[a2952,a2945,a2825,a2697,a2441,a905]
def a2954 := nextNode [1,3,7,8,9,11] #[a2952,a2946,a2826,a2698,a2442,a906]
def a2956 := nextNode [2,3,7,8,9,11] #[a2952,a2948,a2828,a2700,a2444,a908]
def a2960 := nextNode [4,7,8,9,11] #[a2944,a2832,a2704,a2448,a2944]
def a2961 := nextNode [0,4,7,8,9,11] #[a2960,a2945,a2833,a2705,a2449,a913]
def a2962 := nextNode [1,4,7,8,9,11] #[a2960,a2946,a2834,a2706,a2450,a914]
def a2964 := nextNode [2,4,7,8,9,11] #[a2960,a2948,a2836,a2708,a2452,a916]
def a2968 := nextNode [3,4,7,8,9,11] #[a2960,a2952,a2840,a2712,a2456,a920]
def a2976 := nextNode [5,7,8,9,11] #[a2848,a2848,a2720,a2464,a2848]
def a2977 := nextNode [0,5,7,8,9,11] #[a2976,a2945,a2849,a2721,a2465,a929]
def a2978 := nextNode [1,5,7,8,9,11] #[a2976,a2946,a2850,a2722,a2466,a930]
def a2980 := nextNode [2,5,7,8,9,11] #[a2976,a2948,a2852,a2724,a2468,a932]
def a2984 := nextNode [3,5,7,8,9,11] #[a2976,a2952,a2856,a2728,a2472,a936]
def a3008 := nextNode [6,7,8,9,11] #[a2944,a2880,a2752,a2496,a2944]
def a3009 := nextNode [0,6,7,8,9,11] #[a3008,a2945,a2881,a2753,a2497,a961]
def a3010 := nextNode [1,6,7,8,9,11] #[a3008,a2946,a2882,a2754,a2498,a962]
set_option maxRecDepth 100000 in
def a3011 := sealNode (nextNode [0,1,6,7,8,9,11] #[a3010,a3009,a2947,a2883,a2755,a2499,a963]) [(1836,1512),(1904,6174),(2040,-4998),(2106,-72),(2184,686),(2288,-6860),(2340,-812),(2600,2450),(2646,-240),(2673,-648),(2744,-1764),(2772,-4746),(2835,504),(2904,5292),(2940,4522),(2970,3456),(3080,686),(3150,-2176),(3300,-2856),(3375,-150),(3500,-560),(3750,600)] (by decide +kernel)
def a3012 := nextNode [2,6,7,8,9,11] #[a3008,a2948,a2884,a2756,a2500,a964]
set_option maxRecDepth 100000 in
def a3013 := sealNode (nextNode [0,2,6,7,8,9,11] #[a3012,a3009,a2949,a2885,a2757,a2501,a965]) [(1224,-1764),(1360,4116),(1404,1344),(1560,-3136),(1701,-432),(1764,-2884),(1782,648),(1848,8624),(1890,1752),(1936,-5488),(1960,-1176),(1980,-3780),(2025,180),(2100,1344),(2200,1372),(2250,-720)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3014 := sealNode (nextNode [1,2,6,7,8,9,11] #[a3012,a3010,a2950,a2886,a2758,a2502,a966]) [(936,-1470),(1040,3430),(1134,504),(1176,3234),(1188,126),(1232,-4116),(1260,-2240),(1320,686),(1350,-210),(1400,-784),(1500,840)] (by decide +kernel)
def a3015 := nextNode [0,1,2,6,7,8,9,11] #[a3014,a3013,a3011,a3014,a2887,a2759,a2503,a967]
def a3016 := nextNode [3,6,7,8,9,11] #[a3008,a2952,a2888,a2760,a2504,a968]
set_option maxRecDepth 100000 in
def a3017 := sealNode (nextNode [0,3,6,7,8,9,11] #[a3016,a3009,a2953,a2889,a2761,a2505,a969]) [(816,2058),(936,-1568),(1134,360),(1176,2646),(1188,252),(1215,-216),(1232,-4116),(1260,-3178),(1320,2058),(1350,1074),(1400,1470),(1500,-840)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3018 := sealNode (nextNode [1,3,6,7,8,9,11] #[a3016,a3010,a2954,a2890,a2762,a2506,a970]) [(624,1715),(756,-420),(784,-3087),(792,-1323),(810,252),(840,3871),(900,-1008)] (by decide +kernel)
def a3019 := nextNode [0,1,3,6,7,8,9,11] #[a3018,a3017,a3011,a3018,a2891,a2763,a2507,a971]
set_option maxRecDepth 100000 in
def a3020 := sealNode (nextNode [2,3,6,7,8,9,11] #[a3016,a3012,a2956,a2892,a2764,a2508,a972]) [(504,-196),(528,1372),(540,-294),(560,-2058),(600,1176)] (by decide +kernel)
def a3021 := nextNode [0,2,3,6,7,8,9,11] #[a3020,a3017,a3013,a3020,a2893,a2765,a2509,a973]
def a3023 := nextNode [0,1,2,3,6,7,8,9,11] #[a3021,a3021,a3019,a3015,a3021,a3021,a2767,a2511,a975]
def a3024 := nextNode [4,6,7,8,9,11] #[a3008,a2960,a2896,a2768,a2512,a976]
set_option maxRecDepth 100000 in
def a3025 := sealNode (nextNode [0,4,6,7,8,9,11] #[a3024,a3009,a2961,a2897,a2769,a2513,a977]) [(544,14406),(624,-10976),(729,-1296),(756,-8484),(784,-4116),(792,9996),(810,8136),(840,17640),(880,-11662),(900,-12978),(1000,3430)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3026 := sealNode (nextNode [1,4,6,7,8,9,11] #[a3024,a3010,a2962,a2898,a2770,a2514,a978]) [(416,12005),(486,1512),(504,8526),(528,-9261),(540,-8022),(560,-9947),(600,8771)] (by decide +kernel)
def a3027 := nextNode [0,1,4,6,7,8,9,11] #[a3026,a3025,a3011,a3026,a2899,a2771,a2515,a979]
set_option maxRecDepth 100000 in
def a3028 := sealNode (nextNode [2,4,6,7,8,9,11] #[a3024,a3012,a2964,a2900,a2772,a2516,a980]) [(324,-1764),(336,-7546),(352,9604),(360,7644),(400,-4802)] (by decide +kernel)
def a3029 := nextNode [0,2,4,6,7,8,9,11] #[a3028,a3025,a3013,a3028,a2901,a2773,a2517,a981]
def a3031 := nextNode [0,1,2,4,6,7,8,9,11] #[a3029,a3029,a3027,a3015,a3029,a3029,a2775,a2519,a983]
set_option maxRecDepth 100000 in
def a3032 := sealNode (nextNode [3,4,6,7,8,9,11] #[a3024,a3016,a2968,a2904,a2776,a2520,a984]) [(216,2058),(224,7203),(240,-6517)] (by decide +kernel)
def a3033 := nextNode [0,3,4,6,7,8,9,11] #[a3032,a3025,a3017,a3032,a2905,a2777,a2521,a985]
def a3035 := nextNode [0,1,3,4,6,7,8,9,11] #[a3033,a3033,a3027,a3019,a3033,a3033,a2779,a2523,a987]
def a3039 := nextNode [0,1,2,3,4,6,7,8,9,11] #[a3035,a3035,a3035,a3031,a3023,a3035,a3035,a3035,a2527,a991]
def a3040 := nextNode [5,6,7,8,9,11] #[a3008,a2976,a2912,a2784,a2528,a992]
set_option maxRecDepth 100000 in
def a3041 := sealNode (nextNode [0,5,6,7,8,9,11] #[a3040,a3009,a2977,a2913,a2785,a2529,a993]) [(486,216),(504,1078),(528,-1372),(540,-924),(600,490)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3042 := sealNode (nextNode [1,5,6,7,8,9,11] #[a3040,a3010,a2978,a2914,a2786,a2530,a994]) [(324,-252),(336,-1029),(360,833)] (by decide +kernel)
def a3043 := nextNode [0,1,5,6,7,8,9,11] #[a3042,a3041,a3011,a3042,a2915,a2787,a2531,a995]
set_option maxRecDepth 100000 in
def a3044 := sealNode (nextNode [2,5,6,7,8,9,11] #[a3040,a3012,a2980,a2916,a2788,a2532,a996]) [(216,294),(240,-686)] (by decide +kernel)
def a3045 := nextNode [0,2,5,6,7,8,9,11] #[a3044,a3041,a3013,a3044,a2917,a2789,a2533,a997]
def a3047 := nextNode [0,1,2,5,6,7,8,9,11] #[a3045,a3045,a3043,a3015,a3045,a3045,a2791,a2535,a999]
set_option maxRecDepth 100000 in
def a3048 := sealNode (nextNode [3,5,6,7,8,9,11] #[a3040,a3016,a2984,a2920,a2792,a2536,a1000]) [(144,-343)] (by decide +kernel)
def a3049 := nextNode [0,3,5,6,7,8,9,11] #[a3048,a3041,a3017,a3048,a2921,a2793,a2537,a1001]
def a3051 := nextNode [0,1,3,5,6,7,8,9,11] #[a3049,a3049,a3043,a3019,a3049,a3049,a2795,a2539,a1003]
def a3055 := nextNode [0,1,2,3,5,6,7,8,9,11] #[a3051,a3051,a3051,a3047,a3023,a3051,a3051,a3051,a2543,a1007]
def a3072 := nextNode (entry := sylEntry 7) (k := 1) [10,11] #[]
def a3073 := nextNode [0,10,11] #[a3072,a3072,a3072]
def a3074 := nextNode [1,10,11] #[a3072,a3072,a3072]
def a3075 := nextNode [0,1,10,11] #[a3074,a3073,a3074,a3074]
def a3076 := nextNode [2,10,11] #[a3072,a3072,a3072]
def a3077 := nextNode [0,2,10,11] #[a3076,a3073,a3076,a3076]
def a3078 := nextNode [1,2,10,11] #[a3076,a3074,a3076,a3076]
def a3079 := nextNode [0,1,2,10,11] #[a3078,a3077,a3075,a2055,a3078]
def a3080 := nextNode (entry := sylEntry 7) (k := 2) [3,10,11] #[]
def a3081 := nextNode [0,3,10,11] #[a3080,a3073,a3080,a3080]
def a3082 := nextNode [1,3,10,11] #[a3080,a3074,a3080,a3080]
def a3083 := nextNode [0,1,3,10,11] #[a3082,a3081,a3075,a2059,a3082]
def a3084 := nextNode [2,3,10,11] #[a3080,a3076,a3080,a3080]
def a3085 := nextNode [0,2,3,10,11] #[a3084,a3081,a3077,a2061,a3084]
def a3086 := nextNode [1,2,3,10,11] #[a3084,a3082,a3078,a2062,a3084]
def a3087 := nextNode [0,1,2,3,10,11] #[a3086,a3085,a3083,a3079,a2063,a1039]
def a3088 := nextNode (entry := sylEntry 7) (k := 2) [4,10,11] #[]
def a3089 := nextNode [0,4,10,11] #[a3088,a3088,a3088,a3088]
def a3090 := nextNode [1,4,10,11] #[a3088,a3088,a3088,a3088]
def a3091 := nextNode [0,1,4,10,11] #[a3090,a3089,a3075,a2067,a3090]
def a3092 := nextNode [2,4,10,11] #[a3088,a3088,a3088,a3088]
def a3093 := nextNode [0,2,4,10,11] #[a3092,a3089,a3077,a2069,a3092]
def a3094 := nextNode [1,2,4,10,11] #[a3092,a3090,a3078,a2070,a3092]
def a3095 := nextNode [0,1,2,4,10,11] #[a3094,a3093,a3091,a3079,a2071,a1047]
def a3104 := nextNode (entry := sylEntry 7) (k := 2) [5,10,11] #[]
def a3105 := nextNode [0,5,10,11] #[a3104,a3104,a3104,a3104]
def a3106 := nextNode [1,5,10,11] #[a3104,a3104,a3104,a3104]
def a3107 := nextNode [0,1,5,10,11] #[a3106,a3105,a3106,a2083,a3106]
def a3108 := nextNode [2,5,10,11] #[a3104,a3104,a3104,a3104]
def a3109 := nextNode [0,2,5,10,11] #[a3108,a3105,a3108,a2085,a3108]
def a3110 := nextNode [1,2,5,10,11] #[a3108,a3106,a3108,a2086,a3108]
def a3111 := nextNode [0,1,2,5,10,11] #[a3110,a3109,a3107,a3079,a2087,a1063]
def a3136 := nextNode [6,10,11] #[a3072,a3072,a3072]
def a3137 := nextNode [0,6,10,11] #[a3136,a3073,a3136,a3136]
def a3138 := nextNode [1,6,10,11] #[a3136,a3074,a3136,a3136]
def a3139 := nextNode [0,1,6,10,11] #[a3138,a3137,a3075,a2115,a3138]
def a3140 := nextNode [2,6,10,11] #[a3136,a3076,a3136,a3136]
def a3141 := nextNode [0,2,6,10,11] #[a3140,a3137,a3077,a2117,a3140]
def a3142 := nextNode [1,2,6,10,11] #[a3140,a3138,a3078,a2118,a3140]
def a3143 := nextNode [0,1,2,6,10,11] #[a3142,a3141,a3139,a3079,a2119,a1095]
def a3144 := nextNode [3,6,10,11] #[a3136,a3080,a3136,a3136]
def a3145 := nextNode [0,3,6,10,11] #[a3144,a3137,a3081,a2121,a3144]
def a3146 := nextNode [1,3,6,10,11] #[a3144,a3138,a3082,a2122,a3144]
def a3147 := nextNode [0,1,3,6,10,11] #[a3146,a3145,a3139,a3083,a2123,a1099]
def a3148 := nextNode [2,3,6,10,11] #[a3144,a3140,a3084,a2124,a3144]
def a3149 := nextNode [0,2,3,6,10,11] #[a3148,a3145,a3141,a3085,a2125,a1101]
def a3150 := nextNode [1,2,3,6,10,11] #[a3148,a3146,a3142,a3086,a2126,a1102]
set_option maxRecDepth 100000 in
def a3151 := sealNode (nextNode [0,1,2,3,6,10,11] #[a3150,a3149,a3147,a3143,a3087,a2127,a1103]) [(544,-294),(624,259),(729,36),(756,235),(784,147),(792,-235),(810,-221),(840,-497),(880,238),(900,338),(1000,-70)] (by decide +kernel)
def a3152 := nextNode [4,6,10,11] #[a3088,a3088,a3088,a3088]
def a3153 := nextNode [0,4,6,10,11] #[a3152,a3137,a3089,a2129,a3152]
def a3154 := nextNode [1,4,6,10,11] #[a3152,a3138,a3090,a2130,a3152]
def a3155 := nextNode [0,1,4,6,10,11] #[a3154,a3153,a3139,a3091,a2131,a1107]
def a3156 := nextNode [2,4,6,10,11] #[a3152,a3140,a3092,a2132,a3152]
def a3157 := nextNode [0,2,4,6,10,11] #[a3156,a3153,a3141,a3093,a2133,a1109]
def a3158 := nextNode [1,2,4,6,10,11] #[a3156,a3154,a3142,a3094,a2134,a1110]
set_option maxRecDepth 100000 in
def a3159 := sealNode (nextNode [0,1,2,4,6,10,11] #[a3158,a3157,a3155,a3143,a3095,a2135,a1111]) [(486,-6),(504,-18),(540,32),(560,42),(600,-42)] (by decide +kernel)
def a3168 := nextNode [5,6,10,11] #[a3104,a3104,a3104,a3104]
def a3169 := nextNode [0,5,6,10,11] #[a3168,a3168,a3105,a2145,a3168]
def a3170 := nextNode [1,5,6,10,11] #[a3168,a3168,a3106,a2146,a3168]
def a3171 := nextNode [0,1,5,6,10,11] #[a3170,a3169,a3139,a3107,a2147,a1123]
def a3172 := nextNode [2,5,6,10,11] #[a3168,a3168,a3108,a2148,a3168]
def a3173 := nextNode [0,2,5,6,10,11] #[a3172,a3169,a3141,a3109,a2149,a1125]
def a3174 := nextNode [1,2,5,6,10,11] #[a3172,a3170,a3142,a3110,a2150,a1126]
set_option maxRecDepth 100000 in
def a3175 := sealNode (nextNode [0,1,2,5,6,10,11] #[a3174,a3173,a3171,a3143,a3111,a2151,a1127]) [(324,7),(336,21),(360,-21)] (by decide +kernel)
def a3200 := nextNode [7,10,11] #[a3072,a3072,a3072]
def a3201 := nextNode [0,7,10,11] #[a3200,a3073,a3200,a3200]
def a3202 := nextNode [1,7,10,11] #[a3200,a3074,a3200,a3200]
def a3203 := nextNode [0,1,7,10,11] #[a3202,a3201,a3075,a2179,a3202]
def a3204 := nextNode [2,7,10,11] #[a3200,a3076,a3200,a3200]
def a3205 := nextNode [0,2,7,10,11] #[a3204,a3201,a3077,a2181,a3204]
def a3206 := nextNode [1,2,7,10,11] #[a3204,a3202,a3078,a2182,a3204]
def a3207 := nextNode [0,1,2,7,10,11] #[a3206,a3205,a3203,a3079,a2183,a1159]
def a3208 := nextNode [3,7,10,11] #[a3200,a3080,a3200,a3200]
def a3209 := nextNode [0,3,7,10,11] #[a3208,a3201,a3081,a2185,a3208]
def a3210 := nextNode [1,3,7,10,11] #[a3208,a3202,a3082,a2186,a3208]
def a3211 := nextNode [0,1,3,7,10,11] #[a3210,a3209,a3203,a3083,a2187,a1163]
def a3212 := nextNode [2,3,7,10,11] #[a3208,a3204,a3084,a2188,a3208]
def a3213 := nextNode [0,2,3,7,10,11] #[a3212,a3209,a3205,a3085,a2189,a1165]
def a3214 := nextNode [1,2,3,7,10,11] #[a3212,a3210,a3206,a3086,a2190,a1166]
def a3216 := nextNode [4,7,10,11] #[a3088,a3088,a3088,a3088]
def a3217 := nextNode [0,4,7,10,11] #[a3216,a3201,a3089,a2193,a3216]
def a3218 := nextNode [1,4,7,10,11] #[a3216,a3202,a3090,a2194,a3216]
def a3219 := nextNode [0,1,4,7,10,11] #[a3218,a3217,a3203,a3091,a2195,a1171]
def a3220 := nextNode [2,4,7,10,11] #[a3216,a3204,a3092,a2196,a3216]
def a3221 := nextNode [0,2,4,7,10,11] #[a3220,a3217,a3205,a3093,a2197,a1173]
def a3222 := nextNode [1,2,4,7,10,11] #[a3220,a3218,a3206,a3094,a2198,a1174]
def a3232 := nextNode [5,7,10,11] #[a3104,a3104,a3104,a3104]
def a3233 := nextNode [0,5,7,10,11] #[a3232,a3232,a3105,a2209,a3232]
def a3234 := nextNode [1,5,7,10,11] #[a3232,a3232,a3106,a2210,a3232]
def a3235 := nextNode [0,1,5,7,10,11] #[a3234,a3233,a3203,a3107,a2211,a1187]
def a3236 := nextNode [2,5,7,10,11] #[a3232,a3232,a3108,a2212,a3232]
def a3237 := nextNode [0,2,5,7,10,11] #[a3236,a3233,a3205,a3109,a2213,a1189]
def a3238 := nextNode [1,2,5,7,10,11] #[a3236,a3234,a3206,a3110,a2214,a1190]
def a3264 := nextNode [6,7,10,11] #[a3200,a3136,a3200,a3200]
def a3265 := nextNode [0,6,7,10,11] #[a3264,a3201,a3137,a2241,a3264]
def a3266 := nextNode [1,6,7,10,11] #[a3264,a3202,a3138,a2242,a3264]
def a3267 := nextNode [0,1,6,7,10,11] #[a3266,a3265,a3203,a3139,a2243,a1219]
def a3268 := nextNode [2,6,7,10,11] #[a3264,a3204,a3140,a2244,a3264]
def a3269 := nextNode [0,2,6,7,10,11] #[a3268,a3265,a3205,a3141,a2245,a1221]
def a3270 := nextNode [1,2,6,7,10,11] #[a3268,a3266,a3206,a3142,a2246,a1222]
set_option maxRecDepth 100000 in
def a3271 := sealNode (nextNode [0,1,2,6,7,10,11] #[a3270,a3269,a3267,a3207,a3143,a2247,a1223]) [(1224,294),(1360,-588),(1404,-14),(1456,735),(1560,-217),(1701,72),(1764,450),(1782,18),(1848,-651),(1890,-388),(1960,-315),(1980,-57),(2025,-36),(2100,182),(2200,476),(2250,179),(2500,-140)] (by decide +kernel)
def a3272 := nextNode [3,6,7,10,11] #[a3264,a3208,a3144,a2248,a3264]
def a3273 := nextNode [0,3,6,7,10,11] #[a3272,a3265,a3209,a3145,a2249,a1225]
def a3274 := nextNode [1,3,6,7,10,11] #[a3272,a3266,a3210,a3146,a2250,a1226]
set_option maxRecDepth 100000 in
def a3275 := sealNode (nextNode [0,1,3,6,7,10,11] #[a3274,a3273,a3267,a3211,a3147,a2251,a1227]) [(816,294),(936,-14),(1040,-490),(1134,-36),(1176,-147),(1188,18),(1215,-36),(1260,-104),(1320,196),(1350,221),(1400,406),(1500,-308)] (by decide +kernel)
def a3276 := nextNode [2,3,6,7,10,11] #[a3272,a3268,a3212,a3148,a2252,a1228]
set_option maxRecDepth 100000 in
def a3277 := sealNode (nextNode [0,2,3,6,7,10,11] #[a3276,a3273,a3269,a3213,a3149,a2253,a1229]) [(544,2058),(624,-1568),(729,-216),(756,-1446),(784,-1029),(792,1428),(810,1362),(840,3276),(880,-1666),(900,-2177),(1000,490)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3278 := sealNode (nextNode [1,2,3,6,7,10,11] #[a3276,a3274,a3270,a3214,a3150,a2254,a1230]) [(416,1715),(486,252),(504,1393),(528,-1519),(540,-1295),(560,-1421),(600,1323)] (by decide +kernel)
def a3279 := nextNode [0,1,2,3,6,7,10,11] #[a3278,a3277,a3275,a3271,a3278,a3151,a2255,a1231]
def a3280 := nextNode [4,6,7,10,11] #[a3264,a3216,a3152,a2256,a3264]
def a3281 := nextNode [0,4,6,7,10,11] #[a3280,a3265,a3217,a3153,a2257,a1233]
def a3282 := nextNode [1,4,6,7,10,11] #[a3280,a3266,a3218,a3154,a2258,a1234]
set_option maxRecDepth 100000 in
def a3283 := sealNode (nextNode [0,1,4,6,7,10,11] #[a3282,a3281,a3267,a3219,a3155,a2259,a1235]) [(756,18),(810,6),(840,-42),(900,-38),(1000,56)] (by decide +kernel)
def a3284 := nextNode [2,4,6,7,10,11] #[a3280,a3268,a3220,a3156,a2260,a1236]
set_option maxRecDepth 100000 in
def a3285 := sealNode (nextNode [0,2,4,6,7,10,11] #[a3284,a3281,a3269,a3221,a3157,a2261,a1237]) [(486,36),(504,126),(540,-198),(560,-294),(600,266)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3286 := sealNode (nextNode [1,2,4,6,7,10,11] #[a3284,a3282,a3270,a3222,a3158,a2262,a1238]) [(324,-42),(360,182),(400,-196)] (by decide +kernel)
def a3287 := nextNode [0,1,2,4,6,7,10,11] #[a3286,a3285,a3283,a3271,a3286,a3159,a2263,a1239]
def a3296 := nextNode [5,6,7,10,11] #[a3232,a3232,a3168,a2272,a3232]
def a3297 := nextNode [0,5,6,7,10,11] #[a3296,a3265,a3233,a3169,a2273,a1249]
def a3298 := nextNode [1,5,6,7,10,11] #[a3296,a3266,a3234,a3170,a2274,a1250]
set_option maxRecDepth 100000 in
def a3299 := sealNode (nextNode [0,1,5,6,7,10,11] #[a3298,a3297,a3267,a3235,a3171,a2275,a1251]) [(504,-21),(540,-7),(600,28)] (by decide +kernel)
def a3300 := nextNode [2,5,6,7,10,11] #[a3296,a3268,a3236,a3172,a2276,a1252]
set_option maxRecDepth 100000 in
def a3301 := sealNode (nextNode [0,2,5,6,7,10,11] #[a3300,a3297,a3269,a3237,a3173,a2277,a1253]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3302 := sealNode (nextNode [1,2,5,6,7,10,11] #[a3300,a3298,a3270,a3238,a3174,a2278,a1254]) [(216,49),(240,-98)] (by decide +kernel)
def a3303 := nextNode [0,1,2,5,6,7,10,11] #[a3302,a3301,a3299,a3271,a3302,a3175,a2279,a1255]
def a3328 := nextNode [8,10,11] #[a3072,a3072,a3072]
def a3329 := nextNode [0,8,10,11] #[a3328,a3073,a3328,a3328]
def a3330 := nextNode [1,8,10,11] #[a3328,a3074,a3328,a3328]
def a3331 := nextNode [0,1,8,10,11] #[a3330,a3329,a3075,a2307,a3330]
def a3332 := nextNode [2,8,10,11] #[a3328,a3076,a3328,a3328]
def a3333 := nextNode [0,2,8,10,11] #[a3332,a3329,a3077,a2309,a3332]
def a3334 := nextNode [1,2,8,10,11] #[a3332,a3330,a3078,a2310,a3332]
def a3335 := nextNode [0,1,2,8,10,11] #[a3334,a3333,a3331,a3079,a2311,a1287]
def a3336 := nextNode [3,8,10,11] #[a3328,a3080,a3328,a3328]
def a3337 := nextNode [0,3,8,10,11] #[a3336,a3329,a3081,a2313,a3336]
def a3338 := nextNode [1,3,8,10,11] #[a3336,a3330,a3082,a2314,a3336]
def a3339 := nextNode [0,1,3,8,10,11] #[a3338,a3337,a3331,a3083,a2315,a1291]
def a3340 := nextNode [2,3,8,10,11] #[a3336,a3332,a3084,a2316,a3336]
def a3341 := nextNode [0,2,3,8,10,11] #[a3340,a3337,a3333,a3085,a2317,a1293]
def a3344 := nextNode [4,8,10,11] #[a3088,a3088,a3088,a3088]
def a3345 := nextNode [0,4,8,10,11] #[a3344,a3329,a3089,a2321,a3344]
def a3346 := nextNode [1,4,8,10,11] #[a3344,a3330,a3090,a2322,a3344]
def a3347 := nextNode [0,1,4,8,10,11] #[a3346,a3345,a3331,a3091,a2323,a1299]
def a3348 := nextNode [2,4,8,10,11] #[a3344,a3332,a3092,a2324,a3344]
def a3349 := nextNode [0,2,4,8,10,11] #[a3348,a3345,a3333,a3093,a2325,a1301]
def a3360 := nextNode [5,8,10,11] #[a3104,a3104,a3104,a3104]
def a3361 := nextNode [0,5,8,10,11] #[a3360,a3360,a3105,a2337,a3360]
def a3362 := nextNode [1,5,8,10,11] #[a3360,a3360,a3106,a2338,a3360]
def a3363 := nextNode [0,1,5,8,10,11] #[a3362,a3361,a3331,a3107,a2339,a1315]
def a3364 := nextNode [2,5,8,10,11] #[a3360,a3360,a3108,a2340,a3360]
def a3365 := nextNode [0,2,5,8,10,11] #[a3364,a3361,a3333,a3109,a2341,a1317]
def a3392 := nextNode [6,8,10,11] #[a3328,a3136,a3328,a3328]
def a3393 := nextNode [0,6,8,10,11] #[a3392,a3329,a3137,a2369,a3392]
def a3394 := nextNode [1,6,8,10,11] #[a3392,a3330,a3138,a2370,a3392]
def a3395 := nextNode [0,1,6,8,10,11] #[a3394,a3393,a3331,a3139,a2371,a1347]
def a3396 := nextNode [2,6,8,10,11] #[a3392,a3332,a3140,a2372,a3392]
def a3397 := nextNode [0,2,6,8,10,11] #[a3396,a3393,a3333,a3141,a2373,a1349]
def a3398 := nextNode [1,2,6,8,10,11] #[a3396,a3394,a3334,a3142,a2374,a1350]
set_option maxRecDepth 100000 in
def a3399 := sealNode (nextNode [0,1,2,6,8,10,11] #[a3398,a3397,a3395,a3335,a3143,a2375,a1351]) [(816,-294),(936,259),(1134,-48),(1176,-378),(1188,-39),(1215,36),(1232,588),(1260,475),(1320,-350),(1350,-179),(1400,-210),(1500,140)] (by decide +kernel)
def a3400 := nextNode [3,6,8,10,11] #[a3392,a3336,a3144,a2376,a3392]
def a3401 := nextNode [0,3,6,8,10,11] #[a3400,a3393,a3337,a3145,a2377,a1353]
def a3402 := nextNode [1,3,6,8,10,11] #[a3400,a3394,a3338,a3146,a2378,a1354]
set_option maxRecDepth 100000 in
def a3403 := sealNode (nextNode [0,1,3,6,8,10,11] #[a3402,a3401,a3395,a3339,a3147,a2379,a1355]) [(544,-2058),(624,1813),(729,216),(756,1470),(784,1029),(792,-1449),(810,-1326),(840,-3129),(880,1274),(900,1998),(1000,-350)] (by decide +kernel)
def a3404 := nextNode [2,3,6,8,10,11] #[a3400,a3396,a3340,a3148,a2380,a1356]
set_option maxRecDepth 100000 in
def a3405 := sealNode (nextNode [0,2,3,6,8,10,11] #[a3404,a3401,a3397,a3341,a3149,a2381,a1357]) [(486,-36),(504,-175),(528,196),(540,149),(600,-70)] (by decide +kernel)
def a3408 := nextNode [4,6,8,10,11] #[a3392,a3344,a3152,a2384,a3392]
def a3409 := nextNode [0,4,6,8,10,11] #[a3408,a3393,a3345,a3153,a2385,a1361]
def a3410 := nextNode [1,4,6,8,10,11] #[a3408,a3394,a3346,a3154,a2386,a1362]
set_option maxRecDepth 100000 in
def a3411 := sealNode (nextNode [0,1,4,6,8,10,11] #[a3410,a3409,a3395,a3347,a3155,a2387,a1363]) [(486,-36),(504,-126),(540,198),(560,294),(600,-266)] (by decide +kernel)
def a3412 := nextNode [2,4,6,8,10,11] #[a3408,a3396,a3348,a3156,a2388,a1364]
set_option maxRecDepth 100000 in
def a3413 := sealNode (nextNode [0,2,4,6,8,10,11] #[a3412,a3409,a3397,a3349,a3157,a2389,a1365]) [(324,6),(360,-14)] (by decide +kernel)
def a3424 := nextNode [5,6,8,10,11] #[a3360,a3360,a3168,a2400,a3360]
def a3425 := nextNode [0,5,6,8,10,11] #[a3424,a3393,a3361,a3169,a2401,a1377]
def a3426 := nextNode [1,5,6,8,10,11] #[a3424,a3394,a3362,a3170,a2402,a1378]
set_option maxRecDepth 100000 in
def a3427 := sealNode (nextNode [0,1,5,6,8,10,11] #[a3426,a3425,a3395,a3363,a3171,a2403,a1379]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
def a3428 := nextNode [2,5,6,8,10,11] #[a3424,a3396,a3364,a3172,a2404,a1380]
set_option maxRecDepth 100000 in
def a3429 := sealNode (nextNode [0,2,5,6,8,10,11] #[a3428,a3425,a3397,a3365,a3173,a2405,a1381]) [(216,-7)] (by decide +kernel)
def a3456 := nextNode [7,8,10,11] #[a3328,a3200,a3328,a3328]
def a3457 := nextNode [0,7,8,10,11] #[a3456,a3329,a3201,a2433,a3456]
def a3458 := nextNode [1,7,8,10,11] #[a3456,a3330,a3202,a2434,a3456]
def a3459 := nextNode [0,1,7,8,10,11] #[a3458,a3457,a3331,a3203,a2435,a1411]
def a3460 := nextNode [2,7,8,10,11] #[a3456,a3332,a3204,a2436,a3456]
def a3461 := nextNode [0,2,7,8,10,11] #[a3460,a3457,a3333,a3205,a2437,a1413]
def a3462 := nextNode [1,2,7,8,10,11] #[a3460,a3458,a3334,a3206,a2438,a1414]
def a3464 := nextNode [3,7,8,10,11] #[a3456,a3336,a3208,a2440,a3456]
def a3465 := nextNode [0,3,7,8,10,11] #[a3464,a3457,a3337,a3209,a2441,a1417]
def a3466 := nextNode [1,3,7,8,10,11] #[a3464,a3458,a3338,a3210,a2442,a1418]
def a3468 := nextNode [2,3,7,8,10,11] #[a3464,a3460,a3340,a3212,a2444,a1420]
def a3472 := nextNode [4,7,8,10,11] #[a3456,a3344,a3216,a2448,a3456]
def a3473 := nextNode [0,4,7,8,10,11] #[a3472,a3457,a3345,a3217,a2449,a1425]
def a3474 := nextNode [1,4,7,8,10,11] #[a3472,a3458,a3346,a3218,a2450,a1426]
def a3476 := nextNode [2,4,7,8,10,11] #[a3472,a3460,a3348,a3220,a2452,a1428]
def a3488 := nextNode [5,7,8,10,11] #[a3360,a3360,a3232,a2464,a3360]
def a3489 := nextNode [0,5,7,8,10,11] #[a3488,a3457,a3361,a3233,a2465,a1441]
def a3490 := nextNode [1,5,7,8,10,11] #[a3488,a3458,a3362,a3234,a2466,a1442]
def a3492 := nextNode [2,5,7,8,10,11] #[a3488,a3460,a3364,a3236,a2468,a1444]
def a3520 := nextNode [6,7,8,10,11] #[a3456,a3392,a3264,a2496,a3456]
def a3521 := nextNode [0,6,7,8,10,11] #[a3520,a3457,a3393,a3265,a2497,a1473]
def a3522 := nextNode [1,6,7,8,10,11] #[a3520,a3458,a3394,a3266,a2498,a1474]
set_option maxRecDepth 100000 in
def a3523 := sealNode (nextNode [0,1,6,7,8,10,11] #[a3522,a3521,a3459,a3395,a3267,a2499,a1475]) [(1224,1764),(1360,-4116),(1404,-84),(1456,5145),(1560,-1029),(1701,432),(1764,2772),(1782,108),(1848,-3969),(1890,-2340),(1960,-2205),(1980,-399),(2025,-180),(2100,1358),(2200,2548),(2250,895),(2500,-700)] (by decide +kernel)
def a3524 := nextNode [2,6,7,8,10,11] #[a3520,a3460,a3396,a3268,a2500,a1476]
set_option maxRecDepth 100000 in
def a3525 := sealNode (nextNode [0,2,6,7,8,10,11] #[a3524,a3521,a3461,a3397,a3269,a2501,a1477]) [(816,-2058),(936,1568),(1134,-360),(1176,-2646),(1188,-252),(1215,216),(1232,4116),(1260,3178),(1320,-2058),(1350,-1074),(1400,-1470),(1500,840)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3526 := sealNode (nextNode [1,2,6,7,8,10,11] #[a3524,a3522,a3462,a3398,a3270,a2502,a1478]) [(624,-1715),(756,-168),(792,147),(810,-252),(840,-1029),(880,2744),(900,1253),(1000,-980)] (by decide +kernel)
def a3527 := nextNode [0,1,2,6,7,8,10,11] #[a3526,a3525,a3523,a3526,a3399,a3271,a2503,a1479]
def a3528 := nextNode [3,6,7,8,10,11] #[a3520,a3464,a3400,a3272,a2504,a1480]
set_option maxRecDepth 100000 in
def a3529 := sealNode (nextNode [0,3,6,7,8,10,11] #[a3528,a3521,a3465,a3401,a3273,a2505,a1481]) [(544,-14406),(624,10976),(729,1296),(756,9072),(784,7203),(792,-8820),(810,-8136),(840,-20482),(880,8918),(900,12733),(1000,-2450)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3530 := sealNode (nextNode [1,3,6,7,8,10,11] #[a3528,a3522,a3466,a3402,a3274,a2506,a1482]) [(416,-12005),(486,-1512),(504,-8526),(528,9261),(540,8022),(560,9947),(600,-8771)] (by decide +kernel)
def a3531 := nextNode [0,1,3,6,7,8,10,11] #[a3530,a3529,a3523,a3530,a3403,a3275,a2507,a1483]
set_option maxRecDepth 100000 in
def a3532 := sealNode (nextNode [2,3,6,7,8,10,11] #[a3528,a3524,a3468,a3404,a3276,a2508,a1484]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
def a3533 := nextNode [0,2,3,6,7,8,10,11] #[a3532,a3529,a3525,a3532,a3405,a3277,a2509,a1485]
def a3535 := nextNode [0,1,2,3,6,7,8,10,11] #[a3533,a3533,a3531,a3527,a3533,a3533,a3279,a2511,a1487]
def a3536 := nextNode [4,6,7,8,10,11] #[a3520,a3472,a3408,a3280,a2512,a1488]
set_option maxRecDepth 100000 in
def a3537 := sealNode (nextNode [0,4,6,7,8,10,11] #[a3536,a3521,a3473,a3409,a3281,a2513,a1489]) [(486,-216),(504,-882),(540,1218),(560,2058),(600,-1666)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3538 := sealNode (nextNode [1,4,6,7,8,10,11] #[a3536,a3522,a3474,a3410,a3282,a2514,a1490]) [(324,252),(360,-1176),(400,1372)] (by decide +kernel)
def a3539 := nextNode [0,1,4,6,7,8,10,11] #[a3538,a3537,a3523,a3538,a3411,a3283,a2515,a1491]
set_option maxRecDepth 100000 in
def a3540 := sealNode (nextNode [2,4,6,7,8,10,11] #[a3536,a3524,a3476,a3412,a3284,a2516,a1492]) [(216,-294),(240,686)] (by decide +kernel)
def a3541 := nextNode [0,2,4,6,7,8,10,11] #[a3540,a3537,a3525,a3540,a3413,a3285,a2517,a1493]
def a3543 := nextNode [0,1,2,4,6,7,8,10,11] #[a3541,a3541,a3539,a3527,a3541,a3541,a3287,a2519,a1495]
def a3552 := nextNode [5,6,7,8,10,11] #[a3520,a3488,a3424,a3296,a2528,a1504]
set_option maxRecDepth 100000 in
def a3553 := sealNode (nextNode [0,5,6,7,8,10,11] #[a3552,a3521,a3489,a3425,a3297,a2529,a1505]) [(324,252),(336,1029),(360,-833)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3554 := sealNode (nextNode [1,5,6,7,8,10,11] #[a3552,a3522,a3490,a3426,a3298,a2530,a1506]) [(216,-294),(240,686)] (by decide +kernel)
def a3555 := nextNode [0,1,5,6,7,8,10,11] #[a3554,a3553,a3523,a3554,a3427,a3299,a2531,a1507]
set_option maxRecDepth 100000 in
def a3556 := sealNode (nextNode [2,5,6,7,8,10,11] #[a3552,a3524,a3492,a3428,a3300,a2532,a1508]) [(144,343)] (by decide +kernel)
def a3557 := nextNode [0,2,5,6,7,8,10,11] #[a3556,a3553,a3525,a3556,a3429,a3301,a2533,a1509]
def a3559 := nextNode [0,1,2,5,6,7,8,10,11] #[a3557,a3557,a3555,a3527,a3557,a3557,a3303,a2535,a1511]
def a3584 := nextNode (entry := sylEntry 7) (k := 2) [9,10,11] #[]
def a3585 := nextNode [0,9,10,11] #[a3584,a3073,a3584,a3584]
def a3586 := nextNode [1,9,10,11] #[a3584,a3074,a3584,a3584]
def a3587 := nextNode [0,1,9,10,11] #[a3586,a3585,a3075,a2563,a3586]
def a3588 := nextNode [2,9,10,11] #[a3584,a3076,a3584,a3584]
def a3589 := nextNode [0,2,9,10,11] #[a3588,a3585,a3077,a2565,a3588]
def a3590 := nextNode [1,2,9,10,11] #[a3588,a3586,a3078,a2566,a3588]
def a3591 := nextNode [0,1,2,9,10,11] #[a3590,a3589,a3587,a3079,a2567,a1543]
def a3592 := nextNode [3,9,10,11] #[a3584,a3080,a3584,a3584]
def a3593 := nextNode [0,3,9,10,11] #[a3592,a3585,a3081,a2569,a3592]
def a3594 := nextNode [1,3,9,10,11] #[a3592,a3586,a3082,a2570,a3592]
def a3595 := nextNode [0,1,3,9,10,11] #[a3594,a3593,a3587,a3083,a2571,a1547]
def a3600 := nextNode [4,9,10,11] #[a3088,a3088,a3088,a3088]
def a3601 := nextNode [0,4,9,10,11] #[a3600,a3585,a3089,a2577,a3600]
def a3602 := nextNode [1,4,9,10,11] #[a3600,a3586,a3090,a2578,a3600]
def a3603 := nextNode [0,1,4,9,10,11] #[a3602,a3601,a3587,a3091,a2579,a1555]
def a3616 := nextNode [5,9,10,11] #[a3104,a3104,a3104,a3104]
def a3617 := nextNode [0,5,9,10,11] #[a3616,a3616,a3105,a2593,a3616]
def a3618 := nextNode [1,5,9,10,11] #[a3616,a3616,a3106,a2594,a3616]
def a3619 := nextNode [0,1,5,9,10,11] #[a3618,a3617,a3587,a3107,a2595,a1571]
def a3648 := nextNode [6,9,10,11] #[a3584,a3136,a3584,a3584]
def a3649 := nextNode [0,6,9,10,11] #[a3648,a3585,a3137,a2625,a3648]
def a3650 := nextNode [1,6,9,10,11] #[a3648,a3586,a3138,a2626,a3648]
def a3651 := nextNode [0,1,6,9,10,11] #[a3650,a3649,a3587,a3139,a2627,a1603]
def a3652 := nextNode [2,6,9,10,11] #[a3648,a3588,a3140,a2628,a3648]
def a3653 := nextNode [0,2,6,9,10,11] #[a3652,a3649,a3589,a3141,a2629,a1605]
def a3654 := nextNode [1,2,6,9,10,11] #[a3652,a3650,a3590,a3142,a2630,a1606]
set_option maxRecDepth 100000 in
def a3655 := sealNode (nextNode [0,1,2,6,9,10,11] #[a3654,a3653,a3651,a3591,a3143,a2631,a1607]) [(544,2058),(624,-1813),(729,-216),(756,-1390),(784,-588),(792,1645),(810,1320),(840,2681),(880,-1666),(900,-2009),(1000,490)] (by decide +kernel)
def a3656 := nextNode [3,6,9,10,11] #[a3648,a3592,a3144,a2632,a3648]
def a3657 := nextNode [0,3,6,9,10,11] #[a3656,a3649,a3593,a3145,a2633,a1609]
def a3658 := nextNode [1,3,6,9,10,11] #[a3656,a3650,a3594,a3146,a2634,a1610]
set_option maxRecDepth 100000 in
def a3659 := sealNode (nextNode [0,1,3,6,9,10,11] #[a3658,a3657,a3651,a3595,a3147,a2635,a1611]) [(486,36),(504,147),(540,-191),(560,-294),(600,238)] (by decide +kernel)
def a3664 := nextNode [4,6,9,10,11] #[a3648,a3600,a3152,a2640,a3648]
def a3665 := nextNode [0,4,6,9,10,11] #[a3664,a3649,a3601,a3153,a2641,a1617]
def a3666 := nextNode [1,4,6,9,10,11] #[a3664,a3650,a3602,a3154,a2642,a1618]
set_option maxRecDepth 100000 in
def a3667 := sealNode (nextNode [0,1,4,6,9,10,11] #[a3666,a3665,a3651,a3603,a3155,a2643,a1619]) [(324,-42),(360,182),(400,-196)] (by decide +kernel)
def a3680 := nextNode [5,6,9,10,11] #[a3616,a3616,a3168,a2656,a3616]
def a3681 := nextNode [0,5,6,9,10,11] #[a3680,a3649,a3617,a3169,a2657,a1633]
def a3682 := nextNode [1,5,6,9,10,11] #[a3680,a3650,a3618,a3170,a2658,a1634]
set_option maxRecDepth 100000 in
def a3683 := sealNode (nextNode [0,1,5,6,9,10,11] #[a3682,a3681,a3651,a3619,a3171,a2659,a1635]) [(216,49),(240,-98)] (by decide +kernel)
def a3712 := nextNode [7,9,10,11] #[a3584,a3200,a3584,a3584]
def a3713 := nextNode [0,7,9,10,11] #[a3712,a3585,a3201,a2689,a3712]
def a3714 := nextNode [1,7,9,10,11] #[a3712,a3586,a3202,a2690,a3712]
def a3715 := nextNode [0,1,7,9,10,11] #[a3714,a3713,a3587,a3203,a2691,a1667]
def a3716 := nextNode [2,7,9,10,11] #[a3712,a3588,a3204,a2692,a3712]
def a3717 := nextNode [0,2,7,9,10,11] #[a3716,a3713,a3589,a3205,a2693,a1669]
def a3718 := nextNode [1,2,7,9,10,11] #[a3716,a3714,a3590,a3206,a2694,a1670]
def a3720 := nextNode [3,7,9,10,11] #[a3712,a3592,a3208,a2696,a3712]
def a3721 := nextNode [0,3,7,9,10,11] #[a3720,a3713,a3593,a3209,a2697,a1673]
def a3722 := nextNode [1,3,7,9,10,11] #[a3720,a3714,a3594,a3210,a2698,a1674]
def a3728 := nextNode [4,7,9,10,11] #[a3712,a3600,a3216,a2704,a3712]
def a3729 := nextNode [0,4,7,9,10,11] #[a3728,a3713,a3601,a3217,a2705,a1681]
def a3730 := nextNode [1,4,7,9,10,11] #[a3728,a3714,a3602,a3218,a2706,a1682]
def a3744 := nextNode [5,7,9,10,11] #[a3616,a3616,a3232,a2720,a3616]
def a3745 := nextNode [0,5,7,9,10,11] #[a3744,a3713,a3617,a3233,a2721,a1697]
def a3746 := nextNode [1,5,7,9,10,11] #[a3744,a3714,a3618,a3234,a2722,a1698]
def a3776 := nextNode [6,7,9,10,11] #[a3712,a3648,a3264,a2752,a3712]
def a3777 := nextNode [0,6,7,9,10,11] #[a3776,a3713,a3649,a3265,a2753,a1729]
def a3778 := nextNode [1,6,7,9,10,11] #[a3776,a3714,a3650,a3266,a2754,a1730]
set_option maxRecDepth 100000 in
def a3779 := sealNode (nextNode [0,1,6,7,9,10,11] #[a3778,a3777,a3715,a3651,a3267,a2755,a1731]) [(816,2058),(936,-98),(1040,-3430),(1134,-144),(1176,-588),(1188,126),(1215,-216),(1260,-938),(1320,1372),(1350,1284),(1400,2254),(1500,-1680)] (by decide +kernel)
def a3780 := nextNode [2,6,7,9,10,11] #[a3776,a3716,a3652,a3268,a2756,a1732]
set_option maxRecDepth 100000 in
def a3781 := sealNode (nextNode [0,2,6,7,9,10,11] #[a3780,a3777,a3717,a3653,a3269,a2757,a1733]) [(544,14406),(624,-10976),(729,-1296),(756,-8484),(784,-4116),(792,9996),(810,8136),(840,17640),(880,-11662),(900,-12978),(1000,3430)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3782 := sealNode (nextNode [1,2,6,7,9,10,11] #[a3780,a3778,a3718,a3654,a3270,a2758,a1734]) [(416,12005),(486,1512),(504,8722),(528,-10633),(540,-7728),(560,-7889),(600,7595)] (by decide +kernel)
def a3783 := nextNode [0,1,2,6,7,9,10,11] #[a3782,a3781,a3779,a3782,a3655,a3271,a2759,a1735]
def a3784 := nextNode [3,6,7,9,10,11] #[a3776,a3720,a3656,a3272,a2760,a1736]
set_option maxRecDepth 100000 in
def a3785 := sealNode (nextNode [0,3,6,7,9,10,11] #[a3784,a3777,a3721,a3657,a3273,a2761,a1737]) [(486,216),(504,882),(540,-1218),(560,-2058),(600,1666)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3786 := sealNode (nextNode [1,3,6,7,9,10,11] #[a3784,a3778,a3722,a3658,a3274,a2762,a1738]) [(324,-252),(336,-1029),(360,833)] (by decide +kernel)
def a3787 := nextNode [0,1,3,6,7,9,10,11] #[a3786,a3785,a3779,a3786,a3659,a3275,a2763,a1739]
def a3792 := nextNode [4,6,7,9,10,11] #[a3776,a3728,a3664,a3280,a2768,a1744]
set_option maxRecDepth 100000 in
def a3793 := sealNode (nextNode [0,4,6,7,9,10,11] #[a3792,a3777,a3729,a3665,a3281,a2769,a1745]) [(324,-252),(360,1176),(400,-1372)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3794 := sealNode (nextNode [1,4,6,7,9,10,11] #[a3792,a3778,a3730,a3666,a3282,a2770,a1746]) [(216,294),(240,-686)] (by decide +kernel)
def a3795 := nextNode [0,1,4,6,7,9,10,11] #[a3794,a3793,a3779,a3794,a3667,a3283,a2771,a1747]
def a3808 := nextNode [5,6,7,9,10,11] #[a3776,a3744,a3680,a3296,a2784,a1760]
set_option maxRecDepth 100000 in
def a3809 := sealNode (nextNode [0,5,6,7,9,10,11] #[a3808,a3777,a3745,a3681,a3297,a2785,a1761]) [(216,294),(240,-686)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a3810 := sealNode (nextNode [1,5,6,7,9,10,11] #[a3808,a3778,a3746,a3682,a3298,a2786,a1762]) [(144,-343)] (by decide +kernel)
def a3811 := nextNode [0,1,5,6,7,9,10,11] #[a3810,a3809,a3779,a3810,a3683,a3299,a2787,a1763]
def a3840 := nextNode [8,9,10,11] #[a3584,a3328,a3584,a3584]
def a3841 := nextNode [0,8,9,10,11] #[a3840,a3585,a3329,a2817,a3840]
def a3842 := nextNode [1,8,9,10,11] #[a3840,a3586,a3330,a2818,a3840]
def a3843 := nextNode [0,1,8,9,10,11] #[a3842,a3841,a3587,a3331,a2819,a1795]
def a3844 := nextNode [2,8,9,10,11] #[a3840,a3588,a3332,a2820,a3840]
def a3845 := nextNode [0,2,8,9,10,11] #[a3844,a3841,a3589,a3333,a2821,a1797]
def a3848 := nextNode [3,8,9,10,11] #[a3840,a3592,a3336,a2824,a3840]
def a3849 := nextNode [0,3,8,9,10,11] #[a3848,a3841,a3593,a3337,a2825,a1801]
def a3856 := nextNode [4,8,9,10,11] #[a3840,a3600,a3344,a2832,a3840]
def a3857 := nextNode [0,4,8,9,10,11] #[a3856,a3841,a3601,a3345,a2833,a1809]
def a3872 := nextNode [5,8,9,10,11] #[a3616,a3616,a3360,a2848,a3616]
def a3873 := nextNode [0,5,8,9,10,11] #[a3872,a3841,a3617,a3361,a2849,a1825]
def a3904 := nextNode [6,8,9,10,11] #[a3840,a3648,a3392,a2880,a3840]
def a3905 := nextNode [0,6,8,9,10,11] #[a3904,a3841,a3649,a3393,a2881,a1857]
def a3906 := nextNode [1,6,8,9,10,11] #[a3904,a3842,a3650,a3394,a2882,a1858]
set_option maxRecDepth 100000 in
def a3907 := sealNode (nextNode [0,1,6,8,9,10,11] #[a3906,a3905,a3843,a3651,a3395,a2883,a1859]) [(544,-14406),(624,12691),(729,1296),(756,8652),(784,4116),(792,-10143),(810,-7884),(840,-16611),(880,8918),(900,11725),(1000,-2450)] (by decide +kernel)
def a3908 := nextNode [2,6,8,9,10,11] #[a3904,a3844,a3652,a3396,a2884,a1860]
set_option maxRecDepth 100000 in
def a3909 := sealNode (nextNode [0,2,6,8,9,10,11] #[a3908,a3905,a3845,a3653,a3397,a2885,a1861]) [(486,-216),(504,-1078),(528,1372),(540,924),(600,-490)] (by decide +kernel)
def a3912 := nextNode [3,6,8,9,10,11] #[a3904,a3848,a3656,a3400,a2888,a1864]
set_option maxRecDepth 100000 in
def a3913 := sealNode (nextNode [0,3,6,8,9,10,11] #[a3912,a3905,a3849,a3657,a3401,a2889,a1865]) [(324,252),(336,1029),(360,-833)] (by decide +kernel)
def a3920 := nextNode [4,6,8,9,10,11] #[a3904,a3856,a3664,a3408,a2896,a1872]
set_option maxRecDepth 100000 in
def a3921 := sealNode (nextNode [0,4,6,8,9,10,11] #[a3920,a3905,a3857,a3665,a3409,a2897,a1873]) [(216,-294),(240,686)] (by decide +kernel)
def a3936 := nextNode [5,6,8,9,10,11] #[a3904,a3872,a3680,a3424,a2912,a1888]
set_option maxRecDepth 100000 in
def a3937 := sealNode (nextNode [0,5,6,8,9,10,11] #[a3936,a3905,a3873,a3681,a3425,a2913,a1889]) [(144,343)] (by decide +kernel)
def a3968 := nextNode [7,8,9,10,11] #[a3840,a3712,a3456,a2944,a3840]
def a3969 := nextNode [0,7,8,9,10,11] #[a3968,a3841,a3713,a3457,a2945,a1921]
def a3970 := nextNode [1,7,8,9,10,11] #[a3968,a3842,a3714,a3458,a2946,a1922]
def a3972 := nextNode [2,7,8,9,10,11] #[a3968,a3844,a3716,a3460,a2948,a1924]
def a3976 := nextNode [3,7,8,9,10,11] #[a3968,a3848,a3720,a3464,a2952,a1928]
def a3984 := nextNode [4,7,8,9,10,11] #[a3968,a3856,a3728,a3472,a2960,a1936]
def a4000 := nextNode [5,7,8,9,10,11] #[a3968,a3872,a3744,a3488,a2976,a1952]
def a4032 := nextNode [6,7,8,9,10,11] #[a3968,a3904,a3776,a3520,a3008,a1984]
set_option maxRecDepth 100000 in
def a4033 := sealNode (nextNode [0,6,7,8,9,10,11] #[a4032,a3969,a3905,a3777,a3521,a3009,a1985]) [(544,100842),(624,-76832),(729,-7776),(756,-52920),(784,-28812),(792,61740),(810,48384),(840,108388),(880,-62426),(900,-74970),(1000,17150)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4034 := sealNode (nextNode [1,6,7,8,9,10,11] #[a4032,a3970,a3906,a3778,a3522,a3010,a1986]) [(416,84035),(486,9072),(504,53508),(528,-64827),(540,-47628),(560,-55223),(600,49735)] (by decide +kernel)
def a4035 := nextNode [0,1,6,7,8,9,10,11] #[a4034,a4033,a4034,a3907,a3779,a3523,a3011,a1987]
set_option maxRecDepth 100000 in
def a4036 := sealNode (nextNode [2,6,7,8,9,10,11] #[a4032,a3972,a3908,a3780,a3524,a3012,a1988]) [(324,-10584),(336,-52822),(352,67228),(360,45276),(400,-24010)] (by decide +kernel)
def a4037 := nextNode [0,2,6,7,8,9,10,11] #[a4036,a4033,a4036,a3909,a3781,a3525,a3013,a1989]
def a4039 := nextNode [0,1,2,6,7,8,9,10,11] #[a4037,a4037,a4035,a4037,a4037,a3783,a3527,a3015,a1991]
set_option maxRecDepth 100000 in
def a4040 := sealNode (nextNode [3,6,7,8,9,10,11] #[a4032,a3976,a3912,a3784,a3528,a3016,a1992]) [(216,12348),(224,50421),(240,-40817)] (by decide +kernel)
def a4041 := nextNode [0,3,6,7,8,9,10,11] #[a4040,a4033,a4040,a3913,a3785,a3529,a3017,a1993]
def a4043 := nextNode [0,1,3,6,7,8,9,10,11] #[a4041,a4041,a4035,a4041,a4041,a3787,a3531,a3019,a1995]
def a4047 := nextNode [0,1,2,3,6,7,8,9,10,11] #[a4043,a4043,a4043,a4039,a4043,a4043,a4043,a3535,a3023,a1999]
set_option maxRecDepth 100000 in
def a4048 := sealNode (nextNode [4,6,7,8,9,10,11] #[a4032,a3984,a3920,a3792,a3536,a3024,a2000]) [(144,-14406),(160,33614)] (by decide +kernel)
def a4049 := nextNode [0,4,6,7,8,9,10,11] #[a4048,a4033,a4048,a3921,a3793,a3537,a3025,a2001]
def a4051 := nextNode [0,1,4,6,7,8,9,10,11] #[a4049,a4049,a4035,a4049,a4049,a3795,a3539,a3027,a2003]
def a4055 := nextNode [0,1,2,4,6,7,8,9,10,11] #[a4051,a4051,a4051,a4039,a4051,a4051,a4051,a3543,a3031,a2007]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def a4063 := sealNode (nextNode [0,1,2,3,4,6,7,8,9,10,11] #[a4055,a4055,a4055,a4055,a4047,a4055,a4055,a4055,a4055,a3039,a2015]) [(18766224,-14406),(20851360,33614),(25186248,-9408),(26119072,-86436),(27984720,42532),(28890108,6048),(29960112,79576),(31386784,-96040),(32100120,-25088),(33188896,154350),(33802596,-6516),(35001477,2592),(35054544,-47628),(35666800,-10976),(36297828,19656),(36668214,-3888),(36723808,148176),(37558440,35112),(37642192,12348),(38026296,-48216),(38069616,-44100),(38773566,9072),(38832352,-211680),(38890530,-15552),(39837072,41160),(40209624,67200),(40330920,-36652),(40742460,19656),(41668425,-1080),(41731600,-31752),(42124368,-175812),(42251440,17836),(43081740,-51600),(43211700,13356),(44475561,-3456),(44542992,137340),(44677360,-47628),(45269400,-8036),(45366642,-4800),(45435424,54432),(46122804,-31032),(46298250,6420),(47046888,-38124),(47831056,-57330),(47868600,56868),(48013000,11760),(48319128,30996),(48715506,-3888),(49212603,-6480),(49287216,48384),(49417290,21168),(50407380,30172),(50519784,-24948),(51035292,-44784),(51093432,2460),(51247560,65548),(51442500,-8400),(52038207,10800),(52117104,-47520),(52195185,3024),(52274320,72576),(52925488,34398),(53465544,65142),(53687920,52430),(53965548,89976),(54128340,38172),(54680670,42768),(54908100,-27862),(55879551,-864),(55964272,72576),(56008200,-42768),(56535336,-109776),(56705880,60396),(56770480,-82600),(57820230,-73824),(57949164,-6600),(57994650,-15948),(58540482,-3888),(58607172,880),(59406160,-84672),(59781384,-1170),(59961720,-226008),(60142600,-24318),(60708648,-18480),(60756300,-73146),(60777808,38500),(60886809,-3750),(61009000,-2856),(61328124,1188),(61901658,2160),(62088390,8928),(62137125,-660),(62721945,5616),(62817040,129024),(63141876,-32580),(63599536,50568),(64194312,13788),(64244700,128280),(64387960,36036),(64438500,11428),(64849356,-1980),(65044980,62520),(65119080,-3900),(65381337,-2160),(65480464,-42768),(66148632,39312),(66323205,-6048),(66423760,43200),(66523275,-1656),(67251184,-68040),(67507000,31976),(67652010,27050),(67802868,-14688),(68142360,-56868),(68494734,9144),(68572764,-840),(68779620,-58400),(68987100,-34576),(69041250,3290),(69691050,-32472),(70157640,94176),(70207641,384),(71004843,2688),(71031576,83484),(71112496,-40500),(71383000,-29056),(71756388,-3852),(72054840,66092),(72272200,-62468),(72427446,-3040),(72645930,7800),(72807924,2592),(73387215,-3240),(73498480,-76032),(73550862,-96),(73634652,20656),(73692450,37820),(73914750,6604),(74301381,648),(74386026,672),(74414032,-108864),(75109944,-20736),(75168900,-52056),(75336520,-13068),(75876372,2764),(76105260,-67596),(76191960,3700),(76274968,-4536),(76421800,99024),(76712500,-2600),(77053284,4266),(77141064,-20960),(77228944,-6250),(77434500,37932),(77600835,3200),(77773878,-1232),(77834925,2376),(77839542,972),(78008490,-1728),(78567489,-3024),(78656994,-640),(78686608,103680),(78804495,-432),(78894270,-16848),(79194375,400),(79729320,46656),(80474940,40788),(80654392,-7884),(80717700,20880),(80722488,-168),(80814448,-22400),(81477396,-22740),(81541350,16968),(81570216,-4500),(81723180,-2052),(81816280,-38820),(81880500,-53312),(82127500,3280),(82308798,-3132),(82557090,-3780),(82651140,-4236),(83078541,-2880),(83329155,3744),(83521000,16704),(83580525,-496),(84307080,-42624),(84529575,-112),(84561400,24624),(84566416,-9408),(85357272,7776),(85454512,38750),(85614760,-378),(86155524,-22068),(86223150,-19948),(86415420,31464),(86483250,-10028),(86488380,-5130),(86676100,-2700),(87034662,2736),(87297210,14856),(87396660,3400),(87560550,1416),(87660300,23416),(87993750,-1600),(88454025,-1674),(89211213,-1184),(89416600,-60048),(89421904,57344),(90224199,-512),(90258168,46980),(90530440,-20592),(90601500,-14272),(90998586,1728),(91454220,18768),(91730100,-7440),(91834600,6560),(91927143,4800),(92309490,17656),(92515332,-8280),(92587950,-16236),(92660625,-440),(92867250,2184),(93459366,1104),(93532725,4428),(93565836,-4000),(93814875,1260),(93921750,652),(94368904,11178),(94413033,-1296),(94556176,-64800),(95331852,35262),(95728360,38610),(95803500,27952),(96092500,-1424),(96098200,20272),(96304626,-2010),(96705180,-13942),(96920824,18432),(96996900,21752),(97107400,-3000),(97289500,9678),(97498485,-2840),(97909812,-9744),(98021352,5000),(98282250,9066),(98712999,144),(98825454,416),(98903025,104),(99123570,5200),(99201375,-3408),(99500625,100),(99833877,2688),(99871464,-60480),(100135035,-1296),(100249110,3200),(101109540,-27108),(101615800,-64256),(102141270,-25324),(102369036,972),(102485656,2700),(102566100,-23388),(102572184,12416),(102875500,-19224),(102956250,1760),(103413618,720),(103531428,20660),(103843740,-14276),(103925250,-23784),(103962040,7500),(104238750,-5540),(104357500,-816),(104380731,1232),(104468859,2268),(104627248,18432),(104695605,-224),(104903370,7596),(105884415,-320),(105924280,-5184),(106203825,1288),(107005140,8640),(107243752,3240),(107450200,9720),(108246684,8640),(108331650,12258),(108338076,16488),(108461496,-26200),(108573220,-1512),(108788680,26752),(109202500,-8480),(109351242,-2808),(109437075,-2530),(109681110,-984),(109806060,-3960),(109892250,-518),(110137300,7248),(110223750,14832),(110467071,-3240),(110556250,-400),(110800305,-3240),(110926530,-16336),(111261150,7200),(111387900,-4500),(111684375,-250),(112085883,128),(113358609,256),(113401288,-29916),(113490300,4608),(113497032,-21888),(114558444,-24036),(114904020,-25548),(115034920,-32100),(115472500,21888),(115978590,-5400),(116069625,2008),(116076510,-11988),(116237212,864),(116328450,1008),(116559300,-9184),(117162045,2904),(117423306,192),(117515475,1116),(117557076,1800),(117649350,1364),(118004250,-5632),(118096875,600),(118621503,1296),(118756638,-320),(118894600,21888),(119208375,-76),(120013608,31552),(120368500,10872),(120375640,16064),(121501380,32472),(121596750,13352),(121867900,9036),(122102500,408),(122741190,18696),(123014892,9168),(123111450,15864),(123155032,-4500),(123251700,21580),(123623500,-7712),(124093750,1000),(124262775,-1400),(124270146,-432),(124411716,100),(124539870,-576),(124637625,56),(125432307,-864),(125810685,-592),(125954010,-1120),(126052875,72),(126433125,-240),(127239255,384),(127287160,5184),(128865100,-7992),(128872744,-15104),(128966250,-8672),(128973900,10272),(130077948,-6084),(130180050,-14304),(130470340,-4716),(130572750,-4984),(130721500,240),(131145021,-144),(131218750,-2400),(131405274,1044),(131801670,-6528),(131905125,348),(131951820,4100),(132453750,304),(133034265,-48),(133146585,540),(133435575,-32),(134950725,-288),(135107500,-11648),(136002244,-972),(136272136,14940),(136379100,-21616),(136790500,-7792),(137390022,-216),(137662668,-396),(137961460,-324),(138069750,6128),(138077940,5760),(138178125,-320),(138235240,-4000),(138486250,-224),(138791961,-1116),(139369230,3704),(139478625,-244),(139789650,2632),(139899375,-260),(139948900,-1650),(140058750,-288),(140481250,960),(140791365,-1656),(141216075,-432),(141376950,-2040),(142424919,-32),(143932404,-7884),(144644500,7744),(144653080,-5120),(145401102,180),(145716690,648),(146005860,-16204),(146446300,1792),(146561250,-1392),(147203595,848),(147699916,-216),(147815850,216),(147931875,264),(147940650,-2880),(148261750,128),(149037273,-48),(149207058,-48),(149324175,1204),(149774625,132),(149945250,1260),(150729579,-288),(150786328,11808),(152324964,288),(152655580,6534),(152958520,17120),(153531250,1280),(154213290,6132),(154557172,-324),(154854700,7422),(154976250,976),(155443750,1040),(155786895,1242),(156125025,36),(156134286,-72),(156312156,-2040),(156434850,8816),(156906750,1888),(157085500,1800),(157594437,112),(157727493,-324),(157907178,72),(158249910,144),(158374125,12),(159864705,160),(160655625,54),(161556780,7872),(163431268,756),(163559550,-3780),(163569252,-2304),(163755592,3200),(164368750,-1056),(164378500,2560),(165098934,168),(165228525,-768),(165596970,216),(165785620,1260),(165915750,-5284),(166416250,-528),(166783617,972),(167286735,216),(167477310,1492),(168114375,80),(169249960,-12800),(169553475,8),(171348100,-11160),(171358264,3072),(172960788,6888),(173096550,-6648),(173472250,-144),(173482540,1728),(173816500,-7832),(174725694,-216),(175104930,-504),(175242375,-194),(175252770,1728),(175452420,-320),(175971250,-48),(176891715,-552),(177425325,12),(177627450,-712),(177766875,-234),(178506250,-216),(179439975,12),(181197016,-10624),(183443260,-4356),(183587250,3424),(185315130,-5052),(185874150,-960),(186085900,-1120),(186793750,-320),(187612425,-28),(188392750,-32),(189378189,8),(190315125,-36),(192329500,6016),(194139660,960),(194713750,776),(194725300,-1536),(196392196,54),(196546350,2456),(196700625,176),(197139250,-48),(197518750,936),(198396198,12),(198551925,-36),(199150875,-48),(199377750,-48),(200420649,54),(205905700,3872),(207843636,384),(208458250,112),(209548647,-24),(210420210,-36),(210585375,124),(211461250,144),(212567355,-36),(217309708,-162),(217740952,-512),(218556250,-704),(219527154,-36),(220440220,-288),(220613250,144),(221278750,192),(221767227,-162),(222689610,-288),(225450225,-2),(229980828,-1152),(232831830,108),(233983750,-496),(235207665,108),(236185950,160),(240932296,1536),(243919060,864),(246408030,864),(247432900,256),(249462675,6),(250500250,8),(253056375,8),(261341850,-480),(273786700,-768),(277180750,-24),(280009125,-24),(281173750,-32),(311121250,96)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4064 := sealNode (nextNode [5,6,7,8,9,10,11] #[a4032,a4000,a3936,a3808,a3552,a3040,a2016]) [(96,16807)] (by decide +kernel)
def a4065 := nextNode [0,5,6,7,8,9,10,11] #[a4064,a4033,a4064,a3937,a3809,a3553,a3041,a2017]
def a4067 := nextNode [0,1,5,6,7,8,9,10,11] #[a4065,a4065,a4035,a4065,a4065,a3811,a3555,a3043,a2019]
def a4071 := nextNode [0,1,2,5,6,7,8,9,10,11] #[a4067,a4067,a4067,a4039,a4067,a4067,a4067,a3559,a3047,a2023]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def a4079 := sealNode (nextNode [0,1,2,3,5,6,7,8,9,10,11] #[a4071,a4071,a4071,a4071,a4047,a4071,a4071,a4071,a4071,a3055,a2031]) [(12510816,16807),(16790832,-1372),(18656480,-28812),(19260072,-6468),(19973408,-72030),(21400080,37044),(22535064,-714),(23334318,-2160),(23369696,37044),(24198552,-14308),(24445476,3780),(25001055,1296),(25038960,3528),(25350864,37730),(25379744,42875),(25849044,-4392),(25927020,22680),(26558048,-38416),(26806416,-51156),(26887280,31899),(27161640,-29400),(27778950,-8964),(28082912,164640),(28721160,23590),(28807800,-42728),(29650374,3456),(29695328,-132300),(30179600,31556),(30244428,-340),(30748536,27412),(30865500,16345),(31317111,-2160),(31364592,-3024),(31912400,-23324),(32212752,-93835),(32477004,-18080),(32808402,3024),(32858144,-42336),(32944860,-18168),(33604920,1980),(33679856,-22491),(34023528,42952),(34062288,69650),(34165040,735),(34295000,-4900),(34692138,-3420),(34744736,45360),(34796790,15672),(35643696,-25088),(35977032,-26238),(36085560,52962),(36453780,-19014),(36605400,15316),(37253034,-2016),(37282275,-108),(37338800,-2016),(37633167,-5184),(37690224,61656),(37803920,-84672),(38546820,21448),(38632776,-14616),(38663100,-31273),(39026988,-39168),(39071448,-100),(39793923,5760),(39854256,-36180),(39913965,2592),(39974480,53424),(40472432,22491),(40504200,28140),(40591206,-125),(40885416,53109),(41267772,47348),(41392260,28184),(41424750,622),(41814630,33048),(42094584,-1188),(42796208,30870),(42829800,-30688),(42959000,11144),(43232904,-59954),(43363320,50526),(43412720,-25375),(43587558,-344),(44032329,2700),(44099088,1728),(44215470,-38816),(44348850,-14532),(45101340,840),(45201912,-2214),(45428240,-48608),(45663156,23698),(45715176,155),(45853080,-114472),(45991400,-26733),(46027500,-760),(46460700,-51771),(46560501,-3000),(46700955,240),(46771760,2592),(46805094,448),(47282697,2160),(47336562,64),(47354384,37044),(47516625,-420),(47837592,-26972),(48036560,48580),(48284964,-25896),(48430620,3195),(48538616,3024),(48924810,-19620),(49033908,15300),(49089768,540),(49128300,65628),(49276500,13896),(49534254,-3348),(49590684,-1316),(49997493,-1536),(50073296,-34992),(50112600,-1296),(50148315,-960),(50584248,30888),(50717745,-2112),(50736840,-72744),(50794640,26700),(51368856,-43113),(51427376,-9100),(51623000,16912),(51733890,21670),(51849252,-10512),(51889950,-1250),(51893028,27),(52005660,-8496),(52378326,6912),(52437996,40),(52536330,-9792),(52596180,-16852),(52796250,2105),(53072415,1296),(53152880,53760),(53649960,75384),(53811800,-1944),(53814992,32144),(54318264,63306),(54360900,38152),(54380144,-17625),(54482120,6426),(54587000,-13316),(54872532,-1506),(55038060,26415),(55100760,26510),(55385694,-1944),(55552770,5856),(55596375,-47),(55720350,4208),(56119635,-3600),(56204720,-62208),(56288925,-1944),(56353050,13196),(56904848,-109872),(57437016,-13851),(57482100,-41916),(57610280,-6912),(57655500,864),(57658920,-13440),(58023108,1233),(58198140,-61656),(58264440,-200),(58373700,-10389),(58440200,31170),(58499091,-100),(58662500,-1700),(58969350,-6615),(59341815,2240),(59474142,-48),(59520825,1552),(59700375,740),(60172112,71280),(60401000,-11696),(60665724,-675),(60969480,42408),(61153400,-644),(61284762,380),(61539660,27891),(61676888,-324),(61725300,12642),(61773750,228),(61911500,3823),(62306244,548),(62355150,20466),(62543250,9046),(62614500,-18542),(62817363,32),(62942022,-972),(63530649,-1472),(63554568,3564),(63722295,1104),(63869000,13776),(64203084,-244),(64470120,-27384),(64664600,44880),(64998990,408),(65143932,216),(65273208,-7624),(65347568,9375),(65521500,4824),(65662245,-150),(65808666,-1064),(65883636,-11532),(65935350,-14005),(66082380,7956),(66134250,-6536),(66333750,-3210),(66480183,-2916),(66555918,1008),(66580976,-5184),(66756690,-1296),(67010625,225),(67406360,-324),(68094180,-2880),(68246024,-7290),(68377400,-42048),(68381456,29120),(68637500,-160),(68942412,-21396),(69020952,21570),(69229160,-20256),(69283500,-22704),(69492500,-2780),(69587154,1308),(69641775,95),(69645906,1026),(69797070,-144),(69935580,6540),(70297227,3720),(70509285,1872),(70589610,9208),(70802550,-4828),(70858125,-290),(71071875,-125),(71336760,2304),(71525025,1764),(72164456,8505),(72221100,648),(72225384,34768),(72307664,-33200),(72900828,27261),(72958050,816),(73120740,17532),(73204040,21690),(73261500,19700),(73482500,-1008),(73644714,-1587),(73866870,15408),(73951020,-5408),(74174100,17534),(74456250,-900),(74557665,-2148),(74782575,-48),(75486411,-288),(75631725,-8),(75660200,1296),(75664688,-9856),(75859875,-1208),(76343553,768),(76372296,-46800),(76602680,2196),(77319060,-20466),(77379750,-412),(77384340,-4716),(77552300,-270),(77706200,-26176),(78108030,-19786),(78282204,-2088),(78343650,-8174),(78432900,-13002),(78669500,-6891),(78731250,1160),(78968750,500),(79081002,864),(79143075,1494),(79171092,6000),(79472250,-9458),(79820559,752),(79887951,1620),(80009072,16512),(80061345,-128),(81000920,-5508),(81064500,-800),(81827460,7132),(82009928,8244),(82074300,-2992),(82167800,4980),(82776876,5292),(82841850,9291),(82846764,11412),(82906875,-16),(82941144,-7500),(83026580,-864),(83091750,212),(83621538,-1616),(83687175,-1861),(83873790,1040),(83939625,-1260),(84035250,44),(84288750,5282),(84474819,-1944),(84729645,-2268),(84826170,-4800),(85982600,-12000),(86718632,-17604),(86786700,4872),(86791848,-15552),(87048500,-6376),(87603516,-14276),(87867780,-19330),(87936750,-7880),(87967880,-11250),(88302500,8708),(88322157,-4),(88689510,-3288),(88759125,1506),(88764390,-9126),(88957050,576),(89026875,10),(89594505,1656),(89864775,1032),(90309375,225),(90919400,14880),(91593348,-27),(91775112,18848),(92046500,8052),(92051960,8608),(92118750,64),(92527974,60),(92912820,18510),(92985750,9820),(93193100,7476),(93266250,5440),(93372500,-48),(93472137,135),(93675015,-12),(93860910,11400),(94144050,11454),(94251300,6750),(94841901,64),(95024475,-848),(95311125,32),(95918823,-384),(95954936,432),(96934068,1008),(97144460,-81),(97337240,4656),(97707500,6816),(98354564,432),(98543900,-4869),(98621250,-6504),(98627100,9840),(98918750,-40),(99137115,-189),(99358182,96),(99471372,-2700),(99549450,-8258),(99849750,-4568),(99928125,200),(100287369,-96),(100343750,-900),(100372041,432),(100486386,480),(100868625,156),(101549976,-1280),(102808860,-1584),(103317500,-8544),(103857930,-720),(104001716,-648),(104083350,54),(104089524,3072),(104208104,6750),(104289900,-13784),(104604500,-7400),(105062958,-144),(105145425,71),(105271452,-150),(105379890,-288),(105582750,3710),(105665625,-240),(105901250,-128),(106135029,-684),(106455195,-348),(106576470,1680),(106660125,-116),(106981875,-220),(107663985,-576),(107704520,768),(109039700,540),(109046168,-4096),(110065956,-4842),(110152350,924),(110397980,-2709),(110610500,4972),(111031250,-800),(111189078,54),(111430410,432),(111517875,3),(111524490,-2394),(111651540,-6150),(112076250,-624),(112567455,560),(112662495,-405),(112907025,-16),(113124375,159),(114189075,432),(115307192,6864),(115397700,640),(116483796,144),(116736620,4320),(116828250,-316),(116835180,-2880),(116968280,6000),(117406250,960),(117927810,3814),(118020375,20),(118283550,1550),(118418300,2475),(118511250,464),(118868750,880),(119131155,864),(119389725,24),(119490525,270),(119626650,3060),(120513393,48),(122391500,-448),(122398760,3840),(123543420,5824),(123908750,-12),(123916100,4208),(124976852,324),(125074950,-2496),(125173125,-16),(125180550,2160),(125452250,64),(125693750,-636),(126252126,72),(126351225,-552),(126732375,79),(126876750,-1890),(127540413,432),(129426440,-8704),(131030900,-7596),(131133750,-80),(132264132,3060),(132367950,-4620),(132655250,-96),(132767250,-1200),(132918500,-2700),(133349139,-4),(133613766,-108),(133903770,-216),(134008875,-128),(135270135,-240),(135939375,-81),(138287996,-27),(138562424,-4800),(139081250,64),(139089500,-1920),(139699098,-6),(140280140,-1890),(140390250,2456),(140813750,-316),(141124599,-27),(141711570,-2238),(142250625,-60),(143468325,-12),(146351436,-192),(147075500,4160),(148165710,18),(148459740,480),(148898750,512),(149677605,18),(150300150,1068),(150418125,124),(151043750,324),(151833825,-18),(153320552,256),(155221220,144),(156805110,144),(157457300,1680),(158056250,240),(158748975,1),(159409250,48),(160243083,-12),(161035875,54),(166178012,-81),(166308450,-80),(167131250,-496),(167873706,-18),(168704250,72),(169586703,-81),(174227900,-128),(175867692,-576),(176387750,-4),(178047870,54),(178187625,-4),(178928750,-216),(179864685,54),(184242344,768),(186526340,432),(188429670,432),(190765575,3),(197986250,16),(199849650,-240),(209366300,-384),(211961750,-12),(214124625,-12),(237916250,48)] (by decide +kernel)
def a4095 := nextNode [0,1,2,3,4,5,6,7,8,9,10,11] #[a4079,a4079,a4079,a4079,a4079,a4063,a4079,a4079,a4079,a4079,a4079,a2047]
def a4096 := nextNode (entry := sylEntry 7) (k := 0) [12] #[]
def a4097 := nextNode [0,12] #[a4096,a4096]
def a4098 := nextNode [1,12] #[a4096,a4096]
def a4099 := nextNode [0,1,12] #[a4098,a4097,a4098]
def a4100 := nextNode (entry := sylEntry 7) (k := 1) [2,12] #[]
def a4101 := nextNode [0,2,12] #[a4100,a4097,a4100]
def a4102 := nextNode [1,2,12] #[a4100,a4098,a4100]
def a4103 := nextNode [0,1,2,12] #[a4102,a4101,a4099,a4102]
def a4104 := nextNode (entry := sylEntry 7) (k := 1) [3,12] #[]
def a4105 := nextNode [0,3,12] #[a4104,a4104,a4104]
def a4106 := nextNode [1,3,12] #[a4104,a4104,a4104]
def a4107 := nextNode [0,1,3,12] #[a4106,a4105,a4099,a4106]
def a4108 := nextNode [2,3,12] #[a4104,a4104,a4104]
def a4109 := nextNode [0,2,3,12] #[a4108,a4105,a4101,a4108]
def a4110 := nextNode [1,2,3,12] #[a4108,a4106,a4102,a4108]
def a4111 := nextNode [0,1,2,3,12] #[a4110,a4109,a4107,a4103,a4110]
def a4112 := nextNode (entry := sylEntry 7) (k := 1) [4,12] #[]
def a4113 := nextNode [0,4,12] #[a4112,a4112,a4112]
def a4114 := nextNode [1,4,12] #[a4112,a4112,a4112]
def a4115 := nextNode [0,1,4,12] #[a4114,a4113,a4114,a4114]
def a4116 := nextNode [2,4,12] #[a4112,a4112,a4112]
def a4117 := nextNode [0,2,4,12] #[a4116,a4113,a4116,a4116]
def a4118 := nextNode [1,2,4,12] #[a4116,a4114,a4116,a4116]
def a4119 := nextNode [0,1,2,4,12] #[a4118,a4117,a4115,a4103,a4118]
def a4120 := nextNode (entry := sylEntry 7) (k := 2) [3,4,12] #[]
def a4121 := nextNode [0,3,4,12] #[a4120,a4113,a4120,a4120]
def a4122 := nextNode [1,3,4,12] #[a4120,a4114,a4120,a4120]
def a4123 := nextNode [0,1,3,4,12] #[a4122,a4121,a4115,a4107,a4122]
def a4124 := nextNode [2,3,4,12] #[a4120,a4116,a4120,a4120]
def a4125 := nextNode [0,2,3,4,12] #[a4124,a4121,a4117,a4109,a4124]
def a4126 := nextNode [1,2,3,4,12] #[a4124,a4122,a4118,a4110,a4124]
def a4127 := nextNode [0,1,2,3,4,12] #[a4126,a4125,a4123,a4119,a4111,a4126]
def a4160 := nextNode [6,12] #[a4096,a4096]
def a4161 := nextNode [0,6,12] #[a4160,a4097,a4160]
def a4162 := nextNode [1,6,12] #[a4160,a4098,a4160]
def a4163 := nextNode [0,1,6,12] #[a4162,a4161,a4099,a4162]
def a4164 := nextNode [2,6,12] #[a4160,a4100,a4160]
def a4165 := nextNode [0,2,6,12] #[a4164,a4161,a4101,a4164]
def a4166 := nextNode [1,2,6,12] #[a4164,a4162,a4102,a4164]
def a4167 := nextNode [0,1,2,6,12] #[a4166,a4165,a4163,a4103,a4166]
def a4168 := nextNode [3,6,12] #[a4104,a4104,a4104]
def a4169 := nextNode [0,3,6,12] #[a4168,a4161,a4105,a4168]
def a4170 := nextNode [1,3,6,12] #[a4168,a4162,a4106,a4168]
def a4171 := nextNode [0,1,3,6,12] #[a4170,a4169,a4163,a4107,a4170]
def a4172 := nextNode [2,3,6,12] #[a4168,a4164,a4108,a4168]
def a4173 := nextNode [0,2,3,6,12] #[a4172,a4169,a4165,a4109,a4172]
def a4174 := nextNode [1,2,3,6,12] #[a4172,a4170,a4166,a4110,a4172]
def a4175 := nextNode [0,1,2,3,6,12] #[a4174,a4173,a4171,a4167,a4111,a4174]
def a4176 := nextNode [4,6,12] #[a4112,a4112,a4112]
def a4177 := nextNode [0,4,6,12] #[a4176,a4176,a4113,a4176]
def a4178 := nextNode [1,4,6,12] #[a4176,a4176,a4114,a4176]
def a4179 := nextNode [0,1,4,6,12] #[a4178,a4177,a4163,a4115,a4178]
def a4180 := nextNode [2,4,6,12] #[a4176,a4176,a4116,a4176]
def a4181 := nextNode [0,2,4,6,12] #[a4180,a4177,a4165,a4117,a4180]
def a4182 := nextNode [1,2,4,6,12] #[a4180,a4178,a4166,a4118,a4180]
def a4183 := nextNode [0,1,2,4,6,12] #[a4182,a4181,a4179,a4167,a4119,a4182]
def a4184 := nextNode [3,4,6,12] #[a4176,a4176,a4120,a4176]
def a4185 := nextNode [0,3,4,6,12] #[a4184,a4177,a4169,a4121,a4184]
def a4186 := nextNode [1,3,4,6,12] #[a4184,a4178,a4170,a4122,a4184]
def a4187 := nextNode [0,1,3,4,6,12] #[a4186,a4185,a4179,a4171,a4123,a4186]
def a4188 := nextNode [2,3,4,6,12] #[a4184,a4180,a4172,a4124,a4184]
def a4189 := nextNode [0,2,3,4,6,12] #[a4188,a4185,a4181,a4173,a4125,a4188]
def a4190 := nextNode [1,2,3,4,6,12] #[a4188,a4186,a4182,a4174,a4126,a4188]
set_option maxRecDepth 100000 in
def a4191 := sealNode (nextNode [0,1,2,3,4,6,12] #[a4190,a4189,a4187,a4183,a4175,a4127,a95]) [(416,-35),(486,-7),(504,-35),(528,35),(540,35),(560,35),(600,-35)] (by decide +kernel)
def a4224 := nextNode [7,12] #[a4096,a4096]
def a4225 := nextNode [0,7,12] #[a4224,a4097,a4224]
def a4226 := nextNode [1,7,12] #[a4224,a4098,a4224]
def a4227 := nextNode [0,1,7,12] #[a4226,a4225,a4099,a4226]
def a4228 := nextNode [2,7,12] #[a4224,a4100,a4224]
def a4229 := nextNode [0,2,7,12] #[a4228,a4225,a4101,a4228]
def a4230 := nextNode [1,2,7,12] #[a4228,a4226,a4102,a4228]
def a4231 := nextNode [0,1,2,7,12] #[a4230,a4229,a4227,a4103,a4230]
def a4232 := nextNode [3,7,12] #[a4104,a4104,a4104]
def a4233 := nextNode [0,3,7,12] #[a4232,a4225,a4105,a4232]
def a4234 := nextNode [1,3,7,12] #[a4232,a4226,a4106,a4232]
def a4235 := nextNode [0,1,3,7,12] #[a4234,a4233,a4227,a4107,a4234]
def a4236 := nextNode [2,3,7,12] #[a4232,a4228,a4108,a4232]
def a4237 := nextNode [0,2,3,7,12] #[a4236,a4233,a4229,a4109,a4236]
def a4238 := nextNode [1,2,3,7,12] #[a4236,a4234,a4230,a4110,a4236]
def a4239 := nextNode [0,1,2,3,7,12] #[a4238,a4237,a4235,a4231,a4111,a4238]
def a4240 := nextNode [4,7,12] #[a4112,a4112,a4112]
def a4241 := nextNode [0,4,7,12] #[a4240,a4240,a4113,a4240]
def a4242 := nextNode [1,4,7,12] #[a4240,a4240,a4114,a4240]
def a4243 := nextNode [0,1,4,7,12] #[a4242,a4241,a4227,a4115,a4242]
def a4244 := nextNode [2,4,7,12] #[a4240,a4240,a4116,a4240]
def a4245 := nextNode [0,2,4,7,12] #[a4244,a4241,a4229,a4117,a4244]
def a4246 := nextNode [1,2,4,7,12] #[a4244,a4242,a4230,a4118,a4244]
def a4247 := nextNode [0,1,2,4,7,12] #[a4246,a4245,a4243,a4231,a4119,a4246]
def a4248 := nextNode [3,4,7,12] #[a4240,a4240,a4120,a4240]
def a4249 := nextNode [0,3,4,7,12] #[a4248,a4241,a4233,a4121,a4248]
def a4250 := nextNode [1,3,4,7,12] #[a4248,a4242,a4234,a4122,a4248]
def a4251 := nextNode [0,1,3,4,7,12] #[a4250,a4249,a4243,a4235,a4123,a4250]
def a4252 := nextNode [2,3,4,7,12] #[a4248,a4244,a4236,a4124,a4248]
def a4253 := nextNode [0,2,3,4,7,12] #[a4252,a4249,a4245,a4237,a4125,a4252]
def a4254 := nextNode [1,2,3,4,7,12] #[a4252,a4250,a4246,a4238,a4126,a4252]
def a4288 := nextNode [6,7,12] #[a4224,a4160,a4224]
def a4289 := nextNode [0,6,7,12] #[a4288,a4225,a4161,a4288]
def a4290 := nextNode [1,6,7,12] #[a4288,a4226,a4162,a4288]
def a4291 := nextNode [0,1,6,7,12] #[a4290,a4289,a4227,a4163,a4290]
def a4292 := nextNode [2,6,7,12] #[a4288,a4228,a4164,a4288]
def a4293 := nextNode [0,2,6,7,12] #[a4292,a4289,a4229,a4165,a4292]
def a4294 := nextNode [1,2,6,7,12] #[a4292,a4290,a4230,a4166,a4292]
def a4295 := nextNode [0,1,2,6,7,12] #[a4294,a4293,a4291,a4231,a4167,a4294]
def a4296 := nextNode [3,6,7,12] #[a4288,a4232,a4168,a4288]
def a4297 := nextNode [0,3,6,7,12] #[a4296,a4289,a4233,a4169,a4296]
def a4298 := nextNode [1,3,6,7,12] #[a4296,a4290,a4234,a4170,a4296]
def a4299 := nextNode [0,1,3,6,7,12] #[a4298,a4297,a4291,a4235,a4171,a4298]
def a4300 := nextNode [2,3,6,7,12] #[a4296,a4292,a4236,a4172,a4296]
def a4301 := nextNode [0,2,3,6,7,12] #[a4300,a4297,a4293,a4237,a4173,a4300]
def a4302 := nextNode [1,2,3,6,7,12] #[a4300,a4298,a4294,a4238,a4174,a4300]
set_option maxRecDepth 100000 in
def a4303 := sealNode (nextNode [0,1,2,3,6,7,12] #[a4302,a4301,a4299,a4295,a4239,a4175,a207]) [(1404,-35),(1456,-105),(1560,105),(1764,7),(1782,-21),(1848,-119),(1890,21),(1936,112),(1960,105),(1980,119),(2100,-98),(2200,-112),(2250,-7),(2500,28)] (by decide +kernel)
def a4304 := nextNode [4,6,7,12] #[a4240,a4240,a4176,a4240]
def a4305 := nextNode [0,4,6,7,12] #[a4304,a4289,a4241,a4177,a4304]
def a4306 := nextNode [1,4,6,7,12] #[a4304,a4290,a4242,a4178,a4304]
def a4307 := nextNode [0,1,4,6,7,12] #[a4306,a4305,a4291,a4243,a4179,a4306]
def a4308 := nextNode [2,4,6,7,12] #[a4304,a4292,a4244,a4180,a4304]
def a4309 := nextNode [0,2,4,6,7,12] #[a4308,a4305,a4293,a4245,a4181,a4308]
def a4310 := nextNode [1,2,4,6,7,12] #[a4308,a4306,a4294,a4246,a4182,a4308]
set_option maxRecDepth 100000 in
def a4311 := sealNode (nextNode [0,1,2,4,6,7,12] #[a4310,a4309,a4307,a4295,a4247,a4183,a215]) [(936,-35),(1040,70),(1134,14),(1176,84),(1188,7),(1232,-84),(1260,-63),(1320,14),(1350,-7),(1400,-28),(1500,28)] (by decide +kernel)
def a4312 := nextNode [3,4,6,7,12] #[a4304,a4296,a4248,a4184,a4304]
def a4313 := nextNode [0,3,4,6,7,12] #[a4312,a4305,a4297,a4249,a4185,a4312]
def a4314 := nextNode [1,3,4,6,7,12] #[a4312,a4306,a4298,a4250,a4186,a4312]
set_option maxRecDepth 100000 in
def a4315 := sealNode (nextNode [0,1,3,4,6,7,12] #[a4314,a4313,a4307,a4299,a4251,a4187,a219]) [(624,-35),(756,-7),(792,7),(810,-7),(840,-21),(880,56),(900,35),(1000,-28)] (by decide +kernel)
def a4316 := nextNode [2,3,4,6,7,12] #[a4312,a4308,a4300,a4252,a4188,a4312]
set_option maxRecDepth 100000 in
def a4317 := sealNode (nextNode [0,2,3,4,6,7,12] #[a4316,a4313,a4309,a4301,a4253,a4189,a221]) [(416,-245),(486,-42),(504,-217),(528,217),(540,217),(560,245),(600,-231)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4318 := sealNode (nextNode [1,2,3,4,6,7,12] #[a4316,a4314,a4310,a4302,a4254,a4190,a222]) [(324,49),(336,196),(352,-196),(360,-196),(400,98)] (by decide +kernel)
def a4319 := nextNode [0,1,2,3,4,6,7,12] #[a4318,a4317,a4315,a4311,a4303,a4318,a4191,a223]
def a4352 := nextNode (entry := sylEntry 7) (k := 1) [8,12] #[]
def a4353 := nextNode [0,8,12] #[a4352,a4097,a4352]
def a4354 := nextNode [1,8,12] #[a4352,a4098,a4352]
def a4355 := nextNode [0,1,8,12] #[a4354,a4353,a4099,a4354]
def a4356 := nextNode [2,8,12] #[a4352,a4100,a4352]
def a4357 := nextNode [0,2,8,12] #[a4356,a4353,a4101,a4356]
def a4358 := nextNode [1,2,8,12] #[a4356,a4354,a4102,a4356]
def a4359 := nextNode [0,1,2,8,12] #[a4358,a4357,a4355,a4103,a4358]
def a4360 := nextNode [3,8,12] #[a4104,a4104,a4104]
def a4361 := nextNode [0,3,8,12] #[a4360,a4353,a4105,a4360]
def a4362 := nextNode [1,3,8,12] #[a4360,a4354,a4106,a4360]
def a4363 := nextNode [0,1,3,8,12] #[a4362,a4361,a4355,a4107,a4362]
def a4364 := nextNode [2,3,8,12] #[a4360,a4356,a4108,a4360]
def a4365 := nextNode [0,2,3,8,12] #[a4364,a4361,a4357,a4109,a4364]
def a4366 := nextNode [1,2,3,8,12] #[a4364,a4362,a4358,a4110,a4364]
def a4367 := nextNode [0,1,2,3,8,12] #[a4366,a4365,a4363,a4359,a4111,a4366]
def a4368 := nextNode [4,8,12] #[a4112,a4112,a4112]
def a4369 := nextNode [0,4,8,12] #[a4368,a4368,a4113,a4368]
def a4370 := nextNode [1,4,8,12] #[a4368,a4368,a4114,a4368]
def a4371 := nextNode [0,1,4,8,12] #[a4370,a4369,a4355,a4115,a4370]
def a4372 := nextNode [2,4,8,12] #[a4368,a4368,a4116,a4368]
def a4373 := nextNode [0,2,4,8,12] #[a4372,a4369,a4357,a4117,a4372]
def a4374 := nextNode [1,2,4,8,12] #[a4372,a4370,a4358,a4118,a4372]
def a4375 := nextNode [0,1,2,4,8,12] #[a4374,a4373,a4371,a4359,a4119,a4374]
def a4376 := nextNode [3,4,8,12] #[a4368,a4368,a4120,a4368]
def a4377 := nextNode [0,3,4,8,12] #[a4376,a4369,a4361,a4121,a4376]
def a4378 := nextNode [1,3,4,8,12] #[a4376,a4370,a4362,a4122,a4376]
def a4379 := nextNode [0,1,3,4,8,12] #[a4378,a4377,a4371,a4363,a4123,a4378]
def a4380 := nextNode [2,3,4,8,12] #[a4376,a4372,a4364,a4124,a4376]
def a4381 := nextNode [0,2,3,4,8,12] #[a4380,a4377,a4373,a4365,a4125,a4380]
def a4416 := nextNode [6,8,12] #[a4352,a4160,a4352]
def a4417 := nextNode [0,6,8,12] #[a4416,a4353,a4161,a4416]
def a4418 := nextNode [1,6,8,12] #[a4416,a4354,a4162,a4416]
def a4419 := nextNode [0,1,6,8,12] #[a4418,a4417,a4355,a4163,a4418]
def a4420 := nextNode [2,6,8,12] #[a4416,a4356,a4164,a4416]
def a4421 := nextNode [0,2,6,8,12] #[a4420,a4417,a4357,a4165,a4420]
def a4422 := nextNode [1,2,6,8,12] #[a4420,a4418,a4358,a4166,a4420]
def a4423 := nextNode [0,1,2,6,8,12] #[a4422,a4421,a4419,a4359,a4167,a4422]
def a4424 := nextNode [3,6,8,12] #[a4416,a4360,a4168,a4416]
def a4425 := nextNode [0,3,6,8,12] #[a4424,a4417,a4361,a4169,a4424]
def a4426 := nextNode [1,3,6,8,12] #[a4424,a4418,a4362,a4170,a4424]
def a4427 := nextNode [0,1,3,6,8,12] #[a4426,a4425,a4419,a4363,a4171,a4426]
def a4428 := nextNode [2,3,6,8,12] #[a4424,a4420,a4364,a4172,a4424]
def a4429 := nextNode [0,2,3,6,8,12] #[a4428,a4425,a4421,a4365,a4173,a4428]
def a4430 := nextNode [1,2,3,6,8,12] #[a4428,a4426,a4422,a4366,a4174,a4428]
set_option maxRecDepth 100000 in
def a4431 := sealNode (nextNode [0,1,2,3,6,8,12] #[a4430,a4429,a4427,a4423,a4367,a4175,a335]) [(936,35),(1040,-70),(1134,-14),(1176,-84),(1188,-7),(1232,84),(1260,63),(1320,-14),(1350,7),(1400,28),(1500,-28)] (by decide +kernel)
def a4432 := nextNode [4,6,8,12] #[a4368,a4368,a4176,a4368]
def a4433 := nextNode [0,4,6,8,12] #[a4432,a4417,a4369,a4177,a4432]
def a4434 := nextNode [1,4,6,8,12] #[a4432,a4418,a4370,a4178,a4432]
def a4435 := nextNode [0,1,4,6,8,12] #[a4434,a4433,a4419,a4371,a4179,a4434]
def a4436 := nextNode [2,4,6,8,12] #[a4432,a4420,a4372,a4180,a4432]
def a4437 := nextNode [0,2,4,6,8,12] #[a4436,a4433,a4421,a4373,a4181,a4436]
def a4438 := nextNode [1,2,4,6,8,12] #[a4436,a4434,a4422,a4374,a4182,a4436]
set_option maxRecDepth 100000 in
def a4439 := sealNode (nextNode [0,1,2,4,6,8,12] #[a4438,a4437,a4435,a4423,a4375,a4183,a343]) [(624,35),(756,-7),(784,-63),(792,-35),(810,7),(840,91),(900,-28)] (by decide +kernel)
def a4440 := nextNode [3,4,6,8,12] #[a4432,a4424,a4376,a4184,a4432]
def a4441 := nextNode [0,3,4,6,8,12] #[a4440,a4433,a4425,a4377,a4185,a4440]
def a4442 := nextNode [1,3,4,6,8,12] #[a4440,a4434,a4426,a4378,a4186,a4440]
set_option maxRecDepth 100000 in
def a4443 := sealNode (nextNode [0,1,3,4,6,8,12] #[a4442,a4441,a4435,a4427,a4379,a4187,a347]) [(416,245),(486,42),(504,224),(528,-245),(540,-210),(560,-203),(600,203)] (by decide +kernel)
def a4444 := nextNode [2,3,4,6,8,12] #[a4440,a4436,a4428,a4380,a4188,a4440]
set_option maxRecDepth 100000 in
def a4445 := sealNode (nextNode [0,2,3,4,6,8,12] #[a4444,a4441,a4437,a4429,a4381,a4189,a349]) [(324,-7),(336,-21),(360,21)] (by decide +kernel)
def a4480 := nextNode [7,8,12] #[a4352,a4224,a4352]
def a4481 := nextNode [0,7,8,12] #[a4480,a4353,a4225,a4480]
def a4482 := nextNode [1,7,8,12] #[a4480,a4354,a4226,a4480]
def a4483 := nextNode [0,1,7,8,12] #[a4482,a4481,a4355,a4227,a4482]
def a4484 := nextNode [2,7,8,12] #[a4480,a4356,a4228,a4480]
def a4485 := nextNode [0,2,7,8,12] #[a4484,a4481,a4357,a4229,a4484]
def a4486 := nextNode [1,2,7,8,12] #[a4484,a4482,a4358,a4230,a4484]
def a4487 := nextNode [0,1,2,7,8,12] #[a4486,a4485,a4483,a4359,a4231,a4486]
def a4488 := nextNode [3,7,8,12] #[a4480,a4360,a4232,a4480]
def a4489 := nextNode [0,3,7,8,12] #[a4488,a4481,a4361,a4233,a4488]
def a4490 := nextNode [1,3,7,8,12] #[a4488,a4482,a4362,a4234,a4488]
def a4491 := nextNode [0,1,3,7,8,12] #[a4490,a4489,a4483,a4363,a4235,a4490]
def a4492 := nextNode [2,3,7,8,12] #[a4488,a4484,a4364,a4236,a4488]
def a4493 := nextNode [0,2,3,7,8,12] #[a4492,a4489,a4485,a4365,a4237,a4492]
def a4494 := nextNode [1,2,3,7,8,12] #[a4492,a4490,a4486,a4366,a4238,a4492]
def a4496 := nextNode [4,7,8,12] #[a4368,a4368,a4240,a4368]
def a4497 := nextNode [0,4,7,8,12] #[a4496,a4481,a4369,a4241,a4496]
def a4498 := nextNode [1,4,7,8,12] #[a4496,a4482,a4370,a4242,a4496]
def a4499 := nextNode [0,1,4,7,8,12] #[a4498,a4497,a4483,a4371,a4243,a4498]
def a4500 := nextNode [2,4,7,8,12] #[a4496,a4484,a4372,a4244,a4496]
def a4501 := nextNode [0,2,4,7,8,12] #[a4500,a4497,a4485,a4373,a4245,a4500]
def a4502 := nextNode [1,2,4,7,8,12] #[a4500,a4498,a4486,a4374,a4246,a4500]
def a4504 := nextNode [3,4,7,8,12] #[a4496,a4488,a4376,a4248,a4496]
def a4505 := nextNode [0,3,4,7,8,12] #[a4504,a4497,a4489,a4377,a4249,a4504]
def a4506 := nextNode [1,3,4,7,8,12] #[a4504,a4498,a4490,a4378,a4250,a4504]
def a4508 := nextNode [2,3,4,7,8,12] #[a4504,a4500,a4492,a4380,a4252,a4504]
def a4544 := nextNode [6,7,8,12] #[a4480,a4416,a4288,a4480]
def a4545 := nextNode [0,6,7,8,12] #[a4544,a4481,a4417,a4289,a4544]
def a4546 := nextNode [1,6,7,8,12] #[a4544,a4482,a4418,a4290,a4544]
def a4547 := nextNode [0,1,6,7,8,12] #[a4546,a4545,a4483,a4419,a4291,a4546]
def a4548 := nextNode [2,6,7,8,12] #[a4544,a4484,a4420,a4292,a4544]
def a4549 := nextNode [0,2,6,7,8,12] #[a4548,a4545,a4485,a4421,a4293,a4548]
def a4550 := nextNode [1,2,6,7,8,12] #[a4548,a4546,a4486,a4422,a4294,a4548]
set_option maxRecDepth 100000 in
def a4551 := sealNode (nextNode [0,1,2,6,7,8,12] #[a4550,a4549,a4547,a4487,a4423,a4295,a455]) [(2184,105),(2340,35),(2600,-140),(2646,-28),(2744,-189),(2772,-49),(2904,-112),(2940,126),(2970,21),(3080,336),(3150,7),(3300,-84),(3500,-28)] (by decide +kernel)
def a4552 := nextNode [3,6,7,8,12] #[a4544,a4488,a4424,a4296,a4544]
def a4553 := nextNode [0,3,6,7,8,12] #[a4552,a4545,a4489,a4425,a4297,a4552]
def a4554 := nextNode [1,3,6,7,8,12] #[a4552,a4546,a4490,a4426,a4298,a4552]
set_option maxRecDepth 100000 in
def a4555 := sealNode (nextNode [0,1,3,6,7,8,12] #[a4554,a4553,a4547,a4491,a4427,a4299,a459]) [(1404,210),(1456,735),(1560,-665),(1764,-28),(1782,126),(1848,749),(1890,-112),(1936,-784),(1960,-609),(1980,-707),(2100,518),(2200,672),(2250,35),(2500,-140)] (by decide +kernel)
def a4556 := nextNode [2,3,6,7,8,12] #[a4552,a4548,a4492,a4428,a4300,a4552]
set_option maxRecDepth 100000 in
def a4557 := sealNode (nextNode [0,2,3,6,7,8,12] #[a4556,a4553,a4549,a4493,a4429,a4301,a461]) [(936,-245),(1040,490),(1134,84),(1176,525),(1188,21),(1232,-588),(1260,-371),(1320,154),(1350,-42),(1400,-196),(1500,168)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4558 := sealNode (nextNode [1,2,3,6,7,8,12] #[a4556,a4554,a4550,a4494,a4430,a4302,a462]) [(756,-98),(784,-441),(792,-196),(840,490),(880,392),(900,49),(1000,-196)] (by decide +kernel)
def a4559 := nextNode [0,1,2,3,6,7,8,12] #[a4558,a4557,a4555,a4551,a4558,a4431,a4303,a463]
def a4560 := nextNode [4,6,7,8,12] #[a4544,a4496,a4432,a4304,a4544]
def a4561 := nextNode [0,4,6,7,8,12] #[a4560,a4545,a4497,a4433,a4305,a4560]
def a4562 := nextNode [1,4,6,7,8,12] #[a4560,a4546,a4498,a4434,a4306,a4560]
set_option maxRecDepth 100000 in
def a4563 := sealNode (nextNode [0,1,4,6,7,8,12] #[a4562,a4561,a4547,a4499,a4435,a4307,a467]) [(936,210),(1040,-490),(1134,-84),(1176,-525),(1188,-42),(1232,588),(1260,378),(1320,-42),(1350,35),(1400,112),(1500,-140)] (by decide +kernel)
def a4564 := nextNode [2,4,6,7,8,12] #[a4560,a4548,a4500,a4436,a4308,a4560]
set_option maxRecDepth 100000 in
def a4565 := sealNode (nextNode [0,2,4,6,7,8,12] #[a4564,a4561,a4549,a4501,a4437,a4309,a469]) [(624,-245),(756,56),(784,441),(792,217),(810,-42),(840,-595),(900,168)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4566 := sealNode (nextNode [1,2,4,6,7,8,12] #[a4564,a4562,a4550,a4502,a4438,a4310,a470]) [(504,49),(528,-196),(540,49),(560,294),(600,-196)] (by decide +kernel)
def a4567 := nextNode [0,1,2,4,6,7,8,12] #[a4566,a4565,a4563,a4551,a4566,a4439,a4311,a471]
def a4568 := nextNode [3,4,6,7,8,12] #[a4560,a4552,a4504,a4440,a4312,a4560]
set_option maxRecDepth 100000 in
def a4569 := sealNode (nextNode [0,3,4,6,7,8,12] #[a4568,a4561,a4553,a4505,a4441,a4313,a473]) [(416,-1715),(486,-252),(504,-1393),(528,1519),(540,1295),(560,1421),(600,-1323)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4570 := sealNode (nextNode [1,3,4,6,7,8,12] #[a4568,a4562,a4554,a4506,a4442,a4314,a474]) [(324,294),(336,1225),(352,-1372),(360,-1225),(400,686)] (by decide +kernel)
def a4571 := nextNode [0,1,3,4,6,7,8,12] #[a4570,a4569,a4563,a4555,a4570,a4443,a4315,a475]
set_option maxRecDepth 100000 in
def a4572 := sealNode (nextNode [2,3,4,6,7,8,12] #[a4568,a4564,a4556,a4508,a4444,a4316,a476]) [(216,-343),(224,-1029),(240,1029)] (by decide +kernel)
def a4573 := nextNode [0,2,3,4,6,7,8,12] #[a4572,a4569,a4565,a4557,a4572,a4445,a4317,a477]
def a4575 := nextNode [0,1,2,3,4,6,7,8,12] #[a4573,a4573,a4571,a4567,a4559,a4573,a4573,a4319,a479]
def a4608 := nextNode (entry := sylEntry 7) (k := 1) [9,12] #[]
def a4609 := nextNode [0,9,12] #[a4608,a4608,a4608]
def a4610 := nextNode [1,9,12] #[a4608,a4608,a4608]
def a4611 := nextNode [0,1,9,12] #[a4610,a4609,a4099,a4610]
def a4612 := nextNode [2,9,12] #[a4608,a4608,a4608]
def a4613 := nextNode [0,2,9,12] #[a4612,a4609,a4101,a4612]
def a4614 := nextNode [1,2,9,12] #[a4612,a4610,a4102,a4612]
def a4615 := nextNode [0,1,2,9,12] #[a4614,a4613,a4611,a4103,a4614]
def a4616 := nextNode (entry := sylEntry 7) (k := 2) [3,9,12] #[]
def a4617 := nextNode [0,3,9,12] #[a4616,a4609,a4105,a4616]
def a4618 := nextNode [1,3,9,12] #[a4616,a4610,a4106,a4616]
def a4619 := nextNode [0,1,3,9,12] #[a4618,a4617,a4611,a4107,a4618]
def a4620 := nextNode [2,3,9,12] #[a4616,a4612,a4108,a4616]
def a4621 := nextNode [0,2,3,9,12] #[a4620,a4617,a4613,a4109,a4620]
def a4622 := nextNode [1,2,3,9,12] #[a4620,a4618,a4614,a4110,a4620]
def a4623 := nextNode [0,1,2,3,9,12] #[a4622,a4621,a4619,a4615,a4111,a4622]
def a4624 := nextNode (entry := sylEntry 7) (k := 2) [4,9,12] #[]
def a4625 := nextNode [0,4,9,12] #[a4624,a4624,a4113,a4624]
def a4626 := nextNode [1,4,9,12] #[a4624,a4624,a4114,a4624]
def a4627 := nextNode [0,1,4,9,12] #[a4626,a4625,a4611,a4115,a4626]
def a4628 := nextNode [2,4,9,12] #[a4624,a4624,a4116,a4624]
def a4629 := nextNode [0,2,4,9,12] #[a4628,a4625,a4613,a4117,a4628]
def a4630 := nextNode [1,2,4,9,12] #[a4628,a4626,a4614,a4118,a4628]
def a4631 := nextNode [0,1,2,4,9,12] #[a4630,a4629,a4627,a4615,a4119,a4630]
def a4632 := nextNode [3,4,9,12] #[a4624,a4624,a4120,a4624]
def a4633 := nextNode [0,3,4,9,12] #[a4632,a4625,a4617,a4121,a4632]
def a4634 := nextNode [1,3,4,9,12] #[a4632,a4626,a4618,a4122,a4632]
def a4635 := nextNode [0,1,3,4,9,12] #[a4634,a4633,a4627,a4619,a4123,a4634]
def a4672 := nextNode [6,9,12] #[a4608,a4608,a4608]
def a4673 := nextNode [0,6,9,12] #[a4672,a4609,a4161,a4672]
def a4674 := nextNode [1,6,9,12] #[a4672,a4610,a4162,a4672]
def a4675 := nextNode [0,1,6,9,12] #[a4674,a4673,a4611,a4163,a4674]
def a4676 := nextNode [2,6,9,12] #[a4672,a4612,a4164,a4672]
def a4677 := nextNode [0,2,6,9,12] #[a4676,a4673,a4613,a4165,a4676]
def a4678 := nextNode [1,2,6,9,12] #[a4676,a4674,a4614,a4166,a4676]
def a4679 := nextNode [0,1,2,6,9,12] #[a4678,a4677,a4675,a4615,a4167,a4678]
def a4680 := nextNode [3,6,9,12] #[a4672,a4616,a4168,a4672]
def a4681 := nextNode [0,3,6,9,12] #[a4680,a4673,a4617,a4169,a4680]
def a4682 := nextNode [1,3,6,9,12] #[a4680,a4674,a4618,a4170,a4680]
def a4683 := nextNode [0,1,3,6,9,12] #[a4682,a4681,a4675,a4619,a4171,a4682]
def a4684 := nextNode [2,3,6,9,12] #[a4680,a4676,a4620,a4172,a4680]
def a4685 := nextNode [0,2,3,6,9,12] #[a4684,a4681,a4677,a4621,a4173,a4684]
def a4686 := nextNode [1,2,3,6,9,12] #[a4684,a4682,a4678,a4622,a4174,a4684]
set_option maxRecDepth 100000 in
def a4687 := sealNode (nextNode [0,1,2,3,6,9,12] #[a4686,a4685,a4683,a4679,a4623,a4175,a591]) [(624,-35),(756,-7),(792,7),(810,-7),(840,-21),(880,56),(900,35),(1000,-28)] (by decide +kernel)
def a4688 := nextNode [4,6,9,12] #[a4624,a4624,a4176,a4624]
def a4689 := nextNode [0,4,6,9,12] #[a4688,a4673,a4625,a4177,a4688]
def a4690 := nextNode [1,4,6,9,12] #[a4688,a4674,a4626,a4178,a4688]
def a4691 := nextNode [0,1,4,6,9,12] #[a4690,a4689,a4675,a4627,a4179,a4690]
def a4692 := nextNode [2,4,6,9,12] #[a4688,a4676,a4628,a4180,a4688]
def a4693 := nextNode [0,2,4,6,9,12] #[a4692,a4689,a4677,a4629,a4181,a4692]
def a4694 := nextNode [1,2,4,6,9,12] #[a4692,a4690,a4678,a4630,a4182,a4692]
set_option maxRecDepth 100000 in
def a4695 := sealNode (nextNode [0,1,2,4,6,9,12] #[a4694,a4693,a4691,a4679,a4631,a4183,a599]) [(416,-245),(486,-42),(504,-224),(528,245),(540,210),(560,203),(600,-203)] (by decide +kernel)
def a4696 := nextNode [3,4,6,9,12] #[a4688,a4680,a4632,a4184,a4688]
def a4697 := nextNode [0,3,4,6,9,12] #[a4696,a4689,a4681,a4633,a4185,a4696]
def a4698 := nextNode [1,3,4,6,9,12] #[a4696,a4690,a4682,a4634,a4186,a4696]
set_option maxRecDepth 100000 in
def a4699 := sealNode (nextNode [0,1,3,4,6,9,12] #[a4698,a4697,a4691,a4683,a4635,a4187,a603]) [(324,7),(360,-28),(400,28)] (by decide +kernel)
def a4736 := nextNode [7,9,12] #[a4608,a4608,a4608]
def a4737 := nextNode [0,7,9,12] #[a4736,a4609,a4225,a4736]
def a4738 := nextNode [1,7,9,12] #[a4736,a4610,a4226,a4736]
def a4739 := nextNode [0,1,7,9,12] #[a4738,a4737,a4611,a4227,a4738]
def a4740 := nextNode [2,7,9,12] #[a4736,a4612,a4228,a4736]
def a4741 := nextNode [0,2,7,9,12] #[a4740,a4737,a4613,a4229,a4740]
def a4742 := nextNode [1,2,7,9,12] #[a4740,a4738,a4614,a4230,a4740]
def a4743 := nextNode [0,1,2,7,9,12] #[a4742,a4741,a4739,a4615,a4231,a4742]
def a4744 := nextNode [3,7,9,12] #[a4736,a4616,a4232,a4736]
def a4745 := nextNode [0,3,7,9,12] #[a4744,a4737,a4617,a4233,a4744]
def a4746 := nextNode [1,3,7,9,12] #[a4744,a4738,a4618,a4234,a4744]
def a4747 := nextNode [0,1,3,7,9,12] #[a4746,a4745,a4739,a4619,a4235,a4746]
def a4748 := nextNode [2,3,7,9,12] #[a4744,a4740,a4620,a4236,a4744]
def a4749 := nextNode [0,2,3,7,9,12] #[a4748,a4745,a4741,a4621,a4237,a4748]
def a4750 := nextNode [1,2,3,7,9,12] #[a4748,a4746,a4742,a4622,a4238,a4748]
def a4752 := nextNode [4,7,9,12] #[a4624,a4624,a4240,a4624]
def a4753 := nextNode [0,4,7,9,12] #[a4752,a4737,a4625,a4241,a4752]
def a4754 := nextNode [1,4,7,9,12] #[a4752,a4738,a4626,a4242,a4752]
def a4755 := nextNode [0,1,4,7,9,12] #[a4754,a4753,a4739,a4627,a4243,a4754]
def a4756 := nextNode [2,4,7,9,12] #[a4752,a4740,a4628,a4244,a4752]
def a4757 := nextNode [0,2,4,7,9,12] #[a4756,a4753,a4741,a4629,a4245,a4756]
def a4758 := nextNode [1,2,4,7,9,12] #[a4756,a4754,a4742,a4630,a4246,a4756]
def a4760 := nextNode [3,4,7,9,12] #[a4752,a4744,a4632,a4248,a4752]
def a4761 := nextNode [0,3,4,7,9,12] #[a4760,a4753,a4745,a4633,a4249,a4760]
def a4762 := nextNode [1,3,4,7,9,12] #[a4760,a4754,a4746,a4634,a4250,a4760]
def a4800 := nextNode [6,7,9,12] #[a4736,a4672,a4288,a4736]
def a4801 := nextNode [0,6,7,9,12] #[a4800,a4737,a4673,a4289,a4800]
def a4802 := nextNode [1,6,7,9,12] #[a4800,a4738,a4674,a4290,a4800]
def a4803 := nextNode [0,1,6,7,9,12] #[a4802,a4801,a4739,a4675,a4291,a4802]
def a4804 := nextNode [2,6,7,9,12] #[a4800,a4740,a4676,a4292,a4800]
def a4805 := nextNode [0,2,6,7,9,12] #[a4804,a4801,a4741,a4677,a4293,a4804]
def a4806 := nextNode [1,2,6,7,9,12] #[a4804,a4802,a4742,a4678,a4294,a4804]
set_option maxRecDepth 100000 in
def a4807 := sealNode (nextNode [0,1,2,6,7,9,12] #[a4806,a4805,a4803,a4743,a4679,a4295,a711]) [(1404,-210),(1456,-735),(1560,665),(1764,28),(1782,-126),(1848,-749),(1890,112),(1936,784),(1960,609),(1980,707),(2100,-518),(2200,-672),(2250,-35),(2500,140)] (by decide +kernel)
def a4808 := nextNode [3,6,7,9,12] #[a4800,a4744,a4680,a4296,a4800]
def a4809 := nextNode [0,3,6,7,9,12] #[a4808,a4801,a4745,a4681,a4297,a4808]
def a4810 := nextNode [1,3,6,7,9,12] #[a4808,a4802,a4746,a4682,a4298,a4808]
set_option maxRecDepth 100000 in
def a4811 := sealNode (nextNode [0,1,3,6,7,9,12] #[a4810,a4809,a4803,a4747,a4683,a4299,a715]) [(936,35),(1188,21),(1260,-7),(1320,-112),(1350,7),(1400,84),(1500,-28)] (by decide +kernel)
def a4812 := nextNode [2,3,6,7,9,12] #[a4808,a4804,a4748,a4684,a4300,a4808]
set_option maxRecDepth 100000 in
def a4813 := sealNode (nextNode [0,2,3,6,7,9,12] #[a4812,a4809,a4805,a4749,a4685,a4301,a717]) [(624,245),(756,42),(792,-21),(810,42),(840,105),(880,-392),(900,-217),(1000,196)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4814 := sealNode (nextNode [1,2,3,6,7,9,12] #[a4812,a4810,a4806,a4750,a4686,a4302,a718]) [(504,-49),(528,196),(540,-49),(560,-294),(600,196)] (by decide +kernel)
def a4815 := nextNode [0,1,2,3,6,7,9,12] #[a4814,a4813,a4811,a4807,a4814,a4687,a4303,a719]
def a4816 := nextNode [4,6,7,9,12] #[a4800,a4752,a4688,a4304,a4800]
def a4817 := nextNode [0,4,6,7,9,12] #[a4816,a4801,a4753,a4689,a4305,a4816]
def a4818 := nextNode [1,4,6,7,9,12] #[a4816,a4802,a4754,a4690,a4306,a4816]
set_option maxRecDepth 100000 in
def a4819 := sealNode (nextNode [0,1,4,6,7,9,12] #[a4818,a4817,a4803,a4755,a4691,a4307,a723]) [(624,245),(756,28),(792,-49),(810,42),(840,189),(880,-392),(900,-203),(1000,140)] (by decide +kernel)
def a4820 := nextNode [2,4,6,7,9,12] #[a4816,a4804,a4756,a4692,a4308,a4816]
set_option maxRecDepth 100000 in
def a4821 := sealNode (nextNode [0,2,4,6,7,9,12] #[a4820,a4817,a4805,a4757,a4693,a4309,a725]) [(416,1715),(486,252),(504,1372),(528,-1519),(540,-1302),(560,-1421),(600,1351)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4822 := sealNode (nextNode [1,2,4,6,7,9,12] #[a4820,a4818,a4806,a4758,a4694,a4310,a726]) [(324,-294),(336,-1372),(352,1372),(360,1176),(400,-490)] (by decide +kernel)
def a4823 := nextNode [0,1,2,4,6,7,9,12] #[a4822,a4821,a4819,a4807,a4822,a4695,a4311,a727]
def a4824 := nextNode [3,4,6,7,9,12] #[a4816,a4808,a4760,a4696,a4312,a4816]
set_option maxRecDepth 100000 in
def a4825 := sealNode (nextNode [0,3,4,6,7,9,12] #[a4824,a4817,a4809,a4761,a4697,a4313,a729]) [(324,-42),(360,182),(400,-196)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a4826 := sealNode (nextNode [1,3,4,6,7,9,12] #[a4824,a4818,a4810,a4762,a4698,a4314,a730]) [(216,49),(240,-98)] (by decide +kernel)
def a4827 := nextNode [0,1,3,4,6,7,9,12] #[a4826,a4825,a4819,a4811,a4826,a4699,a4315,a731]
def a4864 := nextNode [8,9,12] #[a4608,a4608,a4608]
def a4865 := nextNode [0,8,9,12] #[a4864,a4609,a4353,a4864]
def a4866 := nextNode [1,8,9,12] #[a4864,a4610,a4354,a4864]
def a4867 := nextNode [0,1,8,9,12] #[a4866,a4865,a4611,a4355,a4866]
def a4868 := nextNode [2,8,9,12] #[a4864,a4612,a4356,a4864]
def a4869 := nextNode [0,2,8,9,12] #[a4868,a4865,a4613,a4357,a4868]
def a4870 := nextNode [1,2,8,9,12] #[a4868,a4866,a4614,a4358,a4868]
def a4871 := nextNode [0,1,2,8,9,12] #[a4870,a4869,a4867,a4615,a4359,a4870]
def a4872 := nextNode [3,8,9,12] #[a4864,a4616,a4360,a4864]
def a4873 := nextNode [0,3,8,9,12] #[a4872,a4865,a4617,a4361,a4872]
def a4874 := nextNode [1,3,8,9,12] #[a4872,a4866,a4618,a4362,a4872]
def a4875 := nextNode [0,1,3,8,9,12] #[a4874,a4873,a4867,a4619,a4363,a4874]
def a4876 := nextNode [2,3,8,9,12] #[a4872,a4868,a4620,a4364,a4872]
def a4877 := nextNode [0,2,3,8,9,12] #[a4876,a4873,a4869,a4621,a4365,a4876]
def a4880 := nextNode [4,8,9,12] #[a4624,a4624,a4368,a4624]
def a4881 := nextNode [0,4,8,9,12] #[a4880,a4865,a4625,a4369,a4880]
def a4882 := nextNode [1,4,8,9,12] #[a4880,a4866,a4626,a4370,a4880]
def a4883 := nextNode [0,1,4,8,9,12] #[a4882,a4881,a4867,a4627,a4371,a4882]
def a4884 := nextNode [2,4,8,9,12] #[a4880,a4868,a4628,a4372,a4880]
def a4885 := nextNode [0,2,4,8,9,12] #[a4884,a4881,a4869,a4629,a4373,a4884]
def a4888 := nextNode [3,4,8,9,12] #[a4880,a4872,a4632,a4376,a4880]
def a4889 := nextNode [0,3,4,8,9,12] #[a4888,a4881,a4873,a4633,a4377,a4888]
def a4928 := nextNode [6,8,9,12] #[a4864,a4672,a4416,a4864]
def a4929 := nextNode [0,6,8,9,12] #[a4928,a4865,a4673,a4417,a4928]
def a4930 := nextNode [1,6,8,9,12] #[a4928,a4866,a4674,a4418,a4928]
def a4931 := nextNode [0,1,6,8,9,12] #[a4930,a4929,a4867,a4675,a4419,a4930]
def a4932 := nextNode [2,6,8,9,12] #[a4928,a4868,a4676,a4420,a4928]
def a4933 := nextNode [0,2,6,8,9,12] #[a4932,a4929,a4869,a4677,a4421,a4932]
def a4934 := nextNode [1,2,6,8,9,12] #[a4932,a4930,a4870,a4678,a4422,a4932]
set_option maxRecDepth 100000 in
def a4935 := sealNode (nextNode [0,1,2,6,8,9,12] #[a4934,a4933,a4931,a4871,a4679,a4423,a839]) [(936,210),(1040,-490),(1134,-84),(1176,-525),(1188,-42),(1232,588),(1260,378),(1320,-42),(1350,35),(1400,112),(1500,-140)] (by decide +kernel)
def a4936 := nextNode [3,6,8,9,12] #[a4928,a4872,a4680,a4424,a4928]
def a4937 := nextNode [0,3,6,8,9,12] #[a4936,a4929,a4873,a4681,a4425,a4936]
def a4938 := nextNode [1,3,6,8,9,12] #[a4936,a4930,a4874,a4682,a4426,a4936]
set_option maxRecDepth 100000 in
def a4939 := sealNode (nextNode [0,1,3,6,8,9,12] #[a4938,a4937,a4931,a4875,a4683,a4427,a843]) [(624,-245),(756,-28),(792,49),(810,-42),(840,-189),(880,392),(900,203),(1000,-140)] (by decide +kernel)
def a4940 := nextNode [2,3,6,8,9,12] #[a4936,a4932,a4876,a4684,a4428,a4936]
set_option maxRecDepth 100000 in
def a4941 := sealNode (nextNode [0,2,3,6,8,9,12] #[a4940,a4937,a4933,a4877,a4685,a4429,a845]) [(504,21),(540,7),(600,-28)] (by decide +kernel)
def a4944 := nextNode [4,6,8,9,12] #[a4928,a4880,a4688,a4432,a4928]
def a4945 := nextNode [0,4,6,8,9,12] #[a4944,a4929,a4881,a4689,a4433,a4944]
def a4946 := nextNode [1,4,6,8,9,12] #[a4944,a4930,a4882,a4690,a4434,a4944]
set_option maxRecDepth 100000 in
def a4947 := sealNode (nextNode [0,1,4,6,8,9,12] #[a4946,a4945,a4931,a4883,a4691,a4435,a851]) [(416,-1715),(486,-252),(504,-1421),(528,1715),(540,1253),(560,1127),(600,-1155)] (by decide +kernel)
def a4948 := nextNode [2,4,6,8,9,12] #[a4944,a4932,a4884,a4692,a4436,a4944]
set_option maxRecDepth 100000 in
def a4949 := sealNode (nextNode [0,2,4,6,8,9,12] #[a4948,a4945,a4933,a4885,a4693,a4437,a853]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
def a4952 := nextNode [3,4,6,8,9,12] #[a4944,a4936,a4888,a4696,a4440,a4944]
set_option maxRecDepth 100000 in
def a4953 := sealNode (nextNode [0,3,4,6,8,9,12] #[a4952,a4945,a4937,a4889,a4697,a4441,a857]) [(216,-49),(240,98)] (by decide +kernel)
def a4992 := nextNode [7,8,9,12] #[a4864,a4736,a4480,a4864]
def a4993 := nextNode [0,7,8,9,12] #[a4992,a4865,a4737,a4481,a4992]
def a4994 := nextNode [1,7,8,9,12] #[a4992,a4866,a4738,a4482,a4992]
def a4995 := nextNode [0,1,7,8,9,12] #[a4994,a4993,a4867,a4739,a4483,a4994]
def a4996 := nextNode [2,7,8,9,12] #[a4992,a4868,a4740,a4484,a4992]
def a4997 := nextNode [0,2,7,8,9,12] #[a4996,a4993,a4869,a4741,a4485,a4996]
def a4998 := nextNode [1,2,7,8,9,12] #[a4996,a4994,a4870,a4742,a4486,a4996]
def a5000 := nextNode [3,7,8,9,12] #[a4992,a4872,a4744,a4488,a4992]
def a5001 := nextNode [0,3,7,8,9,12] #[a5000,a4993,a4873,a4745,a4489,a5000]
def a5002 := nextNode [1,3,7,8,9,12] #[a5000,a4994,a4874,a4746,a4490,a5000]
def a5004 := nextNode [2,3,7,8,9,12] #[a5000,a4996,a4876,a4748,a4492,a5000]
def a5008 := nextNode [4,7,8,9,12] #[a4992,a4880,a4752,a4496,a4992]
def a5009 := nextNode [0,4,7,8,9,12] #[a5008,a4993,a4881,a4753,a4497,a5008]
def a5010 := nextNode [1,4,7,8,9,12] #[a5008,a4994,a4882,a4754,a4498,a5008]
def a5012 := nextNode [2,4,7,8,9,12] #[a5008,a4996,a4884,a4756,a4500,a5008]
def a5016 := nextNode [3,4,7,8,9,12] #[a5008,a5000,a4888,a4760,a4504,a5008]
def a5056 := nextNode [6,7,8,9,12] #[a4992,a4928,a4800,a4544,a4992]
def a5057 := nextNode [0,6,7,8,9,12] #[a5056,a4993,a4929,a4801,a4545,a5056]
def a5058 := nextNode [1,6,7,8,9,12] #[a5056,a4994,a4930,a4802,a4546,a5056]
set_option maxRecDepth 100000 in
def a5059 := sealNode (nextNode [0,1,6,7,8,9,12] #[a5058,a5057,a4995,a4931,a4803,a4547,a963]) [(1404,-1260),(1456,-5145),(1560,4165),(1764,112),(1782,-756),(1848,-4655),(1890,588),(1936,5488),(1960,3381),(1980,4179),(2100,-2702),(2200,-3920),(2250,-175),(2500,700)] (by decide +kernel)
def a5060 := nextNode [2,6,7,8,9,12] #[a5056,a4996,a4932,a4804,a4548,a5056]
set_option maxRecDepth 100000 in
def a5061 := sealNode (nextNode [0,2,6,7,8,9,12] #[a5060,a5057,a4997,a4933,a4805,a4549,a965]) [(936,1470),(1040,-3430),(1134,-504),(1176,-3234),(1188,-126),(1232,4116),(1260,2240),(1320,-686),(1350,210),(1400,784),(1500,-840)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5062 := sealNode (nextNode [1,2,6,7,8,9,12] #[a5060,a5058,a4998,a4934,a4806,a4550,a966]) [(756,588),(784,3087),(792,1176),(840,-2842),(880,-2744),(900,-245),(1000,980)] (by decide +kernel)
def a5063 := nextNode [0,1,2,6,7,8,9,12] #[a5062,a5061,a5059,a5062,a4935,a4807,a4551,a967]
def a5064 := nextNode [3,6,7,8,9,12] #[a5056,a5000,a4936,a4808,a4552,a5056]
set_option maxRecDepth 100000 in
def a5065 := sealNode (nextNode [0,3,6,7,8,9,12] #[a5064,a5057,a5001,a4937,a4809,a4553,a969]) [(624,-1715),(756,-168),(792,147),(810,-252),(840,-1029),(880,2744),(900,1253),(1000,-980)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5066 := sealNode (nextNode [1,3,6,7,8,9,12] #[a5064,a5058,a5002,a4938,a4810,a4554,a970]) [(504,196),(528,-1372),(540,294),(560,2058),(600,-1176)] (by decide +kernel)
def a5067 := nextNode [0,1,3,6,7,8,9,12] #[a5066,a5065,a5059,a5066,a4939,a4811,a4555,a971]
set_option maxRecDepth 100000 in
def a5068 := sealNode (nextNode [2,3,6,7,8,9,12] #[a5064,a5060,a5004,a4940,a4812,a4556,a972]) [(336,-1029),(360,-343),(400,1372)] (by decide +kernel)
def a5069 := nextNode [0,2,3,6,7,8,9,12] #[a5068,a5065,a5061,a5068,a4941,a4813,a4557,a973]
def a5071 := nextNode [0,1,2,3,6,7,8,9,12] #[a5069,a5069,a5067,a5063,a5069,a5069,a4815,a4559,a975]
def a5072 := nextNode [4,6,7,8,9,12] #[a5056,a5008,a4944,a4816,a4560,a5056]
set_option maxRecDepth 100000 in
def a5073 := sealNode (nextNode [0,4,6,7,8,9,12] #[a5072,a5057,a5009,a4945,a4817,a4561,a977]) [(416,-12005),(486,-1512),(504,-8722),(528,10633),(540,7728),(560,7889),(600,-7595)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5074 := sealNode (nextNode [1,4,6,7,8,9,12] #[a5072,a5058,a5010,a4946,a4818,a4562,a978]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
def a5075 := nextNode [0,1,4,6,7,8,9,12] #[a5074,a5073,a5059,a5074,a4947,a4819,a4563,a979]
set_option maxRecDepth 100000 in
def a5076 := sealNode (nextNode [2,4,6,7,8,9,12] #[a5072,a5060,a5012,a4948,a4820,a4564,a980]) [(216,-2058),(224,-7203),(240,6517)] (by decide +kernel)
def a5077 := nextNode [0,2,4,6,7,8,9,12] #[a5076,a5073,a5061,a5076,a4949,a4821,a4565,a981]
def a5079 := nextNode [0,1,2,4,6,7,8,9,12] #[a5077,a5077,a5075,a5063,a5077,a5077,a4823,a4567,a983]
set_option maxRecDepth 100000 in
def a5080 := sealNode (nextNode [3,4,6,7,8,9,12] #[a5072,a5064,a5016,a4952,a4824,a4568,a984]) [(144,2401),(160,-4802)] (by decide +kernel)
def a5081 := nextNode [0,3,4,6,7,8,9,12] #[a5080,a5073,a5065,a5080,a4953,a4825,a4569,a985]
def a5083 := nextNode [0,1,3,4,6,7,8,9,12] #[a5081,a5081,a5075,a5067,a5081,a5081,a4827,a4571,a987]
def a5087 := nextNode [0,1,2,3,4,6,7,8,9,12] #[a5083,a5083,a5083,a5079,a5071,a5083,a5083,a5083,a4575,a991]
def a5120 := nextNode (entry := sylEntry 7) (k := 1) [10,12] #[]
def a5121 := nextNode [0,10,12] #[a5120,a5120,a5120]
def a5122 := nextNode [1,10,12] #[a5120,a5120,a5120]
def a5123 := nextNode [0,1,10,12] #[a5122,a5121,a5122,a5122]
def a5124 := nextNode [2,10,12] #[a5120,a5120,a5120]
def a5125 := nextNode [0,2,10,12] #[a5124,a5121,a5124,a5124]
def a5126 := nextNode [1,2,10,12] #[a5124,a5122,a5124,a5124]
def a5127 := nextNode [0,1,2,10,12] #[a5126,a5125,a5123,a4103,a5126]
def a5128 := nextNode (entry := sylEntry 7) (k := 2) [3,10,12] #[]
def a5129 := nextNode [0,3,10,12] #[a5128,a5121,a5128,a5128]
def a5130 := nextNode [1,3,10,12] #[a5128,a5122,a5128,a5128]
def a5131 := nextNode [0,1,3,10,12] #[a5130,a5129,a5123,a4107,a5130]
def a5132 := nextNode [2,3,10,12] #[a5128,a5124,a5128,a5128]
def a5133 := nextNode [0,2,3,10,12] #[a5132,a5129,a5125,a4109,a5132]
def a5134 := nextNode [1,2,3,10,12] #[a5132,a5130,a5126,a4110,a5132]
def a5135 := nextNode [0,1,2,3,10,12] #[a5134,a5133,a5131,a5127,a4111,a5134]
def a5136 := nextNode (entry := sylEntry 7) (k := 2) [4,10,12] #[]
def a5137 := nextNode [0,4,10,12] #[a5136,a5136,a5136,a5136]
def a5138 := nextNode [1,4,10,12] #[a5136,a5136,a5136,a5136]
def a5139 := nextNode [0,1,4,10,12] #[a5138,a5137,a5123,a4115,a5138]
def a5140 := nextNode [2,4,10,12] #[a5136,a5136,a5136,a5136]
def a5141 := nextNode [0,2,4,10,12] #[a5140,a5137,a5125,a4117,a5140]
def a5142 := nextNode [1,2,4,10,12] #[a5140,a5138,a5126,a4118,a5140]
def a5143 := nextNode [0,1,2,4,10,12] #[a5142,a5141,a5139,a5127,a4119,a5142]
def a5184 := nextNode [6,10,12] #[a5120,a5120,a5120]
def a5185 := nextNode [0,6,10,12] #[a5184,a5121,a5184,a5184]
def a5186 := nextNode [1,6,10,12] #[a5184,a5122,a5184,a5184]
def a5187 := nextNode [0,1,6,10,12] #[a5186,a5185,a5123,a4163,a5186]
def a5188 := nextNode [2,6,10,12] #[a5184,a5124,a5184,a5184]
def a5189 := nextNode [0,2,6,10,12] #[a5188,a5185,a5125,a4165,a5188]
def a5190 := nextNode [1,2,6,10,12] #[a5188,a5186,a5126,a4166,a5188]
def a5191 := nextNode [0,1,2,6,10,12] #[a5190,a5189,a5187,a5127,a4167,a5190]
def a5192 := nextNode [3,6,10,12] #[a5184,a5128,a5184,a5184]
def a5193 := nextNode [0,3,6,10,12] #[a5192,a5185,a5129,a4169,a5192]
def a5194 := nextNode [1,3,6,10,12] #[a5192,a5186,a5130,a4170,a5192]
def a5195 := nextNode [0,1,3,6,10,12] #[a5194,a5193,a5187,a5131,a4171,a5194]
def a5196 := nextNode [2,3,6,10,12] #[a5192,a5188,a5132,a4172,a5192]
def a5197 := nextNode [0,2,3,6,10,12] #[a5196,a5193,a5189,a5133,a4173,a5196]
def a5198 := nextNode [1,2,3,6,10,12] #[a5196,a5194,a5190,a5134,a4174,a5196]
set_option maxRecDepth 100000 in
def a5199 := sealNode (nextNode [0,1,2,3,6,10,12] #[a5198,a5197,a5195,a5191,a5135,a4175,a1103]) [(416,245),(486,42),(504,217),(528,-217),(540,-217),(560,-245),(600,231)] (by decide +kernel)
def a5200 := nextNode [4,6,10,12] #[a5136,a5136,a5136,a5136]
def a5201 := nextNode [0,4,6,10,12] #[a5200,a5185,a5137,a4177,a5200]
def a5202 := nextNode [1,4,6,10,12] #[a5200,a5186,a5138,a4178,a5200]
def a5203 := nextNode [0,1,4,6,10,12] #[a5202,a5201,a5187,a5139,a4179,a5202]
def a5204 := nextNode [2,4,6,10,12] #[a5200,a5188,a5140,a4180,a5200]
def a5205 := nextNode [0,2,4,6,10,12] #[a5204,a5201,a5189,a5141,a4181,a5204]
def a5206 := nextNode [1,2,4,6,10,12] #[a5204,a5202,a5190,a5142,a4182,a5204]
set_option maxRecDepth 100000 in
def a5207 := sealNode (nextNode [0,1,2,4,6,10,12] #[a5206,a5205,a5203,a5191,a5143,a4183,a1111]) [(324,-7),(336,-21),(360,21)] (by decide +kernel)
def a5248 := nextNode [7,10,12] #[a5120,a5120,a5120]
def a5249 := nextNode [0,7,10,12] #[a5248,a5121,a5248,a5248]
def a5250 := nextNode [1,7,10,12] #[a5248,a5122,a5248,a5248]
def a5251 := nextNode [0,1,7,10,12] #[a5250,a5249,a5123,a4227,a5250]
def a5252 := nextNode [2,7,10,12] #[a5248,a5124,a5248,a5248]
def a5253 := nextNode [0,2,7,10,12] #[a5252,a5249,a5125,a4229,a5252]
def a5254 := nextNode [1,2,7,10,12] #[a5252,a5250,a5126,a4230,a5252]
def a5255 := nextNode [0,1,2,7,10,12] #[a5254,a5253,a5251,a5127,a4231,a5254]
def a5256 := nextNode [3,7,10,12] #[a5248,a5128,a5248,a5248]
def a5257 := nextNode [0,3,7,10,12] #[a5256,a5249,a5129,a4233,a5256]
def a5258 := nextNode [1,3,7,10,12] #[a5256,a5250,a5130,a4234,a5256]
def a5259 := nextNode [0,1,3,7,10,12] #[a5258,a5257,a5251,a5131,a4235,a5258]
def a5260 := nextNode [2,3,7,10,12] #[a5256,a5252,a5132,a4236,a5256]
def a5261 := nextNode [0,2,3,7,10,12] #[a5260,a5257,a5253,a5133,a4237,a5260]
def a5262 := nextNode [1,2,3,7,10,12] #[a5260,a5258,a5254,a5134,a4238,a5260]
def a5264 := nextNode [4,7,10,12] #[a5136,a5136,a5136,a5136]
def a5265 := nextNode [0,4,7,10,12] #[a5264,a5249,a5137,a4241,a5264]
def a5266 := nextNode [1,4,7,10,12] #[a5264,a5250,a5138,a4242,a5264]
def a5267 := nextNode [0,1,4,7,10,12] #[a5266,a5265,a5251,a5139,a4243,a5266]
def a5268 := nextNode [2,4,7,10,12] #[a5264,a5252,a5140,a4244,a5264]
def a5269 := nextNode [0,2,4,7,10,12] #[a5268,a5265,a5253,a5141,a4245,a5268]
def a5270 := nextNode [1,2,4,7,10,12] #[a5268,a5266,a5254,a5142,a4246,a5268]
def a5312 := nextNode [6,7,10,12] #[a5248,a5184,a5248,a5248]
def a5313 := nextNode [0,6,7,10,12] #[a5312,a5249,a5185,a4289,a5312]
def a5314 := nextNode [1,6,7,10,12] #[a5312,a5250,a5186,a4290,a5312]
def a5315 := nextNode [0,1,6,7,10,12] #[a5314,a5313,a5251,a5187,a4291,a5314]
def a5316 := nextNode [2,6,7,10,12] #[a5312,a5252,a5188,a4292,a5312]
def a5317 := nextNode [0,2,6,7,10,12] #[a5316,a5313,a5253,a5189,a4293,a5316]
def a5318 := nextNode [1,2,6,7,10,12] #[a5316,a5314,a5254,a5190,a4294,a5316]
set_option maxRecDepth 100000 in
def a5319 := sealNode (nextNode [0,1,2,6,7,10,12] #[a5318,a5317,a5315,a5255,a5191,a4295,a1223]) [(936,-245),(1040,490),(1134,84),(1176,525),(1188,21),(1232,-588),(1260,-371),(1320,154),(1350,-42),(1400,-196),(1500,168)] (by decide +kernel)
def a5320 := nextNode [3,6,7,10,12] #[a5312,a5256,a5192,a4296,a5312]
def a5321 := nextNode [0,3,6,7,10,12] #[a5320,a5313,a5257,a5193,a4297,a5320]
def a5322 := nextNode [1,3,6,7,10,12] #[a5320,a5314,a5258,a5194,a4298,a5320]
set_option maxRecDepth 100000 in
def a5323 := sealNode (nextNode [0,1,3,6,7,10,12] #[a5322,a5321,a5315,a5259,a5195,a4299,a1227]) [(624,-245),(756,-42),(792,21),(810,-42),(840,-105),(880,392),(900,217),(1000,-196)] (by decide +kernel)
def a5324 := nextNode [2,3,6,7,10,12] #[a5320,a5316,a5260,a5196,a4300,a5320]
set_option maxRecDepth 100000 in
def a5325 := sealNode (nextNode [0,2,3,6,7,10,12] #[a5324,a5321,a5317,a5261,a5197,a4301,a1229]) [(416,-1715),(486,-252),(504,-1344),(528,1323),(540,1344),(560,1715),(600,-1519)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5326 := sealNode (nextNode [1,2,3,6,7,10,12] #[a5324,a5322,a5318,a5262,a5198,a4302,a1230]) [(324,294),(336,1225),(352,-1372),(360,-1225),(400,686)] (by decide +kernel)
def a5327 := nextNode [0,1,2,3,6,7,10,12] #[a5326,a5325,a5323,a5319,a5326,a5199,a4303,a1231]
def a5328 := nextNode [4,6,7,10,12] #[a5312,a5264,a5200,a4304,a5312]
def a5329 := nextNode [0,4,6,7,10,12] #[a5328,a5313,a5265,a5201,a4305,a5328]
def a5330 := nextNode [1,4,6,7,10,12] #[a5328,a5314,a5266,a5202,a4306,a5328]
set_option maxRecDepth 100000 in
def a5331 := sealNode (nextNode [0,1,4,6,7,10,12] #[a5330,a5329,a5315,a5267,a5203,a4307,a1235]) [(504,21),(540,7),(600,-28)] (by decide +kernel)
def a5332 := nextNode [2,4,6,7,10,12] #[a5328,a5316,a5268,a5204,a4308,a5328]
set_option maxRecDepth 100000 in
def a5333 := sealNode (nextNode [0,2,4,6,7,10,12] #[a5332,a5329,a5317,a5269,a5205,a4309,a1237]) [(324,42),(336,147),(360,-133)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5334 := sealNode (nextNode [1,2,4,6,7,10,12] #[a5332,a5330,a5318,a5270,a5206,a4310,a1238]) [(216,-49),(240,98)] (by decide +kernel)
def a5335 := nextNode [0,1,2,4,6,7,10,12] #[a5334,a5333,a5331,a5319,a5334,a5207,a4311,a1239]
def a5376 := nextNode [8,10,12] #[a5120,a5120,a5120]
def a5377 := nextNode [0,8,10,12] #[a5376,a5121,a5376,a5376]
def a5378 := nextNode [1,8,10,12] #[a5376,a5122,a5376,a5376]
def a5379 := nextNode [0,1,8,10,12] #[a5378,a5377,a5123,a4355,a5378]
def a5380 := nextNode [2,8,10,12] #[a5376,a5124,a5376,a5376]
def a5381 := nextNode [0,2,8,10,12] #[a5380,a5377,a5125,a4357,a5380]
def a5382 := nextNode [1,2,8,10,12] #[a5380,a5378,a5126,a4358,a5380]
def a5383 := nextNode [0,1,2,8,10,12] #[a5382,a5381,a5379,a5127,a4359,a5382]
def a5384 := nextNode [3,8,10,12] #[a5376,a5128,a5376,a5376]
def a5385 := nextNode [0,3,8,10,12] #[a5384,a5377,a5129,a4361,a5384]
def a5386 := nextNode [1,3,8,10,12] #[a5384,a5378,a5130,a4362,a5384]
def a5387 := nextNode [0,1,3,8,10,12] #[a5386,a5385,a5379,a5131,a4363,a5386]
def a5388 := nextNode [2,3,8,10,12] #[a5384,a5380,a5132,a4364,a5384]
def a5389 := nextNode [0,2,3,8,10,12] #[a5388,a5385,a5381,a5133,a4365,a5388]
def a5392 := nextNode [4,8,10,12] #[a5136,a5136,a5136,a5136]
def a5393 := nextNode [0,4,8,10,12] #[a5392,a5377,a5137,a4369,a5392]
def a5394 := nextNode [1,4,8,10,12] #[a5392,a5378,a5138,a4370,a5392]
def a5395 := nextNode [0,1,4,8,10,12] #[a5394,a5393,a5379,a5139,a4371,a5394]
def a5396 := nextNode [2,4,8,10,12] #[a5392,a5380,a5140,a4372,a5392]
def a5397 := nextNode [0,2,4,8,10,12] #[a5396,a5393,a5381,a5141,a4373,a5396]
def a5440 := nextNode [6,8,10,12] #[a5376,a5184,a5376,a5376]
def a5441 := nextNode [0,6,8,10,12] #[a5440,a5377,a5185,a4417,a5440]
def a5442 := nextNode [1,6,8,10,12] #[a5440,a5378,a5186,a4418,a5440]
def a5443 := nextNode [0,1,6,8,10,12] #[a5442,a5441,a5379,a5187,a4419,a5442]
def a5444 := nextNode [2,6,8,10,12] #[a5440,a5380,a5188,a4420,a5440]
def a5445 := nextNode [0,2,6,8,10,12] #[a5444,a5441,a5381,a5189,a4421,a5444]
def a5446 := nextNode [1,2,6,8,10,12] #[a5444,a5442,a5382,a5190,a4422,a5444]
set_option maxRecDepth 100000 in
def a5447 := sealNode (nextNode [0,1,2,6,8,10,12] #[a5446,a5445,a5443,a5383,a5191,a4423,a1351]) [(624,245),(756,-56),(784,-441),(792,-217),(810,42),(840,595),(900,-168)] (by decide +kernel)
def a5448 := nextNode [3,6,8,10,12] #[a5440,a5384,a5192,a4424,a5440]
def a5449 := nextNode [0,3,6,8,10,12] #[a5448,a5441,a5385,a5193,a4425,a5448]
def a5450 := nextNode [1,3,6,8,10,12] #[a5448,a5442,a5386,a5194,a4426,a5448]
set_option maxRecDepth 100000 in
def a5451 := sealNode (nextNode [0,1,3,6,8,10,12] #[a5450,a5449,a5443,a5387,a5195,a4427,a1355]) [(416,1715),(486,252),(504,1372),(528,-1519),(540,-1302),(560,-1421),(600,1351)] (by decide +kernel)
def a5452 := nextNode [2,3,6,8,10,12] #[a5448,a5444,a5388,a5196,a4428,a5448]
set_option maxRecDepth 100000 in
def a5453 := sealNode (nextNode [0,2,3,6,8,10,12] #[a5452,a5449,a5445,a5389,a5197,a4429,a1357]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
def a5456 := nextNode [4,6,8,10,12] #[a5440,a5392,a5200,a4432,a5440]
def a5457 := nextNode [0,4,6,8,10,12] #[a5456,a5441,a5393,a5201,a4433,a5456]
def a5458 := nextNode [1,4,6,8,10,12] #[a5456,a5442,a5394,a5202,a4434,a5456]
set_option maxRecDepth 100000 in
def a5459 := sealNode (nextNode [0,1,4,6,8,10,12] #[a5458,a5457,a5443,a5395,a5203,a4435,a1363]) [(324,-42),(336,-147),(360,133)] (by decide +kernel)
def a5460 := nextNode [2,4,6,8,10,12] #[a5456,a5444,a5396,a5204,a4436,a5456]
set_option maxRecDepth 100000 in
def a5461 := sealNode (nextNode [0,2,4,6,8,10,12] #[a5460,a5457,a5445,a5397,a5205,a4437,a1365]) [(216,7)] (by decide +kernel)
def a5504 := nextNode [7,8,10,12] #[a5376,a5248,a5376,a5376]
def a5505 := nextNode [0,7,8,10,12] #[a5504,a5377,a5249,a4481,a5504]
def a5506 := nextNode [1,7,8,10,12] #[a5504,a5378,a5250,a4482,a5504]
def a5507 := nextNode [0,1,7,8,10,12] #[a5506,a5505,a5379,a5251,a4483,a5506]
def a5508 := nextNode [2,7,8,10,12] #[a5504,a5380,a5252,a4484,a5504]
def a5509 := nextNode [0,2,7,8,10,12] #[a5508,a5505,a5381,a5253,a4485,a5508]
def a5510 := nextNode [1,2,7,8,10,12] #[a5508,a5506,a5382,a5254,a4486,a5508]
def a5512 := nextNode [3,7,8,10,12] #[a5504,a5384,a5256,a4488,a5504]
def a5513 := nextNode [0,3,7,8,10,12] #[a5512,a5505,a5385,a5257,a4489,a5512]
def a5514 := nextNode [1,3,7,8,10,12] #[a5512,a5506,a5386,a5258,a4490,a5512]
def a5516 := nextNode [2,3,7,8,10,12] #[a5512,a5508,a5388,a5260,a4492,a5512]
def a5520 := nextNode [4,7,8,10,12] #[a5504,a5392,a5264,a4496,a5504]
def a5521 := nextNode [0,4,7,8,10,12] #[a5520,a5505,a5393,a5265,a4497,a5520]
def a5522 := nextNode [1,4,7,8,10,12] #[a5520,a5506,a5394,a5266,a4498,a5520]
def a5524 := nextNode [2,4,7,8,10,12] #[a5520,a5508,a5396,a5268,a4500,a5520]
def a5568 := nextNode [6,7,8,10,12] #[a5504,a5440,a5312,a4544,a5504]
def a5569 := nextNode [0,6,7,8,10,12] #[a5568,a5505,a5441,a5313,a4545,a5568]
def a5570 := nextNode [1,6,7,8,10,12] #[a5568,a5506,a5442,a5314,a4546,a5568]
set_option maxRecDepth 100000 in
def a5571 := sealNode (nextNode [0,1,6,7,8,10,12] #[a5570,a5569,a5507,a5443,a5315,a4547,a1475]) [(936,-1470),(1040,3430),(1134,504),(1176,3234),(1188,126),(1232,-4116),(1260,-2240),(1320,686),(1350,-210),(1400,-784),(1500,840)] (by decide +kernel)
def a5572 := nextNode [2,6,7,8,10,12] #[a5568,a5508,a5444,a5316,a4548,a5568]
set_option maxRecDepth 100000 in
def a5573 := sealNode (nextNode [0,2,6,7,8,10,12] #[a5572,a5569,a5509,a5445,a5317,a4549,a1477]) [(624,1715),(756,-420),(784,-3087),(792,-1323),(810,252),(840,3871),(900,-1008)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5574 := sealNode (nextNode [1,2,6,7,8,10,12] #[a5572,a5570,a5510,a5446,a5318,a4550,a1478]) [(504,-196),(528,1372),(540,-294),(560,-2058),(600,1176)] (by decide +kernel)
def a5575 := nextNode [0,1,2,6,7,8,10,12] #[a5574,a5573,a5571,a5574,a5447,a5319,a4551,a1479]
def a5576 := nextNode [3,6,7,8,10,12] #[a5568,a5512,a5448,a5320,a4552,a5568]
set_option maxRecDepth 100000 in
def a5577 := sealNode (nextNode [0,3,6,7,8,10,12] #[a5576,a5569,a5513,a5449,a5321,a4553,a1481]) [(416,12005),(486,1512),(504,8526),(528,-9261),(540,-8022),(560,-9947),(600,8771)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5578 := sealNode (nextNode [1,3,6,7,8,10,12] #[a5576,a5570,a5514,a5450,a5322,a4554,a1482]) [(324,-1764),(336,-7546),(352,9604),(360,7644),(400,-4802)] (by decide +kernel)
def a5579 := nextNode [0,1,3,6,7,8,10,12] #[a5578,a5577,a5571,a5578,a5451,a5323,a4555,a1483]
set_option maxRecDepth 100000 in
def a5580 := sealNode (nextNode [2,3,6,7,8,10,12] #[a5576,a5572,a5516,a5452,a5324,a4556,a1484]) [(216,2058),(224,7203),(240,-6517)] (by decide +kernel)
def a5581 := nextNode [0,2,3,6,7,8,10,12] #[a5580,a5577,a5573,a5580,a5453,a5325,a4557,a1485]
def a5583 := nextNode [0,1,2,3,6,7,8,10,12] #[a5581,a5581,a5579,a5575,a5581,a5581,a5327,a4559,a1487]
def a5584 := nextNode [4,6,7,8,10,12] #[a5568,a5520,a5456,a5328,a4560,a5568]
set_option maxRecDepth 100000 in
def a5585 := sealNode (nextNode [0,4,6,7,8,10,12] #[a5584,a5569,a5521,a5457,a5329,a4561,a1489]) [(324,-252),(336,-1029),(360,833)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5586 := sealNode (nextNode [1,4,6,7,8,10,12] #[a5584,a5570,a5522,a5458,a5330,a4562,a1490]) [(216,294),(240,-686)] (by decide +kernel)
def a5587 := nextNode [0,1,4,6,7,8,10,12] #[a5586,a5585,a5571,a5586,a5459,a5331,a4563,a1491]
set_option maxRecDepth 100000 in
def a5588 := sealNode (nextNode [2,4,6,7,8,10,12] #[a5584,a5572,a5524,a5460,a5332,a4564,a1492]) [(144,-343)] (by decide +kernel)
def a5589 := nextNode [0,2,4,6,7,8,10,12] #[a5588,a5585,a5573,a5588,a5461,a5333,a4565,a1493]
def a5591 := nextNode [0,1,2,4,6,7,8,10,12] #[a5589,a5589,a5587,a5575,a5589,a5589,a5335,a4567,a1495]
def a5632 := nextNode (entry := sylEntry 7) (k := 2) [9,10,12] #[]
def a5633 := nextNode [0,9,10,12] #[a5632,a5121,a5632,a5632]
def a5634 := nextNode [1,9,10,12] #[a5632,a5122,a5632,a5632]
def a5635 := nextNode [0,1,9,10,12] #[a5634,a5633,a5123,a4611,a5634]
def a5636 := nextNode [2,9,10,12] #[a5632,a5124,a5632,a5632]
def a5637 := nextNode [0,2,9,10,12] #[a5636,a5633,a5125,a4613,a5636]
def a5638 := nextNode [1,2,9,10,12] #[a5636,a5634,a5126,a4614,a5636]
def a5639 := nextNode [0,1,2,9,10,12] #[a5638,a5637,a5635,a5127,a4615,a5638]
def a5640 := nextNode [3,9,10,12] #[a5632,a5128,a5632,a5632]
def a5641 := nextNode [0,3,9,10,12] #[a5640,a5633,a5129,a4617,a5640]
def a5642 := nextNode [1,3,9,10,12] #[a5640,a5634,a5130,a4618,a5640]
def a5643 := nextNode [0,1,3,9,10,12] #[a5642,a5641,a5635,a5131,a4619,a5642]
def a5648 := nextNode [4,9,10,12] #[a5136,a5136,a5136,a5136]
def a5649 := nextNode [0,4,9,10,12] #[a5648,a5633,a5137,a4625,a5648]
def a5650 := nextNode [1,4,9,10,12] #[a5648,a5634,a5138,a4626,a5648]
def a5651 := nextNode [0,1,4,9,10,12] #[a5650,a5649,a5635,a5139,a4627,a5650]
def a5696 := nextNode [6,9,10,12] #[a5632,a5184,a5632,a5632]
def a5697 := nextNode [0,6,9,10,12] #[a5696,a5633,a5185,a4673,a5696]
def a5698 := nextNode [1,6,9,10,12] #[a5696,a5634,a5186,a4674,a5696]
def a5699 := nextNode [0,1,6,9,10,12] #[a5698,a5697,a5635,a5187,a4675,a5698]
def a5700 := nextNode [2,6,9,10,12] #[a5696,a5636,a5188,a4676,a5696]
def a5701 := nextNode [0,2,6,9,10,12] #[a5700,a5697,a5637,a5189,a4677,a5700]
def a5702 := nextNode [1,2,6,9,10,12] #[a5700,a5698,a5638,a5190,a4678,a5700]
set_option maxRecDepth 100000 in
def a5703 := sealNode (nextNode [0,1,2,6,9,10,12] #[a5702,a5701,a5699,a5639,a5191,a4679,a1607]) [(416,-1715),(486,-252),(504,-1393),(528,1519),(540,1295),(560,1421),(600,-1323)] (by decide +kernel)
def a5704 := nextNode [3,6,9,10,12] #[a5696,a5640,a5192,a4680,a5696]
def a5705 := nextNode [0,3,6,9,10,12] #[a5704,a5697,a5641,a5193,a4681,a5704]
def a5706 := nextNode [1,3,6,9,10,12] #[a5704,a5698,a5642,a5194,a4682,a5704]
set_option maxRecDepth 100000 in
def a5707 := sealNode (nextNode [0,1,3,6,9,10,12] #[a5706,a5705,a5699,a5643,a5195,a4683,a1611]) [(324,42),(360,-182),(400,196)] (by decide +kernel)
def a5712 := nextNode [4,6,9,10,12] #[a5696,a5648,a5200,a4688,a5696]
def a5713 := nextNode [0,4,6,9,10,12] #[a5712,a5697,a5649,a5201,a4689,a5712]
def a5714 := nextNode [1,4,6,9,10,12] #[a5712,a5698,a5650,a5202,a4690,a5712]
set_option maxRecDepth 100000 in
def a5715 := sealNode (nextNode [0,1,4,6,9,10,12] #[a5714,a5713,a5699,a5651,a5203,a4691,a1619]) [(216,-49),(240,98)] (by decide +kernel)
def a5760 := nextNode [7,9,10,12] #[a5632,a5248,a5632,a5632]
def a5761 := nextNode [0,7,9,10,12] #[a5760,a5633,a5249,a4737,a5760]
def a5762 := nextNode [1,7,9,10,12] #[a5760,a5634,a5250,a4738,a5760]
def a5763 := nextNode [0,1,7,9,10,12] #[a5762,a5761,a5635,a5251,a4739,a5762]
def a5764 := nextNode [2,7,9,10,12] #[a5760,a5636,a5252,a4740,a5760]
def a5765 := nextNode [0,2,7,9,10,12] #[a5764,a5761,a5637,a5253,a4741,a5764]
def a5766 := nextNode [1,2,7,9,10,12] #[a5764,a5762,a5638,a5254,a4742,a5764]
def a5768 := nextNode [3,7,9,10,12] #[a5760,a5640,a5256,a4744,a5760]
def a5769 := nextNode [0,3,7,9,10,12] #[a5768,a5761,a5641,a5257,a4745,a5768]
def a5770 := nextNode [1,3,7,9,10,12] #[a5768,a5762,a5642,a5258,a4746,a5768]
def a5776 := nextNode [4,7,9,10,12] #[a5760,a5648,a5264,a4752,a5760]
def a5777 := nextNode [0,4,7,9,10,12] #[a5776,a5761,a5649,a5265,a4753,a5776]
def a5778 := nextNode [1,4,7,9,10,12] #[a5776,a5762,a5650,a5266,a4754,a5776]
def a5824 := nextNode [6,7,9,10,12] #[a5760,a5696,a5312,a4800,a5760]
def a5825 := nextNode [0,6,7,9,10,12] #[a5824,a5761,a5697,a5313,a4801,a5824]
def a5826 := nextNode [1,6,7,9,10,12] #[a5824,a5762,a5698,a5314,a4802,a5824]
set_option maxRecDepth 100000 in
def a5827 := sealNode (nextNode [0,1,6,7,9,10,12] #[a5826,a5825,a5763,a5699,a5315,a4803,a1731]) [(624,-1715),(756,-168),(792,147),(810,-252),(840,-1029),(880,2744),(900,1253),(1000,-980)] (by decide +kernel)
def a5828 := nextNode [2,6,7,9,10,12] #[a5824,a5764,a5700,a5316,a4804,a5824]
set_option maxRecDepth 100000 in
def a5829 := sealNode (nextNode [0,2,6,7,9,10,12] #[a5828,a5825,a5765,a5701,a5317,a4805,a1733]) [(416,-12005),(486,-1512),(504,-8526),(528,9261),(540,8022),(560,9947),(600,-8771)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5830 := sealNode (nextNode [1,2,6,7,9,10,12] #[a5828,a5826,a5766,a5702,a5318,a4806,a1734]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
def a5831 := nextNode [0,1,2,6,7,9,10,12] #[a5830,a5829,a5827,a5830,a5703,a5319,a4807,a1735]
def a5832 := nextNode [3,6,7,9,10,12] #[a5824,a5768,a5704,a5320,a4808,a5824]
set_option maxRecDepth 100000 in
def a5833 := sealNode (nextNode [0,3,6,7,9,10,12] #[a5832,a5825,a5769,a5705,a5321,a4809,a1737]) [(324,252),(360,-1176),(400,1372)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5834 := sealNode (nextNode [1,3,6,7,9,10,12] #[a5832,a5826,a5770,a5706,a5322,a4810,a1738]) [(216,-294),(240,686)] (by decide +kernel)
def a5835 := nextNode [0,1,3,6,7,9,10,12] #[a5834,a5833,a5827,a5834,a5707,a5323,a4811,a1739]
def a5840 := nextNode [4,6,7,9,10,12] #[a5824,a5776,a5712,a5328,a4816,a5824]
set_option maxRecDepth 100000 in
def a5841 := sealNode (nextNode [0,4,6,7,9,10,12] #[a5840,a5825,a5777,a5713,a5329,a4817,a1745]) [(216,-294),(240,686)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a5842 := sealNode (nextNode [1,4,6,7,9,10,12] #[a5840,a5826,a5778,a5714,a5330,a4818,a1746]) [(144,343)] (by decide +kernel)
def a5843 := nextNode [0,1,4,6,7,9,10,12] #[a5842,a5841,a5827,a5842,a5715,a5331,a4819,a1747]
def a5888 := nextNode [8,9,10,12] #[a5632,a5376,a5632,a5632]
def a5889 := nextNode [0,8,9,10,12] #[a5888,a5633,a5377,a4865,a5888]
def a5890 := nextNode [1,8,9,10,12] #[a5888,a5634,a5378,a4866,a5888]
def a5891 := nextNode [0,1,8,9,10,12] #[a5890,a5889,a5635,a5379,a4867,a5890]
def a5892 := nextNode [2,8,9,10,12] #[a5888,a5636,a5380,a4868,a5888]
def a5893 := nextNode [0,2,8,9,10,12] #[a5892,a5889,a5637,a5381,a4869,a5892]
def a5896 := nextNode [3,8,9,10,12] #[a5888,a5640,a5384,a4872,a5888]
def a5897 := nextNode [0,3,8,9,10,12] #[a5896,a5889,a5641,a5385,a4873,a5896]
def a5904 := nextNode [4,8,9,10,12] #[a5888,a5648,a5392,a4880,a5888]
def a5905 := nextNode [0,4,8,9,10,12] #[a5904,a5889,a5649,a5393,a4881,a5904]
def a5952 := nextNode [6,8,9,10,12] #[a5888,a5696,a5440,a4928,a5888]
def a5953 := nextNode [0,6,8,9,10,12] #[a5952,a5889,a5697,a5441,a4929,a5952]
def a5954 := nextNode [1,6,8,9,10,12] #[a5952,a5890,a5698,a5442,a4930,a5952]
set_option maxRecDepth 100000 in
def a5955 := sealNode (nextNode [0,1,6,8,9,10,12] #[a5954,a5953,a5891,a5699,a5443,a4931,a1859]) [(416,12005),(486,1512),(504,8722),(528,-10633),(540,-7728),(560,-7889),(600,7595)] (by decide +kernel)
def a5956 := nextNode [2,6,8,9,10,12] #[a5952,a5892,a5700,a5444,a4932,a5952]
set_option maxRecDepth 100000 in
def a5957 := sealNode (nextNode [0,2,6,8,9,10,12] #[a5956,a5953,a5893,a5701,a5445,a4933,a1861]) [(324,-252),(336,-1029),(360,833)] (by decide +kernel)
def a5960 := nextNode [3,6,8,9,10,12] #[a5952,a5896,a5704,a5448,a4936,a5952]
set_option maxRecDepth 100000 in
def a5961 := sealNode (nextNode [0,3,6,8,9,10,12] #[a5960,a5953,a5897,a5705,a5449,a4937,a1865]) [(216,294),(240,-686)] (by decide +kernel)
def a5968 := nextNode [4,6,8,9,10,12] #[a5952,a5904,a5712,a5456,a4944,a5952]
set_option maxRecDepth 100000 in
def a5969 := sealNode (nextNode [0,4,6,8,9,10,12] #[a5968,a5953,a5905,a5713,a5457,a4945,a1873]) [(144,-343)] (by decide +kernel)
def a6016 := nextNode [7,8,9,10,12] #[a5888,a5760,a5504,a4992,a5888]
def a6017 := nextNode [0,7,8,9,10,12] #[a6016,a5889,a5761,a5505,a4993,a6016]
def a6018 := nextNode [1,7,8,9,10,12] #[a6016,a5890,a5762,a5506,a4994,a6016]
def a6020 := nextNode [2,7,8,9,10,12] #[a6016,a5892,a5764,a5508,a4996,a6016]
def a6024 := nextNode [3,7,8,9,10,12] #[a6016,a5896,a5768,a5512,a5000,a6016]
def a6032 := nextNode [4,7,8,9,10,12] #[a6016,a5904,a5776,a5520,a5008,a6016]
def a6080 := nextNode [6,7,8,9,10,12] #[a6016,a5952,a5824,a5568,a5056,a6016]
set_option maxRecDepth 100000 in
def a6081 := sealNode (nextNode [0,6,7,8,9,10,12] #[a6080,a6017,a5953,a5825,a5569,a5057,a1985]) [(416,-84035),(486,-9072),(504,-53508),(528,64827),(540,47628),(560,55223),(600,-49735)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6082 := sealNode (nextNode [1,6,7,8,9,10,12] #[a6080,a6018,a5954,a5826,a5570,a5058,a1986]) [(324,10584),(336,52822),(352,-67228),(360,-45276),(400,24010)] (by decide +kernel)
def a6083 := nextNode [0,1,6,7,8,9,10,12] #[a6082,a6081,a6082,a5955,a5827,a5571,a5059,a1987]
set_option maxRecDepth 100000 in
def a6084 := sealNode (nextNode [2,6,7,8,9,10,12] #[a6080,a6020,a5956,a5828,a5572,a5060,a1988]) [(216,-12348),(224,-50421),(240,40817)] (by decide +kernel)
def a6085 := nextNode [0,2,6,7,8,9,10,12] #[a6084,a6081,a6084,a5957,a5829,a5573,a5061,a1989]
def a6087 := nextNode [0,1,2,6,7,8,9,10,12] #[a6085,a6085,a6083,a6085,a6085,a5831,a5575,a5063,a1991]
set_option maxRecDepth 100000 in
def a6088 := sealNode (nextNode [3,6,7,8,9,10,12] #[a6080,a6024,a5960,a5832,a5576,a5064,a1992]) [(144,14406),(160,-33614)] (by decide +kernel)
def a6089 := nextNode [0,3,6,7,8,9,10,12] #[a6088,a6081,a6088,a5961,a5833,a5577,a5065,a1993]
def a6091 := nextNode [0,1,3,6,7,8,9,10,12] #[a6089,a6089,a6083,a6089,a6089,a5835,a5579,a5067,a1995]
def a6095 := nextNode [0,1,2,3,6,7,8,9,10,12] #[a6091,a6091,a6091,a6087,a6091,a6091,a6091,a5583,a5071,a1999]
set_option maxRecDepth 100000 in
def a6096 := sealNode (nextNode [4,6,7,8,9,10,12] #[a6080,a6032,a5968,a5840,a5584,a5072,a2000]) [(96,-16807)] (by decide +kernel)
def a6097 := nextNode [0,4,6,7,8,9,10,12] #[a6096,a6081,a6096,a5969,a5841,a5585,a5073,a2001]
def a6099 := nextNode [0,1,4,6,7,8,9,10,12] #[a6097,a6097,a6083,a6097,a6097,a5843,a5587,a5075,a2003]
def a6103 := nextNode [0,1,2,4,6,7,8,9,10,12] #[a6099,a6099,a6099,a6087,a6099,a6099,a6099,a5591,a5079,a2007]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def a6111 := sealNode (nextNode [0,1,2,3,4,6,7,8,9,10,12] #[a6103,a6103,a6103,a6103,a6095,a6103,a6103,a6103,a6103,a5087,a2015]) [(12510816,-16807),(16790832,1372),(18656480,28812),(19260072,6468),(19973408,72030),(21400080,-37044),(22535064,714),(23334318,2160),(23369696,-37044),(24198552,14308),(24445476,-3780),(25001055,-1296),(25038960,-3528),(25350864,-37730),(25379744,-42875),(25849044,4392),(25927020,-22680),(26558048,38416),(26806416,51156),(26887280,-31899),(27161640,29400),(27778950,8964),(28082912,-164640),(28721160,-23590),(28807800,42728),(29650374,-3456),(29695328,132300),(30179600,-31556),(30244428,340),(30748536,-27412),(30865500,-16345),(31317111,2160),(31364592,3024),(31912400,23324),(32212752,93835),(32477004,18080),(32808402,-3024),(32858144,42336),(32944860,18168),(33604920,-1980),(33679856,22491),(34023528,-42952),(34062288,-69650),(34165040,-735),(34295000,4900),(34692138,3420),(34744736,-45360),(34796790,-15672),(35643696,25088),(35977032,26238),(36085560,-52962),(36453780,19014),(36605400,-15316),(37253034,2016),(37282275,108),(37338800,2016),(37633167,5184),(37690224,-61656),(37803920,84672),(38546820,-21448),(38632776,14616),(38663100,31273),(39026988,39168),(39071448,100),(39793923,-5760),(39854256,36180),(39913965,-2592),(39974480,-53424),(40472432,-22491),(40504200,-28140),(40591206,125),(40885416,-53109),(41267772,-47348),(41392260,-28184),(41424750,-622),(41814630,-33048),(42094584,1188),(42796208,-30870),(42829800,30688),(42959000,-11144),(43232904,59954),(43363320,-50526),(43412720,25375),(43587558,344),(44032329,-2700),(44099088,-1728),(44215470,38816),(44348850,14532),(45101340,-840),(45201912,2214),(45428240,48608),(45663156,-23698),(45715176,-155),(45853080,114472),(45991400,26733),(46027500,760),(46460700,51771),(46560501,3000),(46700955,-240),(46771760,-2592),(46805094,-448),(47282697,-2160),(47336562,-64),(47354384,-37044),(47516625,420),(47837592,26972),(48036560,-48580),(48284964,25896),(48430620,-3195),(48538616,-3024),(48924810,19620),(49033908,-15300),(49089768,-540),(49128300,-65628),(49276500,-13896),(49534254,3348),(49590684,1316),(49997493,1536),(50073296,34992),(50112600,1296),(50148315,960),(50584248,-30888),(50717745,2112),(50736840,72744),(50794640,-26700),(51368856,43113),(51427376,9100),(51623000,-16912),(51733890,-21670),(51849252,10512),(51889950,1250),(51893028,-27),(52005660,8496),(52378326,-6912),(52437996,-40),(52536330,9792),(52596180,16852),(52796250,-2105),(53072415,-1296),(53152880,-53760),(53649960,-75384),(53811800,1944),(53814992,-32144),(54318264,-63306),(54360900,-38152),(54380144,17625),(54482120,-6426),(54587000,13316),(54872532,1506),(55038060,-26415),(55100760,-26510),(55385694,1944),(55552770,-5856),(55596375,47),(55720350,-4208),(56119635,3600),(56204720,62208),(56288925,1944),(56353050,-13196),(56904848,109872),(57437016,13851),(57482100,41916),(57610280,6912),(57655500,-864),(57658920,13440),(58023108,-1233),(58198140,61656),(58264440,200),(58373700,10389),(58440200,-31170),(58499091,100),(58662500,1700),(58969350,6615),(59341815,-2240),(59474142,48),(59520825,-1552),(59700375,-740),(60172112,-71280),(60401000,11696),(60665724,675),(60969480,-42408),(61153400,644),(61284762,-380),(61539660,-27891),(61676888,324),(61725300,-12642),(61773750,-228),(61911500,-3823),(62306244,-548),(62355150,-20466),(62543250,-9046),(62614500,18542),(62817363,-32),(62942022,972),(63530649,1472),(63554568,-3564),(63722295,-1104),(63869000,-13776),(64203084,244),(64470120,27384),(64664600,-44880),(64998990,-408),(65143932,-216),(65273208,7624),(65347568,-9375),(65521500,-4824),(65662245,150),(65808666,1064),(65883636,11532),(65935350,14005),(66082380,-7956),(66134250,6536),(66333750,3210),(66480183,2916),(66555918,-1008),(66580976,5184),(66756690,1296),(67010625,-225),(67406360,324),(68094180,2880),(68246024,7290),(68377400,42048),(68381456,-29120),(68637500,160),(68942412,21396),(69020952,-21570),(69229160,20256),(69283500,22704),(69492500,2780),(69587154,-1308),(69641775,-95),(69645906,-1026),(69797070,144),(69935580,-6540),(70297227,-3720),(70509285,-1872),(70589610,-9208),(70802550,4828),(70858125,290),(71071875,125),(71336760,-2304),(71525025,-1764),(72164456,-8505),(72221100,-648),(72225384,-34768),(72307664,33200),(72900828,-27261),(72958050,-816),(73120740,-17532),(73204040,-21690),(73261500,-19700),(73482500,1008),(73644714,1587),(73866870,-15408),(73951020,5408),(74174100,-17534),(74456250,900),(74557665,2148),(74782575,48),(75486411,288),(75631725,8),(75660200,-1296),(75664688,9856),(75859875,1208),(76343553,-768),(76372296,46800),(76602680,-2196),(77319060,20466),(77379750,412),(77384340,4716),(77552300,270),(77706200,26176),(78108030,19786),(78282204,2088),(78343650,8174),(78432900,13002),(78669500,6891),(78731250,-1160),(78968750,-500),(79081002,-864),(79143075,-1494),(79171092,-6000),(79472250,9458),(79820559,-752),(79887951,-1620),(80009072,-16512),(80061345,128),(81000920,5508),(81064500,800),(81827460,-7132),(82009928,-8244),(82074300,2992),(82167800,-4980),(82776876,-5292),(82841850,-9291),(82846764,-11412),(82906875,16),(82941144,7500),(83026580,864),(83091750,-212),(83621538,1616),(83687175,1861),(83873790,-1040),(83939625,1260),(84035250,-44),(84288750,-5282),(84474819,1944),(84729645,2268),(84826170,4800),(85982600,12000),(86718632,17604),(86786700,-4872),(86791848,15552),(87048500,6376),(87603516,14276),(87867780,19330),(87936750,7880),(87967880,11250),(88302500,-8708),(88322157,4),(88689510,3288),(88759125,-1506),(88764390,9126),(88957050,-576),(89026875,-10),(89594505,-1656),(89864775,-1032),(90309375,-225),(90919400,-14880),(91593348,27),(91775112,-18848),(92046500,-8052),(92051960,-8608),(92118750,-64),(92527974,-60),(92912820,-18510),(92985750,-9820),(93193100,-7476),(93266250,-5440),(93372500,48),(93472137,-135),(93675015,12),(93860910,-11400),(94144050,-11454),(94251300,-6750),(94841901,-64),(95024475,848),(95311125,-32),(95918823,384),(95954936,-432),(96934068,-1008),(97144460,81),(97337240,-4656),(97707500,-6816),(98354564,-432),(98543900,4869),(98621250,6504),(98627100,-9840),(98918750,40),(99137115,189),(99358182,-96),(99471372,2700),(99549450,8258),(99849750,4568),(99928125,-200),(100287369,96),(100343750,900),(100372041,-432),(100486386,-480),(100868625,-156),(101549976,1280),(102808860,1584),(103317500,8544),(103857930,720),(104001716,648),(104083350,-54),(104089524,-3072),(104208104,-6750),(104289900,13784),(104604500,7400),(105062958,144),(105145425,-71),(105271452,150),(105379890,288),(105582750,-3710),(105665625,240),(105901250,128),(106135029,684),(106455195,348),(106576470,-1680),(106660125,116),(106981875,220),(107663985,576),(107704520,-768),(109039700,-540),(109046168,4096),(110065956,4842),(110152350,-924),(110397980,2709),(110610500,-4972),(111031250,800),(111189078,-54),(111430410,-432),(111517875,-3),(111524490,2394),(111651540,6150),(112076250,624),(112567455,-560),(112662495,405),(112907025,16),(113124375,-159),(114189075,-432),(115307192,-6864),(115397700,-640),(116483796,-144),(116736620,-4320),(116828250,316),(116835180,2880),(116968280,-6000),(117406250,-960),(117927810,-3814),(118020375,-20),(118283550,-1550),(118418300,-2475),(118511250,-464),(118868750,-880),(119131155,-864),(119389725,-24),(119490525,-270),(119626650,-3060),(120513393,-48),(122391500,448),(122398760,-3840),(123543420,-5824),(123908750,12),(123916100,-4208),(124976852,-324),(125074950,2496),(125173125,16),(125180550,-2160),(125452250,-64),(125693750,636),(126252126,-72),(126351225,552),(126732375,-79),(126876750,1890),(127540413,-432),(129426440,8704),(131030900,7596),(131133750,80),(132264132,-3060),(132367950,4620),(132655250,96),(132767250,1200),(132918500,2700),(133349139,4),(133613766,108),(133903770,216),(134008875,128),(135270135,240),(135939375,81),(138287996,27),(138562424,4800),(139081250,-64),(139089500,1920),(139699098,6),(140280140,1890),(140390250,-2456),(140813750,316),(141124599,27),(141711570,2238),(142250625,60),(143468325,12),(146351436,192),(147075500,-4160),(148165710,-18),(148459740,-480),(148898750,-512),(149677605,-18),(150300150,-1068),(150418125,-124),(151043750,-324),(151833825,18),(153320552,-256),(155221220,-144),(156805110,-144),(157457300,-1680),(158056250,-240),(158748975,-1),(159409250,-48),(160243083,12),(161035875,-54),(166178012,81),(166308450,80),(167131250,496),(167873706,18),(168704250,-72),(169586703,81),(174227900,128),(175867692,576),(176387750,4),(178047870,-54),(178187625,4),(178928750,216),(179864685,-54),(184242344,-768),(186526340,-432),(188429670,-432),(190765575,-3),(197986250,-16),(199849650,240),(209366300,384),(211961750,12),(214124625,12),(237916250,-48)] (by decide +kernel)
def a6144 := nextNode (entry := sylEntry 7) (k := 1) [11,12] #[]
def a6145 := nextNode [0,11,12] #[a6144,a6144,a6144]
def a6146 := nextNode [1,11,12] #[a6144,a6144,a6144]
def a6147 := nextNode [0,1,11,12] #[a6146,a6145,a6146,a6146]
def a6148 := nextNode [2,11,12] #[a6144,a6144,a6144]
def a6149 := nextNode [0,2,11,12] #[a6148,a6145,a6148,a6148]
def a6150 := nextNode [1,2,11,12] #[a6148,a6146,a6148,a6148]
def a6151 := nextNode [0,1,2,11,12] #[a6150,a6149,a6147,a6150,a6150]
def a6152 := nextNode (entry := sylEntry 7) (k := 2) [3,11,12] #[]
def a6153 := nextNode [0,3,11,12] #[a6152,a6145,a6152,a6152]
def a6154 := nextNode [1,3,11,12] #[a6152,a6146,a6152,a6152]
def a6155 := nextNode [0,1,3,11,12] #[a6154,a6153,a6147,a6154,a6154]
def a6156 := nextNode [2,3,11,12] #[a6152,a6148,a6152,a6152]
def a6157 := nextNode [0,2,3,11,12] #[a6156,a6153,a6149,a6156,a6156]
def a6158 := nextNode [1,2,3,11,12] #[a6156,a6154,a6150,a6156,a6156]
def a6159 := nextNode [0,1,2,3,11,12] #[a6158,a6157,a6155,a6151,a4111,a6158]
def a6208 := nextNode [6,11,12] #[a6144,a6144,a6144]
def a6209 := nextNode [0,6,11,12] #[a6208,a6145,a6208,a6208]
def a6210 := nextNode [1,6,11,12] #[a6208,a6146,a6208,a6208]
def a6211 := nextNode [0,1,6,11,12] #[a6210,a6209,a6147,a6210,a6210]
def a6212 := nextNode [2,6,11,12] #[a6208,a6148,a6208,a6208]
def a6213 := nextNode [0,2,6,11,12] #[a6212,a6209,a6149,a6212,a6212]
def a6214 := nextNode [1,2,6,11,12] #[a6212,a6210,a6150,a6212,a6212]
def a6215 := nextNode [0,1,2,6,11,12] #[a6214,a6213,a6211,a6151,a4167,a6214]
def a6216 := nextNode [3,6,11,12] #[a6208,a6152,a6208,a6208]
def a6217 := nextNode [0,3,6,11,12] #[a6216,a6209,a6153,a6216,a6216]
def a6218 := nextNode [1,3,6,11,12] #[a6216,a6210,a6154,a6216,a6216]
def a6219 := nextNode [0,1,3,6,11,12] #[a6218,a6217,a6211,a6155,a4171,a6218]
def a6220 := nextNode [2,3,6,11,12] #[a6216,a6212,a6156,a6216,a6216]
def a6221 := nextNode [0,2,3,6,11,12] #[a6220,a6217,a6213,a6157,a4173,a6220]
def a6222 := nextNode [1,2,3,6,11,12] #[a6220,a6218,a6214,a6158,a4174,a6220]
set_option maxRecDepth 100000 in
def a6223 := sealNode (nextNode [0,1,2,3,6,11,12] #[a6222,a6221,a6219,a6215,a6159,a4175,a2127]) [(324,49),(336,196),(352,-196),(360,-196),(400,98)] (by decide +kernel)
def a6272 := nextNode [7,11,12] #[a6144,a6144,a6144]
def a6273 := nextNode [0,7,11,12] #[a6272,a6145,a6272,a6272]
def a6274 := nextNode [1,7,11,12] #[a6272,a6146,a6272,a6272]
def a6275 := nextNode [0,1,7,11,12] #[a6274,a6273,a6147,a6274,a6274]
def a6276 := nextNode [2,7,11,12] #[a6272,a6148,a6272,a6272]
def a6277 := nextNode [0,2,7,11,12] #[a6276,a6273,a6149,a6276,a6276]
def a6278 := nextNode [1,2,7,11,12] #[a6276,a6274,a6150,a6276,a6276]
def a6279 := nextNode [0,1,2,7,11,12] #[a6278,a6277,a6275,a6151,a4231,a6278]
def a6280 := nextNode [3,7,11,12] #[a6272,a6152,a6272,a6272]
def a6281 := nextNode [0,3,7,11,12] #[a6280,a6273,a6153,a6280,a6280]
def a6282 := nextNode [1,3,7,11,12] #[a6280,a6274,a6154,a6280,a6280]
def a6283 := nextNode [0,1,3,7,11,12] #[a6282,a6281,a6275,a6155,a4235,a6282]
def a6284 := nextNode [2,3,7,11,12] #[a6280,a6276,a6156,a6280,a6280]
def a6285 := nextNode [0,2,3,7,11,12] #[a6284,a6281,a6277,a6157,a4237,a6284]
def a6286 := nextNode [1,2,3,7,11,12] #[a6284,a6282,a6278,a6158,a4238,a6284]
def a6336 := nextNode [6,7,11,12] #[a6272,a6208,a6272,a6272]
def a6337 := nextNode [0,6,7,11,12] #[a6336,a6273,a6209,a6336,a6336]
def a6338 := nextNode [1,6,7,11,12] #[a6336,a6274,a6210,a6336,a6336]
def a6339 := nextNode [0,1,6,7,11,12] #[a6338,a6337,a6275,a6211,a4291,a6338]
def a6340 := nextNode [2,6,7,11,12] #[a6336,a6276,a6212,a6336,a6336]
def a6341 := nextNode [0,2,6,7,11,12] #[a6340,a6337,a6277,a6213,a4293,a6340]
def a6342 := nextNode [1,2,6,7,11,12] #[a6340,a6338,a6278,a6214,a4294,a6340]
set_option maxRecDepth 100000 in
def a6343 := sealNode (nextNode [0,1,2,6,7,11,12] #[a6342,a6341,a6339,a6279,a6215,a4295,a2247]) [(756,98),(784,441),(792,196),(840,-490),(880,-392),(900,-49),(1000,196)] (by decide +kernel)
def a6344 := nextNode [3,6,7,11,12] #[a6336,a6280,a6216,a6336,a6336]
def a6345 := nextNode [0,3,6,7,11,12] #[a6344,a6337,a6281,a6217,a4297,a6344]
def a6346 := nextNode [1,3,6,7,11,12] #[a6344,a6338,a6282,a6218,a4298,a6344]
set_option maxRecDepth 100000 in
def a6347 := sealNode (nextNode [0,1,3,6,7,11,12] #[a6346,a6345,a6339,a6283,a6219,a4299,a2251]) [(504,-49),(528,196),(540,-49),(560,-294),(600,196)] (by decide +kernel)
def a6348 := nextNode [2,3,6,7,11,12] #[a6344,a6340,a6284,a6220,a4300,a6344]
set_option maxRecDepth 100000 in
def a6349 := sealNode (nextNode [0,2,3,6,7,11,12] #[a6348,a6345,a6341,a6285,a6221,a4301,a2253]) [(324,-294),(336,-1225),(352,1372),(360,1225),(400,-686)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6350 := sealNode (nextNode [1,2,3,6,7,11,12] #[a6348,a6346,a6342,a6286,a6222,a4302,a2254]) [(216,343),(224,1029),(240,-1029)] (by decide +kernel)
def a6351 := nextNode [0,1,2,3,6,7,11,12] #[a6350,a6349,a6347,a6343,a6350,a6223,a4303,a2255]
def a6400 := nextNode [8,11,12] #[a6144,a6144,a6144]
def a6401 := nextNode [0,8,11,12] #[a6400,a6145,a6400,a6400]
def a6402 := nextNode [1,8,11,12] #[a6400,a6146,a6400,a6400]
def a6403 := nextNode [0,1,8,11,12] #[a6402,a6401,a6147,a6402,a6402]
def a6404 := nextNode [2,8,11,12] #[a6400,a6148,a6400,a6400]
def a6405 := nextNode [0,2,8,11,12] #[a6404,a6401,a6149,a6404,a6404]
def a6406 := nextNode [1,2,8,11,12] #[a6404,a6402,a6150,a6404,a6404]
def a6407 := nextNode [0,1,2,8,11,12] #[a6406,a6405,a6403,a6151,a4359,a6406]
def a6408 := nextNode [3,8,11,12] #[a6400,a6152,a6400,a6400]
def a6409 := nextNode [0,3,8,11,12] #[a6408,a6401,a6153,a6408,a6408]
def a6410 := nextNode [1,3,8,11,12] #[a6408,a6402,a6154,a6408,a6408]
def a6411 := nextNode [0,1,3,8,11,12] #[a6410,a6409,a6403,a6155,a4363,a6410]
def a6412 := nextNode [2,3,8,11,12] #[a6408,a6404,a6156,a6408,a6408]
def a6413 := nextNode [0,2,3,8,11,12] #[a6412,a6409,a6405,a6157,a4365,a6412]
def a6464 := nextNode [6,8,11,12] #[a6400,a6208,a6400,a6400]
def a6465 := nextNode [0,6,8,11,12] #[a6464,a6401,a6209,a6464,a6464]
def a6466 := nextNode [1,6,8,11,12] #[a6464,a6402,a6210,a6464,a6464]
def a6467 := nextNode [0,1,6,8,11,12] #[a6466,a6465,a6403,a6211,a4419,a6466]
def a6468 := nextNode [2,6,8,11,12] #[a6464,a6404,a6212,a6464,a6464]
def a6469 := nextNode [0,2,6,8,11,12] #[a6468,a6465,a6405,a6213,a4421,a6468]
def a6470 := nextNode [1,2,6,8,11,12] #[a6468,a6466,a6406,a6214,a4422,a6468]
set_option maxRecDepth 100000 in
def a6471 := sealNode (nextNode [0,1,2,6,8,11,12] #[a6470,a6469,a6467,a6407,a6215,a4423,a2375]) [(504,49),(528,-196),(540,49),(560,294),(600,-196)] (by decide +kernel)
def a6472 := nextNode [3,6,8,11,12] #[a6464,a6408,a6216,a6464,a6464]
def a6473 := nextNode [0,3,6,8,11,12] #[a6472,a6465,a6409,a6217,a4425,a6472]
def a6474 := nextNode [1,3,6,8,11,12] #[a6472,a6466,a6410,a6218,a4426,a6472]
set_option maxRecDepth 100000 in
def a6475 := sealNode (nextNode [0,1,3,6,8,11,12] #[a6474,a6473,a6467,a6411,a6219,a4427,a2379]) [(324,294),(336,1372),(352,-1372),(360,-1176),(400,490)] (by decide +kernel)
def a6476 := nextNode [2,3,6,8,11,12] #[a6472,a6468,a6412,a6220,a4428,a6472]
set_option maxRecDepth 100000 in
def a6477 := sealNode (nextNode [0,2,3,6,8,11,12] #[a6476,a6473,a6469,a6413,a6221,a4429,a2381]) [(216,-49),(240,98)] (by decide +kernel)
def a6528 := nextNode [7,8,11,12] #[a6400,a6272,a6400,a6400]
def a6529 := nextNode [0,7,8,11,12] #[a6528,a6401,a6273,a6528,a6528]
def a6530 := nextNode [1,7,8,11,12] #[a6528,a6402,a6274,a6528,a6528]
def a6531 := nextNode [0,1,7,8,11,12] #[a6530,a6529,a6403,a6275,a4483,a6530]
def a6532 := nextNode [2,7,8,11,12] #[a6528,a6404,a6276,a6528,a6528]
def a6533 := nextNode [0,2,7,8,11,12] #[a6532,a6529,a6405,a6277,a4485,a6532]
def a6534 := nextNode [1,2,7,8,11,12] #[a6532,a6530,a6406,a6278,a4486,a6532]
def a6536 := nextNode [3,7,8,11,12] #[a6528,a6408,a6280,a6528,a6528]
def a6537 := nextNode [0,3,7,8,11,12] #[a6536,a6529,a6409,a6281,a4489,a6536]
def a6538 := nextNode [1,3,7,8,11,12] #[a6536,a6530,a6410,a6282,a4490,a6536]
def a6540 := nextNode [2,3,7,8,11,12] #[a6536,a6532,a6412,a6284,a4492,a6536]
def a6592 := nextNode [6,7,8,11,12] #[a6528,a6464,a6336,a6528,a6528]
def a6593 := nextNode [0,6,7,8,11,12] #[a6592,a6529,a6465,a6337,a4545,a6592]
def a6594 := nextNode [1,6,7,8,11,12] #[a6592,a6530,a6466,a6338,a4546,a6592]
set_option maxRecDepth 100000 in
def a6595 := sealNode (nextNode [0,1,6,7,8,11,12] #[a6594,a6593,a6531,a6467,a6339,a4547,a2499]) [(756,588),(784,3087),(792,1176),(840,-2842),(880,-2744),(900,-245),(1000,980)] (by decide +kernel)
def a6596 := nextNode [2,6,7,8,11,12] #[a6592,a6532,a6468,a6340,a4548,a6592]
set_option maxRecDepth 100000 in
def a6597 := sealNode (nextNode [0,2,6,7,8,11,12] #[a6596,a6593,a6533,a6469,a6341,a4549,a2501]) [(504,196),(528,-1372),(540,294),(560,2058),(600,-1176)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6598 := sealNode (nextNode [1,2,6,7,8,11,12] #[a6596,a6594,a6534,a6470,a6342,a4550,a2502]) [(336,-1029),(360,-343),(400,1372)] (by decide +kernel)
def a6599 := nextNode [0,1,2,6,7,8,11,12] #[a6598,a6597,a6595,a6598,a6471,a6343,a4551,a2503]
def a6600 := nextNode [3,6,7,8,11,12] #[a6592,a6536,a6472,a6344,a4552,a6592]
set_option maxRecDepth 100000 in
def a6601 := sealNode (nextNode [0,3,6,7,8,11,12] #[a6600,a6593,a6537,a6473,a6345,a4553,a2505]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6602 := sealNode (nextNode [1,3,6,7,8,11,12] #[a6600,a6594,a6538,a6474,a6346,a4554,a2506]) [(216,-2058),(224,-7203),(240,6517)] (by decide +kernel)
def a6603 := nextNode [0,1,3,6,7,8,11,12] #[a6602,a6601,a6595,a6602,a6475,a6347,a4555,a2507]
set_option maxRecDepth 100000 in
def a6604 := sealNode (nextNode [2,3,6,7,8,11,12] #[a6600,a6596,a6540,a6476,a6348,a4556,a2508]) [(144,2401),(160,-4802)] (by decide +kernel)
def a6605 := nextNode [0,2,3,6,7,8,11,12] #[a6604,a6601,a6597,a6604,a6477,a6349,a4557,a2509]
def a6607 := nextNode [0,1,2,3,6,7,8,11,12] #[a6605,a6605,a6603,a6599,a6605,a6605,a6351,a4559,a2511]
def a6656 := nextNode (entry := sylEntry 7) (k := 2) [9,11,12] #[]
def a6657 := nextNode [0,9,11,12] #[a6656,a6145,a6656,a6656]
def a6658 := nextNode [1,9,11,12] #[a6656,a6146,a6656,a6656]
def a6659 := nextNode [0,1,9,11,12] #[a6658,a6657,a6147,a6658,a6658]
def a6660 := nextNode [2,9,11,12] #[a6656,a6148,a6656,a6656]
def a6661 := nextNode [0,2,9,11,12] #[a6660,a6657,a6149,a6660,a6660]
def a6662 := nextNode [1,2,9,11,12] #[a6660,a6658,a6150,a6660,a6660]
def a6663 := nextNode [0,1,2,9,11,12] #[a6662,a6661,a6659,a6151,a4615,a6662]
def a6664 := nextNode [3,9,11,12] #[a6656,a6152,a6656,a6656]
def a6665 := nextNode [0,3,9,11,12] #[a6664,a6657,a6153,a6664,a6664]
def a6666 := nextNode [1,3,9,11,12] #[a6664,a6658,a6154,a6664,a6664]
def a6667 := nextNode [0,1,3,9,11,12] #[a6666,a6665,a6659,a6155,a4619,a6666]
def a6720 := nextNode [6,9,11,12] #[a6656,a6208,a6656,a6656]
def a6721 := nextNode [0,6,9,11,12] #[a6720,a6657,a6209,a6720,a6720]
def a6722 := nextNode [1,6,9,11,12] #[a6720,a6658,a6210,a6720,a6720]
def a6723 := nextNode [0,1,6,9,11,12] #[a6722,a6721,a6659,a6211,a4675,a6722]
def a6724 := nextNode [2,6,9,11,12] #[a6720,a6660,a6212,a6720,a6720]
def a6725 := nextNode [0,2,6,9,11,12] #[a6724,a6721,a6661,a6213,a4677,a6724]
def a6726 := nextNode [1,2,6,9,11,12] #[a6724,a6722,a6662,a6214,a4678,a6724]
set_option maxRecDepth 100000 in
def a6727 := sealNode (nextNode [0,1,2,6,9,11,12] #[a6726,a6725,a6723,a6663,a6215,a4679,a2631]) [(324,-294),(336,-1225),(352,1372),(360,1225),(400,-686)] (by decide +kernel)
def a6728 := nextNode [3,6,9,11,12] #[a6720,a6664,a6216,a6720,a6720]
def a6729 := nextNode [0,3,6,9,11,12] #[a6728,a6721,a6665,a6217,a4681,a6728]
def a6730 := nextNode [1,3,6,9,11,12] #[a6728,a6722,a6666,a6218,a4682,a6728]
set_option maxRecDepth 100000 in
def a6731 := sealNode (nextNode [0,1,3,6,9,11,12] #[a6730,a6729,a6723,a6667,a6219,a4683,a2635]) [(216,49),(240,-98)] (by decide +kernel)
def a6784 := nextNode [7,9,11,12] #[a6656,a6272,a6656,a6656]
def a6785 := nextNode [0,7,9,11,12] #[a6784,a6657,a6273,a6784,a6784]
def a6786 := nextNode [1,7,9,11,12] #[a6784,a6658,a6274,a6784,a6784]
def a6787 := nextNode [0,1,7,9,11,12] #[a6786,a6785,a6659,a6275,a4739,a6786]
def a6788 := nextNode [2,7,9,11,12] #[a6784,a6660,a6276,a6784,a6784]
def a6789 := nextNode [0,2,7,9,11,12] #[a6788,a6785,a6661,a6277,a4741,a6788]
def a6790 := nextNode [1,2,7,9,11,12] #[a6788,a6786,a6662,a6278,a4742,a6788]
def a6792 := nextNode [3,7,9,11,12] #[a6784,a6664,a6280,a6784,a6784]
def a6793 := nextNode [0,3,7,9,11,12] #[a6792,a6785,a6665,a6281,a4745,a6792]
def a6794 := nextNode [1,3,7,9,11,12] #[a6792,a6786,a6666,a6282,a4746,a6792]
def a6848 := nextNode [6,7,9,11,12] #[a6784,a6720,a6336,a6784,a6784]
def a6849 := nextNode [0,6,7,9,11,12] #[a6848,a6785,a6721,a6337,a4801,a6848]
def a6850 := nextNode [1,6,7,9,11,12] #[a6848,a6786,a6722,a6338,a4802,a6848]
set_option maxRecDepth 100000 in
def a6851 := sealNode (nextNode [0,1,6,7,9,11,12] #[a6850,a6849,a6787,a6723,a6339,a4803,a2755]) [(504,-196),(528,1372),(540,-294),(560,-2058),(600,1176)] (by decide +kernel)
def a6852 := nextNode [2,6,7,9,11,12] #[a6848,a6788,a6724,a6340,a4804,a6848]
set_option maxRecDepth 100000 in
def a6853 := sealNode (nextNode [0,2,6,7,9,11,12] #[a6852,a6849,a6789,a6725,a6341,a4805,a2757]) [(324,-1764),(336,-7546),(352,9604),(360,7644),(400,-4802)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6854 := sealNode (nextNode [1,2,6,7,9,11,12] #[a6852,a6850,a6790,a6726,a6342,a4806,a2758]) [(216,2058),(224,7203),(240,-6517)] (by decide +kernel)
def a6855 := nextNode [0,1,2,6,7,9,11,12] #[a6854,a6853,a6851,a6854,a6727,a6343,a4807,a2759]
def a6856 := nextNode [3,6,7,9,11,12] #[a6848,a6792,a6728,a6344,a4808,a6848]
set_option maxRecDepth 100000 in
def a6857 := sealNode (nextNode [0,3,6,7,9,11,12] #[a6856,a6849,a6793,a6729,a6345,a4809,a2761]) [(216,294),(240,-686)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a6858 := sealNode (nextNode [1,3,6,7,9,11,12] #[a6856,a6850,a6794,a6730,a6346,a4810,a2762]) [(144,-343)] (by decide +kernel)
def a6859 := nextNode [0,1,3,6,7,9,11,12] #[a6858,a6857,a6851,a6858,a6731,a6347,a4811,a2763]
def a6912 := nextNode [8,9,11,12] #[a6656,a6400,a6656,a6656]
def a6913 := nextNode [0,8,9,11,12] #[a6912,a6657,a6401,a6912,a6912]
def a6914 := nextNode [1,8,9,11,12] #[a6912,a6658,a6402,a6912,a6912]
def a6915 := nextNode [0,1,8,9,11,12] #[a6914,a6913,a6659,a6403,a4867,a6914]
def a6916 := nextNode [2,8,9,11,12] #[a6912,a6660,a6404,a6912,a6912]
def a6917 := nextNode [0,2,8,9,11,12] #[a6916,a6913,a6661,a6405,a4869,a6916]
def a6920 := nextNode [3,8,9,11,12] #[a6912,a6664,a6408,a6912,a6912]
def a6921 := nextNode [0,3,8,9,11,12] #[a6920,a6913,a6665,a6409,a4873,a6920]
def a6976 := nextNode [6,8,9,11,12] #[a6912,a6720,a6464,a6912,a6912]
def a6977 := nextNode [0,6,8,9,11,12] #[a6976,a6913,a6721,a6465,a4929,a6976]
def a6978 := nextNode [1,6,8,9,11,12] #[a6976,a6914,a6722,a6466,a4930,a6976]
set_option maxRecDepth 100000 in
def a6979 := sealNode (nextNode [0,1,6,8,9,11,12] #[a6978,a6977,a6915,a6723,a6467,a4931,a2883]) [(324,1764),(336,8575),(352,-9604),(360,-7301),(400,3430)] (by decide +kernel)
def a6980 := nextNode [2,6,8,9,11,12] #[a6976,a6916,a6724,a6468,a4932,a6976]
set_option maxRecDepth 100000 in
def a6981 := sealNode (nextNode [0,2,6,8,9,11,12] #[a6980,a6977,a6917,a6725,a6469,a4933,a2885]) [(216,-294),(240,686)] (by decide +kernel)
def a6984 := nextNode [3,6,8,9,11,12] #[a6976,a6920,a6728,a6472,a4936,a6976]
set_option maxRecDepth 100000 in
def a6985 := sealNode (nextNode [0,3,6,8,9,11,12] #[a6984,a6977,a6921,a6729,a6473,a4937,a2889]) [(144,343)] (by decide +kernel)
def a7040 := nextNode [7,8,9,11,12] #[a6912,a6784,a6528,a6912,a6912]
def a7041 := nextNode [0,7,8,9,11,12] #[a7040,a6913,a6785,a6529,a4993,a7040]
def a7042 := nextNode [1,7,8,9,11,12] #[a7040,a6914,a6786,a6530,a4994,a7040]
def a7044 := nextNode [2,7,8,9,11,12] #[a7040,a6916,a6788,a6532,a4996,a7040]
def a7048 := nextNode [3,7,8,9,11,12] #[a7040,a6920,a6792,a6536,a5000,a7040]
def a7104 := nextNode [6,7,8,9,11,12] #[a7040,a6976,a6848,a6592,a5056,a7040]
set_option maxRecDepth 100000 in
def a7105 := sealNode (nextNode [0,6,7,8,9,11,12] #[a7104,a7041,a6977,a6849,a6593,a5057,a3009]) [(324,-10584),(336,-52822),(352,67228),(360,45276),(400,-24010)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a7106 := sealNode (nextNode [1,6,7,8,9,11,12] #[a7104,a7042,a6978,a6850,a6594,a5058,a3010]) [(216,12348),(224,50421),(240,-40817)] (by decide +kernel)
def a7107 := nextNode [0,1,6,7,8,9,11,12] #[a7106,a7105,a7106,a6979,a6851,a6595,a5059,a3011]
set_option maxRecDepth 100000 in
def a7108 := sealNode (nextNode [2,6,7,8,9,11,12] #[a7104,a7044,a6980,a6852,a6596,a5060,a3012]) [(144,-14406),(160,33614)] (by decide +kernel)
def a7109 := nextNode [0,2,6,7,8,9,11,12] #[a7108,a7105,a7108,a6981,a6853,a6597,a5061,a3013]
def a7111 := nextNode [0,1,2,6,7,8,9,11,12] #[a7109,a7109,a7107,a7109,a7109,a6855,a6599,a5063,a3015]
set_option maxRecDepth 100000 in
def a7112 := sealNode (nextNode [3,6,7,8,9,11,12] #[a7104,a7048,a6984,a6856,a6600,a5064,a3016]) [(96,16807)] (by decide +kernel)
def a7113 := nextNode [0,3,6,7,8,9,11,12] #[a7112,a7105,a7112,a6985,a6857,a6601,a5065,a3017]
def a7115 := nextNode [0,1,3,6,7,8,9,11,12] #[a7113,a7113,a7107,a7113,a7113,a6859,a6603,a5067,a3019]
def a7119 := nextNode [0,1,2,3,6,7,8,9,11,12] #[a7115,a7115,a7115,a7111,a7115,a7115,a7115,a6607,a5071,a3023]
def a7168 := nextNode (entry := sylEntry 7) (k := 2) [10,11,12] #[]
def a7169 := nextNode [0,10,11,12] #[a7168,a7168,a7168,a7168]
def a7170 := nextNode [1,10,11,12] #[a7168,a7168,a7168,a7168]
def a7171 := nextNode [0,1,10,11,12] #[a7170,a7169,a6147,a7170,a7170]
def a7172 := nextNode [2,10,11,12] #[a7168,a7168,a7168,a7168]
def a7173 := nextNode [0,2,10,11,12] #[a7172,a7169,a6149,a7172,a7172]
def a7174 := nextNode [1,2,10,11,12] #[a7172,a7170,a6150,a7172,a7172]
def a7175 := nextNode [0,1,2,10,11,12] #[a7174,a7173,a7171,a6151,a5127,a7174]
def a7232 := nextNode [6,10,11,12] #[a7168,a7168,a7168,a7168]
def a7233 := nextNode [0,6,10,11,12] #[a7232,a7169,a6209,a7232,a7232]
def a7234 := nextNode [1,6,10,11,12] #[a7232,a7170,a6210,a7232,a7232]
def a7235 := nextNode [0,1,6,10,11,12] #[a7234,a7233,a7171,a6211,a5187,a7234]
def a7236 := nextNode [2,6,10,11,12] #[a7232,a7172,a6212,a7232,a7232]
def a7237 := nextNode [0,2,6,10,11,12] #[a7236,a7233,a7173,a6213,a5189,a7236]
def a7238 := nextNode [1,2,6,10,11,12] #[a7236,a7234,a7174,a6214,a5190,a7236]
set_option maxRecDepth 100000 in
def a7239 := sealNode (nextNode [0,1,2,6,10,11,12] #[a7238,a7237,a7235,a7175,a6215,a5191,a3143]) [(216,-343),(224,-1029),(240,1029)] (by decide +kernel)
def a7296 := nextNode [7,10,11,12] #[a7168,a7168,a7168,a7168]
def a7297 := nextNode [0,7,10,11,12] #[a7296,a7169,a6273,a7296,a7296]
def a7298 := nextNode [1,7,10,11,12] #[a7296,a7170,a6274,a7296,a7296]
def a7299 := nextNode [0,1,7,10,11,12] #[a7298,a7297,a7171,a6275,a5251,a7298]
def a7300 := nextNode [2,7,10,11,12] #[a7296,a7172,a6276,a7296,a7296]
def a7301 := nextNode [0,2,7,10,11,12] #[a7300,a7297,a7173,a6277,a5253,a7300]
def a7302 := nextNode [1,2,7,10,11,12] #[a7300,a7298,a7174,a6278,a5254,a7300]
def a7360 := nextNode [6,7,10,11,12] #[a7296,a7232,a6336,a7296,a7296]
def a7361 := nextNode [0,6,7,10,11,12] #[a7360,a7297,a7233,a6337,a5313,a7360]
def a7362 := nextNode [1,6,7,10,11,12] #[a7360,a7298,a7234,a6338,a5314,a7360]
set_option maxRecDepth 100000 in
def a7363 := sealNode (nextNode [0,1,6,7,10,11,12] #[a7362,a7361,a7299,a7235,a6339,a5315,a3267]) [(336,-1029),(360,-343),(400,1372)] (by decide +kernel)
def a7364 := nextNode [2,6,7,10,11,12] #[a7360,a7300,a7236,a6340,a5316,a7360]
set_option maxRecDepth 100000 in
def a7365 := sealNode (nextNode [0,2,6,7,10,11,12] #[a7364,a7361,a7301,a7237,a6341,a5317,a3269]) [(216,-2058),(224,-7203),(240,6517)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a7366 := sealNode (nextNode [1,2,6,7,10,11,12] #[a7364,a7362,a7302,a7238,a6342,a5318,a3270]) [(144,2401),(160,-4802)] (by decide +kernel)
def a7367 := nextNode [0,1,2,6,7,10,11,12] #[a7366,a7365,a7363,a7366,a7239,a6343,a5319,a3271]
def a7424 := nextNode [8,10,11,12] #[a7168,a7168,a7168,a7168]
def a7425 := nextNode [0,8,10,11,12] #[a7424,a7169,a6401,a7424,a7424]
def a7426 := nextNode [1,8,10,11,12] #[a7424,a7170,a6402,a7424,a7424]
def a7427 := nextNode [0,1,8,10,11,12] #[a7426,a7425,a7171,a6403,a5379,a7426]
def a7428 := nextNode [2,8,10,11,12] #[a7424,a7172,a6404,a7424,a7424]
def a7429 := nextNode [0,2,8,10,11,12] #[a7428,a7425,a7173,a6405,a5381,a7428]
def a7488 := nextNode [6,8,10,11,12] #[a7424,a7232,a6464,a7424,a7424]
def a7489 := nextNode [0,6,8,10,11,12] #[a7488,a7425,a7233,a6465,a5441,a7488]
def a7490 := nextNode [1,6,8,10,11,12] #[a7488,a7426,a7234,a6466,a5442,a7488]
set_option maxRecDepth 100000 in
def a7491 := sealNode (nextNode [0,1,6,8,10,11,12] #[a7490,a7489,a7427,a7235,a6467,a5443,a3395]) [(216,2058),(224,7203),(240,-6517)] (by decide +kernel)
def a7492 := nextNode [2,6,8,10,11,12] #[a7488,a7428,a7236,a6468,a5444,a7488]
set_option maxRecDepth 100000 in
def a7493 := sealNode (nextNode [0,2,6,8,10,11,12] #[a7492,a7489,a7429,a7237,a6469,a5445,a3397]) [(144,-343)] (by decide +kernel)
def a7552 := nextNode [7,8,10,11,12] #[a7424,a7296,a6528,a7424,a7424]
def a7553 := nextNode [0,7,8,10,11,12] #[a7552,a7425,a7297,a6529,a5505,a7552]
def a7554 := nextNode [1,7,8,10,11,12] #[a7552,a7426,a7298,a6530,a5506,a7552]
def a7556 := nextNode [2,7,8,10,11,12] #[a7552,a7428,a7300,a6532,a5508,a7552]
def a7616 := nextNode [6,7,8,10,11,12] #[a7552,a7488,a7360,a6592,a5568,a7552]
set_option maxRecDepth 100000 in
def a7617 := sealNode (nextNode [0,6,7,8,10,11,12] #[a7616,a7553,a7489,a7361,a6593,a5569,a3521]) [(216,-12348),(224,-50421),(240,40817)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a7618 := sealNode (nextNode [1,6,7,8,10,11,12] #[a7616,a7554,a7490,a7362,a6594,a5570,a3522]) [(144,14406),(160,-33614)] (by decide +kernel)
def a7619 := nextNode [0,1,6,7,8,10,11,12] #[a7618,a7617,a7618,a7491,a7363,a6595,a5571,a3523]
set_option maxRecDepth 100000 in
def a7620 := sealNode (nextNode [2,6,7,8,10,11,12] #[a7616,a7556,a7492,a7364,a6596,a5572,a3524]) [(96,-16807)] (by decide +kernel)
def a7621 := nextNode [0,2,6,7,8,10,11,12] #[a7620,a7617,a7620,a7493,a7365,a6597,a5573,a3525]
def a7623 := nextNode [0,1,2,6,7,8,10,11,12] #[a7621,a7621,a7619,a7621,a7621,a7367,a6599,a5575,a3527]
def a7680 := nextNode [9,10,11,12] #[a7168,a7168,a7168,a7168]
def a7681 := nextNode [0,9,10,11,12] #[a7680,a7169,a6657,a7680,a7680]
def a7682 := nextNode [1,9,10,11,12] #[a7680,a7170,a6658,a7680,a7680]
def a7683 := nextNode [0,1,9,10,11,12] #[a7682,a7681,a7171,a6659,a5635,a7682]
def a7744 := nextNode [6,9,10,11,12] #[a7680,a7232,a6720,a7680,a7680]
def a7745 := nextNode [0,6,9,10,11,12] #[a7744,a7681,a7233,a6721,a5697,a7744]
def a7746 := nextNode [1,6,9,10,11,12] #[a7744,a7682,a7234,a6722,a5698,a7744]
set_option maxRecDepth 100000 in
def a7747 := sealNode (nextNode [0,1,6,9,10,11,12] #[a7746,a7745,a7683,a7235,a6723,a5699,a3651]) [(144,2401),(160,-4802)] (by decide +kernel)
def a7808 := nextNode [7,9,10,11,12] #[a7680,a7296,a6784,a7680,a7680]
def a7809 := nextNode [0,7,9,10,11,12] #[a7808,a7681,a7297,a6785,a5761,a7808]
def a7810 := nextNode [1,7,9,10,11,12] #[a7808,a7682,a7298,a6786,a5762,a7808]
def a7872 := nextNode [6,7,9,10,11,12] #[a7808,a7744,a7360,a6848,a5824,a7808]
set_option maxRecDepth 100000 in
def a7873 := sealNode (nextNode [0,6,7,9,10,11,12] #[a7872,a7809,a7745,a7361,a6849,a5825,a3777]) [(144,-14406),(160,33614)] (by decide +kernel)
set_option maxRecDepth 100000 in
def a7874 := sealNode (nextNode [1,6,7,9,10,11,12] #[a7872,a7810,a7746,a7362,a6850,a5826,a3778]) [(96,16807)] (by decide +kernel)
def a7875 := nextNode [0,1,6,7,9,10,11,12] #[a7874,a7873,a7874,a7747,a7363,a6851,a5827,a3779]
def a7936 := nextNode [8,9,10,11,12] #[a7680,a7424,a6912,a7680,a7680]
def a7937 := nextNode [0,8,9,10,11,12] #[a7936,a7681,a7425,a6913,a5889,a7936]
def a8000 := nextNode [6,8,9,10,11,12] #[a7936,a7744,a7488,a6976,a5952,a7936]
set_option maxRecDepth 100000 in
def a8001 := sealNode (nextNode [0,6,8,9,10,11,12] #[a8000,a7937,a7745,a7489,a6977,a5953,a3905]) [(96,-16807)] (by decide +kernel)
def a8064 := nextNode [7,8,9,10,11,12] #[a7936,a7808,a7552,a7040,a6016,a7936]
set_option maxRecDepth 100000 in
def a8128 := sealNode (nextNode [6,7,8,9,10,11,12] #[a8064,a8000,a7872,a7616,a7104,a6080,a4032]) [(64,823543)] (by decide +kernel)
def a8129 := nextNode [0,6,7,8,9,10,11,12] #[a8128,a8128,a8001,a7873,a7617,a7105,a6081,a4033]
def a8131 := nextNode [0,1,6,7,8,9,10,11,12] #[a8129,a8129,a8129,a8129,a7875,a7619,a7107,a6083,a4035]
def a8135 := nextNode [0,1,2,6,7,8,9,10,11,12] #[a8131,a8131,a8131,a8131,a8131,a8131,a7623,a7111,a6087,a4039]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def a8143 := sealNode (nextNode [0,1,2,3,6,7,8,9,10,11,12] #[a8135,a8135,a8135,a8135,a8135,a8135,a8135,a8135,a7119,a6095,a4047]) [(8340544,823543),(11193888,-672280),(12840048,576240),(14266720,-1109262),(15000633,46656),(15023376,2058),(15556212,444528),(16132368,806736),(16296984,-518616),(16667370,-381024),(16692640,518616),(16900576,-1411788),(17232696,-7056),(17284680,-1728720),(17870944,1195698),(18107760,1512630),(18519300,926100),(19147440,-426692),(19205200,840350),(19766916,-9072),(20162952,728),(20499024,-753228),(20577000,-600250),(20878074,31968),(20909728,-370440),(21475168,648270),(21651336,251272),(21872268,-24192),(21963240,40376),(22369365,-36288),(22403280,-3528),(22682352,-486374),(22708192,-205800),(23128092,-2664),(23197860,-515592),(23762464,729904),(23948379,-57024),(23984688,305172),(24057040,-886998),(24302520,509208),(24403600,350203),(24835356,-468720),(24854850,261792),(25088778,46656),(25126816,-1020768),(25697880,14938),(25755184,-321048),(25775400,1193934),(26017992,916104),(26047632,83300),(26529282,-7776),(26569504,105840),(26609310,355968),(27002800,-849268),(27060804,175),(27256944,-868476),(27511848,-51464),(27594840,936488),(27616500,-503860),(27876420,-246456),(28020573,25920),(28063056,1512),(28509975,30240),(28553200,-12152),(28821936,740096),(28908880,40474),(29058372,225400),(29354886,-19872),(29399392,232848),(29476980,49968),(29565900,-264348),(30067560,-1008),(30088989,13824),(30134608,296352),(30430647,6912),(30442104,-428960),(30476784,-86520),(30568720,-155526),(30685000,161700),(30973800,-77812),(31040334,-600),(31133970,-187152),(31203396,94080),(31521798,-72576),(31557708,59232),(31677750,-188760),(31843449,-34992),(31891728,196000),(32189976,-5646),(32287080,-652260),(32616540,124590),(32689272,-625632),(32726512,262640),(32752200,-75936),(32851000,-439530),(33022836,-238140),(33060456,-69328),(33331662,19296),(33357825,108),(33408400,1008),(33432210,-32256),(33671781,54432),(33722832,-196896),(33773355,77760),(33811830,-43488),(33824560,825552),(34245904,677082),(34489260,3904),(34566168,132552),(34593300,361514),(34595352,351918),(34670440,197568),(34918884,441432),(34958664,520),(35024220,910224),(35064120,-125664),(35197500,264950),(35381610,217728),(35605089,-7200),(35712495,-20736),(35766640,9576),(35820225,-43200),(36212176,-262836),(36240600,-176736),(36581688,-552888),(36692040,-376614),(36733840,-358190),(36923796,-62524),(37035180,-265280),(37064250,-682),(37146900,-403760),(37413090,-376704),(37525950,-408240),(37568700,62408),(38233377,15552),(38291344,-87633),(38321400,-5584),(38437000,-118048),(38439280,-345744),(38682072,69790),(38798760,-922600),(38842960,65800),(38915800,-281260),(38999394,64),(39312900,-337365),(39397347,-16200),(39561210,52336),(39649428,122768),(39680550,130632),(39800250,184800),(40054014,8640),(40099644,160),(40206375,-27000),(40443816,324),(40646320,743232),(40856508,-141110),(41026440,184880),(41150200,405636),(41182500,1000),(41537496,-93016),(41570100,669840),(41584816,-45500),(41695500,169050),(41743000,-1792),(41785065,-120),(41878242,-12160),(41961348,-11232),(42305571,-42336),(42353766,-5152),(42369712,-187488),(42481530,-104256),(42514875,-360),(42643125,22500),(42802056,170080),(42915015,-35424),(42980080,29008),(43332660,-1134),(43429288,-78624),(43515472,-180124),(43681000,377300),(43774830,116892),(43872444,-306408),(43922424,-36864),(43956900,-102388),(44054920,-278376),(44089500,-188332),(44222500,116375),(44320122,50976),(44370612,-184),(44504460,-318480),(44555160,-800),(44673750,141750),(44734599,-384),(44869545,19968),(45379035,5568),(45396120,409512),(45515925,3168),(45961608,760788),(46013968,14770),(46189000,-158984),(46391436,-2520),(46427850,734),(46430604,-14688),(46531380,190656),(46623720,394002),(46864818,-11448),(47006190,208512),(47059740,71112),(47201700,188756),(47238750,1840),(47381250,-96250),(47485845,-12960),(47557840,-329280),(47683350,216720),(48036807,-8448),(48147400,1620),(48150256,-561344),(48582261,-3840),(48600552,-74106),(48638700,-224900),(48747160,-18900),(48841000,34736),(49096476,11004),(49244580,-332730),(49300680,-53776),(49449400,484036),(49637500,-122500),(49705110,1304),(49744125,24),(49815948,-59328),(49855050,-86176),(50212305,13248),(50324274,10176),(50363775,27432),(50381604,-30128),(50421150,-34824),(50573250,-12912),(50765625,-3125),(50837787,-2592),(50895702,192),(50914864,429408),(51546040,-3294),(51586500,-904),(51589560,184800),(52072020,164186),(52188136,146160),(52229100,54444),(52288600,-106272),(52487500,-1600),(52720668,-19440),(52762050,67608),(52780728,39280),(52981500,-290796),(53213706,3520),(53255475,460),(53258634,-7776),(53374230,36992),(53416125,-14120),(53756703,-2592),(53918865,2592),(53980290,24032),(54043000,71504),(54185625,-700),(54551640,-175552),(54716200,-57344),(55184584,22896),(55227900,4254),(55231176,-32088),(55271250,-136),(55294096,71575),(55394500,-76494),(55747692,-23408),(55791450,-83178),(55915860,-26728),(55959750,-134488),(55979560,56760),(56023500,49008),(56192500,-4640),(56205009,-32),(56316546,7128),(56406250,12500),(56486430,-1080),(56550780,-1232),(57014685,-5568),(57186675,9568),(57836025,-32),(57857800,-255936),(57861232,178752),(58286676,-216),(58402344,75526),(58578520,-98266),(58624500,-55872),(58881438,7632),(59126340,-53568),(59172750,-1972),(59176260,53622),(59304700,54744),(59351250,60980),(59482269,21060),(59729670,23952),(59909850,528),(59956875,-1800),(59978100,-34008),(60206250,2800),(60353937,1024),(60521175,24192),(61039251,1984),(61062232,49680),(61183408,-230832),(61412500,160),(61685316,154797),(61941880,152412),(61990500,118264),(62177500,75640),(62314758,-8802),(62450010,144),(62573940,-38772),(62589268,6912),(62762700,219228),(62834200,1920),(63087255,-12456),(63227934,1536),(63299964,13968),(63349650,24080),(63399375,-80),(63540750,-41872),(63590625,2250),(63873117,8640),(63945882,-2688),(63996075,-4248),(64189125,-17280),(64262250,176),(64598391,6048),(64622712,-265312),(65423820,-119178),(65747500,-112),(65751400,-309904),(66091410,-111150),(66238788,60816),(66314248,-36216),(66366300,-86748),(66566500,-158374),(66618750,7200),(66910725,28),(66914694,1296),(66990924,48456),(67059930,-4608),(67245750,-129378),(67540473,5472),(67597497,8748),(67699984,80640),(67744215,-6912),(67821390,-8672),(67874625,3808),(68079375,-1800),(68513445,3168),(68539240,-23328),(69238620,37728),(69388900,135),(69393016,-74284),(69526600,77044),(70041972,38376),(70096950,53770),(70101108,61236),(70180968,-59308),(70253260,-52416),(70388500,20232),(70443750,320),(70656250,-9000),(70756686,-12168),(70812225,-11088),(70970130,-48096),(71050980,33880),(71106750,22504),(71321250,75620),(71402500,-192),(71478693,-13608),(71633835,-64),(71694315,-21384),(71775990,-38016),(71849925,-256),(72665775,-2240),(73377304,-130878),(73434900,20528),(73439256,-84672),(74126052,-100962),(74286940,-432),(74345250,-122),(74349660,-153846),(74434360,-124226),(74717500,117440),(75044970,-24080),(75103875,8788),(75108330,-46170),(75271350,30848),(75357100,-12876),(75416250,-16432),(75643750,7200),(75810735,11880),(76039425,9720),(76126050,-16688),(76415625,3250),(76690341,-256),(76931800,96320),(77655864,132768),(77885500,47540),(77890120,155232),(78618540,135808),(78680250,58524),(78855700,114254),(79007500,-19648),(79420770,78840),(79530724,-1728),(79593150,288),(79655625,-5),(79660350,108756),(79751100,54094),(79833250,1024),(80342262,-384),(80405325,-5856),(80647875,1600),(80739750,9800),(80803125,-600),(81162081,-5616),(81563625,-32),(82362280,26720),(83383300,-32694),(83448750,-37952),(83453700,39312),(84168084,-39612),(84234150,-58566),(84488250,-43380),(84584500,14128),(84858543,-640),(84906250,-13000),(85026942,4752),(85211490,1152),(85278375,16),(85350375,1350),(86080995,1312),(86506875,420),(87422500,-51088),(88001452,-4320),(88176088,84046),(88245300,-92184),(88506250,20),(88511500,-73080),(88899426,-960),(89075844,-1350),(89269180,10296),(89339250,25604),(89409375,-1400),(89608750,-6400),(89781250,2400),(89806563,-4968),(90180090,26472),(90250875,-972),(90523125,-2250),(90626250,128),(91100295,-4752),(91298025,64),(93132732,-35094),(93593500,32048),(94083066,810),(94287270,2880),(94474380,-54198),(94753750,-64),(94833750,-5400),(95249385,3768),(95645550,-5840),(95720625,1090),(96118750,-1680),(96621525,3672),(97567624,52624),(98563212,1296),(98777140,29034),(98973160,49904),(99343750,5600),(99785070,27288),(100200100,11203),(100278750,3888),(100581250,9000),(100803285,5508),(101022075,160),(101222550,25236),(101442250,-256),(101972871,480),(102477375,-296),(104536740,34848),(105749644,3240),(105832650,-16796),(106356250,-4360),(106828722,720),(106912575,-3402),(107357250,-16018),(107918811,4212),(109514680,-56832),(110872300,-49532),(111915804,29844),(112003650,-29484),(112246750,-640),(112469500,-22252),(113057802,-972),(113303190,-2160),(113392125,-862),(113863750,1184),(114459345,-2376),(115025625,-665),(117245128,-46272),(118698580,-18738),(118791750,15168),(119909790,-21870),(121396275,-120),(124448500,26688),(125619780,4320),(125991250,3448),(127177050,10572),(127276875,780),(127806250,2660),(128474775,-162),(133233100,16656),(134884750,480),(135590301,-108),(136261125,534),(140612164,-729),(141418750,-3120),(142046982,-162),(142749750,648),(143496441,-729),(148811124,-5184),(150655890,486),(151401250,-2136),(152193195,486),(155897368,6912),(157829980,3888),(159440490,3888),(161417025,27),(169103550,-2160),(177156100,-3456),(179352250,-108),(181182375,-108),(201313750,432)] (by decide +kernel)
def a8159 := nextNode [0,1,2,3,4,6,7,8,9,10,11,12] #[a8143,a8143,a8143,a8143,a8143,a8143,a8143,a8143,a8143,a8143,a6111,a4063]
def a8191 := nextNode [0,1,2,3,4,5,6,7,8,9,10,11,12] #[a8159,a8159,a8159,a8159,a8159,a8159,a8159,a8159,a8159,a8159,a8159,a8159,a4095]
def root := a8191
end N7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem checked7 : validAfter 0 N7.root.terms = true ∧ N7.root.terms.length = 1103 := by decide +kernel
theorem degree7 : monomialCount 7 = 1103 := by
  have hroot : N7.root.terms = numericMinor 7 := finalNode N7.root (by decide)
  rw [← root_numeric_eq 7 (by decide) (by decide), ← hroot, support_card_of_valid _ checked7.1, checked7.2]
end DiscriminantCertificate
open OMA.S_mo_512386 DiscriminantCertificate
theorem OMA.solution : type_of% @OMA.S_mo_512386.main := by
  refine ⟨DiscBridge.formula_all, ?_⟩
  simp only [List.map_cons, List.map_nil, degree1, degree2, degree3, degree4, degree5, degree6, degree7]
