import OMAStatements.S_oeis_a380645

open OMA.S_oeis_a380645 Finset
namespace HankelWalk

-- Return walks give the fixed point. Splitting them at even or odd times
-- gives the two Hankel factorizations for arbitrary nonnegative weights.

-- P t h counts weighted prefixes ending at h. D h is the extra factor
-- acquired by reversing such a prefix.
def P (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | t+1, 0 => w 0 * P w t 1
  | t+1, h+1 => P w t h + w (h+1) * P w t (h+2)

def D (w : ℕ → ℕ) (h : ℕ) := ∏ k ∈ range h, w k

variable (w : ℕ → ℕ)

lemma ds (h : ℕ) : D w (h+1) = D w h * w h := prod_range_succ _ _

lemma high (t h : ℕ) (ht : t < h) : P w t h = 0 := by
  induction t generalizing h with
  | zero => simp [P, show h ≠ 0 by omega]
  | succ t ih =>
    cases h with
    | zero => omega
    | succ h => rw [P, ih h (by omega), ih (h+2) (by omega)]; simp

lemma diag (t : ℕ) : P w t t = 1 := by
  induction t with
  | zero => simp [P]
  | succ t ih => rw [P, ih, high w t (t+2) (by omega)]; simp

lemma parity (t h : ℕ) (ht : t % 2 ≠ h % 2) : P w t h = 0 := by
  induction t generalizing h with
  | zero => simp [P, show h ≠ 0 by omega]
  | succ t ih =>
    cases h with
    | zero => rw [P, ih 1 (by omega), mul_zero]
    | succ h => rw [P, ih h (by omega), ih (h+2) (by omega)]; simp

def edge (w : ℕ → ℕ) (i j : ℕ) :=
  (if j = i+1 then 1 else 0) + (if i = j+1 then w j else 0)

def path {N t : ℕ} (p : Fin (t+1) → Fin (N+1)) :=
  (∏ i : Fin t, edge w (p i.castSucc).val (p i.succ).val) *
    (if p (Fin.last t) = 0 then 1 else 0)

def Z (N t h : ℕ) :=
  ∑ p : Fin (t+1) → Fin (N+1), if (p 0).val = h then path w p else 0

lemma cut {N t : ℕ} (x : Fin (N+1)) (p : Fin (t+1) → Fin (N+1)) :
    path w (Fin.cons x p : Fin (t+2) → Fin (N+1)) =
      edge w x.val (p 0).val * path w p := by
  unfold path
  rw [Fin.prod_univ_succ]
  simp [← Fin.succ_last, Fin.castSucc_succ]

lemma peel (N t h : ℕ) (hh : h ≤ N) :
    Z w N (t+1) h = ∑ p : Fin (t+1) → Fin (N+1), edge w h (p 0).val * path w p := by
  unfold Z
  rw [← (Fin.consEquiv (fun _ : Fin (t+2) => Fin (N+1))).sum_comp, Fintype.sum_prod_type]
  let x : Fin (N+1) := ⟨h, by omega⟩
  rw [sum_eq_single x]
  · simp [Fin.consEquiv, cut, x]
  · intro y _ hy
    have ne : y.val ≠ h := fun e => hy (Fin.ext e)
    simp [Fin.consEquiv, ne]
  · simp

lemma Zstep (N t h : ℕ) (hh : h ≤ N) :
    Z w N (t+1) h = Z w N t (h+1) +
      (if h = 0 then 0 else w (h-1) * Z w N t (h-1)) := by
  rw [peel w N t h hh]
  cases h with
  | zero => simp [edge, Z, ite_mul]
  | succ h =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Z, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    simp [edge, add_mul, ite_mul, mul_ite, eq_comm]
    split <;> simp_all

lemma Z_eq (N t h : ℕ) (ht : t+h ≤ 2*N) : Z w N t h = D w h * P w t h := by
  induction t generalizing h with
  | zero =>
    unfold Z
    rw [sum_eq_single 0]
    · cases h <;> simp [path, D, P]
    · intro p _ hp
      have ne : p 0 ≠ 0 := by
        intro e
        apply hp
        funext j
        rw [show j = 0 by omega]; exact e
      simp [path, ne]
    · simp
  | succ t ih =>
    by_cases hn : h ≤ N
    · rw [Zstep w N t h hn, ih (h+1) (by omega)]
      cases h with
      | zero => simp [P, D]
      | succ h =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih h (by omega), P, ds w (h+1), ds w h]
        ring
    · rw [high w (t+1) h (by omega), mul_zero]
      exact sum_eq_zero fun p _ => if_neg (by have := (p 0).isLt; omega)

lemma moment_eq (a : ℕ → ℕ) (n : ℕ) : moment a n = P (weight a) (2*n) 0 := by
  classical
  have he := Z_eq (weight a) n (2*n) 0 (by omega)
  simp [D] at he
  rw [← he]
  unfold moment Z
  apply sum_congr rfl
  intro p _
  by_cases hp : IsDyck p
  · rw [if_pos hp, if_pos (by simp [hp.1])]
    unfold path
    rw [if_pos hp.2.1, mul_one]
    apply prod_congr rfl
    intro i _
    rcases hp.2.2 i with h | h
    · simp [edge, h]; omega
    · simp [edge, h]; omega
  · rw [if_neg hp]
    by_cases hs : p 0 = 0
    · rw [if_pos (by simp [hs])]
      unfold path
      by_cases hl : p (Fin.last (2*n)) = 0
      · have hb : ¬ ∀ i : Fin (2*n), (p i.succ).val = (p i.castSucc).val + 1 ∨
            (p i.castSucc).val = (p i.succ).val + 1 := fun hv => hp ⟨hs, hl, hv⟩
        push Not at hb
        obtain ⟨i, hi, hj⟩ := hb
        rw [prod_eq_zero (mem_univ i) (by simp [edge, hi, hj]), zero_mul]
      · simp [hl]
    · rw [if_neg (show (p 0).val ≠ 0 from fun e => hs (Fin.ext e))]

-- Discrete summation by parts. The two boundary terms account for
-- crossings of the top edge of the truncated sum.
def pair (t u m : ℕ) := ∑ h ∈ range m, P w t h * D w h * P w u h

lemma transfer (t u m : ℕ) :
    pair w (t+1) u (m+1) + P w t m * D w (m+1) * P w u (m+1) =
    pair w t (u+1) (m+1) + P w t (m+1) * D w (m+1) * P w u m := by
  induction m with
  | zero =>
    unfold pair
    rw [sum_range_succ, sum_range_succ]
    simp [P, ds]
    ring
  | succ m ih =>
    unfold pair at *
    rw [sum_range_succ _ (m+1), sum_range_succ _ (m+1), ds w (m+1)]
    simp only [P]
    convert congrArg (· + (P w t (m+2) * w (m+1) * D w (m+1) * P w u (m+1) +
      P w t (m+1) * D w (m+1) * w (m+1) * P w u (m+2))) ih using 1 <;> ring

lemma splitAt (t u m : ℕ) (ht : t < m) : pair w t u m = P w (t+u) 0 := by
  induction t generalizing u with
  | zero =>
    unfold pair
    rw [sum_eq_single 0]
    · simp [P, D]
    · intro h _ hh; simp [P, hh]
    · simp [ht]
  | succ t ih =>
    obtain _ | m := m
    · omega
    have e := transfer w t u m
    rw [high w t m (by omega), high w t (m+1) (by omega)] at e
    simpa [ih (u+1) (by omega), Nat.succ_add, Nat.add_assoc] using e

lemma halves (b i j n : ℕ) (hb : b ≤ 1) (hi : i < n) :
    P w (2*(b+i+j)) 0 = ∑ k ∈ range n,
      P w (2*i+b) (2*k+b) * D w (2*k+b) * P w (2*j+b) (2*k+b) := by
  rw [show 2*(b+i+j) = (2*i+b)+(2*j+b) by omega, ← splitAt w _ _ (2*n) (by omega)]
  clear hi
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    unfold pair at *
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    interval_cases b
    · rw [parity w (2*i+0) (2*n+1) (by omega)]; simp
    · rw [parity w (2*i+1) (2*n) (by omega)]; simp

-- The even and odd blocks both have a unit lower triangular left factor.
lemma determinant (a : ℕ → ℕ) (ha : ∀ n, a n = P w (2*n) 0)
    (b n : ℕ) (hb : b ≤ 1) :
    hankel a b n = ∏ k ∈ range n, (D w (2*k+b) : ℤ) := by
  let L : Matrix (Fin n) (Fin n) ℤ := fun i k => P w (2*i.val+b) (2*k.val+b)
  let d : Fin n → ℤ := fun k => D w (2*k.val+b)
  have hl : L.IsLowerTriangular := by
    intro i j hij
    change i.val < j.val at hij
    simp [L, high w (2*i.val+b) (2*j.val+b) (by omega)]
  have hone : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hl]
    simp [L, diag]
  have fac : (fun i j : Fin n => (a (b+i.val+j.val) : ℤ) : Matrix (Fin n) (Fin n) ℤ) =
      L * Matrix.diagonal d * L.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    rw [ha (b+i.val+j.val), halves w b i.val j.val n hb i.isLt,
      ← Fin.sum_univ_eq_sum_range (fun k => P w (2*i.val+b) (2*k+b) * D w (2*k+b) * P w (2*j.val+b) (2*k+b)) n]
    push_cast
    apply sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  unfold hankel
  rw [fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hone,
    one_mul, mul_one, Matrix.det_diagonal]
  exact Fin.prod_univ_eq_prod_range (fun k => (D w (2*k+b) : ℤ)) n

lemma blocks (b n : ℕ) :
    (D w (2*n+b) : ℤ) = D w b *
      ∏ i ∈ range n, ((w (2*i+b) * w (2*i+b+1) : ℕ) : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+b = 2*n+b+1+1 by omega, ds, ds, prod_range_succ]
    push_cast at *
    rw [ih]
    ring

lemma collect (f : ℕ → ℤ) (n : ℕ) :
    (∏ k ∈ range n, ∏ i ∈ range k, f i) = ∏ i ∈ range (n-1), f i ^ (n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [prod_range_succ f, ← mul_assoc, ← prod_mul_distrib, prod_range_succ _ n]
      simp only [show n+1-n = 1 by omega, pow_one]
      apply congrArg (· * f n)
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega, pow_succ]

lemma formula (b n : ℕ) :
    (∏ k ∈ range n, (D w (2*k+b) : ℤ)) =
    (D w b : ℤ)^n * ∏ i ∈ range (n-1), ((w (2*i+b) * w (2*i+b+1) : ℕ) : ℤ)^(n-1-i) := by
  simp_rw [blocks w b]
  rw [prod_mul_distrib, prod_const, card_range, collect]

-- A return walk of length 2n never uses an edge whose lower end is n.
lemma depends (v : ℕ → ℕ) (n : ℕ) (e : ∀ i < n, w i = v i)
    (t h : ℕ) (ht : t+h ≤ 2*n) : P w t h = P v t h := by
  induction t generalizing h with
  | zero => rfl
  | succ t ih =>
    cases h with
    | zero => rw [P, P, e 0 (by omega), ih 1 (by omega)]
    | succ h =>
      rw [P, P, ih h (by omega), ih (h+2) (by omega)]
      by_cases hh : h+1 < n
      · rw [e (h+1) hh]
      · rw [high v t (h+2) (by omega), mul_zero, mul_zero]

noncomputable def selfMoments : ℕ → ℕ := fun n =>
  Nat.strongRecOn n fun m prev =>
    P (weight (fun i => if h : i < m then prev i h else 0)) (2*m) 0

lemma idx (i : ℕ) (hi : 0 < i) : 1 + (i - 2 ^ i.log2) ≤ i := by
  have hp : 0 < (2:ℕ)^i.log2 := by positivity
  omega

lemma fixed (n : ℕ) : selfMoments n = P (weight selfMoments) (2*n) 0 := by
  conv => lhs; unfold selfMoments; rw [Nat.strongRecOn_eq]
  refine depends _ _ n ?_ _ _ (by omega)
  intro i hi
  unfold weight
  split
  · rfl
  · simp only [dif_pos (lt_of_le_of_lt (idx i (by omega)) hi)]; rfl

lemma positive (n : ℕ) : 0 < selfMoments n := by
  induction n with
  | zero => rw [fixed]; simp [P]
  | succ n ih =>
    rw [fixed] at ih
    rw [fixed, Nat.mul_succ, P, P]
    simp only [weight, ↓reduceIte, one_mul]
    exact lt_of_lt_of_le ih (Nat.le_add_right _ _)

lemma initial : selfMoments 0 = 1 ∧ selfMoments 1 = 1 ∧ selfMoments 2 = 2 ∧ selfMoments 3 = 5 ∧ selfMoments 4 = 15 ∧ selfMoments 5 = 52 := by
  let v : ℕ → ℕ := fun i => if i = 3 then 2 else 1
  have h0 : selfMoments 0 = 1 := by rw [fixed]; rfl
  have h1 : selfMoments 1 = 1 := by rw [fixed]; rfl
  have h2 : selfMoments 2 = 2 := by
    rw [fixed, depends (weight selfMoments) v 2 ?_ 4 0 (by decide)]
    · decide +kernel
    · intro i hi
      interval_cases i
      · rfl
      · exact h1
  have eq (n : ℕ) (hn : n ≤ 5) : selfMoments n = P v (2*n) 0 := by
    rw [fixed]
    refine depends _ _ 5 ?_ _ _ (by omega)
    intro i hi
    interval_cases i
    · rfl
    · exact h1
    · exact h1
    · exact h2
    · exact h1
  refine ⟨h0, h1, h2, ?_, ?_, ?_⟩
  · rw [eq 3 (by decide)]; decide +kernel
  · rw [eq 4 (by decide)]; decide +kernel
  · rw [eq 5 (by decide)]; decide +kernel

end HankelWalk
open HankelWalk

theorem OMA.solution : type_of% @OMA.S_oeis_a380645.main := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := initial
  refine ⟨selfMoments, fun n => (fixed n).trans (moment_eq selfMoments n).symm, h0,h1,h2,h3,h4,h5, ?_⟩
  intro n
  have pos (b : ℕ) (hb : b ≤ 1) : 0 < hankel selfMoments b n := by
    rw [determinant (weight selfMoments) selfMoments fixed b n hb]
    apply prod_pos
    intro k _
    apply Int.natCast_pos.mpr
    apply prod_pos
    intro i _
    unfold weight
    split
    · decide
    · exact positive _
  refine ⟨?_, ?_, pos 0 (by decide), pos 1 (by decide)⟩
  · rw [determinant _ _ fixed 0 n (by decide), formula]
    simp [D]
  · rw [determinant _ _ fixed 1 n (by decide), formula]
    simp [D, Nat.add_assoc]
