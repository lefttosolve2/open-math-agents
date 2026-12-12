import OMAStatements.S_oeis_a338276

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a338276.lean (via LTS Wiki)
-- Problem: OEIS A338276
-- Credit: @RiverMint78

namespace OMAQueenRecurrence

open OMA.S_oeis_a338276 Finset

abbrev K := ZMod 2
abbrev Grid := ℕ → ℕ → K

def q : Grid := fun r k => (queenPaths (r + 1) (k + 1) : K)

private def delta : Grid := fun r k => if r = 0 ∧ k = 0 then 1 else 0

private def shift (a b : ℕ) (f : Grid) : Grid := fun r k =>
  if a ≤ r ∧ b ≤ k then f (r - a) (k - b) else 0

private theorem shift_add (a b : ℕ) (f g : Grid) :
    shift a b (f + g) = shift a b f + shift a b g := by
  funext r k
  by_cases h : a ≤ r ∧ b ≤ k <;> simp [shift, h]

private theorem shift_comp (a b c d : ℕ) (f : Grid) :
    shift a b (shift c d f) = shift (a + c) (b + d) f := by
  funext r k
  simp only [shift]
  by_cases h : a + c ≤ r ∧ b + d ≤ k
  · obtain ⟨hr, hk⟩ := h
    rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos ⟨hr, hk⟩]
    rw [show r - a - c = r - (a + c) by omega, show k - b - d = k - (b + d) by omega]
  · rw [if_neg h]
    split_ifs with h₀ h₁
    · obtain ⟨ha, hb⟩ := h₀
      obtain ⟨hc, hd⟩ := h₁
      exact False.elim (h ⟨by omega, by omega⟩)
    · rfl
    · rfl

private theorem shift_x_inj : Function.Injective (shift 1 0) := by
  intro f g h
  funext r k
  simpa [shift] using congrFun (congrFun h (r + 1)) k

private theorem k_add_self (x : K) : x + x = 0 := by
  rw [← two_mul, show (2 : K) = 0 from by decide, zero_mul]

private theorem equal_of_sum_zero {x y : K} (h : x + y = 0) : x = y := by
  calc
    x = (x + y) + y := by rw [add_assoc, k_add_self, add_zero]
    _ = y := by rw [h, zero_add]

private theorem reduce_two : (2 : Grid) = 0 := by
  funext r k
  exact (by decide : (2 : K) = 0)

private def east : Grid := fun r k => ∑ i ∈ range r, q i k

private def diagonal : Grid := fun r k =>
  ∑ i ∈ range (min r k), q (r - (i + 1)) (k - (i + 1))

private def northwest : Grid := fun r k =>
  ∑ i ∈ range k, q (r + (i + 1)) (k - (i + 1))

private def boundary : Grid := fun r k =>
  if r = 0 then northwest 0 k + q 0 k else 0

private theorem directions : q = delta + east + northwest + diagonal := by
  funext r k
  by_cases hz : r = 0 ∧ k = 0
  · obtain ⟨rfl, rfl⟩ := hz
    rw [show q 0 0 = 1 by simp [q, queenPaths]]
    simp [delta, east, northwest, diagonal]
  · have ho : ¬ (r + 1 = 1 ∧ k + 1 = 1) := by omega
    change q r k = delta r k + east r k + northwest r k + diagonal r k
    rw [show delta r k = 0 by simp [delta, hz], zero_add]
    unfold q east northwest diagonal
    rw [queenPaths]
    simp only [Nat.succ_ne_zero, or_self, if_false, ho, Nat.cast_add, Nat.cast_sum]
    rw [min_add_add_right, Nat.add_sub_cancel]
    change (∑ i : Fin k, (queenPaths (r + 1 + (i.val + 1)) (k + 1 - (i.val + 1)) : K)) +
      (∑ i : Fin (min r k), (queenPaths (r + 1 - (i.val + 1)) (k + 1 - (i.val + 1)) : K)) +
      (∑ i : Fin r, q i.val k) = _
    have hn : (∑ i : Fin k,
        (queenPaths (r + 1 + (i.val + 1)) (k + 1 - (i.val + 1)) : K)) =
        ∑ i ∈ range k, q (r + (i + 1)) (k - (i + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => q (r + (i + 1)) (k - (i + 1)))]
      apply sum_congr rfl
      intro i _
      unfold q
      have h1 : r + 1 + (i.val + 1) = r + (i.val + 1) + 1 := by omega
      have h2 : k + 1 - (i.val + 1) = k - (i.val + 1) + 1 := by have := i.isLt; omega
      rw [h1, h2]
    have hd : (∑ i : Fin (min r k),
        (queenPaths (r + 1 - (i.val + 1)) (k + 1 - (i.val + 1)) : K)) =
        ∑ i ∈ range (min r k), q (r - (i + 1)) (k - (i + 1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => q (r - (i + 1)) (k - (i + 1)))]
      apply sum_congr rfl
      intro i _
      have hi := i.isLt
      simp only [lt_min_iff] at hi
      unfold q
      have h1 : r + 1 - (i.val + 1) = r - (i.val + 1) + 1 := by omega
      have h2 : k + 1 - (i.val + 1) = k - (i.val + 1) + 1 := by omega
      rw [h1, h2]
    rw [hn, hd, Fin.sum_univ_eq_sum_range (fun i => q i k)]
    ac_rfl

private theorem east_eq : east + shift 1 0 east = shift 1 0 q := by
  funext r k
  cases r with
  | zero => simp [east, shift]
  | succ r =>
    change east (r + 1) k + shift 1 0 east (r + 1) k = shift 1 0 q (r + 1) k
    simp only [shift, Nat.le_add_left, zero_le, and_true, if_true, Nat.add_sub_cancel, tsub_zero]
    rw [show east (r + 1) k = east r k + q r k by simp [east, sum_range_succ]]
    rw [add_right_comm, k_add_self, zero_add]

private theorem diagonal_succ (r k : ℕ) :
    diagonal (r + 1) (k + 1) = q r k + diagonal r k := by
  unfold diagonal
  rw [min_add_add_right, sum_range_succ']
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  apply congrArg (fun x => x + q r k) ?_ |>.trans (add_comm _ _)
  apply sum_congr rfl
  intro i _
  rw [show r + 1 - (i + 1 + 1) = r - (i + 1) by omega,
    show k + 1 - (i + 1 + 1) = k - (i + 1) by omega]

private theorem diagonal_eq : diagonal + shift 1 1 diagonal = shift 1 1 q := by
  funext r k
  cases r with
  | zero => simp [diagonal, shift]
  | succ r =>
    cases k with
    | zero => simp [diagonal, shift]
    | succ k =>
      change diagonal (r + 1) (k + 1) + shift 1 1 diagonal (r + 1) (k + 1) =
        shift 1 1 q (r + 1) (k + 1)
      simp only [shift, Nat.le_add_left, and_self, if_true, Nat.add_sub_cancel,
        diagonal_succ, add_assoc, k_add_self, add_zero]

private theorem northwest_succ (r k : ℕ) :
    northwest r (k + 1) = q (r + 1) k + northwest (r + 1) k := by
  unfold northwest
  rw [sum_range_succ']
  simp only [Nat.zero_add, Nat.add_sub_cancel]
  rw [add_comm]
  apply congrArg (q (r + 1) k + ·)
  apply sum_congr rfl
  intro i _
  rw [show r + (i + 1 + 1) = r + 1 + (i + 1) by omega,
    show k + 1 - (i + 1 + 1) = k - (i + 1) by omega]

private theorem northwest_eq :
    shift 1 0 northwest + shift 0 1 northwest = shift 0 1 q + shift 0 1 boundary := by
  funext r k
  cases k with
  | zero =>
    cases r <;> simp [shift, northwest]
  | succ k =>
    cases r with
    | zero =>
      change (0 : K) + northwest 0 k = q 0 k + (northwest 0 k + q 0 k)
      rw [zero_add, ← add_assoc, add_comm (q 0 k), add_assoc, k_add_self, add_zero]
    | succ r =>
      change northwest r (k + 1) + northwest (r + 1) k = q (r + 1) k + 0
      simp only [northwest_succ, add_assoc, k_add_self, add_zero]

-- X and Y denote the row and column shifts. Multiply the path identity by
-- (1+X)(1+XY)(X+Y), then eliminate the three directional sums.
private theorem cleared :
    shift 1 0 q + shift 1 1 q + shift 1 2 q + shift 3 1 q =
      shift 0 1 delta + shift 1 0 delta + shift 1 1 delta + shift 1 2 delta +
      shift 2 0 delta + shift 2 1 delta + shift 2 2 delta + shift 3 1 delta +
      shift 0 1 boundary + shift 1 1 boundary + shift 1 2 boundary + shift 2 2 boundary := by
  have cQ01 := congrArg (shift 0 1) directions
  have cQ10 := congrArg (shift 1 0) directions
  have cQ11 := congrArg (shift 1 1) directions
  have cQ12 := congrArg (shift 1 2) directions
  have cQ20 := congrArg (shift 2 0) directions
  have cQ21 := congrArg (shift 2 1) directions
  have cQ22 := congrArg (shift 2 2) directions
  have cQ31 := congrArg (shift 3 1) directions
  have cE01 := congrArg (shift 0 1) east_eq
  have cE10 := congrArg (shift 1 0) east_eq
  have cE12 := congrArg (shift 1 2) east_eq
  have cE21 := congrArg (shift 2 1) east_eq
  have cB01 := congrArg (shift 0 1) diagonal_eq
  have cB10 := congrArg (shift 1 0) diagonal_eq
  have cB11 := congrArg (shift 1 1) diagonal_eq
  have cB20 := congrArg (shift 2 0) diagonal_eq
  have cA00 := congrArg (shift 0 0) northwest_eq
  have cA10 := congrArg (shift 1 0) northwest_eq
  have cA11 := congrArg (shift 1 1) northwest_eq
  have cA21 := congrArg (shift 2 1) northwest_eq
  simp only [shift_add, shift_comp, Nat.reduceAdd] at cQ01 cQ10 cQ11 cQ12 cQ20 cQ21 cQ22 cQ31 cE01 cE10 cE12 cE21 cB01 cB10 cB11 cB20 cA00 cA10 cA11 cA21
  linear_combination (norm := (ring_nf; simp [reduce_two])) cQ01 + cQ10 + cQ11 + cQ12 + cQ20 + cQ21 + cQ22 + cQ31 + cE01 + cE10 + cE12 + cE21 + cB01 + cB10 + cB11 + cB20 + cA00 + cA10 + cA11 + cA21

private theorem boundary_eq : boundary = delta := by
  funext r k
  cases r with
  | zero =>
    have h := congrFun (congrFun cleared 0) (k + 1)
    simp [shift] at h
    calc
      boundary 0 k = (delta 0 k + boundary 0 k) + delta 0 k := by
        rw [add_comm (delta 0 k), add_assoc, k_add_self, add_zero]
      _ = delta 0 k := by rw [← h, zero_add]
  | succ r => simp [delta, boundary]

private theorem parity_identity :
    q + shift 0 1 q + shift 0 2 q + shift 2 1 q =
      delta + shift 1 0 delta + shift 1 1 delta + shift 2 1 delta := by
  apply shift_x_inj
  simp only [shift_add, shift_comp, Nat.reduceAdd]
  have h := cleared
  rw [boundary_eq] at h
  linear_combination (norm := (ring_nf; simp [reduce_two])) h

theorem q_zero (r : ℕ) : q r 0 = if r = 0 ∨ r = 1 then 1 else 0 := by
  have h := congrFun (congrFun parity_identity r) 0
  change q r 0 + shift 0 1 q r 0 + shift 0 2 q r 0 + shift 2 1 q r 0 =
    delta r 0 + shift 1 0 delta r 0 + shift 1 1 delta r 0 + shift 2 1 delta r 0 at h
  simp [shift, delta] at h
  rcases r with _ | r
  · simpa using h
  · rcases r with _ | r
    · simpa using h
    · simpa using h

theorem q_one (r : ℕ) : q r 1 = if r = 0 ∨ r = 3 then 1 else 0 := by
  have h := congrFun (congrFun parity_identity r) 1
  change q r 1 + shift 0 1 q r 1 + shift 0 2 q r 1 + shift 2 1 q r 1 =
    delta r 1 + shift 1 0 delta r 1 + shift 1 1 delta r 1 + shift 2 1 delta r 1 at h
  simp only [shift, delta, zero_le, le_refl, and_true, Nat.sub_zero, Nat.sub_self,
    Nat.reduceLeDiff, and_false, if_false, add_zero, q_zero] at h
  by_cases h0 : r = 0
  · subst r
    norm_num at h ⊢
    exact equal_of_sum_zero h
  by_cases h1 : r = 1
  · subst r
    norm_num at h ⊢
    exact h
  by_cases h2 : r = 2
  · subst r
    norm_num at h ⊢
    exact h
  by_cases h3 : r = 3
  · subst r
    norm_num at h ⊢
    exact equal_of_sum_zero h
  have hR : 3 < r := by omega
  simpa [h0, h1, h3, show 2 ≤ r by omega, show r - 1 ≠ 0 by omega,
    show r - 2 ≠ 0 by omega, show r - 2 ≠ 1 by omega] using h

theorem q_recurrence (r k : ℕ) :
    q r (k + 2) = q r (k + 1) + q r k + (if 2 ≤ r then q (r - 2) (k + 1) else 0) := by
  have h := congrFun (congrFun parity_identity r) (k + 2)
  change q r (k + 2) + shift 0 1 q r (k + 2) + shift 0 2 q r (k + 2) +
    shift 2 1 q r (k + 2) = delta r (k + 2) + shift 1 0 delta r (k + 2) +
    shift 1 1 delta r (k + 2) + shift 2 1 delta r (k + 2) at h
  have hk : k + 2 - 1 = k + 1 := by omega
  have hk₁ : 1 ≤ k + 2 := by omega
  have hk₂ : 2 ≤ k + 2 := by omega
  simp [shift, delta, hk, hk₁, hk₂] at h
  let t := q r (k + 1) + q r k + (if 2 ≤ r then q (r - 2) (k + 1) else 0)
  have hz : q r (k + 2) + t = 0 := by simpa only [t, add_assoc] using h
  calc
    q r (k + 2) = (q r (k + 2) + t) + t := by rw [add_assoc, k_add_self, add_zero]
    _ = t := by rw [hz, zero_add]

end OMAQueenRecurrence

namespace OMAQueenPolynomial

open Polynomial

abbrev P := Polynomial (ZMod 2)

lemma add_sq_char_two (a b : P) : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have htwo : (2 : P) = 0 := by
    exact CharP.cast_eq_zero P 2
  calc
    (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
    _ = a ^ 2 + b ^ 2 := by rw [htwo, zero_mul, zero_mul, add_zero]

-- Start two columns earlier to put every target column at an exact power of two.
noncomputable def col : ℕ → P
  | 0 => 1 + X^2 + X^3 + X^4
  | 1 => X + X^2
  | k+2 => (1 + X^2) * col (k+1) + col k

noncomputable def column (k : ℕ) := col (k+2)

private lemma two0 : (2:P) = 0 := CharP.cast_eq_zero P 2

lemma column_zero : column 0 = 1 + X := by
  change col 2 = _
  rw [col, col, col]
  linear_combination (X^2 + X^3 + X^4)*two0

lemma column_one : column 1 = 1 + X^3 := by
  change (1+X^2)*column 0 + (X + X^2) = _
  rw [column_zero]
  linear_combination (X+X^2)*two0

lemma column_step (k : ℕ) : column (k+2) = (1 + X^2) * column (k+1) + column k := rfl

lemma column_coeff_step (k r : ℕ) : (column (k + 2)).coeff r =
    (column (k + 1)).coeff r + (column k).coeff r +
      (if 2 ≤ r then (column (k + 1)).coeff (r - 2) else 0) := by
  rw [column_step, add_mul, one_mul]
  simp only [coeff_add, coeff_X_pow_mul', add_assoc, add_comm]

lemma column_matches (q : ℕ → ℕ → ZMod 2)
    (hzero : ∀ r, q r 0 = if r = 0 ∨ r = 1 then 1 else 0)
    (hone : ∀ r, q r 1 = if r = 0 ∨ r = 3 then 1 else 0)
    (hstep : ∀ r k, q r (k + 2) = q r (k + 1) + q r k +
      (if 2 ≤ r then q (r - 2) (k + 1) else 0)) :
    ∀ r k, q r k = (column k).coeff r := by
  suffices ∀ k r, q r k = (column k).coeff r by exact fun r k => this k r
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro r
    rw [hzero, column_zero, coeff_add, coeff_one, coeff_X]
    by_cases h₀ : r = 0 <;> by_cases h₁ : r = 1 <;> simp_all [eq_comm]
  | one =>
    intro r
    rw [hone, column_one, coeff_add, coeff_one, coeff_X_pow]
    by_cases h₀ : r = 0 <;> by_cases h₁ : r = 3 <;> simp_all [eq_comm]
  | more k ih₀ ih₁ =>
    intro r
    rw [hstep, column_coeff_step, ih₀ r, ih₁ r, ih₁ (r - 2)]

-- Squaring the recurrence doubles its stride in characteristic two.
private theorem stride (n : ℕ) : ∀ k : ℕ,
    col (k+2*2^n) = (1+X^(2*2^n))*col (k+2^n) + col k := by
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    let d := 2^n
    let x : P := 1+X^(2*d)
    have e : 1+(X:P)^(2*2^(n+1)) = x^2 := by
      dsimp [x,d]
      rw [add_sq_char_two, one_pow, ← pow_mul, pow_succ 2 n, mul_assoc]
    have e1 : col (k+2*d) = x*col (k+d)+col k := ih k
    have e2 : col (k+3*d) = x*col (k+2*d)+col (k+d) := by
      have j := ih (k+d)
      change col (k+d+2*d) = x*col (k+d+d) + col (k+d) at j
      rwa [show k+d+2*d = k+3*d by omega, show k+d+d = k+2*d by omega] at j
    have e3 : col (k+4*d) = x*col (k+3*d)+col (k+2*d) := by
      have j := ih (k+2*d)
      change col (k+2*d+2*d) = x*col (k+2*d+d) + col (k+2*d) at j
      rwa [show k+2*d+2*d = k+4*d by omega, show k+2*d+d = k+3*d by omega] at j
    rw [e, show 2^(n+1) = 2*d by rw [pow_succ'],
      show 2*(2*d)=4*d by omega, e3, e2, e1]
    linear_combination (x * col (k+d))*two0

open Finset
private def edge : Finset ℕ := {0,2,3,4}
private def flip (s : Finset ℕ) := (s \ edge) ∪ (edge \ s)

private lemma edge_small {r : ℕ} (hr : r ∈ edge) : r < 8 := by
  simp [edge] at hr
  omega

private lemma at_edge (r : ℕ) : r ∈ (col 0).support ↔ r ∈ edge := by
  rcases r with _|_|_|_|_|r <;>
    simp [col, edge, mem_support_iff, coeff_add, coeff_one, coeff_X_pow]

private lemma flip_support (p : P) : (p+col 0).support = flip p.support := by
  ext r
  simp only [flip, mem_union, mem_sdiff, ← at_edge, mem_support_iff, coeff_add]
  generalize p.coeff r = a
  generalize (col 0).coeff r = b
  have cases2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  rcases cases2 a with rfl|rfl <;> rcases cases2 b with rfl|rfl <;> decide

private lemma flip_card (s : Finset ℕ) (hs : (s ∩ edge).card = 2) :
    (flip s).card = s.card ∧ (flip s ∩ edge).card = 2 := by
  have eq : flip s ∩ edge = edge \ s := by ext; simp [flip]; tauto
  have he : edge.card = 4 := by decide
  have h1 := card_sdiff_add_card_inter s edge
  have h2 := card_sdiff_add_card_inter edge s
  rw [inter_comm edge] at h2
  have hd : Disjoint (s \ edge) (edge \ s) := by
    exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  rw [eq, flip, card_union_of_disjoint hd]
  omega

-- On doubling d, toggle four low positions and append a disjoint shifted copy.
private lemma glue (p : P) (d : ℕ) (hd : 4 ≤ d)
    (h : ∀ r ∈ p.support, r < 2*d) :
    ((1+X^(2*d))*p + col 0).support =
      flip p.support ∪ p.support.image (· + 2*d) := by
  rw [add_mul, one_mul, add_right_comm, ← flip_support]
  ext r
  rw [mem_union, mem_image, mem_support_iff, coeff_add, coeff_X_pow_mul']
  by_cases hr : 2*d ≤ r
  · have hz : (p+col 0).coeff r = 0 := by
      rw [← notMem_support_iff,flip_support]
      have a : r ∉ p.support := fun w => (h r w).not_ge hr
      have b : r ∉ edge := fun w => by have := edge_small w; omega
      simp [flip,a,b]
    rw [if_pos hr, hz, zero_add, mem_support_iff, hz]
    simp only [ne_eq, not_true_eq_false, false_or, ← mem_support_iff]
    constructor
    · exact fun hh => ⟨r-2*d,hh,by omega⟩
    · rintro ⟨a,ha,rfl⟩
      simpa using ha
  · rw [if_neg hr,add_zero,mem_support_iff]
    have no : ¬ ∃ a ∈ p.support, a + 2*d = r := by rintro ⟨a,_,e⟩; omega
    exact (or_iff_left no).symm

private lemma base : (col 4).support = {1,2,3,5} := by
  have b : col 4 = X+X^2+X^3+X^5 := by
    change (1+X^2)*column 1+column 0 = _
    rw [column_one,column_zero]
    linear_combination two0
  rw [b]
  ext r
  rcases r with _|_|_|_|_|_|r <;>
    simp [mem_support_iff,coeff_add,coeff_X,coeff_X_pow]

theorem counts (n : ℕ) (hn : 2 ≤ n) :
    (col (2^n)).support.card = 2^n ∧
    ((col (2^n)).support ∩ edge).card = 2 ∧
    ∀ r ∈ (col (2^n)).support, r < 2*2^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show 2^2 = 4 by decide, base]
    exact ⟨by decide, by decide, by simp⟩
  | succ n hn ih =>
    let d := 2^n
    let s := (col d).support
    have hd : 4 ≤ d := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
    have f : ∀ r ∈ flip s, r < 2*d := by
      intro r hr
      rcases mem_union.mp hr with a|b
      · exact ih.2.2 r (mem_sdiff.mp a).1
      · have := edge_small (mem_sdiff.mp b).1
        omega
    have g : ∀ r ∈ s.image (· + 2*d), 2*d ≤ r ∧ r < 4*d := by
      intro r hr
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hr
      have : a < 2*d := ih.2.2 a ha
      omega
    have dis : Disjoint (flip s) (s.image (· + 2*d)) :=
      disjoint_left.mpr fun r hr h => (f r hr).not_ge (g r h).1
    have inter : (flip s ∪ s.image (· + 2*d)) ∩ edge = flip s ∩ edge := by
      ext r
      simp only [mem_inter,mem_union]
      have aux : r ∈ s.image (· + 2*d) → r ∈ edge → False := by
        intro a b
        have hga := (g r a).1
        have := edge_small b
        omega
      tauto
    have step := stride n 0
    simp only [zero_add] at step
    have form : (col (2^(n+1))).support = flip s ∪ s.image (· + 2*d) := by
      rw [pow_succ' 2 n, step]
      exact glue (col d) d hd ih.2.2
    rw [form, show 2^(n+1)=2*d by rw [pow_succ']]
    obtain ⟨hc,hi⟩ := flip_card s ih.2.1
    refine ⟨?_,?_,?_⟩
    · rw [card_union_of_disjoint dis, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),hc]
      have : s.card = d := ih.1
      omega
    · rw [inter]
      exact hi
    · intro r hr
      rcases mem_union.mp hr with a|b
      · have := f r a; omega
      · have := (g r b).2; omega

end OMAQueenPolynomial

namespace OMA.Proof_oeis_a338276

open OMA.S_oeis_a338276

theorem oddCount_eq_card_support (k : ℕ) (f : Polynomial (ZMod 2))
    (hcoeff : ∀ r : ℕ, f.coeff r = (queenPaths (r + 1) k : ZMod 2)) :
    oddCount k = f.support.card := by
  have hmem (r : ℕ) : r ∈ f.support ↔ Odd (queenPaths (r + 1) k) := by
    simp only [Polynomial.mem_support_iff, hcoeff, ne_eq, ZMod.natCast_eq_zero_iff_even,
      Nat.not_even_iff_odd]
  have hset : {r : ℕ | 0 < r ∧ Odd (queenPaths r k)} =
      Nat.succ '' (↑f.support : Set ℕ) := by
    ext r
    change (0 < r ∧ Odd (queenPaths r k)) ↔ ∃ s ∈ f.support, Nat.succ s = r
    constructor
    · rintro ⟨hr, hodd⟩
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      exact ⟨s, (hmem s).2 hodd, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨Nat.succ_pos s, (hmem s).1 hs⟩
  rw [oddCount, hset, Set.ncard_image_of_injective _ Nat.succ_injective,
    Set.ncard_coe_finset]

theorem card_support_base : (1 + Polynomial.X : Polynomial (ZMod 2)).support.card = 2 := by
  have hs : (1 + Polynomial.X : Polynomial (ZMod 2)).support = {0, 1} := by
    ext r
    rcases r with _ | _ | r <;>
      simp [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X]
  rw [hs]
  decide

end OMA.Proof_oeis_a338276

open OMA.S_oeis_a338276

theorem OMA.solution : type_of% @OMA.S_oeis_a338276.main := by
  intro n hn
  have hmatch := OMAQueenPolynomial.column_matches OMAQueenRecurrence.q
    OMAQueenRecurrence.q_zero OMAQueenRecurrence.q_one OMAQueenRecurrence.q_recurrence
  have hcount (k : ℕ) : oddCount (k + 1) = (OMAQueenPolynomial.column k).support.card :=
    OMA.Proof_oeis_a338276.oddCount_eq_card_support (k + 1) _ (fun r => (hmatch r k).symm)
  by_cases hn₁ : n = 1
  · subst n
    change oddCount (0 + 1) = 2
    rw [hcount, OMAQueenPolynomial.column_zero]
    exact OMA.Proof_oeis_a338276.card_support_base
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    have hp : 2 ≤ (2 : ℕ) ^ (m + 2) := by
      have hpos : 0 < (2 : ℕ) ^ m := by positivity
      rw [pow_add]
      norm_num
      omega
    have hindex : 2 ^ (m + 2) - 1 = (2 ^ (m + 2) - 2) + 1 := by omega
    rw [hindex, hcount]
    change (OMAQueenPolynomial.col (2^(m+2)-2+2)).support.card = _
    rw [Nat.sub_add_cancel hp]
    exact (OMAQueenPolynomial.counts (m+2) (by omega)).1
