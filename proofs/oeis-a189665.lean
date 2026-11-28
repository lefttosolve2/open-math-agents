import OMAStatements.S_oeis_a189665
import Mathlib

/-!
Proof of the conjecture of the statement oeis-a189665 (OEIS A189665): 2 a(n) = A284794(n).

Method: let x and y be the fixed points of 0 -> 010, 1 -> 001 and 0 -> 01, 1 -> 0011 (as limits of
the nested iterates). With D(w) replacing each letter c by (1-c, c) and G(w) = 0 :: D(w), the
word identity tau(G(w)) = G(sigma(w)) ++ [1] holds letter by letter, so G(sigma^k(0)) is a prefix of
tau^(k+2)(0). Hence y(0) = 0, y(2m+1) = 1 - x(m) and y(2m+2) = x(m). A drop 1, 0 in y therefore
occurs exactly at positions 2m+1 with x(m) = 0, because x never has two consecutive ones. So the
positions of -1 in the differences of A284775 are exactly twice the positions of 0 in A189664,
and the n-th ones correspond under doubling.
-/

namespace OMA.S_oeis_a189665

/-! ## Generic list facts -/

theorem getD_prefix {u v : List ℕ} (h : u <+: v) {j : ℕ} (hj : j < u.length) :
    u.getD j 0 = v.getD j 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_left hj]

theorem prefix_flatMap {u v : List ℕ} (f : ℕ → List ℕ) (h : u <+: v) :
    u.flatMap f <+: v.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  rw [List.flatMap_append]
  exact List.prefix_append _ _

theorem iterA_succ (k : ℕ) : iterA (k + 1) = (iterA k).flatMap sigma := by
  unfold iterA
  rw [Function.iterate_succ_apply']

theorem iterB_succ (k : ℕ) : iterB (k + 1) = (iterB k).flatMap tau := by
  unfold iterB
  rw [Function.iterate_succ_apply']

theorem iterA_prefix_succ (k : ℕ) : iterA k <+: iterA (k + 1) := by
  induction k with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ k ih => rw [iterA_succ, iterA_succ (k + 1)]; exact prefix_flatMap sigma ih

theorem iterB_prefix_succ (k : ℕ) : iterB k <+: iterB (k + 1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih => rw [iterB_succ, iterB_succ (k + 1)]; exact prefix_flatMap tau ih

theorem iterA_prefix {k m : ℕ} (h : k ≤ m) : iterA k <+: iterA m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · rw [h1]
    · exact (ih (by omega)).trans (iterA_prefix_succ m)

theorem iterB_prefix {k m : ℕ} (h : k ≤ m) : iterB k <+: iterB m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · rw [h1]
    · exact (ih (by omega)).trans (iterB_prefix_succ m)

theorem length_flatMap_sigma (w : List ℕ) : (w.flatMap sigma).length = 3 * w.length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    rcases c with _ | c <;> simp [sigma] <;> ring

theorem length_iterA (k : ℕ) : (iterA k).length = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterA_succ, length_flatMap_sigma, ih, pow_succ]; ring

theorem length_flatMap_tau (w : List ℕ) : 2 * w.length ≤ (w.flatMap tau).length := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    rcases c with _ | c <;> simp only [tau, List.length_cons, List.length_nil] <;> omega

theorem length_iterB (k : ℕ) : 2 ^ k ≤ (iterB k).length := by
  induction k with
  | zero => simp [iterB]
  | succ k ih => rw [iterB_succ, pow_succ]; have := length_flatMap_tau (iterB k); omega

/-! ## The two infinite words -/

def x (j : ℕ) : ℕ := (iterA (j + 1)).getD j 0
def y (j : ℕ) : ℕ := (iterB (j + 1)).getD j 0

theorem x_eq {k j : ℕ} (hj : j < 3 ^ k) : (iterA k).getD j 0 = x j := by
  unfold x
  have hj1 : j < 3 ^ (j + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases le_total k (j + 1) with h | h
  · exact getD_prefix (iterA_prefix h) (by rw [length_iterA]; exact hj)
  · exact (getD_prefix (iterA_prefix h) (by rw [length_iterA]; exact hj1)).symm

theorem y_eq {k j : ℕ} (hj : j < 2 ^ k) : (iterB k).getD j 0 = y j := by
  unfold y
  have hj1 : j < 2 ^ (j + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rcases le_total k (j + 1) with h | h
  · exact getD_prefix (iterB_prefix h) (lt_of_lt_of_le hj (length_iterB k))
  · exact (getD_prefix (iterB_prefix h) (lt_of_lt_of_le hj1 (length_iterB _))).symm

theorem flatMap_sigma_getD (w : List ℕ) : ∀ t r, t < w.length → r < 3 →
    (w.flatMap sigma).getD (3 * t + r) 0 = (sigma (w.getD t 0)).getD r 0 := by
  induction w with
  | nil => intro t r ht; simp at ht
  | cons c w ih =>
    intro t r ht hr
    rw [List.flatMap_cons]
    have hc : (sigma c).length = 3 := by rcases c with _ | c <;> rfl
    rcases t with _ | t
    · rw [List.getD_append _ _ _ _ (by omega)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by omega), hc,
        show 3 * (t + 1) + r - 3 = 3 * t + r by omega, ih t r (by simp at ht; omega) hr]
      simp

theorem x_rec (t r : ℕ) (hr : r < 3) : x (3 * t + r) = (sigma (x t)).getD r 0 := by
  have h1 : t < 3 ^ (t + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [← x_eq (k := t + 2) (by rw [pow_succ]; omega), iterA_succ,
    flatMap_sigma_getD _ t r (by rw [length_iterA]; exact h1) hr, x_eq h1]

theorem x_le (j : ℕ) : x j ≤ 1 := by
  have := x_rec (j / 3) (j % 3) (Nat.mod_lt _ (by norm_num))
  rw [show 3 * (j / 3) + j % 3 = j by omega] at this
  rw [this]
  rcases x (j / 3) with _ | c <;> rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h | h | h <;>
    simp [sigma, h]

theorem x_three (t : ℕ) : x (3 * t) = 0 := by
  have := x_rec t 0 (by norm_num)
  rw [add_zero] at this
  rw [this]; rcases x t with _ | c <;> simp [sigma]

theorem x_no_11 (j : ℕ) (h : x j = 1) : x (j + 1) = 0 := by
  rcases (show j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 by omega) with h3 | h3 | h3
  · have := x_three (j / 3); rw [show 3 * (j / 3) = j by omega] at this; omega
  · have e1 := x_rec (j / 3) 1 (by norm_num)
    have e2 := x_rec (j / 3) 2 (by norm_num)
    rw [show 3 * (j / 3) + 1 = j by omega] at e1
    rw [show 3 * (j / 3) + 2 = j + 1 by omega] at e2
    rw [e2]; rw [e1] at h
    rcases hx : x (j / 3) with _ | c <;> rw [hx] at h <;> simp [sigma] at h ⊢
  · have := x_three (j / 3 + 1); rw [show 3 * (j / 3 + 1) = j + 1 by omega] at this; exact this

/-! ## The doubling coding -/

def D (w : List ℕ) : List ℕ := w.flatMap (fun c => [1 - c, c])
def G (w : List ℕ) : List ℕ := 0 :: D w

theorem D_append (u v : List ℕ) : D (u ++ v) = D u ++ D v := by simp [D, List.flatMap_append]

theorem key (w : List ℕ) : 1 :: (D w).flatMap tau = D (w.flatMap sigma) ++ [1] := by
  induction w with
  | nil => simp [D]
  | cons c w ih =>
    have e : D (c :: w) = [1 - c, c] ++ D w := by simp [D]
    rw [e, List.flatMap_append]
    simp only [List.flatMap_cons]
    rw [D_append, List.append_assoc (D (sigma c)), ← ih]
    rcases c with _ | c
    · simp [tau, sigma, D]
    · have : 1 - (c + 1) = 0 := by omega
      rw [this]
      simp [tau, sigma, D]

theorem G_tau (w : List ℕ) : (G w).flatMap tau = G (w.flatMap sigma) ++ [1] := by
  unfold G
  rw [List.flatMap_cons]
  have := key w
  simp only [tau, List.cons_append, List.nil_append]
  exact congrArg (List.cons 0) this

theorem G_prefix (k : ℕ) : G (iterA k) <+: iterB (k + 2) := by
  induction k with
  | zero => exact ⟨[0, 1, 1], by simp [G, D, iterA, iterB, tau]⟩
  | succ k ih =>
    have := prefix_flatMap tau ih
    rw [G_tau, ← iterA_succ, ← iterB_succ] at this
    exact (List.prefix_append _ _).trans this

theorem length_G (w : List ℕ) : (G w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [G, D]
  | cons c w ih => simp [G, D] at ih ⊢; omega

theorem D_getD (w : List ℕ) : ∀ m, m < w.length →
    (D w).getD (2 * m) 0 = 1 - w.getD m 0 ∧ (D w).getD (2 * m + 1) 0 = w.getD m 0 := by
  induction w with
  | nil => intro m hm; simp at hm
  | cons c w ih =>
    intro m hm
    have e : D (c :: w) = [1 - c, c] ++ D w := by simp [D]
    rw [e]
    rcases m with _ | m
    · simp
    · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega),
        List.getD_append_right _ _ _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show 2 * (m + 1) - 2 = 2 * m by omega, show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega]
      simpa using ih m (by simp at hm; omega)

theorem y_odd (m : ℕ) : y (2 * m + 1) = 1 - x m ∧ y (2 * m + 2) = x m := by
  have hm : m < 3 ^ (m + 1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen : (G (iterA (m + 1))).length = 2 * 3 ^ (m + 1) + 1 := by rw [length_G, length_iterA]
  have hB : ∀ j, j < 2 * 3 ^ (m + 1) + 1 → (G (iterA (m + 1))).getD j 0 = y j := by
    intro j hj
    rw [getD_prefix ((G_prefix (m + 1)).trans (iterB_prefix (show m + 1 + 2 ≤ m + 3 + j + 1 by omega)))
      (by rw [hlen]; exact hj)]
    apply y_eq
    calc j < 2 ^ (j + 1) := Nat.lt_pow_self (by norm_num) |>.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ ≤ 2 ^ (m + 3 + j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD := D_getD (iterA (m + 1)) m (by rw [length_iterA]; exact hm)
  rw [x_eq hm] at hD
  have e1 := hB (2 * m + 1) (by omega)
  have e2 := hB (2 * m + 2) (by omega)
  simp only [G, List.getD_cons_succ] at e1 e2
  exact ⟨e1.symm.trans hD.1, e2.symm.trans hD.2⟩

/-! ## Positions -/

theorem y_zero : y 0 = 0 := by simp [y, iterB, tau]

theorem y_le (j : ℕ) : y j ≤ 1 := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · rcases m with _ | m
    · simp at hm; subst hm; rw [y_zero]; omega
    · rw [show j = 2 * m + 2 by omega, (y_odd m).2]; exact x_le m
  · rw [hm, (y_odd m).1]; omega

theorem A189664_eq (i : ℕ) (hi : 1 ≤ i) : A189664 i = x (i - 1) := by
  unfold A189664
  apply x_eq
  calc i - 1 < i := by omega
    _ < 3 ^ i := Nat.lt_pow_self (by norm_num)

theorem A284793_eq (i : ℕ) (hi : 1 ≤ i) : A284793 i = (y i : ℤ) - (y (i - 1) : ℤ) := by
  unfold A284793 A284775
  rw [Nat.add_sub_cancel]
  have : (iterB i).getD (i - 1) 0 = y (i - 1) := by
    apply y_eq
    calc i - 1 < i := by omega
      _ < 2 ^ i := Nat.lt_pow_self (by norm_num)
  rw [this]
  rfl

theorem q_iff (i : ℕ) : (1 ≤ i ∧ A284793 i = -1) ↔
    (Even i ∧ (1 ≤ i / 2 ∧ A189664 (i / 2) = 0)) := by
  constructor
  · rintro ⟨hi, h⟩
    rw [A284793_eq i hi] at h
    have h1 := y_le i
    have h2 := y_le (i - 1)
    have hy1 : y (i - 1) = 1 := by omega
    have hy0 : y i = 0 := by omega
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e := y_odd m'
      rw [show i = 2 * m' + 2 by omega] at hy0
      rw [show i - 1 = 2 * m' + 1 by omega] at hy1
      refine ⟨⟨m' + 1, hm⟩, by omega, ?_⟩
      rw [A189664_eq _ (by omega), show i / 2 - 1 = m' by omega]
      omega
    · exfalso
      rcases m with _ | m
      · rw [show i - 1 = 0 by omega, y_zero] at hy1; omega
      · have e1 := (y_odd m).2
        have e2 := (y_odd (m + 1)).1
        rw [show i - 1 = 2 * m + 2 by omega] at hy1
        rw [show i = 2 * (m + 1) + 1 by omega] at hy0
        have hx1 : x m = 1 := by omega
        have hx2 := x_no_11 m hx1
        omega
  · rintro ⟨⟨m, hm⟩, hm1, h⟩
    rw [A189664_eq _ hm1] at h
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [show i / 2 - 1 = m' by omega] at h
    have e := y_odd m'
    refine ⟨by omega, ?_⟩
    rw [A284793_eq i (by omega), show i = 2 * m' + 2 by omega,
      show 2 * m' + 2 - 1 = 2 * m' + 1 by omega, e.1, e.2, h]
    norm_num

theorem nth_double (p q : ℕ → Prop) (hinf : (setOf p).Infinite)
    (hq : ∀ i, q i ↔ (Even i ∧ p (i / 2))) (k : ℕ) : Nat.nth q k = 2 * Nat.nth p k := by
  classical
  have hcount : ∀ j, Nat.count q (2 * j) = Nat.count p j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.count_succ, Nat.count_succ, ih,
        Nat.count_succ]
      have h1 : q (2 * j) ↔ p j := by
        rw [hq]; simp [Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
      have h2 : ¬ q (2 * j + 1) := by
        rw [hq]; rintro ⟨he, _⟩; exact (Nat.not_even_iff_odd.mpr ⟨j, rfl⟩) he
      by_cases hp : p j
      · simp [h1.mpr hp, h2, hp]
      · simp [show ¬ q (2 * j) from fun h => hp (h1.mp h), h2, hp]
  set m := Nat.nth p k with hm
  have hpm : p m := Nat.nth_mem_of_infinite hinf k
  have hcm : Nat.count p m = k := Nat.count_nth_of_infinite hinf k
  have hqm : q (2 * m) := by
    rw [hq]; refine ⟨⟨m, by ring⟩, ?_⟩; rwa [Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  have := Nat.nth_count hqm
  rw [hcount, hcm] at this
  exact this

theorem p_infinite : (setOf (fun i => 1 ≤ i ∧ A189664 i = 0)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  refine ⟨3 * N + 1, ⟨by omega, ?_⟩, by omega⟩
  rw [A189664_eq _ (by omega), Nat.add_sub_cancel, x_three]

theorem conjecture : ∀ n : ℕ, 1 ≤ n → 2 * a n = A284794 n := by
  intro n _
  unfold a A284794
  exact (nth_double _ _ p_infinite q_iff (n - 1)).symm

end OMA.S_oeis_a189665

theorem OMA.solution : type_of% @OMA.S_oeis_a189665.main :=
  OMA.S_oeis_a189665.conjecture
