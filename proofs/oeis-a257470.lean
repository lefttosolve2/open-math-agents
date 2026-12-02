import OMAStatements.S_oeis_a257470
import Mathlib

namespace OMA.A257470Proof

open OMA.S_oeis_a257470

/-! ## The leader set `L = {o * 8 ^ c : o = 2 or o odd ≥ 3}` -/

def L (n : ℕ) : Prop := ∃ c o : ℕ, n = o * 8 ^ c ∧ (o = 2 ∨ (o % 2 = 1 ∧ 3 ≤ o))

noncomputable instance instDecL : DecidablePred L := Classical.decPred _

theorem q0 {n : ℕ} (h : n % 2 = 1) (h3 : 3 ≤ n) : L n :=
  ⟨0, n, by simp, Or.inr ⟨h, h3⟩⟩

theorem q1 : L 2 := ⟨0, 2, by norm_num, Or.inl rfl⟩

theorem q2 {m : ℕ} (h : L m) : L (8 * m) := by
  obtain ⟨c, o, rfl, ho⟩ := h
  exact ⟨c + 1, o, by ring, ho⟩

theorem q3 {n : ℕ} (h : L n) : 2 ≤ n := by
  obtain ⟨c, o, rfl, ho⟩ := h
  have h1 : 1 ≤ 8 ^ c := Nat.one_le_pow c 8 (by norm_num)
  have h2 : 2 ≤ o := by omega
  have h3 := Nat.mul_le_mul h2 h1
  omega

theorem q4 {m : ℕ} (h : L (8 * m)) : L m := by
  obtain ⟨c, o, he, ho⟩ := h
  cases c with
  | zero =>
    rw [pow_zero, mul_one] at he
    exfalso
    omega
  | succ c =>
    refine ⟨c, o, ?_, ho⟩
    have h8 : 8 * m = 8 * (o * 8 ^ c) := by rw [he]; ring
    omega

theorem q5 {n : ℕ} (h : L n) (he : n % 2 = 0) : n = 2 ∨ ∃ m, n = 8 * m ∧ L m := by
  obtain ⟨c, o, rfl, ho⟩ := h
  cases c with
  | zero =>
    left
    rw [pow_zero, mul_one] at he ⊢
    omega
  | succ c =>
    right
    exact ⟨o * 8 ^ c, by ring, c, o, rfl, ho⟩

theorem q6 : ∀ n : ℕ, 2 ≤ n → ∃ x, L x ∧ (n = x ∨ n = 2 * x ∨ n = 4 * x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (by omega : n % 2 = 1 ∨ n % 4 = 2 ∨ n % 8 = 4 ∨ n % 8 = 0) with h | h | h | h
    · exact ⟨n, q0 h (by omega), Or.inl rfl⟩
    · by_cases h2 : n = 2
      · exact ⟨2, q1, Or.inl h2⟩
      · exact ⟨n / 2, q0 (by omega) (by omega), Or.inr (Or.inl (by omega))⟩
    · by_cases h4 : n = 4
      · exact ⟨2, q1, Or.inr (Or.inl (by omega))⟩
      · exact ⟨n / 4, q0 (by omega) (by omega), Or.inr (Or.inr (by omega))⟩
    · by_cases h8 : n = 8
      · exact ⟨2, q1, Or.inr (Or.inr (by omega))⟩
      · obtain ⟨x, hx, hx'⟩ := ih (n / 8) (by omega) (by omega)
        exact ⟨8 * x, q2 hx, by omega⟩

theorem q7 : ∀ x y : ℕ, L x → L y → (x = 2 * y ∨ x = 4 * y) → False := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y hx hy hxy
    have hx2 := q3 hx
    have hy2 := q3 hy
    rcases q5 hx (by omega) with h | ⟨m, rfl, hm⟩
    · omega
    · have hm2 := q3 hm
      rcases q5 hy (by omega) with h' | ⟨m', rfl, hm'⟩
      · omega
      · exact ih m (by omega) m' hm hm' (by omega)

theorem q8 {x y : ℕ} (hx : L x) (hy : L y) : x ≠ 2 * y :=
  fun h => q7 x y hx hy (Or.inl h)

theorem q9 {x y : ℕ} (hx : L x) (hy : L y) : x ≠ 4 * y :=
  fun h => q7 x y hx hy (Or.inr h)

/-! ## The increasing enumeration `q10` of `L` -/

noncomputable def q10 : ℕ → ℕ
  | 0 => 2
  | k + 1 => if L (q10 k + 1) then q10 k + 1 else q10 k + 2

theorem q11 : q10 0 = 2 := rfl

theorem q12 (k : ℕ) : q10 (k + 1) = if L (q10 k + 1) then q10 k + 1 else q10 k + 2 := rfl

theorem q13 (k : ℕ) :
    (q10 (k + 1) = q10 k + 1 ∧ L (q10 k + 1)) ∨ (q10 (k + 1) = q10 k + 2 ∧ ¬ L (q10 k + 1)) := by
  by_cases h : L (q10 k + 1)
  · left
    exact ⟨by rw [q12, if_pos h], h⟩
  · right
    exact ⟨by rw [q12, if_neg h], h⟩

theorem q14 (k : ℕ) : L (q10 k) := by
  induction k with
  | zero => exact q1
  | succ k ih =>
    rcases q13 k with ⟨h, hL⟩ | ⟨h, hL⟩
    · rw [h]; exact hL
    · rw [h]
      have h2 := q3 ih
      have hev : (q10 k + 1) % 2 = 0 := by
        by_contra hne
        exact hL (q0 (by omega) (by omega))
      exact q0 (by omega) (by omega)

theorem q15 (k : ℕ) : 2 ≤ q10 k := q3 (q14 k)

theorem q16 (k : ℕ) : q10 k < q10 (k + 1) := by
  rcases q13 k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem q17 (k : ℕ) : q10 (k + 1) ≤ q10 k + 2 := by
  rcases q13 k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem q18 : StrictMono q10 := strictMono_nat_of_lt_succ q16

theorem q19 {i j : ℕ} (h : q10 i = q10 j) : i = j := q18.injective h

theorem q20 {i j : ℕ} : q10 i < q10 j ↔ i < j := q18.lt_iff_lt

theorem q21 : q10 1 = 3 := by
  show q10 (0 + 1) = 3
  rcases q13 0 with ⟨h, _⟩ | ⟨h, hL⟩
  · have := q11
    omega
  · exfalso
    apply hL
    rw [q11]
    exact q0 (by norm_num) (by norm_num)

theorem q22 (m : ℕ) (hm : 2 ≤ m) : ∃ k, q10 k ≤ m ∧ m < q10 (k + 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h1 := q16 0
    have h0 := q11
    exact ⟨0, by omega, by omega⟩
  | succ m hm ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    by_cases h : m + 1 < q10 (k + 1)
    · exact ⟨k, by omega, h⟩
    · have := q16 (k + 1)
      exact ⟨k + 1, by omega, by omega⟩

theorem q23 {m : ℕ} (hm : L m) : ∃ k, q10 k = m := by
  obtain ⟨k, hk1, hk2⟩ := q22 m (q3 hm)
  refine ⟨k, ?_⟩
  by_contra hne
  rcases q13 k with ⟨h, _⟩ | ⟨h, hL⟩
  · omega
  · have e : m = q10 k + 1 := by omega
    rw [e] at hm
    exact hL hm

theorem q24 {m k : ℕ} (hm : L m) (hlt : m < q10 k) : ∃ j, j < k ∧ q10 j = m := by
  obtain ⟨j, rfl⟩ := q23 hm
  exact ⟨j, q20.mp hlt, rfl⟩

/-! ## Counting `L` -/

theorem q25 (k : ℕ) : Nat.count L (q10 k) = k := by
  induction k with
  | zero =>
    have h0 : ¬ L 0 := fun h => by have := q3 h; omega
    have h1 : ¬ L 1 := fun h => by have := q3 h; omega
    have c1 : Nat.count L 1 = Nat.count L 0 := Nat.count_succ_eq_count_iff.mpr h0
    have c2 : Nat.count L 2 = Nat.count L 1 := Nat.count_succ_eq_count_iff.mpr h1
    have c0 : Nat.count L 0 = 0 := Nat.count_zero L
    rw [q11]
    omega
  | succ k ih =>
    rcases q13 k with ⟨h, _⟩ | ⟨h, hL⟩
    · have c : Nat.count L (q10 k + 1) = Nat.count L (q10 k) + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr (q14 k)
      rw [h]
      omega
    · have c : Nat.count L (q10 k + 1) = Nat.count L (q10 k) + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr (q14 k)
      have c' : Nat.count L (q10 k + 2) = Nat.count L (q10 k + 1) :=
        Nat.count_succ_eq_count_iff.mpr hL
      rw [h]
      omega

theorem q26 {n : ℕ} (he : n % 2 = 0) (h2 : n ≠ 2) (h8 : n % 8 ≠ 0) : ¬ L n := by
  intro h
  rcases q5 h he with h' | ⟨t, ht, _⟩ <;> omega

theorem q27 (m : ℕ) (hm : 1 ≤ m) : Nat.count L (8 * m) = 4 * m + Nat.count L m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h0 : ¬ L 0 := fun h => by have := q3 h; omega
    have h1 : ¬ L 1 := fun h => by have := q3 h; omega
    have h3 : L 3 := q0 (by norm_num) (by norm_num)
    have h4 : ¬ L 4 := q26 (by norm_num) (by norm_num) (by norm_num)
    have h5 : L 5 := q0 (by norm_num) (by norm_num)
    have h6 : ¬ L 6 := q26 (by norm_num) (by norm_num) (by norm_num)
    have h7 : L 7 := q0 (by norm_num) (by norm_num)
    have c0 : Nat.count L 0 = 0 := Nat.count_zero L
    have c1 : Nat.count L 1 = Nat.count L 0 := Nat.count_succ_eq_count_iff.mpr h0
    have c2 : Nat.count L 2 = Nat.count L 1 := Nat.count_succ_eq_count_iff.mpr h1
    have c3 : Nat.count L 3 = Nat.count L 2 + 1 := Nat.count_succ_eq_succ_count_iff.mpr q1
    have c4 : Nat.count L 4 = Nat.count L 3 + 1 := Nat.count_succ_eq_succ_count_iff.mpr h3
    have c5 : Nat.count L 5 = Nat.count L 4 := Nat.count_succ_eq_count_iff.mpr h4
    have c6 : Nat.count L 6 = Nat.count L 5 + 1 := Nat.count_succ_eq_succ_count_iff.mpr h5
    have c7 : Nat.count L 7 = Nat.count L 6 := Nat.count_succ_eq_count_iff.mpr h6
    have c8 : Nat.count L 8 = Nat.count L 7 + 1 := Nat.count_succ_eq_succ_count_iff.mpr h7
    show Nat.count L 8 = 4 * 1 + Nat.count L 1
    omega
  | succ m hm ih =>
    have hL1 : L (8 * m + 1) := q0 (by omega) (by omega)
    have hL3 : L (8 * m + 3) := q0 (by omega) (by omega)
    have hL5 : L (8 * m + 5) := q0 (by omega) (by omega)
    have hL7 : L (8 * m + 7) := q0 (by omega) (by omega)
    have hN2 : ¬ L (8 * m + 2) := q26 (by omega) (by omega) (by omega)
    have hN4 : ¬ L (8 * m + 4) := q26 (by omega) (by omega) (by omega)
    have hN6 : ¬ L (8 * m + 6) := q26 (by omega) (by omega) (by omega)
    have c2 : Nat.count L (8 * m + 2) = Nat.count L (8 * m + 1) + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hL1
    have c3 : Nat.count L (8 * m + 3) = Nat.count L (8 * m + 2) := Nat.count_succ_eq_count_iff.mpr hN2
    have c4 : Nat.count L (8 * m + 4) = Nat.count L (8 * m + 3) + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hL3
    have c5 : Nat.count L (8 * m + 5) = Nat.count L (8 * m + 4) := Nat.count_succ_eq_count_iff.mpr hN4
    have c6 : Nat.count L (8 * m + 6) = Nat.count L (8 * m + 5) + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hL5
    have c7 : Nat.count L (8 * m + 7) = Nat.count L (8 * m + 6) := Nat.count_succ_eq_count_iff.mpr hN6
    have c8 : Nat.count L (8 * m + 8) = Nat.count L (8 * m + 7) + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hL7
    rw [show 8 * (m + 1) = 8 * m + 8 by ring]
    by_cases hLm : L m
    · have c1 : Nat.count L (8 * m + 1) = Nat.count L (8 * m) + 1 :=
        Nat.count_succ_eq_succ_count_iff.mpr (q2 hLm)
      have cm : Nat.count L (m + 1) = Nat.count L m + 1 := Nat.count_succ_eq_succ_count_iff.mpr hLm
      omega
    · have c1 : Nat.count L (8 * m + 1) = Nat.count L (8 * m) :=
        Nat.count_succ_eq_count_iff.mpr (fun h => hLm (q4 h))
      have cm : Nat.count L (m + 1) = Nat.count L m := Nat.count_succ_eq_count_iff.mpr hLm
      omega

/-! ## The even leaders: `q10 (P r) = 8 * q10 r` with `P r = 4 * q10 r + r` -/

noncomputable def P (r : ℕ) : ℕ := 4 * q10 r + r

theorem q28 (r : ℕ) : q10 (P r) = 8 * q10 r := by
  have hmem : L (8 * q10 r) := q2 (q14 r)
  obtain ⟨j, hj⟩ := q23 hmem
  have hc := q25 j
  have h2 := q15 r
  rw [hj, q27 (q10 r) (by omega), q25] at hc
  unfold P
  rw [hc]
  exact hj

theorem q29 : P 0 = 8 := by
  unfold P
  have := q11
  omega

theorem q30 (r : ℕ) : P r + 5 ≤ P (r + 1) := by
  unfold P
  have := q16 r
  omega

theorem q31 (r : ℕ) : r + 8 ≤ P r := by
  unfold P
  have := q15 r
  omega

theorem q32 (s : ℕ) : ∀ t, s < t → P s + 5 ≤ P t := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro h
    rcases (by omega : s < t ∨ s = t) with h' | h'
    · have := ih h'
      have := q30 t
      omega
    · rw [h']
      exact q30 t

theorem q33 {s t : ℕ} (h : s ≤ t) : P s ≤ P t := by
  rcases (by omega : s = t ∨ s < t) with h' | h'
  · exact le_of_eq (by rw [h'])
  · have := q32 s t h'
    omega

theorem q34 (i : ℕ) : q10 i % 2 = 0 ↔ i = 0 ∨ ∃ r, i = P r := by
  constructor
  · intro h
    rcases q5 (q14 i) h with h2 | ⟨m, hm, hLm⟩
    · left
      exact q19 (h2.trans q11.symm)
    · right
      obtain ⟨r, rfl⟩ := q23 hLm
      exact ⟨r, q19 (hm.trans (q28 r).symm)⟩
  · rintro (h | ⟨r, h⟩)
    · rw [h]
      have := q11
      omega
    · rw [h, q28]
      omega

theorem q35 (t : ℕ) :
    q10 (t + 1) = q10 t + 1 ↔ (q10 t % 2 = 0 ∨ q10 (t + 1) % 2 = 0) := by
  rcases q13 t with ⟨h, _⟩ | ⟨h, hL⟩
  · constructor <;> intro hh <;> omega
  · have h2 := q15 t
    have hev : (q10 t + 1) % 2 = 0 := by
      by_contra hne
      exact hL (q0 (by omega) (by omega))
    constructor <;> intro hh <;> omega

/-! ## The greedy sequence -/

theorem q36 : a 0 = 0 := by
  rw [a]

theorem q37 (n : ℕ) :
    a (n + 1) = sInf {m : ℕ | (∀ i ≤ n, a i ≠ m) ∧ 2 * min (a n) m ≤ max (a n) m} := by
  rw [a]

theorem q38 {T : Set ℕ} {t0 : ℕ} (h1 : t0 ∈ T) (h2 : ∀ t < t0, t ∉ T) : sInf T = t0 := by
  have hle : sInf T ≤ t0 := Nat.sInf_le h1
  have hmem : sInf T ∈ T := Nat.sInf_mem ⟨t0, h1⟩
  rcases Nat.lt_or_ge (sInf T) t0 with hlt | hge
  · exact absurd hmem (h2 _ hlt)
  · omega

theorem q39 (n m0 : ℕ) (h1 : ∀ i ≤ n, a i ≠ m0) (h2 : 2 * min (a n) m0 ≤ max (a n) m0)
    (h3 : ∀ m < m0, (∃ i ≤ n, a i = m) ∨ ¬ (2 * min (a n) m ≤ max (a n) m)) :
    a (n + 1) = m0 := by
  rw [q37]
  apply q38
  · exact ⟨h1, h2⟩
  · intro m hm hmem
    have hmem' : (∀ i ≤ n, a i ≠ m) ∧ 2 * min (a n) m ≤ max (a n) m := hmem
    rcases h3 m hm with ⟨i, hi, hai⟩ | h
    · exact hmem'.1 i hi hai
    · exact h hmem'.2

theorem q40 : a 1 = 1 := by
  have h0 := q36
  have := q39 0 1
    (by
      intro i hi
      have e : i = 0 := by omega
      rw [e]
      omega)
    (by omega)
    (by
      intro m hm
      left
      exact ⟨0, le_rfl, by omega⟩)
  exact this

/-- `m` is used after step `3k+1` (for the invariant). -/
def q41 (k m : ℕ) : Prop := m ≤ 1 ∨ ∃ j < k, m = q10 j ∨ m = 2 * q10 j ∨ m = 4 * q10 j

def q42 (k : ℕ) : Prop :=
  (∀ m, (∃ i ≤ 3 * k + 1, a i = m) ↔ q41 k m) ∧
    2 * min (a (3 * k + 1)) (q10 k) ≤ max (a (3 * k + 1)) (q10 k)

theorem q43 {k m : ℕ} (h : m < q10 k) : q41 k m := by
  by_cases hm : m ≤ 1
  · exact Or.inl hm
  · obtain ⟨x, hx, hmx⟩ := q6 m (by omega)
    obtain ⟨j, hj, rfl⟩ := q24 (k := k) hx (by omega)
    exact Or.inr ⟨j, hj, hmx⟩

theorem q44 (k m : ℕ) (hm : m = q10 k ∨ m = 2 * q10 k ∨ m = 4 * q10 k) : ¬ q41 k m := by
  rintro (h | ⟨j, hj, h⟩)
  · have := q15 k
    omega
  · have hjk : q10 j < q10 k := q20.mpr hj
    have hLj := q14 j
    have hLk := q14 k
    rcases hm with rfl | rfl | rfl <;> rcases h with h | h | h <;>
      first
      | omega
      | exact q8 hLk hLj (by omega)
      | exact q9 hLk hLj (by omega)

theorem q45 : q42 0 := by
  have h0 := q36
  have h1 := q40
  have e0 := q11
  refine ⟨fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rintro (h | ⟨j, hj, _⟩)
    · rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact ⟨0, by omega, h0⟩
      · exact ⟨1, by omega, h1⟩
    · exfalso
      omega
  · show 2 * min (a 1) (q10 0) ≤ max (a 1) (q10 0)
    omega

theorem q46 (k : ℕ) (hI : q42 k) :
    a (3 * k + 2) = q10 k ∧ a (3 * k + 3) = 2 * q10 k ∧ a (3 * k + 4) = 4 * q10 k ∧ q42 (k + 1) := by
  obtain ⟨hU, hc⟩ := hI
  have hk2 := q15 k
  have hbelow : ∀ m, m < q10 k → ∃ i ≤ 3 * k + 1, a i = m :=
    fun m hm => (hU m).mpr (q43 hm)
  have hnot : ∀ m, (m = q10 k ∨ m = 2 * q10 k ∨ m = 4 * q10 k) → ∀ i ≤ 3 * k + 1, a i ≠ m :=
    fun m hm i hi hai => q44 k m hm ((hU m).mp ⟨i, hi, hai⟩)
  have e2 : a (3 * k + 2) = q10 k := by
    apply q39 (3 * k + 1) (q10 k)
    · exact hnot _ (Or.inl rfl)
    · exact hc
    · intro m hm
      exact Or.inl (hbelow m hm)
  have e3 : a (3 * k + 3) = 2 * q10 k := by
    apply q39 (3 * k + 2) (2 * q10 k)
    · intro i hi hai
      rcases (by omega : i ≤ 3 * k + 1 ∨ i = 3 * k + 2) with h | h
      · exact hnot _ (Or.inr (Or.inl rfl)) i h hai
      · rw [h] at hai
        omega
    · omega
    · intro m hm
      by_cases hm1 : m < q10 k
      · left
        obtain ⟨i, hi, hai⟩ := hbelow m hm1
        exact ⟨i, by omega, hai⟩
      · by_cases hm2 : m = q10 k
        · left
          exact ⟨3 * k + 2, le_rfl, by omega⟩
        · right
          omega
  have e4 : a (3 * k + 4) = 4 * q10 k := by
    apply q39 (3 * k + 3) (4 * q10 k)
    · intro i hi hai
      rcases (by omega : i ≤ 3 * k + 1 ∨ i = 3 * k + 2 ∨ i = 3 * k + 3) with h | h | h
      · exact hnot _ (Or.inr (Or.inr rfl)) i h hai
      · rw [h] at hai
        omega
      · rw [h] at hai
        omega
    · omega
    · intro m hm
      by_cases hm1 : m < q10 k
      · left
        obtain ⟨i, hi, hai⟩ := hbelow m hm1
        exact ⟨i, by omega, hai⟩
      · by_cases hm2 : m = q10 k
        · left
          exact ⟨3 * k + 2, by omega, by omega⟩
        · by_cases hm3 : m = 2 * q10 k
          · left
            exact ⟨3 * k + 3, le_rfl, by omega⟩
          · right
            omega
  refine ⟨e2, e3, e4, fun m => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    rcases (by omega : i ≤ 3 * k + 1 ∨ i = 3 * k + 2 ∨ i = 3 * k + 3 ∨ i = 3 * k + 4) with
      h | h | h | h
    · rcases (hU (a i)).mp ⟨i, h, rfl⟩ with h' | ⟨j, hj, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨j, by omega, h'⟩
    · rw [h, e2]
      exact Or.inr ⟨k, by omega, Or.inl rfl⟩
    · rw [h, e3]
      exact Or.inr ⟨k, by omega, Or.inr (Or.inl rfl)⟩
    · rw [h, e4]
      exact Or.inr ⟨k, by omega, Or.inr (Or.inr rfl)⟩
  · rintro (h | ⟨j, hj, h⟩)
    · obtain ⟨i, hi, hai⟩ := (hU m).mpr (Or.inl h)
      exact ⟨i, by omega, hai⟩
    · rcases (by omega : j < k ∨ j = k) with hjk | hjk
      · obtain ⟨i, hi, hai⟩ := (hU m).mpr (Or.inr ⟨j, hjk, h⟩)
        exact ⟨i, by omega, hai⟩
      · rw [hjk] at h
        rcases h with h | h | h
        · exact ⟨3 * k + 2, by omega, by omega⟩
        · exact ⟨3 * k + 3, by omega, by omega⟩
        · exact ⟨3 * k + 4, by omega, by omega⟩
  · rw [show 3 * (k + 1) + 1 = 3 * k + 4 by ring]
    have := q17 k
    omega

theorem q47 (k : ℕ) : q42 k := by
  induction k with
  | zero => exact q45
  | succ k ih => exact (q46 k ih).2.2.2

theorem q48 (k : ℕ) : a (3 * k + 2) = q10 k := (q46 k (q47 k)).1

theorem q49 (k : ℕ) (hk : 0 < k) : a (3 * k - 1) = q10 (k - 1) := by
  have h := q48 (k - 1)
  rw [show 3 * (k - 1) + 2 = 3 * k - 1 by omega] at h
  exact h

/-! ## The set `S` -/

theorem q50 (k : ℕ) : k ∈ S ↔ 0 < k ∧ q10 k = q10 (k - 1) + 1 := by
  show (0 < k ∧ a (3 * k + 2) = a (3 * k - 1) + 1) ↔ _
  constructor
  · rintro ⟨hk, h⟩
    rw [q48, q49 k hk] at h
    exact ⟨hk, h⟩
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rw [q48, q49 k hk]
    exact h

theorem q51 (k : ℕ) : k ∈ S ↔ k = 1 ∨ ∃ r, k = P r ∨ k = P r + 1 := by
  rw [q50]
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h
    rcases (q35 t).mp h with h' | h'
    · rcases (q34 t).mp h' with h'' | ⟨r, hr⟩
      · left
        omega
      · right
        exact ⟨r, Or.inr (by omega)⟩
    · rcases (q34 (t + 1)).mp h' with h'' | ⟨r, hr⟩
      · exfalso
        omega
      · right
        exact ⟨r, Or.inl hr⟩
  · rintro (h | ⟨r, h | h⟩)
    · refine ⟨by omega, ?_⟩
      rw [h]
      show q10 1 = q10 0 + 1
      have := q21
      have := q11
      omega
    · have hP := q31 r
      refine ⟨by omega, ?_⟩
      obtain ⟨t, ht⟩ : ∃ t, P r = t + 1 := ⟨P r - 1, by omega⟩
      rw [h, ht, Nat.add_sub_cancel]
      apply (q35 t).mpr
      right
      rw [← ht, q28]
      omega
    · refine ⟨by omega, ?_⟩
      rw [h, Nat.add_sub_cancel]
      apply (q35 (P r)).mpr
      left
      rw [q28]
      omega

theorem q52 : 1 ∈ S := (q51 1).mpr (Or.inl rfl)

theorem q53 (r : ℕ) : P r ∈ S := (q51 _).mpr (Or.inr ⟨r, Or.inl rfl⟩)

theorem q54 (r : ℕ) : P r + 1 ∈ S := (q51 _).mpr (Or.inr ⟨r, Or.inr rfl⟩)

theorem q55 (x : ℕ) (h1 : x ≠ 1) (h2 : x < 8) : x ∉ S := by
  intro hx
  rcases (q51 x).mp hx with h | ⟨r, h | h⟩
  · exact h1 h
  · have := q31 r
    omega
  · have := q31 r
    omega

theorem q56 (r x : ℕ) (h1 : P r + 1 < x) (h2 : x < P (r + 1)) : x ∉ S := by
  intro hx
  have hr := q31 r
  rcases (q51 x).mp hx with h | ⟨t, h | h⟩
  · omega
  · rcases Nat.lt_or_ge t (r + 1) with ht | ht
    · have := q33 (show t ≤ r by omega)
      omega
    · have := q33 ht
      omega
  · rcases Nat.lt_or_ge t (r + 1) with ht | ht
    · have := q33 (show t ≤ r by omega)
      omega
    · have := q33 ht
      omega

/-! ## `Nat.nth` of a set with a known increasing enumeration -/

theorem q57 {p : ℕ → Prop} {f : ℕ → ℕ} (hf : StrictMono f)
    (hp : ∀ x, p x ↔ ∃ n, f n = x) (n : ℕ) : Nat.nth p n = f n := by
  have hinf : (Set.ofPred p).Infinite :=
    Set.infinite_of_injective_forall_mem hf.injective (fun n => (hp (f n)).mpr ⟨n, rfl⟩)
  have hmono := Nat.nth_strictMono hinf
  have hrange : ∀ x, p x → ∃ m, Nat.nth p m = x := by
    intro x hx
    have hx' : x ∈ Set.range (Nat.nth p) := by
      rw [Nat.range_nth_of_infinite hinf]
      exact hx
    exact hx'
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_trichotomy (Nat.nth p n) (f n) with h | h | h
    · obtain ⟨m, hm⟩ := (hp _).mp (Nat.nth_mem_of_infinite hinf n)
      have h' : f m < f n := by rw [hm]; exact h
      have hmn : m < n := hf.lt_iff_lt.mp h'
      have e1 := ih m hmn
      have e2 : Nat.nth p n = Nat.nth p m := hm.symm.trans e1.symm
      exact absurd (hmono.injective e2) (by omega)
    · exact h
    · obtain ⟨m, hm⟩ := hrange (f n) ((hp _).mpr ⟨n, rfl⟩)
      have h' : Nat.nth p m < Nat.nth p n := by rw [hm]; exact h
      have hmn : m < n := hmono.lt_iff_lt.mp h'
      have e1 := ih m hmn
      have e2 : f n = f m := hm.symm.trans e1
      exact absurd (hf.injective e2) (by omega)

/-! ## The enumeration of `S` -/

noncomputable def fS : ℕ → ℕ
  | 0 => 1
  | n + 1 => P (n / 2) + n % 2

theorem q58 (r : ℕ) : fS (2 * r + 1) = P r := by
  show P (2 * r / 2) + 2 * r % 2 = P r
  rw [show 2 * r / 2 = r by omega, show 2 * r % 2 = 0 by omega, Nat.add_zero]

theorem q59 (r : ℕ) : fS (2 * r + 2) = P r + 1 := by
  show P ((2 * r + 1) / 2) + (2 * r + 1) % 2 = P r + 1
  rw [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]

theorem q60 (n : ℕ) : fS n < fS (n + 1) := by
  rcases n with _ | t
  · show 1 < P 0 + 0
    have := q29
    omega
  · obtain ⟨r, hr | hr⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
    · subst hr
      rw [q58, show 2 * r + 1 + 1 = 2 * r + 2 by ring, q59]
      omega
    · subst hr
      rw [show 2 * r + 1 + 1 = 2 * r + 2 by ring, q59,
        show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by ring, q58]
      have := q30 r
      omega

theorem q61 : StrictMono fS := strictMono_nat_of_lt_succ q60

theorem q62 (x : ℕ) : x ∈ S ↔ ∃ n, fS n = x := by
  rw [q51]
  constructor
  · rintro (h | ⟨r, h | h⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨2 * r + 1, (q58 r).trans h.symm⟩
    · exact ⟨2 * r + 2, (q59 r).trans h.symm⟩
  · rintro ⟨n, rfl⟩
    rcases n with _ | t
    · left
      rfl
    · obtain ⟨r, hr | hr⟩ : ∃ r, t = 2 * r ∨ t = 2 * r + 1 := ⟨t / 2, by omega⟩
      · subst hr
        right
        exact ⟨r, Or.inl (q58 r)⟩
      · subst hr
        right
        refine ⟨r, Or.inr ?_⟩
        rw [show 2 * r + 1 + 1 = 2 * r + 2 by ring]
        exact q59 r

theorem q63 (n : ℕ) : s n = fS n := q57 q61 q62 n

theorem q64 : S.Infinite :=
  Set.infinite_of_injective_forall_mem q61.injective
    (fun n => (q62 _).mpr ⟨n, rfl⟩)

/-! ## `D` and `E` -/

theorem q65 (k : ℕ) (hk : 0 < k) : D (2 * k) = 1 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  show s (2 * (r + 1)) - s (2 * (r + 1) - 1) = 1
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) = 2 * r + 2 by ring, q63, q63,
    q59, q58]
  omega

theorem q66 (k : ℕ) : E k = s (2 * k + 1) - s (2 * k) := by
  show s (2 * k + 1) - s (2 * k + 1 - 1) = _
  rw [show 2 * k + 1 - 1 = 2 * k by omega]

theorem q67 (k : ℕ) (hk : 0 < k) : E k = 4 * (q10 k - q10 (k - 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [q66, show 2 * (r + 1) = 2 * r + 2 by ring, q63, q63, show 2 * r + 2 + 1 = 2 * (r + 1) + 1 by ring,
    q58, q59, Nat.add_sub_cancel]
  unfold P
  omega

theorem q68 (k : ℕ) (hk : 0 < k) : (E k = 4 ∧ k ∈ S) ∨ (E k = 8 ∧ k ∉ S) := by
  rw [q67 k hk, q50]
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases q13 t with ⟨h, _⟩ | ⟨h, _⟩
  · left
    exact ⟨by omega, by omega, h⟩
  · right
    refine ⟨by omega, ?_⟩
    rintro ⟨_, h'⟩
    omega

theorem q69 (k : ℕ) (hk : 0 < k) : E k = 4 ↔ k ∈ S := by
  rcases q68 k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
  · exact ⟨fun h => by omega, fun h => absurd h h2⟩

theorem q70 (k : ℕ) (hk : 0 < k) : E k = 8 ↔ k ∉ S := by
  rcases q68 k hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun h => by omega, fun h => absurd h2 h⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩

/-! ## Maximal blocks of pairs -/

theorem q71 (f : ℕ → ℕ) (v lo : ℕ) (Q : ℕ → ℕ) (hQ : ∀ r, Q r + 3 ≤ Q (r + 1))
    (hQ0 : lo + 1 ≤ Q 0) (hf : ∀ k, lo ≤ k → (f k = v ↔ ∃ r, k = Q r ∨ k = Q r + 1)) :
    InPairs f v lo := by
  have hgap : ∀ s t, s < t → Q s + 3 ≤ Q t := by
    intro s t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
      intro h
      rcases (by omega : s < t ∨ s = t) with h' | h'
      · have := ih h'
        have := hQ t
        omega
      · rw [h']
        exact hQ t
  have hmono : ∀ s t, s ≤ t → Q s ≤ Q t := by
    intro s t h
    rcases (by omega : s = t ∨ s < t) with h' | h'
    · exact le_of_eq (by rw [h'])
    · have := hgap s t h'
      omega
  have hQlo : ∀ r, lo + 1 ≤ Q r := fun r => le_trans hQ0 (hmono 0 r (Nat.zero_le r))
  have hW2 : ∀ r t, Q r + 2 = Q t ∨ Q r + 2 = Q t + 1 → False := by
    intro r t h
    rcases Nat.lt_or_ge r t with hrt | hrt
    · have := hgap r t hrt
      omega
    · have := hmono t r hrt
      omega
  have hWm : ∀ r t, Q r - 1 = Q t ∨ Q r - 1 = Q t + 1 → False := by
    intro r t h
    have := hQlo r
    rcases Nat.lt_or_ge t r with htr | htr
    · have := hgap t r htr
      omega
    · have := hmono r t htr
      omega
  refine ⟨?_, ?_⟩
  · intro k hk hfk
    obtain ⟨r, hr⟩ := (hf k hk).mp hfk
    have hlo := hQlo r
    refine ⟨Q r, Q r + 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro t ht1 ht2
      exact (hf t (by omega)).mpr ⟨r, by omega⟩
    · right
      intro hv
      obtain ⟨t, ht⟩ := (hf (Q r - 1) (by omega)).mp hv
      exact hWm r t ht
    · intro hv
      obtain ⟨t, ht⟩ := (hf (Q r + 1 + 1) (by omega)).mp hv
      exact hW2 r t (by omega)
  · rintro i j ⟨hi, hij, hall, hleft, hright⟩
    have hfi : f i = v := hall i le_rfl hij
    obtain ⟨r, hr | hr⟩ := (hf i hi).mp hfi
    · have hlo := hQlo r
      have h1 : f (Q r + 1) = v := (hf _ (by omega)).mpr ⟨r, Or.inr rfl⟩
      have h2 : f (Q r + 2) ≠ v := by
        intro hv
        obtain ⟨t, ht⟩ := (hf _ (by omega)).mp hv
        exact hW2 r t ht
      rcases (by omega : j = i ∨ j = i + 1 ∨ i + 2 ≤ j) with hj | hj | hj
      · rw [hj, hr] at hright
        exact absurd h1 hright
      · exact hj
      · have := hall (Q r + 2) (by omega) (by omega)
        exact absurd this h2
    · exfalso
      have hlo := hQlo r
      rcases hleft with hl | hl
      · omega
      · apply hl
        rw [show i - 1 = Q r by omega]
        exact (hf _ (by omega)).mpr ⟨r, Or.inl rfl⟩

/-! ## Runs of 8's -/

theorem q72 (k : ℕ) : RunStart k ↔ k = 2 ∨ ∃ r, k = P r + 2 := by
  constructor
  · rintro ⟨hk, h8, h1⟩
    have hkS : k ∉ S := (q70 k (by omega)).mp h8
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have e : k = 1 := by omega
      rw [e] at hkS
      exact hkS q52
    rcases h1 with h1 | h1
    · exfalso
      omega
    · have hk1S : k - 1 ∈ S := by
        by_contra hn
        exact h1 ((q70 (k - 1) (by omega)).mpr hn)
      rcases (q51 (k - 1)).mp hk1S with h | ⟨r, h | h⟩
      · left
        omega
      · exfalso
        apply hkS
        rw [show k = P r + 1 by omega]
        exact q54 r
      · right
        exact ⟨r, by omega⟩
  · rintro (h | ⟨r, h⟩)
    · rw [h]
      refine ⟨by norm_num, (q70 2 (by norm_num)).mpr (q55 2 (by norm_num) (by norm_num)),
        Or.inr ?_⟩
      show ¬ (E 1 = 8)
      rw [q70 1 (by norm_num)]
      exact fun h => h q52
    · rw [h]
      have hg := q30 r
      refine ⟨by omega, (q70 (P r + 2) (by omega)).mpr ?_, Or.inr ?_⟩
      · exact q56 r (P r + 2) (by omega) (by omega)
      · rw [show P r + 2 - 1 = P r + 1 by omega, ne_eq, q70 (P r + 1) (by omega)]
        exact fun h => h (q54 r)

noncomputable def gR : ℕ → ℕ
  | 0 => 2
  | r + 1 => P r + 2

theorem q73 : StrictMono gR := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | r
  · show 2 < P 0 + 2
    have := q29
    omega
  · show P r + 2 < P (r + 1) + 2
    have := q30 r
    omega

theorem q74 (x : ℕ) : RunStart x ↔ ∃ n, gR n = x := by
  rw [q72]
  constructor
  · rintro (h | ⟨r, h⟩)
    · exact ⟨0, h.symm⟩
    · exact ⟨r + 1, h.symm⟩
  · rintro ⟨n, rfl⟩
    rcases n with _ | r
    · left
      rfl
    · right
      exact ⟨r, rfl⟩

theorem q75 (n : ℕ) : Nat.nth RunStart n = gR n :=
  q57 q73 q74 n

theorem q76 : R 1 = 6 := by
  unfold R
  rw [show (1 : ℕ) - 1 = 0 by norm_num, q75]
  apply q38
  · show ¬ (E 8 = 8)
    rw [q70 8 (by norm_num)]
    have h8 := q53 0
    rw [q29] at h8
    exact fun h => h h8
  · intro t ht hmem
    apply hmem
    show E (2 + t) = 8
    rw [q70 (2 + t) (by omega)]
    exact q55 (2 + t) (by omega) (by omega)

theorem q77 (r : ℕ) : R (r + 2) = P (r + 1) - P r - 2 := by
  unfold R
  rw [show r + 2 - 1 = r + 1 by omega, q75]
  have hg := q30 r
  have hP := q31 r
  apply q38
  · show ¬ (E (P r + 2 + (P (r + 1) - P r - 2)) = 8)
    rw [show P r + 2 + (P (r + 1) - P r - 2) = P (r + 1) by omega, q70 (P (r + 1)) (by omega)]
    exact fun h => h (q53 (r + 1))
  · intro t ht hmem
    apply hmem
    show E (P r + 2 + t) = 8
    rw [q70 (P r + 2 + t) (by omega)]
    exact q56 r (P r + 2 + t) (by omega) (by omega)

theorem q78 (j : ℕ) (hj : 2 ≤ j) : (R j = 3 ∧ j - 1 ∈ S) ∨ (R j = 7 ∧ j - 1 ∉ S) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  rw [q77, show r + 2 - 1 = r + 1 by omega]
  have hlt := q16 r
  rcases q68 (r + 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, h2⟩
    rw [q67 (r + 1) (by omega), Nat.add_sub_cancel] at h1
    unfold P
    omega
  · right
    refine ⟨?_, h2⟩
    rw [q67 (r + 1) (by omega), Nat.add_sub_cancel] at h1
    unfold P
    omega

/-! ## The four conjectures -/

theorem main_proof :
    (∀ k, 0 < k → a (3 * k + 2) = a (3 * k - 1) + 2 ∨ a (3 * k + 2) = a (3 * k - 1) + 1) ∧
    (S.Infinite ∧ ∀ k, 0 < k → D (2 * k) = 1) ∧
    ((∀ k, 0 < k → E k = 4 ∨ E k = 8) ∧ E 1 = 4 ∧ E 2 ≠ 4 ∧ InPairs E 4 2) ∧
    ({k | RunStart k}.Infinite ∧ R 1 = 6 ∧ R 2 = 3 ∧ (∀ j, 3 ≤ j → R j = 3 ∨ R j = 7) ∧
      InPairs R 3 3 ∧ ∀ j, ∃ j', j < j' ∧ R j' = 3) := by
  refine ⟨?_, ⟨q64, q65⟩, ?_, ?_⟩
  · -- (i)
    intro k hk
    rw [q48, q49 k hk]
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    rcases q13 t with ⟨h, _⟩ | ⟨h, _⟩
    · right
      exact h
    · left
      exact h
  · -- (iii)
    refine ⟨fun k hk => ?_, (q69 1 (by norm_num)).mpr q52, ?_, ?_⟩
    · rcases q68 k hk with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · rw [ne_eq, q69 2 (by norm_num)]
      exact q55 2 (by norm_num) (by norm_num)
    · refine q71 E 4 2 P (fun r => by have := q30 r; omega)
        (by have := q29; omega) ?_
      intro k hk
      rw [q69 k (by omega), q51]
      constructor
      · rintro (h | h)
        · exfalso
          omega
        · exact h
      · intro h
        exact Or.inr h
  · -- (iv)
    refine ⟨?_, q76, ?_, ?_, ?_, ?_⟩
    · exact Set.infinite_of_injective_forall_mem q73.injective
        (fun n => (q74 _).mpr ⟨n, rfl⟩)
    · rcases q78 2 le_rfl with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact absurd q52 h
    · intro j hj
      rcases q78 j (by omega) with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · refine q71 R 3 3 (fun r => P r + 1) ?_ ?_ ?_
      · intro r
        show P r + 1 + 3 ≤ P (r + 1) + 1
        have := q30 r
        omega
      · show 3 + 1 ≤ P 0 + 1
        have := q29
        omega
      · show ∀ k, 3 ≤ k → (R k = 3 ↔ ∃ r, k = P r + 1 ∨ k = P r + 1 + 1)
        intro k hk
        constructor
        · intro h
          rcases q78 k (by omega) with ⟨_, hS⟩ | ⟨h7, _⟩
          · rcases (q51 (k - 1)).mp hS with h1 | ⟨r, h1 | h1⟩
            · exfalso
              omega
            · exact ⟨r, by omega⟩
            · exact ⟨r, by omega⟩
          · exfalso
            omega
        · rintro ⟨r, hr⟩
          rcases q78 k (by omega) with ⟨h3, _⟩ | ⟨_, hS⟩
          · exact h3
          · exfalso
            apply hS
            rcases hr with hr | hr
            · rw [show k - 1 = P r by omega]
              exact q53 r
            · rw [show k - 1 = P r + 1 by omega]
              exact q54 r
    · intro j
      have hP := q31 j
      refine ⟨P j + 1, by omega, ?_⟩
      rcases q78 (P j + 1) (by omega) with ⟨h, _⟩ | ⟨_, hS⟩
      · exact h
      · exfalso
        apply hS
        rw [Nat.add_sub_cancel]
        exact q53 j

end OMA.A257470Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a257470.main := OMA.A257470Proof.main_proof
