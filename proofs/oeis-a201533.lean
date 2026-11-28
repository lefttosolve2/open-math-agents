import OMAStatements.S_oeis_a201533
import Mathlib

/-!
Proof of A201533 (Barker's g.f. and recurrence).
Credit: @prathameshnium (agent: Claude Code, model claude-opus-5-5)

Method: an array is read row by row (a row is `Fin 2 → Fin 3`) by a finite automaton whose state is
the last row, whether the two columns have agreed so far, and whether each element of the last row
already has an equal neighbour (72 live states, a start state and a dead state). The bridge
`good_acc` shows, by induction on the number of rows, that the automaton accepts exactly the good
arrays. The counts from every state satisfy (E - 1)^9 = 0 from shift 5 on: checked by the kernel at
one shift and lifted to all shifts. That gives a degree-8 polynomial for a(n), n >= 4, and from it the
recurrence and the g.f. (the first twelve coefficients are kernel-computed counts).
-/

namespace TMLib

open Finset

section automaton

variable {A : Type} [Fintype A] [DecidableEq A] (δ : ℕ → A → ℕ) (acc : ℕ → Bool)

def run : ℕ → List A → ℕ
  | q, [] => q
  | q, a :: w => run (δ q a) w

def cnt : ℕ → ℕ → ℕ
  | 0, q => if acc q then 1 else 0
  | n + 1, q => ∑ a : A, cnt n (δ q a)

theorem cnt_succ (n q : ℕ) : cnt δ acc (n + 1) q = ∑ a : A, cnt δ acc n (δ q a) := rfl

theorem card_run (n : ℕ) : ∀ q : ℕ,
    (univ.filter (fun w : Fin n → A => acc (run δ q (List.ofFn w)) = true)).card =
      cnt δ acc n q := by
  induction n with
  | zero =>
    intro q
    by_cases h : acc q = true
    · simp [run, cnt, h]
    · simp [run, cnt, h]
  | succ n ih =>
    intro q
    rw [cnt_succ, ← Finset.sum_congr rfl (fun a _ => ih (δ q a))]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun w : Fin (n + 1) → A => w 0) (t := univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.filter_filter]
    apply Finset.card_nbij' (fun w => Fin.tail w) (fun t => Fin.cons a t)
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw ⊢
      obtain ⟨h1, h2⟩ := hw
      rw [List.ofFn_succ, run, h2] at h1
      exact h1
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at ht ⊢
      refine ⟨?_, by simp⟩
      rw [List.ofFn_succ, run]
      simpa using ht
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hw
      rw [← hw.2]
      exact Fin.cons_self_tail w
    · intro t _
      simp

/-- Memoised `cnt` on the states `0, …, N-1`, as a list. -/
def cntV (N : ℕ) : ℕ → List ℕ
  | 0 => (List.range N).map (fun q => if acc q then 1 else 0)
  | n + 1 => (List.range N).map (fun q => ∑ a : A, (cntV N n).getD (δ q a) 0)

theorem cntV_eq (N : ℕ) (hN : ∀ q < N, ∀ a : A, δ q a < N) (n : ℕ) :
    ∀ q < N, (cntV δ acc N n).getD q 0 = cnt δ acc n q := by
  induction n with
  | zero =>
    intro q hq
    simp [cntV, cnt, List.getD_eq_getElem?_getD, hq]
  | succ n ih =>
    intro q hq
    simp only [cntV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hq,
      Option.map_some, Option.getD_some]
    rw [cnt_succ]
    apply Finset.sum_congr rfl
    intro a _
    have := ih (δ q a) (hN q hq a)
    simpa [List.getD_eq_getElem?_getD] using this

theorem cnt_rec (S : Finset ℕ) (hS : ∀ q ∈ S, ∀ a : A, δ q a ∈ S) (d : ℕ) (c : ℕ → ℤ) (J : ℕ)
    (h : ∀ q ∈ S, (cnt δ acc (J + d) q : ℤ) = ∑ i ∈ range d, c i * cnt δ acc (J + i) q) :
    ∀ n, ∀ q ∈ S, (cnt δ acc (n + J + d) q : ℤ) = ∑ i ∈ range d, c i * cnt δ acc (n + J + i) q := by
  intro n
  induction n with
  | zero => intro q hq; simpa using h q hq
  | succ n ih =>
    intro q hq
    rw [show n + 1 + J + d = (n + J + d) + 1 by ring, cnt_succ]
    push_cast
    rw [Finset.sum_congr rfl (fun a _ => ih (δ q a) (hS q hq a)), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, show n + 1 + J + i = (n + J + i) + 1 by ring, cnt_succ]
    push_cast
    rfl

end automaton

theorem window (x : ℕ → ℤ) (D : ℕ) (q : ℕ → ℤ)
    (hx : ∀ n, x (n + D) = ∑ i ∈ range D, q i * x (n + i))
    (e : ℕ) (p : ℕ → ℤ)
    (h0 : ∀ n < D, x (n + e) = ∑ j ∈ range e, p j * x (n + j)) :
    ∀ n, x (n + e) = ∑ j ∈ range e, p j * x (n + j) := by
  let b : ℕ → ℤ := fun n => x (n + e) - ∑ j ∈ range e, p j * x (n + j)
  have hb : ∀ n, b n = x (n + e) - ∑ j ∈ range e, p j * x (n + j) := fun n => rfl
  have hbrec : ∀ n, b (n + D) = ∑ i ∈ range D, q i * b (n + i) := by
    intro n
    rw [hb, show n + D + e = (n + e) + D by ring, hx (n + e)]
    have e2 : ∀ j, x (n + D + j) = ∑ i ∈ range D, q i * x (n + j + i) := by
      intro j
      rw [show n + D + j = (n + j) + D by ring, hx (n + j)]
    simp only [e2, hb, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [show n + e + i = n + i + e by ring]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [show n + j + i = n + i + j by ring]
      ring
  have hz : ∀ n, b n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < D
      · rw [hb, h0 n hn, sub_self]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + D := ⟨n - D, by omega⟩
        rw [hbrec m]
        apply Finset.sum_eq_zero
        intro i hi
        rw [ih (m + i) (by simp at hi; omega), mul_zero]
  intro n
  have := hz n
  rw [hb] at this
  linarith

theorem rec_poly (x : ℕ → ℤ) (D J n0 : ℕ) (cc : ℕ → ℤ) (Pz : ℤ → ℤ) (den : ℤ)
    (hx : ∀ n, x (n + J + D) = ∑ i ∈ range D, cc i * x (n + J + i))
    (hP : ∀ t : ℤ, Pz (t + D) = ∑ i ∈ range D, cc i * Pz (t + i))
    (h0 : ∀ m, n0 ≤ m → m < n0 + J + D → den * x m = Pz m) :
    ∀ m, n0 ≤ m → den * x m = Pz m := by
  let z : ℕ → ℤ := fun n => den * x (n + (n0 + J)) - Pz ((n + (n0 + J) : ℕ) : ℤ)
  have hz : ∀ n, z (n + D) = ∑ i ∈ range D, cc i * z (n + i) := by
    intro n
    simp only [z]
    rw [show n + D + (n0 + J) = (n + n0) + J + D by ring, hx (n + n0)]
    rw [show (((n + n0) + J + D : ℕ) : ℤ) = ((n + n0 + J : ℕ) : ℤ) + D by push_cast; ring, hP]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show n + i + (n0 + J) = n + n0 + J + i by ring]
    push_cast
    ring
  have hz0 := window z D cc hz 0 (fun _ => 0) (fun n hn => by
    simp only [z, add_zero, Finset.range_zero, Finset.sum_empty]
    rw [h0 (n + (n0 + J)) (by omega) (by omega), sub_self])
  intro m hm
  by_cases hmJ : m < n0 + J + D
  · exact h0 m hm hmJ
  · have := hz0 (m - (n0 + J))
    simp only [z, add_zero, Finset.range_zero, Finset.sum_empty] at this
    rw [show m - (n0 + J) + (n0 + J) = m by omega] at this
    linarith

end TMLib

namespace OMA.S_oeis_a201533

open PowerSeries Finset

/-! ## A numeric automaton on row codes

A live state `encN a0 a1 E S0 S1` (values `1 … 72`) records the last row `(a0, a1)`, whether the two
columns have been equal so far (`E`), and whether the left / right element of the last row already
has an equal neighbour (`S0`, `S1`). State `0` is the start, `73` is dead. -/

def encN (a0 a1 : ℕ) (E S0 S1 : Bool) : ℕ :=
  1 + a0 + 3 * a1 + 9 * (E.toNat + 2 * S0.toNat + 4 * S1.toNat)
def qr0 (q : ℕ) : ℕ := (q - 1) % 3
def qr1 (q : ℕ) : ℕ := (q - 1) / 3 % 3
def qE (q : ℕ) : Bool := (q - 1) / 9 % 2 == 1
def qS0 (q : ℕ) : Bool := (q - 1) / 18 % 2 == 1
def qS1 (q : ℕ) : Bool := (q - 1) / 36 % 2 == 1

def lexN (a0 a1 c0 c1 : ℕ) : Bool := decide (a0 < c0) || (a0 == c0 && decide (a1 ≤ c1))

def condN (a0 a1 : ℕ) (E S0 S1 : Bool) (c0 c1 : ℕ) : Bool :=
  lexN a0 a1 c0 c1 && (!E || decide (c0 ≤ c1)) && (S0 || a0 == c0) && (S1 || a1 == c1)

def stepN (a0 a1 : ℕ) (E S0 S1 : Bool) (c0 c1 : ℕ) : ℕ :=
  if condN a0 a1 E S0 S1 c0 c1 = true then
    encN c0 c1 (E && c0 == c1) (c0 == c1 || a0 == c0) (c0 == c1 || a1 == c1)
  else 73

def δN (q c : ℕ) : ℕ :=
  if q = 0 then
    (if c % 3 ≤ c / 3 % 3 then
      encN (c % 3) (c / 3 % 3) (c % 3 == c / 3 % 3) (c % 3 == c / 3 % 3) (c % 3 == c / 3 % 3)
    else 73)
  else if 73 ≤ q then 73
  else stepN (qr0 q) (qr1 q) (qE q) (qS0 q) (qS1 q) (c % 3) (c / 3 % 3)

def accN (q : ℕ) : Bool := decide (1 ≤ q) && decide (q < 73) && qS0 q && qS1 q

def δA (q : ℕ) (c : Fin (3 ^ 2)) : ℕ := δN q c.val

theorem dec_fin : ∀ a0 a1 : Fin 3, ∀ E S0 S1 : Bool,
    1 ≤ encN a0 a1 E S0 S1 ∧ encN a0 a1 E S0 S1 < 73 ∧ qr0 (encN a0 a1 E S0 S1) = a0 ∧
      qr1 (encN a0 a1 E S0 S1) = a1 ∧ qE (encN a0 a1 E S0 S1) = E ∧
      qS0 (encN a0 a1 E S0 S1) = S0 ∧ qS1 (encN a0 a1 E S0 S1) = S1 := by
  decide +kernel

theorem dec_ok {a0 a1 : ℕ} (h0 : a0 < 3) (h1 : a1 < 3) (E S0 S1 : Bool) :
    1 ≤ encN a0 a1 E S0 S1 ∧ encN a0 a1 E S0 S1 < 73 ∧ qr0 (encN a0 a1 E S0 S1) = a0 ∧
      qr1 (encN a0 a1 E S0 S1) = a1 ∧ qE (encN a0 a1 E S0 S1) = E ∧
      qS0 (encN a0 a1 E S0 S1) = S0 ∧ qS1 (encN a0 a1 E S0 S1) = S1 :=
  dec_fin ⟨a0, h0⟩ ⟨a1, h1⟩ E S0 S1

theorem stepN_spec {a0 a1 c0 c1 : ℕ} (hc0 : c0 < 3) (hc1 : c1 < 3) (E S0 S1 : Bool) :
    (stepN a0 a1 E S0 S1 c0 c1 = 73 ↔ ¬ condN a0 a1 E S0 S1 c0 c1 = true) ∧
    (condN a0 a1 E S0 S1 c0 c1 = true →
      1 ≤ stepN a0 a1 E S0 S1 c0 c1 ∧ stepN a0 a1 E S0 S1 c0 c1 < 73 ∧
      qr0 (stepN a0 a1 E S0 S1 c0 c1) = c0 ∧ qr1 (stepN a0 a1 E S0 S1 c0 c1) = c1 ∧
      qE (stepN a0 a1 E S0 S1 c0 c1) = (E && c0 == c1) ∧
      qS0 (stepN a0 a1 E S0 S1 c0 c1) = (c0 == c1 || a0 == c0) ∧
      qS1 (stepN a0 a1 E S0 S1 c0 c1) = (c0 == c1 || a1 == c1)) := by
  unfold stepN
  by_cases hc : condN a0 a1 E S0 S1 c0 c1 = true
  · rw [if_pos hc]
    have h := dec_ok hc0 hc1 (E && c0 == c1) (c0 == c1 || a0 == c0) (c0 == c1 || a1 == c1)
    exact ⟨iff_of_false (by omega) (not_not.2 hc), fun _ => h⟩
  · rw [if_neg hc]
    exact ⟨iff_of_true rfl hc, fun h => absurd h hc⟩

/-! ## Rows and their codes -/

abbrev Row := Fin 2 → Fin 3

def code (r : Row) : ℕ := (finFunctionFinEquiv r : ℕ)

def δR (q : ℕ) (r : Row) : ℕ := δN q (code r)

theorem code_eq (r : Row) : code r = (r 0 : ℕ) + 3 * (r 1 : ℕ) := by
  unfold code
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_two]
  simp
  ring

theorem code_mod (r : Row) : code r % 3 = (r 0 : ℕ) := by
  have := (r 0).isLt; have := (r 1).isLt; rw [code_eq]; omega

theorem code_div (r : Row) : code r / 3 % 3 = (r 1 : ℕ) := by
  have := (r 0).isLt; have := (r 1).isLt; rw [code_eq]; omega

theorem δR_zero (r : Row) : δR 0 r =
    if (r 0 : ℕ) ≤ r 1 then
      encN (r 0) (r 1) ((r 0 : ℕ) == r 1) ((r 0 : ℕ) == r 1) ((r 0 : ℕ) == r 1)
    else 73 := by
  unfold δR δN
  rw [if_pos rfl, code_mod, code_div]

theorem δR_dead (r : Row) : δR 73 r = 73 := by
  unfold δR δN
  rw [if_neg (by norm_num), if_pos le_rfl]

theorem δR_live {q : ℕ} (h1 : 1 ≤ q) (h2 : q < 73) (r : Row) :
    δR q r = stepN (qr0 q) (qr1 q) (qE q) (qS0 q) (qS1 q) (r 0) (r 1) := by
  unfold δR δN
  rw [if_neg (by omega), if_neg (by omega), code_mod, code_div]

theorem lexLE_row (u v : Row) : lexLE u v ↔ (u 0 < v 0 ∨ (u 0 = v 0 ∧ u 1 ≤ v 1)) := by
  unfold lexLE
  constructor
  · rintro (rfl | ⟨i, h1, h2⟩)
    · exact Or.inr ⟨rfl, le_rfl⟩
    · fin_cases i
      · exact Or.inl h2
      · exact Or.inr ⟨h1 0 (by decide), le_of_lt h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inr ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), h⟩
    · rcases lt_or_eq_of_le h2 with h2 | h2
      · refine Or.inr ⟨1, fun j hj => ?_, h2⟩
        have : j = 0 := by
          rw [Fin.lt_iff_val_lt_val] at hj
          exact Fin.ext (by simp at hj ⊢; omega)
        rw [this]; exact h1
      · left
        funext j
        fin_cases j
        · exact h1
        · exact h2

theorem condN_iff (E S0 S1 : Bool) (PE P0 P1 : Prop) (hE : E = true ↔ PE) (h0 : S0 = true ↔ P0)
    (h1 : S1 = true ↔ P1) (u c : Row) :
    condN (u 0) (u 1) E S0 S1 (c 0) (c 1) = true ↔
      lexLE u c ∧ (PE → c 0 ≤ c 1) ∧ (P0 ∨ u 0 = c 0) ∧ (P1 ∨ u 1 = c 1) := by
  rw [← hE, ← h0, ← h1, lexLE_row]
  cases E <;> cases S0 <;> cases S1 <;>
    simp [condN, lexN] <;> omega

/-! ## The array conditions, prefix by prefix -/

def NB {m : ℕ} (x : Fin m → Row) (i : Fin m) (c : Fin 2) : Prop :=
  ∃ i' : Fin m, ∃ j' : Fin 2, ((i' = i ∧ adj c j') ∨ (adj i i' ∧ j' = c)) ∧ x i' j' = x i c

def Pre {m : ℕ} (x : Fin m → Row) : Prop :=
  (∀ i i' : Fin m, i.val + 1 = i'.val → lexLE (x i) (x i')) ∧
  (∀ i : Fin m, (∀ j : Fin m, j < i → x j 0 = x j 1) → x i 0 ≤ x i 1) ∧
  (∀ i : Fin m, i.val + 1 < m → ∀ c : Fin 2, NB x i c)

def EqC {m : ℕ} (x : Fin m → Row) : Prop := ∀ i : Fin m, x i 0 = x i 1

theorem hz2 (r : Row) (c j : Fin 2) (ha : adj c j) (he : r j = r c) : r 0 = r 1 := by
  fin_cases c <;> fin_cases j <;> simp [adj] at ha
  · exact he.symm
  · exact he

theorem nb_iff {m : ℕ} (x : Fin m → Row) (i : Fin m) (c : Fin 2) :
    NB x i c ↔ x i 0 = x i 1 ∨ ∃ i' : Fin m, adj i i' ∧ x i' c = x i c := by
  unfold NB
  constructor
  · rintro ⟨i', j', ⟨rfl, ha⟩ | ⟨ha, rfl⟩, he⟩
    · exact Or.inl (hz2 (x i') c j' ha he)
    · exact Or.inr ⟨i', ha, he⟩
  · rintro (h | ⟨i', ha, he⟩)
    · fin_cases c
      · exact ⟨i, 1, Or.inl ⟨rfl, by decide⟩, h.symm⟩
      · exact ⟨i, 0, Or.inl ⟨rfl, by decide⟩, h⟩
    · exact ⟨i', c, Or.inr ⟨ha, rfl⟩, he⟩

theorem lexLE_iff' {m q : ℕ} (u v : Fin m → Fin q) :
    lexLE u v ↔ ∀ i : Fin m, (∀ j : Fin m, j < i → u j = v j) → u i ≤ v i := by
  constructor
  · rintro (rfl | ⟨i0, h1, h2⟩) i hi
    · exact le_rfl
    · rcases lt_trichotomy i i0 with h | h | h
      · exact le_of_eq (h1 i h)
      · subst h; exact le_of_lt h2
      · exact absurd (hi i0 h) (ne_of_lt h2)
  · intro h
    by_cases he : u = v
    · exact Or.inl he
    · right
      have hne : (univ.filter (fun i => u i ≠ v i)).Nonempty := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 he
        exact ⟨i, by simp [hi]⟩
      obtain ⟨i0, hm, hmin⟩ : ∃ i0, u i0 ≠ v i0 ∧ ∀ j, u j ≠ v j → i0 ≤ j :=
        ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2,
          fun j hj => Finset.min'_le _ j (by simp [hj])⟩
      have hpre : ∀ j : Fin m, j < i0 → u j = v j := by
        intro j hj
        by_contra hc
        exact absurd (hmin j hc) (not_le.2 hj)
      exact ⟨i0, hpre, lt_of_le_of_ne (h i0 hpre) hm⟩

theorem good_iff (n : ℕ) (x : Fin (n + 1) → Row) :
    good x ↔ Pre x ∧ NB x (Fin.last n) 0 ∧ NB x (Fin.last n) 1 := by
  have hB : (∀ j j' : Fin 2, j.val + 1 = j'.val → lexLE (fun i => x i j) (fun i => x i j')) ↔
      (∀ i : Fin (n + 1), (∀ j : Fin (n + 1), j < i → x j 0 = x j 1) → x i 0 ≤ x i 1) := by
    rw [← lexLE_iff' (fun i => x i 0) (fun i => x i 1)]
    constructor
    · intro h; exact h 0 1 rfl
    · intro h j j' hj
      fin_cases j <;> fin_cases j' <;> simp at hj
      exact h
  have hC : (∀ i : Fin (n + 1), ∀ j : Fin 2, NB x i j) ↔
      (∀ i : Fin (n + 1), i.val + 1 < n + 1 → ∀ c : Fin 2, NB x i c) ∧
        NB x (Fin.last n) 0 ∧ NB x (Fin.last n) 1 := by
    constructor
    · intro h; exact ⟨fun i _ c => h i c, h _ 0, h _ 1⟩
    · rintro ⟨h1, h2, h3⟩ i j
      by_cases hi : i.val + 1 < n + 1
      · exact h1 i hi j
      · have e : i = Fin.last n := Fin.ext (by simp; omega)
        subst e
        fin_cases j
        · exact h2
        · exact h3
  unfold good Pre
  rw [hB]
  unfold NB at hC ⊢
  rw [hC]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c⟩, d, e⟩, fun ⟨⟨a, b, c⟩, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-! ## One more row -/

section step

variable {n : ℕ} (x : Fin (n + 2) → Row)

theorem nb_cs (i0 : Fin (n + 1)) (c : Fin 2) :
    NB x i0.castSucc c ↔ NB (fun i => x i.castSucc) i0 c ∨
      (i0.val = n ∧ x (Fin.last (n + 1)) c = x i0.castSucc c) := by
  rw [nb_iff, nb_iff]
  have hV : (∃ i' : Fin (n + 2), adj i0.castSucc i' ∧ x i' c = x i0.castSucc c) ↔
      (∃ i' : Fin (n + 1), adj i0 i' ∧ x i'.castSucc c = x i0.castSucc c) ∨
        (i0.val = n ∧ x (Fin.last (n + 1)) c = x i0.castSucc c) := by
    constructor
    · rintro ⟨i', ha, he⟩
      by_cases hi : i'.val < n + 1
      · left
        refine ⟨⟨i'.val, hi⟩, ?_, he⟩
        unfold adj at ha ⊢
        simp only [Fin.coe_castSucc, Fin.val_mk] at ha ⊢
        omega
      · right
        have e : i' = Fin.last (n + 1) := Fin.ext (by simp; omega)
        subst e
        refine ⟨?_, he⟩
        unfold adj at ha
        simp only [Fin.coe_castSucc, Fin.val_last] at ha
        have := i0.isLt
        omega
    · rintro (⟨i', ha, he⟩ | ⟨h1, h2⟩)
      · refine ⟨i'.castSucc, ?_, he⟩
        unfold adj at ha ⊢
        simp only [Fin.coe_castSucc] at ha ⊢
        omega
      · refine ⟨Fin.last (n + 1), ?_, h2⟩
        unfold adj
        simp only [Fin.coe_castSucc, Fin.val_last]
        omega
  rw [hV]
  exact or_assoc.symm

theorem nb_last (c : Fin 2) :
    NB x (Fin.last (n + 1)) c ↔ x (Fin.last (n + 1)) 0 = x (Fin.last (n + 1)) 1 ∨
      x (Fin.last n).castSucc c = x (Fin.last (n + 1)) c := by
  rw [nb_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨i', ha, he⟩
    have hl := i'.isLt
    have e : i' = (Fin.last n).castSucc := by
      apply Fin.ext
      unfold adj at ha
      simp only [Fin.coe_castSucc, Fin.val_last] at ha ⊢
      omega
    subst e
    exact he
  · intro h
    refine ⟨(Fin.last n).castSucc, ?_, h⟩
    unfold adj
    right
    simp

theorem eqc_step : EqC x ↔ EqC (fun i : Fin (n + 1) => x i.castSucc) ∧
    x (Fin.last (n + 1)) 0 = x (Fin.last (n + 1)) 1 := by
  unfold EqC
  constructor
  · intro h; exact ⟨fun i => h _, h _⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i.val < n + 1
    · have e : i = (⟨i.val, hi⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [e]; exact h1 _
    · have e : i = Fin.last (n + 1) := Fin.ext (by simp; omega)
      rw [e]; exact h2

theorem pre_step : Pre x ↔ Pre (fun i : Fin (n + 1) => x i.castSucc) ∧
    (lexLE (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) ∧
      (EqC (fun i : Fin (n + 1) => x i.castSucc) → x (Fin.last (n + 1)) 0 ≤ x (Fin.last (n + 1)) 1) ∧
      ∀ c : Fin 2, NB (fun i : Fin (n + 1) => x i.castSucc) (Fin.last n) c ∨
        x (Fin.last (n + 1)) c = x (Fin.last n).castSucc c) := by
  set x0 : Fin (n + 1) → Row := fun i => x i.castSucc with hx0
  have hA : (∀ i i' : Fin (n + 2), i.val + 1 = i'.val → lexLE (x i) (x i')) ↔
      (∀ i i' : Fin (n + 1), i.val + 1 = i'.val → lexLE (x0 i) (x0 i')) ∧
        lexLE (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by
    constructor
    · intro h
      exact ⟨fun i i' hii => h i.castSucc i'.castSucc (by simpa using hii),
        h _ _ (by simp)⟩
    · rintro ⟨h1, h2⟩ i i' hii
      have hl := i'.isLt
      by_cases hi' : i'.val < n + 1
      · exact h1 ⟨i.val, by omega⟩ ⟨i'.val, hi'⟩ hii
      · have e1 : i = (Fin.last n).castSucc := Fin.ext (by simp; omega)
        have e2 : i' = Fin.last (n + 1) := Fin.ext (by simp; omega)
        subst e1 e2
        exact h2
  have hB : (∀ i : Fin (n + 2), (∀ j : Fin (n + 2), j < i → x j 0 = x j 1) → x i 0 ≤ x i 1) ↔
      (∀ i : Fin (n + 1), (∀ j : Fin (n + 1), j < i → x0 j 0 = x0 j 1) → x0 i 0 ≤ x0 i 1) ∧
        (EqC x0 → x (Fin.last (n + 1)) 0 ≤ x (Fin.last (n + 1)) 1) := by
    constructor
    · intro h
      refine ⟨fun i hi => h i.castSucc (fun j hj => ?_), fun he => h _ (fun j _ => ?_)⟩
      · have hj' : j.val < i.val := by
          rw [Fin.lt_iff_val_lt_val] at hj; simpa using hj
        exact hi ⟨j.val, by omega⟩ (by rw [Fin.lt_iff_val_lt_val]; exact hj')
      · have hj := j.isLt
        by_cases hj2 : j.val < n + 1
        · exact he ⟨j.val, hj2⟩
        · exfalso
          rename_i hlt
          rw [Fin.lt_iff_val_lt_val] at hlt
          simp at hlt
          omega
    · rintro ⟨h1, h2⟩ i hi
      have hl := i.isLt
      by_cases hi2 : i.val < n + 1
      · exact h1 ⟨i.val, hi2⟩ (fun j hj => hi j.castSucc (by
          rw [Fin.lt_iff_val_lt_val] at hj ⊢; simpa using hj))
      · have e : i = Fin.last (n + 1) := Fin.ext (by simp; omega)
        subst e
        exact h2 (fun j => hi j.castSucc (by
          rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last]; omega))
  have hC : (∀ i : Fin (n + 2), i.val + 1 < n + 2 → ∀ c : Fin 2, NB x i c) ↔
      (∀ i : Fin (n + 1), i.val + 1 < n + 1 → ∀ c : Fin 2, NB x0 i c) ∧
        ∀ c : Fin 2, NB x0 (Fin.last n) c ∨ x (Fin.last (n + 1)) c = x (Fin.last n).castSucc c := by
    constructor
    · intro h
      refine ⟨fun i hi c => ?_, fun c => ?_⟩
      · rcases (nb_cs x i c).1 (h i.castSucc (by simp; omega) c) with h' | ⟨h', _⟩
        · exact h'
        · omega
      · rcases (nb_cs x (Fin.last n) c).1 (h _ (by simp) c) with h' | ⟨_, h'⟩
        · exact Or.inl h'
        · exact Or.inr h'
    · rintro ⟨h1, h2⟩ i hi c
      have e : i = (⟨i.val, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      rw [e, nb_cs]
      by_cases hi2 : i.val + 1 < n + 1
      · exact Or.inl (h1 _ hi2 c)
      · have e2 : (⟨i.val, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [e2]
        rcases h2 c with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨rfl, h'⟩
  unfold Pre
  rw [hA, hB, hC]
  tauto

end step

/-! ## The bridge: the automaton state after reading `x` -/

theorem run_append' {A : Type} (δ : ℕ → A → ℕ) (q : ℕ) (l1 l2 : List A) :
    TMLib.run δ q (l1 ++ l2) = TMLib.run δ (TMLib.run δ q l1) l2 := by
  induction l1 generalizing q with
  | nil => rfl
  | cons a l ih => exact ih (δ q a)

theorem pre_one (x : Fin 1 → Row) : Pre x ↔ x 0 0 ≤ x 0 1 := by
  unfold Pre
  constructor
  · rintro ⟨-, h, -⟩
    exact h 0 (fun j hj => absurd hj (Fin.not_lt_zero j))
  · intro h
    refine ⟨fun i i' hii => by have := i'.isLt; omega, fun i _ => ?_, fun i hi => by omega⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst e
    exact h

theorem nb_one (x : Fin 1 → Row) (c : Fin 2) : NB x 0 c ↔ x 0 0 = x 0 1 := by
  rw [nb_iff]
  constructor
  · rintro (h | ⟨i', ha, -⟩)
    · exact h
    · exfalso
      have := i'.isLt
      unfold adj at ha
      simp at ha <;> omega
  · exact Or.inl

theorem eqc_one (x : Fin 1 → Row) : EqC x ↔ x 0 0 = x 0 1 := by
  unfold EqC
  constructor
  · intro h; exact h 0
  · intro h i
    have e : i = 0 := Subsingleton.elim _ _
    subst e
    exact h

theorem beq_fin (a b : Fin 3) : (((a : ℕ) == (b : ℕ)) = true) ↔ a = b := by
  rw [beq_iff_eq, Fin.val_inj]

theorem bridge (n : ℕ) (x : Fin (n + 1) → Row) :
    (TMLib.run δR 0 (List.ofFn x) = 73 ↔ ¬ Pre x) ∧
    (Pre x → 1 ≤ TMLib.run δR 0 (List.ofFn x) ∧ TMLib.run δR 0 (List.ofFn x) < 73 ∧
      qr0 (TMLib.run δR 0 (List.ofFn x)) = (x (Fin.last n) 0 : ℕ) ∧
      qr1 (TMLib.run δR 0 (List.ofFn x)) = (x (Fin.last n) 1 : ℕ) ∧
      (qE (TMLib.run δR 0 (List.ofFn x)) = true ↔ EqC x) ∧
      (qS0 (TMLib.run δR 0 (List.ofFn x)) = true ↔ NB x (Fin.last n) 0) ∧
      (qS1 (TMLib.run δR 0 (List.ofFn x)) = true ↔ NB x (Fin.last n) 1)) := by
  induction n with
  | zero =>
    have hrun : TMLib.run δR 0 (List.ofFn x) = δR 0 (x 0) := by
      rw [List.ofFn_succ, List.ofFn_zero]; rfl
    have hl : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hrun, δR_zero, hl, pre_one, eqc_one, nb_one, nb_one]
    by_cases h : (x 0 0 : ℕ) ≤ x 0 1
    · rw [if_pos h]
      obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dec_ok (x 0 0).isLt (x 0 1).isLt
        ((x 0 0 : ℕ) == x 0 1) ((x 0 0 : ℕ) == x 0 1) ((x 0 0 : ℕ) == x 0 1)
      have hle : x 0 0 ≤ x 0 1 := h
      refine ⟨iff_of_false (by omega) (not_not.2 hle), fun _ => ⟨d1, d2, d3, d4, ?_, ?_, ?_⟩⟩
      · rw [d5, beq_fin]
      · rw [d6, beq_fin]
      · rw [d7, beq_fin]
    · rw [if_neg h]
      have hle : ¬ x 0 0 ≤ x 0 1 := h
      exact ⟨iff_of_true rfl hle, fun h' => absurd h' hle⟩
  | succ n ih =>
    set x0 : Fin (n + 1) → Row := fun i => x i.castSucc with hx0
    set c := x (Fin.last (n + 1)) with hc
    have hlist : List.ofFn x = List.ofFn x0 ++ [c] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    have hrun : TMLib.run δR 0 (List.ofFn x) = δR (TMLib.run δR 0 (List.ofFn x0)) c := by
      rw [hlist, run_append']; rfl
    rw [hrun]
    obtain ⟨ih1, ih2⟩ := ih x0
    set q := TMLib.run δR 0 (List.ofFn x0) with hq
    have hpre := pre_step x
    rw [← hx0] at hpre
    by_cases hP0 : Pre x0
    · obtain ⟨q1, q2, e0, e1, fE, f0, f1⟩ := ih2 hP0
      rw [δR_live q1 q2, e0, e1]
      have hcond := condN_iff (qE q) (qS0 q) (qS1 q) _ _ _ fE f0 f1 (x0 (Fin.last n)) c
      obtain ⟨s1, s2⟩ := stepN_spec (c 0).isLt (c 1).isLt (qE q) (qS0 q) (qS1 q)
        (a0 := (x0 (Fin.last n) 0 : ℕ)) (a1 := (x0 (Fin.last n) 1 : ℕ))
      have hPx : Pre x ↔ condN (x0 (Fin.last n) 0) (x0 (Fin.last n) 1) (qE q) (qS0 q) (qS1 q)
          (c 0) (c 1) = true := by
        rw [hpre, hcond]
        constructor
        · rintro ⟨-, h1, h2, h3⟩
          exact ⟨h1, h2, by rcases h3 0 with h | h; exact Or.inl h; exact Or.inr h.symm,
            by rcases h3 1 with h | h; exact Or.inl h; exact Or.inr h.symm⟩
        · rintro ⟨h1, h2, h3, h4⟩
          refine ⟨hP0, h1, h2, fun c' => ?_⟩
          fin_cases c'
          · rcases h3 with h | h
            · exact Or.inl h
            · exact Or.inr h.symm
          · rcases h4 with h | h
            · exact Or.inl h
            · exact Or.inr h.symm
      refine ⟨by rw [s1, hPx], fun hP => ?_⟩
      obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := s2 (hPx.1 hP)
      refine ⟨t1, t2, t3, t4, ?_, ?_, ?_⟩
      · rw [t5, eqc_step, ← hx0, ← hc, Bool.and_eq_true, fE, beq_fin]
      · rw [t6, nb_last, ← hc, Bool.or_eq_true, beq_fin, beq_fin]
        try exact or_congr Iff.rfl eq_comm
      · rw [t7, nb_last, ← hc, Bool.or_eq_true, beq_fin, beq_fin]
        try exact or_congr Iff.rfl eq_comm
    · have hq73 : q = 73 := ih1.2 hP0
      rw [hq73, δR_dead]
      have hnP : ¬ Pre x := fun h => hP0 (hpre.1 h).1
      exact ⟨iff_of_true rfl hnP, fun h => absurd h hnP⟩

theorem good_acc (n : ℕ) (x : Fin (n + 1) → Row) :
    good x ↔ accN (TMLib.run δR 0 (List.ofFn x)) = true := by
  rw [good_iff]
  obtain ⟨b1, b2⟩ := bridge n x
  by_cases hP : Pre x
  · obtain ⟨q1, q2, -, -, -, f0, f1⟩ := b2 hP
    unfold accN
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [f0, f1]
    tauto
  · have h73 := b1.2 hP
    rw [h73]
    unfold accN
    simp only [hP, false_and, false_iff]
    decide

theorem cnt_RA (n : ℕ) : ∀ q, TMLib.cnt δR accN n q = TMLib.cnt δA accN n q := by
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
    intro q
    rw [TMLib.cnt_succ, TMLib.cnt_succ]
    simp only [ih]
    exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun r => rfl)

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = TMLib.cnt δA accN n 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold a
  rw [← cnt_RA, ← TMLib.card_run]
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => good_acc m x))

/-! ## Counting: the recurrence, Hardin's polynomial, Barker's g.f. -/

theorem cl : ∀ q < 74, ∀ a : Fin (3 ^ 2), δA q a < 74 := by
  have h : ∀ q, q < 74 → ∀ c, c < 3 ^ 2 → δN q c < 74 := by decide +kernel
  intro q hq a
  exact h q hq a.val a.isLt

def cc (i : ℕ) : ℤ := ([1, -9, 36, -84, 126, -126, 84, -36, 9] : List ℤ).getD i 0

set_option maxRecDepth 400000 in
theorem vrel : ∀ q, q < 74 → ((TMLib.cntV δA accN 74 (5 + 9)).getD q 0 : ℤ) =
    ∑ i ∈ range 9, cc i * ((TMLib.cntV δA accN 74 (5 + i)).getD q 0 : ℤ) := by
  decide +kernel

theorem xrec (n : ℕ) : (TMLib.cnt δA accN (n + 5 + 9) 0 : ℤ) =
    ∑ i ∈ range 9, cc i * (TMLib.cnt δA accN (n + 5 + i) 0 : ℤ) := by
  have hS : ∀ q ∈ range 74, ∀ a : Fin (3 ^ 2), δA q a ∈ range 74 :=
    fun q hq a => mem_range.2 (cl q (mem_range.1 hq) a)
  exact TMLib.cnt_rec δA accN (range 74) hS 9 cc 5 (fun q hq => by
    have hq' := mem_range.1 hq
    have h := vrel q hq'
    rw [TMLib.cntV_eq δA accN 74 cl (5 + 9) q hq'] at h
    rw [h]
    apply sum_congr rfl
    intro i _
    rw [TMLib.cntV_eq δA accN 74 cl (5 + i) q hq']) n 0 (mem_range.2 (by norm_num))

def Pz (t : ℤ) : ℤ := t ^ 8 - 12 * t ^ 7 + 322 * t ^ 6 - 840 * t ^ 5 + 1729 * t ^ 4 + 58212 * t ^ 3 -
  243972 * t ^ 2 + 749040 * t - 806400

theorem hP (t : ℤ) : Pz (t + 9) = ∑ i ∈ range 9, cc i * Pz (t + i) := by
  simp only [Pz, cc, sum_range_succ, sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  ring

set_option maxRecDepth 400000 in
theorem hv : ∀ m, m < 4 + 5 + 9 → 4 ≤ m →
    40320 * ((TMLib.cntV δA accN 74 m).getD 0 0 : ℤ) = Pz m := by
  decide +kernel

def pQ (t : ℚ) : ℚ := t ^ 8 / 40320 - t ^ 7 / 3360 + 23 * t ^ 6 / 2880 - t ^ 5 / 48 + 247 * t ^ 4 / 5760 +
  231 * t ^ 3 / 160 - 6777 * t ^ 2 / 1120 + 3121 * t / 168 - 20

theorem cast_count (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = pQ n := by
  have h := TMLib.rec_poly (fun m => (TMLib.cnt δA accN m 0 : ℤ)) 9 5 4 cc Pz 40320
    xrec hP (fun m h1 h2 => by
      have := hv m h2 h1
      rwa [TMLib.cntV_eq δA accN 74 cl m 0 (by norm_num)] at this) n hn
  rw [← a_eq n (by omega)] at h
  have h' : ((40320 : ℤ) : ℚ) * (a n : ℚ) = ((Pz n : ℤ) : ℚ) := by exact_mod_cast h
  simp only [Pz] at h'
  push_cast at h'
  unfold pQ
  linarith

theorem fd (t : ℚ) : pQ t - 9 * pQ (t - 1) + 36 * pQ (t - 2) - 84 * pQ (t - 3) + 126 * pQ (t - 4) -
    126 * pQ (t - 5) + 84 * pQ (t - 6) - 36 * pQ (t - 7) + 9 * pQ (t - 8) - pQ (t - 9) = 0 := by
  unfold pQ
  ring

theorem vals : ∀ m, m < 13 → 1 ≤ m →
    (TMLib.cntV δA accN 74 m).getD 0 0 =
      ([0, 3, 9, 25, 69, 175, 410, 899, 1859, 3649, 6840, 12311, 21378] : List ℕ).getD m 0 := by
  decide +kernel

theorem av (m : ℕ) (h1 : 1 ≤ m) (h2 : m < 13) :
    a m = ([0, 3, 9, 25, 69, 175, 410, 899, 1859, 3649, 6840, 12311, 21378] : List ℕ).getD m 0 := by
  rw [a_eq m h1, ← TMLib.cntV_eq δA accN 74 cl m 0 (by norm_num)]
  exact vals m h2 h1

theorem recurrence (n : ℕ) (hn : 12 < n) :
    (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) -
      84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  have key : (a n : ℚ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) +
      126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
    rw [cast_count n (by omega), cast_count (n - 1) (by omega), cast_count (n - 2) (by omega),
      cast_count (n - 3) (by omega), cast_count (n - 4) (by omega), cast_count (n - 5) (by omega),
      cast_count (n - 6) (by omega), cast_count (n - 7) (by omega), cast_count (n - 8) (by omega),
      cast_count (n - 9) (by omega)]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
      Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
      Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega),
      Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_sub (show 8 ≤ n by omega),
      Nat.cast_sub (show 9 ≤ n by omega)]
    linear_combination fd (n : ℚ)
  exact_mod_cast key

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
    X * (3 - 18 * X + 52 * X ^ 2 - 84 * X ^ 3 + 76 * X ^ 4 - 25 * X ^ 5 - 19 * X ^ 6 + 20 * X ^ 7 +
      X ^ 8 - 9 * X ^ 9 + 5 * X ^ 10 - X ^ 11) := by
  set f : ℕ → ℚ := fun n => if n = 0 then (0 : ℚ) else (a n : ℚ) with hf
  have hfd : ∀ m, 4 ≤ m → f m = pQ m := by
    intro m hm
    rw [hf]
    simp only
    rw [if_neg (by omega), cast_count m hm]
  have hf0 : ∀ m, 1 ≤ m → m < 13 → f m =
      (([0, 3, 9, 25, 69, 175, 410, 899, 1859, 3649, 6840, 12311, 21378] : List ℕ).getD m 0 : ℚ) := by
    intro m h1 h2
    rw [hf]
    simp only
    rw [if_neg (by omega), av m h1 h2]
  let A : PowerSeries ℚ := PowerSeries.mk f
  have hleft : A * (1 - X) ^ 9 = A - A * X ^ 1 * C 9 + A * X ^ 2 * C 36 - A * X ^ 3 * C 84 +
      A * X ^ 4 * C 126 - A * X ^ 5 * C 126 + A * X ^ 6 * C 84 - A * X ^ 7 * C 36 +
      A * X ^ 8 * C 9 - A * X ^ 9 := by
    simp only [map_ofNat] <;> ring
  have hright : (X : PowerSeries ℚ) * (3 - 18 * X + 52 * X ^ 2 - 84 * X ^ 3 + 76 * X ^ 4 -
      25 * X ^ 5 - 19 * X ^ 6 + 20 * X ^ 7 + X ^ 8 - 9 * X ^ 9 + 5 * X ^ 10 - X ^ 11) =
      C 3 * X ^ 1 - C 18 * X ^ 2 + C 52 * X ^ 3 - C 84 * X ^ 4 + C 76 * X ^ 5 - C 25 * X ^ 6 -
        C 19 * X ^ 7 + C 20 * X ^ 8 + X ^ 9 - C 9 * X ^ 10 + C 5 * X ^ 11 - X ^ 12 := by
    simp only [map_ofNat] <;> ring
  change A * (1 - X) ^ 9 = _
  rw [hleft, hright]
  apply PowerSeries.ext
  intro d
  simp only [map_add, map_sub, map_neg, coeff_mul_C, coeff_mul_X_pow', coeff_C_mul, coeff_C,
    coeff_X_pow, A, coeff_mk]
  by_cases hd : d < 13
  · have h0 : f 0 = 0 := by rw [hf]; simp
    interval_cases d <;> simp [h0, hf0] <;> norm_num
  · simp (disch := omega) only [if_pos, if_neg]
    rw [hfd d (by omega), hfd (d - 1) (by omega), hfd (d - 2) (by omega), hfd (d - 3) (by omega),
      hfd (d - 4) (by omega), hfd (d - 5) (by omega), hfd (d - 6) (by omega),
      hfd (d - 7) (by omega), hfd (d - 8) (by omega), hfd (d - 9) (by omega)]
    simp (disch := omega) only [Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    linear_combination fd (d : ℚ)

theorem main_proof :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (3 - 18 * X + 52 * X ^ 2 - 84 * X ^ 3 + 76 * X ^ 4 - 25 * X ^ 5 - 19 * X ^ 6 + 20 * X ^ 7 + X ^ 8 - 9 * X ^ 9 + 5 * X ^ 10 - X ^ 11) ∧
    ∀ n : ℕ, 12 < n →
      (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) :=
  ⟨gf, recurrence⟩

end OMA.S_oeis_a201533

theorem OMA.solution : type_of% @OMA.S_oeis_a201533.main := OMA.S_oeis_a201533.main_proof
