import OMAStatements.S_oeis_a273565
import Mathlib

namespace OMA.OeisA273565

open OMA.S_oeis_a273565 PowerSeries Finset

def rule (c n1 n2 n3 n4 : Bool) : Bool :=
  (793 : ℕ).testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

lemma cell_succ (t : ℕ) (x y : ℤ) : cell 793 (t + 1) x y =
    rule (cell 793 t x y) (cell 793 t (x + 1) y) (cell 793 t (x - 1) y)
      (cell 793 t x (y + 1)) (cell 793 t x (y - 1)) := rfl

def wr (p w n1 n2 n3 n4 : Bool) : Bool :=
  (rule (w ^^ p) (n1 ^^ !p) (n2 ^^ !p) (n3 ^^ !p) (n4 ^^ !p)) ^^ !p

def L1 (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  f x y ^^ f (x + 1) y ^^ f (x - 1) y ^^ f x (y + 1) ^^ f x (y - 1)

def L2 (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  f x y ^^ f (x + 2) y ^^ f (x - 2) y ^^ f x (y + 2) ^^ f x (y - 2)

def N4 (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  f (x + 4) y ^^ f (x - 4) y ^^ f x (y + 4) ^^ f x (y - 4)

def Sup (c : ℤ) (f : ℤ → ℤ → Bool) : Prop :=
  ∀ u v : ℤ, f u v = true → u % 4 = 0 ∧ v % 4 = 0 ∧ (u + v) % 8 = c

lemma step_even (f : ℤ → ℤ → Bool) (hf : ∀ u v : ℤ, f u v = true → (u + v) % 2 = 0)
    (x y : ℤ) (p : Bool) (hp : p = true ↔ (x + y) % 2 = 0) :
    wr p (f x y) (f (x + 1) y) (f (x - 1) y) (f x (y + 1)) (f x (y - 1)) = L1 f x y := by
  have h0 : ∀ u v : ℤ, (u + v) % 2 ≠ 0 → f u v = false := by
    intro u v h
    cases hfu : f u v
    · rfl
    · exact absurd (hf u v hfu) h
  unfold L1
  by_cases hxy : (x + y) % 2 = 0
  · have hpt : p = true := hp.2 hxy
    subst hpt
    rw [h0 (x + 1) y (by omega), h0 (x - 1) y (by omega), h0 x (y + 1) (by omega),
      h0 x (y - 1) (by omega)]
    cases f x y <;> rfl
  · have hpf : p = false := by
      cases p
      · rfl
      · exact absurd (hp.1 rfl) hxy
    subst hpf
    rw [h0 x y hxy]
    cases f (x + 1) y <;> cases f (x - 1) y <;> cases f x (y + 1) <;> cases f x (y - 1) <;> rfl

lemma res4 (x : ℤ) : ∃ a i : ℤ, (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) ∧ x = 4 * a + i :=
  ⟨x / 4, x % 4, by omega, by omega⟩

lemma par_cases (p : Bool) (z : ℤ) (hp : p = true ↔ z % 2 = 1) :
    (p = true ∧ z % 2 = 1) ∨ (p = false ∧ z % 2 = 0) := by
  cases p
  · right
    refine ⟨rfl, ?_⟩
    have h : ¬(z % 2 = 1) := fun h => Bool.noConfusion (hp.2 h)
    omega
  · left
    exact ⟨rfl, hp.1 rfl⟩

set_option maxHeartbeats 4000000 in
lemma step_wrap (c : ℤ) (f : ℤ → ℤ → Bool) (hS : Sup c f) (x y : ℤ) (p : Bool)
    (hp : p = true ↔ (x + y) % 2 = 1) :
    wr p (L1 (L2 f) x y) (L1 (L2 f) (x + 1) y) (L1 (L2 f) (x - 1) y)
      (L1 (L2 f) x (y + 1)) (L1 (L2 f) x (y - 1)) = N4 f x y := by
  have h0 : ∀ u v : ℤ, ¬(u % 4 = 0 ∧ v % 4 = 0 ∧ (u + v) % 8 = c) → f u v = false := by
    intro u v h
    cases hfu : f u v
    · rfl
    · exact absurd (hS u v hfu) h
  obtain ⟨a, i, hi, rfl⟩ := res4 x
  obtain ⟨b, j, hj, rfl⟩ := res4 y
  rcases par_cases p _ hp with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ <;>
    by_cases hc : (4 * a + 4 * b) % 8 = c <;>
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (simp only [L1, L2, N4, sub_eq_add_neg, add_assoc, Int.reduceAdd, Int.reduceNeg, add_zero]
       simp (disch := omega) only [h0]
       generalize f (4 * a) (4 * b) = b1
       generalize f (4 * a + 4) (4 * b) = b2
       generalize f (4 * a + -4) (4 * b) = b3
       generalize f (4 * a) (4 * b + 4) = b4
       generalize f (4 * a) (4 * b + -4) = b5
       generalize f (4 * a + 4) (4 * b + 4) = b6
       try clear b6
       try clear b5
       try clear b4
       try clear b3
       try clear b2
       try clear b1
       (try cases b1) <;> (try cases b2) <;> (try cases b3) <;> (try cases b4) <;>
       (try cases b5) <;> (try cases b6) <;> rfl)

set_option maxHeartbeats 4000000 in
lemma step12 (c : ℤ) (f : ℤ → ℤ → Bool) (hS : Sup c f) (x y : ℤ) (p : Bool)
    (hp : p = true ↔ (x + y) % 2 = 1) :
    wr p (L1 f x y) (L1 f (x + 1) y) (L1 f (x - 1) y)
      (L1 f x (y + 1)) (L1 f x (y - 1)) = L2 f x y := by
  have h0 : ∀ u v : ℤ, ¬(u % 4 = 0 ∧ v % 4 = 0 ∧ (u + v) % 8 = c) → f u v = false := by
    intro u v h
    cases hfu : f u v
    · rfl
    · exact absurd (hS u v hfu) h
  obtain ⟨a, i, hi, rfl⟩ := res4 x
  obtain ⟨b, j, hj, rfl⟩ := res4 y
  rcases par_cases p _ hp with ⟨rfl, hp'⟩ | ⟨rfl, hp'⟩ <;>
    by_cases hc : (4 * a + 4 * b) % 8 = c <;>
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | (exfalso; omega)
    | (simp only [L1, L2, sub_eq_add_neg, add_assoc, Int.reduceAdd, Int.reduceNeg, add_zero]
       simp (disch := omega) only [h0]
       generalize f (4 * a) (4 * b) = b1
       generalize f (4 * a + 4) (4 * b) = b2
       generalize f (4 * a) (4 * b + 4) = b4
       generalize f (4 * a + 4) (4 * b + 4) = b6
       try clear b6
       try clear b4
       try clear b2
       try clear b1
       (try cases b1) <;> (try cases b2) <;> (try cases b4) <;>
       (try cases b6) <;> rfl)


lemma rule_wr (p w n1 n2 n3 n4 : Bool) :
    rule (w ^^ p) (n1 ^^ !p) (n2 ^^ !p) (n3 ^^ !p) (n4 ^^ !p) = (wr p w n1 n2 n3 n4 ^^ !p) := by
  cases p <;> cases w <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> rfl

lemma decide_flip (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ ¬Q) :
    decide P = !decide Q := by
  by_cases hq : Q
  · rw [decide_eq_true hq, decide_eq_false (fun hp => (h.1 hp) hq)]
    rfl
  · rw [decide_eq_false hq, decide_eq_true (h.2 hq)]
    rfl

def Inv (t : ℕ) (E : ℤ → ℤ → Bool) : Prop :=
  (∀ x y : ℤ, x.natAbs + y.natAbs ≤ t →
    cell 793 t x y = (E x y ^^ decide (((t : ℤ) + x + y) % 2 = 1))) ∧
  (∀ x y : ℤ, t < x.natAbs + y.natAbs → cell 793 t x y = true) ∧
  (∀ x y : ℤ, t ≤ x.natAbs + y.natAbs → E x y = false)

lemma Inv_step (t : ℕ) (E E' : ℤ → ℤ → Bool) (h : Inv t E)
    (hstep : ∀ (x y : ℤ) (p : Bool), (p = true ↔ ((t : ℤ) + x + y) % 2 = 1) →
      wr p (E x y) (E (x + 1) y) (E (x - 1) y) (E x (y + 1)) (E x (y - 1)) = E' x y)
    (hsupp : ∀ x y : ℤ, t + 1 ≤ x.natAbs + y.natAbs → E' x y = false) : Inv (t + 1) E' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hall : ∀ x y : ℤ, x.natAbs + y.natAbs ≤ t + 1 →
      cell 793 t x y = (E x y ^^ decide (((t : ℤ) + x + y) % 2 = 1)) := by
    intro x y hxy
    rcases Nat.lt_or_ge t (x.natAbs + y.natAbs) with hlt | hle
    · have hpar : ((t : ℤ) + x + y) % 2 = 1 := by omega
      rw [h2 x y hlt, h3 x y (by omega), decide_eq_true hpar]
      rfl
    · exact h1 x y hle
  have hT : ∀ x y : ℤ, x.natAbs + y.natAbs = t + 2 → cell 793 t x y = true :=
    fun x y hxy => h2 x y (by omega)
  have hF : ∀ x y : ℤ, x.natAbs + y.natAbs = t → cell 793 t x y = false := by
    intro x y hxy
    have hpar : ¬(((t : ℤ) + x + y) % 2 = 1) := by omega
    rw [h1 x y (by omega), h3 x y (by omega), decide_eq_false hpar]
    rfl
  refine ⟨?_, ?_, hsupp⟩
  · intro x y hxy
    rcases Nat.lt_or_ge (x.natAbs + y.natAbs) (t + 1) with hlt | hge
    · have e1 : decide (((t : ℤ) + (x + 1) + y) % 2 = 1) = !decide (((t : ℤ) + x + y) % 2 = 1) :=
        decide_flip _ _ (by omega)
      have e2 : decide (((t : ℤ) + (x - 1) + y) % 2 = 1) = !decide (((t : ℤ) + x + y) % 2 = 1) :=
        decide_flip _ _ (by omega)
      have e3 : decide (((t : ℤ) + x + (y + 1)) % 2 = 1) = !decide (((t : ℤ) + x + y) % 2 = 1) :=
        decide_flip _ _ (by omega)
      have e4 : decide (((t : ℤ) + x + (y - 1)) % 2 = 1) = !decide (((t : ℤ) + x + y) % 2 = 1) :=
        decide_flip _ _ (by omega)
      have e5 : decide ((((t + 1 : ℕ) : ℤ) + x + y) % 2 = 1) =
          !decide (((t : ℤ) + x + y) % 2 = 1) := decide_flip _ _ (by omega)
      rw [cell_succ, hall x y (by omega), hall (x + 1) y (by omega), hall (x - 1) y (by omega),
        hall x (y + 1) (by omega), hall x (y - 1) (by omega), e1, e2, e3, e4, e5, rule_wr,
        hstep x y _ decide_eq_true_iff]
    · have hpar : ¬((((t + 1 : ℕ) : ℤ) + x + y) % 2 = 1) := by omega
      rw [hsupp x y hge, decide_eq_false hpar, cell_succ, h2 x y (by omega)]
      have n1 : (cell 793 t (x + 1) y = true ∧ 0 ≤ x) ∨ (cell 793 t (x + 1) y = false ∧ x < 0) := by
        by_cases hx : 0 ≤ x
        · exact Or.inl ⟨hT _ _ (by omega), hx⟩
        · exact Or.inr ⟨hF _ _ (by omega), by omega⟩
      have n2 : (cell 793 t (x - 1) y = true ∧ x ≤ 0) ∨ (cell 793 t (x - 1) y = false ∧ 0 < x) := by
        by_cases hx : x ≤ 0
        · exact Or.inl ⟨hT _ _ (by omega), hx⟩
        · exact Or.inr ⟨hF _ _ (by omega), by omega⟩
      have n3 : (cell 793 t x (y + 1) = true ∧ 0 ≤ y) ∨ (cell 793 t x (y + 1) = false ∧ y < 0) := by
        by_cases hy : 0 ≤ y
        · exact Or.inl ⟨hT _ _ (by omega), hy⟩
        · exact Or.inr ⟨hF _ _ (by omega), by omega⟩
      have n4 : (cell 793 t x (y - 1) = true ∧ y ≤ 0) ∨ (cell 793 t x (y - 1) = false ∧ 0 < y) := by
        by_cases hy : y ≤ 0
        · exact Or.inl ⟨hT _ _ (by omega), hy⟩
        · exact Or.inr ⟨hF _ _ (by omega), by omega⟩
      rcases n1 with ⟨e1, g1⟩ | ⟨e1, g1⟩ <;> rcases n2 with ⟨e2, g2⟩ | ⟨e2, g2⟩ <;>
        rcases n3 with ⟨e3, g3⟩ | ⟨e3, g3⟩ <;> rcases n4 with ⟨e4, g4⟩ | ⟨e4, g4⟩ <;>
        rw [e1, e2, e3, e4] <;> first | rfl | (exfalso; omega)
  · intro x y hxy
    rw [cell_succ, h2 x y (by omega), h2 (x + 1) y (by omega), h2 (x - 1) y (by omega),
      h2 x (y + 1) (by omega), h2 x (y - 1) (by omega)]
    rfl

lemma L1_supp (f : ℤ → ℤ → Bool) (r : ℕ)
    (hf : ∀ u v : ℤ, r ≤ u.natAbs + v.natAbs → f u v = false) :
    ∀ x y : ℤ, r + 1 ≤ x.natAbs + y.natAbs → L1 f x y = false := by
  intro x y h
  simp only [L1]
  rw [hf x y (by omega), hf (x + 1) y (by omega), hf (x - 1) y (by omega),
    hf x (y + 1) (by omega), hf x (y - 1) (by omega)]
  rfl

lemma L2_supp (f : ℤ → ℤ → Bool) (r : ℕ)
    (hf : ∀ u v : ℤ, r ≤ u.natAbs + v.natAbs → f u v = false) :
    ∀ x y : ℤ, r + 2 ≤ x.natAbs + y.natAbs → L2 f x y = false := by
  intro x y h
  simp only [L2]
  rw [hf x y (by omega), hf (x + 2) y (by omega), hf (x - 2) y (by omega),
    hf x (y + 2) (by omega), hf x (y - 2) (by omega)]
  rfl

def R (d : ℤ) : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | q + 1 => fun i => R d q (i + d) ^^ R d q (i - d)

def A (q : ℕ) (x y : ℤ) : Bool := R 4 q (x + y) && R 4 q (x - y)

lemma R4_supp (q : ℕ) : ∀ i : ℤ, R 4 q i = true → (i - 4 * (q : ℤ)) % 8 = 0 ∧ i.natAbs ≤ 4 * q := by
  induction q with
  | zero =>
    intro i h
    simp only [R, decide_eq_true_eq] at h
    subst h
    constructor <;> simp
  | succ q ih =>
    intro i h
    simp only [R] at h
    have h' : R 4 q (i + 4) = true ∨ R 4 q (i - 4) = true := by
      revert h
      cases R 4 q (i + 4) <;> cases R 4 q (i - 4) <;> simp
    rcases h' with h' | h'
    · have := ih _ h'
      omega
    · have := ih _ h'
      omega

lemma A_cases (q : ℕ) (u v : ℤ) : A q u v = false ∨ (A q u v = true ∧ u % 4 = 0 ∧ v % 4 = 0 ∧
    (u + v) % 8 = (4 * (q : ℤ)) % 8 ∧ u.natAbs + v.natAbs ≤ 4 * q) := by
  cases h : A q u v
  · left
    rfl
  · right
    simp only [A, Bool.and_eq_true] at h
    have h1 := R4_supp q _ h.1
    have h2 := R4_supp q _ h.2
    refine ⟨rfl, ?_⟩
    omega

lemma A_sup (q : ℕ) : Sup ((4 * (q : ℤ)) % 8) (A q) := by
  intro u v h
  rcases A_cases q u v with e | ⟨_, f⟩
  · rw [e] at h
    exact absurd h (by decide)
  · exact ⟨f.1, f.2.1, f.2.2.1⟩

lemma A_rad (q : ℕ) (u v : ℤ) (h : 4 * q < u.natAbs + v.natAbs) : A q u v = false := by
  rcases A_cases q u v with e | ⟨_, f⟩
  · exact e
  · exfalso
    omega

lemma A_succ (q : ℕ) (x y : ℤ) : A (q + 1) x y = N4 (A q) x y := by
  simp only [A, R, N4]
  rw [show x + 4 + y = x + y + 4 by ring, show x + 4 - y = x - y + 4 by ring,
    show x - 4 + y = x + y - 4 by ring, show x - 4 - y = x - y - 4 by ring,
    show x + (y + 4) = x + y + 4 by ring, show x - (y + 4) = x - y - 4 by ring,
    show x + (y - 4) = x + y - 4 by ring, show x - (y - 4) = x - y + 4 by ring]
  cases R 4 q (x + y + 4) <;> cases R 4 q (x + y - 4) <;> cases R 4 q (x - y + 4) <;>
    cases R 4 q (x - y - 4) <;> rfl

lemma cell_one (x y : ℤ) : cell 793 1 x y = !decide (x.natAbs + y.natAbs ≤ 1) := by
  by_cases hb : x.natAbs ≤ 2 ∧ y.natAbs ≤ 2
  · have h1 : -2 ≤ x := by omega
    have h2 : x ≤ 2 := by omega
    have h3 : -2 ≤ y := by omega
    have h4 : y ≤ 2 := by omega
    clear hb
    interval_cases x <;> interval_cases y <;> decide +kernel
  · have a0 : ¬(x = 0 ∧ y = 0) := by omega
    have a1 : ¬(x + 1 = 0 ∧ y = 0) := by omega
    have a2 : ¬(x - 1 = 0 ∧ y = 0) := by omega
    have a3 : ¬(x = 0 ∧ y + 1 = 0) := by omega
    have a4 : ¬(x = 0 ∧ y - 1 = 0) := by omega
    have a5 : ¬(x.natAbs + y.natAbs ≤ 1) := by omega
    show rule (decide (x = 0 ∧ y = 0)) (decide (x + 1 = 0 ∧ y = 0)) (decide (x - 1 = 0 ∧ y = 0))
      (decide (x = 0 ∧ y + 1 = 0)) (decide (x = 0 ∧ y - 1 = 0)) = _
    rw [decide_eq_false a0, decide_eq_false a1, decide_eq_false a2, decide_eq_false a3,
      decide_eq_false a4, decide_eq_false a5]
    rfl

lemma inv_base : Inv 1 (A 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    rw [cell_one, decide_eq_true hxy]
    rcases (by omega : x.natAbs + y.natAbs = 0 ∨ x.natAbs + y.natAbs = 1) with h | h
    · have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx
      subst hy
      decide
    · have hA : A 0 x y = false := by
        simp only [A, R]
        rw [decide_eq_false (by omega : ¬(x + y = 0))]
        rfl
      have hpar : ¬((((1 : ℕ) : ℤ) + x + y) % 2 = 1) := by omega
      rw [hA, decide_eq_false hpar]
      rfl
  · intro x y hxy
    rw [cell_one, decide_eq_false (by omega)]
    rfl
  · intro x y hxy
    simp only [A, R]
    by_cases h : x + y = 0
    · rw [decide_eq_false (by omega : ¬(x - y = 0))]
      simp
    · rw [decide_eq_false h]
      rfl

lemma inv_chain (q : ℕ) (ih : Inv (4 * q + 1) (A q)) :
    Inv (4 * q + 1 + 1 + 1) (L2 (A q)) ∧ Inv (4 * q + 1 + 1 + 1 + 1 + 1) (N4 (A q)) := by
  have hS := A_sup q
  have hev : ∀ u v : ℤ, A q u v = true → (u + v) % 2 = 0 := by
    intro u v h
    have := hS u v h
    omega
  have hev2 : ∀ u v : ℤ, L2 (A q) u v = true → (u + v) % 2 = 0 := by
    intro u v h
    by_contra hne
    have e : ∀ u' v' : ℤ, (u' + v') % 2 ≠ 0 → A q u' v' = false := by
      intro u' v' h'
      cases hA : A q u' v'
      · rfl
      · exact absurd (hev u' v' hA) h'
    simp only [L2] at h
    rw [e u v (by omega), e (u + 2) v (by omega), e (u - 2) v (by omega), e u (v + 2) (by omega),
      e u (v - 2) (by omega)] at h
    exact absurd h (by decide)
  have r0 : ∀ u v : ℤ, 4 * q + 1 ≤ u.natAbs + v.natAbs → A q u v = false :=
    fun u v h => A_rad q u v (by omega)
  have i1 : Inv (4 * q + 1 + 1) (L1 (A q)) := Inv_step (4 * q + 1) _ _ ih
    (fun x y p hp => step_even (A q) hev x y p (hp.trans (by omega)))
    (fun x y h => L1_supp (A q) (4 * q + 1) r0 x y (by omega))
  have i2 : Inv (4 * q + 1 + 1 + 1) (L2 (A q)) := Inv_step (4 * q + 1 + 1) _ _ i1
    (fun x y p hp => step12 _ (A q) hS x y p (hp.trans (by omega)))
    (fun x y h => L2_supp (A q) (4 * q + 1) r0 x y (by omega))
  have i3 : Inv (4 * q + 1 + 1 + 1 + 1) (L1 (L2 (A q))) := Inv_step (4 * q + 1 + 1 + 1) _ _ i2
    (fun x y p hp => step_even (L2 (A q)) hev2 x y p (hp.trans (by omega)))
    (fun x y h => L1_supp (L2 (A q)) (4 * q + 1 + 2) (L2_supp (A q) (4 * q + 1) r0) x y (by omega))
  have i4 : Inv (4 * q + 1 + 1 + 1 + 1 + 1) (N4 (A q)) := Inv_step (4 * q + 1 + 1 + 1 + 1) _ _ i3
    (fun x y p hp => step_wrap _ (A q) hS x y p (hp.trans (by omega)))
    (fun x y h => by
      rw [← A_succ]
      exact A_rad (q + 1) x y (by omega))
  exact ⟨i2, i4⟩

lemma main_inv (q : ℕ) : Inv (4 * q + 1) (A q) := by
  induction q with
  | zero => exact inv_base
  | succ q ih =>
    have h := (inv_chain q ih).2
    have e : A (q + 1) = N4 (A q) := by
      funext x y
      exact A_succ q x y
    have e5 : 4 * (q + 1) + 1 = 4 * q + 1 + 1 + 1 + 1 + 1 := by omega
    rw [e, e5]
    exact h

lemma inv_two (q : ℕ) : Inv (4 * q + 3) (L2 (A q)) := (inv_chain q (main_inv q)).1

lemma xor_dec (Q1 PA Q2 PB PC : Prop) [Decidable Q1] [Decidable PA] [Decidable Q2] [Decidable PB]
    [Decidable PC]
    (h : PC ↔ ((Q1 ∧ PA) ∧ ¬(Q2 ∧ PB)) ∨ (¬(Q1 ∧ PA) ∧ (Q2 ∧ PB))) :
    ((decide Q1 && decide PA) ^^ (decide Q2 && decide PB)) = decide PC := by
  by_cases h1 : Q1 <;> by_cases h2 : PA <;> by_cases h3 : Q2 <;> by_cases h4 : PB <;>
    by_cases h5 : PC <;> simp_all

lemma R1_double (q : ℕ) : ∀ i : ℤ, R 1 (2 * q) i = R 2 q i := by
  induction q with
  | zero =>
    intro i
    rfl
  | succ q ih =>
    intro i
    show R 1 (2 * q + 1 + 1) i = R 2 (q + 1) i
    simp only [R]
    rw [show i + 1 - 1 = i by ring, show i - 1 + 1 = i by ring, show i + 1 + 1 = i + 2 by ring,
      show i - 1 - 1 = i - 2 by ring]
    simp only [ih]
    cases R 2 q (i + 2) <;> cases R 2 q i <;> cases R 2 q (i - 2) <;> rfl

lemma R2_scale (q : ℕ) : ∀ j : ℤ, R 2 q j = (decide (j % 2 = 0) && R 1 q (j / 2)) := by
  induction q with
  | zero =>
    intro j
    simp only [R]
    by_cases h : j = 0
    · subst h
      rfl
    · rw [decide_eq_false h]
      by_cases h2 : j % 2 = 0
      · rw [decide_eq_true h2, decide_eq_false (by omega : ¬(j / 2 = 0))]
        rfl
      · rw [decide_eq_false h2]
        rfl
  | succ q ih =>
    intro j
    simp only [R]
    rw [ih, ih, show (j + 2) / 2 = j / 2 + 1 by omega, show (j - 2) / 2 = j / 2 - 1 by omega]
    by_cases h2 : j % 2 = 0
    · rw [decide_eq_true h2, decide_eq_true (by omega : (j + 2) % 2 = 0),
        decide_eq_true (by omega : (j - 2) % 2 = 0)]
      simp
    · rw [decide_eq_false h2, decide_eq_false (by omega : ¬((j + 2) % 2 = 0)),
        decide_eq_false (by omega : ¬((j - 2) % 2 = 0))]
      simp

lemma R4_scale (q : ℕ) : ∀ j : ℤ, R 4 q j = (decide (j % 4 = 0) && R 1 q (j / 4)) := by
  induction q with
  | zero =>
    intro j
    simp only [R]
    by_cases h : j = 0
    · subst h
      rfl
    · rw [decide_eq_false h]
      by_cases h2 : j % 4 = 0
      · rw [decide_eq_true h2, decide_eq_false (by omega : ¬(j / 4 = 0))]
        rfl
      · rw [decide_eq_false h2]
        rfl
  | succ q ih =>
    intro j
    simp only [R]
    rw [ih, ih, show (j + 4) / 4 = j / 4 + 1 by omega, show (j - 4) / 4 = j / 4 - 1 by omega]
    by_cases h2 : j % 4 = 0
    · rw [decide_eq_true h2, decide_eq_true (by omega : (j + 4) % 4 = 0),
        decide_eq_true (by omega : (j - 4) % 4 = 0)]
      simp
    · rw [decide_eq_false h2, decide_eq_false (by omega : ¬((j + 4) % 4 = 0)),
        decide_eq_false (by omega : ¬((j - 4) % 4 = 0))]
      simp

lemma R1_pow (m : ℕ) : ∀ i : ℤ, R 1 (2 ^ m - 1) i =
    decide (i.natAbs ≤ 2 ^ m - 1 ∧ (i + ((2 ^ m - 1 : ℕ) : ℤ)) % 2 = 0) := by
  induction m with
  | zero =>
    intro i
    simp only [pow_zero, Nat.sub_self, R]
    by_cases h : i = 0
    · subst h
      decide
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  | succ m ih =>
    intro i
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ m - 1 = k := ⟨_, rfl⟩
    have e : 2 ^ (m + 1) - 1 = 2 * k + 1 := by
      rw [pow_succ]
      omega
    rw [hk] at ih
    rw [e]
    simp only [R]
    rw [R1_double, R1_double, R2_scale, R2_scale, ih, ih]
    apply xor_dec
    omega

lemma R4_pow (m : ℕ) (i : ℤ) : R 4 (2 ^ m - 1) i = true ↔
    i % 4 = 0 ∧ (i / 4).natAbs ≤ 2 ^ m - 1 ∧ (i / 4 + ((2 ^ m - 1 : ℕ) : ℤ)) % 2 = 0 := by
  rw [R4_scale, R1_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

lemma onCount_box (T : ℕ) : onCount 793 T =
    ∑ r ∈ Finset.Icc (-(T : ℤ)) (T : ℤ) ×ˢ Finset.Icc (-(T : ℤ)) (T : ℤ),
      (if cell 793 T r.1 r.2 then 1 else 0) := by
  unfold onCount
  rw [← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => ((p.1 : ℤ) - (T : ℤ), (p.2 : ℤ) - (T : ℤ)))
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 _ p2 _ heq
    simp only [Prod.mk.injEq] at heq
    ext <;> omega
  · intro r hr
    simp only [Finset.mem_product, Finset.mem_Icc] at hr
    refine ⟨((r.1 + (T : ℤ)).toNat, (r.2 + (T : ℤ)).toNat), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · ext <;> simp <;> omega
  · intro p _
    rfl

lemma cnt_odd (T : ℕ) (hT : T % 2 = 1) :
    ∑ r ∈ Finset.Icc (-(T : ℤ)) (T : ℤ) ×ˢ Finset.Icc (-(T : ℤ)) (T : ℤ),
      (if r.1.natAbs + r.2.natAbs ≤ T ∧ (r.1 + r.2) % 2 = 1 then 1 else 0) = (T + 1) ^ 2 := by
  rw [← Finset.card_filter]
  have e2 : (T + 1) ^ 2 = (Finset.Icc (0 : ℤ) (T : ℤ) ×ˢ Finset.Icc (0 : ℤ) (T : ℤ)).card := by
    rw [Finset.card_product, Int.card_Icc, sq]
    congr 1
  rw [e2]
  refine Finset.card_nbij' (fun p => ((p.1 + p.2 + (T : ℤ)) / 2, (p.1 - p.2 + (T : ℤ)) / 2))
    (fun r => (r.1 + r.2 - (T : ℤ), r.1 - r.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hr ⊢
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hr
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma cnt_shift (q T : ℕ)
    (hR : ∀ i : ℤ, R 4 q i = true ↔ i % 4 = 0 ∧ (i / 4).natAbs ≤ q ∧ (i / 4 + (q : ℤ)) % 2 = 0)
    (hT : 4 * q + 2 ≤ T) (s1 s2 : ℤ) (hs : s1.natAbs + s2.natAbs ≤ 2) (F : ℤ × ℤ → Bool)
    (hF : ∀ p : ℤ × ℤ, F p = A q (p.1 + s1) (p.2 + s2)) :
    ∑ r ∈ Finset.Icc (-(T : ℤ)) (T : ℤ) ×ˢ Finset.Icc (-(T : ℤ)) (T : ℤ), (F r).toNat =
      (q + 1) ^ 2 := by
  have e : ∀ r : ℤ × ℤ, (F r).toNat = if A q (r.1 + s1) (r.2 + s2) = true then 1 else 0 := by
    intro r
    rw [hF]
    cases A q (r.1 + s1) (r.2 + s2) <;> rfl
  rw [Finset.sum_congr rfl (fun r _ => e r), ← Finset.card_filter]
  have e2 : (q + 1) ^ 2 = (Finset.Icc (0 : ℤ) (q : ℤ) ×ˢ Finset.Icc (0 : ℤ) (q : ℤ)).card := by
    rw [Finset.card_product, Int.card_Icc, sq]
    congr 1
  rw [e2]
  refine Finset.card_nbij'
    (fun p => (((p.1 + s1 + (p.2 + s2)) / 4 + (q : ℤ)) / 2,
      ((p.1 + s1 - (p.2 + s2)) / 4 + (q : ℤ)) / 2))
    (fun r => (4 * (r.1 + r.2 - (q : ℤ)) - s1, 4 * (r.1 - r.2) - s2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, Bool.and_eq_true, hR]
      at hp ⊢
    omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, Bool.and_eq_true, hR]
      at hr ⊢
    omega
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, A, Bool.and_eq_true, hR]
      at hp
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  · intro r hr
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hr
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma cell_count (q : ℕ) (x y : ℤ) :
    (if cell 793 (4 * q + 3) x y then 1 else 0) +
      (if x.natAbs + y.natAbs ≤ 4 * q + 3 ∧ (x + y) % 2 = 1 then 1 else 0) +
      (A q x y).toNat + (A q (x + 2) y).toNat + (A q (x - 2) y).toNat +
      (A q x (y + 2)).toNat + (A q x (y - 2)).toNat = 1 := by
  obtain ⟨h1, h2, _⟩ := inv_two q
  have hc : (cell 793 (4 * q + 3) x y = true ∧ ¬(x.natAbs + y.natAbs ≤ 4 * q + 3)) ∨
      (cell 793 (4 * q + 3) x y = (L2 (A q) x y ^^ false) ∧ x.natAbs + y.natAbs ≤ 4 * q + 3 ∧
        (x + y) % 2 = 1) ∨
      (cell 793 (4 * q + 3) x y = (L2 (A q) x y ^^ true) ∧ x.natAbs + y.natAbs ≤ 4 * q + 3 ∧
        (x + y) % 2 = 0) := by
    by_cases hd : x.natAbs + y.natAbs ≤ 4 * q + 3
    · right
      by_cases hpar : (x + y) % 2 = 1
      · left
        refine ⟨?_, hd, hpar⟩
        rw [h1 x y hd, decide_eq_false (by omega)]
      · right
        refine ⟨?_, hd, by omega⟩
        rw [h1 x y hd, decide_eq_true (by omega)]
    · left
      exact ⟨h2 x y (by omega), hd⟩
  rcases hc with ⟨ec, g⟩ | ⟨ec, g1, g2⟩ | ⟨ec, g1, g2⟩
  · rw [ec, if_neg (show ¬(x.natAbs + y.natAbs ≤ 4 * q + 3 ∧ (x + y) % 2 = 1) by omega)]
    rcases A_cases q x y with e0 | ⟨e0, f0⟩ <;> rcases A_cases q (x + 2) y with e1 | ⟨e1, f1⟩ <;>
      rcases A_cases q (x - 2) y with e2 | ⟨e2, f2⟩ <;>
      rcases A_cases q x (y + 2) with e3 | ⟨e3, f3⟩ <;>
      rcases A_cases q x (y - 2) with e4 | ⟨e4, f4⟩ <;>
      simp only [e0, e1, e2, e3, e4] <;> first | rfl | (exfalso; omega)
  · rw [ec, if_pos (show x.natAbs + y.natAbs ≤ 4 * q + 3 ∧ (x + y) % 2 = 1 from ⟨g1, g2⟩)]
    simp only [L2]
    rcases A_cases q x y with e0 | ⟨e0, f0⟩ <;> rcases A_cases q (x + 2) y with e1 | ⟨e1, f1⟩ <;>
      rcases A_cases q (x - 2) y with e2 | ⟨e2, f2⟩ <;>
      rcases A_cases q x (y + 2) with e3 | ⟨e3, f3⟩ <;>
      rcases A_cases q x (y - 2) with e4 | ⟨e4, f4⟩ <;>
      simp only [e0, e1, e2, e3, e4] <;> first | rfl | (exfalso; omega)
  · rw [ec, if_neg (show ¬(x.natAbs + y.natAbs ≤ 4 * q + 3 ∧ (x + y) % 2 = 1) by omega)]
    simp only [L2]
    rcases A_cases q x y with e0 | ⟨e0, f0⟩ <;> rcases A_cases q (x + 2) y with e1 | ⟨e1, f1⟩ <;>
      rcases A_cases q (x - 2) y with e2 | ⟨e2, f2⟩ <;>
      rcases A_cases q x (y + 2) with e3 | ⟨e3, f3⟩ <;>
      rcases A_cases q x (y - 2) with e4 | ⟨e4, f4⟩ <;>
      simp only [e0, e1, e2, e3, e4] <;> first | rfl | (exfalso; omega)

lemma count_main (q : ℕ)
    (hR : ∀ i : ℤ, R 4 q i = true ↔ i % 4 = 0 ∧ (i / 4).natAbs ≤ q ∧ (i / 4 + (q : ℤ)) % 2 = 0) :
    onCount 793 (4 * q + 3) + 21 * (q + 1) ^ 2 = (2 * (4 * q + 3) + 1) ^ 2 := by
  have hsum : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      ((if cell 793 (4 * q + 3) r.1 r.2 then 1 else 0) +
        (if r.1.natAbs + r.2.natAbs ≤ 4 * q + 3 ∧ (r.1 + r.2) % 2 = 1 then 1 else 0) +
        (A q r.1 r.2).toNat + (A q (r.1 + 2) r.2).toNat + (A q (r.1 - 2) r.2).toNat +
        (A q r.1 (r.2 + 2)).toNat + (A q r.1 (r.2 - 2)).toNat) =
      ∑ _r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
        Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ), 1 :=
    Finset.sum_congr rfl (fun r _ => cell_count q r.1 r.2)
  have c0 : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      (A q r.1 r.2).toNat = (q + 1) ^ 2 := cnt_shift q (4 * q + 3) hR (by omega) 0 0 (by decide) (fun r => A q r.1 r.2)
    (fun p => by simp)
  have c1 : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      (A q (r.1 + 2) r.2).toNat = (q + 1) ^ 2 := cnt_shift q (4 * q + 3) hR (by omega) 2 0 (by decide) (fun r => A q (r.1 + 2) r.2)
    (fun p => by simp)
  have c2 : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      (A q (r.1 - 2) r.2).toNat = (q + 1) ^ 2 := cnt_shift q (4 * q + 3) hR (by omega) (-2) 0 (by decide) (fun r => A q (r.1 - 2) r.2)
    (fun p => by simp [sub_eq_add_neg])
  have c3 : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      (A q r.1 (r.2 + 2)).toNat = (q + 1) ^ 2 := cnt_shift q (4 * q + 3) hR (by omega) 0 2 (by decide) (fun r => A q r.1 (r.2 + 2))
    (fun p => by simp)
  have c4 : ∑ r ∈ Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ) ×ˢ
      Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ),
      (A q r.1 (r.2 - 2)).toNat = (q + 1) ^ 2 := cnt_shift q (4 * q + 3) hR (by omega) 0 (-2) (by decide) (fun r => A q r.1 (r.2 - 2))
    (fun p => by simp [sub_eq_add_neg])
  have co := cnt_odd (4 * q + 3) (by omega)
  have hcard : (Finset.Icc (-((4 * q + 3 : ℕ) : ℤ)) ((4 * q + 3 : ℕ) : ℤ)).card =
      2 * (4 * q + 3) + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [Finset.sum_add_distrib] at hsum
  rw [← onCount_box, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, hcard] at hsum
  rw [co, c0, c1, c2, c3, c4] at hsum
  have e1 : (4 * q + 3 + 1) ^ 2 = 16 * (q + 1) ^ 2 := by ring
  rw [e1] at hsum
  rw [sq (2 * (4 * q + 3) + 1)]
  omega

lemma a_closed (m : ℕ) :
    (a (m + 2) : ℚ) = 43 * (4 : ℚ) ^ m - 4 * (2 : ℚ) ^ (m + 2) + 1 := by
  have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q + 1 = 2 ^ m := ⟨2 ^ m - 1, by omega⟩
  have hq' : q = 2 ^ m - 1 := by omega
  have hR : ∀ i : ℤ, R 4 q i = true ↔
      i % 4 = 0 ∧ (i / 4).natAbs ≤ q ∧ (i / 4 + (q : ℤ)) % 2 = 0 := by
    intro i
    rw [hq']
    exact R4_pow m i
  have h1 := count_main q hR
  have ht : 2 ^ (m + 2) - 1 = 4 * q + 3 := by
    rw [pow_succ, pow_succ]
    omega
  unfold a
  rw [ht]
  generalize onCount 793 (4 * q + 3) = N at h1 ⊢
  have h2 : ((N + 21 * (q + 1) ^ 2 : ℕ) : ℚ) = (((2 * (4 * q + 3) + 1) ^ 2 : ℕ) : ℚ) := by
    rw [h1]
  have hq2 : (2 : ℚ) ^ m = (q : ℚ) + 1 := by exact_mod_cast hq.symm
  have p4 : (4 : ℚ) ^ m = ((2 : ℚ) ^ m) ^ 2 := by
    have e : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [e, ← pow_mul, mul_comm, pow_mul]
  have p2 : (2 : ℚ) ^ (m + 2) = 4 * (2 : ℚ) ^ m := by ring
  rw [p4, p2, hq2]
  push_cast at h2 ⊢
  linear_combination h2

lemma a_zero : a 0 = 1 := by unfold a onCount; decide

lemma a_one : a 1 = 4 := by unfold a onCount; decide

lemma a_rec (k : ℕ) :
    (a (k + 5) : ℚ) = 7 * a (k + 4) - 14 * a (k + 3) + 8 * a (k + 2) := by
  have h5 : (a (k + 5) : ℚ) = 43 * (4 : ℚ) ^ (k + 3) - 4 * (2 : ℚ) ^ (k + 5) + 1 :=
    a_closed (k + 3)
  have h4 : (a (k + 4) : ℚ) = 43 * (4 : ℚ) ^ (k + 2) - 4 * (2 : ℚ) ^ (k + 4) + 1 :=
    a_closed (k + 2)
  have h3 : (a (k + 3) : ℚ) = 43 * (4 : ℚ) ^ (k + 1) - 4 * (2 : ℚ) ^ (k + 3) + 1 :=
    a_closed (k + 1)
  have h2 : (a (k + 2) : ℚ) = 43 * (4 : ℚ) ^ k - 4 * (2 : ℚ) ^ (k + 2) + 1 :=
    a_closed k
  rw [h5, h4, h3, h2]
  ring

lemma gf_eq :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 3 * X + 14 * X ^ 2 - 7 * X ^ 3 - 2 * X ^ 4 := by
  set P : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hfac : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : PowerSeries ℚ) =
      1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3 := by ring
  rw [hfac]
  have hexp : P * (1 - 7 * X + 14 * X ^ 2 - 8 * X ^ 3) =
      P - C (7 : ℚ) * (P * X ^ 1) + C (14 : ℚ) * (P * X ^ 2) - C (8 : ℚ) * (P * X ^ 3) := by
    have h7 : C (7 : ℚ) = (7 : PowerSeries ℚ) := map_ofNat C 7
    have h14 : C (14 : ℚ) = (14 : PowerSeries ℚ) := map_ofNat C 14
    have h8 : C (8 : ℚ) = (8 : PowerSeries ℚ) := map_ofNat C 8
    rw [h7, h14, h8]; ring
  rw [hexp]
  have hrhs : (1 - 3 * X + 14 * X ^ 2 - 7 * X ^ 3 - 2 * X ^ 4 : PowerSeries ℚ) =
      1 - C (3 : ℚ) * X ^ 1 + C (14 : ℚ) * X ^ 2 - C (7 : ℚ) * X ^ 3 - C (2 : ℚ) * X ^ 4 := by
    have h3 : C (3 : ℚ) = (3 : PowerSeries ℚ) := map_ofNat C 3
    have h14 : C (14 : ℚ) = (14 : PowerSeries ℚ) := map_ofNat C 14
    have h7 : C (7 : ℚ) = (7 : PowerSeries ℚ) := map_ofNat C 7
    have h2 : C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat C 2
    rw [h3, h14, h7, h2, pow_one]
  rw [hrhs]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_one, PowerSeries.coeff_X_pow, PowerSeries.coeff_C, PowerSeries.coeff_mk, P]
  have ha0 : (a 0 : ℚ) = 1 := by rw [a_zero]; norm_num
  have ha1 : (a 1 : ℚ) = 4 := by rw [a_one]; norm_num
  have ha2 : (a 2 : ℚ) = 28 := by have h := a_closed 0; norm_num at h; exact h
  have ha3 : (a 3 : ℚ) = 141 := by have h := a_closed 1; norm_num at h; exact h
  have ha4 : (a 4 : ℚ) = 625 := by have h := a_closed 2; norm_num at h; exact h
  match n with
  | 0 => simp [ha0]
  | 1 => simp [ha1, ha0]; norm_num
  | 2 => simp [ha2, ha1, ha0]; norm_num
  | 3 => simp [ha3, ha2, ha1, ha0]; norm_num
  | 4 => simp [ha4, ha3, ha2, ha1]; norm_num
  | n + 5 =>
    have h := a_rec n
    have e1 : n + 5 - 1 = n + 4 := rfl
    have e2 : n + 5 - 2 = n + 3 := rfl
    have e3 : n + 5 - 3 = n + 2 := rfl
    simp [e1, e2, e3]
    linarith

end OMA.OeisA273565

theorem OMA.solution : type_of% @OMA.S_oeis_a273565.main := by
  refine ⟨?_, ?_, OMA.OeisA273565.gf_eq⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 2 = m by omega]
    exact OMA.OeisA273565.a_closed m
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 5 := ⟨n - 5, by omega⟩
    exact OMA.OeisA273565.a_rec k
