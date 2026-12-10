import OMAStatements.S_oeis_a101425
import Mathlib

def q0 {α : Type} (D : Finset α) (h : α → α → α → ℕ) : ℕ :=
  ∑ x ∈ D, ∑ y ∈ D, ∑ z ∈ D, h x y z

def q1 (V x y z : ℕ) : ℕ := if x ≤ y ∧ y ≤ z ∧ x * y * z = V then 1 else 0
def q2 (V x y z : ℕ) : ℕ := if x * y * z = V then 1 else 0
def q3 (V x y z : ℕ) : ℕ := if x = y ∧ x * y * z = V then 1 else 0
def q4 (V x y z : ℕ) : ℕ := if x = y ∧ y = z ∧ x * y * z = V then 1 else 0

theorem q5 {α : Type} (D : Finset α) (h : α → α → α → ℕ) :
    q0 D (fun x y z => h y x z) = q0 D h := by
  unfold q0
  exact Finset.sum_comm

theorem q6 {α : Type} (D : Finset α) (h : α → α → α → ℕ) :
    q0 D (fun x y z => h x z y) = q0 D h := by
  unfold q0
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)

theorem q7 {α : Type} (D : Finset α) (h1 h2 : α → α → α → ℕ)
    (H : ∀ x y z, h1 x y z = h2 x y z) : q0 D h1 = q0 D h2 := by
  have e : h1 = h2 := by
    funext x y z
    exact H x y z
  rw [e]

theorem q8 (c : Prop) [Decidable c] :
    (c ∧ (if c then 1 else 0 : ℕ) = 1) ∨ (¬ c ∧ (if c then 1 else 0 : ℕ) = 0) := by
  by_cases h : c <;> simp [h]

theorem q9 (V x y z : ℕ) :
    q1 V x y z + q1 V y x z + q1 V x z y + q1 V z x y
      + q1 V y z x + q1 V z y x
    = q2 V x y z + q3 V x y z + q3 V x z y + q3 V y z x
      + 2 * q4 V x y z := by
  unfold q1 q2 q3 q4
  have e1 : y * x * z = x * y * z := by ring
  have e2 : x * z * y = x * y * z := by ring
  have e3 : z * x * y = x * y * z := by ring
  have e4 : y * z * x = x * y * z := by ring
  have e5 : z * y * x = x * y * z := by ring
  rw [e1, e2, e3, e4, e5]
  by_cases hV : x * y * z = V
  · simp only [hV, and_true, if_true]
    have a1 := q8 (x ≤ y ∧ y ≤ z)
    have a2 := q8 (y ≤ x ∧ x ≤ z)
    have a3 := q8 (x ≤ z ∧ z ≤ y)
    have a4 := q8 (z ≤ x ∧ x ≤ y)
    have a5 := q8 (y ≤ z ∧ z ≤ x)
    have a6 := q8 (z ≤ y ∧ y ≤ x)
    have a7 := q8 (x = y)
    have a8 := q8 (x = z)
    have a9 := q8 (y = z)
    have a10 := q8 (x = y ∧ y = z)
    omega
  · simp [hV]

theorem qa (V : ℕ) (D : Finset ℕ) :
    6 * q0 D (q1 V)
    = q0 D (q2 V) + 3 * q0 D (q3 V)
      + 2 * q0 D (q4 V) := by
  have h1 : q0 D (fun x y z => q1 V y x z) = q0 D (q1 V) :=
    q5 D (q1 V)
  have h2 : q0 D (fun x y z => q1 V x z y) = q0 D (q1 V) :=
    q6 D (q1 V)
  have h3 : q0 D (fun x y z => q1 V z x y) = q0 D (q1 V) :=
    (q6 D (fun x y z => q1 V y x z)).trans h1
  have h4 : q0 D (fun x y z => q1 V y z x) = q0 D (q1 V) :=
    (q5 D (fun x y z => q1 V x z y)).trans h2
  have h5 : q0 D (fun x y z => q1 V z y x) = q0 D (q1 V) :=
    (q6 D (fun x y z => q1 V y z x)).trans h4
  have k1 : q0 D (fun x y z => q3 V x z y) = q0 D (q3 V) :=
    q6 D (q3 V)
  have k2 : q0 D (fun x y z => q3 V y z x) = q0 D (q3 V) :=
    (q5 D (fun x y z => q3 V x z y)).trans k1
  have hL : q0 D (fun x y z => q1 V x y z + q1 V y x z
        + q1 V x z y + q1 V z x y + q1 V y z x + q1 V z y x)
      = q0 D (q1 V) + q0 D (fun x y z => q1 V y x z)
        + q0 D (fun x y z => q1 V x z y)
        + q0 D (fun x y z => q1 V z x y)
        + q0 D (fun x y z => q1 V y z x)
        + q0 D (fun x y z => q1 V z y x) := by
    simp only [q0, Finset.sum_add_distrib]
  have hR : q0 D (fun x y z => q2 V x y z + q3 V x y z
        + q3 V x z y + q3 V y z x + 2 * q4 V x y z)
      = q0 D (q2 V) + q0 D (q3 V)
        + q0 D (fun x y z => q3 V x z y)
        + q0 D (fun x y z => q3 V y z x)
        + 2 * q0 D (q4 V) := by
    simp only [q0, Finset.sum_add_distrib, Finset.mul_sum]
  have hpt : q0 D (fun x y z => q1 V x y z + q1 V y x z
        + q1 V x z y + q1 V z x y + q1 V y z x + q1 V z y x)
      = q0 D (fun x y z => q2 V x y z + q3 V x y z
        + q3 V x z y + q3 V y z x + 2 * q4 V x y z) :=
    q7 D _ _ (q9 V)
  rw [hL, hR, h1, h2, h3, h4, h5, k1, k2] at hpt
  omega

theorem qb (V : ℕ) :
    OMA.S_oeis_a101425.cuboids V = q0 V.divisors (q1 V) := by
  simp only [OMA.S_oeis_a101425.cuboids, q0, q1, Finset.card_filter,
    Finset.sum_product]

theorem qc (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (n : ℕ) :
    (p ^ 5 * q ^ n).divisors
    = (Finset.range 6 ×ˢ Finset.range (n + 1)).image (fun a : ℕ × ℕ => p ^ a.1 * q ^ a.2) := by
  ext x
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨hx, -⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := dvd_mul.mp hx
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hz
    exact ⟨i, j, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨i, j, ⟨hi, hj⟩, rfl⟩
    exact ⟨Nat.mul_dvd_mul (pow_dvd_pow p (by omega)) (pow_dvd_pow q (by omega)),
      mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩

theorem qd (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a b c d : ℕ)
    (h : p ^ a * q ^ b = p ^ c * q ^ d) : a = c ∧ b = d := by
  have h1 := congrArg (fun m => m.factorization p) h
  have h2 := congrArg (fun m => m.factorization q) h
  simp [Nat.factorization_mul, hp.ne_zero, hq.ne_zero, hp.factorization_pow,
    hq.factorization_pow, hne, hne.symm] at h1 h2
  exact ⟨h1, h2⟩

theorem qe (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Function.Injective (fun a : ℕ × ℕ => p ^ a.1 * q ^ a.2) := by
  intro a b h
  obtain ⟨h1, h2⟩ := qd p q hp hq hne _ _ _ _ h
  exact Prod.ext h1 h2

theorem qf (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (a b : ℕ × ℕ) :
    p ^ a.1 * q ^ a.2 = p ^ b.1 * q ^ b.2 ↔ a.1 = b.1 ∧ a.2 = b.2 := by
  constructor
  · exact qd p q hp hq hne _ _ _ _
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem qg (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ)
    (a b c : ℕ × ℕ) :
    p ^ a.1 * q ^ a.2 * (p ^ b.1 * q ^ b.2) * (p ^ c.1 * q ^ c.2) = p ^ 5 * q ^ n
    ↔ a.1 + b.1 + c.1 = 5 ∧ a.2 + b.2 + c.2 = n := by
  constructor
  · intro h
    apply qd p q hp hq hne
    rw [← h]
    ring
  · rintro ⟨h1, h2⟩
    rw [← h1, ← h2]
    ring

theorem qh {α β : Type} [DecidableEq β] (φ : α → β) (hφ : Function.Injective φ)
    (R : Finset α) (h : β → β → β → ℕ) :
    q0 (R.image φ) h = q0 R (fun a b c => h (φ a) (φ b) (φ c)) := by
  unfold q0
  have hinj : ∀ x ∈ R, ∀ y ∈ R, φ x = φ y → x = y := fun x _ y _ hxy => hφ hxy
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_image hinj]

theorem qi (A B : Finset ℕ) (u v : ℕ → ℕ → ℕ → ℕ) :
    q0 (A ×ˢ B) (fun a b c => u a.1 b.1 c.1 * v a.2 b.2 c.2)
    = q0 A u * q0 B v := by
  simp only [q0, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]

theorem qj (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P ∧ Q then 1 else 0 : ℕ) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem qk (n s : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (if s + j = n then 1 else 0) = if s ≤ n then 1 else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (n - s)]
    · rw [if_pos (by omega)]
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · apply Finset.sum_eq_zero
    intro j _
    rw [if_neg (by omega)]

theorem ql (n : ℕ) :
    2 * ∑ k ∈ Finset.range (n + 1), (n + 1 - k) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ k ∈ Finset.range (m + 1), (m + 1 + 1 - k)
        = ∑ k ∈ Finset.range (m + 1), (m + 1 - k) + (m + 1) := by
      have h' : ∀ k ∈ Finset.range (m + 1), m + 1 + 1 - k = (m + 1 - k) + 1 := by
        intro k hk
        have := Finset.mem_range.mp hk
        omega
      rw [Finset.sum_congr rfl h', Finset.sum_add_distrib]
      simp
    rw [h]
    have e : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [e]
    nlinarith [ih]

theorem qm (n : ℕ) :
    2 * q0 (Finset.range (n + 1)) (fun j1 j2 j3 => if j1 + j2 + j3 = n then 1 else 0)
    = (n + 1) * (n + 2) := by
  have h1 : ∀ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1),
      ∑ j3 ∈ Finset.range (n + 1), (if j1 + j2 + j3 = n then 1 else 0) = n + 1 - j1 := by
    intro j1 _
    simp only [qk]
    rw [← Finset.card_filter]
    have hf : (Finset.range (n + 1)).filter (fun j => j1 + j ≤ n) = Finset.range (n + 1 - j1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  unfold q0
  rw [Finset.sum_congr rfl h1]
  exact ql n

theorem qn (n : ℕ) :
    q0 (Finset.range (n + 1))
      (fun j1 j2 j3 => if j1 = j2 ∧ j1 + j2 + j3 = n then 1 else 0) = n / 2 + 1 := by
  have h1 : ∀ j1 ∈ Finset.range (n + 1), ∑ j2 ∈ Finset.range (n + 1),
      ∑ j3 ∈ Finset.range (n + 1), (if j1 = j2 ∧ j1 + j2 + j3 = n then 1 else 0)
      = if 2 * j1 ≤ n then 1 else 0 := by
    intro j1 hj1
    rw [Finset.sum_eq_single j1]
    · simp only [true_and, qk]
      split_ifs <;> omega
    · intro j2 _ hne
      apply Finset.sum_eq_zero
      intro j3 _
      rw [if_neg]
      intro h
      exact hne h.1.symm
    · intro h
      exact absurd hj1 h
  unfold q0
  rw [Finset.sum_congr rfl h1, ← Finset.card_filter]
  have hf : (Finset.range (n + 1)).filter (fun j => 2 * j ≤ n) = Finset.range (n / 2 + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem qo (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    q0 (p ^ 5 * q ^ n).divisors (q2 (p ^ 5 * q ^ n))
    = q0 (Finset.range 6) (fun i1 i2 i3 => if i1 + i2 + i3 = 5 then 1 else 0)
      * q0 (Finset.range (n + 1))
        (fun j1 j2 j3 => if j1 + j2 + j3 = n then 1 else 0) := by
  rw [qc p q hp hq n, qh _ (qe p q hp hq hne), ← qi]
  refine q7 _ _ _ (fun a b c => ?_)
  unfold q2
  rw [← qj]
  exact if_congr (qg p q hp hq hne n a b c) rfl rfl

theorem qp (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    q0 (p ^ 5 * q ^ n).divisors (q3 (p ^ 5 * q ^ n))
    = q0 (Finset.range 6)
        (fun i1 i2 i3 => if i1 = i2 ∧ i1 + i2 + i3 = 5 then 1 else 0)
      * q0 (Finset.range (n + 1))
        (fun j1 j2 j3 => if j1 = j2 ∧ j1 + j2 + j3 = n then 1 else 0) := by
  rw [qc p q hp hq n, qh _ (qe p q hp hq hne), ← qi]
  refine q7 _ _ _ (fun a b c => ?_)
  unfold q3
  rw [← qj]
  refine if_congr ?_ rfl rfl
  rw [qg p q hp hq hne n a b c, qf p q hp hq hne a b]
  tauto

theorem qq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    q0 (p ^ 5 * q ^ n).divisors (q4 (p ^ 5 * q ^ n))
    = q0 (Finset.range 6)
        (fun i1 i2 i3 => if i1 = i2 ∧ i2 = i3 ∧ i1 + i2 + i3 = 5 then 1 else 0)
      * q0 (Finset.range (n + 1))
        (fun j1 j2 j3 => if j1 = j2 ∧ j2 = j3 ∧ j1 + j2 + j3 = n then 1 else 0) := by
  rw [qc p q hp hq n, qh _ (qe p q hp hq hne), ← qi]
  refine q7 _ _ _ (fun a b c => ?_)
  unfold q4
  rw [← qj]
  refine if_congr ?_ rfl rfl
  rw [qg p q hp hq hne n a b c, qf p q hp hq hne a b,
    qf p q hp hq hne b c]
  tauto

theorem OMA.solution : type_of% @OMA.S_oeis_a101425.main := by
  intro p q hp hq hne n
  have hc := qb (p ^ 5 * q ^ n)
  have ho := qa (p ^ 5 * q ^ n) (p ^ 5 * q ^ n).divisors
  have hT := qo p q hp hq hne n
  have hE := qp p q hp hq hne n
  have hF := qq p q hp hq hne n
  have hJT := qm n
  have hJE := qn n
  have c1 : q0 (Finset.range 6)
      (fun i1 i2 i3 => if i1 + i2 + i3 = 5 then 1 else 0) = 21 := by decide
  have c2 : q0 (Finset.range 6)
      (fun i1 i2 i3 => if i1 = i2 ∧ i1 + i2 + i3 = 5 then 1 else 0) = 3 := by decide
  have c3 : q0 (Finset.range 6)
      (fun i1 i2 i3 => if i1 = i2 ∧ i2 = i3 ∧ i1 + i2 + i3 = 5 then 1 else 0) = 0 := by decide
  rw [c1] at hT
  rw [c2, hJE] at hE
  rw [c3, zero_mul] at hF
  rw [hT, hE, hF] at ho
  rw [hc]
  generalize q0 (p ^ 5 * q ^ n).divisors (q1 (p ^ 5 * q ^ n)) = c at ho ⊢
  generalize q0 (Finset.range (n + 1))
    (fun j1 j2 j3 => if j1 + j2 + j3 = n then 1 else 0) = J at ho hJT
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · have hd : n / 2 = k := by omega
    have hpow : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow ⟨k, by omega⟩
    rw [hd] at ho
    rw [hpow]
    have h8 : 8 * c = 40 + 48 * n + 14 * n ^ 2 := by nlinarith [ho, hJT, hk]
    have h8z := congrArg (Nat.cast : ℕ → ℤ) h8
    push_cast at h8z
    linarith
  · have hd : n / 2 = k := by omega
    have hpow : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow ⟨k, hk⟩
    rw [hd] at ho
    rw [hpow]
    have h8 : 8 * c = 34 + 48 * n + 14 * n ^ 2 := by nlinarith [ho, hJT, hk]
    have h8z := congrArg (Nat.cast : ℕ → ℤ) h8
    push_cast at h8z
    linarith
