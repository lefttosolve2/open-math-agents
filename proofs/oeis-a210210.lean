import OMAStatements.S_oeis_a210210

/-!
A210210 (Zhi-Wei Sun): the conjecture "a(n) > 0 for all n > 1" is false. n = 596117 is the least counterexample.
For every k ≤ 596117 with p = prime(k), the two prime counts pi(p+2n) - pi(p+n) and pi(p+n) - pi(p) differ.

Certificate: an in-kernel segmented sieve with divisors 2, 3 and 6k±1 ≤ 3181. On top of it, a walk of
D(x) = 2 pi(x+n) - pi(x) - pi(x+2n) over every x ≤ prime(596117) = 8898301, in 34 windows of 2^18 positions.
The starting values pi(n+1) = 48812 and pi(2n+1) = 92387 come from 6 counting windows.
Each window is one `decide +kernel` theorem. The soundness lemmas connect the fast scan to `Nat.primeCounting`.
-/

namespace A210210Cert

/-- `rep d m` has bits exactly at the positions `d * j`, `j < m` (for `1 ≤ d`). -/
def rep (d m : ℕ) : ℕ := (2 ^ (d * m) - 1) / (2 ^ d - 1)

theorem rep_zero (d : ℕ) : rep d 0 = 0 := by simp [rep]

theorem rep_succ (d m : ℕ) (hd : 1 ≤ d) : rep d (m + 1) = 2 ^ d * rep d m + 1 := by
  unfold rep
  have h2d : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  obtain ⟨c, hc⟩ : (2 ^ d - 1) ∣ (2 ^ (d * m) - 1) :=
    Nat.pow_sub_one_dvd_pow_sub_one 2 (Dvd.intro m rfl)
  have hpos : 1 ≤ 2 ^ (d * m) := Nat.one_le_two_pow
  have e2 : 2 ^ (d * m) = (2 ^ d - 1) * c + 1 := by omega
  have e : 2 ^ (d * (m + 1)) = 2 ^ d * 2 ^ (d * m) := by
    rw [mul_add, mul_one, pow_add, mul_comm]
  have h1 : 2 ^ (d * (m + 1)) - 1 = (2 ^ d - 1) * (2 ^ d * c + 1) := by
    rw [e, e2]
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ d = p + 1 := ⟨2 ^ d - 1, by omega⟩
    rw [hp, Nat.add_sub_cancel]
    have : (p + 1) * (p * c + 1) = p * ((p + 1) * c + 1) + 1 := by ring
    omega
  rw [h1, hc, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]

theorem testBit_rep (d m t : ℕ) (hd : 1 ≤ d) :
    (rep d m).testBit t = true ↔ d ∣ t ∧ t < d * m := by
  induction m generalizing t with
  | zero => simp [rep_zero]
  | succ m ih =>
    have hlt : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [rep_succ d m hd, Nat.testBit_two_pow_mul_add _ hlt]
    split_ifs with h
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact ⟨dvd_zero d, Nat.mul_pos (by omega) (by omega)⟩
      · rintro ⟨hdt, -⟩
        exact Nat.eq_zero_of_dvd_of_lt hdt h
    · rw [ih]
      replace h := Nat.le_of_not_lt h
      have hsub : t - d + d = t := Nat.sub_add_cancel h
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [← hsub]; exact Nat.dvd_add_self_right.mpr h1
        · rw [mul_add, mul_one]; generalize d * m = P at *; omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rw [← hsub] at h1; exact Nat.dvd_add_self_right.mp h1
        · rw [mul_add, mul_one] at h2; generalize d * m = P at *; omega

theorem dvd_add_iff_mod (a t d : ℕ) (hd : 0 < d) : d ∣ a + t ↔ t % d = (d - a % d) % d := by
  have hx : a % d < d := Nat.mod_lt _ hd
  have hy : t % d < d := Nat.mod_lt _ hd
  have key : d ∣ a + t ↔ d ∣ a % d + t % d := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  rw [key]
  constructor
  · rintro ⟨c, hc⟩
    have hc2 : c < 2 := by
      by_contra h
      have h' : 2 ≤ c := Nat.le_of_not_lt h
      have : d * 2 ≤ d * c := Nat.mul_le_mul_left d h'
      omega
    interval_cases c
    · have h0 : a % d = 0 := by omega
      have h1 : t % d = 0 := by omega
      rw [h0, h1, Nat.sub_zero, Nat.mod_self]
    · have h3 : t % d = d - a % d := by omega
      by_cases h0 : a % d = 0
      · omega
      · rw [h3, Nat.mod_eq_of_lt (show d - a % d < d by omega)]
  · intro h
    by_cases h0 : a % d = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self] at h
      rw [h0, h]; exact dvd_zero d
    · rw [Nat.mod_eq_of_lt (by omega : d - a % d < d)] at h
      rw [h]; exact ⟨1, by omega⟩

/-- Inside the window `[a, a + S)`: bit `t` is set iff `d ∣ a + t` and `2 * d ≤ a + t`. -/
def winD (a S d : ℕ) : ℕ :=
  ((rep d ((S - 1 - (d - a % d) % d) / d + 1) <<< ((d - a % d) % d)) >>> (2 * d - a)) <<< (2 * d - a)

theorem testBit_winD (a S d t : ℕ) (hd : 1 ≤ d) (ht : t < S) :
    (winD a S d).testBit t = true ↔ d ∣ a + t ∧ 2 * d ≤ a + t := by
  unfold winD
  have hphase : ∀ u, d ∣ a + u ↔ u % d = (d - a % d) % d := fun u => dvd_add_iff_mod a u d (by omega)
  have hrd : (d - a % d) % d < d := Nat.mod_lt _ (by omega)
  generalize (d - a % d) % d = r at hphase hrd ⊢
  generalize hs : 2 * d - a = s
  simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  rw [testBit_rep _ _ _ hd]
  constructor
  · rintro ⟨hts, htr, ⟨j, hj⟩, hlt⟩
    have e : s + (t - s) = t := by omega
    rw [e] at htr hj hlt
    refine ⟨?_, by omega⟩
    rw [hphase]
    have : t = r + d * j := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrd]
  · rintro ⟨hdv, h2⟩
    have hts : s ≤ t := by omega
    have e : s + (t - s) = t := by omega
    have htr' : t % d = r := (hphase t).mp hdv
    have htr : r ≤ t := by rw [← htr']; exact Nat.mod_le t d
    refine ⟨hts, by rw [e]; exact htr, ?_, ?_⟩
    · rw [e]
      have := Nat.div_add_mod t d
      exact ⟨t / d, by omega⟩
    · rw [e]
      have := Nat.lt_mul_div_succ (S - 1 - r) (show 0 < d by omega)
      omega

/-- OR of `winD a S (6k+5) ||| winD a S (6k+7)` for `k < K`. -/
noncomputable def wheelOr (a S : ℕ) (K : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k acc => acc ||| (winD a S (6 * k + 5) ||| winD a S (6 * k + 7))) K

theorem wheelOr_succ (a S K : ℕ) :
    wheelOr a S (K + 1) = wheelOr a S K ||| (winD a S (6 * K + 5) ||| winD a S (6 * K + 7)) := rfl

theorem testBit_wheelOr (a S K t : ℕ) (ht : t < S) :
    (wheelOr a S K).testBit t = true ↔
      ∃ k < K, ((6 * k + 5) ∣ a + t ∧ 2 * (6 * k + 5) ≤ a + t) ∨
        ((6 * k + 7) ∣ a + t ∧ 2 * (6 * k + 7) ≤ a + t) := by
  induction K with
  | zero =>
    simp only [show wheelOr a S 0 = 0 from rfl, Nat.zero_testBit]
    simp
  | succ K ih =>
    rw [wheelOr_succ, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, ih,
      testBit_winD _ _ _ _ (by omega) ht, testBit_winD _ _ _ _ (by omega) ht]
    constructor
    · rintro (⟨k, hk, h⟩ | h | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨K, by omega, Or.inl h⟩
      · exact ⟨K, by omega, Or.inr h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkK : k < K
      · exact Or.inl ⟨k, hkK, h⟩
      · have : k = K := by omega
        subst this
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

/-- Composite mask of the window `[a, a + S)` (valid while `2 ≤ a` and `a + S ≤ 3181 ^ 2 + 1`). -/
noncomputable def win (a S : ℕ) : ℕ := (winD a S 2 ||| winD a S 3) ||| wheelOr a S 530

theorem testBit_win (a S t : ℕ) (ht : t < S) (h2 : 2 ≤ a + t) (hM : a + t ≤ 3181 ^ 2) :
    (win a S).testBit t = !decide (Nat.Prime (a + t)) := by
  have key : (win a S).testBit t = true ↔ ¬ Nat.Prime (a + t) := by
    unfold win
    rw [Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true,
      testBit_winD _ _ _ _ (by norm_num) ht, testBit_winD _ _ _ _ (by norm_num) ht,
      testBit_wheelOr _ _ _ _ ht]
    constructor
    · have hnp : ∀ d, 2 ≤ d → d ∣ a + t → 2 * d ≤ a + t → ¬ Nat.Prime (a + t) := by
        intro d hd hdv hle
        exact Nat.not_prime_of_dvd_of_lt hdv hd (by omega)
      rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨k, hk, (⟨h, h'⟩ | ⟨h, h'⟩)⟩)
      · exact hnp 2 le_rfl h h'
      · exact hnp 3 (by norm_num) h h'
      · exact hnp _ (by omega) h h'
      · exact hnp _ (by omega) h h'
    · intro hnp
      have hy1 : a + t ≠ 1 := by omega
      have hpm := Nat.minFac_prime hy1
      have hdvd := Nat.minFac_dvd (a + t)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < a + t) hnp
      generalize (a + t).minFac = p at hpm hdvd hsq
      have hp2 := hpm.two_le
      have hp3181 : p ≤ 3181 := by
        by_contra h
        have h' : 3182 ≤ p := by omega
        nlinarith [hsq, hM, h']
      have h2p : 2 * p ≤ a + t := by nlinarith [hsq, hp2]
      by_cases hp2' : p = 2
      · left; left; rw [hp2'] at hdvd h2p; exact ⟨hdvd, h2p⟩
      by_cases hp3' : p = 3
      · left; right; rw [hp3'] at hdvd h2p; exact ⟨hdvd, h2p⟩
      right
      have hodd : ¬ 2 ∣ p := fun h =>
        hp2' ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpm).mp h).symm
      have h3 : ¬ 3 ∣ p := fun h =>
        hp3' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpm).mp h).symm
      have hmod : p % 6 = 1 ∨ p % 6 = 5 := by omega
      rcases hmod with hm | hm
      · refine ⟨(p - 7) / 6, by omega, Or.inr ?_⟩
        have : 6 * ((p - 7) / 6) + 7 = p := by omega
        rw [this]; exact ⟨hdvd, h2p⟩
      · refine ⟨(p - 5) / 6, by omega, Or.inl ?_⟩
        have : 6 * ((p - 5) / 6) + 5 = p := by omega
        rw [this]; exact ⟨hdvd, h2p⟩
  by_cases hp : Nat.Prime (a + t)
  · have : (win a S).testBit t ≠ true := fun h => (key.mp h) hp
    simpa [hp] using this
  · have : (win a S).testBit t = true := key.mpr hp
    simp [hp, this]

def OFF : ℕ := 1000000
def BIG : ℕ := 1000000000

/-- One step of the walk: the new offset value. -/
def stepE (E p0 p1 p2 : ℕ) : ℕ := Nat.sub (Nat.sub (Nat.add E (Nat.mul 2 p1)) p0) p2

/-- Failure test of one step (the last disjunct never fires; it only forces `C'`). -/
def fails (E' p0 C' : ℕ) : Bool := Nat.beq E' 0 || (Nat.beq p0 1 && Nat.beq E' OFF) || Nat.blt BIG C'

/-- Per-position scan; bit 0 of `c0, c1, c2` is the composite bit of `x, x+n, x+2n`. -/
noncomputable def scan (f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun _ _ _ E C => (E, C))
    (fun _ ih c0 c1 c2 E C =>
      let p0 := Nat.sub 1 (Nat.mod c0 2)
      let E' := Nat.sub (Nat.sub (Nat.add E (Nat.mul 2 (Nat.sub 1 (Nat.mod c1 2)))) p0)
        (Nat.sub 1 (Nat.mod c2 2))
      let C' := Nat.add C p0
      cond (Nat.beq E' 0 || (Nat.beq p0 1 && Nat.beq E' OFF) || Nat.blt BIG C') (0, 0)
        (ih (Nat.div c0 2) (Nat.div c1 2) (Nat.div c2 2) E' C'))
    f

theorem scan_zero (c0 c1 c2 E C : ℕ) : scan 0 c0 c1 c2 E C = (E, C) := rfl

theorem scan_succ (f c0 c1 c2 E C : ℕ) : scan (f + 1) c0 c1 c2 E C =
    cond (fails (stepE E (Nat.sub 1 (Nat.mod c0 2)) (Nat.sub 1 (Nat.mod c1 2)) (Nat.sub 1 (Nat.mod c2 2)))
        (Nat.sub 1 (Nat.mod c0 2)) (Nat.add C (Nat.sub 1 (Nat.mod c0 2)))) (0, 0)
      (scan f (Nat.div c0 2) (Nat.div c1 2) (Nat.div c2 2)
        (stepE E (Nat.sub 1 (Nat.mod c0 2)) (Nat.sub 1 (Nat.mod c1 2)) (Nat.sub 1 (Nat.mod c2 2)))
        (Nat.add C (Nat.sub 1 (Nat.mod c0 2)))) := rfl

/-- Prime indicator. -/
def chi (y : ℕ) : ℕ := if y.Prime then 1 else 0

/-- Reference walk over the positions `X+1, ..., X+f` with the true prime indicator. -/
noncomputable def spec (n f : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun _ E C => (E, C))
    (fun _ ih X E C =>
      cond (fails (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n))) (chi (X + 1))
          (Nat.add C (chi (X + 1)))) (0, 0)
        (ih (X + 1) (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n)))
          (Nat.add C (chi (X + 1)))))
    f

theorem spec_zero (n X E C : ℕ) : spec n 0 X E C = (E, C) := rfl

theorem spec_succ (n f X E C : ℕ) : spec n (f + 1) X E C =
    cond (fails (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n))) (chi (X + 1))
        (Nat.add C (chi (X + 1)))) (0, 0)
      (spec n f (X + 1) (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n)))
        (Nat.add C (chi (X + 1)))) := rfl

theorem one_sub_mod_two_of_testBit (c y : ℕ) (h : c.testBit 0 = !decide (Nat.Prime y)) :
    Nat.sub 1 (Nat.mod c 2) = chi y := by
  rw [Nat.testBit_zero] at h
  show 1 - c % 2 = chi y
  unfold chi
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · rw [hc] at h ⊢
    by_cases hp : Nat.Prime y
    · simp [hp]
    · simp [hp] at h
  · rw [hc] at h ⊢
    by_cases hp : Nat.Prime y
    · simp [hp] at h
    · simp [hp]

/-- The bits of `c0, c1, c2` below `L` are the composite bits of `X+1+i`, `X+1+i+n`, `X+1+i+2n`. -/
def Good (n X c0 c1 c2 L : ℕ) : Prop :=
  ∀ i < L, c0.testBit i = !decide (Nat.Prime (X + 1 + i)) ∧
    c1.testBit i = !decide (Nat.Prime (X + 1 + i + n)) ∧
    c2.testBit i = !decide (Nat.Prime (X + 1 + i + 2 * n))

theorem scan_eq_spec (n : ℕ) : ∀ (f X c0 c1 c2 E C : ℕ), Good n X c0 c1 c2 f →
    scan f c0 c1 c2 E C = spec n f X E C := by
  intro f
  induction f with
  | zero => intro X c0 c1 c2 E C _; rfl
  | succ f ih =>
    intro X c0 c1 c2 E C hG
    obtain ⟨h0, h1, h2⟩ := hG 0 (by omega)
    simp only [Nat.add_zero] at h0 h1 h2
    rw [scan_succ, spec_succ, one_sub_mod_two_of_testBit c0 _ h0, one_sub_mod_two_of_testBit c1 _ h1,
      one_sub_mod_two_of_testBit c2 _ h2]
    congr 1
    apply ih
    intro i hi
    obtain ⟨g0, g1, g2⟩ := hG (i + 1) (by omega)
    have e : X + 1 + (i + 1) = X + 1 + 1 + i := by omega
    rw [e] at g0 g1 g2
    refine ⟨?_, ?_, ?_⟩
    · show (c0 / 2).testBit i = _; rw [Nat.testBit_div_two]; exact g0
    · show (c1 / 2).testBit i = _; rw [Nat.testBit_div_two]; exact g1
    · show (c2 / 2).testBit i = _; rw [Nat.testBit_div_two]; exact g2

theorem beq_false_of_ne' {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem spec_append (n : ℕ) : ∀ (L1 L2 X E C : ℕ), E ≠ 0 →
    spec n (L1 + L2) X E C =
      cond (Nat.beq (spec n L1 X E C).1 0) (0, 0)
        (spec n L2 (X + L1) (spec n L1 X E C).1 (spec n L1 X E C).2) := by
  intro L1
  induction L1 with
  | zero =>
    intro L2 X E C hE
    rw [Nat.zero_add, spec_zero, Nat.add_zero]
    have : Nat.beq E 0 = false := beq_false_of_ne' hE
    simp [this]
  | succ L1 ih =>
    intro L2 X E C hE
    rw [show L1 + 1 + L2 = (L1 + L2) + 1 by omega, spec_succ, spec_succ]
    cases hf : fails (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n))) (chi (X + 1))
        (Nat.add C (chi (X + 1)))
    · simp only [cond_false]
      have hE' : stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n)) ≠ 0 := by
        intro h0
        simp [fails, h0] at hf
      rw [ih L2 (X + 1) _ _ hE', show X + 1 + L1 = X + (L1 + 1) by omega]
    · simp

def Wb : ℕ := 512

/-- Scan `k` blocks of `Wb` positions starting at offset `x` of the masks, then `r` more. -/
noncomputable def blocks (m0 m1 m2 r : ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ × ℕ)
    (fun x E C => scan r (Nat.shiftRight m0 x) (Nat.shiftRight m1 x) (Nat.shiftRight m2 x) E C)
    (fun _ ih x E C =>
      let s := scan Wb (Nat.mod (Nat.shiftRight m0 x) (2 ^ Wb)) (Nat.mod (Nat.shiftRight m1 x) (2 ^ Wb))
        (Nat.mod (Nat.shiftRight m2 x) (2 ^ Wb)) E C
      cond (Nat.beq s.1 0) (0, 0) (ih (Nat.add x Wb) s.1 s.2))
    k

/-- The mask bits from offset `x` on are the composite bits of the positions after `X + x`. -/
def GoodM (n X m0 m1 m2 x L : ℕ) : Prop :=
  ∀ i < L, m0.testBit (x + i) = !decide (Nat.Prime (X + 1 + x + i)) ∧
    m1.testBit (x + i) = !decide (Nat.Prime (X + 1 + x + i + n)) ∧
    m2.testBit (x + i) = !decide (Nat.Prime (X + 1 + x + i + 2 * n))

theorem blocks_eq_spec (n X m0 m1 m2 r : ℕ) : ∀ (k x E C : ℕ), E ≠ 0 →
    GoodM n X m0 m1 m2 x (k * Wb + r) →
    blocks m0 m1 m2 r k x E C = spec n (k * Wb + r) (X + x) E C := by
  intro k
  induction k with
  | zero =>
    intro x E C _ hG
    show scan r (m0 >>> x) (m1 >>> x) (m2 >>> x) E C = spec n (0 * Wb + r) (X + x) E C
    rw [Nat.zero_mul, Nat.zero_add]
    apply scan_eq_spec
    intro i hi
    obtain ⟨g0, g1, g2⟩ := hG i (by omega)
    have e : X + 1 + x + i = X + x + 1 + i := by omega
    rw [e] at g0 g1 g2
    simp only [Nat.testBit_shiftRight]
    exact ⟨g0, g1, g2⟩
  | succ k ih =>
    intro x E C hE hG
    have hWb : Wb = 512 := rfl
    have hs : scan Wb ((m0 >>> x) % 2 ^ Wb) ((m1 >>> x) % 2 ^ Wb) ((m2 >>> x) % 2 ^ Wb) E C
        = spec n Wb (X + x) E C := by
      apply scan_eq_spec
      intro i hi
      obtain ⟨g0, g1, g2⟩ := hG i (by rw [hWb] at hi ⊢; omega)
      have e : X + 1 + x + i = X + x + 1 + i := by omega
      rw [e] at g0 g1 g2
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hi, decide_true, Bool.true_and]
      exact ⟨g0, g1, g2⟩
    show cond (Nat.beq (scan Wb ((m0 >>> x) % 2 ^ Wb) ((m1 >>> x) % 2 ^ Wb) ((m2 >>> x) % 2 ^ Wb) E C).1 0)
        (0, 0) (blocks m0 m1 m2 r k (x + Wb)
          (scan Wb ((m0 >>> x) % 2 ^ Wb) ((m1 >>> x) % 2 ^ Wb) ((m2 >>> x) % 2 ^ Wb) E C).1
          (scan Wb ((m0 >>> x) % 2 ^ Wb) ((m1 >>> x) % 2 ^ Wb) ((m2 >>> x) % 2 ^ Wb) E C).2) = _
    rw [hs, show (k + 1) * Wb + r = Wb + (k * Wb + r) by rw [hWb]; ring, spec_append n _ _ _ _ _ hE]
    cases hb : Nat.beq (spec n Wb (X + x) E C).1 0
    · simp only [cond_false]
      have hE' : (spec n Wb (X + x) E C).1 ≠ 0 := Nat.ne_of_beq_eq_false hb
      rw [ih (x + Wb) _ _ hE', show X + (x + Wb) = X + x + Wb by omega]
      intro i hi
      obtain ⟨g0, g1, g2⟩ := hG (Wb + i) (by rw [hWb] at hi ⊢; omega)
      have e1 : x + (Wb + i) = x + Wb + i := by omega
      have e2 : X + 1 + x + (Wb + i) = X + 1 + (x + Wb) + i := by omega
      rw [e1, e2] at g0 g1 g2
      exact ⟨g0, g1, g2⟩
    · rfl

/-- Walk the window `[a, a + S)` for the gap `n`. -/
noncomputable def walkWin (n a S E C : ℕ) : ℕ × ℕ :=
  blocks (win a S) (win (a + n) S) (win (a + 2 * n) S) (S % Wb) (S / Wb) 0 E C

theorem walkWin_eq_spec (n a S E C : ℕ) (hE : E ≠ 0) (ha : 2 ≤ a)
    (hM : a + 2 * n + S ≤ 3181 ^ 2 + 1) : walkWin n a S E C = spec n S (a - 1) E C := by
  unfold walkWin
  have hS : S / Wb * Wb + S % Wb = S := Nat.div_add_mod' S Wb
  conv_rhs => rw [← hS, show a - 1 = a - 1 + 0 from rfl]
  apply blocks_eq_spec _ _ _ _ _ _ _ _ _ _ hE
  rw [hS]
  intro i hi
  have e0 : a - 1 + 1 + 0 + i = a + i := by omega
  rw [e0, Nat.zero_add]
  refine ⟨testBit_win _ _ _ hi (by omega) (by omega), ?_, ?_⟩
  · rw [testBit_win _ _ _ hi (by omega) (by omega), show a + n + i = a + i + n by omega]
  · rw [testBit_win _ _ _ hi (by omega) (by omega), show a + 2 * n + i = a + i + 2 * n by omega]

theorem primeCounting_succ_chi (y : ℕ) :
    Nat.primeCounting (y + 1) = Nat.primeCounting y + chi (y + 1) := by
  simp only [Nat.primeCounting, Nat.primeCounting', chi]
  rw [Nat.count_succ]

/-- `D n y = 2 π(y+n) - π(y) - π(y+2n)`. -/
def D (n y : ℕ) : ℤ :=
  2 * (Nat.primeCounting (y + n) : ℤ) - Nat.primeCounting y - Nat.primeCounting (y + 2 * n)

/-- No prime `y` in `(X, Y]` has `D n y = 0`. -/
def NoHit (n X Y : ℕ) : Prop := ∀ y, X < y → y ≤ Y → y.Prime → D n y ≠ 0

theorem noHit_trans {n X Y Z : ℕ} (h1 : NoHit n X Y) (h2 : NoHit n Y Z) : NoHit n X Z := by
  intro y hXy hyZ hy
  by_cases hyY : y ≤ Y
  · exact h1 y hXy hyY hy
  · exact h2 y (by omega) hyZ hy

theorem fails_false {E' p0 C' : ℕ} (h : fails E' p0 C' = false) : E' ≠ 0 ∧ (p0 = 1 → E' ≠ OFF) := by
  unfold fails at h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h
  obtain ⟨⟨h1, h2⟩, -⟩ := h
  refine ⟨Nat.ne_of_beq_eq_false h1, fun hp => ?_⟩
  rcases h2 with h2 | h2
  · exact absurd hp (Nat.ne_of_beq_eq_false h2)
  · exact Nat.ne_of_beq_eq_false h2

theorem spec_C (n : ℕ) : ∀ (L X E C E' C' : ℕ), spec n L X E C = (E', C') → E' ≠ 0 →
    C = Nat.primeCounting X → C' = Nat.primeCounting (X + L) := by
  intro L
  induction L with
  | zero =>
    intro X E C E' C' h _ hC
    rw [spec_zero, Prod.mk.injEq] at h
    rw [← h.2, hC, Nat.add_zero]
  | succ L ih =>
    intro X E C E' C' h hE' hC
    rw [spec_succ, cond_eq_if] at h
    split at h
    · rw [Prod.mk.injEq] at h; exact absurd h.1.symm hE'
    · rw [ih _ _ _ _ _ h hE' (by show C + chi (X + 1) = _; rw [hC, primeCounting_succ_chi]),
        show X + 1 + L = X + (L + 1) by omega]

theorem spec_E (n : ℕ) : ∀ (L X E C E' C' : ℕ), spec n L X E C = (E', C') → E' ≠ 0 →
    (E : ℤ) = OFF + D n X → (E' : ℤ) = OFF + D n (X + L) ∧ NoHit n X (X + L) := by
  intro L
  induction L with
  | zero =>
    intro X E C E' C' h _ hE
    rw [spec_zero, Prod.mk.injEq] at h
    rw [← h.1, Nat.add_zero]
    exact ⟨hE, fun y h1 h2 _ => absurd h2 (by omega)⟩
  | succ L ih =>
    intro X E C E' C' h hE' hE
    rw [spec_succ, cond_eq_if] at h
    split at h
    · rw [Prod.mk.injEq] at h; exact absurd h.1.symm hE'
    · rename_i hf
      have hf' : fails (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n))) (chi (X + 1))
          (Nat.add C (chi (X + 1))) = false := by simpa using hf
      obtain ⟨hne, hoff⟩ := fails_false hf'
      have e0 := primeCounting_succ_chi X
      have e1 : Nat.primeCounting (X + 1 + n) = Nat.primeCounting (X + n) + chi (X + 1 + n) := by
        rw [show X + 1 + n = X + n + 1 by omega]; exact primeCounting_succ_chi _
      have e2 : Nat.primeCounting (X + 1 + 2 * n) =
          Nat.primeCounting (X + 2 * n) + chi (X + 1 + 2 * n) := by
        rw [show X + 1 + 2 * n = X + 2 * n + 1 by omega]; exact primeCounting_succ_chi _
      have hstep : (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n)) : ℤ)
          = OFF + D n (X + 1) := by
        have hne' : E + 2 * chi (X + 1 + n) - chi (X + 1) - chi (X + 1 + 2 * n) ≠ 0 := hne
        show ((E + 2 * chi (X + 1 + n) - chi (X + 1) - chi (X + 1 + 2 * n) : ℕ) : ℤ) = _
        unfold D at hE ⊢
        rw [e0, e1, e2]
        push_cast
        omega
      obtain ⟨ih1, ih2⟩ := ih _ _ _ _ _ h hE' hstep
      refine ⟨by rw [ih1, show X + 1 + L = X + (L + 1) by omega], ?_⟩
      intro y h1 h2 hy
      by_cases hyX : y = X + 1
      · subst hyX
        have hc : chi (X + 1) = 1 := by simp [chi, hy]
        intro hD
        apply hoff hc
        have : (stepE E (chi (X + 1)) (chi (X + 1 + n)) (chi (X + 1 + 2 * n)) : ℤ) = OFF := by
          rw [hstep, hD, add_zero]
        exact_mod_cast this
      · exact ih2 y (by omega) (by omega) hy

theorem window_count (X S E C E' C' : ℕ) (hw : walkWin 0 (X + 1) S E C = (E', C')) (hE : E ≠ 0)
    (hE' : E' ≠ 0) (hX : 1 ≤ X) (hM : X + 1 + 2 * 0 + S ≤ 3181 ^ 2 + 1)
    (hC : C = Nat.primeCounting X) : C' = Nat.primeCounting (X + S) := by
  rw [walkWin_eq_spec _ _ _ _ _ hE (by omega) hM, Nat.add_sub_cancel] at hw
  exact spec_C _ _ _ _ _ _ _ hw hE' hC

theorem window_main (n X S E C E' C' : ℕ) (hw : walkWin n (X + 1) S E C = (E', C')) (hE : E ≠ 0)
    (hE' : E' ≠ 0) (hX : 1 ≤ X) (hM : X + 1 + 2 * n + S ≤ 3181 ^ 2 + 1)
    (hC : C = Nat.primeCounting X) (hEi : (E : ℤ) = OFF + D n X) :
    C' = Nat.primeCounting (X + S) ∧ (E' : ℤ) = OFF + D n (X + S) ∧ NoHit n X (X + S) := by
  rw [walkWin_eq_spec _ _ _ _ _ hE (by omega) hM, Nat.add_sub_cancel] at hw
  exact ⟨spec_C _ _ _ _ _ _ _ hw hE' hC, spec_E _ _ _ _ _ _ _ hw hE' hEi⟩

set_option maxRecDepth 100000 in
theorem cw1 : walkWin 0 2 262144 1000001 0 = (1000001, 23000) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw2 : walkWin 0 262146 262144 1000001 23000 = (1000001, 43390) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw3 : walkWin 0 524290 71829 1000001 43390 = (1000001, 48812) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw4 : walkWin 0 596119 262144 1000001 48812 = (1000001, 68221) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw5 : walkWin 0 858263 262144 1000001 68221 = (1000001, 87194) := by decide +kernel
set_option maxRecDepth 100000 in
theorem cw6 : walkWin 0 1120407 71829 1000001 87194 = (1000001, 92387) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw1 : walkWin 596117 2 262144 1005237 0 = (1002506, 23000) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw2 : walkWin 596117 262146 262144 1002506 23000 = (1001710, 43390) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw3 : walkWin 596117 524290 262144 1001710 43390 = (1001359, 62947) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw4 : walkWin 596117 786434 262144 1001359 62947 = (1001054, 82025) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw5 : walkWin 596117 1048578 262144 1001054 82025 = (1000919, 100786) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw6 : walkWin 596117 1310722 262144 1000919 100786 = (1000850, 119268) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw7 : walkWin 596117 1572866 262144 1000850 119268 = (1000640, 137524) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw8 : walkWin 596117 1835010 262144 1000640 137524 = (1000544, 155611) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw9 : walkWin 596117 2097154 262144 1000544 155611 = (1000607, 173514) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw10 : walkWin 596117 2359298 262144 1000607 173514 = (1000621, 191308) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw11 : walkWin 596117 2621442 262144 1000621 191308 = (1000462, 209014) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw12 : walkWin 596117 2883586 262144 1000462 209014 = (1000504, 226549) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw13 : walkWin 596117 3145730 262144 1000504 226549 = (1000304, 244069) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw14 : walkWin 596117 3407874 262144 1000304 244069 = (1000422, 261378) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw15 : walkWin 596117 3670018 262144 1000422 261378 = (1000256, 278737) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw16 : walkWin 596117 3932162 262144 1000256 278737 = (1000206, 295947) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw17 : walkWin 596117 4194306 262144 1000206 295947 = (1000390, 313085) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw18 : walkWin 596117 4456450 262144 1000390 313085 = (1000391, 330177) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw19 : walkWin 596117 4718594 262144 1000391 330177 = (1000229, 347259) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw20 : walkWin 596117 4980738 262144 1000229 347259 = (1000137, 364195) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw21 : walkWin 596117 5242882 262144 1000137 364195 = (1000225, 381113) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw22 : walkWin 596117 5505026 262144 1000225 381113 = (1000228, 397907) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw23 : walkWin 596117 5767170 262144 1000228 397907 = (1000125, 414771) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw24 : walkWin 596117 6029314 262144 1000125 414771 = (1000238, 431502) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw25 : walkWin 596117 6291458 262144 1000238 431502 = (1000351, 448182) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw26 : walkWin 596117 6553602 262144 1000351 448182 = (1000232, 464881) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw27 : walkWin 596117 6815746 262144 1000232 464881 = (1000186, 481615) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw28 : walkWin 596117 7077890 262144 1000186 481615 = (1000198, 498178) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw29 : walkWin 596117 7340034 262144 1000198 498178 = (1000042, 514705) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw30 : walkWin 596117 7602178 262144 1000042 514705 = (1000060, 531252) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw31 : walkWin 596117 7864322 262144 1000060 531252 = (1000247, 547712) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw32 : walkWin 596117 8126466 262144 1000247 547712 = (1000235, 564163) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw33 : walkWin 596117 8388610 262144 1000235 564163 = (1000158, 580620) := by decide +kernel
set_option maxRecDepth 100000 in
theorem mw34 : walkWin 596117 8650754 247548 1000158 580620 = (1000127, 596117) := by decide +kernel

theorem pi_counts : Nat.primeCounting 596118 = 48812 ∧ Nat.primeCounting 1192235 = 92387 := by
  have c0 : (0 : ℕ) = Nat.primeCounting 1 := by decide
  have c1 := window_count 1 262144 1000001 0 1000001 23000 cw1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0
  have c2 := window_count 262145 262144 1000001 23000 1000001 43390 cw2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1
  have c3 := window_count 524289 71829 1000001 43390 1000001 48812 cw3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2
  have c4 := window_count 596118 262144 1000001 48812 1000001 68221 cw4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3
  have c5 := window_count 858262 262144 1000001 68221 1000001 87194 cw5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4
  have c6 := window_count 1120406 71829 1000001 87194 1000001 92387 cw6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5
  exact ⟨c3.symm, c6.symm⟩

theorem main_chain : Nat.primeCounting 8898301 = 596117 ∧ NoHit 596117 1 8898301 := by
  obtain ⟨hp1, hp2⟩ := pi_counts
  have hC0 : (0 : ℕ) = Nat.primeCounting 1 := by decide
  have hE0 : ((1005237 : ℕ) : ℤ) = OFF + D 596117 1 := by
    unfold D OFF
    rw [show 1 + 596117 = 596118 from rfl, show 1 + 2 * 596117 = 1192235 from rfl, hp1, hp2, ← hC0]
    norm_num
  have m1 := window_main 596117 1 262144 1005237 0 1002506 23000 mw1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) hC0 hE0
  have m2 := window_main 596117 262145 262144 1002506 23000 1001710 43390 mw2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m1.1 m1.2.1
  have m3 := window_main 596117 524289 262144 1001710 43390 1001359 62947 mw3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m2.1 m2.2.1
  have m4 := window_main 596117 786433 262144 1001359 62947 1001054 82025 mw4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m3.1 m3.2.1
  have m5 := window_main 596117 1048577 262144 1001054 82025 1000919 100786 mw5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m4.1 m4.2.1
  have m6 := window_main 596117 1310721 262144 1000919 100786 1000850 119268 mw6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m5.1 m5.2.1
  have m7 := window_main 596117 1572865 262144 1000850 119268 1000640 137524 mw7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m6.1 m6.2.1
  have m8 := window_main 596117 1835009 262144 1000640 137524 1000544 155611 mw8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m7.1 m7.2.1
  have m9 := window_main 596117 2097153 262144 1000544 155611 1000607 173514 mw9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m8.1 m8.2.1
  have m10 := window_main 596117 2359297 262144 1000607 173514 1000621 191308 mw10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m9.1 m9.2.1
  have m11 := window_main 596117 2621441 262144 1000621 191308 1000462 209014 mw11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m10.1 m10.2.1
  have m12 := window_main 596117 2883585 262144 1000462 209014 1000504 226549 mw12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m11.1 m11.2.1
  have m13 := window_main 596117 3145729 262144 1000504 226549 1000304 244069 mw13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m12.1 m12.2.1
  have m14 := window_main 596117 3407873 262144 1000304 244069 1000422 261378 mw14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m13.1 m13.2.1
  have m15 := window_main 596117 3670017 262144 1000422 261378 1000256 278737 mw15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m14.1 m14.2.1
  have m16 := window_main 596117 3932161 262144 1000256 278737 1000206 295947 mw16 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m15.1 m15.2.1
  have m17 := window_main 596117 4194305 262144 1000206 295947 1000390 313085 mw17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m16.1 m16.2.1
  have m18 := window_main 596117 4456449 262144 1000390 313085 1000391 330177 mw18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m17.1 m17.2.1
  have m19 := window_main 596117 4718593 262144 1000391 330177 1000229 347259 mw19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m18.1 m18.2.1
  have m20 := window_main 596117 4980737 262144 1000229 347259 1000137 364195 mw20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m19.1 m19.2.1
  have m21 := window_main 596117 5242881 262144 1000137 364195 1000225 381113 mw21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m20.1 m20.2.1
  have m22 := window_main 596117 5505025 262144 1000225 381113 1000228 397907 mw22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m21.1 m21.2.1
  have m23 := window_main 596117 5767169 262144 1000228 397907 1000125 414771 mw23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m22.1 m22.2.1
  have m24 := window_main 596117 6029313 262144 1000125 414771 1000238 431502 mw24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m23.1 m23.2.1
  have m25 := window_main 596117 6291457 262144 1000238 431502 1000351 448182 mw25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m24.1 m24.2.1
  have m26 := window_main 596117 6553601 262144 1000351 448182 1000232 464881 mw26 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m25.1 m25.2.1
  have m27 := window_main 596117 6815745 262144 1000232 464881 1000186 481615 mw27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m26.1 m26.2.1
  have m28 := window_main 596117 7077889 262144 1000186 481615 1000198 498178 mw28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m27.1 m27.2.1
  have m29 := window_main 596117 7340033 262144 1000198 498178 1000042 514705 mw29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m28.1 m28.2.1
  have m30 := window_main 596117 7602177 262144 1000042 514705 1000060 531252 mw30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m29.1 m29.2.1
  have m31 := window_main 596117 7864321 262144 1000060 531252 1000247 547712 mw31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m30.1 m30.2.1
  have m32 := window_main 596117 8126465 262144 1000247 547712 1000235 564163 mw32 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m31.1 m31.2.1
  have m33 := window_main 596117 8388609 262144 1000235 564163 1000158 580620 mw33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m32.1 m32.2.1
  have m34 := window_main 596117 8650753 247548 1000158 580620 1000127 596117 mw34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) m33.1 m33.2.1
  exact ⟨m34.1.symm, (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans (noHit_trans m1.2.2 m2.2.2) m3.2.2) m4.2.2) m5.2.2) m6.2.2) m7.2.2) m8.2.2) m9.2.2) m10.2.2) m11.2.2) m12.2.2) m13.2.2) m14.2.2) m15.2.2) m16.2.2) m17.2.2) m18.2.2) m19.2.2) m20.2.2) m21.2.2) m22.2.2) m23.2.2) m24.2.2) m25.2.2) m26.2.2) m27.2.2) m28.2.2) m29.2.2) m30.2.2) m31.2.2) m32.2.2) m33.2.2) m34.2.2)⟩

end A210210Cert

open A210210Cert in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a210210.main) := by
  intro h
  obtain ⟨k, hk1, hkn, heq, -⟩ := h 596117 (by norm_num)
  obtain ⟨hπ, hNH⟩ := main_chain
  have hp : (OMA.S_oeis_a210210.prime k).Prime := Nat.prime_nth_prime (k - 1)
  have hle : OMA.S_oeis_a210210.prime k ≤ 8898301 := by
    have hc : k - 1 < Nat.count Nat.Prime (8898301 + 1) := by
      rw [show Nat.count Nat.Prime (8898301 + 1) = Nat.primeCounting 8898301 from rfl, hπ]
      omega
    exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hc)
  have h2 := hp.two_le
  apply hNH _ (by omega) hle hp
  have hm1 := Nat.monotone_primeCounting
    (show OMA.S_oeis_a210210.prime k ≤ OMA.S_oeis_a210210.prime k + 596117 by omega)
  have hm2 := Nat.monotone_primeCounting
    (show OMA.S_oeis_a210210.prime k + 596117 ≤ OMA.S_oeis_a210210.prime k + 2 * 596117 by omega)
  unfold D
  omega
