import OMAReductions.R_oeis_a286971_R1

/-! # oeis-a286971.R1.H1: the range 10 < n ≤ 3000

For every n with 10 < n ≤ 3000 we exhibit n = i + j with j prime (so mu j = -1) and i either 1 or a
product p * q of two distinct primes (so mu i = 1). The witnesses are found by a kernel search over
a fixed list of 56 candidates for i, with primality by trial division by the primes below 166. The
range is checked in chunks of 100, one declaration each. -/

namespace OMA.A286971H1

open OMA.S_oeis_a286971

theorem ble_d (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := Bool.eq_iff_iff.mpr (by simp [Nat.ble_eq])

theorem blt_d (a b : ℕ) : Nat.blt a b = decide (a < b) := Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])

theorem beq_d (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

/-- Some e in [d, d + f) with e * e ≤ m divides m. -/
def fd : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, m, d => if m < d * d then false else if m % d = 0 then true else fd f m (d + 1)

theorem fd_true : ∀ (f m d : ℕ), fd f m d = true → ∃ e, d ≤ e ∧ e * e ≤ m ∧ e ∣ m := by
  intro f
  induction f with
  | zero => intro m d h; simp [fd] at h
  | succ f ih =>
    intro m d h
    simp only [fd] at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
    · obtain ⟨e, he, he2, he3⟩ := ih m (d + 1) h
      exact ⟨e, by omega, he2, he3⟩

theorem fd_false : ∀ (f m d : ℕ), fd f m d = false → m < (d + f) * (d + f) →
    ∀ e, d ≤ e → e * e ≤ m → ¬ e ∣ m := by
  intro f
  induction f with
  | zero =>
    intro m d _ hm e he he2 _
    simp only [Nat.add_zero] at hm
    nlinarith
  | succ f ih =>
    intro m d h hm e he he2 hdv
    simp only [fd] at h
    split_ifs at h with h1 h2
    · nlinarith
    · rcases Nat.eq_or_lt_of_le he with he' | he'
      · subst he'
        exact h2 (Nat.mod_eq_zero_of_dvd hdv)
      · exact ih m (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hm) e he' he2 hdv

/-- Primality by trial division, valid below 172 ^ 2. -/
def tb (m : ℕ) : Bool := decide (2 ≤ m) && !fd 170 m 2

theorem tb_iff (m : ℕ) (hm : m < 27556) : tb m = true ↔ m.Prime := by
  simp only [tb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hf⟩
    by_contra hp
    have hmf := Nat.minFac_sq_le_self (by omega) hp
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    exact fd_false 170 m 2 hf (by norm_num; omega) m.minFac hpr.two_le (by nlinarith)
      (Nat.minFac_dvd m)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    cases h : fd 170 m 2 with
    | false => rfl
    | true =>
      obtain ⟨e, he, he2, he3⟩ := fd_true 170 m 2 h
      rcases hp.eq_one_or_self_of_dvd e he3 with h1 | h1
      · omega
      · subst h1
        nlinarith [hp.two_le]

/-- The primes below 166. -/
def SP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

theorem SP_two : ∀ p ∈ SP, 2 ≤ p := by decide

theorem SP_all : ∀ p, p < 166 → tb p = true → p ∈ SP := by decide +kernel

/-- List.all written with the list recursor, cheap for the kernel. -/
def allB (t : ℕ → Bool) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun h _ ih => t h && ih) L

theorem allB_eq (t : ℕ → Bool) (L : List ℕ) : allB t L = L.all t := by
  induction L with
  | nil => rfl
  | cons h r ih => rw [List.all_cons, ← ih]; rfl

/-- Primality by trial division by the primes below 166, valid below 166 ^ 2. -/
def tbP (m : ℕ) : Bool := Nat.ble 2 m && allB (fun p => Nat.blt m (p * p) || !Nat.beq (m % p) 0) SP

theorem tbP_iff (m : ℕ) (hm : m < 27556) : tbP m = true ↔ m.Prime := by
  simp only [tbP, allB_eq, ble_d, blt_d, beq_d, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hp
    have hmf := Nat.minFac_sq_le_self (by omega) hp
    have hpr := Nat.minFac_prime (show m ≠ 1 by omega)
    have h2f := hpr.two_le
    have h166 : m.minFac < 166 := by nlinarith
    have hin := SP_all _ h166 ((tb_iff _ (by omega)).mpr hpr)
    rcases hall _ hin with h | h
    · nlinarith
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    refine ⟨hp.two_le, fun p hp' => ?_⟩
    by_contra hc
    simp only [not_or, not_lt, Decidable.not_not] at hc
    obtain ⟨hsq, hmod⟩ := hc
    have h2p := SP_two p hp'
    rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h | h
    · omega
    · subst h
      nlinarith

/-- Candidate pairs (p, q): (1, 1) stands for i = 1, otherwise i = p * q with p < q primes. -/
def SQ : List (ℕ × ℕ) := [
    (1, 1), (2, 3), (2, 5), (2, 7), (3, 5), (3, 7), (2, 11), (2, 13), (3, 11), (2, 17), (5, 7), (2, 19),
    (3, 13), (2, 23), (3, 17), (5, 11), (3, 19), (2, 29), (2, 31), (5, 13), (3, 23), (2, 37), (7, 11), (2, 41),
    (5, 17), (2, 43), (3, 29), (7, 13), (3, 31), (2, 47), (5, 19), (2, 53), (3, 37), (5, 23), (2, 59), (7, 17),
    (2, 61), (3, 41), (3, 43), (7, 19), (2, 67), (3, 47), (2, 71), (11, 13), (5, 29), (2, 73), (5, 31), (2, 79),
    (3, 53), (7, 23), (2, 83), (3, 59), (2, 89), (3, 61), (5, 37), (11, 17)]

/-- The witness i = p * q, j = n - p * q works. -/
def okp (n : ℕ) (pq : ℕ × ℕ) : Bool :=
  Nat.blt (pq.1 * pq.2) n && tbP (n - pq.1 * pq.2) &&
    ((Nat.beq pq.1 1 && Nat.beq pq.2 1) || (Nat.blt pq.1 pq.2 && tbP pq.1 && tbP pq.2))

/-- List.any written with the list recursor. -/
def anyP (t : ℕ × ℕ → Bool) (L : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun h _ ih => t h || ih) L

theorem anyP_eq (t : ℕ × ℕ → Bool) (L : List (ℕ × ℕ)) : anyP t L = L.any t := by
  induction L with
  | nil => rfl
  | cons h r ih => rw [List.any_cons, ← ih]; rfl

/-- Every n in [a, a + len) has a witness in SQ. -/
def rng (a len : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih a => anyP (okp a) SQ && ih (a + 1)) len a

theorem rng_succ (a len : ℕ) : rng a (len + 1) = (anyP (okp a) SQ && rng (a + 1) len) := rfl

theorem rng_sound : ∀ (len a : ℕ), rng a len = true → ∀ n, a ≤ n → n < a + len →
    anyP (okp n) SQ = true := by
  intro len
  induction len with
  | zero => intro a _ n h1 h2; omega
  | succ len ih =>
    intro a h n h1 h2
    rw [rng_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (a + 1) h.2 n h3 (by omega)

theorem rng_split : ∀ (l1 a b l2 : ℕ), rng a l1 = true → rng b l2 = true → a + l1 = b →
    rng a (l2 + l1) = true := by
  intro l1
  induction l1 with
  | zero => intro a b l2 _ h2 hb; simp only [Nat.add_zero] at hb ⊢; subst hb; exact h2
  | succ l1 ih =>
    intro a b l2 h1 h2 hb
    rw [rng_succ, Bool.and_eq_true] at h1
    rw [show l2 + (l1 + 1) = (l2 + l1) + 1 by omega, rng_succ, Bool.and_eq_true]
    exact ⟨h1.1, ih (a + 1) b l2 h1.2 h2 (by omega)⟩

def r0 : rng 11 100 = true := by decide +kernel

def r1 : rng 111 100 = true := by decide +kernel

def r2 : rng 211 100 = true := by decide +kernel

def r3 : rng 311 100 = true := by decide +kernel

def r4 : rng 411 100 = true := by decide +kernel

def r5 : rng 511 100 = true := by decide +kernel

def r6 : rng 611 100 = true := by decide +kernel

def r7 : rng 711 100 = true := by decide +kernel

def r8 : rng 811 100 = true := by decide +kernel

def r9 : rng 911 100 = true := by decide +kernel

def r10 : rng 1011 100 = true := by decide +kernel

def r11 : rng 1111 100 = true := by decide +kernel

def r12 : rng 1211 100 = true := by decide +kernel

def r13 : rng 1311 100 = true := by decide +kernel

def r14 : rng 1411 100 = true := by decide +kernel

def r15 : rng 1511 100 = true := by decide +kernel

def r16 : rng 1611 100 = true := by decide +kernel

def r17 : rng 1711 100 = true := by decide +kernel

def r18 : rng 1811 100 = true := by decide +kernel

def r19 : rng 1911 100 = true := by decide +kernel

def r20 : rng 2011 100 = true := by decide +kernel

def r21 : rng 2111 100 = true := by decide +kernel

def r22 : rng 2211 100 = true := by decide +kernel

def r23 : rng 2311 100 = true := by decide +kernel

def r24 : rng 2411 100 = true := by decide +kernel

def r25 : rng 2511 100 = true := by decide +kernel

def r26 : rng 2611 100 = true := by decide +kernel

def r27 : rng 2711 100 = true := by decide +kernel

def r28 : rng 2811 100 = true := by decide +kernel

def r29 : rng 2911 90 = true := by decide +kernel

theorem all_ok : rng 11 ((((((((((((((((((((((((((((((90) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) + 100) = true := (rng_split _ _ _ _ r0 (rng_split _ _ _ _ r1 (rng_split _ _ _ _ r2 (rng_split _ _ _ _ r3 (rng_split _ _ _ _ r4 (rng_split _ _ _ _ r5 (rng_split _ _ _ _ r6 (rng_split _ _ _ _ r7 (rng_split _ _ _ _ r8 (rng_split _ _ _ _ r9 (rng_split _ _ _ _ r10 (rng_split _ _ _ _ r11 (rng_split _ _ _ _ r12 (rng_split _ _ _ _ r13 (rng_split _ _ _ _ r14 (rng_split _ _ _ _ r15 (rng_split _ _ _ _ r16 (rng_split _ _ _ _ r17 (rng_split _ _ _ _ r18 (rng_split _ _ _ _ r19 (rng_split _ _ _ _ r20 (rng_split _ _ _ _ r21 (rng_split _ _ _ _ r22 (rng_split _ _ _ _ r23 (rng_split _ _ _ _ r24 (rng_split _ _ _ _ r25 (rng_split _ _ _ _ r26 (rng_split _ _ _ _ r27 (rng_split _ _ _ _ r28 r29 rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl)

theorem wit (n : ℕ) (h1 : 10 < n) (h2 : n ≤ 3000) : ∃ i j, P n i j := by
  have h := rng_sound _ 11 all_ok n (by omega) (by omega)
  rw [anyP_eq, List.any_eq_true] at h
  obtain ⟨⟨p, q⟩, -, hpq⟩ := h
  simp only [okp, blt_d, beq_d, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpq
  obtain ⟨⟨hlt, hj⟩, hi⟩ := hpq
  have hjp : (n - p * q).Prime := (tbP_iff _ (by omega)).mp hj
  refine ⟨p * q, n - p * q, by omega, ?_, ArithmeticFunction.moebius_apply_prime hjp⟩
  rcases hi with ⟨rfl, rfl⟩ | ⟨⟨hpq', hp⟩, hq⟩
  · simp
  · have hp' := (tbP_iff p (by nlinarith)).mp hp
    have hq' := (tbP_iff q (by nlinarith [hp'.two_le])).mp hq
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
      ((Nat.coprime_primes hp' hq').mpr (by omega)), ArithmeticFunction.moebius_apply_prime hp',
      ArithmeticFunction.moebius_apply_prime hq']
    norm_num

end OMA.A286971H1

theorem OMA.solution : OMA.R_oeis_a286971_R1.H1 := by
  intro n h1 h2
  obtain ⟨i, j, hij⟩ := OMA.A286971H1.wit n h1 h2
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a286971.P n t.1 t.2}.Finite := by
    refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, -, -⟩
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  exact (Set.ncard_pos hfin).mpr ⟨(i, j), hij⟩
