import OMAReductions.R_Erdos7_erdos_7_R1_H1_R1_H2_R1
import Mathlib

/-!
Erdos7.erdos_7.R1.H1.R1.H2.R1.H2: the distortion budget of the reduction stays below 1 for every
increasing list of primes at least 5.

Proof. Only the second branch of the min is used, so each prime p adds at most b * 4 / (3 (p - 1)^2),
where b is the current second component, and then b is multiplied by 1 + g p. A potential R n bounds the
future increase per unit of b when every remaining prime is at least n:
  R n >= 4 / (3 (n - 1)^2) + (1 + g n) R (n + 1) for candidates n, and R (n + 1) <= R n always.
Below B = 50820 the candidates are the numbers with no factor q < n from a list of numbers q >= 2 (every
prime qualifies), and R is a rounded-up backward recursion with denominator 2^60, checked by the kernel at
checkpoints. From B on, R n = 2 / u n, where u n tracks n and grows by 77/16 at each n coprime to 2310
(every prime from B on is coprime to 2310); |u n - n| <= 97/8 by a finite check. Then eta <= R 5 < 0.87.
Source of the method: Balister, Bollobas, Morris, Sahasrabudhe and Tiba, arXiv:1901.11465; reduction by
prathameshnium (PR 77993).
-/

namespace E19Erdos7Eta

/-- One step of the fold in the reduction. -/
def F : ℚ × ℚ × ℚ → ℕ → ℚ × ℚ × ℚ := fun (s : ℚ × ℚ × ℚ) (p : ℕ) =>
  (s.1 * (1 + 4 / (3 * ((p : ℚ) - 1))),
   s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)),
   s.2.2 + min (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2)))

/-! ## The abstract potential argument -/

section Potential

variable (R : ℕ → ℚ) (cand : ℕ → Prop)

theorem anti_of_step (hmono : ∀ n, 5 ≤ n → R (n + 1) ≤ R n) :
    ∀ k n, 5 ≤ n → R (n + k) ≤ R n := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n hn
    have h1 := hmono (n + k) (by omega)
    have h2 := ih n hn
    rw [show n + (k + 1) = n + k + 1 by omega]
    linarith

theorem fold_le (hR0 : ∀ n, 5 ≤ n → 0 ≤ R n)
    (hmono : ∀ n, 5 ≤ n → R (n + 1) ≤ R n)
    (hstep : ∀ n, 5 ≤ n → cand n →
      4 / (3 * ((n : ℚ) - 1) ^ 2) + (1 + 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2)) * R (n + 1)
        ≤ R n) :
    ∀ (ps : List ℕ) (n0 : ℕ) (s : ℚ × ℚ × ℚ), 5 ≤ n0 → ps.Pairwise (· < ·) →
      (∀ p ∈ ps, n0 ≤ p ∧ cand p) → 0 ≤ s.2.1 →
      (ps.foldl F s).2.2 ≤ s.2.2 + s.2.1 * R n0 := by
  intro ps
  induction ps with
  | nil =>
    intro n0 s hn0 _ _ hb
    simp only [List.foldl_nil]
    have := hR0 n0 hn0
    nlinarith
  | cons p rest ih =>
    intro n0 s hn0 hpw hall hb
    rw [List.pairwise_cons] at hpw
    obtain ⟨hlt, hpw⟩ := hpw
    obtain ⟨hp0, hpc⟩ := hall p (by simp)
    have hp5 : 5 ≤ p := le_trans hn0 hp0
    have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hd : (0 : ℚ) < 3 * ((p : ℚ) - 1) ^ 2 := by positivity
    have hg : 0 ≤ 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2) := by
      apply div_nonneg _ hd.le
      linarith
    have hb' : 0 ≤ (F s p).2.1 := by
      simp only [F]
      exact mul_nonneg hb (by linarith)
    have hrest : ∀ q ∈ rest, p + 1 ≤ q ∧ cand q := by
      intro q hq
      exact ⟨hlt q hq, (hall q (by simp [hq])).2⟩
    have hih := ih (p + 1) (F s p) (by omega) hpw hrest hb'
    rw [List.foldl_cons]
    have hmin : (F s p).2.2 ≤ s.2.2 + s.2.1 * (4 / (3 * ((p : ℚ) - 1) ^ 2)) := by
      simp only [F]
      have := min_le_right (s.1 / ((p : ℚ) - 1)) (4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2))
      have he : 4 * s.2.1 / (3 * ((p : ℚ) - 1) ^ 2) = s.2.1 * (4 / (3 * ((p : ℚ) - 1) ^ 2)) := by
        ring
      linarith
    have hs2 : (F s p).2.1 = s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) := by
      simp only [F]
    have hst := hstep p hp5 hpc
    have hanti : R p ≤ R n0 := by
      have := anti_of_step R hmono (p - n0) n0 hn0
      rwa [show n0 + (p - n0) = p by omega] at this
    have hR1 := hR0 (p + 1) (by omega)
    calc (List.foldl F (F s p) rest).2.2 ≤ (F s p).2.2 + (F s p).2.1 * R (p + 1) := hih
      _ ≤ s.2.2 + s.2.1 * (4 / (3 * ((p : ℚ) - 1) ^ 2))
          + s.2.1 * (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) * R (p + 1) := by
          rw [hs2]; linarith
      _ = s.2.2 + s.2.1 * (4 / (3 * ((p : ℚ) - 1) ^ 2)
          + (1 + 4 * (3 * (p : ℚ) - 1) / (3 * ((p : ℚ) - 1) ^ 2)) * R (p + 1)) := by ring
      _ ≤ s.2.2 + s.2.1 * R p := by
          have := mul_le_mul_of_nonneg_left hst hb
          linarith
      _ ≤ s.2.2 + s.2.1 * R n0 := by
          have := mul_le_mul_of_nonneg_left hanti hb
          linarith

end Potential

/-! ## The finite part below B -/

def B : ℕ := 50820
def Dn : ℕ := 2 ^ 60

def smallQ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
  191, 193, 197, 199, 211, 223, 227]

theorem smallQ_two_le : ∀ q ∈ smallQ, 2 ≤ q := by decide

def candB (n : ℕ) : Bool := smallQ.all (fun q => !(decide (q < n) && n % q == 0))

theorem candB_of_prime {p : ℕ} (hp : p.Prime) : candB p = true := by
  unfold candB
  rw [List.all_eq_true]
  intro q hq
  have h2 := smallQ_two_le q hq
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
    beq_eq_false_iff_ne, ne_eq]
  by_contra hc
  push Not at hc
  obtain ⟨hlt, hmod⟩ := hc
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases (Nat.dvd_prime hp).1 hdvd with h | h <;> omega

/-- Rounded-up backward step with denominator `Dn`. -/
def stepN (n x : ℕ) : ℕ :=
  if candB n then
    (4 * Dn + x * (3 * (n - 1) ^ 2 + 12 * n - 4) + (3 * (n - 1) ^ 2 - 1)) / (3 * (n - 1) ^ 2)
  else x

/-- `seg n len x`: the value at `n` from the value `x` at `n + len`. -/
def seg : ℕ → ℕ → ℕ → ℕ
  | _, 0, x => x
  | n, len + 1, x => stepN n (seg (n + 1) len x)

theorem seg_add : ∀ a n b x, seg n (a + b) x = seg n a (seg (n + a) b x) := by
  intro a
  induction a with
  | zero => intro n b x; simp [seg]
  | succ a ih =>
    intro n b x
    rw [show a + 1 + b = (a + b) + 1 by omega, seg, seg, ih (n + 1) b x,
      show n + 1 + a = n + (a + 1) by omega]

theorem le_stepN (n x : ℕ) (hn : 5 ≤ n) : x ≤ stepN n x := by
  unfold stepN
  split_ifs
  · have hn1 : 0 < n - 1 := by omega
    have hd : 0 < 3 * (n - 1) ^ 2 := by positivity
    rw [Nat.le_div_iff_mul_le hd]
    have : x * (3 * (n - 1) ^ 2) ≤ x * (3 * (n - 1) ^ 2 + 12 * n - 4) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · exact le_rfl

theorem stepN_mono (n : ℕ) {x y : ℕ} (h : x ≤ y) : stepN n x ≤ stepN n y := by
  unfold stepN
  split_ifs
  · apply Nat.div_le_div_right
    have := Nat.mul_le_mul_right (3 * (n - 1) ^ 2 + 12 * n - 4) h
    omega
  · exact h

theorem seg_mono : ∀ len n {x y : ℕ}, x ≤ y → seg n len x ≤ seg n len y := by
  intro len
  induction len with
  | zero => intro n x y h; simpa [seg] using h
  | succ len ih => intro n x y h; exact stepN_mono n (ih (n + 1) h)

def xB : ℕ := 45372747131321

def val (n : ℕ) : ℕ := seg n (B - n) xB

theorem val_B : val B = xB := by simp [val, seg]

theorem val_succ {n : ℕ} (h : n < B) : val n = stepN n (val (n + 1)) := by
  unfold val
  rw [show B - n = (B - (n + 1)) + 1 by omega, seg]

theorem val_seg {n m : ℕ} (h1 : n ≤ m) (h2 : m ≤ B) : val n = seg n (m - n) (val m) := by
  unfold val
  rw [show B - n = (m - n) + (B - m) by omega, seg_add, show n + (m - n) = m by omega]

/-- Checkpoint chain ending at `(cE, vE)`. -/
def chk (cE vE : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | c, v, [] => decide (c = cE) && decide (vE ≤ v)
  | c, v, (c2, v2) :: rest => decide (c ≤ c2) && decide (seg c (c2 - c) v2 ≤ v) && chk cE vE c2 v2 rest

theorem chk_sound (cE vE : ℕ) (hE : cE ≤ B) (hv : val cE ≤ vE) :
    ∀ l c v, chk cE vE c v l = true → c ≤ B ∧ val c ≤ v := by
  intro l
  induction l with
  | nil =>
    intro c v h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨hE, le_trans hv h⟩
  | cons x rest ih =>
    intro c v h
    obtain ⟨c2, v2⟩ := x
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hc2, hv2⟩ := ih c2 v2 h3
    refine ⟨le_trans h1 hc2, ?_⟩
    rw [val_seg h1 hc2]
    exact le_trans (seg_mono _ _ hv2) h2

/-! ## The tail from B on -/

def cop (k : ℕ) : Bool := Nat.gcd k 2310 == 1

def cnt (r : ℕ) : ℕ := ((List.range r).filter cop).length

theorem cnt_succ (r : ℕ) : cnt (r + 1) = cnt r + if cop r then 1 else 0 := by
  unfold cnt
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : cop r <;> simp [List.filter, h]

def chkU : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, r, c => decide (77 * c ≤ 16 * r + 194) && decide (16 * r ≤ 77 * c + 194) &&
      chkU f (r + 1) (c + if cop r then 1 else 0)

theorem chkU_sound : ∀ f r, chkU f r (cnt r) = true → ∀ r', r ≤ r' → r' < r + f →
    77 * cnt r' ≤ 16 * r' + 194 ∧ 16 * r' ≤ 77 * cnt r' + 194 := by
  intro f
  induction f with
  | zero => intro r _ r' h1 h2; omega
  | succ f ih =>
    intro r h r' h1 h2
    simp only [chkU, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hb⟩, hc⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨ha, hb⟩
    · rw [← cnt_succ] at hc
      exact ih (r + 1) hc r' hlt (by omega)

theorem chkU_ok : chkU 2310 0 0 = true := by decide +kernel

theorem cnt_bound (r : ℕ) (hr : r < 2310) :
    77 * cnt r ≤ 16 * r + 194 ∧ 16 * r ≤ 77 * cnt r + 194 :=
  chkU_sound 2310 0 (by simpa [cnt] using chkU_ok) r (Nat.zero_le _) (by omega)

theorem cnt_last : cnt 2309 = 479 := by decide +kernel

def u (n : ℕ) : ℚ := (B : ℚ) + 2310 * (((n - B) / 2310 : ℕ) : ℚ) + 77 / 16 * (cnt ((n - B) % 2310) : ℚ)

theorem u_bounds {n : ℕ} (hn : B ≤ n) : (n : ℚ) - 97 / 8 ≤ u n ∧ u n ≤ (n : ℚ) + 97 / 8 := by
  have hr := Nat.mod_lt (n - B) (show 0 < 2310 by norm_num)
  obtain ⟨h1, h2⟩ := cnt_bound _ hr
  have hdm := Nat.div_add_mod (n - B) 2310
  have hc1 : (77 * cnt ((n - B) % 2310) : ℚ) ≤ 16 * ((n - B) % 2310 : ℕ) + 194 := by exact_mod_cast h1
  have hc2 : (16 * ((n - B) % 2310 : ℕ) : ℚ) ≤ 77 * cnt ((n - B) % 2310) + 194 := by exact_mod_cast h2
  have hq : ((n : ℕ) : ℚ) = (B : ℚ) + 2310 * (((n - B) / 2310 : ℕ) : ℚ) + (((n - B) % 2310 : ℕ) : ℚ) := by
    have : n = B + (2310 * ((n - B) / 2310) + (n - B) % 2310) := by omega
    conv_lhs => rw [this]
    push_cast
    ring
  unfold u
  constructor <;> linarith

theorem cop_iff (n : ℕ) (hn : B ≤ n) : cop ((n - B) % 2310) = cop n := by
  unfold cop
  have hB : B = 2310 * 22 := rfl
  have hmod : (n - B) % 2310 = n % 2310 := by omega
  have : Nat.gcd n 2310 = Nat.gcd ((n - B) % 2310) 2310 := by
    rw [Nat.gcd_comm, Nat.gcd_rec 2310 n, hmod]
  rw [this]

theorem u_succ {n : ℕ} (hn : B ≤ n) : u (n + 1) = u n + if cop n then 77 / 16 else 0 := by
  have hr := Nat.mod_lt (n - B) (show 0 < 2310 by norm_num)
  have hdm := Nat.div_add_mod (n - B) 2310
  rw [← cop_iff n hn]
  by_cases hlast : (n - B) % 2310 = 2309
  · have hq : (n + 1 - B) / 2310 = (n - B) / 2310 + 1 := by omega
    have hr' : (n + 1 - B) % 2310 = 0 := by omega
    have hcop : cop 2309 = true := by decide
    unfold u
    rw [hq, hr', hlast, cnt_last, hcop]
    simp [cnt]
    ring
  · have hq : (n + 1 - B) / 2310 = (n - B) / 2310 := by omega
    have hr' : (n + 1 - B) % 2310 = (n - B) % 2310 + 1 := by omega
    unfold u
    rw [hq, hr', cnt_succ]
    split_ifs <;> push_cast <;> ring

theorem tail_ineq (n v : ℚ) (hn : 50820 ≤ n) (hv1 : v ≤ n + 97 / 8) (hv0 : n - 97 / 8 ≤ v) :
    4 / (3 * (n - 1) ^ 2) + (1 + 4 * (3 * n - 1) / (3 * (n - 1) ^ 2)) * (2 / (v + 77 / 16))
      ≤ 2 / v := by
  have hv : 0 < v := by linarith
  have hm : 0 < n - 1 := by linarith
  have hd : 0 < 3 * (n - 1) ^ 2 := by positivity
  have hw : 0 < v + 77 / 16 := by linarith
  have key : 0 ≤ 6 * (n - 1) ^ 2 * (77 / 16) - 8 * v * (3 * n - 1) - 4 * v * (v + 77 / 16) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hv1) hv.le, mul_nonneg (sub_nonneg.2 hv1) hm.le]
  have hD : 0 < 3 * (n - 1) ^ 2 * v * (v + 77 / 16) := by positivity
  have hm' : n - 1 ≠ 0 := hm.ne'
  have e : 2 / v - (4 / (3 * (n - 1) ^ 2) + (1 + 4 * (3 * n - 1) / (3 * (n - 1) ^ 2)) * (2 / (v + 77 / 16)))
      = (6 * (n - 1) ^ 2 * (77 / 16) - 8 * v * (3 * n - 1) - 4 * v * (v + 77 / 16))
        / (3 * (n - 1) ^ 2 * v * (v + 77 / 16)) := by
    field_simp
    ring
  have : 0 ≤ (6 * (n - 1) ^ 2 * (77 / 16) - 8 * v * (3 * n - 1) - 4 * v * (v + 77 / 16))
        / (3 * (n - 1) ^ 2 * v * (v + 77 / 16)) := div_nonneg key hD.le
  linarith

/-! ## The potential -/

def R (n : ℕ) : ℚ := if n < B then (val n : ℚ) / Dn else 2 / u n

theorem stepN_ge (n x : ℕ) (hn : 5 ≤ n) (hc : candB n = true) :
    4 / (3 * ((n : ℚ) - 1) ^ 2) + (1 + 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2)) * ((x : ℚ) / Dn)
      ≤ (stepN n x : ℚ) / Dn := by
  unfold stepN
  rw [if_pos hc]
  set den := 3 * (n - 1) ^ 2 with hden
  set num := 4 * Dn + x * (3 * (n - 1) ^ 2 + 12 * n - 4) with hnum
  have hn1 : 0 < n - 1 := by omega
  have hd : 0 < den := by positivity
  have hceil : num ≤ (num + (den - 1)) / den * den := by
    have h1 := Nat.div_add_mod (num + (den - 1)) den
    have h2 := Nat.mod_lt (num + (den - 1)) hd
    rw [Nat.mul_comm] at h1
    generalize (num + (den - 1)) / den * den = P at *
    generalize (num + (den - 1)) % den = r at *
    omega
  have hdq : ((den : ℕ) : ℚ) = 3 * ((n : ℚ) - 1) ^ 2 := by
    rw [hden]; push_cast [show 1 ≤ n by omega]; ring
  have hnq : ((num : ℕ) : ℚ) = 4 * Dn + x * (3 * ((n : ℚ) - 1) ^ 2 + 4 * (3 * (n : ℚ) - 1)) := by
    rw [hnum]
    have h12 : 4 ≤ 3 * (n - 1) ^ 2 + 12 * n := by omega
    push_cast [h12, show 1 ≤ n by omega]
    ring
  have hceilq : (num : ℚ) ≤ (((num + (den - 1)) / den : ℕ) : ℚ) * den := by exact_mod_cast hceil
  rw [hdq, hnq] at hceilq
  have hDn : (0 : ℚ) < Dn := by unfold Dn; positivity
  have hnq5 : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have hn1q : (0 : ℚ) < (n : ℚ) - 1 := by linarith
  have hdq' : (0 : ℚ) < 3 * ((n : ℚ) - 1) ^ 2 := by positivity
  have hne : (n : ℚ) - 1 ≠ 0 := hn1q.ne'
  have hDne : (Dn : ℚ) ≠ 0 := hDn.ne'
  have e1 : 4 / (3 * ((n : ℚ) - 1) ^ 2) + (1 + 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2)) * ((x : ℚ) / Dn)
      = (4 * Dn + x * (3 * ((n : ℚ) - 1) ^ 2 + 4 * (3 * (n : ℚ) - 1))) / (3 * ((n : ℚ) - 1) ^ 2 * Dn) := by
    field_simp
  have e2 : (((num + (den - 1)) / den : ℕ) : ℚ) / Dn
      = (((num + (den - 1)) / den : ℕ) : ℚ) * (3 * ((n : ℚ) - 1) ^ 2) / (3 * ((n : ℚ) - 1) ^ 2 * Dn) := by
    field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hceilq (by positivity)

theorem piece0 : chk 5125 157319446127456 5 1001200254558325169 [(517, 1132229041894659), (1029, 579170829060607), (1541, 402512273568140), (2053, 315454069140798), (2565, 262873964024550), (3077, 227998561352615), (3589, 203043250776347), (4101, 183790087491377), (4613, 169658520083972), (5125, 157319446127456)] = true := by decide +kernel

theorem piece1 : chk 10245 101328331430552 5125 157319446127456 [(5637, 148316304368443), (6149, 139474110756364), (6661, 132475758442970), (7173, 126251264254081), (7685, 120784048613250), (8197, 116238273922131), (8709, 111936517542465), (9221, 108044373945495), (9733, 104505700367246), (10245, 101328331430552)] = true := by decide +kernel

theorem piece2 : chk 15365 80597188610588 10245 101328331430552 [(10757, 98414657493803), (11269, 95969369663955), (11781, 93785619149698), (12293, 91343178976174), (12805, 89185332795637), (13317, 87203082905377), (13829, 85446918701787), (14341, 83917389311020), (14853, 82150294131186), (15365, 80597188610588)] = true := by decide +kernel

theorem piece3 : chk 20485 69357721745831 15365 80597188610588 [(15877, 79178146505820), (16389, 77856931998205), (16901, 76698480648006), (17413, 75458085906511), (17925, 74298254618671), (18437, 73129495555836), (18949, 72250538242761), (19461, 71277077587598), (19973, 70342189114999), (20485, 69357721745831)] = true := by decide +kernel

theorem piece4 : chk 25605 62063267000375 20485 69357721745831 [(20997, 68565088205465), (21509, 67704728208075), (22021, 66876532113914), (22533, 66093672055825), (23045, 65311255638133), (23557, 64667095649990), (24069, 63883153601850), (24581, 63242983858456), (25093, 62687365222114), (25605, 62063267000375)] = true := by decide +kernel

theorem piece5 : chk 30725 56909021306438 25605 62063267000375 [(26117, 61458817824983), (26629, 60906899010754), (27141, 60282565841690), (27653, 59839138756745), (28165, 59260842678867), (28677, 58720780286460), (29189, 58244502579231), (29701, 57771256919948), (30213, 57329972485654), (30725, 56909021306438)] = true := by decide +kernel

theorem piece6 : chk 35845 52949298904378 30725 56909021306438 [(31237, 56454276408175), (31749, 56028178747255), (32261, 55638449291323), (32773, 55199784249726), (33285, 54803996883835), (33797, 54354977077671), (34309, 53993663798748), (34821, 53610448266991), (35333, 53265397929630), (35845, 52949298904378)] = true := by decide +kernel

theorem piece7 : chk 40965 49864420647662 35845 52949298904378 [(36357, 52597946993758), (36869, 52254378635976), (37381, 51911231755793), (37893, 51595073785319), (38405, 51304899618285), (38917, 51014234314103), (39429, 50692104295198), (39941, 50400819019502), (40453, 50150614668652), (40965, 49864420647662)] = true := by decide +kernel

theorem piece8 : chk 46085 47333562935790 40965 49864420647662 [(41477, 49589328489922), (41989, 49285824256420), (42501, 48977260947624), (43013, 48717625719167), (43525, 48504980688637), (44037, 48254353233623), (44549, 48008063516450), (45061, 47771053459510), (45573, 47543114026486), (46085, 47333562935790)] = true := by decide +kernel

theorem piece9 : chk 50820 45372747131321 46085 47333562935790 [(46597, 47103553347789), (47109, 46900756966414), (47621, 46668912459632), (48133, 46445391052456), (48645, 46243507035414), (49157, 46027059339415), (49669, 45809679658235), (50181, 45587272537710), (50693, 45406138890772), (50820, 45372747131321)] = true := by decide +kernel

theorem xB_ge : 2 * Dn ≤ xB * B := by decide +kernel

theorem V5_lt : 1001200254558325169 < Dn := by decide +kernel

theorem val5 : val 5 ≤ 1001200254558325169 := by
  have h9 := chk_sound 50820 45372747131321 (by decide) (by rw [show (50820 : ℕ) = B from rfl, val_B]; decide) _ _ _ piece9
  have h8 := chk_sound 46085 47333562935790 h9.1 h9.2 _ _ _ piece8
  have h7 := chk_sound 40965 49864420647662 h8.1 h8.2 _ _ _ piece7
  have h6 := chk_sound 35845 52949298904378 h7.1 h7.2 _ _ _ piece6
  have h5 := chk_sound 30725 56909021306438 h6.1 h6.2 _ _ _ piece5
  have h4 := chk_sound 25605 62063267000375 h5.1 h5.2 _ _ _ piece4
  have h3 := chk_sound 20485 69357721745831 h4.1 h4.2 _ _ _ piece3
  have h2 := chk_sound 15365 80597188610588 h3.1 h3.2 _ _ _ piece2
  have h1 := chk_sound 10245 101328331430552 h2.1 h2.2 _ _ _ piece1
  have h0 := chk_sound 5125 157319446127456 h1.1 h1.2 _ _ _ piece0
  exact h0.2

def cand (n : ℕ) : Prop := if n < B then candB n = true else cop n = true

theorem cand_of_prime {p : ℕ} (hp : p.Prime) : cand p := by
  unfold cand
  split_ifs with h
  · exact candB_of_prime hp
  · unfold cop
    have hnd : ¬ p ∣ 2310 := by
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      unfold B at h
      omega
    have := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
    simpa [Nat.Coprime] using this

theorem u_B : u B = B := by simp [u, cnt]

theorem u_pos {n : ℕ} (hn : B ≤ n) : 0 < u n := by
  have := (u_bounds hn).1
  have : (50820 : ℚ) ≤ n := by exact_mod_cast hn
  linarith

theorem Dn_pos : (0 : ℚ) < Dn := by unfold Dn; positivity

theorem R_nonneg (n : ℕ) : 0 ≤ R n := by
  unfold R
  split_ifs with h
  · exact div_nonneg (Nat.cast_nonneg _) Dn_pos.le
  · exact div_nonneg (by norm_num) (u_pos (by omega)).le

theorem R_B_le : R B ≤ (val B : ℚ) / Dn := by
  have hB : ¬ B < B := lt_irrefl _
  unfold R
  rw [if_neg hB, u_B, val_B]
  have h := xB_ge
  have hq : (2 : ℚ) * Dn ≤ (xB : ℚ) * B := by exact_mod_cast h
  have hBp : (0 : ℚ) < B := by unfold B; norm_num
  rw [div_le_div_iff₀ hBp Dn_pos]
  linarith

theorem R_below_succ {n : ℕ} (h : n + 1 < B + 1) : R (n + 1) ≤ (val (n + 1) : ℚ) / Dn := by
  by_cases h1 : n + 1 < B
  · unfold R; rw [if_pos h1]
  · have : n + 1 = B := by omega
    rw [this]; exact R_B_le

theorem g_nonneg (n : ℕ) (hn : 5 ≤ n) :
    0 ≤ 1 + 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2) := by
  have : (5 : ℚ) ≤ n := by exact_mod_cast hn
  have : 0 ≤ 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2) := by
    apply div_nonneg <;> nlinarith
  linarith

theorem R_step (n : ℕ) (hn : 5 ≤ n) (hc : cand n) :
    4 / (3 * ((n : ℚ) - 1) ^ 2) + (1 + 4 * (3 * (n : ℚ) - 1) / (3 * ((n : ℚ) - 1) ^ 2)) * R (n + 1)
      ≤ R n := by
  by_cases h : n < B
  · unfold cand at hc
    rw [if_pos h] at hc
    have hR : R n = (val n : ℚ) / Dn := by unfold R; rw [if_pos h]
    rw [hR, val_succ h]
    have h1 := R_below_succ (n := n) (by omega)
    have h2 := stepN_ge n (val (n + 1)) hn hc
    have h3 := mul_le_mul_of_nonneg_left h1 (g_nonneg n hn)
    linarith
  · unfold cand at hc
    rw [if_neg h] at hc
    have hB : B ≤ n := by omega
    have hR : R n = 2 / u n := by unfold R; rw [if_neg h]
    have hR1 : R (n + 1) = 2 / (u n + 77 / 16) := by
      unfold R; rw [if_neg (by omega), u_succ hB, if_pos hc]
    rw [hR, hR1]
    obtain ⟨h0, h1⟩ := u_bounds hB
    have hnq : (50820 : ℚ) ≤ n := by exact_mod_cast hB
    exact tail_ineq n (u n) hnq h1 h0

theorem R_mono (n : ℕ) (hn : 5 ≤ n) : R (n + 1) ≤ R n := by
  by_cases h : n < B
  · have hR : R n = (val n : ℚ) / Dn := by unfold R; rw [if_pos h]
    rw [hR, val_succ h]
    have h1 := R_below_succ (n := n) (by omega)
    have h2 : (val (n + 1) : ℚ) ≤ stepN n (val (n + 1)) := by exact_mod_cast le_stepN _ _ hn
    have h3 := div_le_div_of_nonneg_right h2 Dn_pos.le
    linarith
  · have hB : B ≤ n := by omega
    have hR : R n = 2 / u n := by unfold R; rw [if_neg h]
    have hR1 : R (n + 1) = 2 / u (n + 1) := by unfold R; rw [if_neg (by omega)]
    rw [hR, hR1, u_succ hB]
    have hu := u_pos hB
    split_ifs
    · apply div_le_div_of_nonneg_left (by norm_num) hu (by linarith)
    · simp

theorem main : ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime ∧ 5 ≤ p) →
    (ps.foldl F (1, 1, 0)).2.2 < 1 := by
  intro ps hpw hps
  have h := fold_le R cand (fun n _ => R_nonneg n) R_mono R_step ps 5 (1, 1, 0) le_rfl hpw
    (fun p hp => ⟨(hps p hp).2, cand_of_prime (hps p hp).1⟩) (by norm_num)
  have h5 : R 5 = (val 5 : ℚ) / Dn := by unfold R; rw [if_pos (by unfold B; norm_num)]
  have hv := val5
  have hlt := V5_lt
  have hvq : (val 5 : ℚ) < Dn := by
    have : val 5 < Dn := lt_of_le_of_lt hv hlt
    exact_mod_cast this
  have hR5 : R 5 < 1 := by
    rw [h5, div_lt_one Dn_pos]
    exact hvq
  simp only at h
  linarith


end E19Erdos7Eta

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R1_H1_R1_H2_R1.H2 := by
  intro ps hps hpr
  exact E19Erdos7Eta.main ps hps hpr

