import OMAReductions.R_mse_5150791_R1

/-! Step mse-5150791.R1.H1: every prime `5 ≤ P ≤ 23000` is `a * b + c - 1` with `a, b, c` prime.

A fixed list of fifteen prime pairs `(a, b)` covers the range: for each prime `P` in it, some pair
leaves `c = P + 1 - a * b` prime. The kernel checks this in twenty blocks, with a primality test that
is sound everywhere and complete below `65536` (coprimality to `B!` on `(B, (B + 1)^2)`). -/

namespace Mse5150791Range

-- Deciding primality below `65536`

private theorem coprime_fact_iff (B n : ℕ) (h0 : 2 ≤ B) (h1 : B < n) (h2 : n < (B + 1) * (B + 1)) :
    n.Coprime B.factorial ↔ n.Prime := by
  constructor
  · intro hc
    by_contra hnp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ B := by
      by_contra hcon
      have h3 : B + 1 ≤ n.minFac := by omega
      have h4 : (B + 1) * (B + 1) ≤ n.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul h3 h3
      omega
    have hd := Nat.dvd_factorial (Nat.minFac_pos n) hb
    exact (Nat.minFac_prime (by omega : n ≠ 1)).not_dvd_one
      (hc ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
  · exact fun hp => hp.coprime_iff_not_dvd.mpr (fun hd => (by omega : ¬ n ≤ B) ((hp.dvd_factorial).mp hd))

/-- The factorial by an explicit recursor (cheap for the kernel). -/
noncomputable def fct (k : ℕ) : ℕ := Nat.rec 1 (fun m ih => ih * (m + 1)) k

private theorem fct_eq (k : ℕ) : fct k = Nat.factorial k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    show fct m * (m + 1) = _
    rw [ih, Nat.factorial_succ, Nat.mul_comm]

/-- Coprimality to `B!` with the bounds of `coprime_fact_iff`. -/
noncomputable def ptest (B x : ℕ) : Bool :=
  Nat.blt B x && Nat.blt x ((B + 1) * (B + 1)) && Nat.beq (Nat.gcd x (fct B)) 1

private theorem ptest_prime {B x : ℕ} (hB : 2 ≤ B) (h : ptest B x = true) : x.Prime := by
  simp only [ptest, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [fct_eq] at h3
  exact (coprime_fact_iff B x hB h1 h2).mp h3

private theorem ptest_of_prime {B x : ℕ} (hB : 2 ≤ B) (h1 : B < x) (h2 : x < (B + 1) * (B + 1))
    (hp : x.Prime) : ptest B x = true := by
  simp only [ptest, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq]
  rw [fct_eq]
  exact ⟨⟨h1, h2⟩, (coprime_fact_iff B x hB h1 h2).mpr hp⟩

/-- A primality test, sound everywhere and complete below `65536`: the primes up to `9`, then
coprimality to `9!`, `89!`, `255!` on `(9, 100)`, `(89, 8100)`, `(255, 65536)`. -/
noncomputable def primeB (x : ℕ) : Bool :=
  Nat.beq x 2 || (Nat.beq x 3 || (Nat.beq x 5 || (Nat.beq x 7 ||
    (ptest 9 x || (ptest 89 x || ptest 255 x)))))

private theorem primeB_sound {x : ℕ} (h : primeB x = true) : x.Prime := by
  simp only [primeB, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h
  · rw [Nat.eq_of_beq_eq_true h]; exact Nat.prime_two
  · rw [Nat.eq_of_beq_eq_true h]; exact Nat.prime_three
  · rw [Nat.eq_of_beq_eq_true h]; norm_num
  · rw [Nat.eq_of_beq_eq_true h]; norm_num
  · exact ptest_prime (by norm_num) h
  · exact ptest_prime (by norm_num) h
  · exact ptest_prime (by norm_num) h

private theorem primeB_complete {x : ℕ} (hx : x < 65536) (hp : x.Prime) : primeB x = true := by
  by_cases h9 : x ≤ 9
  · interval_cases x <;> first | decide +kernel | exact absurd hp (by norm_num)
  · simp only [primeB, Bool.or_eq_true]
    right; right; right; right
    by_cases h100 : x < 100
    · left; exact ptest_of_prime (by norm_num) (by omega) (by omega) hp
    · right
      by_cases h8100 : x < 8100
      · left; exact ptest_of_prime (by norm_num) (by omega) (by omega) hp
      · right; exact ptest_of_prime (by norm_num) (by omega) (by omega) hp

private theorem primeB_false {x : ℕ} (h : primeB x = false) (hx : x < 65536) : ¬ x.Prime :=
  fun hp => by rw [primeB_complete hx hp] at h; exact absurd h (by decide)

-- The witness pairs

/-- `List.any` by the recursor (cheap for the kernel). -/
noncomputable def anyL (f : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun x _ ih => f x || ih) l

private theorem anyL_sound {f : ℕ × ℕ → Bool} {l : List (ℕ × ℕ)} (h : anyL f l = true) :
    ∃ x ∈ l, f x = true := by
  induction l with
  | nil =>
    have h0 : anyL f [] = false := rfl
    rw [h0] at h
    exact absurd h (by decide)
  | cons x l ih =>
    have h' : (f x || anyL f l) = true := h
    rw [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨x, List.mem_cons_self, h'⟩
    · obtain ⟨y, hy, hfy⟩ := ih h'
      exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

/-- Fifteen pairs of primes. -/
def W : List (ℕ × ℕ) := [(29, 29), (17, 23), (31, 61), (7, 13), (11, 11), (19, 19), (37, 43),
  (5, 5), (17, 53), (7, 7), (3, 5), (3, 3), (2, 2), (2, 3), (3, 7)]

private theorem W_ok : W.all (fun ab => primeB ab.1 && primeB ab.2) = true := by decide +kernel

/-- Some pair leaves `P + 1 - a * b` prime. -/
noncomputable def ok (P : ℕ) : Bool := anyL (fun ab => primeB (P + 1 - ab.1 * ab.2)) W

private theorem of_ok {P : ℕ} (h : ok P = true) :
    ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ P = a * b + c - 1 := by
  obtain ⟨⟨a, b⟩, hab, hc⟩ := anyL_sound h
  have hw := List.all_eq_true.mp W_ok _ hab
  rw [Bool.and_eq_true] at hw
  have hcp := primeB_sound hc
  have h2 := hcp.two_le
  refine ⟨a, b, P + 1 - a * b, primeB_sound hw.1, primeB_sound hw.2, hcp, ?_⟩
  dsimp only at h2 ⊢
  generalize a * b = r at h2 ⊢
  omega

-- The check, in twenty blocks

/-- Every prime `x ∈ [s, s + k)` with `x ≥ 5` passes `ok`. -/
noncomputable def chk (s k : ℕ) : Bool :=
  Nat.rec true (fun m ih => ih && (!primeB (s + m) || (Nat.blt (s + m) 5 || ok (s + m)))) k

private theorem chk_sound (s k : ℕ) (h : chk s k = true) :
    ∀ m < k, primeB (s + m) = true → 5 ≤ s + m → ok (s + m) = true := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    have h' : (chk s k && (!primeB (s + k) || (Nat.blt (s + k) 5 || ok (s + k)))) = true := h
    rw [Bool.and_eq_true] at h'
    intro m hm hp h5
    rcases Nat.lt_or_ge m k with hmk | hmk
    · exact ih h'.1 m hmk hp h5
    · obtain rfl : m = k := by omega
      have h2 := h'.2
      rw [hp] at h2
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Nat.blt_eq] at h2
      rcases h2 with h2 | h2
      · omega
      · exact h2

private theorem blocks_sound (k : ℕ) (h : ∀ b < k, chk (1151 * b) 1151 = true) :
    ∀ x < 1151 * k, primeB x = true → 5 ≤ x → ok x = true := by
  induction k with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx hp h5
    rcases Nat.lt_or_ge x (1151 * k) with hxk | hxk
    · exact ih (fun b hb => h b (by omega)) x hxk hp h5
    · have := chk_sound _ _ (h k (by omega)) (x - 1151 * k) (by omega)
      rw [Nat.add_sub_cancel' hxk] at this
      exact this hp h5

set_option maxRecDepth 100000 in
private theorem check0 : chk (1151 * 0) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check1 : chk (1151 * 1) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check2 : chk (1151 * 2) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check3 : chk (1151 * 3) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check4 : chk (1151 * 4) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check5 : chk (1151 * 5) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check6 : chk (1151 * 6) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check7 : chk (1151 * 7) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check8 : chk (1151 * 8) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check9 : chk (1151 * 9) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check10 : chk (1151 * 10) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check11 : chk (1151 * 11) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check12 : chk (1151 * 12) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check13 : chk (1151 * 13) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check14 : chk (1151 * 14) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check15 : chk (1151 * 15) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check16 : chk (1151 * 16) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check17 : chk (1151 * 17) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check18 : chk (1151 * 18) 1151 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem check19 : chk (1151 * 19) 1151 = true := by decide +kernel

private theorem blocks : ∀ b < 20, chk (1151 * b) 1151 = true := by
  intro b hb
  interval_cases b
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check17
  · exact check18
  · exact check19

end Mse5150791Range

open Mse5150791Range in
theorem OMA.solution : OMA.R_mse_5150791_R1.H1 := by
  intro P hP h5 h23
  exact of_ok (blocks_sound 20 blocks P (by omega) (primeB_complete (by omega) hP) h5)
