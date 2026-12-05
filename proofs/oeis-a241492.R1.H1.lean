import OMAReductions.R_oeis_a241492_R1
import Mathlib

-- Step oeis-a241492.R1.H1: for each prime 7 < p <= 1000 an explicit k; k(k+1) is shown to be a primitive root by Fermat and by checking g^((p-1)/q) /= 1 for every prime q dividing p - 1 (kernel arithmetic). Checked in 3 kernel chunks.

namespace OMAHelp_np
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, m => if n < m * m then true else if n % m = 0 then false else noDiv n f (m + 1)
lemma noDiv_spec (n : ℕ) : ∀ f m, noDiv n f m = true → n < (m + f) * (m + f) →
    ∀ d, m ≤ d → d * d ≤ n → ¬ d ∣ n := by
  intro f
  induction f with
  | zero =>
    intro m _ h d hd hdd _
    have : m * m ≤ d * d := Nat.mul_le_mul hd hd
    simp at h
    omega
  | succ f ih =>
    intro m hnd h d hd hdd hdvd
    simp only [noDiv] at hnd
    by_cases h1 : n < m * m
    · have : m * m ≤ d * d := Nat.mul_le_mul hd hd
      omega
    · rw [if_neg h1] at hnd
      by_cases h2 : n % m = 0
      · rw [if_pos h2] at hnd; exact Bool.noConfusion hnd
      · rw [if_neg h2] at hnd
        rcases Nat.eq_or_lt_of_le hd with h3 | h3
        · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (m + 1) hnd (by rw [show m + 1 + f = m + (f + 1) by omega]; exact h) d h3 hdd hdvd
def isP (n : ℕ) : Bool := decide (2 ≤ n) && noDiv n n 2
lemma prime_of_isP {n : ℕ} (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hpr := Nat.minFac_prime (show n ≠ 1 by omega)
  refine noDiv_spec n n 2 h (by nlinarith) n.minFac hpr.two_le (by rw [← sq]; exact hsq) (Nat.minFac_dvd n)
lemma noDiv_of_prime {n : ℕ} (hp : n.Prime) : ∀ f m, 2 ≤ m → noDiv n f m = true := by
  intro f
  induction f with
  | zero => intro m _; rfl
  | succ f ih =>
    intro m hm
    simp only [noDiv]
    by_cases h1 : n < m * m
    · rw [if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : n % m = 0
      · exfalso
        have hmn : m < n := by nlinarith
        rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero h2) with h | h <;> omega
      · rw [if_neg h2]; exact ih (m + 1) (by omega)
lemma isP_of_prime {n : ℕ} (hp : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDiv_of_prime hp n 2 le_rfl⟩
lemma prime_iff_isP (n : ℕ) : n.Prime ↔ isP n = true := ⟨isP_of_prime, prime_of_isP⟩
end OMAHelp_np
namespace OMAHelp_np
lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this
end OMAHelp_np

namespace OMAHelp_af
def allFrom {α : Type} (P : ℕ → α → Bool) : ℕ → List α → Bool
  | _, [] => true
  | n, a :: l => P n a && allFrom P (n + 1) l
lemma allFrom_spec {α : Type} (P : ℕ → α → Bool) : ∀ (l : List α) (n : ℕ),
    allFrom P n l = true → ∀ i < l.length, ∃ a, P (n + i) a = true
  | [], n, _, i, hi => absurd hi (by simp)
  | a :: l, n, h, i, hi => by
    simp only [allFrom, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨a, by simpa using h.1⟩
    · obtain ⟨b, hb⟩ := allFrom_spec P l (n + 1) h.2 i (by simpa using hi)
      exact ⟨b, by rwa [show n + (i + 1) = n + 1 + i by omega]⟩
end OMAHelp_af

namespace OMAHelp_lem
lemma tri_le (z : ℕ) : z ≤ z * (z + 1) / 2 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · nlinarith
lemma tet_le (z : ℕ) : z ≤ z * (z + 1) * (z + 2) / 6 := by
  apply (Nat.le_div_iff_mul_le (by norm_num)).mpr
  rcases Nat.eq_zero_or_pos z with rfl | h
  · simp
  · have : 6 ≤ (z + 1) * (z + 2) := by nlinarith
    nlinarith
lemma hex_le (x : ℕ) (hx : 0 < x) : x ≤ x * (2 * x - 1) := by
  have : 1 ≤ 2 * x - 1 := by omega
  nlinarith
lemma tot_sq (y : ℕ) : y ≤ Nat.totient (y ^ 2) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  have e : Nat.totient (y * y) = Nat.totient y * y := by
    rw [mul_assoc] at h; exact Nat.eq_of_mul_eq_mul_left hp h
  rw [sq, e]; nlinarith
def tf (x : ℕ) : ℕ := if x = 1 then 1 else x * (x - 1)
lemma tot_tf (x : ℕ) (h : x = 1 ∨ x.Prime) : Nat.totient (x ^ 2) = tf x := by
  rcases h with rfl | hp
  · simp [tf]
  · rw [Nat.totient_prime_pow hp (by norm_num), tf, if_neg hp.one_lt.ne']
    simp
end OMAHelp_lem
namespace OMAHelp_lem
lemma tot_sq_eq (y : ℕ) : Nat.totient (y ^ 2) = y * Nat.totient y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  have h := Nat.totient_gcd_mul_totient_mul y y
  rw [Nat.gcd_self] at h
  have hp : 0 < Nat.totient y := Nat.totient_pos.mpr hy
  rw [mul_assoc] at h
  rw [sq, Nat.eq_of_mul_eq_mul_left hp h, mul_comm]
end OMAHelp_lem

namespace OMAHelp_pr
lemma prim_of (p g : ℕ) (hp : p.Prime) (hg : g % p ≠ 0)
    (h : ∀ q < p, (p - 1) % q = 0 → q.Prime → g ^ ((p - 1) / q) % p ≠ 1 % p) :
    orderOf (g : ZMod p) = p - 1 := by
  have := Fact.mk hp
  have h2 := hp.two_le
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · apply ZMod.pow_card_sub_one_eq_one
    intro h0
    apply hg
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff g p).mp h0)
  · intro q hq hdvd h1
    have hq' : q < p := by have := Nat.le_of_dvd (by omega) hdvd; omega
    apply h q hq' (Nat.mod_eq_zero_of_dvd hdvd) hq
    rw [← Nat.cast_pow] at h1
    exact (ZMod.natCast_eq_natCast_iff' (g ^ ((p - 1) / q)) 1 p).mp (by rw [h1, Nat.cast_one])
lemma inv_of (p k v : ℕ) (hp : p.Prime) (h : k * v % p = 1 % p) : ((k : ZMod p)⁻¹) = (v : ZMod p) := by
  have := Fact.mk hp
  have h2 := hp.two_le
  apply inv_eq_of_mul_eq_one_right
  rw [← Nat.cast_mul, ← Nat.cast_one]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
end OMAHelp_pr

namespace OMAHelp_w
open OMAHelp_np OMAHelp_lem
def PP : ℕ → ℕ → Bool := fun n k => decide (7 < n → isP n = true → k * (k + 1) < n ∧ ((k * (k + 1)) % n ≠ 0 ∧ ∀ q < n, (n - 1) % q = 0 → isP q = true → (k * (k + 1)) ^ ((n - 1) / q) % n ≠ 1 % n))
def L0 : List (ℕ) := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 10, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
def L1 : List (ℕ) := [0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 4, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 7, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def L2 : List (ℕ) := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 10, 0, 0, 0]
end OMAHelp_w

open OMAHelp_np OMAHelp_af OMAHelp_lem OMAHelp_w in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a241492_R1.H1 := by
  have c0 := allFrom_spec PP L0 0 (by decide +kernel)
  have c1 := allFrom_spec PP L1 400 (by decide +kernel)
  have c2 := allFrom_spec PP L2 787 (by decide +kernel)
  have key : ∀ n < 1001, ∃ w : ℕ, PP n w = true := by
    intro n hn
    by_cases h0 : n < 400
    · obtain ⟨w, hw⟩ := c0 (n - 0) (by rw [show L0.length = 400 from rfl]; omega)
      rw [show 0 + (n - 0) = n by omega] at hw
      exact ⟨w, hw⟩
    by_cases h1 : n < 787
    · obtain ⟨w, hw⟩ := c1 (n - 400) (by rw [show L1.length = 387 from rfl]; omega)
      rw [show 400 + (n - 400) = n by omega] at hw
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := c2 (n - 787) (by rw [show L2.length = 214 from rfl]; omega)
      rw [show 787 + (n - 787) = n by omega] at hw
      exact ⟨w, hw⟩
  intro p hp hpp h7
  obtain ⟨k, hw⟩ := key p (by omega)
  simp only [PP, decide_eq_true_eq] at hw
  obtain ⟨a, b, c⟩ := hw h7 (isP_of_prime hpp)
  exact ⟨k, a, OMAHelp_pr.prim_of p _ hpp b (fun q hq h1 h2 => c q hq h1 (isP_of_prime h2))⟩
