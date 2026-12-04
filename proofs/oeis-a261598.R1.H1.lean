import OMAReductions.R_oeis_a261598_R1
import Mathlib

-- Step oeis-a261598.R1.H1: for 3329 < n <= 8000 the kernel walks the Fibonacci numbers and finds a zero base-60 digit of F(n) (structural digit walk, in chunks of 300).

namespace OMAHelp_dg

/-- Scan the low-order base-`b` digits of `x` (at most `f` of them), erasing each digit seen
from the list `t`; succeed once `t` is empty. -/
def scanL (b : ℕ) (t : List ℕ) (x : ℕ) : ℕ → Bool
  | 0 => t.isEmpty
  | f + 1 => if t.isEmpty then true else if x = 0 then false else scanL b (t.erase (x % b)) (x / b) f

lemma scanL_spec (b : ℕ) (hb : 1 < b) : ∀ f t x, scanL b t x f = true → ∀ d ∈ t, d ∈ Nat.digits b x := by
  intro f
  induction f with
  | zero =>
    intro t x h d hd
    simp only [scanL, List.isEmpty_iff] at h
    subst h
    simp at hd
  | succ f ih =>
    intro t x h d hd
    simp only [scanL] at h
    split_ifs at h with h1 h2
    · rw [List.isEmpty_iff] at h1
      subst h1
      simp at hd
    · rw [Nat.digits_def' hb (Nat.pos_of_ne_zero h2)]
      by_cases hdx : d = x % b
      · subst hdx
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ _ h d ((List.mem_erase_of_ne hdx).2 hd))

lemma ext_range (Q : ℕ → Prop) (a C : ℕ) (h1 : ∀ n < a, Q n) (h2 : ∀ i < C, Q (a + i)) :
    ∀ n < a + C, Q n := by
  intro n hn
  by_cases h : n < a
  · exact h1 n h
  · have := h2 (n - a) (by omega)
    rwa [show a + (n - a) = n by omega] at this

end OMAHelp_dg

namespace OMAHelp_fw
open OMAHelp_dg

/-- Walk `c` consecutive Fibonacci pairs, checking for a zero base-60 digit at each. -/
def fibWalk (x y : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => scanL 60 [0] x 2000 && fibWalk y (x + y) c

lemma fibWalk_spec : ∀ c a, fibWalk (Nat.fib a) (Nat.fib (a + 1)) c = true →
    ∀ i < c, scanL 60 [0] (Nat.fib (a + i)) 2000 = true := by
  intro c
  induction c with
  | zero => intro a _ i hi; omega
  | succ c ih =>
    intro a h i hi
    simp only [fibWalk, Bool.and_eq_true] at h
    rcases i with _ | j
    · simpa using h.1
    · have h2 : Nat.fib a + Nat.fib (a + 1) = Nat.fib (a + 1 + 1) := by
        rw [Nat.fib_add_two]
      rw [h2] at h
      have := ih (a + 1) h.2 j (by omega)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this

end OMAHelp_fw

namespace OMAHelp_ck

open OMAHelp_dg OMAHelp_fw

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : fibWalk (Nat.fib 3330) (Nat.fib (3330 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : fibWalk (Nat.fib 3630) (Nat.fib (3630 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : fibWalk (Nat.fib 3930) (Nat.fib (3930 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : fibWalk (Nat.fib 4230) (Nat.fib (4230 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : fibWalk (Nat.fib 4530) (Nat.fib (4530 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : fibWalk (Nat.fib 4830) (Nat.fib (4830 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : fibWalk (Nat.fib 5130) (Nat.fib (5130 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : fibWalk (Nat.fib 5430) (Nat.fib (5430 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : fibWalk (Nat.fib 5730) (Nat.fib (5730 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck10 : fibWalk (Nat.fib 6030) (Nat.fib (6030 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck11 : fibWalk (Nat.fib 6330) (Nat.fib (6330 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck12 : fibWalk (Nat.fib 6630) (Nat.fib (6630 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck13 : fibWalk (Nat.fib 6930) (Nat.fib (6930 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck14 : fibWalk (Nat.fib 7230) (Nat.fib (7230 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck15 : fibWalk (Nat.fib 7530) (Nat.fib (7530 + 1)) 300 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck16 : fibWalk (Nat.fib 7830) (Nat.fib (7830 + 1)) 171 = true := by decide +kernel

end OMAHelp_ck

open OMAHelp_dg OMAHelp_fw in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a261598_R1.H1 := by
  have c0 := fibWalk_spec 300 3330 OMAHelp_ck.ck1
  have c1 := fibWalk_spec 300 3630 OMAHelp_ck.ck2
  have c2 := fibWalk_spec 300 3930 OMAHelp_ck.ck3
  have c3 := fibWalk_spec 300 4230 OMAHelp_ck.ck4
  have c4 := fibWalk_spec 300 4530 OMAHelp_ck.ck5
  have c5 := fibWalk_spec 300 4830 OMAHelp_ck.ck6
  have c6 := fibWalk_spec 300 5130 OMAHelp_ck.ck7
  have c7 := fibWalk_spec 300 5430 OMAHelp_ck.ck8
  have c8 := fibWalk_spec 300 5730 OMAHelp_ck.ck9
  have c9 := fibWalk_spec 300 6030 OMAHelp_ck.ck10
  have c10 := fibWalk_spec 300 6330 OMAHelp_ck.ck11
  have c11 := fibWalk_spec 300 6630 OMAHelp_ck.ck12
  have c12 := fibWalk_spec 300 6930 OMAHelp_ck.ck13
  have c13 := fibWalk_spec 300 7230 OMAHelp_ck.ck14
  have c14 := fibWalk_spec 300 7530 OMAHelp_ck.ck15
  have c15 := fibWalk_spec 171 7830 OMAHelp_ck.ck16
  have key : ∀ n, 3329 < n → n ≤ 8000 → scanL 60 [0] (Nat.fib n) 2000 = true := by
    intro n h1 h2
    by_cases g0 : n < 3630
    · have := c0 (n - 3330) (by omega)
      rwa [show 3330 + (n - 3330) = n by omega] at this
    by_cases g1 : n < 3930
    · have := c1 (n - 3630) (by omega)
      rwa [show 3630 + (n - 3630) = n by omega] at this
    by_cases g2 : n < 4230
    · have := c2 (n - 3930) (by omega)
      rwa [show 3930 + (n - 3930) = n by omega] at this
    by_cases g3 : n < 4530
    · have := c3 (n - 4230) (by omega)
      rwa [show 4230 + (n - 4230) = n by omega] at this
    by_cases g4 : n < 4830
    · have := c4 (n - 4530) (by omega)
      rwa [show 4530 + (n - 4530) = n by omega] at this
    by_cases g5 : n < 5130
    · have := c5 (n - 4830) (by omega)
      rwa [show 4830 + (n - 4830) = n by omega] at this
    by_cases g6 : n < 5430
    · have := c6 (n - 5130) (by omega)
      rwa [show 5130 + (n - 5130) = n by omega] at this
    by_cases g7 : n < 5730
    · have := c7 (n - 5430) (by omega)
      rwa [show 5430 + (n - 5430) = n by omega] at this
    by_cases g8 : n < 6030
    · have := c8 (n - 5730) (by omega)
      rwa [show 5730 + (n - 5730) = n by omega] at this
    by_cases g9 : n < 6330
    · have := c9 (n - 6030) (by omega)
      rwa [show 6030 + (n - 6030) = n by omega] at this
    by_cases g10 : n < 6630
    · have := c10 (n - 6330) (by omega)
      rwa [show 6330 + (n - 6330) = n by omega] at this
    by_cases g11 : n < 6930
    · have := c11 (n - 6630) (by omega)
      rwa [show 6630 + (n - 6630) = n by omega] at this
    by_cases g12 : n < 7230
    · have := c12 (n - 6930) (by omega)
      rwa [show 6930 + (n - 6930) = n by omega] at this
    by_cases g13 : n < 7530
    · have := c13 (n - 7230) (by omega)
      rwa [show 7230 + (n - 7230) = n by omega] at this
    by_cases g14 : n < 7830
    · have := c14 (n - 7530) (by omega)
      rwa [show 7530 + (n - 7530) = n by omega] at this
    by_cases g15 : n < 8001
    · have := c15 (n - 7830) (by omega)
      rwa [show 7830 + (n - 7830) = n by omega] at this
    omega
  intro n h1 h2
  have hz : 0 ∈ Nat.digits 60 (Nat.fib n) :=
    scanL_spec 60 (by norm_num) 2000 [0] _ (key n h1 h2) 0 List.mem_cons_self
  simp only [OMA.S_oeis_a261598.digitProduct]
  split_ifs
  · rfl
  · exact List.prod_eq_zero hz
