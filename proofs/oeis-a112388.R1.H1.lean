import OMAReductions.R_oeis_a112388_R1
import Mathlib

-- Step oeis-a112388.R1.H1: for 168 < n <= 10168 the kernel sees every decimal digit among the last 200 digits of 2^n (structural digit walk, in chunks).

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

namespace OMAHelp_ck

open OMAHelp_dg

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck1 : ∀ i < 169, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (169 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (869 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (1569 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (2269 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (2969 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (3669 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (4369 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (5069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck10 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (5769 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck11 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (6469 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck12 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (7169 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck13 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (7869 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck14 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (8569 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck15 : ∀ i < 700, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (9269 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck16 : ∀ i < 200, ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) (9969 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_dg in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a112388_R1.H1 := by
  have r0 : ∀ n < 0, (fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 0 169 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 169 700 r1 OMAHelp_ck.ck2
  have r3 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 869 700 r2 OMAHelp_ck.ck3
  have r4 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 1569 700 r3 OMAHelp_ck.ck4
  have r5 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 2269 700 r4 OMAHelp_ck.ck5
  have r6 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 2969 700 r5 OMAHelp_ck.ck6
  have r7 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 3669 700 r6 OMAHelp_ck.ck7
  have r8 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 4369 700 r7 OMAHelp_ck.ck8
  have r9 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 5069 700 r8 OMAHelp_ck.ck9
  have r10 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 5769 700 r9 OMAHelp_ck.ck10
  have r11 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 6469 700 r10 OMAHelp_ck.ck11
  have r12 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 7169 700 r11 OMAHelp_ck.ck12
  have r13 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 7869 700 r12 OMAHelp_ck.ck13
  have r14 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 8569 700 r13 OMAHelp_ck.ck14
  have r15 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 9269 700 r14 OMAHelp_ck.ck15
  have r16 := ext_range ((fun n => 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true)) 9969 200 r15 OMAHelp_ck.ck16
  have key : ∀ n < 10169, 168 < n → scanL 10 (List.range 10) (2 ^ n) 200 = true := fun n hn => r16 n (by omega)
  intro n h1 h2 d hd
  exact scanL_spec 10 (by norm_num) 200 (List.range 10) _ (key n (by omega) h1) d (List.mem_range.2 hd)
