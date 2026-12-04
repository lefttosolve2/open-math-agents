import OMAReductions.R_oeis_a305931_R1
import Mathlib

-- Step oeis-a305931.R1.H1: for 68 < k <= 50000 the kernel finds a zero among the last 200 decimal digits of 3^k (structural digit walk, in chunks).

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
theorem ck1 : ∀ i < 69, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (0 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck2 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (69 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck3 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (2069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck4 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (4069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck5 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (6069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck6 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (8069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck7 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (10069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck8 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (12069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck9 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (14069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck10 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (16069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck11 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (18069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck12 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (20069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck13 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (22069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck14 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (24069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck15 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (26069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck16 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (28069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck17 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (30069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck18 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (32069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck19 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (34069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck20 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (36069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck21 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (38069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck22 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (40069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck23 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (42069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck24 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (44069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck25 : ∀ i < 2000, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (46069 + i) := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem ck26 : ∀ i < 1932, ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) (48069 + i) := by decide +kernel

end OMAHelp_ck

open OMAHelp_dg in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 2048 in
theorem OMA.solution : OMA.R_oeis_a305931_R1.H1 := by
  have r0 : ∀ n < 0, (fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true) n := fun n h => absurd h (by omega)
  have r1 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 0 69 r0 OMAHelp_ck.ck1
  have r2 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 69 2000 r1 OMAHelp_ck.ck2
  have r3 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 2069 2000 r2 OMAHelp_ck.ck3
  have r4 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 4069 2000 r3 OMAHelp_ck.ck4
  have r5 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 6069 2000 r4 OMAHelp_ck.ck5
  have r6 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 8069 2000 r5 OMAHelp_ck.ck6
  have r7 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 10069 2000 r6 OMAHelp_ck.ck7
  have r8 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 12069 2000 r7 OMAHelp_ck.ck8
  have r9 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 14069 2000 r8 OMAHelp_ck.ck9
  have r10 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 16069 2000 r9 OMAHelp_ck.ck10
  have r11 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 18069 2000 r10 OMAHelp_ck.ck11
  have r12 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 20069 2000 r11 OMAHelp_ck.ck12
  have r13 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 22069 2000 r12 OMAHelp_ck.ck13
  have r14 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 24069 2000 r13 OMAHelp_ck.ck14
  have r15 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 26069 2000 r14 OMAHelp_ck.ck15
  have r16 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 28069 2000 r15 OMAHelp_ck.ck16
  have r17 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 30069 2000 r16 OMAHelp_ck.ck17
  have r18 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 32069 2000 r17 OMAHelp_ck.ck18
  have r19 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 34069 2000 r18 OMAHelp_ck.ck19
  have r20 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 36069 2000 r19 OMAHelp_ck.ck20
  have r21 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 38069 2000 r20 OMAHelp_ck.ck21
  have r22 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 40069 2000 r21 OMAHelp_ck.ck22
  have r23 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 42069 2000 r22 OMAHelp_ck.ck23
  have r24 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 44069 2000 r23 OMAHelp_ck.ck24
  have r25 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 46069 2000 r24 OMAHelp_ck.ck25
  have r26 := ext_range ((fun k => 68 < k → scanL 10 [0] (3 ^ k) 200 = true)) 48069 1932 r25 OMAHelp_ck.ck26
  have key : ∀ k < 50001, 68 < k → scanL 10 [0] (3 ^ k) 200 = true := fun n hn => r26 n (by omega)
  intro k h1 h2
  exact scanL_spec 10 (by norm_num) 200 [0] _ (key k (by omega) h1) 0 List.mem_cons_self
