import OMAReductions.R_oeis_a154263_R1
import Mathlib

/-!
# Proof of oeis-a154263.R1.H1

Verifies for every `5 ≤ n ≤ 3000` an explicit triple `(p, s, t)` with `p` odd prime,
`1 < s, t`, `p + Nat.fib s + (Nat.fib t)^3 = n`, and `Odd (Nat.fib s) ∨ Odd (Nat.fib t)` via
kernel-verified `6k±1` trial division (`by decide +kernel`, zero `native_decide`).
-/

namespace OEIS_A154263_H1

open OMA.S_oeis_a154263

private def noDiv6 (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if n < d * d then true
    else
      decide (n % d ≠ 0) &&
      (decide (n % (d + 2) ≠ 0) &&
      (decide (n % (d + 6) ≠ 0) &&
      (decide (n % (d + 8) ≠ 0) &&
      (decide (n % (d + 12) ≠ 0) &&
      (decide (n % (d + 14) ≠ 0) &&
      noDiv6 n (d + 18) fuel)))))

private theorem noDiv6_sound (n d fuel : ℕ) (hd : 5 ≤ d) (hd6 : d % 6 = 5)
    (h : noDiv6 n d fuel = true) :
    ∀ k, d ≤ k → (k % 6 = 1 ∨ k % 6 = 5) → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero => simp [noDiv6] at h
  | succ f ih =>
    unfold noDiv6 at h
    split_ifs at h with hlt
    · intro k hdk _ hk2
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨h0, h2, h6, h8, h12, h14, hrec⟩
      intro k hdk hk6 hk2 hdkn
      by_cases h18 : d + 18 ≤ k
      · exact ih (d + 18) (by omega) (by omega) hrec k h18 hk6 hk2 hdkn
      · have hmod := Nat.mod_eq_zero_of_dvd hdkn
        have hcases : k = d ∨ k = d + 2 ∨ k = d + 6 ∨ k = d + 8 ∨ k = d + 12 ∨ k = d + 14 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

private def isPrimeBool (n : ℕ) : Bool :=
  (n == 2) || (n == 3) || (decide (5 ≤ n) && decide (n % 2 = 1) && decide (n % 3 ≠ 0) && noDiv6 n 5 6)

private theorem isPrimeBool_sound {n : ℕ} (h : isPrimeBool n = true) : n.Prime := by
  simp only [isPrimeBool, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨hn5, hn2⟩, hn3⟩, hnd⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · rw [Nat.prime_def_lt']
    refine ⟨by omega, fun k hk2 hkn hd => ?_⟩
    have hnot2 : ¬ 2 ∣ k := fun hk => by have := hk.trans hd; omega
    have hnot3 : ¬ 3 ∣ k := fun hk => by have := hk.trans hd; omega
    have hk6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
    have hnd_s := noDiv6_sound n 5 6 (by omega) (by omega) hnd
    by_cases hsq : k * k ≤ n
    · exact hnd_s k (by omega) hk6 hsq hd
    · obtain ⟨m, hm⟩ := hd
      have hm2 : 2 ≤ m := by nlinarith
      have hm6 : m % 6 = 1 ∨ m % 6 = 5 := by
        have h2m : ¬ 2 ∣ m := fun h2 => by
          have : 2 ∣ n := hm ▸ dvd_mul_of_dvd_right h2 k; omega
        have h3m : ¬ 3 ∣ m := fun h3 => by
          have : 3 ∣ n := hm ▸ dvd_mul_of_dvd_right h3 k; omega
        omega
      exact hnd_s m (by omega) hm6 (by nlinarith) ⟨k, by rw [hm, mul_comm]⟩

private theorem fib_ge_sub_one : ∀ k : ℕ, 2 ≤ k → k ≤ Nat.fib k + 1 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases lt_trichotomy k 4 with hk4 | rfl | hk4
    · interval_cases k <;> decide
    · decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [Nat.fib_add_two]
      have h1 := ih m (by omega) (by omega)
      have h2 := ih (m + 1) (by omega) (by omega)
      omega

private def fibTbl : List ℕ := [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584, 4181, 6765, 10946]

private theorem fibTbl_eq : ∀ k < 22, fibTbl.getD k 0 = Nat.fib k := by
  intro k hk; interval_cases k <;> decide

private def checkWit (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let p := w.1; let s := w.2.1; let t := w.2.2
  isPrimeBool p && decide (p % 2 = 1) && decide (1 < s) && decide (s < 22) &&
    decide (1 < t) && decide (t < 22) &&
    decide (p + fibTbl.getD s 0 + (fibTbl.getD t 0) ^ 3 = n) &&
    (decide (fibTbl.getD s 0 % 2 = 1) || decide (fibTbl.getD t 0 % 2 = 1))

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | w :: ws => checkWit start w && checkBlk (start + 1) ws

private theorem checkBlk_sound (start : ℕ) (ws : List (ℕ × ℕ × ℕ)) (h : checkBlk start ws = true) :
    ∀ i (hi : i < ws.length), checkWit (start + i) ws[i] = true := by
  induction ws generalizing start with
  | nil => intro i hi; simp at hi
  | cons w rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkWit n w = true) : 0 < a n := by
  simp only [checkWit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hodd⟩, hs⟩, hs22⟩, ht⟩, ht22⟩, hsum⟩, hfib⟩ := h
  rw [fibTbl_eq _ hs22, fibTbl_eq _ ht22] at hsum hfib
  have hp_mem : w ∈ {x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 1 < x.2.1 ∧ 1 < x.2.2 ∧
      x.1 + Nat.fib x.2.1 + (Nat.fib x.2.2) ^ 3 = n ∧ (Odd (Nat.fib x.2.1) ∨ Odd (Nat.fib x.2.2))} := by
    refine ⟨isPrimeBool_sound hp, Nat.odd_iff.mpr hodd, hs, ht, hsum, ?_⟩
    exact hfib.imp Nat.odd_iff.mpr Nat.odd_iff.mpr
  have hfin : {x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 1 < x.2.1 ∧ 1 < x.2.2 ∧
      x.1 + Nat.fib x.2.1 + (Nat.fib x.2.2) ^ 3 = n ∧ (Odd (Nat.fib x.2.1) ∨ Odd (Nat.fib x.2.2))}.Finite := by
    refine ((Set.finite_Icc 0 n).prod ((Set.finite_Icc 0 (n + 1)).prod (Set.finite_Icc 0 (n + 1)))).subset ?_
    rintro ⟨a1, a2, a3⟩ ⟨_, _, ha2, ha3, hasum, _⟩
    have hf2 := fib_ge_sub_one a2 ha2
    have hf3 := fib_ge_sub_one a3 ha3
    have hpow : Nat.fib a3 ≤ (Nat.fib a3) ^ 3 := Nat.le_self_pow (by omega) _
    simp only [Set.mem_prod, Set.mem_Icc]; dsimp only at hasum ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩, ⟨Nat.zero_le _, by omega⟩⟩
  exact (Set.ncard_pos hfin).mpr ⟨w, hp_mem⟩

private def wC_0 : List (ℕ × ℕ × ℕ) := [(3, 2, 2), (3, 3, 2), (5, 2, 2), (5, 3, 2), (7, 2, 2), (7, 3, 2), (7, 4, 2), (3, 6, 2), (11, 2, 2), (11, 3, 2), (13, 2, 2), (13, 3, 2), (13, 4, 2), (7, 4, 3), (17, 2, 2), (17, 3, 2)]
private theorem checkC_0 : checkBlk 5 wC_0 = true := by decide +kernel
private def wC_1 : List (ℕ × ℕ × ℕ) := [(19, 2, 2), (19, 3, 2), (19, 4, 2), (13, 4, 3), (23, 2, 2), (23, 3, 2), (23, 4, 2), (19, 6, 2), (23, 5, 2), (19, 4, 3), (29, 2, 2), (29, 3, 2), (31, 2, 2), (31, 3, 2), (31, 4, 2), (23, 5, 3)]
private theorem checkC_1 : checkBlk 21 wC_1 = true := by decide +kernel
private def wC_2 : List (ℕ × ℕ × ℕ) := [(31, 5, 2), (29, 6, 2), (37, 2, 2), (37, 3, 2), (37, 4, 2), (7, 9, 2), (41, 2, 2), (41, 3, 2), (43, 2, 2), (43, 3, 2), (43, 4, 2), (13, 9, 2), (47, 2, 2), (47, 3, 2), (47, 4, 2), (43, 6, 2)]
private theorem checkC_2 : checkBlk 37 wC_2 = true := by decide +kernel
private def wC_3 : List (ℕ × ℕ × ℕ) := [(47, 5, 2), (19, 9, 2), (53, 2, 2), (53, 3, 2), (53, 4, 2), (23, 9, 2), (53, 5, 2), (47, 5, 3), (59, 2, 2), (59, 3, 2), (61, 2, 2), (61, 3, 2), (61, 4, 2), (31, 9, 2), (61, 5, 2), (59, 6, 2)]
private theorem checkC_3 : checkBlk 53 wC_3 = true := by decide +kernel
private def wC_4 : List (ℕ × ℕ × ℕ) := [(67, 2, 2), (67, 3, 2), (67, 4, 2), (37, 9, 2), (71, 2, 2), (71, 3, 2), (73, 2, 2), (73, 3, 2), (73, 4, 2), (43, 9, 2), (73, 5, 2), (71, 6, 2), (79, 2, 2), (79, 3, 2), (79, 4, 2), (73, 4, 3)]
private theorem checkC_4 : checkBlk 69 wC_4 = true := by decide +kernel
private def wC_5 : List (ℕ × ℕ × ℕ) := [(83, 2, 2), (83, 3, 2), (83, 4, 2), (79, 6, 2), (83, 5, 2), (79, 4, 3), (89, 2, 2), (89, 3, 2), (89, 4, 2), (59, 9, 2), (89, 5, 2), (61, 9, 2), (83, 7, 2), (89, 6, 2), (97, 2, 2), (97, 3, 2)]
private theorem checkC_5 : checkBlk 85 wC_5 = true := by decide +kernel
private def wC_6 : List (ℕ × ℕ × ℕ) := [(97, 4, 2), (67, 9, 2), (101, 2, 2), (101, 3, 2), (103, 2, 2), (103, 3, 2), (103, 4, 2), (73, 9, 2), (107, 2, 2), (107, 3, 2), (109, 2, 2), (109, 3, 2), (109, 4, 2), (79, 9, 2), (113, 2, 2), (113, 3, 2)]
private theorem checkC_6 : checkBlk 101 wC_6 = true := by decide +kernel
private def wC_7 : List (ℕ × ℕ × ℕ) := [(113, 4, 2), (109, 6, 2), (113, 5, 2), (109, 4, 3), (107, 7, 2), (113, 6, 2), (109, 7, 2), (89, 9, 2), (103, 8, 2), (113, 5, 3), (113, 7, 2), (107, 7, 3), (127, 2, 2), (127, 3, 2), (127, 4, 2), (97, 9, 2)]
private theorem checkC_7 : checkBlk 117 wC_7 = true := by decide +kernel
private def wC_8 : List (ℕ × ℕ × ℕ) := [(131, 2, 2), (131, 3, 2), (131, 4, 2), (127, 6, 2), (131, 5, 2), (103, 9, 2), (137, 2, 2), (137, 3, 2), (139, 2, 2), (139, 3, 2), (139, 4, 2), (109, 9, 2), (139, 5, 2), (137, 6, 2), (107, 7, 4), (139, 6, 2)]
private theorem checkC_8 : checkBlk 133 wC_8 = true := by decide +kernel
private def wC_9 : List (ℕ × ℕ × ℕ) := [(127, 8, 2), (5, 12, 2), (149, 2, 2), (149, 3, 2), (151, 2, 2), (151, 3, 2), (151, 4, 2), (11, 12, 2), (151, 5, 2), (149, 6, 2), (157, 2, 2), (157, 3, 2), (157, 4, 2), (127, 9, 2), (157, 5, 2), (19, 12, 2)]
private theorem checkC_9 : checkBlk 149 wC_9 = true := by decide +kernel
private def wC_10 : List (ℕ × ℕ × ℕ) := [(163, 2, 2), (163, 3, 2), (163, 4, 2), (23, 12, 2), (167, 2, 2), (167, 3, 2), (167, 4, 2), (163, 6, 2), (167, 5, 2), (139, 9, 2), (173, 2, 2), (173, 3, 2), (173, 4, 2), (167, 4, 3), (173, 5, 2), (167, 5, 3)]
private theorem checkC_10 : checkBlk 165 wC_10 = true := by decide +kernel
private def wC_11 : List (ℕ × ℕ × ℕ) := [(179, 2, 2), (179, 3, 2), (181, 2, 2), (181, 3, 2), (181, 4, 2), (151, 9, 2), (181, 5, 2), (179, 6, 2), (167, 8, 2), (181, 6, 2), (101, 11, 2), (157, 9, 2), (191, 2, 2), (191, 3, 2), (193, 2, 2), (193, 3, 2)]
private theorem checkC_11 : checkBlk 181 wC_11 = true := by decide +kernel
private def wC_12 : List (ℕ × ℕ × ℕ) := [(193, 4, 2), (163, 9, 2), (197, 2, 2), (197, 3, 2), (199, 2, 2), (199, 3, 2), (199, 4, 2), (59, 12, 2), (199, 5, 2), (197, 6, 2), (193, 7, 2), (199, 6, 2), (181, 2, 4), (199, 4, 3), (197, 7, 2), (67, 12, 2)]
private theorem checkC_12 : checkBlk 197 wC_12 = true := by decide +kernel
private def wC_13 : List (ℕ × ℕ × ℕ) := [(211, 2, 2), (211, 3, 2), (211, 4, 2), (181, 9, 2), (211, 5, 2), (73, 12, 2), (197, 8, 2), (211, 6, 2), (199, 8, 2), (211, 4, 3), (167, 10, 2), (79, 12, 2), (223, 2, 2), (223, 3, 2), (223, 4, 2), (193, 9, 2)]
private theorem checkC_13 : checkBlk 213 wC_13 = true := by decide +kernel
private def wC_14 : List (ℕ × ℕ × ℕ) := [(227, 2, 2), (227, 3, 2), (229, 2, 2), (229, 3, 2), (229, 4, 2), (199, 9, 2), (233, 2, 2), (233, 3, 2), (233, 4, 2), (229, 6, 2), (233, 5, 2), (229, 4, 3), (239, 2, 2), (239, 3, 2), (241, 2, 2), (241, 3, 2)]
private theorem checkC_14 : checkBlk 229 wC_14 = true := by decide +kernel
private def wC_15 : List (ℕ × ℕ × ℕ) := [(241, 4, 2), (211, 9, 2), (241, 5, 2), (239, 6, 2), (227, 8, 2), (241, 6, 2), (229, 8, 2), (107, 12, 2), (251, 2, 2), (251, 3, 2), (251, 4, 2), (227, 8, 3), (251, 5, 2), (223, 9, 2), (257, 2, 2), (257, 3, 2)]
private theorem checkC_15 : checkBlk 245 wC_15 = true := by decide +kernel
private def wC_16 : List (ℕ × ℕ × ℕ) := [(257, 4, 2), (227, 9, 2), (257, 5, 2), (229, 9, 2), (263, 2, 2), (263, 3, 2), (263, 4, 2), (233, 9, 2), (263, 5, 2), (257, 5, 3), (269, 2, 2), (269, 3, 2), (271, 2, 2), (271, 3, 2), (271, 4, 2), (241, 9, 2)]
private theorem checkC_16 : checkBlk 261 wC_16 = true := by decide +kernel
private def wC_17 : List (ℕ × ℕ × ℕ) := [(271, 5, 2), (269, 6, 2), (277, 2, 2), (277, 3, 2), (277, 4, 2), (137, 12, 2), (281, 2, 2), (281, 3, 2), (283, 2, 2), (283, 3, 2), (283, 4, 2), (277, 4, 3), (283, 5, 2), (281, 6, 2), (277, 7, 2), (283, 6, 2)]
private theorem checkC_17 : checkBlk 277 wC_17 = true := by decide +kernel
private def wC_18 : List (ℕ × ℕ × ℕ) := [(271, 8, 2), (149, 12, 2), (293, 2, 2), (293, 3, 2), (293, 4, 2), (263, 9, 2), (293, 5, 2), (271, 8, 3), (211, 11, 2), (293, 6, 2), (281, 8, 2), (269, 9, 2), (283, 8, 2), (271, 9, 2), (293, 7, 2), (163, 12, 2)]
private theorem checkC_18 : checkBlk 293 wC_18 = true := by decide +kernel
private def wC_19 : List (ℕ × ℕ × ℕ) := [(307, 2, 2), (307, 3, 2), (307, 4, 2), (277, 9, 2), (311, 2, 2), (311, 3, 2), (313, 2, 2), (313, 3, 2), (313, 4, 2), (283, 9, 2), (317, 2, 2), (317, 3, 2), (317, 4, 2), (313, 6, 2), (317, 5, 2), (179, 12, 2)]
private theorem checkC_19 : checkBlk 309 wC_19 = true := by decide +kernel
private def wC_20 : List (ℕ × ℕ × ℕ) := [(311, 7, 2), (317, 6, 2), (313, 7, 2), (293, 9, 2), (307, 8, 2), (317, 5, 3), (317, 7, 2), (311, 7, 3), (331, 2, 2), (331, 3, 2), (331, 4, 2), (191, 12, 2), (331, 5, 2), (193, 12, 2), (337, 2, 2), (337, 3, 2)]
private theorem checkC_20 : checkBlk 325 wC_20 = true := by decide +kernel
private def wC_21 : List (ℕ × ℕ × ℕ) := [(337, 4, 2), (307, 9, 2), (337, 5, 2), (199, 12, 2), (331, 7, 2), (337, 6, 2), (257, 11, 2), (313, 9, 2), (347, 2, 2), (347, 3, 2), (349, 2, 2), (349, 3, 2), (349, 4, 2), (257, 11, 3), (353, 2, 2), (353, 3, 2)]
private theorem checkC_21 : checkBlk 341 wC_21 = true := by decide +kernel
private def wC_22 : List (ℕ × ℕ × ℕ) := [(353, 4, 2), (349, 6, 2), (353, 5, 2), (349, 4, 3), (359, 2, 2), (359, 3, 2), (359, 4, 2), (353, 4, 3), (359, 5, 2), (331, 9, 2), (353, 7, 2), (359, 6, 2), (367, 2, 2), (367, 3, 2), (367, 4, 2), (337, 9, 2)]
private theorem checkC_22 : checkBlk 357 wC_22 = true := by decide +kernel
private def wC_23 : List (ℕ × ℕ × ℕ) := [(367, 5, 2), (229, 12, 2), (373, 2, 2), (373, 3, 2), (373, 4, 2), (233, 12, 2), (373, 5, 2), (367, 5, 3), (379, 2, 2), (379, 3, 2), (379, 4, 2), (349, 9, 2), (383, 2, 2), (383, 3, 2), (383, 4, 2), (379, 6, 2)]
private theorem checkC_23 : checkBlk 373 wC_23 = true := by decide +kernel
private def wC_24 : List (ℕ × ℕ × ℕ) := [(383, 5, 2), (379, 4, 3), (389, 2, 2), (389, 3, 2), (389, 4, 2), (359, 9, 2), (389, 5, 2), (251, 12, 2), (383, 7, 2), (389, 6, 2), (397, 2, 2), (397, 3, 2), (397, 4, 2), (367, 9, 2), (401, 2, 2), (401, 3, 2)]
private theorem checkC_24 : checkBlk 389 wC_24 = true := by decide +kernel
private def wC_25 : List (ℕ × ℕ × ℕ) := [(401, 4, 2), (397, 6, 2), (401, 5, 2), (373, 9, 2), (353, 10, 2), (401, 6, 2), (409, 2, 2), (409, 3, 2), (409, 4, 2), (379, 9, 2), (409, 5, 2), (271, 12, 2), (389, 2, 4), (409, 6, 2), (397, 8, 2), (409, 4, 3)]
private theorem checkC_25 : checkBlk 405 wC_25 = true := by decide +kernel
private def wC_26 : List (ℕ × ℕ × ℕ) := [(419, 2, 2), (419, 3, 2), (421, 2, 2), (421, 3, 2), (421, 4, 2), (281, 12, 2), (421, 5, 2), (419, 6, 2), (373, 10, 2), (421, 6, 2), (409, 8, 2), (397, 9, 2), (431, 2, 2), (431, 3, 2), (433, 2, 2), (433, 3, 2)]
private theorem checkC_26 : checkBlk 421 wC_26 = true := by decide +kernel
private def wC_27 : List (ℕ × ℕ × ℕ) := [(433, 4, 2), (293, 12, 2), (433, 5, 2), (431, 6, 2), (439, 2, 2), (439, 3, 2), (439, 4, 2), (409, 9, 2), (443, 2, 2), (443, 3, 2), (443, 4, 2), (439, 6, 2), (443, 5, 2), (439, 4, 3), (449, 2, 2), (449, 3, 2)]
private theorem checkC_27 : checkBlk 437 wC_27 = true := by decide +kernel
private def wC_28 : List (ℕ × ℕ × ℕ) := [(449, 4, 2), (419, 9, 2), (449, 5, 2), (421, 9, 2), (443, 7, 2), (449, 6, 2), (457, 2, 2), (457, 3, 2), (457, 4, 2), (317, 12, 2), (461, 2, 2), (461, 3, 2), (463, 2, 2), (463, 3, 2), (463, 4, 2), (433, 9, 2)]
private theorem checkC_28 : checkBlk 453 wC_28 = true := by decide +kernel
private def wC_29 : List (ℕ × ℕ × ℕ) := [(467, 2, 2), (467, 3, 2), (467, 4, 2), (463, 6, 2), (467, 5, 2), (439, 9, 2), (461, 7, 2), (467, 6, 2), (463, 7, 2), (443, 9, 2), (457, 8, 2), (467, 5, 3), (479, 2, 2), (479, 3, 2), (479, 4, 2), (449, 9, 2)]
private theorem checkC_29 : checkBlk 469 wC_29 = true := by decide +kernel
private def wC_30 : List (ℕ × ℕ × ℕ) := [(479, 5, 2), (457, 8, 3), (431, 10, 2), (479, 6, 2), (487, 2, 2), (487, 3, 2), (487, 4, 2), (457, 9, 2), (491, 2, 2), (491, 3, 2), (491, 4, 2), (487, 6, 2), (491, 5, 2), (463, 9, 2), (443, 10, 2), (491, 6, 2)]
private theorem checkC_30 : checkBlk 485 wC_30 = true := by decide +kernel
private def wC_31 : List (ℕ × ℕ × ℕ) := [(499, 2, 2), (499, 3, 2), (499, 4, 2), (359, 12, 2), (503, 2, 2), (503, 3, 2), (503, 4, 2), (499, 6, 2), (503, 5, 2), (499, 4, 3), (509, 2, 2), (509, 3, 2), (509, 4, 2), (479, 9, 2), (509, 5, 2), (503, 5, 3)]
private theorem checkC_31 : checkBlk 501 wC_31 = true := by decide +kernel
private def wC_32 : List (ℕ × ℕ × ℕ) := [(503, 7, 2), (509, 6, 2), (463, 10, 2), (509, 4, 3), (499, 8, 2), (487, 9, 2), (521, 2, 2), (521, 3, 2), (523, 2, 2), (523, 3, 2), (523, 4, 2), (383, 12, 2), (523, 5, 2), (521, 6, 2), (509, 8, 2), (523, 6, 2)]
private theorem checkC_32 : checkBlk 517 wC_32 = true := by decide +kernel
private def wC_33 : List (ℕ × ℕ × ℕ) := [(443, 11, 2), (499, 9, 2), (521, 7, 2), (523, 5, 3), (523, 7, 2), (503, 9, 2), (449, 11, 2), (443, 11, 3), (307, 13, 2), (397, 12, 2), (541, 2, 2), (541, 3, 2), (541, 4, 2), (401, 12, 2), (541, 5, 2), (307, 13, 3)]
private theorem checkC_33 : checkBlk 533 wC_33 = true := by decide +kernel
private def wC_34 : List (ℕ × ℕ × ℕ) := [(547, 2, 2), (547, 3, 2), (547, 4, 2), (541, 4, 3), (547, 5, 2), (409, 12, 2), (541, 7, 2), (547, 6, 2), (467, 11, 2), (523, 9, 2), (557, 2, 2), (557, 3, 2), (557, 4, 2), (541, 7, 3), (557, 5, 2), (419, 12, 2)]
private theorem checkC_34 : checkBlk 549 wC_34 = true := by decide +kernel
private def wC_35 : List (ℕ × ℕ × ℕ) := [(563, 2, 2), (563, 3, 2), (563, 4, 2), (557, 4, 3), (563, 5, 2), (557, 5, 3), (569, 2, 2), (569, 3, 2), (571, 2, 2), (571, 3, 2), (571, 4, 2), (541, 9, 2), (571, 5, 2), (569, 6, 2), (577, 2, 2), (577, 3, 2)]
private theorem checkC_35 : checkBlk 565 wC_35 = true := by decide +kernel
private def wC_36 : List (ℕ × ℕ × ℕ) := [(577, 4, 2), (547, 9, 2), (577, 5, 2), (439, 12, 2), (571, 7, 2), (577, 6, 2), (353, 13, 2), (443, 12, 2), (587, 2, 2), (587, 3, 2), (587, 4, 2), (557, 9, 2), (587, 5, 2), (449, 12, 2), (593, 2, 2), (593, 3, 2)]
private theorem checkC_36 : checkBlk 581 wC_36 = true := by decide +kernel
private def wC_37 : List (ℕ × ℕ × ℕ) := [(593, 4, 2), (563, 9, 2), (593, 5, 2), (587, 5, 3), (599, 2, 2), (599, 3, 2), (601, 2, 2), (601, 3, 2), (601, 4, 2), (571, 9, 2), (601, 5, 2), (599, 6, 2), (607, 2, 2), (607, 3, 2), (607, 4, 2), (577, 9, 2)]
private theorem checkC_37 : checkBlk 597 wC_37 = true := by decide +kernel
private def wC_38 : List (ℕ × ℕ × ℕ) := [(607, 5, 2), (3, 15, 2), (613, 2, 2), (613, 3, 2), (613, 4, 2), (7, 15, 2), (617, 2, 2), (617, 3, 2), (619, 2, 2), (619, 3, 2), (619, 4, 2), (479, 12, 2), (619, 5, 2), (617, 6, 2), (613, 7, 2), (619, 6, 2)]
private theorem checkC_38 : checkBlk 613 wC_38 = true := by decide +kernel
private def wC_39 : List (ℕ × ℕ × ℕ) := [(607, 8, 2), (19, 15, 2), (617, 7, 2), (487, 12, 2), (631, 2, 2), (631, 3, 2), (631, 4, 2), (601, 9, 2), (631, 5, 2), (617, 7, 3), (617, 8, 2), (631, 6, 2), (619, 8, 2), (607, 9, 2), (641, 2, 2), (641, 3, 2)]
private theorem checkC_39 : checkBlk 629 wC_39 = true := by decide +kernel
private def wC_40 : List (ℕ × ℕ × ℕ) := [(643, 2, 2), (643, 3, 2), (643, 4, 2), (613, 9, 2), (647, 2, 2), (647, 3, 2), (647, 4, 2), (643, 6, 2), (647, 5, 2), (619, 9, 2), (653, 2, 2), (653, 3, 2), (653, 4, 2), (47, 15, 2), (653, 5, 2), (647, 5, 3)]
private theorem checkC_40 : checkBlk 645 wC_40 = true := by decide +kernel
private def wC_41 : List (ℕ × ℕ × ℕ) := [(659, 2, 2), (659, 3, 2), (661, 2, 2), (661, 3, 2), (661, 4, 2), (631, 9, 2), (661, 5, 2), (659, 6, 2), (647, 8, 2), (661, 6, 2), (293, 14, 2), (61, 15, 2), (659, 7, 2), (661, 5, 3), (673, 2, 2), (673, 3, 2)]
private theorem checkC_41 : checkBlk 661 wC_41 = true := by decide +kernel
private def wC_42 : List (ℕ × ℕ × ℕ) := [(673, 4, 2), (643, 9, 2), (677, 2, 2), (677, 3, 2), (677, 4, 2), (673, 6, 2), (677, 5, 2), (73, 15, 2), (683, 2, 2), (683, 3, 2), (683, 4, 2), (653, 9, 2), (683, 5, 2), (79, 15, 2), (677, 7, 2), (683, 6, 2)]
private theorem checkC_42 : checkBlk 677 wC_42 = true := by decide +kernel
private def wC_43 : List (ℕ × ℕ × ℕ) := [(691, 2, 2), (691, 3, 2), (691, 4, 2), (661, 9, 2), (691, 5, 2), (677, 7, 3), (677, 8, 2), (691, 6, 2), (467, 13, 2), (557, 12, 2), (701, 2, 2), (701, 3, 2), (701, 4, 2), (677, 8, 3), (701, 5, 2), (673, 9, 2)]
private theorem checkC_43 : checkBlk 693 wC_43 = true := by decide +kernel
private def wC_44 : List (ℕ × ℕ × ℕ) := [(653, 10, 2), (701, 6, 2), (709, 2, 2), (709, 3, 2), (709, 4, 2), (569, 12, 2), (709, 5, 2), (571, 12, 2), (661, 10, 2), (709, 6, 2), (691, 2, 4), (109, 15, 2), (719, 2, 2), (719, 3, 2), (719, 4, 2), (113, 15, 2)]
private theorem checkC_44 : checkBlk 709 wC_44 = true := by decide +kernel
private def wC_45 : List (ℕ × ℕ × ℕ) := [(719, 5, 2), (691, 9, 2), (349, 14, 2), (719, 6, 2), (727, 2, 2), (727, 3, 2), (727, 4, 2), (587, 12, 2), (727, 5, 2), (349, 14, 3), (733, 2, 2), (733, 3, 2), (733, 4, 2), (593, 12, 2), (733, 5, 2), (727, 5, 3)]
private theorem checkC_45 : checkBlk 725 wC_45 = true := by decide +kernel
private def wC_46 : List (ℕ × ℕ × ℕ) := [(739, 2, 2), (739, 3, 2), (739, 4, 2), (709, 9, 2), (743, 2, 2), (743, 3, 2), (743, 4, 2), (739, 6, 2), (743, 5, 2), (139, 15, 2), (661, 11, 2), (743, 6, 2), (751, 2, 2), (751, 3, 2), (751, 4, 2), (743, 5, 3)]
private theorem checkC_46 : checkBlk 741 wC_46 = true := by decide +kernel
private def wC_47 : List (ℕ × ℕ × ℕ) := [(751, 5, 2), (613, 12, 2), (757, 2, 2), (757, 3, 2), (757, 4, 2), (727, 9, 2), (761, 2, 2), (761, 3, 2), (761, 4, 2), (757, 6, 2), (761, 5, 2), (733, 9, 2), (739, 4, 4), (761, 6, 2), (769, 2, 2), (769, 3, 2)]
private theorem checkC_47 : checkBlk 757 wC_47 = true := by decide +kernel
private def wC_48 : List (ℕ × ℕ × ℕ) := [(769, 4, 2), (739, 9, 2), (773, 2, 2), (773, 3, 2), (773, 4, 2), (769, 6, 2), (773, 5, 2), (769, 4, 3), (691, 11, 2), (773, 6, 2), (769, 7, 2), (173, 15, 2), (757, 2, 4), (751, 9, 2), (773, 7, 2), (643, 12, 2)]
private theorem checkC_48 : checkBlk 773 wC_48 = true := by decide +kernel
private def wC_49 : List (ℕ × ℕ × ℕ) := [(787, 2, 2), (787, 3, 2), (787, 4, 2), (757, 9, 2), (787, 5, 2), (773, 7, 3), (773, 8, 2), (787, 6, 2), (563, 13, 2), (653, 12, 2), (797, 2, 2), (797, 3, 2), (797, 4, 2), (191, 15, 2), (797, 5, 2), (769, 9, 2)]
private theorem checkC_49 : checkBlk 789 wC_49 = true := by decide +kernel
private def wC_50 : List (ℕ × ℕ × ℕ) := [(571, 13, 2), (797, 6, 2), (751, 10, 2), (773, 9, 2), (787, 8, 2), (199, 15, 2), (809, 2, 2), (809, 3, 2), (811, 2, 2), (811, 3, 2), (811, 4, 2), (787, 8, 3), (811, 5, 2), (809, 6, 2), (797, 8, 2), (811, 6, 2)]
private theorem checkC_50 : checkBlk 805 wC_50 = true := by decide +kernel
private def wC_51 : List (ℕ × ℕ × ℕ) := [(587, 13, 2), (787, 9, 2), (821, 2, 2), (821, 3, 2), (823, 2, 2), (823, 3, 2), (823, 4, 2), (683, 12, 2), (827, 2, 2), (827, 3, 2), (829, 2, 2), (829, 3, 2), (829, 4, 2), (223, 15, 2), (829, 5, 2), (827, 6, 2)]
private theorem checkC_51 : checkBlk 821 wC_51 = true := by decide +kernel
private def wC_52 : List (ℕ × ℕ × ℕ) := [(823, 7, 2), (829, 6, 2), (461, 14, 2), (229, 15, 2), (839, 2, 2), (839, 3, 2), (839, 4, 2), (809, 9, 2), (839, 5, 2), (811, 9, 2), (757, 11, 2), (839, 6, 2), (827, 8, 2), (239, 15, 2), (829, 8, 2), (241, 15, 2)]
private theorem checkC_52 : checkBlk 837 wC_52 = true := by decide +kernel
private def wC_53 : List (ℕ × ℕ × ℕ) := [(839, 7, 2), (709, 12, 2), (853, 2, 2), (853, 3, 2), (853, 4, 2), (823, 9, 2), (857, 2, 2), (857, 3, 2), (859, 2, 2), (859, 3, 2), (859, 4, 2), (829, 9, 2), (863, 2, 2), (863, 3, 2), (863, 4, 2), (859, 6, 2)]
private theorem checkC_53 : checkBlk 853 wC_53 = true := by decide +kernel
private def wC_54 : List (ℕ × ℕ × ℕ) := [(863, 5, 2), (859, 4, 3), (857, 7, 2), (863, 6, 2), (859, 7, 2), (839, 9, 2), (853, 8, 2), (863, 5, 3), (863, 7, 2), (733, 12, 2), (877, 2, 2), (877, 3, 2), (877, 4, 2), (271, 15, 2), (881, 2, 2), (881, 3, 2)]
private theorem checkC_54 : checkBlk 869 wC_54 = true := by decide +kernel
private def wC_55 : List (ℕ × ℕ × ℕ) := [(883, 2, 2), (883, 3, 2), (883, 4, 2), (853, 9, 2), (887, 2, 2), (887, 3, 2), (887, 4, 2), (883, 6, 2), (887, 5, 2), (859, 9, 2), (881, 7, 2), (887, 6, 2), (883, 7, 2), (863, 9, 2), (877, 8, 2), (887, 5, 3)]
private theorem checkC_55 : checkBlk 885 wC_55 = true := by decide +kernel
private def wC_56 : List (ℕ × ℕ × ℕ) := [(887, 7, 2), (757, 12, 2), (881, 8, 2), (293, 15, 2), (883, 8, 2), (761, 12, 2), (673, 13, 2), (887, 7, 3), (907, 2, 2), (907, 3, 2), (907, 4, 2), (877, 9, 2), (911, 2, 2), (911, 3, 2), (911, 4, 2), (907, 6, 2)]
private theorem checkC_56 : checkBlk 901 wC_56 = true := by decide +kernel
private def wC_57 : List (ℕ × ℕ × ℕ) := [(911, 5, 2), (883, 9, 2), (863, 10, 2), (911, 6, 2), (919, 2, 2), (919, 3, 2), (919, 4, 2), (313, 15, 2), (919, 5, 2), (863, 10, 3), (887, 7, 4), (919, 6, 2), (907, 8, 2), (919, 4, 3), (929, 2, 2), (929, 3, 2)]
private theorem checkC_57 : checkBlk 917 wC_57 = true := by decide +kernel
private def wC_58 : List (ℕ × ℕ × ℕ) := [(929, 4, 2), (199, 15, 5), (929, 5, 2), (907, 8, 3), (881, 10, 2), (929, 6, 2), (937, 2, 2), (937, 3, 2), (937, 4, 2), (907, 9, 2), (941, 2, 2), (941, 3, 2), (941, 4, 2), (937, 6, 2), (941, 5, 2), (337, 15, 2)]
private theorem checkC_58 : checkBlk 933 wC_58 = true := by decide +kernel
private def wC_59 : List (ℕ × ℕ × ℕ) := [(947, 2, 2), (947, 3, 2), (947, 4, 2), (941, 4, 3), (947, 5, 2), (919, 9, 2), (953, 2, 2), (953, 3, 2), (953, 4, 2), (347, 15, 2), (953, 5, 2), (349, 15, 2), (947, 7, 2), (953, 6, 2), (941, 8, 2), (929, 9, 2)]
private theorem checkC_59 : checkBlk 949 wC_59 = true := by decide +kernel
private def wC_60 : List (ℕ × ℕ × ℕ) := [(587, 14, 2), (821, 12, 2), (953, 7, 2), (823, 12, 2), (967, 2, 2), (967, 3, 2), (967, 4, 2), (937, 9, 2), (971, 2, 2), (971, 3, 2), (971, 4, 2), (967, 6, 2), (971, 5, 2), (367, 15, 2), (977, 2, 2), (977, 3, 2)]
private theorem checkC_60 : checkBlk 965 wC_60 = true := by decide +kernel
private def wC_61 : List (ℕ × ℕ × ℕ) := [(977, 4, 2), (947, 9, 2), (977, 5, 2), (839, 12, 2), (983, 2, 2), (983, 3, 2), (983, 4, 2), (953, 9, 2), (983, 5, 2), (379, 15, 2), (977, 7, 2), (983, 6, 2), (991, 2, 2), (991, 3, 2), (991, 4, 2), (983, 5, 3)]
private theorem checkC_61 : checkBlk 981 wC_61 = true := by decide +kernel
private def wC_62 : List (ℕ × ℕ × ℕ) := [(991, 5, 2), (853, 12, 2), (997, 2, 2), (997, 3, 2), (997, 4, 2), (967, 9, 2), (997, 5, 2), (859, 12, 2), (991, 7, 2), (997, 6, 2), (773, 13, 2), (863, 12, 2), (953, 10, 2), (997, 5, 3), (1009, 2, 2), (1009, 3, 2)]
private theorem checkC_62 : checkBlk 997 wC_62 = true := by decide +kernel
private def wC_63 : List (ℕ × ℕ × ℕ) := [(1009, 4, 2), (773, 13, 3), (1013, 2, 2), (1013, 3, 2), (1013, 4, 2), (1009, 6, 2), (1013, 5, 2), (409, 15, 2), (1019, 2, 2), (1019, 3, 2), (1021, 2, 2), (1021, 3, 2), (1021, 4, 2), (991, 9, 2), (1021, 5, 2), (1019, 6, 2)]
private theorem checkC_63 : checkBlk 1013 wC_63 = true := by decide +kernel
private def wC_64 : List (ℕ × ℕ × ℕ) := [(41, 16, 2), (1021, 6, 2), (1009, 8, 2), (997, 9, 2), (1031, 2, 2), (1031, 3, 2), (1033, 2, 2), (1033, 3, 2), (1033, 4, 2), (1009, 8, 3), (1033, 5, 2), (1031, 6, 2), (1039, 2, 2), (1039, 3, 2), (1039, 4, 2), (1009, 9, 2)]
private theorem checkC_64 : checkBlk 1029 wC_64 = true := by decide +kernel
private def wC_65 : List (ℕ × ℕ × ℕ) := [(1039, 5, 2), (1033, 5, 3), (1033, 7, 2), (1039, 6, 2), (61, 16, 2), (439, 15, 2), (1049, 2, 2), (1049, 3, 2), (1051, 2, 2), (1051, 3, 2), (1051, 4, 2), (1021, 9, 2), (1051, 5, 2), (1049, 6, 2), (71, 16, 2), (1051, 6, 2)]
private theorem checkC_65 : checkBlk 1045 wC_65 = true := by decide +kernel
private def wC_66 : List (ℕ × ℕ × ℕ) := [(1039, 8, 2), (1051, 4, 3), (1061, 2, 2), (1061, 3, 2), (1063, 2, 2), (1063, 3, 2), (1063, 4, 2), (1033, 9, 2), (1063, 5, 2), (1061, 6, 2), (1069, 2, 2), (1069, 3, 2), (1069, 4, 2), (1039, 9, 2), (1069, 5, 2), (1063, 5, 3)]
private theorem checkC_66 : checkBlk 1061 wC_66 = true := by decide +kernel
private def wC_67 : List (ℕ × ℕ × ℕ) := [(1063, 7, 2), (1069, 6, 2), (701, 14, 2), (1069, 4, 3), (991, 11, 2), (937, 12, 2), (1069, 7, 2), (1049, 9, 2), (1063, 8, 2), (1051, 9, 2), (1031, 10, 2), (991, 11, 3), (1087, 2, 2), (1087, 3, 2), (1087, 4, 2), (947, 12, 2)]
private theorem checkC_67 : checkBlk 1077 wC_67 = true := by decide +kernel
private def wC_68 : List (ℕ × ℕ × ℕ) := [(1091, 2, 2), (1091, 3, 2), (1093, 2, 2), (1093, 3, 2), (1093, 4, 2), (1063, 9, 2), (1097, 2, 2), (1097, 3, 2), (1097, 4, 2), (1093, 6, 2), (1097, 5, 2), (1069, 9, 2), (1103, 2, 2), (1103, 3, 2), (1103, 4, 2), (1097, 4, 3)]
private theorem checkC_68 : checkBlk 1093 wC_68 = true := by decide +kernel
private def wC_69 : List (ℕ × ℕ × ℕ) := [(1103, 5, 2), (499, 15, 2), (1109, 2, 2), (1109, 3, 2), (1109, 4, 2), (503, 15, 2), (1109, 5, 2), (971, 12, 2), (1103, 7, 2), (1109, 6, 2), (1117, 2, 2), (1117, 3, 2), (1117, 4, 2), (1087, 9, 2), (1117, 5, 2), (1103, 7, 3)]
private theorem checkC_69 : checkBlk 1109 wC_69 = true := by decide +kernel
private def wC_70 : List (ℕ × ℕ × ℕ) := [(1123, 2, 2), (1123, 3, 2), (1123, 4, 2), (1093, 9, 2), (1123, 5, 2), (1117, 5, 3), (1129, 2, 2), (1129, 3, 2), (1129, 4, 2), (523, 15, 2), (1129, 5, 2), (991, 12, 2), (1123, 7, 2), (1129, 6, 2), (1117, 8, 2), (1129, 4, 3)]
private theorem checkC_70 : checkBlk 1125 wC_70 = true := by decide +kernel
private def wC_71 : List (ℕ × ℕ × ℕ) := [(1051, 11, 2), (997, 12, 2), (1129, 7, 2), (1109, 9, 2), (1123, 8, 2), (1117, 8, 3), (1091, 10, 2), (1051, 11, 3), (1093, 10, 2), (1129, 7, 3), (1129, 8, 2), (1117, 9, 2), (1151, 2, 2), (1151, 3, 2), (1153, 2, 2), (1153, 3, 2)]
private theorem checkC_71 : checkBlk 1141 wC_71 = true := by decide +kernel
private def wC_72 : List (ℕ × ℕ × ℕ) := [(1153, 4, 2), (1123, 9, 2), (1153, 5, 2), (1151, 6, 2), (173, 16, 2), (1153, 6, 2), (929, 13, 2), (1129, 9, 2), (1163, 2, 2), (1163, 3, 2), (1163, 4, 2), (557, 15, 2), (1163, 5, 2), (929, 13, 3), (937, 13, 2), (1163, 6, 2)]
private theorem checkC_72 : checkBlk 1157 wC_72 = true := by decide +kernel
private def wC_73 : List (ℕ × ℕ × ℕ) := [(1171, 2, 2), (1171, 3, 2), (1171, 4, 2), (1031, 12, 2), (1171, 5, 2), (1033, 12, 2), (1123, 10, 2), (1171, 6, 2), (1091, 11, 2), (571, 15, 2), (1181, 2, 2), (1181, 3, 2), (1181, 4, 2), (1151, 9, 2), (1181, 5, 2), (1153, 9, 2)]
private theorem checkC_73 : checkBlk 1173 wC_73 = true := by decide +kernel
private def wC_74 : List (ℕ × ℕ × ℕ) := [(1187, 2, 2), (1187, 3, 2), (1187, 4, 2), (1181, 4, 3), (1187, 5, 2), (1049, 12, 2), (1193, 2, 2), (1193, 3, 2), (1193, 4, 2), (1163, 9, 2), (1193, 5, 2), (1187, 5, 3), (1187, 7, 2), (1193, 6, 2), (1201, 2, 2), (1201, 3, 2)]
private theorem checkC_74 : checkBlk 1189 wC_74 = true := by decide +kernel
private def wC_75 : List (ℕ × ℕ × ℕ) := [(1201, 4, 2), (1171, 9, 2), (1201, 5, 2), (1063, 12, 2), (1187, 8, 2), (1201, 6, 2), (977, 13, 2), (601, 15, 2), (1123, 11, 2), (1069, 12, 2), (1213, 2, 2), (1213, 3, 2), (1213, 4, 2), (607, 15, 2), (1217, 2, 2), (1217, 3, 2)]
private theorem checkC_75 : checkBlk 1205 wC_75 = true := by decide +kernel
private def wC_76 : List (ℕ × ℕ × ℕ) := [(1217, 4, 2), (1213, 6, 2), (1217, 5, 2), (613, 15, 2), (1223, 2, 2), (1223, 3, 2), (1223, 4, 2), (1193, 9, 2), (1223, 5, 2), (619, 15, 2), (1229, 2, 2), (1229, 3, 2), (1231, 2, 2), (1231, 3, 2), (1231, 4, 2), (1201, 9, 2)]
private theorem checkC_76 : checkBlk 1221 wC_76 = true := by decide +kernel
private def wC_77 : List (ℕ × ℕ × ℕ) := [(1231, 5, 2), (1229, 6, 2), (1237, 2, 2), (1237, 3, 2), (1237, 4, 2), (1097, 12, 2), (1237, 5, 2), (1231, 5, 3), (1231, 7, 2), (1237, 6, 2), (1013, 13, 2), (1213, 9, 2), (1193, 10, 2), (1237, 5, 3), (1249, 2, 2), (1249, 3, 2)]
private theorem checkC_77 : checkBlk 1237 wC_77 = true := by decide +kernel
private def wC_78 : List (ℕ × ℕ × ℕ) := [(1249, 4, 2), (1109, 12, 2), (1249, 5, 2), (1193, 10, 3), (1201, 10, 2), (1249, 6, 2), (1237, 8, 2), (1249, 4, 3), (1259, 2, 2), (1259, 3, 2), (1259, 4, 2), (1229, 9, 2), (1259, 5, 2), (1231, 9, 2), (1033, 13, 2), (1259, 6, 2)]
private theorem checkC_78 : checkBlk 1253 wC_78 = true := by decide +kernel
private def wC_79 : List (ℕ × ℕ × ℕ) := [(1213, 10, 2), (659, 15, 2), (1249, 8, 2), (1237, 9, 2), (1259, 7, 2), (1129, 12, 2), (1193, 10, 4), (1213, 10, 3), (1187, 11, 2), (1249, 8, 3), (1277, 2, 2), (1277, 3, 2), (1279, 2, 2), (1279, 3, 2), (1279, 4, 2), (1249, 9, 2)]
private theorem checkC_79 : checkBlk 1269 wC_79 = true := by decide +kernel
private def wC_80 : List (ℕ × ℕ × ℕ) := [(1283, 2, 2), (1283, 3, 2), (1283, 4, 2), (1279, 6, 2), (1283, 5, 2), (1279, 4, 3), (1289, 2, 2), (1289, 3, 2), (1291, 2, 2), (1291, 3, 2), (1291, 4, 2), (1151, 12, 2), (1291, 5, 2), (1289, 6, 2), (1297, 2, 2), (1297, 3, 2)]
private theorem checkC_80 : checkBlk 1285 wC_80 = true := by decide +kernel
private def wC_81 : List (ℕ × ℕ × ℕ) := [(1297, 4, 2), (691, 15, 2), (1301, 2, 2), (1301, 3, 2), (1303, 2, 2), (1303, 3, 2), (1303, 4, 2), (1163, 12, 2), (1307, 2, 2), (1307, 3, 2), (1307, 4, 2), (1303, 6, 2), (1307, 5, 2), (1279, 9, 2), (1301, 7, 2), (1307, 6, 2)]
private theorem checkC_81 : checkBlk 1301 wC_81 = true := by decide +kernel
private def wC_82 : List (ℕ × ℕ × ℕ) := [(1303, 7, 2), (1283, 9, 2), (1297, 8, 2), (709, 15, 2), (1319, 2, 2), (1319, 3, 2), (1321, 2, 2), (1321, 3, 2), (1321, 4, 2), (1291, 9, 2), (1321, 5, 2), (1319, 6, 2), (1327, 2, 2), (1327, 3, 2), (1327, 4, 2), (1297, 9, 2)]
private theorem checkC_82 : checkBlk 1317 wC_82 = true := by decide +kernel
private def wC_83 : List (ℕ × ℕ × ℕ) := [(1327, 5, 2), (1321, 5, 3), (1321, 7, 2), (1327, 6, 2), (1103, 13, 2), (1303, 9, 2), (1283, 10, 2), (1327, 5, 3), (1327, 7, 2), (1307, 9, 2), (1321, 8, 2), (733, 15, 2), (1289, 10, 2), (1201, 12, 2), (1291, 10, 2), (1327, 7, 3)]
private theorem checkC_83 : checkBlk 1333 wC_83 = true := by decide +kernel
private def wC_84 : List (ℕ × ℕ × ℕ) := [(1327, 8, 2), (739, 15, 2), (1117, 13, 2), (1289, 10, 3), (1297, 10, 2), (1319, 9, 2), (977, 14, 2), (1321, 9, 2), (1301, 10, 2), (1213, 12, 2), (1303, 10, 2), (1297, 10, 3), (983, 14, 2), (1327, 9, 2), (1361, 2, 2), (1361, 3, 2)]
private theorem checkC_84 : checkBlk 1349 wC_84 = true := by decide +kernel
private def wC_85 : List (ℕ × ℕ × ℕ) := [(1361, 4, 2), (1303, 10, 3), (1361, 5, 2), (1223, 12, 2), (1367, 2, 2), (1367, 3, 2), (1367, 4, 2), (761, 15, 2), (1367, 5, 2), (1229, 12, 2), (1373, 2, 2), (1373, 3, 2), (1373, 4, 2), (1367, 4, 3), (1373, 5, 2), (769, 15, 2)]
private theorem checkC_85 : checkBlk 1365 wC_85 = true := by decide +kernel
private def wC_86 : List (ℕ × ℕ × ℕ) := [(1367, 7, 2), (1373, 6, 2), (1381, 2, 2), (1381, 3, 2), (1381, 4, 2), (1373, 5, 3), (1381, 5, 2), (1367, 7, 3), (1367, 8, 2), (1381, 6, 2), (1301, 11, 2), (1381, 4, 3), (1303, 11, 2), (1249, 12, 2), (1381, 7, 2), (1361, 9, 2)]
private theorem checkC_86 : checkBlk 1381 wC_86 = true := by decide +kernel
private def wC_87 : List (ℕ × ℕ × ℕ) := [(1307, 11, 2), (787, 15, 2), (1021, 14, 2), (1303, 11, 3), (1399, 2, 2), (1399, 3, 2), (1399, 4, 2), (1259, 12, 2), (1399, 5, 2), (1021, 14, 3), (419, 16, 2), (1399, 6, 2), (1319, 11, 2), (1399, 4, 3), (1409, 2, 2), (1409, 3, 2)]
private theorem checkC_87 : checkBlk 1397 wC_87 = true := by decide +kernel
private def wC_88 : List (ℕ × ℕ × ℕ) := [(1409, 4, 2), (419, 16, 3), (1409, 5, 2), (1381, 9, 2), (1361, 10, 2), (1409, 6, 2), (431, 16, 2), (809, 15, 2), (1399, 8, 2), (1277, 12, 2), (1409, 7, 2), (1279, 12, 2), (1423, 2, 2), (1423, 3, 2), (1423, 4, 2), (1283, 12, 2)]
private theorem checkC_88 : checkBlk 1413 wC_88 = true := by decide +kernel
private def wC_89 : List (ℕ × ℕ × ℕ) := [(1427, 2, 2), (1427, 3, 2), (1429, 2, 2), (1429, 3, 2), (1429, 4, 2), (1399, 9, 2), (1433, 2, 2), (1433, 3, 2), (1433, 4, 2), (1429, 6, 2), (1433, 5, 2), (829, 15, 2), (1439, 2, 2), (1439, 3, 2), (1439, 4, 2), (1409, 9, 2)]
private theorem checkC_89 : checkBlk 1429 wC_89 = true := by decide +kernel
private def wC_90 : List (ℕ × ℕ × ℕ) := [(1439, 5, 2), (1301, 12, 2), (1433, 7, 2), (1439, 6, 2), (1447, 2, 2), (1447, 3, 2), (1447, 4, 2), (1307, 12, 2), (1451, 2, 2), (1451, 3, 2), (1453, 2, 2), (1453, 3, 2), (1453, 4, 2), (1423, 9, 2), (1453, 5, 2), (1451, 6, 2)]
private theorem checkC_90 : checkBlk 1445 wC_90 = true := by decide +kernel
private def wC_91 : List (ℕ × ℕ × ℕ) := [(1459, 2, 2), (1459, 3, 2), (1459, 4, 2), (1429, 9, 2), (1459, 5, 2), (1321, 12, 2), (1453, 7, 2), (1459, 6, 2), (1447, 8, 2), (859, 15, 2), (1381, 11, 2), (1327, 12, 2), (1471, 2, 2), (1471, 3, 2), (1471, 4, 2), (1447, 8, 3)]
private theorem checkC_91 : checkBlk 1461 wC_91 = true := by decide +kernel
private def wC_92 : List (ℕ × ℕ × ℕ) := [(1471, 5, 2), (1381, 11, 3), (1423, 10, 2), (1471, 6, 2), (1459, 8, 2), (1447, 9, 2), (1481, 2, 2), (1481, 3, 2), (1483, 2, 2), (1483, 3, 2), (1483, 4, 2), (1453, 9, 2), (1487, 2, 2), (1487, 3, 2), (1489, 2, 2), (1489, 3, 2)]
private theorem checkC_92 : checkBlk 1477 wC_92 = true := by decide +kernel
private def wC_93 : List (ℕ × ℕ × ℕ) := [(1489, 4, 2), (1459, 9, 2), (1493, 2, 2), (1493, 3, 2), (1493, 4, 2), (1489, 6, 2), (1493, 5, 2), (1489, 4, 3), (1499, 2, 2), (1499, 3, 2), (1499, 4, 2), (1493, 4, 3), (1499, 5, 2), (1471, 9, 2), (1493, 7, 2), (1499, 6, 2)]
private theorem checkC_93 : checkBlk 1493 wC_93 = true := by decide +kernel
private def wC_94 : List (ℕ × ℕ × ℕ) := [(1487, 8, 2), (1499, 4, 3), (1489, 8, 2), (1367, 12, 2), (1511, 2, 2), (1511, 3, 2), (1511, 4, 2), (1481, 9, 2), (1511, 5, 2), (1483, 9, 2), (1429, 11, 2), (1511, 6, 2), (1499, 8, 2), (1487, 9, 2), (1433, 11, 2), (1489, 9, 2)]
private theorem checkC_94 : checkBlk 1509 wC_94 = true := by decide +kernel
private def wC_95 : List (ℕ × ℕ × ℕ) := [(1523, 2, 2), (1523, 3, 2), (1523, 4, 2), (1493, 9, 2), (1523, 5, 2), (919, 15, 2), (1297, 13, 2), (1523, 6, 2), (1531, 2, 2), (1531, 3, 2), (1531, 4, 2), (1523, 5, 3), (1531, 5, 2), (1297, 13, 3), (1483, 10, 2), (1531, 6, 2)]
private theorem checkC_95 : checkBlk 1525 wC_95 = true := by decide +kernel
private def wC_96 : List (ℕ × ℕ × ℕ) := [(1451, 11, 2), (1531, 4, 3), (1487, 10, 2), (1399, 12, 2), (1543, 2, 2), (1543, 3, 2), (1543, 4, 2), (937, 15, 2), (1543, 5, 2), (1487, 10, 3), (1549, 2, 2), (1549, 3, 2), (1549, 4, 2), (1409, 12, 2), (1553, 2, 2), (1553, 3, 2)]
private theorem checkC_96 : checkBlk 1541 wC_96 = true := by decide +kernel
private def wC_97 : List (ℕ × ℕ × ℕ) := [(1553, 4, 2), (1549, 6, 2), (1553, 5, 2), (1549, 4, 3), (1559, 2, 2), (1559, 3, 2), (1559, 4, 2), (953, 15, 2), (1559, 5, 2), (1531, 9, 2), (1553, 7, 2), (1559, 6, 2), (1567, 2, 2), (1567, 3, 2), (1567, 4, 2), (1427, 12, 2)]
private theorem checkC_97 : checkBlk 1557 wC_97 = true := by decide +kernel
private def wC_98 : List (ℕ × ℕ × ℕ) := [(1571, 2, 2), (1571, 3, 2), (1571, 4, 2), (1567, 6, 2), (1571, 5, 2), (1543, 9, 2), (1523, 10, 2), (1571, 6, 2), (1579, 2, 2), (1579, 3, 2), (1579, 4, 2), (1549, 9, 2), (1583, 2, 2), (1583, 3, 2), (1583, 4, 2), (1579, 6, 2)]
private theorem checkC_98 : checkBlk 1573 wC_98 = true := by decide +kernel
private def wC_99 : List (ℕ × ℕ × ℕ) := [(1583, 5, 2), (1579, 4, 3), (1213, 14, 2), (1583, 6, 2), (1579, 7, 2), (1559, 9, 2), (1361, 13, 2), (1451, 12, 2), (1583, 7, 2), (1453, 12, 2), (1597, 2, 2), (1597, 3, 2), (1597, 4, 2), (1567, 9, 2), (1601, 2, 2), (1601, 3, 2)]
private theorem checkC_99 : checkBlk 1589 wC_99 = true := by decide +kernel
private def wC_100 : List (ℕ × ℕ × ℕ) := [(1601, 4, 2), (1597, 6, 2), (1601, 5, 2), (997, 15, 2), (1607, 2, 2), (1607, 3, 2), (1609, 2, 2), (1609, 3, 2), (1609, 4, 2), (1579, 9, 2), (1613, 2, 2), (1613, 3, 2), (1613, 4, 2), (1609, 6, 2), (1613, 5, 2), (1009, 15, 2)]
private theorem checkC_100 : checkBlk 1605 wC_100 = true := by decide +kernel
private def wC_101 : List (ℕ × ℕ × ℕ) := [(1619, 2, 2), (1619, 3, 2), (1621, 2, 2), (1621, 3, 2), (1621, 4, 2), (1481, 12, 2), (1621, 5, 2), (1619, 6, 2), (1627, 2, 2), (1627, 3, 2), (1627, 4, 2), (1597, 9, 2), (1627, 5, 2), (1489, 12, 2), (1621, 7, 2), (1627, 6, 2)]
private theorem checkC_101 : checkBlk 1621 wC_101 = true := by decide +kernel
private def wC_102 : List (ℕ × ℕ × ℕ) := [(1259, 14, 2), (1493, 12, 2), (1637, 2, 2), (1637, 3, 2), (1637, 4, 2), (1607, 9, 2), (1637, 5, 2), (1609, 9, 2), (47, 17, 2), (1637, 6, 2), (659, 16, 2), (1613, 9, 2), (1627, 8, 2), (1039, 15, 2), (1637, 7, 2), (47, 17, 3)]
private theorem checkC_102 : checkBlk 1637 wC_102 = true := by decide +kernel
private def wC_103 : List (ℕ × ℕ × ℕ) := [(1597, 10, 2), (1619, 9, 2), (1277, 14, 2), (1621, 9, 2), (1601, 10, 2), (1637, 7, 3), (1657, 2, 2), (1657, 3, 2), (1657, 4, 2), (1627, 9, 2), (1657, 5, 2), (1601, 10, 3), (1663, 2, 2), (1663, 3, 2), (1663, 4, 2), (1523, 12, 2)]
private theorem checkC_103 : checkBlk 1653 wC_103 = true := by decide +kernel
private def wC_104 : List (ℕ × ℕ × ℕ) := [(1667, 2, 2), (1667, 3, 2), (1669, 2, 2), (1669, 3, 2), (1669, 4, 2), (1063, 15, 2), (1669, 5, 2), (1667, 6, 2), (1663, 7, 2), (1669, 6, 2), (1657, 8, 2), (1069, 15, 2), (1667, 7, 2), (1669, 5, 3), (1669, 7, 2), (1663, 7, 3)]
private theorem checkC_104 : checkBlk 1669 wC_104 = true := by decide +kernel
private def wC_105 : List (ℕ × ℕ × ℕ) := [(1663, 8, 2), (1657, 8, 3), (1597, 11, 2), (1543, 12, 2), (1667, 8, 2), (1669, 7, 3), (1669, 8, 2), (1657, 9, 2), (1637, 10, 2), (1549, 12, 2), (1693, 2, 2), (1693, 3, 2), (1693, 4, 2), (1663, 9, 2), (1697, 2, 2), (1697, 3, 2)]
private theorem checkC_105 : checkBlk 1685 wC_105 = true := by decide +kernel
private def wC_106 : List (ℕ × ℕ × ℕ) := [(1699, 2, 2), (1699, 3, 2), (1699, 4, 2), (1669, 9, 2), (1699, 5, 2), (1697, 6, 2), (1693, 7, 2), (1699, 6, 2), (1619, 11, 2), (1699, 4, 3), (1709, 2, 2), (1709, 3, 2), (1709, 4, 2), (1103, 15, 2), (1709, 5, 2), (1571, 12, 2)]
private theorem checkC_106 : checkBlk 1701 wC_106 = true := by decide +kernel
private def wC_107 : List (ℕ × ℕ × ℕ) := [(1627, 11, 2), (1709, 6, 2), (1697, 8, 2), (1109, 15, 2), (1699, 8, 2), (1709, 5, 3), (1721, 2, 2), (1721, 3, 2), (1723, 2, 2), (1723, 3, 2), (1723, 4, 2), (1693, 9, 2), (1723, 5, 2), (1721, 6, 2), (1709, 8, 2), (1723, 6, 2)]
private theorem checkC_107 : checkBlk 1717 wC_107 = true := by decide +kernel
private def wC_108 : List (ℕ × ℕ × ℕ) := [(1499, 13, 2), (1699, 9, 2), (1733, 2, 2), (1733, 3, 2), (1733, 4, 2), (1709, 8, 3), (1733, 5, 2), (1129, 15, 2), (1709, 5, 4), (1733, 6, 2), (1741, 2, 2), (1741, 3, 2), (1741, 4, 2), (1601, 12, 2), (1741, 5, 2), (1621, 3, 5)]
private theorem checkC_108 : checkBlk 1733 wC_108 = true := by decide +kernel
private def wC_109 : List (ℕ × ℕ × ℕ) := [(1747, 2, 2), (1747, 3, 2), (1747, 4, 2), (1607, 12, 2), (1747, 5, 2), (1609, 12, 2), (1753, 2, 2), (1753, 3, 2), (1753, 4, 2), (1723, 9, 2), (1753, 5, 2), (1747, 5, 3), (1759, 2, 2), (1759, 3, 2), (1759, 4, 2), (1619, 12, 2)]
private theorem checkC_109 : checkBlk 1749 wC_109 = true := by decide +kernel
private def wC_110 : List (ℕ × ℕ × ℕ) := [(1759, 5, 2), (1621, 12, 2), (1753, 7, 2), (1759, 6, 2), (1747, 8, 2), (1759, 4, 3), (173, 17, 2), (1627, 12, 2), (1759, 7, 2), (1163, 15, 2), (1753, 8, 2), (1741, 9, 2), (1721, 10, 2), (173, 17, 3), (1777, 2, 2), (1777, 3, 2)]
private theorem checkC_110 : checkBlk 1765 wC_110 = true := by decide +kernel
private def wC_111 : List (ℕ × ℕ × ℕ) := [(1777, 4, 2), (1747, 9, 2), (1777, 5, 2), (1721, 10, 3), (1783, 2, 2), (1783, 3, 2), (1783, 4, 2), (1753, 9, 2), (1787, 2, 2), (1787, 3, 2), (1789, 2, 2), (1789, 3, 2), (1789, 4, 2), (1759, 9, 2), (1789, 5, 2), (1787, 6, 2)]
private theorem checkC_111 : checkBlk 1781 wC_111 = true := by decide +kernel
private def wC_112 : List (ℕ × ℕ × ℕ) := [(1783, 7, 2), (1789, 6, 2), (1777, 8, 2), (1789, 4, 3), (1787, 7, 2), (1657, 12, 2), (1801, 2, 2), (1801, 3, 2), (1801, 4, 2), (1777, 8, 3), (1801, 5, 2), (1663, 12, 2), (1787, 8, 2), (1801, 6, 2), (1789, 8, 2), (1777, 9, 2)]
private theorem checkC_112 : checkBlk 1797 wC_112 = true := by decide +kernel
private def wC_113 : List (ℕ × ℕ × ℕ) := [(1811, 2, 2), (1811, 3, 2), (1811, 4, 2), (1787, 8, 3), (1811, 5, 2), (1783, 9, 2), (1789, 4, 4), (1811, 6, 2), (223, 17, 2), (1787, 9, 2), (1801, 8, 2), (1789, 9, 2), (1823, 2, 2), (1823, 3, 2), (1823, 4, 2), (1217, 15, 2)]
private theorem checkC_113 : checkBlk 1813 wC_113 = true := by decide +kernel
private def wC_114 : List (ℕ × ℕ × ℕ) := [(1823, 5, 2), (1801, 8, 3), (1741, 11, 2), (1823, 6, 2), (1831, 2, 2), (1831, 3, 2), (1831, 4, 2), (1801, 9, 2), (1831, 5, 2), (1693, 12, 2), (1783, 10, 2), (1831, 6, 2), (1607, 13, 2), (1697, 12, 2), (1787, 10, 2), (1699, 12, 2)]
private theorem checkC_114 : checkBlk 1829 wC_114 = true := by decide +kernel
private def wC_115 : List (ℕ × ℕ × ℕ) := [(1831, 7, 2), (1811, 9, 2), (1613, 13, 2), (1237, 15, 2), (1847, 2, 2), (1847, 3, 2), (1847, 4, 2), (1831, 7, 3), (1847, 5, 2), (1709, 12, 2), (1621, 13, 2), (1847, 6, 2), (1801, 10, 2), (1823, 9, 2), (1481, 14, 2), (1249, 15, 2)]
private theorem checkC_115 : checkBlk 1845 wC_115 = true := by decide +kernel
private def wC_116 : List (ℕ × ℕ × ℕ) := [(1847, 7, 2), (1621, 13, 3), (1861, 2, 2), (1861, 3, 2), (1861, 4, 2), (1831, 9, 2), (1861, 5, 2), (1723, 12, 2), (1867, 2, 2), (1867, 3, 2), (1867, 4, 2), (1861, 4, 3), (1871, 2, 2), (1871, 3, 2), (1873, 2, 2), (1873, 3, 2)]
private theorem checkC_116 : checkBlk 1861 wC_116 = true := by decide +kernel
private def wC_117 : List (ℕ × ℕ × ℕ) := [(1873, 4, 2), (1733, 12, 2), (1877, 2, 2), (1877, 3, 2), (1879, 2, 2), (1879, 3, 2), (1879, 4, 2), (1873, 4, 3), (1879, 5, 2), (1877, 6, 2), (1873, 7, 2), (1879, 6, 2), (1867, 8, 2), (1279, 15, 2), (1889, 2, 2), (1889, 3, 2)]
private theorem checkC_117 : checkBlk 1877 wC_117 = true := by decide +kernel
private def wC_118 : List (ℕ × ℕ × ℕ) := [(1889, 4, 2), (1283, 15, 2), (1889, 5, 2), (1861, 9, 2), (1663, 13, 2), (1889, 6, 2), (1877, 8, 2), (1289, 15, 2), (1879, 8, 2), (1867, 9, 2), (1901, 2, 2), (1901, 3, 2), (1901, 4, 2), (1871, 9, 2), (1901, 5, 2), (1873, 9, 2)]
private theorem checkC_118 : checkBlk 1893 wC_118 = true := by decide +kernel
private def wC_119 : List (ℕ × ℕ × ℕ) := [(1907, 2, 2), (1907, 3, 2), (1907, 4, 2), (1877, 9, 2), (1907, 5, 2), (1879, 9, 2), (1913, 2, 2), (1913, 3, 2), (1913, 4, 2), (1307, 15, 2), (1913, 5, 2), (1907, 5, 3), (1907, 7, 2), (1913, 6, 2), (1901, 8, 2), (1889, 9, 2)]
private theorem checkC_119 : checkBlk 1909 wC_119 = true := by decide +kernel
private def wC_120 : List (ℕ × ℕ × ℕ) := [(937, 16, 2), (1913, 5, 3), (1913, 7, 2), (1783, 12, 2), (1907, 8, 2), (1319, 15, 2), (1697, 13, 2), (1787, 12, 2), (1931, 2, 2), (1931, 3, 2), (1933, 2, 2), (1933, 3, 2), (1933, 4, 2), (1327, 15, 2), (1933, 5, 2), (1931, 6, 2)]
private theorem checkC_120 : checkBlk 1925 wC_120 = true := by decide +kernel
private def wC_121 : List (ℕ × ℕ × ℕ) := [(953, 16, 2), (1933, 6, 2), (1709, 13, 2), (1933, 4, 3), (1931, 7, 2), (1801, 12, 2), (1933, 7, 2), (1913, 9, 2), (1571, 14, 2), (1709, 13, 3), (1949, 2, 2), (1949, 3, 2), (1951, 2, 2), (1951, 3, 2), (1951, 4, 2), (1811, 12, 2)]
private theorem checkC_121 : checkBlk 1941 wC_121 = true := by decide +kernel
private def wC_122 : List (ℕ × ℕ × ℕ) := [(1951, 5, 2), (1949, 6, 2), (971, 16, 2), (1951, 6, 2), (1871, 11, 2), (1951, 4, 3), (1949, 7, 2), (1951, 5, 3), (1951, 7, 2), (1931, 9, 2), (1877, 11, 2), (1933, 9, 2), (1913, 10, 2), (1949, 7, 3), (1949, 8, 2), (1361, 15, 2)]
private theorem checkC_122 : checkBlk 1957 wC_122 = true := by decide +kernel
private def wC_123 : List (ℕ × ℕ × ℕ) := [(1951, 8, 2), (1877, 11, 3), (1973, 2, 2), (1973, 3, 2), (1973, 4, 2), (1367, 15, 2), (1973, 5, 2), (1951, 8, 3), (1979, 2, 2), (1979, 3, 2), (1979, 4, 2), (1949, 9, 2), (1979, 5, 2), (1951, 9, 2), (1973, 7, 2), (1979, 6, 2)]
private theorem checkC_123 : checkBlk 1973 wC_123 = true := by decide +kernel
private def wC_124 : List (ℕ × ℕ × ℕ) := [(1987, 2, 2), (1987, 3, 2), (1987, 4, 2), (1847, 12, 2), (1987, 5, 2), (1973, 7, 3), (1993, 2, 2), (1993, 3, 2), (1993, 4, 2), (1987, 4, 3), (1997, 2, 2), (1997, 3, 2), (1999, 2, 2), (1999, 3, 2), (1999, 4, 2), (1993, 4, 3)]
private theorem checkC_124 : checkBlk 1989 wC_124 = true := by decide +kernel
private def wC_125 : List (ℕ × ℕ × ℕ) := [(2003, 2, 2), (2003, 3, 2), (2003, 4, 2), (1999, 6, 2), (2003, 5, 2), (1399, 15, 2), (1997, 7, 2), (2003, 6, 2), (2011, 2, 2), (2011, 3, 2), (2011, 4, 2), (1871, 12, 2), (2011, 5, 2), (1873, 12, 2), (2017, 2, 2), (2017, 3, 2)]
private theorem checkC_125 : checkBlk 2005 wC_125 = true := by decide +kernel
private def wC_126 : List (ℕ × ℕ × ℕ) := [(2017, 4, 2), (1987, 9, 2), (2017, 5, 2), (1879, 12, 2), (2011, 7, 2), (2017, 6, 2), (1039, 16, 2), (1993, 9, 2), (2027, 2, 2), (2027, 3, 2), (2029, 2, 2), (2029, 3, 2), (2029, 4, 2), (1999, 9, 2), (2029, 5, 2), (2027, 6, 2)]
private theorem checkC_126 : checkBlk 2021 wC_126 = true := by decide +kernel
private def wC_127 : List (ℕ × ℕ × ℕ) := [(1049, 16, 2), (2029, 6, 2), (2017, 8, 2), (1429, 15, 2), (2039, 2, 2), (2039, 3, 2), (2039, 4, 2), (1433, 15, 2), (2039, 5, 2), (2011, 9, 2), (1669, 14, 2), (2039, 6, 2), (2027, 8, 2), (1439, 15, 2), (2029, 8, 2), (2017, 9, 2)]
private theorem checkC_127 : checkBlk 2037 wC_127 = true := by decide +kernel
private def wC_128 : List (ℕ × ℕ × ℕ) := [(2039, 7, 2), (1669, 14, 3), (2053, 2, 2), (2053, 3, 2), (2053, 4, 2), (1913, 12, 2), (2053, 5, 2), (2039, 7, 3), (2039, 8, 2), (2053, 6, 2), (1973, 11, 2), (2029, 9, 2), (2063, 2, 2), (2063, 3, 2), (2063, 4, 2), (2039, 8, 3)]
private theorem checkC_128 : checkBlk 2053 wC_128 = true := by decide +kernel
private def wC_129 : List (ℕ × ℕ × ℕ) := [(2063, 5, 2), (1459, 15, 2), (2069, 2, 2), (2069, 3, 2), (2069, 4, 2), (2039, 9, 2), (2069, 5, 2), (1931, 12, 2), (2063, 7, 2), (2069, 6, 2), (1091, 16, 2), (2069, 4, 3), (1847, 13, 2), (1471, 15, 2), (2081, 2, 2), (2081, 3, 2)]
private theorem checkC_129 : checkBlk 2069 wC_129 = true := by decide +kernel
private def wC_130 : List (ℕ × ℕ × ℕ) := [(2083, 2, 2), (2083, 3, 2), (2083, 4, 2), (2053, 9, 2), (2087, 2, 2), (2087, 3, 2), (2089, 2, 2), (2089, 3, 2), (2089, 4, 2), (1949, 12, 2), (2089, 5, 2), (2087, 6, 2), (2083, 7, 2), (2089, 6, 2), (1721, 14, 2), (1489, 15, 2)]
private theorem checkC_130 : checkBlk 2085 wC_130 = true := by decide +kernel
private def wC_131 : List (ℕ × ℕ × ℕ) := [(2099, 2, 2), (2099, 3, 2), (2099, 4, 2), (2069, 9, 2), (2099, 5, 2), (1721, 14, 3), (2017, 11, 2), (2099, 6, 2), (2087, 8, 2), (1499, 15, 2), (2089, 8, 2), (2099, 5, 3), (2111, 2, 2), (2111, 3, 2), (2113, 2, 2), (2113, 3, 2)]
private theorem checkC_131 : checkBlk 2101 wC_131 = true := by decide +kernel
private def wC_132 : List (ℕ × ℕ × ℕ) := [(2113, 4, 2), (2083, 9, 2), (2113, 5, 2), (2111, 6, 2), (2099, 8, 2), (2113, 6, 2), (1889, 13, 2), (2089, 9, 2), (2111, 7, 2), (2113, 5, 3), (2113, 7, 2), (2099, 8, 3), (2039, 11, 2), (1889, 13, 3), (2129, 2, 2), (2129, 3, 2)]
private theorem checkC_132 : checkBlk 2117 wC_132 = true := by decide +kernel
private def wC_133 : List (ℕ × ℕ × ℕ) := [(2131, 2, 2), (2131, 3, 2), (2131, 4, 2), (2039, 11, 3), (2131, 5, 2), (2129, 6, 2), (2137, 2, 2), (2137, 3, 2), (2137, 4, 2), (1997, 12, 2), (2141, 2, 2), (2141, 3, 2), (2143, 2, 2), (2143, 3, 2), (2143, 4, 2), (2113, 9, 2)]
private theorem checkC_133 : checkBlk 2133 wC_133 = true := by decide +kernel
private def wC_134 : List (ℕ × ℕ × ℕ) := [(2143, 5, 2), (2141, 6, 2), (2137, 7, 2), (2143, 6, 2), (2131, 8, 2), (1543, 15, 2), (2153, 2, 2), (2153, 3, 2), (2153, 4, 2), (2137, 7, 3), (2153, 5, 2), (1549, 15, 2), (1783, 14, 2), (2153, 6, 2), (2161, 2, 2), (2161, 3, 2)]
private theorem checkC_134 : checkBlk 2149 wC_134 = true := by decide +kernel
private def wC_135 : List (ℕ × ℕ × ℕ) := [(2161, 4, 2), (2131, 9, 2), (2161, 5, 2), (1783, 14, 3), (2113, 10, 2), (2161, 6, 2), (2081, 11, 2), (2137, 9, 2), (2083, 11, 2), (2029, 12, 2), (2161, 7, 2), (2141, 9, 2), (2087, 11, 2), (2143, 9, 2), (2089, 11, 2), (2083, 11, 3)]
private theorem checkC_135 : checkBlk 2165 wC_135 = true := by decide +kernel
private def wC_136 : List (ℕ × ℕ × ℕ) := [(2179, 2, 2), (2179, 3, 2), (2179, 4, 2), (2039, 12, 2), (2179, 5, 2), (2089, 11, 3), (2131, 10, 2), (2179, 6, 2), (2099, 11, 2), (1579, 15, 2), (593, 17, 2), (2179, 5, 3), (2179, 7, 2), (1583, 15, 2), (2113, 10, 4), (2161, 9, 2)]
private theorem checkC_136 : checkBlk 2181 wC_136 = true := by decide +kernel
private def wC_137 : List (ℕ × ℕ × ℕ) := [(2141, 10, 2), (2053, 12, 2), (2143, 10, 2), (2179, 7, 3), (2179, 8, 2), (2141, 9, 4), (2113, 11, 2), (2141, 10, 3), (2203, 2, 2), (2203, 3, 2), (2203, 4, 2), (2063, 12, 2), (2207, 2, 2), (2207, 3, 2), (2207, 4, 2), (2203, 6, 2)]
private theorem checkC_137 : checkBlk 2197 wC_137 = true := by decide +kernel
private def wC_138 : List (ℕ × ℕ × ℕ) := [(2207, 5, 2), (2179, 9, 2), (2213, 2, 2), (2213, 3, 2), (2213, 4, 2), (1607, 15, 2), (2213, 5, 2), (1609, 15, 2), (2207, 7, 2), (2213, 6, 2), (2221, 2, 2), (2221, 3, 2), (2221, 4, 2), (2081, 12, 2), (2221, 5, 2), (2083, 12, 2)]
private theorem checkC_138 : checkBlk 2213 wC_138 = true := by decide +kernel
private def wC_139 : List (ℕ × ℕ × ℕ) := [(2207, 8, 2), (2221, 6, 2), (2141, 11, 2), (2087, 12, 2), (2143, 11, 2), (2089, 12, 2), (2221, 7, 2), (2207, 8, 3), (2003, 13, 2), (2203, 9, 2), (2237, 2, 2), (2237, 3, 2), (2239, 2, 2), (2239, 3, 2), (2239, 4, 2), (2099, 12, 2)]
private theorem checkC_139 : checkBlk 2229 wC_139 = true := by decide +kernel
private def wC_140 : List (ℕ × ℕ × ℕ) := [(2243, 2, 2), (2243, 3, 2), (2243, 4, 2), (2239, 6, 2), (2243, 5, 2), (2239, 4, 3), (2237, 7, 2), (2243, 6, 2), (2251, 2, 2), (2251, 3, 2), (2251, 4, 2), (2221, 9, 2), (2251, 5, 2), (2113, 12, 2), (2237, 8, 2), (2251, 6, 2)]
private theorem checkC_140 : checkBlk 2245 wC_140 = true := by decide +kernel
private def wC_141 : List (ℕ × ℕ × ℕ) := [(2239, 8, 2), (2251, 4, 3), (2207, 10, 2), (2251, 5, 3), (2251, 7, 2), (2237, 8, 3), (1889, 14, 2), (1657, 15, 2), (2267, 2, 2), (2267, 3, 2), (2269, 2, 2), (2269, 3, 2), (2269, 4, 2), (2239, 9, 2), (2273, 2, 2), (2273, 3, 2)]
private theorem checkC_141 : checkBlk 2261 wC_141 = true := by decide +kernel
private def wC_142 : List (ℕ × ℕ × ℕ) := [(2273, 4, 2), (2269, 6, 2), (2273, 5, 2), (1669, 15, 2), (2267, 7, 2), (2273, 6, 2), (2281, 2, 2), (2281, 3, 2), (2281, 4, 2), (2251, 9, 2), (2281, 5, 2), (2143, 12, 2), (2287, 2, 2), (2287, 3, 2), (2287, 4, 2), (2281, 4, 3)]
private theorem checkC_142 : checkBlk 2277 wC_142 = true := by decide +kernel
private def wC_143 : List (ℕ × ℕ × ℕ) := [(2287, 5, 2), (2281, 5, 3), (2293, 2, 2), (2293, 3, 2), (2293, 4, 2), (2153, 12, 2), (2297, 2, 2), (2297, 3, 2), (2297, 4, 2), (2293, 6, 2), (2297, 5, 2), (2269, 9, 2), (2273, 5, 4), (2297, 6, 2), (2293, 7, 2), (2273, 9, 2)]
private theorem checkC_143 : checkBlk 2293 wC_143 = true := by decide +kernel
private def wC_144 : List (ℕ × ℕ × ℕ) := [(2287, 8, 2), (1699, 15, 2), (2309, 2, 2), (2309, 3, 2), (2311, 2, 2), (2311, 3, 2), (2311, 4, 2), (2281, 9, 2), (2311, 5, 2), (2309, 6, 2), (2297, 8, 2), (2311, 6, 2), (2087, 13, 2), (2287, 9, 2), (2309, 7, 2), (2179, 12, 2)]
private theorem checkC_144 : checkBlk 2309 wC_144 = true := by decide +kernel
private def wC_145 : List (ℕ × ℕ × ℕ) := [(2311, 7, 2), (2297, 8, 3), (2237, 11, 2), (2293, 9, 2), (2273, 10, 2), (2309, 7, 3), (2309, 8, 2), (2297, 9, 2), (2311, 8, 2), (1723, 15, 2), (2333, 2, 2), (2333, 3, 2), (2333, 4, 2), (2309, 8, 3), (2333, 5, 2), (2311, 8, 3)]
private theorem checkC_145 : checkBlk 2325 wC_145 = true := by decide +kernel
private def wC_146 : List (ℕ × ℕ × ℕ) := [(2339, 2, 2), (2339, 3, 2), (2341, 2, 2), (2341, 3, 2), (2341, 4, 2), (2311, 9, 2), (2341, 5, 2), (2339, 6, 2), (2347, 2, 2), (2347, 3, 2), (2347, 4, 2), (2207, 12, 2), (2351, 2, 2), (2351, 3, 2), (2351, 4, 2), (2347, 6, 2)]
private theorem checkC_146 : checkBlk 2341 wC_146 = true := by decide +kernel
private def wC_147 : List (ℕ × ℕ × ℕ) := [(2351, 5, 2), (2213, 12, 2), (2357, 2, 2), (2357, 3, 2), (2357, 4, 2), (2351, 4, 3), (2357, 5, 2), (1753, 15, 2), (2351, 7, 2), (2357, 6, 2), (2311, 10, 2), (2333, 9, 2), (2347, 8, 2), (1759, 15, 2), (2357, 7, 2), (2351, 7, 3)]
private theorem checkC_147 : checkBlk 2357 wC_147 = true := by decide +kernel
private def wC_148 : List (ℕ × ℕ × ℕ) := [(2371, 2, 2), (2371, 3, 2), (2371, 4, 2), (2341, 9, 2), (2371, 5, 2), (2357, 7, 3), (2377, 2, 2), (2377, 3, 2), (2377, 4, 2), (2347, 9, 2), (2381, 2, 2), (2381, 3, 2), (2383, 2, 2), (2383, 3, 2), (2383, 4, 2), (2243, 12, 2)]
private theorem checkC_148 : checkBlk 2373 wC_148 = true := by decide +kernel
private def wC_149 : List (ℕ × ℕ × ℕ) := [(2383, 5, 2), (2381, 6, 2), (2389, 2, 2), (2389, 3, 2), (2389, 4, 2), (1783, 15, 2), (2393, 2, 2), (2393, 3, 2), (2393, 4, 2), (2389, 6, 2), (2393, 5, 2), (1789, 15, 2), (2399, 2, 2), (2399, 3, 2), (2399, 4, 2), (2393, 4, 3)]
private theorem checkC_149 : checkBlk 2389 wC_149 = true := by decide +kernel
private def wC_150 : List (ℕ × ℕ × ℕ) := [(2399, 5, 2), (2371, 9, 2), (2393, 7, 2), (2399, 6, 2), (811, 17, 2), (2399, 4, 3), (2389, 8, 2), (2377, 9, 2), (2411, 2, 2), (2411, 3, 2), (2411, 4, 2), (2381, 9, 2), (2411, 5, 2), (2383, 9, 2), (2417, 2, 2), (2417, 3, 2)]
private theorem checkC_150 : checkBlk 2405 wC_150 = true := by decide +kernel
private def wC_151 : List (ℕ × ℕ × ℕ) := [(2417, 4, 2), (1811, 15, 2), (2417, 5, 2), (2389, 9, 2), (2423, 2, 2), (2423, 3, 2), (2423, 4, 2), (2393, 9, 2), (2423, 5, 2), (2417, 5, 3), (2417, 7, 2), (2423, 6, 2), (2411, 8, 2), (2399, 9, 2), (1447, 16, 2), (2423, 5, 3)]
private theorem checkC_151 : checkBlk 2421 wC_151 = true := by decide +kernel
private def wC_152 : List (ℕ × ℕ × ℕ) := [(2423, 7, 2), (2293, 12, 2), (2437, 2, 2), (2437, 3, 2), (2437, 4, 2), (2297, 12, 2), (2441, 2, 2), (2441, 3, 2), (2441, 4, 2), (2437, 6, 2), (2441, 5, 2), (2437, 4, 3), (2447, 2, 2), (2447, 3, 2), (2447, 4, 2), (2417, 9, 2)]
private theorem checkC_152 : checkBlk 2437 wC_152 = true := by decide +kernel
private def wC_153 : List (ℕ × ℕ × ℕ) := [(2447, 5, 2), (2309, 12, 2), (2441, 7, 2), (2447, 6, 2), (859, 17, 2), (2423, 9, 2), (2437, 8, 2), (2447, 5, 3), (2459, 2, 2), (2459, 3, 2), (2459, 4, 2), (859, 17, 3), (2459, 5, 2), (2437, 8, 3), (2411, 10, 2), (2459, 6, 2)]
private theorem checkC_153 : checkBlk 2453 wC_153 = true := by decide +kernel
private def wC_154 : List (ℕ × ℕ × ℕ) := [(2467, 2, 2), (2467, 3, 2), (2467, 4, 2), (2437, 9, 2), (2467, 5, 2), (2411, 10, 3), (2473, 2, 2), (2473, 3, 2), (2473, 4, 2), (2333, 12, 2), (2477, 2, 2), (2477, 3, 2), (2477, 4, 2), (2473, 6, 2), (2477, 5, 2), (2339, 12, 2)]
private theorem checkC_154 : checkBlk 2469 wC_154 = true := by decide +kernel
private def wC_155 : List (ℕ × ℕ × ℕ) := [(2251, 13, 2), (2477, 6, 2), (2473, 7, 2), (1877, 15, 2), (2467, 8, 2), (1879, 15, 2), (2477, 7, 2), (2347, 12, 2), (2437, 10, 2), (2459, 9, 2), (2473, 8, 2), (2351, 12, 2), (2441, 10, 2), (2477, 7, 3), (2477, 8, 2), (1889, 15, 2)]
private theorem checkC_155 : checkBlk 2485 wC_155 = true := by decide +kernel
private def wC_156 : List (ℕ × ℕ × ℕ) := [(2411, 11, 2), (2467, 9, 2), (2447, 10, 2), (2441, 10, 3), (2503, 2, 2), (2503, 3, 2), (2503, 4, 2), (2473, 9, 2), (2503, 5, 2), (2447, 10, 3), (1523, 16, 2), (2503, 6, 2), (2423, 11, 2), (2503, 4, 3), (2459, 10, 2), (2371, 12, 2)]
private theorem checkC_156 : checkBlk 2501 wC_156 = true := by decide +kernel
private def wC_157 : List (ℕ × ℕ × ℕ) := [(2503, 7, 2), (1907, 15, 2), (2141, 14, 2), (2423, 11, 3), (2287, 13, 2), (2377, 12, 2), (2521, 2, 2), (2521, 3, 2), (2521, 4, 2), (2381, 12, 2), (2521, 5, 2), (2383, 12, 2), (2473, 10, 2), (2521, 6, 2), (2441, 11, 2), (2521, 4, 3)]
private theorem checkC_157 : checkBlk 2517 wC_157 = true := by decide +kernel
private def wC_158 : List (ℕ × ℕ × ℕ) := [(2531, 2, 2), (2531, 3, 2), (2531, 4, 2), (2473, 10, 3), (2531, 5, 2), (2503, 9, 2), (2161, 14, 2), (2531, 6, 2), (2539, 2, 2), (2539, 3, 2), (2539, 4, 2), (2399, 12, 2), (2543, 2, 2), (2543, 3, 2), (2543, 4, 2), (2539, 6, 2)]
private theorem checkC_158 : checkBlk 2533 wC_158 = true := by decide +kernel
private def wC_159 : List (ℕ × ℕ × ℕ) := [(2543, 5, 2), (2539, 4, 3), (2549, 2, 2), (2549, 3, 2), (2551, 2, 2), (2551, 3, 2), (2551, 4, 2), (2521, 9, 2), (2551, 5, 2), (2549, 6, 2), (2557, 2, 2), (2557, 3, 2), (2557, 4, 2), (2417, 12, 2), (2557, 5, 2), (2551, 5, 3)]
private theorem checkC_159 : checkBlk 2549 wC_159 = true := by decide +kernel
private def wC_160 : List (ℕ × ℕ × ℕ) := [(2551, 7, 2), (2557, 6, 2), (2477, 11, 2), (2423, 12, 2), (971, 17, 2), (2557, 5, 3), (2557, 7, 2), (2551, 7, 3), (2551, 8, 2), (2539, 9, 2), (2341, 13, 2), (971, 17, 3), (2521, 10, 2), (2543, 9, 2), (2557, 8, 2), (2551, 8, 3)]
private theorem checkC_160 : checkBlk 2565 wC_160 = true := by decide +kernel
private def wC_161 : List (ℕ × ℕ × ℕ) := [(2579, 2, 2), (2579, 3, 2), (2579, 4, 2), (2549, 9, 2), (2579, 5, 2), (2551, 9, 2), (2531, 10, 2), (2579, 6, 2), (1601, 16, 2), (1979, 15, 2), (2357, 13, 2), (2557, 9, 2), (2591, 2, 2), (2591, 3, 2), (2593, 2, 2), (2593, 3, 2)]
private theorem checkC_161 : checkBlk 2581 wC_161 = true := by decide +kernel
private def wC_162 : List (ℕ × ℕ × ℕ) := [(2593, 4, 2), (1987, 15, 2), (2593, 5, 2), (2591, 6, 2), (2579, 8, 2), (2593, 6, 2), (2521, 10, 4), (2459, 12, 2), (2591, 7, 2), (2593, 5, 3), (2593, 7, 2), (1997, 15, 2), (1621, 16, 2), (1999, 15, 2), (2609, 2, 2), (2609, 3, 2)]
private theorem checkC_162 : checkBlk 2597 wC_162 = true := by decide +kernel
private def wC_163 : List (ℕ × ℕ × ℕ) := [(2609, 4, 2), (2579, 9, 2), (2609, 5, 2), (31, 18, 2), (2383, 13, 2), (2609, 6, 2), (2617, 2, 2), (2617, 3, 2), (2617, 4, 2), (2477, 12, 2), (2621, 2, 2), (2621, 3, 2), (2621, 4, 2), (2617, 6, 2), (2621, 5, 2), (2593, 9, 2)]
private theorem checkC_163 : checkBlk 2613 wC_163 = true := by decide +kernel
private def wC_164 : List (ℕ × ℕ × ℕ) := [(2539, 11, 2), (2621, 6, 2), (2617, 7, 2), (47, 18, 2), (2543, 11, 2), (2621, 5, 3), (2633, 2, 2), (2633, 3, 2), (2633, 4, 2), (2027, 15, 2), (2633, 5, 2), (2029, 15, 2), (2551, 11, 2), (2633, 6, 2), (2621, 8, 2), (2609, 9, 2)]
private theorem checkC_164 : checkBlk 2629 wC_164 = true := by decide +kernel
private def wC_165 : List (ℕ × ℕ × ℕ) := [(2411, 13, 2), (61, 18, 2), (2633, 7, 2), (2503, 12, 2), (2647, 2, 2), (2647, 3, 2), (2647, 4, 2), (2617, 9, 2), (2647, 5, 2), (2633, 7, 3), (2633, 8, 2), (2647, 6, 2), (2423, 13, 2), (73, 18, 2), (2657, 2, 2), (2657, 3, 2)]
private theorem checkC_165 : checkBlk 2645 wC_165 = true := by decide +kernel
private def wC_166 : List (ℕ × ℕ × ℕ) := [(2659, 2, 2), (2659, 3, 2), (2659, 4, 2), (2053, 15, 2), (2663, 2, 2), (2663, 3, 2), (2663, 4, 2), (2659, 6, 2), (2663, 5, 2), (2659, 4, 3), (2657, 7, 2), (2663, 6, 2), (2671, 2, 2), (2671, 3, 2), (2671, 4, 2), (2531, 12, 2)]
private theorem checkC_166 : checkBlk 2661 wC_166 = true := by decide +kernel
private def wC_167 : List (ℕ × ℕ × ℕ) := [(2671, 5, 2), (2657, 7, 3), (2677, 2, 2), (2677, 3, 2), (2677, 4, 2), (2647, 9, 2), (2677, 5, 2), (2539, 12, 2), (2683, 2, 2), (2683, 3, 2), (2683, 4, 2), (2543, 12, 2), (2687, 2, 2), (2687, 3, 2), (2689, 2, 2), (2689, 3, 2)]
private theorem checkC_167 : checkBlk 2677 wC_167 = true := by decide +kernel
private def wC_168 : List (ℕ × ℕ × ℕ) := [(2689, 4, 2), (2659, 9, 2), (2693, 2, 2), (2693, 3, 2), (2693, 4, 2), (2689, 6, 2), (2693, 5, 2), (2089, 15, 2), (2699, 2, 2), (2699, 3, 2), (2699, 4, 2), (2693, 4, 3), (2699, 5, 2), (2671, 9, 2), (2693, 7, 2), (2699, 6, 2)]
private theorem checkC_168 : checkBlk 2693 wC_168 = true := by decide +kernel
private def wC_169 : List (ℕ × ℕ × ℕ) := [(2707, 2, 2), (2707, 3, 2), (2707, 4, 2), (2677, 9, 2), (2711, 2, 2), (2711, 3, 2), (2713, 2, 2), (2713, 3, 2), (2713, 4, 2), (2683, 9, 2), (2713, 5, 2), (2711, 6, 2), (2719, 2, 2), (2719, 3, 2), (2719, 4, 2), (2689, 9, 2)]
private theorem checkC_169 : checkBlk 2709 wC_169 = true := by decide +kernel
private def wC_170 : List (ℕ × ℕ × ℕ) := [(2719, 5, 2), (2713, 5, 3), (2713, 7, 2), (2719, 6, 2), (2707, 8, 2), (2719, 4, 3), (2729, 2, 2), (2729, 3, 2), (2731, 2, 2), (2731, 3, 2), (2731, 4, 2), (2591, 12, 2), (2731, 5, 2), (2729, 6, 2), (2683, 10, 2), (2731, 6, 2)]
private theorem checkC_170 : checkBlk 2725 wC_170 = true := by decide +kernel
private def wC_171 : List (ℕ × ℕ × ℕ) := [(2719, 8, 2), (2707, 9, 2), (2741, 2, 2), (2741, 3, 2), (2741, 4, 2), (2711, 9, 2), (2741, 5, 2), (2713, 9, 2), (2693, 10, 2), (2741, 6, 2), (2749, 2, 2), (2749, 3, 2), (2749, 4, 2), (2719, 9, 2), (2753, 2, 2), (2753, 3, 2)]
private theorem checkC_171 : checkBlk 2741 wC_171 = true := by decide +kernel
private def wC_172 : List (ℕ × ℕ × ℕ) := [(2753, 4, 2), (2749, 6, 2), (2753, 5, 2), (2749, 4, 3), (2671, 11, 2), (2753, 6, 2), (2749, 7, 2), (2729, 9, 2), (2531, 13, 2), (2731, 9, 2), (2753, 7, 2), (2671, 11, 3), (2767, 2, 2), (2767, 3, 2), (2767, 4, 2), (2161, 15, 2)]
private theorem checkC_172 : checkBlk 2757 wC_172 = true := by decide +kernel
private def wC_173 : List (ℕ × ℕ × ℕ) := [(2767, 5, 2), (2753, 7, 3), (2753, 8, 2), (2767, 6, 2), (2687, 11, 2), (2633, 12, 2), (2777, 2, 2), (2777, 3, 2), (2777, 4, 2), (197, 18, 2), (2777, 5, 2), (2749, 9, 2), (2729, 10, 2), (2777, 6, 2), (2731, 10, 2), (2753, 9, 2)]
private theorem checkC_173 : checkBlk 2773 wC_173 = true := by decide +kernel
private def wC_174 : List (ℕ × ℕ × ℕ) := [(2767, 8, 2), (2179, 15, 2), (2789, 2, 2), (2789, 3, 2), (2791, 2, 2), (2791, 3, 2), (2791, 4, 2), (211, 18, 2), (2791, 5, 2), (2789, 6, 2), (2797, 2, 2), (2797, 3, 2), (2797, 4, 2), (2767, 9, 2), (2801, 2, 2), (2801, 3, 2)]
private theorem checkC_174 : checkBlk 2789 wC_174 = true := by decide +kernel
private def wC_175 : List (ℕ × ℕ × ℕ) := [(2803, 2, 2), (2803, 3, 2), (2803, 4, 2), (2663, 12, 2), (2803, 5, 2), (2801, 6, 2), (2797, 7, 2), (2803, 6, 2), (2791, 8, 2), (2203, 15, 2), (2801, 7, 2), (2671, 12, 2), (2803, 7, 2), (2207, 15, 2), (2797, 8, 2), (2791, 8, 3)]
private theorem checkC_175 : checkBlk 2805 wC_175 = true := by decide +kernel
private def wC_176 : List (ℕ × ℕ × ℕ) := [(2819, 2, 2), (2819, 3, 2), (2819, 4, 2), (2789, 9, 2), (2819, 5, 2), (2791, 9, 2), (2593, 13, 2), (2819, 6, 2), (1231, 17, 2), (2819, 4, 3), (2741, 11, 2), (2797, 9, 2), (2819, 7, 2), (2689, 12, 2), (2833, 2, 2), (2833, 3, 2)]
private theorem checkC_176 : checkBlk 2821 wC_176 = true := by decide +kernel
private def wC_177 : List (ℕ × ℕ × ℕ) := [(2833, 4, 2), (2803, 9, 2), (2837, 2, 2), (2837, 3, 2), (2837, 4, 2), (2833, 6, 2), (2837, 5, 2), (2699, 12, 2), (2843, 2, 2), (2843, 3, 2), (2843, 4, 2), (2237, 15, 2), (2843, 5, 2), (2239, 15, 2), (2837, 7, 2), (2843, 6, 2)]
private theorem checkC_177 : checkBlk 2837 wC_177 = true := by decide +kernel
private def wC_178 : List (ℕ × ℕ × ℕ) := [(2851, 2, 2), (2851, 3, 2), (2851, 4, 2), (2711, 12, 2), (2851, 5, 2), (2713, 12, 2), (2857, 2, 2), (2857, 3, 2), (2857, 4, 2), (2251, 15, 2), (2861, 2, 2), (2861, 3, 2), (2861, 4, 2), (2857, 6, 2), (2861, 5, 2), (2833, 9, 2)]
private theorem checkC_178 : checkBlk 2853 wC_178 = true := by decide +kernel
private def wC_179 : List (ℕ × ℕ × ℕ) := [(2837, 5, 4), (2861, 6, 2), (2857, 7, 2), (2837, 9, 2), (2851, 8, 2), (2729, 12, 2), (2861, 7, 2), (2731, 12, 2), (1889, 16, 2), (2843, 9, 2), (2857, 8, 2), (2269, 15, 2), (2879, 2, 2), (2879, 3, 2), (2879, 4, 2), (2273, 15, 2)]
private theorem checkC_179 : checkBlk 2869 wC_179 = true := by decide +kernel
private def wC_180 : List (ℕ × ℕ × ℕ) := [(2879, 5, 2), (2851, 9, 2), (2797, 11, 2), (2879, 6, 2), (2887, 2, 2), (2887, 3, 2), (2887, 4, 2), (2857, 9, 2), (2887, 5, 2), (2749, 12, 2), (1907, 16, 2), (2887, 6, 2), (2663, 13, 2), (2753, 12, 2), (2897, 2, 2), (2897, 3, 2)]
private theorem checkC_180 : checkBlk 2885 wC_180 = true := by decide +kernel
private def wC_181 : List (ℕ × ℕ × ℕ) := [(2897, 4, 2), (317, 18, 2), (2897, 5, 2), (2293, 15, 2), (2903, 2, 2), (2903, 3, 2), (2903, 4, 2), (2297, 15, 2), (2903, 5, 2), (2897, 5, 3), (2909, 2, 2), (2909, 3, 2), (2909, 4, 2), (2879, 9, 2), (2909, 5, 2), (331, 18, 2)]
private theorem checkC_181 : checkBlk 2901 wC_181 = true := by decide +kernel
private def wC_182 : List (ℕ × ℕ × ℕ) := [(2903, 7, 2), (2909, 6, 2), (2917, 2, 2), (2917, 3, 2), (2917, 4, 2), (2887, 9, 2), (2917, 5, 2), (2903, 7, 3), (2903, 8, 2), (2917, 6, 2), (2837, 11, 2), (2917, 4, 3), (2927, 2, 2), (2927, 3, 2), (2927, 4, 2), (2897, 9, 2)]
private theorem checkC_182 : checkBlk 2917 wC_182 = true := by decide +kernel
private def wC_183 : List (ℕ × ℕ × ℕ) := [(2927, 5, 2), (2789, 12, 2), (2879, 10, 2), (2927, 6, 2), (1949, 16, 2), (2903, 9, 2), (2917, 8, 2), (2927, 5, 3), (2939, 2, 2), (2939, 3, 2), (2939, 4, 2), (2909, 9, 2), (2939, 5, 2), (2801, 12, 2), (2857, 11, 2), (2939, 6, 2)]
private theorem checkC_183 : checkBlk 2933 wC_183 = true := by decide +kernel
private def wC_184 : List (ℕ × ℕ × ℕ) := [(2927, 8, 2), (2339, 15, 2), (2861, 11, 2), (2917, 9, 2), (2939, 7, 2), (2857, 11, 3), (2953, 2, 2), (2953, 3, 2), (2953, 4, 2), (2347, 15, 2), (2957, 2, 2), (2957, 3, 2), (2957, 4, 2), (2953, 6, 2), (2957, 5, 2), (2819, 12, 2)]
private theorem checkC_184 : checkBlk 2949 wC_184 = true := by decide +kernel
private def wC_185 : List (ℕ × ℕ × ℕ) := [(2963, 2, 2), (2963, 3, 2), (2963, 4, 2), (2357, 15, 2), (2963, 5, 2), (2957, 5, 3), (2969, 2, 2), (2969, 3, 2), (2971, 2, 2), (2971, 3, 2), (2971, 4, 2), (2963, 5, 3), (2971, 5, 2), (2969, 6, 2), (2957, 8, 2), (2971, 6, 2)]
private theorem checkC_185 : checkBlk 2965 wC_185 = true := by decide +kernel
private def wC_186 : List (ℕ × ℕ × ℕ) := [(1993, 16, 2), (2837, 12, 2), (2969, 7, 2), (2971, 5, 3), (2971, 7, 2), (401, 18, 2), (2897, 11, 2), (2953, 9, 2), (2957, 5, 4), (2969, 7, 3), (2969, 8, 2), (2957, 9, 2), (2971, 8, 2), (2383, 15, 2), (2939, 10, 2), (2851, 12, 2)]
private theorem checkC_186 : checkBlk 2981 wC_186 = true := by decide +kernel
private def wC_187 : List (ℕ × ℕ × ℕ) := [(1399, 17, 2), (2963, 9, 2), (2909, 11, 2), (2389, 15, 2)]
private theorem checkC_187 : checkBlk 2997 wC_187 = true := by decide +kernel

end OEIS_A154263_H1

theorem OMA.solution : OMA.R_oeis_a154263_R1.H1 := by
  intro n hn1 hn2
  by_cases h_0_187 : n ≤ 1508
  · by_cases h_0_93 : n ≤ 756
    · by_cases h_0_46 : n ≤ 388
      · by_cases h_0_23 : n ≤ 196
        · by_cases h_0_11 : n ≤ 100
          · by_cases h_0_5 : n ≤ 52
            · by_cases h_0_2 : n ≤ 36
              · by_cases h_0_1 : n ≤ 20
                · have hlen : n - 5 < OEIS_A154263_H1.wC_0.length := by
                    change n - 5 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 5 _ OEIS_A154263_H1.checkC_0 (n - 5) hlen
                  rw [show 5 + (n - 5) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 21 < OEIS_A154263_H1.wC_1.length := by
                    change n - 21 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 21 _ OEIS_A154263_H1.checkC_1 (n - 21) hlen
                  rw [show 21 + (n - 21) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 37 < OEIS_A154263_H1.wC_2.length := by
                  change n - 37 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 37 _ OEIS_A154263_H1.checkC_2 (n - 37) hlen
                rw [show 37 + (n - 37) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_3_5 : n ≤ 84
              · by_cases h_3_4 : n ≤ 68
                · have hlen : n - 53 < OEIS_A154263_H1.wC_3.length := by
                    change n - 53 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 53 _ OEIS_A154263_H1.checkC_3 (n - 53) hlen
                  rw [show 53 + (n - 53) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 69 < OEIS_A154263_H1.wC_4.length := by
                    change n - 69 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 69 _ OEIS_A154263_H1.checkC_4 (n - 69) hlen
                  rw [show 69 + (n - 69) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 85 < OEIS_A154263_H1.wC_5.length := by
                  change n - 85 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 85 _ OEIS_A154263_H1.checkC_5 (n - 85) hlen
                rw [show 85 + (n - 85) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_6_11 : n ≤ 148
            · by_cases h_6_8 : n ≤ 132
              · by_cases h_6_7 : n ≤ 116
                · have hlen : n - 101 < OEIS_A154263_H1.wC_6.length := by
                    change n - 101 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 101 _ OEIS_A154263_H1.checkC_6 (n - 101) hlen
                  rw [show 101 + (n - 101) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 117 < OEIS_A154263_H1.wC_7.length := by
                    change n - 117 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 117 _ OEIS_A154263_H1.checkC_7 (n - 117) hlen
                  rw [show 117 + (n - 117) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 133 < OEIS_A154263_H1.wC_8.length := by
                  change n - 133 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 133 _ OEIS_A154263_H1.checkC_8 (n - 133) hlen
                rw [show 133 + (n - 133) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_9_11 : n ≤ 180
              · by_cases h_9_10 : n ≤ 164
                · have hlen : n - 149 < OEIS_A154263_H1.wC_9.length := by
                    change n - 149 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 149 _ OEIS_A154263_H1.checkC_9 (n - 149) hlen
                  rw [show 149 + (n - 149) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 165 < OEIS_A154263_H1.wC_10.length := by
                    change n - 165 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 165 _ OEIS_A154263_H1.checkC_10 (n - 165) hlen
                  rw [show 165 + (n - 165) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 181 < OEIS_A154263_H1.wC_11.length := by
                  change n - 181 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 181 _ OEIS_A154263_H1.checkC_11 (n - 181) hlen
                rw [show 181 + (n - 181) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_12_23 : n ≤ 292
          · by_cases h_12_17 : n ≤ 244
            · by_cases h_12_14 : n ≤ 228
              · by_cases h_12_13 : n ≤ 212
                · have hlen : n - 197 < OEIS_A154263_H1.wC_12.length := by
                    change n - 197 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 197 _ OEIS_A154263_H1.checkC_12 (n - 197) hlen
                  rw [show 197 + (n - 197) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 213 < OEIS_A154263_H1.wC_13.length := by
                    change n - 213 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 213 _ OEIS_A154263_H1.checkC_13 (n - 213) hlen
                  rw [show 213 + (n - 213) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 229 < OEIS_A154263_H1.wC_14.length := by
                  change n - 229 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 229 _ OEIS_A154263_H1.checkC_14 (n - 229) hlen
                rw [show 229 + (n - 229) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_15_17 : n ≤ 276
              · by_cases h_15_16 : n ≤ 260
                · have hlen : n - 245 < OEIS_A154263_H1.wC_15.length := by
                    change n - 245 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 245 _ OEIS_A154263_H1.checkC_15 (n - 245) hlen
                  rw [show 245 + (n - 245) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 261 < OEIS_A154263_H1.wC_16.length := by
                    change n - 261 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 261 _ OEIS_A154263_H1.checkC_16 (n - 261) hlen
                  rw [show 261 + (n - 261) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 277 < OEIS_A154263_H1.wC_17.length := by
                  change n - 277 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 277 _ OEIS_A154263_H1.checkC_17 (n - 277) hlen
                rw [show 277 + (n - 277) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_18_23 : n ≤ 340
            · by_cases h_18_20 : n ≤ 324
              · by_cases h_18_19 : n ≤ 308
                · have hlen : n - 293 < OEIS_A154263_H1.wC_18.length := by
                    change n - 293 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 293 _ OEIS_A154263_H1.checkC_18 (n - 293) hlen
                  rw [show 293 + (n - 293) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 309 < OEIS_A154263_H1.wC_19.length := by
                    change n - 309 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 309 _ OEIS_A154263_H1.checkC_19 (n - 309) hlen
                  rw [show 309 + (n - 309) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 325 < OEIS_A154263_H1.wC_20.length := by
                  change n - 325 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 325 _ OEIS_A154263_H1.checkC_20 (n - 325) hlen
                rw [show 325 + (n - 325) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_21_23 : n ≤ 372
              · by_cases h_21_22 : n ≤ 356
                · have hlen : n - 341 < OEIS_A154263_H1.wC_21.length := by
                    change n - 341 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 341 _ OEIS_A154263_H1.checkC_21 (n - 341) hlen
                  rw [show 341 + (n - 341) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 357 < OEIS_A154263_H1.wC_22.length := by
                    change n - 357 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 357 _ OEIS_A154263_H1.checkC_22 (n - 357) hlen
                  rw [show 357 + (n - 357) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 373 < OEIS_A154263_H1.wC_23.length := by
                  change n - 373 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 373 _ OEIS_A154263_H1.checkC_23 (n - 373) hlen
                rw [show 373 + (n - 373) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
      · by_cases h_24_46 : n ≤ 580
        · by_cases h_24_35 : n ≤ 484
          · by_cases h_24_29 : n ≤ 436
            · by_cases h_24_26 : n ≤ 420
              · by_cases h_24_25 : n ≤ 404
                · have hlen : n - 389 < OEIS_A154263_H1.wC_24.length := by
                    change n - 389 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 389 _ OEIS_A154263_H1.checkC_24 (n - 389) hlen
                  rw [show 389 + (n - 389) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 405 < OEIS_A154263_H1.wC_25.length := by
                    change n - 405 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 405 _ OEIS_A154263_H1.checkC_25 (n - 405) hlen
                  rw [show 405 + (n - 405) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 421 < OEIS_A154263_H1.wC_26.length := by
                  change n - 421 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 421 _ OEIS_A154263_H1.checkC_26 (n - 421) hlen
                rw [show 421 + (n - 421) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_27_29 : n ≤ 468
              · by_cases h_27_28 : n ≤ 452
                · have hlen : n - 437 < OEIS_A154263_H1.wC_27.length := by
                    change n - 437 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 437 _ OEIS_A154263_H1.checkC_27 (n - 437) hlen
                  rw [show 437 + (n - 437) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 453 < OEIS_A154263_H1.wC_28.length := by
                    change n - 453 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 453 _ OEIS_A154263_H1.checkC_28 (n - 453) hlen
                  rw [show 453 + (n - 453) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 469 < OEIS_A154263_H1.wC_29.length := by
                  change n - 469 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 469 _ OEIS_A154263_H1.checkC_29 (n - 469) hlen
                rw [show 469 + (n - 469) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_30_35 : n ≤ 532
            · by_cases h_30_32 : n ≤ 516
              · by_cases h_30_31 : n ≤ 500
                · have hlen : n - 485 < OEIS_A154263_H1.wC_30.length := by
                    change n - 485 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 485 _ OEIS_A154263_H1.checkC_30 (n - 485) hlen
                  rw [show 485 + (n - 485) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 501 < OEIS_A154263_H1.wC_31.length := by
                    change n - 501 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 501 _ OEIS_A154263_H1.checkC_31 (n - 501) hlen
                  rw [show 501 + (n - 501) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 517 < OEIS_A154263_H1.wC_32.length := by
                  change n - 517 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 517 _ OEIS_A154263_H1.checkC_32 (n - 517) hlen
                rw [show 517 + (n - 517) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_33_35 : n ≤ 564
              · by_cases h_33_34 : n ≤ 548
                · have hlen : n - 533 < OEIS_A154263_H1.wC_33.length := by
                    change n - 533 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 533 _ OEIS_A154263_H1.checkC_33 (n - 533) hlen
                  rw [show 533 + (n - 533) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 549 < OEIS_A154263_H1.wC_34.length := by
                    change n - 549 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 549 _ OEIS_A154263_H1.checkC_34 (n - 549) hlen
                  rw [show 549 + (n - 549) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 565 < OEIS_A154263_H1.wC_35.length := by
                  change n - 565 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 565 _ OEIS_A154263_H1.checkC_35 (n - 565) hlen
                rw [show 565 + (n - 565) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_36_46 : n ≤ 676
          · by_cases h_36_41 : n ≤ 628
            · by_cases h_36_38 : n ≤ 612
              · by_cases h_36_37 : n ≤ 596
                · have hlen : n - 581 < OEIS_A154263_H1.wC_36.length := by
                    change n - 581 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 581 _ OEIS_A154263_H1.checkC_36 (n - 581) hlen
                  rw [show 581 + (n - 581) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 597 < OEIS_A154263_H1.wC_37.length := by
                    change n - 597 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 597 _ OEIS_A154263_H1.checkC_37 (n - 597) hlen
                  rw [show 597 + (n - 597) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 613 < OEIS_A154263_H1.wC_38.length := by
                  change n - 613 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 613 _ OEIS_A154263_H1.checkC_38 (n - 613) hlen
                rw [show 613 + (n - 613) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_39_41 : n ≤ 660
              · by_cases h_39_40 : n ≤ 644
                · have hlen : n - 629 < OEIS_A154263_H1.wC_39.length := by
                    change n - 629 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 629 _ OEIS_A154263_H1.checkC_39 (n - 629) hlen
                  rw [show 629 + (n - 629) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 645 < OEIS_A154263_H1.wC_40.length := by
                    change n - 645 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 645 _ OEIS_A154263_H1.checkC_40 (n - 645) hlen
                  rw [show 645 + (n - 645) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 661 < OEIS_A154263_H1.wC_41.length := by
                  change n - 661 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 661 _ OEIS_A154263_H1.checkC_41 (n - 661) hlen
                rw [show 661 + (n - 661) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_42_46 : n ≤ 724
            · by_cases h_42_44 : n ≤ 708
              · by_cases h_42_43 : n ≤ 692
                · have hlen : n - 677 < OEIS_A154263_H1.wC_42.length := by
                    change n - 677 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 677 _ OEIS_A154263_H1.checkC_42 (n - 677) hlen
                  rw [show 677 + (n - 677) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 693 < OEIS_A154263_H1.wC_43.length := by
                    change n - 693 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 693 _ OEIS_A154263_H1.checkC_43 (n - 693) hlen
                  rw [show 693 + (n - 693) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 709 < OEIS_A154263_H1.wC_44.length := by
                  change n - 709 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 709 _ OEIS_A154263_H1.checkC_44 (n - 709) hlen
                rw [show 709 + (n - 709) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_45_46 : n ≤ 740
              · have hlen : n - 725 < OEIS_A154263_H1.wC_45.length := by
                  change n - 725 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 725 _ OEIS_A154263_H1.checkC_45 (n - 725) hlen
                rw [show 725 + (n - 725) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 741 < OEIS_A154263_H1.wC_46.length := by
                  change n - 741 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 741 _ OEIS_A154263_H1.checkC_46 (n - 741) hlen
                rw [show 741 + (n - 741) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
    · by_cases h_47_93 : n ≤ 1140
      · by_cases h_47_70 : n ≤ 948
        · by_cases h_47_58 : n ≤ 852
          · by_cases h_47_52 : n ≤ 804
            · by_cases h_47_49 : n ≤ 788
              · by_cases h_47_48 : n ≤ 772
                · have hlen : n - 757 < OEIS_A154263_H1.wC_47.length := by
                    change n - 757 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 757 _ OEIS_A154263_H1.checkC_47 (n - 757) hlen
                  rw [show 757 + (n - 757) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 773 < OEIS_A154263_H1.wC_48.length := by
                    change n - 773 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 773 _ OEIS_A154263_H1.checkC_48 (n - 773) hlen
                  rw [show 773 + (n - 773) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 789 < OEIS_A154263_H1.wC_49.length := by
                  change n - 789 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 789 _ OEIS_A154263_H1.checkC_49 (n - 789) hlen
                rw [show 789 + (n - 789) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_50_52 : n ≤ 836
              · by_cases h_50_51 : n ≤ 820
                · have hlen : n - 805 < OEIS_A154263_H1.wC_50.length := by
                    change n - 805 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 805 _ OEIS_A154263_H1.checkC_50 (n - 805) hlen
                  rw [show 805 + (n - 805) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 821 < OEIS_A154263_H1.wC_51.length := by
                    change n - 821 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 821 _ OEIS_A154263_H1.checkC_51 (n - 821) hlen
                  rw [show 821 + (n - 821) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 837 < OEIS_A154263_H1.wC_52.length := by
                  change n - 837 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 837 _ OEIS_A154263_H1.checkC_52 (n - 837) hlen
                rw [show 837 + (n - 837) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_53_58 : n ≤ 900
            · by_cases h_53_55 : n ≤ 884
              · by_cases h_53_54 : n ≤ 868
                · have hlen : n - 853 < OEIS_A154263_H1.wC_53.length := by
                    change n - 853 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 853 _ OEIS_A154263_H1.checkC_53 (n - 853) hlen
                  rw [show 853 + (n - 853) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 869 < OEIS_A154263_H1.wC_54.length := by
                    change n - 869 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 869 _ OEIS_A154263_H1.checkC_54 (n - 869) hlen
                  rw [show 869 + (n - 869) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 885 < OEIS_A154263_H1.wC_55.length := by
                  change n - 885 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 885 _ OEIS_A154263_H1.checkC_55 (n - 885) hlen
                rw [show 885 + (n - 885) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_56_58 : n ≤ 932
              · by_cases h_56_57 : n ≤ 916
                · have hlen : n - 901 < OEIS_A154263_H1.wC_56.length := by
                    change n - 901 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 901 _ OEIS_A154263_H1.checkC_56 (n - 901) hlen
                  rw [show 901 + (n - 901) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 917 < OEIS_A154263_H1.wC_57.length := by
                    change n - 917 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 917 _ OEIS_A154263_H1.checkC_57 (n - 917) hlen
                  rw [show 917 + (n - 917) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 933 < OEIS_A154263_H1.wC_58.length := by
                  change n - 933 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 933 _ OEIS_A154263_H1.checkC_58 (n - 933) hlen
                rw [show 933 + (n - 933) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_59_70 : n ≤ 1044
          · by_cases h_59_64 : n ≤ 996
            · by_cases h_59_61 : n ≤ 980
              · by_cases h_59_60 : n ≤ 964
                · have hlen : n - 949 < OEIS_A154263_H1.wC_59.length := by
                    change n - 949 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 949 _ OEIS_A154263_H1.checkC_59 (n - 949) hlen
                  rw [show 949 + (n - 949) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 965 < OEIS_A154263_H1.wC_60.length := by
                    change n - 965 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 965 _ OEIS_A154263_H1.checkC_60 (n - 965) hlen
                  rw [show 965 + (n - 965) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 981 < OEIS_A154263_H1.wC_61.length := by
                  change n - 981 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 981 _ OEIS_A154263_H1.checkC_61 (n - 981) hlen
                rw [show 981 + (n - 981) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_62_64 : n ≤ 1028
              · by_cases h_62_63 : n ≤ 1012
                · have hlen : n - 997 < OEIS_A154263_H1.wC_62.length := by
                    change n - 997 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 997 _ OEIS_A154263_H1.checkC_62 (n - 997) hlen
                  rw [show 997 + (n - 997) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1013 < OEIS_A154263_H1.wC_63.length := by
                    change n - 1013 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1013 _ OEIS_A154263_H1.checkC_63 (n - 1013) hlen
                  rw [show 1013 + (n - 1013) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1029 < OEIS_A154263_H1.wC_64.length := by
                  change n - 1029 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1029 _ OEIS_A154263_H1.checkC_64 (n - 1029) hlen
                rw [show 1029 + (n - 1029) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_65_70 : n ≤ 1092
            · by_cases h_65_67 : n ≤ 1076
              · by_cases h_65_66 : n ≤ 1060
                · have hlen : n - 1045 < OEIS_A154263_H1.wC_65.length := by
                    change n - 1045 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1045 _ OEIS_A154263_H1.checkC_65 (n - 1045) hlen
                  rw [show 1045 + (n - 1045) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1061 < OEIS_A154263_H1.wC_66.length := by
                    change n - 1061 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1061 _ OEIS_A154263_H1.checkC_66 (n - 1061) hlen
                  rw [show 1061 + (n - 1061) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1077 < OEIS_A154263_H1.wC_67.length := by
                  change n - 1077 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1077 _ OEIS_A154263_H1.checkC_67 (n - 1077) hlen
                rw [show 1077 + (n - 1077) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_68_70 : n ≤ 1124
              · by_cases h_68_69 : n ≤ 1108
                · have hlen : n - 1093 < OEIS_A154263_H1.wC_68.length := by
                    change n - 1093 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1093 _ OEIS_A154263_H1.checkC_68 (n - 1093) hlen
                  rw [show 1093 + (n - 1093) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1109 < OEIS_A154263_H1.wC_69.length := by
                    change n - 1109 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1109 _ OEIS_A154263_H1.checkC_69 (n - 1109) hlen
                  rw [show 1109 + (n - 1109) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1125 < OEIS_A154263_H1.wC_70.length := by
                  change n - 1125 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1125 _ OEIS_A154263_H1.checkC_70 (n - 1125) hlen
                rw [show 1125 + (n - 1125) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
      · by_cases h_71_93 : n ≤ 1332
        · by_cases h_71_82 : n ≤ 1236
          · by_cases h_71_76 : n ≤ 1188
            · by_cases h_71_73 : n ≤ 1172
              · by_cases h_71_72 : n ≤ 1156
                · have hlen : n - 1141 < OEIS_A154263_H1.wC_71.length := by
                    change n - 1141 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1141 _ OEIS_A154263_H1.checkC_71 (n - 1141) hlen
                  rw [show 1141 + (n - 1141) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1157 < OEIS_A154263_H1.wC_72.length := by
                    change n - 1157 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1157 _ OEIS_A154263_H1.checkC_72 (n - 1157) hlen
                  rw [show 1157 + (n - 1157) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1173 < OEIS_A154263_H1.wC_73.length := by
                  change n - 1173 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1173 _ OEIS_A154263_H1.checkC_73 (n - 1173) hlen
                rw [show 1173 + (n - 1173) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_74_76 : n ≤ 1220
              · by_cases h_74_75 : n ≤ 1204
                · have hlen : n - 1189 < OEIS_A154263_H1.wC_74.length := by
                    change n - 1189 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1189 _ OEIS_A154263_H1.checkC_74 (n - 1189) hlen
                  rw [show 1189 + (n - 1189) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1205 < OEIS_A154263_H1.wC_75.length := by
                    change n - 1205 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1205 _ OEIS_A154263_H1.checkC_75 (n - 1205) hlen
                  rw [show 1205 + (n - 1205) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1221 < OEIS_A154263_H1.wC_76.length := by
                  change n - 1221 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1221 _ OEIS_A154263_H1.checkC_76 (n - 1221) hlen
                rw [show 1221 + (n - 1221) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_77_82 : n ≤ 1284
            · by_cases h_77_79 : n ≤ 1268
              · by_cases h_77_78 : n ≤ 1252
                · have hlen : n - 1237 < OEIS_A154263_H1.wC_77.length := by
                    change n - 1237 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1237 _ OEIS_A154263_H1.checkC_77 (n - 1237) hlen
                  rw [show 1237 + (n - 1237) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1253 < OEIS_A154263_H1.wC_78.length := by
                    change n - 1253 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1253 _ OEIS_A154263_H1.checkC_78 (n - 1253) hlen
                  rw [show 1253 + (n - 1253) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1269 < OEIS_A154263_H1.wC_79.length := by
                  change n - 1269 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1269 _ OEIS_A154263_H1.checkC_79 (n - 1269) hlen
                rw [show 1269 + (n - 1269) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_80_82 : n ≤ 1316
              · by_cases h_80_81 : n ≤ 1300
                · have hlen : n - 1285 < OEIS_A154263_H1.wC_80.length := by
                    change n - 1285 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1285 _ OEIS_A154263_H1.checkC_80 (n - 1285) hlen
                  rw [show 1285 + (n - 1285) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1301 < OEIS_A154263_H1.wC_81.length := by
                    change n - 1301 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1301 _ OEIS_A154263_H1.checkC_81 (n - 1301) hlen
                  rw [show 1301 + (n - 1301) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1317 < OEIS_A154263_H1.wC_82.length := by
                  change n - 1317 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1317 _ OEIS_A154263_H1.checkC_82 (n - 1317) hlen
                rw [show 1317 + (n - 1317) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_83_93 : n ≤ 1428
          · by_cases h_83_88 : n ≤ 1380
            · by_cases h_83_85 : n ≤ 1364
              · by_cases h_83_84 : n ≤ 1348
                · have hlen : n - 1333 < OEIS_A154263_H1.wC_83.length := by
                    change n - 1333 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1333 _ OEIS_A154263_H1.checkC_83 (n - 1333) hlen
                  rw [show 1333 + (n - 1333) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1349 < OEIS_A154263_H1.wC_84.length := by
                    change n - 1349 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1349 _ OEIS_A154263_H1.checkC_84 (n - 1349) hlen
                  rw [show 1349 + (n - 1349) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1365 < OEIS_A154263_H1.wC_85.length := by
                  change n - 1365 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1365 _ OEIS_A154263_H1.checkC_85 (n - 1365) hlen
                rw [show 1365 + (n - 1365) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_86_88 : n ≤ 1412
              · by_cases h_86_87 : n ≤ 1396
                · have hlen : n - 1381 < OEIS_A154263_H1.wC_86.length := by
                    change n - 1381 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1381 _ OEIS_A154263_H1.checkC_86 (n - 1381) hlen
                  rw [show 1381 + (n - 1381) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1397 < OEIS_A154263_H1.wC_87.length := by
                    change n - 1397 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1397 _ OEIS_A154263_H1.checkC_87 (n - 1397) hlen
                  rw [show 1397 + (n - 1397) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1413 < OEIS_A154263_H1.wC_88.length := by
                  change n - 1413 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1413 _ OEIS_A154263_H1.checkC_88 (n - 1413) hlen
                rw [show 1413 + (n - 1413) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_89_93 : n ≤ 1476
            · by_cases h_89_91 : n ≤ 1460
              · by_cases h_89_90 : n ≤ 1444
                · have hlen : n - 1429 < OEIS_A154263_H1.wC_89.length := by
                    change n - 1429 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1429 _ OEIS_A154263_H1.checkC_89 (n - 1429) hlen
                  rw [show 1429 + (n - 1429) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1445 < OEIS_A154263_H1.wC_90.length := by
                    change n - 1445 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1445 _ OEIS_A154263_H1.checkC_90 (n - 1445) hlen
                  rw [show 1445 + (n - 1445) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1461 < OEIS_A154263_H1.wC_91.length := by
                  change n - 1461 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1461 _ OEIS_A154263_H1.checkC_91 (n - 1461) hlen
                rw [show 1461 + (n - 1461) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_92_93 : n ≤ 1492
              · have hlen : n - 1477 < OEIS_A154263_H1.wC_92.length := by
                  change n - 1477 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1477 _ OEIS_A154263_H1.checkC_92 (n - 1477) hlen
                rw [show 1477 + (n - 1477) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1493 < OEIS_A154263_H1.wC_93.length := by
                  change n - 1493 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1493 _ OEIS_A154263_H1.checkC_93 (n - 1493) hlen
                rw [show 1493 + (n - 1493) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
  · by_cases h_94_187 : n ≤ 2260
    · by_cases h_94_140 : n ≤ 1892
      · by_cases h_94_117 : n ≤ 1700
        · by_cases h_94_105 : n ≤ 1604
          · by_cases h_94_99 : n ≤ 1556
            · by_cases h_94_96 : n ≤ 1540
              · by_cases h_94_95 : n ≤ 1524
                · have hlen : n - 1509 < OEIS_A154263_H1.wC_94.length := by
                    change n - 1509 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1509 _ OEIS_A154263_H1.checkC_94 (n - 1509) hlen
                  rw [show 1509 + (n - 1509) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1525 < OEIS_A154263_H1.wC_95.length := by
                    change n - 1525 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1525 _ OEIS_A154263_H1.checkC_95 (n - 1525) hlen
                  rw [show 1525 + (n - 1525) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1541 < OEIS_A154263_H1.wC_96.length := by
                  change n - 1541 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1541 _ OEIS_A154263_H1.checkC_96 (n - 1541) hlen
                rw [show 1541 + (n - 1541) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_97_99 : n ≤ 1588
              · by_cases h_97_98 : n ≤ 1572
                · have hlen : n - 1557 < OEIS_A154263_H1.wC_97.length := by
                    change n - 1557 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1557 _ OEIS_A154263_H1.checkC_97 (n - 1557) hlen
                  rw [show 1557 + (n - 1557) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1573 < OEIS_A154263_H1.wC_98.length := by
                    change n - 1573 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1573 _ OEIS_A154263_H1.checkC_98 (n - 1573) hlen
                  rw [show 1573 + (n - 1573) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1589 < OEIS_A154263_H1.wC_99.length := by
                  change n - 1589 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1589 _ OEIS_A154263_H1.checkC_99 (n - 1589) hlen
                rw [show 1589 + (n - 1589) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_100_105 : n ≤ 1652
            · by_cases h_100_102 : n ≤ 1636
              · by_cases h_100_101 : n ≤ 1620
                · have hlen : n - 1605 < OEIS_A154263_H1.wC_100.length := by
                    change n - 1605 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1605 _ OEIS_A154263_H1.checkC_100 (n - 1605) hlen
                  rw [show 1605 + (n - 1605) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1621 < OEIS_A154263_H1.wC_101.length := by
                    change n - 1621 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1621 _ OEIS_A154263_H1.checkC_101 (n - 1621) hlen
                  rw [show 1621 + (n - 1621) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1637 < OEIS_A154263_H1.wC_102.length := by
                  change n - 1637 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1637 _ OEIS_A154263_H1.checkC_102 (n - 1637) hlen
                rw [show 1637 + (n - 1637) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_103_105 : n ≤ 1684
              · by_cases h_103_104 : n ≤ 1668
                · have hlen : n - 1653 < OEIS_A154263_H1.wC_103.length := by
                    change n - 1653 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1653 _ OEIS_A154263_H1.checkC_103 (n - 1653) hlen
                  rw [show 1653 + (n - 1653) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1669 < OEIS_A154263_H1.wC_104.length := by
                    change n - 1669 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1669 _ OEIS_A154263_H1.checkC_104 (n - 1669) hlen
                  rw [show 1669 + (n - 1669) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1685 < OEIS_A154263_H1.wC_105.length := by
                  change n - 1685 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1685 _ OEIS_A154263_H1.checkC_105 (n - 1685) hlen
                rw [show 1685 + (n - 1685) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_106_117 : n ≤ 1796
          · by_cases h_106_111 : n ≤ 1748
            · by_cases h_106_108 : n ≤ 1732
              · by_cases h_106_107 : n ≤ 1716
                · have hlen : n - 1701 < OEIS_A154263_H1.wC_106.length := by
                    change n - 1701 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1701 _ OEIS_A154263_H1.checkC_106 (n - 1701) hlen
                  rw [show 1701 + (n - 1701) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1717 < OEIS_A154263_H1.wC_107.length := by
                    change n - 1717 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1717 _ OEIS_A154263_H1.checkC_107 (n - 1717) hlen
                  rw [show 1717 + (n - 1717) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1733 < OEIS_A154263_H1.wC_108.length := by
                  change n - 1733 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1733 _ OEIS_A154263_H1.checkC_108 (n - 1733) hlen
                rw [show 1733 + (n - 1733) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_109_111 : n ≤ 1780
              · by_cases h_109_110 : n ≤ 1764
                · have hlen : n - 1749 < OEIS_A154263_H1.wC_109.length := by
                    change n - 1749 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1749 _ OEIS_A154263_H1.checkC_109 (n - 1749) hlen
                  rw [show 1749 + (n - 1749) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1765 < OEIS_A154263_H1.wC_110.length := by
                    change n - 1765 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1765 _ OEIS_A154263_H1.checkC_110 (n - 1765) hlen
                  rw [show 1765 + (n - 1765) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1781 < OEIS_A154263_H1.wC_111.length := by
                  change n - 1781 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1781 _ OEIS_A154263_H1.checkC_111 (n - 1781) hlen
                rw [show 1781 + (n - 1781) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_112_117 : n ≤ 1844
            · by_cases h_112_114 : n ≤ 1828
              · by_cases h_112_113 : n ≤ 1812
                · have hlen : n - 1797 < OEIS_A154263_H1.wC_112.length := by
                    change n - 1797 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1797 _ OEIS_A154263_H1.checkC_112 (n - 1797) hlen
                  rw [show 1797 + (n - 1797) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1813 < OEIS_A154263_H1.wC_113.length := by
                    change n - 1813 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1813 _ OEIS_A154263_H1.checkC_113 (n - 1813) hlen
                  rw [show 1813 + (n - 1813) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1829 < OEIS_A154263_H1.wC_114.length := by
                  change n - 1829 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1829 _ OEIS_A154263_H1.checkC_114 (n - 1829) hlen
                rw [show 1829 + (n - 1829) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_115_117 : n ≤ 1876
              · by_cases h_115_116 : n ≤ 1860
                · have hlen : n - 1845 < OEIS_A154263_H1.wC_115.length := by
                    change n - 1845 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1845 _ OEIS_A154263_H1.checkC_115 (n - 1845) hlen
                  rw [show 1845 + (n - 1845) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1861 < OEIS_A154263_H1.wC_116.length := by
                    change n - 1861 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1861 _ OEIS_A154263_H1.checkC_116 (n - 1861) hlen
                  rw [show 1861 + (n - 1861) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1877 < OEIS_A154263_H1.wC_117.length := by
                  change n - 1877 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1877 _ OEIS_A154263_H1.checkC_117 (n - 1877) hlen
                rw [show 1877 + (n - 1877) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
      · by_cases h_118_140 : n ≤ 2084
        · by_cases h_118_129 : n ≤ 1988
          · by_cases h_118_123 : n ≤ 1940
            · by_cases h_118_120 : n ≤ 1924
              · by_cases h_118_119 : n ≤ 1908
                · have hlen : n - 1893 < OEIS_A154263_H1.wC_118.length := by
                    change n - 1893 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1893 _ OEIS_A154263_H1.checkC_118 (n - 1893) hlen
                  rw [show 1893 + (n - 1893) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1909 < OEIS_A154263_H1.wC_119.length := by
                    change n - 1909 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1909 _ OEIS_A154263_H1.checkC_119 (n - 1909) hlen
                  rw [show 1909 + (n - 1909) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1925 < OEIS_A154263_H1.wC_120.length := by
                  change n - 1925 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1925 _ OEIS_A154263_H1.checkC_120 (n - 1925) hlen
                rw [show 1925 + (n - 1925) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_121_123 : n ≤ 1972
              · by_cases h_121_122 : n ≤ 1956
                · have hlen : n - 1941 < OEIS_A154263_H1.wC_121.length := by
                    change n - 1941 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1941 _ OEIS_A154263_H1.checkC_121 (n - 1941) hlen
                  rw [show 1941 + (n - 1941) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 1957 < OEIS_A154263_H1.wC_122.length := by
                    change n - 1957 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1957 _ OEIS_A154263_H1.checkC_122 (n - 1957) hlen
                  rw [show 1957 + (n - 1957) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 1973 < OEIS_A154263_H1.wC_123.length := by
                  change n - 1973 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 1973 _ OEIS_A154263_H1.checkC_123 (n - 1973) hlen
                rw [show 1973 + (n - 1973) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_124_129 : n ≤ 2036
            · by_cases h_124_126 : n ≤ 2020
              · by_cases h_124_125 : n ≤ 2004
                · have hlen : n - 1989 < OEIS_A154263_H1.wC_124.length := by
                    change n - 1989 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 1989 _ OEIS_A154263_H1.checkC_124 (n - 1989) hlen
                  rw [show 1989 + (n - 1989) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2005 < OEIS_A154263_H1.wC_125.length := by
                    change n - 2005 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2005 _ OEIS_A154263_H1.checkC_125 (n - 2005) hlen
                  rw [show 2005 + (n - 2005) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2021 < OEIS_A154263_H1.wC_126.length := by
                  change n - 2021 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2021 _ OEIS_A154263_H1.checkC_126 (n - 2021) hlen
                rw [show 2021 + (n - 2021) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_127_129 : n ≤ 2068
              · by_cases h_127_128 : n ≤ 2052
                · have hlen : n - 2037 < OEIS_A154263_H1.wC_127.length := by
                    change n - 2037 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2037 _ OEIS_A154263_H1.checkC_127 (n - 2037) hlen
                  rw [show 2037 + (n - 2037) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2053 < OEIS_A154263_H1.wC_128.length := by
                    change n - 2053 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2053 _ OEIS_A154263_H1.checkC_128 (n - 2053) hlen
                  rw [show 2053 + (n - 2053) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2069 < OEIS_A154263_H1.wC_129.length := by
                  change n - 2069 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2069 _ OEIS_A154263_H1.checkC_129 (n - 2069) hlen
                rw [show 2069 + (n - 2069) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_130_140 : n ≤ 2180
          · by_cases h_130_135 : n ≤ 2132
            · by_cases h_130_132 : n ≤ 2116
              · by_cases h_130_131 : n ≤ 2100
                · have hlen : n - 2085 < OEIS_A154263_H1.wC_130.length := by
                    change n - 2085 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2085 _ OEIS_A154263_H1.checkC_130 (n - 2085) hlen
                  rw [show 2085 + (n - 2085) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2101 < OEIS_A154263_H1.wC_131.length := by
                    change n - 2101 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2101 _ OEIS_A154263_H1.checkC_131 (n - 2101) hlen
                  rw [show 2101 + (n - 2101) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2117 < OEIS_A154263_H1.wC_132.length := by
                  change n - 2117 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2117 _ OEIS_A154263_H1.checkC_132 (n - 2117) hlen
                rw [show 2117 + (n - 2117) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_133_135 : n ≤ 2164
              · by_cases h_133_134 : n ≤ 2148
                · have hlen : n - 2133 < OEIS_A154263_H1.wC_133.length := by
                    change n - 2133 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2133 _ OEIS_A154263_H1.checkC_133 (n - 2133) hlen
                  rw [show 2133 + (n - 2133) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2149 < OEIS_A154263_H1.wC_134.length := by
                    change n - 2149 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2149 _ OEIS_A154263_H1.checkC_134 (n - 2149) hlen
                  rw [show 2149 + (n - 2149) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2165 < OEIS_A154263_H1.wC_135.length := by
                  change n - 2165 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2165 _ OEIS_A154263_H1.checkC_135 (n - 2165) hlen
                rw [show 2165 + (n - 2165) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_136_140 : n ≤ 2228
            · by_cases h_136_138 : n ≤ 2212
              · by_cases h_136_137 : n ≤ 2196
                · have hlen : n - 2181 < OEIS_A154263_H1.wC_136.length := by
                    change n - 2181 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2181 _ OEIS_A154263_H1.checkC_136 (n - 2181) hlen
                  rw [show 2181 + (n - 2181) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2197 < OEIS_A154263_H1.wC_137.length := by
                    change n - 2197 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2197 _ OEIS_A154263_H1.checkC_137 (n - 2197) hlen
                  rw [show 2197 + (n - 2197) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2213 < OEIS_A154263_H1.wC_138.length := by
                  change n - 2213 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2213 _ OEIS_A154263_H1.checkC_138 (n - 2213) hlen
                rw [show 2213 + (n - 2213) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_139_140 : n ≤ 2244
              · have hlen : n - 2229 < OEIS_A154263_H1.wC_139.length := by
                  change n - 2229 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2229 _ OEIS_A154263_H1.checkC_139 (n - 2229) hlen
                rw [show 2229 + (n - 2229) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2245 < OEIS_A154263_H1.wC_140.length := by
                  change n - 2245 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2245 _ OEIS_A154263_H1.checkC_140 (n - 2245) hlen
                rw [show 2245 + (n - 2245) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
    · by_cases h_141_187 : n ≤ 2644
      · by_cases h_141_164 : n ≤ 2452
        · by_cases h_141_152 : n ≤ 2356
          · by_cases h_141_146 : n ≤ 2308
            · by_cases h_141_143 : n ≤ 2292
              · by_cases h_141_142 : n ≤ 2276
                · have hlen : n - 2261 < OEIS_A154263_H1.wC_141.length := by
                    change n - 2261 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2261 _ OEIS_A154263_H1.checkC_141 (n - 2261) hlen
                  rw [show 2261 + (n - 2261) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2277 < OEIS_A154263_H1.wC_142.length := by
                    change n - 2277 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2277 _ OEIS_A154263_H1.checkC_142 (n - 2277) hlen
                  rw [show 2277 + (n - 2277) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2293 < OEIS_A154263_H1.wC_143.length := by
                  change n - 2293 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2293 _ OEIS_A154263_H1.checkC_143 (n - 2293) hlen
                rw [show 2293 + (n - 2293) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_144_146 : n ≤ 2340
              · by_cases h_144_145 : n ≤ 2324
                · have hlen : n - 2309 < OEIS_A154263_H1.wC_144.length := by
                    change n - 2309 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2309 _ OEIS_A154263_H1.checkC_144 (n - 2309) hlen
                  rw [show 2309 + (n - 2309) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2325 < OEIS_A154263_H1.wC_145.length := by
                    change n - 2325 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2325 _ OEIS_A154263_H1.checkC_145 (n - 2325) hlen
                  rw [show 2325 + (n - 2325) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2341 < OEIS_A154263_H1.wC_146.length := by
                  change n - 2341 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2341 _ OEIS_A154263_H1.checkC_146 (n - 2341) hlen
                rw [show 2341 + (n - 2341) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_147_152 : n ≤ 2404
            · by_cases h_147_149 : n ≤ 2388
              · by_cases h_147_148 : n ≤ 2372
                · have hlen : n - 2357 < OEIS_A154263_H1.wC_147.length := by
                    change n - 2357 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2357 _ OEIS_A154263_H1.checkC_147 (n - 2357) hlen
                  rw [show 2357 + (n - 2357) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2373 < OEIS_A154263_H1.wC_148.length := by
                    change n - 2373 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2373 _ OEIS_A154263_H1.checkC_148 (n - 2373) hlen
                  rw [show 2373 + (n - 2373) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2389 < OEIS_A154263_H1.wC_149.length := by
                  change n - 2389 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2389 _ OEIS_A154263_H1.checkC_149 (n - 2389) hlen
                rw [show 2389 + (n - 2389) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_150_152 : n ≤ 2436
              · by_cases h_150_151 : n ≤ 2420
                · have hlen : n - 2405 < OEIS_A154263_H1.wC_150.length := by
                    change n - 2405 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2405 _ OEIS_A154263_H1.checkC_150 (n - 2405) hlen
                  rw [show 2405 + (n - 2405) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2421 < OEIS_A154263_H1.wC_151.length := by
                    change n - 2421 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2421 _ OEIS_A154263_H1.checkC_151 (n - 2421) hlen
                  rw [show 2421 + (n - 2421) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2437 < OEIS_A154263_H1.wC_152.length := by
                  change n - 2437 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2437 _ OEIS_A154263_H1.checkC_152 (n - 2437) hlen
                rw [show 2437 + (n - 2437) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_153_164 : n ≤ 2548
          · by_cases h_153_158 : n ≤ 2500
            · by_cases h_153_155 : n ≤ 2484
              · by_cases h_153_154 : n ≤ 2468
                · have hlen : n - 2453 < OEIS_A154263_H1.wC_153.length := by
                    change n - 2453 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2453 _ OEIS_A154263_H1.checkC_153 (n - 2453) hlen
                  rw [show 2453 + (n - 2453) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2469 < OEIS_A154263_H1.wC_154.length := by
                    change n - 2469 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2469 _ OEIS_A154263_H1.checkC_154 (n - 2469) hlen
                  rw [show 2469 + (n - 2469) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2485 < OEIS_A154263_H1.wC_155.length := by
                  change n - 2485 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2485 _ OEIS_A154263_H1.checkC_155 (n - 2485) hlen
                rw [show 2485 + (n - 2485) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_156_158 : n ≤ 2532
              · by_cases h_156_157 : n ≤ 2516
                · have hlen : n - 2501 < OEIS_A154263_H1.wC_156.length := by
                    change n - 2501 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2501 _ OEIS_A154263_H1.checkC_156 (n - 2501) hlen
                  rw [show 2501 + (n - 2501) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2517 < OEIS_A154263_H1.wC_157.length := by
                    change n - 2517 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2517 _ OEIS_A154263_H1.checkC_157 (n - 2517) hlen
                  rw [show 2517 + (n - 2517) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2533 < OEIS_A154263_H1.wC_158.length := by
                  change n - 2533 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2533 _ OEIS_A154263_H1.checkC_158 (n - 2533) hlen
                rw [show 2533 + (n - 2533) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_159_164 : n ≤ 2596
            · by_cases h_159_161 : n ≤ 2580
              · by_cases h_159_160 : n ≤ 2564
                · have hlen : n - 2549 < OEIS_A154263_H1.wC_159.length := by
                    change n - 2549 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2549 _ OEIS_A154263_H1.checkC_159 (n - 2549) hlen
                  rw [show 2549 + (n - 2549) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2565 < OEIS_A154263_H1.wC_160.length := by
                    change n - 2565 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2565 _ OEIS_A154263_H1.checkC_160 (n - 2565) hlen
                  rw [show 2565 + (n - 2565) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2581 < OEIS_A154263_H1.wC_161.length := by
                  change n - 2581 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2581 _ OEIS_A154263_H1.checkC_161 (n - 2581) hlen
                rw [show 2581 + (n - 2581) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_162_164 : n ≤ 2628
              · by_cases h_162_163 : n ≤ 2612
                · have hlen : n - 2597 < OEIS_A154263_H1.wC_162.length := by
                    change n - 2597 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2597 _ OEIS_A154263_H1.checkC_162 (n - 2597) hlen
                  rw [show 2597 + (n - 2597) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2613 < OEIS_A154263_H1.wC_163.length := by
                    change n - 2613 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2613 _ OEIS_A154263_H1.checkC_163 (n - 2613) hlen
                  rw [show 2613 + (n - 2613) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2629 < OEIS_A154263_H1.wC_164.length := by
                  change n - 2629 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2629 _ OEIS_A154263_H1.checkC_164 (n - 2629) hlen
                rw [show 2629 + (n - 2629) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
      · by_cases h_165_187 : n ≤ 2836
        · by_cases h_165_176 : n ≤ 2740
          · by_cases h_165_170 : n ≤ 2692
            · by_cases h_165_167 : n ≤ 2676
              · by_cases h_165_166 : n ≤ 2660
                · have hlen : n - 2645 < OEIS_A154263_H1.wC_165.length := by
                    change n - 2645 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2645 _ OEIS_A154263_H1.checkC_165 (n - 2645) hlen
                  rw [show 2645 + (n - 2645) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2661 < OEIS_A154263_H1.wC_166.length := by
                    change n - 2661 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2661 _ OEIS_A154263_H1.checkC_166 (n - 2661) hlen
                  rw [show 2661 + (n - 2661) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2677 < OEIS_A154263_H1.wC_167.length := by
                  change n - 2677 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2677 _ OEIS_A154263_H1.checkC_167 (n - 2677) hlen
                rw [show 2677 + (n - 2677) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_168_170 : n ≤ 2724
              · by_cases h_168_169 : n ≤ 2708
                · have hlen : n - 2693 < OEIS_A154263_H1.wC_168.length := by
                    change n - 2693 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2693 _ OEIS_A154263_H1.checkC_168 (n - 2693) hlen
                  rw [show 2693 + (n - 2693) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2709 < OEIS_A154263_H1.wC_169.length := by
                    change n - 2709 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2709 _ OEIS_A154263_H1.checkC_169 (n - 2709) hlen
                  rw [show 2709 + (n - 2709) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2725 < OEIS_A154263_H1.wC_170.length := by
                  change n - 2725 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2725 _ OEIS_A154263_H1.checkC_170 (n - 2725) hlen
                rw [show 2725 + (n - 2725) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_171_176 : n ≤ 2788
            · by_cases h_171_173 : n ≤ 2772
              · by_cases h_171_172 : n ≤ 2756
                · have hlen : n - 2741 < OEIS_A154263_H1.wC_171.length := by
                    change n - 2741 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2741 _ OEIS_A154263_H1.checkC_171 (n - 2741) hlen
                  rw [show 2741 + (n - 2741) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2757 < OEIS_A154263_H1.wC_172.length := by
                    change n - 2757 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2757 _ OEIS_A154263_H1.checkC_172 (n - 2757) hlen
                  rw [show 2757 + (n - 2757) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2773 < OEIS_A154263_H1.wC_173.length := by
                  change n - 2773 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2773 _ OEIS_A154263_H1.checkC_173 (n - 2773) hlen
                rw [show 2773 + (n - 2773) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_174_176 : n ≤ 2820
              · by_cases h_174_175 : n ≤ 2804
                · have hlen : n - 2789 < OEIS_A154263_H1.wC_174.length := by
                    change n - 2789 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2789 _ OEIS_A154263_H1.checkC_174 (n - 2789) hlen
                  rw [show 2789 + (n - 2789) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2805 < OEIS_A154263_H1.wC_175.length := by
                    change n - 2805 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2805 _ OEIS_A154263_H1.checkC_175 (n - 2805) hlen
                  rw [show 2805 + (n - 2805) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2821 < OEIS_A154263_H1.wC_176.length := by
                  change n - 2821 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2821 _ OEIS_A154263_H1.checkC_176 (n - 2821) hlen
                rw [show 2821 + (n - 2821) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
        · by_cases h_177_187 : n ≤ 2932
          · by_cases h_177_182 : n ≤ 2884
            · by_cases h_177_179 : n ≤ 2868
              · by_cases h_177_178 : n ≤ 2852
                · have hlen : n - 2837 < OEIS_A154263_H1.wC_177.length := by
                    change n - 2837 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2837 _ OEIS_A154263_H1.checkC_177 (n - 2837) hlen
                  rw [show 2837 + (n - 2837) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2853 < OEIS_A154263_H1.wC_178.length := by
                    change n - 2853 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2853 _ OEIS_A154263_H1.checkC_178 (n - 2853) hlen
                  rw [show 2853 + (n - 2853) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2869 < OEIS_A154263_H1.wC_179.length := by
                  change n - 2869 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2869 _ OEIS_A154263_H1.checkC_179 (n - 2869) hlen
                rw [show 2869 + (n - 2869) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_180_182 : n ≤ 2916
              · by_cases h_180_181 : n ≤ 2900
                · have hlen : n - 2885 < OEIS_A154263_H1.wC_180.length := by
                    change n - 2885 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2885 _ OEIS_A154263_H1.checkC_180 (n - 2885) hlen
                  rw [show 2885 + (n - 2885) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2901 < OEIS_A154263_H1.wC_181.length := by
                    change n - 2901 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2901 _ OEIS_A154263_H1.checkC_181 (n - 2901) hlen
                  rw [show 2901 + (n - 2901) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2917 < OEIS_A154263_H1.wC_182.length := by
                  change n - 2917 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2917 _ OEIS_A154263_H1.checkC_182 (n - 2917) hlen
                rw [show 2917 + (n - 2917) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
          · by_cases h_183_187 : n ≤ 2980
            · by_cases h_183_185 : n ≤ 2964
              · by_cases h_183_184 : n ≤ 2948
                · have hlen : n - 2933 < OEIS_A154263_H1.wC_183.length := by
                    change n - 2933 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2933 _ OEIS_A154263_H1.checkC_183 (n - 2933) hlen
                  rw [show 2933 + (n - 2933) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
                · have hlen : n - 2949 < OEIS_A154263_H1.wC_184.length := by
                    change n - 2949 < 16; omega
                  have hchk := OEIS_A154263_H1.checkBlk_sound 2949 _ OEIS_A154263_H1.checkC_184 (n - 2949) hlen
                  rw [show 2949 + (n - 2949) = n by omega] at hchk
                  exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2965 < OEIS_A154263_H1.wC_185.length := by
                  change n - 2965 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2965 _ OEIS_A154263_H1.checkC_185 (n - 2965) hlen
                rw [show 2965 + (n - 2965) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
            · by_cases h_186_187 : n ≤ 2996
              · have hlen : n - 2981 < OEIS_A154263_H1.wC_186.length := by
                  change n - 2981 < 16; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2981 _ OEIS_A154263_H1.checkC_186 (n - 2981) hlen
                rw [show 2981 + (n - 2981) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
              · have hlen : n - 2997 < OEIS_A154263_H1.wC_187.length := by
                  change n - 2997 < 4; omega
                have hchk := OEIS_A154263_H1.checkBlk_sound 2997 _ OEIS_A154263_H1.checkC_187 (n - 2997) hlen
                rw [show 2997 + (n - 2997) = n by omega] at hchk
                exact OEIS_A154263_H1.checkWit_sound hchk
