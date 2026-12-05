import OMAReductions.R_oeis_a236573_R2
import Mathlib

/-! Finite certificate, independently generated.
Reduction from main: @perturbedmuffin. Apache-2.0.
-/

namespace Proof236573
open OMA.S_oeis_a236573

private def wheel : ℕ :=
  (
    0x1a69d9b1d011c6019231d097e5847a55fe46b69a4 * 2 ^ 1024 +
    0x514d34d5b8720ba3766a6f911e1f91add85b1c7b0ab103f1ef158b834aae0ba4 * 2 ^ 768 +
    0x90ec57daa36c358f9c23854b00e235bd7d9112aeac19488416b819850e8de554 * 2 ^ 512 +
    0xd34324df05479c8b77fccf0d0a6f922638c9f758c207f14e2be06e59c38aef04 * 2 ^ 256 +
    0x4bf450e8c7160b8d6ba05139431fe707511beff2bd9c74f30cb14d154031777d
  ) * 2 ^ 215

set_option maxRecDepth 10000 in
private theorem wheel_eq : wheel = Nat.factorial 220 := by decide

private abbrev fp (n : ℕ) : Prop :=
  2 ≤ n ∧ n.Coprime (if n ≤ 220 then (n - 1).factorial else wheel)

private theorem fp_iff (n : ℕ) (hn : n ≤ 48400) : fp n ↔ n.Prime := by
  have he : (if n ≤ 220 then (n - 1).factorial else wheel) =
      (min 220 (n - 1)).factorial := by
    by_cases h : n ≤ 220
    · rw [if_pos h, min_eq_right (by omega : n - 1 ≤ 220)]
    · rw [if_neg h, wheel_eq, min_eq_left (by omega : 220 ≤ n - 1)]
  unfold fp
  rw [he]
  constructor
  · rintro ⟨h2, hc⟩
    by_contra hnp
    have hl := (Nat.not_prime_iff_minFac_lt h2).mp hnp
    have hs : n.minFac * n.minFac ≤ n := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hb : n.minFac ≤ 220 := by
      by_contra! h
      have h' : 221 ≤ n.minFac := by omega
      have hm := Nat.mul_le_mul h' h'
      omega
    have hmin := le_min hb (show n.minFac ≤ n - 1 by omega)
    have hc' := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    omega
  · intro hp
    have h2 := hp.two_le
    exact ⟨h2, hp.coprime_factorial_of_lt
      (lt_of_le_of_lt (min_le_right _ _) (by omega : n - 1 < n))⟩

private theorem count_eq (r : ℕ) (hr : r ≤ 48400) :
    Nat.count Nat.Prime r = Nat.count fp r := by
  simp only [Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (fp_iff x (by omega)).mpr hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (fp_iff x (by omega)).mp hp⟩

private abbrev entryOK (lo c : ℕ) (x : ℕ × ℕ) : Prop :=
  lo ≤ x.2 ∧ x.1 ≤ 48400 ∧ x.2 + 2 ≤ 48400 ∧
    fp x.1 ∧ fp (x.2 + 2) ∧ fp x.2 ∧
    c + Nat.count (fun t => fp (lo + t)) (x.2 - lo) = x.1 + 1

private def rankOK (lo c : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: xs => entryOK lo c x ∧ rankOK x.2 (x.1 + 1) xs

private theorem rankStep {lo c : ℕ} {x : ℕ × ℕ} {xs : List (ℕ × ℕ)}
    (h : entryOK lo c x) (ht : rankOK x.2 (x.1 + 1) xs) :
    rankOK lo c (x :: xs) := ⟨h, ht⟩

private theorem rankSound (xs : List (ℕ × ℕ)) (lo c : ℕ)
    (hc : Nat.count fp lo = c) (h : rankOK lo c xs) :
    ∀ y ∈ xs, y.1.Prime ∧ (Nat.nth Nat.Prime (y.1 + 1) + 2).Prime := by
  induction xs generalizing lo c with
  | nil => simp
  | cons x xs ih =>
    change entryOK lo c x ∧ rankOK x.2 (x.1 + 1) xs at h
    rcases h with ⟨⟨hlo, hb, hr, hpp, hpr, hprime, hcnt⟩, ht⟩
    have he : lo + (x.2 - lo) = x.2 := by omega
    have hc' : Nat.count fp x.2 = x.1 + 1 := by
      calc
        Nat.count fp x.2 = Nat.count fp (lo + (x.2 - lo)) :=
          congrArg (Nat.count fp) he.symm
        _ = c + Nat.count (fun t => fp (lo + t)) (x.2 - lo) := by
          rw [Nat.count_add, hc]
        _ = x.1 + 1 := hcnt
    intro y hy
    rcases List.mem_cons.mp hy with heq | hy
    · subst y
      have hcp := (count_eq x.2 (by omega)).trans hc'
      have hh := Nat.nth_count (p := Nat.Prime) ((fp_iff x.2 (by omega)).mp hprime)
      rw [hcp] at hh
      refine ⟨(fp_iff x.1 hb).mp hpp, ?_⟩
      rw [hh]
      exact (fp_iff (x.2 + 2) hr).mp hpr
    · exact ih x.2 (x.1 + 1) hc' ht y hy

private def pairs : List (ℕ × ℕ) := [
  (199, 1229), (223, 1427), (263, 1697), (313, 2087), (461, 3299), (467, 3329), (499, 3581),
  (577, 4229), (641, 4787), (727, 5519), (797, 6131), (911, 7127), (919, 7211), (929, 7307),
  (1163, 9419), (1187, 9629), (1277, 10457), (1303, 10709), (1429, 11939), (1433, 11969), (1447, 12107),
  (1613, 13679), (1619, 13709), (1621, 13721), (1637, 13877), (1783, 15287), (1789, 15329), (1823, 15647),
  (1831, 15731), (1867, 16067), (1879, 16187), (1997, 17387), (2029, 17681), (2039, 17789), (2089, 18251),
  (2309, 20477), (2341, 20807), (2357, 20981), (2381, 21191), (2423, 21599), (2447, 21839), (2467, 22037),
  (2521, 22571), (2539, 22739), (2689, 24179), (2789, 25307), (2857, 25997), (2971, 27107), (3089, 28409),
  (3163, 29129), (3217, 29669), (3271, 30269), (3373, 31319), (3433, 32027), (3491, 32561), (3671, 34367),
  (3733, 35051), (3833, 36107), (3863, 36467), (3947, 37307), (3989, 37691), (4013, 37991), (4139, 39341),
  (4349, 41609), (4397, 42071), (4703, 45341), (4783, 46271), (4831, 46769)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem pairs_checked : rankOK 0 0 pairs := by
  unfold pairs
  repeat'
    first
    | apply rankStep
      · decide
    | exact True.intro

private theorem pairSound (x : ℕ × ℕ) (hx : x ∈ pairs) :
    x.1.Prime ∧ (Nat.nth Nat.Prime (x.1 + 1) + 2).Prime :=
  rankSound pairs 0 0 (by simp) pairs_checked x hx

private def qs : List (ℕ × ℕ) := [
  (5, 3), (7, 4), (11, 6), (13, 8), (19, 17), (23, 14), (37, 27),
  (41, 24), (43, 41), (53, 30), (59, 38), (71, 46), (73, 42), (107, 85),
  (109, 81), (113, 66), (151, 111), (163, 105), (167, 123), (173, 102), (179, 118),
  (191, 141), (199, 135), (239, 158), (257, 160), (269, 178), (277, 170), (281, 184),
  (293, 174), (307, 289), (311, 206), (313, 180), (331, 225), (353, 224), (379, 279),
  (401, 250), (443, 365), (463, 461), (479, 395), (499, 369), (503, 334), (521, 300),
  (523, 357), (541, 324), (569, 376), (599, 398), (607, 453), (613, 366), (617, 380),
  (619, 429), (641, 384), (643, 477), (647, 435), (701, 466), (727, 543), (743, 671),
  (751, 495), (757, 470), (773, 494), (809, 536), (821, 518), (827, 685), (863, 749),
  (929, 552), (937, 540), (941, 626), (953, 602), (967, 723), (991, 675), (997, 570),
  (1009, 588), (1013, 606), (1031, 771), (1033, 612), (1049, 698), (1061, 650), (1063, 783),
  (1087, 813), (1091, 905), (1093, 654), (1117, 630), (1123, 777), (1151, 766), (1153, 672),
  (1187, 985), (1213, 782), (1231, 921), (1237, 714), (1249, 720), (1279, 855), (1297, 756),
  (1301, 750), (1303, 903), (1319, 878), (1321, 820), (1361, 904), (1367, 1135), (1373, 822),
  (1381, 798), (1399, 1047), (1427, 1313), (1471, 975), (1489, 840), (1559, 1167), (1601, 1000),
  (1607, 1203), (1609, 924), (1621, 930), (1697, 1040), (1777, 1062), (1801, 1100), (1913, 1146),
  (1951, 1461), (1993, 1140), (2089, 1242), (2309, 1538), (2377, 1404), (2393, 1434), (2459, 1749)]

private def qmask (q : ℕ) : Bool :=
  let w : ℕ := match q / 256 with
    | 0 => 0x8000000000808008208800800000000228000000028008200a20008828a0
    | 1 => 0x88000080008000080000000002000008000002000008000288002002202002
    | 2 => 0x20808000800000200000000000008a00000a20808000000200000020000a00
    | 3 => 0x22002080000080020022020000000000000000800000000820020000000020
    | 4 => 0x800000020020800020000008000000028000000820000028800000a002000280
    | 5 => 0x20000800000000008000000800020208200000000028000a20000
    | 6 => 0x2000000000000000000020000000000000000002002820000000000800000
    | 7 => 0x200000000008000000002000000000000000000000000000200
    | 8 => 0x20000000000
    | 9 => 0x800000000000000020002000000000000000020
    | _ => 0
  w.testBit (q % 256)

private abbrev qOK (x : ℕ × ℕ) : Prop :=
  x.1 ≤ 48400 ∧ fp x.1 ∧ 0 < x.2 ∧
    x.1 + Nat.count (Nat.Coprime x.2) x.2 = 2 * x.2 + 1

private theorem allCons {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (h : f x = true) (ht : xs.all f = true) : (x :: xs).all f = true := by
  simp [h, ht]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem qs_checked : qs.all (fun x => decide (qOK x)) = true := by
  unfold qs
  repeat'
    first
    | apply allCons
      · decide
    | rfl

private theorem qSound (x : ℕ × ℕ) (hx : x ∈ qs) :
    x.1.Prime ∧ 0 < x.2 ∧ x.1 + Nat.totient x.2 = 2 * x.2 + 1 := by
  have h : qOK x := of_decide_eq_true ((List.all_eq_true.mp qs_checked) x hx)
  rcases h with ⟨hb, hp, hm, he⟩
  refine ⟨(fp_iff x.1 hb).mp hp, hm, ?_⟩
  simpa only [Nat.totient_eq_card_coprime, Nat.count_eq_card_filter_range] using he

private abbrev cover (n : ℕ) : Prop :=
  712 < n → n ≤ 2453 →
    pairs.any (fun x => decide (x.1 < 2 * n ∧
      qmask (2 * n - x.1) = true ∧
      qs.any (fun y => decide (y.1 = 2 * n - x.1 ∧ y.2 < n)) = true)) = true

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem coverBlocks (j : Fin 25) :
    (List.range 100).all (fun i => decide (cover (100 * j.val + i))) = true := by
  fin_cases j <;> decide

private theorem coverSound (n : ℕ) (hn : 712 < n) (hu : n ≤ 2453) :
    cover n := by
  let j : Fin 25 := ⟨n / 100, by omega⟩
  have h0 := (List.all_eq_true.mp (coverBlocks j)) (n % 100)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h1 : cover (100 * j.val + n % 100) := of_decide_eq_true h0
  have he : 100 * j.val + n % 100 = n := by dsimp [j]; omega
  rw [he] at h1
  exact h1

private theorem countedOf (n p q m : ℕ)
    (hp : p.Prime) (hi : (prime (p + 2) + 2).Prime) (hq : q.Prime)
    (hm : 0 < m) (hmn : m < n) (himage : q + Nat.totient m = 2 * m + 1)
    (hsum : p + q = 2 * n) : ∃ k m : ℕ, Counted n k m := by
  have hp' : 2 * (n - m) + Nat.totient m - 1 = p := by omega
  have hq' : 2 * n - p = q := by omega
  refine ⟨n - m, m, by omega, hm, by omega, ?_⟩
  dsimp only
  rw [hp', hq']
  exact ⟨hp, hi, hq⟩

theorem solve : OMA.R_oeis_a236573_R2.H1 := by
  intro n hn hu
  obtain ⟨x, hx, hxdata⟩ := List.any_eq_true.mp (coverSound n hn hu hn hu)
  have hd : x.1 < 2 * n ∧ qmask (2 * n - x.1) = true ∧
      qs.any (fun y => decide (y.1 = 2 * n - x.1 ∧ y.2 < n)) = true :=
    of_decide_eq_true hxdata
  rcases hd with ⟨hlt, _, hqs⟩
  obtain ⟨y, hy, hydata⟩ := List.any_eq_true.mp hqs
  have hd' : y.1 = 2 * n - x.1 ∧ y.2 < n := of_decide_eq_true hydata
  rcases hd' with ⟨he, hmn⟩
  obtain ⟨hp, hi⟩ := pairSound x hx
  have hidx : (prime (x.1 + 2) + 2).Prime := by
    unfold prime
    rw [show x.1 + 2 - 1 = x.1 + 1 by omega]
    exact hi
  obtain ⟨hq, hm, himage⟩ := qSound y hy
  exact countedOf n x.1 y.1 y.2 hp hidx hq hm hmn himage (by omega)

end Proof236573

theorem OMA.solution : OMA.R_oeis_a236573_R2.H1 := by
  exact Proof236573.solve
