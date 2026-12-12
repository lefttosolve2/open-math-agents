import OMAReductions.R_oeis_a159885_R1_H2_R1

/-!
Use the stopping-time induction and the odd-part bridge from PR #220425.
A residue filter verifies descent after at most ten accelerated steps
for 960 of the 1024 residue classes above the first interval.
-/
namespace A159885Descent

open OMA.S_oeis_a159885
open scoped Function

private def T (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2

private theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split <;> omega

private def run : ℕ → ℕ → ℕ
  | 0, n => n
  | t+1, n => run t (T n)

private def rate : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n => (if n % 2 = 0 then 1 else 3) * rate t (T n)

private theorem T_shift (n q : ℕ) :
    T (n+2*q) = T n + (if n % 2 = 0 then 1 else 3)*q := by
  have hp : (n+2*q)%2 = n%2 := by omega
  simp only [T, hp]
  split <;> omega

private theorem run_shift (t n q : ℕ) :
    run t (n+2^t*q) = run t n+rate t n*q := by
  induction t generalizing n q with
  | zero => simp [run, rate]
  | succ t ih =>
    have harg : n+2^(t+1)*q = n+2*(2^t*q) := by rw [pow_succ]; ring
    rw [run, harg, T_shift,
      show (if n%2=0 then 1 else 3)*(2^t*q) = 2^t*((if n%2=0 then 1 else 3)*q) by ring,
      ih, run, rate]
    ring

private def short (r : ℕ) : Bool :=
  (List.range 10).any fun j =>
    decide (run (j+1) (r+1024) < r+1024 ∧ rate (j+1) (r+1024)*2^(10-(j+1)) ≤ 1024)

private theorem short_sound {n : ℕ} (hn : 1024 ≤ n) (h : short (n%1024) = true) :
    ∃ t, run t n < n := by
  let r := n%1024
  let q := n/1024-1
  obtain ⟨j, hj, hz⟩ := List.any_eq_true.mp h
  have hj' : j < 10 := List.mem_range.mp hj
  have hz' : run (j+1) (r+1024) < r+1024 ∧
      rate (j+1) (r+1024)*2^(10-(j+1)) ≤ 1024 := of_decide_eq_true hz
  have hpow : 2^(j+1)*2^(10-(j+1)) = 1024 := by
    rw [← pow_add, show j+1+(10-(j+1)) = 10 by omega]
    decide
  have hn' : n = r+1024+1024*q := by
    dsimp [r, q]
    have hm := Nat.mod_add_div n 1024
    omega
  have hn'' : n = (r+1024)+2^(j+1)*(2^(10-(j+1))*q) := by
    rw [← Nat.mul_assoc, hpow]
    exact hn'
  refine ⟨j+1, ?_⟩
  calc
    run (j+1) n = run (j+1) (r+1024) + (rate (j+1) (r+1024)*2^(10-(j+1)))*q := by
      conv_lhs => rw [hn'', run_shift, ← Nat.mul_assoc]
    _ < (r+1024)+1024*q := Nat.add_lt_add_of_lt_of_le hz'.1 (Nat.mul_le_mul_right q hz'.2)
    _ = n := hn'.symm

private def hard : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem residues_checked : ∀ r : Fin 1024, r.val ∈ hard ∨ short r.val = true := by
  decide +kernel

private def fallsBelow (target : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n => if n < target then true else fallsBelow target fuel (T n)

private theorem falls_sound (target fuel n : ℕ) (h : fallsBelow target fuel n = true) :
    ∃ t, run t n < target := by
  induction fuel generalizing n with
  | zero => simp [fallsBelow] at h
  | succ f ih =>
    rw [fallsBelow] at h
    split at h
    · exact ⟨0, by assumption⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t+1, ht⟩

private def smallRange (lo hi : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < hi → fallsBelow n 136 n = true

private def hardRange (lo hi : ℕ) : Prop :=
  ∀ q, lo ≤ q → q < hi → ∀ r ∈ hard,
    fallsBelow (r+1024*q) 136 (r+1024*q) = true

private theorem join_small {lo mid hi : ℕ} (l : smallRange lo mid) (r : smallRange mid hi) :
    smallRange lo hi := by
  intro n hn hh
  exact (lt_or_ge n mid).elim (fun h => l n hn h) (fun h => r n h hh)

private theorem join_hard {lo mid hi : ℕ} (l : hardRange lo mid) (r : hardRange mid hi) :
    hardRange lo hi := by
  intro q hq hh
  exact (lt_or_ge q mid).elim (fun h => l q hq h) (fun h => r q h hh)

private theorem smallBlock {lo count : ℕ}
    (h : (List.range count).all (fun i => fallsBelow (lo+i) 136 (lo+i)) = true) :
    smallRange lo (lo+count) := by
  intro n hn hhi
  have ht := List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hn] at ht

private theorem hardBlock {lo count : ℕ}
    (h : (List.range count).all (fun i => hard.all fun r =>
      fallsBelow (r+1024*(lo+i)) 136 (r+1024*(lo+i))) = true) :
    hardRange lo (lo+count) := by
  intro q hq hhi r hr
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h (q-lo) (List.mem_range.mpr (by omega))) r hr
  rwa [Nat.add_sub_of_le hq] at ht

private def stripTwos (x : ℕ) : ℕ := x / 2 ^ padicValNat 2 x

private theorem strip_double (x : ℕ) (hx : 0 < x) : stripTwos (2*x) = stripTwos x := by
  unfold stripTwos
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) hx.ne', padicValNat_self, pow_add,
    pow_one, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private theorem strip_odd (x : ℕ) (hx : x % 2 ≠ 0) : stripTwos x = x := by
  simp [stripTwos, padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ x by omega)]

private theorem f_eq_strip (n : ℕ) (hodd : n % 2 ≠ 0) :
    f n = stripTwos (3*n+1) := by
  unfold f oddPart
  rw [Nat.factorization_def _ Nat.prime_two]
  change stripTwos (3*(n/2)+2) = stripTwos (3*n+1)
  rw [show 3*n+1 = 2*(3*(n/2)+2) by omega, strip_double _ (by omega)]

private def Reaches (n : ℕ) : Prop := ∃ k : ℕ, f^[k] (stripTwos n) = 1

private theorem reaches_step {n : ℕ} (hn : 0 < n) (h : Reaches (T n)) : Reaches n := by
  unfold T at h
  split at h
  · rename_i heven
    have he : stripTwos n = stripTwos (n/2) := by
      calc
        _ = stripTwos (2*(n/2)) := congrArg stripTwos (by omega)
        _ = _ := strip_double _ (by omega)
    simpa only [Reaches, he] using h
  · rename_i hodd
    have hval : stripTwos (3*n+1) = stripTwos ((3*n+1)/2) := by
      calc
        _ = stripTwos (2*((3*n+1)/2)) := congrArg stripTwos (by omega)
        _ = _ := strip_double _ (by omega)
    obtain ⟨k, hk⟩ := h
    refine ⟨k+1, ?_⟩
    rw [Function.iterate_succ_apply, strip_odd n hodd, f_eq_strip n hodd]
    rwa [hval]

private theorem run_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < run t n := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih (T_pos hn)

private theorem reaches_run {n : ℕ} (hn : 0 < n) (t : ℕ)
    (h : Reaches (run t n)) : Reaches n := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih => exact reaches_step hn (ih (T_pos hn) h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small0 : smallRange 2 194 :=
  smallBlock (lo := 2) (count := 192) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small1 : smallRange 194 386 :=
  smallBlock (lo := 194) (count := 192) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small2 : smallRange 386 578 :=
  smallBlock (lo := 386) (count := 192) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small3 : smallRange 578 770 :=
  smallBlock (lo := 578) (count := 192) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small4 : smallRange 770 962 :=
  smallBlock (lo := 770) (count := 192) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem small5 : smallRange 962 1024 :=
  smallBlock (lo := 962) (count := 62) (by decide +kernel)

private theorem smallCertified : smallRange 2 1024 :=
  (join_small (join_small small0 (join_small small1 small2)) (join_small small3 (join_small small4 small5)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard0 : hardRange 1 4 :=
  hardBlock (lo := 1) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard1 : hardRange 4 7 :=
  hardBlock (lo := 4) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard2 : hardRange 7 10 :=
  hardBlock (lo := 7) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard3 : hardRange 10 13 :=
  hardBlock (lo := 10) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard4 : hardRange 13 16 :=
  hardBlock (lo := 13) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard5 : hardRange 16 19 :=
  hardBlock (lo := 16) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard6 : hardRange 19 22 :=
  hardBlock (lo := 19) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard7 : hardRange 22 25 :=
  hardBlock (lo := 22) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard8 : hardRange 25 28 :=
  hardBlock (lo := 25) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard9 : hardRange 28 31 :=
  hardBlock (lo := 28) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard10 : hardRange 31 34 :=
  hardBlock (lo := 31) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard11 : hardRange 34 37 :=
  hardBlock (lo := 34) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard12 : hardRange 37 40 :=
  hardBlock (lo := 37) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard13 : hardRange 40 43 :=
  hardBlock (lo := 40) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard14 : hardRange 43 46 :=
  hardBlock (lo := 43) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard15 : hardRange 46 49 :=
  hardBlock (lo := 46) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard16 : hardRange 49 52 :=
  hardBlock (lo := 49) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard17 : hardRange 52 55 :=
  hardBlock (lo := 52) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard18 : hardRange 55 58 :=
  hardBlock (lo := 55) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard19 : hardRange 58 61 :=
  hardBlock (lo := 58) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard20 : hardRange 61 64 :=
  hardBlock (lo := 61) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard21 : hardRange 64 67 :=
  hardBlock (lo := 64) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard22 : hardRange 67 70 :=
  hardBlock (lo := 67) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard23 : hardRange 70 73 :=
  hardBlock (lo := 70) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard24 : hardRange 73 76 :=
  hardBlock (lo := 73) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard25 : hardRange 76 79 :=
  hardBlock (lo := 76) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard26 : hardRange 79 82 :=
  hardBlock (lo := 79) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard27 : hardRange 82 85 :=
  hardBlock (lo := 82) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard28 : hardRange 85 88 :=
  hardBlock (lo := 85) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard29 : hardRange 88 91 :=
  hardBlock (lo := 88) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard30 : hardRange 91 94 :=
  hardBlock (lo := 91) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard31 : hardRange 94 97 :=
  hardBlock (lo := 94) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard32 : hardRange 97 100 :=
  hardBlock (lo := 97) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard33 : hardRange 100 103 :=
  hardBlock (lo := 100) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard34 : hardRange 103 106 :=
  hardBlock (lo := 103) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard35 : hardRange 106 109 :=
  hardBlock (lo := 106) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard36 : hardRange 109 112 :=
  hardBlock (lo := 109) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard37 : hardRange 112 115 :=
  hardBlock (lo := 112) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard38 : hardRange 115 118 :=
  hardBlock (lo := 115) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard39 : hardRange 118 121 :=
  hardBlock (lo := 118) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard40 : hardRange 121 124 :=
  hardBlock (lo := 121) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard41 : hardRange 124 127 :=
  hardBlock (lo := 124) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard42 : hardRange 127 130 :=
  hardBlock (lo := 127) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard43 : hardRange 130 133 :=
  hardBlock (lo := 130) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard44 : hardRange 133 136 :=
  hardBlock (lo := 133) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard45 : hardRange 136 139 :=
  hardBlock (lo := 136) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard46 : hardRange 139 142 :=
  hardBlock (lo := 139) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard47 : hardRange 142 145 :=
  hardBlock (lo := 142) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard48 : hardRange 145 148 :=
  hardBlock (lo := 145) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard49 : hardRange 148 151 :=
  hardBlock (lo := 148) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard50 : hardRange 151 154 :=
  hardBlock (lo := 151) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard51 : hardRange 154 157 :=
  hardBlock (lo := 154) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard52 : hardRange 157 160 :=
  hardBlock (lo := 157) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard53 : hardRange 160 163 :=
  hardBlock (lo := 160) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard54 : hardRange 163 166 :=
  hardBlock (lo := 163) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard55 : hardRange 166 169 :=
  hardBlock (lo := 166) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard56 : hardRange 169 172 :=
  hardBlock (lo := 169) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard57 : hardRange 172 175 :=
  hardBlock (lo := 172) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard58 : hardRange 175 178 :=
  hardBlock (lo := 175) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard59 : hardRange 178 181 :=
  hardBlock (lo := 178) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard60 : hardRange 181 184 :=
  hardBlock (lo := 181) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard61 : hardRange 184 187 :=
  hardBlock (lo := 184) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard62 : hardRange 187 190 :=
  hardBlock (lo := 187) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard63 : hardRange 190 193 :=
  hardBlock (lo := 190) (count := 3) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem hard64 : hardRange 193 196 :=
  hardBlock (lo := 193) (count := 3) (by decide +kernel)

private theorem hardCertified : hardRange 1 196 :=
  (join_hard (join_hard (join_hard (join_hard (join_hard (join_hard hard0 hard1) (join_hard hard2 hard3)) (join_hard (join_hard hard4 hard5) (join_hard hard6 hard7))) (join_hard (join_hard (join_hard hard8 hard9) (join_hard hard10 hard11)) (join_hard (join_hard hard12 hard13) (join_hard hard14 hard15)))) (join_hard (join_hard (join_hard (join_hard hard16 hard17) (join_hard hard18 hard19)) (join_hard (join_hard hard20 hard21) (join_hard hard22 hard23))) (join_hard (join_hard (join_hard hard24 hard25) (join_hard hard26 hard27)) (join_hard (join_hard hard28 hard29) (join_hard hard30 hard31))))) (join_hard (join_hard (join_hard (join_hard (join_hard hard32 hard33) (join_hard hard34 hard35)) (join_hard (join_hard hard36 hard37) (join_hard hard38 hard39))) (join_hard (join_hard (join_hard hard40 hard41) (join_hard hard42 hard43)) (join_hard (join_hard hard44 hard45) (join_hard hard46 hard47)))) (join_hard (join_hard (join_hard (join_hard hard48 hard49) (join_hard hard50 hard51)) (join_hard (join_hard hard52 hard53) (join_hard hard54 hard55))) (join_hard (join_hard (join_hard hard56 hard57) (join_hard hard58 hard59)) (join_hard (join_hard hard60 hard61) (join_hard hard62 (join_hard hard63 hard64)))))))

private theorem reaches_through (n : ℕ) (hn : 0 < n) (hb : n ≤ 199997) :
    Reaches n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n
      exact ⟨0, strip_odd 1 (by decide)⟩
    have hd : ∃ t, run t n < n := by
      by_cases hsmall : n < 1024
      · exact falls_sound _ _ _ (smallCertified n (by omega) hsmall)
      have hres := residues_checked ⟨n%1024, by omega⟩
      rcases hres with hhard | hshort
      · have ht := hardCertified (n/1024) (by omega) (by omega) (n%1024) hhard
        rw [Nat.mod_add_div] at ht
        exact falls_sound _ _ _ ht
      · exact short_sound (by omega) hshort
    obtain ⟨t, ht⟩ := hd
    exact reaches_run hn t (ih _ ht (run_pos hn t) (by omega))

private theorem reaches_one (n : ℕ) (hi : n ≤ 99998) :
    ∃ k : ℕ, f^[k] (2*n+1) = 1 := by
  have h := reaches_through (2*n+1) (by omega) (by omega)
  simpa only [Reaches, strip_odd _ (by omega : (2*n+1)%2 ≠ 0)] using h

end A159885Descent

theorem OMA.solution : OMA.R_oeis_a159885_R1_H2_R1.H1 := by
  intro n hn hi
  obtain ⟨k, hk⟩ := A159885Descent.reaches_one n hi
  refine ⟨k, ?_⟩
  rw [hk]
  unfold OMA.S_oeis_a159885.binWeight
  rw [Nat.digits_of_lt 2 1 (by decide) (by decide), List.sum_singleton]
  have hn0 : n ≠ 0 := by omega
  exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn0)).trans_le
    (List.le_sum_of_mem (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)))
