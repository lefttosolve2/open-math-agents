import OMAReductions.R_oeis_a398603_R1_H1_R1_H2_R1
import Mathlib

open OMA.S_oeis_a398603

private def spread (l : List ℕ) (bits : ℕ) : ℕ :=
  l.foldr (fun q acc => (bits <<< q) ||| acc) 0

private theorem mem_spread {l : List ℕ} {bits m q : ℕ} (hq : q ∈ l)
    (hle : q ≤ m) (hbit : bits.testBit (m - q) = true) :
    (spread l bits).testBit m = true := by
  induction l with
  | nil => simp at hq
  | cons p l ih =>
    change ((bits <<< p) ||| spread l bits).testBit m = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.1 hq with rfl | hin
    · simp [Nat.testBit_shiftLeft, hle, hbit]
    · simp [ih hin]

private def squares : List ℕ := (List.range 54).map fun x => x ^ 2

private theorem square_under_cap {x m : ℕ} (hx : x ^ 2 ≤ m) (hm : m < 2897) :
    x ^ 2 ∈ squares := by
  have hlt : x < 54 := by
    by_contra! h
    have hsq : 2916 ≤ x ^ 2 := Nat.pow_le_pow_left h 2
    omega
  exact List.mem_map.2 ⟨x, List.mem_range.2 hlt, rfl⟩

private def sumMask : ℕ := 0x10521020426212436070626122132020504162634022502132136042023020434221522162727002404132432012226112134200426160415032406320436022726110422213126010737022422122016072024122526203504152232030426122532060603130424232526142616022126220034070522132516021424022427032526300112042527102032233406072234022424132436002706020530223522172416012520332506042626100036031026142531022126322414032626030516201026070633022524102516022627122426032520152137020406302432072704122434221522132626012006330536062023132414233404162306022526032034070726130532222406142635012426122136042325032436023422130717022424332426070522102536201526162612032106332534022627122416213126060537022522330436072624112536023426152237030526322536062707132436233526172737

set_option maxRecDepth 8192 in
private theorem sumMask_eq : sumMask = spread squares (spread squares 1) % 2 ^ 2897 := by
  decide +kernel

private theorem sq_bit {m : ℕ} (hm : m < 2897) (h : P1 m) :
    sumMask.testBit m = true := by
  rw [sumMask_eq]
  simp only [Nat.testBit_mod_two_pow, hm, decide_true, Bool.true_and]
  rcases h with ⟨x, y, he⟩
  apply mem_spread (square_under_cap (show y ^ 2 ≤ m by omega) hm) (by omega)
  apply mem_spread (square_under_cap (show x ^ 2 ≤ m by omega) hm) (by omega)
  rw [show m - y ^ 2 - x ^ 2 = 0 by omega]
  decide

private def intersection (l : List ℕ) (bits acc : ℕ) : ℕ :=
  l.foldr (fun q out => (bits <<< q) &&& out) acc

private theorem intersection_bit (l : List ℕ) (bits acc m : ℕ)
    (ha : acc.testBit m = true)
    (hall : ∀ q ∈ l, q ≤ m ∧ bits.testBit (m - q) = true) :
    (intersection l bits acc).testBit m = true := by
  induction l with
  | nil => exact ha
  | cons p l ih =>
    change ((bits <<< p) &&& intersection l bits acc).testBit m = true
    rcases hall p (List.mem_cons_self ..) with ⟨hp, hb⟩
    have ht := ih (fun q hq => hall q (List.mem_cons_of_mem _ hq))
    simp [Nat.testBit_and, Nat.testBit_shiftLeft, hp, hb, ht]

private def search (n cap d : ℕ) : ℕ :=
  intersection ((List.range n).map fun i => d * i) sumMask (2 ^ cap - 1)

private theorem found (n cap m d : ℕ) (hcap : cap ≤ 2897) (hm : m < cap)
    (hbound : d * (n - 1) ≤ m) (hp : ∀ i < n, P1 (m - d * i)) :
    (search n cap d).testBit m = true := by
  apply intersection_bit
  · simp [hm]
  · intro q hq
    rcases List.mem_map.1 hq with ⟨i, hi, rfl⟩
    have hin := List.mem_range.1 hi
    have hle := Nat.mul_le_mul_left d (show i ≤ n - 1 by omega)
    exact ⟨hle.trans hbound, sq_bit (by omega) (hp i hin)⟩

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked13 : ∀ d : Fin 186, 0 < d.val → search 13 2225 d.val = 0 := by
  decide +kernel

private theorem lower13 (m d : ℕ) (hd : 0 < d) (hb : d * (13 - 1) ≤ m)
    (hp : ∀ i < 13, P1 (m - d * i)) : 2225 ≤ m := by
  by_contra! hm
  have hdcap : d < 186 := by omega
  have hz : search 13 2225 d = 0 := checked13 ⟨d, hdcap⟩ hd
  have hh := found 13 2225 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked14 : ∀ d : Fin 178, 0 < d.val → search 14 2309 d.val = 0 := by
  decide +kernel

private theorem lower14 (m d : ℕ) (hd : 0 < d) (hb : d * (14 - 1) ≤ m)
    (hp : ∀ i < 14, P1 (m - d * i)) : 2309 ≤ m := by
  by_contra! hm
  have hdcap : d < 178 := by omega
  have hz : search 14 2309 d = 0 := checked14 ⟨d, hdcap⟩ hd
  have hh := found 14 2309 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked15 : ∀ d : Fin 171, 0 < d.val → search 15 2393 d.val = 0 := by
  decide +kernel

private theorem lower15 (m d : ℕ) (hd : 0 < d) (hb : d * (15 - 1) ≤ m)
    (hp : ∀ i < 15, P1 (m - d * i)) : 2393 ≤ m := by
  by_contra! hm
  have hdcap : d < 171 := by omega
  have hz : search 15 2393 d = 0 := checked15 ⟨d, hdcap⟩ hd
  have hh := found 15 2393 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked16 : ∀ d : Fin 166, 0 < d.val → search 16 2477 d.val = 0 := by
  decide +kernel

private theorem lower16 (m d : ℕ) (hd : 0 < d) (hb : d * (16 - 1) ≤ m)
    (hp : ∀ i < 16, P1 (m - d * i)) : 2477 ≤ m := by
  by_contra! hm
  have hdcap : d < 166 := by omega
  have hz : search 16 2477 d = 0 := checked16 ⟨d, hdcap⟩ hd
  have hh := found 16 2477 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked17 : ∀ d : Fin 161, 0 < d.val → search 17 2561 d.val = 0 := by
  decide +kernel

private theorem lower17 (m d : ℕ) (hd : 0 < d) (hb : d * (17 - 1) ≤ m)
    (hp : ∀ i < 17, P1 (m - d * i)) : 2561 ≤ m := by
  by_contra! hm
  have hdcap : d < 161 := by omega
  have hz : search 17 2561 d = 0 := checked17 ⟨d, hdcap⟩ hd
  have hh := found 17 2561 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked18 : ∀ d : Fin 156, 0 < d.val → search 18 2645 d.val = 0 := by
  decide +kernel

private theorem lower18 (m d : ℕ) (hd : 0 < d) (hb : d * (18 - 1) ≤ m)
    (hp : ∀ i < 18, P1 (m - d * i)) : 2645 ≤ m := by
  by_contra! hm
  have hdcap : d < 156 := by omega
  have hz : search 18 2645 d = 0 := checked18 ⟨d, hdcap⟩ hd
  have hh := found 18 2645 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked19 : ∀ d : Fin 152, 0 < d.val → search 19 2729 d.val = 0 := by
  decide +kernel

private theorem lower19 (m d : ℕ) (hd : 0 < d) (hb : d * (19 - 1) ≤ m)
    (hp : ∀ i < 19, P1 (m - d * i)) : 2729 ≤ m := by
  by_contra! hm
  have hdcap : d < 152 := by omega
  have hz : search 19 2729 d = 0 := checked19 ⟨d, hdcap⟩ hd
  have hh := found 19 2729 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked20 : ∀ d : Fin 149, 0 < d.val → search 20 2813 d.val = 0 := by
  decide +kernel

private theorem lower20 (m d : ℕ) (hd : 0 < d) (hb : d * (20 - 1) ≤ m)
    (hp : ∀ i < 20, P1 (m - d * i)) : 2813 ≤ m := by
  by_contra! hm
  have hdcap : d < 149 := by omega
  have hz : search 20 2813 d = 0 := checked20 ⟨d, hdcap⟩ hd
  have hh := found 20 2813 m d (by decide) hm hb hp
  simp [hz] at hh

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
private theorem checked21 : ∀ d : Fin 145, 0 < d.val → search 21 2897 d.val = 0 := by
  decide +kernel

private theorem lower21 (m d : ℕ) (hd : 0 < d) (hb : d * (21 - 1) ≤ m)
    (hp : ∀ i < 21, P1 (m - d * i)) : 2897 ≤ m := by
  by_contra! hm
  have hdcap : d < 145 := by omega
  have hz : search 21 2897 d = 0 := checked21 ⟨d, hdcap⟩ hd
  have hh := found 21 2897 m d (by decide) hm hb hp
  simp [hz] at hh

theorem OMA.solution : OMA.R_oeis_a398603_R1_H1_R1_H2_R1.H1 := by
  intro n m d hn h21 hd hb hp
  interval_cases n
  · exact lower13 m d hd hb hp
  · exact lower14 m d hd hb hp
  · exact lower15 m d hd hb hp
  · exact lower16 m d hd hb hp
  · exact lower17 m d hd hb hp
  · exact lower18 m d hd hb hp
  · exact lower19 m d hd hb hp
  · exact lower20 m d hd hb hp
  · exact lower21 m d hd hb hp
