import OMAReductions.R_oeis_a261302_R1_H2_R1_H1_R1

-- Reduction oeis-a261302.R1.H2.R1.H1.R1.H1.R1 of step oeis-a261302.R1.H2.R1.H1.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a261302_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a261302 (a)
open OMA.R_oeis_a261302_R1 (step restart gcd_dvd_candidate)

private def jump (n : ℕ) : ℕ := (a n).gcd (2 * n + 1)

private def jumps (l r : ℕ) : Finset ℕ := (Finset.Ico l r).filter fun j => 1 < jump j

private def Walk (l r k : ℕ) : Prop :=
  (∀ j, l ≤ j → j < r → 0 < a j) ∧ (jumps l r).card = k

private theorem walk_append {l m r u v : ℕ} (hl : l ≤ m) (hr : m ≤ r)
    (left : Walk l m u) (right : Walk m r v) : Walk l r (u + v) := by
  constructor
  · intro j hjl hjr
    by_cases hjm : j < m
    · exact left.1 j hjl hjm
    · exact right.1 j (by omega) hjr
  · have hd : Disjoint (jumps l m) (jumps m r) := by
      apply Finset.disjoint_left.mpr
      intro j h₁ h₂
      have h₁' := Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1
      have h₂' := Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1
      omega
    have he : jumps l r = jumps l m ∪ jumps m r := by
      unfold jumps
      rw [← Finset.Ico_union_Ico_eq_Ico hl hr, Finset.filter_union]
    rw [he, Finset.card_union_of_disjoint hd, left.2, right.2]

private theorem unit_run {n v len : ℕ} (hn : 1 ≤ n) (hv : a n = v) (hd : len ≤ v)
    (hu : ∀ j < len, (v - j).gcd (2 * (n + j) + 1) = 1) :
    (∀ j ≤ len, a (n + j) = v - j) ∧ Walk n (n + len) 0 := by
  have h : ∀ j ≤ len, a (n + j) = v - j := by
    intro j
    induction j with
    | zero => simpa using hv
    | succ j ih =>
      intro hj
      have ha := ih (by omega)
      have hstep := step (n + j) (by omega) (by omega : 0 < a (n + j))
      rw [ha, hu j (by omega)] at hstep
      rw [show n + j.succ = n + j + 1 by omega, hstep]
      omega
  refine ⟨h, ?_, ?_⟩
  · intro m hmn hml
    have hm : n + (m - n) = m := by omega
    have ha := h (m - n) (by omega)
    rw [hm] at ha
    omega
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨hi, hj⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
    have hidx : n + (m - n) = m := by omega
    have hgm := hu (m - n) (by omega)
    change 1 < (a m).gcd (2 * m + 1) at hj
    rw [← hidx, h (m - n) (by omega), hgm] at hj
    omega

private theorem short_step {n v len : ℕ} (hn : 1 ≤ n) (hv : a n = v) (hd : len < v)
    (hu : ∀ j : Fin len, (v - j.val).gcd (2 * (n + j.val) + 1) = 1)
    (hg : 1 < (v - len).gcd (2 * (n + len) + 1)) :
    a (n + len + 1) = v - len - (v - len).gcd (2 * (n + len) + 1) ∧
      Walk n (n + len + 1) 1 := by
  obtain ⟨h, hw⟩ := unit_run hn hv hd.le (fun j hj => hu ⟨j, hj⟩)
  have hEnd := h len le_rfl
  have hPos : 0 < a (n + len) := by omega
  have hLast : Walk (n + len) (n + len + 1) 1 := by
    constructor
    · intro j h₁ h₂
      have he : j = n + len := by omega
      exact he ▸ hPos
    · have hj : 1 < jump (n + len) := by unfold jump; rwa [hEnd]
      have he : jumps (n + len) (n + len + 1) = {n + len} := by
        ext j
        simp only [jumps, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h₁, h₂⟩, _⟩
          omega
        · rintro rfl
          exact ⟨⟨le_rfl, Nat.lt_succ_self _⟩, hj⟩
      rw [he, Finset.card_singleton]
  have hx := step (n + len) (by omega) hPos
  rw [hEnd] at hx
  exact ⟨hx, by simpa using walk_append (by omega) (by omega) hw hLast⟩

private theorem prime_tail {n v : ℕ} (hn : 1 ≤ n) (hv : a n = v)
    (hp : (2 * v + (2 * n + 1)).Prime) : a (n + v) = 0 ∧ Walk n (n + v) 0 := by
  have hu (j : ℕ) (hj : j < v) : (v - j).gcd (2 * (n + j) + 1) = 1 := by
    have hf : 2 * (v - j) + (2 * (n + j) + 1) = 2 * v + (2 * n + 1) := by omega
    have hd := hf ▸ gcd_dvd_candidate (v - j) (n + j)
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact h
    · have hle := Nat.gcd_le_left (2 * (n + j) + 1) (show 0 < v - j by omega)
      omega
  obtain ⟨h, hw⟩ := unit_run hn hv le_rfl hu
  exact ⟨by simpa using h v le_rfl, hw⟩

private def PairCert (l r k : ℕ) : Prop := a r = 0 ∧ Walk (l + 1) r k


set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_2 : PairCert 2 8 0 := by
  have h₀ : a 3 = 5 := restart 2 (by decide) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 3) (v := 5) (by decide) h₀
    (by norm_num1)
  exact ⟨hz, wt⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_8 : PairCert 8 26 0 := by
  have h₀ : a 9 = 17 := restart 8 (by decide) block_2.1
  obtain ⟨hz, wt⟩ := prime_tail (n := 9) (v := 17) (by decide) h₀
    (by norm_num1)
  exact ⟨hz, wt⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_26 : PairCert 26 74 1 := by
  have h₀ : a 27 = 53 := restart 26 (by decide) block_8.1
  obtain ⟨h1, w0⟩ := short_step (n := 27) (v := 53) (len := 4) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 32) (v := 42) (by decide) h1
    (by norm_num1)
  have v0 := walk_append (by decide) (by decide) w0 wt
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_74 : PairCert 74 224 0 := by
  have h₀ : a 75 = 149 := restart 74 (by decide) block_26.1
  obtain ⟨hz, wt⟩ := prime_tail (n := 75) (v := 149) (by decide) h₀
    (by norm_num1)
  exact ⟨hz, wt⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_224 : PairCert 224 644 2 := by
  have h₀ : a 225 = 449 := restart 224 (by decide) block_74.1
  obtain ⟨h1, w0⟩ := short_step (n := 225) (v := 449) (len := 12) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 238) (v := 418) (len := 2) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 241) (v := 403) (by decide) h2
    (by norm_num1)
  have v1 := walk_append (by decide) (by decide) w1 wt
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_644 : PairCert 644 1880 2 := by
  have h₀ : a 645 = 1289 := restart 644 (by decide) block_224.1
  obtain ⟨h1, w0⟩ := short_step (n := 645) (v := 1289) (len := 17) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 663) (v := 1219) (len := 1) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 665) (v := 1215) (by decide) h2
    (by norm_num1)
  have v1 := walk_append (by decide) (by decide) w1 wt
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_1880 : PairCert 1880 5630 2 := by
  have h₀ : a 1881 = 3761 := restart 1880 (by decide) block_644.1
  obtain ⟨h1, w0⟩ := short_step (n := 1881) (v := 3761) (len := 1) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 1883) (v := 3755) (len := 2) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 1886) (v := 3744) (by decide) h2
    (by norm_num1)
  have v1 := walk_append (by decide) (by decide) w1 wt
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_5630 : PairCert 5630 16886 2 := by
  have h₀ : a 5631 = 11261 := restart 5630 (by decide) block_1880.1
  obtain ⟨h1, w0⟩ := short_step (n := 5631) (v := 11261) (len := 1) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 5633) (v := 11255) (len := 2) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 5636) (v := 11250) (by decide) h2
    (by norm_num1)
  have v1 := walk_append (by decide) (by decide) w1 wt
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_16886 : PairCert 16886 50558 8 := by
  have h₀ : a 16887 = 33773 := restart 16886 (by decide) block_5630.1
  obtain ⟨h1, w0⟩ := short_step (n := 16887) (v := 33773) (len := 3) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 16891) (v := 33759) (len := 0) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 16892) (v := 33756) (len := 0) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h4, w3⟩ := short_step (n := 16893) (v := 33727) (len := 1) (by decide) h3
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h5, w4⟩ := short_step (n := 16895) (v := 33705) (len := 11) (by decide) h4
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h6, w5⟩ := short_step (n := 16907) (v := 33677) (len := 2) (by decide) h5
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h7, w6⟩ := short_step (n := 16910) (v := 33672) (len := 2) (by decide) h6
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h8, w7⟩ := short_step (n := 16913) (v := 33665) (len := 2) (by decide) h7
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 16916) (v := 33642) (by decide) h8
    (by norm_num1)
  have v7 := walk_append (by decide) (by decide) w7 wt
  have v6 := walk_append (by decide) (by decide) w6 v7
  have v5 := walk_append (by decide) (by decide) w5 v6
  have v4 := walk_append (by decide) (by decide) w4 v5
  have v3 := walk_append (by decide) (by decide) w3 v4
  have v2 := walk_append (by decide) (by decide) w2 v3
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_50558 : PairCert 50558 151340 10 := by
  have h₀ : a 50559 = 101117 := restart 50558 (by decide) block_16886.1
  obtain ⟨h1, w0⟩ := short_step (n := 50559) (v := 101117) (len := 40) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 50600) (v := 101016) (len := 6) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 50607) (v := 101003) (len := 18) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h4, w3⟩ := short_step (n := 50626) (v := 100966) (len := 1) (by decide) h3
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h5, w4⟩ := short_step (n := 50628) (v := 100960) (len := 1) (by decide) h4
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h6, w5⟩ := short_step (n := 50630) (v := 100956) (len := 11) (by decide) h5
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h7, w6⟩ := short_step (n := 50642) (v := 100932) (len := 6) (by decide) h6
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h8, w7⟩ := short_step (n := 50649) (v := 100919) (len := 28) (by decide) h7
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h9, w8⟩ := short_step (n := 50678) (v := 100862) (len := 2) (by decide) h8
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h10, w9⟩ := short_step (n := 50681) (v := 100857) (len := 163) (by decide) h9
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 50845) (v := 100495) (by decide) h10
    (by norm_num1)
  have v9 := walk_append (by decide) (by decide) w9 wt
  have v8 := walk_append (by decide) (by decide) w8 v9
  have v7 := walk_append (by decide) (by decide) w7 v8
  have v6 := walk_append (by decide) (by decide) w6 v7
  have v5 := walk_append (by decide) (by decide) w5 v6
  have v4 := walk_append (by decide) (by decide) w4 v5
  have v3 := walk_append (by decide) (by decide) w3 v4
  have v2 := walk_append (by decide) (by decide) w2 v3
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_151340 : PairCert 151340 453878 7 := by
  have h₀ : a 151341 = 302681 := restart 151340 (by decide) block_50558.1
  obtain ⟨h1, w0⟩ := short_step (n := 151341) (v := 302681) (len := 1) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 151343) (v := 302675) (len := 2) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 151346) (v := 302670) (len := 4) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h4, w3⟩ := short_step (n := 151351) (v := 302659) (len := 6) (by decide) h3
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h5, w4⟩ := short_step (n := 151358) (v := 302622) (len := 7) (by decide) h4
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h6, w5⟩ := short_step (n := 151366) (v := 302586) (len := 0) (by decide) h5
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h7, w6⟩ := short_step (n := 151367) (v := 302583) (len := 71) (by decide) h6
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 151439) (v := 302439) (by decide) h7
    (by norm_num1)
  have v6 := walk_append (by decide) (by decide) w6 wt
  have v5 := walk_append (by decide) (by decide) w5 v6
  have v4 := walk_append (by decide) (by decide) w4 v5
  have v3 := walk_append (by decide) (by decide) w3 v4
  have v2 := walk_append (by decide) (by decide) w2 v3
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_453878 : PairCert 453878 1361534 7 := by
  have h₀ : a 453879 = 907757 := restart 453878 (by decide) block_151340.1
  obtain ⟨h1, w0⟩ := short_step (n := 453879) (v := 907757) (len := 4) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 453884) (v := 907746) (len := 6) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 453891) (v := 907699) (len := 1) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h4, w3⟩ := short_step (n := 453893) (v := 907695) (len := 0) (by decide) h3
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h5, w4⟩ := short_step (n := 453894) (v := 907672) (len := 1) (by decide) h4
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h6, w5⟩ := short_step (n := 453896) (v := 907668) (len := 26) (by decide) h5
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h7, w6⟩ := short_step (n := 453923) (v := 907613) (len := 2) (by decide) h6
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 453926) (v := 907608) (by decide) h7
    (by norm_num1)
  have v6 := walk_append (by decide) (by decide) w6 wt
  have v5 := walk_append (by decide) (by decide) w5 v6
  have v4 := walk_append (by decide) (by decide) w4 v5
  have v3 := walk_append (by decide) (by decide) w3 v4
  have v2 := walk_append (by decide) (by decide) w2 v3
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_1361534 : PairCert 1361534 4084568 3 := by
  have h₀ : a 1361535 = 2723069 := restart 1361534 (by decide) block_453878.1
  obtain ⟨h1, w0⟩ := short_step (n := 1361535) (v := 2723069) (len := 7) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 1361543) (v := 2723039) (len := 2) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 1361546) (v := 2723034) (len := 2) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 1361549) (v := 2723019) (by decide) h3
    (by norm_num1)
  have v2 := walk_append (by decide) (by decide) w2 wt
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_4084568 : PairCert 4084568 12253298 4 := by
  have h₀ : a 4084569 = 8169137 := restart 4084568 (by decide) block_1361534.1
  obtain ⟨h1, w0⟩ := short_step (n := 4084569) (v := 8169137) (len := 4) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h2, w1⟩ := short_step (n := 4084574) (v := 8169126) (len := 56) (by decide) h1
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h3, w2⟩ := short_step (n := 4084631) (v := 8168879) (len := 2) (by decide) h2
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨h4, w3⟩ := short_step (n := 4084634) (v := 8168874) (len := 9) (by decide) h3
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 4084644) (v := 8168654) (by decide) h4
    (by norm_num1)
  have v3 := walk_append (by decide) (by decide) w3 wt
  have v2 := walk_append (by decide) (by decide) w2 v3
  have v1 := walk_append (by decide) (by decide) w1 v2
  have v0 := walk_append (by decide) (by decide) w0 v1
  exact ⟨hz, v0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_12253298 : PairCert 12253298 36759896 0 := by
  have h₀ : a 12253299 = 24506597 := restart 12253298 (by decide) block_4084568.1
  obtain ⟨hz, wt⟩ := prime_tail (n := 12253299) (v := 24506597) (by decide) h₀
    (by norm_num1)
  exact ⟨hz, wt⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
private theorem block_36759896 : PairCert 36759896 110279684 1 := by
  have h₀ : a 36759897 = 73519793 := restart 36759896 (by decide) block_12253298.1
  obtain ⟨h1, w0⟩ := short_step (n := 36759897) (v := 73519793) (len := 4) (by decide) h₀
    (by decide) (by decide +kernel) (by decide)
  obtain ⟨hz, wt⟩ := prime_tail (n := 36759902) (v := 73519782) (by decide) h1
    (by norm_num1)
  have v0 := walk_append (by decide) (by decide) w0 wt
  exact ⟨hz, v0⟩

private theorem select_block {start : ℕ} (hLo : 27 ≤ start) (hHi : start ≤ 100000000)
    (hZero : a start = 0) : ∃ stop k, start < stop ∧ PairCert start stop k ∧
      21 * (k * (6 * start + 5).sqrt) + 40 < 8 * start := by
  by_cases h0 : start < 74
  · exact False.elim (Nat.ne_of_gt (block_26.2.1 start (by omega) h0) hZero)
  by_cases h1 : start < 224
  · by_cases he : start = 74
    · subst start
      exact ⟨224, 0, by decide, block_74, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_74.2.1 start (by omega) h1) hZero)
  by_cases h2 : start < 644
  · by_cases he : start = 224
    · subst start
      exact ⟨644, 2, by decide, block_224, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_224.2.1 start (by omega) h2) hZero)
  by_cases h3 : start < 1880
  · by_cases he : start = 644
    · subst start
      exact ⟨1880, 2, by decide, block_644, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_644.2.1 start (by omega) h3) hZero)
  by_cases h4 : start < 5630
  · by_cases he : start = 1880
    · subst start
      exact ⟨5630, 2, by decide, block_1880, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_1880.2.1 start (by omega) h4) hZero)
  by_cases h5 : start < 16886
  · by_cases he : start = 5630
    · subst start
      exact ⟨16886, 2, by decide, block_5630, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_5630.2.1 start (by omega) h5) hZero)
  by_cases h6 : start < 50558
  · by_cases he : start = 16886
    · subst start
      exact ⟨50558, 8, by decide, block_16886, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_16886.2.1 start (by omega) h6) hZero)
  by_cases h7 : start < 151340
  · by_cases he : start = 50558
    · subst start
      exact ⟨151340, 10, by decide, block_50558, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_50558.2.1 start (by omega) h7) hZero)
  by_cases h8 : start < 453878
  · by_cases he : start = 151340
    · subst start
      exact ⟨453878, 7, by decide, block_151340, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_151340.2.1 start (by omega) h8) hZero)
  by_cases h9 : start < 1361534
  · by_cases he : start = 453878
    · subst start
      exact ⟨1361534, 7, by decide, block_453878, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_453878.2.1 start (by omega) h9) hZero)
  by_cases h10 : start < 4084568
  · by_cases he : start = 1361534
    · subst start
      exact ⟨4084568, 3, by decide, block_1361534, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_1361534.2.1 start (by omega) h10) hZero)
  by_cases h11 : start < 12253298
  · by_cases he : start = 4084568
    · subst start
      exact ⟨12253298, 4, by decide, block_4084568, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_4084568.2.1 start (by omega) h11) hZero)
  by_cases h12 : start < 36759896
  · by_cases he : start = 12253298
    · subst start
      exact ⟨36759896, 0, by decide, block_12253298, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_12253298.2.1 start (by omega) h12) hZero)
  by_cases h13 : start < 110279684
  · by_cases he : start = 36759896
    · subst start
      exact ⟨110279684, 1, by decide, block_36759896, by decide +kernel⟩
    · exact False.elim (Nat.ne_of_gt (block_36759896.2.1 start (by omega) h13) hZero)
  omega

private theorem small_count {start stop : ℕ} (hs : 27 ≤ start) (hHi : start ≤ 100000000)
    (hst : start < stop) (hz : a start = 0) (hend : a stop = 0)
    (hmid : ∀ mid, start < mid → mid < stop → 0 < a mid) :
    21 * ((jumps (start + 1) stop).card * (6 * start + 5).sqrt) + 40 < 8 * start := by
  obtain ⟨r, k, hsr, cert, hbound⟩ := select_block hs hHi hz
  have hr : r = stop := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Nat.ne_of_gt (hmid r hsr h)) cert.1
    · exact (Nat.ne_of_gt (cert.2.1 stop (by omega) h)) hend
  rw [← hr, cert.2.2]
  exact hbound

private theorem few_jumps {start k : ℕ} (hs : 100 ≤ start) (hk : 10 * k ≤ start.sqrt) :
    21 * (k * (6 * start + 5).sqrt) + 40 < 8 * start := by
  let r := start.sqrt
  have hr3 : 3 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr : r * r ≤ start := Nat.sqrt_le _
  have ht : start < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have hupper : (6 * start + 5).sqrt ≤ 3 * r := by
    have ht' : 6 * start + 5 < (3 * r + 1) * (3 * r + 1) := by nlinarith only [ht, hr3, Nat.mul_le_mul_right r hr3]
    exact Nat.le_of_lt_succ (Nat.sqrt_lt.mpr ht')
  have h := Nat.mul_le_mul_right r hk
  have hl := Nat.mul_le_mul_left k hupper
  simp only [Nat.mul_assoc] at h
  have hl' : k * (6 * start + 5).sqrt ≤ 3 * (k * r) := by
    simpa only [Nat.mul_left_comm] using hl
  change 10 * (k * r) ≤ r * r at h
  omega

private def Remaining (start stop : ℕ) : Prop :=
  21 * ((jumps (start + 1) stop).card * (6 * start + 5).sqrt) + 40 < 8 * start

def H1 : Prop := ∀ start stop : ℕ, 100000000 < start → start < stop → a start = 0 → a stop = 0 →
  (∀ mid, start < mid → mid < stop → 0 < a mid) →
  start.sqrt < 10 * (jumps (start + 1) stop).card → 2 * stop ≤ 5 * start → Remaining start stop

def H2 : Prop := ∀ start stop : ℕ, 100000000 < start → start < stop → a start = 0 → a stop = 0 →
  (∀ mid, start < mid → mid < stop → 0 < a mid) →
  start.sqrt < 10 * (jumps (start + 1) stop).card → 5 * start < 2 * stop → Remaining start stop

theorem main : H1 → H2 → OMA.R_oeis_a261302_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ start stop hs hst hz hend hmid
  have hi : Finset.Ioo start stop = Finset.Ico (start + 1) stop := by
    ext n
    simp only [Finset.mem_Ioo, Finset.mem_Ico]
    omega
  dsimp only
  rw [hi]
  change Remaining start stop
  by_cases he : start ≤ 100000000
  · exact small_count hs he hst hz hend hmid
  by_cases hk : 10 * (jumps (start + 1) stop).card ≤ start.sqrt
  · exact few_jumps (by omega) hk
  by_cases hclose : 2 * stop ≤ 5 * start
  · exact h₁ start stop (by omega) hst hz hend hmid (by omega) hclose
  · exact h₂ start stop (by omega) hst hz hend hmid (by omega) (by omega)

end OMA.R_oeis_a261302_R1_H2_R1_H1_R1_H1_R1
