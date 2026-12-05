import OMAReductions.R_oeis_a167495_R1

/-! Finite verification of the record twin-prime property. -/

open OMA.S_oeis_a167495

private def covered (n : ℕ) : Prop :=
  d n ≤ 3 ∨
    ((d n).Prime ∧ (d n - 2).Prime) ∨
    (∃ m : Fin n, 1 ≤ (m : ℕ) ∧ d n ≤ d (m : ℕ))

private def block (k : ℕ) : Prop :=
  ∀ i : Fin 100, covered (100 * k + (i : ℕ) + 1)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b00 : block 0 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b01 : block 1 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b02 : block 2 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b03 : block 3 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b04 : block 4 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b05 : block 5 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b06 : block 6 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b07 : block 7 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b08 : block 8 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b09 : block 9 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b10 : block 10 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b11 : block 11 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b12 : block 12 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b13 : block 13 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b14 : block 14 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b15 : block 15 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b16 : block 16 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b17 : block 17 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b18 : block 18 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b19 : block 19 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b20 : block 20 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b21 : block 21 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b22 : block 22 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b23 : block 23 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b24 : block 24 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b25 : block 25 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b26 : block 26 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b27 : block 27 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b28 : block 28 := by
  unfold block covered
  decide

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private theorem b29 : block 29 := by
  unfold block covered
  decide

private theorem allBlocks (k : ℕ) (hk : k < 30) :
    block k := by
  interval_cases k
  · exact b00
  · exact b01
  · exact b02
  · exact b03
  · exact b04
  · exact b05
  · exact b06
  · exact b07
  · exact b08
  · exact b09
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29

private theorem finiteCoverage (n : ℕ)
    (hn : 1 ≤ n) (hN : n ≤ 3000) :
    covered n := by
  let k : ℕ := (n - 1) / 100
  let i : Fin 100 :=
    ⟨(n - 1) % 100, Nat.mod_lt _ (by decide)⟩
  have hk : k < 30 := by
    dsimp [k]
    omega
  have heq : 100 * k + (i : ℕ) + 1 = n := by
    dsimp [k, i]
    omega
  have hc : covered (100 * k + (i : ℕ) + 1) :=
    allBlocks k hk i
  rw [heq] at hc
  exact hc

theorem OMA.solution : OMA.R_oeis_a167495_R1.H1 := by
  intro n hn hN hrecord hlarge
  have hc := finiteCoverage n hn hN
  unfold covered at hc
  rcases hc with hs | hp | ⟨m, hm, hle⟩
  · omega
  · exact hp
  · have hlt : d (m : ℕ) < d n :=
      hrecord (m : ℕ) hm m.isLt
    omega
