import OMAReductions.R_oeis_a264811_R1
import Mathlib

open OMA.S_oeis_a264811

private def dropFound (bound : ℕ) (s : ℕ × Bool) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let t := step s
    decide (t.1 = 1 ∨ (0 < t.1 ∧ t.1 < bound)) || dropFound bound t fuel

private theorem dropSound (bound fuel : ℕ) (s : ℕ × Bool)
    (h : dropFound bound s fuel = true) :
    ∃ k > 0, let z := (step^[k]) s; z.1 = 1 ∨ (0 < z.1 ∧ z.1 < bound) := by
  induction fuel generalizing s with
  | zero => simp [dropFound] at h
  | succ fuel ih =>
    rw [dropFound, Bool.or_eq_true_iff] at h
    rcases h with hit | rest
    · refine ⟨1, by decide, ?_⟩
      simpa only [Function.iterate_one] using of_decide_eq_true hit
    · obtain ⟨k, hk, hs⟩ := ih (step s) rest
      refine ⟨k + 1, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hs

private def exceptional (n : ℕ) (b : Bool) : Bool :=
  decide ((n = 1 ∧ b = true) ∨ (n = 3 ∧ b = false) ∨ (n = 5 ∧ b = true) ∨ n = 7)

private theorem exceptionalCycles {n : ℕ} {b : Bool} (h : exceptional n b = true) :
    ∃ N T : ℕ, 0 < T ∧ (step^[N + T]) (n, b) = (step^[N]) (n, b) := by
  unfold exceptional at h
  rcases of_decide_eq_true h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · exact ⟨3, 6, by decide, by decide +kernel⟩
  · exact ⟨1, 6, by decide, by decide +kernel⟩
  · exact ⟨0, 6, by decide, by decide +kernel⟩
  · cases b
    · exact ⟨0, 6, by decide, by decide +kernel⟩
    · exact ⟨0, 6, by decide, by decide +kernel⟩

private def checkSeed (n : ℕ) (phase : Bool) : Bool :=
  exceptional n phase || dropFound n (n, phase) 12000

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem checkBlocks (b : Fin 100) : ∀ j : Fin 100, ∀ phase : Bool,
    checkSeed (100 * b.val + j.val + 1) phase = true := by
  fin_cases b <;> decide +kernel

private theorem seedCertificate (n : ℕ) (b : Bool) (hn : 0 < n) (hN : n ≤ 10000) :
    (∃ k > 0, let z := (step^[k]) (n, b); z.1 = 1 ∨ (0 < z.1 ∧ z.1 < n)) ∨
      ∃ N T : ℕ, 0 < T ∧ (step^[N + T]) (n, b) = (step^[N]) (n, b) := by
  let q : Fin 100 := ⟨(n - 1) / 100, by omega⟩
  let r : Fin 100 := ⟨(n - 1) % 100, Nat.mod_lt _ (by decide)⟩
  have h := checkBlocks q r b
  have hnr : 100 * q.val + r.val + 1 = n := by dsimp [q, r]; omega
  rw [hnr, checkSeed, Bool.or_eq_true_iff] at h
  rcases h with cycle | drop
  · exact Or.inr (exceptionalCycles cycle)
  · exact Or.inl (dropSound n 12000 (n, b) drop)


private theorem a264811_finish
    (seedCertificate : ∀ (n : ℕ) (b : Bool), 0 < n → n ≤ 10000 →
      (∃ k : ℕ, 0 < k ∧
        let z := (OMA.S_oeis_a264811.step^[k]) (n, b)
        z.1 = 1 ∨ (0 < z.1 ∧ z.1 < n)) ∨
      ∃ N T : ℕ, 0 < T ∧ (OMA.S_oeis_a264811.step^[N + T]) (n, b) =
        (OMA.S_oeis_a264811.step^[N]) (n, b)) : OMA.R_oeis_a264811_R1.H1 := by
  let step := OMA.S_oeis_a264811.step
  let Good (s : ℕ × Bool) : Prop :=
    (∃ k : ℕ, 0 < k ∧ ((step^[k]) s).1 = 1) ∨
    ∃ N T : ℕ, 0 < T ∧ ∀ k ≥ N, (step^[k + T]) s = (step^[k]) s
  have shift (s : ℕ × Bool) (k : ℕ) (hs : Good ((step^[k]) s)) : Good s := by
    rcases hs with ⟨j, hj, hj1⟩ | ⟨N, T, hT, hper⟩
    · refine Or.inl ⟨j + k, by omega, ?_⟩
      simpa only [Function.iterate_add_apply] using hj1
    · refine Or.inr ⟨N + k, T, hT, ?_⟩
      intro j hj
      calc
        (step^[j + T]) s = (step^[j - k + T]) ((step^[k]) s) := by
          rw [← Function.iterate_add_apply, show j - k + T + k = j + T by omega]
        _ = (step^[j - k]) ((step^[k]) s) := hper (j - k) (by omega)
        _ = (step^[j]) s := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : k ≤ j)]
  have period (s : ℕ × Bool) (N T : ℕ) (hT : 0 < T)
      (heq : (step^[N + T]) s = (step^[N]) s) : Good s := by
    refine Or.inr ⟨N, T, hT, ?_⟩
    intro k hk
    simpa only [← Function.iterate_add_apply, show k - N + (N + T) = k + T by omega,
      Nat.sub_add_cancel hk] using congrArg (step^[k - N]) heq
  have good (n : ℕ) : ∀ b : Bool, 0 < n → n ≤ 10000 → Good (n, b) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hn hN
      rcases seedCertificate n b hn hN with ⟨k, hk, hout⟩ | ⟨N, T, hT, heq⟩
      · let z := (step^[k]) (n, b)
        change z.1 = 1 ∨ (0 < z.1 ∧ z.1 < n) at hout
        rcases hout with h1 | ⟨hz, hlt⟩
        · exact Or.inl ⟨k, hk, h1⟩
        · apply shift (n, b) k
          exact ih z.1 hlt z.2 hz (hlt.le.trans hN)
      · exact period (n, b) N T hT heq
  intro n hn hN
  rcases good n false hn hN with ⟨k, hk, h1⟩ | ⟨N, T, hT, hper⟩
  · exact Or.inl ⟨k, hk, h1⟩
  · exact Or.inr ⟨N, T, hT, fun k hk => congrArg Prod.fst (hper k hk)⟩


theorem OMA.solution : OMA.R_oeis_a264811_R1.H1 := a264811_finish seedCertificate
