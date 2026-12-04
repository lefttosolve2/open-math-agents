import OMAStatements.S_arxiv_2112_10140
import Mathlib

namespace OMA.P_arxiv_2112_10140

open OMA.S_arxiv_2112_10140

theorem solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  let a : ℕ → V := Nat.rec v (fun n prev => step A α n prev + b n)
  have ha0 : a 0 = v := rfl
  have ha_rec : ∀ n : ℕ, a (n + 1) = step A α n (a n) + b n := fun _ => rfl
  have hstep_per : ∀ n : ℕ, step A α (n + p) = step A α n := by
    intro n
    unfold step
    rw [Nat.cast_add, CharP.cast_eq_zero k p, add_zero]
  have hstep_mul : ∀ (q r : ℕ), step A α (q * p + r) = step A α r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * p + r = (q * p + r) + p by ring, hstep_per, ih]
  obtain ⟨N, hN⟩ := hb
  obtain ⟨m, hm⟩ := hnil
  have hhom : ∀ n : ℕ, N ≤ n → a (n + 1) = step A α n (a n) := by
    intro n hn
    rw [ha_rec, hN n hn, add_zero]
  have hblock_step : ∀ (q r : ℕ), N ≤ q * p → a (q * p + r) = transition A α r (a (q * p)) := by
    intro q r hq
    induction r with
    | zero => simp [transition]
    | succ r ih =>
      rw [show q * p + (r + 1) = (q * p + r) + 1 by ring, hhom (q * p + r) (by omega),
        hstep_mul q r, ih]
      rfl
  have hblock_iter : ∀ (q j : ℕ), N ≤ q * p →
      a ((q + j) * p) = (transition A α p ^ j) (a (q * p)) := by
    intro q j hq
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (q + (j + 1)) * p = (q + j) * p + p := by ring
      have hge : N ≤ (q + j) * p := hq.trans (Nat.mul_le_mul_right p (Nat.le_add_right q j))
      rw [h1, hblock_step (q + j) p hge, ih, pow_succ']
      rfl
  have ha_ev : eventuallyZero a := by
    have hq : N ≤ N * p := Nat.le_mul_of_pos_right N hp
    have hzero_start : a ((N + m) * p) = 0 := by
      rw [hblock_iter N m hq, hm]
      rfl
    refine ⟨(N + m) * p, fun n hn => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction d with
    | zero => simpa using hzero_start
    | succ d ih =>
      have hge : N ≤ (N + m) * p + d := by
        calc N ≤ N * p := hq
          _ ≤ (N + m) * p := Nat.mul_le_mul_right p (Nat.le_add_right N m)
          _ ≤ (N + m) * p + d := Nat.le_add_right _ _
      rw [show (N + m) * p + (d + 1) = ((N + m) * p + d) + 1 by ring,
        hhom _ hge, ih, map_zero]
  refine ⟨a, ⟨ha_ev, ha0, ha_rec⟩, ?_⟩
  rintro a' ⟨_, ha'0, ha'_rec⟩
  funext n
  induction n with
  | zero => exact ha'0.trans ha0.symm
  | succ n ih => rw [ha'_rec n, ha_rec n, ih]

end OMA.P_arxiv_2112_10140

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main :=
  OMA.P_arxiv_2112_10140.solution
