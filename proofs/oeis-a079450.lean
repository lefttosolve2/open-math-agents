import OMAStatements.S_oeis_a079450
import Mathlib

/-!
# OEIS A079450: a(n+1) = 3 a(n) exactly at the greedy powers of 2/3

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2); the Lean text was written by
Codex from that proof sketch.

For `n ≥ 1`, `1 ≤ u n < 2`, so `⌊(3/2) u n⌋` is 1 or 2 and `a (n+1) = 3 a n` holds exactly when
`u n < 4/3`; call such `n` picked. Since `u n * 2^(n-1)` is an integer, `u n` is never `4/3`. The
quantity `R n = (2 - u (n+1)) * (2/3)^n` starts at 1 and drops by `(2/3)^n` exactly at the picked
`n`, which are exactly the `n` with `(2/3)^n ≤ R (n-1)`; moreover `0 < R n < (2/3)^n` for `n ≥ 1`.
So `R n` is 1 minus the sum of `(2/3)^k` over the picked `k ≤ n`, the list of picked `k ≤ n` is a
greedy list in the statement's sense, and conversely every greedy list is such a list.
-/

open OMA.S_oeis_a079450

namespace OMA.A079450Proof

abbrev x : ℚ := 2 / 3
abbrev picked (n : ℕ) := u n < 4 / 3

lemma bounds (n : ℕ) : 1 ≤ u (n + 1) ∧ u (n + 1) < 2 := by
  cases n with
  | zero => norm_num [u]
  | succ n =>
    rw [u]
    constructor <;> linarith [Int.fract_nonneg (3 / 2 * u (n + 1)),
      Int.fract_lt_one (3 / 2 * u (n + 1))]

lemma step (n : ℕ) : u (n + 2) = 3 / 2 * u (n + 1) - if picked (n + 1) then 0 else 1 := by
  have hr := bounds n
  rw [u, ← Int.self_sub_floor]
  split <;> rename_i h <;> unfold picked at h
  · rw [show ⌊3 / 2 * u (n + 1)⌋ = 1 from Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)]
    norm_num
  · rw [show ⌊3 / 2 * u (n + 1)⌋ = 2 from Int.floor_eq_iff.mpr (by constructor <;> norm_num <;> linarith)]
    push_cast
    ring

lemma dyadic (n : ℕ) : ∃ z : ℤ, u (n + 1) * (2 : ℚ) ^ n = z := by
  induction n with
  | zero => exact ⟨1, by norm_num [u]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    rw [step, pow_succ]
    split
    · exact ⟨3 * z, by push_cast; nlinarith⟩
    · exact ⟨3 * z - 2 ^ (n + 1), by push_cast; rw [pow_succ]; nlinarith⟩

lemma nonboundary (n : ℕ) : u (n + 1) ≠ 4 / 3 := by
  intro h
  obtain ⟨z, hz⟩ := dyadic n
  rw [h] at hz
  have hq : (2:ℚ) ^ (n + 2) = 3 * z := by rw [pow_add]; linarith
  have hd : (3:ℤ) ∣ 2 ^ (n + 2) := ⟨z, by exact_mod_cast hq⟩
  have := Int.Prime.dvd_pow Nat.prime_three hd
  norm_num at this

lemma triple (n : ℕ) : a (n + 2) = 3 * a (n + 1) ↔ picked (n + 1) := by
  simp only [a, Nat.add_sub_cancel, Nat.reduceSubDiff, step, pow_succ]
  have hp : 0 < (2:ℚ) ^ n := by positivity
  split <;> rename_i h <;> simp [h] <;> nlinarith

def R (n : ℕ) := (2 - u (n + 1)) * x ^ n

lemma xpow (n : ℕ) : 0 < x ^ n := by exact pow_pos (by norm_num [x]) n

lemma small (n : ℕ) : R (n + 1) < x ^ (n + 1) := by
  have hr := bounds n
  have hn := nonboundary n
  have hu : 2 - u (n + 2) < 1 := by
    rw [step]
    split <;> rename_i h <;> unfold picked at h <;> rcases lt_or_gt_of_ne hn with h' | h' <;> linarith
  simpa [R] using mul_lt_mul_of_pos_right hu (xpow (n + 1))

lemma remainder (n : ℕ) :
    R (n + 1) = if picked (n + 1) then R n - x ^ (n + 1) else R n := by
  simp only [R, step, pow_succ]
  split <;> dsimp [x] <;> ring

lemma fit (n : ℕ) : x ^ (n + 1) ≤ R n ↔ picked (n + 1) := by
  rw [R, pow_succ, mul_comm (x ^ n), mul_le_mul_iff_left₀ (xpow n)]
  unfold picked x
  have hn := nonboundary n
  constructor <;> intro h <;> rcases lt_or_gt_of_ne hn with h' | h' <;> linarith

def L : ℕ → List ℕ
  | 0 => []
  | n + 1 => if picked (n + 1) then L n ++ [n + 1] else L n

lemma member (n k : ℕ) : k ∈ L n ↔ 1 ≤ k ∧ k ≤ n ∧ picked k := by
  induction n with
  | zero => simp [L]; omega
  | succ n ih =>
    rw [L]
    split <;> simp only [List.mem_append, List.mem_singleton, ih] <;> grind

lemma total (n : ℕ) : ((L n).map fun j => x ^ j).sum = 1 - R n := by
  induction n with
  | zero => norm_num [L, R, u]
  | succ n ih =>
    rw [L, remainder]
    split <;> simp [*, List.map_append, List.sum_append]; ring

lemma later {m k : ℕ} (hk : 1 ≤ k) (hf : x ^ k ≤ R m) : m < k := by
  cases m with
  | zero => omega
  | succ m =>
    by_contra! h
    have := pow_le_pow_of_le_one (show 0 ≤ x by norm_num [x])
      (show x ≤ 1 by norm_num [x]) h
    linarith [small m]

lemma least_iff (n e : ℕ) :
    IsLeast {k : ℕ | 1 ≤ k ∧ ((L n).map fun j => x ^ j).sum + x ^ k ≤ 1} e ↔
    IsLeast {k : ℕ | 1 ≤ k ∧ x ^ k ≤ R n} e := by
  rw [total]
  simp_rw [show ∀ q : ℚ, 1 - R n + q ≤ 1 ↔ q ≤ R n by
    intro q; constructor <;> intro h <;> linarith]

lemma greedy (n : ℕ) : Greedy (L n) := by
  induction n with
  | zero => exact Greedy.nil
  | succ n ih =>
    rw [L]
    split
    · rename_i h
      apply Greedy.snoc _ _ ih
      apply (least_iff ..).mpr
      exact ⟨⟨by omega, (fit n).mpr h⟩, fun _ hk => later hk.1 hk.2⟩
    · exact ih

lemma next {m e : ℕ} (he : IsLeast {k : ℕ | 1 ≤ k ∧ x ^ k ≤ R m} e) :
    L e = L m ++ [e] := by
  obtain ⟨⟨hp, hf⟩, hmin⟩ := he
  have hme := later hp hf
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have stable (k : ℕ) (hk : m ≤ k) : k ≤ e → R k = R m ∧ L k = L m := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      intro hke
      obtain ⟨hr, hl⟩ := ih (by omega)
      have hn : ¬picked (k + 1) := by
        intro h
        have hfit := (fit k).mpr h
        rw [hr] at hfit
        have := hmin (show k + 1 ∈ _ from ⟨by omega, hfit⟩)
        omega
      simp [remainder, L, hn, hr, hl]
  obtain ⟨hr, hl⟩ := stable e (by omega) le_rfl
  rw [L, if_pos ((fit e).mp (by simpa only [hr] using hf)), hl]

lemma scanned {l : List ℕ} (h : Greedy l) : ∃ m, l = L m := by
  induction h with
  | nil => exact ⟨0, rfl⟩
  | snoc l e hl he ih =>
    obtain ⟨m, rfl⟩ := ih
    exact ⟨e, (next ((least_iff ..).mp he)).symm⟩

end OMA.A079450Proof

open OMA.A079450Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a079450.main := by
  rintro (_ | n) hn
  · omega
  rw [triple]
  constructor
  · exact fun h => ⟨_, greedy _, (member _ _).mpr ⟨hn, le_rfl, h⟩⟩
  · rintro ⟨l, hl, hm⟩
    obtain ⟨m, rfl⟩ := scanned hl
    exact ((member ..).mp hm).2.2
