import OMAStatements.S_arxiv_1910_02271
import Mathlib

/-!
Proof of arxiv-1910.02271. `R_{n,ν}(-x) = (-1)^n R_{n,ν}(x)` by two-step induction. The Lommel
polynomials also satisfy the recurrence in the other direction,
`R_{n+2,ν} = (2ν/x) R_{n+1,ν+1} - R_{n,ν+2}` (two-step induction, using the defining
recurrence at `ν + 1` and `ν + 2`). With it, `(-1)^n R_{n,ν} = R_{n,1-n-ν}` follows by
two-step induction: `1 - (n+2) - ν + 1 = 1 - (n+1) - ν` and `+ 2` gives `1 - n - ν`.
The statement for `Q` is the case `ν = (1 - n - n z)/2`, since `1 - n - ν = (1 - n + n z)/2`.
No step divides by `x`, so `x ≠ 0` is not needed.
-/

open OMA.S_arxiv_1910_02271

namespace OMA.P_arxiv_1910_02271

theorem Rss (n : ℕ) (ν x : ℂ) :
    R (n + 2) ν x = 2 * (ν + (n + 1 : ℂ)) / x * R (n + 1) ν x - R n ν x := by
  rw [R]; push_cast; ring

theorem R0 (ν x : ℂ) : R 0 ν x = 1 := by rw [R]

theorem R1 (ν x : ℂ) : R 1 ν x = 2 * ν / x := by rw [R]

theorem neg_pair (x : ℂ) : ∀ n : ℕ, (∀ ν, R n ν (-x) = (-1) ^ n * R n ν x) ∧
    (∀ ν, R (n + 1) ν (-x) = (-1) ^ (n + 1) * R (n + 1) ν x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ν => by rw [R0, R0]; ring, fun ν => ?_⟩
    rw [zero_add, R1, R1, div_neg]; ring
  | succ n ih =>
    refine ⟨ih.2, fun ν => ?_⟩
    rw [Rss, Rss, ih.2 ν, ih.1 ν, div_neg]
    push_cast
    ring

/-- The recurrence in the other direction. -/
theorem dual_pair (x : ℂ) : ∀ n : ℕ,
    (∀ ν, R (n + 2) ν x = 2 * ν / x * R (n + 1) (ν + 1) x - R n (ν + 2) x) ∧
    (∀ ν, R (n + 3) ν x = 2 * ν / x * R (n + 2) (ν + 1) x - R (n + 1) (ν + 2) x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ν => ?_, fun ν => ?_⟩
    · rw [Rss]; simp only [zero_add, R1, R0]; push_cast; ring
    · have e1 : R 3 ν x = 2 * (ν + 2) / x * R 2 ν x - R 1 ν x := by
        rw [Rss]; push_cast; ring
      have e2 : R 2 ν x = 2 * (ν + 1) / x * R 1 ν x - R 0 ν x := by
        rw [Rss]; push_cast; ring
      have e3 : R 2 (ν + 1) x = 2 * (ν + 1 + 1) / x * R 1 (ν + 1) x - R 0 (ν + 1) x := by
        rw [Rss]; push_cast; ring
      rw [e1, e2, e3]; simp only [zero_add, R1, R0]
      ring
  | succ n ih =>
    refine ⟨ih.2, fun ν => ?_⟩
    have e1 : R (n + 4) ν x = 2 * (ν + (n + 3 : ℂ)) / x * R (n + 3) ν x - R (n + 2) ν x := by
      have := Rss (n + 2) ν x; push_cast at this; rw [this]; ring
    have e2 := ih.2 ν
    have e3 := ih.1 ν
    have e4 : R (n + 3) (ν + 1) x =
        2 * (ν + 1 + (n + 2 : ℂ)) / x * R (n + 2) (ν + 1) x - R (n + 1) (ν + 1) x := by
      have := Rss (n + 1) (ν + 1) x; push_cast at this; rw [this]; ring
    have e5 : R (n + 2) (ν + 2) x =
        2 * (ν + 2 + (n + 1 : ℂ)) / x * R (n + 1) (ν + 2) x - R n (ν + 2) x := Rss n (ν + 2) x
    show R (n + 4) ν x = 2 * ν / x * R (n + 3) (ν + 1) x - R (n + 2) (ν + 2) x
    rw [e1, e2, e3, e4, e5]
    ring

theorem refl_pair (x : ℂ) : ∀ n : ℕ,
    (∀ ν, (-1) ^ n * R n ν x = R n (1 - n - ν) x) ∧
    (∀ ν, (-1) ^ (n + 1) * R (n + 1) ν x = R (n + 1) (1 - (n + 1 : ℕ) - ν) x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun ν => by rw [R0, R0]; ring, fun ν => ?_⟩
    rw [R1, R1]; push_cast; ring
  | succ n ih =>
    refine ⟨fun ν => ih.2 ν, fun ν => ?_⟩
    have hd := (dual_pair x n).1 (1 - ((n + 1 + 1 : ℕ) : ℂ) - ν)
    have h1 := ih.2 ν
    have h0 := ih.1 ν
    have a1 : 1 - ((n + 1 + 1 : ℕ) : ℂ) - ν + 1 = 1 - ((n + 1 : ℕ) : ℂ) - ν := by push_cast; ring
    have a2 : 1 - ((n + 1 + 1 : ℕ) : ℂ) - ν + 2 = 1 - (n : ℂ) - ν := by push_cast; ring
    rw [a1, a2, ← h1, ← h0] at hd
    show (-1) ^ (n + 2) * R (n + 2) ν x = R (n + 2) (1 - ((n + 1 + 1 : ℕ) : ℂ) - ν) x
    rw [hd, Rss]
    push_cast
    ring

end OMA.P_arxiv_1910_02271

open OMA.P_arxiv_1910_02271 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_02271.main := by
  intro n
  refine ⟨fun ν x _ => ⟨(neg_pair x n).1 ν, (refl_pair x n).1 ν⟩, fun α _ z => ?_⟩
  unfold Q
  rw [(refl_pair _ n).1]
  congr 1
  ring
