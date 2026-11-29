import OMAStatements.S_oeis_a360145
import Mathlib

-- Problem: A360145: middle column of the reverse pyramid; Schott's conjectured formula
-- T(n, k) = 3^(k-1) * n - 2 * A132894(k-1).
-- Upstream: formal-conjectures statements/oeis-a360145.lean:0 (declaration OMA.S_oeis_a360145.main)
-- Credit: @npnelson (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Let `U m i` count the walks of length `m` with steps `-1, 0, 1` and displacement `i`, let
`V m i` be the total number of horizontal steps of those walks, and let `A m i` be the sum of
`|i + S|` over all walks `S` of length `m`. All three satisfy the three-term recurrence in `i`
(with source `U` for `V`), so the following hold by induction on `m`:

* `row n m i = 3 ^ m * n - A m i` while `|i| + m ≤ n`;
* the second difference of `A m` is `2 * U m`, hence `A (m + 1) 0 = 3 * A m 0 + 2 * U m 0`;
* `V m (d - 1) - V m (d + 1) = d * U m d`;
* (reflection) `walks m 0 = U m 0 + U m 1` and `walks m (h + 1) - walks m h = U m (h + 1) + U m (h + 2)`,
  and the same for `horizontal` with `V`; hence `b (m + 1) = 3 * b m + U m 0`.

So `A m 0 = 2 * b m`, and the formula is the first item at `i = 0`.
-/

namespace PyramidProof

open OMA.S_oeis_a360145

/-- Number of walks of length `m` with steps `-1, 0, 1` and displacement `i`. -/
def U : ℕ → ℤ → ℤ
  | 0, i => if i = 0 then 1 else 0
  | m + 1, i => U m (i - 1) + U m i + U m (i + 1)

/-- Total number of horizontal steps over those walks. -/
def V : ℕ → ℤ → ℤ
  | 0, _ => 0
  | m + 1, i => V m (i - 1) + V m i + V m (i + 1) + U m i

/-- Sum of `|i + S|` over all walks `S` of length `m`. -/
def A : ℕ → ℤ → ℤ
  | 0, i => (i.natAbs : ℤ)
  | m + 1, i => A m (i - 1) + A m i + A m (i + 1)

lemma U_neg (m : ℕ) : ∀ i : ℤ, U m (-i) = U m i := by
  induction m with
  | zero =>
    intro i
    simp [U]
  | succ m ih =>
    intro i
    simp only [U]
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, ih]
    ring

lemma V_neg (m : ℕ) : ∀ i : ℤ, V m (-i) = V m i := by
  induction m with
  | zero =>
    intro i
    simp [V]
  | succ m ih =>
    intro i
    simp only [V]
    rw [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring, ih, ih, ih, U_neg]
    ring

lemma VU (m : ℕ) : ∀ d : ℤ, V m (d - 1) - V m (d + 1) = d * U m d := by
  induction m with
  | zero =>
    intro d
    simp only [V, U]
    split_ifs with h
    · rw [h]
      ring
    · ring
  | succ m ih =>
    intro d
    simp only [V, U]
    have h1 := ih (d - 1)
    have h2 := ih d
    have h3 := ih (d + 1)
    have e1 : d - 1 + 1 = d := by ring
    have e2 : d + 1 - 1 = d := by ring
    rw [e1] at h1
    rw [e2] at h3
    rw [e1, e2]
    linear_combination h1 + h2 + h3

lemma walks_eq (m : ℕ) : (walks m 0 : ℤ) = U m 0 + U m 1 ∧
    ∀ h : ℕ, (walks m (h + 1) : ℤ) = walks m h + U m ((h : ℤ) + 1) + U m ((h : ℤ) + 2) := by
  induction m with
  | zero =>
    refine ⟨by simp [walks, U], fun h => ?_⟩
    have h1 : ((h : ℤ) + 1) ≠ 0 := by omega
    have h2 : ((h : ℤ) + 2) ≠ 0 := by omega
    simp [walks, U, h1, h2]
  | succ m ih =>
    obtain ⟨ih0, ihs⟩ := ih
    have s := U_neg m 1
    refine ⟨?_, fun h => ?_⟩
    · have e : walks (m + 1) 0 = walks m 0 + walks m 1 := rfl
      have h1 := ihs 0
      rw [e]
      simp only [U]
      push_cast
      norm_num at h1 ⊢
      linarith
    · rcases h with _ | h
      · have e1 : walks (m + 1) (0 + 1) = walks m 0 + walks m 1 + walks m 2 := rfl
        have e0 : walks (m + 1) 0 = walks m 0 + walks m 1 := rfl
        have h1 := ihs 0
        have h2 := ihs 1
        rw [e1, e0]
        simp only [U]
        push_cast
        norm_num at h1 h2 ⊢
        linarith
      · have e1 : walks (m + 1) (h + 1 + 1)
            = walks m (h + 1) + walks m (h + 2) + walks m (h + 3) := rfl
        have e0 : walks (m + 1) (h + 1) = walks m h + walks m (h + 1) + walks m (h + 2) := rfl
        have h1 := ihs h
        have h2 := ihs (h + 1)
        have h3 := ihs (h + 2)
        rw [e1, e0]
        simp only [U]
        push_cast at h1 h2 h3 ⊢
        ring_nf at h1 h2 h3 ⊢
        linarith

lemma horiz_eq (m : ℕ) : (horizontal m 0 : ℤ) = V m 0 + V m 1 ∧
    ∀ h : ℕ, (horizontal m (h + 1) : ℤ)
      = horizontal m h + V m ((h : ℤ) + 1) + V m ((h : ℤ) + 2) := by
  induction m with
  | zero =>
    refine ⟨by simp [horizontal, V], fun h => ?_⟩
    simp [horizontal, V]
  | succ m ih =>
    obtain ⟨ih0, ihs⟩ := ih
    obtain ⟨w0, ws⟩ := walks_eq m
    have s := V_neg m 1
    refine ⟨?_, fun h => ?_⟩
    · have e : horizontal (m + 1) 0 = horizontal m 0 + horizontal m 1 + walks m 0 := rfl
      have h1 := ihs 0
      rw [e]
      simp only [V]
      push_cast
      norm_num at h1 ⊢
      linarith
    · rcases h with _ | h
      · have e1 : horizontal (m + 1) (0 + 1)
            = horizontal m 0 + horizontal m 1 + horizontal m 2 + walks m 1 := rfl
        have e0 : horizontal (m + 1) 0 = horizontal m 0 + horizontal m 1 + walks m 0 := rfl
        have h1 := ihs 0
        have h2 := ihs 1
        have w1 := ws 0
        rw [e1, e0]
        simp only [V]
        push_cast
        norm_num at h1 h2 w1 ⊢
        linarith
      · have e1 : horizontal (m + 1) (h + 1 + 1)
            = horizontal m (h + 1) + horizontal m (h + 2) + horizontal m (h + 3)
              + walks m (h + 2) := rfl
        have e0 : horizontal (m + 1) (h + 1)
            = horizontal m h + horizontal m (h + 1) + horizontal m (h + 2) + walks m (h + 1) := rfl
        have h1 := ihs h
        have h2 := ihs (h + 1)
        have h3 := ihs (h + 2)
        have w1 := ws (h + 1)
        rw [e1, e0]
        simp only [V]
        push_cast at h1 h2 h3 w1 ⊢
        ring_nf at h1 h2 h3 w1 ⊢
        linarith

lemma b_succ (m : ℕ) : (b (m + 1) : ℤ) = 3 * b m + U m 0 := by
  unfold b
  obtain ⟨h0, hs⟩ := horiz_eq m
  obtain ⟨w0, -⟩ := walks_eq m
  have h1 := hs 0
  have e : horizontal (m + 1) 0 = horizontal m 0 + horizontal m 1 + walks m 0 := rfl
  have vu := VU m 1
  norm_num at h1 vu
  rw [e]
  push_cast
  linarith

lemma A_diff (m : ℕ) : ∀ i : ℤ, A m (i + 1) + A m (i - 1) - 2 * A m i = 2 * U m i := by
  induction m with
  | zero =>
    intro i
    simp only [A, U]
    split_ifs with h
    · subst h
      norm_num
    · omega
  | succ m ih =>
    intro i
    simp only [A, U]
    have h1 := ih (i - 1)
    have h2 := ih i
    have h3 := ih (i + 1)
    have e1 : i - 1 + 1 = i := by ring
    have e2 : i + 1 - 1 = i := by ring
    rw [e1] at h1
    rw [e2] at h3
    rw [e1, e2]
    linarith

lemma A_succ_zero (m : ℕ) : A (m + 1) 0 = 3 * A m 0 + 2 * U m 0 := by
  have h := A_diff m 0
  simp only [A]
  norm_num at h ⊢
  linarith

lemma A_b (m : ℕ) : A m 0 = 2 * (b m : ℤ) := by
  induction m with
  | zero => simp [A, b, horizontal]
  | succ m ih =>
    rw [A_succ_zero, b_succ, ih]
    ring

lemma row_eq (n m : ℕ) :
    ∀ i : ℤ, i.natAbs + m ≤ n → (row n m i : ℤ) = 3 ^ m * n - A m i := by
  induction m with
  | zero =>
    intro i hi
    simp only [row, A]
    rw [Nat.cast_sub (by omega)]
    ring
  | succ m ih =>
    intro i hi
    simp only [row, A]
    push_cast
    rw [ih (i - 1) (by omega), ih i (by omega), ih (i + 1) (by omega)]
    ring

end PyramidProof

theorem OMA.solution : type_of% @OMA.S_oeis_a360145.main := by
  intro n k hk hkn
  have h := PyramidProof.row_eq n (k - 1) 0 (by
    simp only [Int.natAbs_zero]
    omega)
  rw [PyramidProof.A_b] at h
  unfold OMA.S_oeis_a360145.T
  have h2 : (OMA.S_oeis_a360145.row n (k - 1) 0 : ℤ) + 2 * (OMA.S_oeis_a360145.b (k - 1) : ℤ)
      = 3 ^ (k - 1) * n := by linarith
  have h3 : OMA.S_oeis_a360145.row n (k - 1) 0 + 2 * OMA.S_oeis_a360145.b (k - 1)
      = 3 ^ (k - 1) * n := by exact_mod_cast h2
  exact Nat.eq_sub_of_add_eq h3
