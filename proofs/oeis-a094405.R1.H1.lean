import OMAReductions.R_oeis_a094405_R1
import Mathlib

/-! A finite growth test for the modular sum recurrence. The quotient bounds
force exponential growth of the gap to one of two adjacent lines. -/
namespace SeidovFiniteGrowth

open OMA.S_oeis_a094405

/-- An integer model of the partial sum immediately before index n. -/
structure Orbit where
  x : ℕ → ℤ
  q : ℕ → ℤ
  nonneg : ∀ n, 0 ≤ x n
  lo : ∀ n, 2 ≤ n → q n * n ≤ x n
  hi : ∀ n, 2 ≤ n → x n < (q n + 1) * n
  next : ∀ n, 2 ≤ n → x (n + 1) = 2 * x n - q n * n

namespace Orbit

variable (o : Orbit)

private lemma q_le {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (h : o.x n < (a + 1) * n) : o.q n ≤ a := by
  by_contra! hc
  have w := mul_le_mul_of_nonneg_right (show a + 1 ≤ o.q n by omega)
    (show 0 ≤ (n : ℤ) by positivity)
  linarith [o.lo n hn]

private lemma le_q {n : ℕ} (hn : 2 ≤ n) {a : ℤ}
    (h : a * n ≤ o.x n) : a ≤ o.q n := by
  by_contra! hc
  have w := mul_le_mul_of_nonneg_right (show o.q n + 1 ≤ a by omega)
    (show 0 ≤ (n : ℤ) by positivity)
  linarith [o.hi n hn]

/-- Once the sum crosses the line at a sufficiently late index, it stays above it. -/
lemma barrier {n k : ℕ} (hn : 2 ≤ n) (hk : 2*k ≤ n)
    (h : (k : ℤ) * (n+1) ≤ o.x n) : (k : ℤ) * ((n+1 : ℕ)+1) ≤ o.x (n+1) := by
  have en := o.next n hn
  have enon : 0 ≤ (n : ℤ) := by positivity
  have hk' : 2*(k : ℤ) ≤ n := by exact_mod_cast hk
  push_cast
  by_cases hq : o.q n ≤ k
  · have w := mul_le_mul_of_nonneg_right hq enon
    linarith
  · have w := mul_le_mul_of_nonneg_right (show (k : ℤ)+1 ≤ o.q n by omega) enon
    linarith [o.lo n hn]

/-- A nonzero integer gap that doubles for L steps is at least 2^L. -/
private lemma doubles {f : ℕ → ℤ} {s L : ℕ} (positive : 1 ≤ f s)
    (inc : ∀ j < L, 2*f (s+j) ≤ f (s+j+1)) : (2 : ℤ)^L ≤ f (s+L) := by
  have grow (j : ℕ) (hj : j ≤ L) : (2 : ℤ)^j ≤ f (s+j) := by
    induction j with
    | zero => simpa using positive
    | succ j ih =>
      have a := ih (by omega)
      have b := inc j (by omega)
      rw [pow_succ, Nat.add_succ]
      linarith
  exact grow L le_rfl

/-- An orbit strictly above the k-line must cross the next line within
2L+1 steps whenever 2^L exceeds the final index plus one. -/
theorem finite_escape (i k L : ℕ) (late : 4*(k+1)+2 ≤ i)
    (window : i+2*L+2 < 2^L) (above : (k : ℤ)*(i+1) < o.x i) :
    ∃ n, i ≤ n ∧ n ≤ i+2*L+1 ∧ ((k : ℤ)+1)*(n+1) ≤ o.x n := by
  by_contra! avoid
  let K : ℤ := (k : ℤ)+1
  let d (n : ℕ) : ℤ := K*(n+1)-o.x n
  let b (n : ℕ) : ℤ := o.x n-(k : ℤ)*(n+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have huge : (i : ℤ)+2*(L : ℤ)+2 < (2 : ℤ)^L := by exact_mod_cast window
  have late' : 4*K+2 ≤ (i : ℤ) := by dsimp [K]; exact_mod_cast late
  have pos (n : ℕ) (lo : i ≤ n) (hi : n ≤ i+2*L+1) : 0 < d n := by
    have h := avoid n lo hi
    dsimp [d,K]
    omega
  have update (n : ℕ) (lo : i ≤ n) :
      d (n+1) = 2*d n+(o.q n-K)*n := by
    dsimp [d]
    rw [o.next n (by omega)]
    ring
  have band (n : ℕ) (lo : i ≤ n) (hi : n ≤ i+2*L) (small : d n ≤ 2*K) :
      d (n+1) = 2*d n ∧ d (n+1) ≤ 2*K := by
    have dn := pos n lo (by omega)
    have dn' := pos (n+1) (by omega) (by omega)
    have hin : (i : ℤ) ≤ n := by exact_mod_cast lo
    have ed := update n lo
    have ex : d n = K*((n : ℤ)+1)-o.x n := rfl
    have hn : 2 ≤ n := by omega
    have small' : d n ≤ K := by
      by_contra! big
      have q := o.q_le hn (a := K-1) (by linarith)
      have w := mul_le_mul_of_nonneg_right q (show 0 ≤ (n : ℤ) by positivity)
      linarith
    have eq : o.q n = K := le_antisymm (o.q_le hn (by linarith)) (o.le_q hn (by linarith))
    rw [eq, sub_self, zero_mul, add_zero] at ed
    exact ⟨ed,by omega⟩
  have far (s : ℕ) (lo : i ≤ s) (hi : s ≤ i+L) : 2*K < d s := by
    by_contra! small
    have stay (j : ℕ) (hj : j ≤ L) : d (s+j) ≤ 2*K := by
      induction j with
      | zero => simpa using small
      | succ j ih =>
        exact (band (s+j) (by omega) (by omega) (ih (by omega))).2
    have dbl := doubles (f := d) (s := s) (L := L) (by have := pos s lo (by omega); omega)
      (fun j hj => (band (s+j) (by omega) (by omega) (stay j (by omega))).1.ge)
    have := stay L le_rfl
    have hL : 0 ≤ (L : ℤ) := by positivity
    omega
  have start : 1 ≤ b i := by dsimp [b]; omega
  have dbl := doubles (f := b) (s := i) (L := L) start (by
    intro j hj
    let n := i+j
    have lo : i ≤ n := by dsimp [n]; omega
    have df := far n lo (by dsimp [n]; omega)
    dsimp [d] at df
    have q : o.q n ≤ k := o.q_le (by omega) (by change o.x n < K*n; linarith)
    have w := mul_le_mul_of_nonneg_right q (show 0 ≤ (n : ℤ) by positivity)
    change 2*b n ≤ b (n+1)
    dsimp [b]
    rw [o.next n (by omega)]
    linarith)
  have cap := avoid (i+L) (by omega) (by omega)
  dsimp [b] at dbl
  simp only [Nat.cast_add] at cap dbl
  have hL : 0 ≤ (L : ℤ) := by positivity
  linarith

private lemma held_after {k s : ℕ} (hs : 2 ≤ s) (hk : 2*k ≤ s)
    (h : (k : ℤ)*(s+1) ≤ o.x s) (n : ℕ) (hn : s ≤ n) :
    (k : ℤ)*(n+1) ≤ o.x n := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact o.barrier (by omega) (by omega) ih

/-- Count how many successive lines an unlocked orbit has to cross in [B,2B]. -/
private theorem staircase {B L J : ℕ}
    (avoid : ∀ t, B ≤ t → t ≤ 2*B → ∀ k : ℕ, k < t → o.x t ≠ (k : ℤ)*(t+1))
    (height : 4*(J+1)+2 ≤ B) (budget : J*(2*L+1) ≤ B)
    (room : 2*B+2*L+2 < 2^L) (n : ℕ) (hn : 2*B ≤ n) :
    (J : ℤ)*(n+1) ≤ o.x n := by
  let W := 2*L+1
  have climb (j : ℕ) (hj : j ≤ J) :
      (j : ℤ)*((B+j*W : ℕ)+1) ≤ o.x (B+j*W) := by
    induction j with
    | zero => simpa using o.nonneg B
    | succ j ih =>
      let t := B+j*W
      have ht : 4*(j+1)+2 ≤ t := by dsimp [t]; omega
      have cost : j*W ≤ J*W := Nat.mul_le_mul_right W (by omega)
      have ts : t ≤ 2*B := by change J*W ≤ B at budget; dsimp [t]; omega
      have weak := ih (by omega)
      change (j : ℤ)*(t+1) ≤ o.x t at weak
      have strong : (j : ℤ)*(t+1) < o.x t := lt_of_le_of_ne weak
        (fun eq => avoid t (by dsimp [t]; omega) ts j (by omega) eq.symm)
      obtain ⟨u,hu,hu',rise⟩ := o.finite_escape t j L ht (by omega) strong
      have stop : B+(j+1)*W = t+2*L+1 := by dsimp [t,W]; ring
      rw [stop, Nat.cast_succ]
      exact o.held_after (s := u) (k := j+1) (by omega) (by omega) (by exact_mod_cast rise)
        _ (by omega)
  have point := climb J le_rfl
  change J*W ≤ B at budget
  exact o.held_after (by omega) (by omega) point n (by omega)

/-- A uniform growth bound that applies from index 32 onward to any unlocked orbit. -/
theorem logarithmic_lower_bound (n : ℕ) (hn : 32 ≤ n)
    (avoid : ∀ t, n/2 ≤ t → t ≤ n → ∀ k : ℕ, k < t → o.x t ≠ (k : ℤ)*(t+1)) :
    let B := n/2
    ((B/(2*B.log2+9) : ℕ) : ℤ)*(n+1) ≤ o.x n := by
  let B := n/2
  let L := B.log2+4
  let J := B/(2*L+1)
  have hB : 16 ≤ B := by dsimp [B]; omega
  have budget : J*(2*L+1) ≤ B := Nat.div_mul_le_self ..
  have width : 8 ≤ 2*L+1 := by dsimp [L]; omega
  have cost := Nat.mul_le_mul_left J width
  have hJ : 4*(J+1)+2 ≤ B := by omega
  have big := Nat.lt_log2_self (n := B)
  have logsmall := Nat.log2_le_self B
  have pw : 2^L = 2^(B.log2+1)*8 := by
    change 2^((B.log2+1)+3) = _
    rw [pow_add]
    rfl
  have room : 2*B+2*L+2 < 2^L := by rw [pw]; dsimp [L]; omega
  have bound := o.staircase (B := B) (J := J) (L := L)
    (fun t ht hu k hk => avoid t ht (by dsimp [B] at hu; omega) k hk) hJ budget room n (by dsimp [B]; omega)
  have width_eq : 2*L+1 = 2*B.log2+9 := by dsimp [L]; omega
  dsimp only [J] at bound
  rw [width_eq] at bound
  exact bound

end Orbit

/-- The sum of terms at indices strictly before n. -/
def prior (m n : ℕ) : ℕ := (step m (n-1)).2

private theorem term_mod (m n : ℕ) (hn : 2 ≤ n) : seq m n = prior m n % n := by
  match n with
  | 0 | 1 => omega
  | n+2 => rfl

private theorem prior_succ (m n : ℕ) (hn : 2 ≤ n) :
    prior m (n+1) = prior m n + seq m n := by
  match n with
  | 0 | 1 => omega
  | n+2 => rfl

private def actual (m : ℕ) : Orbit where
  x n := prior m n
  q n := prior m n / n
  nonneg n := by positivity
  lo n hn := by
    change ((prior m n / n : ℕ) : ℤ) * n ≤ ↑(prior m n)
    exact_mod_cast Nat.div_mul_le_self (prior m n) n
  hi n hn := by
    change (prior m n : ℤ) < ((↑(prior m n / n) : ℤ)+1)*n
    have h := Nat.mod_add_div (prior m n) n
    have h' := Nat.mod_lt (prior m n) (show 0 < n by omega)
    have e : prior m n < (prior m n / n + 1)*n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (prior m n / n)]
      omega
    exact_mod_cast e
  next n hn := by
    change (prior m (n+1) : ℤ) = 2*↑(prior m n) - (↑(prior m n / n) : ℤ)*n
    rw [prior_succ m n hn, term_mod m n hn]
    have h : ((prior m n % n : ℕ) : ℤ) + (n : ℤ)*(↑(prior m n / n) : ℤ) = ↑(prior m n) := by
      exact_mod_cast Nat.mod_add_div (prior m n) n
    rw [Nat.cast_add]
    linarith

/-- Falling below the bound forces an exact fixed-line hit in the observed block. -/
theorem finite_hit (m n : ℕ) (hn : 32 ≤ n)
    (small : prior m n < (n/2/(2*(n/2).log2+9))*(n+1)) :
    ∃ t, n/2 ≤ t ∧ t ≤ n ∧ ∃ k < t, prior m t = k*(t+1) := by
  by_contra! avoid
  have bound := (actual m).logarithmic_lower_bound n hn (by
    intro t ht hu k hk eq
    apply avoid t ht hu k hk
    change (prior m t : ℤ) = (k : ℤ)*(t+1) at eq
    exact_mod_cast eq)
  change (↑(n/2/(2*(n/2).log2+9)) : ℤ)*(n+1) ≤ (prior m n : ℤ) at bound
  exact (not_lt_of_ge (show (n/2/(2*(n/2).log2+9))*(n+1) ≤ prior m n by exact_mod_cast bound)) small

end SeidovFiniteGrowth

theorem OMA.solution : OMA.R_oeis_a094405_R1.H1 := SeidovFiniteGrowth.finite_hit
