import OMAStatements.S_oeis_a356379
import Mathlib.Tactic

/-!
The row transition is injective and deletes its diagonal position. The value
2 stays in position zero. Each subsequent row first introduces three new values
at its right edge. The initial sequence of right-side moves settles an infinite
subsequence of each of these three residue classes.
-/
-- Credit: Agent codex, model gpt-6.2-sol.
namespace OMA.R_oeis_a356379_R1

open OMA.S_oeis_a356379

lemma step (n i : ℕ) : row (n+1) i = row n ((if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1)) := by
  simp only [row, pick]
  split <;> (try split) <;> rfl

theorem previous_ne (n i : ℕ) : (if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1) ≠ n := by
  split <;> (try split) <;> omega

theorem previous_injective (n : ℕ) : Function.Injective (fun i : ℕ => if i < 2*n then if i%2 = 0 then i/2 else n+1+i/2 else i+1) := by
  intro i j he
  by_cases hi : i < 2*n <;> by_cases hj : j < 2*n <;>
    by_cases hpi : i%2 = 0 <;> by_cases hpj : j%2 = 0 <;>
    simp [hi, hj, hpi, hpj] at he <;> omega

theorem row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro i j h; simp [row] at h; omega
  | succ n ih =>
    intro a b he
    rw [step, step] at he
    exact previous_injective n (ih he)

theorem expired_absent (n k i : ℕ) (hn : k < n) : row n i ≠ d k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases he : k = n
    · subst k
      intro h
      exact previous_ne n i (row_injective n h)
    · exact ih _ (by omega)

theorem diagonal_injective : Function.Injective d := by
  intro n k he
  obtain hn | rfl | hk := lt_trichotomy n k
  · exact False.elim (expired_absent k n k hn he.symm)
  · rfl
  · exact False.elim (expired_absent n k n hk he)

theorem two_at_zero (n : ℕ) : row (n+1) 0 = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [step, if_pos (show 0 < 2*(n+1) by omega)]
    simp only [Nat.zero_mod, if_true, Nat.zero_div]
    exact ih

theorem diagonal_ne_two (n : ℕ) : d n ≠ 2 := by
  cases n with
  | zero => decide
  | succ n =>
    intro he
    have h := row_injective (n+1) (he.trans (two_at_zero n).symm)
    omega

theorem tail (n i : ℕ) (hi : 2*n ≤ i) : row n i = i+n+1 := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    rw [step, if_neg (show ¬ i < 2*n by omega)]
    rw [ih (i+1) (by omega)]
    omega

theorem from_left {n p : ℕ} (hp : p < n) : row (n+1) (2*p) = row n p := by
  rw [step, if_pos (show 2*p < 2*n by omega),
    if_pos (show (2*p)%2 = 0 by omega), show (2*p)/2 = p by omega]

theorem from_right {n p : ℕ} (hp : n < p) (hm : p ≤ 2*n) :
    row (n+1) (2*(p-n)-1) = row n p := by
  rw [step, if_pos (show 2*(p-n)-1 < 2*n by omega),
    if_neg (show ¬ (2*(p-n)-1)%2 = 0 by omega),
    show n+1+(2*(p-n)-1)/2 = p by omega]

theorem birth (n δ : ℕ) (hn : 1 ≤ n) (hd : δ ≤ 2) :
    row n (2*n-δ) = 3*n+1-δ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [step, if_neg (show ¬ (2*(k+1)-δ) < 2*k by omega)]
  rw [tail k _ (by omega)]
  omega

private lemma pow_gap {t j : ℕ} (h : t ≤ j) : 2^t+(j-t) ≤ 2^j := by
  induction j with
  | zero =>
    have ht : t = 0 := by omega
    simp [ht]
  | succ j ih =>
    by_cases he : t = j+1
    · simp [he]
    have hprev := ih (by omega)
    have hpos : 0 < (2 : ℕ)^j := by positivity
    rw [pow_succ]
    omega

theorem boundary_first_run {δ j : ℕ} (hd : δ ≤ 2) (hj : 1 ≤ j) :
    let n := (δ+3)*2^j-j-3
    d (n+j) = 3*n+1-δ := by
  let K := δ+3
  let M := K*2^j
  let n := M-j-3
  change d (n+j) = 3*n+1-δ
  have hK : 3 ≤ K := by dsimp [K]; omega
  have gap {t : ℕ} (h : t ≤ j) : K*2^t+3*(j-t) ≤ M := by
    calc
      K*2^t+3*(j-t) ≤ K*2^t+K*(j-t) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hK) _
      _ = K*(2^t+(j-t)) := (Nat.mul_add ..).symm
      _ ≤ M := Nat.mul_le_mul_left K (pow_gap h)
  have hg := gap (t := 0) (by omega)
  simp at hg
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hM : M = n+j+3 := by dsimp [n]; omega
  let idx (t : ℕ) := 2*(n+t)+3-K*2^t
  have hbounds {t : ℕ} (ht : t ≤ j) : n+t ≤ idx t ∧ idx t ≤ 2*(n+t) := by
    have gg := gap ht
    have hp : 1 ≤ (2 : ℕ)^t := Nat.succ_le_of_lt (by positivity)
    have hlo := hK.trans (Nat.le_mul_of_pos_right K hp)
    dsimp [idx]
    omega
  have track (t : ℕ) (ht : t ≤ j) : row (n+t) (idx t) = 3*n+1-δ := by
    induction t with
    | zero =>
      have hi : idx 0 = 2*n-δ := by simp [idx, K]
      simpa only [Nat.add_zero, hi] using birth n δ hn hd
    | succ t ih =>
      have gg := gap (t := t) (by omega)
      have hlo : n+t < idx t := by dsimp [idx]; omega
      have hhi := (hbounds (t := t) (by omega)).2
      have hin : idx (t+1) = 2*(idx t-(n+t))-1 := by
        dsimp [idx]
        rw [pow_succ, ← Nat.mul_assoc]
        omega
      rw [show n+(t+1) = n+t+1 by omega, hin, from_right hlo hhi]
      exact ih (by omega)
  have hfinal : idx j = n+j := by change 2*(n+j)+3-M = n+j; omega
  simpa only [d, hfinal] using track j (by omega)


/-- The remaining values introduced at the rightmost new position, of the form 3n+1. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ j : ℕ, 1 ≤ j → n ≠ 3*2^j-j-3) → ∃ k, d k = row n (2*n)

/-- The remaining values introduced one position inward, of the form 3n. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ j : ℕ, 1 ≤ j → n ≠ 4*2^j-j-3) → ∃ k, d k = row n (2*n-1)

/-- The remaining values introduced two positions inward, of the form 3n-1. -/
def H3 : Prop := ∀ n : ℕ, 2 ≤ n →
  (∀ j : ℕ, 1 ≤ j → n ≠ 5*2^j-j-3) → ∃ k, d k = row n (2*n-2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a356379.main := by
  intro h0 h1 h2
  refine ⟨?_, diagonal_ne_two⟩
  intro m hm hm2
  have he : ∃ k, d k = m := by
    by_cases hm1 : m = 1
    · subst m
      exact ⟨0, rfl⟩
    let n := (m+1)/3
    let δ := 3*n+1-m
    have hn : 1 ≤ n := by dsimp [n]; omega
    have hd : δ ≤ 2 := by dsimp [δ, n]; omega
    have hval : 3*n+1-δ = m := by dsimp [δ, n]; omega
    by_cases hf : ∃ j : ℕ, 1 ≤ j ∧ n = (δ+3)*2^j-j-3
    · obtain ⟨j, hj, heq⟩ := hf
      have h := boundary_first_run hd hj
      dsimp only at h
      rw [← heq, hval] at h
      exact ⟨n+j, h⟩
    · have hh (j : ℕ) (hj : 1 ≤ j) : n ≠ (δ+3)*2^j-j-3 :=
        fun heq => hf ⟨j, hj, heq⟩
      have hb : row n (2*n-δ) = m := (birth n δ hn hd).trans hval
      have hex : ∃ k, d k = row n (2*n-δ) := by
        obtain hzero | hone | htwo : δ = 0 ∨ δ = 1 ∨ δ = 2 := by omega
        · simpa [hzero] using h0 n hn (by simpa [hzero] using hh)
        · simpa [hone] using h1 n hn (by simpa [hone] using hh)
        · have hnn : 2 ≤ n := by omega
          simpa [htwo] using h2 n hnn (by simpa [htwo] using hh)
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, hk.trans hb⟩
  obtain ⟨k, hk⟩ := he
  exact ⟨k, hk, fun j hj => diagonal_injective (hj.trans hk.symm)⟩

end OMA.R_oeis_a356379_R1
