import OMAStatements.S_mo_471767
import Mathlib

/-!
Any a satisfying the recurrence equals the fuel-based evaluation aC of the recurrence (strong
induction, using the decomposition n = 2^m (2k+1) computed by dec and 2^j k < n for j <= m);
then b n = aC (n + 1) n is checked by kernel evaluation for all n < 256.
-/

namespace OMA.Q471767

open OMA.S_mo_471767

/-- n = 2^m (2k+1) as the pair (m, k), by repeated halving (fuel f). -/
def dec : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | f + 1, n => if n % 2 = 0 then ((dec f (n / 2)).1 + 1, (dec f (n / 2)).2) else (0, n / 2)

theorem dec_spec : ∀ f n, 0 < n → n ≤ f → n = 2 ^ (dec f n).1 * (2 * (dec f n).2 + 1) := by
  intro f
  induction f with
  | zero => intro n h1 h2; omega
  | succ f ih =>
    intro n h1 h2
    unfold dec
    split_ifs with h
    · have := ih (n / 2) (by omega) (by omega)
      simp only
      rw [pow_succ]
      calc n = 2 * (n / 2) := by omega
        _ = 2 * (2 ^ (dec f (n / 2)).1 * (2 * (dec f (n / 2)).2 + 1)) := by rw [← this]
        _ = 2 ^ (dec f (n / 2)).1 * 2 * (2 * (dec f (n / 2)).2 + 1) := by ring
    · simp only [pow_zero, one_mul]
      omega

/-- The recurrence evaluated with fuel f. -/
def aC : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 1 else
      ∑ j ∈ Finset.range ((dec n n).1 + 1),
        (((dec n n).1 + 1).choose j : ℤ) * aC f (2 ^ j * (dec n n).2)

theorem aC_eq (a : ℕ → ℤ) (h0 : a 0 = 1)
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), ((m + 1).choose j : ℤ) * a (2 ^ j * k)) :
    ∀ n f, n < f → aC f n = a n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    unfold aC
    split_ifs with hn
    · rw [hn, h0]
    · have hd := dec_spec n n (by omega) le_rfl
      have hr := hrec (dec n n).1 (dec n n).2
      rw [← hd] at hr
      rw [hr]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      have hpow : 2 ^ j ≤ 2 ^ (dec n n).1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 0 < 2 ^ (dec n n).1 := by positivity
      have h1 : 2 ^ j * (dec n n).2 ≤ 2 ^ (dec n n).1 * (dec n n).2 :=
        Nat.mul_le_mul_right _ hpow
      have h2 : 2 ^ (dec n n).1 * (dec n n).2 < 2 ^ (dec n n).1 * (2 * (dec n n).2 + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      have hlt : 2 ^ j * (dec n n).2 < n := by omega
      rw [ih _ hlt f' (by omega)]

theorem comp : ∀ n ∈ Finset.range 256, b n = aC (n + 1) n := by
  decide +kernel

end OMA.Q471767

theorem OMA.solution : type_of% @OMA.S_mo_471767.main := by
  intro a h0 hrec n hn
  rw [OMA.Q471767.comp n (Finset.mem_range.mpr hn),
    OMA.Q471767.aC_eq a h0 hrec n (n + 1) (by omega)]
