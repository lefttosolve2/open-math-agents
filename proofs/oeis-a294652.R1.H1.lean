import OMAReductions.R_oeis_a294652_R1

-- Step oeis-a294652.R1.H1: hypothesis H1 of reduction oeis-a294652.R1
-- Credit: @58trgrgy2s-oss
-- Direct computation: a fuelled digit-sum function (proved equal to (Nat.digits 10 n).sum) evaluated by
-- the kernel on 4^k - 1 for 446 < k <= 460.

namespace OMA.P_oeis_a294652_R1_H1

/-- Decimal digit sum with fuel (structural recursion, so the kernel evaluates it quickly). -/
def ds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else n % 10 + ds f (n / 10)

theorem ds_eq : ∀ f n, n < 10 ^ f → ds f n = (Nat.digits 10 n).sum
  | 0, n, h => by
    have : n = 0 := by rw [pow_zero] at h; omega
    subst this; rfl
  | f + 1, n, h => by
    by_cases hn : n = 0
    · subst hn; simp [ds]
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hn), List.sum_cons]
      simp only [ds, hn, if_false]
      rw [ds_eq f (n / 10) (by rw [pow_succ] at h; omega)]

theorem table : ∀ k < 461, 446 < k → ds 300 (4 ^ k - 1) < 3 * k := by decide +kernel

end OMA.P_oeis_a294652_R1_H1

theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k h1 h2
  have hb : 4 ^ k - 1 < 10 ^ 300 := by
    have : 4 ^ k ≤ 4 ^ 460 := Nat.pow_le_pow_right (by norm_num) h2
    have h3 : 4 ^ 460 < 10 ^ 300 := by decide +kernel
    omega
  unfold OMA.S_oeis_a294652.digsum
  rw [← OMA.P_oeis_a294652_R1_H1.ds_eq 300 _ hb]
  exact OMA.P_oeis_a294652_R1_H1.table k (by omega) h1

