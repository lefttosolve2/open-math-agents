import OMAStatements.S_mo_457091
import Mathlib

namespace MO457091

open OMA.S_mo_457091

def valsList : List ℕ := [0,1,2,1,2,1,1,1,1,2,2,2,2,2,2,2,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2,1,1,2,1,1,2,2,2,1,1,2]

def vals (k : ℕ) : ℕ := valsList.getD k 0

def Sv : ℕ → ℚ
  | 0 => 0
  | n + 1 => Sv n + (if n = 0 then 0 else (-1) ^ (n - 1) * (vals n : ℚ) / n)

def good (n : ℕ) : Prop :=
  0 < vals n ∧ 0 ≤ (-1) ^ (n - 1) * Sv n + (vals n : ℚ) / n ∧
    (vals n = 1 ∨ (-1) ^ (n - 1) * Sv n + ((vals n : ℚ) - 1) / n < 0)

instance (n : ℕ) : Decidable (good n) := by unfold good; infer_instance

theorem good_a : ∀ n < 51, 2 ≤ n → good n := by decide +kernel
theorem good_b : ∀ n < 101, 51 ≤ n → good n := by decide +kernel
theorem good_c : ∀ n < 151, 101 ≤ n → good n := by decide +kernel
theorem good_d : ∀ n < 201, 151 ≤ n → good n := by decide +kernel

theorem good_all (n : ℕ) (h2 : 2 ≤ n) (h : n ≤ 200) : good n := by
  rcases Nat.lt_or_ge n 51 with h1 | h1
  · exact good_a n h1 h2
  rcases Nat.lt_or_ge n 101 with h3 | h3
  · exact good_b n h3 h1
  rcases Nat.lt_or_ge n 151 with h4 | h4
  · exact good_c n h4 h3
  · exact good_d n (by omega) h4

theorem S_eq (u : ℕ → ℕ) : ∀ n, (∀ k, 1 ≤ k → k < n → u k = vals k) → S u n = Sv n := by
  intro n
  induction n with
  | zero => intro _; simp [S, Sv]
  | succ n ih =>
    intro h
    rw [Sv]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [S, Sv]
    · rw [← ih (fun k hk1 hk2 => h k hk1 (by omega))]
      simp only [S]
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), if_neg (by omega), h n (by omega) (by omega)]

theorem word_check : (List.range' 51 150).map vals =
    ((([0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 3)).map word).flatten).take 150 := by
  decide +kernel

theorem chain_check : ([0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1] : List (Fin 3)).IsChain Next := by
  decide

theorem u_eq (u : ℕ → ℕ) (h1 : u 1 = 1)
    (hu : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) :
    ∀ n, 1 ≤ n → n ≤ 200 → u n = vals n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hn2
    rcases Nat.lt_or_ge n 2 with hlt | hge
    · have : n = 1 := by omega
      subst this; rw [h1]; rfl
    have hS : S u n = Sv n := S_eq u n (fun k hk1 hk2 => ih k hk2 hk1 (by omega))
    obtain ⟨gpos, gmem, gmin⟩ := good_all n hge hn2
    have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
    have hL : IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (vals n) := by
      refine ⟨⟨gpos, ?_⟩, ?_⟩
      · unfold Cond; rw [hS]; exact gmem
      · rintro m ⟨hm0, hm⟩
        unfold Cond at hm
        rw [hS] at hm
        rcases gmin with g1 | g2
        · rw [g1]; exact hm0
        · by_contra hlt
          push Not at hlt
          have hle : (m : ℚ) ≤ (vals n : ℚ) - 1 := by
            have : m + 1 ≤ vals n := hlt
            have : ((m + 1 : ℕ) : ℚ) ≤ vals n := by exact_mod_cast this
            push_cast at this
            linarith
          have : (m : ℚ) / n ≤ ((vals n : ℚ) - 1) / n := div_le_div_of_nonneg_right hle hnpos.le
          linarith
    exact (hu n hge).unique hL

end MO457091

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 hu
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], MO457091.chain_check, ?_⟩
  rw [← MO457091.word_check]
  apply List.map_congr_left
  intro n hn
  rw [List.mem_range'_1] at hn
  exact MO457091.u_eq u h1 hu n (by omega) (by omega)
