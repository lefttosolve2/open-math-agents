import OMAStatements.S_mo_457091
import Mathlib

namespace OMA.P457091

open OMA.S_mo_457091

instance (u : ℕ → ℕ) (n m : ℕ) : Decidable (Cond u n m) := by
  unfold Cond
  infer_instance

def go : ℕ → ℚ × List ℕ
  | 0 => (0, [])
  | N + 1 =>
    match go N with
    | (s, l) =>
      let m : ℕ := if N + 1 = 1 then 1 else max 1 (⌈-((-1) ^ N * s) * (N + 1)⌉).toNat
      (s + (-1) ^ N * (m : ℚ) / (N + 1), l ++ [m])

def f (k : ℕ) : ℕ := (go 200).2.getD (k - 1) 0

theorem f1 : f 1 = 1 := by decide +kernel

theorem chk : ∀ n ∈ Finset.Icc 2 200,
    (0 < f n ∧ Cond f n (f n)) ∧ (f n = 1 ∨ ¬ Cond f n (f n - 1)) := by
  decide +kernel

theorem mono (u : ℕ → ℕ) (n m m' : ℕ) (h : Cond u n m) (hm : m ≤ m') : Cond u n m' := by
  unfold Cond at h ⊢
  have : (m : ℚ) / n ≤ (m' : ℚ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)
  linarith

theorem agree (u : ℕ → ℕ) (h1 : u 1 = 1)
    (hL : ∀ n ≥ 2, IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (u n)) :
    ∀ n, 1 ≤ n → n ≤ 200 → u n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hn2
    by_cases hn : n = 1
    · subst hn
      rw [h1, f1]
    · have hn' : 2 ≤ n := by omega
      have hS : S u n = S f n := by
        unfold S
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        rw [ih k (by omega) (by omega) (by omega)]
      have hC : ∀ m, Cond u n m ↔ Cond f n m := by
        intro m
        unfold Cond
        rw [hS]
      obtain ⟨⟨hpos, hcond⟩, hmin⟩ := chk n (Finset.mem_Icc.mpr ⟨hn', hn2⟩)
      have hfl : IsLeast {m : ℕ | 0 < m ∧ Cond u n m} (f n) := by
        refine ⟨⟨hpos, (hC _).mpr hcond⟩, ?_⟩
        rintro m ⟨hm0, hm⟩
        by_contra hlt
        push_neg at hlt
        rcases hmin with h | h
        · omega
        · exact h ((hC _).mp (mono u n m (f n - 1) hm (by omega)))
      exact (hL n hn').unique hfl

end OMA.P457091

theorem OMA.solution : type_of% @OMA.S_mo_457091.main := by
  intro u h1 hL
  refine ⟨[0, 2, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1], ?_, ?_⟩
  · repeat' constructor
    all_goals decide
  have e : (List.range' 51 150).map u = (List.range' 51 150).map OMA.P457091.f := by
    apply List.map_congr_left
    intro k hk
    rw [List.mem_range'_1] at hk
    exact OMA.P457091.agree u h1 hL k (by omega) (by omega)
  rw [e]
  decide +kernel
