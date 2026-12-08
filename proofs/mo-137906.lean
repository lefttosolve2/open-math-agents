import OMAStatements.S_mo_137906

import Mathlib

open OMA.S_mo_137906
open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  classical
  intro T w h₀ hs k hk
  have mem_tail (x : H) : x ∈ tail k ↔ ∀ i : Fin k, x i.val = 0 := by
    simp [tail]
    rfl
  have hclosed : IsClosed ((tail k : Submodule ℂ H) : Set H) := by
    simp only [tail, Submodule.coe_iInf]
    exact isClosed_iInter fun i =>
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).isClosed_ker
  let unit (n : ℕ) : H :=
    lp.single (E := fun _ : ℕ => ℂ) (p := 2) n (1 : ℂ)
  have hunit_self (n : ℕ) : unit n n = 1 := by
    simp [unit]
  have hunit_of_ne {m n : ℕ} (h : m ≠ n) : unit n m = 0 := by
    simp [unit, h]
  have hunit_ne (n : ℕ) : unit n ≠ 0 := by
    intro h
    have h' : unit n n = (0 : H) n := by
      rw [h]
    rw [hunit_self n] at h'
    simp at h'
  refine ⟨hclosed, ?_, ?_, ?_⟩
  · intro hbot
    have hm : unit k ∈ tail k := by
      apply (mem_tail _).2
      intro i
      exact hunit_of_ne (Nat.ne_of_lt i.isLt)
    rw [hbot] at hm
    exact hunit_ne k (by simpa using hm)
  · intro htop
    have hm : unit 0 ∈ tail k := by
      rw [htop]
      simp
    have hz := (mem_tail (unit 0)).1 hm ⟨0, hk⟩
    rw [hunit_self 0] at hz
    simp at hz
  · intro x hx
    have hx' := (mem_tail x).1 hx
    apply (mem_tail (T x)).2
    rintro ⟨n, hn⟩
    cases n with
    | zero =>
        change T x 0 = 0
        exact h₀ x
    | succ n =>
        change T x (n + 1) = 0
        rw [hs]
        have hnk : n < k := Nat.lt_trans (Nat.lt_succ_self n) hn
        rw [hx' ⟨n, hnk⟩, mul_zero]
