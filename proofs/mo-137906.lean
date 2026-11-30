import OMAStatements.S_mo_137906

open OMA.S_mo_137906

open scoped ENNReal

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem tailCondition (k : ℕ) (x : H) :
    x ∈ tail k ↔ ∀ n < k, x n = 0 := by
  unfold tail
  rw [Submodule.mem_iInf]
  constructor
  · intro h n hn
    exact h ⟨n,hn⟩
  · intro h i
    exact h i.val i.isLt

theorem OMA.solution : type_of% @OMA.S_mo_137906.main := by
  intro T w h₀ hs k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold tail
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun i => (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i.val).isClosed_ker
  · intro h
    let x : H := lp.single (E := fun _ : ℕ => ℂ) 2 k 1
    have hx : x ∈ tail k := by
      apply (tailCondition k x).2
      intro i hi
      exact lp.single_apply_ne 2 k 1 (ne_of_lt hi)
    rw [h,Submodule.mem_bot] at hx
    have e := congrArg (fun y : H => y k) hx
    change lp.single (E := fun _ : ℕ => ℂ) 2 k (1:ℂ) k = 0 at e
    simp at e
  · intro h
    let x : H := lp.single (E := fun _ : ℕ => ℂ) 2 0 1
    have hx : x ∈ tail k := by rw [h]; trivial
    have e := (tailCondition k x).1 hx 0 hk
    change lp.single (E := fun _ : ℕ => ℂ) 2 0 (1:ℂ) 0 = 0 at e
    simp at e
  · intro x hx
    have he := (tailCondition k x).1 hx
    apply (tailCondition k (T x)).2
    intro n hn
    cases n with
    | zero => exact h₀ x
    | succ n => rw [hs,he n (by omega),mul_zero]