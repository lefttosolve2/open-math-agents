import OMAStatements.S_mo_448993

open OMA.S_mo_448993 hiding main

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, by simp, ⟨?_⟩⟩
  intro m
  letI : Module Aᵐᵒᵖ K := m
  let b : Aᵐᵒᵖ := MulOpposite.op !![0, 1; 1, 1]
  let c : Aᵐᵒᵖ := MulOpposite.op !![1, 1; 1, 0]
  have hbc : b * c = 1 := by decide
  have hcb : c * b = 1 := by decide
  have hs : b + c = 1 := by decide
  have fix {a d : Aᵐᵒᵖ} (ha : d * a = 1) : a • (1 : K) = 1 := by
    have hn : a • (1 : K) ≠ 0 := by
      intro h
      have ht := congrArg (fun z : K => d • z) h
      apply one_ne_zero (α := K)
      simpa only [← mul_smul, ha, one_smul, smul_zero] using ht
    exact (by decide : ∀ z : K, z ≠ 0 → z = 1) _ hn
  have h := congrArg (fun a : Aᵐᵒᵖ => a • (1 : K)) hs
  rw [add_smul, fix hcb, fix hbc, one_smul] at h
  exact (by decide : (1:K) + 1 ≠ 1) h
