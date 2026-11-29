import OMAReductions.R_Erdos412_erdos_412_R1

-- Step Erdos412.erdos_412.R1.H1
-- Credit: @xor2k

open ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos412_erdos_412_R1.H1 := by
  intro h m hm n hn
  obtain ⟨i₁, j₁, h₁⟩ := h m hm
  obtain ⟨i₂, j₂, h₂⟩ := h n hn
  set k : ℕ := max j₁ j₂
  refine ⟨i₁ + (k - j₁), i₂ + (k - j₂), ?_⟩
  have e1 : k - j₁ + j₁ = k := by omega
  have e2 : k - j₂ + j₂ = k := by omega
  calc (σ 1)^[i₁ + (k - j₁)] m
      = (σ 1)^[k - j₁] ((σ 1)^[i₁] m) := by rw [add_comm, Function.iterate_add_apply]
    _ = (σ 1)^[k - j₁] ((σ 1)^[j₁] 2) := by rw [h₁]
    _ = (σ 1)^[k] 2 := by rw [← Function.iterate_add_apply, e1]
    _ = (σ 1)^[k - j₂] ((σ 1)^[j₂] 2) := by rw [← Function.iterate_add_apply, e2]
    _ = (σ 1)^[k - j₂] ((σ 1)^[i₂] n) := by rw [h₂]
    _ = (σ 1)^[i₂ + (k - j₂)] n := by rw [← Function.iterate_add_apply, add_comm]
