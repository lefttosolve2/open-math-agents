import OMAReductions.R_opg_the_large_sets_conjecture_R1

-- Credit: @dogaozden

open OMA.S_opg_the_large_sets_conjecture in
theorem OMA.R_opg_the_large_sets_conjecture_R1.H1_holds : OMA.R_opg_the_large_sets_conjecture_R1.H1 := by
  intro L _ hmul _ r _ f m
  obtain ⟨d₀, hd₀, hL⟩ := hmul
  obtain ⟨a, ha, b, c, hc⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range (m + 1)) (fun x : ℕ => f (1 + d₀ * x))
  refine ⟨1 + d₀ * b, a * d₀, by omega, hL a ha, fun i hi => ?_⟩
  have hi' := hc i (Finset.mem_range.2 (by omega))
  have h0 := hc 0 (Finset.mem_range.2 (by omega))
  simp only [smul_eq_mul, mul_zero, zero_add] at hi' h0
  have e : 1 + d₀ * b + i * (a * d₀) = 1 + d₀ * (a * i + b) := by ring
  rw [e, hi', ← h0]
