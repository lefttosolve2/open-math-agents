import OMAReductions.R_Erdos75_erdos_75_R1

-- Step Erdos75.erdos_75.R1.H1: hypothesis H1 of reduction Erdos75.erdos_75.R1
-- Credit: @xor2k

open Cardinal Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1.H1 := by
  rintro ⟨V, G, hχ, hV, hfin⟩
  refine ⟨V, G, hχ, hV, ?_⟩
  intro ε hε
  obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt hε
  set k := k0 + 1 with hk_def
  have h1k_lt : (1 : ℝ) / (k : ℝ) < ε := by
    simpa [hk_def, Nat.cast_add, Nat.cast_one] using hk0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hfin k (by omega))
  refine eventually_atTop.mpr ⟨max N 1, fun n hn H hHcard => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hHfin : H.verts.Finite := Set.finite_of_ncard_pos (by omega)
  let S : Finset V := hHfin.toFinset
  have hS_coe : (S : Set V) = H.verts := hHfin.coe_toFinset
  have hS_card : S.card = n := by
    rw [← hHcard, Set.ncard_eq_toFinset_card H.verts hHfin]
  obtain ⟨I, hIS, hIindep, hIgt⟩ := hN n hnN S hS_card
  refine ⟨I, ?_, hIindep, ?_⟩
  · intro x hx
    rw [← hS_coe]
    exact Finset.mem_coe.mpr (hIS hx)
  · have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrpow_le : (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
    exact lt_of_le_of_lt hrpow_le hIgt
