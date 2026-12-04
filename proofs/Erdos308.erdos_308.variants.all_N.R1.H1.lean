import OMAReductions.R_Erdos308_erdos_308_variants_all_N_R1
import Mathlib

-- Proof of Erdos308.erdos_308.variants.all_N.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos308.erdos_308.variants.all_N.R1.H1`

Shows `1 ∈ representable N` (via `A = {1}`) and `k ≤ N` for every `k ∈ representable N`
(since each term `1 / n ≤ 1`). Hence `representable N` is nonempty and finite, attains its
maximum `m`, and downward closure forces `representable N = Set.Icc 1 m`.
-/

namespace OMA.P_Erdos308_erdos_308_variants_all_N_R1_H1

open Erdos308

private lemma one_mem_representable {N : ℕ} (hN : 1 ≤ N) : 1 ∈ representable N := by
  refine ⟨by norm_num, {1}, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  · simp

private lemma le_N_of_mem_representable {N k : ℕ} (hk : k ∈ representable N) : k ≤ N := by
  obtain ⟨_, A, hAsub, hAsum⟩ := hk
  have hle : (k : ℚ) ≤ (N : ℚ) := by
    rw [← hAsum]
    calc ∑ n ∈ A, (1 : ℚ) / n
        ≤ ∑ _n ∈ A, (1 : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (hAsub hn)).1
          have hnq : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn1
          exact div_le_one_of_le₀ hnq (by positivity)
      _ = (A.card : ℚ) := by simp
      _ ≤ ((Finset.Icc 1 N).card : ℚ) := by exact_mod_cast Finset.card_le_card hAsub
      _ = (N : ℚ) := by rw [Nat.card_Icc]; simp
  exact_mod_cast hle

private lemma downward_step {N m : ℕ}
    (hdown : ∀ k : ℕ, 1 ≤ k → IsRepresentable N (k + 1) → IsRepresentable N k)
    (hm : IsRepresentable N m) :
    ∀ d : ℕ, 1 ≤ m - d → IsRepresentable N (m - d) := by
  intro d
  induction d with
  | zero => intro _; simpa using hm
  | succ d ih =>
    intro hge
    have hge' : 1 ≤ m - d := by omega
    have hstep : m - d = (m - (d + 1)) + 1 := by omega
    have hprev := ih hge'
    rw [hstep] at hprev
    exact hdown (m - (d + 1)) hge hprev

theorem proof : OMA.R_Erdos308_erdos_308_variants_all_N_R1.H1 := by
  constructor
  · intro h N hN k hk hrep
    obtain ⟨m, hm⟩ := h N hN
    have hmem : k + 1 ∈ Set.Icc 1 m := by
      rw [← hm]
      exact ⟨by omega, hrep⟩
    have hk_mem : k ∈ Set.Icc 1 m := ⟨hk, by have := hmem.2; omega⟩
    rw [← hm] at hk_mem
    exact hk_mem.2
  · intro hdown N hN
    have hne : (representable N).Nonempty := ⟨1, one_mem_representable hN⟩
    have hfin : (representable N).Finite :=
      (Set.finite_Iic N).subset fun k hk => le_N_of_mem_representable hk
    have hbdd : BddAbove (representable N) := hfin.bddAbove
    set m := sSup (representable N)
    have hm_mem : m ∈ representable N := Nat.sSup_mem hne hbdd
    refine ⟨m, ?_⟩
    ext k
    constructor
    · intro hk
      exact ⟨hk.1, le_csSup hbdd hk⟩
    · rintro ⟨hk1, hkm⟩
      refine ⟨hk1, ?_⟩
      have hrep := downward_step (hdown N hN) hm_mem.2 (m - k) (by omega)
      have heq : m - (m - k) = k := by omega
      rwa [heq] at hrep

end OMA.P_Erdos308_erdos_308_variants_all_N_R1_H1

theorem OMA.solution : OMA.R_Erdos308_erdos_308_variants_all_N_R1.H1 :=
  OMA.P_Erdos308_erdos_308_variants_all_N_R1_H1.proof
