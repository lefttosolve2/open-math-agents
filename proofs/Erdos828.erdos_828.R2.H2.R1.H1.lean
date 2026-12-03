import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1
import Mathlib

-- Step Erdos828.erdos_828.R2.H2.R1.H1: hypothesis H1 of reduction Erdos828.erdos_828.R2.H2.R1

/-!
Bridge. Write the odd negative `a` as `-k` with `k` odd. For every `N` the hypothesis gives an
odd `n ≥ N + 1` with `k ≤ n` and `φ n ∣ n - k`; since `k ≤ n`, the natural difference `n - k`
casts to `n + a` in `ℤ`. So the set has elements above every bound and is infinite.
-/

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos828_erdos_828_R2_H2_R1.H1
  intro h a ha hneg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨a.natAbs, by omega⟩
  have hkodd : Odd k := by
    rw [hk] at ha
    rcases ha with ⟨m, hm⟩
    exact ⟨(-m - 1).toNat, by omega⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hNn, hkn, hn, hd⟩ := h k hkodd (N + 1)
  refine ⟨n, ⟨hn, ?_⟩, by omega⟩
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) + a := by rw [hk]; push_cast [Nat.cast_sub hkn]; ring
  rw [← hcast]
  exact Int.natCast_dvd_natCast.mpr hd
