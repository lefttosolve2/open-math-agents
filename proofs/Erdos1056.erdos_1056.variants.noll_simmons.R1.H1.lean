import OMAReductions.R_Erdos1056_erdos_1056_variants_noll_simmons_R1
import Mathlib

/-!
With boundaries b 0 < ... < b k ≤ p whose interval products are 1 modulo p, the numbers
Q i = b i - 1 satisfy (Q (i + 1))! = (Q i)! * (interval product) ≡ (Q i)!, so all the factorials
agree modulo p; Q is strictly increasing and below p.
-/

namespace Erdos1056Bridge

theorem factorial_split (u t : ℕ) (hu : 1 ≤ u) :
    (u + t - 1).factorial = (u - 1).factorial * ∏ n ∈ Finset.Ico u (u + t), n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ← mul_assoc, ← ih]
    obtain ⟨w, hw⟩ : ∃ w, u + t = w + 1 := ⟨u + t - 1, by omega⟩
    rw [hw, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.factorial_succ, mul_comm]

theorem factorial_modEq (p u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v)
    (h : (∏ n ∈ Finset.Ico u v, n) ≡ 1 [MOD p]) :
    (v - 1).factorial ≡ (u - 1).factorial [MOD p] := by
  obtain ⟨t, rfl⟩ : ∃ t, v = u + t := ⟨v - u, by omega⟩
  rw [factorial_split u t hu]
  simpa using (Nat.ModEq.refl ((u - 1).factorial)).mul h

end Erdos1056Bridge

theorem OMA.solution : OMA.R_Erdos1056_erdos_1056_variants_noll_simmons_R1.H1 := by
  intro h
  filter_upwards [Filter.eventually_ge_atTop 2] with k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, hp, b, hb, hb0, hbk, hall⟩ := h k' (by omega)
  have hmono := hb.monotone
  have hge : ∀ i : Fin (k' + 1), 1 ≤ b i := fun i =>
    le_trans hb0 (hmono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hle : ∀ i : Fin (k' + 1), b i ≤ p := fun i =>
    le_trans (hmono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.isLt))) hbk
  have hbase : ∀ (n : ℕ) (hn : n < k' + 1),
      (b ⟨n, hn⟩ - 1).factorial ≡ (b ⟨0, Nat.zero_lt_succ k'⟩ - 1).factorial [MOD p] := by
    intro n
    induction n with
    | zero => intro _; exact Nat.ModEq.refl _
    | succ n ih =>
      intro hn
      have hn' : n < k' := by omega
      have hstep := hall ⟨n, hn'⟩
      have hidx : (⟨n, hn'⟩ : Fin k').castSucc + 1 = ⟨n + 1, hn⟩ := by
        rw [Fin.coeSucc_eq_succ]
        rfl
      rw [hidx] at hstep
      have hlt : b (⟨n, hn'⟩ : Fin k').castSucc ≤ b ⟨n + 1, hn⟩ :=
        hmono (Fin.mk_le_mk.mpr (Nat.le_succ n))
      exact (Erdos1056Bridge.factorial_modEq p _ _ (hge _) hlt hstep).trans (ih (by omega))
  refine ⟨p, hp, fun i => b i - 1, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := hb hij
    have h2 := hge i
    show b i - 1 < b j - 1
    omega
  · intro i
    have h1 := hge i
    have h2 := hle i
    show b i - 1 < p
    omega
  · intro i j
    exact (hbase i.val i.isLt).trans (hbase j.val j.isLt).symm
