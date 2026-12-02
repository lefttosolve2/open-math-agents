import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3
-- Credit: @ryanchard
-- Since p ^ (k + 1) divides n + 1 = (n - i) + (i + 1) and v_p(i + 1) < k + 1, we get
-- v_p(n - i) ≤ v_p(i + 1). Summing gives v_p((k + 1)!), which Legendre bounds by k + 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R3_H3_R3.H1 := by
  intro k n p hp hkn hpk hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hterm : ∀ i ∈ Finset.range (k + 1),
      padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hvlt : padicValNat p (i + 1) < k + 1 := by
      have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 :=
        Nat.le_of_dvd (by omega) pow_padicValNat_dvd
      have h2 : padicValNat p (i + 1) < p ^ padicValNat p (i + 1) :=
        Nat.lt_pow_self (by omega)
      omega
    by_contra hcon
    push_neg at hcon
    have hA : p ^ (padicValNat p (i + 1) + 1) ∣ n - i :=
      (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
    have hB : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
      (pow_dvd_pow p (by omega)).trans hdvd
    have heq : n + 1 = (n - i) + (i + 1) := by omega
    rw [heq] at hB
    have hC : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := (Nat.dvd_add_right hA).mp hB
    have := (padicValNat_dvd_iff_le (by omega)).mp hC
    omega
  have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) =
      padicValNat p (k + 1).factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    have : ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) =
        padicValNat p (∏ i ∈ Finset.range m, (i + 1)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.prod_range_succ, ih, padicValNat.mul]
        · exact Finset.prod_ne_zero_iff.mpr (fun j _ => by omega)
        · omega
    exact this (k + 1)
  have hleg : padicValNat p (k + 1).factorial ≤ k + 1 := by
    have h := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
    have h3 : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := Finset.sum_le_sum hterm
    _ = padicValNat p (k + 1).factorial := hsum
    _ ≤ k + 1 := hleg
