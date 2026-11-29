import OMAStatements.S_mo_405261
import Mathlib

theorem OMA.S405261 (n : ℕ) (hn : 2 ≤ n) :
    (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n) =
      (Finset.range n).filter (fun k => Nat.Coprime n k) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, hc⟩
    refine ⟨?_, hc.symm⟩
    rcases Nat.lt_or_eq_of_le h2 with h | rfl
    · exact h
    · exfalso
      rw [Nat.coprime_self] at hc
      omega
  · rintro ⟨h, hc⟩
    refine ⟨⟨?_, h.le⟩, hc.symm⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      rw [Nat.coprime_zero_right] at hc
      omega
    · exact hk

theorem OMA.mem405261 (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k)) :
    1 ≤ k ∧ k < n ∧ n - k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k) := by
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  obtain ⟨h, hc⟩ := hk
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      rw [Nat.coprime_zero_right] at hc
      omega
    · exact hk
  exact ⟨hk1, h, by omega, (Nat.coprime_self_sub_right h.le).mpr hc⟩

theorem OMA.val405261 (n : ℕ) (hn : 2 ≤ n) :
    (1 / (Nat.totient n : ℝ)) * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      (fun x : ℝ => x) ((k : ℝ) / n) = 1 / 2 := by
  rw [OMA.S405261 n hn]
  have hcard : (((Finset.range n).filter (fun k => Nat.Coprime n k)).card : ℝ) = Nat.totient n := by
    rw [Nat.totient_eq_card_coprime]
  have hrefl : ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), (k : ℝ) =
      ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), ((n : ℝ) - k) := by
    apply Finset.sum_nbij' (fun k => n - k) (fun k => n - k)
    · intro k hk
      exact (OMA.mem405261 n hn k hk).2.2
    · intro k hk
      exact (OMA.mem405261 n hn k hk).2.2
    · intro k hk
      have h := OMA.mem405261 n hn k hk
      show n - (n - k) = k
      omega
    · intro k hk
      have h := OMA.mem405261 n hn k hk
      show n - (n - k) = k
      omega
    · intro k hk
      have h := OMA.mem405261 n hn k hk
      rw [Nat.cast_sub h.2.1.le]
      ring
  have hsum : 2 * ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), (k : ℝ) =
      n * Nat.totient n := by
    have h2 : ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), (k : ℝ) +
        ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k), ((n : ℝ) - k) =
        n * ((Finset.range n).filter (fun k => Nat.Coprime n k)).card := by
      rw [← Finset.sum_add_distrib]
      simp [mul_comm]
    rw [← hcard]
    linarith
  have hφ : (0 : ℝ) < Nat.totient n := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (by omega : 0 < n)
  show (1 / (Nat.totient n : ℝ)) * ∑ k ∈ (Finset.range n).filter (fun k => Nat.Coprime n k),
      ((k : ℝ) / n) = 1 / 2
  rw [← Finset.sum_div]
  field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_405261.main := by
  have hint : (∫ x in (0 : ℝ)..1, (fun x : ℝ => x) x) = 1 / 2 := by
    simp
  rw [hint]
  apply tendsto_const_nhds.congr'
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact (OMA.val405261 n hn).symm
