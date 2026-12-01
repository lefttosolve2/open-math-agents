import OMAReductions.R_Erdos889_erdos_889_variants_general_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R3.H1 := by
  unfold OMA.R_Erdos889_erdos_889_variants_general_R3.H1
  intro h l
  rw [nhds_top_basis.tendsto_right_iff]
  intro a ha
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha.ne
  filter_upwards [h l (m + 1)] with n hn
  obtain ⟨k, hk, hv⟩ := hn
  show (m : ℕ∞) < Erdos889.v_l l n
  unfold Erdos889.v_l
  have h1 : (m : ℕ∞) < (Erdos889.v n k : ℕ∞) := by
    have : m < Erdos889.v n k := by omega
    exact_mod_cast this
  exact lt_of_lt_of_le h1 (le_iSup₂_of_le k hk le_rfl)
