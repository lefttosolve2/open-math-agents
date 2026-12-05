import OMAStatements.S_arxiv_2401_05229
import Mathlib

/-!
Let `n` be the nilpotence class of the quotient; the set defining it is nonempty by the
hypothesis, so the `n`-th term of the lower central series of the quotient is trivial. Its
preimage statement says that the `n`-th term of the lower central series of `π` lies in the
kernel `O ⊓ L_2`, hence in `O`, so the next term lies in `[O, π]`, which gives `k ≤ n + 1`.
The derived series is below the lower central series, which gives `d ≤ n`.
-/

open OMA.S_arxiv_2401_05229 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_05229.main := by
  intro π _ O _ hnil
  obtain ⟨j, hj⟩ := hnil
  have hne : {j : ℕ | 1 ≤ j ∧
      (⊤ : Subgroup (OAb π O)).lowerCentralSeries j = ⊥}.Nonempty := by
    refine ⟨j + 1, Nat.le_add_left 1 j, ?_⟩
    have h := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup (OAb π O)) (Nat.le_succ j)
    rw [hj] at h
    exact le_bot_iff.mp h
  have hn : 1 ≤ nilClass (OAb π O) ∧
      (⊤ : Subgroup (OAb π O)).lowerCentralSeries (nilClass (OAb π O)) = ⊥ :=
    Nat.sInf_mem hne
  constructor
  · apply Nat.sInf_le
    refine ⟨Nat.le_add_left 1 _, ?_⟩
    have hmap : ((⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O))).map
        (QuotientGroup.mk' (O ⊓ (⊤ : Subgroup π).lowerCentralSeries 1)) = ⊥ := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact hn.2
    have hle : (⊤ : Subgroup π).lowerCentralSeries (nilClass (OAb π O)) ≤ O := by
      have h1 := (Subgroup.map_eq_bot_iff _).mp hmap
      rw [QuotientGroup.ker_mk'] at h1
      exact h1.trans inf_le_left
    rw [Subgroup.lowerCentralSeries_succ]
    exact inf_le_right.trans (Subgroup.commutator_mono hle le_rfl)
  · apply Nat.sInf_le
    refine ⟨hn.1, ?_⟩
    have h := Subgroup.derived_le_lower_central (G := OAb π O) (nilClass (OAb π O))
    rw [hn.2] at h
    exact le_bot_iff.mp h
