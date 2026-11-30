import OMAStatements.S_mo_358119

open OMA.S_mo_358119

private def boundedAdm (S : Finset ℕ) : Prop :=
  ∀ q ∈ Finset.range 10, q.Prime →
    ∃ r ∈ Finset.range q, ∀ h ∈ S, ¬ q ∣ r + h

private instance (S : Finset ℕ) : Decidable (boundedAdm S) := by
  unfold boundedAdm
  infer_instance

private theorem adm_iff_bounded (S : Finset ℕ) (hS : S ⊆ Finset.range 9) :
    Adm S ↔ boundedAdm S := by
  constructor
  · intro h q _ hq
    obtain ⟨r, hr⟩ := h q hq
    refine ⟨r % q, Finset.mem_range.mpr (Nat.mod_lt _ hq.pos), ?_⟩
    intro a ha hd
    apply hr a ha
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rwa [Nat.mod_add_mod] at hd
  · intro h q hq
    by_cases hsmall : q < 10
    · obtain ⟨r, _, hr⟩ := h q (Finset.mem_range.mpr hsmall) hq
      exact ⟨r, hr⟩
    · refine ⟨1, ?_⟩
      intro a ha hd
      have hlt := Finset.mem_range.mp (hS ha)
      have hle := Nat.le_of_dvd (show 0 < 1 + a by omega) hd
      omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem boundedCounts :
    ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ boundedAdm S)).card = 3 ∧
    ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ boundedAdm S)).card = 4 := by
  decide +kernel

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  have transfer (n : ℕ) (hn : n ≤ 9) (endpoint : ℕ) :
      ((Finset.range n).powerset.filter (fun S => 0 ∈ S ∧ endpoint ∈ S ∧ Adm S)) =
      ((Finset.range n).powerset.filter (fun S => 0 ∈ S ∧ endpoint ∈ S ∧ boundedAdm S)) := by
    apply Finset.filter_congr
    intro S hS
    have hsub : S ⊆ Finset.range 9 :=
      (Finset.mem_powerset.mp hS).trans (Finset.range_mono hn)
    rw [adm_iff_bounded S hsub]
  rw [transfer 7 (by decide) 6, transfer 9 (by decide) 8]
  exact boundedCounts
