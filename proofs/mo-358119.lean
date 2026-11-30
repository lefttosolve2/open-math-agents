import OMAStatements.S_mo_358119
import Mathlib

private abbrev Adm9 (S : Finset ℕ) : Prop :=
  ∀ q : Fin 10, q.val.Prime →
    ∃ r : Fin q.val, ∀ h : S, ¬ q.val ∣ r.val + h.val

private theorem adm_iff_adm9 (S : Finset ℕ) (hS : S ⊆ Finset.range 9) :
    OMA.S_mo_358119.Adm S ↔ Adm9 S := by
  constructor
  · intro h q hprime
    obtain ⟨r, hr⟩ := h q.val hprime
    have hqp : 0 < q.val := hprime.pos
    refine ⟨⟨r % q.val, Nat.mod_lt r hqp⟩, ?_⟩
    intro a hdiv
    apply hr a.val a.property
    have hmod : (r + a.val) % q.val = (r % q.val + a.val) % q.val := by
      simp [Nat.add_mod]
    apply Nat.dvd_of_mod_eq_zero
    rw [hmod]
    exact Nat.mod_eq_zero_of_dvd hdiv
  · intro h q hprime
    by_cases hsmall : q < 10
    · obtain ⟨r, hr⟩ := h ⟨q, hsmall⟩ hprime
      exact ⟨r.val, fun a ha => hr ⟨a, ha⟩⟩
    · refine ⟨1, ?_⟩
      intro a ha
      have ha9 : a < 9 := Finset.mem_range.mp (hS ha)
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

private theorem count_adm9 :
    ((Finset.range 7).powerset.filter
       (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm9 S)).card = 3 ∧
    ((Finset.range 9).powerset.filter
       (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm9 S)).card = 4 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  classical
  have h7 : (Finset.range 7).powerset.filter
      (fun S => 0 ∈ S ∧ 6 ∈ S ∧ OMA.S_mo_358119.Adm S) =
    (Finset.range 7).powerset.filter
      (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm9 S) := by
    apply Finset.filter_congr
    intro S hS
    have hsub : S ⊆ Finset.range 9 :=
      (Finset.mem_powerset.mp hS).trans (Finset.range_mono (by omega))
    simp only [adm_iff_adm9 S hsub]
  have h9 : (Finset.range 9).powerset.filter
      (fun S => 0 ∈ S ∧ 8 ∈ S ∧ OMA.S_mo_358119.Adm S) =
    (Finset.range 9).powerset.filter
      (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm9 S) := by
    apply Finset.filter_congr
    intro S hS
    have hsub : S ⊆ Finset.range 9 := Finset.mem_powerset.mp hS
    simp only [adm_iff_adm9 S hsub]
  rw [h7, h9]
  exact count_adm9
