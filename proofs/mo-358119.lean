import OMAStatements.S_mo_358119
import Mathlib

namespace P358119
open OMA.S_mo_358119

def AdmB (S : Finset ℕ) : Prop :=
  ∀ q ∈ ([2, 3, 5, 7] : List ℕ), ∃ r < q, ∀ h ∈ S, ¬ q ∣ r + h

instance : DecidablePred AdmB := fun S => by unfold AdmB; infer_instance

theorem adm_iff (S : Finset ℕ) (hS : ∀ h ∈ S, h ≤ 8) : Adm S ↔ AdmB S := by
  constructor
  · intro h q hq
    have hp : q.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    obtain ⟨r, hr⟩ := h q hp
    refine ⟨r % q, Nat.mod_lt _ hp.pos, fun x hx hd => hr x hx ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hd
    exact hd
  · intro h q hq
    by_cases hq7 : q ≤ 10
    · have hmem : q ∈ ([2, 3, 5, 7] : List ℕ) := by
        interval_cases q <;> first | decide | (exfalso; norm_num at hq)
      obtain ⟨r, -, hr⟩ := h q hmem
      exact ⟨r, hr⟩
    · refine ⟨1, fun x hx hd => ?_⟩
      have h8 := hS x hx
      have := Nat.le_of_dvd (by omega) hd
      omega

end P358119

theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  constructor
  · have hc : ((Finset.range 7).powerset.filter
        (fun S => 0 ∈ S ∧ 6 ∈ S ∧ P358119.AdmB S)).card = 3 := by decide +kernel
    convert hc using 2
    ext S
    simp only [Finset.mem_filter]
    have hb : S ∈ (Finset.range 7).powerset → ∀ h ∈ S, h ≤ 8 := fun hS h hh => by
      have := Finset.mem_powerset.1 hS hh
      simp only [Finset.mem_range] at this
      omega
    constructor
    · rintro ⟨hS, h0, h6, hA⟩
      exact ⟨hS, h0, h6, (P358119.adm_iff S (hb hS)).1 hA⟩
    · rintro ⟨hS, h0, h6, hA⟩
      exact ⟨hS, h0, h6, (P358119.adm_iff S (hb hS)).2 hA⟩
  · have hc : ((Finset.range 9).powerset.filter
        (fun S => 0 ∈ S ∧ 8 ∈ S ∧ P358119.AdmB S)).card = 4 := by decide +kernel
    convert hc using 2
    ext S
    simp only [Finset.mem_filter]
    have hb : S ∈ (Finset.range 9).powerset → ∀ h ∈ S, h ≤ 8 := fun hS h hh => by
      have := Finset.mem_powerset.1 hS hh
      simp only [Finset.mem_range] at this
      omega
    constructor
    · rintro ⟨hS, h0, h8, hA⟩
      exact ⟨hS, h0, h8, (P358119.adm_iff S (hb hS)).1 hA⟩
    · rintro ⟨hS, h0, h8, hA⟩
      exact ⟨hS, h0, h8, (P358119.adm_iff S (hb hS)).2 hA⟩
