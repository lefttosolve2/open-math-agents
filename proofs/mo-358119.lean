import OMAStatements.S_mo_358119
import Mathlib

open OMA.S_mo_358119

namespace OMA.Am49_358119

def AdmB (S : Finset ℕ) : Prop :=
  ∀ q ∈ Finset.range (S.card + 1), q.Prime → ∃ r ∈ Finset.range q, ∀ h ∈ S, ¬ q ∣ r + h

instance (S : Finset ℕ) : Decidable (AdmB S) := by unfold AdmB; infer_instance

lemma big (S : Finset ℕ) (q : ℕ) (hq : q.Prime) (hc : S.card < q) :
    ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have hlt : (S.image (fun h : ℕ => -((h : ℕ) : ZMod q))).card < (Finset.univ : Finset (ZMod q)).card := by
    calc _ ≤ S.card := Finset.card_image_le
      _ < q := hc
      _ = _ := by simp [ZMod.card]
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨x.val, fun h hh hd => hx ?_⟩
  rw [Finset.mem_image]
  refine ⟨h, hh, ?_⟩
  have := (ZMod.natCast_eq_zero_iff (x.val + h) q).2 hd
  push_cast at this
  rw [ZMod.natCast_zmod_val] at this
  exact (eq_neg_of_add_eq_zero_left this).symm

lemma equiv (S : Finset ℕ) : Adm S ↔ AdmB S := by
  constructor
  · intro h q _ hp
    obtain ⟨r, hr⟩ := h q hp
    refine ⟨r % q, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), fun a ha hd => hr a ha ?_⟩
    have : (r % q + a) % q = (r + a) % q := by simp [Nat.add_mod]
    exact Nat.dvd_of_mod_eq_zero (this ▸ Nat.mod_eq_zero_of_dvd hd)
  · intro h q hp
    by_cases hq : q < S.card + 1
    · obtain ⟨r, -, hr⟩ := h q (Finset.mem_range.2 hq) hp
      exact ⟨r, hr⟩
    · exact big S q hp (by omega)

end OMA.Am49_358119

open Classical in
open OMA.Am49_358119 in
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  have e6 : ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ Adm S)) =
      ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ AdmB S)) := by
    ext S
    simp only [Finset.mem_filter, equiv]
  have e8 : ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ Adm S)) =
      ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ AdmB S)) := by
    ext S
    simp only [Finset.mem_filter, equiv]
  refine ⟨?_, ?_⟩
  · rw [e6]; decide +kernel
  · rw [e8]; decide +kernel
