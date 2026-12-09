import OMAStatements.S_mo_117877
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_117877

lemma bddNat (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ APFreeNat S ∧ S.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨S, hS, _, rfl⟩
  simpa using Finset.card_le_card hS

lemma bddMod (n : ℕ) [NeZero n] : BddAbove {k : ℕ | ∃ S : Finset (ZMod n), APFreeMod n S ∧ S.card = k} := by
  refine ⟨Fintype.card (ZMod n), ?_⟩
  rintro k ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

end OMA_Helpers

open OMA.S_mo_117877 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_117877.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  constructor
  · refine csSup_le ?_ ?_
    · exact ⟨0, ∅, by intro a ha; simp at ha, rfl⟩
    rintro k ⟨S, hS, rfl⟩
    let f : ZMod n → ℕ := fun x => if x.val = 0 then n else x.val
    have hcast : ∀ x, ((f x : ℕ) : ZMod n) = x := by
      intro x
      simp only [f]
      split_ifs with h
      · simp [(ZMod.val_eq_zero x).mp h]
      · exact ZMod.natCast_zmod_val x
    have hinj : Function.Injective f := fun x y h => by
      rw [← hcast x, ← hcast y, h]
    apply le_csSup (bddNat n)
    refine ⟨S.map ⟨f, hinj⟩, ?_, ?_, by simp⟩
    · intro y hy
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_Icc]
      simp only [f]
      split_ifs with h
      · omega
      · have := ZMod.val_lt x
        omega
    · intro a ha b hb c hc hab hac hbc h
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb hc
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨z, hz, rfl⟩ := hc
      apply hS x hx y hy z hz (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
        (fun e => hbc (by rw [e]))
      have := congrArg (Nat.cast : ℕ → ZMod n) h
      push_cast at this
      rwa [hcast, hcast, hcast] at this
  · refine csSup_le ?_ ?_
    · exact ⟨0, ∅, Finset.empty_subset _, by intro a ha; simp at ha, rfl⟩
    rintro k ⟨S, hS, hA, rfl⟩
    have hinj : Set.InjOn (fun x : ℕ => (x : ZMod (2 * n))) S := by
      intro x hx y hy h
      have h1 := Finset.mem_Icc.mp (hS hx)
      have h2 := Finset.mem_Icc.mp (hS hy)
      have := (ZMod.natCast_eq_natCast_iff' x y (2 * n)).mp h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    apply le_csSup (bddMod (2 * n))
    refine ⟨S.image (fun x : ℕ => (x : ZMod (2 * n))), ?_, ?_⟩
    · intro a ha b hb c hc hab hac hbc h
      simp only [Finset.mem_image] at ha hb hc
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      obtain ⟨z, hz, rfl⟩ := hc
      have h1 := Finset.mem_Icc.mp (hS hx)
      have h2 := Finset.mem_Icc.mp (hS hy)
      have h3 := Finset.mem_Icc.mp (hS hz)
      have h4 : ((x + y : ℕ) : ZMod (2 * n)) = ((2 * z : ℕ) : ZMod (2 * n)) := by
        push_cast; exact h
      have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h4
      have h6 := (Nat.modEq_iff_dvd.mp h5)
      have h7 := Int.eq_zero_of_abs_lt_dvd h6 (by rw [abs_lt]; constructor <;> omega)
      apply hA x hx y hy z hz (fun e => hab (by rw [e])) (fun e => hac (by rw [e]))
        (fun e => hbc (by rw [e]))
      omega
    · exact Finset.card_image_of_injOn hinj
