import OMAStatements.S_mo_187286
import Mathlib

-- Problem: mo-187286
-- Upstream: https://mathoverflow.net/questions/187286
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux187286
open Polynomial OMA.S_mo_187286

theorem mag_ge : ∀ (l : List Bool) (acc : ℕ), acc ≤ magnitude acc l
  | [], acc => le_refl _
  | b :: t, acc => by
    have := mag_ge t (2*acc+b.toNat)
    simp only [magnitude]; omega

theorem wit_mono {f g : ℤ[X]} {B B' : ℕ} {h : ℤ[X]} (hw : BoundedWitness f g B h)
    (hB : B ≤ B') : BoundedWitness f g B' h :=
  ⟨fun i => (hw.1 i).trans hB, hw.2⟩

noncomputable def T (B0 : ℕ) (h0 : ℤ[X]) : Transducer where
  states := B0 + 1
  start := ⟨0, by omega⟩
  step := fun s b => ⟨min (2*s.val+b.toNat) B0, by omega⟩
  output := fun s => if B0 ≤ s.val then some h0 else none

theorem run_eq (B0 : ℕ) (h0 : ℤ[X]) : ∀ (bits : List Bool) (s : Fin (B0+1)),
    (T B0 h0).runFrom s bits =
      (if B0 ≤ magnitude s.val bits then some h0 else none, bits.length)
  | [], s => rfl
  | b :: t, s => by
    have ih := run_eq B0 h0 t ⟨min (2*s.val+b.toNat) B0, by omega⟩
    show (((T B0 h0).runFrom (⟨min (2*s.val+b.toNat) B0, by omega⟩ : Fin (B0+1)) t).1,
      ((T B0 h0).runFrom (⟨min (2*s.val+b.toNat) B0, by omega⟩ : Fin (B0+1)) t).2 + 1) = _
    rw [ih]
    simp only [List.length_cons]
    have key : (B0 ≤ magnitude (min (2*s.val+b.toNat) B0) t) ↔
        (B0 ≤ magnitude (2*s.val+b.toNat) t) := by
      by_cases hc : 2*s.val+b.toNat ≤ B0
      · rw [min_eq_left hc]
      · have h1 := mag_ge t (2*s.val+b.toNat)
        have h2 := mag_ge t B0
        rw [min_eq_right (by omega)]
        constructor <;> intro _ <;> omega
    by_cases hc : B0 ≤ magnitude (2*s.val+b.toNat) t
    · rw [if_pos (show B0 ≤ magnitude s.val (b :: t) from hc)]
      rw [if_pos (key.mpr hc)]
    · rw [if_neg (show ¬ B0 ≤ magnitude s.val (b :: t) from hc)]
      rw [if_neg (fun h => hc (key.mp h))]

end OMA.Aux187286

open Polynomial OMA.S_mo_187286 OMA.Aux187286 in
theorem OMA.solution : type_of% @OMA.S_mo_187286.main := by
  intro f g _
  classical
  by_cases hex : ∃ B, ∃ h, BoundedWitness f g B h
  · obtain ⟨h0, hh0⟩ := Nat.find_spec hex
    refine ⟨T (Nat.find hex) h0, fun bits => ?_⟩
    have hs : (T (Nat.find hex) h0).start = (⟨0, by omega⟩ : Fin (Nat.find hex + 1)) := rfl
    rw [hs, run_eq]
    refine ⟨rfl, ?_, ?_⟩
    · intro h hh
      by_cases hc : Nat.find hex ≤ magnitude 0 bits
      · simp only [hc, if_true, Option.some.injEq] at hh
        subst hh
        exact wit_mono hh0 hc
      · simp [hc] at hh
    · by_cases hc : Nat.find hex ≤ magnitude 0 bits
      · simp only [hc, if_true, reduceCtorEq, false_iff, not_not]
        exact ⟨h0, wit_mono hh0 hc⟩
      · simp only [hc, if_false, true_iff]
        exact Nat.find_min hex (not_le.mp hc)
  · refine ⟨⟨1, 0, fun s _ => s, fun _ => none⟩, fun bits => ?_⟩
    have : ∀ (l : List Bool) (s : Fin 1),
        (Transducer.runFrom ⟨1, 0, fun s _ => s, fun _ => none⟩ s l) = (none, l.length) := by
      intro l
      induction l with
      | nil => intro s; rfl
      | cons b t ih => intro s; simp only [Transducer.runFrom, ih, List.length_cons]
    rw [this]
    refine ⟨rfl, by simp, ?_⟩
    simp only [true_iff]
    exact fun ⟨h, hh⟩ => hex ⟨_, h, hh⟩
