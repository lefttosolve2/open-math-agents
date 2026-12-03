import OMAStatements.S_mo_495264
import Mathlib

namespace OMA.X_mo_495264
open OMA.S_mo_495264

theorem cyc_mul {A : Type} {mem : A → A → Prop} {a : A} {p : ℕ} (hp : 1 ≤ p)
    (h : Cyc mem a p) (k : ℕ) : Cyc mem a (p * k) := by
  obtain ⟨x, h0, hpa, hstep⟩ := h
  refine ⟨fun i => x (i % p), by simp [h0], by simp [h0], fun i _ => ?_⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < p ∧ i = p * q + r :=
    ⟨i / p, i % p, Nat.mod_lt _ (by omega), (Nat.div_add_mod i p).symm⟩
  have e1 : (p * q + r) % p = r := by
    rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hr
  simp only [e1]
  rcases Nat.lt_or_ge (r + 1) p with h1 | h1
  · have e2 : (p * q + r + 1) % p = r + 1 := by
      rw [add_assoc, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt h1
    rw [e2]; exact hstep r hr
  · have hr1 : r + 1 = p := by omega
    have e2 : (p * q + r + 1) % p = 0 := by
      rw [add_assoc, hr1, show p * q + p = p * (q + 1) by ring]; simp
    rw [e2, h0, ← hpa, ← hr1]; exact hstep r hr

end OMA.X_mo_495264

open OMA.S_mo_495264 OMA.X_mo_495264 in
theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  constructor
  · intro hs a b
    refine hs (fun y x => mem y x) (fun c _ => ⟨fun _ => c, rfl, rfl, fun i hi => ?_⟩) a b
      (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    simp at hi
  · rintro hnu hsch a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
    have haN : Cyc mem a (p * q) := cyc_mul hp ha q
    have hbN : Cyc mem b (p * q) := by rw [mul_comm]; exact cyc_mul hq hb p
    have hN : 1 ≤ p * q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    refine hsch (p * q) hN (fun y x => mem y x ∨ ¬ Cyc mem x (p * q)) ?_ a b ?_ ?_
    · intro x hx
      by_contra hc
      obtain ⟨y, hy⟩ := hnu x
      exact hy ((hx y).mpr (Or.inr hc))
    · intro y
      exact ⟨Or.inl, fun h => h.resolve_right (not_not.mpr haN)⟩
    · intro y
      exact ⟨Or.inl, fun h => h.resolve_right (not_not.mpr hbN)⟩
