import OMAReductions.R_OeisA77408_conjecture_R1
import Mathlib

namespace OMA.A77408

open OeisA77408

def chain : ℕ → List ℕ → Bool
  | v, [] => !(v == revBase 3 v)
  | v, w :: rest => !(v == revBase 3 v) && (w == v + revBase 3 v) && chain w rest

theorem chain_spec : ∀ (rest : List ℕ) (f : ℕ → ℕ), (∀ k, f (k + 1) = f k + revBase 3 (f k)) →
    chain (f 0) rest = true → ∀ k ≤ rest.length, f k ≠ revBase 3 (f k) := by
  intro rest
  induction rest with
  | nil =>
    intro f _ h k hk
    have hk0 : k = 0 := by simpa using hk
    subst hk0
    simpa [chain] using h
  | cons w rest ih =>
    intro f hf h k hk
    simp only [chain, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨h0, hw⟩, hrest⟩ := h
    cases k with
    | zero => exact h0
    | succ j =>
      have h1 : f 1 = w := by rw [hf 0]; exact hw.symm
      have hr : chain ((fun k => f (k + 1)) 0) rest = true := by simpa [h1] using hrest
      exact ih (fun k => f (k + 1)) (fun k => hf (k + 1)) hr j (by simp at hk; omega)

def Vt : List ℕ := [230, 436, 776, 2424, 3856, 7400, 20856, 30928, 60920, 220248, 242704, 432896, 857152, 1460408, 2754688, 5134016, 16206744, 24437488, 44623424, 138104472, 201737128, 401511824, 1438324704, 1601682040, 2820726320, 5622321088, 9733224632, 17917000600, 34475635424, 100652787840, 137615536984, 270735106472, 541310836048, 1035984433280, 3014219587200, 5278550577568, 9552754035144, 11083877908552, 18876174180872, 37655177775760]

set_option maxRecDepth 100000 in
theorem chain_ok : chain 103 Vt = true := by decide +kernel

theorem Vt_len : Vt.length = 40 := by decide +kernel

end OMA.A77408

theorem OMA.solution : OMA.R_OeisA77408_conjecture_R1.H1 := by
  intro n hn
  exact OMA.A77408.chain_spec OMA.A77408.Vt OeisA77408.a (fun k => rfl) OMA.A77408.chain_ok n
    (by rw [OMA.A77408.Vt_len]; exact hn)
