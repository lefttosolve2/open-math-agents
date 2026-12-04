import OMAStatements.S_mo_282095
import Mathlib

open OMA.S_mo_282095

namespace OMA.X_mo_282095

theorem mex_ne_zero (S : Finset ℕ) : mex S ≠ 0 ↔ 0 ∈ S := by
  unfold mex
  rw [Ne, Nat.find_eq_zero]
  simp

theorem key {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (r : Finset V), r.card = m → (Winning G r ↔ nimber G r ≠ 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hr
    have hlt : ∀ v ∈ r, (afterMove G r v).card < m := fun v hv =>
      hr ▸ lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem hv)
    rw [Winning, nimber, mex_ne_zero, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, hv⟩, hw⟩
      refine ⟨⟨v, hv⟩, Finset.mem_attach _ _, ?_⟩
      have := (ih _ (hlt v hv) _ rfl).not.mp hw
      simpa using this
    · rintro ⟨⟨v, hv⟩, -, h0⟩
      refine ⟨⟨v, hv⟩, ?_⟩
      rw [ih _ (hlt v hv) _ rfl]
      simpa using h0

end OMA.X_mo_282095

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨fun chosen v hv => ?_, fun chosen => OMA.X_mo_282095.key G _ _ rfl⟩
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_erase, forall_eq_or_imp] at hv ⊢
  constructor
  · rintro ⟨hw, hv', hall⟩
    push Not at hw
    exact ⟨⟨hw.1, hw.2, hall⟩, hv'⟩
  · rintro ⟨⟨hwv, hwc, hall⟩, hvw⟩
    exact ⟨by push Not; exact ⟨hwv, hwc⟩, hvw, hall⟩
