import OMAStatements.S_mo_282095
import Mathlib

open OMA.S_mo_282095

-- mex of a finite set of naturals is nonzero exactly when 0 belongs to the set
lemma OMA.mo282095_mex_ne_zero_iff (s : Finset ℕ) : mex s ≠ 0 ↔ 0 ∈ s := by
  unfold mex
  rw [Ne, Nat.find_eq_zero, not_not]

-- a move strictly decreases the number of remaining vertices
lemma OMA.mo282095_card_lt {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (remaining : Finset V) (v : V) (hv : v ∈ remaining) :
    (afterMove G remaining v).card < remaining.card :=
  lt_of_le_of_lt (Finset.card_filter_le ..) (Finset.card_erase_lt_of_mem hv)

-- Sprague-Grundy: winning iff nonzero nimber, by strong induction on the card
lemma OMA.mo282095_key {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (remaining : Finset V), remaining.card = m →
      (Winning G remaining ↔ nimber G remaining ≠ 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro remaining hm
    rw [Winning, nimber, OMA.mo282095_mex_ne_zero_iff]
    simp only [Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h1 := ih _ (hm ▸ OMA.mo282095_card_lt G remaining v v.2) _ rfl
      by_contra h
      exact hv (h1.mpr h)
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h1 := ih _ (hm ▸ OMA.mo282095_card_lt G remaining v v.2) _ rfl
      intro hw
      exact h1.mp hw hv

theorem OMA.solution : type_of% @OMA.S_mo_282095.main := by
  intro V _ _ G _
  refine ⟨?_, fun chosen => OMA.mo282095_key G _ _ rfl⟩
  intro chosen v hv
  ext w
  simp only [available, afterMove, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨hwv, hwc⟩, h⟩
    exact ⟨⟨hwv, hwc, fun v' hv' => h v' (Or.inr hv')⟩, h v (Or.inl rfl)⟩
  · rintro ⟨⟨hwv, hwc, h⟩, hadj⟩
    refine ⟨⟨hwv, hwc⟩, ?_⟩
    rintro v' (rfl | hv')
    · exact hadj
    · exact h v' hv'
