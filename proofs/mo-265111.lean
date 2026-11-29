import OMAStatements.S_mo_265111
import Mathlib

open OMA.S_mo_265111

theorem OMA.solution : type_of% @OMA.S_mo_265111.main := by
  classical
  intro p q r _
  constructor
  · rintro ⟨u, hu, hpair⟩
    let c := fun s : Pattern p q r => (Finset.univ.filter (fun x => u x = s)).card
    have mass (t : Finset (Pattern p q r)) :
        ∑ s ∈ t, c s = (Finset.univ.filter (fun x => u x ∈ t)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    refine ⟨c, ?_, ?_, ?_⟩
    · simpa using mass Finset.univ
    · intro i
      rw [mass]
      simpa using hu i
    · intro i j hij
      obtain ⟨x, hx, hy⟩ := hpair i j hij
      rw [mass, Finset.card_pos]
      exact ⟨x, by simp [hx, hy]⟩
  · rintro ⟨c, hc, hrow, hpair⟩
    let e : Fin r ≃ (Σ s : Pattern p q r, Fin (c s)) :=
      Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hc])
    let u := fun x : Fin r => (e x).1
    have count (t : Finset (Pattern p q r)) :
        (Finset.univ.filter (fun x => u x ∈ t)).card = ∑ s ∈ t, c s := by
      calc
        _ = ∑ x : Fin r, (if (e x).1 ∈ t then 1 else 0 : ℕ) := by simp [u]
        _ = ∑ x : (Σ s : Pattern p q r, Fin (c s)), (if x.1 ∈ t then 1 else 0 : ℕ) :=
          e.sum_comp (fun x => if x.1 ∈ t then 1 else 0)
        _ = _ := by
          rw [Fintype.sum_sigma]
          calc
            _ = ∑ s, (if s ∈ t then c s else 0) := by
              apply Finset.sum_congr rfl
              intro s _
              by_cases h : s ∈ t <;> simp [h]
            _ = _ := by rw [← Finset.sum_filter]; simp
    refine ⟨u, ?_, ?_⟩
    · intro i
      simpa using (count (Finset.univ.filter (fun s : Pattern p q r => i ∈ s.val))).trans (hrow i)
    · intro i j hij
      have hh := hpair i j hij
      rw [← count, Finset.card_pos] at hh
      obtain ⟨x, hx⟩ := hh
      exact ⟨x, by simpa using hx⟩
