import OMAStatements.S_mo_215343
import Mathlib

open OMA.S_mo_215343

namespace OMA.P_mo_215343

lemma upper (n k : ℕ) (f : (Fin (2 * n - 1) → Bool) → ℕ) (hf : ∀ s, f s < k)
    (hm : ∀ s t, f s = f t → s = t ∨ Match n s t) (S : Finset (Fin (2 * n - 1) → Bool))
    (hS : Independent n S) : S.card ≤ k := by
  have h : S.card ≤ (Finset.range k).card := by
    refine Finset.card_le_card_of_injOn f (fun s _ => by simp [hf s]) ?_
    intro s hs t ht hst
    rcases hm s t hst with h | h
    · exact h
    · by_contra hne
      exact hS s hs t ht hne h
  simpa using h

def cover1 : List (List (Fin 1 → Bool)) :=
  [[![false]],
    [![true]]]

def lab1 (s : Fin 1 → Bool) : ℕ := cover1.findIdx fun c => decide (s ∈ c)

lemma lab1_lt : ∀ s, lab1 s < 2 := by
  unfold lab1 cover1
  decide +kernel

lemma lab1_match : ∀ s t, lab1 s = lab1 t → s = t ∨ Match 1 s t := by
  unfold lab1 cover1 Match countArray
  decide +kernel

def ind1 : Finset (Fin 1 → Bool) :=
  {![false], ![true]}

lemma ind1_ok : Independent 1 ind1 := by
  unfold Independent ind1 Match countArray
  decide +kernel

lemma ind1_card : ind1.card = 2 := by
  unfold ind1
  decide +kernel

def cover2 : List (List (Fin 3 → Bool)) :=
  [[![false, false, false]],
    [![false, false, true]],
    [![false, true, false], ![false, true, true], ![true, false, true], ![true, true, false], ![true, true, true]],
    [![true, false, false]]]

def lab2 (s : Fin 3 → Bool) : ℕ := cover2.findIdx fun c => decide (s ∈ c)

lemma lab2_lt : ∀ s, lab2 s < 4 := by
  unfold lab2 cover2
  decide +kernel

lemma lab2_match : ∀ s t, lab2 s = lab2 t → s = t ∨ Match 2 s t := by
  unfold lab2 cover2 Match countArray
  decide +kernel

def ind2 : Finset (Fin 3 → Bool) :=
  {![false, false, false], ![false, false, true], ![false, true, false], ![true, false, false]}

lemma ind2_ok : Independent 2 ind2 := by
  unfold Independent ind2 Match countArray
  decide +kernel

lemma ind2_card : ind2.card = 4 := by
  unfold ind2
  decide +kernel

def cover3 : List (List (Fin 5 → Bool)) :=
  [[![false, false, false, false, false]],
    [![false, false, false, false, true]],
    [![false, false, false, true, false], ![false, false, false, true, true]],
    [![false, false, true, false, false], ![false, false, true, false, true], ![false, false, true, true, false], ![false, true, false, false, true], ![false, true, false, true, false], ![false, true, false, true, true], ![false, true, true, false, false], ![false, true, true, false, true], ![true, false, false, true, false], ![true, false, false, true, true], ![true, false, true, false, false], ![true, false, true, false, true], ![true, false, true, true, false], ![true, true, false, false, true], ![true, true, false, true, false], ![true, true, false, true, true]],
    [![false, false, true, true, true], ![false, true, true, true, false], ![false, true, true, true, true], ![true, false, true, true, true]],
    [![false, true, false, false, false], ![true, true, false, false, false]],
    [![true, false, false, false, false]],
    [![true, false, false, false, true]],
    [![true, true, true, false, false], ![true, true, true, false, true], ![true, true, true, true, false]],
    [![true, true, true, true, true]]]

def lab3 (s : Fin 5 → Bool) : ℕ := cover3.findIdx fun c => decide (s ∈ c)

lemma lab3_lt : ∀ s, lab3 s < 10 := by
  unfold lab3 cover3
  decide +kernel

lemma lab3_match : ∀ s t, lab3 s = lab3 t → s = t ∨ Match 3 s t := by
  unfold lab3 cover3 Match countArray
  decide +kernel

def ind3 : Finset (Fin 5 → Bool) :=
  {![false, false, false, false, false], ![false, false, false, false, true], ![false, false, false, true, false], ![false, false, true, false, false], ![false, false, true, true, true], ![false, true, false, false, false], ![true, false, false, false, false], ![true, false, false, false, true], ![true, true, true, false, false], ![true, true, true, true, true]}

lemma ind3_ok : Independent 3 ind3 := by
  unfold Independent ind3 Match countArray
  decide +kernel

lemma ind3_card : ind3.card = 10 := by
  unfold ind3
  decide +kernel

end OMA.P_mo_215343

open OMA.P_mo_215343 in
theorem OMA.solution : type_of% @OMA.S_mo_215343.main := by
  show IsGreatest {k | ∃ S, Independent 1 S ∧ S.card = k} 2 ∧
    IsGreatest {k | ∃ S, Independent 2 S ∧ S.card = k} 4 ∧
    IsGreatest {k | ∃ S, Independent 3 S ∧ S.card = k} 10
  refine ⟨⟨⟨ind1, ind1_ok, ind1_card⟩, ?_⟩, ⟨⟨ind2, ind2_ok, ind2_card⟩, ?_⟩,
    ⟨⟨ind3, ind3_ok, ind3_card⟩, ?_⟩⟩
  · rintro k ⟨S, hS, rfl⟩
    exact upper 1 2 lab1 lab1_lt lab1_match S hS
  · rintro k ⟨S, hS, rfl⟩
    exact upper 2 4 lab2 lab2_lt lab2_match S hS
  · rintro k ⟨S, hS, rfl⟩
    exact upper 3 10 lab3 lab3_lt lab3_match S hS
