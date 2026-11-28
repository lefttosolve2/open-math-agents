import OMAStatements.S_oeis_a288307
import Mathlib

namespace OMA.A288307

open OMA.S_oeis_a288307 Filter

def initialWord : List Bool :=
  [false, false, true, false, true, true, false, false,
   true, true, false, true, true, false, false, false,
   true, false, true, true, false, true, true, false]

lemma stable (tail : List Bool) :
    (step (initialWord ++ tail)).take 24 = initialWord := by
  rfl

lemma word_prefix (k : ℕ) : (word (k + 4)).take 24 = initialWord := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (step (word (k + 4))).take 24 = initialWord
    have h : word (k + 4) = initialWord ++ (word (k + 4)).drop 24 := by
      calc
        _ = (word (k + 4)).take 24 ++ (word (k + 4)).drop 24 :=
          (List.take_append_drop 24 _).symm
        _ = _ := by rw [ih]
    rw [h]
    exact stable _

lemma eventually_prefix :
    ∀ᶠ t : ℕ in atTop, ∃ tail, word t = initialWord ++ tail := by
  filter_upwards [eventually_ge_atTop 4] with t ht
  have hp := word_prefix (t - 4)
  rw [Nat.sub_add_cancel ht] at hp
  exact ⟨(word t).drop 24, by rw [← hp, List.take_append_drop]⟩

lemma first_eight : ∀ᶠ t : ℕ in atTop,
    (places false 1 (word t)).take 8 = [1, 2, 4, 7, 8, 11, 14, 15] := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

lemma first_position : isPosition 1 1 := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

end OMA.A288307

open OMA.S_oeis_a288307 OMA.A288307 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288307.main) := by
  rintro ⟨a, positions, bounds⟩
  have hp := positions 1 (by decide)
  obtain ⟨t, ht, hfirst⟩ := (hp.and first_position).exists
  have ha : a 1 = 1 := Option.some.inj (ht.symm.trans hfirst)
  have bad := (bounds 1 (by decide)).2
  norm_num [ha] at bad
