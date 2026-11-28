import OMAStatements.S_oeis_a288730
import Mathlib

namespace OMA.A288730

open OMA.S_oeis_a288730 Filter

def initialWord : List Bool :=
  [false, false, true, true, false, true, true, false,
   false, false, false, false, true, true, false, true,
   true, false, true, true, false, true, true, false,
   false, false, false, false, true, true, false, true]

lemma stable_four (tail : List Bool) :
    (step (step (step (step (initialWord ++ tail))))).take 32 = initialWord := by
  rfl

lemma word_prefix (k : ℕ) : (word (4 * k + 12)).take 32 = initialWord := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 * (k + 1) + 12 = (4 * k + 12) + 4 by omega]
    change (step (step (step (step (word (4 * k + 12)))))).take 32 = initialWord
    have h : word (4 * k + 12) = initialWord ++ (word (4 * k + 12)).drop 32 := by
      calc
        _ = (word (4 * k + 12)).take 32 ++ (word (4 * k + 12)).drop 32 :=
          (List.take_append_drop 32 _).symm
        _ = _ := by rw [ih]
    rw [h]
    exact stable_four _

lemma eventually_prefix :
    ∀ᶠ t : ℕ in atTop, ∃ tail, word (4 * t) = initialWord ++ tail := by
  filter_upwards [eventually_ge_atTop 3] with t ht
  have hp := word_prefix (t - 3)
  rw [show 4 * (t - 3) + 12 = 4 * t by omega] at hp
  exact ⟨(word (4 * t)).drop 32, by rw [← hp, List.take_append_drop]⟩

lemma first_eight : ∀ᶠ t : ℕ in atTop,
    (places false 1 (word (4 * t))).take 8 = [1, 2, 5, 8, 9, 10, 11, 12] := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  change (places false 1 (word (4 * t))).take 8 = _
  rw [h]
  rfl

lemma witness_position : isPosition 1 1 := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  change (places false 1 (word (4 * t)))[0]? = some 1
  rw [h]
  rfl

end OMA.A288730

open OMA.S_oeis_a288730 OMA.A288730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288730.main) := by
  rintro ⟨a, positions, _, bounds⟩
  have hp := positions 1 (by decide)
  obtain ⟨t, ht, hw⟩ := (hp.and witness_position).exists
  have ha : a 1 = 1 := Option.some.inj (ht.symm.trans hw)
  have bad := (bounds 1 (by decide)).2
  norm_num [ha] at bad
