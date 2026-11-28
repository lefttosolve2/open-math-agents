import OMAStatements.S_oeis_a288602
import Mathlib

namespace OMA.A288602

open OMA.S_oeis_a288602 Filter

def initialWord : List Bool :=
  [false, true, false, false, true, false, true, false,
   false, true, true, false, false, true, false, true,
   true]

lemma stable (tail : List Bool) :
    (step (initialWord ++ tail)).take 17 = initialWord := by
  rfl

lemma word_prefix (k : ℕ) : (word (k + 5)).take 17 = initialWord := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (step (word (k + 5))).take 17 = initialWord
    have h : word (k + 5) = initialWord ++ (word (k + 5)).drop 17 := by
      calc
        _ = (word (k + 5)).take 17 ++ (word (k + 5)).drop 17 :=
          (List.take_append_drop 17 _).symm
        _ = _ := by rw [ih]
    rw [h]
    exact stable _

lemma eventually_prefix :
    ∀ᶠ t : ℕ in atTop, ∃ tail, word t = initialWord ++ tail := by
  filter_upwards [eventually_ge_atTop 5] with t ht
  have hp := word_prefix (t - 5)
  rw [Nat.sub_add_cancel ht] at hp
  exact ⟨(word t).drop 17, by rw [← hp, List.take_append_drop]⟩

lemma first_eight : ∀ᶠ t : ℕ in atTop,
    (places true 1 (word t)).take 8 = [2, 5, 7, 10, 11, 14, 16, 17] := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

lemma witness_position : isPosition 2 5 := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

end OMA.A288602

open OMA.S_oeis_a288602 OMA.A288602 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288602.main) := by
  rintro ⟨a, positions, _, bounds⟩
  have hp := positions 2 (by decide)
  obtain ⟨t, ht, hw⟩ := (hp.and witness_position).exists
  have ha : a 2 = 5 := Option.some.inj (ht.symm.trans hw)
  have bad := (bounds 2 (by decide)).1
  norm_num [ha] at bad <;> linarith
