import OMAStatements.S_oeis_a283794
import Mathlib

namespace OMA.A283794

open OMA.S_oeis_a283794 Filter

def initialWord : List Bool :=
  [true, false, false, true, false, true, false, false,
   true, true, false, false, true, false, true, true]

lemma stable (tail : List Bool) :
    (step (initialWord ++ tail)).take 16 = initialWord := by
  rfl

lemma word_prefix (k : ℕ) : (word (k + 5)).take 16 = initialWord := by
  induction k with
  | zero => decide
  | succ k ih =>
    change (step (word (k + 5))).take 16 = initialWord
    have h : word (k + 5) = initialWord ++ (word (k + 5)).drop 16 := by
      calc
        _ = (word (k + 5)).take 16 ++ (word (k + 5)).drop 16 :=
          (List.take_append_drop 16 _).symm
        _ = _ := by rw [ih]
    rw [h]
    exact stable _

lemma eventually_prefix :
    ∀ᶠ t : ℕ in atTop, ∃ tail, word t = initialWord ++ tail := by
  filter_upwards [eventually_ge_atTop 5] with t ht
  have hp := word_prefix (t - 5)
  rw [Nat.sub_add_cancel ht] at hp
  exact ⟨(word t).drop 16, by rw [← hp, List.take_append_drop]⟩

lemma first_eight : ∀ᶠ t : ℕ in atTop,
    (places true 1 (word t)).take 8 = [1, 4, 6, 9, 10, 13, 15, 16] := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

lemma first_position : isPosition 1 1 := by
  filter_upwards [eventually_prefix] with t ht
  obtain ⟨tail, h⟩ := ht
  rw [h]
  rfl

end OMA.A283794

open OMA.S_oeis_a283794 OMA.A283794 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283794.main) := by
  rintro ⟨a, positions, _, bounds⟩
  have hp := positions 1 (by decide)
  obtain ⟨t, ht, hfirst⟩ := (hp.and first_position).exists
  have ha : a 1 = 1 := Option.some.inj (ht.symm.trans hfirst)
  have bad := (bounds 1 (by decide)).2
  norm_num [ha] at bad
