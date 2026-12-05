import OMAStatements.S_mo_319896
open OMA.S_mo_319896
namespace OMAAux_S_mo_319896

theorem main_aux :
    ∀ (X : Type) (op : X → X → X), (∀ x y z, op x (op y z) = op (op x y) (op x z)) →
      ∀ n : ℕ,
        (∀ (i : ℕ) (h : i + 2 < n) (x : Fin n → X),
          s op i (by omega) (s op (i + 1) h (s op i (by omega) x)) =
            s op (i + 1) h (s op i (by omega) (s op (i + 1) h x))) ∧
        (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (x : Fin n → X), i + 2 ≤ j →
          s op i hi (s op j hj x) = s op j hj (s op i hi x))  := by
  intro X op h n
  constructor
  · intro i hi x
    funext j
    unfold OMA.S_mo_319896.s
    dsimp only
    have a : ¬ i = i + 1 := by omega
    have b : ¬ i = i + 1 + 1 := by omega
    have c : ¬ i + 1 = i := by omega
    have d : ¬ i + 1 + 1 = i := by omega
    have e : ¬ i + 1 + 1 = i + 1 := by omega
    have f : ¬ i + 1 = i + 1 + 1 := by omega
    by_cases h0 : j.val = i
    · simp only [h0, if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f, if_true]
      exact (h _ _ _).symm
    by_cases h1 : j.val = i + 1
    · simp only [h1, if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f, if_true]
    by_cases h2 : j.val = i + 1 + 1
    · simp only [h2, if_neg a, if_neg b, if_neg c, if_neg d, if_neg e, if_neg f, if_true]
    simp only [if_neg h0, if_neg h1, if_neg h2]
  · intro i j hi hj x hij
    funext l
    unfold OMA.S_mo_319896.s
    dsimp only
    have a : ¬ i = j := by omega
    have b : ¬ i = j + 1 := by omega
    have c : ¬ i + 1 = j := by omega
    have d : ¬ i + 1 = j + 1 := by omega
    have a' : ¬ j = i := by omega
    have b' : ¬ j = i + 1 := by omega
    have c' : ¬ j + 1 = i := by omega
    have d' : ¬ j + 1 = i + 1 := by omega
    by_cases h0 : l.val = i
    · simp only [h0, if_neg a, if_neg b, if_neg c, if_neg d, if_true]
    by_cases h1 : l.val = i + 1
    · simp only [h1, if_neg a, if_neg b, if_neg c, if_neg d, if_neg (show ¬ i + 1 = i by omega), if_true]
    by_cases h2 : l.val = j
    · simp only [h2, if_neg a', if_neg b', if_neg c', if_neg d', if_true]
    by_cases h3 : l.val = j + 1
    · simp only [h3, if_neg a', if_neg b', if_neg c', if_neg d', if_neg (show ¬ j + 1 = j by omega), if_true]
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
end OMAAux_S_mo_319896

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by exact @OMAAux_S_mo_319896.main_aux
