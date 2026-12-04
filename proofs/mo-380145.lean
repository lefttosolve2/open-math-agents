import OMAStatements.S_mo_380145
import Mathlib

/-!
The statement is false. Take the automaton for the identity generator. For every k at least 1
the words 1 a^k b^k 1 (a normal form) and 1 b^k a^k 1 (the inverse of the normal form of
(-k,-k)) lie in the language and have the same value, so the padded word read by the automaton,
namely a run of k letters (a,b) followed by k letters (b,a) framed by (1,1), is accepted.
By pigeonhole two different lengths i and j of the first block lead to the same state, so the
word with i letters (a,b) followed by j letters (b,a) is also accepted. It is the padded pair of
1 a^i b^j 1 and 1 b^i a^j 1, whose values (i,j) and (j,i) differ: contradiction.
-/

open OMA.S_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hnf, hinv, hgen⟩
  obtain ⟨σ, _, M, hM⟩ := hgen Letter.one
  have happ : ∀ (u v u' v' : List Letter), u.length = v.length →
      List.zipWithAll Prod.mk (u ++ u') (v ++ v') =
        List.zipWithAll Prod.mk u v ++ List.zipWithAll Prod.mk u' v' := by
    intro u
    induction u with
    | nil =>
      intro v u' v' h
      cases v with
      | nil => simp
      | cons y v => simp at h
    | cons x u ih =>
      intro v u' v' h
      cases v with
      | nil => simp at h
      | cons y v =>
        simp only [List.cons_append, List.zipWithAll_cons_cons, List.length_cons] at h ⊢
        rw [ih v u' v' (by omega)]
  have hconv : ∀ i j : ℕ,
      convolution ([Letter.one] ++ List.replicate i Letter.a ++ List.replicate j Letter.b ++
          [Letter.one])
        ([Letter.one] ++ List.replicate i Letter.b ++ List.replicate j Letter.a ++ [Letter.one]) =
      [(some Letter.one, some Letter.one)] ++ List.replicate i (some Letter.a, some Letter.b) ++
        List.replicate j (some Letter.b, some Letter.a) ++ [(some Letter.one, some Letter.one)] := by
    intro i j
    simp [convolution, happ]
  have hval1 : ∀ i j : ℕ, wordValue ([Letter.one] ++ List.replicate i Letter.a ++
      List.replicate j Letter.b ++ [Letter.one]) = ((i : ℤ), (j : ℤ)) := by
    intro i j
    simp [wordValue, Letter.value]
  have hval2 : ∀ i j : ℕ, wordValue ([Letter.one] ++ List.replicate i Letter.b ++
      List.replicate j Letter.a ++ [Letter.one]) = ((j : ℤ), (i : ℤ)) := by
    intro i j
    simp [wordValue, Letter.value]
  have hU : ∀ k : ℕ, ([Letter.one] ++ List.replicate k Letter.a ++ List.replicate k Letter.b ++
      [Letter.one]) ∈ L := by
    intro k
    have h := hnf k k
    simpa [normalForm, power] using h
  have hW : ∀ k : ℕ, 0 < k → ([Letter.one] ++ List.replicate k Letter.b ++
      List.replicate k Letter.a ++ [Letter.one]) ∈ L := by
    intro k hk
    have h := hinv _ (hnf (-(k : ℤ)) (-(k : ℤ)))
    simpa [inverseWord, normalForm, power, Letter.inv, hk.ne'] using h
  have hacc : ∀ n : ℕ, M.evalFrom (M.evalFrom M.start ([(some Letter.one, some Letter.one)] ++
      List.replicate (n + 1) (some Letter.a, some Letter.b)))
      (List.replicate (n + 1) (some Letter.b, some Letter.a) ++
        [(some Letter.one, some Letter.one)]) ∈ M.accept := by
    intro n
    have h := (hM _ _).2 ⟨hU (n + 1), hW (n + 1) (Nat.succ_pos n),
      by rw [hval1, hval2]; simp [Letter.value]⟩
    rw [hconv, DFA.mem_accepts, DFA.eval] at h
    rw [← DFA.evalFrom_of_append]
    simpa only [List.append_assoc] using h
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card σ + 1) => M.evalFrom M.start
      ([(some Letter.one, some Letter.one)] ++
        List.replicate (k.val + 1) (some Letter.a, some Letter.b))) (by simp)
  have h2 : convolution ([Letter.one] ++ List.replicate (i.val + 1) Letter.a ++
      List.replicate (j.val + 1) Letter.b ++ [Letter.one])
      ([Letter.one] ++ List.replicate (i.val + 1) Letter.b ++
        List.replicate (j.val + 1) Letter.a ++ [Letter.one]) ∈ M.accepts := by
    rw [hconv, DFA.mem_accepts, DFA.eval]
    have h := hacc j.val
    rw [← hf, ← DFA.evalFrom_of_append] at h
    simpa only [List.append_assoc] using h
  obtain ⟨-, -, hv⟩ := (hM _ _).1 h2
  rw [hval1, hval2] at hv
  have h3 : ((i.val + 1 : ℕ) : ℤ) = ((j.val + 1 : ℕ) : ℤ) := by
    have := congrArg Prod.fst hv
    simpa [Letter.value] using this
  exact hij (Fin.ext (by omega))
