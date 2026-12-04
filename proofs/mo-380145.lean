import OMAStatements.S_mo_380145
import Mathlib

namespace OMA.X_mo_380145

open OMA.S_mo_380145

def U (p q : ℕ) : List Letter :=
  [.one] ++ List.replicate p .a ++ List.replicate q .b ++ [.one]

def V (p q : ℕ) : List Letter :=
  [.one] ++ List.replicate p .b ++ List.replicate q .a ++ [.one]

def P (p : ℕ) : List (Option Letter × Option Letter) :=
  [(some .one, some .one)] ++ List.replicate p (some .a, some .b)

def R (q : ℕ) : List (Option Letter × Option Letter) :=
  List.replicate q (some .b, some .a) ++ [(some .one, some .one)]

lemma conv_rep (p : ℕ) (x y : Letter) (t s : List Letter) :
    convolution (List.replicate p x ++ t) (List.replicate p y ++ s) =
      List.replicate p (some x, some y) ++ convolution t s := by
  induction p with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    show (some x, some y) :: convolution (List.replicate n x ++ t) (List.replicate n y ++ s) = _
    rw [ih]

lemma conv_UV (p q : ℕ) : convolution (U p q) (V p q) = P p ++ R q := by
  have hU : U p q = .one :: (List.replicate p .a ++ (List.replicate q .b ++ [.one])) := by
    simp [U]
  have hV : V p q = .one :: (List.replicate p .b ++ (List.replicate q .a ++ [.one])) := by
    simp [V]
  rw [hU, hV]
  show (some Letter.one, some Letter.one) :: convolution _ _ = _
  rw [conv_rep, conv_rep]
  simp [P, R]
  rfl

lemma U_mem (L : Language Letter) (h : ∀ m n : ℤ, normalForm m n ∈ L) (p q : ℕ) :
    U p q ∈ L := by
  have : U p q = normalForm p q := by
    simp [U, normalForm, power]
  rw [this]; exact h _ _

lemma power_neg (pos neg : Letter) (n : ℕ) :
    power pos neg (-(n : ℤ)) = List.replicate n neg := by
  unfold power
  rcases n with _ | n
  · simp
  · rw [if_neg (by omega)]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]

lemma V_mem (L : Language Letter) (h : ∀ m n : ℤ, normalForm m n ∈ L)
    (hinv : ∀ w ∈ L, inverseWord w ∈ L) (p q : ℕ) : V p q ∈ L := by
  have : V p q = inverseWord (normalForm (-(q : ℤ)) (-(p : ℤ))) := by
    simp only [V, inverseWord, normalForm, power_neg, List.reverse_append, List.map_append,
      List.reverse_replicate, List.map_replicate, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append]
    rfl
  rw [this]; exact hinv _ (h _ _)

lemma val_U (p q : ℕ) : wordValue (U p q) = ((p : ℤ), (q : ℤ)) := by
  simp [wordValue, U, List.map_replicate, List.sum_replicate, Letter.value]

lemma val_V (p q : ℕ) : wordValue (V p q) = ((q : ℤ), (p : ℤ)) := by
  simp [wordValue, V, List.map_replicate, List.sum_replicate, Letter.value]

end OMA.X_mo_380145

open OMA.S_mo_380145 OMA.X_mo_380145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, -, hnf, hinv, hmult⟩
  obtain ⟨σ, _, M, hM⟩ := hmult .one
  have acc : ∀ p q : ℕ, convolution (U p q) (V p q) ∈ M.accepts ↔ p = q := by
    intro p q
    rw [hM, val_U, val_V]
    have key : (((p : ℤ), (q : ℤ)) + Letter.one.value = ((q : ℤ), (p : ℤ))) ↔ p = q := by
      constructor
      · intro h
        have := congrArg Prod.fst h
        simp [Letter.value] at this
        exact_mod_cast this
      · rintro rfl
        simp [Letter.value]
    rw [key]
    constructor
    · rintro ⟨-, -, h⟩; exact h
    · rintro rfl; exact ⟨U_mem L hnf _ _, V_mem L hnf hinv _ _, rfl⟩
  let f : Fin (Fintype.card σ + 1) → σ := fun i => M.eval (P i)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h1 := (acc i i).2 rfl
  rw [conv_UV, DFA.mem_accepts] at h1
  have h2 : convolution (U j i) (V j i) ∈ M.accepts := by
    rw [conv_UV, DFA.mem_accepts]
    unfold DFA.eval at h1 ⊢
    rw [DFA.evalFrom_of_append] at h1 ⊢
    have : M.evalFrom M.start (P j) = M.evalFrom M.start (P i) := hf.symm
    rw [this]; exact h1
  have := (acc j i).1 h2
  exact hij (Fin.ext this.symm)
