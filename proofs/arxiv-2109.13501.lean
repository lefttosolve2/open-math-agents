import OMAStatements.S_arxiv_2109_13501
import Mathlib
open OMA.S_arxiv_2109_13501

private def L {n : ℕ} (j : Fin n) :=
  (List.finRange n).filterMap fun i => if i = j then none else some (Move.conj i j true)

private theorem hcoord {n : ℕ} (j : Fin n) (l : List (Fin n)) (hn : l.Nodup)
    (x : Fin n → R) (k : Fin n) :
    (l.filterMap fun i => if i = j then none else some (Move.conj i j true)).foldr onCoordinates x k =
    if k ∈ l ∧ k ≠ j then LaurentPolynomial.T 1 * x k + (1 - LaurentPolynomial.T 1) * x j else x k := by
  induction l generalizing k with
  | nil => simp
  | cons i l ih =>
    have hh := List.nodup_cons.mp hn
    by_cases hij : i = j
    · subst i
      by_cases h : k = j <;> simp [h, ih hh.2]
    · simp only [List.filterMap_cons, if_neg hij, List.foldr_cons, onCoordinates, if_true, ih hh.2]
      by_cases h : k = i
      · subst k
        simp [hij, hh.1]
      · simp [h]

private theorem hd {n : ℕ} (j : Fin n) (x : Fin n → R) (k : Fin n) :
    (L j).foldr onCoordinates x k = LaurentPolynomial.T 1 * x k + (1 - LaurentPolynomial.T 1) * x j := by
  unfold L
  rw [hcoord j _ (List.nodup_finRange n)]
  simp only [List.mem_finRange, true_and]
  by_cases h : k = j
  · subst k
    simp only [ne_eq, not_true_eq_false, if_false]
    ring
  · simp [h]

private theorem hc {n : ℕ} (a b : Fin n) (x : Fin n → R) (i j : Fin n) :
    ((L a ++ L b).foldr onCoordinates x i - (L a ++ L b).foldr onCoordinates x j)^2 =
    ((L b ++ L a).foldr onCoordinates x i - (L b ++ L a).foldr onCoordinates x j)^2 := by
  simp only [List.foldr_append, hd]
  ring

private def im {n : ℕ} (i : Fin n) : Equiv.Perm (Fin 3) :=
  if i.val = 0 then Equiv.swap 0 1 else if i.val = 1 then Equiv.swap 1 2 else 1

private def act {n : ℕ} (g : Move n) (x : Fin n → Equiv.Perm (Fin 3)) : Fin n → Equiv.Perm (Fin 3) :=
  match g with
  | .swap i j => x ∘ Equiv.swap i j
  | .conj i j b => fun k => if k = i then if b then x j * x i * (x j)⁻¹ else (x j)⁻¹ * x i * x j else x k

private theorem mapped {n : ℕ} (l : List (Move n)) (k : Fin n) :
    FreeGroup.lift im (l.foldr onBasis FreeGroup.of k) = l.foldr act im k := by
  induction l generalizing k with
  | nil => simp
  | cons g l ih =>
    cases g with
    | swap i j => simp [onBasis, act, Function.comp_def, ih]
    | conj i j b =>
      by_cases h : k = i <;> cases b <;> simp [onBasis, act, h, ih]

private theorem ne3 : (L (0 : Fin 3) ++ L 1).foldr onBasis FreeGroup.of ≠ (L 1 ++ L (0 : Fin 3)).foldr onBasis FreeGroup.of := by
  intro h
  have e := congrArg (fun f : Fin 3 → FreeGroup (Fin 3) => FreeGroup.lift im (f 0)) h
  simp only [mapped] at e
  exact (by decide : ¬ _) e

private theorem ne4 : (L (0 : Fin 4) ++ L 1).foldr onBasis FreeGroup.of ≠ (L 1 ++ L (0 : Fin 4)).foldr onBasis FreeGroup.of := by
  intro h
  have e := congrArg (fun f : Fin 4 → FreeGroup (Fin 4) => FreeGroup.lift im (f 0)) h
  simp only [mapped] at e
  exact (by decide : ¬ _) e

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main := by
  exact ⟨fun h => ne3 (h _ _ (hc 0 1)), fun h => ne4 (h _ _ (hc 0 1))⟩