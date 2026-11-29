import OMAStatements.S_mo_446995
import Mathlib

open OMA.S_mo_446995

namespace OMA.Am49_446995

def gen : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (gen n).flatMap (fun l => [(-1) :: l, 0 :: l, 1 :: l])

def dotL : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotL as bs
  | _, _ => 0

def cand (n : ℕ) : List (List ℤ) :=
  (gen n).filter (fun l => decide (l.sum = 0) && l.any (fun x => decide (x ≠ 0)))

def search : ℕ → List (List ℤ) → Bool
  | 0, _ => true
  | k + 1, cs => cs.any (fun c => search k (cs.filter (fun d => decide (dotL c d = 0))))

lemma dotL_ofFn : ∀ (n : ℕ) (a b : Fin n → ℤ), dotL (List.ofFn a) (List.ofFn b) = ∑ j, a j * b j := by
  intro n
  induction n with
  | zero => intro a b; simp [dotL]
  | succ n ih =>
    intro a b
    rw [List.ofFn_succ, List.ofFn_succ, dotL, ih, Fin.sum_univ_succ]

lemma mem_gen : ∀ (n : ℕ) (v : Fin n → ℤ), (∀ j, v j ∈ ({-1, 0, 1} : Finset ℤ)) →
    List.ofFn v ∈ gen n := by
  intro n
  induction n with
  | zero => intro v _; simp [gen]
  | succ n ih =>
    intro v hv
    rw [List.ofFn_succ, gen, List.mem_flatMap]
    refine ⟨List.ofFn (fun i => v i.succ), ih _ (fun j => hv _), ?_⟩
    have := hv 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h <;> simp [h]

lemma sound : ∀ (k : ℕ) (cs : List (List ℤ)) (w : Fin k → List ℤ), (∀ i, w i ∈ cs) →
    (∀ i j, i ≠ j → dotL (w i) (w j) = 0) → search k cs = true := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [search]
  | succ k ih =>
    intro cs w hw hd
    rw [search, List.any_eq_true]
    refine ⟨w 0, hw 0, ?_⟩
    apply ih _ (fun i => w i.succ)
    · intro i
      rw [List.mem_filter]
      exact ⟨hw _, by simpa using hd 0 i.succ (Fin.succ_ne_zero i).symm⟩
    · intro i j hij
      exact hd _ _ (fun h => hij (Fin.succ_injective _ h))

lemma noex (n : ℕ) (h : search (n - 1) (cand n) = false) :
    ¬ ∃ v : Fin (n - 1) → Fin n → ℤ,
      (∀ i j, v i j ∈ ({-1, 0, 1} : Finset ℤ)) ∧ (∀ i, v i ≠ 0) ∧
      (∀ i, ∑ j, v i j = 0) ∧
      (∀ i k, i ≠ k → ∑ j, v i j * v k j = 0) := by
  rintro ⟨v, hb, hn, hs, ho⟩
  have := sound (n - 1) (cand n) (fun i => List.ofFn (v i)) ?_ ?_
  · rw [h] at this; exact Bool.false_ne_true this
  · intro i
    unfold cand
    rw [List.mem_filter]
    refine ⟨mem_gen n _ (hb i), ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, v i j ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hn i (funext hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [List.sum_ofFn]; exact hs i, ?_⟩
    rw [List.any_eq_true]
    exact ⟨v i j, List.mem_ofFn.2 ⟨j, rfl⟩, by simpa using hj⟩
  · intro i j hij
    rw [dotL_ofFn]; exact ho i j hij

end OMA.Am49_446995

open OMA.Am49_446995 in
theorem OMA.solution : type_of% @OMA.S_mo_446995.main := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact noex 3 (by decide +kernel)
  · exact noex 5 (by decide +kernel)
