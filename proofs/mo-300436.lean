import OMAStatements.S_mo_300436
import Mathlib

-- Problem: mo-300436
-- Upstream: https://mathoverflow.net/questions/300436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux300436
open MvPolynomial OMA.S_mo_300436

lemma pf_cons_cons {R : Type*} [CommRing R] (A : ℕ → ℕ → R) (n a b : ℕ) (l : List ℕ)
    (h : ∀ j : Fin l.length, A a (l.get j) = 0) :
    pf A (n+1) (a :: b :: l) = A a b * pf A n l := by
  show ∑ j : Fin (l.length + 1), (-1:R)^j.val * A a ((b :: l).get j) * pf A n ((b :: l).eraseIdx j.val)
    = _
  rw [Fin.sum_univ_succ]
  have h' : ∀ j : Fin l.length, A a l[j.val] = 0 := fun j => h j
  simp [h']

lemma torus_zero (k m x : ℕ) (hx : 2 * m + 2 ≤ x) : torus k (2 * m) x = 0 := by
  unfold torus
  split_ifs <;> first | rfl | omega

lemma torus_one (k m : ℕ) (hm : m < k) : torus k (2 * m) (2 * m + 1) = X ⟨m, hm⟩ := by
  unfold torus
  have h1 : 2 * m / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h1, h2, hm]

lemma gen (k : ℕ) : ∀ n m : ℕ, m + n = k →
    pf (torus k) n (List.range' (2 * m) (2 * n)) =
      ∏ i ∈ Finset.univ.filter (fun i : Fin k => m ≤ i.val), X i := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have : Finset.univ.filter (fun i : Fin k => m ≤ i.val) = ∅ := by
      ext i; have := i.2; simp; omega
    rw [this]; simp [pf]
  | succ n ih =>
    intro m hm
    have hmk : m < k := by omega
    have hl : List.range' (2 * m) (2 * (n + 1)) =
        (2 * m) :: (2 * m + 1) :: List.range' (2 * (m + 1)) (2 * n) := by
      have : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [this, List.range'_succ, List.range'_succ]
      have h2 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [h2]
    rw [hl, pf_cons_cons, torus_one k m hmk, ih (m + 1) (by omega)]
    · have : Finset.univ.filter (fun i : Fin k => m ≤ i.val) =
          insert ⟨m, hmk⟩ (Finset.univ.filter (fun i : Fin k => m + 1 ≤ i.val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [this, Finset.prod_insert (by simp)]
    · intro j
      apply torus_zero
      have := j.2
      simp [List.get_eq_getElem, List.getElem_range']
      omega

end OMA.Aux300436

theorem OMA.solution : type_of% @OMA.S_mo_300436.main := by
  intro k
  unfold OMA.S_mo_300436.eulerClassPolynomial
  rw [List.range_eq_range']
  have := OMA.Aux300436.gen k k 0 (by omega)
  simpa using this
