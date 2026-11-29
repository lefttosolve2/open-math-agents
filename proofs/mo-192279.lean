import OMAStatements.S_mo_192279
import Mathlib

/-!
# The independence number of the Hamming graph `H(d, q)` is `q^(d-1)`

Write `d = n + 1` and split a word into its first letter and its tail (the other `n` letters).

* Upper bound: two different words of an independent set have different tails, since words
  with the same tail differ in the first letter only. So an independent set has at most `q^n`
  words.
* Lower bound: the words whose first letter is the sum of the other letters in `Fin q` form an
  independent set with `q^n` elements. If two of them differ in exactly one coordinate, that
  coordinate is not the first one (equal tails give equal sums), and if it is a coordinate of
  the tail, the two sums differ, so the first letters differ as well.
-/

open OMA.S_mo_192279

theorem OMA.upper192279 (n q : ℕ) (A : Finset (Fin (n + 1) → Fin q))
    (hA : IsIndep (n + 1) q A) : A.card ≤ q ^ n := by
  have hinj : Set.InjOn (fun x : Fin (n + 1) → Fin q => Fin.tail x)
      (A : Set (Fin (n + 1) → Fin q)) := by
    intro x hx y hy hxy
    by_contra hne
    apply hA x hx y hy
    have h0 : x 0 ≠ y 0 := by
      intro h0
      apply hne
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun hxy j
    have hs : Finset.univ.filter (fun i => x i ≠ y i) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hi0
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
        exact hi (congrFun hxy j)
      · rintro rfl
        exact h0
    rw [hs, Finset.card_singleton]
  calc A.card ≤ (Finset.univ : Finset (Fin n → Fin q)).card :=
        Finset.card_le_card_of_injOn _ (fun x _ => Finset.mem_univ _) hinj
    _ = q ^ n := by simp

theorem OMA.lower192279 (n q : ℕ) (hq : 1 ≤ q) :
    ∃ A : Finset (Fin (n + 1) → Fin q), IsIndep (n + 1) q A ∧ A.card = q ^ n := by
  have hq0 : NeZero q := ⟨by omega⟩
  obtain ⟨g, hgdef⟩ : ∃ g : (Fin n → Fin q) → (Fin (n + 1) → Fin q),
      ∀ t, g t = Fin.cons (∑ i, t i) t := ⟨fun t => Fin.cons (∑ i, t i) t, fun t => rfl⟩
  have hg : Function.Injective g := by
    intro t t' h
    have h1 := congrArg Fin.tail h
    rw [hgdef, hgdef, Fin.tail_cons, Fin.tail_cons] at h1
    exact h1
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · intro x hx y hy hcard
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
    have hiff : ∀ i, g t i ≠ g t' i ↔ i = i0 := by
      intro i
      have h1 := Finset.ext_iff.mp hi0 i
      simpa using h1
    have hsucc : ∀ j : Fin n, t j ≠ t' j ↔ j.succ = i0 := by
      intro j
      have h1 := hiff j.succ
      rw [hgdef, hgdef, Fin.cons_succ, Fin.cons_succ] at h1
      exact h1
    have hzero : (∑ i, t i) ≠ ∑ i, t' i ↔ (0 : Fin (n + 1)) = i0 := by
      have h1 := hiff 0
      rw [hgdef, hgdef, Fin.cons_zero, Fin.cons_zero] at h1
      exact h1
    by_cases h0 : (0 : Fin (n + 1)) = i0
    · have ht : t = t' := by
        funext j
        by_contra hj
        have h1 := (hsucc j).mp hj
        rw [← h0] at h1
        exact Fin.succ_ne_zero j h1
      exact (hzero.mpr h0) (by rw [ht])
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.succ = i0 := Fin.exists_succ_eq.mpr (Ne.symm h0)
      have hsum : ∑ i, t i = ∑ i, t' i := by
        by_contra hs
        exact h0 (hzero.mp hs)
      have hj : t j ≠ t' j := (hsucc j).mpr rfl
      have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase j, t k = t' k := by
        intro k hk
        by_contra hk'
        have h1 := (hsucc k).mp hk'
        exact (Finset.ne_of_mem_erase hk) (Fin.succ_injective _ h1)
      have e1 := Finset.add_sum_erase Finset.univ t (Finset.mem_univ j)
      have e2 := Finset.add_sum_erase Finset.univ t' (Finset.mem_univ j)
      rw [← e1, ← e2, Finset.sum_congr rfl hrest] at hsum
      exact hj (add_right_cancel hsum)
  · rw [Finset.card_image_of_injective _ hg]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_192279.main := by
  intro d q hd hq
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · simpa using OMA.lower192279 n q hq
  · intro A hA
    simpa using OMA.upper192279 n q A hA
