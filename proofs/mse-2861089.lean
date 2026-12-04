import OMAStatements.S_mse_2861089

/-!
# The binomial upper bound for two-colour Ramsey numbers

Proof of `OMA.S_mse_2861089.main` (the Erdős–Szekeres bound): if the pairs of a finite set `s`
are coloured with two colours and `|s| ≥ C(a + b, a)`, then `s` contains `a + 1` points all of
whose pairs have the first colour, or `b + 1` points all of whose pairs have the second colour.
In particular `4 ^ n` points contain a monochromatic set of size `n + 1`.

Method (the standard double induction, on `a` and then on `b`). If `a = 0` or `b = 0` a single
point is enough. Otherwise pick `v ∈ s` and split the other points of `s` by the colour of their
pair with `v`. By Pascal's rule `C(a + b + 2, a + 1) = C(a + b + 1, a) + C(a + b + 1, a + 1)`,
and the two classes have `|s| - 1` points together, so the first has at least
`C(a + (b + 1), a)` points or the second has at least `C((a + 1) + b, a + 1)` points. In the
first case the induction hypothesis for `(a, b + 1)` gives inside the first class either `a + 1`
points of the first colour, to which `v` can be added, or `b + 2` points of the second colour.
The second case is symmetric, with the induction hypothesis for `(a + 1, b)`. The bound for
`4 ^ n` follows from `C(2 n, n) ≤ 2 ^ (2 n)`.
-/

namespace OMA.RamseyBound

open OMA.S_mse_2861089

/-- One point of a nonempty set is monochromatic in either colour. -/
lemma one {V : Type} (c : V → V → Bool) (k : Bool) (s : Finset V) (h : 1 ≤ s.card) :
    ∃ t ⊆ s, 0 + 1 ≤ t.card ∧ monochromatic c k t := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  exact ⟨{v}, by simpa using hv, by simp, fun x hx y hy h => by simp_all⟩

/-- A `k`-monochromatic set inside the `k`-neighbourhood of `v` extends by `v`. -/
lemma ext {V : Type} [DecidableEq V] (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) (k : Bool)
    (s t : Finset V) (v : V) (hv : v ∈ s) (m : ℕ) (ht : t ⊆ (s.erase v).filter (c v · = k))
    (hm : m ≤ t.card) (h : monochromatic c k t) :
    ∃ t ⊆ s, m + 1 ≤ t.card ∧ monochromatic c k t := by
  have hvt : v ∉ t := fun h => by simpa using ht h
  refine ⟨insert v t, Finset.insert_subset hv fun u hu => Finset.mem_of_mem_erase
    (Finset.mem_of_mem_filter u (ht hu)), by rw [Finset.card_insert_of_notMem hvt]; omega, ?_⟩
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with ex | hx <;> rcases Finset.mem_insert.mp hy with ey | hy
  · exact absurd (ex.trans ey.symm) hxy
  · rw [ex]; exact (Finset.mem_filter.mp (ht hy)).2
  · rw [ey, hc]; exact (Finset.mem_filter.mp (ht hx)).2
  · exact h x hx y hy hxy

/-- The Erdős–Szekeres bound. -/
lemma ramsey {V : Type} [DecidableEq V] (c : V → V → Bool) (hc : ∀ x y, c x y = c y x) (a : ℕ) :
    ∀ (b : ℕ) (s : Finset V), (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ monochromatic c true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ monochromatic c false t) := by
  induction a with
  | zero => exact fun b s h => .inl (one c true s (by simpa using h))
  | succ a iha =>
    intro b
    induction b with
    | zero => exact fun s h => .inr (one c false s (by simpa using h))
    | succ b ihb =>
      intro s h
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.choose_pos (by omega)) h)
      have hsum := Finset.card_filter_add_card_filter_not (s := s.erase v) (c v · = true)
      simp only [Bool.not_eq_true, Finset.card_erase_of_mem hv] at hsum
      rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by ring, Nat.choose_succ_succ',
        show a + (b + 1) = a + 1 + b by ring] at h
      rcases (by omega : (a + 1 + b).choose a ≤ ((s.erase v).filter (c v · = true)).card ∨
          (a + 1 + b).choose (a + 1) ≤ ((s.erase v).filter (c v · = false)).card) with h1 | h2
      · rcases iha (b + 1) _ (by rwa [show a + (b + 1) = a + 1 + b by ring]) with
          ⟨t, ht, hm, h⟩ | ⟨t, ht, hm, h⟩
        · exact .inl (ext c hc true s t v hv _ ht hm h)
        · exact .inr ⟨t, ht.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hm, h⟩
      · rcases ihb _ h2 with ⟨t, ht, hm, h⟩ | ⟨t, ht, hm, h⟩
        · exact .inl ⟨t, ht.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)), hm, h⟩
        · exact .inr (ext c hc false s t v hv _ ht hm h)

end OMA.RamseyBound

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ c hc
  refine ⟨OMA.RamseyBound.ramsey c hc, fun n s hs => ?_⟩
  have h4 : (2 : ℕ) ^ (n + n) = 4 ^ n := by rw [← two_mul, pow_mul]; norm_num
  rcases OMA.RamseyBound.ramsey c hc n n s
    (((Nat.choose_le_two_pow _ _).trans h4.le).trans hs) with ⟨t, h⟩ | ⟨t, h⟩
  · exact ⟨true, t, h⟩
  · exact ⟨false, t, h⟩
