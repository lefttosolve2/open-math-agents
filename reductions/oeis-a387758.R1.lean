import OMAStatements.S_oeis_a387758

-- Reduction oeis-a387758.R1 of A387758: Lexicographically earliest infinite sequence of distinct positive numbers such that, for n > 2, a(n) shares a factor with a(n-1) a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A387758: existence of a good sequence, and surjectivity

`terms k` lists the first `k` greedy choices. Each term is the least value that some `Good`
sequence (positive, distinct, alternating gcd rule) takes there while agreeing with the prefix.

* `H1` (provable): a `Good` sequence exists. A witness is `f n = F n * F (n + 1)` with `F` the
  Fermat numbers. It is strictly increasing, so only the branch `a(n-2) < a(n-1)` of the rule is
  used. `F n` divides `f (n - 1)` and `f n`, and Fermat numbers are pairwise coprime, so
  `f n` is coprime to `f (n - 2)`.
* `H2` (open core, the OEIS conjecture): every `m ≥ 1` occurs as some `a n`.

`main` gets `MapsTo` and `InjOn` from `H1`. By induction every greedy prefix `terms k` is the
beginning of a `Good` sequence: the set inside the `sInf` is nonempty because the previous
witness takes some value at `k + 1`, and `Nat.sInf_mem` gives a witness for the chosen value.
So `a n = f n` for a `Good` sequence `f` that agrees with the prefix up to `n`, which is positive
and injective there. `SurjOn` is `H2`.
-/

namespace OMA.R_oeis_a387758_R1

open OMA.S_oeis_a387758

/-- Provable: some infinite sequence of distinct positive numbers obeys the rule. -/
def H1 : Prop := ∃ f : ℕ → ℕ, Good f

/-- Open: every positive integer occurs in the sequence. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem terms_length (k : ℕ) : (terms k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

/-- Later prefixes extend earlier ones. -/
theorem terms_getD {k n : ℕ} (hkn : k ≤ n) {i : ℕ} (hi : i < k) :
    (terms n).getD i 0 = (terms k).getD i 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hlen : i < (terms n).length := by rw [terms_length]; omega
    rw [show terms (n + 1) = terms n ++ [sInf {v | ∃ f, Good f ∧
        (∀ i < n, f (i + 1) = (terms n).getD i 0) ∧ f (n + 1) = v}] from rfl,
      List.getD_append _ _ _ _ hlen, ih]

/-- Every greedy prefix is the beginning of a good sequence. -/
theorem extendable (h1 : H1) (k : ℕ) :
    ∃ f, Good f ∧ ∀ i < k, f (i + 1) = (terms k).getD i 0 := by
  induction k with
  | zero =>
    obtain ⟨f, hf⟩ := h1
    exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨f, hf, hfk⟩ := ih
    have hne : {v | ∃ f, Good f ∧ (∀ i < k, f (i + 1) = (terms k).getD i 0) ∧
        f (k + 1) = v}.Nonempty := ⟨f (k + 1), f, hf, hfk, rfl⟩
    obtain ⟨g, hg, hgk, hgv⟩ := Nat.sInf_mem hne
    refine ⟨g, hg, fun i hi => ?_⟩
    rw [show terms (k + 1) = terms k ++ [sInf {v | ∃ f, Good f ∧
        (∀ i < k, f (i + 1) = (terms k).getD i 0) ∧ f (k + 1) = v}] from rfl]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [terms_length]; exact hi)]
      exact hgk i hi
    · rw [List.getD_append_right _ _ _ _ (by rw [terms_length]), terms_length, Nat.sub_self]
      exact hgv

/-- A good sequence agreeing with the prefix `terms N` agrees with `a` up to `N`. -/
theorem a_eq {n N : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f (i + 1) = (terms N).getD i 0) : f n = a n := by
  have h := hf (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at h
  rw [h]
  exact terms_getD hnN (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387758.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    change 1 ≤ a n
    obtain ⟨f, ⟨hpos, _, _⟩, hf⟩ := extendable h1 n
    rw [← a_eq hn le_rfl f hf]
    exact hpos n hn
  · intro n hn n' hn' heq
    change 1 ≤ n at hn
    change 1 ≤ n' at hn'
    obtain ⟨f, ⟨_, hinj, _⟩, hf⟩ := extendable h1 (n + n')
    have e1 := a_eq hn (by omega) f hf
    have e2 := a_eq hn' (by omega) f hf
    exact hinj hn hn' (e1.trans (heq.trans e2.symm))
  · intro m hm
    obtain ⟨n, hn, h⟩ := h2 m hm
    exact ⟨n, hn, h⟩

end OMA.R_oeis_a387758_R1
