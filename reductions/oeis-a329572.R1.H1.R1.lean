import OMAReductions.R_oeis_a329572_R1
import Mathlib

/-!
A seven-periodic residue pattern with three even entries and four odd entries
allows exactly twelve prime sums in each window. It is enough to construct one
increasing sequence with that pattern and all nearby mixed-parity sums prime.
Such a witness makes the empty prefix extendable, after which each greedy step
preserves extendability by definition.
-/

namespace OMA.R_oeis_a329572_R1_H1_R1

open OMA.S_oeis_a329572

private def EvenExtension : Prop :=
  ∀ shifts : Fin 4 → ℕ, (∀ i, shifts i % 6 = 1 ∧ (shifts i).Prime) → ∀ bound : ℕ,
    ∃ x > bound, x % 6 = 0 ∧ ∀ i, (x + shifts i).Prime

private def OddExtension : Prop :=
  ∀ shifts : Fin 3 → ℕ, (∀ i, shifts i % 6 = 0) → ∀ bound : ℕ,
    ∃ x > bound, x % 6 = 1 ∧ x.Prime ∧ ∀ i, (x + shifts i).Prime

private def slot (i : ℕ) : ℕ := if i % 7 < 3 then 0 else 1

private def Good (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < n, 1 < f i ∧ f i % 6 = slot i ∧ (slot i = 1 → (f i).Prime)) ∧
  (∀ i j : ℕ, i < j → j < n → f i < f j) ∧
  ∀ i j : ℕ, i < j → j < n → j ≤ i + 6 → slot i ≠ slot j → (f i + f j).Prime

private def back (n r : ℕ) : ℕ := (n % 7 + 7 - r) % 7

private def earlier (n : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  if 0 < back n r ∧ back n r ≤ n then f (n - back n r) else if slot r = 0 then 0 else 7

private lemma back_slot {n r : ℕ} (hr : r < 7) (hle : back n r ≤ n) :
    slot (n - back n r) = slot r := by
  have hres : (n - back n r) % 7 = r := by unfold back at *; omega
  simp [slot, hres, Nat.mod_eq_of_lt hr]

private lemma earlier_mod {n r : ℕ} {f : ℕ → ℕ} (hf : Good n f) (hr : r < 7) :
    earlier n f r % 6 = slot r := by
  unfold earlier
  split_ifs with h hz
  · have hi : n - back n r < n := by omega
    rw [(hf.1 _ hi).2.1, back_slot hr h.2]
  · rw [hz]
  · have hs : slot r = 1 := by
      unfold slot at hz ⊢
      split <;> simp_all
    rw [hs]

private lemma earlier_prime {n r : ℕ} {f : ℕ → ℕ} (hf : Good n f) (hr : r < 7)
    (hs : slot r = 1) : (earlier n f r).Prime := by
  unfold earlier
  split_ifs with h hz
  · have hi : n - back n r < n := by omega
    exact (hf.1 _ hi).2.2 ((back_slot hr h.2).trans hs)
  · omega
  · decide

private lemma earlier_eq {n i : ℕ} (f : ℕ → ℕ) (hi : i < n) (hnear : n ≤ i + 6) :
    earlier n f (i % 7) = f i := by
  have heq : back n (i % 7) = n - i := by unfold back; omega
  simp [earlier, heq, show 0 < n - i by omega, show n - i ≤ n by omega,
    show n - (n - i) = i by omega]

private lemma new_term (h1 : EvenExtension) (h2 : OddExtension)
    {n : ℕ} {f : ℕ → ℕ} (hf : Good n f) (b : ℕ) :
    ∃ x > b, x % 6 = slot n ∧ (slot n = 1 → x.Prime) ∧
      ∀ i < n, n ≤ i + 6 → slot i ≠ slot n → (f i + x).Prime := by
  by_cases hn : n % 7 < 3
  · let shifts (i : Fin 4) := earlier n f (3 + (i : ℕ))
    have hshifts (i : Fin 4) : shifts i % 6 = 1 ∧ (shifts i).Prime := by
      have hi := i.isLt
      have hr : 3 + (i : ℕ) < 7 := by omega
      have hs : slot (3 + (i : ℕ)) = 1 := by simp [slot, Nat.mod_eq_of_lt hr]
      exact ⟨(earlier_mod hf hr).trans hs, earlier_prime hf hr hs⟩
    obtain ⟨x, hx, hr, hp⟩ := h1 shifts hshifts b
    refine ⟨x, hx, by simpa [slot, hn] using hr, by simp [slot, hn], ?_⟩
    intro i hi hnear his
    have hres : 3 ≤ i % 7 := by
      by_contra! h
      exact his (by simp [slot, h, hn])
    let j : Fin 4 := ⟨i % 7 - 3, by omega⟩
    have hindex : 3 + (j : ℕ) = i % 7 := by dsimp [j]; omega
    have h := hp j
    change (x + earlier n f (3 + (j : ℕ))).Prime at h
    rwa [hindex, earlier_eq f hi hnear, add_comm] at h
  · let shifts (i : Fin 3) := earlier n f i
    have hshifts (i : Fin 3) : shifts i % 6 = 0 := by
      have hi := i.isLt
      rw [earlier_mod hf (by omega : (i : ℕ) < 7)]
      simp [slot, Nat.mod_eq_of_lt (show (i : ℕ) < 7 by omega), hi]
    obtain ⟨x, hx, hr, hxp, hp⟩ := h2 shifts hshifts b
    refine ⟨x, hx, by simpa [slot, hn] using hr, fun _ => hxp, ?_⟩
    intro i hi hnear his
    have hres : i % 7 < 3 := by
      by_contra! h
      exact his (by simp [slot, not_lt_of_ge h, hn])
    have h := hp ⟨i % 7, hres⟩
    change (x + earlier n f (i % 7)).Prime at h
    rwa [earlier_eq f hi hnear, add_comm] at h

private lemma extend (h1 : EvenExtension) (h2 : OddExtension)
    {n : ℕ} {f : ℕ → ℕ} (hf : Good n f) :
    ∃ x, Good (n + 1) (Function.update f n x) := by
  let bound := max 1 ((Finset.range n).sup f)
  obtain ⟨x, hx, hslot, hxp, hp⟩ := new_term h1 h2 hf bound
  have hbound (i : ℕ) (hi : i < n) : f i < x :=
    (Finset.le_sup (f := f) (Finset.mem_range.mpr hi)).trans_lt
      ((le_max_right 1 _).trans_lt hx)
  have hxpos : 1 < x := (le_max_left 1 _).trans_lt hx
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · simpa [Function.update_of_ne h.ne] using hf.1 i h
    · simpa using And.intro hxpos (And.intro hslot hxp)
  · intro i j hij hj
    have hi : i < n := by omega
    rw [Function.update_of_ne hi.ne]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact hf.2.1 i j hij h
    · simpa using hbound i hi
  · intro i j hij hj hnear hslots
    have hi : i < n := by omega
    rw [Function.update_of_ne hi.ne]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
    · rw [Function.update_of_ne h.ne]
      exact hf.2.2 i j hij h hnear hslots
    · simpa using hp i hi hnear hslots

private noncomputable def prefixes (h1 : EvenExtension) (h2 : OddExtension) :
    (n : ℕ) → {f // Good n f}
  | 0 => ⟨fun _ => 0, by simp [Good]⟩
  | n + 1 =>
    let prev := prefixes h1 h2 n
    let step := extend h1 h2 prev.property
    ⟨Function.update prev.val n step.choose, step.choose_spec⟩

private lemma stable (h1 : EvenExtension) (h2 : OddExtension)
    {i k : ℕ} (hi : i < k) :
    ∀ {n}, k ≤ n → (prefixes h1 h2 n).val i = (prefixes h1 h2 k).val i := by
  intro n hkn
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hne : i ≠ n := ne_of_lt (hi.trans_le hkn)
    simp [prefixes, Function.update_of_ne hne, ih]

private lemma count_pairs : ∀ r : Fin 7,
    ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
      (fun p => p.1 < p.2 ∧ slot ((r : ℕ) + p.1) ≠ slot ((r : ℕ) + p.2))).card = 12 := by
  decide

private lemma valid_witness (h1 : EvenExtension) (h2 : OddExtension) :
    ∃ f : ℕ → ℕ, Valid f := by
  let f (i : ℕ) := (prefixes h1 h2 (i + 1)).val i
  have hgood (n : ℕ) : Good n f := by
    have h := (prefixes h1 h2 n).property
    have heq (i : ℕ) (hi : i < n) : (prefixes h1 h2 n).val i = f i :=
      stable h1 h2 (Nat.lt_succ_self i) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      rw [← heq i hi]
      exact h.1 i hi
    · intro i j hij hj
      rw [← heq i (hij.trans hj), ← heq j hj]
      exact h.2.1 i j hij hj
    · intro i j hij hj hnear hs
      rw [← heq i (hij.trans hj), ← heq j hj]
      exact h.2.2 i j hij hj hnear hs
  refine ⟨f, (show StrictMono f from fun i j hij =>
    (hgood (j + 1)).2.1 i j hij (Nat.lt_succ_self j)).injective, ?_⟩
  intro n
  let r : Fin 7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩
  have hs (j : Fin 7) : slot (n + (j : ℕ)) = slot ((r : ℕ) + (j : ℕ)) := by
    have h : (n + (j : ℕ)) % 7 = (n % 7 + (j : ℕ)) % 7 := by omega
    exact congrArg (fun t : ℕ => if t < 3 then 0 else 1) h
  unfold primeSums
  convert count_pairs r using 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hs p.1, ← hs p.2]
  constructor
  · rintro ⟨hp, hpprime⟩
    refine ⟨hp, ?_⟩
    intro heq
    have hi := (hgood (n + 7)).1 (n + (p.1 : ℕ)) (by have := p.1.isLt; omega)
    have hj := (hgood (n + 7)).1 (n + (p.2 : ℕ)) (by have := p.2.isLt; omega)
    rcases hpprime.eq_two_or_odd with h | h <;> omega
  · rintro ⟨hp, hslots⟩
    have hi := p.1.isLt
    have hj := p.2.isLt
    have hlt : (p.1 : ℕ) < (p.2 : ℕ) := hp
    exact ⟨hp, (hgood (n + 7)).2.2 _ _ (by omega) (by omega) (by omega) hslots⟩

private lemma extendable_empty (h1 : EvenExtension) (h2 : OddExtension) :
    Extendable [] := by
  obtain ⟨f, hf⟩ := valid_witness h1 h2
  exact ⟨f, hf, by simp⟩

private lemma extendable_append {l : List ℕ} (h : Extendable l) :
    ∃ x, Extendable (l ++ [x]) := by
  obtain ⟨f, hf, hl⟩ := h
  refine ⟨f l.length, f, hf, ?_⟩
  intro i hi
  by_cases hlt : i < l.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact hl i hlt
  · have heq : i = l.length := by simp at hi; omega
    subst i
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl

/-- An even term with prime sums against four prescribed primes in the
residue class one modulo six. -/
def H1 : Prop := EvenExtension

/-- A prime term in the residue class one modulo six with prime sums against
three prescribed multiples of six. -/
def H2 : Prop := OddExtension

/-- Prime constellations of the two required sizes give an extendable sequence
and therefore certify every greedy prefix. -/
theorem main : H1 → H2 → OMA.R_oeis_a329572_R1.H1 := by
  intro h1 h2 n
  induction n with
  | zero => exact extendable_empty h1 h2
  | succ n ih =>
    exact Nat.sInf_mem (show {x : ℕ | Extendable (terms n ++ [x])}.Nonempty from
      extendable_append ih)

/-- Simultaneous primality for four forms `6n + c` with all `c ≡ 1 (mod 6)`,
the relevant case of Dickson's conjecture, supplies both extension inputs. -/
theorem extensions_of_prime_quadruples
    (h : ∀ c : Fin 4 → ℕ, (∀ i, c i % 6 = 1) → ∀ bound : ℕ,
      ∃ n > bound, ∀ i, (6 * n + c i).Prime) : H1 ∧ H2 := by
  constructor
  · intro shifts hs bound
    obtain ⟨n, hn, hp⟩ := h shifts (fun i => (hs i).1) bound
    exact ⟨6 * n, by omega, by omega, hp⟩
  · intro shifts hs bound
    let c (i : Fin 4) := if hi : (i : ℕ) < 3 then shifts ⟨i, hi⟩ + 1 else 1
    have hc (i : Fin 4) : c i % 6 = 1 := by
      dsimp [c]
      split
      · rename_i hi
        have := hs ⟨i, hi⟩
        omega
      · decide
    obtain ⟨n, hn, hp⟩ := h c hc bound
    refine ⟨6 * n + 1, by omega, by omega, ?_, ?_⟩
    · simpa [c] using hp (3 : Fin 4)
    · intro i
      let j : Fin 4 := ⟨i, by have := i.isLt; omega⟩
      have hj : c j = shifts i + 1 := by simp [c, j, i.isLt]
      have hsum : 6 * n + 1 + shifts i = 6 * n + c j := by rw [hj]; omega
      rw [hsum]
      exact hp j

end OMA.R_oeis_a329572_R1_H1_R1
