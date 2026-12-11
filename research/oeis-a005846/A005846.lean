import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

namespace A005846

/-- The prime k-tuples conjecture for translates of admissible finite sets of offsets. -/
def PrimeKTuples : Prop :=
  ∀ offsets : Finset ℕ,
    (∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ t ∈ offsets, ¬ p ∣ a + t) →
    Set.Infinite {a : ℕ | ∀ t ∈ offsets, (a + t).Prime}

private theorem exists_shift_avoiding_prime (p : ℕ) (hp : p.Prime) :
    ∃ a : ℕ, ∀ n : ℕ, ¬ p ∣ a + (n ^ 2 + n) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ : Fact (1 < p) := ⟨hp.one_lt⟩
  let f : ZMod p → ZMod p := fun x => x ^ 2 + x
  -- The quadratic sends the distinct residues 0 and -1 to the same value.
  have hf : ¬ Function.Injective f := by
    intro hinj
    have h : (0 : ZMod p) = -1 := hinj (by dsimp [f]; ring)
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  have hs : ¬ Function.Surjective f := fun h => hf (Finite.injective_iff_surjective.mpr h)
  obtain ⟨y, hy⟩ := not_forall.mp hs
  refine ⟨(-y).val, fun n hd => hy ⟨n, ?_⟩⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  change (n : ZMod p) ^ 2 + n = y
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using hz)

/-- Mollin, Prime-Producing Quadratics (1997), Theorem 2.1, as discussed in OEIS A005846. -/
theorem mollin (h : PrimeKTuples) (N : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, n ≤ N → (n ^ 2 + n + A).Prime := by
  let offsets := (Finset.range (N + 1)).image fun n => n ^ 2 + n
  have admissible : ∀ p : ℕ, p.Prime → ∃ a : ℕ, ∀ t ∈ offsets, ¬ p ∣ a + t := by
    intro p hp
    obtain ⟨a, ha⟩ := exists_shift_avoiding_prime p hp
    refine ⟨a, ?_⟩
    intro t ht
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
    exact ha n
  obtain ⟨A, hA⟩ := (h offsets admissible).nonempty
  refine ⟨A, fun n hn => ?_⟩
  have hn' : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  simpa [Nat.add_comm A] using hA (n ^ 2 + n) (Finset.mem_image_of_mem _ hn')

end A005846
