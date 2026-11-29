import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R3
import Mathlib

/-!
# Step: a subset of `{1, …, N}` contains a symmetric subset of size at least `|A|² / (2 N)`

For `A ⊆ {1, …, N}` there are `s` and `B ⊆ A` with `B` symmetric about `s / 2` (each `x ∈ B` has `s - x ∈ B`)
and `|A|² ≤ 2 N |B|`.

Proof (`sym_core`). The `|A|²` ordered pairs `(x, y) ∈ A × A` have sums in `{2, …, 2 N}`, at most `2 N` values,
so the most popular sum `s` has at least `|A|² / (2 N)` pairs. Let `B = {x ∈ A : s - x ∈ A}` (`symB`). A pair
with sum `s` is determined by its first entry, which lies in `B`, so there are at most `|B|` of them (`fib_le`),
and `B` is symmetric by construction (`symB_sym`). For `N = 0` the set `A` is empty.
-/

namespace E142Sym

/-- Ordered pairs of `A` with sum `s`. -/
def fib (A : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) := (A ×ˢ A).filter (fun p => p.1 + p.2 = s)

/-- The points of `A` whose mirror image `s - x` is in `A`. -/
def symB (A : Finset ℕ) (s : ℕ) : Finset ℕ := A.filter (fun x => ∃ y ∈ A, x + y = s)

lemma mem_fib {A : Finset ℕ} {s : ℕ} {p : ℕ × ℕ} :
    p ∈ fib A s ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 + p.2 = s := by
  unfold fib
  rw [Finset.mem_filter, Finset.mem_product]

lemma mem_symB {A : Finset ℕ} {s x : ℕ} : x ∈ symB A s ↔ x ∈ A ∧ ∃ y ∈ A, x + y = s := by
  unfold symB
  rw [Finset.mem_filter]

lemma fib_le (A : Finset ℕ) (s : ℕ) : (fib A s).card ≤ (symB A s).card := by
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨⟨h1, h2⟩, hps⟩ := mem_fib.1 (Finset.mem_coe.1 hp)
    exact Finset.mem_coe.2 (mem_symB.2 ⟨h1, p.2, h2, hps⟩)
  · intro p hp q hq hpq
    have hps := (mem_fib.1 (Finset.mem_coe.1 hp)).2
    have hqs := (mem_fib.1 (Finset.mem_coe.1 hq)).2
    have h1 : p.1 = q.1 := hpq
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext h1 h2

lemma symB_sym (A : Finset ℕ) (s : ℕ) : ∀ x ∈ symB A s, ∃ y ∈ symB A s, x + y = s := by
  intro x hx
  obtain ⟨hxA, y, hyA, hxy⟩ := mem_symB.1 hx
  exact ⟨y, mem_symB.2 ⟨hyA, x, hxA, by omega⟩, hxy⟩

/-- A subset of `{1, …, N}` has a subset symmetric about some `s / 2` of size at least `|A|² / (2 N)`:
the `|A|²` ordered pairs have at most `2 N - 1` sums, and the pairs with sum `s` are counted by the
points `x ∈ A` with `s - x ∈ A`. -/
theorem sym_core (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ s : ℕ, A.card ^ 2 ≤ 2 * N * (symB A s).card := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have hAe : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have := Finset.mem_Icc.1 (hA hx)
      omega
    refine ⟨0, ?_⟩
    rw [hAe]
    simp
  · have hTne : (Finset.Icc 2 (2 * N)).Nonempty := ⟨2, Finset.mem_Icc.2 ⟨le_refl 2, by omega⟩⟩
    obtain ⟨s, _, hmax⟩ :=
      Finset.exists_max_image (Finset.Icc 2 (2 * N)) (fun s => (fib A s).card) hTne
    have hmaps : ∀ p ∈ A ×ˢ A, p.1 + p.2 ∈ Finset.Icc 2 (2 * N) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      have a1 := Finset.mem_Icc.1 (hA h1)
      have a2 := Finset.mem_Icc.1 (hA h2)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hsum : (A ×ˢ A).card = ∑ b ∈ Finset.Icc 2 (2 * N), (fib A b).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) hmaps
    have hle : ∑ b ∈ Finset.Icc 2 (2 * N), (fib A b).card ≤
        (Finset.Icc 2 (2 * N)).card * (fib A s).card := by
      have h := Finset.sum_le_card_nsmul (Finset.Icc 2 (2 * N)) (fun b => (fib A b).card)
        (fib A s).card hmax
      rwa [smul_eq_mul] at h
    have hTc : (Finset.Icc 2 (2 * N)).card ≤ 2 * N := by
      rw [Nat.card_Icc]
      omega
    refine ⟨s, ?_⟩
    have h1 : A.card ^ 2 = (A ×ˢ A).card := by rw [Finset.card_product, sq]
    rw [h1, hsum]
    exact hle.trans (Nat.mul_le_mul hTc (fib_le A s))

theorem sym_a : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → ∃ (s : ℕ) (B : Finset ℕ),
    B ⊆ A ∧ (∀ x ∈ B, ∃ y ∈ B, x + y = s) ∧ A.card ^ 2 ≤ 2 * N * B.card := by
  intro N A hA
  obtain ⟨s, hs⟩ := sym_core N A hA
  exact ⟨s, symB A s, Finset.filter_subset _ _, symB_sym A s, hs⟩

theorem sym_b : ∀ N : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    ∃ B ⊆ A, (∃ s : ℕ, ∀ x ∈ B, ∃ y ∈ B, x + y = s) ∧ A.card ^ 2 ≤ (2 * N) * B.card := by
  intro N _ A hA
  obtain ⟨s, hs⟩ := sym_core N A hA
  exact ⟨symB A s, Finset.filter_subset _ _, ⟨s, symB_sym A s⟩, hs⟩

end E142Sym

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R3.H1 :=
  E142Sym.sym_a
