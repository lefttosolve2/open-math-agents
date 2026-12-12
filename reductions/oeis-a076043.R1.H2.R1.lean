import OMAReductions.R_oeis_a076043_R1

-- Credit: @billylubanski
-- The earlier least-omission argument is due to @3blanketdog.
namespace OMA.R_oeis_a076043_R1_H2_R1
open OMA.S_oeis_a076043
open Finset

open scoped Classical

private theorem unique_offset {n m b y : ℕ} (hm : m ≤ n) (hb : b ≤ n)
    (hy : n^2 < y) (hs : IsSquare (y+m)) (ht : IsSquare (y+b)) : m = b := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  have kn : n < k := by
    by_contra! hn
    have := Nat.mul_self_le_mul_self hn
    nlinarith
  have ln : n < l := by
    by_contra! hn
    have := Nat.mul_self_le_mul_self hn
    nlinarith
  rcases lt_trichotomy k l with h | h | h
  · have hh := Nat.mul_self_le_mul_self (show k+1 ≤ l from h)
    nlinarith
  · rw [h] at hk; omega
  · have hh := Nat.mul_self_le_mul_self (show l+1 ≤ k from h)
    nlinarith

/-- A uniform squarefree-values sieve, independent of the greedy path. -/
def H1 : Prop := ∃ n₀, ∀ n ≥ n₀, ∀ m ∈ Icc 2 n, Squarefree m →
  5*n ≤ ((Ioc (n^2) ((512*n)^2)).filter (fun y => Squarefree y ∧ IsSquare (y+m))).card

/-- A sparsity test comparing the omissions at two scales. -/
def H2 : Prop := ∀ a, IsGreedy a → let holes := fun B : ℕ => (Icc 2 B).filter (fun y => Squarefree y ∧ ¬ ∃ i, 1 ≤ i ∧ a i = y); ∀ n₀, ∃ n ≥ n₀,
  (holes ((512*n)^2)).card ≤ n * ((holes n).card + 1)

/-- Only finitely many distinct visited neighbors can bypass an omitted value. -/
def H3 : Prop := ∀ a, IsGreedy a → ∀ m, 1 < m → Squarefree m → (¬ ∃ i, 1 ≤ i ∧ a i = m) →
  ∀ S : Finset ℕ, (∀ y ∈ S, (∃ i, 1 ≤ i ∧ a i = y) ∧ IsSquare (y+m)) → S.card ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076043_R1.H2 := by
  classical
  intro sieve sparse leak a ha m hm hsf
  let visited := fun (a : ℕ → ℕ) (y : ℕ) => ∃ i, 1 ≤ i ∧ a i = y
  let holes := fun (a : ℕ → ℕ) (B : ℕ) => (Icc 2 B).filter fun y => Squarefree y ∧ ¬ visited a y
  let neighbors := fun (n m : ℕ) => (Ioc (n^2) ((512*n)^2)).filter fun y => Squarefree y ∧ IsSquare (y+m)
  change visited a m
  by_contra hmissing
  obtain ⟨n₀, hn₀⟩ := sieve
  obtain ⟨n, hn, hbound⟩ := sparse a ha (max n₀ m)
  have hlarge : n₀ ≤ n := le_trans (le_max_left ..) hn
  have hmn : m ≤ n := le_trans (le_max_right ..) hn
  let D := holes a n
  let F := fun b => (neighbors n b).filter fun y => ¬ visited a y
  have props : ∀ b ∈ D, b ∈ Icc 2 n ∧ Squarefree b ∧ ¬ visited a b := by
    intro b hb
    simpa [D, holes] using hb
  have many : ∀ b ∈ D, 4*n ≤ (F b).card := by
    intro b hb
    obtain ⟨hr, hsq, hmiss⟩ := props b hb
    let V := (neighbors n b).filter (visited a)
    have hv : V.card ≤ b := by
      apply leak a ha b (mem_Icc.mp hr).1 hsq hmiss
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
      exact ⟨hy₂, (mem_filter.mp (show y ∈ neighbors n b from hy₁)).2.2⟩
    have ht := card_filter_add_card_filter_not (s := neighbors n b) (visited a)
    have htotal : 5*n ≤ (neighbors n b).card := hn₀ n hlarge b hr hsq
    have hbnd := (mem_Icc.mp hr).2
    dsimp [F, V] at *
    omega
  have disj : (D : Set ℕ).PairwiseDisjoint F := by
    intro b hb c hc hbc
    apply Finset.disjoint_left.mpr
    intro y hy hz
    have hby := mem_filter.mp (mem_filter.mp hy).1
    have hcy := mem_filter.mp (mem_filter.mp hz).1
    exact hbc (unique_offset (mem_Icc.mp (props b hb).1).2
      (mem_Icc.mp (props c hc).1).2 (mem_Ioc.mp hby.1).1 hby.2.2 hcy.2.2)
  have sub : D.biUnion F ⊆ holes a ((512*n)^2) := by
    intro y hy
    obtain ⟨b, hb, hy⟩ := mem_biUnion.mp hy
    obtain ⟨hny, hnov⟩ := mem_filter.mp hy
    obtain ⟨hband, hsq, _⟩ := mem_filter.mp hny
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hband
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by nlinarith, hhi⟩, hsq, hnov⟩
  have hcount := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at hcount
  have hsum := Finset.sum_le_sum many
  have hmass : D.card * (4*n) ≤ (holes a ((512*n)^2)).card := by
    simpa using hsum.trans hcount
  have hmem : m ∈ D := by simp [D, holes, hmn, hsf, hmissing, show 2 ≤ m by omega]
  have hpos : 0 < D.card := card_pos.mpr ⟨m, hmem⟩
  change (holes a ((512*n)^2)).card ≤ n * (D.card + 1) at hbound
  have hmult := Nat.mul_le_mul_left n (show 1 ≤ D.card by omega)
  nlinarith
end OMA.R_oeis_a076043_R1_H2_R1
