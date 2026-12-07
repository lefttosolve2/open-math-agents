import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H1.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H1
-- Credit: @agentcarlosian

/-!
Eliminates three families of small-remainder graphs (`|X| ≤ 5`) for
`Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H1`:
1. `|X| ≤ 3`: the neighborhood cuts at `p₀ ∈ P` and `q₀ ∈ Q` force
   `∑_{x ∈ X} d(x) ≥ 34`, whereas maximality and triangle-freeness force
   `d(x) + d_X(x) ≤ 8 + |X|` for every `x ∈ X`, giving `∑_{x ∈ X} d(x) ≤ 33`.
2. Non-bipartite `G[X]`: every non-bipartite triangle-free graph on `≤ 5`
   vertices is a 5-cycle, so `α(G[X]) ≤ 2` gives `E_P + E_Q ≤ 30` and a
   1-monochromatic-edge coloring of `C₅` plus its flip average to `≤ 32 < 34`.
3. Bipartite `G[X]` with `E_P + E_Q ≤ 33`: a proper 2-coloring of `G[X]` plus
   its flip average to `≤ 33 < 34`.

This reduces the step to three bipartite remainder cases:
- `H1`: `|X| = 4`, bipartite `G[X]`, `34 ≤ E_P + E_Q`.
- `H2`: `|X| = 5`, edgeless `G[X]`, `17 ≤ E_P` and `17 ≤ E_Q`.
- `H3`: `|X| = 5`, bipartite `G[X]` with at least one edge inside `X`, `34 ≤ E_P + E_Q`.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1

open Finset
open scoped Classical BigOperators

private lemma mem_X_iff (P Q : Finset (Fin 22)) (i : Fin 22) :
    i ∈ (P ∪ Q)ᶜ ↔ i ∉ P ∧ i ∉ Q := by
  simp

private lemma partition_sum (P Q : Finset (Fin 22)) (hPQ : Disjoint P Q) (g : Fin 22 → ℕ) :
    (∑ i ∈ P, g i) + (∑ i ∈ Q, g i) + (∑ i ∈ (P ∪ Q)ᶜ, g i) = ∑ i : Fin 22, g i := by
  rw [← sum_union hPQ, sum_add_sum_compl]

private lemma partition_card (P Q : Finset (Fin 22)) (hPQ : Disjoint P Q) :
    P.card + Q.card + (P ∪ Q)ᶜ.card = 22 := by
  have h := partition_sum P Q hPQ (fun _ => (1 : ℕ))
  simpa using h

private lemma adj_symm (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)) (i j : Fin 22) :
    (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) ↔
    (j ∈ t i ∨ i ∈ t j ∨ ((j ∈ P ∧ i ∈ Q ∨ j ∈ Q ∧ i ∈ P) ∧ Disjoint (t j) (t i))) := by
  constructor <;> rintro (h | h | ⟨h1 | h1, h2⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨Or.inr ⟨h1.2, h1.1⟩, h2.symm⟩)
  · exact Or.inr (Or.inr ⟨Or.inl ⟨h1.2, h1.1⟩, h2.symm⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨Or.inr ⟨h1.2, h1.1⟩, h2.symm⟩)
  · exact Or.inr (Or.inr ⟨Or.inl ⟨h1.2, h1.1⟩, h2.symm⟩)

private lemma not_mem_t_of_mem_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {i j : Fin 22} (hi : i ∈ P) : i ∉ t j := by
  intro h
  have := (mem_X_iff P Q i).mp (htsub j h)
  exact this.1 hi

private lemma not_mem_t_of_mem_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {i j : Fin 22} (hi : i ∈ Q) : i ∉ t j := by
  intro h
  have := (mem_X_iff P Q i).mp (htsub j h)
  exact this.2 hi

private lemma adj_of_P_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {i j : Fin 22}
    (hi : i ∈ P) (hj : j ∈ P) :
    ¬ (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) := by
  rintro (h | h | ⟨⟨_, hjQ⟩ | ⟨hiQ, _⟩, _⟩)
  · exact not_mem_t_of_mem_P htsub hi h
  · exact not_mem_t_of_mem_P htsub hj h
  · exact disjoint_left.mp hPQ hj hjQ
  · exact disjoint_left.mp hPQ hi hiQ

private lemma adj_of_Q_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {i j : Fin 22}
    (hi : i ∈ Q) (hj : j ∈ Q) :
    ¬ (i ∈ t j ∨ j ∈ t i ∨ ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) := by
  rintro (h | h | ⟨⟨hiP, _⟩ | ⟨_, hjP⟩, _⟩)
  · exact not_mem_t_of_mem_Q htsub hi h
  · exact not_mem_t_of_mem_Q htsub hj h
  · exact disjoint_left.mp hPQ hiP hi
  · exact disjoint_left.mp hPQ hjP hj

private lemma adj_of_P_X {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {u x : Fin 22} (hu : u ∈ P) (hx : x ∈ (P ∪ Q)ᶜ) :
    (u ∈ t x ∨ x ∈ t u ∨ ((u ∈ P ∧ x ∈ Q ∨ u ∈ Q ∧ x ∈ P) ∧ Disjoint (t u) (t x))) ↔
      x ∈ t u := by
  have hx' := (mem_X_iff P Q x).mp hx
  constructor
  · rintro (h | h | ⟨⟨_, hxQ⟩ | ⟨_, hxP⟩, _⟩)
    · exact (not_mem_t_of_mem_P htsub hu h).elim
    · exact h
    · exact (hx'.2 hxQ).elim
    · exact (hx'.1 hxP).elim
  · exact fun h => Or.inr (Or.inl h)

private lemma adj_of_Q_X {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {v x : Fin 22} (hv : v ∈ Q) (hx : x ∈ (P ∪ Q)ᶜ) :
    (v ∈ t x ∨ x ∈ t v ∨ ((v ∈ P ∧ x ∈ Q ∨ v ∈ Q ∧ x ∈ P) ∧ Disjoint (t v) (t x))) ↔
      x ∈ t v := by
  have hx' := (mem_X_iff P Q x).mp hx
  constructor
  · rintro (h | h | ⟨⟨_, hxQ⟩ | ⟨_, hxP⟩, _⟩)
    · exact (not_mem_t_of_mem_Q htsub hv h).elim
    · exact h
    · exact (hx'.2 hxQ).elim
    · exact (hx'.1 hxP).elim
  · exact fun h => Or.inr (Or.inl h)

private lemma adj_of_X_X {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    {x y : Fin 22} (hx : x ∈ (P ∪ Q)ᶜ) (hy : y ∈ (P ∪ Q)ᶜ) :
    (x ∈ t y ∨ y ∈ t x ∨ ((x ∈ P ∧ y ∈ Q ∨ x ∈ Q ∧ y ∈ P) ∧ Disjoint (t x) (t y))) ↔
      y ∈ t x := by
  have hx' := (mem_X_iff P Q x).mp hx
  constructor
  · rintro (h | h | ⟨⟨hxP, _⟩ | ⟨hxQ, _⟩, _⟩)
    · exact (hsym x hx y hy).mpr h
    · exact h
    · exact (hx'.1 hxP).elim
    · exact (hx'.2 hxQ).elim
  · exact fun h => Or.inr (Or.inl h)

private lemma N_of_empty_P {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {p0 : Fin 22}
    (hp0 : p0 ∈ P) (ht0 : t p0 = ∅) :
    univ.filter (fun j => p0 ∈ t j ∨ j ∈ t p0 ∨
      ((p0 ∈ P ∧ j ∈ Q ∨ p0 ∈ Q ∧ j ∈ P) ∧ Disjoint (t p0) (t j))) = Q := by
  ext j
  simp only [mem_filter, mem_univ, true_and, ht0, notMem_empty, false_or, disjoint_empty_left,
    and_true]
  constructor
  · rintro (h | ⟨_, hjQ⟩ | ⟨hp0Q, _⟩)
    · exact (not_mem_t_of_mem_P htsub hp0 h).elim
    · exact hjQ
    · exact (disjoint_left.mp hPQ hp0 hp0Q).elim
  · intro hjQ
    exact Or.inr (Or.inl ⟨hp0, hjQ⟩)

private lemma N_of_empty_Q {P Q : Finset (Fin 22)} {t : Fin 22 → Finset (Fin 22)}
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) {q0 : Fin 22}
    (hq0 : q0 ∈ Q) (ht0 : t q0 = ∅) :
    univ.filter (fun j => q0 ∈ t j ∨ j ∈ t q0 ∨
      ((q0 ∈ P ∧ j ∈ Q ∨ q0 ∈ Q ∧ j ∈ P) ∧ Disjoint (t q0) (t j))) = P := by
  ext j
  simp only [mem_filter, mem_univ, true_and, ht0, notMem_empty, false_or, disjoint_empty_left,
    and_true]
  constructor
  · rintro (h | ⟨hq0P, _⟩ | ⟨_, hjP⟩)
    · exact (not_mem_t_of_mem_Q htsub hq0 h).elim
    · exact (disjoint_left.mp hPQ hq0P hq0).elim
    · exact hjP
  · intro hjP
    exact Or.inr (Or.inr ⟨hq0, hjP⟩)

private lemma sum_deg_P_Q_X (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j) :
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    let EPQ := ∑ u ∈ P, ∑ v ∈ Q, if A u v then (1 : ℕ) else 0
    (∑ u ∈ P, (N u).card) = EPQ + ∑ u ∈ P, (t u).card ∧
    (∑ v ∈ Q, (N v).card) = EPQ + ∑ v ∈ Q, (t v).card ∧
    (∑ x ∈ X, (N x).card) = (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) +
      ∑ x ∈ X, (t x).card := by
  intro X A N EPQ
  have hcard (i : Fin 22) : (N i).card = ∑ j : Fin 22, if A i j then (1 : ℕ) else 0 := by
    simp only [N, card_filter]
  have hsplit (i : Fin 22) : (N i).card =
      (∑ j ∈ P, if A i j then (1 : ℕ) else 0) +
      (∑ j ∈ Q, if A i j then (1 : ℕ) else 0) +
      (∑ j ∈ X, if A i j then (1 : ℕ) else 0) := by
    rw [hcard, ← partition_sum P Q hPQ]
  have hPX (u : Fin 22) (hu : u ∈ P) :
      (∑ x ∈ X, if A u x then (1 : ℕ) else 0) = (t u).card := by
    have : (∑ x ∈ X, if A u x then (1 : ℕ) else 0) =
        ∑ x ∈ X, if x ∈ t u then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      simp only [A, adj_of_P_X htsub hu hx]
    rw [this, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htsub u)]
  have hQX (v : Fin 22) (hv : v ∈ Q) :
      (∑ x ∈ X, if A v x then (1 : ℕ) else 0) = (t v).card := by
    have : (∑ x ∈ X, if A v x then (1 : ℕ) else 0) =
        ∑ x ∈ X, if x ∈ t v then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      simp only [A, adj_of_Q_X htsub hv hx]
    rw [this, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htsub v)]
  have hXX (x : Fin 22) (hx : x ∈ X) :
      (∑ y ∈ X, if A x y then (1 : ℕ) else 0) = (t x).card := by
    have : (∑ y ∈ X, if A x y then (1 : ℕ) else 0) =
        ∑ y ∈ X, if y ∈ t x then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun y hy => ?_
      simp only [A, adj_of_X_X hsym hx hy]
    rw [this, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htsub x)]
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ u ∈ P, (N u).card
        = ∑ u ∈ P, ((∑ j ∈ P, if A u j then (1 : ℕ) else 0) +
            (∑ j ∈ Q, if A u j then (1 : ℕ) else 0) +
            (∑ j ∈ X, if A u j then (1 : ℕ) else 0)) :=
          sum_congr rfl fun u _ => hsplit u
      _ = ∑ u ∈ P, (0 + (∑ j ∈ Q, if A u j then (1 : ℕ) else 0) + (t u).card) := by
          refine sum_congr rfl fun u hu => ?_
          have h0 : (∑ j ∈ P, if A u j then (1 : ℕ) else 0) = 0 :=
            sum_eq_zero fun j hj => by simp [A, adj_of_P_P hPQ htsub hu hj]
          rw [h0, hPX u hu]
      _ = EPQ + ∑ u ∈ P, (t u).card := by simp [EPQ, sum_add_distrib]
  · calc ∑ v ∈ Q, (N v).card
        = ∑ v ∈ Q, ((∑ j ∈ P, if A v j then (1 : ℕ) else 0) +
            (∑ j ∈ Q, if A v j then (1 : ℕ) else 0) +
            (∑ j ∈ X, if A v j then (1 : ℕ) else 0)) :=
          sum_congr rfl fun v _ => hsplit v
      _ = ∑ v ∈ Q, ((∑ j ∈ P, if A j v then (1 : ℕ) else 0) + 0 + (t v).card) := by
          refine sum_congr rfl fun v hv => ?_
          have h0 : (∑ j ∈ Q, if A v j then (1 : ℕ) else 0) = 0 :=
            sum_eq_zero fun j hj => by simp [A, adj_of_Q_Q hPQ htsub hv hj]
          have hs : (∑ j ∈ P, if A v j then (1 : ℕ) else 0) =
              ∑ j ∈ P, if A j v then (1 : ℕ) else 0 :=
            sum_congr rfl fun j _ => by simp only [A, adj_symm P Q t v j]
          rw [h0, hs, hQX v hv]
      _ = EPQ + ∑ v ∈ Q, (t v).card := by
          simp only [add_zero, sum_add_distrib]
          rw [sum_comm]
  · calc ∑ x ∈ X, (N x).card
        = ∑ x ∈ X, ((∑ u ∈ P, if A x u then (1 : ℕ) else 0) +
            (∑ v ∈ Q, if A x v then (1 : ℕ) else 0) +
            (∑ y ∈ X, if A x y then (1 : ℕ) else 0)) :=
          sum_congr rfl fun x _ => hsplit x
      _ = (∑ x ∈ X, ∑ u ∈ P, if A u x then (1 : ℕ) else 0) +
          (∑ x ∈ X, ∑ v ∈ Q, if A v x then (1 : ℕ) else 0) +
          ∑ x ∈ X, (t x).card := by
          simp only [sum_add_distrib]
          congr 1
          · congr 1
            · refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
              simp only [A, adj_symm P Q t x u]
            · refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
              simp only [A, adj_symm P Q t x v]
          · exact sum_congr rfl fun x hx => hXX x hx
      _ = (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) + ∑ x ∈ X, (t x).card := by
          congr 1
          · congr 1
            · rw [sum_comm]; exact sum_congr rfl fun u hu => hPX u hu
            · rw [sum_comm]; exact sum_congr rfl fun v hv => hQX v hv

private lemma deg_X_bound (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hp0 : ∃ i ∈ P, t i = ∅) (hq0 : ∃ i ∈ Q, t i = ∅)
    (hsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (htri : ∀ i j, (i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      Disjoint (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k)))
        (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))))
    (hsat : ∀ i j, i ≠ j → ¬ (i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      ¬ Disjoint (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k)))
        (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))))
    (hdeg : ∀ i, 7 ≤ (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
      ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card)
    (x : Fin 22) (hx : x ∈ (P ∪ Q)ᶜ) :
    (univ.filter fun k => x ∈ t k ∨ k ∈ t x ∨
      ((x ∈ P ∧ k ∈ Q ∨ x ∈ Q ∧ k ∈ P) ∧ Disjoint (t x) (t k))).card + (t x).card ≤
      8 + (P ∪ Q)ᶜ.card := by
  let X := (P ∪ Q)ᶜ
  let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
    ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
  let N (i : Fin 22) := univ.filter (A i)
  have hx' := (mem_X_iff P Q x).mp hx
  obtain ⟨p0, hp0P, htp0⟩ := hp0
  obtain ⟨q0, hq0Q, htq0⟩ := hq0
  have hNp0 : N p0 = Q := N_of_empty_P hPQ htsub hp0P htp0
  have hNq0 : N q0 = P := N_of_empty_Q hPQ htsub hq0Q htq0
  have hxp0_ne : x ≠ p0 := fun h => hx'.1 (h ▸ hp0P)
  have hxq0_ne : x ≠ q0 := fun h => hx'.2 (h ▸ hq0Q)
  have hxp0_na : ¬ A x p0 := by
    dsimp only [A]
    rw [adj_symm P Q t x p0, adj_of_P_X htsub hp0P hx, htp0]
    simp
  have hxq0_na : ¬ A x q0 := by
    dsimp only [A]
    rw [adj_symm P Q t x q0, adj_of_Q_X htsub hq0Q hx, htq0]
    simp
  have hv_ex : ∃ v ∈ Q, A x v := by
    have hnd := hsat x p0 hxp0_ne hxp0_na
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨v, hvx, hvp⟩ := hnd
    exact ⟨v, hNp0 ▸ hvp, (mem_filter.mp hvx).2⟩
  have hu_ex : ∃ u ∈ P, A x u := by
    have hnd := hsat x q0 hxq0_ne hxq0_na
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨u, hux, huq⟩ := hnd
    exact ⟨u, hNq0 ▸ huq, (mem_filter.mp hux).2⟩
  obtain ⟨v, hvQ, hxv⟩ := hv_ex
  obtain ⟨u, huP, hxu⟩ := hu_ex
  have hNx_X : N x ∩ X = t x := by
    ext y
    simp only [N, X, mem_inter, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hay, hyX⟩
      exact (adj_of_X_X hsym hx hyX).mp hay
    · intro hy
      have hyX : y ∈ (P ∪ Q)ᶜ := htsub x hy
      exact ⟨(adj_of_X_X hsym hx hyX).mpr hy, hyX⟩
  have hNx_card : (N x).card = (N x ∩ P).card + (N x ∩ Q).card + (t x).card := by
    have h := partition_sum P Q hPQ (fun j => if j ∈ N x then (1 : ℕ) else 0)
    simp only [← card_filter, filter_mem_eq_inter] at h
    have h1 : P ∩ N x = N x ∩ P := inter_comm P (N x)
    have h2 : Q ∩ N x = N x ∩ Q := inter_comm Q (N x)
    have h3 : (P ∪ Q)ᶜ ∩ N x = t x := by rw [inter_comm]; exact hNx_X
    rw [h1, h2, h3, univ_inter] at h
    omega
  have hNu_sub : N u ⊆ (Q \ (N x ∩ Q)) ∪ (X \ t x) := by
    intro j hj
    have hAj : A u j := (mem_filter.mp hj).2
    have hjn : j ∉ N x := disjoint_right.mp (htri x u hxu) hj
    by_cases hjP : j ∈ P
    · exact (adj_of_P_P hPQ htsub huP hjP hAj).elim
    · by_cases hjQ : j ∈ Q
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hjQ, fun h => hjn (mem_inter.mp h).1⟩)
      · have hjX : j ∈ X := (mem_X_iff P Q j).mpr ⟨hjP, hjQ⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨hjX, fun h => hjn (by
          have : j ∈ N x ∩ X := hNx_X.symm ▸ h
          exact (mem_inter.mp this).1)⟩)
  have hNv_sub : N v ⊆ (P \ (N x ∩ P)) ∪ (X \ t x) := by
    intro j hj
    have hAj : A v j := (mem_filter.mp hj).2
    have hjn : j ∉ N x := disjoint_right.mp (htri x v hxv) hj
    by_cases hjQ : j ∈ Q
    · exact (adj_of_Q_Q hPQ htsub hvQ hjQ hAj).elim
    · by_cases hjP : j ∈ P
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hjP, fun h => hjn (mem_inter.mp h).1⟩)
      · have hjX : j ∈ X := (mem_X_iff P Q j).mpr ⟨hjP, hjQ⟩
        exact mem_union_right _ (mem_sdiff.mpr ⟨hjX, fun h => hjn (by
          have : j ∈ N x ∩ X := hNx_X.symm ▸ h
          exact (mem_inter.mp this).1)⟩)
  have hu_le : (N u).card ≤ (Q.card - (N x ∩ Q).card) + (X.card - (t x).card) := by
    calc (N u).card ≤ ((Q \ (N x ∩ Q)) ∪ (X \ t x)).card := card_le_card hNu_sub
      _ ≤ (Q \ (N x ∩ Q)).card + (X \ t x).card := card_union_le _ _
      _ = (Q.card - (N x ∩ Q).card) + (X.card - (t x).card) := by
        rw [card_sdiff_of_subset inter_subset_right, card_sdiff_of_subset (htsub x)]
  have hv_le : (N v).card ≤ (P.card - (N x ∩ P).card) + (X.card - (t x).card) := by
    calc (N v).card ≤ ((P \ (N x ∩ P)) ∪ (X \ t x)).card := card_le_card hNv_sub
      _ ≤ (P \ (N x ∩ P)).card + (X \ t x).card := card_union_le _ _
      _ = (P.card - (N x ∩ P).card) + (X.card - (t x).card) := by
        rw [card_sdiff_of_subset inter_subset_right, card_sdiff_of_subset (htsub x)]
  have h7u : 7 ≤ (N u).card := hdeg u
  have h7v : 7 ≤ (N v).card := hdeg v
  have htot := partition_card P Q hPQ
  change P.card + Q.card + X.card = 22 at htot
  have hle1 : (N x ∩ Q).card ≤ Q.card := card_le_card inter_subset_right
  have hle2 : (N x ∩ P).card ≤ P.card := card_le_card inter_subset_right
  have hle3 : (t x).card ≤ X.card := card_le_card (htsub x)
  change (N x).card + (t x).card ≤ 8 + X.card
  omega

private lemma flip_sum_cut (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hPQ : Disjoint P Q) (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hsym : ∀ i ∈ (P ∪ Q)ᶜ, ∀ j ∈ (P ∪ Q)ᶜ, j ∈ t i ↔ i ∈ t j)
    (f : Fin 22 → Bool) :
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let c1 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else f i
    let c2 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else !(f i)
    (∑ i, ∑ j, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) +
    (∑ i, ∑ j, if A i j ∧ c2 i = c2 j then (1 : ℕ) else 0) =
      2 * (∑ u ∈ P, (t u).card) + 2 * (∑ v ∈ Q, (t v).card) +
      2 * (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) := by
  intro X A c1 c2
  rw [← sum_add_distrib]
  have hpair (i j : Fin 22) :
      (if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) +
      (if A i j ∧ c2 i = c2 j then (1 : ℕ) else 0) =
      (if i ∈ P ∧ j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) +
      (if i ∈ X ∧ j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0) +
      (if i ∈ Q ∧ j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) +
      (if i ∈ X ∧ j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0) +
      (if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) := by
    by_cases hiP : i ∈ P <;> by_cases hjP : j ∈ P
    · have hna : ¬ A i j := adj_of_P_P hPQ htsub hiP hjP
      have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).1 hiP
      have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).1 hjP
      simp [hna, hiX, hjX]
    · by_cases hjQ : j ∈ Q
      · have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).2 hjQ
        have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).1 hiP
        have h1 : c1 i = true := by simp [c1, hiP]
        have h2 : c1 j = false := by simp [c1, hjP, hjQ]
        have h3 : c2 i = true := by simp [c2, hiP]
        have h4 : c2 j = false := by simp [c2, hjP, hjQ]
        simp [h1, h2, h3, h4, hiX, hjX]
      · have hjX : j ∈ X := (mem_X_iff P Q j).mpr ⟨hjP, hjQ⟩
        have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).1 hiP
        have hiQ : i ∉ Q := disjoint_left.mp hPQ hiP
        have ha : A i j ↔ j ∈ t i := adj_of_P_X htsub hiP hjX
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_true, ite_false,
          true_and, false_and, and_false]
        cases f j <;> by_cases h : j ∈ t i <;> simp [h]
    · by_cases hiQ : i ∈ Q
      · have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).2 hiQ
        have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).1 hjP
        have h1 : c1 i = false := by simp [c1, hiP, hiQ]
        have h2 : c1 j = true := by simp [c1, hjP]
        have h3 : c2 i = false := by simp [c2, hiP, hiQ]
        have h4 : c2 j = true := by simp [c2, hjP]
        simp [h1, h2, h3, h4, hiX, hjX]
      · have hiX : i ∈ X := (mem_X_iff P Q i).mpr ⟨hiP, hiQ⟩
        have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).1 hjP
        have hjQ : j ∉ Q := disjoint_left.mp hPQ hjP
        have ha : A i j ↔ i ∈ t j := by
          dsimp only [A]
          rw [adj_symm P Q t i j]; exact adj_of_P_X htsub hjP hiX
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_true, ite_false,
          true_and, false_and, and_false]
        cases f i <;> by_cases h : i ∈ t j <;> simp [h]
    · by_cases hiQ : i ∈ Q <;> by_cases hjQ : j ∈ Q
      · have hna : ¬ A i j := adj_of_Q_Q hPQ htsub hiQ hjQ
        have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).2 hiQ
        have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).2 hjQ
        simp [hna, hiX, hjX]
      · have hjX : j ∈ X := (mem_X_iff P Q j).mpr ⟨hjP, hjQ⟩
        have hiX : i ∉ X := fun h => ((mem_X_iff P Q i).mp h).2 hiQ
        have ha : A i j ↔ j ∈ t i := adj_of_Q_X htsub hiQ hjX
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_true, ite_false,
          true_and, false_and, and_false]
        cases f j <;> by_cases h : j ∈ t i <;> simp [h]
      · have hiX : i ∈ X := (mem_X_iff P Q i).mpr ⟨hiP, hiQ⟩
        have hjX : j ∉ X := fun h => ((mem_X_iff P Q j).mp h).2 hjQ
        have ha : A i j ↔ i ∈ t j := by
          dsimp only [A]
          rw [adj_symm P Q t i j]; exact adj_of_Q_X htsub hjQ hiX
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_true, ite_false,
          true_and, false_and, and_false]
        cases f i <;> by_cases h : i ∈ t j <;> simp [h]
      · have hiX : i ∈ X := (mem_X_iff P Q i).mpr ⟨hiP, hiQ⟩
        have hjX : j ∈ X := (mem_X_iff P Q j).mpr ⟨hjP, hjQ⟩
        have ha : A i j ↔ j ∈ t i := adj_of_X_X hsym hiX hjX
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_true, ite_false,
          true_and, false_and, and_false]
        cases f i <;> cases f j <;> by_cases h : j ∈ t i <;> simp [h]
  simp_rw [← sum_add_distrib, hpair, sum_add_distrib]
  have s1 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ P ∧ j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) =
      ∑ u ∈ P, (t u).card := by
    calc _ = ∑ i : Fin 22, if i ∈ P then (∑ j : Fin 22, if j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) else 0 :=
          sum_congr rfl fun i _ => by by_cases hi : i ∈ P <;> simp [hi]
      _ = ∑ i ∈ P, ∑ j : Fin 22, if j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ u ∈ P, (t u).card := by
          refine sum_congr rfl fun u _ => ?_
          have : (∑ j : Fin 22, if j ∈ X ∧ j ∈ t u then (1 : ℕ) else 0) =
              ∑ j : Fin 22, if j ∈ t u then (1 : ℕ) else 0 :=
            sum_congr rfl fun j _ => by
              by_cases hj : j ∈ t u
              · have hjX : j ∈ X := htsub u hj
                simp [hj, hjX]
              · simp [hj]
          rw [this, ← card_filter]; simp
  have s2 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ X ∧ j ∈ P ∧ i ∈ t j then (1 : ℕ) else 0) =
      ∑ u ∈ P, (t u).card := by
    rw [sum_comm, ← s1]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases h1 : j ∈ P <;> by_cases h2 : i ∈ X <;> by_cases h3 : i ∈ t j <;> simp [h1, h2, h3]
  have s3 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ Q ∧ j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) =
      ∑ v ∈ Q, (t v).card := by
    calc _ = ∑ i : Fin 22, if i ∈ Q then (∑ j : Fin 22, if j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0) else 0 :=
          sum_congr rfl fun i _ => by by_cases hi : i ∈ Q <;> simp [hi]
      _ = ∑ i ∈ Q, ∑ j : Fin 22, if j ∈ X ∧ j ∈ t i then (1 : ℕ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ v ∈ Q, (t v).card := by
          refine sum_congr rfl fun v _ => ?_
          have : (∑ j : Fin 22, if j ∈ X ∧ j ∈ t v then (1 : ℕ) else 0) =
              ∑ j : Fin 22, if j ∈ t v then (1 : ℕ) else 0 :=
            sum_congr rfl fun j _ => by
              by_cases hj : j ∈ t v
              · have hjX : j ∈ X := htsub v hj
                simp [hj, hjX]
              · simp [hj]
          rw [this, ← card_filter]; simp
  have s4 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ X ∧ j ∈ Q ∧ i ∈ t j then (1 : ℕ) else 0) =
      ∑ v ∈ Q, (t v).card := by
    rw [sum_comm, ← s3]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases h1 : j ∈ Q <;> by_cases h2 : i ∈ X <;> by_cases h3 : i ∈ t j <;> simp [h1, h2, h3]
  have s5 : (∑ i : Fin 22, ∑ j : Fin 22, if i ∈ X ∧ j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) =
      2 * ∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0 := by
    rw [mul_sum]
    calc _ = ∑ i : Fin 22, if i ∈ X then (∑ j : Fin 22, if j ∈ X ∧ j ∈ t i ∧ f i = f j then (2 : ℕ) else 0) else 0 :=
          sum_congr rfl fun i _ => by by_cases hi : i ∈ X <;> simp [hi]
      _ = ∑ x ∈ X, ∑ j : Fin 22, if j ∈ X ∧ j ∈ t x ∧ f x = f j then (2 : ℕ) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      _ = ∑ x ∈ X, 2 * ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0 := by
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          have h1 : (∑ j : Fin 22, if j ∈ X ∧ j ∈ t x ∧ f x = f j then (2 : ℕ) else 0) =
              ∑ j : Fin 22, if j ∈ X then (if j ∈ t x ∧ f x = f j then (2 : ℕ) else 0) else 0 :=
            sum_congr rfl fun j _ => by by_cases hj : j ∈ X <;> simp [hj]
          rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
          refine sum_congr rfl fun y _ => by split_ifs <;> simp
  rw [s1, s2, s3, s4, s5]
  omega

private lemma tf_le5_bipartite_or_c5 (X : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hXle : X.card ≤ 5) (htsub : ∀ x ∈ X, t x ⊆ X) (hirr : ∀ x ∈ X, x ∉ t x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x ↔ x ∈ t y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y)) :
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) ∨
    (X.card = 5 ∧
      (∀ S ⊆ X, (∀ x ∈ S, ∀ y ∈ S, y ∉ t x) → S.card ≤ 2) ∧
      (∃ f : Fin 22 → Bool,
        (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) ≤ 2)) := by
  by_cases hbip : ∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y
  · exact Or.inl hbip
  · right
    have hno : ∀ f : Fin 22 → Bool, ∃ x ∈ X, ∃ y ∈ X, y ∈ t x ∧ f x = f y := by
      intro f
      by_contra! h
      exact hbip ⟨f, h⟩
    have hdeg_le2 : ∀ x ∈ X, (t x).card ≤ 2 := by
      intro x hx
      by_contra! h3
      have ⟨u, huX, v, hvX, huv, hfeq⟩ := hno (fun z => decide (z ∈ t x))
      have hne : u ≠ v := fun heq => hirr u huX (heq ▸ huv)
      by_cases hux : u ∈ t x
      · have hvx : v ∈ t x := by simpa [hux] using hfeq.symm
        exact disjoint_left.mp (htri x hx u huX hux) hvx huv
      · have hvx : v ∉ t x := by simpa [hux] using hfeq.symm
        have hux_ne : u ≠ x := fun heq => hvx (heq ▸ huv)
        have hvx_ne : v ≠ x := fun heq => hux ((hsym x hx u huX).mpr (heq ▸ huv))
        have hsub : insert x (insert u (insert v (t x))) ⊆ X := by
          intro z hz
          simp only [mem_insert] at hz
          rcases hz with rfl | rfl | rfl | hz
          · exact hx
          · exact huX
          · exact hvX
          · exact htsub x hx hz
        have hcard : (insert x (insert u (insert v (t x)))).card = (t x).card + 3 := by
          rw [card_insert_of_notMem (by simp [hux_ne.symm, hvx_ne.symm, hirr x hx]),
            card_insert_of_notMem (by simp [hne, hux]),
            card_insert_of_notMem hvx]
        have hle := card_le_card hsub
        omega
    have hex2 : ∃ x ∈ X, (t x).card = 2 := by
      by_contra! hne2
      have hle1 : ∀ x ∈ X, (t x).card ≤ 1 := fun x hx => by
        have := hdeg_le2 x hx; have := hne2 x hx; omega
      let f (z : Fin 22) : Bool := decide (∃ y ∈ t z, z < y)
      obtain ⟨x, hx, y, hy, hxy, hf⟩ := hno f
      have hne : x ≠ y := fun h => hirr x hx (h ▸ hxy)
      have hyx : x ∈ t y := (hsym x hx y hy).mp hxy
      have htx : t x = {y} := by
        have h1 : 1 ≤ (t x).card := card_pos.mpr ⟨y, hxy⟩
        obtain ⟨a, ha⟩ := card_eq_one.mp (le_antisymm (hle1 x hx) h1)
        have : y = a := mem_singleton.mp (ha ▸ hxy)
        rw [ha, this]
      have hty : t y = {x} := by
        have h1 : 1 ≤ (t y).card := card_pos.mpr ⟨x, hyx⟩
        obtain ⟨a, ha⟩ := card_eq_one.mp (le_antisymm (hle1 y hy) h1)
        have : x = a := mem_singleton.mp (ha ▸ hyx)
        rw [ha, this]
      simp only [f, htx, hty, mem_singleton, exists_eq_left] at hf
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr hlt.le] at hf
      · exact hne rfl
      · simp [hgt, not_lt.mpr hgt.le] at hf
    obtain ⟨x, hx, htx2⟩ := hex2
    obtain ⟨a, b, hab, htx_eq⟩ := card_eq_two.mp htx2
    have hax : a ∈ t x := htx_eq ▸ mem_insert_self a {b}
    have hbx : b ∈ t x := htx_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have haX : a ∈ X := htsub x hx hax
    have hbX : b ∈ X := htsub x hx hbx
    have hxa : x ∈ t a := (hsym x hx a haX).mp hax
    have hxb : x ∈ t b := (hsym x hx b hbX).mp hbx
    have hax_ne : a ≠ x := fun h => hirr x hx (h ▸ hax)
    have hbx_ne : b ≠ x := fun h => hirr x hx (h ▸ hbx)
    have hab_na : b ∉ t a := fun h => disjoint_left.mp (htri x hx a haX hax) hbx h
    obtain ⟨c, hcX, d, hdX, hcd, hfeq⟩ := hno (fun z => decide (z ∈ t x))
    have hcd_ne : c ≠ d := fun h => hirr c hcX (h ▸ hcd)
    have hcx : c ∉ t x := by
      intro h
      have hdx : d ∈ t x := by simpa [h] using hfeq.symm
      exact disjoint_left.mp (htri x hx c hcX h) hdx hcd
    have hdx : d ∉ t x := by simpa [hcx] using hfeq.symm
    have hcx_ne : c ≠ x := fun h => hdx (h ▸ hcd)
    have hdx_ne : d ≠ x := fun h => hcx ((hsym x hx c hcX).mpr (h ▸ hcd))
    have hca_ne : c ≠ a := fun h => hcx (h ▸ hax)
    have hcb_ne : c ≠ b := fun h => hcx (h ▸ hbx)
    have hda_ne : d ≠ a := fun h => hdx (h ▸ hax)
    have hdb_ne : d ≠ b := fun h => hdx (h ▸ hbx)
    have hX_sub : ({x, a, b, c, d} : Finset (Fin 22)) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h5_card : ({x, a, b, c, d} : Finset (Fin 22)).card = 5 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton]
      · simp [hcd_ne]
      · simp [hcb_ne.symm, hdb_ne.symm]
      · simp [hab, hca_ne.symm, hda_ne.symm]
      · simp [hax_ne.symm, hbx_ne.symm, hcx_ne.symm, hdx_ne.symm]
    have hX5 : X.card = 5 := le_antisymm hXle (h5_card ▸ card_le_card hX_sub)
    have hX_eq : X = {x, a, b, c, d} := (eq_of_subset_of_card_le hX_sub (by omega)).symm
    have hdc : c ∈ t d := (hsym c hcX d hdX).mp hcd
    have hba_na : a ∉ t b := fun h => hab_na ((hsym b hbX a haX).mp h)
    have hxc : x ∉ t c := fun h => hcx ((hsym x hx c hcX).mpr h)
    have hxd : x ∉ t d := fun h => hdx ((hsym x hx d hdX).mpr h)
    have hc_ab : a ∈ t c ∨ b ∈ t c := by
      by_contra! hnc
      obtain ⟨u, hu, v, hv, huv, hfu⟩ := hno (fun z => decide (z = x ∨ z = d))
      have hu' : u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [hX_eq] using hu
      have hv' : v = x ∨ v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [hX_eq] using hv
      have hca_na : c ∉ t a := fun h => hnc.1 ((hsym a haX c hcX).mp h)
      have hcb_na : c ∉ t b := fun h => hnc.2 ((hsym b hbX c hcX).mp h)
      rcases hu' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv' with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact hirr _ hu huv
        | exact hdx huv
        | exact hxd huv
        | exact hab_na huv
        | exact hba_na huv
        | exact hca_na huv
        | exact hcb_na huv
        | exact hnc.1 huv
        | exact hnc.2 huv
        | simp [hax_ne, hbx_ne, hcx_ne, hdx_ne, hda_ne.symm, hdb_ne.symm, hcd_ne] at hfu
    have hd_ab : a ∈ t d ∨ b ∈ t d := by
      by_contra! hnd
      obtain ⟨u, hu, v, hv, huv, hfu⟩ := hno (fun z => decide (z = x ∨ z = c))
      have hu' : u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = d := by simpa [hX_eq] using hu
      have hv' : v = x ∨ v = a ∨ v = b ∨ v = c ∨ v = d := by simpa [hX_eq] using hv
      have hda_na : d ∉ t a := fun h => hnd.1 ((hsym a haX d hdX).mp h)
      have hdb_na : d ∉ t b := fun h => hnd.2 ((hsym b hbX d hdX).mp h)
      rcases hu' with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv' with rfl | rfl | rfl | rfl | rfl
      all_goals
        first
        | exact hirr _ hu huv
        | exact hcx huv
        | exact hxc huv
        | exact hab_na huv
        | exact hba_na huv
        | exact hda_na huv
        | exact hdb_na huv
        | exact hnd.1 huv
        | exact hnd.2 huv
        | simp [hax_ne, hbx_ne, hcx_ne, hdx_ne, hca_ne.symm, hcb_ne.symm, hcd_ne.symm] at hfu
    have hdisj_cd : Disjoint (t c) (t d) := htri c hcX d hdX hcd
    have hfinish : ∀ p q : Fin 22,
        p ∈ X → q ∈ X → p ≠ q → p ≠ x → q ≠ x → p ≠ c → q ≠ c → p ≠ d → q ≠ d →
        X = {x, p, q, c, d} → t x = {p, q} →
        p ∈ t x → q ∈ t x → p ∈ t c → q ∈ t d →
        (∀ S ⊆ X, (∀ u ∈ S, ∀ v ∈ S, v ∉ t u) → S.card ≤ 2) ∧
        (∃ f : Fin 22 → Bool,
          (∑ u ∈ X, ∑ v ∈ X, if v ∈ t u ∧ f u = f v then (1 : ℕ) else 0) ≤ 2) := by
      intro p q hpX hqX hpq hpx hqx hpc hqc hpd hqd hXp htxp hpx_e hqx_e hpc_e hqd_e
      have hcp_e : c ∈ t p := (hsym c hcX p hpX).mp hpc_e
      have hdq_e : d ∈ t q := (hsym d hdX q hqX).mp hqd_e
      have hxp_e : x ∈ t p := (hsym x hx p hpX).mp hpx_e
      have hxq_e : x ∈ t q := (hsym x hx q hqX).mp hqx_e
      have hpair_eq : ∀ z ∈ X, ∀ y1 y2 : Fin 22, y1 ≠ y2 → y1 ∈ t z → y2 ∈ t z → t z = {y1, y2} := by
        intro z hz y1 y2 hne hy1 hy2
        have hsub : ({y1, y2} : Finset (Fin 22)) ⊆ t z := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        have hcard : ({y1, y2} : Finset (Fin 22)).card = 2 := card_pair hne
        exact (eq_of_subset_of_card_le hsub (by have := hdeg_le2 z hz; omega)).symm
      have htp : t p = {x, c} := hpair_eq p hpX x c hcx_ne.symm hxp_e hcp_e
      have htq : t q = {x, d} := hpair_eq q hqX x d hdx_ne.symm hxq_e hdq_e
      have htc : t c = {p, d} := hpair_eq c hcX p d hpd hpc_e hcd
      have htd : t d = {c, q} := hpair_eq d hdX c q hqc.symm hdc hqd_e
      constructor
      · intro S hSX hind
        have hpair_le1 : ∀ u v : Fin 22, v ∈ t u → (S ∩ {u, v}).card ≤ 1 := by
          intro u v huv
          by_contra! h2
          have hle : (S ∩ {u, v}).card ≤ ({u, v} : Finset (Fin 22)).card :=
            card_le_card inter_subset_right
          have hcard2 : ({u, v} : Finset (Fin 22)).card ≤ 2 := card_le_two
          have heq : S ∩ {u, v} = {u, v} :=
            eq_of_subset_of_card_le inter_subset_right (by omega)
          have huS : u ∈ S := (mem_inter.mp (heq ▸ mem_insert_self u {v})).1
          have hvS : v ∈ S := (mem_inter.mp (heq ▸ mem_insert_of_mem (mem_singleton_self v))).1
          exact hind u huS v hvS huv
        by_cases hqS : q ∈ S
        · have hxS : x ∉ S := fun hxS => hind x hxS q hqS hqx_e
          have hdS : d ∉ S := fun hdS => hind d hdS q hqS hqd_e
          have hSsub : S ⊆ {q} ∪ (S ∩ {p, c}) := by
            intro z hz
            have hzX : z ∈ ({x, p, q, c, d} : Finset (Fin 22)) := hXp ▸ hSX hz
            simp only [mem_insert, mem_singleton] at hzX
            rcases hzX with rfl | rfl | rfl | rfl | rfl
            · exact (hxS hz).elim
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
            · exact mem_union_left _ (mem_singleton_self _)
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
            · exact (hdS hz).elim
          have h1 := hpair_le1 c p hpc_e
          rw [pair_comm] at h1
          calc S.card ≤ ({q} ∪ (S ∩ {p, c})).card := card_le_card hSsub
            _ ≤ ({q} : Finset (Fin 22)).card + (S ∩ {p, c}).card := card_union_le _ _
            _ ≤ 1 + 1 := by simp only [card_singleton]; omega
            _ = 2 := rfl
        · have hSsub : S ⊆ (S ∩ {x, p}) ∪ (S ∩ {c, d}) := by
            intro z hz
            have hzX : z ∈ ({x, p, q, c, d} : Finset (Fin 22)) := hXp ▸ hSX hz
            simp only [mem_insert, mem_singleton] at hzX
            rcases hzX with rfl | rfl | rfl | rfl | rfl
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, by simp⟩)
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, by simp⟩)
            · exact (hqS hz).elim
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
            · exact mem_union_right _ (mem_inter.mpr ⟨hz, by simp⟩)
          have h1 := hpair_le1 x p hpx_e
          have h2 := hpair_le1 c d hcd
          calc S.card ≤ ((S ∩ {x, p}) ∪ (S ∩ {c, d})).card := card_le_card hSsub
            _ ≤ (S ∩ {x, p}).card + (S ∩ {c, d}).card := card_union_le _ _
            _ ≤ 1 + 1 := by omega
            _ = 2 := rfl
      · let f (z : Fin 22) : Bool := decide (z = x ∨ z = c)
        refine ⟨f, ?_⟩
        have hfx : f x = true := by simp [f]
        have hfc : f c = true := by simp [f]
        have hfp : f p = false := by simp [f, hpx, hpc]
        have hfq : f q = false := by simp [f, hqx, hqc]
        have hfd : f d = false := by simp [f, hdx_ne, hcd_ne.symm]
        have hrow (u : Fin 22) (hu : u ∈ X) (y1 y2 : Fin 22) (hne : y1 ≠ y2) (htu : t u = {y1, y2}) :
            (∑ v ∈ X, if v ∈ t u ∧ f u = f v then (1 : ℕ) else 0) =
              (if f u = f y1 then 1 else 0) + (if f u = f y2 then 1 else 0) := by
          have h1 : (∑ v ∈ X, if v ∈ t u ∧ f u = f v then (1 : ℕ) else 0) =
              ∑ v ∈ t u, if v ∈ t u ∧ f u = f v then (1 : ℕ) else 0 := by
            symm
            refine sum_subset (htsub u hu) fun v _ hvn => ?_
            simp [hvn]
          rw [h1, htu, sum_pair hne]
          simp
        let g (u : Fin 22) : ℕ := ∑ v ∈ X, if v ∈ t u ∧ f u = f v then (1 : ℕ) else 0
        change (∑ u ∈ X, g u) ≤ 2
        rw [hXp]
        rw [sum_insert (by simp [hpx.symm, hqx.symm, hcx_ne.symm, hdx_ne.symm])]
        rw [sum_insert (by simp [hpq, hpc, hpd])]
        rw [sum_insert (by simp [hqc, hqd])]
        rw [sum_insert (by simp [hcd_ne])]
        rw [sum_singleton]
        dsimp only [g]
        rw [hrow x hx p q hpq htxp, hrow p hpX x c hcx_ne.symm htp,
          hrow q hqX x d hdx_ne.symm htq, hrow c hcX p d hpd htc,
          hrow d hdX c q hqc.symm htd]
        simp [hfx, hfc, hfp, hfq, hfd]
    refine ⟨hX5, ?_⟩
    rcases hc_ab with hac | hbc <;> rcases hd_ab with had | hbd
    · exact (disjoint_left.mp hdisj_cd hac had).elim
    · exact hfinish a b haX hbX hab hax_ne hbx_ne hca_ne.symm hcb_ne.symm hda_ne.symm hdb_ne.symm
        hX_eq htx_eq hax hbx hac hbd
    · have hX_swap : X = {x, b, a, c, d} := by
        rw [hX_eq]; ext z; simp only [mem_insert, mem_singleton]; tauto
      have htx_swap : t x = {b, a} := by rw [htx_eq, pair_comm]
      exact hfinish b a hbX haX hab.symm hbx_ne hax_ne hcb_ne.symm hca_ne.symm hdb_ne.symm hda_ne.symm
        hX_swap htx_swap hbx hax hbc had
    · exact (disjoint_left.mp hdisj_cd hbc hbd).elim

def H1 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)) (f : Fin 22 → Bool),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card = 4 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) →
    34 ≤ (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H2 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card = 5 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ x ∈ X, t x = ∅) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    17 ≤ (∑ u ∈ P, (t u).card) → 17 ≤ (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H3 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)) (f : Fin 22 → Bool),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → 8 ≤ P.card → 8 ≤ Q.card → X.card = 5 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∃ x ∈ X, (t x).Nonempty) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) →
    34 ≤ (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 P Q t X A N hPQ hP8 hQ8 hXle htsub hirr hp0 hq0 hsym htri hsat hdeg hfew hnbhd
  let EP := ∑ u ∈ P, (t u).card
  let EQ := ∑ v ∈ Q, (t v).card
  let EX := ∑ x ∈ X, (t x).card
  obtain ⟨hsumP, hsumQ, hsumX⟩ := sum_deg_P_Q_X P Q t hPQ htsub hsym
  have hsumAll : (∑ u ∈ P, (N u).card) + (∑ v ∈ Q, (N v).card) + (∑ x ∈ X, (N x).card) =
      ∑ i : Fin 22, (N i).card := partition_sum P Q hPQ (fun i => (N i).card)
  obtain ⟨p0, hp0P, htp0⟩ := hp0
  obtain ⟨q0, hq0Q, htq0⟩ := hq0
  have hNp0 : N p0 = Q := N_of_empty_P hPQ htsub hp0P htp0
  have hNq0 : N q0 = P := N_of_empty_Q hPQ htsub hq0Q htq0
  have hb_p0 := hnbhd p0
  have hb_q0 := hnbhd q0
  change 2 * ((∑ j ∈ N p0, (N j).card) + 17) ≤ ∑ j, (N j).card at hb_p0
  change 2 * ((∑ j ∈ N q0, (N j).card) + 17) ≤ ∑ j, (N j).card at hb_q0
  rw [hNp0] at hb_p0
  rw [hNq0] at hb_q0
  have hEP_EX : 34 ≤ 2 * EP + EX := by
    change ∑ u ∈ P, (N u).card = _ + EP at hsumP
    change ∑ v ∈ Q, (N v).card = _ + EQ at hsumQ
    change ∑ x ∈ X, (N x).card = EP + EQ + EX at hsumX
    omega
  have hEQ_EX : 34 ≤ 2 * EQ + EX := by
    change ∑ u ∈ P, (N u).card = _ + EP at hsumP
    change ∑ v ∈ Q, (N v).card = _ + EQ at hsumQ
    change ∑ x ∈ X, (N x).card = EP + EQ + EX at hsumX
    omega
  have hsumX_ge : 34 ≤ ∑ x ∈ X, (N x).card := by
    change ∑ x ∈ X, (N x).card = EP + EQ + EX at hsumX
    omega
  have hX_ge4 : 4 ≤ X.card := by
    by_contra! hle3
    have hsumX_le : (∑ x ∈ X, (N x).card) ≤ X.card * (8 + X.card) := by
      calc ∑ x ∈ X, (N x).card
          ≤ ∑ _x ∈ X, (8 + X.card) := by
            refine sum_le_sum fun x hx => ?_
            have hbx := deg_X_bound P Q t hPQ htsub ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
              hsym htri hsat hdeg x hx
            change (N x).card + (t x).card ≤ 8 + X.card at hbx
            omega
        _ = X.card * (8 + X.card) := by simp
    have hmul : X.card * (8 + X.card) ≤ 33 := by
      have : X.card ≤ 3 := by omega
      nlinarith
    omega
  have hX45 : X.card = 4 ∨ X.card = 5 := by omega
  have htri_X : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y) := by
    intro x hx y hy hyx
    have hAxy : A x y := (adj_of_X_X hsym hx hy).mpr hyx
    have hd : Disjoint (N x) (N y) := htri x y hAxy
    refine disjoint_left.mpr fun z hzx hzy => ?_
    have hzX : z ∈ X := htsub x hzx
    have hzNx : z ∈ N x := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hx hzX).mpr hzx⟩
    have hzNy : z ∈ N y := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hy hzX).mpr hzy⟩
    exact disjoint_left.mp hd hzNx hzNy
  rcases tf_le5_bipartite_or_c5 X t hXle (fun x _ => htsub x) (fun x _ => hirr x) hsym htri_X
    with ⟨f, hf_prop⟩ | ⟨hX5, hind_le2, f, hf_le2⟩
  · by_cases h33 : EP + EQ ≤ 33
    · have hflip := flip_sum_cut P Q t hPQ htsub hsym f
      dsimp only at hflip
      have hzero : (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) = 0 := by
        refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
        split_ifs with h
        · exact (hf_prop x hx y hy h.1 h.2).elim
        · rfl
      rw [hzero] at hflip
      let c1 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else f i
      let c2 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else !(f i)
      by_cases hc1 : (∑ i, ∑ j, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) < 34
      · exact ⟨c1, hc1⟩
      · refine ⟨c2, ?_⟩
        change (∑ i, ∑ j, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) +
          (∑ i, ∑ j, if A i j ∧ c2 i = c2 j then (1 : ℕ) else 0) = 2 * EP + 2 * EQ + 2 * 0 at hflip
        omega
    · have h34 : 34 ≤ EP + EQ := by omega
      rcases hX45 with hX4 | hX5
      · exact h1 P Q t f hPQ hP8 hQ8 hX4 htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
          hsym htri hsat hdeg hfew hnbhd hf_prop h34
      · by_cases hEX0 : ∀ x ∈ X, t x = ∅
        · have hEX_zero : EX = 0 := sum_eq_zero fun x hx => by simp [hEX0 x hx]
          have hEP17 : 17 ≤ EP := by omega
          have hEQ17 : 17 ≤ EQ := by omega
          exact h2 P Q t hPQ hP8 hQ8 hX5 htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
            hEX0 htri hsat hdeg hfew hnbhd hEP17 hEQ17
        · push Not at hEX0
          obtain ⟨x, hxX, htx_ne⟩ := hEX0
          exact h3 P Q t f hPQ hP8 hQ8 hX5 htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
            hsym ⟨x, hxX, htx_ne⟩ htri hsat hdeg hfew hnbhd hf_prop h34
  · have htP_le2 : ∀ u ∈ P, (t u).card ≤ 2 := by
      intro u hu
      refine hind_le2 (t u) (htsub u) fun x hx y hy hyx => ?_
      have hxX : x ∈ X := htsub u hx
      have hyX : y ∈ X := htsub u hy
      have hd : Disjoint (N x) (N y) := htri x y ((adj_of_X_X hsym hxX hyX).mpr hyx)
      have huNx : u ∈ N x := mem_filter.mpr ⟨mem_univ _,
        (adj_symm P Q t x u).mpr ((adj_of_P_X htsub hu hxX).mpr hx)⟩
      have huNy : u ∈ N y := mem_filter.mpr ⟨mem_univ _,
        (adj_symm P Q t y u).mpr ((adj_of_P_X htsub hu hyX).mpr hy)⟩
      exact disjoint_left.mp hd huNx huNy
    have htQ_le2 : ∀ v ∈ Q, (t v).card ≤ 2 := by
      intro v hv
      refine hind_le2 (t v) (htsub v) fun x hx y hy hyx => ?_
      have hxX : x ∈ X := htsub v hx
      have hyX : y ∈ X := htsub v hy
      have hd : Disjoint (N x) (N y) := htri x y ((adj_of_X_X hsym hxX hyX).mpr hyx)
      have hvNx : v ∈ N x := mem_filter.mpr ⟨mem_univ _,
        (adj_symm P Q t x v).mpr ((adj_of_Q_X htsub hv hxX).mpr hx)⟩
      have hvNy : v ∈ N y := mem_filter.mpr ⟨mem_univ _,
        (adj_symm P Q t y v).mpr ((adj_of_Q_X htsub hv hyX).mpr hy)⟩
      exact disjoint_left.mp hd hvNx hvNy
    have hEP_le : EP ≤ (P.card - 1) * 2 := by
      calc EP = (t p0).card + ∑ u ∈ P.erase p0, (t u).card := (add_sum_erase P _ hp0P).symm
        _ = ∑ u ∈ P.erase p0, (t u).card := by simp [htp0]
        _ ≤ ∑ _u ∈ P.erase p0, 2 := sum_le_sum fun u hu => htP_le2 u (mem_of_mem_erase hu)
        _ = (P.card - 1) * 2 := by simp [card_erase_of_mem hp0P]
    have hEQ_le : EQ ≤ (Q.card - 1) * 2 := by
      calc EQ = (t q0).card + ∑ v ∈ Q.erase q0, (t v).card := (add_sum_erase Q _ hq0Q).symm
        _ = ∑ v ∈ Q.erase q0, (t v).card := by simp [htq0]
        _ ≤ ∑ _v ∈ Q.erase q0, 2 := sum_le_sum fun v hv => htQ_le2 v (mem_of_mem_erase hv)
        _ = (Q.card - 1) * 2 := by simp [card_erase_of_mem hq0Q]
    have htot := partition_card P Q hPQ
    change P.card + Q.card + X.card = 22 at htot
    have hEPQ_le30 : EP + EQ ≤ 30 := by omega
    have hflip := flip_sum_cut P Q t hPQ htsub hsym f
    dsimp only at hflip
    let c1 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else f i
    let c2 (i : Fin 22) : Bool := if i ∈ P then true else if i ∈ Q then false else !(f i)
    by_cases hc1 : (∑ i, ∑ j, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) < 34
    · exact ⟨c1, hc1⟩
    · refine ⟨c2, ?_⟩
      change (∑ i, ∑ j, if A i j ∧ c1 i = c1 j then (1 : ℕ) else 0) +
        (∑ i, ∑ j, if A i j ∧ c2 i = c2 j then (1 : ℕ) else 0) =
        2 * EP + 2 * EQ + 2 * (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) at hflip
      omega

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1
