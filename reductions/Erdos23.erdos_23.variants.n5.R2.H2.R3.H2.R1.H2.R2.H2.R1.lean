import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H2.R1 of step Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H2
-- Credit: @agentcarlosian

/-!
Eliminates dense and small-cut families for
Erdos23.erdos_23.variants.n5.R2.H2.R3.H2.R1.H2.R2.H2 (|P| = 8, |Q| = 8, |X| = 6):
1. Proves tight degree bounds from the edge-sum bound on p0, q0 and few degree-7 vertices:
   d(u) <= 8 for all u in P, d(v) <= 8 for all v in Q, and d(x) <= 9 for all x in X.
2. Classifies every triangle-free graph on 6 vertices as either bipartite or containing
   an induced C5 plus a 6th vertex w, admitting a 2-coloring with at most one monochromatic edge.
3. Eliminates all non-bipartite G[X] with E_P + E_Q <= 31 and all bipartite G[X] with E_P + E_Q <= 33.
4. Eliminates all dense bipartite G[X] with 16 <= sum_{x in X} |t(x)| (i.e. e(X) >= 8).

Reduces the step to three tighter cases:
- H1: non-bipartite G[X] (C5 + w) with 32 <= E_P + E_Q.
- H2: edgeless G[X] with 17 <= E_P and 17 <= E_Q.
- H3: bipartite G[X] with 1 <= e(X) <= 7 and 34 <= E_P + E_Q.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H2_R1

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
        simp only [ha, c1, c2, hiP, hiQ, hiX, hjP, hjQ, hjX, ite_false,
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


private lemma tf_le5_c5_struct (X : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hXle : X.card ≤ 5) (htsub : ∀ x ∈ X, t x ⊆ X) (hirr : ∀ x ∈ X, x ∉ t x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x ↔ x ∈ t y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y)) :
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) ∨
    (X.card = 5 ∧
      (∀ x ∈ X, (t x).card = 2) ∧
      (∀ S ⊆ X, (∀ x ∈ S, ∀ y ∈ S, y ∉ t x) → S.card ≤ 2) ∧
      (∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, y ∉ t x) →
        ∃ J ⊆ X, I ⊆ J ∧ J.card = 2 ∧ ∀ x ∈ J, ∀ y ∈ J, y ∉ t x)) := by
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
        (∀ z ∈ X, (t z).card = 2) ∧
        (∀ S ⊆ X, (∀ u ∈ S, ∀ v ∈ S, v ∉ t u) → S.card ≤ 2) ∧
        (∀ I ⊆ X, (∀ u ∈ I, ∀ v ∈ I, v ∉ t u) →
          ∃ J ⊆ X, I ⊆ J ∧ J.card = 2 ∧ ∀ u ∈ J, ∀ v ∈ J, v ∉ t u) := by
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
      have hdeg2 : ∀ z ∈ X, (t z).card = 2 := by
        intro z hz
        have hz' : z = x ∨ z = p ∨ z = q ∨ z = c ∨ z = d := by simpa [hXp] using hz
        rcases hz' with rfl | rfl | rfl | rfl | rfl
        · rw [htxp, card_pair hpq]
        · rw [htp, card_pair hcx_ne.symm]
        · rw [htq, card_pair hdx_ne.symm]
        · rw [htc, card_pair hpd]
        · rw [htd, card_pair hqc.symm]
      have hind2 : ∀ S ⊆ X, (∀ u ∈ S, ∀ v ∈ S, v ∉ t u) → S.card ≤ 2 := by
        intro S hSX hind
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
      refine ⟨hdeg2, hind2, ?_⟩
      intro I hIX hindI
      have hIle2 : I.card ≤ 2 := hind2 I hIX hindI
      have hmk : ∀ y1 y2 : Fin 22, y1 ∈ X → y2 ∈ X → y1 ≠ y2 → y2 ∉ t y1 →
          ({y1, y2} : Finset (Fin 22)) ⊆ X ∧ ({y1, y2} : Finset (Fin 22)).card = 2 ∧
          ∀ u ∈ ({y1, y2} : Finset (Fin 22)), ∀ v ∈ ({y1, y2} : Finset (Fin 22)), v ∉ t u := by
        intro y1 y2 hy1 hy2 hne hna
        refine ⟨by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
          card_pair hne, ?_⟩
        intro u hu v hv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact hirr _ hy1
        · exact hna
        · exact fun h => hna ((hsym _ hy1 _ hy2).mpr h)
        · exact hirr _ hy2
      have hne_pq : q ∉ t p := by rw [htp]; simp [hqx, hqc]
      have hne_xc : c ∉ t x := by rw [htxp]; simp [hpc.symm, hqc.symm]
      have hne_dp : p ∉ t d := by rw [htd]; simp [hpc, hpq]
      by_cases hI2 : I.card = 2
      · exact ⟨I, hIX, Subset.rfl, hI2, hindI⟩
      · by_cases hI0 : I.card = 0
        · have hIe : I = ∅ := card_eq_zero.mp hI0
          obtain ⟨h1, h2, h3⟩ := hmk p q hpX hqX hpq hne_pq
          exact ⟨{p, q}, h1, by simp [hIe], h2, h3⟩
        · have hI1 : I.card = 1 := by omega
          obtain ⟨z, rfl⟩ := card_eq_one.mp hI1
          have hzX : z ∈ X := hIX (mem_singleton_self z)
          have hz' : z = x ∨ z = p ∨ z = q ∨ z = c ∨ z = d := by simpa [hXp] using hzX
          rcases hz' with hz | hz | hz | hz | hz
          · obtain ⟨h1, h2, h3⟩ := hmk x c hx hcX hcx_ne.symm hne_xc
            exact ⟨{x, c}, h1, by simp [hz], h2, h3⟩
          · obtain ⟨h1, h2, h3⟩ := hmk p q hpX hqX hpq hne_pq
            exact ⟨{p, q}, h1, by simp [hz], h2, h3⟩
          · obtain ⟨h1, h2, h3⟩ := hmk p q hpX hqX hpq hne_pq
            exact ⟨{p, q}, h1, by simp [hz], h2, h3⟩
          · obtain ⟨h1, h2, h3⟩ := hmk x c hx hcX hcx_ne.symm hne_xc
            exact ⟨{x, c}, h1, by simp [hz], h2, h3⟩
          · obtain ⟨h1, h2, h3⟩ := hmk d p hdX hpX hpd.symm hne_dp
            exact ⟨{d, p}, h1, by simp [hz], h2, h3⟩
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

private lemma exists_erase_nonbipartite_6 (X : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hX6 : X.card = 6) (htsub : ∀ x ∈ X, t x ⊆ X) (hirr : ∀ x ∈ X, x ∉ t x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x ↔ x ∈ t y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y))
    (hno : ∀ f : Fin 22 → Bool, ∃ x ∈ X, ∃ y ∈ X, y ∈ t x ∧ f x = f y) :
    ∃ w ∈ X, ¬ ∃ f : Fin 22 → Bool,
      ∀ x ∈ X.erase w, ∀ y ∈ X.erase w, y ∈ t x → f x ≠ f y := by
  by_contra! hall
  have hno_c5 : ∀ a1 a2 a3 a4 a5 w : Fin 22, w ∈ X →
      a1 ∈ X.erase w → a2 ∈ X.erase w → a3 ∈ X.erase w → a4 ∈ X.erase w → a5 ∈ X.erase w →
      a2 ∈ t a1 → a3 ∈ t a2 → a4 ∈ t a3 → a5 ∈ t a4 → a1 ∈ t a5 → False := by
    intro a1 a2 a3 a4 a5 w hw ha1 ha2 ha3 ha4 ha5 h12 h23 h34 h45 h51
    obtain ⟨f, hf⟩ := hall w hw
    have e1 := hf a1 ha1 a2 ha2 h12
    have e2 := hf a2 ha2 a3 ha3 h23
    have e3 := hf a3 ha3 a4 ha4 h34
    have e4 := hf a4 ha4 a5 ha5 h45
    have e5 := hf a5 ha5 a1 ha1 h51
    revert e1 e2 e3 e4 e5
    cases f a1 <;> cases f a2 <;> cases f a3 <;> cases f a4 <;> cases f a5 <;> decide
  have hmin2 : ∀ x ∈ X, 2 ≤ (t x).card := by
    intro x hx
    by_contra! hle1
    obtain ⟨f, hf⟩ := hall x hx
    by_cases h0 : (t x).card = 0
    · have hte : t x = ∅ := card_eq_zero.mp h0
      obtain ⟨u, hu, v, hv, huv, hfeq⟩ := hno f
      have hux : u ≠ x := fun h => by rw [h, hte] at huv; exact notMem_empty v huv
      have hvx : v ≠ x := fun h => by
        have := (hsym u hu v hv).mp huv; rw [h, hte] at this; exact notMem_empty u this
      exact hf u (mem_erase.mpr ⟨hux, hu⟩) v (mem_erase.mpr ⟨hvx, hv⟩) huv hfeq
    · have h1 : (t x).card = 1 := by omega
      obtain ⟨a, htx⟩ := card_eq_one.mp h1
      let f' (z : Fin 22) : Bool := if z = x then !(f a) else f z
      obtain ⟨u, hu, v, hv, huv, hfeq⟩ := hno f'
      have hne : u ≠ v := fun h => hirr u hu (h ▸ huv)
      by_cases hux : u = x
      · subst hux
        have hva : v = a := mem_singleton.mp (htx ▸ huv)
        subst hva
        simp [f', hne.symm] at hfeq
      · by_cases hvx : v = x
        · subst hvx
          have hua : u = a := mem_singleton.mp (htx ▸ (hsym u hu v hv).mp huv)
          subst hua
          simp [f', hne] at hfeq
        · have hfuv : f u = f v := by simpa [f', hux, hvx] using hfeq
          exact hf u (mem_erase.mpr ⟨hux, hu⟩) v (mem_erase.mpr ⟨hvx, hv⟩) huv hfuv
  have hmax2 : ∀ x ∈ X, (t x).card ≤ 2 := by
    intro x hx
    by_contra! h3
    obtain ⟨u, huX, v, hvX, huv, hfeq⟩ := hno (fun z => decide (z ∈ t x))
    have hne : u ≠ v := fun h => hirr u huX (h ▸ huv)
    by_cases hux : u ∈ t x
    · have hvx : v ∈ t x := by simpa [hux] using hfeq.symm
      exact disjoint_left.mp (htri x hx u huX hux) hvx huv
    · have hvx : v ∉ t x := by simpa [hux] using hfeq.symm
      have hux_ne : u ≠ x := fun h => hvx (h ▸ huv)
      have hvx_ne : v ≠ x := fun h => hux ((hsym x hx u huX).mpr (h ▸ huv))
      have hsub : insert x (insert u (insert v (t x))) ⊆ X := by
        intro z hz; simp only [mem_insert] at hz
        rcases hz with rfl | rfl | rfl | hz
        · exact hx
        · exact huX
        · exact hvX
        · exact htsub x hx hz
      have hcard : (insert x (insert u (insert v (t x)))).card = (t x).card + 3 := by
        rw [card_insert_of_notMem (by simp [hux_ne.symm, hvx_ne.symm, hirr x hx]),
          card_insert_of_notMem (by simp [hne, hux]),
          card_insert_of_notMem hvx]
      have htx3 : (t x).card = 3 := by have := card_le_card hsub; omega
      have hXeq : X = insert x (insert u (insert v (t x))) :=
        (eq_of_subset_of_card_le hsub (by omega)).symm
      have hua_ex : ((t u).erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem huv]; have := hmin2 u huX; omega
      obtain ⟨a, ha_er⟩ := hua_ex
      have hau : a ∈ t u := mem_of_mem_erase ha_er
      have hav : a ≠ v := ne_of_mem_erase ha_er
      have haX : a ∈ X := htsub u huX hau
      have hau_ne : a ≠ u := fun h => hirr u huX (h ▸ hau)
      have hax_ne : a ≠ x := fun h => hux ((hsym x hx u huX).mpr (h ▸ hau))
      have hax : a ∈ t x := by
        have ha' := hXeq ▸ haX
        simp only [mem_insert] at ha'
        rcases ha' with rfl | rfl | rfl | h
        · exact (hax_ne rfl).elim
        · exact (hau_ne rfl).elim
        · exact (hav rfl).elim
        · exact h
      have hvu : u ∈ t v := (hsym u huX v hvX).mp huv
      have hvb_ex : ((t v).erase u).Nonempty := by
        rw [← card_pos, card_erase_of_mem hvu]; have := hmin2 v hvX; omega
      obtain ⟨b, hb_er⟩ := hvb_ex
      have hbv : b ∈ t v := mem_of_mem_erase hb_er
      have hbu : b ≠ u := ne_of_mem_erase hb_er
      have hbX : b ∈ X := htsub v hvX hbv
      have hbv_ne : b ≠ v := fun h => hirr v hvX (h ▸ hbv)
      have hbx_ne : b ≠ x := fun h => hvx ((hsym x hx v hvX).mpr (h ▸ hbv))
      have hbx : b ∈ t x := by
        have hb' := hXeq ▸ hbX
        simp only [mem_insert] at hb'
        rcases hb' with rfl | rfl | rfl | h
        · exact (hbx_ne rfl).elim
        · exact (hbu rfl).elim
        · exact (hbv_ne rfl).elim
        · exact h
      have hab : a ≠ b := fun h => disjoint_left.mp (htri u huX v hvX huv) hau (h ▸ hbv)
      have hw_ex : ((t x).erase a |>.erase b).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbx⟩),
          card_erase_of_mem hax]; omega
      obtain ⟨w, hw_er⟩ := hw_ex
      have hwb : w ≠ b := ne_of_mem_erase hw_er
      have hwa : w ≠ a := ne_of_mem_erase (mem_of_mem_erase hw_er)
      have hwx : w ∈ t x := mem_of_mem_erase (mem_of_mem_erase hw_er)
      have hwX : w ∈ X := htsub x hx hwx
      have hwx_ne : w ≠ x := fun h => hirr x hx (h ▸ hwx)
      have hwu_ne : w ≠ u := fun h => hux (h ▸ hwx)
      have hwv_ne : w ≠ v := fun h => hvx (h ▸ hwx)
      exact hno_c5 x a u v b w hwX
        (mem_erase.mpr ⟨hwx_ne.symm, hx⟩) (mem_erase.mpr ⟨hwa.symm, haX⟩)
        (mem_erase.mpr ⟨hwu_ne.symm, huX⟩) (mem_erase.mpr ⟨hwv_ne.symm, hvX⟩)
        (mem_erase.mpr ⟨hwb.symm, hbX⟩)
        hax ((hsym u huX a haX).mp hau) huv hbv ((hsym x hx b hbX).mp hbx)
  have hreg2 : ∀ x ∈ X, (t x).card = 2 := fun x hx =>
    le_antisymm (hmax2 x hx) (hmin2 x hx)
  have hXne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hXne
  obtain ⟨a, b, hab, htx_eq⟩ := card_eq_two.mp (hreg2 x hx)
  have hax : a ∈ t x := htx_eq ▸ mem_insert_self a {b}
  have hbx : b ∈ t x := htx_eq ▸ mem_insert_of_mem (mem_singleton_self b)
  have haX : a ∈ X := htsub x hx hax
  have hbX : b ∈ X := htsub x hx hbx
  have hxa : x ∈ t a := (hsym x hx a haX).mp hax
  have hxb : x ∈ t b := (hsym x hx b hbX).mp hbx
  have hax_ne : a ≠ x := fun h => hirr x hx (h ▸ hax)
  have hbx_ne : b ≠ x := fun h => hirr x hx (h ▸ hbx)
  have hab_na : b ∉ t a := fun h => disjoint_left.mp (htri x hx a haX hax) hbx h
  have hba_na : a ∉ t b := fun h => hab_na ((hsym b hbX a haX).mp h)
  have hpair_eq : ∀ z ∈ X, ∀ y1 y2 : Fin 22, y1 ≠ y2 → y1 ∈ t z → y2 ∈ t z → t z = {y1, y2} := by
    intro z hz y1 y2 hne hy1 hy2
    have hsub : ({y1, y2} : Finset (Fin 22)) ⊆ t z := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne, hreg2 z hz])).symm
  obtain ⟨c, hc_er⟩ : ((t a).erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxa, hreg2 a haX]; omega
  have hca : c ∈ t a := mem_of_mem_erase hc_er
  have hcx_ne : c ≠ x := ne_of_mem_erase hc_er
  have hcX : c ∈ X := htsub a haX hca
  have hca_ne : c ≠ a := fun h => hirr a haX (h ▸ hca)
  have hcb_ne : c ≠ b := fun h => hab_na (h ▸ hca)
  have hac : a ∈ t c := (hsym a haX c hcX).mp hca
  have hta_eq : t a = {x, c} := hpair_eq a haX x c hcx_ne.symm hxa hca
  obtain ⟨d, hd_er⟩ : ((t b).erase x).Nonempty := by
    rw [← card_pos, card_erase_of_mem hxb, hreg2 b hbX]; omega
  have hdb : d ∈ t b := mem_of_mem_erase hd_er
  have hdx_ne : d ≠ x := ne_of_mem_erase hd_er
  have hdX : d ∈ X := htsub b hbX hdb
  have hdb_ne : d ≠ b := fun h => hirr b hbX (h ▸ hdb)
  have hda_ne : d ≠ a := fun h => hba_na (h ▸ hdb)
  have hbd : b ∈ t d := (hsym b hbX d hdX).mp hdb
  have htb_eq : t b = {x, d} := hpair_eq b hbX x d hdx_ne.symm hxb hdb
  by_cases hcd_eq : c = d
  · subst hcd_eq
    have htc_eq : t c = {a, b} := hpair_eq c hcX a b hab hac hbd
    have h4sub : ({x, a, b, c} : Finset (Fin 22)) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({x, a, b, c} : Finset (Fin 22)).card = 4 := by
      rw [card_insert_of_notMem (by simp [hax_ne.symm, hbx_ne.symm, hcx_ne.symm]),
        card_insert_of_notMem (by simp [hab, hca_ne.symm]),
        card_insert_of_notMem (by simp [hcb_ne.symm]), card_singleton]
    have hrest_card : (X \ {x, a, b, c}).card = 2 := by
      rw [card_sdiff_of_subset h4sub, hX6, h4card]
    obtain ⟨e, he_s⟩ : (X \ {x, a, b, c}).Nonempty := card_pos.mp (by omega)
    have heX : e ∈ X := (mem_sdiff.mp he_s).1
    have he_not4 : e ∉ ({x, a, b, c} : Finset (Fin 22)) := (mem_sdiff.mp he_s).2
    have hte_sub : t e ⊆ (X \ {x, a, b, c}).erase e := by
      intro z hz
      have hzX : z ∈ X := htsub e heX hz
      have hze : z ≠ e := fun h => hirr e heX (h ▸ hz)
      refine mem_erase.mpr ⟨hze, mem_sdiff.mpr ⟨hzX, fun hz4 => ?_⟩⟩
      have hez : e ∈ t z := (hsym e heX z hzX).mp hz
      simp only [mem_insert, mem_singleton] at hz4
      rcases hz4 with rfl | rfl | rfl | rfl
      · rw [htx_eq] at hez; exact he_not4 (by simp only [mem_insert, mem_singleton] at hez ⊢; tauto)
      · rw [hta_eq] at hez; exact he_not4 (by simp only [mem_insert, mem_singleton] at hez ⊢; tauto)
      · rw [htb_eq] at hez; exact he_not4 (by simp only [mem_insert, mem_singleton] at hez ⊢; tauto)
      · rw [htc_eq] at hez; exact he_not4 (by simp only [mem_insert, mem_singleton] at hez ⊢; tauto)
    have hle1 : (t e).card ≤ 1 := by
      calc (t e).card ≤ ((X \ {x, a, b, c}).erase e).card := card_le_card hte_sub
        _ = 1 := by rw [card_erase_of_mem he_s, hrest_card]
    have := hreg2 e heX
    omega
  · have h5sub : ({x, a, b, c, d} : Finset (Fin 22)) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    have h5card : ({x, a, b, c, d} : Finset (Fin 22)).card = 5 := by
      rw [card_insert_of_notMem (by simp [hax_ne.symm, hbx_ne.symm, hcx_ne.symm, hdx_ne.symm]),
        card_insert_of_notMem (by simp [hab, hca_ne.symm, hda_ne.symm]),
        card_insert_of_notMem (by simp [hcb_ne.symm, hdb_ne.symm]),
        card_insert_of_notMem (by simp [hcd_eq]), card_singleton]
    have hrest_card : (X \ {x, a, b, c, d}).card = 1 := by
      rw [card_sdiff_of_subset h5sub, hX6, h5card]
    obtain ⟨e, he_eq⟩ := card_eq_one.mp hrest_card
    have he_s : e ∈ X \ {x, a, b, c, d} := he_eq ▸ mem_singleton_self e
    have heX : e ∈ X := (mem_sdiff.mp he_s).1
    have he_not5 : e ∉ ({x, a, b, c, d} : Finset (Fin 22)) := (mem_sdiff.mp he_s).2
    have hex_ne : e ≠ x := fun h => he_not5 (by simp [h])
    have hea_ne : e ≠ a := fun h => he_not5 (by simp [h])
    have heb_ne : e ≠ b := fun h => he_not5 (by simp [h])
    have hec_ne : e ≠ c := fun h => he_not5 (by simp [h])
    have hed_ne : e ≠ d := fun h => he_not5 (by simp [h])
    have hX6_eq : X = {x, a, b, c, d, e} := by
      ext z
      constructor
      · intro hz
        by_cases h5 : z ∈ ({x, a, b, c, d} : Finset (Fin 22))
        · simp only [mem_insert, mem_singleton] at h5 ⊢; tauto
        · have : z ∈ X \ {x, a, b, c, d} := mem_sdiff.mpr ⟨hz, h5⟩
          rw [he_eq, mem_singleton] at this
          simp [this]
      · intro hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    by_cases hcd_e : d ∈ t c
    · exact hno_c5 x a c d b e heX
        (mem_erase.mpr ⟨hex_ne.symm, hx⟩) (mem_erase.mpr ⟨hea_ne.symm, haX⟩)
        (mem_erase.mpr ⟨hec_ne.symm, hcX⟩) (mem_erase.mpr ⟨hed_ne.symm, hdX⟩)
        (mem_erase.mpr ⟨heb_ne.symm, hbX⟩)
        hax hca hcd_e hbd hxb
    · have hce : e ∈ t c := by
        obtain ⟨z, hz_er⟩ : ((t c).erase a).Nonempty := by
          rw [← card_pos, card_erase_of_mem hac, hreg2 c hcX]; omega
        have hzc : z ∈ t c := mem_of_mem_erase hz_er
        have hza : z ≠ a := ne_of_mem_erase hz_er
        have hzX : z ∈ X := htsub c hcX hzc
        have hz' : z = x ∨ z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by simpa [hX6_eq] using hzX
        rcases hz' with h | h | h | h | h | h
        · rw [h] at hzc; have := (hsym c hcX x hx).mp hzc; rw [htx_eq] at this; simp [hca_ne, hcb_ne] at this
        · exact (hza h).elim
        · rw [h] at hzc; have := (hsym c hcX b hbX).mp hzc; rw [htb_eq] at this; simp [hcx_ne, hcd_eq] at this
        · rw [h] at hzc; exact (hirr c hcX hzc).elim
        · rw [h] at hzc; exact (hcd_e hzc).elim
        · exact h ▸ hzc
      have hde : e ∈ t d := by
        obtain ⟨z, hz_er⟩ : ((t d).erase b).Nonempty := by
          rw [← card_pos, card_erase_of_mem hbd, hreg2 d hdX]; omega
        have hzd : z ∈ t d := mem_of_mem_erase hz_er
        have hzb : z ≠ b := ne_of_mem_erase hz_er
        have hzX : z ∈ X := htsub d hdX hzd
        have hz' : z = x ∨ z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = e := by simpa [hX6_eq] using hzX
        rcases hz' with h | h | h | h | h | h
        · rw [h] at hzd; have := (hsym d hdX x hx).mp hzd; rw [htx_eq] at this; simp [hda_ne, hdb_ne] at this
        · rw [h] at hzd; have := (hsym d hdX a haX).mp hzd; rw [hta_eq] at this; simp [hdx_ne] at this; exact (hcd_eq this.symm).elim
        · exact (hzb h).elim
        · rw [h] at hzd; exact (hcd_e ((hsym d hdX c hcX).mp hzd)).elim
        · rw [h] at hzd; exact (hirr d hdX hzd).elim
        · exact h ▸ hzd
      have htc_eq : t c = {a, e} := hpair_eq c hcX a e hea_ne.symm hac hce
      have htd_eq : t d = {b, e} := hpair_eq d hdX b e heb_ne.symm hbd hde
      have hte_eq : t e = {c, d} := hpair_eq e heX c d hcd_eq
        ((hsym c hcX e heX).mp hce) ((hsym d hdX e heX).mp hde)
      let f6 (z : Fin 22) : Bool := decide (z = x ∨ z = c ∨ z = d)
      have hf6x : f6 x = true := by simp [f6]
      have hf6c : f6 c = true := by simp [f6]
      have hf6d : f6 d = true := by simp [f6]
      have hf6a : f6 a = false := by simp [f6, hax_ne, hca_ne.symm, hda_ne.symm]
      have hf6b : f6 b = false := by simp [f6, hbx_ne, hcb_ne.symm, hdb_ne.symm]
      have hf6e : f6 e = false := by simp [f6, hex_ne, hec_ne, hed_ne]
      obtain ⟨u, hu, v, hv, huv, hfu⟩ := hno f6
      have hu' : u = x ∨ u = a ∨ u = b ∨ u = c ∨ u = d ∨ u = e := by simpa [hX6_eq] using hu
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [htx_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6x] at hfu <;> first | (rw [hf6a] at hfu; exact absurd hfu (by decide)) | (rw [hf6b] at hfu; exact absurd hfu (by decide))
      · rw [hta_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6a] at hfu <;> first | (rw [hf6x] at hfu; exact absurd hfu (by decide)) | (rw [hf6c] at hfu; exact absurd hfu (by decide))
      · rw [htb_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6b] at hfu <;> first | (rw [hf6x] at hfu; exact absurd hfu (by decide)) | (rw [hf6d] at hfu; exact absurd hfu (by decide))
      · rw [htc_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6c] at hfu <;> first | (rw [hf6a] at hfu; exact absurd hfu (by decide)) | (rw [hf6e] at hfu; exact absurd hfu (by decide))
      · rw [htd_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6d] at hfu <;> first | (rw [hf6b] at hfu; exact absurd hfu (by decide)) | (rw [hf6e] at hfu; exact absurd hfu (by decide))
      · rw [hte_eq] at huv; simp only [mem_insert, mem_singleton] at huv
        rcases huv with rfl | rfl <;> rw [hf6e] at hfu <;> first | (rw [hf6c] at hfu; exact absurd hfu (by decide)) | (rw [hf6d] at hfu; exact absurd hfu (by decide))

private lemma tf_6_bipartite_or_c5 (X : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hX6 : X.card = 6) (htsub : ∀ x ∈ X, t x ⊆ X) (hirr : ∀ x ∈ X, x ∉ t x)
    (hsym : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x ↔ x ∈ t y)
    (htri : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y)) :
    (∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) ∨
    (∃ w ∈ X,
      (∀ S ⊆ X.erase w, (∀ x ∈ S, ∀ y ∈ S, y ∉ t x) → S.card ≤ 2) ∧
      ∃ f : Fin 22 → Bool,
        (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) ≤ 2) := by
  by_cases hbip : ∃ f : Fin 22 → Bool, ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y
  · exact Or.inl hbip
  · right
    have hno : ∀ f : Fin 22 → Bool, ∃ x ∈ X, ∃ y ∈ X, y ∈ t x ∧ f x = f y := by
      intro f; by_contra! h; exact hbip ⟨f, h⟩
    obtain ⟨w, hwX, hCw_nbip⟩ := exists_erase_nonbipartite_6 X t hX6 htsub hirr hsym htri hno
    let C := X.erase w
    let tC (z : Fin 22) := t z ∩ C
    have hC5 : C.card = 5 := by rw [card_erase_of_mem hwX, hX6]
    have htC_sub : ∀ x ∈ C, tC x ⊆ C := fun _ _ => inter_subset_right
    have htC_irr : ∀ x ∈ C, x ∉ tC x := fun x hx h => hirr x (mem_of_mem_erase hx) (mem_inter.mp h).1
    have htC_sym : ∀ x ∈ C, ∀ y ∈ C, y ∈ tC x ↔ x ∈ tC y := by
      intro x hx y hy
      simp only [tC, mem_inter, hx, hy, and_true]
      exact hsym x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)
    have htC_tri : ∀ x ∈ C, ∀ y ∈ C, y ∈ tC x → Disjoint (tC x) (tC y) := by
      intro x hx y hy hyx
      exact (htri x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) (mem_inter.mp hyx).1).mono
        inter_subset_left inter_subset_left
    have hres := tf_le5_c5_struct C tC (by omega) htC_sub htC_irr htC_sym htC_tri
    rcases hres with ⟨f, hf⟩ | ⟨_, hdegC, hindC, hextC⟩
    · exfalso
      apply hCw_nbip
      refine ⟨f, fun x hx y hy hyx => hf x hx y hy (mem_inter.mpr ⟨hyx, hy⟩)⟩
    · have hindC' : ∀ S ⊆ C, (∀ x ∈ S, ∀ y ∈ S, y ∉ t x) → S.card ≤ 2 := by
        intro S hSC hind
        exact hindC S hSC fun x hx y hy hyx => hind x hx y hy (mem_inter.mp hyx).1
      have htw_sub : t w ⊆ C := fun z hz =>
        mem_erase.mpr ⟨fun h => hirr w hwX (h ▸ hz), htsub w hwX hz⟩
      have htw_ind : ∀ x ∈ t w, ∀ y ∈ t w, y ∉ tC x := by
        intro x hx y hy hyx
        exact disjoint_left.mp (htri w hwX x (htsub w hwX hx) hx) hy (mem_inter.mp hyx).1
      obtain ⟨J, hJC, htwJ, hJ2, hJind⟩ := hextC (t w) htw_sub htw_ind
      let f (z : Fin 22) : Bool := decide (z ∈ J)
      refine ⟨w, hwX, hindC', f, ?_⟩
      have hwJ : w ∉ J := fun h => (mem_erase.mp (hJC h)).1 rfl
      have hfw : f w = false := by simp [f, hwJ]
      have hXw : insert w C = X := insert_erase hwX
      have hw_notC : w ∉ C := notMem_erase w X
      have hrow_w : (∑ y ∈ X, if y ∈ t w ∧ f w = f y then (1 : ℕ) else 0) = 0 := by
        refine sum_eq_zero fun y _ => ?_
        split_ifs with h
        · have hyJ : y ∈ J := htwJ h.1
          have hfy : f y = true := by simp [f, hyJ]
          rw [hfw, hfy] at h; exact absurd h.2 (by decide)
        · rfl
      have hcol_w (x : Fin 22) (hx : x ∈ C) :
          (if w ∈ t x ∧ f x = f w then (1 : ℕ) else 0) = 0 := by
        split_ifs with h
        · have hxw : x ∈ t w := (hsym x (mem_of_mem_erase hx) w hwX).mp h.1
          have hxJ : x ∈ J := htwJ hxw
          have hfx : f x = true := by simp [f, hxJ]
          rw [hfx, hfw] at h; exact absurd h.2 (by decide)
        · rfl
      have hsplit_X : (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0) =
          ∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ f x = f y then (1 : ℕ) else 0 := by
        let g (x : Fin 22) : ℕ := ∑ y ∈ X, if y ∈ t x ∧ f x = f y then (1 : ℕ) else 0
        change (∑ x ∈ X, g x) = _
        rw [← hXw, sum_insert hw_notC]
        dsimp only [g]
        rw [hrow_w, zero_add]
        refine sum_congr rfl fun x hx => ?_
        rw [← hXw, sum_insert hw_notC, hcol_w x hx, zero_add]
        refine sum_congr rfl fun y hy => ?_
        simp [tC, hy]
      rw [hsplit_X]
      have htotC : (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x then (1 : ℕ) else 0) = 10 := by
        have h1 : ∀ x ∈ C, (∑ y ∈ C, if y ∈ tC x then (1 : ℕ) else 0) = 2 := by
          intro x hx
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htC_sub x hx), hdegC x hx]
        rw [sum_congr rfl h1]; simp [hC5]
      have hmono_bi :
          (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ f x = f y then (1 : ℕ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ f x ≠ f y then (1 : ℕ) else 0) = 10 := by
        rw [← sum_add_distrib, ← htotC]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases h1 : y ∈ tC x <;> by_cases h2 : f x = f y <;> simp [h1, h2]
      have hbi_eq :
          (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ f x ≠ f y then (1 : ℕ) else 0) =
          (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ x ∈ J ∧ y ∉ J then (1 : ℕ) else 0) +
          (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ x ∉ J ∧ y ∈ J then (1 : ℕ) else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        by_cases h1 : y ∈ tC x <;> by_cases h2 : x ∈ J <;> by_cases h3 : y ∈ J <;> simp [f, h1, h2, h3]
      have hbi1 : (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ x ∈ J ∧ y ∉ J then (1 : ℕ) else 0) = 4 := by
        have hstep1 : (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ x ∈ J ∧ y ∉ J then (1 : ℕ) else 0) =
            ∑ x ∈ J, ∑ y ∈ C, if y ∈ tC x then (1 : ℕ) else 0 := by
          calc _ = ∑ x ∈ C, if x ∈ J then (∑ y ∈ C, if y ∈ tC x ∧ y ∉ J then (1 : ℕ) else 0) else 0 :=
                sum_congr rfl fun x _ => by by_cases hx : x ∈ J <;> simp [hx]
            _ = ∑ x ∈ J, ∑ y ∈ C, if y ∈ tC x ∧ y ∉ J then (1 : ℕ) else 0 := by
                rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hJC]
            _ = ∑ x ∈ J, ∑ y ∈ C, if y ∈ tC x then (1 : ℕ) else 0 := by
                refine sum_congr rfl fun x hx => sum_congr rfl fun y _ => ?_
                by_cases hy : y ∈ tC x
                · have hyJ : y ∉ J := fun h => hJind x hx y h hy
                  simp [hy, hyJ]
                · simp [hy]
        rw [hstep1]
        have h2 : ∀ x ∈ J, (∑ y ∈ C, if y ∈ tC x then (1 : ℕ) else 0) = 2 := by
          intro x hx
          rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htC_sub x (hJC hx)),
            hdegC x (hJC hx)]
        rw [sum_congr rfl h2]; simp [hJ2]
      have hbi2 : (∑ x ∈ C, ∑ y ∈ C, if y ∈ tC x ∧ x ∉ J ∧ y ∈ J then (1 : ℕ) else 0) = 4 := by
        rw [sum_comm, ← hbi1]
        refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
        simp only [htC_sym x hx y hy]
        by_cases h1 : x ∈ tC y <;> by_cases h2 : x ∈ J <;> by_cases h3 : y ∈ J <;> simp [h1, h2, h3]
      omega

private lemma deg_bounds_H2 (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hPQ : Disjoint P Q) (hP8 : P.card = 8) (hQ8 : Q.card = 8)
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ)
    (hp0 : ∃ i ∈ P, t i = ∅) (hq0 : ∃ i ∈ Q, t i = ∅)
    (hfew : (univ.filter (fun i => (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
      ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card ≤ 7)).card ≤ 9)
    (hedge : ∀ i j, (i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      8 ≤ (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card →
      8 ≤ (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))).card →
      (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card +
      (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))).card ≤ 16) :
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    (∀ u ∈ P, (N u).card ≤ 8) ∧ (∀ v ∈ Q, (N v).card ≤ 8) ∧ (∀ x ∈ X, (N x).card ≤ 9) := by
  intro X A N
  obtain ⟨p0, hp0P, htp0⟩ := hp0
  obtain ⟨q0, hq0Q, htq0⟩ := hq0
  have hNp0 : N p0 = Q := N_of_empty_P hPQ htsub hp0P htp0
  have hNq0 : N q0 = P := N_of_empty_Q hPQ htsub hq0Q htq0
  have hdP : ∀ u ∈ P, (N u).card ≤ 8 := by
    intro u hu
    have huN : u ∈ N q0 := hNq0 ▸ hu
    have hAq0u : A q0 u := (mem_filter.mp huN).2
    have hdq0 : (N q0).card = 8 := by rw [hNq0, hP8]
    by_cases h8 : 8 ≤ (N u).card
    · have h16 := hedge q0 u hAq0u (show 8 ≤ (N q0).card by omega) h8
      change (N q0).card + (N u).card ≤ 16 at h16
      omega
    · omega
  have hdQ : ∀ v ∈ Q, (N v).card ≤ 8 := by
    intro v hv
    have hvN : v ∈ N p0 := hNp0 ▸ hv
    have hAp0v : A p0 v := (mem_filter.mp hvN).2
    have hdp0 : (N p0).card = 8 := by rw [hNp0, hQ8]
    by_cases h8 : 8 ≤ (N v).card
    · have h16 := hedge p0 v hAp0v (show 8 ≤ (N p0).card by omega) h8
      change (N p0).card + (N v).card ≤ 16 at h16
      omega
    · omega
  have hdX : ∀ x ∈ X, (N x).card ≤ 9 := by
    intro x _
    by_contra! h10
    have hsub : N x ⊆ univ.filter (fun i => (N i).card ≤ 7) := by
      intro y hy
      have hAxy : A x y := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! h8
      have h16 := hedge x y hAxy (show 8 ≤ (N x).card by omega) h8
      change (N x).card + (N y).card ≤ 16 at h16
      omega
    have hle := card_le_card hsub
    change (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 at hfew
    omega
  exact ⟨hdP, hdQ, hdX⟩

private lemma ex_le_14_of_sum_ge_34 (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22))
    (hPQ : Disjoint P Q) (hP8 : P.card = 8) (hQ8 : Q.card = 8) (hX6 : (P ∪ Q)ᶜ.card = 6)
    (htsub : ∀ i, t i ⊆ (P ∪ Q)ᶜ) (hirr : ∀ i, i ∉ t i)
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
    (hfew : (univ.filter (fun i => (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
      ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card ≤ 7)).card ≤ 9)
    (hedge : ∀ i j, (i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))) →
      8 ≤ (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card →
      8 ≤ (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))).card →
      (univ.filter fun k => i ∈ t k ∨ k ∈ t i ∨
        ((i ∈ P ∧ k ∈ Q ∨ i ∈ Q ∧ k ∈ P) ∧ Disjoint (t i) (t k))).card +
      (univ.filter fun k => j ∈ t k ∨ k ∈ t j ∨
        ((j ∈ P ∧ k ∈ Q ∨ j ∈ Q ∧ k ∈ P) ∧ Disjoint (t j) (t k))).card ≤ 16)
    (h34 : 34 ≤ (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card)) :
    (∑ x ∈ (P ∪ Q)ᶜ, (t x).card) ≤ 14 := by
  let X := (P ∪ Q)ᶜ
  let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
    ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
  let N (i : Fin 22) := univ.filter (A i)
  let EX := ∑ x ∈ X, (t x).card
  obtain ⟨_, _, hdX⟩ := deg_bounds_H2 P Q t hPQ hP8 hQ8 htsub hp0 hq0 hfew hedge
  have hEX_eq : EX = ∑ x ∈ X, ∑ y ∈ X, if y ∈ t x then (1 : ℕ) else 0 := by
    refine sum_congr rfl fun x _ => ?_
    rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htsub x)]
  have hEX_even : ∃ k, EX = 2 * k := by
    refine ⟨∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ x < y then (1 : ℕ) else 0, ?_⟩
    have hsplit : EX =
        (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ x < y then (1 : ℕ) else 0) +
        (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ y < x then (1 : ℕ) else 0) := by
      rw [hEX_eq, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ t x
      · have hne : x ≠ y := fun h => hirr x (h ▸ hy)
        rcases lt_trichotomy x y with hlt | rfl | hgt
        · simp [hy, hlt, not_lt.mpr hlt.le]
        · exact (hne rfl).elim
        · simp [hy, hgt, not_lt.mpr hgt.le]
      · simp [hy]
    have hsw : (∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ y < x then (1 : ℕ) else 0) =
        ∑ x ∈ X, ∑ y ∈ X, if y ∈ t x ∧ x < y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => sum_congr rfl fun x hx => ?_
      have hs := hsym x hx y hy
      by_cases h1 : x ∈ t y <;> by_cases h2 : y < x <;> simp_all
    omega
  by_contra! h15
  change 14 < EX at h15
  obtain ⟨k, hk⟩ := hEX_even
  have h16 : 16 ≤ EX := by omega
  obtain ⟨_, _, hsumX⟩ := sum_deg_P_Q_X P Q t hPQ htsub hsym
  have hsumX50 : 50 ≤ ∑ x ∈ X, (N x).card := by
    change ∑ x ∈ X, (N x).card = (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) + EX at hsumX
    omega
  let C9 := X.filter (fun x => (N x).card = 9)
  let B7 := X.filter (fun x => (N x).card = 7)
  have hsum_bal : (∑ x ∈ X, (N x).card) + B7.card = 48 + C9.card := by
    have h1 : B7.card = ∑ x ∈ X, if (N x).card = 7 then (1 : ℕ) else 0 := by
      simp only [B7, card_filter]
    have h2 : C9.card = ∑ x ∈ X, if (N x).card = 9 then (1 : ℕ) else 0 := by
      simp only [C9, card_filter]
    rw [h1, h2, ← sum_add_distrib]
    have h48 : 48 = ∑ _x ∈ X, (8 : ℕ) := by
      rw [sum_const, smul_eq_mul, show X.card = 6 from hX6]
    rw [h48, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hlo : 7 ≤ (N x).card := hdeg x
    have hhi : (N x).card ≤ 9 := hdX x hx
    split_ifs <;> omega
  have hC9_B7_diff : 2 + B7.card ≤ C9.card := by omega
  have hdisj_CB : Disjoint C9 B7 := by
    refine disjoint_left.mpr fun x hx9 hx7 => ?_
    have h9 := (mem_filter.mp hx9).2
    have h7 := (mem_filter.mp hx7).2
    omega
  have hCB_sub : C9 ∪ B7 ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have hCB_sum : C9.card + B7.card ≤ 6 := by
    rw [← card_union_of_disjoint hdisj_CB]
    exact (card_le_card hCB_sub).trans (le_of_eq hX6)
  let S7 := univ.filter (fun i => (N i).card ≤ 7)
  have hS7_le : S7.card ≤ 9 := hfew
  have hNx_S7 : ∀ x ∈ C9, N x = S7 := by
    intro x hx9
    have hx_deg : (N x).card = 9 := (mem_filter.mp hx9).2
    have hsub : N x ⊆ S7 := by
      intro y hy
      have hAxy : A x y := (mem_filter.mp hy).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra! h8
      have h16e := hedge x y hAxy (show 8 ≤ (N x).card by omega) h8
      change (N x).card + (N y).card ≤ 16 at h16e
      omega
    exact eq_of_subset_of_card_le hsub (by omega)
  have htx_B7 : ∀ x ∈ C9, t x ⊆ B7 := by
    intro x hx9 y hy
    have hxX : x ∈ X := (mem_filter.mp hx9).1
    have hyX : y ∈ X := htsub x hy
    have hyNx : y ∈ N x := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hxX hyX).mpr hy⟩
    have hyS7 : y ∈ S7 := hNx_S7 x hx9 ▸ hyNx
    have hle7 : (N y).card ≤ 7 := (mem_filter.mp hyS7).2
    have hge7 : 7 ≤ (N y).card := hdeg y
    exact mem_filter.mpr ⟨hyX, by omega⟩
  let R := X \ C9
  have hR_card : R.card = 6 - C9.card := by
    rw [card_sdiff_of_subset (filter_subset _ _)]; exact congrArg (· - C9.card) hX6
  have hdisj_CR : Disjoint C9 R := disjoint_sdiff
  have hunion_CR : C9 ∪ R = X := union_sdiff_of_subset (filter_subset _ _)
  have hB7_sub_R : B7 ⊆ R := by
    intro y hy
    exact mem_sdiff.mpr ⟨(mem_filter.mp hy).1, disjoint_right.mp hdisj_CB hy⟩
  have hEX_split : EX = 2 * (∑ x ∈ C9, (t x).card) + ∑ y ∈ R, (t y ∩ R).card := by
    rw [hEX_eq, ← hunion_CR, sum_union hdisj_CR]
    have hpart1 : (∑ x ∈ C9, ∑ y ∈ C9 ∪ R, if y ∈ t x then (1 : ℕ) else 0) =
        ∑ x ∈ C9, (t x).card := by
      refine sum_congr rfl fun x hx => ?_
      rw [hunion_CR, ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (htsub x)]
    have hpart2 : (∑ x ∈ R, ∑ y ∈ C9 ∪ R, if y ∈ t x then (1 : ℕ) else 0) =
        (∑ x ∈ R, ∑ y ∈ C9, if y ∈ t x then (1 : ℕ) else 0) +
        (∑ y ∈ R, (t y ∩ R).card) := by
      have h1 : ∀ x ∈ R, (∑ y ∈ C9 ∪ R, if y ∈ t x then (1 : ℕ) else 0) =
          (∑ y ∈ C9, if y ∈ t x then (1 : ℕ) else 0) + (t x ∩ R).card := by
        intro x _
        rw [sum_union hdisj_CR]
        congr 1
        rw [← card_filter, filter_mem_eq_inter, inter_comm]
      rw [sum_congr rfl h1, sum_add_distrib]
    have hRC : (∑ x ∈ R, ∑ y ∈ C9, if y ∈ t x then (1 : ℕ) else 0) =
        ∑ x ∈ C9, (t x).card := by
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have hyX : y ∈ X := (mem_filter.mp hy).1
      have h1 : (∑ x ∈ R, if y ∈ t x then (1 : ℕ) else 0) =
          ∑ x ∈ R, if x ∈ t y then (1 : ℕ) else 0 := by
        refine sum_congr rfl fun x hx => ?_
        have hxX : x ∈ X := (mem_sdiff.mp hx).1
        simp only [hsym x hxX y hyX]
      rw [h1, ← card_filter, filter_mem_eq_inter,
        inter_eq_right.mpr ((htx_B7 y hy).trans hB7_sub_R)]
    rw [hpart1, hpart2, hRC]
    omega
  have hRR_le : (∑ y ∈ R, (t y ∩ R).card) ≤ R.card * (R.card - 1) := by
    calc ∑ y ∈ R, (t y ∩ R).card
        ≤ ∑ _y ∈ R, (R.card - 1) := by
          refine sum_le_sum fun y hy => ?_
          have hsub : t y ∩ R ⊆ R.erase y := by
            intro z hz
            have hzt : z ∈ t y := (mem_inter.mp hz).1
            have hzR : z ∈ R := (mem_inter.mp hz).2
            exact mem_erase.mpr ⟨fun h => hirr y (h ▸ hzt), hzR⟩
          calc (t y ∩ R).card ≤ (R.erase y).card := card_le_card hsub
            _ = R.card - 1 := card_erase_of_mem hy
      _ = R.card * (R.card - 1) := by simp
  have hCR_le : (∑ x ∈ C9, (t x).card) ≤ C9.card * B7.card := by
    calc ∑ x ∈ C9, (t x).card
        ≤ ∑ _x ∈ C9, B7.card := sum_le_sum fun x hx => card_le_card (htx_B7 x hx)
      _ = C9.card * B7.card := by simp
  have hB7_eq2 : B7.card = 2 ∧ C9.card = 4 := by
    have hle : EX ≤ 2 * (C9.card * B7.card) + R.card * (R.card - 1) := by omega
    have hB7_le2 : B7.card ≤ 2 := by omega
    interval_cases hB : B7.card
    · have hRle4 : R.card ≤ 4 := by omega
      have : R.card * (R.card - 1) ≤ 12 := by interval_cases R.card <;> omega
      omega
    · have hC35 : C9.card = 3 ∨ C9.card = 4 ∨ C9.card = 5 := by omega
      rcases hC35 with hC | hC | hC <;> (rw [hC] at hR_card hle; rw [hR_card] at hle; omega)
    · exact ⟨rfl, by omega⟩
  have hR_eq_B7 : R = B7 := (eq_of_subset_of_card_le hB7_sub_R (by omega)).symm
  by_cases hB7_edge : ∃ b1 ∈ B7, ∃ b2 ∈ B7, b2 ∈ t b1
  · obtain ⟨b1, hb1, b2, hb2, hb12⟩ := hB7_edge
    have hb1X : b1 ∈ X := (mem_filter.mp hb1).1
    have hb2X : b2 ∈ X := (mem_filter.mp hb2).1
    have hne12 : b1 ≠ b2 := fun h => hirr b1 (h ▸ hb12)
    have hB7_eq : B7 = {b1, b2} := by
      have hsub : ({b1, b2} : Finset (Fin 22)) ⊆ B7 := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne12, hB7_eq2.1])).symm
    have htx_le1 : ∀ x ∈ C9, (t x).card ≤ 1 := by
      intro x hx9
      by_contra! h2
      have hxX : x ∈ X := (mem_filter.mp hx9).1
      have hteq : t x = {b1, b2} := by
        have hsub : t x ⊆ {b1, b2} := hB7_eq ▸ htx_B7 x hx9
        exact eq_of_subset_of_card_le hsub (by rw [card_pair hne12]; omega)
      have hb1x : b1 ∈ t x := hteq ▸ mem_insert_self b1 {b2}
      have hb2x : b2 ∈ t x := hteq ▸ mem_insert_of_mem (mem_singleton_self b2)
      have hAb12 : A b1 b2 := (adj_of_X_X hsym hb1X hb2X).mpr hb12
      have hxNb1 : x ∈ N b1 := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hb1X hxX).mpr ((hsym x hxX b1 hb1X).mp hb1x)⟩
      have hxNb2 : x ∈ N b2 := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hb2X hxX).mpr ((hsym x hxX b2 hb2X).mp hb2x)⟩
      exact disjoint_left.mp (htri b1 b2 hAb12) hxNb1 hxNb2
    have hCR_le4 : (∑ x ∈ C9, (t x).card) ≤ 4 := by
      calc ∑ x ∈ C9, (t x).card ≤ ∑ _x ∈ C9, 1 := sum_le_sum htx_le1
        _ = 4 := by simp [hB7_eq2.2]
    have hRR_le2 : (∑ y ∈ R, (t y ∩ R).card) ≤ 2 := by
      have : R.card = 2 := by omega
      rw [this] at hRR_le; omega
    omega
  · push Not at hB7_edge
    have hRR_zero : (∑ y ∈ R, (t y ∩ R).card) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      rw [hR_eq_B7] at hy ⊢
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z hz
      exact hB7_edge y hy z (mem_inter.mp hz).2 (mem_inter.mp hz).1
    have hCR_ge8 : 8 ≤ ∑ x ∈ C9, (t x).card := by omega
    have htx_eq_B7 : ∀ x ∈ C9, t x = B7 := by
      intro x hx9
      by_contra hne
      have hlt : (t x).card < B7.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨htx_B7 x hx9, hne⟩)
      have hsum_lt : (∑ y ∈ C9, (t y).card) < 8 := by
        calc ∑ y ∈ C9, (t y).card
            = (t x).card + ∑ y ∈ C9.erase x, (t y).card := (add_sum_erase C9 _ hx9).symm
          _ ≤ (t x).card + ∑ _y ∈ C9.erase x, 2 := by
              gcongr with y hy
              exact (card_le_card (htx_B7 y (mem_of_mem_erase hy))).trans (by omega)
          _ < 2 + 3 * 2 := by
              simp only [sum_const, card_erase_of_mem hx9, hB7_eq2.2, smul_eq_mul]; omega
          _ = 8 := rfl
      omega
    obtain ⟨x0, hx0⟩ : C9.Nonempty := card_pos.mp (by omega)
    have hx0X : x0 ∈ X := (mem_filter.mp hx0).1
    have hS7_card : S7.card = 9 := by
      have := hNx_S7 x0 hx0
      have h9 := (mem_filter.mp hx0).2
      rw [← this, h9]
    obtain ⟨p0, hp0P, htp0⟩ := hp0
    obtain ⟨q0, hq0Q, htq0⟩ := hq0
    have hNp0 : N p0 = Q := N_of_empty_P hPQ htsub hp0P htp0
    have hNq0 : N q0 = P := N_of_empty_Q hPQ htsub hq0Q htq0
    have hx0' := (mem_X_iff P Q x0).mp hx0X
    have hx0q0_na : ¬ A x0 q0 := by
      dsimp only [A]; rw [adj_symm P Q t x0 q0, adj_of_Q_X htsub hq0Q hx0X, htq0]; simp
    have hx0p0_na : ¬ A x0 p0 := by
      dsimp only [A]; rw [adj_symm P Q t x0 p0, adj_of_P_X htsub hp0P hx0X, htp0]; simp
    obtain ⟨u, huNx0, huNq0⟩ := Finset.not_disjoint_iff.mp
      (hsat x0 q0 (fun h => hx0'.2 (h ▸ hq0Q)) hx0q0_na)
    have huP : u ∈ P := hNq0 ▸ huNq0
    have huS7 : u ∈ S7 := hNx_S7 x0 hx0 ▸ huNx0
    obtain ⟨v, hvNx0, hvNp0⟩ := Finset.not_disjoint_iff.mp
      (hsat x0 p0 (fun h => hx0'.1 (h ▸ hp0P)) hx0p0_na)
    have hvQ : v ∈ Q := hNp0 ▸ hvNp0
    have hvS7 : v ∈ S7 := hNx_S7 x0 hx0 ▸ hvNx0
    have htu_eq : t u = C9 := by
      ext x
      constructor
      · intro hx
        have hxX : x ∈ X := htsub u hx
        by_contra hx_notC9
        have hxB7 : x ∈ B7 := hR_eq_B7 ▸ mem_sdiff.mpr ⟨hxX, hx_notC9⟩
        have hxx0 : x ∈ t x0 := (htx_eq_B7 x0 hx0).symm ▸ hxB7
        have hAu_x0 : A u x0 := (adj_symm P Q t u x0).mpr (mem_filter.mp huNx0).2
        have hxNu : x ∈ N u := mem_filter.mpr ⟨mem_univ _, (adj_of_P_X htsub huP hxX).mpr hx⟩
        have hxNx0 : x ∈ N x0 := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hx0X hxX).mpr hxx0⟩
        exact disjoint_left.mp (htri u x0 hAu_x0) hxNu hxNx0
      · intro hx9
        have hxX : x ∈ X := (mem_filter.mp hx9).1
        have huNx : u ∈ N x := hNx_S7 x hx9 ▸ huS7
        exact (adj_of_P_X htsub huP hxX).mp ((adj_symm P Q t x u).mp (mem_filter.mp huNx).2)
    have htv_eq : t v = C9 := by
      ext x
      constructor
      · intro hx
        have hxX : x ∈ X := htsub v hx
        by_contra hx_notC9
        have hxB7 : x ∈ B7 := hR_eq_B7 ▸ mem_sdiff.mpr ⟨hxX, hx_notC9⟩
        have hxx0 : x ∈ t x0 := (htx_eq_B7 x0 hx0).symm ▸ hxB7
        have hAv_x0 : A v x0 := (adj_symm P Q t v x0).mpr (mem_filter.mp hvNx0).2
        have hxNv : x ∈ N v := mem_filter.mpr ⟨mem_univ _, (adj_of_Q_X htsub hvQ hxX).mpr hx⟩
        have hxNx0 : x ∈ N x0 := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hx0X hxX).mpr hxx0⟩
        exact disjoint_left.mp (htri v x0 hAv_x0) hxNv hxNx0
      · intro hx9
        have hxX : x ∈ X := (mem_filter.mp hx9).1
        have hvNx : v ∈ N x := hNx_S7 x hx9 ▸ hvS7
        exact (adj_of_Q_X htsub hvQ hxX).mp ((adj_symm P Q t x v).mp (mem_filter.mp hvNx).2)
    have hQS7_ge5 : 5 ≤ (S7 ∩ Q).card := by
      have hsub1 : Q \ (S7 ∩ Q) ⊆ N u := by
        intro w hw
        have hwQ : w ∈ Q := (mem_sdiff.mp hw).1
        have hw_notS7 : w ∉ S7 := fun h => (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨h, hwQ⟩)
        have hdisj : Disjoint (t u) (t w) := by
          refine disjoint_left.mpr fun x hxu hxw => ?_
          have hx9 : x ∈ C9 := htu_eq ▸ hxu
          have hxX : x ∈ X := (mem_filter.mp hx9).1
          have hwNx : w ∈ N x := mem_filter.mpr ⟨mem_univ _,
            (adj_symm P Q t x w).mpr ((adj_of_Q_X htsub hwQ hxX).mpr hxw)⟩
          exact hw_notS7 (hNx_S7 x hx9 ▸ hwNx)
        exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inl ⟨huP, hwQ⟩, hdisj⟩)⟩
      have hsub2 : C9 ⊆ N u := by
        intro x hx9
        have hxX : x ∈ X := (mem_filter.mp hx9).1
        exact mem_filter.mpr ⟨mem_univ _, (adj_of_P_X htsub huP hxX).mpr (htu_eq.symm ▸ hx9)⟩
      have hdisj_QC : Disjoint (Q \ (S7 ∩ Q)) C9 := by
        refine disjoint_left.mpr fun z hz1 hz2 => ?_
        exact ((mem_X_iff P Q z).mp (mem_filter.mp hz2).1).2 (mem_sdiff.mp hz1).1
      have hle := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdisj_QC, card_sdiff_of_subset inter_subset_right, hQ8, hB7_eq2.2] at hle
      have hdu7 : (N u).card ≤ 7 := (mem_filter.mp huS7).2
      have hleQ : (S7 ∩ Q).card ≤ 8 := hQ8 ▸ card_le_card inter_subset_right
      omega
    have hPS7_ge5 : 5 ≤ (S7 ∩ P).card := by
      have hsub1 : P \ (S7 ∩ P) ⊆ N v := by
        intro w hw
        have hwP : w ∈ P := (mem_sdiff.mp hw).1
        have hw_notS7 : w ∉ S7 := fun h => (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨h, hwP⟩)
        have hdisj : Disjoint (t v) (t w) := by
          refine disjoint_left.mpr fun x hxv hxw => ?_
          have hx9 : x ∈ C9 := htv_eq ▸ hxv
          have hxX : x ∈ X := (mem_filter.mp hx9).1
          have hwNx : w ∈ N x := mem_filter.mpr ⟨mem_univ _,
            (adj_symm P Q t x w).mpr ((adj_of_P_X htsub hwP hxX).mpr hxw)⟩
          exact hw_notS7 (hNx_S7 x hx9 ▸ hwNx)
        exact mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨Or.inr ⟨hvQ, hwP⟩, hdisj⟩)⟩
      have hsub2 : C9 ⊆ N v := by
        intro x hx9
        have hxX : x ∈ X := (mem_filter.mp hx9).1
        exact mem_filter.mpr ⟨mem_univ _, (adj_of_Q_X htsub hvQ hxX).mpr (htv_eq.symm ▸ hx9)⟩
      have hdisj_PC : Disjoint (P \ (S7 ∩ P)) C9 := by
        refine disjoint_left.mpr fun z hz1 hz2 => ?_
        exact ((mem_X_iff P Q z).mp (mem_filter.mp hz2).1).1 (mem_sdiff.mp hz1).1
      have hle := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdisj_PC, card_sdiff_of_subset inter_subset_right, hP8, hB7_eq2.2] at hle
      have hdv7 : (N v).card ≤ 7 := (mem_filter.mp hvS7).2
      have hleP : (S7 ∩ P).card ≤ 8 := hP8 ▸ card_le_card inter_subset_right
      omega
    have hS7_part := partition_sum P Q hPQ (fun i => if i ∈ S7 then (1 : ℕ) else 0)
    simp only [← card_filter, filter_mem_eq_inter, univ_inter] at hS7_part
    rw [inter_comm P S7, inter_comm Q S7] at hS7_part
    omega

def H1 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)) (w : Fin 22),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → P.card = 8 → Q.card = 8 → X.card = 6 → w ∈ X →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ u ∈ P, (N u).card ≤ 8) → (∀ v ∈ Q, (N v).card ≤ 8) → (∀ x ∈ X, (N x).card ≤ 9) →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ i j, A i j → 8 ≤ (N i).card → 8 ≤ (N j).card → (N i).card + (N j).card ≤ 16) →
    (∀ S ⊆ X.erase w, (∀ x ∈ S, ∀ y ∈ S, y ∉ t x) → S.card ≤ 2) →
    32 ≤ (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H2 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → P.card = 8 → Q.card = 8 → X.card = 6 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ x ∈ X, t x = ∅) →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ u ∈ P, (N u).card ≤ 8) → (∀ v ∈ Q, (N v).card ≤ 8) → (∀ x ∈ X, (N x).card ≤ 9) →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ i j, A i j → 8 ≤ (N i).card → 8 ≤ (N j).card → (N i).card + (N j).card ≤ 16) →
    17 ≤ (∑ u ∈ P, (t u).card) → 17 ≤ (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

def H3 : Prop :=
  ∀ (P Q : Finset (Fin 22)) (t : Fin 22 → Finset (Fin 22)) (f : Fin 22 → Bool),
    let X := (P ∪ Q)ᶜ
    let A (i j : Fin 22) := i ∈ t j ∨ j ∈ t i ∨
      ((i ∈ P ∧ j ∈ Q ∨ i ∈ Q ∧ j ∈ P) ∧ Disjoint (t i) (t j))
    let N (i : Fin 22) := univ.filter (A i)
    Disjoint P Q → P.card = 8 → Q.card = 8 → X.card = 6 →
    (∀ i, t i ⊆ X) → (∀ i, i ∉ t i) →
    (∃ i ∈ P, t i = ∅) → (∃ i ∈ Q, t i = ∅) →
    (∀ i ∈ X, ∀ j ∈ X, j ∈ t i ↔ i ∈ t j) →
    (∃ x ∈ X, (t x).Nonempty) →
    (∑ x ∈ X, (t x).card) ≤ 14 →
    (∀ i j, A i j → Disjoint (N i) (N j)) →
    (∀ i j, i ≠ j → ¬ A i j → ¬ Disjoint (N i) (N j)) →
    (∀ i, 7 ≤ (N i).card) → (univ.filter (fun i => (N i).card ≤ 7)).card ≤ 9 →
    (∀ u ∈ P, (N u).card ≤ 8) → (∀ v ∈ Q, (N v).card ≤ 8) → (∀ x ∈ X, (N x).card ≤ 9) →
    (∀ i, 2 * ((∑ j ∈ N i, (N j).card) + 17) ≤ ∑ j, (N j).card) →
    (∀ i j, A i j → 8 ≤ (N i).card → 8 ≤ (N j).card → (N i).card + (N j).card ≤ 16) →
    (∀ x ∈ X, ∀ y ∈ X, y ∈ t x → f x ≠ f y) →
    34 ≤ (∑ u ∈ P, (t u).card) + (∑ v ∈ Q, (t v).card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if A i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 P Q t X A N hPQ hP8 hQ8 hX6 htsub hirr hp0 hq0 hsym htri hsat hdeg hfew hnbhd hedge
  let EP := ∑ u ∈ P, (t u).card
  let EQ := ∑ v ∈ Q, (t v).card
  let EX := ∑ x ∈ X, (t x).card
  obtain ⟨hdP, hdQ, hdX⟩ := deg_bounds_H2 P Q t hPQ hP8 hQ8 htsub hp0 hq0 hfew hedge
  obtain ⟨hsumP, hsumQ, hsumX⟩ := sum_deg_P_Q_X P Q t hPQ htsub hsym
  have hsumAll : (∑ u ∈ P, (N u).card) + (∑ v ∈ Q, (N v).card) + (∑ x ∈ X, (N x).card) =
      ∑ i : Fin 22, (N i).card := partition_sum P Q hPQ (fun i => (N i).card)
  obtain ⟨p0, hp0P, htp0⟩ := hp0
  obtain ⟨q0, hq0Q, htq0⟩ := hq0
  have hNp0 : N p0 = Q := N_of_empty_P hPQ htsub hp0P htp0
  have hNq0 : N q0 = P := N_of_empty_Q hPQ htsub hq0Q htq0
  have hb_p0 := hnbhd p0
  have hb_q0 := hnbhd q0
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
  have htri_X : ∀ x ∈ X, ∀ y ∈ X, y ∈ t x → Disjoint (t x) (t y) := by
    intro x hx y hy hyx
    have hd : Disjoint (N x) (N y) := htri x y ((adj_of_X_X hsym hx hy).mpr hyx)
    refine disjoint_left.mpr fun z hzx hzy => ?_
    have hzX : z ∈ X := htsub x hzx
    have hzNx : z ∈ N x := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hx hzX).mpr hzx⟩
    have hzNy : z ∈ N y := mem_filter.mpr ⟨mem_univ _, (adj_of_X_X hsym hy hzX).mpr hzy⟩
    exact disjoint_left.mp hd hzNx hzNy
  rcases tf_6_bipartite_or_c5 X t hX6 (fun x _ => htsub x) (fun x _ => hirr x) hsym htri_X
    with ⟨f, hf_prop⟩ | ⟨w, hwX, hind_w, f, hf_le2⟩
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
      by_cases hEX0 : ∀ x ∈ X, t x = ∅
      · have hEX_zero : EX = 0 := sum_eq_zero fun x hx => by simp [hEX0 x hx]
        have hEP17 : 17 ≤ EP := by omega
        have hEQ17 : 17 ≤ EQ := by omega
        exact h2 P Q t hPQ hP8 hQ8 hX6 htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
          hEX0 htri hsat hdeg hfew hdP hdQ hdX hnbhd hedge hEP17 hEQ17
      · have hEX_le14 : EX ≤ 14 := ex_le_14_of_sum_ge_34 P Q t hPQ hP8 hQ8 hX6 htsub hirr
          ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩ hsym htri hsat hdeg hfew hedge h34
        push Not at hEX0
        obtain ⟨x, hxX, htx_ne⟩ := hEX0
        exact h3 P Q t f hPQ hP8 hQ8 hX6 htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
          hsym ⟨x, hxX, htx_ne⟩ hEX_le14 htri hsat hdeg hfew hdP hdQ hdX hnbhd hedge hf_prop h34
  · by_cases h31 : EP + EQ ≤ 31
    · have hflip := flip_sum_cut P Q t hPQ htsub hsym f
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
    · have h32 : 32 ≤ EP + EQ := by omega
      exact h1 P Q t w hPQ hP8 hQ8 hX6 hwX htsub hirr ⟨p0, hp0P, htp0⟩ ⟨q0, hq0Q, htq0⟩
        hsym htri hsat hdeg hfew hdP hdQ hdX hnbhd hedge hind_w h32

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H2_R1
