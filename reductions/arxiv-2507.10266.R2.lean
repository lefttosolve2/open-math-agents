import OMAStatements.S_arxiv_2507_10266
import Mathlib

/-!
Reduction of the directed Borodin–Kostochka conjectures (`arxiv-2507.10266`) by unconditionally
discharging all digraphs of order `n ≤ Δ` (via biclique-free non-arc color identification),
then splitting Conjecture 7 (degree-product bound, `H1`) from Conjecture 11 (out-degree bound,
`H2`), each equipped with `Δ + 1 ≤ n`.

We prove unconditionally for any loopless digraph `D` on `Fin n` with `9 ≤ Δ` and no `Δ`-biclique:
1. If `n ≤ Δ - 1`, assigning distinct colors `i ↦ i` is trivially a `(Δ - 1)`-dicoloring.
2. If `n = Δ`, since `D` has no `Δ`-biclique there exist distinct `a ≠ b` with `¬ D a b`;
   identifying the colors of `a` and `b` and assigning distinct colors to the remaining `Δ - 2`
   vertices yields a `(Δ - 1)`-dicoloring (any monochromatic directed cycle of length `≥ 2`
   would have to be the `2`-cycle `(a, b)`, impossible since `¬ D a b`).
-/

namespace OMA.R_arxiv_2507_10266_R2

open OMA.S_arxiv_2507_10266
open scoped Classical

private lemma dicolorable_of_le_delta {n Δ : ℕ} (D : Digraph n) (hΔ : 9 ≤ Δ)
    (hnb : ∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) (hn : n ≤ Δ) :
    DiColorable D (Δ - 1) := by
  by_cases hlt : n ≤ Δ - 1
  · refine ⟨fun v => ⟨v.val, by omega⟩, ?_⟩
    intro m hm e _
    have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    intro hEq
    exact h01 (e.injective (Fin.ext (congrArg (Fin.val : Fin (Δ - 1) → ℕ) hEq)))
  · have hneq : n = Δ := by omega
    subst hneq
    have hex_nonarc : ∃ a b : Fin n, a ≠ b ∧ ¬ D a b := by
      by_contra hall
      push Not at hall
      exact hnb (Function.Embedding.refl (Fin n)) (fun i j hij => hall i j hij)
    obtain ⟨a, b, hab, hnab⟩ := hex_nonarc
    let S : Finset (Fin n) := Finset.univ.erase b
    have hScard : S.card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have hcardS : Fintype.card S = n - 1 := by rw [Fintype.card_coe, hScard]
    let eS : S ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcardS
    have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
    let f : Fin n → Fin (n - 1) := fun x =>
      if hx : x ∈ S then eS ⟨x, hx⟩ else eS ⟨a, haS⟩
    refine ⟨f, ?_⟩
    intro m hm e hcyc
    by_contra hall_eq
    push Not at hall_eq
    have hpair_only : ∀ i j : Fin m, i ≠ j →
        (e i = a ∧ e j = b) ∨ (e i = b ∧ e j = a) := by
      intro i j hij
      have hfeq : f (e i) = f (e j) := hall_eq i j
      have hne_e : e i ≠ e j := e.injective.ne hij
      by_cases hi : e i ∈ S <;> by_cases hj : e j ∈ S
      · simp only [f, dif_pos hi, dif_pos hj] at hfeq
        exact absurd (congrArg Subtype.val (eS.injective hfeq)) hne_e
      · have hjb : e j = b := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        simp only [f, dif_pos hi, dif_neg hj] at hfeq
        have hia : e i = a := congrArg Subtype.val (eS.injective hfeq)
        exact Or.inl ⟨hia, hjb⟩
      · have hib : e i = b := by
          by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        simp only [f, dif_neg hi, dif_pos hj] at hfeq
        have hja : e j = a := congrArg Subtype.val (eS.injective hfeq.symm)
        exact Or.inr ⟨hib, hja⟩
      · have hib : e i = b := by
          by_contra hne; exact hi (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        have hjb : e j = b := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact absurd (hib.trans hjb.symm) hne_e
    have hm2 : m = 2 := by
      by_contra hne2
      have hm3 : 3 ≤ m := by omega
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let i2 : Fin m := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      rcases hpair_only i0 i1 h01 with ⟨h0a, h1b⟩ | ⟨h0b, h1a⟩
      · rcases hpair_only i0 i2 h02 with ⟨_, h2b⟩ | ⟨h0b, _⟩
        · exact e.injective.ne h12 (h1b.trans h2b.symm)
        · exact hab (h0a.symm.trans h0b)
      · rcases hpair_only i0 i2 h02 with ⟨h0a, _⟩ | ⟨_, h2a⟩
        · exact hab (h0a.symm.trans h0b)
        · exact e.injective.ne h12 (h1a.trans h2a.symm)
    subst hm2
    let i0 : Fin 2 := ⟨0, by omega⟩
    let i1 : Fin 2 := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this
    have hnext0 : next i0 = i1 := by
      apply Fin.ext; simp [next, i0, i1]
    have hnext1 : next i1 = i0 := by
      apply Fin.ext; simp [next, i0, i1]
    have hd0 : D (e i0) (e i1) := hnext0 ▸ hcyc i0
    have hd1 : D (e i1) (e i0) := hnext1 ▸ hcyc i1
    rcases hpair_only i0 i1 h01 with ⟨h0a, h1b⟩ | ⟨h0b, h1a⟩
    · rw [h0a, h1b] at hd0; exact hnab hd0
    · rw [h0b, h1a] at hd1; exact hnab hd1

/-- Conjecture 7 (degree-product bound) restricted to digraphs of order `n ≥ Δ + 1`. -/
def H1 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ v, inDegree D v * outDegree D v ≤ Δ ^ 2) →
    DiColorable D (Δ - 1)

/-- Conjecture 11 (out-degree bound) restricted to digraphs of order `n ≥ Δ + 1`. -/
def H2 : Prop :=
  ∀ (n Δ : ℕ) (D : Digraph n), (∀ v, ¬ D v v) → 9 ≤ Δ → Δ + 1 ≤ n →
    (∀ e : Fin Δ ↪ Fin n, ¬ IsBiclique D e) →
    ¬ ContainsObstruction D Δ →
    (∀ v, outDegree D v ≤ Δ) → (∃ v, outDegree D v = Δ) →
    DiColorable D (Δ - 1)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_10266.main := by
  intro h1 h2 n Δ D hloop hΔ hnb hobs
  by_cases hn : n ≤ Δ
  · have hcol := dicolorable_of_le_delta D hΔ hnb hn
    exact ⟨fun _ => hcol, fun _ _ => hcol⟩
  · have hn1 : Δ + 1 ≤ n := by omega
    exact ⟨h1 n Δ D hloop hΔ hn1 hnb hobs, h2 n Δ D hloop hΔ hn1 hnb hobs⟩

end OMA.R_arxiv_2507_10266_R2
