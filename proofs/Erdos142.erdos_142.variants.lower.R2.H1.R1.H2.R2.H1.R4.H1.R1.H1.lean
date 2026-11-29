import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1.R1.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4.H1.R1
-- Credit: @cristian-frunze
--
-- Statement: for S in [1, n], the number of ordered pairs (u, v) of S whose midpoint is in S equals
-- card S + 2 * (number of pairs (x, d), x in S, 1 <= d <= n, with x + d and x + 2d in S).
--
-- Proof. Split the midpoint pairs by the order of u and v (count_split): the diagonal u = v has card S pairs
-- (the midpoint is u itself), and swapping the entries matches the pairs with u > v to those with u < v. The pairs
-- with u < v correspond to the counted progressions by (x, d) -> (x, x + 2d), with inverse
-- (u, v) -> (u, (v - u) / 2) (count_pairs): u + v = 2w with u < v gives v - u = 2 (w - u), 1 <= w - u <= n.

namespace E142Link
open Finset

/-- Ordered pairs of `V` whose midpoint lies in `V` (the diagonal included). -/
abbrev tri (V : Finset ℕ) : Finset (ℕ × ℕ) :=
  (V ×ˢ V).filter (fun p => ∃ r ∈ V, p.1 + p.2 = 2 * r)

/-- The diagonal of `tri V` has `V.card` elements and the two off-diagonal halves have equal size. -/
theorem count_split (V : Finset ℕ) :
    (tri V).card = V.card + 2 * ((tri V).filter (fun p => p.1 < p.2)).card := by
  classical
  have h1 := card_filter_add_card_filter_not (s := tri V) (fun p => p.1 < p.2)
  have h2 := card_filter_add_card_filter_not
    (s := (tri V).filter (fun p => ¬ p.1 < p.2)) (fun p => p.1 = p.2)
  have hd : (((tri V).filter (fun p => ¬ p.1 < p.2)).filter (fun p => p.1 = p.2)).card
      = V.card := by
    symm
    apply card_nbij' (fun v => (v, v)) (fun p => p.1)
    · intro v hv
      simp only [mem_coe, tri, mem_filter, mem_product] at hv ⊢
      exact ⟨⟨⟨⟨hv, hv⟩, v, hv, by omega⟩, by omega⟩, trivial⟩
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product] at hp ⊢
      exact hp.1.1.1.1
    · intro v _
      rfl
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product] at hp
      exact Prod.ext rfl hp.2
  have hg : (((tri V).filter (fun p => ¬ p.1 < p.2)).filter (fun p => ¬ p.1 = p.2)).card
      = ((tri V).filter (fun p => p.1 < p.2)).card := by
    apply card_nbij' Prod.swap Prod.swap
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩, hne⟩ := hp
      exact ⟨⟨⟨hb, ha⟩, r, hr, by omega⟩, by omega⟩
    · intro p hp
      simp only [mem_coe, tri, mem_filter, mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      obtain ⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩ := hp
      exact ⟨⟨⟨⟨hb, ha⟩, r, hr, by omega⟩, by omega⟩, by omega⟩
    · intro p _
      exact Prod.swap_swap p
    · intro p _
      exact Prod.swap_swap p
  omega

/-- Pairs `(x, d)` with `x`, `x + d`, `x + 2 * d` in `V` and `1 ≤ d` correspond to the midpoint pairs
`(x, x + 2 * d)` with first entry below the second. -/
theorem count_pairs (n : ℕ) (V : Finset ℕ) (hV : V ⊆ Icc 1 n) (G : Finset (ℕ × ℕ))
    (hG : ∀ x d : ℕ, (x, d) ∈ G ↔ (x ∈ V ∧ d ∈ Icc 1 n) ∧ x + d ∈ V ∧ x + 2 * d ∈ V) :
    G.card = ((tri V).filter (fun p => p.1 < p.2)).card := by
  classical
  apply card_nbij' (fun p => (p.1, p.1 + 2 * p.2)) (fun p => (p.1, (p.2 - p.1) / 2))
  · rintro ⟨x, d⟩ hp
    obtain ⟨⟨h0, hd⟩, h1, h2⟩ := (hG x d).mp (mem_coe.mp hp)
    have hd1 := (mem_Icc.mp hd).1
    simp only [mem_coe, tri, mem_filter, mem_product]
    exact ⟨⟨⟨h0, h2⟩, x + d, h1, by omega⟩, by omega⟩
  · rintro ⟨u, v⟩ hp
    simp only [mem_coe, tri, mem_filter, mem_product] at hp
    obtain ⟨⟨⟨ha, hb⟩, r, hr, hs⟩, hlt⟩ := hp
    have hb' := mem_Icc.mp (hV hb)
    have e1 : u + (v - u) / 2 = r := by omega
    have e2 : u + 2 * ((v - u) / 2) = v := by omega
    refine mem_coe.mpr ((hG u ((v - u) / 2)).mpr
      ⟨⟨ha, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩)
    · rw [e1]; exact hr
    · rw [e2]; exact hb
  · rintro ⟨x, d⟩ _
    exact Prod.ext rfl (by simp only; omega)
  · rintro ⟨u, v⟩ hp
    simp only [mem_coe, tri, mem_filter, mem_product] at hp
    obtain ⟨⟨_, r, _, hs⟩, hlt⟩ := hp
    exact Prod.ext rfl (by simp only; omega)

/-- The identity of the step, for any finsets with the stated members. -/
theorem link (n : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 n) (X G : Finset (ℕ × ℕ))
    (hX : ∀ u v : ℕ, (u, v) ∈ X ↔ (u ∈ S ∧ v ∈ S) ∧ ∃ w ∈ S, u + v = 2 * w)
    (hG : ∀ x d : ℕ, (x, d) ∈ G ↔ (x ∈ S ∧ d ∈ Icc 1 n) ∧ x + d ∈ S ∧ x + 2 * d ∈ S) :
    X.card = S.card + 2 * G.card := by
  have hXt : X = tri S := by
    ext ⟨u, v⟩
    rw [hX u v]
    simp only [tri, mem_filter, mem_product]
  rw [hXt, count_split S, count_pairs n S hS G hG]

end E142Link

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1.H1 := by
  intro n S hS
  exact E142Link.link n S hS _ _
    (fun u v => by simp only [Finset.mem_filter, Finset.mem_product])
    (fun x d => by simp only [Finset.mem_filter, Finset.mem_product])
