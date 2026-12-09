import OMAReductions.R_oeis_a051756_R1
import Mathlib

-- Step oeis-a051756.R1.H2: hypothesis H2 of reduction oeis-a051756.R1
-- Credit: @noaholland
--
-- This step is the upper-bound half of oeis-a051756,
-- already proved by @physbuzz (proofs/oeis-a051756.lean; credit @physbuzz and the sources it names).
-- The upper-bound part of that proof is copied unchanged below; the lower-bound constructions are left out.

/-!
# Maximum number of queens with exactly three attackers

For each n ≥ 2 the maximum is twice the integer part of (6n−2)/5.
The upper bound counts the two ends of every occupied row, column and
diagonal.

Sources: Jud McCranie and Alexander D. Healy, https://oeis.org/A051756 and
https://oeis.org/A051756/a051756_1.pdf.
-/

/-! The number of pairs of adjacent queens on a nonempty line is one less than
the number of queens on that line. Summing this identity gives the upper bound
recorded by Jud McCranie in A051756. -/

namespace OMA.ThreeAttackers
open Finset OMA.S_oeis_a051756

lemma count_side {α β γ : Type} [DecidableEq α] [DecidableEq β] [LinearOrder γ]
    (s : Finset α) (f : α → β) (r : α → γ) (hr : Function.Injective r) :
    (∑ p ∈ s, if ∃ q ∈ s, f q = f p ∧ r q < r p then 1 else 0) +
      (s.image f).card = s.card := by
  classical
  let earlier (p : α) := ∃ q ∈ s, f q = f p ∧ r q < r p
  let minima := s.filter (fun p => ¬ earlier p)
  have inj : Set.InjOn f (minima : Set α) := by
    intro p hp q hq he
    obtain ⟨hps,hp'⟩ := mem_filter.mp hp
    obtain ⟨hqs,hq'⟩ := mem_filter.mp hq
    apply hr
    apply le_antisymm
    · exact le_of_not_gt (fun h => hp' ⟨q,hqs,he.symm,h⟩)
    · exact le_of_not_gt (fun h => hq' ⟨p,hps,he,h⟩)
  have im : minima.image f = s.image f := by
    apply Subset.antisymm (image_subset_image (filter_subset _ _))
    intro b hb
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hb
    let t := s.filter (fun p => f p = f x)
    have hx : x ∈ t := mem_filter.mpr ⟨hxs,rfl⟩
    obtain ⟨p,hp,hmin⟩ := t.exists_min_image r ⟨x,hx⟩
    obtain ⟨hps,hpx⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hps,?_⟩,hpx⟩
    rintro ⟨q,hqs,hqp,hlt⟩
    exact (not_lt_of_ge (hmin q (mem_filter.mpr ⟨hqs,hqp.trans hpx⟩))) hlt
  have hcard : (s.image f).card = minima.card := im ▸ card_image_of_injOn inj
  change (∑ p ∈ s, if earlier p then 1 else 0) + _ = _
  rw [← sum_filter,hcard]
  simpa [minima] using Finset.card_filter_add_card_filter_not (s := s) earlier

private lemma injrank {n : ℕ} : Function.Injective (rank (n := n)) := by
  intro p q h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [finProdFinEquiv,rank, Nat.mul_comm,Nat.add_comm] using h

theorem one_axis {n : ℕ} (s : Finset (Square n)) (a : Axis) :
    (∑ p ∈ s, visible s p a) + 2*(s.image (line a)).card = 2*s.card := by
  have h1 := count_side s (line a) rank injrank
  have h2 := count_side (γ := ℕᵒᵈ) s (line a) rank injrank
  simp only [visible,sum_add_distrib]
  change (∑ p ∈ s, if ∃ q ∈ s, line a q = line a p ∧ rank p < rank q then 1 else 0) + _ = _ at h2
  omega

theorem upper {n : ℕ} (hn : 2 ≤ n) {s : Finset (Square n)} (hs : valid s) :
    s.card ≤ 2*((6*n-2)/5) := by
  let cap : Axis → ℕ := fun a => match a with
    | .row | .column => n
    | .ascending | .descending => 2*n-1
  have lim (a : Axis) : (s.image (line a)).card ≤ cap a := by
    have sub : s.image (line a) ⊆ range (cap a) := by
      intro k hk
      obtain ⟨p,_,rfl⟩ := mem_image.mp hk
      have := p.1.isLt
      have := p.2.isLt
      cases a <;> simp [line,cap] <;> omega
    simpa using card_le_card sub
  have count := sum_congr (s₁ := s) rfl hs
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have hr := one_axis s .row
  have hc := one_axis s .column
  have hu := one_axis s .ascending
  have hd := one_axis s .descending
  have r := lim .row
  have c := lim .column
  have u := lim .ascending
  have d := lim .descending
  dsimp [cap] at r c u d
  omega

end OMA.ThreeAttackers

theorem OMA.solution : OMA.R_oeis_a051756_R1.H2 := by
  unfold OMA.R_oeis_a051756_R1.H2
  rintro n hn k ⟨s, good, rfl⟩
  exact OMA.ThreeAttackers.upper hn good
