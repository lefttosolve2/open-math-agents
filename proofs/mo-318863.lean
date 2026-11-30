import OMAStatements.S_mo_318863

/-! Proof of the joint facet/free-face estimate for Sooner's MO318863,
https://mathoverflow.net/questions/318863. Apply the Ahlswede–Zhang identity
to the antichain of facet complements. At a facet, the intersection of all
smaller antichain members is the facet complement itself. At a free face it
is the unique cofacet complement, of size one less. The other summands are
nonnegative. Formalization: AndrewG179. -/
namespace MO318863
open Finset OMA.S_mo_318863

-- Fragment for insertion after `open Finset OMA.S_mo_318863` inside MO318863.
theorem full (n : ℕ) : ∑ s : Finset (Fin n), weight ({∅} : Finset (Finset (Fin n))) s ≤ 1 := by
  classical
  have hw (s : Finset (Fin n)) : weight ({∅} : Finset (Finset (Fin n))) s =
      (if s = ∅ then (1 : ℚ) else 0) := by
    by_cases hs : s = ∅
    · subst s
      simp [weight]
    · by_cases hf : Free ({∅} : Finset (Finset (Fin n))) s
      · obtain ⟨_, t, ht, _, he, _⟩ := hf
        have ht0 : t = ∅ := Finset.mem_singleton.mp ht
        have he1 : s.card = 1 := by simpa [ht0] using he.symm
        simp [weight, hs, he1]
      · simp [weight, hs, hf]
  simp_rw [hw]
  simp

/- Inside namespace MO318863; import Mathlib.Combinatorics.SetFamily.AhlswedeZhang. -/
open Finset

theorem uniqueInf {n : ℕ} (A : Finset (Finset (Fin n))) (s t : Finset (Fin n))
    (ht : t ∈ A) (hts : t ⊆ s) (hu : ∀ u ∈ A, u ⊆ s → u = t) :
    A.truncatedInf s = t := by
  classical
  have hs : s ∈ upperClosure (A : Set (Finset (Fin n))) := ⟨t, ht, hts⟩
  rw [Finset.truncatedInf_of_mem hs]
  apply le_antisymm
  · exact Finset.inf'_le id (Finset.mem_filter.mpr ⟨ht, hts⟩)
  · rw [Finset.le_inf'_iff]
    intro u hu'
    obtain ⟨hA, hs'⟩ := Finset.mem_filter.mp hu'
    exact (hu u hA hs').ge

end MO318863

open Finset OMA.S_mo_318863 MO318863

theorem OMA.solution : type_of% @OMA.S_mo_318863.main := by
  classical
  intro n A ha
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [weight, Free]
  by_cases he : ∅ ∈ A
  · have h : A = {∅} := by
      apply Finset.Subset.antisymm
      · intro a ha'
        exact Finset.mem_singleton.mpr ((ha.eq he ha' (Finset.empty_subset a)).symm)
      · simpa using he
    rw [h]
    exact full n
  obtain ⟨b, hb⟩ := hA
  have hbn : b.Nonempty := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hb he)
  obtain ⟨v, _⟩ := hbn
  letI : Nonempty (Fin n) := ⟨v⟩
  rw [← AhlswedeZhang.infSum_eq_one (show A.Nonempty from ⟨b, hb⟩) he]
  unfold AhlswedeZhang.infSum
  apply Finset.sum_le_sum
  intro s hs
  simp only [Fintype.card_fin]
  by_cases h : s ∈ A
  · have hp : 0 < (s.card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem h he))
    simp only [weight, if_pos h, Finset.truncatedInf_of_isAntichain ha h]
    rw [div_mul_cancel_left₀ hp.ne']
  · by_cases hfree : Free A s
    · simp only [weight, if_neg h, if_pos hfree]
      obtain ⟨_, t, ht, hts, hc, hu⟩ := hfree
      have hc' : s.card - 1 = t.card := by omega
      rw [MO318863.uniqueInf A s t ht hts hu, hc']
    · simp only [weight, if_neg h, if_neg hfree]
      positivity
