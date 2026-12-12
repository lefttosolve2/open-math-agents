import OMAReductions.R_arxiv_2205_12017_R1
import Mathlib

/-!
# Strong sequencings from zero-sum lists

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2205.12017
Deletion construction: Zexin Lin, Strong sequencings in finite abelian
groups, Theorem C, https://aixiv.online/abs/2611.03107 (aiXiv).

If the total s is nonzero, append -s and ask only for distinct nonempty
partial sums. Cutting the resulting cycle at the marked entry produces
the required ordering. The extra entry can coincide with a member of
the set, so one must treat the single-repeat case as well.
-/

namespace OMA.R_arxiv_2205_12017_R1_H3_R1

open OMA.S_arxiv_2205_12017

/-- Weak sequencing for zero-sum lists of distinct elements. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (l : List G),
    10 ≤ l.length → 0 ∉ l → l.Nodup → l.sum = 0 →
    ∃ w : List G, w.Perm l ∧ ∀ i j : ℕ, 0 < i → i ≤ w.length → 0 < j → j ≤ w.length →
      (w.take i).sum = (w.take j).sum → i = j

/-- Weak sequencing with exactly one extra copy of a list member. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (l : List G) (a : G),
    10 ≤ l.length → 0 ∉ l → l.Nodup → a ∈ l → (a :: l).sum = 0 →
    ∃ w : List G, w.Perm (a :: l) ∧ ∀ i j : ℕ, 0 < i → i ≤ w.length → 0 < j →
      j ≤ w.length → (w.take i).sum = (w.take j).sum → i = j

/-- Deletion at any marked occurrence, with no distinctness assumption on the entries. -/
def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] (u v : List G) (a : G),
    (u ++ a :: v).sum = 0 →
    (∀ i j : ℕ, 0 < i → i ≤ (u ++ a :: v).length → 0 < j → j ≤ (u ++ a :: v).length →
      ((u ++ a :: v).take i).sum = ((u ++ a :: v).take j).sum → i = j) →
    ∀ i j : ℕ, i ≤ (v ++ u).length → j ≤ (v ++ u).length →
      ((v ++ u).take i).sum = ((v ++ u).take j).sum → i = j

lemma same_set {G : Type} [DecidableEq G] {A : Finset G} {w : List G}
    (hp : w.Perm A.toList) : w.Nodup ∧ w.toFinset = A := by
  refine ⟨hp.symm.nodup A.nodup_toList, ?_⟩
  ext x
  exact List.mem_toFinset.trans (hp.mem_iff.trans Finset.mem_toList)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2205_12017_R1.H3 := by
  intro regular repeated cut G _ _ A ha hsize
  have hlen : 10 ≤ A.toList.length := by simpa using hsize
  have h0 : (0 : G) ∉ A.toList := fun h => ha (Finset.mem_toList.mp h)
  by_cases hz : A.toList.sum = 0
  · obtain ⟨w, hp, hi⟩ := regular G A.toList hlen h0 A.nodup_toList hz
    obtain ⟨hd, ht⟩ := same_set hp
    refine ⟨w, hd, ht, ?_⟩
    intro i j hij hj he
    by_cases he0 : i = 0
    · subst i
      have hw : w.sum = 0 := hp.sum_eq.trans hz
      have hwj : (w.take w.length).sum = (w.take j).sum := by
        rw [List.take_length, hw]
        simpa using he
      exact ⟨rfl, (hi w.length j (by omega) le_rfl (by omega) hj hwj).symm⟩
    · have := hi i j (by omega) (by omega) (by omega) hj he
      omega
  · let a := -A.toList.sum
    have hsum : (a :: A.toList).sum = 0 := by simp [a]
    have hex : ∃ w : List G, w.Perm (a :: A.toList) ∧
        ∀ i j : ℕ, 0 < i → i ≤ w.length → 0 < j → j ≤ w.length →
          (w.take i).sum = (w.take j).sum → i = j := by
      by_cases hmem : a ∈ A.toList
      · exact repeated G A.toList a hlen h0 A.nodup_toList hmem hsum
      · have hn : a ≠ 0 := neg_ne_zero.mpr hz
        refine regular G (a :: A.toList) ?_ ?_ (List.nodup_cons.mpr ⟨hmem, A.nodup_toList⟩) hsum
        · rw [List.length_cons]
          omega
        · simp [h0, Ne.symm hn]
    obtain ⟨w, hp, hi⟩ := hex
    have hw : a ∈ w := hp.mem_iff.mpr List.mem_cons_self
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hw
    have hperm : (a :: (v ++ u)).Perm (a :: A.toList) :=
      (List.perm_append_comm (l₁ := a :: v) (l₂ := u)).trans hp
    obtain ⟨hd, ht⟩ := same_set hperm.cons_inv
    refine ⟨v ++ u, hd, ht, ?_⟩
    intro i j hij hj he
    have := cut G u v a (hp.sum_eq.trans hsum) hi i j (by omega) hj he
    omega

end OMA.R_arxiv_2205_12017_R1_H3_R1
