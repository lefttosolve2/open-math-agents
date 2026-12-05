import OMAStatements.S_mo_289114
import Mathlib

/-!
Double counting: for any family S, the sum over points of the number of members of S containing
the point equals the sum of the sizes of the members. An exact cover by triples thus has q members;
conversely a family of at most q sets of size at most 3 covering every point must be an exact cover
by sets of size exactly 3, i.e. by triples of T.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  intro q T hT G
  have DC : ∀ S : Finset (Finset (Fin (3*q))),
      ∑ i, (S.filter (fun t => i ∈ t)).card = ∑ t ∈ S, t.card := by
    intro S
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  have hG : ∀ t ∈ G, t ∈ T ∨ ∃ j, ({j} : Finset (Fin (3*q))) = t := by
    intro t ht
    simpa [G] using ht
  constructor
  · rintro ⟨C, hCT, hC⟩
    have e := DC C
    have h1 : ∑ i, (C.filter (fun t => i ∈ t)).card = 3 * q := by
      simp [hC]
    have h2 : ∑ t ∈ C, t.card = C.card * 3 := by
      rw [Finset.sum_congr rfl fun t ht => hT t (hCT ht)]
      simp
    refine ⟨C, hCT.trans Finset.subset_union_left, by omega, fun _ => 1, fun i => ?_⟩
    rw [Finset.sum_boole, hC i]
    norm_num
  · rintro ⟨S, hSG, hSq, a, ha⟩
    have h1 : ∀ i, 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have := ha i
      rw [Finset.sum_eq_zero (fun t ht => if_neg (h0 ht))] at this
      exact absurd this (by norm_num)
    have h3 : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      rcases hG t (hSG ht) with h | ⟨j, rfl⟩
      · exact (hT t h).le
      · simp
    have hsum : ∑ t ∈ S, t.card ≤ S.card * 3 := by
      have := Finset.sum_le_card_nsmul S _ 3 h3
      rw [smul_eq_mul] at this
      exact this
    have hlow : ∑ _i : Fin (3*q), (1:ℕ) = 3 * q := by
      simp
    have e := DC S
    have hfil := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => 1)
      (g := fun i => (S.filter (fun t => i ∈ t)).card) (fun i _ => h1 i)).1 (by
        have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
          (g := fun i => (S.filter (fun t => i ∈ t)).card) (fun i _ => h1 i)
        omega)
    have hc3 := (Finset.sum_eq_sum_iff_of_le (s := S) (f := fun t => t.card)
      (g := fun _ => 3) h3).1 (by
        rw [Finset.sum_const, smul_eq_mul]
        have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1)
          (g := fun i => (S.filter (fun t => i ∈ t)).card) (fun i _ => h1 i)
        omega)
    refine ⟨S, fun t ht => ?_, fun i => (hfil i (Finset.mem_univ i)).symm⟩
    rcases hG t (hSG ht) with h | ⟨j, rfl⟩
    · exact h
    · have := hc3 _ ht
      simp at this
