import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R5.H2.R1.H1: hypothesis H1 of reduction
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R5.H2.R1
-- Credit: @cristian-frunze
--
-- Statement: for S in [1, N] and T(S) the number of pairs (x, d), x in S, 1 <= d <= N, with x + d and x + 2d in S,
-- card S ^ 3 <= 64 max(card S, T(S)) r_3(N)^2.
--
-- Proof (sampling and deletion). Deleting the first term of every counted progression that lies inside a subset U
-- of S leaves a set without three-term progressions, so card U <= r_3(N) + (number of counted progressions in U)
-- (del_bound, hremove). Averaging this over all subsets U of size 3 r_3(N) gives, when card S > 4 r_3(N),
-- card S ^ 3 <= 54 r_3(N)^2 T(S); when card S <= 4 r_3(N), card S ^ 3 <= 16 r_3(N)^2 card S. Both are at most
-- 64 r_3(N)^2 max(card S, T(S)) (triple_alteration_max). The averaging theorem and the passage to r_3 are taken
-- from a merged reduction file, as the comment below says; the statement with the maximum and the deletion step
-- for this counting set are written here.

namespace E142Del

-- The theorems choose_three_factor, triple_alteration_max and card_no_triple are taken from the merged reduction
-- file reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.lean (namespace Cross142), written by
-- connoranderson. Changed here: the sampling theorem (triple_alteration there) is stated with max(b, E) in place
-- of b + E, which is what its two cases prove (b <= 4A gives b^3 <= 16 A^2 b, otherwise b^3 <= 54 A^2 E); the
-- last step of each case is new.

theorem choose_three_factor (b : ℕ) :
    6 * b.choose 3 = b * (b - 1) * (b - 2) := by
  simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc] using (Nat.descFactorial_eq_factorial_mul_choose b 3).symm

/-- A triple system with independence bound A and E indexed edges has b³ ≤ 64 A² max(b, E).
The local hypothesis describes the deletion of one vertex from each retained edge. -/
theorem triple_alteration_max {α ι : Type*} [DecidableEq α]
    (B : Finset α) (G : Finset ι) (edge : ι → Finset α) (A : ℕ)
    (hsub : ∀ e ∈ G, edge e ⊆ B) (hcard : ∀ e ∈ G, (edge e).card = 3)
    (hremove : ∀ S ⊆ B, S.card ≤ A + (G.filter (fun e => edge e ⊆ S)).card) :
    B.card ^ 3 ≤ 64 * A ^ 2 * max B.card G.card := by
  classical
  by_cases hsmall : B.card ≤ 4 * A
  · have h := Nat.mul_le_mul_left B.card (Nat.pow_le_pow_left hsmall 2)
    calc B.card ^ 3 = B.card * B.card ^ 2 := by ring
      _ ≤ B.card * (4 * A) ^ 2 := h
      _ = 16 * A ^ 2 * B.card := by ring
      _ ≤ 64 * A ^ 2 * max B.card G.card :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (le_max_left _ _)
  have ha : 0 < A := by
    by_contra! h
    have hz : A = 0 := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    have hempty : G.filter (fun e => edge e ⊆ {v}) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heg, hs⟩ := Finset.mem_filter.mp he
      have hle := Finset.card_le_card hs
      simp [hcard e heg] at hle
    have hbad := hremove {v} (Finset.singleton_subset_iff.mpr hv)
    rw [hempty, hz] at hbad
    simp at hbad
  let t := 3 * A
  have ht : 3 ≤ t := by dsimp [t]; omega
  have htb : t ≤ B.card := by dsimp [t]; omega
  have hdouble :
      ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card =
      ∑ e ∈ G, ((B.powersetCard t).filter (fun S => edge e ⊆ S)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  have hmass : 2 * A * B.card.choose t ≤ G.card * (B.card - 3).choose (t - 3) := by
    calc
      _ = ∑ _S ∈ B.powersetCard t, 2 * A := by simp [Nat.mul_comm]
      _ ≤ ∑ S ∈ B.powersetCard t, (G.filter (fun e => edge e ⊆ S)).card := by
        apply Finset.sum_le_sum
        intro S hS
        obtain ⟨hs, hsize⟩ := Finset.mem_powersetCard.mp hS
        have hu := hremove S hs
        dsimp [t] at hsize
        omega
      _ = _ := by
        rw [hdouble]
        apply Finset.sum_const_nat
        intro e he
        rw [Finset.card_filter_powersetCard_subset _ _ _ (hsub e he) (by simpa [hcard e he] using ht)]
        rw [hcard e he]
  have htriple : 2 * A * B.card.choose 3 ≤ G.card * t.choose 3 := by
    refine Nat.le_of_mul_le_mul_right (c := (B.card - 3).choose (t-3)) ?_
      (Nat.choose_pos (by omega))
    calc
      _ = 2*A*(B.card.choose t * t.choose 3) := by rw [Nat.choose_mul ht]; ring
      _ ≤ _ := by
        have hi := Nat.mul_le_mul_right (t.choose 3) hmass
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi
  have hfall : 2*A*(B.card*(B.card-1)*(B.card-2)) ≤ G.card*t^3 := by
    calc
      _ = 6*(2*A*B.card.choose 3) := by rw [←choose_three_factor]; ring
      _ ≤ 6*(G.card*t.choose 3) := Nat.mul_le_mul_left _ htriple
      _ = G.card*(t*(t-1)*(t-2)) := by rw [←choose_three_factor]; ring
      _ ≤ G.card*t^3 := by
        apply Nat.mul_le_mul_left
        rw [pow_succ, pow_two]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (Nat.sub_le _ _)
  have hscale : B.card^3 ≤ 4*(B.card*(B.card-1)*(B.card-2)) := by
    have h1 : B.card ≤ 2*(B.card-1) := by omega
    have h2 : B.card ≤ 2*(B.card-2) := by omega
    have hh := Nat.mul_le_mul_left B.card (Nat.mul_le_mul h1 h2)
    nlinarith
  have hbound : B.card^3 ≤ 54*A^2*G.card := by
    refine Nat.le_of_mul_le_mul_left (c := 2*A) ?_ (by omega)
    calc
      _ ≤ 2*A*(4*(B.card*(B.card-1)*(B.card-2))) := Nat.mul_le_mul_left _ hscale
      _ = 4*(2*A*(B.card*(B.card-1)*(B.card-2))) := by ring
      _ ≤ 4*(G.card*t^3) := Nat.mul_le_mul_left _ hfall
      _ = _ := by dsimp [t]; ring
  calc B.card ^ 3 ≤ 54 * A ^ 2 * G.card := hbound
    _ ≤ 64 * A ^ 2 * max B.card G.card :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (le_max_right _ _)


/-- The short passage through the defining supremum follows the native r₃ bridge
in the proof of Erdos142.erdos_142.variants.lower.R3.H1. -/
theorem card_no_triple {N : ℕ} (X : Finset ℕ) (hX : X ⊆ Finset.Icc 1 N)
    (hfree : ∀ a d : ℕ, 0 < d → a ∈ X → a+d ∈ X → a+2*d ∉ X) :
    X.card ≤ Erdos142.r 3 N := by
  apply le_csSup
  · refine ⟨(Finset.Icc 1 N).card, ?_⟩
    rintro x ⟨s, hs, -, rfl⟩
    exact Finset.card_le_card hs
  refine ⟨X, hX, ?_, rfl⟩
  rintro s hs ⟨a, d, hsize, heq⟩
  exfalso
  have hin (j : ℕ) (hj : j < 3) : a + j*d ∈ s := by
    rw [heq]
    exact ⟨j, by exact_mod_cast hj, by simp [smul_eq_mul]⟩
  by_cases hd : d = 0
  · subst d
    have hone : s = {a} := by
      apply Set.Subset.antisymm
      · rw [heq]
        rintro z ⟨i, -, rfl⟩
        simp
      · simpa using hin 0 (by omega)
    rw [hone] at hsize
    norm_num at hsize
  apply hfree a d (by omega)
  · simpa using hs (hin 0 (by omega))
  · simpa using hs (hin 1 (by omega))
  · exact hs (hin 2 (by omega))

/-- Sampling and deletion with the maximum: if G is the set of pairs (x, d), x in S, 1 <= d <= N, with
x + d and x + 2d in S, then card S ^ 3 <= 64 max(card S, card G) r_3(N)^2. -/
theorem del_bound {N : ℕ} (S : Finset ℕ) (G : Finset (ℕ × ℕ)) (hS : S ⊆ Finset.Icc 1 N)
    (hG : ∀ p : ℕ × ℕ, p ∈ G ↔
      (p.1 ∈ S ∧ p.2 ∈ Finset.Icc 1 N) ∧ p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S) :
    S.card ^ 3 ≤ 64 * max S.card G.card * (Erdos142.r 3 N) ^ 2 := by
  classical
  let edge (e : ℕ × ℕ) : Finset ℕ := {e.1, e.1+e.2, e.1+2*e.2}
  have hsub (e) (he : e ∈ G) : edge e ⊆ S := by
    obtain ⟨⟨h0, -⟩, h1, h2⟩ := (hG e).mp he
    simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      (And.intro h0 (And.intro h1 h2))
  have hcard (e) (he : e ∈ G) : (edge e).card = 3 := by
    have hd : 0 < e.2 := (Finset.mem_Icc.mp ((hG e).mp he).1.2).1
    have h1 : e.1 ≠ e.1+e.2 := by omega
    have h2 : e.1 ≠ e.1+2*e.2 := by omega
    have h3 : e.1+e.2 ≠ e.1+2*e.2 := by omega
    dsimp [edge]
    rw [Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert, Finset.mem_singleton] using not_or_intro h1 h2),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using h3)]
    simp
  have hremove (U : Finset ℕ) (hU : U ⊆ S) :
      U.card ≤ Erdos142.r 3 N + (G.filter (fun e => edge e ⊆ U)).card := by
    let bad := G.filter fun e => edge e ⊆ U
    let T := U \ bad.image Prod.fst
    have hTU : T ⊆ U := Finset.sdiff_subset
    have hT : T.card ≤ Erdos142.r 3 N := by
      apply card_no_triple _ (hTU.trans (hU.trans hS))
      intro a d hd haT hbT hcT
      have hc := (Finset.mem_Icc.mp (hS (hU (hTU hcT)))).2
      have hex : (a,d) ∈ G := (hG (a,d)).mpr
        ⟨⟨hU (hTU haT), Finset.mem_Icc.mpr ⟨hd, by omega⟩⟩, hU (hTU hbT), hU (hTU hcT)⟩
      have hsEdge : edge (a,d) ⊆ U := by
        simpa only [edge, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
          (And.intro (hTU haT) (And.intro (hTU hbT) (hTU hcT)))
      have hbad : (a,d) ∈ bad := Finset.mem_filter.mpr ⟨hex, hsEdge⟩
      exact (Finset.mem_sdiff.mp haT).2 (Finset.mem_image.mpr ⟨(a,d), hbad, rfl⟩)
    exact (Finset.card_le_card_sdiff_add_card (s := U) (t := bad.image Prod.fst)).trans
      (Nat.add_le_add hT Finset.card_image_le)
  have key := triple_alteration_max S G edge _ hsub hcard hremove
  calc S.card ^ 3 ≤ 64 * (Erdos142.r 3 N) ^ 2 * max S.card G.card := key
    _ = 64 * max S.card G.card * (Erdos142.r 3 N) ^ 2 := by ring

end E142Del

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1.H1 := by
  intro N S _ hS
  exact E142Del.del_bound S _ hS (fun p => by simp only [Finset.mem_filter, Finset.mem_product])
