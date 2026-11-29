import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1

-- Credit: @Oceanswave
open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1.H1 := by
  intro S Q hQ huniq
  let pts : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun q => {q.1, q.2.1, q.2.2.1, q.2.2.2}
  have hpts_card : ∀ q ∈ Q, (pts q).card = 4 := by
    intro q hq
    obtain ⟨_, _, _, _, h12, h13, h14, h23, h24, h34⟩ := hQ q hq
    dsimp only [pts]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have hpts_sub : ∀ q ∈ Q, pts q ⊆ S := by
    intro q hq x hx
    obtain ⟨h1, h2, h3, h4, _⟩ := hQ q hq
    simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hend : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card := by
    calc ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card
        = ∑ p ∈ S, ∑ q ∈ Q, if p = q.1 ∨ p = q.2.2.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ q ∈ Q, ∑ p ∈ S, if p = q.1 ∨ p = q.2.2.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ Q, (S.filter (fun p => p = q.1 ∨ p = q.2.2.2)).card := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
      _ = ∑ _q ∈ Q, 2 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨h1, _, _, h4, _, _, h14, _⟩ := hQ q hq
          have heq : S.filter (fun p => p = q.1 ∨ p = q.2.2.2) = {q.1, q.2.2.2} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [heq, Finset.card_pair h14]
      _ = 2 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hint : ∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card := by
    calc ∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card
        = ∑ p ∈ S, ∑ q ∈ Q, if p = q.2.1 ∨ p = q.2.2.1 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ q ∈ Q, ∑ p ∈ S, if p = q.2.1 ∨ p = q.2.2.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ q ∈ Q, (S.filter (fun p => p = q.2.1 ∨ p = q.2.2.1)).card := by
          refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
      _ = ∑ _q ∈ Q, 2 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          obtain ⟨_, h2, h3, _, _, _, _, h23, _⟩ := hQ q hq
          have heq : S.filter (fun p => p = q.2.1 ∨ p = q.2.2.1) = {q.2.1, q.2.2.1} := by
            ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
          rw [heq, Finset.card_pair h23]
      _ = 2 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum : ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
      4 * Q.card := by
    have hsplit : ∀ p ∈ S,
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card =
        (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card +
        (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card := by
      intro p _
      have hunion : Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2) =
          Q.filter (fun q => p = q.1 ∨ p = q.2.2.2) ∪
          Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj : Disjoint (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2))
          (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)) := by
        refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
        obtain ⟨hqQ, he1⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, he2⟩ := Finset.mem_filter.mp h2
        obtain ⟨_, _, _, _, h12, h13, _, _, h24, h34⟩ := hQ q hqQ
        rcases he1 with rfl | rfl <;> rcases he2 with h | h
        · exact h12 h
        · exact h13 h
        · exact h24.symm h
        · exact h34.symm h
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hend, hint]; omega
  refine ⟨?_, ?_, hend, hint, ?_⟩
  · let pairs : ℝ² × ℝ² × ℝ² × ℝ² → Finset (ℝ² × ℝ²) := fun q => (pts q).offDiag
    have hdisj : (Q : Set (ℝ² × ℝ² × ℝ² × ℝ²)).PairwiseDisjoint pairs := by
      intro q1 hq1 q2 hq2 hne
      refine Finset.disjoint_left.mpr fun uv huv1 huv2 => ?_
      obtain ⟨hu1, hv1, huv⟩ := Finset.mem_offDiag.mp huv1
      obtain ⟨hu2, hv2, _⟩ := Finset.mem_offDiag.mp huv2
      have hsub : ({uv.1, uv.2} : Finset ℝ²) ⊆ pts q1 ∩ pts q2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hu1, hu2⟩
        · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      have h2 : 2 ≤ (pts q1 ∩ pts q2).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair huv] at this
      exact hne (huniq q1 hq1 q2 hq2 h2)
    have hcard : ∀ q ∈ Q, (pairs q).card = 12 := fun q hq => by
      dsimp only [pairs]; rw [Finset.offDiag_card, hpts_card q hq]
    have hsub : Q.biUnion pairs ⊆ S.offDiag := by
      intro uv huv
      obtain ⟨q, hqQ, huvq⟩ := Finset.mem_biUnion.mp huv
      obtain ⟨hu, hv, hne⟩ := Finset.mem_offDiag.mp huvq
      exact Finset.mem_offDiag.mpr ⟨hpts_sub q hqQ hu, hpts_sub q hqQ hv, hne⟩
    calc 12 * Q.card = ∑ q ∈ Q, (pairs q).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Q.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.offDiag.card := Finset.card_le_card hsub
      _ = S.card * S.card - S.card := Finset.offDiag_card (s := S)
      _ = S.card * (S.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  · intro p hp
    let Qp := Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)
    let stars : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun q => (pts q).erase p
    have hdisj : (Qp : Set (ℝ² × ℝ² × ℝ² × ℝ²)).PairwiseDisjoint stars := by
      intro q1 hq1 q2 hq2 hne
      refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
      obtain ⟨hrp, hr1q⟩ := Finset.mem_erase.mp hr1
      obtain ⟨_, hr2q⟩ := Finset.mem_erase.mp hr2
      obtain ⟨hq1Q, hp1⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hq2Q, hp2⟩ := Finset.mem_filter.mp hq2
      have hp1' : p ∈ pts q1 := by simp only [pts, Finset.mem_insert, Finset.mem_singleton]; exact hp1
      have hp2' : p ∈ pts q2 := by simp only [pts, Finset.mem_insert, Finset.mem_singleton]; exact hp2
      have hsub : ({p, r} : Finset ℝ²) ⊆ pts q1 ∩ pts q2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hp1', hp2'⟩
        · exact Finset.mem_inter.mpr ⟨hr1q, hr2q⟩
      have h2 : 2 ≤ (pts q1 ∩ pts q2).card := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_pair hrp.symm] at this
      exact hne (huniq q1 hq1Q q2 hq2Q h2)
    have hcard : ∀ q ∈ Qp, (stars q).card = 3 := fun q hq => by
      dsimp only [stars]
      obtain ⟨hqQ, hpq⟩ := Finset.mem_filter.mp hq
      have hpmem : p ∈ pts q := by simp only [pts, Finset.mem_insert, Finset.mem_singleton]; exact hpq
      rw [Finset.card_erase_of_mem hpmem, hpts_card q hqQ]
    have hsub : Qp.biUnion stars ⊆ S.erase p := by
      intro r hr
      obtain ⟨q, hqQp, hrq⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨hrp, hrq'⟩ := Finset.mem_erase.mp hrq
      exact Finset.mem_erase.mpr ⟨hrp, hpts_sub q (Finset.mem_filter.mp hqQp).1 hrq'⟩
    calc 3 * Qp.card = ∑ q ∈ Qp, (stars q).card := by
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = (Qp.biUnion stars).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp
  · let f : ℝ² → ℕ := fun p => (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun p => (f p : ℝ)) (fun _ => (1 : ℝ))
    have hsumR : (∑ p ∈ S, (f p : ℝ)) = 4 * (Q.card : ℝ) := by exact_mod_cast hsum
    have h1 : (∑ p ∈ S, (f p : ℝ) * 1) = 4 * (Q.card : ℝ) := by simpa using hsumR
    have h2 : (∑ _p ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
    rw [h1, h2] at hcs
    have hreal : (16 : ℝ) * (Q.card : ℝ) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, (f p : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast hreal
