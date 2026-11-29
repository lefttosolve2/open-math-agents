import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  classical
  intro s d
  let n := d * s + 1
  let m := d * (n * (2 ^ n * s)) + 1
  refine ⟨max n m, ?_⟩
  intro X Y P hp hx hy F hF
  obtain ⟨U, hu, hU⟩ := exists_subset_card_eq ((le_max_left n m).trans hx)
  obtain ⟨W, hw, hW⟩ := exists_subset_card_eq ((le_max_right n m).trans hy)
  let rows := fun q b => U.filter fun a => q ∈ F a b
  let weight := fun q => ∑ b ∈ W, (rows q b).card
  obtain ⟨q, hq, hmax⟩ := exists_max_image P weight hp
  have lower : m * n * P.card ≤ d * (P.card * weight q) := calc
    _ = ∑ b ∈ W, ∑ a ∈ U, P.card := by simp [hU, hW, Nat.mul_assoc]
    _ ≤ ∑ b ∈ W, ∑ a ∈ U, d * (P.filter fun p => p ∈ F a b).card := by
      apply sum_le_sum
      intro b hb
      apply sum_le_sum
      intro a ha
      obtain ⟨sub, bound⟩ := hF a (hu ha) b (hw hb)
      have eqn : (P.filter fun p => p ∈ F a b) = F a b := by ext p; simp; exact fun h => sub h
      simpa [eqn] using bound
    _ = d * ∑ p ∈ P, weight p := by
      simp only [weight, rows, card_filter, mul_sum]
      rw [sum_comm (s := P) (t := W)]
      apply sum_congr rfl
      intro b hb
      rw [sum_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using sum_le_sum hmax)
  have dense : m * n ≤ d * weight q := by
    apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hp)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lower
  let G := W.filter fun b => s ≤ (rows q b).card
  by_cases small : G.card ≤ 2 ^ n * s
  · have upper : weight q ≤ m * s + G.card * n := calc
      _ ≤ ∑ b ∈ W, (s + if s ≤ (rows q b).card then n else 0) := by
        apply sum_le_sum
        intro b hb
        split_ifs with h
        · have := card_le_card (filter_subset (fun a => q ∈ F a b) U)
          change (rows q b).card ≤ s + n
          simpa only [← hU] using (Nat.le_add_left_of_le this : (rows q b).card ≤ s + U.card)
        · omega
      _ = _ := by simp [sum_add_distrib, ← sum_filter, G, hW]
    have hbound := Nat.mul_le_mul_left d (upper.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right n small) _))
    dsimp [n] at dense
    rw [Nat.mul_add, Nat.mul_one] at dense
    have equal : d * (m * s + 2 ^ n * s * n) = m * (d * s) + (m - 1) := by
      dsimp [m]
      ring
    rw [equal] at hbound
    have hm : 0 < m := Nat.zero_lt_succ _
    omega
  · have maps : ∀ b ∈ G, rows q b ∈ U.powerset := fun b _ =>
      mem_powerset.mpr (filter_subset _ _)
    obtain ⟨A, hA, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps
      (show U.powerset.card * s < G.card by simpa [hU] using Nat.lt_of_not_ge small)
    let C := G.filter fun b => rows q b = A
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < C.card by exact lt_of_le_of_lt (Nat.zero_le _) hc)
    obtain ⟨bg, eqn⟩ := mem_filter.mp hb
    refine ⟨q, hq, A, (mem_powerset.mp hA).trans hu, C,
      ((filter_subset _ _).trans ((filter_subset _ W).trans hw)), ?_, hc.le, ?_⟩
    · exact eqn ▸ (mem_filter.mp bg).2
    · intro a ha c hcin
      have inrows : a ∈ rows q c := (mem_filter.mp hcin).2.symm ▸ ha
      exact (mem_filter.mp inrows).2
