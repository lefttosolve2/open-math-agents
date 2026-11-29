import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1
import Mathlib
namespace OMAProof81940H1
open EuclideanGeometry
open scoped Classical
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩
lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨a, -, b, -, -, he⟩ := l4_det hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq


theorem main : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1.H1 := by
  intro n s k U' A' _ hA hUn hnk hdeg V
  have hVm : ∀ p q, q ∈ V p ↔ q ∈ U' ∧ p ≠ q ∧ ∃ L ∈ A', p ∈ L ∧ q ∈ L :=
    fun p q => Finset.mem_filter
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · rw [hn0]; simp
  have hm : 0 < U'.card := by
    rcases Nat.eq_zero_or_pos U'.card with h | h
    · rw [h, mul_zero] at hnk; omega
    · exact h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hnk; omega
    · exact h
  have hVsub : ∀ p, V p ⊆ U' := fun p q hq => ((hVm p q).mp hq).1
  have hVbig : ∀ p ∈ U', n ≤ 4 * s * (V p).card := by
    intro p hp
    refine (hdeg p hp).trans (Nat.mul_le_mul_left _ ?_)
    have hex : ∀ L ∈ A'.filter (fun L => p ∈ L), ∃ q, q ∈ U' ∧ q ≠ p ∧ q ∈ L := by
      intro L hL
      have hL' := Finset.mem_filter.mp hL
      have h4 := l4_four (hA L hL'.1)
      have hqf : p ∈ U'.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hL'.2⟩
      have : 0 < ((U'.filter (fun x => x ∈ L)).erase p).card := by
        rw [Finset.card_erase_of_mem hqf, h4]; norm_num
      obtain ⟨r, hr⟩ := Finset.card_pos.mp this
      have hr' := Finset.mem_erase.mp hr
      exact ⟨r, (Finset.mem_filter.mp hr'.2).1, hr'.1, (Finset.mem_filter.mp hr'.2).2⟩
    choose! r hr using hex
    apply Finset.card_le_card_of_injOn r
    · intro L hL
      have hL' := Finset.mem_filter.mp hL
      exact (hVm p (r L)).mpr ⟨(hr L hL).1, (hr L hL).2.1.symm, L, hL'.1, hL'.2, (hr L hL).2.2⟩
    · intro L hL M hM he
      have hL' := Finset.mem_filter.mp hL
      have hM' := Finset.mem_filter.mp hM
      have e1 := line_eq_of_two (hA L hL'.1) hL'.2 (hr L hL).2.2 (hr L hL).2.1.symm
      have e2 := line_eq_of_two (hA M hM'.1) hM'.2 (hr M hM).2.2 (hr M hM).2.1.symm
      rw [← e1, ← e2, he]
  set g : ℝ² → ℝ² → ℕ := fun p r => if r ∈ V p then 1 else 0 with hg
  have e1 : ∀ p q, (V p ∩ V q).card = ∑ r ∈ U', g p r * g q r := by
    intro p q
    have : V p ∩ V q = U'.filter (fun r => r ∈ V p ∧ r ∈ V q) := by
      ext r
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨hVsub p h1, h1, h2⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
    rw [this, Finset.card_filter]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hg]
    dsimp only
    rw [ite_zero_mul_ite_zero, one_mul]
  have e2 : ∀ r ∈ U', ∑ p ∈ U', g p r = (V r).card := by
    intro r hr
    have : ∑ p ∈ U', g p r = (U'.filter (fun p => r ∈ V p)).card := by
      rw [Finset.card_filter]
    rw [this]
    congr 1
    ext p
    rw [Finset.mem_filter, hVm, hVm]
    constructor
    · rintro ⟨hp, -, hne, L, hL, h1, h2⟩; exact ⟨hp, fun h => hne h.symm, L, hL, h2, h1⟩
    · rintro ⟨hp, hne, L, hL, h1, h2⟩; exact ⟨hp, hr, fun h => hne h.symm, L, hL, h2, h1⟩
  have hS1 : ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card = ∑ r ∈ U', (V r).card ^ 2 := by
    calc ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card
        = ∑ p ∈ U', ∑ q ∈ U', ∑ r ∈ U', g p r * g q r :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => e1 p q))
      _ = ∑ p ∈ U', ∑ r ∈ U', ∑ q ∈ U', g p r * g q r :=
          Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
      _ = ∑ r ∈ U', ∑ p ∈ U', ∑ q ∈ U', g p r * g q r := Finset.sum_comm
      _ = ∑ r ∈ U', (∑ p ∈ U', g p r) * (∑ q ∈ U', g q r) :=
          Finset.sum_congr rfl (fun r _ => by rw [Finset.sum_mul_sum])
      _ = ∑ r ∈ U', (V r).card ^ 2 :=
          Finset.sum_congr rfl (fun r hr => by rw [e2 r hr, sq])
  have hlow : U'.card * n ^ 2 ≤ (4 * s) ^ 2 * ∑ r ∈ U', (V r).card ^ 2 := by
    rw [Finset.mul_sum]
    calc U'.card * n ^ 2 = ∑ _r ∈ U', n ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ U', (4 * s) ^ 2 * (V r).card ^ 2 :=
          Finset.sum_le_sum (fun r hr => by rw [← mul_pow]; exact Nat.pow_le_pow_left (hVbig r hr) 2)
  set S2 := ∑ p ∈ U', ∑ q ∈ U', ((V p ∩ V q).card) ^ 2 with hS2
  set S1 := ∑ p ∈ U', ∑ q ∈ U', (V p ∩ V q).card with hS1def
  have hcs : S1 ^ 2 ≤ U'.card ^ 2 * S2 := by
    calc S1 ^ 2 ≤ U'.card * ∑ p ∈ U', (∑ q ∈ U', (V p ∩ V q).card) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ U'.card * ∑ p ∈ U', U'.card * ∑ q ∈ U', (V p ∩ V q).card ^ 2 :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun p _ => sq_sum_le_card_mul_sum_sq))
      _ = U'.card ^ 2 * S2 := by rw [← Finset.mul_sum]; ring
  rw [← hS1] at hlow
  have h6 : (U'.card * n ^ 2) ^ 2 ≤ ((4 * s) ^ 2 * S1) ^ 2 := Nat.pow_le_pow_left hlow 2
  have h7 : U'.card ^ 2 * n ^ 4 ≤ U'.card ^ 2 * ((4 * s) ^ 4 * S2) := by
    calc U'.card ^ 2 * n ^ 4 = (U'.card * n ^ 2) ^ 2 := by ring
      _ ≤ ((4 * s) ^ 2 * S1) ^ 2 := h6
      _ = (4 * s) ^ 4 * S1 ^ 2 := by ring
      _ ≤ (4 * s) ^ 4 * (U'.card ^ 2 * S2) := Nat.mul_le_mul_left _ hcs
      _ = U'.card ^ 2 * ((4 * s) ^ 4 * S2) := by ring
  have h8 : n ^ 4 ≤ (4 * s) ^ 4 * S2 := Nat.le_of_mul_le_mul_left h7 (by positivity)
  calc n ^ 4 ≤ (4 * s) ^ 4 * S2 := h8
    _ ≤ (4 * s * k) ^ 4 * S2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hk) 4)

end OMAProof81940H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2_H2_R1.H1 := OMAProof81940H1.main
