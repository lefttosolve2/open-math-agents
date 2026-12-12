import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

-- Credit: @NathanNT
open Finset

-- The fibre for difference d injects into the admissible starts by
-- first projection, since the second term is then forced to be a+d.
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1.H1 := by
  intro N A hA
  let T := (A ×ˢ A).filter fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A
  let D := Icc 1 N
  let diff := fun p : ℕ × ℕ => p.2 - p.1
  let F := fun d => T.filter fun p => diff p = d
  let S := fun d => A.filter fun a => a + d ∈ A ∧ a + 2 * d ∈ A
  have hm : ∀ p ∈ T, diff p ∈ D := by
    intro p hp
    obtain ⟨hab, hlt, _⟩ := mem_filter.mp hp
    have hu := (mem_Icc.mp (hA (mem_product.mp hab).2)).2
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt hlt, (Nat.sub_le _ _).trans hu⟩
  have hsum : ∑ d ∈ D, (F d).card = T.card :=
    (sum_card_fiberwise_eq_card_filter T D diff).trans
      (congrArg Finset.card (filter_true_of_mem hm))
  have hinj (d) : (F d).card ≤ (S d).card := by
    have info {p} (hp : p ∈ F d) : p.1 ∈ S d ∧ p.2 = p.1 + d := by
      obtain ⟨ht,hd⟩ := mem_filter.mp hp
      obtain ⟨hab,hlt,hc⟩ := mem_filter.mp ht
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      change p.2 - p.1 = d at hd
      have he : p.2 = p.1 + d := by omega
      refine ⟨mem_filter.mpr ⟨ha, he ▸ hb, ?_⟩, he⟩
      rw [show p.1 + 2 * d = 2 * p.2 - p.1 by omega]
      exact hc
    apply card_le_card_of_injOn Prod.fst (fun _ hp => (info hp).1)
    intro p hp q hq h
    change p.1 = q.1 at h
    exact Prod.ext h (by rw [(info hp).2, (info hq).2, h])
  have ht : T.card ≤ ∑ d ∈ D, (S d).card := hsum.ge.trans (sum_le_sum fun d _ => hinj d)
  have hc : (T.card : ℝ) ≤ ∑ d ∈ D, ((S d).card : ℝ) := by exact_mod_cast ht
  change (T.card : ℝ) ^ 2 ≤ (N : ℝ) * ∑ d ∈ D, ((S d).card : ℝ) ^ 2
  refine (pow_le_pow_left₀ (by positivity) hc 2).trans ?_
  have hD : D.card = N := by simp [D, Nat.card_Icc]
  simpa [hD] using sum_mul_sq_le_sq_mul_sq (R := ℝ) D 1 (fun d => ((S d).card : ℝ))
