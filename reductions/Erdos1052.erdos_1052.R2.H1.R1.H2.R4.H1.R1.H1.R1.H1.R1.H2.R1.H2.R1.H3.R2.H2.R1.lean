import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2

/-! Bound eligible valuations by counting their levels and controlling the gaps. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1

-- Count occupied positive valuation levels in a single number.
def H1 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let E := (S.filter (fun p => ¬ p ∣ 1 + q ^ k ∧ q ∣ p + 1 ∧
      ∃ t ∈ S, p ∣ t + 1)).image (fun p => (p + 1).factorization q)
    E.card ≤ C

-- Every occupied level can descend to zero through occupied levels with bounded jumps.
def H2 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    let E := (S.filter (fun p => ¬ p ∣ 1 + q ^ k ∧ q ∣ p + 1 ∧
      ∃ t ∈ S, p ∣ t + 1)).image (fun p => (p + 1).factorization q)
    ∀ e ∈ E, 0 < e → ∃ d ∈ insert 0 E, d < e ∧ e ≤ d + C

private lemma level_bound (E : Finset ℕ) (C : ℕ)
    (h : ∀ e ∈ E, 0 < e → ∃ d ∈ insert 0 E, d < e ∧ e ≤ d + C)
    (e : ℕ) (he : e ∈ E) : e ≤ E.card * C := by
  have aux (x : ℕ) (hx : x ∈ insert 0 E) :
      x ≤ (E.filter (fun y => y ≤ x)).card * C := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Nat.zero_le _
      by_cases hz : x = 0
      · simp [hz]
      obtain ⟨d, hd, hdx, hstep⟩ := h x hx (Nat.pos_of_ne_zero hz)
      have hsub : E.filter (fun y => y ≤ d) ⊂ E.filter (fun y => y ≤ x) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun y hy => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).1, ((Finset.mem_filter.mp hy).2 : y ≤ d).trans hdx.le⟩, ?_⟩
        intro hab
        have hm : x ∈ E.filter (fun y => y ≤ d) := hab.symm ▸ Finset.mem_filter.mpr ⟨hx, le_rfl⟩
        exact hdx.not_ge (Finset.mem_filter.mp hm).2
      have hc := Nat.mul_le_mul_right C (Finset.card_lt_card hsub)
      rw [Nat.succ_mul] at hc
      exact hstep.trans ((Nat.add_le_add_right (ih d hdx hd) C).trans hc)
  exact (aux e (Finset.mem_insert_of_mem he)).trans
    (Nat.mul_le_mul_right C (Finset.card_le_card (Finset.filter_subset _ _)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2.H2 := by
  intro hcount hgap q
  obtain ⟨A, hA⟩ := hcount q
  obtain ⟨C, hC⟩ := hgap q
  refine ⟨A * C, ?_⟩
  intro n hn
  dsimp only
  intro hs hr ha hq ho hk hx hy hv t ht p hp hm hd u hu
  have hc := hA n hn hs hr ha hq ho hk hx hy hv
  have hg := hC n hn hs hr ha hq ho hk hx hy hv
  apply (level_bound _ C hg _ ?_).trans (Nat.mul_le_mul_right C hc)
  exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
    ⟨hp, hm, hd, t, ht, ⟨u, hu.trans (Nat.mul_comm _ _)⟩⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R2_H2_R1
