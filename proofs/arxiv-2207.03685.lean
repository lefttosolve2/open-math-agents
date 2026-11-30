import OMAStatements.S_arxiv_2207_03685

open scoped BigOperators
open PowerSeries

namespace OMA.S_arxiv_2207_03685

private theorem cutoff {d k : ℕ} (h : d < k) : truncate d ((X : Series)^k) = 0 := by
  unfold truncate
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.mem_span_singleton.mpr (pow_dvd_pow _ (by omega))

private theorem shift_weight {p n : ℕ} {m : Weight p} :
    m ∈ weights p n ↔
    (∀ i, -(n : ℤ) ≤ m i ∧ m i ≤ (((p-1)*n : ℕ) : ℤ)) ∧
    ((∑ i, m i) = 0 ∧ Antitone m) := by
  simp only [weights, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

private theorem weights_mono {p n k : ℕ} (h : n ≤ k) : weights p n ⊆ weights p k := by
  intro m hm
  obtain ⟨hb, ha⟩ := shift_weight.mp hm
  refine shift_weight.mpr ⟨fun i => ⟨?_, ?_⟩, ha⟩
  · have hn : (n : ℤ) ≤ k := by exact_mod_cast h
    linarith [(hb i).1]
  · exact (hb i).2.trans (by exact_mod_cast Nat.mul_le_mul_left (p-1) h)

private theorem abs_le_energy {p p' : ℕ} (hp' : 0 < p') (m : Weight p) (i : Fin p) :
    (m i).natAbs ≤ energy p' m := by
  have hs : (m i).natAbs ^ 2 ≤ ∑ j, (m j).natAbs ^ 2 := Finset.single_le_sum
    (fun j _ => Nat.zero_le ((m j).natAbs ^ 2)) (Finset.mem_univ i)
  have ha : (m i).natAbs ≤ (m i).natAbs ^ 2 := by
    rcases Nat.eq_zero_or_pos (m i).natAbs with h | h
    · simp [h]
    · nlinarith
  unfold energy
  calc
    _ ≤ ∑ j, (m j).natAbs ^ 2 := ha.trans hs
    _ ≤ p' * (∑ j, (m j).natAbs ^ 2) := Nat.le_mul_of_pos_left _ hp'
    _ ≤ _ := Nat.le_add_right _ _

private theorem window {p p' n d : ℕ} (hp : 2 ≤ p) (hp' : 0 < p')
    {m : Weight p} (hm : m ∈ weights p n) (he : energy p' m ≤ d) : m ∈ weights p d := by
  refine shift_weight.mpr ⟨fun i => ?_, (shift_weight.mp hm).2⟩
  have ha : (m i).natAbs ≤ d := (abs_le_energy hp' m i).trans he
  have hhi : m i ≤ (d : ℤ) := Int.le_natAbs.trans (by exact_mod_cast ha)
  have hlo : -(d : ℤ) ≤ m i := by
    have hn : -m i ≤ (d : ℤ) := by
      calc
        _ ≤ ((-m i).natAbs : ℤ) := Int.le_natAbs
        _ ≤ (d : ℤ) := by rw [Int.natAbs_neg]; exact_mod_cast ha
    omega
  have hmul : d ≤ (p-1)*d := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hlo, hhi.trans (by exact_mod_cast hmul)⟩

private theorem cross_trivial {p r n d : ℕ} (hp : 2 ≤ p) (hn : 2*d+1 ≤ n)
    (m : Weight p) (hlo : ∀ i, -(d : ℤ) ≤ m i) : truncate d (cross r n m) = 1 := by
  unfold cross
  rw [map_prod]
  apply Finset.prod_eq_one
  intro ij _
  have hni : (n : ℤ) + m ij.1 ≥ (d : ℤ) + 1 := by
    have hn' : 2*(d : ℤ)+1 ≤ (n : ℤ) := by exact_mod_cast hn
    linarith [hlo ij.1]
  have hbase : d+1 ≤ ((n : ℤ) + m ij.1).toNat := by omega
  have hsum : d+1 ≤ ((n : ℤ)+m ij.1).toNat+(p-ij.1.val)+ij.2.val := by omega
  have hpos : 0 < 2*p := by omega
  have hmul := Nat.le_mul_of_pos_left
    (((n : ℤ)+m ij.1).toNat+(p-ij.1.val)+ij.2.val) hpos
  simp only [rootFactor, map_sub, map_one, cutoff (lt_of_lt_of_le (Nat.lt_of_succ_le hsum) hmul), sub_zero]

private theorem no_cross_at_equal_rank {p n : ℕ} (m : Weight p) : cross p n m = 1 := by
  unfold cross
  apply Finset.prod_eq_one
  intro ij _
  exact False.elim (by have h := ij.2.isLt; omega)

private theorem vanish_term {p p' d : ℕ} {m : Weight p} (he : d < energy p' m) :
    truncate d (baseTerm p' m) = 0 := by
  simp [baseTerm, cutoff he]

private theorem comparison (p p' r d n : ℕ) (hp : 2 ≤ p) (hpp : p < p')
    (_hr : p ≤ r) (hn : 2*d+1 ≤ n) :
    truncate d (numerator p p' r n) =
      truncate d (denominator p (r-p) * numerator p p' p d) := by
  have hzero : denominator p 0 = 1 := by
    unfold denominator pairs
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.prod_empty]
  simp only [numerator, Nat.sub_self, hzero, one_mul, no_cross_at_equal_rank, mul_one,
    map_mul, map_sum]
  congr 1
  rw [← Finset.sum_subset (weights_mono (show d ≤ n by omega))]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [cross_trivial hp hn m (fun i => ((shift_weight.mp hm).1 i).1), mul_one]
  · intro m hm hmd
    have he : d < energy p' m := by
      by_contra! h
      exact hmd (window hp (by omega) hm h)
    rw [vanish_term he, zero_mul]

private theorem truncation_iff (d : ℕ) (a b : Series) :
    truncate d a = truncate d b ↔ ∀ k ≤ d, coeff k a = coeff k b := by
  unfold truncate
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

private theorem vacuum_agrees {p p' d : ℕ} (hp : 2 ≤ p) (hpp : p < p') :
    truncate d (vacuumNumerator p p') = truncate d (numerator p p' p d) := by
  apply (truncation_iff d _ _).mpr
  intro k hk
  rw [vacuumNumerator, coeff_mk]
  have hz : denominator p (p-p) = 1 := by
    rw [Nat.sub_self]
    unfold denominator pairs
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.prod_empty]
  have hlarge := comparison p p' p d (2*d+1) hp hpp le_rfl le_rfl
  rw [hz, one_mul] at hlarge
  have hsmall := comparison p p' p k (2*k+1) hp hpp le_rfl le_rfl
  rw [hz, one_mul] at hsmall
  have hmiddle := comparison p p' p k (2*d+1) hp hpp le_rfl (by omega)
  rw [hz, one_mul] at hmiddle
  exact ((truncation_iff k _ _).mp hsmall k le_rfl).trans
    (((truncation_iff k _ _).mp hmiddle k le_rfl).symm.trans
     ((truncation_iff d _ _).mp hlarge k hk))

private theorem stable_limit (p p' r d n : ℕ) (hp : 2 ≤ p) (hpp : p < p')
    (hr : p < r) (hn : 2*d+1 ≤ n) :
    truncate d (normalizedInvariant p p' r n) = truncate d (conjecturedLimit p p' r) := by
  simp only [normalizedInvariant, conjecturedLimit, map_mul]
  have h := comparison p p' r d n hp hpp hr.le hn
  rw [map_mul, ← vacuum_agrees hp hpp] at h
  rw [h, mul_assoc]

end OMA.S_arxiv_2207_03685

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main :=
  OMA.S_arxiv_2207_03685.stable_limit
