import OMAStatements.S_arxiv_2307_01356

-- Proof (Doğa Özden and Claude) of Lemma `lem:compare_mu_p_to_slice` of arXiv:2307.01356
-- (Keller, Lifshitz, Marcus): the paper's coupling argument, written as a double count.
-- For a point x let N(x) = ∏ |x_i| and c(x) = #{z ∈ A : z_i ∈ x_i ∀ i} ≤ N(x). If c(x) > 0 then
-- x ∈ B, so μ_p(x)·c(x)/N(x) ≤ μ_p(x)·1_B(x). Summing and exchanging sums,
-- μ_p(B) ≥ ∑_{z ∈ A} ∏_i g(z_i), g(j) = ∑_{S ∋ j} p^|S|(1-p)^{k-|S|}/|S|. By symmetry g is
-- constant, and ∑_j g(j) = ∑_{S ≠ ∅} p^|S|(1-p)^{k-|S|} = 1 - (1-p)^k, so g ≡ (1-(1-p)^k)/k.

namespace OMA.P2307_01356

open OMA.S_arxiv_2307_01356 Finset

/-- one-block weight -/
noncomputable def w1 (k : ℕ) (p : ℝ) (S : Finset (Fin k)) : ℝ := p ^ S.card * (1 - p) ^ (k - S.card)

noncomputable def g (k : ℕ) (p : ℝ) (j : Fin k) : ℝ :=
  ∑ S : Finset (Fin k), if j ∈ S then w1 k p S / S.card else 0

lemma g_swap (k : ℕ) (p : ℝ) (j j' : Fin k) : g k p j = g k p j' := by
  unfold g
  let σ : Finset (Fin k) ≃ Finset (Fin k) :=
    { toFun := fun S => S.map (Equiv.swap j j').toEmbedding
      invFun := fun S => S.map (Equiv.swap j j').toEmbedding
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  refine Fintype.sum_equiv σ _ _ ?_
  intro S
  have hc : (σ S).card = S.card := by simp [σ]
  have hm : j' ∈ σ S ↔ j ∈ S := by
    simp only [σ, Equiv.coe_fn_mk, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  simp only [w1, hc, hm]

lemma sum_g (k : ℕ) (p : ℝ) : ∑ j : Fin k, g k p j = 1 - (1 - p) ^ k := by
  unfold g
  rw [Finset.sum_comm]
  have h1 : ∀ S : Finset (Fin k), (∑ j : Fin k, if j ∈ S then w1 k p S / S.card else 0) =
      if S = ∅ then 0 else w1 k p S := by
    intro S
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · simp [h]
    · have : (S.card : ℝ) ≠ 0 := by
        have := Finset.nonempty_iff_ne_empty.mpr h
        exact_mod_cast (Finset.card_pos.mpr this).ne'
      field_simp
  simp_rw [h1]
  have htot : ∑ S : Finset (Fin k), w1 k p S = 1 := by
    have := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset (Fin k))
    simp only [Finset.card_univ, Fintype.card_fin, add_sub_cancel, one_pow] at this
    rw [← this, ← Finset.powerset_univ]
    rfl
  have : ∑ S : Finset (Fin k), (if S = ∅ then (0:ℝ) else w1 k p S) =
      ∑ S : Finset (Fin k), w1 k p S - w1 k p ∅ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    simp only [if_true, zero_add, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [if_neg (Finset.ne_of_mem_erase hS)]
  rw [this, htot]
  simp [w1]

lemma g_val (k : ℕ) (p : ℝ) (hk : 0 < k) (j : Fin k) :
    g k p j = (1 - (1 - p) ^ k) / k := by
  have h := sum_g k p
  have hc : ∀ j', g k p j' = g k p j := fun j' => g_swap k p j' j
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  linarith

lemma weight_eq (n k : ℕ) (p : ℝ) (x : Fin n → Finset (Fin k)) :
    p ^ (∑ i, (x i).card) * (1 - p) ^ (n * k - ∑ i, (x i).card) = ∏ i, w1 k p (x i) := by
  unfold w1
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
  congr 2
  have hle : ∀ i, (x i).card ≤ k := fun i => by
    simpa using Finset.card_le_univ (x i)
  have : ∑ i, (k - (x i).card) + ∑ i, (x i).card = n * k := by
    rw [← Finset.sum_add_distrib]
    simp only [fun i => Nat.sub_add_cancel (hle i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  omega

theorem solution : ∀ (k n : ℕ) (p : ℝ), 0 < p → p ≤ 1 → ∀ A : Finset (Fin n → Fin k),
    (A.card : ℝ) / (k : ℝ) ^ n ≤ muP n k p (upClosure (embed A)) / (1 - (1 - p) ^ k) ^ n := by
  intro k n p hp hp1 A
  have hw0 : ∀ S : Finset (Fin k), 0 ≤ w1 k p S := fun S => by
    unfold w1; have : 0 ≤ 1 - p := by linarith
    positivity
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hA : A.card ≤ 1 := by
        calc A.card ≤ Fintype.card (Fin 0 → Fin 0) := Finset.card_le_univ A
          _ = 1 := by simp
      have hmu : 0 ≤ muP 0 0 p (upClosure (embed A)) := by
        unfold muP
        apply Finset.sum_nonneg
        intro x _
        simp
      rcases A.eq_empty_or_nonempty with h | ⟨z, hz⟩
      · rw [h] at hmu
        simp only [h, card_empty, Nat.cast_zero, pow_zero, div_one]
        exact hmu
      · have hB : upClosure (embed A) = Finset.univ := by
          ext x
          simp only [upClosure, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨fun i => {z i}, Finset.mem_image_of_mem _ hz, fun i => i.elim0⟩
        have : muP 0 0 p (upClosure (embed A)) = 1 := by
          rw [hB]; unfold muP; simp
        rw [this]
        simp only [pow_zero, div_one]
        exact_mod_cast hA
    · have : ((0 : ℕ) : ℝ) ^ n = 0 := by simp [hn.ne']
      rw [this, div_zero]
      have hmu : 0 ≤ muP n 0 p (upClosure (embed A)) := by
        unfold muP
        apply Finset.sum_nonneg
        intro x _
        have : 0 ≤ 1 - p := by linarith
        positivity
      exact div_nonneg hmu (by simp)
  · -- main case k ≥ 1
    have hD : 0 < 1 - (1 - p) ^ k := by
      have h0 : 0 ≤ 1 - p := by linarith
      have h1 : 1 - p < 1 := by linarith
      have : (1 - p) ^ k < 1 := pow_lt_one₀ h0 h1 hk.ne'
      linarith
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    set D := 1 - (1 - p) ^ k with hDdef
    -- the ratio r(x) = c(x)/N(x)
    let cnt : (Fin n → Finset (Fin k)) → ℕ := fun x => (A.filter (fun z => ∀ i, z i ∈ x i)).card
    let N : (Fin n → Finset (Fin k)) → ℕ := fun x => ∏ i, (x i).card
    have hcntN : ∀ x, cnt x ≤ N x := by
      intro x
      have hsub : A.filter (fun z => ∀ i, z i ∈ x i) ⊆ Fintype.piFinset x := by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact Fintype.mem_piFinset.mpr hz.2
      have := Finset.card_le_card hsub
      simpa [N, Fintype.card_piFinset] using this
    have hpos : ∀ x, 0 < cnt x → x ∈ upClosure (embed A) := by
      intro x hx
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hx
      rw [Finset.mem_filter] at hz
      simp only [upClosure, embed, mem_filter, mem_univ, true_and, mem_image]
      refine ⟨fun i => {z i}, ⟨z, hz.1, rfl⟩, fun i => ?_⟩
      simpa using hz.2 i
    -- termwise bound
    have hterm : ∀ x : Fin n → Finset (Fin k),
        (∏ i, w1 k p (x i)) * ((cnt x : ℝ) / N x) ≤
          if x ∈ upClosure (embed A) then ∏ i, w1 k p (x i) else 0 := by
      intro x
      have hW : 0 ≤ ∏ i, w1 k p (x i) := Finset.prod_nonneg fun i _ => hw0 _
      rcases Nat.eq_zero_or_pos (cnt x) with h0 | h0
      · rw [h0]
        simp only [Nat.cast_zero, zero_div, mul_zero]
        split_ifs <;> simp [hW]
      · rw [if_pos (hpos x h0)]
        have hr : (cnt x : ℝ) / N x ≤ 1 := by
          have hN : (0 : ℝ) < N x := by exact_mod_cast lt_of_lt_of_le h0 (hcntN x)
          rw [div_le_one hN]
          exact_mod_cast hcntN x
        calc (∏ i, w1 k p (x i)) * ((cnt x : ℝ) / N x) ≤ (∏ i, w1 k p (x i)) * 1 :=
              mul_le_mul_of_nonneg_left hr hW
          _ = _ := mul_one _
    have hmuB : muP n k p (upClosure (embed A)) =
        ∑ x : Fin n → Finset (Fin k),
          if x ∈ upClosure (embed A) then ∏ i, w1 k p (x i) else 0 := by
      unfold muP
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x _ => weight_eq n k p x
    -- the double count
    have hfactor : ∀ z : Fin n → Fin k,
        (∑ x : Fin n → Finset (Fin k),
          if (∀ i, z i ∈ x i) then (∏ i, w1 k p (x i)) / N x else 0) = ∏ i, g k p (z i) := by
      intro z
      unfold g
      rw [Finset.prod_univ_sum]
      rw [Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hz : ∀ i, z i ∈ x i
      · rw [if_pos hz]
        rw [Finset.prod_congr rfl (fun i _ => if_pos (hz i))]
        rw [Finset.prod_div_distrib]
        simp [N]
      · rw [if_neg hz]
        push Not at hz
        obtain ⟨i, hi⟩ := hz
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
    have hdouble : ∑ x : Fin n → Finset (Fin k), (∏ i, w1 k p (x i)) * ((cnt x : ℝ) / N x) =
        ∑ z ∈ A, ∏ i, g k p (z i) := by
      have : ∀ x : Fin n → Finset (Fin k), (∏ i, w1 k p (x i)) * ((cnt x : ℝ) / N x) =
          ∑ z ∈ A, if (∀ i, z i ∈ x i) then (∏ i, w1 k p (x i)) / N x else 0 := by
        intro x
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        simp only [cnt]
        ring
      simp_rw [this]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => hfactor z
    have hA : ∑ z ∈ A, ∏ i, g k p (z i) = A.card * (D / k) ^ n := by
      simp_rw [g_val k p hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_const, nsmul_eq_mul]
    have key : (A.card : ℝ) * (D / k) ^ n ≤ muP n k p (upClosure (embed A)) := by
      rw [← hA, ← hdouble, hmuB]
      exact Finset.sum_le_sum fun x _ => hterm x
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_pow] at key
    rw [mul_div_assoc', div_le_iff₀ (by positivity)] at key
    linarith

end OMA.P2307_01356

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := OMA.P2307_01356.solution
