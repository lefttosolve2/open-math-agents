import OMAStatements.S_mo_258456

namespace OMA.P_mo_258456

open OMA.S_mo_258456 Finset

theorem shared_eq {n d : ℕ} (f : Fin n → Fin d) :
    orderedShared f = ∑ i, ∑ j, if i ≠ j ∧ f i = f j then 1 else 0 := by
  unfold orderedShared
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]

/-- Fixing `f i = f j` cuts the number of birthday assignments by a factor `d`. -/
theorem card_eq_mul {n d : ℕ} (hd : 0 < d) (i j : Fin n) (hij : i ≠ j) :
    (univ.filter (fun f : Fin n → Fin d => f i = f j)).card * d = d ^ n := by
  haveI : NeZero d := ⟨hd.ne'⟩
  let e : {f : Fin n → Fin d // f i = f j} × Fin d ≃ (Fin n → Fin d) :=
    { toFun := fun p => Function.update p.1.1 j (p.1.1 i + p.2)
      invFun := fun g => (⟨Function.update g j (g i), by
          simp [Function.update_apply, hij]⟩, g j - g i)
      left_inv := by
        rintro ⟨⟨f, hf⟩, c⟩
        refine Prod.ext (Subtype.ext (funext fun x => ?_)) ?_
        · by_cases hx : x = j
          · subst hx; simp [Function.update_apply, hij, hf]
          · simp [Function.update_apply, hij, hx]
        · simp [Function.update_apply, hij]
      right_inv := by
        intro g
        funext x
        by_cases hx : x = j
        · subst hx; simp [Function.update_apply, hij]
        · simp [Function.update_apply, hij, hx] }
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype] at h
  exact h

theorem sum_shared {n d : ℕ} (hd : 0 < d) :
    d * ∑ f : Fin n → Fin d, orderedShared f = n * ((n - 1) * d ^ n) := by
  simp_rw [shared_eq]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hi : ∀ i : Fin n,
      d * ∑ f : Fin n → Fin d, ∑ j, (if i ≠ j ∧ f i = f j then 1 else 0) = (n - 1) * d ^ n := by
    intro i
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have h0 : d * ∑ f : Fin n → Fin d, (if i ≠ i ∧ f i = f i then 1 else 0) = 0 := by simp
    rw [h0, add_zero]
    have h1 : ∀ j ∈ univ.erase i,
        d * ∑ f : Fin n → Fin d, (if i ≠ j ∧ f i = f j then 1 else 0) = d ^ n := by
      intro j hj
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp only [hij, ne_eq, not_false_eq_true, true_and]
      rw [← Finset.card_filter, mul_comm, card_eq_mul hd i j hij]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem shared_add {n d : ℕ} (f : Fin n → Fin d) :
    orderedShared f + n = ∑ c, (univ.filter fun i => f i = c).card ^ 2 := by
  rw [shared_eq]
  have h1 : ∀ i : Fin n, (∑ j, if i ≠ j ∧ f i = f j then 1 else 0) + 1 =
      (univ.filter fun j => f j = f i).card := by
    intro i
    rw [Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [ne_eq, not_true_eq_false, false_and, if_false, add_zero, if_true]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, not_false_eq_true, true_and, eq_comm]
  have h2 : ∑ i : Fin n, ((univ.filter fun j => f j = f i).card) =
      ∑ c, (univ.filter fun i => f i = c).card ^ 2 := by
    rw [← Finset.sum_fiberwise univ f (fun i => (univ.filter fun j => f j = f i).card)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      smul_eq_mul, sq]
  rw [← h2, ← Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end OMA.P_mo_258456

open OMA.S_mo_258456 OMA.P_mo_258456 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_258456.main := by
  intro d k n hd hk
  refine ⟨fun hn => ?_, fun hn f => ?_⟩
  · -- Markov's inequality on the number of ordered shared pairs
    set B := univ.filter (fun f : Fin n → Fin d => 2 * k ≤ orderedShared f)
    have hB : B.card * (2 * k) ≤ ∑ f : Fin n → Fin d, orderedShared f := by
      calc B.card * (2 * k) = B.card • (2 * k) := (smul_eq_mul _ _).symm
        _ ≤ ∑ f ∈ B, orderedShared f :=
          Finset.card_nsmul_le_sum _ _ _ fun f hf => (Finset.mem_filter.1 hf).2
        _ ≤ ∑ f : Fin n → Fin d, orderedShared f :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hsum := sum_shared (n := n) hd
    have hnn : n * n ≤ k * d := by
      have h1 := mul_self_le_mul_self (Nat.cast_nonneg n) hn
      rw [Real.mul_self_sqrt (by positivity)] at h1
      exact_mod_cast h1
    have hdn : 0 < d ^ n := pow_pos hd n
    have key : 2 * B.card < d ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have : d * (B.card * (2 * k)) ≤ 0 := by
          calc d * (B.card * (2 * k)) ≤ d * ∑ f : Fin 0 → Fin d, orderedShared f :=
                Nat.mul_le_mul_left _ hB
            _ = 0 := by rw [hsum]; simp
        have : B.card = 0 := by
          rcases Nat.eq_zero_or_pos B.card with h | h
          · exact h
          · exfalso
            have : 0 < d * (B.card * (2 * k)) := by positivity
            omega
        rw [this]; simp
      · have h3 : n * (n - 1) < k * d := by
          have : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left (by omega) hpos
          omega
        have h4 : d * (B.card * (2 * k)) ≤ n * ((n - 1) * d ^ n) := by
          rw [← hsum]; exact Nat.mul_le_mul_left _ hB
        have h5 : n * ((n - 1) * d ^ n) < k * d * d ^ n := by
          rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h3 hdn
        have h6 : (k * d) * (2 * B.card) < (k * d) * d ^ n := by
          have : (k * d) * (2 * B.card) = d * (B.card * (2 * k)) := by ring
          omega
        exact Nat.lt_of_mul_lt_mul_left h6
    have hdn' : (0 : ℝ) < (d : ℝ) ^ n := by positivity
    rw [div_lt_iff₀ hdn']
    have : (2 * B.card : ℝ) < (d : ℝ) ^ n := by exact_mod_cast key
    linarith
  · -- Cauchy–Schwarz on the birthday counts
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
      (f := fun c => ((univ.filter fun i => f i = c).card : ℝ))
    have hsumc : ∑ c : Fin d, ((univ.filter fun i => f i = c).card : ℝ) = n := by
      have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n))) (t := univ)
        (f := f) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this.symm
    have hadd : ((orderedShared f : ℕ) : ℝ) + n =
        ∑ c : Fin d, ((univ.filter fun i => f i = c).card : ℝ) ^ 2 := by
      exact_mod_cast shared_add f
    rw [hsumc, Finset.card_univ, Fintype.card_fin, ← hadd] at hcs
    have hs0 : 0 ≤ Real.sqrt (2 * k * d) := Real.sqrt_nonneg _
    have hss : Real.sqrt (2 * k * d) * Real.sqrt (2 * k * d) = 2 * k * d :=
      Real.mul_self_sqrt (by positivity)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hprod : 2 * (k : ℝ) * d ≤ n * (n - d) := by
      rw [← hss]
      exact mul_le_mul (by linarith) (by linarith) hs0 (by linarith)
    have hfin : (2 * k : ℝ) * d ≤ (orderedShared f : ℝ) * d := by nlinarith
    have : (2 * k : ℝ) ≤ orderedShared f := le_of_mul_le_mul_right hfin hdpos
    exact_mod_cast this
