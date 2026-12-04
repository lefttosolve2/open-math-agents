import OMAStatements.S_arxiv_2408_06530

namespace OMA.P_arxiv_2408_06530

open OMA.S_arxiv_2408_06530
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2408_06530.main := by
  intro R _ p hp _ h g e ℓ
  dsimp only
  let I : Ideal R := Ideal.span (Set.range g)
  let q : ℕ := p ^ e
  have hq_pos : 0 < q := pow_pos hp.pos e
  constructor
  · -- I ^ (ℓ * q + h * (q - 1) + 1) ≤ frobeniusPower (I ^ (ℓ + 1)) q
    let N : ℕ := ℓ * q + h * (q - 1) + 1
    -- I ^ N is spanned by products ∏ i, g i ^ c i with ∑ i, c i = N!
    have hpow_le : ∀ n : ℕ, I ^ n ≤
        Ideal.span {x : R | ∃ c : Fin h → ℕ, (∑ i, c i) = n ∧ x = ∏ i, g i ^ c i} := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
        exact Ideal.subset_span ⟨0, by simp, by simp⟩
      | succ n ih =>
        rw [pow_succ, Ideal.mul_le]
        intro a ha b hb
        have ha' := ih ha
        refine Submodule.span_induction (p := fun u _ => u * b ∈ _) ?_ ?_ ?_ ?_ ha'
        · rintro _ ⟨c, hc, rfl⟩
          refine Submodule.span_induction (p := fun v _ => (∏ i, g i ^ c i) * v ∈ _)
            ?_ ?_ ?_ ?_ hb
          · rintro _ ⟨i, rfl⟩
            let c' : Fin h → ℕ := Function.update c i (c i + 1)
            have hsum : (∑ j, c' j) = n + 1 := by
              rw [← hc]
              have h1 : ∑ j : Fin h, c' j = (∑ j ∈ Finset.univ.erase i, c' j) + c' i :=
                (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
              have h2 : ∑ j : Fin h, c j = (∑ j ∈ Finset.univ.erase i, c j) + c i :=
                (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
              rw [h1, h2]
              have herase : ∑ j ∈ Finset.univ.erase i, c' j = ∑ j ∈ Finset.univ.erase i, c j :=
                Finset.sum_congr rfl fun j hj =>
                  Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
              rw [herase, show c' i = c i + 1 from Function.update_self i _ c]
              omega
            have hprod : (∏ j, g j ^ c j) * g i = ∏ j, g j ^ c' j := by
              have h1 : ∏ j : Fin h, g j ^ c' j =
                  (∏ j ∈ Finset.univ.erase i, g j ^ c' j) * g i ^ c' i :=
                (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
              have h2 : ∏ j : Fin h, g j ^ c j =
                  (∏ j ∈ Finset.univ.erase i, g j ^ c j) * g i ^ c i :=
                (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
              rw [h1, h2]
              have herase : ∏ j ∈ Finset.univ.erase i, g j ^ c' j =
                  ∏ j ∈ Finset.univ.erase i, g j ^ c j :=
                Finset.prod_congr rfl fun j hj => by
                  dsimp only [c']
                  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
              rw [herase, show c' i = c i + 1 from Function.update_self i _ c, pow_succ]
              ring
            rw [hprod]
            exact Ideal.subset_span ⟨c', hsum, rfl⟩
          · rw [mul_zero]; exact Ideal.zero_mem _
          · intro u v _ _ hu hv; rw [mul_add]; exact Ideal.add_mem _ hu hv
          · intro r u _ hu
            rw [smul_eq_mul, ← mul_assoc, mul_comm _ r, mul_assoc]
            exact Ideal.mul_mem_left _ r hu
        · rw [zero_mul]; exact Ideal.zero_mem _
        · intro u v _ _ hu hv; rw [add_mul]; exact Ideal.add_mem _ hu hv
        · intro r u _ hu
          rw [smul_eq_mul, mul_assoc]
          exact Ideal.mul_mem_left _ r hu
    refine (hpow_le N).trans (Ideal.span_le.mpr ?_)
    rintro _ ⟨c, hc, rfl⟩
    let a : Fin h → ℕ := fun i => c i / q
    let r : Fin h → ℕ := fun i => c i % q
    have hr_le : ∀ i, r i ≤ q - 1 := fun i => by
      dsimp only [r]
      have := Nat.mod_lt (c i) hq_pos
      omega
    have hsum_r : (∑ i : Fin h, r i) ≤ h * (q - 1) := by
      calc (∑ i : Fin h, r i) ≤ ∑ _i : Fin h, (q - 1) := Finset.sum_le_sum fun i _ => hr_le i
        _ = h * (q - 1) := by simp
    have hdecomp : ∀ i, c i = q * a i + r i := fun i => (Nat.div_add_mod (c i) q).symm
    have hsum_decomp : q * (∑ i : Fin h, a i) + (∑ i : Fin h, r i) = N := by
      rw [← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (hdecomp i).symm
    have ha_ge : ℓ + 1 ≤ ∑ i : Fin h, a i := by
      dsimp only [N] at hsum_decomp
      by_contra hlt
      have hle : (∑ i : Fin h, a i) ≤ ℓ := by omega
      have hmul : q * (∑ i : Fin h, a i) ≤ ℓ * q := by
        rw [mul_comm q]
        exact Nat.mul_le_mul_right q hle
      omega
    have hprod_split : (∏ i : Fin h, g i ^ c i) =
        (∏ i : Fin h, g i ^ r i) * (∏ i : Fin h, g i ^ a i) ^ q := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hdecomp i, mul_comm q (a i), pow_add, pow_mul, mul_comm (g i ^ r i)]
    have hbase_mem : (∏ i : Fin h, g i ^ a i) ∈ I ^ (ℓ + 1) := by
      have hpow_mem : (∏ i : Fin h, g i ^ a i) ∈ I ^ (∑ i : Fin h, a i) := by
        have hgen : ∀ i : Fin h, g i ^ a i ∈ I ^ a i := fun i =>
          Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) (a i)
        have hprod := Ideal.prod_mem_prod (s := Finset.univ) (fun i _ => hgen i)
        rwa [Finset.prod_pow_eq_pow_sum] at hprod
      exact Ideal.pow_le_pow_right ha_ge hpow_mem
    rw [hprod_split]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨∏ i, g i ^ a i, hbase_mem, rfl⟩)
  · -- frobeniusPower (I ^ (ℓ + 1)) q ≤ I ^ ((ℓ + 1) * q)
    rw [frobeniusPower, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [pow_mul]
    exact Ideal.pow_mem_pow hx q

end OMA.P_arxiv_2408_06530

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06530.main :=
  OMA.P_arxiv_2408_06530.solution
