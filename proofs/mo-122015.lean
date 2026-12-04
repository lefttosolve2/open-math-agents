import OMAStatements.S_mo_122015
import Mathlib

/-!
If a nontrivial element of N fixes a point, it is conjugate to a nontrivial power of a branch
generator of prime order, so that generator dies in G ⧸ N. The product relation and the
coprimality of 2, 3, 7 then kill all three generators in G ⧸ N, so N contains a generating set
and N = ⊤.
-/

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ hM N _ hN x g hg hgx
  by_contra hg1
  obtain ⟨t, i, k, hk0, hki, rfl⟩ := hM.stabilizer x g hgx hg1
  apply hN
  have key : ∀ (y : G ⧸ N) (m n : ℕ), Nat.Coprime m n → y ^ m = 1 → y ^ n = 1 → y = 1 := by
    intro y m n hc hm hn
    have h1 : orderOf y ∣ Nat.gcd m n :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
    rwa [hc.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h1
  have hpowG : ∀ j : Fin 3, hM.inertia j ^ OMA.S_mo_122015.branchOrder j = 1 := by
    intro j
    rw [← hM.inertia_order j]
    exact pow_orderOf_eq_one _
  have hpowQ : ∀ j : Fin 3,
      ((hM.inertia j : G) : G ⧸ N) ^ OMA.S_mo_122015.branchOrder j = 1 := by
    intro j
    rw [← QuotientGroup.mk_pow, hpowG j, QuotientGroup.mk_one]
  have hmem : hM.inertia i ^ k ∈ N := by
    have := ‹N.Normal›.conj_mem _ hg t⁻¹
    simpa [mul_assoc] using this
  have hprime : ∀ j : Fin 3, (OMA.S_mo_122015.branchOrder j).Prime := by decide
  have hi : ((hM.inertia i : G) : G ⧸ N) = 1 := by
    apply key _ (OMA.S_mo_122015.branchOrder i) k
      (Nat.coprime_of_lt_prime hk0.ne' hki (hprime i)) (hpowQ i)
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hmem
  set a : G ⧸ N := ((hM.inertia 0 : G) : G ⧸ N) with ha_def
  set b : G ⧸ N := ((hM.inertia 1 : G) : G ⧸ N) with hb_def
  set c : G ⧸ N := ((hM.inertia 2 : G) : G ⧸ N) with hc_def
  have ha2 : a ^ 2 = 1 := hpowQ 0
  have hb3 : b ^ 3 = 1 := hpowQ 1
  have hc7 : c ^ 7 = 1 := hpowQ 2
  have habc : a * b * c = 1 := by
    rw [ha_def, hb_def, hc_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      hM.inertia_product, QuotientGroup.mk_one]
  have hall : a = 1 ∧ b = 1 ∧ c = 1 := by
    have hone : a = 1 ∨ b = 1 ∨ c = 1 := by
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    rcases hone with h | h | h
    · rw [h, one_mul] at habc
      have hcb : c = b⁻¹ := eq_inv_of_mul_eq_one_right habc
      have hc3 : c ^ 3 = 1 := by rw [hcb, inv_pow, hb3, inv_one]
      have hc1 : c = 1 := key c 3 7 (by norm_num) hc3 hc7
      refine ⟨h, ?_, hc1⟩
      rw [hc1, mul_one] at habc
      exact habc
    · rw [h, mul_one] at habc
      have hca : c = a⁻¹ := eq_inv_of_mul_eq_one_right habc
      have hc2 : c ^ 2 = 1 := by rw [hca, inv_pow, ha2, inv_one]
      have hc1 : c = 1 := key c 2 7 (by norm_num) hc2 hc7
      refine ⟨?_, h, hc1⟩
      rw [hc1, mul_one] at habc
      exact habc
    · rw [h, mul_one] at habc
      have hba : b = a⁻¹ := eq_inv_of_mul_eq_one_right habc
      have hb2 : b ^ 2 = 1 := by rw [hba, inv_pow, ha2, inv_one]
      have hb1 : b = 1 := key b 2 3 (by norm_num) hb2 hb3
      refine ⟨?_, hb1, h⟩
      rw [hb1, mul_one] at habc
      exact habc
  have hsub : Set.range hM.inertia ⊆ (N : Set G) := by
    rintro _ ⟨j, rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    fin_cases j
    · exact hall.1
    · exact hall.2.1
    · exact hall.2.2
  rw [eq_top_iff, ← hM.generates]
  exact (Subgroup.closure_le N).mpr hsub
