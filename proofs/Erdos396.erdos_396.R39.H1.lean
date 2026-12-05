import OMAReductions.R_Erdos396_erdos_396_R39

private lemma r39_factorization_prod_pow {S : Finset ℕ} (hP : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ e p).factorization q = if q ∈ S then e q else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have haP : a.Prime := hP a (Finset.mem_insert_self a s)
    have hsP : ∀ p ∈ s, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p ^ e p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hsP p hp).ne_zero)
    rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ haP.ne_zero) hprod_ne,
      Finsupp.add_apply, Nat.Prime.factorization_pow haP, Finsupp.single_apply, ih hsP]
    by_cases hqa : a = q
    · subst hqa; simp [ha]
    · have hneq : q ≠ a := fun h => hqa h.symm
      simp [hqa, hneq]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R39.H1 := by
  classical
  intro k n hkn
  set P_le := (Finset.range (k + 1)).filter Nat.Prime
  have hP_prime : ∀ p ∈ P_le, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  let A : ℕ → ℕ := fun i => ∏ p ∈ P_le, p ^ (n - i).factorization p
  let B : ℕ → ℕ := fun i => (n - i) / A i
  have hA_ne : ∀ i, A i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hP_prime p hp).ne_zero)
  have hpart1 : ∀ i ∈ Finset.range (k + 1),
      A i ∣ n - i ∧ ∀ q : ℕ, q.Prime → q ≤ k → ¬ q ∣ B i := by
    intro i hi
    have hik : i < k + 1 := Finset.mem_range.mp hi
    have hni_ne : n - i ≠ 0 := by omega
    have hAdvd : A i ∣ n - i := by
      rw [← Nat.factorization_le_iff_dvd (hA_ne i) hni_ne]
      intro q
      dsimp only [A]
      rw [r39_factorization_prod_pow hP_prime]
      split_ifs <;> omega
    refine ⟨hAdvd, fun q hq hqk hdvd => ?_⟩
    have hqmem : q ∈ P_le := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
    have hmul : A i * B i = n - i := Nat.mul_div_cancel' hAdvd
    have hB_ne : B i ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; exact hni_ne hmul.symm
    have hfac := congrArg (fun f : ℕ →₀ ℕ => f q) (Nat.factorization_mul (hA_ne i) hB_ne)
    rw [hmul, Finsupp.add_apply] at hfac
    have hAq : (A i).factorization q = (n - i).factorization q := by
      dsimp only [A]; rw [r39_factorization_prod_pow hP_prime, if_pos hqmem]
    have hBq0 : (B i).factorization q = 0 := by omega
    have hBq_pos : 0 < (B i).factorization q := hq.factorization_pos_of_dvd hB_ne hdvd
    omega
  have hpart2 : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1), i ≠ j →
      Nat.Coprime (B i) (B j) := by
    intro i hi j hj hij
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne1
    have hqi : q ∣ B i := dvd_trans hqg (Nat.gcd_dvd_left _ _)
    have hqj : q ∣ B j := dvd_trans hqg (Nat.gcd_dvd_right _ _)
    have hq_gt : k < q := by
      by_contra hle; push_neg at hle
      exact (hpart1 i hi).2 q hq hle hqi
    have hqni : q ∣ n - i := dvd_trans hqi (Nat.div_dvd_of_dvd (hpart1 i hi).1)
    have hqnj : q ∣ n - j := dvd_trans hqj (Nat.div_dvd_of_dvd (hpart1 j hj).1)
    have hik : i < k + 1 := Finset.mem_range.mp hi
    have hjk : j < k + 1 := Finset.mem_range.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsub : (n - i) - (n - j) = j - i := by omega
      have hqd : q ∣ j - i := hsub ▸ Nat.dvd_sub hqni hqnj
      have hle : q ≤ j - i := Nat.le_of_dvd (by omega) hqd
      omega
    · have hsub : (n - j) - (n - i) = i - j := by omega
      have hqd : q ∣ i - j := hsub ▸ Nat.dvd_sub hqnj hqni
      have hle : q ≤ i - j := Nat.le_of_dvd (by omega) hqd
      omega
  refine ⟨hpart1, hpart2, ?_⟩
  have hdesc_eq : n.descFactorial (k + 1) = (∏ i ∈ Finset.range (k + 1), A i) *
      (∏ i ∈ Finset.range (k + 1), B i) := by
    rw [Nat.descFactorial_eq_prod_range, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    exact (Nat.mul_div_cancel' (hpart1 i hi).1).symm
  constructor
  · intro hdvd
    rw [hdesc_eq] at hdvd
    refine ⟨dvd_trans (dvd_mul_right _ _) hdvd, fun i hi => ?_⟩
    exact dvd_trans (Finset.dvd_prod_of_mem B hi) (dvd_trans (dvd_mul_left _ _) hdvd)
  · rintro ⟨hA_cb, hB_cb⟩
    rw [hdesc_eq]
    have hBprod_cb : (∏ i ∈ Finset.range (k + 1), B i) ∣ n.centralBinom := by
      have haux : ∀ s : Finset ℕ, s ⊆ Finset.range (k + 1) → (∏ i ∈ s, B i) ∣ n.centralBinom := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t hat ih =>
          intro hsub
          rw [Finset.prod_insert hat]
          have ha : a ∈ Finset.range (k + 1) := hsub (Finset.mem_insert_self a t)
          have ht : t ⊆ Finset.range (k + 1) := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          have hcop : Nat.Coprime (B a) (∏ i ∈ t, B i) :=
            Nat.Coprime.prod_right fun i hi => hpart2 a ha i (ht hi) (fun h => hat (h ▸ hi))
          exact hcop.mul_dvd_of_dvd_of_dvd (hB_cb a ha) (ih ht)
      exact haux _ (Finset.Subset.refl _)
    have hcop_AB : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
        Nat.Coprime (A i) (B j) := by
      intro i _ j hj
      refine Nat.Coprime.prod_left (fun p hp => ?_)
      have hpp : p.Prime := hP_prime p hp
      have hpk : p ≤ k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
      exact ((hpp.coprime_iff_not_dvd.mpr ((hpart1 j hj).2 p hpp hpk)).pow_left _)
    have hcop_all : Nat.Coprime (∏ i ∈ Finset.range (k + 1), A i)
        (∏ j ∈ Finset.range (k + 1), B j) :=
      Nat.Coprime.prod_left (fun i hi => Nat.Coprime.prod_right (fun j hj => hcop_AB i hi j hj))
    exact hcop_all.mul_dvd_of_dvd_of_dvd hA_cb hBprod_cb
