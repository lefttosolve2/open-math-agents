import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1

/-!
Small prime valuations under a factorial-square divisibility hypothesis.
-/

set_option maxHeartbeats 2000000 in
theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv

  let e := (k + 1).factorial.factorization p

  have hF : (k + 1).factorial ≠ 0 :=
    Nat.factorial_ne_zero (k + 1)

  have hN : n + 1 ≠ 0 := by
    omega

  have hepos : 1 ≤ e := by
    change 1 ≤ (k + 1).factorial.factorization p
    apply (hp.pow_dvd_iff_le_factorization hF).1
    simpa only [pow_one] using
      (Nat.dvd_factorial hp.pos hpk)

  have hdvd_e : p ^ e ∣ (k + 1).factorial :=
    (hp.pow_dvd_iff_le_factorization hF).2
      (by exact le_rfl)

  have hdvd_double : p ^ (e + e) ∣ n + 1 := by
    apply dvd_trans _ hdiv
    rw [pow_add, pow_two]
    exact Nat.mul_dvd_mul hdvd_e hdvd_e

  have hdouble :
      e + e ≤ (n + 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization hN).1 hdvd_double

  have hlimit :
      (n + 1).factorization p < n + 1 :=
    Nat.factorization_lt p hN

  have hpoint :
      ∀ i : ℕ, i < k + 1 →
        (n - i).factorization p ≤
          (i + 1).factorization p := by
    intro i hi

    have hi0 : i + 1 ≠ 0 := by
      omega

    have hni0 : n - i ≠ 0 := by
      omega

    have hidvd : i + 1 ∣ (k + 1).factorial :=
      Nat.dvd_factorial (by omega) (by omega)

    have hival :
        (i + 1).factorization p ≤ e := by
      change (i + 1).factorization p ≤
        (k + 1).factorial.factorization p
      exact
        (Nat.factorization_prime_le_iff_dvd hi0 hF).2
          hidvd p hp

    by_contra! hbad

    have hd₁ :
        p ^ ((i + 1).factorization p + 1) ∣ n + 1 :=
      (hp.pow_dvd_iff_le_factorization hN).2
        (by omega)

    have hd₂ :
        p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization hni0).2
        (by omega)

    have hd₃ :
        p ^ ((i + 1).factorization p + 1) ∣
          (n + 1) - (n - i) := by
      exact Nat.dvd_sub hd₁ hd₂

    have heq : (n + 1) - (n - i) = i + 1 := by
      omega

    rw [heq] at hd₃

    have hcontr :
        (i + 1).factorization p + 1 ≤
          (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization hi0).1 hd₃

    omega

  have hprefix :
      ∀ j : ℕ, j ≤ k + 1 →
        (n.descFactorial j).factorization p ≤
          j.factorial.factorization p := by
    intro j
    induction j with
    | zero =>
        intro _
        simp
    | succ j ih =>
        intro hj

        have hsub : n - j ≠ 0 := by
          omega

        have hprod : n.descFactorial j ≠ 0 :=
          ne_of_gt
            (Nat.descFactorial_pos.mpr (by omega))

        have hterm :
            (n - j).factorization p ≤
              (j + 1).factorization p :=
          hpoint j (by omega)

        have hprev :
            (n.descFactorial j).factorization p ≤
              j.factorial.factorization p :=
          ih (by omega)

        change
          (n.descFactorial (j + 1)).factorization p ≤
            (j + 1).factorial.factorization p

        rw [Nat.descFactorial_succ, Nat.factorial_succ]
        rw [Nat.factorization_mul hsub hprod]
        rw [Nat.factorization_mul
          (Nat.succ_ne_zero j)
          (Nat.factorial_ne_zero j)]

        simp only [Finsupp.add_apply]

        change (n - j).factorization p ≤
          j.succ.factorization p at hterm

        exact Nat.add_le_add hterm hprev

  have hfall :
      (n.descFactorial (k + 1)).factorization p ≤ e :=
    hprefix (k + 1) le_rfl

  have hsubset :
      Finset.Ico 1 (e + 1) ⊆
        (Finset.Ico 1 (2 * n + 1)).filter
          (fun r : ℕ => p ^ r ≤ 2 * (n % p ^ r)) := by
    intro r hr

    obtain ⟨hrpos, hrlt⟩ := Finset.mem_Ico.mp hr

    have hrle : r ≤ e := by
      omega

    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hrpos, by omega⟩, ?_⟩

    have hdr : p ^ r ∣ n + 1 :=
      (hp.pow_dvd_iff_le_factorization hN).2
        (by omega)

    have hpdiv : p ∣ p ^ r := by
      cases r with
      | zero =>
          omega
      | succ s =>
          rw [pow_succ]
          exact Nat.dvd_mul_left p (p ^ s)

    have hpowpos : 0 < p ^ r :=
      pow_pos hp.pos r

    have hpow : 2 ≤ p ^ r :=
      le_trans hp.two_le
        (Nat.le_of_dvd hpowpos hpdiv)

    have hmod : (n + 1) % p ^ r = 0 :=
      Nat.mod_eq_zero_of_dvd hdr

    have hone : 1 % p ^ r = 1 :=
      Nat.mod_eq_of_lt (by omega)

    by_contra! hbad

    have hsmall : n % p ^ r + 1 < p ^ r := by
      omega

    rw [Nat.add_mod, hone, Nat.mod_eq_of_lt hsmall] at hmod
    omega

  calc
    (n.descFactorial (k + 1)).factorization p ≤ e :=
      hfall
    _ = (Finset.Ico 1 (e + 1)).card := by
      simp only [Nat.card_Ico, Nat.add_sub_cancel]
    _ ≤ _ := Finset.card_le_card hsubset
