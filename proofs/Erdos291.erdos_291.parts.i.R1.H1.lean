import OMAReductions.R_Erdos291_erdos_291_parts_i_R1

-- Credit: @Oceanswave
/-! Steinerberger's base-`p` leading-digit harmonic congruence theorem
(`Erdos291.erdos_291.parts.i.R1.H1`). -/

open scoped Classical

private lemma prime_pow_dvd_lcm_iff {s : Finset ℕ} (hs : ∀ x ∈ s, x ≠ 0)
    {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    p ^ m ∣ s.lcm (fun x => x) → ∃ x ∈ s, p ^ m ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.lcm_empty] at h
    have hle := Nat.le_of_dvd (by omega) h
    have h2 : 2 ≤ p ^ m := (hp.two_le).trans (Nat.le_self_pow (by omega) p)
    omega
  | @insert a t hat ih =>
    intro h
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a t)
    have ht0 : ∀ x ∈ t, x ≠ 0 := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have htlcm0 : t.lcm (fun x => x) ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨x, hx, hx0⟩ := h0
      exact ht0 x hx hx0
    rw [Finset.lcm_insert] at h
    have hlcm0 : Nat.lcm a (t.lcm (fun x => x)) ≠ 0 := Nat.lcm_ne_zero ha0 htlcm0
    have hle : m ≤ (Nat.lcm a (t.lcm (fun x => x))).factorization p :=
      (hp.pow_dvd_iff_le_factorization hlcm0).mp h
    rw [Nat.factorization_lcm ha0 htlcm0, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨x, hx, hxdvd⟩ := ih ht0 ((hp.pow_dvd_iff_le_factorization htlcm0).mpr h2)
      exact ⟨x, Finset.mem_insert_of_mem hx, hxdvd⟩

private lemma gcd_a_L_eq_one {n : ℕ} (hn1 : 1 ≤ n)
    (hdig : ∀ p : ℕ, p.Prime → p ≤ n →
      let d := n / p ^ Nat.log p n
      ¬ (p ∣ ∑ j ∈ Finset.Icc 1 d, d.factorial / j)) :
    Nat.gcd (Erdos291.a n) (Erdos291.L n) = 1 := by
  by_contra hne1
  let p := (Nat.gcd (Erdos291.a n) (Erdos291.L n)).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hp_gcd : p ∣ Nat.gcd (Erdos291.a n) (Erdos291.L n) := Nat.minFac_dvd _
  have hp_a : p ∣ Erdos291.a n := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
  have hp_L : p ∣ Erdos291.L n := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
  have hIcc_ne0 : ∀ x ∈ Finset.Icc 1 n, x ≠ 0 := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    omega
  have hp_le_n : p ≤ n := by
    have hp1 : p ^ 1 ∣ Erdos291.L n := by simpa using hp_L
    obtain ⟨k, hk, hpk⟩ := prime_pow_dvd_lcm_iff hIcc_ne0 hp (by omega) hp1
    rw [Finset.mem_Icc] at hk
    exact (Nat.le_of_dvd (by omega) (by simpa using hpk)).trans hk.2
  let e := Nat.log p n
  let d := n / p ^ e
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p (by omega)
  have hlt_pe1 : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp.one_lt n
  have hd_ge1 : 1 ≤ d := (Nat.le_div_iff_mul_le hpe_pos).mpr (by simpa using hpe_le)
  have hd_lt_p : d < p := by
    rw [Nat.div_lt_iff_lt_mul hpe_pos, ← pow_succ']
    exact hlt_pe1
  have hpe_dvd_L : p ^ e ∣ Erdos291.L n := by
    unfold Erdos291.L
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hpe_pos, hpe_le⟩)
  have hL_ne0 : Erdos291.L n ≠ 0 := by
    intro h0
    unfold Erdos291.L at h0
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨x, hx, hx0⟩ := h0
    exact hIcc_ne0 x hx hx0
  have hnot_pe1_dvd_L : ¬ (p ^ (e + 1) ∣ Erdos291.L n) := by
    intro h
    obtain ⟨k, hk, hkdvd⟩ := prime_pow_dvd_lcm_iff hIcc_ne0 hp (by omega) h
    rw [Finset.mem_Icc] at hk
    have hle := Nat.le_of_dvd (by omega) hkdvd
    omega
  let M := Erdos291.L n / p ^ e
  have hM_mul : M * p ^ e = Erdos291.L n := Nat.div_mul_cancel hpe_dvd_L
  have hp_not_dvd_M : ¬ (p ∣ M) := by
    intro ⟨q, hq⟩
    apply hnot_pe1_dvd_L
    refine ⟨q, ?_⟩
    rw [← hM_mul, hq, pow_succ']
    ring
  have hL_fac : (Erdos291.L n).factorization p = e := by
    have hge : e ≤ (Erdos291.L n).factorization p :=
      (hp.pow_dvd_iff_le_factorization hL_ne0).mp hpe_dvd_L
    have hlt : ¬ (e + 1 ≤ (Erdos291.L n).factorization p) := fun h =>
      hnot_pe1_dvd_L ((hp.pow_dvd_iff_le_factorization hL_ne0).mpr h)
    omega
  have hsplit : Erdos291.a n =
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), Erdos291.L n / k) +
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (p ^ e ∣ k)), Erdos291.L n / k) := by
    unfold Erdos291.a
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => p ^ e ∣ k) _).symm
  have hsecond_dvd : p ∣ ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (p ^ e ∣ k)), Erdos291.L n / k := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hk1, hkn⟩, hnot_dvd⟩ := hk
    have hk_dvd_L : k ∣ Erdos291.L n := by
      unfold Erdos291.L
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
    have hkmul : k * (Erdos291.L n / k) = Erdos291.L n := Nat.mul_div_cancel' hk_dvd_L
    have hq_ne0 : Erdos291.L n / k ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hkmul
      exact hL_ne0 hkmul.symm
    have hfac_sum : k.factorization p + (Erdos291.L n / k).factorization p = e := by
      rw [← hL_fac]
      conv_rhs => rw [← hkmul]
      rw [Nat.factorization_mul (by omega) hq_ne0, Finsupp.add_apply]
    have hk_fac_lt : k.factorization p < e := by
      by_contra hge
      exact hnot_dvd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
    have hq_fac_pos : 1 ≤ (Erdos291.L n / k).factorization p := by omega
    have h1 := (hp.pow_dvd_iff_le_factorization hq_ne0).mpr hq_fac_pos
    simpa using h1
  have hfirst_eq :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => p ^ e ∣ k), Erdos291.L n / k) =
      ∑ j ∈ Finset.Icc 1 d, M / j := by
    refine Finset.sum_bij' (fun k _ => k / p ^ e) (fun j _ => j * p ^ e) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨hk1, hkn⟩, ⟨j, hj⟩⟩ := hk
      rw [Finset.mem_Icc]
      have hj_eq : k / p ^ e = j := by rw [hj, mul_comm, Nat.mul_div_cancel _ hpe_pos]
      rw [hj_eq]
      have hj1 : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        rw [this, mul_zero] at hj
        omega
      have hjd : j ≤ d := (Nat.le_div_iff_mul_le hpe_pos).mpr (by rw [mul_comm, ← hj]; exact hkn)
      exact ⟨hj1, hjd⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hj_le : j * p ^ e ≤ n :=
        (Nat.mul_le_mul_right (p ^ e) hj.2).trans (Nat.div_mul_le_self n (p ^ e))
      have hj1 : 1 ≤ j * p ^ e := Nat.mul_pos (by omega) hpe_pos
      exact ⟨⟨hj1, hj_le⟩, ⟨j, by ring⟩⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Nat.div_mul_cancel hk.2
    · intro j _
      exact Nat.mul_div_cancel j hpe_pos
    · intro k hk
      rw [Finset.mem_filter] at hk
      obtain ⟨j, hj⟩ := hk.2
      have hj_eq : k / p ^ e = j := by rw [hj, mul_comm, Nat.mul_div_cancel _ hpe_pos]
      rw [hj_eq, hj, ← hM_mul, mul_comm (p ^ e) j, Nat.mul_div_mul_right M j hpe_pos]
  have hmul_sum :
      d.factorial * (∑ j ∈ Finset.Icc 1 d, M / j) =
      M * (∑ j ∈ Finset.Icc 1 d, d.factorial / j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hj_pos : 0 < j := by omega
    have hj_dvd_fac : j ∣ d.factorial := Nat.dvd_factorial hj_pos hj.2
    have hjp_le : j * p ^ e ≤ n :=
      (Nat.mul_le_mul_right (p ^ e) hj.2).trans (Nat.div_mul_le_self n (p ^ e))
    have hjp_dvd : j * p ^ e ∣ M * p ^ e := by
      rw [hM_mul]
      unfold Erdos291.L
      exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos hj_pos hpe_pos, hjp_le⟩)
    have hj_dvd_M : j ∣ M := (Nat.mul_dvd_mul_iff_right hpe_pos).mp hjp_dvd
    apply Nat.eq_of_mul_eq_mul_left hj_pos
    calc
      j * (d.factorial * (M / j)) = d.factorial * (j * (M / j)) := by ring
      _ = d.factorial * M := by rw [Nat.mul_div_cancel' hj_dvd_M]
      _ = M * (j * (d.factorial / j)) := by rw [Nat.mul_div_cancel' hj_dvd_fac]; ring
      _ = j * (M * (d.factorial / j)) := by ring
  have hpdvd_prod : p ∣ M * (∑ j ∈ Finset.Icc 1 d, d.factorial / j) := by
    have h1 : p ∣ d.factorial * Erdos291.a n := dvd_mul_of_dvd_right hp_a _
    rw [hsplit, hfirst_eq, mul_add, hmul_sum] at h1
    have h2 : p ∣ d.factorial * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ (p ^ e ∣ k)), Erdos291.L n / k :=
      dvd_mul_of_dvd_right hsecond_dvd _
    exact (Nat.dvd_add_left h2).mp h1
  rcases hp.dvd_mul.mp hpdvd_prod with hM | hsum
  · exact hp_not_dvd_M hM
  · exact hdig p hp hp_le_n hsum

theorem OMA.solution : OMA.R_Erdos291_erdos_291_parts_i_R1.H1 := by
  intro h2
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hn1, hdig⟩ := h2 (N + 1)
  exact ⟨n, gcd_a_L_eq_one hn1 hdig, by omega⟩
