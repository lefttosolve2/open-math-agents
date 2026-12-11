import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3

/-!
# Proof of Erdos677.erdos_677.R2.H2.R3.H1 (Interval-LCM reflection lemma)

If `n + k < t` and `t ∣ Finset.lcmInterval n k`, then for every prime power `p ^ e ∣ t`
(with `e > 0`), `p ^ e` divides some `x ∈ (n, n + k]`. Its reflection `t - x` lies in
`(t - n - k - 1, t - n - 1]` and is also divisible by `p ^ e`, so `p ^ e` divides
`Finset.lcmInterval (t - n - k - 1) k`. Since this holds for every prime power dividing `t`,
`t ∣ Finset.lcmInterval (t - n - k - 1) k`.
-/

private lemma prime_pow_dvd_lcm_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (s : Finset ℕ) (hs : ∀ x ∈ s, x ≠ 0) (hdvd : p ^ e ∣ s.lcm id) :
    ∃ x ∈ s, p ^ e ∣ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hle : p ^ e ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd
    have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
    omega
  | @insert a s ha ih =>
    rw [Finset.lcm_insert] at hdvd
    have ha0 : a ≠ 0 := hs a (Finset.mem_insert_self a s)
    have hs0 : s.lcm id ≠ 0 :=
      Finset.lcm_ne_zero_iff.mpr fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hlcm0 : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
    have hle : e ≤ (Nat.lcm a (s.lcm id)).factorization p :=
      (hp.pow_dvd_iff_le_factorization hlcm0).mp hdvd
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
        ((hp.pow_dvd_iff_le_factorization hs0).mpr h2)
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private lemma lcmInterval_ne_zero (m k : ℕ) : Finset.lcmInterval m k ≠ 0 := by
  apply Finset.lcm_ne_zero_iff.mpr
  intro x hx
  have hx' := (Finset.mem_Ioc.mp hx).1
  change x ≠ 0
  omega

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R3.H1 := by
  intro t n k hlt hdvd
  have ht0 : t ≠ 0 := by omega
  have hL1 : Finset.lcmInterval n k ≠ 0 := lcmInterval_ne_zero n k
  have hL2 : Finset.lcmInterval (t - n - k - 1) k ≠ 0 := lcmInterval_ne_zero (t - n - k - 1) k
  rw [← Nat.factorization_prime_le_iff_dvd ht0 hL2]
  intro p hp
  set e := t.factorization p
  by_cases he : e = 0
  · rw [he]
    exact Nat.zero_le _
  · have he_pos : 0 < e := Nat.pos_of_ne_zero he
    have hpe_t : p ^ e ∣ t := Nat.ordProj_dvd t p
    have hpe_L1 : p ^ e ∣ (Finset.Ioc n (n + k)).lcm id := hpe_t.trans hdvd
    obtain ⟨x, hx_mem, hpe_x⟩ := prime_pow_dvd_lcm_iff hp he_pos (Finset.Ioc n (n + k))
      (fun y hy => by have := (Finset.mem_Ioc.mp hy).1; omega) hpe_L1
    obtain ⟨hxn, hxk⟩ := Finset.mem_Ioc.mp hx_mem
    have hpe_sub : p ^ e ∣ t - x := Nat.dvd_sub hpe_t hpe_x
    have hmem2 : t - x ∈ Finset.Ioc (t - n - k - 1) (t - n - k - 1 + k) := by
      rw [Finset.mem_Ioc]
      omega
    have hsub_L2 : t - x ∣ Finset.lcmInterval (t - n - k - 1) k :=
      Finset.dvd_lcm (f := id) hmem2
    exact (hp.pow_dvd_iff_le_factorization hL2).mp (hpe_sub.trans hsub_L2)
