import OMAStatements.S_oeis_a091529

namespace OMA.P_oeis_a091529

open OMA.S_oeis_a091529 Finset Filter Topology

theorem prod_dvd_fact (s : Finset ℕ) (k : ℕ) (h : ∀ x ∈ s, 1 ≤ x ∧ x ≤ k) :
    (∏ x ∈ s, x) ∣ k.factorial := by
  rw [← Finset.prod_Ico_id_eq_factorial]
  apply Finset.prod_dvd_prod_of_subset
  intro x hx
  have := h x hx
  simp only [Finset.mem_Ico]
  omega

theorem pair_dvd (x y k : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hxk : x ≤ k) (hyk : y ≤ k)
    (hxy : x ≠ y) : x * y ∣ k.factorial := by
  have h := prod_dvd_fact {x, y} k (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> omega)
  rwa [Finset.prod_pair hxy] at h

theorem tri_dvd (x y z k : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hxk : x ≤ k)
    (hyk : y ≤ k) (hzk : z ≤ k) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    x * y * z ∣ k.factorial := by
  have h := prod_dvd_fact {x, y, z} k (by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> omega)
  rw [Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz] at h
  rwa [mul_assoc]

theorem dvd_fact_div (d j k : ℕ) (h : j * d ∣ k.factorial) : d ∣ k.factorial / j :=
  Nat.dvd_div_of_mul_dvd h

theorem summand_dvd (a b n k j : ℕ) (hab : n + 1 = a * b) (ha : 3 ≤ a) (hlt : a < b)
    (hkn : k ≤ n) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    n + 1 ∣ (k.factorial / j) * (n - k).factorial := by
  have h3b : 3 * b ≤ a * b := Nat.mul_le_mul_right b ha
  rw [hab]
  rcases le_or_gt b (n - k) with h1 | h1
  · have hs : a * b ∣ (n - k).factorial := pair_dvd a b (n - k) (by omega) (by omega)
      (by omega) h1 (by omega)
    exact Dvd.dvd.mul_left hs _
  · rcases le_or_gt a (n - k) with h2 | h2
    · have ha' : a ∣ (n - k).factorial := Nat.dvd_factorial (by omega) h2
      have hk2 : 2 * b ≤ k := by omega
      have hb' : b ∣ k.factorial / j := by
        apply dvd_fact_div
        by_cases hjb : j = b
        · subst hjb
          have h2b := pair_dvd j (2 * j) k (by omega) (by omega) (by omega) hk2 (by omega)
          exact Dvd.dvd.trans (Dvd.intro 2 (by ring)) h2b
        · exact pair_dvd j b k hj1 (by omega) hjk (by omega) hjb
      rw [mul_comm a b]
      exact Nat.mul_dvd_mul hb' ha'
    · have hk2 : 2 * b + 1 ≤ k := by omega
      have hab' : a * b ∣ k.factorial / j := by
        apply dvd_fact_div
        by_cases hja : j = a
        · subst hja
          by_cases h2 : 2 * j = b
          · have h3 := tri_dvd j b (2 * b) k (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            exact Dvd.dvd.trans ⟨4, by rw [← h2]; ring⟩ h3
          · have h3 := tri_dvd j b (2 * j) k (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            exact Dvd.dvd.trans ⟨2, by ring⟩ h3
        · by_cases hjb : j = b
          · subst hjb
            have h3 := tri_dvd a j (2 * j) k (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega)
            exact Dvd.dvd.trans ⟨2, by ring⟩ h3
          · have h3 := tri_dvd a b j k (by omega) (by omega) hj1 (by omega) (by omega) hjk
              (by omega) (Ne.symm hja) (Ne.symm hjb)
            exact Dvd.dvd.trans ⟨1, by ring⟩ h3
      exact Dvd.dvd.mul_right hab' _

theorem residue_eq_zero (n a b : ℕ) (hab : n + 1 = a * b) (ha : 3 ≤ a) (hlt : a < b) :
    residue n = 0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro k hk
  apply Finset.dvd_sum
  intro j hj
  simp only [Finset.mem_Icc] at hk hj
  exact summand_dvd a b n k j hab ha hlt hk.2 hj.1 hj.2

theorem exists_split (m : ℕ) (h16 : 16 < m) (hp : ¬ m.Prime)
    (h2p : ∀ p, p.Prime → m ≠ 2 * p) (hsq : ∀ p, p.Prime → m ≠ p * p) :
    ∃ a b, m = a * b ∧ 3 ≤ a ∧ a < b := by
  have hm0 : 0 < m := by omega
  have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq_le : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hp
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  generalize m.minFac = p at hpp hsq_le hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hp2 := hpp.two_le
  have hpc : p ≤ c := by
    have h1 : p * p ≤ p * c := by
      rw [← hc]; nlinarith
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  by_cases hp3 : 3 ≤ p
  · refine ⟨p, c, hc, hp3, ?_⟩
    rcases Nat.lt_or_eq_of_le hpc with h | h
    · exact h
    · exact absurd (by rw [hc, ← h]) (hsq p hpp)
  · have hpm : p = 2 := by omega
    subst hpm
    have hcnp : ¬ c.Prime := fun hcp => h2p c hcp hc
    have hc0 : 0 < c := by omega
    have hqp : c.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_le : c.minFac ^ 2 ≤ c := Nat.minFac_sq_le_self hc0 hcnp
    have hdvd2 : c.minFac ∣ c := Nat.minFac_dvd c
    generalize c.minFac = q at hqp hq_le hdvd2
    obtain ⟨r, hr⟩ := hdvd2
    have hq2 := hqp.two_le
    have hqr : q ≤ r := by
      have h1 : q * q ≤ q * r := by
        rw [← hr]; nlinarith
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    by_cases hq3 : 3 ≤ q
    · refine ⟨q, 2 * r, ?_, hq3, by omega⟩
      rw [hc, hr]; ring
    · have hqm : q = 2 := by omega
      subst hqm
      refine ⟨4, r, ?_, by norm_num, by omega⟩
      rw [hc, hr]; ring

theorem exceptional (n : ℕ) (hres : residue n ≠ 0) :
    (n + 1).Prime ∨ (∃ p, p.Prime ∧ n + 1 = 2 * p) ∨ (∃ p, p.Prime ∧ n + 1 = p * p) ∨
      n + 1 ≤ 16 := by
  by_contra hcon
  have h1 : ¬ (n + 1).Prime := fun h => hcon (Or.inl h)
  have h2 : ∀ p, p.Prime → n + 1 ≠ 2 * p := fun p hp h => hcon (Or.inr (Or.inl ⟨p, hp, h⟩))
  have h3 : ∀ p, p.Prime → n + 1 ≠ p * p :=
    fun p hp h => hcon (Or.inr (Or.inr (Or.inl ⟨p, hp, h⟩)))
  have h4 : 16 < n + 1 := by
    by_contra h
    exact hcon (Or.inr (Or.inr (Or.inr (by omega))))
  obtain ⟨a, b, hab, ha, hlt⟩ := exists_split (n + 1) h4 h1 h2 h3
  exact hres (residue_eq_zero n a b hab ha hlt)

theorem card_bound (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
      3 * Nat.primeCounting (N + 1) + 16 := by
  classical
  set A := (Finset.Icc 1 N).filter (fun n => (n + 1).Prime)
  set B := (Finset.Icc 1 N).filter (fun n => ∃ p, p.Prime ∧ n + 1 = 2 * p)
  set C := (Finset.Icc 1 N).filter (fun n => ∃ p, p.Prime ∧ n + 1 = p * p)
  set D := (Finset.Icc 1 N).filter (fun n => n + 1 ≤ 16)
  have hsub : (Finset.Icc 1 N).filter (fun n => residue n ≠ 0) ⊆ A ∪ B ∪ C ∪ D := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    have he := exceptional n hn.2
    simp only [A, B, C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    rcases he with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hn.1, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hn.1, h⟩))
    · exact Or.inl (Or.inr ⟨hn.1, h⟩)
    · exact Or.inr ⟨hn.1, h⟩
  have hA : A.card ≤ Nat.primeCounting (N + 1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n => n + 1)
    · intro n hn
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_coe, Nat.mem_primesLE]
      exact ⟨by omega, hn.2⟩
    · intro x _ y _ hxy
      simp only at hxy
      omega
  have hB : B.card ≤ Nat.primeCounting (N + 1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n => (n + 1) / 2)
    · intro n hn
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, hnN⟩, p, hp, hnp⟩ := hn
      simp only [Finset.mem_coe, Nat.mem_primesLE]
      rw [hnp, Nat.mul_div_cancel_left p (by norm_num)]
      exact ⟨by omega, hp⟩
    · intro x hx y hy hxy
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      obtain ⟨_, p, _, hxp⟩ := hx
      obtain ⟨_, q, _, hyq⟩ := hy
      simp only at hxy
      rw [hxp, hyq, Nat.mul_div_cancel_left p (by norm_num),
        Nat.mul_div_cancel_left q (by norm_num)] at hxy
      omega
  have hC : C.card ≤ Nat.primeCounting (N + 1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card_of_injOn (fun n => Nat.sqrt (n + 1))
    · intro n hn
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨_, hnN⟩, p, hp, hnp⟩ := hn
      simp only [Finset.mem_coe, Nat.mem_primesLE]
      rw [hnp, Nat.sqrt_eq]
      have : p ≤ p * p := Nat.le_mul_self p
      exact ⟨by omega, hp⟩
    · intro x hx y hy hxy
      simp only [C, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
      obtain ⟨_, p, _, hxp⟩ := hx
      obtain ⟨_, q, _, hyq⟩ := hy
      simp only at hxy
      rw [hxp, hyq, Nat.sqrt_eq, Nat.sqrt_eq] at hxy
      subst hxy
      omega
  have hD : D.card ≤ 16 := by
    have hDsub : D ⊆ Finset.Icc 1 16 := by
      intro n hn
      simp only [D, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      omega
    calc D.card ≤ (Finset.Icc 1 16).card := Finset.card_le_card hDsub
      _ = 16 := by simp
  calc ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card
      ≤ (A ∪ B ∪ C ∪ D).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card + C.card + D.card := by
      refine le_trans (Finset.card_union_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (Finset.card_union_le _ _) ?_) _
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 3 * Nat.primeCounting (N + 1) + 16 := by omega

theorem tendsto_log_succ :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem pi_div_tendsto :
    Tendsto (fun N : ℕ => (Nat.primeCounting (N + 1) : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hev := (tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hg : Tendsto (fun N : ℕ => 2 * (Real.log 4 + 1) / Real.log ((N : ℝ) + 1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds tendsto_log_succ
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) _ hg
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hfl : ⌊(N : ℝ) + 1⌋₊ = N + 1 := by
    have := Nat.floor_natCast (R := ℝ) (N + 1)
    push_cast at this
    exact this
  rw [hfl] at hN
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 < Real.log ((N : ℝ) + 1) := Real.log_pos (by linarith)
  have hNpos : (0 : ℝ) < N := by linarith
  have hc : 0 < Real.log 4 + 1 := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  rw [div_le_div_iff₀ hNpos hlog]
  have h2 : (Nat.primeCounting (N + 1) : ℝ) * Real.log ((N : ℝ) + 1) ≤
      (Real.log 4 + 1) * ((N : ℝ) + 1) := by
    rw [le_div_iff₀ hlog] at hN
    exact hN
  nlinarith

end OMA.P_oeis_a091529

open OMA.P_oeis_a091529 in
theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main := by
  have hlim : Filter.Tendsto (fun N : ℕ => 3 * ((Nat.primeCounting (N + 1) : ℝ) / (N : ℝ)) +
      16 / (N : ℝ)) Filter.atTop (nhds 0) := by
    have h1 := pi_div_tendsto.const_mul 3
    have h2 : Filter.Tendsto (fun N : ℕ => (16 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat 16
    simpa using h1.add h2
  apply squeeze_zero (fun N => by positivity) _ hlim
  intro N
  have hc := card_bound N
  have hc' : (((Finset.Icc 1 N).filter (fun n => OMA.S_oeis_a091529.residue n ≠ 0)).card : ℝ) ≤
      3 * (Nat.primeCounting (N + 1) : ℝ) + 16 := by exact_mod_cast hc
  rw [mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right hc' (Nat.cast_nonneg N)
