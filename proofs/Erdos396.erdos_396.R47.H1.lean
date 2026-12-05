import OMAReductions.R_Erdos396_erdos_396_R47

private lemma fact_le_diff_of_le {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : b < a) (hfac : a.factorization p ≤ b.factorization p) :
    a.factorization p ≤ (a - b).factorization p := by
  have hsub_ne : a - b ≠ 0 := by omega
  set v := a.factorization p
  have hva : p ^ v ∣ a := Nat.ordProj_dvd a p
  have hvb : p ^ v ∣ b := (Nat.pow_dvd_pow p hfac).trans (Nat.ordProj_dvd b p)
  have hvsub : p ^ v ∣ a - b := Nat.dvd_sub hva hvb
  exact (Nat.Prime.pow_dvd_iff_le_factorization hp hsub_ne).mp hvsub

private lemma fact_le_diff_of_ge {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a < b) (hfac : a.factorization p ≤ b.factorization p) :
    a.factorization p ≤ (b - a).factorization p := by
  have hsub_ne : b - a ≠ 0 := by omega
  set v := a.factorization p
  have hva : p ^ v ∣ a := Nat.ordProj_dvd a p
  have hvb : p ^ v ∣ b := (Nat.pow_dvd_pow p hfac).trans (Nat.ordProj_dvd b p)
  have hvsub : p ^ v ∣ b - a := Nat.dvd_sub hvb hva
  exact (Nat.Prime.pow_dvd_iff_le_factorization hp hsub_ne).mp hvsub

private lemma fact_eq_diff_of_lt_pow {p a b r : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (hr : r ≤ b.factorization p) (hdiff_ne : a ≠ b) (hlt : (if b < a then a - b else b - a) < p ^ r) :
    a.factorization p = (if b < a then a - b else b - a).factorization p := by
  set d := if b < a then a - b else b - a
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_lt_r : d.factorization p < r := by
    have hle : p ^ (d.factorization p) ≤ d := Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt hle hlt)
  have hvb : p ^ r ∣ b := (Nat.pow_dvd_pow p hr).trans (Nat.ordProj_dvd b p)
  have hle_eq : ∀ e : ℕ, e ≤ r → (p ^ e ∣ a ↔ p ^ e ∣ d) := by
    intro e he
    have heb : p ^ e ∣ b := (Nat.pow_dvd_pow p he).trans hvb
    dsimp [d]
    split_ifs with hba
    · have hadd : b + (a - b) = a := by omega
      constructor
      · intro hae; exact Nat.dvd_sub hae heb
      · intro hde; rw [← hadd]; exact Nat.dvd_add heb hde
    · have hadd : a + (b - a) = b := by omega
      constructor
      · intro hae; exact Nat.dvd_sub heb hae
      · intro hde; exact (Nat.dvd_add_left hde).mp (hadd.symm ▸ heb)
  set vd := d.factorization p
  have hvd_dvd_a : p ^ vd ∣ a := (hle_eq vd hd_lt_r.le).mpr (Nat.ordProj_dvd d p)
  have hvd1_not_a : ¬ p ^ (vd + 1) ∣ a := by
    intro hdiv
    have hdiv_d : p ^ (vd + 1) ∣ d := (hle_eq (vd + 1) (by omega)).mp hdiv
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hd_ne).mp hdiv_d
    omega
  have hge : vd ≤ a.factorization p := (Nat.Prime.pow_dvd_iff_le_factorization hp ha).mp hvd_dvd_a
  have hlt2 : a.factorization p < vd + 1 := by
    by_contra hnot
    exact hvd1_not_a ((Nat.Prime.pow_dvd_iff_le_factorization hp ha).mpr (by omega))
  omega

private lemma sum_fact_Ico_eq_factorial (p m : ℕ) :
    ∑ d ∈ Finset.Icc 1 m, d.factorization p = (m.factorial).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m), Finsupp.add_apply]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R47.H1 := by
  have hpart1 : ∀ p k n : ℕ, p.Prime → k < n →
      let r := (Finset.range (k + 1)).sup (fun i => (n - i).factorization p)
      p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n ∧
      ∃ i₀ ∈ Finset.range (k + 1),
        (n - i₀).factorization p = r ∧
        (n.descFactorial (k + 1)).factorization p ≤
          r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
        (n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p ∧
        (k < p ^ r →
          (∀ i ∈ Finset.range (k + 1), (n - i).factorization p = r → i = i₀) ∧
          (n.descFactorial (k + 1)).factorization p =
            r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p ∧
          (n.descFactorial (k + 1)).factorization p + (k.choose i₀).factorization p =
            r + (k.factorial).factorization p) := by
    intro p k n hp hkn
    set r := (Finset.range (k + 1)).sup (fun i => (n - i).factorization p)
    have hne_range : (Finset.range (k + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
    obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (k + 1)) hne_range
      (fun i => (n - i).factorization p)
    have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₀_mem)
    have hr_ge : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ r :=
      fun i hi => Finset.le_sup (f := fun i => (n - i).factorization p) hi
    have hdesc_sum : (n.descFactorial (k + 1)).factorization p =
        ∑ i ∈ Finset.range (k + 1), (n - i).factorization p := by
      rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod]
      · simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
      · intro i hi; have := Finset.mem_range.mp hi; omega
    have hsplit_range : Finset.range (k + 1) =
        insert i₀ (Finset.range i₀ ∪ Finset.Ioc i₀ k) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioc]; omega
    have hi₀_not : i₀ ∉ Finset.range i₀ ∪ Finset.Ioc i₀ k := by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range i₀) (Finset.Ioc i₀ k) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range] at hi1; simp only [Finset.mem_Ioc] at hi2; omega
    have hsum_decomp : (n.descFactorial (k + 1)).factorization p =
        r + (∑ i ∈ Finset.range i₀, (n - i).factorization p) +
          (∑ i ∈ Finset.Ioc i₀ k, (n - i).factorization p) := by
      rw [hdesc_sum, hsplit_range, Finset.sum_insert hi₀_not, Finset.sum_union hdisj, hi₀_eq.symm]
      omega
    have hleft_sum : ∑ i ∈ Finset.range i₀, (i₀ - i).factorization p = (i₀.factorial).factorization p := by
      rw [← sum_fact_Ico_eq_factorial p i₀]
      refine Finset.sum_bij (fun i _ => i₀ - i) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        exact ⟨i₀ - d, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hright_sum : ∑ i ∈ Finset.Ioc i₀ k, (i - i₀).factorization p = ((k - i₀).factorial).factorization p := by
      rw [← sum_fact_Ico_eq_factorial p (k - i₀)]
      refine Finset.sum_bij (fun i _ => i - i₀) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ioc] at hi; simp only [Finset.mem_Icc]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ioc] at ha hb; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        exact ⟨i₀ + d, Finset.mem_Ioc.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hleft_le : ∑ i ∈ Finset.range i₀, (n - i).factorization p ≤ (i₀.factorial).factorization p := by
      rw [← hleft_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_lt : i < i₀ := Finset.mem_range.mp hi
      have h1 := fact_le_diff_of_le hp (a := n - i) (b := n - i₀) (by omega) (by omega) (by omega)
        (by rw [← hi₀_eq]; exact hr_ge i (Finset.mem_range.mpr (by omega)))
      have hsub : (n - i) - (n - i₀) = i₀ - i := by omega
      rwa [hsub] at h1
    have hright_le : ∑ i ∈ Finset.Ioc i₀ k, (n - i).factorization p ≤ ((k - i₀).factorial).factorization p := by
      rw [← hright_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp hi
      have h1 := fact_le_diff_of_ge hp (a := n - i) (b := n - i₀) (by omega) (by omega) (by omega)
        (by rw [← hi₀_eq]; exact hr_ge i (Finset.mem_range.mpr (by omega)))
      have hsub : (n - i₀) - (n - i) = i - i₀ := by omega
      rwa [hsub] at h1
    have hbound1 : (n.descFactorial (k + 1)).factorization p ≤
        r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p := by
      omega
    have hchoose_fac : (k.choose i₀).factorization p + (i₀.factorial).factorization p +
        ((k - i₀).factorial).factorization p = (k.factorial).factorization p := by
      have hmul : k.choose i₀ * (i₀.factorial * (k - i₀).factorial) = k.factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial hi₀_le
        linarith [mul_assoc (k.choose i₀) i₀.factorial (k - i₀).factorial]
      have hch_ne : k.choose i₀ ≠ 0 := (Nat.choose_pos hi₀_le).ne'
      have h := congrArg (fun f : ℕ →₀ ℕ => f p)
        (Nat.factorization_mul hch_ne (mul_ne_zero (Nat.factorial_ne_zero i₀) (Nat.factorial_ne_zero (k - i₀))))
      rw [hmul, Nat.factorization_mul (Nat.factorial_ne_zero i₀) (Nat.factorial_ne_zero (k - i₀))] at h
      simp only [Finsupp.add_apply] at h
      omega
    have hbound2 : (n.descFactorial (k + 1)).factorization p ≤ r + (k.factorial).factorization p := by
      omega
    have hpow_le : p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p) ≤ n := by
      have h1 : (n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p ≤ r := by omega
      have h2 : p ^ r ≤ n - i₀ := Nat.le_of_dvd (by omega) (by rw [show r = (n - i₀).factorization p from hi₀_eq]; exact Nat.ordProj_dvd (n - i₀) p)
      calc p ^ ((n.descFactorial (k + 1)).factorization p - (k.factorial).factorization p)
          ≤ p ^ r := Nat.pow_le_pow_right hp.pos h1
        _ ≤ n - i₀ := h2
        _ ≤ n := Nat.sub_le n i₀
    refine ⟨hpow_le, i₀, hi₀_mem, hi₀_eq.symm, hbound1, hbound2, ?_⟩
    intro hkpr
    have hleft_eq : ∑ i ∈ Finset.range i₀, (n - i).factorization p = (i₀.factorial).factorization p := by
      rw [← hleft_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < i₀ := Finset.mem_range.mp hi
      have h1 := fact_eq_diff_of_lt_pow hp (a := n - i) (b := n - i₀) (r := r)
        (by omega) (by omega) (by rw [← hi₀_eq]) (by omega) (by rw [if_pos (by omega)]; omega)
      rw [if_pos (by omega)] at h1
      have hsub : (n - i) - (n - i₀) = i₀ - i := by omega
      rwa [hsub] at h1
    have hright_eq : ∑ i ∈ Finset.Ioc i₀ k, (n - i).factorization p = ((k - i₀).factorial).factorization p := by
      rw [← hright_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have ⟨hi1, hi2⟩ := Finset.mem_Ioc.mp hi
      have h1 := fact_eq_diff_of_lt_pow hp (a := n - i) (b := n - i₀) (r := r)
        (by omega) (by omega) (by rw [← hi₀_eq]) (by omega) (by rw [if_neg (by omega)]; omega)
      rw [if_neg (by omega)] at h1
      have hsub : (n - i₀) - (n - i) = i - i₀ := by omega
      rwa [hsub] at h1
    have huniq : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p = r → i = i₀ := by
      intro i hi hir
      by_contra hne
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := fact_eq_diff_of_lt_pow hp (a := n - i) (b := n - i₀) (r := r)
        (by omega) (by omega) (by rw [← hi₀_eq]) (by omega) (by split_ifs <;> omega)
      set d := if n - i₀ < n - i then (n - i) - (n - i₀) else (n - i₀) - (n - i)
      have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
      have hd_lt : d < p ^ r := by dsimp [d]; split_ifs <;> omega
      have hple : p ^ r ≤ d := by
        have : p ^ (d.factorization p) ≤ d := Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)
        rw [← h1, hir] at this
        exact this
      omega
    have heq1 : (n.descFactorial (k + 1)).factorization p =
        r + (i₀.factorial).factorization p + ((k - i₀).factorial).factorization p := by
      omega
    have heq2 : (n.descFactorial (k + 1)).factorization p + (k.choose i₀).factorization p =
        r + (k.factorial).factorization p := by
      omega
    exact ⟨huniq, heq1, heq2⟩
  refine ⟨hpart1, ?_⟩
  intro k n hkn
  have hdesc_ne : n.descFactorial (k + 1) ≠ 0 := by
    have hmul := Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n)
    intro h0; rw [h0, mul_zero] at hmul; exact Nat.factorial_ne_zero n hmul.symm
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hdesc_ne hcb_ne]
  constructor
  · intro hle p hp _
    exact ⟨(hpart1 p k n hp hkn).1, hle p⟩
  · intro hall p
    by_cases hp : p ∈ (n.descFactorial (k + 1)).primeFactors
    · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n.descFactorial (k + 1) := Nat.dvd_of_mem_primeFactors hp
      exact (hall p hpp hpdvd).2
    · have h0 : (n.descFactorial (k + 1)).factorization p = 0 := by
        rw [← Nat.support_factorization] at hp
        exact Finsupp.notMem_support_iff.mp hp
      omega
