import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R3

lemma card_mul_prime_le (j p : ℕ) (hj : 0 < j) (hp : p.Prime) :
    (j * p).divisors.card ≤ 2 * j.divisors.card := by
  classical
  set f : ℕ → ℕ × Bool := fun d => if p ∣ d then (d / p, true) else (d, false) with hf
  have key : ∀ d ∈ (j * p).divisors, (f d).1 ∈ j.divisors := by
    intro d hd
    have hdvd : d ∣ j * p := Nat.dvd_of_mem_divisors hd
    simp only [hf]
    by_cases hpd : p ∣ d
    · rw [if_pos hpd]
      obtain ⟨e, rfl⟩ := hpd
      have h1 : p * e ∣ p * j := by rw [Nat.mul_comm j p] at hdvd; exact hdvd
      have hej : e ∣ j := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
      rw [Nat.mul_div_cancel_left _ hp.pos]
      exact Nat.mem_divisors.mpr ⟨hej, hj.ne'⟩
    · rw [if_neg hpd]
      have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd).mpr hpd |>.symm
      exact Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_right hdvd, hj.ne'⟩
  have hinj : Set.InjOn f ↑((j * p).divisors) := by
    intro d1 h1 d2 h2 heq
    simp only [hf] at heq
    by_cases hp1 : p ∣ d1 <;> by_cases hp2 : p ∣ d2
    · rw [if_pos hp1, if_pos hp2] at heq
      obtain ⟨e1, rfl⟩ := hp1
      obtain ⟨e2, rfl⟩ := hp2
      simp only [Nat.mul_div_cancel_left _ hp.pos, Prod.mk.injEq] at heq
      rw [heq.1]
    · rw [if_pos hp1, if_neg hp2] at heq
      exact absurd (congrArg Prod.snd heq) (by simp)
    · rw [if_neg hp1, if_pos hp2] at heq
      exact absurd (congrArg Prod.snd heq) (by simp)
    · rw [if_neg hp1, if_neg hp2] at heq
      simpa using congrArg Prod.fst heq
  have hle : (j * p).divisors.card ≤ (j.divisors.product Finset.univ).card :=
    Finset.card_le_card_of_injOn f
      (fun d hd => Finset.mem_product.mpr ⟨key d hd, Finset.mem_univ _⟩) hinj
  have h2 : (j.divisors.product (Finset.univ : Finset Bool)).card = j.divisors.card * 2 := by
    simp [Finset.card_product]
  rw [h2] at hle
  omega

lemma card_divisors_le_half_add_one (j : ℕ) (hj : 2 ≤ j) : j.divisors.card ≤ j / 2 + 1 := by
  have hsub : j.divisors ⊆ Finset.Icc 1 (j / 2) ∪ {j} := by
    intro d hd
    have hdvd : d ∣ j := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hdj : d = j
    · exact Finset.mem_union_right _ (by simp [hdj])
    · have hdle_j : d ≤ j := Nat.le_of_dvd (by omega) hdvd
      have hdlt : d < j := lt_of_le_of_ne hdle_j hdj
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · omega
      have h2d : 2 * d ≤ d * k := by
        calc 2 * d = d * 2 := by ring
          _ ≤ d * k := Nat.mul_le_mul_left d hk2
      have hdle : d ≤ j / 2 := by
        rw [hk]
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        omega
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hdpos, hdle⟩)
  have hIcc : (Finset.Icc 1 (j / 2)).card = j / 2 := by
    rw [Nat.card_Icc]
    have : 1 ≤ j / 2 := by omega
    omega
  have hnot : j ∉ Finset.Icc 1 (j / 2) := by
    simp only [Finset.mem_Icc]
    omega
  have hunion : (Finset.Icc 1 (j / 2) ∪ {j}).card = j / 2 + 1 := by
    rw [Finset.card_union_of_disjoint (by simp [hnot]), hIcc]
    simp
  calc j.divisors.card ≤ (Finset.Icc 1 (j / 2) ∪ {j}).card := Finset.card_le_card hsub
    _ = j / 2 + 1 := hunion

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R3.H2 := by
  intro j p hj hp
  rcases eq_or_ne j 1 with rfl | hj1
  · rw [one_mul]
    have h2 : p.divisors.card = 2 := by
      rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    omega
  · have hj2 : 2 ≤ j := by omega
    have h1 := card_mul_prime_le j p hj hp
    have h2 := card_divisors_le_half_add_one j hj2
    have h3 : 2 * (j / 2) ≤ j := by omega
    omega
