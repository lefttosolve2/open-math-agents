import OMAStatements.S_arxiv_2306_03200

open OMA.S_arxiv_2306_03200

private lemma inE8_add {x y : Fin 8 → ℤ} (hx : InE8 x) (hy : InE8 y) : InE8 (x + y) := by
  refine ⟨?_, ?_⟩
  · rcases hx.1 with hxe | hxo <;> rcases hy.1 with hye | hyo
    · left; intro i; exact (hxe i).add (hye i)
    · right; intro i; exact (hxe i).add_odd (hyo i)
    · right; intro i; exact (hxo i).add_even (hye i)
    · left; intro i; exact (hxo i).add_odd (hyo i)
  · simp only [Pi.add_apply, Finset.sum_add_distrib]
    exact dvd_add hx.2 hy.2

private lemma inE8_neg {x : Fin 8 → ℤ} (hx : InE8 x) : InE8 (-x) := by
  refine ⟨?_, ?_⟩
  · rcases hx.1 with hxe | hxo
    · left; intro i; exact (hxe i).neg
    · right; intro i; exact (hxo i).neg
  · simp only [Pi.neg_apply, Finset.sum_neg_distrib]
    exact dvd_neg.2 hx.2

private lemma in2E8_inE8 {z : Fin 8 → ℤ} (hz : In2E8 z) : InE8 z := by
  rcases hz with ⟨w, hw, hzw⟩
  refine ⟨Or.inl fun i => ⟨w i, by linarith [hzw i]⟩, ?_⟩
  have hsum : ∑ i, z i = 2 * ∑ i, w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hzw i
  rw [hsum]
  rcases hw.2 with ⟨k, hk⟩
  exact ⟨2 * k, by linarith⟩

private lemma in2E8_add {z₁ z₂ : Fin 8 → ℤ} (h₁ : In2E8 z₁) (h₂ : In2E8 z₂) :
    In2E8 (z₁ + z₂) := by
  rcases h₁ with ⟨w₁, hw₁, hz₁⟩
  rcases h₂ with ⟨w₂, hw₂, hz₂⟩
  exact ⟨w₁ + w₂, inE8_add hw₁ hw₂, fun i => by simp [hz₁ i, hz₂ i]; ring⟩

private lemma in2E8_zero : In2E8 (0 : Fin 8 → ℤ) :=
  ⟨0, ⟨Or.inl fun _ => ⟨0, rfl⟩, by simp⟩, fun _ => by simp⟩

private lemma e8_dot_dvd_four {v w : Fin 8 → ℤ} (hv : InE8 v) (hw : InE8 w) :
    4 ∣ ∑ i, v i * w i := by
  rcases hv.1 with hve | hvo <;> rcases hw.1 with hwe | hwo
  · have hterm : ∀ i, ∃ c : ℤ, v i * w i = 4 * c := fun i => by
      rcases hve i with ⟨a, ha⟩; rcases hwe i with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    choose c hc using hterm
    refine ⟨∑ i, c i, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hc i
  · have hterm : ∀ i, ∃ c : ℤ, v i * w i - v i = 4 * c := fun i => by
      rcases hve i with ⟨a, ha⟩; rcases hwo i with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    choose c hc using hterm
    have hdiff : 4 ∣ (∑ i, v i * w i) - (∑ i, v i) := by
      rw [← Finset.sum_sub_distrib]
      refine ⟨∑ i, c i, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hc i
    have hadd := dvd_add hdiff hv.2
    simpa using hadd
  · have hterm : ∀ i, ∃ c : ℤ, v i * w i - w i = 4 * c := fun i => by
      rcases hvo i with ⟨a, ha⟩; rcases hwe i with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    choose c hc using hterm
    have hdiff : 4 ∣ (∑ i, v i * w i) - (∑ i, w i) := by
      rw [← Finset.sum_sub_distrib]
      refine ⟨∑ i, c i, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hc i
    have hadd := dvd_add hdiff hw.2
    simpa using hadd
  · have hterm : ∀ i, ∃ c : ℤ, v i * w i - v i - w i + 1 = 4 * c := fun i => by
      rcases hvo i with ⟨a, ha⟩; rcases hwo i with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    choose c hc using hterm
    have hdiff : 4 ∣ (∑ i, v i * w i) - (∑ i, v i) - (∑ i, w i) + 8 := by
      have h8 : (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by decide
      rw [h8, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine ⟨∑ i, c i, ?_⟩
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hc i
    rcases hdiff with ⟨k1, hk1⟩
    rcases hv.2 with ⟨k2, hk2⟩
    rcases hw.2 with ⟨k3, hk3⟩
    exact ⟨k1 + k2 + k3 - 2, by linarith⟩

private lemma e8_sum_sq_dvd_eight {v : Fin 8 → ℤ} (hv : InE8 v) :
    8 ∣ ∑ i, v i ^ 2 := by
  rcases hv.1 with hve | hvo
  · choose a ha using hve
    have hsum2 : 2 ∣ ∑ i, a i := by
      rcases hv.2 with ⟨k, hk⟩
      have hs : ∑ i, v i = 2 * ∑ i, a i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by linarith [ha i]
      exact ⟨k, by linarith⟩
    have hsq_mod : 2 ∣ (∑ i, a i ^ 2) - (∑ i, a i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      have hev : Even (a i * (a i - 1)) := by
        rcases Int.even_or_odd (a i) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (a i - 1), by rw [ht]; ring⟩
        · exact ⟨a i * t, by rw [ht]; ring⟩
      rcases hev with ⟨t, ht⟩
      exact ⟨t, by linear_combination ht⟩
    have hsq2 : 2 ∣ ∑ i, a i ^ 2 := by
      have := dvd_add hsq_mod hsum2
      simpa using this
    rcases hsq2 with ⟨k, hk⟩
    have hvs : ∑ i, v i ^ 2 = 4 * ∑ i, a i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ha i]; ring
    exact ⟨k, by linarith⟩
  · choose a ha using hvo
    have hterm : ∀ i, ∃ c : ℤ, v i ^ 2 - 1 = 8 * c := fun i => by
      have hev : Even (a i * (a i + 1)) := by
        rcases Int.even_or_odd (a i) with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (a i + 1), by rw [ht]; ring⟩
        · exact ⟨a i * (t + 1), by rw [ht]; ring⟩
      rcases hev with ⟨t, ht⟩
      exact ⟨t, by rw [ha i]; linear_combination 4 * ht⟩
    choose c hc using hterm
    have hdiff : (∑ i, v i ^ 2) - 8 = 8 * ∑ i, c i := by
      have h8 : (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by decide
      rw [h8, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hc i
    exact ⟨(∑ i, c i) + 1, by linarith⟩

private lemma e8norm_mod_four_eq {u v : Fin 8 → ℤ} (hv : InE8 v) (huv : In2E8 (u - v)) :
    e8norm u % 4 = e8norm v % 4 := by
  rcases huv with ⟨w, hw, hzw⟩
  have hu : ∀ i, u i = v i + 2 * w i := fun i => by
    have := hzw i
    simp only [Pi.sub_apply] at this
    linarith
  have hsum : ∑ i, u i ^ 2 = (∑ i, v i ^ 2) + 4 * (∑ i, v i * w i) + 4 * (∑ i, w i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hu i]; ring
  rcases e8_dot_dvd_four hv hw with ⟨c, hc⟩
  rcases e8_sum_sq_dvd_eight hw with ⟨d, hd⟩
  rcases e8_sum_sq_dvd_eight hv with ⟨e, he⟩
  have hnu : e8norm u = 2 * e + 4 * (c + 2 * d) := by
    dsimp only [e8norm]
    rw [hsum, hc, hd, he]
    omega
  have hnv : e8norm v = 2 * e := by
    dsimp only [e8norm]
    rw [he]
    omega
  rw [hnu, hnv]
  omega

private lemma in2E8_single8 (i : Fin 8) (s : ℤ) :
    In2E8 (fun k => if k = i then 8 * s else 0) := by
  refine ⟨fun k => if k = i then 4 * s else 0, ⟨Or.inl fun k => ?_, ?_⟩, fun k => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨2 * s, by ring⟩
    · exact ⟨0, rfl⟩
  · rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact ⟨s, by ring⟩
  · dsimp only
    split_ifs <;> ring

private lemma in2E8_pair4 {i j : Fin 8} (hij : i ≠ j) {si sj : ℤ}
    (hsi : si = 1 ∨ si = -1) (hsj : sj = 1 ∨ sj = -1) :
    In2E8 (fun k => if k = i then 4 * si else if k = j then 4 * sj else 0) := by
  refine ⟨fun k => if k = i then 2 * si else if k = j then 2 * sj else 0,
    ⟨Or.inl fun k => ?_, ?_⟩, fun k => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨si, by ring⟩
    · exact ⟨sj, by ring⟩
    · exact ⟨0, rfl⟩
  · have hsum : (∑ k : Fin 8, if k = i then 2 * si else if k = j then 2 * sj else 0) =
        2 * si + 2 * sj := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hjmem]
      simp only [hij.symm, ↓reduceIte]
      have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
          (if k = i then 2 * si else if k = j then 2 * sj else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
        have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp [hki, hkj]
      rw [hrest, add_zero]
    rw [hsum]
    rcases hsi with rfl | rfl <;> rcases hsj with rfl | rfl <;> omega
  · dsimp only
    split_ifs <;> ring

private lemma sum_sq_nonneg (x : Fin 8 → ℤ) : 0 ≤ ∑ i, x i ^ 2 :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_03200.main := by
  intro v hv hnot2
  classical
  have hex : ∃ m : ℕ, ∃ u : Fin 8 → ℤ, InE8 u ∧ In2E8 (u - v) ∧ (∑ i, u i ^ 2) = (m : ℤ) :=
    ⟨(∑ i, v i ^ 2).toNat, v, hv, by simpa using in2E8_zero,
      (Int.toNat_of_nonneg (sum_sq_nonneg v)).symm⟩
  let m := Nat.find hex
  obtain ⟨u, hu, huv, hsum_u⟩ := Nat.find_spec hex
  have hmin : ∀ u' : Fin 8 → ℤ, InE8 u' → In2E8 (u' - v) → (∑ i, u i ^ 2) ≤ (∑ i, u' i ^ 2) := by
    intro u' hu' hu'v
    have hle : m ≤ (∑ i, u' i ^ 2).toNat :=
      Nat.find_min' hex ⟨u', hu', hu'v, (Int.toNat_of_nonneg (sum_sq_nonneg u')).symm⟩
    have hcast : (m : ℤ) ≤ ((∑ i, u' i ^ 2).toNat : ℤ) := by exact_mod_cast hle
    rw [Int.toNat_of_nonneg (sum_sq_nonneg u')] at hcast
    linarith
  have hstep_min : ∀ z : Fin 8 → ℤ, In2E8 z → (∑ i, u i ^ 2) ≤ (∑ i, (u + z) i ^ 2) := by
    intro z hz
    have hu' : InE8 (u + z) := inE8_add hu (in2E8_inE8 hz)
    have hu'v : In2E8 ((u + z) - v) := by
      have heq : (u + z) - v = (u - v) + z := by ext i; simp; ring
      rw [heq]
      exact in2E8_add huv hz
    exact hmin (u + z) hu' hu'v
  have hle4 : e8norm u ≤ 4 := by
    by_contra hgt4
    have hgt16 : 16 < ∑ i, u i ^ 2 := by
      dsimp only [e8norm] at hgt4
      rcases e8_sum_sq_dvd_eight hu with ⟨e, he⟩
      omega
    have hge24 : 24 ≤ ∑ i, u i ^ 2 := by
      rcases e8_sum_sq_dvd_eight hu with ⟨e, he⟩
      omega
    have hbd4 : ∀ i : Fin 8, |u i| ≤ 4 := by
      intro i
      by_contra hbig
      push_neg at hbig
      set s : ℤ := if 0 ≤ u i then -1 else 1
      let z : Fin 8 → ℤ := fun k => if k = i then 8 * s else 0
      have hle := hstep_min z (in2E8_single8 i s)
      have hdiff : (∑ k, (u + z) k ^ 2) - (∑ k, u k ^ 2) = (u i + 8 * s) ^ 2 - u i ^ 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h0 : ∑ k ∈ Finset.univ.erase i, ((u + z) k ^ 2 - u k ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.1 hk).1
          simp [z, hki]
        rw [h0, add_zero]
        simp [z]
      have hneg : (u i + 8 * s) ^ 2 - u i ^ 2 < 0 := by
        dsimp only [s]
        split_ifs with hnn
        · have : 5 ≤ u i := by rw [abs_of_nonneg hnn] at hbig; omega
          nlinarith
        · have : u i ≤ -5 := by
            have hlt : u i < 0 := by omega
            rw [abs_of_neg hlt] at hbig; omega
          nlinarith
      linarith
    have hbd3 : ∀ i : Fin 8, |u i| ≤ 3 := by
      intro i
      by_contra hbig
      have habs4 : |u i| = 4 := by have := hbd4 i; omega
      have hne_other : ∃ j : Fin 8, j ≠ i ∧ u j ≠ 0 := by
        by_contra hall
        push_neg at hall
        have hs : ∑ k, u k ^ 2 = u i ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have h0 : ∑ k ∈ Finset.univ.erase i, u k ^ 2 = 0 :=
            Finset.sum_eq_zero fun k hk => by rw [hall k (Finset.mem_erase.1 hk).1]; norm_num
          rw [h0, add_zero]
        have hui2 : u i ^ 2 = 16 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.1 habs4 with h | h <;> rw [h] <;> norm_num
        omega
      rcases hne_other with ⟨j, hji, huj⟩
      have heven_u : ∀ k, Even (u k) := by
        rcases hu.1 with hev | hodd
        · exact hev
        · exfalso
          rcases hodd i with ⟨t, ht⟩
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.1 habs4 with h | h <;> omega
      have huj_ge2 : 2 ≤ |u j| := by
        rcases heven_u j with ⟨t, ht⟩
        have : t ≠ 0 := by intro h0; subst h0; omega
        rcases lt_or_gt_of_ne this with hlt | hgt
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      set si : ℤ := if 0 ≤ u i then -1 else 1
      set sj : ℤ := if 0 ≤ u j then -1 else 1
      have hsi : si = 1 ∨ si = -1 := by dsimp only [si]; split_ifs <;> simp
      have hsj : sj = 1 ∨ sj = -1 := by dsimp only [sj]; split_ifs <;> simp
      let z : Fin 8 → ℤ := fun k => if k = i then 4 * si else if k = j then 4 * sj else 0
      have hle := hstep_min z (in2E8_pair4 hji.symm hsi hsj)
      have hdiff : (∑ k, (u + z) k ^ 2) - (∑ k, u k ^ 2) =
          ((u i + 4 * si) ^ 2 - u i ^ 2) + ((u j + 4 * sj) ^ 2 - u j ^ 2) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, ((u + z) k ^ 2 - u k ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [z, hki, hkj]
        rw [h0, add_zero]
        simp [z, hji]
      have hneg : ((u i + 4 * si) ^ 2 - u i ^ 2) + ((u j + 4 * sj) ^ 2 - u j ^ 2) < 0 := by
        have h1 : (u i + 4 * si) ^ 2 - u i ^ 2 = -16 := by
          dsimp only [si]
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 4) |>.1 habs4 with h | h <;>
            rw [h] <;> norm_num
        have h2 : (u j + 4 * sj) ^ 2 - u j ^ 2 ≤ 0 := by
          dsimp only [sj]
          split_ifs with hnn
          · have : 2 ≤ u j := by rw [abs_of_nonneg hnn] at huj_ge2; omega
            nlinarith
          · have : u j ≤ -2 := by
              have hlt : u j < 0 := by omega
              rw [abs_of_neg hlt] at huj_ge2; omega
            nlinarith
        linarith
      linarith
    rcases hu.1 with hev | hodd
    · -- Even case: every u k ∈ {-2, 0, 2}
      let P := Finset.univ.filter fun k : Fin 8 => u k ≠ 0
      have hu2 : ∀ k, u k = 0 ∨ u k = 2 ∨ u k = -2 := fun k => by
        rcases hev k with ⟨t, ht⟩
        have h3 := hbd3 k
        have : -1 ≤ t ∧ t ≤ 1 := by
          constructor
          · by_contra h
            have hle : u k ≤ -4 := by omega
            rw [abs_of_neg (by omega)] at h3; omega
          · by_contra h
            have hge : 4 ≤ u k := by omega
            rw [abs_of_nonneg (by omega)] at h3; omega
        omega
      have hsum_P : ∑ k, u k ^ 2 = 4 * (P.card : ℤ) := by
        have h1 : ∑ k : Fin 8, u k ^ 2 = ∑ k ∈ P, (4 : ℤ) := by
          rw [← Finset.sum_subset (Finset.subset_univ P)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hne : u k ≠ 0 := (Finset.mem_filter.1 hk).2
            rcases hu2 k with h0 | h2 | hm2
            · exact absurd h0 hne
            · rw [h2]; norm_num
            · rw [hm2]; norm_num
          · intro k _ hk
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
            rw [hk]; norm_num
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        ring
      have hP_ge6 : 6 ≤ P.card := by omega
      let s0 : Fin 8 → ℤ := fun k => if u k = -2 then -1 else 1
      have hs0_odd : ∀ k, Odd (s0 k) := fun k => by
        dsimp only [s0]; split_ifs <;> [exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]
      have hs0_sum_even : Even (∑ k, s0 k) := by
        have hsum_odd : ∀ k, s0 k % 2 = 1 ∨ s0 k % 2 = -1 := fun k => by
          dsimp only [s0]; split_ifs <;> omega
        have h8 : ∑ k : Fin 8, (s0 k - 1) = (∑ k, s0 k) - 8 := by
          rw [Finset.sum_sub_distrib]; simp
        have hd2 : 2 ∣ ∑ k : Fin 8, (s0 k - 1) := Finset.dvd_sum fun k _ => by
          dsimp only [s0]; split_ifs <;> [exact ⟨-1, by norm_num⟩; exact ⟨0, by norm_num⟩]
        rcases hd2 with ⟨t, ht⟩
        exact ⟨t + 4, by linarith⟩
      by_cases h4 : 4 ∣ ∑ k, s0 k
      · let z : Fin 8 → ℤ := fun k => -(2 * s0 k)
        have hz : In2E8 z := ⟨-s0, inE8_neg ⟨Or.inr hs0_odd, h4⟩, fun k => by simp [z]⟩
        have hle := hstep_min z hz
        have hnew : ∑ k, (u + z) k ^ 2 ≤ 4 * (8 - (P.card : ℤ)) := by
          have h1 : ∑ k : Fin 8, (u + z) k ^ 2 = ∑ k ∈ Pᶜ, (4 : ℤ) := by
            rw [← Finset.sum_subset (Finset.subset_univ Pᶜ)]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have h0 : u k = 0 := by
                simp only [P, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
                exact hk
              simp [z, s0, h0]
            · intro k _ hk
              have hmem : k ∈ P := by simpa using hk
              have hne : u k ≠ 0 := (Finset.mem_filter.1 hmem).2
              rcases hu2 k with h0 | h2 | hm2
              · exact absurd h0 hne
              · simp [z, s0, h2]
              · simp [z, s0, hm2]
          rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
          have hPle8 : P.card ≤ 8 := by
            calc P.card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_univ P
              _ = 8 := by simp
          rw [Nat.cast_sub hPle8]
          ring_nf; linarith
        omega
      · -- Flip one index i0: pick i0 ∉ P if P.card < 8, else i0 = 0
        have hi0_ex : ∃ i0 : Fin 8, P.card < 8 → u i0 = 0 := by
          by_cases hlt : P.card < 8
          · have hne : Pᶜ.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro he
              have : P.card = 8 := by
                have := Finset.card_compl P
                rw [he, Finset.card_empty, Fintype.card_fin] at this
                omega
              omega
            rcases hne with ⟨i0, hi0⟩
            refine ⟨i0, fun _ => ?_⟩
            simpa [P] using hi0
          · exact ⟨0, fun h => absurd h hlt⟩
        rcases hi0_ex with ⟨i0, hi0⟩
        let s : Fin 8 → ℤ := fun k => if k = i0 then -s0 i0 else s0 k
        have hs_odd : ∀ k, Odd (s k) := fun k => by
          dsimp only [s]; split_ifs
          · exact (hs0_odd i0).neg
          · exact hs0_odd k
        have hs_sum4 : 4 ∣ ∑ k, s k := by
          have hdiff : (∑ k, s k) - (∑ k, s0 k) = -2 * s0 i0 := by
            rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have h0 : ∑ k ∈ Finset.univ.erase i0, (s k - s0 k) = 0 :=
              Finset.sum_eq_zero fun k hk => by simp [s, (Finset.mem_erase.1 hk).1]
            rw [h0, add_zero]
            simp [s]; ring
          rcases hs0_sum_even with ⟨t, ht⟩
          have ht_odd : t % 2 = 1 := by
            by_contra h
            have : 4 ∣ ∑ k, s0 k := ⟨t / 2, by omega⟩
            exact h4 this
          have hs0i : s0 i0 = 1 ∨ s0 i0 = -1 := by dsimp only [s0]; split_ifs <;> simp
          rcases hs0i with h1 | hm1 <;> omega
        let z : Fin 8 → ℤ := fun k => -(2 * s k)
        have hz : In2E8 z := ⟨-s, inE8_neg ⟨Or.inr hs_odd, hs_sum4⟩, fun k => by simp [z]⟩
        have hle := hstep_min z hz
        by_cases hlt : P.card < 8
        · have hu_i0 : u i0 = 0 := hi0 hlt
          have hnew : ∑ k, (u + z) k ^ 2 ≤ 4 * (8 - (P.card : ℤ)) := by
            have h1 : ∑ k : Fin 8, (u + z) k ^ 2 = ∑ k ∈ Pᶜ, (4 : ℤ) := by
              rw [← Finset.sum_subset (Finset.subset_univ Pᶜ)]
              · refine Finset.sum_congr rfl fun k hk => ?_
                have h0 : u k = 0 := by simpa [P] using hk
                dsimp only [Pi.add_apply, z, s, s0]
                split_ifs <;> simp [h0]
              · intro k _ hk
                have hmem : k ∈ P := by simpa using hk
                have hne : u k ≠ 0 := (Finset.mem_filter.1 hmem).2
                have hki0 : k ≠ i0 := fun heq => hne (heq ▸ hu_i0)
                rcases hu2 k with h0 | h2 | hm2
                · exact absurd h0 hne
                · simp [z, s, s0, hki0, h2]
                · simp [z, s, s0, hki0, hm2]
            rw [h1, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin]
            have hPle8 : P.card ≤ 8 := by omega
            rw [Nat.cast_sub hPle8]
            ring_nf; linarith
          omega
        · have hP8 : P.card = 8 := by
            have : P.card ≤ 8 := by
              calc P.card ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_le_univ P
                _ = 8 := by simp
            omega
          have hnew : ∑ k, (u + z) k ^ 2 ≤ 16 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have h0 : ∑ k ∈ Finset.univ.erase i0, (u + z) k ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hki0 : k ≠ i0 := (Finset.mem_erase.1 hk).1
              have hkP : k ∈ P := by
                have hfull : P = Finset.univ := Finset.eq_univ_of_card P (by simp [hP8])
                rw [hfull]; exact Finset.mem_univ k
              have hne : u k ≠ 0 := (Finset.mem_filter.1 hkP).2
              rcases hu2 k with h0 | h2 | hm2
              · exact absurd h0 hne
              · simp [z, s, s0, hki0, h2]
              · simp [z, s, s0, hki0, hm2]
            rw [h0, add_zero]
            rcases hu2 i0 with h | h | h <;> simp [z, s, s0, h]
          omega
    · -- Odd case: every u k ∈ {-3, -1, 1, 3}
      let Q := Finset.univ.filter fun k : Fin 8 => |u k| = 3
      have hu_odd : ∀ k, |u k| = 1 ∨ |u k| = 3 := fun k => by
        rcases hodd k with ⟨t, ht⟩
        have h3 := hbd3 k
        have : -2 ≤ t ∧ t ≤ 1 := by
          constructor
          · by_contra h
            have hle : u k ≤ -5 := by omega
            rw [abs_of_neg (by omega)] at h3; omega
          · by_contra h
            have hge : 5 ≤ u k := by omega
            rw [abs_of_nonneg (by omega)] at h3; omega
        rcases (by omega : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1) with rfl | rfl | rfl | rfl <;>
          simp [ht]
      have hQ_ge2 : 2 ≤ Q.card := by
        by_contra hlt
        have hQle1 : Q.card ≤ 1 := by omega
        have hsum_le : ∑ k, u k ^ 2 ≤ 8 + 8 * (Q.card : ℤ) := by
          have hterm : ∀ k : Fin 8, u k ^ 2 = 1 + if k ∈ Q then 8 else 0 := fun k => by
            by_cases hk : k ∈ Q
            · have h3 : |u k| = 3 := (Finset.mem_filter.1 hk).2
              have hsq : u k ^ 2 = 9 := by
                rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.1 h3 with h | h <;> rw [h] <;> norm_num
              simp [hk, hsq]
            · have hne3 : |u k| ≠ 3 := by simpa [Q] using hk
              have h1 : |u k| = 1 := (hu_odd k).resolve_right hne3
              have hsq : u k ^ 2 = 1 := by
                rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 h1 with h | h <;> rw [h] <;> norm_num
              simp [hk, hsq]
          refine le_of_eq ?_
          calc ∑ k : Fin 8, u k ^ 2 = ∑ k : Fin 8, (1 + if k ∈ Q then (8 : ℤ) else 0) :=
                Finset.sum_congr rfl fun k _ => hterm k
            _ = (∑ _k : Fin 8, (1 : ℤ)) + ∑ k : Fin 8, (if k ∈ Q then (8 : ℤ) else 0) :=
                Finset.sum_add_distrib
            _ = 8 + 8 * (Q.card : ℤ) := by
                have h1 : (∑ _k : Fin 8, (1 : ℤ)) = 8 := by decide
                have h2 : (∑ k : Fin 8, if k ∈ Q then (8 : ℤ) else 0) = 8 * (Q.card : ℤ) := by
                  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
                  ring
                rw [h1, h2]
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < Q.card)
      have hui3 : |u i| = 3 := (Finset.mem_filter.1 hi).2
      have huj3 : |u j| = 3 := (Finset.mem_filter.1 hj).2
      set si : ℤ := if 0 ≤ u i then -1 else 1
      set sj : ℤ := if 0 ≤ u j then -1 else 1
      have hsi : si = 1 ∨ si = -1 := by dsimp only [si]; split_ifs <;> simp
      have hsj : sj = 1 ∨ sj = -1 := by dsimp only [sj]; split_ifs <;> simp
      let z : Fin 8 → ℤ := fun k => if k = i then 4 * si else if k = j then 4 * sj else 0
      have hle := hstep_min z (in2E8_pair4 hij hsi hsj)
      have hdiff : (∑ k, (u + z) k ^ 2) - (∑ k, u k ^ 2) =
          ((u i + 4 * si) ^ 2 - u i ^ 2) + ((u j + 4 * sj) ^ 2 - u j ^ 2) := by
        rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hjmem : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hjmem]
        have h0 : ∑ k ∈ (Finset.univ.erase i).erase j, ((u + z) k ^ 2 - u k ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hkj : k ≠ j := (Finset.mem_erase.1 hk).1
          have hki : k ≠ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [z, hki, hkj]
        rw [h0, add_zero]
        simp [z, hij.symm]
      have h1 : (u i + 4 * si) ^ 2 - u i ^ 2 = -8 := by
        dsimp only [si]
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.1 hui3 with h | h <;> rw [h] <;> norm_num
      have h2 : (u j + 4 * sj) ^ 2 - u j ^ 2 = -8 := by
        dsimp only [sj]
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 3) |>.1 huj3 with h | h <;> rw [h] <;> norm_num
      linarith
  have hpos : 0 < e8norm u := by
    by_contra hle0
    have hsum0 : ∑ i, u i ^ 2 = 0 := by
      dsimp only [e8norm] at hle0
      rcases e8_sum_sq_dvd_eight hu with ⟨e, he⟩
      have hnn := sum_sq_nonneg u
      omega
    have hu0 : u = 0 := by
      ext i
      have hsq0 : u i ^ 2 = 0 := by
        have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (u k)) |>.1 hsum0 i (Finset.mem_univ i)
        exact h1
      exact sq_eq_zero_iff.1 hsq0
    rw [hu0] at huv
    rcases huv with ⟨w, hw, hzw⟩
    apply hnot2
    refine ⟨-w, inE8_neg hw, fun i => ?_⟩
    have := hzw i
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub] at this
    simp [Pi.neg_apply]
    linarith
  have hu_even : 2 ∣ e8norm u := by
    dsimp only [e8norm]
    rcases e8_sum_sq_dvd_eight hu with ⟨e, he⟩
    exact ⟨e, by omega⟩
  have hu_cases : e8norm u = 2 ∨ e8norm u = 4 := by
    rcases hu_even with ⟨t, ht⟩
    omega
  rcases hu_cases with h2 | h4
  · left
    refine ⟨⟨u, hu, huv, h2⟩, fun u' _ hu'v => ?_⟩
    rw [e8norm_mod_four_eq hv hu'v, ← e8norm_mod_four_eq hv huv, h2]
    norm_num
  · right
    refine ⟨⟨u, hu, huv, h4⟩, fun u' _ hu'v => ?_⟩
    rw [e8norm_mod_four_eq hv hu'v, ← e8norm_mod_four_eq hv huv, h4]
    norm_num
