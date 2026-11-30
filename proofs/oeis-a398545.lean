import OMAStatements.S_oeis_a398545

namespace OMA.Aux398545
open OMA.S_oeis_a398545

/-- Pigeonhole: a finite set of integers with fewer than `l` elements misses a class mod `l`. -/
lemma miss_class (H : Finset ℤ) (l : ℕ) (hl : H.card < l) : ∃ c : ℤ, ∀ h ∈ H, ¬ (l : ℤ) ∣ h - c := by
  have hcard : (H.image (fun h => h % (l : ℤ))).card < (Finset.Ico (0 : ℤ) l).card := by
    rw [Int.card_Ico]; simp only [sub_zero, Int.toNat_natCast]
    exact lt_of_le_of_lt Finset.card_image_le hl
  obtain ⟨c, hc, hcn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, fun h hh hd => hcn ?_⟩
  rw [Finset.mem_Ico] at hc
  rw [Finset.mem_image]
  refine ⟨h, hh, ?_⟩
  have : h % (l : ℤ) = c % (l : ℤ) := ((Int.modEq_iff_dvd).mpr hd).symm
  rw [this, Int.emod_eq_of_lt hc.1 hc.2]

/-- Existence of a permitted set. -/
lemma permitted_exists (n : ℕ) : ∃ T : Finset ℕ, Permitted n T := by
  have hk : 2 * n.factorial ≠ 0 := by positivity
  obtain ⟨T, hTs, hTc⟩ := (Nat.infinite_setOfPred_prime_modEq_one hk).exists_subset_card_eq n
  refine ⟨T, hTc, fun q hq => ?_, fun r hr hrn => ⟨0, hr.pos, fun q hq => ?_⟩⟩
  · obtain ⟨hp, hm⟩ := hTs hq
    refine ⟨hp, ?_⟩
    have := (Nat.ModEq.of_mul_right _ hm)
    rw [Nat.odd_iff]; exact this
  · obtain ⟨_, hm⟩ := hTs hq
    have hd : r ∣ 2 * n.factorial := dvd_mul_of_dvd_right (Nat.dvd_factorial hr.pos hrn) 2
    have := Nat.ModEq.of_dvd hd hm
    rw [Nat.ModEq, Nat.one_mod_eq_one.mpr hr.one_lt.ne'] at this
    omega


lemma int_dvd_nat_of_neg {l q : ℕ} (h : (l : ℤ) ∣ -(q : ℤ) - 0) : l ∣ q := by
  have : (l : ℤ) ∣ (q : ℤ) := by
    have := h.neg_right; simpa using this
  exact_mod_cast this

noncomputable def S (T : Finset ℕ) (qm : ℕ) : Finset ℕ := (Finset.range qm).filter (fun p => p.Prime ∧ p ∉ T)

noncomputable def Bnd (n qm : ℕ) : ℕ := n + qm * qm + 1

noncomputable def M (n : ℕ) (T : Finset ℕ) (qm : ℕ) : ℕ :=
  ∏ l ∈ (Finset.range (Bnd n qm + 1)).filter (fun l => l.Prime ∧ l ∉ S T qm), l

noncomputable def K (n : ℕ) (T : Finset ℕ) (qm p : ℕ) : ℕ := M n T qm * ∏ p' ∈ (S T qm).erase p, p'

open Classical in
noncomputable def e (n : ℕ) (T : Finset ℕ) (qm p j : ℕ) : ℕ :=
  if h : ∃ k : ℕ, k ≡ j [MOD p] ∧ k ≡ (K n T qm p - 1) * qm [MOD K n T qm p] then h.choose else 0

noncomputable def E (n : ℕ) (T : Finset ℕ) (qm : ℕ) : Finset ℤ :=
  (S T qm).biUnion (fun p => (Finset.Ico 1 p).image (fun j => ((e n T qm p j : ℕ) : ℤ)))

noncomputable def H (n : ℕ) (T : Finset ℕ) (qm : ℕ) : Finset ℤ := T.image (fun q : ℕ => -(q : ℤ)) ∪ E n T qm

lemma S_prime (T : Finset ℕ) (qm : ℕ) {p : ℕ} (hp : p ∈ S T qm) : p.Prime ∧ p ∉ T ∧ p < qm := by
  unfold S at hp; simp only [Finset.mem_filter, Finset.mem_range] at hp; exact ⟨hp.2.1, hp.2.2, hp.1⟩

lemma M_pos (n : ℕ) (T : Finset ℕ) (qm : ℕ) : 0 < M n T qm := by
  unfold M; apply Finset.prod_pos; intro l hl
  simp only [Finset.mem_filter] at hl; exact hl.2.1.pos

lemma K_pos (n : ℕ) (T : Finset ℕ) (qm p : ℕ) : 0 < K n T qm p := by
  unfold K; apply Nat.mul_pos (M_pos n T qm); apply Finset.prod_pos; intro l hl
  exact (S_prime T qm (Finset.mem_of_mem_erase hl)).1.pos

lemma coprime_K (n : ℕ) (T : Finset ℕ) (qm : ℕ) {p : ℕ} (hp : p ∈ S T qm) : p.Coprime (K n T qm p) := by
  have hpp := (S_prime T qm hp).1
  unfold K M
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.prod_right; intro l hl
    simp only [Finset.mem_filter] at hl
    exact (Nat.coprime_primes hpp hl.2.1).mpr (fun h => hl.2.2 (h ▸ hp))
  · apply Nat.Coprime.prod_right; intro l hl
    exact (Nat.coprime_primes hpp (S_prime T qm (Finset.mem_of_mem_erase hl)).1).mpr
      (fun h => (Finset.ne_of_mem_erase hl) h.symm)

lemma e_spec (n : ℕ) (T : Finset ℕ) (qm : ℕ) {p : ℕ} (hp : p ∈ S T qm) (j : ℕ) :
    e n T qm p j ≡ j [MOD p] ∧ e n T qm p j ≡ (K n T qm p - 1) * qm [MOD K n T qm p] := by
  have hex : ∃ k : ℕ, k ≡ j [MOD p] ∧ k ≡ (K n T qm p - 1) * qm [MOD K n T qm p] :=
    ⟨(Nat.chineseRemainder (coprime_K n T qm hp) j ((K n T qm p - 1) * qm)).1,
      (Nat.chineseRemainder (coprime_K n T qm hp) j ((K n T qm p - 1) * qm)).2⟩
  unfold e; rw [dif_pos hex]; exact hex.choose_spec

lemma e_add_dvd (n : ℕ) (T : Finset ℕ) (qm : ℕ) {p l : ℕ} (hp : p ∈ S T qm) (j : ℕ) (hl : l ∣ K n T qm p) :
    (l : ℤ) ∣ (e n T qm p j : ℤ) + qm := by
  have h2 := (e_spec n T qm hp j).2
  rw [Nat.modEq_iff_dvd] at h2
  have hK := K_pos n T qm p
  have hcast : (((K n T qm p - 1) * qm : ℕ) : ℤ) = ((K n T qm p : ℤ) - 1) * qm := by
    push_cast [Nat.cast_sub (show 1 ≤ K n T qm p by omega)]; ring
  rw [hcast] at h2
  have hl' : (l : ℤ) ∣ (K n T qm p : ℤ) := by exact_mod_cast hl
  have h3 : (l : ℤ) ∣ ((K n T qm p : ℤ) - 1) * qm - e n T qm p j := hl'.trans h2
  have h4 : (l : ℤ) ∣ (K n T qm p : ℤ) * qm := dvd_mul_of_dvd_left hl' _
  have := dvd_sub h4 h3
  have e5 : (K n T qm p : ℤ) * qm - (((K n T qm p : ℤ) - 1) * qm - e n T qm p j) =
      (e n T qm p j : ℤ) + qm := by ring
  rwa [e5] at this

lemma e_not_dvd (n : ℕ) (T : Finset ℕ) (qm : ℕ) {p j : ℕ} (hp : p ∈ S T qm) (hj : j ∈ Finset.Ico 1 p) :
    ¬ (p : ℤ) ∣ (e n T qm p j : ℤ) := by
  intro h
  have h1 := (e_spec n T qm hp j).1
  have h2 : p ∣ e n T qm p j := by exact_mod_cast h
  rw [Finset.mem_Ico] at hj
  have : e n T qm p j % p = j % p := h1
  rw [Nat.mod_eq_zero_of_dvd h2, Nat.mod_eq_of_lt hj.2] at this
  omega


lemma H_card (n : ℕ) (T : Finset ℕ) (qm : ℕ) (hT : T.card = n) :
    (H n T qm).card ≤ n + qm * qm := by
  unfold H
  calc _ ≤ (T.image (fun q : ℕ => -(q : ℤ))).card + (E n T qm).card := Finset.card_union_le _ _
    _ ≤ n + qm * qm := by
      gcongr
      · exact (Finset.card_image_le).trans hT.le
      · unfold E
        calc _ ≤ ∑ p ∈ S T qm, ((Finset.Ico 1 p).image
              (fun j => ((e n T qm p j : ℕ) : ℤ))).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ S T qm, qm := Finset.sum_le_sum (fun p hp => (Finset.card_image_le).trans
              (by rw [Nat.card_Ico]; have := (S_prime T qm hp).2.2; omega))
          _ = (S T qm).card * qm := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ qm * qm := by
              gcongr; unfold S; exact (Finset.card_filter_le _ _).trans (by simp)

lemma admissible (n : ℕ) (T : Finset ℕ) (qm : ℕ) (hP : Permitted n T) (hqm : qm ∈ T) :
    ∀ l : ℕ, l.Prime → ∃ c : ℤ, ∀ h ∈ H n T qm, ¬ (l : ℤ) ∣ h - c := by
  intro l hl
  have hTprime : ∀ q ∈ T, q.Prime := fun q hq => (hP.2.1 q hq).1
  by_cases hlS : l ∈ S T qm
  · refine ⟨0, fun h hh hd => ?_⟩
    have hlT := (S_prime T qm hlS).2.1
    unfold H at hh
    rcases Finset.mem_union.mp hh with hh | hh
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
      have h1 := int_dvd_nat_of_neg hd
      have h2 := (Nat.prime_dvd_prime_iff_eq hl (hTprime q hq)).mp h1
      exact hlT (h2 ▸ hq)
    · unfold E at hh
      obtain ⟨p, hp, hh⟩ := Finset.mem_biUnion.mp hh
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
      rw [sub_zero] at hd
      by_cases hpl : p = l
      · subst hpl; exact e_not_dvd n T qm hp hj hd
      · have hlK : l ∣ K n T qm p := dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨fun h => hpl h.symm, hlS⟩)) _
        have h1 := e_add_dvd n T qm hp j hlK
        have h2 : (l : ℤ) ∣ (qm : ℤ) := by have := dvd_sub h1 hd; simpa using this
        have h3 : l ∣ qm := by exact_mod_cast h2
        have h4 := (Nat.prime_dvd_prime_iff_eq hl (hTprime qm hqm)).mp h3
        exact hlT (h4 ▸ hqm)
  · by_cases hB : l ≤ Bnd n qm
    · have hlM : l ∣ M n T qm := Finset.dvd_prod_of_mem _
        (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hl, hlS⟩)
      obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ q ∈ T, ¬ (l : ℤ) ∣ -(q : ℤ) - c := by
        by_cases hln : l ≤ n
        · obtain ⟨c0, hc0, hc0'⟩ := hP.2.2 l hl hln
          refine ⟨-(c0 : ℤ), fun q hq hd => hc0' q hq ?_⟩
          have hd' : (l : ℤ) ∣ (q : ℤ) - c0 := by
            have := dvd_neg.mpr hd
            rwa [show -(-(q : ℤ) - -(c0 : ℤ)) = (q : ℤ) - c0 by ring] at this
          have hmod : (q : ℤ) % l = (c0 : ℤ) % l := ((Int.modEq_iff_dvd).mpr hd').symm
          have : ((q % l : ℕ) : ℤ) = (c0 : ℤ) := by
            rw [Int.natCast_mod, hmod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hc0)]
          exact_mod_cast this
        · obtain ⟨c, hc⟩ := miss_class (T.image (fun q : ℕ => -(q : ℤ))) l
            (lt_of_le_of_lt Finset.card_image_le (by rw [hP.1]; omega))
          exact ⟨c, fun q hq => hc _ (Finset.mem_image_of_mem _ hq)⟩
      refine ⟨c, fun h hh hd => ?_⟩
      unfold H at hh
      rcases Finset.mem_union.mp hh with hh | hh
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hh
        exact hc q hq hd
      · unfold E at hh
        obtain ⟨p, hp, hh⟩ := Finset.mem_biUnion.mp hh
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
        have h1 := e_add_dvd n T qm hp j (dvd_mul_of_dvd_left hlM _)
        apply hc qm hqm
        have h2 := dvd_sub hd h1
        have e5 : (e n T qm p j : ℤ) - c - ((e n T qm p j : ℤ) + qm) = -(qm : ℤ) - c := by ring
        rwa [e5] at h2
    · exact miss_class _ l (lt_of_le_of_lt (H_card n T qm hP.1) (by unfold Bnd at hB; omega))

end OMA.Aux398545

open OMA.S_oeis_a398545 OMA.Aux398545 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398545.main := by
  intro hPTC n hn
  have hne : {m : ℕ | ∃ T : Finset ℕ, Permitted n T ∧ m ∈ T ∧ ∀ q ∈ T, q ≤ m}.Nonempty := by
    obtain ⟨T, hT⟩ := permitted_exists n
    have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hT.1]; omega)
    exact ⟨T.max' hTne, T, hT, T.max'_mem hTne, fun q hq => T.le_max' q hq⟩
  obtain ⟨T, hP, hqm, hle⟩ := Nat.sInf_mem hne
  change Permitted n T at hP
  change a n ∈ T at hqm
  change ∀ q ∈ T, q ≤ a n at hle
  have hTprime : ∀ q ∈ T, q.Prime := fun q hq => (hP.2.1 q hq).1
  have hH := hPTC (H n T (a n)) (admissible n T (a n) hP hqm)
  refine (hH.sdiff (Set.finite_Iic (3 * a n + 3))).mono ?_
  rintro m ⟨hm, hmB⟩
  simp only [Set.mem_Iic, not_le, Set.mem_ofPred_eq] at hm hmB
  have hsub : ∀ q ∈ T, (m - q).Prime := by
    intro q hq
    have h1 := hm (-(q : ℤ)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
    have hq' : q ≤ a n := hle q hq
    have e1 : ((m : ℤ) + -(q : ℤ)) = ((m - q : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : q ≤ m)]; ring
    rw [e1, Int.natAbs_natCast] at h1
    exact h1.2
  have hdiv : ∀ p ∈ S T (a n), p ∣ m := by
    intro p hp
    obtain ⟨hpp, -, hplt⟩ := S_prime T (a n) hp
    by_contra hnd
    have hr : m % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hrl : m % p < p := Nat.mod_lt _ hpp.pos
    have hj : p - m % p ∈ Finset.Ico 1 p := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hmem : ((e n T (a n) p (p - m % p) : ℕ) : ℤ) ∈ H n T (a n) :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨_, hj, rfl⟩⟩)
    have h1 := hm _ hmem
    have e1 : ((m : ℤ) + ((e n T (a n) p (p - m % p) : ℕ) : ℤ)) =
        ((m + e n T (a n) p (p - m % p) : ℕ) : ℤ) := by push_cast; ring
    rw [e1, Int.natAbs_natCast] at h1
    have hmod : (m + e n T (a n) p (p - m % p)) % p = 0 := by
      have h2 : e n T (a n) p (p - m % p) % p = (p - m % p) % p := (e_spec n T (a n) hp _).1
      rw [Nat.add_mod, h2, Nat.mod_eq_of_lt (show p - m % p < p by omega)]
      rw [show m % p + (p - m % p) = p by omega, Nat.mod_self]
    have h3 := (Nat.prime_dvd_prime_iff_eq hpp h1.2).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have hG : ∀ p, p < a n → ((p.Prime ∧ p ≤ m / 2 ∧ (m - p).Prime) ↔ p ∈ T) := by
    intro p hp
    constructor
    · rintro ⟨hpp, -, hmp⟩
      by_contra hpT
      have hpS : p ∈ S T (a n) := by
        unfold S; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hp, hpp, hpT⟩
      have h1 : p ∣ m - p := Nat.dvd_sub (hdiv p hpS) dvd_rfl
      have h2 := (Nat.prime_dvd_prime_iff_eq hpp hmp).mp h1
      omega
    · intro hpT
      refine ⟨hTprime p hpT, ?_, hsub p hpT⟩
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  have hGq : (a n).Prime ∧ a n ≤ m / 2 ∧ (m - a n).Prime := by
    refine ⟨hTprime _ hqm, ?_, hsub _ hqm⟩
    rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
  refine ⟨?_, ?_⟩
  · have h1 := hsub _ hqm
    have hodd1 : Odd (m - a n) := by
      rcases h1.eq_two_or_odd' with h | h
      · omega
      · exact h
    have hodd2 : Odd (a n) := (hP.2.1 _ hqm).2
    have := hodd1.add_odd hodd2
    rwa [Nat.sub_add_cancel (by omega)] at this
  · unfold goldbachPrime
    have hcount : Nat.count (fun p => p.Prime ∧ p ≤ m / 2 ∧ (m - p).Prime) (a n) = n - 1 := by
      rw [Nat.count_eq_card_filter_range]
      have hset : (Finset.range (a n)).filter (fun p => p.Prime ∧ p ≤ m / 2 ∧ (m - p).Prime) =
          T.erase (a n) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hp, hGp⟩; exact ⟨by omega, (hG p hp).mp hGp⟩
        · rintro ⟨hne', hpT⟩
          have hp : p < a n := lt_of_le_of_ne (hle p hpT) hne'
          exact ⟨hp, (hG p hp).mpr hpT⟩
      rw [hset, Finset.card_erase_of_mem hqm, hP.1]
    rw [← hcount]
    exact Nat.nth_count hGq

-- The statement statements/oeis-a398545.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
