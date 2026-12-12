import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2`

Closes `[(3, 3, false), (7, 1, true), (13, 1, false), (29, 1, false), (37, 1, false)]` with cutoff `81`,
`5` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `caee3b7a8f6b62e8f0d82681eae775bba97f1661`
  (blob `f863c50d0ef2a007c7161cde8ff3e7fcbd9e6648`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), symbolic prime-power
  self-lifting (`cover_pow_self`), modular residue lifting (`cover_pow_res`), and self-certifying
  pure-`Nat` `decide +kernel` tail-walker certificate framework, formalized by Math Neon 3 for `@bdolan02`.
-/

namespace Erdos470Cutoff81H2Proof

/- ### Part 1: Basic `sigmaPE` and divisor-sum utilities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    have : (q - 1) * p + p = q * p := by
      calc (q - 1) * p + p = (q - 1 + 1) * p := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    have : q * (p - 1) + q = q * p := by
      calc q * (p - 1) + q = q * (p - 1 + 1) := by ring
        _ = q * p := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have h3 : (q - 1) * p * sigmaPE p a ≤ q * (p - 1) * sigmaPE p a := Nat.mul_le_mul_right _ h2
  have h4 : q * ((p - 1) * sigmaPE p a) < q * (p * p ^ a) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : p * ((q - 1) * sigmaPE p a) < p * (q * p ^ a) := by
    calc p * ((q - 1) * sigmaPE p a) = (q - 1) * p * sigmaPE p a := by ring
      _ ≤ q * (p - 1) * sigmaPE p a := h3
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := h4
      _ = p * (q * p ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [Finset.sum_range_succ]
    have hprev : ∑ x ∈ Finset.range (e + 1), p ^ x = ∑ d ∈ (p ^ e).divisors, d := by
      rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
    rw [hprev, ih]; rfl

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (Nat.coprime_primes hp hq).mpr (Nat.ne_of_lt hlt)

private lemma le_pow_of_pos {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hdiv_eq : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
  have hprop_gt : n < ∑ d ∈ n.properDivisors, d := by omega
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff hT_sub (f := id)
  simp only [id_eq] at hs
  omega

/- ### Part 2: Certified interval-union subset-sum checker (`subsetSumIvs`) -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: xs =>
    if iv.2 + 1 < x.1 then iv :: x :: xs
    else if x.2 + 1 < iv.1 then x :: insertIv iv xs
    else insertIv (min iv.1 x.1, max iv.2 x.2) xs

private def unionIvs (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => acc
  | iv :: rest => unionIvs (insertIv iv acc) rest

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs ivs (ivs.map fun (a, b) => (a + d, b + d))

private def inIvs (ivs : List (ℕ × ℕ)) (t : ℕ) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (insertIv iv ivs) t) :
    (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs ivs t := by
  induction ivs generalizing iv with
  | nil =>
    rcases h with ⟨x, hx, h1, h2⟩
    simp only [insertIv, List.mem_singleton] at hx
    subst hx; exact Or.inl ⟨h1, h2⟩
  | cons x xs ih =>
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl ⟨hy1, hy2⟩
      · exact Or.inr ⟨y, hy', hy1, hy2⟩
    · rcases h with ⟨y, hy, hy1, hy2⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr ⟨y, List.mem_cons_self, hy1, hy2⟩
      · rcases ih ⟨y, hy', hy1, hy2⟩ with hL | ⟨z, hz, hz1, hz2⟩
        · exact Or.inl hL
        · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩
    · rcases ih h with ⟨hm1, hm2⟩ | ⟨z, hz, hz1, hz2⟩
      · by_cases ht : t ≤ iv.2
        · by_cases ht2 : iv.1 ≤ t
          · exact Or.inl ⟨ht2, ht⟩
          · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨x, List.mem_cons_self, by omega, by omega⟩
      · exact Or.inr ⟨z, List.mem_cons_of_mem x hz, hz1, hz2⟩

private lemma inIvs_unionIvs {acc src : List (ℕ × ℕ)} {t : ℕ}
    (h : inIvs (unionIvs acc src) t) :
    inIvs src t ∨ inIvs acc t := by
  induction src generalizing acc with
  | nil => exact Or.inr h
  | cons iv rest ih =>
    rcases ih h with hR | hA
    · rcases hR with ⟨x, hx, h1, h2⟩
      exact Or.inl ⟨x, List.mem_cons_of_mem iv hx, h1, h2⟩
    · rcases inIvs_insertIv hA with ⟨h1, h2⟩ | hAcc
      · exact Or.inl ⟨iv, List.mem_cons_self, h1, h2⟩
      · exact Or.inr hAcc

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs (subsetSumIvs l) t →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

/- ### Part 2B: Symbolic self-lifting (`L = 19`) and modular residue lifting -/

private lemma cover_step_mul_add {A F : Finset ℕ} {M q L : ℕ}
    (hL_pos : 0 < L) (hq : 2 ≤ q)
    (hA_sub : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hF_sub : ∀ d ∈ F, d ∣ M ∧ d < M ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hA_2L : 2 * L ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ M * q ∧ d < M * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ F, d) + q * ∑ d ∈ A, d ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A', d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ A, d
  set SF := ∑ d ∈ F, d
  let img := A.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro x hxF hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hF_sub (y * q) hxF).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hF | hI
    · have h := hF_sub d hF
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right M (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hA_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    rw [Finset.sum_union hdisj, himg_sum] at ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by clear * - hlow hstep; omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by clear * - hA_2L; omega)
          rw [Nat.le_div_iff_mul_le (by clear * - hq; omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          clear * - hqL this; omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by clear * - hqu_le hqL; omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by clear * - hq; omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; clear * - hmod hrem hqL; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL_pos
            clear * - hr_lt hq_le hstep hL_pos; omega
          · have hu_eq : u = SD - L := min_eq_left (by clear * - hcmp; omega)
            dsimp only [r]; rw [hu_eq]; clear * - hmid hqu_le; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; clear * - hqu_le hqL; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by clear * - hA_2L; omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by clear * - hmid hqS_add hstep; omega
        have hr_hi : t - q * SD ≤ SF - L := by clear * - ht2 hqS_add hmid hstep; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; clear * - hmid hqS_add hstep; omega

private lemma cover_pow_self {m q : ℕ} {D : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 2457 ≤ m) (hcop : m.Coprime q)
    (hstep : 2 * 19 + q * 19 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 19 ≤ t → t ≤ (∑ d ∈ D, d) - 19 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 19 ≤ t → t ≤ (∑ d ∈ D', d) - 19 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd h1 (dvd_refl q)
    rw [hcop.gcd_eq_one] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    clear * - hle hq; omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 19 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 19) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_step_res {A R : Finset ℕ} {M q L : ℕ}
    (hq : 2 ≤ q)
    (hA_sub : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hR_sub : ∀ d ∈ R, d ∣ M ∧ d < M ∧ ¬ q ∣ d)
    (hR_res : ∀ rem < q, ∃ T ⊆ R, (∑ d ∈ T, d) % q = rem)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ M * q ∧ d < M * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ R, d) + q * ∑ d ∈ A, d ∧
      (∀ t, q * L + ∑ d ∈ R, d ≤ t → t ≤ (∑ d ∈ A', d) - (q * L + ∑ d ∈ R, d) →
        ∃ T ⊆ A', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ A, d
  set SR := ∑ d ∈ R, d
  let img := A.image (· * q)
  have hdisj : Disjoint R img := by
    rw [Finset.disjoint_left]
    intro x hxR hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hR_sub (y * q) hxR).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨R ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hR | hI
    · have h := hR_sub d hR
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right M (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hA_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    rw [Finset.sum_union hdisj, himg_sum] at ht2
    have ht_le_q : t ≤ q * (SD - L) := by
      have h1 : SR + q * SD - (q * L + SR) = q * SD - q * L := by omega
      rw [h1, ← Nat.mul_sub_left_distrib] at ht2
      exact ht2
    obtain ⟨T1, hT1_sub, hT1_mod⟩ := hR_res (t % q) (Nat.mod_lt t (by omega))
    set s1 := ∑ d ∈ T1, d
    have hs1_le : s1 ≤ SR := Finset.sum_le_sum_of_subset hT1_sub
    have hq_dvd : q ∣ t - s1 := by
      have h1 : t = q * (t / q) + t % q := (Nat.div_add_mod t q).symm
      have h2 : s1 = q * (s1 / q) + s1 % q := (Nat.div_add_mod s1 q).symm
      refine ⟨t / q - s1 / q, ?_⟩
      have hdiv_le : s1 / q ≤ t / q := Nat.div_le_div_right (by clear * - ht1 hs1_le; omega)
      rw [Nat.mul_sub_left_distrib]
      clear * - h1 h2 hT1_mod hdiv_le ht1 hs1_le; omega
    set u := (t - s1) / q
    have hqu : q * u = t - s1 := Nat.mul_div_cancel' hq_dvd
    have hu_lo : L ≤ u := by
      have : q * L ≤ q * u := by rw [hqu]; clear * - ht1 hs1_le; omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hu_hi : u ≤ SD - L := by
      have : q * u ≤ q * (SD - L) := by rw [hqu]; clear * - ht_le_q; omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    obtain ⟨T2, hT2_sub, hT2_sum⟩ := hA_cov u hu_lo hu_hi
    let T2' := T2.image (· * q)
    have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2_sub
    have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1_sub hT2'_sub hdisj
    have hT2'_sum : ∑ d ∈ T2', d = q * u := by
      rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2_sub hx) y (hT2_sub hy) h),
        ← Finset.sum_mul, hT2_sum]; ring
    refine ⟨T1 ∪ T2', Finset.union_subset_union hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisjT, hT2'_sum, hqu]
    clear * - ht1 hs1_le; omega

private lemma cover_pow_res {m q L0 c : ℕ} {D R : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, L0 ≤ t → t ≤ (∑ d ∈ D, d) - L0 → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hR_sub : ∀ d ∈ R, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hR_bound : ∑ d ∈ R, d ≤ c * (q - 1))
    (hR_res : ∀ rem < q, ∃ T ⊆ R, (∑ d ∈ T, d) % q = rem) :
    ∃ D' : Finset ℕ, ∃ L' : ℕ,
      L' + c ≤ q ^ r * (L0 + c) ∧
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, L' ≤ t → t ≤ (∑ d ∈ D', d) - L' → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  induction r with
  | zero =>
    refine ⟨D, L0, ?_, ?_, ?_, hD_cov⟩
    · simp
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, Lr, hLr_le, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hR_sub' : ∀ d ∈ R, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have h := hR_sub d hd
      exact ⟨dvd_mul_of_dvd_left h.1 (q ^ r),
        lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), h.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ := cover_step_res hq hDr_sub hR_sub' hR_res hDr_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', q * Lr + ∑ d ∈ R, d, ?_, ?_, ?_, hD'_cov⟩
    · have hcq : c * (q - 1) + c = q * c := by
        calc c * (q - 1) + c = c * (q - 1 + 1) := by ring
          _ = c * q := by rw [Nat.sub_add_cancel (by clear * - hq; omega)]
          _ = q * c := mul_comm _ _
      have hdist : q * (Lr + c) = q * Lr + q * c := mul_add q Lr c
      have h1 : q * Lr + (∑ d ∈ R, d) + c ≤ q * (Lr + c) := by clear * - hR_bound hcq hdist; omega
      have h2 : q * (Lr + c) ≤ q * (q ^ r * (L0 + c)) := Nat.mul_le_mul_left q hLr_le
      have h3 : q * (q ^ r * (L0 + c)) = q ^ (r + 1) * (L0 + c) := by ring
      clear * - h1 h2 h3; omega
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ R, d) + q * ∑ d ∈ Dr, d) := by
        calc q * (2 * ∑ d ∈ Dr, d) = 2 * (q * ∑ d ∈ Dr, d) := by ring
          _ ≤ 2 * ((∑ d ∈ R, d) + q * ∑ d ∈ Dr, d) := by omega
      calc m * q ^ r * q = q * (m * q ^ r) := h1
        _ ≤ q * (2 * ∑ d ∈ Dr, d) := Nat.mul_le_mul_left q hDr_rat
        _ ≤ 2 * ((∑ d ∈ R, d) + q * ∑ d ∈ Dr, d) := h2


/- ### Part 3: Seed `2457 = 27 * 7 * 13`, modular residue witnesses, and symbolic `Delta ≥ 19` closure -/

private def setR3 : Finset ℕ := {1, 7}
private def setR13 : Finset ℕ := {1, 3, 7, 21}
private def setR29 : Finset ℕ := {1, 3, 7, 9, 13, 27}
private def setR37 : Finset ℕ := {1, 3, 7, 9, 13, 21, 27}

private lemma setR3_res : ∀ rem < 3, ∃ T ⊆ setR3, (∑ d ∈ T, d) % 3 = rem := by decide
private lemma setR13_res : ∀ rem < 13, ∃ T ⊆ setR13, (∑ d ∈ T, d) % 13 = rem := by decide
private lemma setR29_res : ∀ rem < 29, ∃ T ⊆ setR29, (∑ d ∈ T, d) % 29 = rem := by decide
private def wit37Table : List (Finset ℕ) :=
  [∅, {1}, {3, 9, 27}, {3}, {1, 3}, {1, 7, 13, 21}, {9, 13, 21}, {7}, {1, 7}, {9}, {3, 7},
   {21, 27}, {3, 9}, {13}, {1, 13}, {3, 9, 13, 27}, {7, 9}, {1, 7, 9}, {7, 21, 27}, {3, 7, 9},
   {7, 13}, {21}, {9, 13}, {3, 7, 13}, {3, 21}, {3, 9, 13}, {1, 3, 9, 13}, {27}, {7, 21},
   {7, 9, 13}, {9, 21}, {3, 7, 21}, {3, 7, 9, 13}, {3, 9, 21}, {13, 21}, {1, 13, 21}, {9, 27}]

private lemma setR37_res : ∀ rem < 37, ∃ T ⊆ setR37, (∑ d ∈ T, d) % 37 = rem := by
  have hok : ∀ rem < 37, wit37Table.getD rem ∅ ⊆ setR37 ∧ (∑ d ∈ wit37Table.getD rem ∅, d) % 37 = rem := by decide
  intro rem hrem
  exact ⟨wit37Table.getD rem ∅, (hok rem hrem).1, (hok rem hrem).2⟩

private lemma setR3_sum : ∑ d ∈ setR3, d = 8 := by decide
private lemma setR13_sum : ∑ d ∈ setR13, d = 32 := by decide
private lemma setR29_sum : ∑ d ∈ setR29, d = 60 := by decide
private lemma setR37_sum : ∑ d ∈ setR37, d = 81 := by decide

private lemma setR3_prop : ∀ d ∈ setR3, d ∣ 2457 ∧ d < 2457 ∧ ¬ 3 ∣ d := by decide
private lemma setR13_prop : ∀ d ∈ setR13, d ∣ 2457 ∧ d < 2457 ∧ ¬ 13 ∣ d := by decide
private lemma setR29_prop : ∀ d ∈ setR29, d ∣ 2457 ∧ d < 2457 ∧ ¬ 29 ∣ d := by decide
private lemma setR37_prop : ∀ d ∈ setR37, d ∣ 2457 ∧ d < 2457 ∧ ¬ 37 ∣ d := by decide

private def listM0 : List ℕ := [1, 3, 7, 9, 13, 21, 27, 39, 63, 91, 117, 189, 273, 351, 819]
private lemma listM0_nodup : listM0.Nodup := by decide
private lemma listM0_prop : ∀ d ∈ listM0, d ∣ 2457 ∧ d < 2457 := by decide
private lemma listM0_sum : ∑ d ∈ listM0.toFinset, d = 2023 := by decide
private lemma listM0_iv : (19, 2004) ∈ subsetSumIvs listM0 := by decide +kernel

private lemma cover_delta_ge19
    {e3 e13 e29 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Delta : ℕ}
    (he3 : 3 ≤ e3) (he13 : 1 ≤ e13) (he29 : 1 ≤ e29) (he37 : 1 ≤ e37)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 83 ≤ p1) (hp2_lo : 89 ≤ p2) (hp3_lo : 97 ≤ p3) (hp4_lo : 101 ≤ p4) (hp5_lo : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hp1_hi : p1 < 824) (hp2_hi : p2 < 1463) (hp3_hi : p3 < 3718) (hp4_hi : p4 < 23010) (hp5_hi : p5 < 5241284)
    (hDelta_lo : 19 ≤ Delta)
    (hDelta_lt : 10 * Delta < 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :
    ∃ T ⊆ (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      ∑ d ∈ T, d = Delta := by
  set n := 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hD0_sub : ∀ d ∈ listM0.toFinset, d ∣ 2457 ∧ d < 2457 := fun d hd =>
    listM0_prop d (List.mem_toFinset.mp hd)
  have hD0_rat : 2457 ≤ 2 * ∑ d ∈ listM0.toFinset, d := by rw [listM0_sum]; decide
  have hD0_cov : ∀ t, 19 ≤ t → t ≤ (∑ d ∈ listM0.toFinset, d) - 19 →
      ∃ T ⊆ listM0.toFinset, ∑ d ∈ T, d = t := by
    rw [listM0_sum]
    intro t h1 h2
    exact subsetSumIvs_sound listM0 listM0_nodup t ⟨(19, 2004), listM0_iv, h1, h2⟩
  -- Step 1: Lift across 29^1 and 37^1
  obtain ⟨D29, hD29_sub, hD29_rat, hD29_cov⟩ :=
    cover_pow_self (m := 2457) (q := 29) 1 (by decide) (by decide) (by decide)
      (by rw [listM0_sum]; decide) hD0_sub hD0_rat hD0_cov
  have hD29_m : 2457 * 29 ^ 1 = 71253 := by decide
  rw [hD29_m] at hD29_sub hD29_rat
  obtain ⟨D37, hD37_sub, hD37_rat, hD37_cov⟩ :=
    cover_pow_self (m := 71253) (q := 37) 1 (by decide) (by decide) (by decide)
      (by clear * - hD29_rat; omega) hD29_sub hD29_rat hD29_cov
  have hD37_m : 71253 * 37 ^ 1 = 2636361 := by decide
  rw [hD37_m] at hD37_sub hD37_rat
  -- Coprimality of 2636361 with tail primes > 37
  have hcop_26 : ∀ {q : ℕ}, q.Prime → 37 < q → (2636361 : ℕ).Coprime q := fun {q} hq hgt => by
    have h1 : Nat.Coprime 3 q := prime_coprime_of_lt (by decide) hq (by omega)
    have h2 : Nat.Coprime 7 q := prime_coprime_of_lt (by decide) hq (by omega)
    have h3 : Nat.Coprime 13 q := prime_coprime_of_lt (by decide) hq (by omega)
    have h4 : Nat.Coprime 29 q := prime_coprime_of_lt (by decide) hq (by omega)
    have h5 : Nat.Coprime 37 q := prime_coprime_of_lt (by decide) hq (by omega)
    have h27 : Nat.Coprime 27 q := by rw [show (27 : ℕ) = 3 ^ 3 by decide]; exact h1.pow_left 3
    rw [show (2636361 : ℕ) = 27 * 7 * 13 * 29 * 37 by decide]
    exact (((h27.mul_left h2).mul_left h3).mul_left h4).mul_left h5
  -- Step 2: Lift across p1^a1 .. p5^a5 via cover_pow_self
  have hp1_pow : 83 ≤ p1 ^ a1 := le_trans hp1_lo (Nat.le_self_pow (by clear * - ha1; omega) p1)
  have hp2_pow : 89 ≤ p2 ^ a2 := le_trans hp2_lo (Nat.le_self_pow (by clear * - ha2; omega) p2)
  have hp3_pow : 97 ≤ p3 ^ a3 := le_trans hp3_lo (Nat.le_self_pow (by clear * - ha3; omega) p3)
  have hp4_pow : 101 ≤ p4 ^ a4 := le_trans hp4_lo (Nat.le_self_pow (by clear * - ha4; omega) p4)
  have hp5_pow : 103 ≤ p5 ^ a5 := le_trans hp5_lo (Nat.le_self_pow (by clear * - ha5; omega) p5)
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self (m := 2636361) (q := p1) a1 (by clear * - hp1_lo; omega) (by decide)
      (hcop_26 hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hD37_rat hp1_hi; omega) hD37_sub hD37_rat hD37_cov
  have hM1_ge : 2636361 * 83 ≤ 2636361 * p1 ^ a1 := Nat.mul_le_mul_left _ hp1_pow
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self (m := 2636361 * p1 ^ a1) (q := p2) a2 (by clear * - hp2_lo; omega)
      (by clear * - hM1_ge; omega)
      ((hcop_26 hp2_p (by clear * - hp2_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1))
      (by clear * - hD1_rat hM1_ge hp2_hi; omega) hD1_sub hD1_rat hD1_cov
  have hM2_ge : 2636361 * 83 * 89 ≤ 2636361 * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2_pow
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self (m := 2636361 * p1 ^ a1 * p2 ^ a2) (q := p3) a3 (by clear * - hp3_lo; omega)
      (by clear * - hM2_ge; omega)
      (((hcop_26 hp3_p (by clear * - hp3_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
        ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2))
      (by clear * - hD2_rat hM2_ge hp3_hi; omega) hD2_sub hD2_rat hD2_cov
  have hM3_ge : 2636361 * 83 * 89 * 97 ≤ 2636361 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3_pow
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self (m := 2636361 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (q := p4) a4 (by clear * - hp4_lo; omega)
      (by clear * - hM3_ge; omega)
      ((((hcop_26 hp4_p (by clear * - hp4_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
        ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
        ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3))
      (by clear * - hD3_rat hM3_ge hp4_hi; omega) hD3_sub hD3_rat hD3_cov
  have hM4_ge : 2636361 * 83 * 89 * 97 * 101 ≤ 2636361 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul hM3_ge hp4_pow
  obtain ⟨Dt, hDt_sub, hDt_rat, hDt_cov⟩ :=
    cover_pow_self (m := 2636361 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (q := p5) a5 (by clear * - hp5_lo; omega)
      (by clear * - hM4_ge; omega)
      (((((hcop_26 hp5_p (by clear * - hp5_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp5_p (by clear * - hp12 hp23 hp34 hp45; omega)).pow_left a1)).mul_left
        ((prime_coprime_of_lt hp2_p hp5_p (by clear * - hp23 hp34 hp45; omega)).pow_left a2)).mul_left
        ((prime_coprime_of_lt hp3_p hp5_p (by clear * - hp34 hp45; omega)).pow_left a3)).mul_left
        ((prime_coprime_of_lt hp4_p hp5_p (by clear * - hp45; omega)).pow_left a4))
      (by clear * - hD4_rat hM4_ge hp5_hi; omega) hD4_sub hD4_rat hD4_cov
  set Mtail := 2636361 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hMt_ge : 19651844102045337 ≤ Mtail := by
    have hmul := Nat.mul_le_mul hM4_ge hp5_pow
    have hval : 2636361 * 83 * 89 * 97 * 101 * 103 = 19651844102045337 := by decide
    rw [hval] at hmul; exact hmul
  have hMt_dvd_n : Mtail ∣ n := by
    refine ⟨3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1) * 37 ^ (e37 - 1), ?_⟩
    have h3 : 3 ^ 3 * 3 ^ (e3 - 3) = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have h13 : 13 ^ 1 * 13 ^ (e13 - 1) = 13 ^ e13 := by rw [← pow_add, Nat.add_sub_cancel' he13]
    have h29 : 29 ^ 1 * 29 ^ (e29 - 1) = 29 ^ e29 := by rw [← pow_add, Nat.add_sub_cancel' he29]
    have h37 : 37 ^ 1 * 37 ^ (e37 - 1) = 37 ^ e37 := by rw [← pow_add, Nat.add_sub_cancel' he37]
    dsimp only [n, Mtail]
    rw [← h3, ← h13, ← h29, ← h37]
    ring
  have hMt_le_n : Mtail ≤ n := Nat.le_of_dvd (by clear * - hDelta_lt; omega) hMt_dvd_n
  -- Step 3: Modular residue lifting across 3^(e3-3), 13^(e13-1), 29^(e29-1), 37^(e37-1)
  have h2457_dvd_Mt : 2457 ∣ Mtail :=
    ⟨29 * 37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [Mtail]; ring⟩
  have hR3_Mt : ∀ d ∈ setR3, d ∣ Mtail ∧ d < Mtail ∧ ¬ 3 ∣ d := fun d hd => by
    have h := setR3_prop d hd
    exact ⟨dvd_trans h.1 h2457_dvd_Mt, lt_of_lt_of_le h.2.1 (by clear * - hMt_ge; omega), h.2.2⟩
  obtain ⟨E1, L1, hL1_le, hE1_sub, hE1_rat, hE1_cov⟩ :=
    cover_pow_res (r := e3 - 3) (c := 4) (by decide) hDt_sub hDt_rat hDt_cov hR3_Mt
      (by rw [setR3_sum]) setR3_res
  set M_e1 := Mtail * 3 ^ (e3 - 3)
  have hMt_le_Me1 : Mtail ≤ M_e1 := Nat.le_mul_of_pos_right Mtail (Nat.pow_pos (by decide))
  have hR13_Me1 : ∀ d ∈ setR13, d ∣ M_e1 ∧ d < M_e1 ∧ ¬ 13 ∣ d := fun d hd => by
    have h := setR13_prop d hd
    exact ⟨dvd_mul_of_dvd_left (dvd_trans h.1 h2457_dvd_Mt) _,
      lt_of_lt_of_le h.2.1 (by clear * - hMt_ge hMt_le_Me1; omega), h.2.2⟩
  obtain ⟨E2, L2, hL2_le, hE2_sub, hE2_rat, hE2_cov⟩ :=
    cover_pow_res (r := e13 - 1) (c := 3) (by decide) hE1_sub hE1_rat hE1_cov hR13_Me1
      (by rw [setR13_sum]; decide) setR13_res
  set M_e2 := M_e1 * 13 ^ (e13 - 1)
  have hMe1_le_Me2 : M_e1 ≤ M_e2 := Nat.le_mul_of_pos_right M_e1 (Nat.pow_pos (by decide))
  have hR29_Me2 : ∀ d ∈ setR29, d ∣ M_e2 ∧ d < M_e2 ∧ ¬ 29 ∣ d := fun d hd => by
    have h := setR29_prop d hd
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h.1 h2457_dvd_Mt) _) _,
      lt_of_lt_of_le h.2.1 (by clear * - hMt_ge hMt_le_Me1 hMe1_le_Me2; omega), h.2.2⟩
  obtain ⟨E3, L3, hL3_le, hE3_sub, hE3_rat, hE3_cov⟩ :=
    cover_pow_res (r := e29 - 1) (c := 3) (by decide) hE2_sub hE2_rat hE2_cov hR29_Me2
      (by rw [setR29_sum]; decide) setR29_res
  set M_e3 := M_e2 * 29 ^ (e29 - 1)
  have hMe2_le_Me3 : M_e2 ≤ M_e3 := Nat.le_mul_of_pos_right M_e2 (Nat.pow_pos (by decide))
  have hR37_Me3 : ∀ d ∈ setR37, d ∣ M_e3 ∧ d < M_e3 ∧ ¬ 37 ∣ d := fun d hd => by
    have h := setR37_prop d hd
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h.1 h2457_dvd_Mt) _) _) _,
      lt_of_lt_of_le h.2.1 (by clear * - hMt_ge hMt_le_Me1 hMe1_le_Me2 hMe2_le_Me3; omega), h.2.2⟩
  obtain ⟨E4, L4, hL4_le, hE4_sub, hE4_rat, hE4_cov⟩ :=
    cover_pow_res (r := e37 - 1) (c := 3) (by decide) hE3_sub hE3_rat hE3_cov hR37_Me3
      (by rw [setR37_sum]; decide) setR37_res
  have hn_eq_MtQ : M_e3 * 37 ^ (e37 - 1) = n := by
    have h3 : 3 ^ 3 * 3 ^ (e3 - 3) = 3 ^ e3 := by rw [← pow_add, Nat.add_sub_cancel' he3]
    have h13 : 13 ^ 1 * 13 ^ (e13 - 1) = 13 ^ e13 := by rw [← pow_add, Nat.add_sub_cancel' he13]
    have h29 : 29 ^ 1 * 29 ^ (e29 - 1) = 29 ^ e29 := by rw [← pow_add, Nat.add_sub_cancel' he29]
    have h37 : 37 ^ 1 * 37 ^ (e37 - 1) = 37 ^ e37 := by rw [← pow_add, Nat.add_sub_cancel' he37]
    dsimp only [M_e3, M_e2, M_e1, Mtail, n]
    rw [← h3, ← h13, ← h29, ← h37]
    ring
  set Q := 3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1) * 37 ^ (e37 - 1)
  have hL4_le_32Q : L4 ≤ 32 * Q := by
    have hp3 : 1 ≤ 3 ^ (e3 - 3) := Nat.pow_pos (by decide)
    have hp13 : 1 ≤ 13 ^ (e13 - 1) := Nat.pow_pos (by decide)
    have hp29 : 1 ≤ 29 ^ (e29 - 1) := Nat.pow_pos (by decide)
    have h1 : L1 ≤ 23 * 3 ^ (e3 - 3) := by clear * - hL1_le; omega
    have h2 : L2 ≤ 26 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1)) := by
      have ha : L1 + 3 ≤ 26 * 3 ^ (e3 - 3) := by clear * - h1 hp3; omega
      have hb := Nat.mul_le_mul_left (13 ^ (e13 - 1)) ha
      have hc : 13 ^ (e13 - 1) * (26 * 3 ^ (e3 - 3)) = 26 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1)) := by ring
      clear * - hL2_le hb hc; omega
    have h3 : L3 ≤ 29 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1)) := by
      have h12 : 1 ≤ 3 ^ (e3 - 3) * 13 ^ (e13 - 1) := Nat.mul_pos hp3 hp13
      have ha : L2 + 3 ≤ 29 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1)) := by clear * - h2 h12; omega
      have hb := Nat.mul_le_mul_left (29 ^ (e29 - 1)) ha
      have hc : 29 ^ (e29 - 1) * (29 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1))) =
          29 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1)) := by ring
      clear * - hL3_le hb hc; omega
    have h123 : 1 ≤ 3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1) := Nat.mul_pos (Nat.mul_pos hp3 hp13) hp29
    have ha : L3 + 3 ≤ 32 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1)) := by clear * - h3 h123; omega
    have hb := Nat.mul_le_mul_left (37 ^ (e37 - 1)) ha
    have hc : 37 ^ (e37 - 1) * (32 * (3 ^ (e3 - 3) * 13 ^ (e13 - 1) * 29 ^ (e29 - 1))) = 32 * Q := by
      dsimp only [Q]; ring
    clear * - hL4_le hb hc; omega
  have hQ_lt : Q < 50886 := by
    by_contra hge
    have h1 : 19651844102045337 * 50886 ≤ n := by
      have : n = Mtail * Q := by rw [← hn_eq_MtQ]; dsimp only [M_e3, M_e2, M_e1, Q]; ring
      rw [this]; exact Nat.mul_le_mul hMt_ge (by clear * - hge; omega)
    have h2 : 10 ^ 21 ≤ 19651844102045337 * 50886 := by decide
    clear * - h1 h2 hn_lt; omega
  by_cases hlow : Delta ≤ (∑ d ∈ Dt, d) - 19
  · obtain ⟨T, hT_sub, hT_sum⟩ := hDt_cov Delta hDelta_lo hlow
    refine ⟨T, fun d hd => ?_, hT_sum⟩
    have h := hDt_sub d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h.1 hMt_dvd_n, lt_of_lt_of_le h.2 hMt_le_n⟩
  · have hDelta_ge_L4 : L4 ≤ Delta := by
      clear * - hlow hDt_rat hMt_ge hL4_le_32Q hQ_lt; omega
    have hE4_rat' : n ≤ 2 * ∑ d ∈ E4, d := by rwa [hn_eq_MtQ] at hE4_rat
    have hDelta_hi_E4 : Delta ≤ (∑ d ∈ E4, d) - L4 := by
      have hL4_small : 5 * (32 * Q) < 19651844102045337 := by clear * - hQ_lt; omega
      clear * - hDelta_lt hE4_rat' hL4_le_32Q hL4_small hMt_ge hMt_le_n; omega
    obtain ⟨T, hT_sub, hT_sum⟩ := hE4_cov Delta hDelta_ge_L4 hDelta_hi_E4
    refine ⟨T, fun d hd => ?_, hT_sum⟩
    have h := hE4_sub d (hT_sub hd)
    rw [hn_eq_MtQ] at h
    exact Nat.mem_properDivisors.mpr h

/- ### Part 4: Certified 800-quad base filter, prime lists, and self-certifying tail walkers -/

private def checkBaseQuad (e3 e13 e29 e37 : ℕ) : Bool :=
  (e3 == 3 && e13 == 2 && e29 == 1 && e37 == 1) ||
  (e3 == 3 && e13 == 2 && e29 == 1 && e37 == 3) ||
  (e3 == 3 && e13 == 2 && e29 == 3 && e37 == 1) ||
  (e3 == 3 && e13 == 4 && e29 == 1 && e37 == 1) ||
  (e3 == 4 && e13 == 2 && e29 == 1 && e37 == 1) ||
  (e3 == 4 && e13 == 2 && e29 == 3 && e37 == 1) ||
  (e3 == 4 && e13 == 4 && e29 == 1 && e37 == 1) ||
  (e3 == 6 && e13 == 2 && e29 == 1 && e37 == 1) ||
  (e3 == 7 && e13 == 2 && e29 == 1 && e37 == 1) ||
  (e3 == 9 && e13 == 2 && e29 == 1 && e37 == 1) ||
  (e3 == 10 && e13 == 2 && e29 == 1 && e37 == 1) ||
  let B := 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37
  let sB := sigmaPE 3 e3 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 37 e37
  10 ^ 21 ≤ B * 83 * 89 * 97 * 101 * 103 ||
  2 * B ≤ sB ||
  sB % 7 == 0 || sB % 13 == 0 || sB % 29 == 0 || sB % 37 == 0 || sB % 27 == 0

private lemma checkBaseQuads_ok :
    ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12].all fun e3 =>
      [1, 2, 3, 4, 5].all fun e13 =>
        [1, 2, 3, 4].all fun e29 =>
          [1, 2, 3, 4].all fun e37 => checkBaseQuad e3 e13 e29 e37) = true := by decide +kernel

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def primes1500 : List ℕ :=
[
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
  277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383,
  389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
  739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857,
  859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983,
  991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097,
  1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
  1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
  1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
  1499
]

private def g1List : List ℕ :=
[
  109, 127, 151, 157, 163, 193, 199, 211, 229, 241, 271, 277, 283, 313, 331, 367, 373, 379,
  397, 409, 421, 439, 457, 487, 499, 523, 541, 547, 577, 607, 613, 619, 631, 661, 673, 691,
  709, 733, 751, 757, 787, 823, 829, 859, 877, 907, 919, 967, 991, 997, 1009, 1033, 1051, 1069,
  1087, 1093, 1123, 1129, 1153, 1171, 1201, 1213, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1423,
  1447, 1453, 1459, 1471, 1489
]

private def g2List : List ℕ :=
[
  83, 89, 101, 131, 167, 173, 197, 227, 239, 251, 257, 281, 293, 311, 353, 383, 449, 461,
  467, 479, 509, 521, 563, 587, 593, 617, 647, 677, 701, 719, 743, 761, 773, 797, 827, 839,
  857, 881, 911, 929, 941, 953, 983, 1013, 1091, 1097, 1109, 1151, 1163, 1181, 1193, 1217, 1223, 1259,
  1289, 1301, 1307, 1319, 1373, 1427, 1487, 1499
]

private def g12List : List ℕ :=
[
  83, 89, 101, 109, 127, 131, 151, 157, 163, 167, 173, 193, 197, 199, 211, 227, 229, 239,
  241, 251, 257, 271, 277, 281, 283, 293, 311, 313, 331, 353, 367, 373, 379, 383, 397, 409,
  421, 439, 449, 457, 461, 467, 479, 487, 499, 509, 521, 523, 541, 547, 563, 577, 587, 593,
  607, 613, 617, 619, 631, 647, 661, 673, 677, 691, 701, 709, 719, 733, 743, 751, 757, 761,
  773, 787, 797, 823, 827, 829, 839, 857, 859, 877, 881, 907, 911, 919, 929, 941, 953, 967,
  983, 991, 997, 1009, 1013, 1033, 1051, 1069, 1087, 1091, 1093, 1097, 1109, 1123, 1129, 1151, 1153, 1163,
  1171, 1181, 1193, 1201, 1213, 1217, 1223, 1237, 1249, 1259, 1279, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
  1321, 1327, 1373, 1381, 1423, 1427, 1447, 1453, 1459, 1471, 1487, 1489, 1499
]

private def gv1List : List ℕ :=
[
  101, 109, 113, 127, 131, 137, 149, 151, 157, 163, 191, 193, 199, 211, 227, 229, 239, 241,
  257, 263, 271, 277, 281, 283, 313, 317, 331, 353, 367, 373, 379, 383, 397, 401, 409, 421,
  439, 457, 479, 487, 491, 499, 509, 523, 541, 547, 563, 569, 577, 599, 607, 613, 617, 619,
  631, 641, 653, 659, 661, 673, 677, 691, 709, 733, 743, 751, 757, 761, 787, 821, 823, 829,
  859, 877, 907, 911, 919, 929, 941, 947, 967, 977, 983, 991, 997, 1009, 1019, 1031, 1033, 1051,
  1069, 1087, 1093, 1103, 1123, 1129, 1153, 1163, 1171, 1181, 1193, 1201, 1213, 1229, 1237, 1249, 1279, 1283,
  1289, 1291, 1297, 1303, 1307, 1319, 1321, 1327, 1361, 1373, 1381, 1409, 1423, 1433, 1447, 1451, 1453, 1459,
  1471, 1487, 1489, 1499
]

private def checkPrimesRange : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 =>
    (primes1500.any (· == k) || smallDivs.any (fun d => d < k && k % d == 0)) &&
      checkPrimesRange (k + 1) n

private lemma checkPrimesRange_ok : checkPrimesRange 83 1417 = true := by decide +kernel
private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide
private lemma g1List_pw : g1List.Pairwise (· < ·) := by decide +kernel
private lemma g12List_pw : g12List.Pairwise (· < ·) := by decide +kernel
private lemma gv1List_pw : gv1List.Pairwise (· < ·) := by decide +kernel
private lemma g1_of : ∀ p ∈ primes1500,
    (p + 1) % 3 ≠ 0 → (p + 1) % 7 ≠ 0 → (p + 1) % 13 ≠ 0 → (p + 1) % 29 ≠ 0 → (p + 1) % 37 ≠ 0 →
    p ∈ g1List := by decide +kernel
private lemma g2_of : ∀ p ∈ primes1500,
    (p * p + p + 1) % 3 ≠ 0 → (p * p + p + 1) % 7 ≠ 0 → (p * p + p + 1) % 13 ≠ 0 →
    (p * p + p + 1) % 29 ≠ 0 → (p * p + p + 1) % 37 ≠ 0 →
    p ∈ g2List := by decide +kernel
private lemma g1_sub_g12 : ∀ p ∈ g1List, p ∈ g12List := by decide +kernel
private lemma g2_sub_g12 : ∀ p ∈ g2List, p ∈ g12List := by decide +kernel
private lemma gv1_of : ∀ p ∈ primes1500,
    (p + 1) % 9 ≠ 0 → (p + 1) % 7 ≠ 0 → (p + 1) % 13 ≠ 0 → (p + 1) % 29 ≠ 0 → (p + 1) % 37 ≠ 0 →
    p ∈ gv1List := by decide +kernel

private lemma checkPrimesRange_sound :
    ∀ (k n p : ℕ), checkPrimesRange k n = true → k ≤ p → p < k + n →
      (primes1500.any (· == p) || smallDivs.any (fun d => d < p && p % d == 0)) = true
  | _, 0, _, _, h1, h2 => by omega
  | k, n + 1, p, hchk, h1, h2 => by
    unfold checkPrimesRange at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : p = k
    · subst heq; exact hchk.1
    · exact checkPrimesRange_sound (k + 1) n p hchk.2 (by omega) (by omega)

private lemma prime_mem_primes1500 {p : ℕ} (hp : p.Prime) (hlo : 83 ≤ p) (hhi : p < 1500) :
    p ∈ primes1500 := by
  have h := checkPrimesRange_sound 83 1417 p checkPrimesRange_ok hlo (by clear * - hhi; omega)
  simp only [Bool.or_eq_true] at h
  rcases h with hmem | hdiv
  · rcases List.any_eq_true.mp hmem with ⟨q, hq_mem, hq_eq⟩
    exact (beq_iff_eq.mp hq_eq) ▸ hq_mem
  · exfalso
    rcases List.any_eq_true.mp hdiv with ⟨d, hd_mem, hd_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
    have hd2 : 2 ≤ d := smallDivs_ge2 d hd_mem
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_cond.2
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma mono_ab_step {M sM q c k : ℕ} (hc : 2 ≤ c) (hcq : c ≤ q)
    (hab : 2 * M * (q - 1) ^ k < sM * q ^ k) :
    2 * M * (c - 1) ^ k < sM * c ^ k := by
  have h1 : (c - 1) * q ≤ c * (q - 1) := by
    have ha : (c - 1) * q + q = c * q := by
      calc (c - 1) * q + q = (c - 1 + 1) * q := by ring
        _ = c * q := by rw [Nat.sub_add_cancel (by omega)]
    have hb : c * (q - 1) + c = c * q := by
      calc c * (q - 1) + c = c * (q - 1 + 1) := by ring
        _ = c * q := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hpow : (c - 1) ^ k * q ^ k ≤ c ^ k * (q - 1) ^ k := by
    calc (c - 1) ^ k * q ^ k = ((c - 1) * q) ^ k := (mul_pow _ _ k).symm
      _ ≤ (c * (q - 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = c ^ k * (q - 1) ^ k := mul_pow _ _ k
  have hfull : q ^ k * (2 * M * (c - 1) ^ k) < q ^ k * (sM * c ^ k) := by
    calc q ^ k * (2 * M * (c - 1) ^ k) = 2 * M * ((c - 1) ^ k * q ^ k) := by ring
      _ ≤ 2 * M * (c ^ k * (q - 1) ^ k) := Nat.mul_le_mul_left _ hpow
      _ = c ^ k * (2 * M * (q - 1) ^ k) := by ring
      _ < c ^ k * (sM * q ^ k) := Nat.mul_lt_mul_of_pos_left hab (Nat.pow_pos (by omega))
      _ = q ^ k * (sM * c ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfull

private lemma cap_lt_of_guard {M sM q c k : ℕ} (hc : 2 ≤ c)
    (hguard : (10 ^ 21 ≤ M * c ^ k || sM * c ^ k ≤ 2 * M * (c - 1) ^ k) = true)
    (hsz : M * q ^ k < 10 ^ 21) (hab : 2 * M * (q - 1) ^ k < sM * q ^ k) :
    q < c := by
  by_contra hge
  have hcq : c ≤ q := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
  rcases hguard with h1 | h2
  · have : M * c ^ k ≤ M * q ^ k := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hcq k)
    clear * - this h1 hsz; omega
  · have h3 := mono_ab_step hc hcq hab
    clear * - h2 h3; omega

private lemma guard_false_of_le {M sM p q k : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q)
    (hsz : M * q ^ k < 10 ^ 21) (hab : 2 * M * (q - 1) ^ k < sM * q ^ k) :
    (10 ^ 21 ≤ M * p ^ k || sM * p ^ k ≤ 2 * M * (p - 1) ^ k) = false := by
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨?_, ?_⟩
  · have : M * p ^ k ≤ M * q ^ k := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hpq k)
    clear * - this hsz; omega
  · have h3 := mono_ab_step hp hpq hab
    clear * - h3; omega

/- Generic sorted tail-walker soundness lemma -/

private def walkTails (M sM k : ℕ) (step : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | p :: r =>
    if 10 ^ 21 ≤ M * p ^ k || sM * p ^ k ≤ 2 * M * (p - 1) ^ k then true
    else step p r && walkTails M sM k step r

private lemma walkTails_mem {M sM k q : ℕ} {step : ℕ → List ℕ → Bool} {ps : List ℕ}
    (hchk : walkTails M sM k step ps = true)
    (hpw : ps.Pairwise (· < ·))
    (hge2 : ∀ x ∈ ps, 2 ≤ x)
    (hmem : q ∈ ps)
    (hsz : M * q ^ k < 10 ^ 21)
    (hab : 2 * M * (q - 1) ^ k < sM * q ^ k) :
    ∃ r, r.Pairwise (· < ·) ∧ (∀ x ∈ r, 2 ≤ x) ∧
      (∀ x ∈ ps, q < x → x ∈ r) ∧ step q r = true := by
  induction ps with
  | nil => cases hmem
  | cons p rest ih =>
    unfold walkTails at hchk
    rcases List.pairwise_cons.mp hpw with ⟨hplt, hpw_r⟩
    have hp_ge2 : 2 ≤ p := hge2 p (by simp)
    have hrest_ge2 : ∀ x ∈ rest, 2 ≤ x := fun x hx => hge2 x (List.mem_cons_of_mem p hx)
    simp only [List.mem_cons] at hmem
    have hp_le_q : p ≤ q := by
      rcases hmem with rfl | hmr
      · exact le_refl _
      · exact le_of_lt (hplt q hmr)
    have hg := guard_false_of_le hp_ge2 hp_le_q hsz hab
    rw [if_neg (by rw [hg]; decide)] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hmem with rfl | hmr
    · refine ⟨rest, hpw_r, hrest_ge2, ?_, hchk.1⟩
      intro x hx hqx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxr
      · omega
      · exact hxr
    · obtain ⟨r, hr_pw, hr_ge2, hr_gt, hr_st⟩ := ih hchk.2 hpw_r hrest_ge2 hmr
      refine ⟨r, hr_pw, hr_ge2, ?_, hr_st⟩
      intro x hx hqx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxr
      · have := hplt q hmr; omega
      · exact hr_gt x hxr hqx

/- ### Part 4A: `v3 = 2` tail walker (`Delta = 18`, `allowSq` tracks at most one `a_i = 2`) -/

private def checkLeafV2 (M4 sM4 p4 : ℕ) (allowSq : Bool) : Bool :=
  if 2 * M4 ≤ sM4 then true
  else
    let D := 2 * M4 - sM4
    let ok18 :=
      if sM4 ≤ 18 || (sM4 - 18) % D != 0 then true
      else
        let p5 := (sM4 - 18) / D
        let s5 := p5 + 1
        !(p4 < p5 && M4 * p5 < 10 ^ 21 &&
          s5 % 3 != 0 && s5 % 7 != 0 && s5 % 13 != 0 && s5 % 29 != 0 && s5 % 37 != 0)
    let okSq :=
      if !allowSq || 10 ^ 21 ≤ M4 * (p4 + 2) ^ 2 || sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
      else
        (10 ^ 21 ≤ M4 * 1500 ^ 2 || sM4 * 1500 ≤ 2 * M4 * 1499) &&
        g2List.all fun p5 =>
          if p5 ≤ p4 || 10 ^ 21 ≤ M4 * p5 ^ 2 || sM4 * p5 ≤ 2 * M4 * (p5 - 1) then true
          else sM4 * (p5 * p5 + p5 + 1) != 2 * M4 * (p5 * p5) + 18
    ok18 && okSq

private def stepV2_4 (M3 sM3 : ℕ) (allowSq : Bool) (p4 : ℕ) (_r4 : List ℕ) : Bool :=
  let isSq := (p4 % 3 == 2)
  if isSq && !allowSq then true
  else
    let pa4 := if isSq then p4 * p4 else p4
    let M4 := M3 * pa4
    if 10 ^ 21 ≤ M4 * (p4 + 2) then true
    else
      let s4 := if isSq then p4 * p4 + p4 + 1 else p4 + 1
      let sM4 := sM3 * s4
      if sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
      else checkLeafV2 M4 sM4 p4 (allowSq && !isSq)

private def stepV2_3 (M2 sM2 : ℕ) (allowSq : Bool) (p3 : ℕ) (r3 : List ℕ) : Bool :=
  let isSq := (p3 % 3 == 2)
  if isSq && !allowSq then true
  else
    let pa3 := if isSq then p3 * p3 else p3
    let M3 := M2 * pa3
    if 10 ^ 21 ≤ M3 * (p3 + 2) ^ 2 then true
    else
      let s3 := if isSq then p3 * p3 + p3 + 1 else p3 + 1
      let sM3 := sM2 * s3
      if sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2 || 2 * M3 ≤ sM3 then true
      else
        (10 ^ 21 ≤ M3 * 1500 ^ 2 || sM3 * 1500 ^ 2 ≤ 2 * M3 * 1499 ^ 2) &&
        walkTails M3 sM3 2 (stepV2_4 M3 sM3 (allowSq && !isSq)) r3

private def stepV2_2 (M1 sM1 : ℕ) (allowSq : Bool) (p2 : ℕ) (r2 : List ℕ) : Bool :=
  let isSq := (p2 % 3 == 2)
  if isSq && !allowSq then true
  else
    let pa2 := if isSq then p2 * p2 else p2
    let M2 := M1 * pa2
    if 10 ^ 21 ≤ M2 * (p2 + 2) ^ 3 then true
    else
      let s2 := if isSq then p2 * p2 + p2 + 1 else p2 + 1
      let sM2 := sM1 * s2
      if sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3 || 2 * M2 ≤ sM2 then true
      else
        (10 ^ 21 ≤ M2 * 1500 ^ 3 || sM2 * 1500 ^ 3 ≤ 2 * M2 * 1499 ^ 3) &&
        walkTails M2 sM2 3 (stepV2_3 M2 sM2 (allowSq && !isSq)) r2

private def stepV2_1 (B sB : ℕ) (allowSq : Bool) (p1 : ℕ) (r1 : List ℕ) : Bool :=
  let isSq := (p1 % 3 == 2)
  if isSq && !allowSq then true
  else
    let pa1 := if isSq then p1 * p1 else p1
    let M1 := B * pa1
    if 10 ^ 21 ≤ M1 * (p1 + 2) ^ 4 then true
    else
      let s1 := if isSq then p1 * p1 + p1 + 1 else p1 + 1
      let sM1 := sB * s1
      if sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4 || 2 * M1 ≤ sM1 then true
      else
        (10 ^ 21 ≤ M1 * 1500 ^ 4 || sM1 * 1500 ^ 4 ≤ 2 * M1 * 1499 ^ 4) &&
        walkTails M1 sM1 4 (stepV2_2 M1 sM1 (allowSq && !isSq)) r1

private def checkV2 (B sB : ℕ) (allowSq : Bool) : Bool :=
  (10 ^ 21 ≤ B * 1500 ^ 5 || sB * 1500 ^ 5 ≤ 2 * B * 1499 ^ 5) &&
  walkTails B sB 5 (stepV2_1 B sB allowSq) (if allowSq then g12List else g1List)

private lemma checkV2_3211 : checkV2 34272693 66758400 true = true := by decide +kernel
private lemma checkV2_3213 : checkV2 46919316717 91459008000 false = true := by decide +kernel
private lemma checkV2_3231 : checkV2 28823334813 56210572800 false = true := by decide +kernel
private lemma checkV2_4211 : checkV2 102818079 201944160 true = true := by decide +kernel
private lemma checkV2_4231 : checkV2 86470004439 170036982720 false = true := by decide +kernel
private lemma checkV2_6211 : checkV2 925362711 1824173280 true = true := by decide +kernel
private lemma checkV2_7211 : checkV2 2776088133 5474188800 false = true := by decide +kernel
private lemma checkV2_9211 : checkV2 24984793197 49274375040 false = true := by decide +kernel
private lemma checkV2_10211 : checkV2 74954379591 147824794080 false = true := by decide +kernel

private lemma g1_ge2 : ∀ x ∈ g1List, 2 ≤ x := by decide +kernel
private lemma g12_ge2 : ∀ x ∈ g12List, 2 ≤ x := by decide +kernel
private lemma gv1_ge2 : ∀ x ∈ gv1List, 2 ≤ x := by decide +kernel

private lemma prime_mod3_of_ndvd {p a : ℕ} (hp : p.Prime) (hlo : 83 ≤ p)
    (ha : a = 1 ∨ a = 2) (hnd3 : ¬ 3 ∣ sigmaPE p a) :
    (p % 3 == 2) = decide (a = 2) ∧
    (if (p % 3 == 2) then p * p else p) = p ^ a ∧
    (if (p % 3 == 2) then p * p + p + 1 else p + 1) = sigmaPE p a := by
  have hp_nd3 : p % 3 ≠ 0 := fun h0 => by
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h2 <;> omega
  rcases ha with rfl | rfl
  · have hs : sigmaPE p 1 = p + 1 := by simp [sigmaPE, add_comm]
    rw [hs] at hnd3
    have hmod : p % 3 = 1 := by
      have h2 : p % 3 ≠ 2 := fun h => hnd3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    have hbeq : (p % 3 == 2) = false := by rw [hmod]; decide
    refine ⟨by rw [hbeq]; decide, by rw [hbeq]; simp, by rw [hbeq, hs]; simp⟩
  · have hs : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
    rw [hs] at hnd3
    have hmod : p % 3 = 2 := by
      have h1 : p % 3 ≠ 1 := fun h => hnd3 ⟨3 * (p / 3) * (p / 3) + 3 * (p / 3) + 1, by
        have hp3 : p = 3 * (p / 3) + 1 := by omega
        calc p * p + p + 1 = (3 * (p / 3) + 1) * (3 * (p / 3) + 1) + (3 * (p / 3) + 1) + 1 := by rw [← hp3]
          _ = 3 * (3 * (p / 3) * (p / 3) + 3 * (p / 3) + 1) := by ring⟩
      omega
    have hbeq : (p % 3 == 2) = true := by rw [hmod]; decide
    refine ⟨by rw [hbeq]; decide, by rw [hbeq]; simp [sq], by rw [hbeq, hs]; simp⟩

private lemma mem_v2_list {p a : ℕ} {allowSq : Bool}
    (hp : p.Prime) (hlo : 83 ≤ p) (hhi : p < 1500)
    (ha : a = 1 ∨ (allowSq = true ∧ a = 2))
    (hnd3 : ¬ 3 ∣ sigmaPE p a) (hnd7 : ¬ 7 ∣ sigmaPE p a) (hnd13 : ¬ 13 ∣ sigmaPE p a)
    (hnd29 : ¬ 29 ∣ sigmaPE p a) (hnd37 : ¬ 37 ∣ sigmaPE p a) :
    p ∈ (if allowSq then g12List else g1List) := by
  have hm := prime_mem_primes1500 hp hlo hhi
  rcases ha with rfl | ⟨hsq, rfl⟩
  · have hs : sigmaPE p 1 = p + 1 := by simp [sigmaPE, add_comm]
    rw [hs] at hnd3 hnd7 hnd13 hnd29 hnd37
    have hg1 : p ∈ g1List := g1_of p hm
      (fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd7 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd13 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd29 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd37 (Nat.dvd_of_mod_eq_zero h))
    cases allowSq
    · simpa using hg1
    · simpa using g1_sub_g12 p hg1
  · have hs : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
    rw [hs] at hnd3 hnd7 hnd13 hnd29 hnd37
    have hg2 : p ∈ g2List := g2_of p hm
      (fun h => hnd3 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd7 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd13 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd29 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd37 (Nat.dvd_of_mod_eq_zero h))
    rw [hsq]; simpa using g2_sub_g12 p hg2

private lemma exp_step {a rem k : ℕ} {b : Bool} (ha : 1 ≤ a) (hrem : k ≤ rem)
    (hsum : a + rem ≤ if b then k + 2 else k + 1) :
    (a = 1 ∨ (b = true ∧ a = 2)) ∧
    ((decide (a = 2) && !b) = false) ∧
    (rem ≤ if (b && !decide (a = 2)) then k + 1 else k) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsum
    have h1 : a = 1 := by omega
    subst h1
    refine ⟨Or.inl rfl, rfl, ?_⟩
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte] at hsum
    have h12 : a = 1 ∨ a = 2 := by omega
    rcases h12 with rfl | rfl
    · refine ⟨Or.inl rfl, rfl, ?_⟩
      simp only [show (true && !decide (1 = 2)) = true by decide, ↓reduceIte]; omega
    · refine ⟨Or.inr ⟨rfl, rfl⟩, rfl, ?_⟩
      have hcond : (true && !decide (2 = 2)) = false := by decide
      rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private lemma case_V2_leaf
    {M4 sM4 p4 p5 a5 : ℕ} {allowSq4 : Bool}
    (hst4 : (if 10 ^ 21 ≤ M4 * (p4 + 2) then true
      else if sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true else checkLeafV2 M4 sM4 p4 allowSq4) = true)
    (hp5_p : p5.Prime) (hp4_lo : 83 ≤ p4) (hp45 : p4 + 2 ≤ p5) (ha5 : 1 ≤ a5)
    (hsum_a4 : a5 ≤ if allowSq4 then 2 else 1)
    (hn_lt : M4 * p5 ^ a5 < 10 ^ 21)
    (hM4_def : sM4 < 2 * M4)
    (hsig_eq : sM4 * sigmaPE p5 a5 = 2 * (M4 * p5 ^ a5) + 18)
    (hnd_5 : ¬ 3 ∣ sigmaPE p5 a5 ∧ ¬ 7 ∣ sigmaPE p5 a5 ∧ ¬ 13 ∣ sigmaPE p5 a5 ∧
      ¬ 29 ∣ sigmaPE p5 a5 ∧ ¬ 37 ∣ sigmaPE p5 a5) :
    False := by
  set n := M4 * p5 ^ a5
  set S := sM4 * sigmaPE p5 a5
  have hab : 2 * n < S := by clear * - hsig_eq; omega
  have hp5_le : p5 ≤ p5 ^ a5 := Nat.le_self_pow (by omega) p5
  have ha5_opts : a5 = 1 ∨ (allowSq4 = true ∧ a5 = 2) :=
    (exp_step (a := a5) (rem := 0) (k := 0) (b := allowSq4) ha5 (le_refl 0) (by simpa only [add_zero] using hsum_a4)).1
  have hM4_sz1 : M4 * (p4 + 2) < 10 ^ 21 := by
    have hle : M4 * (p4 + 2) ≤ n := Nat.mul_le_mul_left M4 (le_trans hp45 hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM4_sz1)] at hst4
  have hsM4_pos : 0 < sM4 := by
    by_contra h0; have : sM4 = 0 := by omega
    have hS0 : S = 0 := by dsimp only [S]; rw [this, zero_mul]
    omega
  have htail1 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p5 → 2 * M4 * (q - 1) < sM4 * q := fun {q} hq hqp => by
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq hqp
    have hfull : p5 ^ a5 * (2 * M4 * (q - 1)) < p5 ^ a5 * (sM4 * q) := by
      calc p5 ^ a5 * (2 * M4 * (q - 1)) = 2 * n * (q - 1) := by dsimp only [n]; ring
        _ < S * (q - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = sM4 * ((q - 1) * sigmaPE p5 a5) := by dsimp only [S]; ring
        _ < sM4 * (q * p5 ^ a5) := Nat.mul_lt_mul_of_pos_left r5 hsM4_pos
        _ = p5 ^ a5 * (sM4 * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM4_ab1 : 2 * M4 * (p4 + 1) < sM4 * (p4 + 2) := by
    have := htail1 (q := p4 + 2) (by omega) hp45; simpa [show p4 + 2 - 1 = p4 + 1 by omega] using this
  rw [if_neg (Nat.not_le.mpr hM4_ab1)] at hst4
  unfold checkLeafV2 at hst4
  rw [if_neg (Nat.not_le.mpr hM4_def)] at hst4
  dsimp only at hst4
  simp only [Bool.and_eq_true] at hst4
  rcases hst4 with ⟨hok18, hokSq⟩
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by clear * - hM4_def; omega
  have hM4p5_eq : M4 * p5 ^ a5 = n := rfl
  have hsM4_eq : sM4 * sigmaPE p5 a5 = S := rfl
  rcases ha5_opts with ha5_1 | ⟨hsq4, ha5_2⟩
  · -- a5 = 1
    have hs5_eq : sigmaPE p5 a5 = p5 + 1 := by rw [ha5_1]; simp [sigmaPE, add_comm]
    have hp5_pow1 : p5 ^ a5 = p5 := by rw [ha5_1, pow_one]
    have hmul_eq : sM4 * (p5 + 1) = 2 * (M4 * p5) + 18 := by
      rw [← hs5_eq, hsM4_eq, ← hp5_pow1, hM4p5_eq]; exact hsig_eq
    have hDp5 : D * p5 = sM4 - 18 ∧ 18 < sM4 := by
      have h1 : sM4 * p5 + sM4 = 2 * M4 * p5 + 18 := by
        calc sM4 * p5 + sM4 = sM4 * (p5 + 1) := by ring
          _ = 2 * (M4 * p5) + 18 := hmul_eq
          _ = 2 * M4 * p5 + 18 := by ring
      have h2 : (D + sM4) * p5 = 2 * M4 * p5 := by rw [Nat.sub_add_cancel (le_of_lt hM4_def)]
      have h3 : D * p5 + sM4 * p5 = 2 * M4 * p5 := by rw [← add_mul]; exact h2
      have hDp5_pos : 0 < D * p5 := Nat.mul_pos hD_pos (by omega)
      constructor <;> clear * - h1 h3 hDp5_pos <;> omega
    have hmod : (sM4 - 18) % D = 0 := by rw [← hDp5.1, Nat.mul_mod_right]
    have hdiv : (sM4 - 18) / D = p5 := by rw [← hDp5.1, Nat.mul_div_cancel_left p5 hD_pos]
    have hM4p5_lt : M4 * p5 < 10 ^ 21 := by rw [← hp5_pow1, hM4p5_eq]; exact hn_lt
    have hp4_lt_p5 : p4 < p5 := by omega
    have hcond18 : (decide (sM4 ≤ 18) || ((sM4 - 18) % (2 * M4 - sM4) != 0)) = false := by
      dsimp only [D] at hmod
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨by clear * - hDp5; omega, hmod⟩
    rw [if_neg (by rw [hcond18]; decide)] at hok18
    have hdiv' : (sM4 - 18) / (2 * M4 - sM4) = p5 := hdiv
    rw [hdiv'] at hok18
    rw [hs5_eq] at hnd_5
    have h3m : ((p5 + 1) % 3 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.1 (Nat.dvd_of_mod_eq_zero h)
    have h7m : ((p5 + 1) % 7 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.1 (Nat.dvd_of_mod_eq_zero h)
    have h13m : ((p5 + 1) % 13 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.1 (Nat.dvd_of_mod_eq_zero h)
    have h29m : ((p5 + 1) % 29 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.2.1 (Nat.dvd_of_mod_eq_zero h)
    have h37m : ((p5 + 1) % 37 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.2.2 (Nat.dvd_of_mod_eq_zero h)
    simp only [hp4_lt_p5, hM4p5_lt, h3m, h7m, h13m, h29m, h37m, decide_true, Bool.and_true, Bool.not_true] at hok18
    exact Bool.false_ne_true hok18
  · -- a5 = 2
    have hM4_p5sq : M4 * p5 ^ 2 < 10 ^ 21 := by rw [← ha5_2, hM4p5_eq]; exact hn_lt
    have hM4_p4sq : M4 * (p4 + 2) ^ 2 < 10 ^ 21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left M4 (Nat.pow_le_pow_left hp45 2)) hM4_p5sq
    have hp5_ab := htail1 (by omega) (le_refl p5)
    have hcond_sq : (!allowSq4 || decide (10 ^ 21 ≤ M4 * (p4 + 2) ^ 2) || decide (sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1))) = false := by
      rw [hsq4]; simp only [Bool.not_true, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨Nat.not_le.mpr hM4_p4sq, Nat.not_le.mpr hM4_ab1⟩
    rw [if_neg (by rw [hcond_sq]; decide)] at hokSq
    simp only [Bool.and_eq_true] at hokSq
    have hp5_lt1500 : p5 < 1500 := by
      by_contra hge
      have h1500 : 1500 ≤ p5 := by omega
      have hguard := hokSq.1
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hguard
      rcases hguard with hsz | hab'
      · have : M4 * 1500 ^ 2 ≤ M4 * p5 ^ 2 := Nat.mul_le_mul_left M4 (Nat.pow_le_pow_left h1500 2)
        clear * - this hsz hM4_p5sq; omega
      · have h1 := mono_ab_step (k := 1) (by decide) h1500 (by simpa using hp5_ab)
        simp only [pow_one] at h1; clear * - hab' h1; omega
    have hs5_eq : sigmaPE p5 a5 = p5 * p5 + p5 + 1 := by rw [ha5_2]; simp [sigmaPE]; ring
    rw [hs5_eq] at hnd_5
    have hp5_m : p5 ∈ g2List := g2_of p5 (prime_mem_primes1500 hp5_p (by omega) hp5_lt1500)
      (fun h => hnd_5.1 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd_5.2.1 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd_5.2.2.1 (Nat.dvd_of_mod_eq_zero h)) (fun h => hnd_5.2.2.2.1 (Nat.dvd_of_mod_eq_zero h))
      (fun h => hnd_5.2.2.2.2 (Nat.dvd_of_mod_eq_zero h))
    have hc5 := List.all_eq_true.mp hokSq.2 p5 hp5_m
    have hcond5 : (decide (p5 ≤ p4) || decide (10 ^ 21 ≤ M4 * p5 ^ 2) || decide (sM4 * p5 ≤ 2 * M4 * (p5 - 1))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨by omega, Nat.not_le.mpr hM4_p5sq⟩, Nat.not_le.mpr hp5_ab⟩
    rw [if_neg (by rw [hcond5]; decide)] at hc5
    simp only [bne_iff_ne, ne_eq] at hc5
    exact hc5 (by
      have hp5_sq : p5 * p5 = p5 ^ a5 := by rw [ha5_2, sq]
      rw [← hs5_eq, hsM4_eq, hp5_sq, mul_assoc, hM4p5_eq]; exact hsig_eq)

private lemma case_V2_from3
    {M2 sM2 p2 p3 a3 p4 a4 p5 a5 : ℕ} {allowSq0 allowSq2 : Bool} {r2 : List ℕ}
    (hst2 : (decide (10 ^ 21 ≤ M2 * 1500 ^ 3) || decide (sM2 * 1500 ^ 3 ≤ 2 * M2 * 1499 ^ 3)) = true ∧
      walkTails M2 sM2 3 (stepV2_3 M2 sM2 allowSq2) r2 = true)
    (hr2_pw : r2.Pairwise (· < ·)) (hr2_ge2 : ∀ x ∈ r2, 2 ≤ x)
    (hr2_in : ∀ x, x ∈ (if allowSq0 then g12List else g1List) → p2 < x → x ∈ r2)
    (hallow2 : allowSq2 = true → allowSq0 = true)
    (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp2_lo : 83 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hsum_a2 : a3 + a4 + a5 ≤ if allowSq2 then 4 else 3)
    (hn_lt : M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hM3_def : sM2 * sigmaPE p3 a3 < 2 * (M2 * p3 ^ a3))
    (hM4_def : sM2 * sigmaPE p3 a3 * sigmaPE p4 a4 < 2 * (M2 * p3 ^ a3 * p4 ^ a4))
    (hsig_eq : sM2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + 18)
    (hnd_3 : ¬ 3 ∣ sigmaPE p3 a3 ∧ ¬ 7 ∣ sigmaPE p3 a3 ∧ ¬ 13 ∣ sigmaPE p3 a3 ∧
      ¬ 29 ∣ sigmaPE p3 a3 ∧ ¬ 37 ∣ sigmaPE p3 a3)
    (hnd_4 : ¬ 3 ∣ sigmaPE p4 a4 ∧ ¬ 7 ∣ sigmaPE p4 a4 ∧ ¬ 13 ∣ sigmaPE p4 a4 ∧
      ¬ 29 ∣ sigmaPE p4 a4 ∧ ¬ 37 ∣ sigmaPE p4 a4)
    (hnd_5 : ¬ 3 ∣ sigmaPE p5 a5 ∧ ¬ 7 ∣ sigmaPE p5 a5 ∧ ¬ 13 ∣ sigmaPE p5 a5 ∧
      ¬ 29 ∣ sigmaPE p5 a5 ∧ ¬ 37 ∣ sigmaPE p5 a5) :
    False := by
  set n := M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sM2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hab : 2 * n < S := by clear * - hsig_eq; omega
  have hp3_le : p3 ≤ p3 ^ a3 := Nat.le_self_pow (by omega) p3
  have hp4_le : p4 ≤ p4 ^ a4 := Nat.le_self_pow (by omega) p4
  have hp5_le : p5 ≤ p5 ^ a5 := Nat.le_self_pow (by omega) p5
  have hsM2_pos : 0 < sM2 := by
    by_contra h0; have : sM2 = 0 := by omega
    have hS0 : S = 0 := by
      calc S = sM2 * (sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [S]; ring
        _ = 0 := by rw [this, zero_mul]
    omega
  have htail3 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p3 → 2 * M2 * (q - 1) ^ 3 < sM2 * q ^ 3 := fun {q} hq hqp => by
    have r3 := sigmaPE_le_ratio (p := p3) (a := a3) hq hqp
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq (by omega)
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r3 r4) r5
    have hfull : (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M2 * (q - 1) ^ 3) <
        (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM2 * q ^ 3) := by
      calc (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M2 * (q - 1) ^ 3)
          = 2 * n * (q - 1) ^ 3 := by dsimp only [n]; ring
        _ < S * (q - 1) ^ 3 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM2 * ((q - 1) * sigmaPE p3 a3 * ((q - 1) * sigmaPE p4 a4) * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [S]; ring
        _ < sM2 * (q * p3 ^ a3 * (q * p4 ^ a4) * (q * p5 ^ a5)) := Nat.mul_lt_mul_of_pos_left hp hsM2_pos
        _ = (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM2 * q ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  -- Level 3
  have hp3_sz : M2 * p3 ^ 3 < 10 ^ 21 := by
    have hle : M2 * p3 ^ 3 ≤ n := by
      dsimp only [n]
      calc M2 * p3 ^ 3 = M2 * p3 * p3 * p3 := by ring
        _ ≤ M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp3_le)
              (le_trans (by omega) hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  have hp3_ab := htail3 (by omega) (le_refl p3)
  have hp3_lt1500 : p3 < 1500 := cap_lt_of_guard (by decide) hst2.1 hp3_sz hp3_ab
  have hst_a3 := exp_step (a := a3) (rem := a4 + a5) (k := 2) (b := allowSq2) ha3
    (by clear * - ha4 ha5; omega) (by clear * - hsum_a2; convert hsum_a2 using 1; ring)
  have ha3_opts : a3 = 1 ∨ (allowSq2 = true ∧ a3 = 2) := hst_a3.1
  have ha3_opts0 : a3 = 1 ∨ (allowSq0 = true ∧ a3 = 2) := by
    rcases ha3_opts with h | ⟨h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨hallow2 h2, h3⟩
  have hp3_m0 : p3 ∈ (if allowSq0 then g12List else g1List) :=
    mem_v2_list hp3_p (by omega) hp3_lt1500 ha3_opts0 hnd_3.1 hnd_3.2.1 hnd_3.2.2.1 hnd_3.2.2.2.1 hnd_3.2.2.2.2
  have hp3_m2 : p3 ∈ r2 := hr2_in p3 hp3_m0 (by omega)
  obtain ⟨r3, hr3_pw, hr3_ge2, hr3_gt, hst3⟩ := walkTails_mem hst2.2 hr2_pw hr2_ge2 hp3_m2 hp3_sz hp3_ab
  have hpm3 := prime_mod3_of_ndvd hp3_p (by omega) (by rcases ha3_opts with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]) hnd_3.1
  unfold stepV2_3 at hst3
  dsimp only at hst3
  rw [hpm3.2.1, hpm3.2.2] at hst3
  have hisSq3_ok : ((p3 % 3 == 2) && !allowSq2) = false := by rw [hpm3.1]; exact hst_a3.2.1
  rw [if_neg (by rw [hisSq3_ok]; decide)] at hst3
  set M3 := M2 * p3 ^ a3; set sM3 := sM2 * sigmaPE p3 a3; set allowSq3 := allowSq2 && !(p3 % 3 == 2)
  have hsum_a3 : a4 + a5 ≤ if allowSq3 then 3 else 2 := by
    have h := hst_a3.2.2; rw [← hpm3.1] at h; exact h
  have hM3_sz2 : M3 * (p3 + 2) ^ 2 < 10 ^ 21 := by
    have hle : M3 * (p3 + 2) ^ 2 ≤ n := by
      dsimp only [M3, n]
      calc M2 * p3 ^ a3 * (p3 + 2) ^ 2 = M2 * p3 ^ a3 * (p3 + 2) * (p3 + 2) := by ring
        _ ≤ M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp34 hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM3_sz2)] at hst3
  have hsM3_pos : 0 < sM3 := by
    by_contra h0; have : sM3 = 0 := by omega
    have hS0 : S = 0 := by
      calc S = sM3 * (sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM3, S]; ring
        _ = 0 := by rw [this, zero_mul]
    omega
  have htail2 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p4 → 2 * M3 * (q - 1) ^ 2 < sM3 * q ^ 2 := fun {q} hq hqp => by
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq hqp
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' r4 r5
    have hfull : (p4 ^ a4 * p5 ^ a5) * (2 * M3 * (q - 1) ^ 2) <
        (p4 ^ a4 * p5 ^ a5) * (sM3 * q ^ 2) := by
      calc (p4 ^ a4 * p5 ^ a5) * (2 * M3 * (q - 1) ^ 2)
          = 2 * n * (q - 1) ^ 2 := by dsimp only [M3, n]; ring
        _ < S * (q - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM3 * ((q - 1) * sigmaPE p4 a4 * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [sM3, S]; ring
        _ < sM3 * (q * p4 ^ a4 * (q * p5 ^ a5)) := Nat.mul_lt_mul_of_pos_left hp hsM3_pos
        _ = (p4 ^ a4 * p5 ^ a5) * (sM3 * q ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM3_ab2 : 2 * M3 * (p3 + 1) ^ 2 < sM3 * (p3 + 2) ^ 2 := by
    have := htail2 (q := p3 + 2) (by omega) hp34; simpa [show p3 + 2 - 1 = p3 + 1 by omega] using this
  have hM3_g : (decide (sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2) || decide (2 * M3 ≤ sM3)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM3_ab2, Nat.not_le.mpr hM3_def⟩
  rw [if_neg (by rw [hM3_g]; decide)] at hst3
  simp only [Bool.and_eq_true] at hst3
  -- Level 4
  have hp4_sz : M3 * p4 ^ 2 < 10 ^ 21 := by
    have hle : M3 * p4 ^ 2 ≤ n := by
      dsimp only [M3, n]
      calc M2 * p3 ^ a3 * p4 ^ 2 = M2 * p3 ^ a3 * p4 * p4 := by ring
        _ ≤ M2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp4_le) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  have hp4_ab := htail2 (by omega) (le_refl p4)
  have hp4_lt1500 : p4 < 1500 := cap_lt_of_guard (by decide) hst3.1 hp4_sz hp4_ab
  have hst_a4 := exp_step (a := a4) (rem := a5) (k := 1) (b := allowSq3) ha4 ha5 hsum_a3
  have ha4_opts : a4 = 1 ∨ (allowSq3 = true ∧ a4 = 2) := hst_a4.1
  have ha4_opts0 : a4 = 1 ∨ (allowSq0 = true ∧ a4 = 2) := by
    rcases ha4_opts with h | ⟨h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨hallow2 ((Bool.and_eq_true _ _).mp h3).1, h4⟩
  have hp4_m0 : p4 ∈ (if allowSq0 then g12List else g1List) :=
    mem_v2_list hp4_p (by omega) hp4_lt1500 ha4_opts0 hnd_4.1 hnd_4.2.1 hnd_4.2.2.1 hnd_4.2.2.2.1 hnd_4.2.2.2.2
  have hp4_m3 : p4 ∈ r3 := hr3_gt p4 (hr2_in p4 hp4_m0 (by omega)) (by omega)
  obtain ⟨_, _, _, _, hst4⟩ := walkTails_mem hst3.2 hr3_pw hr3_ge2 hp4_m3 hp4_sz hp4_ab
  have hpm4 := prime_mod3_of_ndvd hp4_p (by omega) (by rcases ha4_opts with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]) hnd_4.1
  unfold stepV2_4 at hst4
  dsimp only at hst4
  rw [hpm4.2.1, hpm4.2.2] at hst4
  have hisSq4_ok : ((p4 % 3 == 2) && !allowSq3) = false := by rw [hpm4.1]; exact hst_a4.2.1
  rw [if_neg (by rw [hisSq4_ok]; decide)] at hst4
  set M4 := M3 * p4 ^ a4; set sM4 := sM3 * sigmaPE p4 a4; set allowSq4 := allowSq3 && !(p4 % 3 == 2)
  have hsum_a4 : a5 ≤ if allowSq4 then 2 else 1 := by
    have h := hst_a4.2.2; rw [← hpm4.1] at h; exact h
  exact case_V2_leaf hst4 hp5_p (by omega) hp45 ha5 hsum_a4 hn_lt hM4_def hsig_eq hnd_5

private lemma case_V2_false
    {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ} {allowSq0 : Bool}
    (hchk : checkV2 B sB allowSq0 = true)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hsum_a : a1 + a2 + a3 + a4 + a5 ≤ if allowSq0 then 6 else 5)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hsig_eq : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + 18)
    (hnd3_t : ¬ 3 ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd7 : ¬ 7 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd13 : ¬ 13 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd29 : ¬ 29 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd37 : ¬ 37 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    False := by
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hab : 2 * n < S := by clear * - hsig_eq; omega
  have hp1_le : p1 ≤ p1 ^ a1 := Nat.le_self_pow (by omega) p1
  have hp2_le : p2 ≤ p2 ^ a2 := Nat.le_self_pow (by omega) p2
  have hp3_le : p3 ≤ p3 ^ a3 := Nat.le_self_pow (by omega) p3
  have hp4_le : p4 ≤ p4 ^ a4 := Nat.le_self_pow (by omega) p4
  have hp5_le : p5 ≤ p5 ^ a5 := Nat.le_self_pow (by omega) p5
  have hsB_pos : 0 < sB := by
    by_contra h0; have : sB = 0 := by omega
    have hS0 : S = 0 := by dsimp only [S]; rw [this]; ring
    omega
  have hnd_all : ∀ (s : ℕ), (s ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) →
      (¬ 3 ∣ s) ∧ (¬ 7 ∣ s) ∧ (¬ 13 ∣ s) ∧ (¬ 29 ∣ s) ∧ (¬ 37 ∣ s) := fun s hd => by
    have hS : s ∣ S := dvd_trans hd ⟨sB, by dsimp only [S]; ring⟩
    exact ⟨fun h => hnd3_t (dvd_trans h hd), fun h => hnd7 (dvd_trans h hS),
      fun h => hnd13 (dvd_trans h hS), fun h => hnd29 (dvd_trans h hS), fun h => hnd37 (dvd_trans h hS)⟩
  have hnd_1 := hnd_all (sigmaPE p1 a1) ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hnd_2 := hnd_all (sigmaPE p2 a2) ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hnd_3 := hnd_all (sigmaPE p3 a3) ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hnd_4 := hnd_all (sigmaPE p4 a4) ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
  have hnd_5 := hnd_all (sigmaPE p5 a5) ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  unfold checkV2 at hchk
  simp only [Bool.and_eq_true] at hchk
  set ps0 := if allowSq0 then g12List else g1List
  have hps0_pw : ps0.Pairwise (· < ·) := by
    cases allowSq0
    · exact g1List_pw
    · exact g12List_pw
  have hps0_ge2 : ∀ x ∈ ps0, 2 ≤ x := by
    cases allowSq0
    · exact g1_ge2
    · exact g12_ge2
  -- Level 1
  have htail5 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p1 → 2 * B * (q - 1) ^ 5 < sB * q ^ 5 := fun {q} hq hqp => by
    have r1 := sigmaPE_le_ratio (p := p1) (a := a1) hq hqp
    have r2 := sigmaPE_le_ratio (p := p2) (a := a2) hq (by omega)
    have r3 := sigmaPE_le_ratio (p := p3) (a := a3) hq (by omega)
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq (by omega)
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r1 r2) r3) r4) r5
    have hfull : (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * B * (q - 1) ^ 5) <
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sB * q ^ 5) := by
      calc (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * B * (q - 1) ^ 5)
          = 2 * n * (q - 1) ^ 5 := by dsimp only [n]; ring
        _ < S * (q - 1) ^ 5 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sB * ((q - 1) * sigmaPE p1 a1 * ((q - 1) * sigmaPE p2 a2) * ((q - 1) * sigmaPE p3 a3) *
              ((q - 1) * sigmaPE p4 a4) * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [S]; ring
        _ < sB * (q * p1 ^ a1 * (q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4) * (q * p5 ^ a5)) :=
            Nat.mul_lt_mul_of_pos_left hp hsB_pos
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sB * q ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hp1_sz : B * p1 ^ 5 < 10 ^ 21 := by
    have hle : B * p1 ^ 5 ≤ n := by
      dsimp only [n]
      calc B * p1 ^ 5 = B * p1 * p1 * p1 * p1 * p1 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1_le)
              (le_trans (by omega) hp2_le)) (le_trans (by omega) hp3_le)) (le_trans (by omega) hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  have hp1_ab := htail5 (by omega) (le_refl p1)
  have hp1_lt1500 : p1 < 1500 := cap_lt_of_guard (by decide) hchk.1 hp1_sz hp1_ab
  have hst_a1 := exp_step (a := a1) (rem := a2 + a3 + a4 + a5) (k := 4) (b := allowSq0) ha1
    (by clear * - ha2 ha3 ha4 ha5; omega) (by clear * - hsum_a; convert hsum_a using 1; ring)
  have ha1_opts : a1 = 1 ∨ (allowSq0 = true ∧ a1 = 2) := hst_a1.1
  have hp1_m0 : p1 ∈ ps0 := mem_v2_list hp1_p hp1_lo hp1_lt1500 ha1_opts hnd_1.1 hnd_1.2.1 hnd_1.2.2.1 hnd_1.2.2.2.1 hnd_1.2.2.2.2
  obtain ⟨r1, hr1_pw, hr1_ge2, hr1_gt, hst1⟩ := walkTails_mem hchk.2 hps0_pw hps0_ge2 hp1_m0 hp1_sz hp1_ab
  have hpm1 := prime_mod3_of_ndvd hp1_p hp1_lo (by rcases ha1_opts with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]) hnd_1.1
  unfold stepV2_1 at hst1
  dsimp only at hst1
  rw [hpm1.2.1, hpm1.2.2] at hst1
  have hisSq1_ok : ((p1 % 3 == 2) && !allowSq0) = false := by rw [hpm1.1]; exact hst_a1.2.1
  rw [if_neg (by rw [hisSq1_ok]; decide)] at hst1
  set M1 := B * p1 ^ a1; set sM1 := sB * sigmaPE p1 a1; set allowSq1 := allowSq0 && !(p1 % 3 == 2)
  have hsum_a1 : a2 + a3 + a4 + a5 ≤ if allowSq1 then 5 else 4 := by
    have h := hst_a1.2.2; rw [← hpm1.1] at h; exact h
  have hM1_sz4 : M1 * (p1 + 2) ^ 4 < 10 ^ 21 := by
    have hle : M1 * (p1 + 2) ^ 4 ≤ n := by
      dsimp only [M1, n]
      calc B * p1 ^ a1 * (p1 + 2) ^ 4 = B * p1 ^ a1 * (p1 + 2) * (p1 + 2) * (p1 + 2) * (p1 + 2) := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp12 hp2_le))
              (le_trans (by omega) hp3_le)) (le_trans (by omega) hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM1_sz4)] at hst1
  have hsM1_pos : 0 < sM1 := by
    by_contra h0; have : sM1 = 0 := by omega
    have hS0 : S = 0 := by
      calc S = sM1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM1, S]; ring
        _ = 0 := by rw [this, zero_mul]
    omega
  have htail4 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p2 → 2 * M1 * (q - 1) ^ 4 < sM1 * q ^ 4 := fun {q} hq hqp => by
    have r2 := sigmaPE_le_ratio (p := p2) (a := a2) hq hqp
    have r3 := sigmaPE_le_ratio (p := p3) (a := a3) hq (by omega)
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq (by omega)
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r2 r3) r4) r5
    have hfull : (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M1 * (q - 1) ^ 4) <
        (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM1 * q ^ 4) := by
      calc (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M1 * (q - 1) ^ 4)
          = 2 * n * (q - 1) ^ 4 := by dsimp only [M1, n]; ring
        _ < S * (q - 1) ^ 4 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM1 * ((q - 1) * sigmaPE p2 a2 * ((q - 1) * sigmaPE p3 a3) * ((q - 1) * sigmaPE p4 a4) *
              ((q - 1) * sigmaPE p5 a5)) := by dsimp only [sM1, S]; ring
        _ < sM1 * (q * p2 ^ a2 * (q * p3 ^ a3) * (q * p4 ^ a4) * (q * p5 ^ a5)) :=
            Nat.mul_lt_mul_of_pos_left hp hsM1_pos
        _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM1 * q ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM1_ab4 : 2 * M1 * (p1 + 1) ^ 4 < sM1 * (p1 + 2) ^ 4 := by
    have := htail4 (q := p1 + 2) (by omega) hp12; simpa [show p1 + 2 - 1 = p1 + 1 by omega] using this
  have hM1_g : (decide (sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4) || decide (2 * M1 ≤ sM1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM1_ab4, Nat.not_le.mpr hM1_def⟩
  rw [if_neg (by rw [hM1_g]; decide)] at hst1
  simp only [Bool.and_eq_true] at hst1
  -- Level 2
  have hp2_sz : M1 * p2 ^ 4 < 10 ^ 21 := by
    have hle : M1 * p2 ^ 4 ≤ n := by
      dsimp only [M1, n]
      calc B * p1 ^ a1 * p2 ^ 4 = B * p1 ^ a1 * p2 * p2 * p2 * p2 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2_le)
              (le_trans (by omega) hp3_le)) (le_trans (by omega) hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  have hp2_ab := htail4 (by omega) (le_refl p2)
  have hp2_lt1500 : p2 < 1500 := cap_lt_of_guard (by decide) hst1.1 hp2_sz hp2_ab
  have hst_a2 := exp_step (a := a2) (rem := a3 + a4 + a5) (k := 3) (b := allowSq1) ha2
    (by clear * - ha3 ha4 ha5; omega) (by clear * - hsum_a1; convert hsum_a1 using 1; ring)
  have ha2_opts : a2 = 1 ∨ (allowSq1 = true ∧ a2 = 2) := hst_a2.1
  have ha2_opts0 : a2 = 1 ∨ (allowSq0 = true ∧ a2 = 2) := by
    rcases ha2_opts with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨(Bool.and_eq_true _ _).mp h1 |>.1, h2⟩
  have hp2_m0 : p2 ∈ ps0 := mem_v2_list hp2_p (by omega) hp2_lt1500 ha2_opts0 hnd_2.1 hnd_2.2.1 hnd_2.2.2.1 hnd_2.2.2.2.1 hnd_2.2.2.2.2
  have hp2_m1 : p2 ∈ r1 := hr1_gt p2 hp2_m0 (by omega)
  obtain ⟨r2, hr2_pw, hr2_ge2, hr2_gt, hst2⟩ := walkTails_mem hst1.2 hr1_pw hr1_ge2 hp2_m1 hp2_sz hp2_ab
  have hpm2 := prime_mod3_of_ndvd hp2_p (by omega) (by rcases ha2_opts with h | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr h]) hnd_2.1
  unfold stepV2_2 at hst2
  dsimp only at hst2
  rw [hpm2.2.1, hpm2.2.2] at hst2
  have hisSq2_ok : ((p2 % 3 == 2) && !allowSq1) = false := by rw [hpm2.1]; exact hst_a2.2.1
  rw [if_neg (by rw [hisSq2_ok]; decide)] at hst2
  set M2 := M1 * p2 ^ a2; set sM2 := sM1 * sigmaPE p2 a2; set allowSq2 := allowSq1 && !(p2 % 3 == 2)
  have hsum_a2 : a3 + a4 + a5 ≤ if allowSq2 then 4 else 3 := by
    have h := hst_a2.2.2; rw [← hpm2.1] at h; exact h
  have hM2_sz3 : M2 * (p2 + 2) ^ 3 < 10 ^ 21 := by
    have hle : M2 * (p2 + 2) ^ 3 ≤ n := by
      dsimp only [M2, M1, n]
      calc B * p1 ^ a1 * p2 ^ a2 * (p2 + 2) ^ 3 = B * p1 ^ a1 * p2 ^ a2 * (p2 + 2) * (p2 + 2) * (p2 + 2) := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_trans hp23 hp3_le))
              (le_trans (by omega) hp4_le)) (le_trans (by omega) hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM2_sz3)] at hst2
  have hsM2_pos : 0 < sM2 := by
    by_contra h0; have : sM2 = 0 := by omega
    have hS0 : S = 0 := by
      calc S = sM2 * (sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM2, sM1, S]; ring
        _ = 0 := by rw [this, zero_mul]
    omega
  have htail3 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p3 → 2 * M2 * (q - 1) ^ 3 < sM2 * q ^ 3 := fun {q} hq hqp => by
    have r3 := sigmaPE_le_ratio (p := p3) (a := a3) hq hqp
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq (by omega)
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r3 r4) r5
    have hfull : (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M2 * (q - 1) ^ 3) <
        (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM2 * q ^ 3) := by
      calc (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * M2 * (q - 1) ^ 3)
          = 2 * n * (q - 1) ^ 3 := by dsimp only [M2, M1, n]; ring
        _ < S * (q - 1) ^ 3 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM2 * ((q - 1) * sigmaPE p3 a3 * ((q - 1) * sigmaPE p4 a4) * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [sM2, sM1, S]; ring
        _ < sM2 * (q * p3 ^ a3 * (q * p4 ^ a4) * (q * p5 ^ a5)) := Nat.mul_lt_mul_of_pos_left hp hsM2_pos
        _ = (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM2 * q ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM2_ab3 : 2 * M2 * (p2 + 1) ^ 3 < sM2 * (p2 + 2) ^ 3 := by
    have := htail3 (q := p2 + 2) (by omega) hp23; simpa [show p2 + 2 - 1 = p2 + 1 by omega] using this
  have hM2_g : (decide (sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3) || decide (2 * M2 ≤ sM2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM2_ab3, Nat.not_le.mpr hM2_def⟩
  rw [if_neg (by rw [hM2_g]; decide)] at hst2
  simp only [Bool.and_eq_true] at hst2
  exact case_V2_from3 hst2 hr2_pw hr2_ge2
    (fun x hx hpx => hr2_gt x (hr1_gt x hx (by omega)) hpx)
    (fun h2 => ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h2).1).1)
    hp3_p hp4_p hp5_p (by omega) hp23 hp34 hp45 ha3 ha4 ha5 hsum_a2 hn_lt hM3_def hM4_def hsig_eq hnd_3 hnd_4 hnd_5

/- ### Part 4B: `v3 = 1` tail walker (`Delta ∈ {6, 18}`, all `a_i = 1`, `u3 ↔ 9 ∣ sM`) -/

private def checkLeafV1 (M4 sM4 p4 : ℕ) (u4 : Bool) : Bool :=
  if 2 * M4 ≤ sM4 then true
  else
    let D := 2 * M4 - sM4
    let ok6 :=
      if u4 || sM4 ≤ 6 || (sM4 - 6) % D != 0 then true
      else
        let p5 := (sM4 - 6) / D
        let s5 := p5 + 1
        !(p4 < p5 && M4 * p5 < 10 ^ 21 &&
          s5 % 3 != 0 && s5 % 7 != 0 && s5 % 13 != 0 && s5 % 29 != 0 && s5 % 37 != 0)
    let ok18 :=
      if sM4 ≤ 18 || (sM4 - 18) % D != 0 then true
      else
        let p5 := (sM4 - 18) / D
        let s5 := p5 + 1
        let ok3 := if u4 then s5 % 3 != 0 else (s5 % 3 == 0 && s5 % 9 != 0)
        !(p4 < p5 && M4 * p5 < 10 ^ 21 &&
          ok3 && s5 % 7 != 0 && s5 % 13 != 0 && s5 % 29 != 0 && s5 % 37 != 0)
    ok6 && ok18

private def stepV1_4 (M3 sM3 : ℕ) (u3 : Bool) (p4 : ℕ) (_r4 : List ℕ) : Bool :=
  let d3 := ((p4 + 1) % 3 == 0)
  if u3 && d3 then true
  else
    let M4 := M3 * p4
    if 10 ^ 21 ≤ M4 * (p4 + 2) then true
    else
      let sM4 := sM3 * (p4 + 1)
      if sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
      else checkLeafV1 M4 sM4 p4 (u3 || d3)

private def stepV1_3 (M2 sM2 : ℕ) (u2 : Bool) (p3 : ℕ) (r3 : List ℕ) : Bool :=
  let d3 := ((p3 + 1) % 3 == 0)
  if u2 && d3 then true
  else
    let M3 := M2 * p3
    if 10 ^ 21 ≤ M3 * (p3 + 2) ^ 2 then true
    else
      let sM3 := sM2 * (p3 + 1)
      if sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2 || 2 * M3 ≤ sM3 then true
      else
        (10 ^ 21 ≤ M3 * 1500 ^ 2 || sM3 * 1500 ^ 2 ≤ 2 * M3 * 1499 ^ 2) &&
        walkTails M3 sM3 2 (stepV1_4 M3 sM3 (u2 || d3)) r3

private def stepV1_2 (M1 sM1 : ℕ) (u1 : Bool) (p2 : ℕ) (r2 : List ℕ) : Bool :=
  let d3 := ((p2 + 1) % 3 == 0)
  if u1 && d3 then true
  else
    let M2 := M1 * p2
    if 10 ^ 21 ≤ M2 * (p2 + 2) ^ 3 then true
    else
      let sM2 := sM1 * (p2 + 1)
      if sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3 || 2 * M2 ≤ sM2 then true
      else
        (10 ^ 21 ≤ M2 * 1500 ^ 3 || sM2 * 1500 ^ 3 ≤ 2 * M2 * 1499 ^ 3) &&
        walkTails M2 sM2 3 (stepV1_3 M2 sM2 (u1 || d3)) r2

private def stepV1_1 (B sB : ℕ) (p1 : ℕ) (r1 : List ℕ) : Bool :=
  let u1 := ((p1 + 1) % 3 == 0)
  let M1 := B * p1
  if 10 ^ 21 ≤ M1 * (p1 + 2) ^ 4 then true
  else
    let sM1 := sB * (p1 + 1)
    if sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4 || 2 * M1 ≤ sM1 then true
    else
      (10 ^ 21 ≤ M1 * 1500 ^ 4 || sM1 * 1500 ^ 4 ≤ 2 * M1 * 1499 ^ 4) &&
      walkTails M1 sM1 4 (stepV1_2 M1 sM1 u1) r1

private def checkV1 (B sB : ℕ) : Bool :=
  (10 ^ 21 ≤ B * 1500 ^ 5 || sB * 1500 ^ 5 ≤ 2 * B * 1499 ^ 5) &&
  walkTails B sB 5 (stepV1_1 B sB) gv1List

private lemma checkV1_3411 : checkV1 5792085117 11287276800 = true := by decide +kernel
private lemma checkV1_4411 : checkV1 17376255351 34144012320 = true := by decide +kernel

private lemma case_V1_false
    {B sB p1 p2 p3 p4 p5 Delta : ℕ}
    (hchk : checkV1 B sB = true)
    (hsB_3 : 3 ∣ sB) (hsB_n9 : ¬ 9 ∣ sB)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (_hp5_p : p5.Prime)
    (hp1_lo : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hDelta : Delta = 6 ∨ Delta = 18)
    (hn_lt : B * p1 * p2 * p3 * p4 * p5 < 10 ^ 21)
    (hM1_def : sB * (p1 + 1) < 2 * (B * p1))
    (hM2_def : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hM3_def : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hM4_def : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B * p1 * p2 * p3 * p4))
    (hsig_eq : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B * p1 * p2 * p3 * p4 * p5) + Delta)
    (hnd27 : ¬ 27 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hnd7 : ¬ 7 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hnd13 : ¬ 13 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hnd29 : ¬ 29 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hnd37 : ¬ 37 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (h9_d6 : Delta = 6 → ¬ 9 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (h9_d18 : Delta = 18 → 9 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) :
    False := by
  set n := B * p1 * p2 * p3 * p4 * p5
  set S := sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)
  have hab : 2 * n < S := by rcases hDelta with rfl | rfl <;> clear * - hsig_eq <;> omega
  have hsB_pos : 0 < sB := by
    by_contra h0; have : sB = 0 := by omega
    have hS0 : S = 0 := by dsimp only [S]; rw [this]; ring
    omega
  have hrat1 : ∀ (p : ℕ) {q : ℕ}, 2 ≤ q → q ≤ p → (q - 1) * (p + 1) < q * p := fun p {q} hq hqp => by
    have h := sigmaPE_le_ratio (p := p) (a := 1) hq hqp
    simpa [sigmaPE, add_comm] using h
  have hnd_fac : ∀ (s : ℕ), s ∣ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
      (¬ 9 ∣ s) ∧ (¬ 7 ∣ s) ∧ (¬ 13 ∣ s) ∧ (¬ 29 ∣ s) ∧ (¬ 37 ∣ s) := fun s hd => by
    have hS : s ∣ S := dvd_trans hd ⟨sB, by dsimp only [S]; ring⟩
    have h27 : ¬ 9 ∣ s := fun h9 => hnd27 (dvd_trans (Nat.mul_dvd_mul hsB_3 h9)
      (by rcases hd with ⟨k, hk⟩; refine ⟨k, ?_⟩; dsimp only [S]; calc sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = sB * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1)) := by ring
        _ = sB * (s * k) := by rw [hk]
        _ = sB * s * k := by ring))
    exact ⟨h27, fun h => hnd7 (dvd_trans h hS), fun h => hnd13 (dvd_trans h hS),
      fun h => hnd29 (dvd_trans h hS), fun h => hnd37 (dvd_trans h hS)⟩
  have hnd_1 := hnd_fac (p1 + 1) ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hnd_2 := hnd_fac (p2 + 1) ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hnd_3 := hnd_fac (p3 + 1) ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩
  have hnd_4 := hnd_fac (p4 + 1) ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩
  have hnd_5 := hnd_fac (p5 + 1) ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩
  have hmem_gv1 : ∀ {p : ℕ}, p.Prime → 83 ≤ p → p < 1500 →
      (¬ 9 ∣ p + 1) ∧ (¬ 7 ∣ p + 1) ∧ (¬ 13 ∣ p + 1) ∧ (¬ 29 ∣ p + 1) ∧ (¬ 37 ∣ p + 1) →
      p ∈ gv1List := fun {p} hp hlo hhi h =>
    gv1_of p (prime_mem_primes1500 hp hlo hhi)
      (fun hm => h.1 (Nat.dvd_of_mod_eq_zero hm)) (fun hm => h.2.1 (Nat.dvd_of_mod_eq_zero hm))
      (fun hm => h.2.2.1 (Nat.dvd_of_mod_eq_zero hm)) (fun hm => h.2.2.2.1 (Nat.dvd_of_mod_eq_zero hm))
      (fun hm => h.2.2.2.2 (Nat.dvd_of_mod_eq_zero hm))
  have hno_two3 : ∀ {a b : ℕ}, 3 ∣ a → 3 ∣ b → sB * a * b ∣ S → False := fun {a b} ha hb hd => by
    have h27 : 27 ∣ sB * a * b := Nat.mul_dvd_mul (Nat.mul_dvd_mul hsB_3 ha) hb
    exact hnd27 (dvd_trans h27 hd)
  unfold checkV1 at hchk
  simp only [Bool.and_eq_true] at hchk
  -- Level 1
  have htail5 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p1 → 2 * B * (q - 1) ^ 5 < sB * q ^ 5 := fun {q} hq hqp => by
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (hrat1 p1 hq hqp) (hrat1 p2 hq (by omega))) (hrat1 p3 hq (by omega))) (hrat1 p4 hq (by omega))) (hrat1 p5 hq (by omega))
    have hfull : (p1 * p2 * p3 * p4 * p5) * (2 * B * (q - 1) ^ 5) < (p1 * p2 * p3 * p4 * p5) * (sB * q ^ 5) := by
      calc (p1 * p2 * p3 * p4 * p5) * (2 * B * (q - 1) ^ 5) = 2 * n * (q - 1) ^ 5 := by dsimp only [n]; ring
        _ < S * (q - 1) ^ 5 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sB * ((q - 1) * (p1 + 1) * ((q - 1) * (p2 + 1)) * ((q - 1) * (p3 + 1)) *
              ((q - 1) * (p4 + 1)) * ((q - 1) * (p5 + 1))) := by dsimp only [S]; ring
        _ < sB * (q * p1 * (q * p2) * (q * p3) * (q * p4) * (q * p5)) := Nat.mul_lt_mul_of_pos_left hp hsB_pos
        _ = (p1 * p2 * p3 * p4 * p5) * (sB * q ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hp1_sz : B * p1 ^ 5 < 10 ^ 21 := by
    have hle : B * p1 ^ 5 ≤ n := by
      dsimp only [n]
      calc B * p1 ^ 5 = B * p1 * p1 * p1 * p1 * p1 := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  have hp1_ab := htail5 (by omega) (le_refl p1)
  have hp1_lt1500 : p1 < 1500 := cap_lt_of_guard (by decide) hchk.1 hp1_sz hp1_ab
  have hp1_m0 : p1 ∈ gv1List := hmem_gv1 hp1_p hp1_lo hp1_lt1500 hnd_1
  obtain ⟨r1, hr1_pw, hr1_ge2, hr1_gt, hst1⟩ := walkTails_mem hchk.2 gv1List_pw gv1_ge2 hp1_m0 hp1_sz hp1_ab
  unfold stepV1_1 at hst1
  dsimp only at hst1
  set u1 := ((p1 + 1) % 3 == 0); set M1 := B * p1; set sM1 := sB * (p1 + 1)
  have hu1_iff : u1 = true ↔ 3 ∣ (p1 + 1) := by dsimp only [u1]; simp [Nat.dvd_iff_mod_eq_zero]
  have hM1_sz4 : M1 * (p1 + 2) ^ 4 < 10 ^ 21 := by
    have hle : M1 * (p1 + 2) ^ 4 ≤ n := by
      dsimp only [M1, n]
      calc B * p1 * (p1 + 2) ^ 4 = B * p1 * (p1 + 2) * (p1 + 2) * (p1 + 2) * (p1 + 2) := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp12) (by omega)) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM1_sz4)] at hst1
  have hsM1_pos : 0 < sM1 := Nat.mul_pos hsB_pos (by omega)
  have htail4 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p2 → 2 * M1 * (q - 1) ^ 4 < sM1 * q ^ 4 := fun {q} hq hqp => by
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (hrat1 p2 hq hqp) (hrat1 p3 hq (by omega))) (hrat1 p4 hq (by omega))) (hrat1 p5 hq (by omega))
    have hfull : (p2 * p3 * p4 * p5) * (2 * M1 * (q - 1) ^ 4) < (p2 * p3 * p4 * p5) * (sM1 * q ^ 4) := by
      calc (p2 * p3 * p4 * p5) * (2 * M1 * (q - 1) ^ 4) = 2 * n * (q - 1) ^ 4 := by dsimp only [M1, n]; ring
        _ < S * (q - 1) ^ 4 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM1 * ((q - 1) * (p2 + 1) * ((q - 1) * (p3 + 1)) * ((q - 1) * (p4 + 1)) * ((q - 1) * (p5 + 1))) := by dsimp only [sM1, S]; ring
        _ < sM1 * (q * p2 * (q * p3) * (q * p4) * (q * p5)) := Nat.mul_lt_mul_of_pos_left hp hsM1_pos
        _ = (p2 * p3 * p4 * p5) * (sM1 * q ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM1_ab4 : 2 * M1 * (p1 + 1) ^ 4 < sM1 * (p1 + 2) ^ 4 := by
    have := htail4 (q := p1 + 2) (by omega) hp12; simpa [show p1 + 2 - 1 = p1 + 1 by omega] using this
  have hM1_g : (decide (sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4) || decide (2 * M1 ≤ sM1)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM1_ab4, Nat.not_le.mpr hM1_def⟩
  rw [if_neg (by rw [hM1_g]; decide)] at hst1
  simp only [Bool.and_eq_true] at hst1
  -- Level 2
  have hp2_sz : M1 * p2 ^ 4 < 10 ^ 21 := by
    have hle : M1 * p2 ^ 4 ≤ n := by
      dsimp only [M1, n]
      calc B * p1 * p2 ^ 4 = B * p1 * p2 * p2 * p2 * p2 := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  have hp2_ab := htail4 (by omega) (le_refl p2)
  have hp2_lt1500 : p2 < 1500 := cap_lt_of_guard (by decide) hst1.1 hp2_sz hp2_ab
  have hp2_m1 : p2 ∈ r1 := hr1_gt p2 (hmem_gv1 hp2_p (by omega) hp2_lt1500 hnd_2) (by omega)
  obtain ⟨r2, hr2_pw, hr2_ge2, hr2_gt, hst2⟩ := walkTails_mem hst1.2 hr1_pw hr1_ge2 hp2_m1 hp2_sz hp2_ab
  unfold stepV1_2 at hst2
  dsimp only at hst2
  have hu12_f : (u1 && ((p2 + 1) % 3 == 0)) = false := by
    by_contra hne
    have ht : (u1 && ((p2 + 1) % 3 == 0)) = true := Bool.eq_true_of_not_eq_false hne
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hno_two3 (hu1_iff.mp ht.1) (Nat.dvd_of_mod_eq_zero ht.2) ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by dsimp only [S]; ring⟩
  rw [if_neg (by rw [hu12_f]; decide)] at hst2
  set u2 := u1 || ((p2 + 1) % 3 == 0); set M2 := M1 * p2; set sM2 := sM1 * (p2 + 1)
  have hu2_iff : u2 = true ↔ 3 ∣ (p1 + 1) * (p2 + 1) := by
    dsimp only [u2]; simp only [Bool.or_eq_true, hu1_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).symm
  have hM2_sz3 : M2 * (p2 + 2) ^ 3 < 10 ^ 21 := by
    have hle : M2 * (p2 + 2) ^ 3 ≤ n := by
      dsimp only [M2, M1, n]
      calc B * p1 * p2 * (p2 + 2) ^ 3 = B * p1 * p2 * (p2 + 2) * (p2 + 2) * (p2 + 2) := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp23) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM2_sz3)] at hst2
  have hsM2_pos : 0 < sM2 := Nat.mul_pos hsM1_pos (by omega)
  have htail3 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p3 → 2 * M2 * (q - 1) ^ 3 < sM2 * q ^ 3 := fun {q} hq hqp => by
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (hrat1 p3 hq hqp) (hrat1 p4 hq (by omega))) (hrat1 p5 hq (by omega))
    have hfull : (p3 * p4 * p5) * (2 * M2 * (q - 1) ^ 3) < (p3 * p4 * p5) * (sM2 * q ^ 3) := by
      calc (p3 * p4 * p5) * (2 * M2 * (q - 1) ^ 3) = 2 * n * (q - 1) ^ 3 := by dsimp only [M2, M1, n]; ring
        _ < S * (q - 1) ^ 3 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM2 * ((q - 1) * (p3 + 1) * ((q - 1) * (p4 + 1)) * ((q - 1) * (p5 + 1))) := by dsimp only [sM2, sM1, S]; ring
        _ < sM2 * (q * p3 * (q * p4) * (q * p5)) := Nat.mul_lt_mul_of_pos_left hp hsM2_pos
        _ = (p3 * p4 * p5) * (sM2 * q ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM2_ab3 : 2 * M2 * (p2 + 1) ^ 3 < sM2 * (p2 + 2) ^ 3 := by
    have := htail3 (q := p2 + 2) (by omega) hp23; simpa [show p2 + 2 - 1 = p2 + 1 by omega] using this
  have hM2_g : (decide (sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3) || decide (2 * M2 ≤ sM2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM2_ab3, Nat.not_le.mpr hM2_def⟩
  rw [if_neg (by rw [hM2_g]; decide)] at hst2
  simp only [Bool.and_eq_true] at hst2
  -- Level 3
  have hp3_sz : M2 * p3 ^ 3 < 10 ^ 21 := by
    have hle : M2 * p3 ^ 3 ≤ n := by
      dsimp only [M2, M1, n]
      calc B * p1 * p2 * p3 ^ 3 = B * p1 * p2 * p3 * p3 * p3 := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (le_refl _) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  have hp3_ab := htail3 (by omega) (le_refl p3)
  have hp3_lt1500 : p3 < 1500 := cap_lt_of_guard (by decide) hst2.1 hp3_sz hp3_ab
  have hp3_m2 : p3 ∈ r2 := hr2_gt p3 (hr1_gt p3 (hmem_gv1 hp3_p (by omega) hp3_lt1500 hnd_3) (by omega)) (by omega)
  obtain ⟨r3, hr3_pw, hr3_ge2, hr3_gt, hst3⟩ := walkTails_mem hst2.2 hr2_pw hr2_ge2 hp3_m2 hp3_sz hp3_ab
  unfold stepV1_3 at hst3
  dsimp only at hst3
  have hu23_f : (u2 && ((p3 + 1) % 3 == 0)) = false := by
    by_contra hne
    have ht : (u2 && ((p3 + 1) % 3 == 0)) = true := Bool.eq_true_of_not_eq_false hne
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hno_two3 (hu2_iff.mp ht.1) (Nat.dvd_of_mod_eq_zero ht.2) ⟨(p4 + 1) * (p5 + 1), by dsimp only [S]; ring⟩
  rw [if_neg (by rw [hu23_f]; decide)] at hst3
  set u3 := u2 || ((p3 + 1) % 3 == 0); set M3 := M2 * p3; set sM3 := sM2 * (p3 + 1)
  have hu3_iff : u3 = true ↔ 3 ∣ (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    dsimp only [u3]; simp only [Bool.or_eq_true, hu2_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).symm
  have hM3_sz2 : M3 * (p3 + 2) ^ 2 < 10 ^ 21 := by
    have hle : M3 * (p3 + 2) ^ 2 ≤ n := by
      dsimp only [M3, M2, M1, n]
      calc B * p1 * p2 * p3 * (p3 + 2) ^ 2 = B * p1 * p2 * p3 * (p3 + 2) * (p3 + 2) := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp34) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM3_sz2)] at hst3
  have hsM3_pos : 0 < sM3 := Nat.mul_pos hsM2_pos (by omega)
  have htail2 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p4 → 2 * M3 * (q - 1) ^ 2 < sM3 * q ^ 2 := fun {q} hq hqp => by
    have hp := Nat.mul_lt_mul'' (hrat1 p4 hq hqp) (hrat1 p5 hq (by omega))
    have hfull : (p4 * p5) * (2 * M3 * (q - 1) ^ 2) < (p4 * p5) * (sM3 * q ^ 2) := by
      calc (p4 * p5) * (2 * M3 * (q - 1) ^ 2) = 2 * n * (q - 1) ^ 2 := by dsimp only [M3, M2, M1, n]; ring
        _ < S * (q - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM3 * ((q - 1) * (p4 + 1) * ((q - 1) * (p5 + 1))) := by dsimp only [sM3, sM2, sM1, S]; ring
        _ < sM3 * (q * p4 * (q * p5)) := Nat.mul_lt_mul_of_pos_left hp hsM3_pos
        _ = (p4 * p5) * (sM3 * q ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM3_ab2 : 2 * M3 * (p3 + 1) ^ 2 < sM3 * (p3 + 2) ^ 2 := by
    have := htail2 (q := p3 + 2) (by omega) hp34; simpa [show p3 + 2 - 1 = p3 + 1 by omega] using this
  have hM3_g : (decide (sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2) || decide (2 * M3 ≤ sM3)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨Nat.not_le.mpr hM3_ab2, Nat.not_le.mpr hM3_def⟩
  rw [if_neg (by rw [hM3_g]; decide)] at hst3
  simp only [Bool.and_eq_true] at hst3
  -- Level 4
  have hp4_sz : M3 * p4 ^ 2 < 10 ^ 21 := by
    have hle : M3 * p4 ^ 2 ≤ n := by
      dsimp only [M3, M2, M1, n]
      calc B * p1 * p2 * p3 * p4 ^ 2 = B * p1 * p2 * p3 * p4 * p4 := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 := Nat.mul_le_mul (le_refl _) (by omega)
    exact lt_of_le_of_lt hle hn_lt
  have hp4_ab := htail2 (by omega) (le_refl p4)
  have hp4_lt1500 : p4 < 1500 := cap_lt_of_guard (by decide) hst3.1 hp4_sz hp4_ab
  have hp4_m3 : p4 ∈ r3 := hr3_gt p4 (hr2_gt p4 (hr1_gt p4 (hmem_gv1 hp4_p (by omega) hp4_lt1500 hnd_4) (by omega)) (by omega)) (by omega)
  obtain ⟨_, _, _, _, hst4⟩ := walkTails_mem hst3.2 hr3_pw hr3_ge2 hp4_m3 hp4_sz hp4_ab
  unfold stepV1_4 at hst4
  dsimp only at hst4
  have hu34_f : (u3 && ((p4 + 1) % 3 == 0)) = false := by
    by_contra hne
    have ht : (u3 && ((p4 + 1) % 3 == 0)) = true := Bool.eq_true_of_not_eq_false hne
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hno_two3 (hu3_iff.mp ht.1) (Nat.dvd_of_mod_eq_zero ht.2) ⟨p5 + 1, by dsimp only [S]; ring⟩
  rw [if_neg (by rw [hu34_f]; decide)] at hst4
  set u4 := u3 || ((p4 + 1) % 3 == 0); set M4 := M3 * p4; set sM4 := sM3 * (p4 + 1)
  have hu4_iff : u4 = true ↔ 3 ∣ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    dsimp only [u4]; simp only [Bool.or_eq_true, hu3_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).symm
  have hM4_sz1 : M4 * (p4 + 2) < 10 ^ 21 := by
    have hle : M4 * (p4 + 2) ≤ n := by dsimp only [M4, M3, M2, M1, n]; exact Nat.mul_le_mul_left _ hp45
    exact lt_of_le_of_lt hle hn_lt
  rw [if_neg (Nat.not_le.mpr hM4_sz1)] at hst4
  have hsM4_pos : 0 < sM4 := Nat.mul_pos hsM3_pos (by omega)
  have htail1 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p5 → 2 * M4 * (q - 1) < sM4 * q := fun {q} hq hqp => by
    have r5 := hrat1 p5 hq hqp
    have hfull : p5 * (2 * M4 * (q - 1)) < p5 * (sM4 * q) := by
      calc p5 * (2 * M4 * (q - 1)) = 2 * n * (q - 1) := by dsimp only [M4, M3, M2, M1, n]; ring
        _ < S * (q - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = sM4 * ((q - 1) * (p5 + 1)) := by dsimp only [sM4, sM3, sM2, sM1, S]; ring
        _ < sM4 * (q * p5) := Nat.mul_lt_mul_of_pos_left r5 hsM4_pos
        _ = p5 * (sM4 * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM4_ab1 : 2 * M4 * (p4 + 1) < sM4 * (p4 + 2) := by
    have := htail1 (q := p4 + 2) (by omega) hp45; simpa [show p4 + 2 - 1 = p4 + 1 by omega] using this
  rw [if_neg (Nat.not_le.mpr hM4_ab1)] at hst4
  -- Evaluate checkLeafV1
  unfold checkLeafV1 at hst4
  rw [if_neg (Nat.not_le.mpr hM4_def)] at hst4
  dsimp only at hst4
  simp only [Bool.and_eq_true] at hst4
  rcases hst4 with ⟨hok6, hok18⟩
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by clear * - hM4_def; omega
  have hDp5 : D * p5 = sM4 - Delta ∧ Delta < sM4 := by
    have h1 : sM4 * p5 + sM4 = 2 * M4 * p5 + Delta := by
      calc sM4 * p5 + sM4 = sM4 * (p5 + 1) := by ring
        _ = 2 * (M4 * p5) + Delta := hsig_eq
        _ = 2 * M4 * p5 + Delta := by ring
    have h2 : (D + sM4) * p5 = 2 * M4 * p5 := by rw [Nat.sub_add_cancel (le_of_lt hM4_def)]
    have h3 : D * p5 + sM4 * p5 = 2 * M4 * p5 := by rw [← add_mul]; exact h2
    have hDp5_pos : 0 < D * p5 := Nat.mul_pos hD_pos (by omega)
    constructor <;> clear * - h1 h3 hDp5_pos <;> omega
  have hmod : (sM4 - Delta) % D = 0 := by rw [← hDp5.1, Nat.mul_mod_right]
  have hdiv : (sM4 - Delta) / D = p5 := by rw [← hDp5.1, Nat.mul_div_cancel_left p5 hD_pos]
  have hM4p5_lt : M4 * p5 < 10 ^ 21 := hn_lt
  have hp4_lt_p5 : p4 < p5 := by omega
  have h7m : ((p5 + 1) % 7 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.1 (Nat.dvd_of_mod_eq_zero h)
  have h13m : ((p5 + 1) % 13 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.1 (Nat.dvd_of_mod_eq_zero h)
  have h29m : ((p5 + 1) % 29 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.2.1 (Nat.dvd_of_mod_eq_zero h)
  have h37m : ((p5 + 1) % 37 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => hnd_5.2.2.2.2 (Nat.dvd_of_mod_eq_zero h)
  rcases hDelta with rfl | rfl
  · -- Delta = 6
    have hu4_f : u4 = false := by
      cases hu4 : u4
      · rfl
      · exfalso
        have h3p := hu4_iff.mp hu4
        have h9 : 9 ∣ sM4 := by
          have : sM4 = sB * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by dsimp only [sM4, sM3, sM2, sM1]; ring
          rw [this]; exact Nat.mul_dvd_mul hsB_3 h3p
        exact h9_d6 rfl (dvd_trans h9 ⟨p5 + 1, rfl⟩)
    have h3m : ((p5 + 1) % 3 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h3
      have h9 : 9 ∣ sB * (p5 + 1) := Nat.mul_dvd_mul hsB_3 (Nat.dvd_of_mod_eq_zero h3)
      exact h9_d6 rfl (dvd_trans h9 ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by dsimp only [S]; ring⟩)
    have hcond6 : (u4 || decide (sM4 ≤ 6) || ((sM4 - 6) % (2 * M4 - sM4) != 0)) = false := by
      dsimp only [D] at hmod
      simp only [hu4_f, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨by clear * - hDp5; omega, hmod⟩
    rw [if_neg (by rw [hcond6]; decide)] at hok6
    have hdiv' : (sM4 - 6) / (2 * M4 - sM4) = p5 := hdiv
    rw [hdiv'] at hok6
    simp only [hp4_lt_p5, hM4p5_lt, h3m, h7m, h13m, h29m, h37m, decide_true, Bool.and_true, Bool.not_true] at hok6
    exact Bool.false_ne_true hok6
  · -- Delta = 18
    have hok3 : (if u4 = true then (p5 + 1) % 3 != 0 else ((p5 + 1) % 3 == 0 && (p5 + 1) % 9 != 0)) = true := by
      cases hu4 : u4
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        have h3_not_p14 : ¬ 3 ∣ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := fun h => by
          have := hu4_iff.mpr h; rw [hu4] at this; exact Bool.false_ne_true this
        rcases hsB_3 with ⟨qB, hqB⟩
        have h3_not_qB : ¬ 3 ∣ qB := fun h => hsB_n9 (by rcases h with ⟨t, ht⟩; exact ⟨t, by rw [hqB, ht]; ring⟩)
        have h9S := h9_d18 rfl
        have h3_rest : 3 ∣ qB * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (p5 + 1) := by
          rcases h9S with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have heq : 3 * (qB * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (p5 + 1)) = 3 * (3 * k) := by
            calc 3 * (qB * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (p5 + 1))
                = (3 * qB) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by ring
              _ = S := by rw [← hqB]
              _ = 9 * k := hk
              _ = 3 * (3 * k) := by ring
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) heq
        have h3_p5 : 3 ∣ p5 + 1 := by
          rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h3_rest with hL | hR
          · rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hL with h1 | h2
            · exact absurd h1 h3_not_qB
            · exact absurd h2 h3_not_p14
          · exact hR
        exact ⟨Nat.mod_eq_zero_of_dvd h3_p5, fun h => hnd_5.1 (Nat.dvd_of_mod_eq_zero h)⟩
      · simp only [↓reduceIte, bne_iff_ne, ne_eq]
        intro h3
        exact hno_two3 (hu4_iff.mp hu4) (Nat.dvd_of_mod_eq_zero h3) ⟨1, by dsimp only [S]; ring⟩
    have hcond18 : (decide (sM4 ≤ 18) || ((sM4 - 18) % (2 * M4 - sM4) != 0)) = false := by
      dsimp only [D] at hmod
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      exact ⟨by clear * - hDp5; omega, hmod⟩
    rw [if_neg (by rw [hcond18]; decide)] at hok18
    have hdiv' : (sM4 - 18) / (2 * M4 - sM4) = p5 := hdiv
    rw [hdiv'] at hok18
    simp only [hp4_lt_p5, hM4p5_lt, hok3, h7m, h13m, h29m, h37m, decide_true, Bool.and_true, Bool.not_true] at hok18
    exact Bool.false_ne_true hok18

/- ### Part 5: Box closure and main theorem -/

private lemma box_false
    (e3 e13 e29 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (he3 : 3 ≤ e3) (he13 : 1 ≤ e13) (he29 : 1 ≤ e29) (he37 : 1 ≤ e37)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge81 : 81 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hn_weird : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Weird)
    (hdef : ∀ d ∈ (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      d.Deficient) : False := by
  have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
    hp.odd_of_ne_two (by clear * - h2; omega)
  have hnp : ∀ {p k : ℕ}, p.Prime → ¬ k.Prime → p ≠ k := fun hp hnk h => hnk (h ▸ hp)
  have hp1_lo : 83 ≤ p1 := by
    have h81 : p1 ≠ 81 := hnp hp1_p (by decide)
    rcases hp1_odd with ⟨k, hk⟩; clear * - hp1_ge81 h81 hk; omega
  have hp2_lo : 89 ≤ p2 := by
    have h85 : p2 ≠ 85 := hnp hp2_p (by decide)
    have h87 : p2 ≠ 87 := hnp hp2_p (by decide)
    rcases hodd_p hp2_p (by clear * - hp1_lo hp12; omega) with ⟨k, hk⟩
    clear * - hp1_lo hp12 h85 h87 hk; omega
  have hp3_lo : 97 ≤ p3 := by
    have h91 : p3 ≠ 91 := hnp hp3_p (by decide)
    have h93 : p3 ≠ 93 := hnp hp3_p (by decide)
    have h95 : p3 ≠ 95 := hnp hp3_p (by decide)
    rcases hodd_p hp3_p (by clear * - hp2_lo hp23; omega) with ⟨k, hk⟩
    clear * - hp2_lo hp23 h91 h93 h95 hk; omega
  have hp4_lo : 101 ≤ p4 := by
    have h99 : p4 ≠ 99 := hnp hp4_p (by decide)
    rcases hodd_p hp4_p (by clear * - hp3_lo hp34; omega) with ⟨k, hk⟩
    clear * - hp3_lo hp34 h99 hk; omega
  have hp5_lo : 103 ≤ p5 := by clear * - hp4_lo hp45; omega
  set n := 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have h3_lo : 27 ≤ 3 ^ e3 := show 3 ^ 3 ≤ 3 ^ e3 from Nat.pow_le_pow_right (by decide) he3
  have h13_lo : 13 ≤ 13 ^ e13 := Nat.le_self_pow (by clear * - he13; omega) 13
  have h29_lo : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by clear * - he29; omega) 29
  have h37_lo : 37 ≤ 37 ^ e37 := Nat.le_self_pow (by clear * - he37; omega) 37
  have hp1_pow : 83 ≤ p1 ^ a1 := le_trans hp1_lo (Nat.le_self_pow (by clear * - ha1; omega) p1)
  have hp2_pow : 89 ≤ p2 ^ a2 := le_trans hp2_lo (Nat.le_self_pow (by clear * - ha2; omega) p2)
  have hp3_pow : 97 ≤ p3 ^ a3 := le_trans hp3_lo (Nat.le_self_pow (by clear * - ha3; omega) p3)
  have hp4_pow : 101 ≤ p4 ^ a4 := le_trans hp4_lo (Nat.le_self_pow (by clear * - ha4; omega) p4)
  have hp5_pow : 103 ≤ p5 ^ a5 := le_trans hp5_lo (Nat.le_self_pow (by clear * - ha5; omega) p5)
  have hB_ge : 2636361 ≤ 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3_lo) h13_lo) h29_lo) h37_lo
    have hv : 27 * 7 * 13 * 29 * 37 = 2636361 := by decide
    rw [hv] at hmul; exact hmul
  have hn_gt13 : 13 < n := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    clear * - hmul; omega
  have hn_pos : 0 < n := by clear * - hn_gt13; omega
  -- Pure size caps on p1..p5
  have hp1_hi : p1 < 824 := by
    by_contra hge
    have h5 : 824 ^ 5 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h1 : 824 ≤ p1 ^ a1 := le_trans (by clear * - hge; omega) (Nat.le_self_pow (by clear * - ha1; omega) p1)
      have h2 : 824 ≤ p2 ^ a2 := le_trans (by clear * - hge hp12; omega) (Nat.le_self_pow (by clear * - ha2; omega) p2)
      have h3 : 824 ≤ p3 ^ a3 := le_trans (by clear * - hge hp12 hp23; omega) (Nat.le_self_pow (by clear * - ha3; omega) p3)
      have h4 : 824 ≤ p4 ^ a4 := le_trans (by clear * - hge hp12 hp23 hp34; omega) (Nat.le_self_pow (by clear * - ha4; omega) p4)
      have h5' : 824 ≤ p5 ^ a5 := le_trans (by clear * - hge hp12 hp23 hp34 hp45; omega) (Nat.le_self_pow (by clear * - ha5; omega) p5)
      calc 824 ^ 5 = 824 * 824 * 824 * 824 * 824 := by ring
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5'
    have hle : 2636361 * 824 ^ 5 ≤ n := by
      have hm := Nat.mul_le_mul hB_ge h5
      have heq : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
      rwa [heq] at hm
    have hbig : 10 ^ 21 ≤ 2636361 * 824 ^ 5 := by decide
    clear * - hle hbig hn_lt; omega
  have hp2_hi : p2 < 1463 := by
    by_contra hge
    have h4 : 1463 ^ 4 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h2 : 1463 ≤ p2 ^ a2 := le_trans (by clear * - hge; omega) (Nat.le_self_pow (by clear * - ha2; omega) p2)
      have h3 : 1463 ≤ p3 ^ a3 := le_trans (by clear * - hge hp23; omega) (Nat.le_self_pow (by clear * - ha3; omega) p3)
      have h4' : 1463 ≤ p4 ^ a4 := le_trans (by clear * - hge hp23 hp34; omega) (Nat.le_self_pow (by clear * - ha4; omega) p4)
      have h5 : 1463 ≤ p5 ^ a5 := le_trans (by clear * - hge hp23 hp34 hp45; omega) (Nat.le_self_pow (by clear * - ha5; omega) p5)
      calc 1463 ^ 4 = 1463 * 1463 * 1463 * 1463 := by ring
        _ ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4') h5
    have hle : 2636361 * 83 * 1463 ^ 4 ≤ n := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) h4
      have heq : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
      rwa [heq] at hm
    have hbig : 10 ^ 21 ≤ 2636361 * 83 * 1463 ^ 4 := by decide
    clear * - hle hbig hn_lt; omega
  have hp3_hi : p3 < 3718 := by
    by_contra hge
    have h3 : 3718 ^ 3 ≤ p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h3' : 3718 ≤ p3 ^ a3 := le_trans (by clear * - hge; omega) (Nat.le_self_pow (by clear * - ha3; omega) p3)
      have h4 : 3718 ≤ p4 ^ a4 := le_trans (by clear * - hge hp34; omega) (Nat.le_self_pow (by clear * - ha4; omega) p4)
      have h5 : 3718 ≤ p5 ^ a5 := le_trans (by clear * - hge hp34 hp45; omega) (Nat.le_self_pow (by clear * - ha5; omega) p5)
      calc 3718 ^ 3 = 3718 * 3718 * 3718 := by ring
        _ ≤ p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := Nat.mul_le_mul (Nat.mul_le_mul h3' h4) h5
    have hle : 2636361 * 83 * 89 * 3718 ^ 3 ≤ n := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) h3
      have heq : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
      rwa [heq] at hm
    have hbig : 10 ^ 21 ≤ 2636361 * 83 * 89 * 3718 ^ 3 := by decide
    clear * - hle hbig hn_lt; omega
  have hp4_hi : p4 < 23010 := by
    by_contra hge
    have h2 : 23010 ^ 2 ≤ p4 ^ a4 * p5 ^ a5 := by
      have h4 : 23010 ≤ p4 ^ a4 := le_trans (by clear * - hge; omega) (Nat.le_self_pow (by clear * - ha4; omega) p4)
      have h5 : 23010 ≤ p5 ^ a5 := le_trans (by clear * - hge hp45; omega) (Nat.le_self_pow (by clear * - ha5; omega) p5)
      calc 23010 ^ 2 = 23010 * 23010 := by ring
        _ ≤ p4 ^ a4 * p5 ^ a5 := Nat.mul_le_mul h4 h5
    have hle : 2636361 * 83 * 89 * 97 * 23010 ^ 2 ≤ n := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) h2
      have heq : 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * (p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
      rwa [heq] at hm
    have hbig : 10 ^ 21 ≤ 2636361 * 83 * 89 * 97 * 23010 ^ 2 := by decide
    clear * - hle hbig hn_lt; omega
  have hp5_hi : p5 < 5241284 := by
    by_contra hge
    have h5 : 5241284 ≤ p5 ^ a5 := le_trans (by clear * - hge; omega) (Nat.le_self_pow (by clear * - ha5; omega) p5)
    have hle : 2636361 * 83 * 89 * 97 * 101 * 5241284 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) h5
    have hbig : 10 ^ 21 ≤ 2636361 * 83 * 89 * 97 * 101 * 5241284 := by decide
    clear * - hle hbig hn_lt; omega
  -- Coprimality and exact sigma(n)
  have hcop_7 : (3 ^ e3).Coprime 7 := (prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e3
  have hcop_13 : (3 ^ e3 * 7).Coprime (13 ^ e13) :=
    ((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e3 |>.mul_left
      (prime_coprime_of_lt (by decide) (by decide) (by decide))).pow_right e13
  have hcop_29 : (3 ^ e3 * 7 * 13 ^ e13).Coprime (29 ^ e29) :=
    (((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e3 |>.mul_left
      (prime_coprime_of_lt (by decide) (by decide) (by decide))).mul_left
      ((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e13)).pow_right e29
  have hcop_37 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29).Coprime (37 ^ e37) :=
    ((((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e3 |>.mul_left
      (prime_coprime_of_lt (by decide) (by decide) (by decide))).mul_left
      ((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e13)).mul_left
      ((prime_coprime_of_lt (by decide) (by decide) (by decide)).pow_left e29)).pow_right e37
  have hcop_B : ∀ {q : ℕ}, q.Prime → 37 < q → (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37).Coprime q := fun {q} hq hgt =>
    (((((prime_coprime_of_lt (by decide) hq (by omega)).pow_left e3).mul_left
      (prime_coprime_of_lt (by decide) hq (by omega))).mul_left
      ((prime_coprime_of_lt (by decide) hq (by omega)).pow_left e13)).mul_left
      ((prime_coprime_of_lt (by decide) hq (by omega)).pow_left e29)).mul_left
      ((prime_coprime_of_lt (by decide) hq (by omega)).pow_left e37)
  have hcop_p1 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37).Coprime (p1 ^ a1) :=
    (hcop_B hp1_p (by clear * - hp1_lo; omega)).pow_right a1
  have hcop_p2 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1).Coprime (p2 ^ a2) :=
    ((hcop_B hp2_p (by clear * - hp2_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1)).pow_right a2
  have hcop_p3 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2).Coprime (p3 ^ a3) :=
    (((hcop_B hp3_p (by clear * - hp3_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2)).pow_right a3
  have hcop_p4 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).Coprime (p4 ^ a4) :=
    ((((hcop_B hp4_p (by clear * - hp4_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
      ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)).pow_right a4
  have hcop_p5 : (3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Coprime (p5 ^ a5) :=
    (((((hcop_B hp5_p (by clear * - hp5_lo; omega)).mul_left ((prime_coprime_of_lt hp1_p hp5_p (by clear * - hp12 hp23 hp34 hp45; omega)).pow_left a1)).mul_left
      ((prime_coprime_of_lt hp2_p hp5_p (by clear * - hp23 hp34 hp45; omega)).pow_left a2)).mul_left
      ((prime_coprime_of_lt hp3_p hp5_p (by clear * - hp34 hp45; omega)).pow_left a3)).mul_left
      ((prime_coprime_of_lt hp4_p hp5_p (by clear * - hp45; omega)).pow_left a4)).pow_right a5
  have hsig7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide
  have hsign : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcop_p5, sum_divisors_mul_coprime hcop_p4, sum_divisors_mul_coprime hcop_p3,
      sum_divisors_mul_coprime hcop_p2, sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_37,
      sum_divisors_mul_coprime hcop_29, sum_divisors_mul_coprime hcop_13, sum_divisors_mul_coprime hcop_7,
      hsig7, sum_divisors_prime_pow (by decide : Nat.Prime 3),
      sum_divisors_prime_pow (by decide : Nat.Prime 13),
      sum_divisors_prime_pow (by decide : Nat.Prime 29),
      sum_divisors_prime_pow (by decide : Nat.Prime 37),
      sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p, sum_divisors_prime_pow hp3_p,
      sum_divisors_prime_pow hp4_p, sum_divisors_prime_pow hp5_p]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := hn_weird.1; rw [Nat.Abundant] at h1
    have hdiv : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    clear * - h1 hdiv; omega
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  -- Unconditional abundancy upper bound: 10 * sigma(n) < 21 * n => 10 * Delta < n
  have hDelta_lt10 : 10 * Delta < n := by
    have r3 := sigmaPE_lt_mul 3 e3 (by decide)
    have r13 := sigmaPE_lt_mul 13 e13 (by decide)
    have r29 := sigmaPE_lt_mul 29 e29 (by decide)
    have r37 := sigmaPE_lt_mul 37 e37 (by decide)
    have rp1 := sigmaPE_le_ratio (p := p1) (a := a1) (q := 83) (by decide) hp1_lo
    have rp2 := sigmaPE_le_ratio (p := p2) (a := a2) (q := 89) (by decide) hp2_lo
    have rp3 := sigmaPE_le_ratio (p := p3) (a := a3) (q := 97) (by decide) hp3_lo
    have rp4 := sigmaPE_le_ratio (p := p4) (a := a4) (q := 101) (by decide) hp4_lo
    have rp5 := sigmaPE_le_ratio (p := p5) (a := a5) (q := 103) (by decide) hp5_lo
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r3 r13) r29) r37) rp1) rp2) rp3) rp4) rp5
    have hL : 2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7 * (∑ d ∈ n.divisors, d) <
        3 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 * 8 * n := by
      have h1 : 2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7 * (∑ d ∈ n.divisors, d) =
          7 * 8 * ((3 - 1) * sigmaPE 3 e3 * ((13 - 1) * sigmaPE 13 e13) * ((29 - 1) * sigmaPE 29 e29) *
            ((37 - 1) * sigmaPE 37 e37) * ((83 - 1) * sigmaPE p1 a1) * ((89 - 1) * sigmaPE p2 a2) *
            ((97 - 1) * sigmaPE p3 a3) * ((101 - 1) * sigmaPE p4 a4) * ((103 - 1) * sigmaPE p5 a5)) := by
        rw [hsign]; ring
      have h2 : 3 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 * 8 * n =
          7 * 8 * (3 * 3 ^ e3 * (13 * 13 ^ e13) * (29 * 29 ^ e29) * (37 * 37 ^ e37) *
            (83 * p1 ^ a1) * (89 * p2 ^ a2) * (97 * p3 ^ a3) * (101 * p4 ^ a4) * (103 * p5 ^ a5)) := by
        dsimp only [n]; ring
      rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left hprod (by decide)
    have hnum : 10 * (3 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 * 8) <
        21 * (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7) := by decide
    have hsig_lt : 10 * ∑ d ∈ n.divisors, d < 21 * n := by
      have hA : (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7) * (10 * ∑ d ∈ n.divisors, d) <
          (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7) * (21 * n) := by
        calc (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7) * (10 * ∑ d ∈ n.divisors, d)
            = 10 * (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7 * (∑ d ∈ n.divisors, d)) := by ring
          _ < 10 * (3 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 * 8 * n) := Nat.mul_lt_mul_of_pos_left hL (by decide)
          _ = (10 * (3 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 * 8)) * n := by ring
          _ < (21 * (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7)) * n := Nat.mul_lt_mul_of_pos_right hnum hn_pos
          _ = (2 * 12 * 28 * 36 * 82 * 88 * 96 * 100 * 102 * 7) * (21 * n) := by ring
      exact Nat.lt_of_mul_lt_mul_left hA
    clear * - hsig_lt hab_n; omega
  -- Symbolic Delta >= 19 closure
  have hDelta_lt19 : Delta < 19 := by
    by_contra hge
    obtain ⟨T, hT_sub, hT_sum⟩ := cover_delta_ge19 he3 he13 he29 he37 hp1_p hp2_p hp3_p hp4_p hp5_p
      hp1_lo hp2_lo hp3_lo hp4_lo hp5_lo hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
      hn_lt hp1_hi hp2_hi hp3_hi hp4_hi hp5_hi (by clear * - hge; omega) hDelta_lt10
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Divisibility of n by 27, 7, 13, 29, 37
  have h27_dvd_n : 27 ∣ n := by
    have h27 : 27 ∣ 3 ^ e3 := ⟨3 ^ (e3 - 3), by rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, Nat.add_sub_cancel' he3]⟩
    rcases h27 with ⟨k, hk⟩
    refine ⟨k * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h7_dvd_n : 7 ∣ n := ⟨3 ^ e3 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have h13_dvd_n : 13 ∣ n := by
    rcases (dvd_pow_self 13 (by clear * - he13; omega) : 13 ∣ 13 ^ e13) with ⟨k, hk⟩
    refine ⟨3 ^ e3 * 7 * k * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h29_dvd_n : 29 ∣ n := by
    rcases (dvd_pow_self 29 (by clear * - he29; omega) : 29 ∣ 29 ^ e29) with ⟨k, hk⟩
    refine ⟨3 ^ e3 * 7 * 13 ^ e13 * k * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h37_dvd_n : 37 ∣ n := by
    rcases (dvd_pow_self 37 (by clear * - he37; omega) : 37 ∣ 37 ^ e37) with ⟨k, hk⟩
    refine ⟨3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  -- Eliminate Delta = 10 via {1, 9} and Delta = 14 via {1, 13}
  have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hn_gt13; omega⟩
  have hDelta_ne10 : Delta ≠ 10 := fun h10 => by
    have h9_mem : 9 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨dvd_trans (by decide : 9 ∣ 27) h27_dvd_n, by clear * - hn_gt13; omega⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 9} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl; exact h1_mem; exact h9_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; exact h10.symm
  have hDelta_ne14 : Delta ≠ 14 := fun h14 => by
    have h13_mem : 13 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h13_dvd_n, hn_gt13⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 13} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl; exact h1_mem; exact h13_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 13)]; exact h14.symm
  -- Congruence Delta % 4 = 2 => Delta in {2, 6, 18}
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_2_6_18 : Delta = 2 ∨ Delta = 6 ∨ Delta = 18 := by
    have hn_odd : Odd n := by
      dsimp only [n]
      exact ((((((((Odd.mul ((by decide : Odd 3).pow) (by decide : Odd 7)).mul
        ((by decide : Odd 13).pow)).mul ((by decide : Odd 29).pow)).mul ((by decide : Odd 37).pow)).mul
        ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
        ((hodd_p hp2_p (by clear * - hp2_lo; omega)).pow)).mul
        ((hodd_p hp3_p (by clear * - hp3_lo; omega)).pow)).mul
        ((hodd_p hp4_p (by clear * - hp4_lo; omega)).pow)).mul
        ((hodd_p hp5_p (by clear * - hp5_lo; omega)).pow)
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsign]
      refine ⟨sigmaPE 3 e3 * 2 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 37 e37 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    rcases hn_odd with ⟨k, hk⟩; rcases h4_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq hDelta_lt19 hDelta_ne10 hDelta_ne14; omega
  -- Size bounds on e3, e13, e29, e37
  have he3_le12 : e3 ≤ 12 := by
    by_contra hgt
    have h3 : 3 ^ 13 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 ^ 13 * 7 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3) h13_lo) h29_lo) h37_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 3 ^ 13 * 7 * 13 * 29 * 37 * 83 * 89 * 97 * 101 * 103 := by decide
    clear * - hle hbig hn_lt; omega
  have he13_le5 : e13 ≤ 5 := by
    by_contra hgt
    have h13 : 13 ^ 6 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 * 13 ^ 6 * 29 * 37 * 83 * 89 * 97 * 101 * 103 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3_lo) h13) h29_lo) h37_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 * 13 ^ 6 * 29 * 37 * 83 * 89 * 97 * 101 * 103 := by decide
    clear * - hle hbig hn_lt; omega
  have he29_le4 : e29 ≤ 4 := by
    by_contra hgt
    have h29 : 29 ^ 5 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 * 13 * 29 ^ 5 * 37 * 83 * 89 * 97 * 101 * 103 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3_lo) h13_lo) h29) h37_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 * 13 * 29 ^ 5 * 37 * 83 * 89 * 97 * 101 * 103 := by decide
    clear * - hle hbig hn_lt; omega
  have he37_le4 : e37 ≤ 4 := by
    by_contra hgt
    have h37 : 37 ^ 5 ≤ 37 ^ e37 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 * 13 * 29 * 37 ^ 5 * 83 * 89 * 97 * 101 * 103 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h3_lo) h13_lo) h29_lo) h37)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 * 13 * 29 * 37 ^ 5 * 83 * 89 * 97 * 101 * 103 := by decide
    clear * - hle hbig hn_lt; omega
  -- Non-divisibility of sigma(n) by 7, 13, 29, 37, 27
  have h7_ndvd_sig : ¬ 7 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h7_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6_18 with hD | hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h13_ndvd_sig : ¬ 13 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h13_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6_18 with hD | hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h29_ndvd_sig : ¬ 29 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h29_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6_18 with hD | hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h37_ndvd_sig : ¬ 37 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h37_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6_18 with hD | hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h27_ndvd_sig : ¬ 27 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h27_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6_18 with hD | hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h3_d2 : Delta = 2 → ¬ 3 ∣ ∑ d ∈ n.divisors, d := fun h2 hs => by
    rcases h27_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks h2; omega
  have h9_d6 : Delta = 6 → ¬ 9 ∣ ∑ d ∈ n.divisors, d := fun h6 hs => by
    rcases h27_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks h6; omega
  have h9_d18 : Delta = 18 → 9 ∣ ∑ d ∈ n.divisors, d := fun h18 => by
    rcases h27_dvd_n with ⟨kn, hkn⟩
    refine ⟨6 * kn + 2, ?_⟩
    clear * - hsig_eq hkn h18; omega
  -- Proper-divisor deficiency helper for B, M1, M2, M3, M4
  have hdef_of_prop : ∀ {m : ℕ}, 0 < m → m ∈ n.properDivisors → ∑ d ∈ m.divisors, d < 2 * m := fun {m} hm hmem => by
    have hd := hdef m hmem; rw [Nat.Deficient] at hd
    have hdiv_eq : ∑ d ∈ m.divisors, d = m + ∑ d ∈ m.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons]
    clear * - hd hdiv_eq; omega
  set B := 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37
  set sB := sigmaPE 3 e3 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 37 e37
  have hB_pos : 0 < B := by clear * - hB_ge; omega
  have hM1_pos : 0 < B * p1 ^ a1 := Nat.mul_pos hB_pos (by clear * - hp1_pow; omega)
  have hM2_pos : 0 < B * p1 ^ a1 * p2 ^ a2 := Nat.mul_pos hM1_pos (by clear * - hp2_pow; omega)
  have hM3_pos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_pos hM2_pos (by clear * - hp3_pow; omega)
  have hM4_pos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_pos hM3_pos (by clear * - hp4_pow; omega)
  have hB_sig : ∑ d ∈ B.divisors, d = sB := by
    dsimp only [B, sB]
    rw [sum_divisors_mul_coprime hcop_37, sum_divisors_mul_coprime hcop_29,
      sum_divisors_mul_coprime hcop_13, sum_divisors_mul_coprime hcop_7, hsig7,
      sum_divisors_prime_pow (by decide : Nat.Prime 3),
      sum_divisors_prime_pow (by decide : Nat.Prime 13),
      sum_divisors_prime_pow (by decide : Nat.Prime 29),
      sum_divisors_prime_pow (by decide : Nat.Prime 37)]
  have hM1_sig : ∑ d ∈ (B * p1 ^ a1).divisors, d = sB * sigmaPE p1 a1 := by
    rw [sum_divisors_mul_coprime hcop_p1, hB_sig, sum_divisors_prime_pow hp1_p]
  have hM2_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop_p2, hM1_sig, sum_divisors_prime_pow hp2_p]
  have hM3_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [sum_divisors_mul_coprime hcop_p3, hM2_sig, sum_divisors_prime_pow hp3_p]
  have hM4_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [sum_divisors_mul_coprime hcop_p4, hM3_sig, sum_divisors_prime_pow hp4_p]
  have hB_def : sB < 2 * B := by
    rw [← hB_sig]
    refine hdef_of_prop hB_pos (Nat.mem_properDivisors.mpr ⟨⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hB_pos (by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) hp3_pow) hp4_pow) hp5_pow
      clear * - this; omega)
  have hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
    rw [← hM1_sig]
    refine hdef_of_prop hM1_pos (Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM1_pos (by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp2_pow hp3_pow) hp4_pow) hp5_pow
      clear * - this; omega)
  have hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
    rw [← hM2_sig]
    refine hdef_of_prop hM2_pos (Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM2_pos (by
      have := Nat.mul_le_mul (Nat.mul_le_mul hp3_pow hp4_pow) hp5_pow; clear * - this; omega)
  have hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    rw [← hM3_sig]
    refine hdef_of_prop hM3_pos (Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM3_pos (by
      have := Nat.mul_le_mul hp4_pow hp5_pow; clear * - this; omega)
  have hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    rw [← hM4_sig]
    refine hdef_of_prop hM4_pos (Nat.mem_properDivisors.mpr ⟨⟨p5 ^ a5, rfl⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5 ^ a5 := rfl
    rw [this]; exact lt_mul_of_one_lt_right hM4_pos (by clear * - hp5_pow; omega)
  -- Apply certified 800-quad base filter => 11 surviving bases!
  have hsB_dvd_sig : sB ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [sB]; ring⟩
  have hbase_11 :
      (e3 = 3 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) ∨ (e3 = 3 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 3) ∨
      (e3 = 3 ∧ e13 = 2 ∧ e29 = 3 ∧ e37 = 1) ∨ (e3 = 3 ∧ e13 = 4 ∧ e29 = 1 ∧ e37 = 1) ∨
      (e3 = 4 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) ∨ (e3 = 4 ∧ e13 = 2 ∧ e29 = 3 ∧ e37 = 1) ∨
      (e3 = 4 ∧ e13 = 4 ∧ e29 = 1 ∧ e37 = 1) ∨ (e3 = 6 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) ∨
      (e3 = 7 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) ∨ (e3 = 9 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) ∨
      (e3 = 10 ∧ e13 = 2 ∧ e29 = 1 ∧ e37 = 1) := by
    have he3_m : e3 ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he3 he3_le12; omega
    have he13_m : e13 ∈ [1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he13 he13_le5; omega
    have he29_m : e29 ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he29 he29_le4; omega
    have he37_m : e37 ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he37 he37_le4; omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checkBaseQuads_ok e3 he3_m) e13 he13_m) e29 he29_m) e37 he37_m
    have hB_lt : B * 83 * 89 * 97 * 101 * 103 < 10 ^ 21 := by
      have hle : B * 83 * 89 * 97 * 101 * 103 ≤ n := by
        dsimp only [B, n]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (le_refl _) hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      exact lt_of_le_of_lt hle hn_lt
    unfold checkBaseQuad at hchk
    dsimp only at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hchk
    rcases hchk with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 |
      hbig | habB | h7d | h13d | h29d | h37d | h27d
    · exact Or.inl ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    · exact Or.inr (Or.inl ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3.1.1.1, h3.1.1.2, h3.1.2, h3.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1.1.1, h5.1.1.2, h5.1.2, h5.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1.1.1, h6.1.1.2, h6.1.2, h6.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7.1.1.1, h7.1.1.2, h7.1.2, h7.2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8.1.1.1, h8.1.1.2, h8.1.2, h8.2⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9.1.1.1, h9.1.1.2, h9.1.2, h9.2⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h10.1.1.1, h10.1.1.2, h10.1.2, h10.2⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h11.1.1.1, h11.1.1.2, h11.1.2, h11.2⟩)))))))))
    · exfalso; exact (Nat.not_le.mpr hB_lt) hbig
    · exfalso; exact (Nat.not_le.mpr hB_def) habB
    · exfalso; exact h7_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h7d) hsB_dvd_sig)
    · exfalso; exact h13_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h13d) hsB_dvd_sig)
    · exfalso; exact h29_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h29d) hsB_dvd_sig)
    · exfalso; exact h37_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h37d) hsB_dvd_sig)
    · exfalso; exact h27_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h27d) hsB_dvd_sig)
  -- Tail exponent-sum helper: p1^a1*...*p5^a5 >= (83*89*97*101*103) * 83^(a1+a2+a3+a4+a5 - 5)
  have htail_lb : 83 * 89 * 97 * 101 * 103 * 83 ^ (a1 + a2 + a3 + a4 + a5 - 5) ≤
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    have hf : ∀ {p a c : ℕ}, 83 ≤ c → c ≤ p → 1 ≤ a → c * 83 ^ (a - 1) ≤ p ^ a := fun {p a c} h83 hcp ha => by
      have hp1 : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      rw [hp1]
      exact Nat.mul_le_mul hcp (Nat.pow_le_pow_left (by clear * - h83 hcp; omega) (a - 1))
    have f1 := hf (by decide) hp1_lo ha1
    have f2 := hf (by decide) hp2_lo ha2
    have f3 := hf (by decide) hp3_lo ha3
    have f4 := hf (by decide) hp4_lo ha4
    have f5 := hf (by decide) hp5_lo ha5
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul f1 f2) f3) f4) f5
    have hexp : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) = a1 + a2 + a3 + a4 + a5 - 5 := by
      clear * - ha1 ha2 ha3 ha4 ha5; omega
    have hL : 83 * 89 * 97 * 101 * 103 * 83 ^ (a1 + a2 + a3 + a4 + a5 - 5) =
        83 * 83 ^ (a1 - 1) * (89 * 83 ^ (a2 - 1)) * (97 * 83 ^ (a3 - 1)) *
        (101 * 83 ^ (a4 - 1)) * (103 * 83 ^ (a5 - 1)) := by
      rw [← hexp, pow_add, pow_add, pow_add, pow_add]; ring
    rw [hL]; exact hmul
  have hexp_le6_of : 34272693 ≤ B → a1 + a2 + a3 + a4 + a5 ≤ 6 := fun hB => by
    by_contra hgt
    have hp2 : 83 ^ 2 ≤ 83 ^ (a1 + a2 + a3 + a4 + a5 - 5) := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 34272693 * (83 * 89 * 97 * 101 * 103 * 83 ^ 2) ≤ n := by
      have h1 := Nat.mul_le_mul hB (le_trans (Nat.mul_le_mul_left _ hp2) htail_lb)
      have heq : B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [B, n]; ring
      rwa [heq] at h1
    have hbig : 10 ^ 21 ≤ 34272693 * (83 * 89 * 97 * 101 * 103 * 83 ^ 2) := by decide
    clear * - hle hbig hn_lt; omega
  have hexp_le5_of : 2776088133 ≤ B → a1 + a2 + a3 + a4 + a5 ≤ 5 := fun hB => by
    by_contra hgt
    have hp1 : 83 ^ 1 ≤ 83 ^ (a1 + a2 + a3 + a4 + a5 - 5) := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 2776088133 * (83 * 89 * 97 * 101 * 103 * 83 ^ 1) ≤ n := by
      have h1 := Nat.mul_le_mul hB (le_trans (Nat.mul_le_mul_left _ hp1) htail_lb)
      have heq : B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [B, n]; ring
      rwa [heq] at h1
    have hbig : 10 ^ 21 ≤ 2776088133 * (83 * 89 * 97 * 101 * 103 * 83 ^ 1) := by decide
    clear * - hle hbig hn_lt; omega
  -- Dispatch helpers for v3 = 2 and v3 = 1 bases
  have hdisp_v2 : ∀ (allowSq0 : Bool), checkV2 B sB allowSq0 = true → 9 ∣ sB →
      a1 + a2 + a3 + a4 + a5 ≤ (if allowSq0 then 6 else 5) → False := fun allowSq0 hchk h9sB hsum => by
    have hD18 : Delta = 18 := by
      rcases hDelta_2_6_18 with h2 | h6 | h18
      · exfalso; exact h3_d2 h2 (dvd_trans (dvd_trans (by decide : 3 ∣ 9) h9sB) hsB_dvd_sig)
      · exfalso; exact h9_d6 h6 (dvd_trans h9sB hsB_dvd_sig)
      · exact h18
    have hnd3_t : ¬ 3 ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := fun h3 => by
      have h27 : 27 ∣ sB * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :=
        Nat.mul_dvd_mul h9sB h3
      have heq : sB * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) = ∑ d ∈ n.divisors, d := by
        rw [hsign]; dsimp only [sB]; ring
      rw [heq] at h27; exact h27_ndvd_sig h27
    exact case_V2_false hchk hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45
      ha1 ha2 ha3 ha4 ha5 hsum hn_lt hM1_def hM2_def hM3_def hM4_def
      (by rw [← hsign, ← hD18]; exact hsig_eq) hnd3_t
      (by rwa [← hsign]) (by rwa [← hsign]) (by rwa [← hsign]) (by rwa [← hsign])
  have hdisp_v1 : checkV1 B sB = true → 3 ∣ sB → ¬ 9 ∣ sB → 2776088133 ≤ B → False := fun hchk h3sB hn9sB hBge => by
    have hD618 : Delta = 6 ∨ Delta = 18 := by
      rcases hDelta_2_6_18 with h2 | h6 | h18
      · exfalso; exact h3_d2 h2 (dvd_trans h3sB hsB_dvd_sig)
      · exact Or.inl h6
      · exact Or.inr h18
    have hsum5 := hexp_le5_of hBge
    have ha1e : a1 = 1 := by clear * - ha1 ha2 ha3 ha4 ha5 hsum5; omega
    have ha2e : a2 = 1 := by clear * - ha1 ha2 ha3 ha4 ha5 hsum5; omega
    have ha3e : a3 = 1 := by clear * - ha1 ha2 ha3 ha4 ha5 hsum5; omega
    have ha4e : a4 = 1 := by clear * - ha1 ha2 ha3 ha4 ha5 hsum5; omega
    have ha5e : a5 = 1 := by clear * - ha1 ha2 ha3 ha4 ha5 hsum5; omega
    have hs1 : sigmaPE p1 a1 = p1 + 1 := by rw [ha1e]; simp [sigmaPE, add_comm]
    have hs2 : sigmaPE p2 a2 = p2 + 1 := by rw [ha2e]; simp [sigmaPE, add_comm]
    have hs3 : sigmaPE p3 a3 = p3 + 1 := by rw [ha3e]; simp [sigmaPE, add_comm]
    have hs4 : sigmaPE p4 a4 = p4 + 1 := by rw [ha4e]; simp [sigmaPE, add_comm]
    have hs5 : sigmaPE p5 a5 = p5 + 1 := by rw [ha5e]; simp [sigmaPE, add_comm]
    have hp1e : p1 ^ a1 = p1 := by rw [ha1e, pow_one]
    have hp2e : p2 ^ a2 = p2 := by rw [ha2e, pow_one]
    have hp3e : p3 ^ a3 = p3 := by rw [ha3e, pow_one]
    have hp4e : p4 ^ a4 = p4 := by rw [ha4e, pow_one]
    have hp5e : p5 ^ a5 = p5 := by rw [ha5e, pow_one]
    have hsign' : ∑ d ∈ n.divisors, d = sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
      rw [hsign, hs1, hs2, hs3, hs4, hs5]
    have hn' : n = B * p1 * p2 * p3 * p4 * p5 := by
      dsimp only [n, B]; rw [hp1e, hp2e, hp3e, hp4e, hp5e]
    exact case_V1_false hchk h3sB hn9sB hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45 hD618
      (by rwa [← hn'])
      (by rw [hs1, hp1e] at hM1_def; exact hM1_def)
      (by rw [hs1, hs2, hp1e, hp2e] at hM2_def; exact hM2_def)
      (by rw [hs1, hs2, hs3, hp1e, hp2e, hp3e] at hM3_def; exact hM3_def)
      (by rw [hs1, hs2, hs3, hs4, hp1e, hp2e, hp3e, hp4e] at hM4_def; exact hM4_def)
      (by rw [← hsign', ← hn']; exact hsig_eq)
      (by rwa [← hsign']) (by rwa [← hsign']) (by rwa [← hsign']) (by rwa [← hsign']) (by rwa [← hsign'])
      (fun h => by rw [← hsign']; exact h9_d6 h) (fun h => by rw [← hsign']; exact h9_d18 h)
  -- Dispatch all 11 surviving bases!
  rcases hbase_11 with ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ |
      ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ |
      ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩ | ⟨h3, h13, h29, h37⟩
  · have hBe : B = 34272693 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 66758400 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 true (by rw [hBe, hsBe]; exact checkV2_3211) (by rw [hsBe]; decide) (hexp_le6_of (by rw [hBe]))
  · have hBe : B = 46919316717 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 91459008000 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_3213) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]; decide))
  · have hBe : B = 28823334813 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 56210572800 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_3231) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]; decide))
  · have hBe : B = 5792085117 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 11287276800 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v1 (by rw [hBe, hsBe]; exact checkV1_3411) (by rw [hsBe]; decide) (by rw [hsBe]; decide) (by rw [hBe]; decide)
  · have hBe : B = 102818079 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 201944160 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 true (by rw [hBe, hsBe]; exact checkV2_4211) (by rw [hsBe]; decide) (hexp_le6_of (by rw [hBe]; decide))
  · have hBe : B = 86470004439 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 170036982720 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_4231) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]; decide))
  · have hBe : B = 17376255351 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 34144012320 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v1 (by rw [hBe, hsBe]; exact checkV1_4411) (by rw [hsBe]; decide) (by rw [hsBe]; decide) (by rw [hBe]; decide)
  · have hBe : B = 925362711 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 1824173280 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 true (by rw [hBe, hsBe]; exact checkV2_6211) (by rw [hsBe]; decide) (hexp_le6_of (by rw [hBe]; decide))
  · have hBe : B = 2776088133 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 5474188800 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_7211) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]))
  · have hBe : B = 24984793197 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 49274375040 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_9211) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]; decide))
  · have hBe : B = 74954379591 := by dsimp only [B]; rw [h3, h13, h29, h37]; decide
    have hsBe : sB = 147824794080 := by dsimp only [sB]; rw [h3, h13, h29, h37]; decide
    exact hdisp_v2 false (by rw [hBe, hsBe]; exact checkV2_10211) (by rw [hsBe]; decide) (hexp_le5_of (by rw [hBe]; decide))

end Erdos470Cutoff81H2Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q13, e13⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q29, e29⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q37, e37⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, he3, _⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq7, _, he7_eq⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq13, he13, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq29, he29, _⟩, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq37, he37, _⟩, _⟩
    dsimp only at hq3 he3 hq7 he7_eq hq13 he13 hq29 he29 hq37 he37
    have he7 : e7 = 1 := (he7_eq rfl).symm
    subst hq3; subst hq7; subst he7; subst hq13; subst hq29; subst hq37
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩; · simp at hys_len
    rcases ys5 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge81, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4,
        hp45, _, hp5_p, _, ha5, _⟩
      have hprod :
          n = 3 ^ e3 * 7 * 13 ^ e13 * 29 ^ e29 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird hdef
      exact Erdos470Cutoff81H2Proof.box_false e3 e13 e29 e37 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
        he3 he13 he29 he37 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge81 hp1_odd hp12 hp23 hp34 hp45
        ha1 ha2 ha3 ha4 ha5 hn_lt hn_weird hdef
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
