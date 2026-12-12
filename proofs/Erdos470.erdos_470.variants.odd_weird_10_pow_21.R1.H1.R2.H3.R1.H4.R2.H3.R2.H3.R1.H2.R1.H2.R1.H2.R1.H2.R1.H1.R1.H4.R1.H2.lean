import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2`

Closes `[(3, 1, true), (5, 2, false), (11, 1, false), (17, 1, false)]` with cutoff `85`,
`5` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `514b5c72bd70b9001d74ed2a3f699bbe27aa341b`
  (blob `7b6eecd9786b7316d5b1b154a5b4a8299caec972`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), symbolic prime-power
  self-lifting (`cover_pow_self`), modular residue lifting (`cover_pow_res`), and self-certifying
  pure-`Nat` `decide +kernel` low-excess certificate framework, formalized by Math Neon 3 for `@bdolan02`.

## Proof Structure
1. Composites `85 = 5 * 17`, `87 = 3 * 29` and odd prime `p₁` force `89 ≤ p₁..97 ≤ p₅`.
   Unconditional abundancy gives `p₁ < 190` and `10 * σ(n) < 21 * n` (`10 * Δ < n`);
   size `n < 10 ^ 21` gives `p₂ < 5322`, `p₃ < 20650`, `p₄ < 307675`, `p₅ < 996458411`.
2. Certified 23-divisor seed `listM0` for `3 * 25 * 11 * 17 = 14025` (`S = 12759`, `[14, 12745]`)
   lifted symbolically via `cover_pow_self` (`L = 14`) across `p₁ ^ a₁ .. p₅ ^ a₅` gives `D_tail`
   covering `[14, S_tail - 14]` (`S_tail ≥ 4.86 × 10 ^ 13`). Then modular residue lifting
   (`cover_pow_res`) across `5 ^ (e5 - 2)` (`R_5 = {1, 3, 11}`), `11 ^ (e11 - 1)`
   (`R_11 = {1, 3, 5, 15, 17}`), and `17 ^ (e17 - 1)` (`R_17 = {1, 3, 5, 11, 15}`) produces `D_final`
   covering `[L_final, S_final - L_final]` with `L_final ≤ 26 * Q < 2.68 × 10 ^ 8 ≪ S_tail - 14`.
   Together `D_tail` and `D_final` close all `Δ ≥ 14` symbolically.
3. For `Δ < 14`: `4 ∣ σ(3) ∣ σ(n)` + `Odd n` forces `Δ % 4 = 2`, and `{1, 5}` closes `Δ = 6`,
   leaving `Δ ∈ {2, 10}`. Size `n < 10 ^ 21` forces `e5 ≤ 12`, `e11 ≤ 7`, `e17 ≤ 6`, and
   `3, 11, 17, 25 ∤ σ(n)`. A certified 462-triple filter reduces to 7 surviving bases
   `(2,2,2), (2,2,4), (2,4,2), (2,4,4), (2,6,2), (6,2,2), (8,2,2)`, all with `B ≥ 2,622,675`,
   forcing `a₁..a₅ ≤ 3` (`B * 89 ^ 8 ≥ 10 ^ 21`).
4. Self-certifying `decide +kernel` checks over certified prime lists (`p1500` via 12 `smallDivs`)
   close all 7 bases (`1,988` leaves + `1,284` `a₅ ∈ {2, 3}` checks, `0` hits).
-/

namespace Erdos470Cutoff85H2Proof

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

/- Certified seed `listM0` for `3 * 25 * 11 * 17 = 14025` -/

private def listM0 : List ℕ :=
  [4675, 2805, 1275, 935, 825, 561, 425, 275, 255, 187, 165, 85, 75, 55, 51, 33, 25, 17, 15, 11, 5, 3, 1]

private lemma listM0_nodup : listM0.Nodup := by decide
private lemma listM0_sub : ∀ d ∈ listM0, d ∣ 14025 ∧ d < 14025 := by decide
private lemma listM0_sum : listM0.sum = 12759 := by decide
private lemma listM0_iv : (14, 12745) ∈ subsetSumIvs listM0 := by decide +kernel

/- ### Part 3: Symbolic self-lifting (`L = 14`) and modular residue lifting (`R_5`, `R_11`, `R_17`) -/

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
    (hq : 2 ≤ q) (hm : 14025 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 14 + q * 14 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 14 ≤ t → t ≤ (∑ d ∈ D, d) - 14 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 14 ≤ t → t ≤ (∑ d ∈ D', d) - 14 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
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
    have hDr_2L : 2 * 14 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 14) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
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

/- Residue witness lemmas for `R_5 = {1, 3, 11}`, `R_11 = {1, 3, 5, 15, 17}`, `R_17 = {1, 3, 5, 11, 15}` -/

private def setR5 : Finset ℕ := {1, 3, 11}
private def setR11 : Finset ℕ := {1, 3, 5, 15, 17}
private def setR17 : Finset ℕ := {1, 3, 5, 11, 15}

private lemma setR5_res : ∀ rem < 5, ∃ T ⊆ setR5, (∑ d ∈ T, d) % 5 = rem := by decide
private lemma setR11_res : ∀ rem < 11, ∃ T ⊆ setR11, (∑ d ∈ T, d) % 11 = rem := by decide
private lemma setR17_res : ∀ rem < 17, ∃ T ⊆ setR17, (∑ d ∈ T, d) % 17 = rem := by decide

private lemma setR5_sum : ∑ d ∈ setR5, d = 15 := by decide
private lemma setR11_sum : ∑ d ∈ setR11, d = 41 := by decide
private lemma setR17_sum : ∑ d ∈ setR17, d = 35 := by decide

private lemma setR5_sub : ∀ d ∈ setR5, d ∣ 14025 ∧ d < 14025 ∧ ¬ 5 ∣ d := by decide
private lemma setR11_sub : ∀ d ∈ setR11, d ∣ 14025 ∧ d < 14025 ∧ ¬ 11 ∣ d := by decide
private lemma setR17_sub : ∀ d ∈ setR17, d ∣ 14025 ∧ d < 14025 ∧ ¬ 17 ∣ d := by decide

private lemma cover_full_ge_14
    {e5 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 89 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_hi : p1 < 190) (hp2_hi : p2 < 5322) (hp3_hi : p3 < 20650) (hp4_hi : p4 < 307675) (hp5_hi : p5 < 996458411)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    {Delta : ℕ} (hDelta_ge : 14 ≤ Delta)
    (hDelta_lt : 10 * Delta < 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :
    ∃ T ⊆ (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      ∑ d ∈ T, d = Delta := by
  -- Step 1: lift p1..p5 from M0 = 14025 via cover_pow_self (L = 14)
  have hD0_sub : ∀ d ∈ listM0.toFinset, d ∣ 14025 ∧ d < 14025 := fun d hd =>
    listM0_sub d (List.mem_toFinset.mp hd)
  have hD0_sum : ∑ d ∈ listM0.toFinset, d = 12759 := by
    simp only [List.sum_toFinset _ listM0_nodup, List.map_id', listM0_sum]
  have hD0_rat : 14025 ≤ 2 * ∑ d ∈ listM0.toFinset, d := by rw [hD0_sum]; decide
  have hD0_cov : ∀ t, 14 ≤ t → t ≤ (∑ d ∈ listM0.toFinset, d) - 14 →
      ∃ T ⊆ listM0.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hD0_sum] at ht2
    exact subsetSumIvs_sound listM0 listM0_nodup t ⟨(14, 12745), listM0_iv, ht1, ht2⟩
  have hcop_M0 : ∀ {q : ℕ}, q.Prime → 17 < q → q.Coprime 14025 := fun {q} hqp hq17 => by
    have hc3 : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm
    have hc25 : q.Coprime 25 := by
      have : q.Coprime 5 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm
      simpa only [show (5 : ℕ) ^ 2 = 25 by decide] using this.pow_right 2
    have hc11 : q.Coprime 11 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).symm
    have hc17 : q.Coprime 17 := (prime_coprime_of_lt (by decide) hqp hq17).symm
    have h14025 : (14025 : ℕ) = 3 * 25 * 11 * 17 := by decide
    rw [h14025]; exact ((hc3.mul_right hc25).mul_right hc11).mul_right hc17
  have hp1_pow : 89 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 91 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 93 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 95 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 97 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (le_refl 14025)
      (hcop_M0 hp1_p (by clear * - hp1_lo; omega))
      (by rw [hD0_sum]; clear * - hp1_hi; omega) hD0_sub hD0_rat hD0_cov
  have hA1_ge : 1248225 ≤ 14025 * p1 ^ a1 := by
    calc 1248225 = 14025 * 89 := by decide
      _ ≤ 14025 * p1 ^ a1 := Nat.mul_le_mul_left _ hp1_pow
  have hcop_A1 : ∀ {q : ℕ}, q.Prime → p1 < q → q.Coprime (14025 * p1 ^ a1) := fun {q} hqp hqp1 =>
    (hcop_M0 hqp (by clear * - hp1_lo hqp1; omega)).mul_right ((prime_coprime_of_lt hp1_p hqp hqp1).symm.pow_right a1)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hA1_ge; omega)
      (hcop_A1 hp2_p (by clear * - hp12; omega))
      (by clear * - hA1_ge hD1_rat hp2_hi; omega) hD1_sub hD1_rat hD1_cov
  have hA2_ge : 113588475 ≤ 14025 * p1 ^ a1 * p2 ^ a2 := by
    calc 113588475 = 1248225 * 91 := by decide
      _ ≤ 14025 * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge hp2_pow
  have hcop_A2 : ∀ {q : ℕ}, q.Prime → p2 < q → q.Coprime (14025 * p1 ^ a1 * p2 ^ a2) := fun {q} hqp hqp2 =>
    (hcop_A1 hqp (by clear * - hp12 hqp2; omega)).mul_right ((prime_coprime_of_lt hp2_p hqp hqp2).symm.pow_right a2)
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hA2_ge; omega)
      (hcop_A2 hp3_p (by clear * - hp23; omega))
      (by clear * - hA2_ge hD2_rat hp3_hi; omega) hD2_sub hD2_rat hD2_cov
  have hA3_ge : 10563728175 ≤ 14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 10563728175 = 113588475 * 93 := by decide
      _ ≤ 14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge hp3_pow
  have hcop_A3 : ∀ {q : ℕ}, q.Prime → p3 < q → q.Coprime (14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := fun {q} hqp hqp3 =>
    (hcop_A2 hqp (by clear * - hp23 hqp3; omega)).mul_right ((prime_coprime_of_lt hp3_p hqp hqp3).symm.pow_right a3)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hA3_ge; omega)
      (hcop_A3 hp4_p (by clear * - hp34; omega))
      (by clear * - hA3_ge hD3_rat hp4_hi; omega) hD3_sub hD3_rat hD3_cov
  have hA4_ge : 1003554176625 ≤ 14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    calc 1003554176625 = 10563728175 * 95 := by decide
      _ ≤ 14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul hA3_ge hp4_pow
  have hcop_A4 : ∀ {q : ℕ}, q.Prime → p4 < q → q.Coprime (14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := fun {q} hqp hqp4 =>
    (hcop_A3 hqp (by clear * - hp34 hqp4; omega)).mul_right ((prime_coprime_of_lt hp4_p hqp hqp4).symm.pow_right a4)
  obtain ⟨Dtail, hDt_sub, hDt_rat, hDt_cov⟩ :=
    cover_pow_self a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - hA4_ge; omega)
      (hcop_A4 hp5_p (by clear * - hp45; omega))
      (by clear * - hA4_ge hD4_rat hp5_hi; omega) hD4_sub hD4_rat hD4_cov
  set Mtail := 14025 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hMt_ge : 97344755132625 ≤ Mtail := by
    calc 97344755132625 = 1003554176625 * 97 := by decide
      _ ≤ Mtail := Nat.mul_le_mul hA4_ge hp5_pow
  set Q := 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1)
  set n := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_eq_MtQ : Mtail * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1) = n := by
    have h5 : 25 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' he5]
    have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by rw [← pow_succ', Nat.sub_add_cancel he11]
    have h17 : 17 * 17 ^ (e17 - 1) = 17 ^ e17 := by rw [← pow_succ', Nat.sub_add_cancel he17]
    dsimp only [Mtail, n]
    rw [show (14025 : ℕ) = 3 * 25 * 11 * 17 by decide]
    calc 3 * 25 * 11 * 17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 *
            5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 17 ^ (e17 - 1)
        = 3 * (25 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e11 - 1)) * (17 * 17 ^ (e17 - 1)) *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring
      _ = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
          rw [h5, h11, h17]
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
  have hMt_dvd_n : Mtail ∣ n := ⟨Q, by rw [← hn_eq_MtQ]; dsimp only [Q]; ring⟩
  have hMt_le_n : Mtail ≤ n := by
    have : n = Mtail * Q := by rw [← hn_eq_MtQ]; dsimp only [Q]; ring
    rw [this]; exact Nat.le_mul_of_pos_right Mtail hQ_pos
  -- Case 1: Delta <= (∑ d ∈ Dtail, d) - 14 => closed directly by Dtail!
  by_cases hlow : Delta ≤ (∑ d ∈ Dtail, d) - 14
  · obtain ⟨T, hT_sub, hT_sum⟩ := hDt_cov Delta hDelta_ge hlow
    refine ⟨T, fun d hd => ?_, hT_sum⟩
    have h := hDt_sub d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h.1 hMt_dvd_n, lt_of_lt_of_le h.2 hMt_le_n⟩
  -- Case 2: lift Q = 5^(e5-2) * 11^(e11-1) * 17^(e17-1) via cover_pow_res!
  have h14025_dvd_Mt : 14025 ∣ Mtail := ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [Mtail]; ring⟩
  have hR5_Mt : ∀ d ∈ setR5, d ∣ Mtail ∧ d < Mtail ∧ ¬ 5 ∣ d := fun d hd => by
    have h := setR5_sub d hd
    exact ⟨dvd_trans h.1 h14025_dvd_Mt, lt_of_lt_of_le h.2.1 (by clear * - hMt_ge; omega), h.2.2⟩
  obtain ⟨E1, L1, hL1_le, hE1_sub, hE1_rat, hE1_cov⟩ :=
    cover_pow_res (q := 5) (c := 4) (e5 - 2) (by decide) hDt_sub hDt_rat hDt_cov
      hR5_Mt (by rw [setR5_sum]; decide) setR5_res
  set M_e1 := Mtail * 5 ^ (e5 - 2)
  have hMe1_ge : 97344755132625 ≤ M_e1 :=
    le_trans hMt_ge (Nat.le_mul_of_pos_right Mtail (Nat.pow_pos (by decide)))
  have h14025_dvd_Me1 : 14025 ∣ M_e1 := dvd_mul_of_dvd_left h14025_dvd_Mt _
  have hR11_Me1 : ∀ d ∈ setR11, d ∣ M_e1 ∧ d < M_e1 ∧ ¬ 11 ∣ d := fun d hd => by
    have h := setR11_sub d hd
    exact ⟨dvd_trans h.1 h14025_dvd_Me1, lt_of_lt_of_le h.2.1 (by clear * - hMe1_ge; omega), h.2.2⟩
  obtain ⟨E2, L2, hL2_le, hE2_sub, hE2_rat, hE2_cov⟩ :=
    cover_pow_res (q := 11) (c := 5) (e11 - 1) (by decide) hE1_sub hE1_rat hE1_cov
      hR11_Me1 (by rw [setR11_sum]; decide) setR11_res
  set M_e2 := M_e1 * 11 ^ (e11 - 1)
  have hMe2_ge : 97344755132625 ≤ M_e2 :=
    le_trans hMe1_ge (Nat.le_mul_of_pos_right M_e1 (Nat.pow_pos (by decide)))
  have h14025_dvd_Me2 : 14025 ∣ M_e2 := dvd_mul_of_dvd_left h14025_dvd_Me1 _
  have hR17_Me2 : ∀ d ∈ setR17, d ∣ M_e2 ∧ d < M_e2 ∧ ¬ 17 ∣ d := fun d hd => by
    have h := setR17_sub d hd
    exact ⟨dvd_trans h.1 h14025_dvd_Me2, lt_of_lt_of_le h.2.1 (by clear * - hMe2_ge; omega), h.2.2⟩
  obtain ⟨E3, L3, hL3_le, hE3_sub, hE3_rat, hE3_cov⟩ :=
    cover_pow_res (q := 17) (c := 3) (e17 - 1) (by decide) hE2_sub hE2_rat hE2_cov
      hR17_Me2 (by rw [setR17_sum]; decide) setR17_res
  -- Bound L3 <= 26 * Q < 26 * 10272768 < 48672377566313 - 14 <= (∑ d ∈ Dtail, d) - 14 < Delta!
  have hL3_le_26Q : L3 ≤ 26 * Q := by
    have hp5 : 1 ≤ 5 ^ (e5 - 2) := Nat.pow_pos (by decide)
    have hp11 : 1 ≤ 11 ^ (e11 - 1) := Nat.pow_pos (by decide)
    have h1 : L1 ≤ 18 * 5 ^ (e5 - 2) := by clear * - hL1_le; omega
    have h2 : L2 ≤ 23 * (5 ^ (e5 - 2) * 11 ^ (e11 - 1)) := by
      have ha : L1 + 5 ≤ 23 * 5 ^ (e5 - 2) := by clear * - h1 hp5; omega
      have hb : 11 ^ (e11 - 1) * (L1 + 5) ≤ 11 ^ (e11 - 1) * (23 * 5 ^ (e5 - 2)) :=
        Nat.mul_le_mul_left _ ha
      have hc : 11 ^ (e11 - 1) * (23 * 5 ^ (e5 - 2)) = 23 * (5 ^ (e5 - 2) * 11 ^ (e11 - 1)) := by ring
      clear * - hL2_le hb hc; omega
    have h3 : L2 + 3 ≤ 26 * (5 ^ (e5 - 2) * 11 ^ (e11 - 1)) := by
      have h12 : 1 ≤ 5 ^ (e5 - 2) * 11 ^ (e11 - 1) := Nat.mul_pos hp5 hp11
      clear * - h2 h12; omega
    have h4 : 17 ^ (e17 - 1) * (L2 + 3) ≤ 17 ^ (e17 - 1) * (26 * (5 ^ (e5 - 2) * 11 ^ (e11 - 1))) :=
      Nat.mul_le_mul_left _ h3
    have h5 : 17 ^ (e17 - 1) * (26 * (5 ^ (e5 - 2) * 11 ^ (e11 - 1))) = 26 * Q := by dsimp only [Q]; ring
    clear * - hL3_le h4 h5; omega
  have hQ_lt : Q < 10272768 := by
    by_contra hge
    have h1 : 97344755132625 * 10272768 ≤ n := by
      have : n = Mtail * Q := by rw [← hn_eq_MtQ]; dsimp only [Q]; ring
      rw [this]; exact Nat.mul_le_mul hMt_ge (by clear * - hge; omega)
    have h2 : 10 ^ 21 ≤ 97344755132625 * 10272768 := by decide
    clear * - h1 h2 hn_lt; omega
  have hDelta_ge_L3 : L3 ≤ Delta := by
    clear * - hlow hDt_rat hMt_ge hL3_le_26Q hQ_lt; omega
  have hE3_rat' : n ≤ 2 * ∑ d ∈ E3, d := by
    have : M_e2 * 17 ^ (e17 - 1) = n := hn_eq_MtQ
    rwa [this] at hE3_rat
  have hDelta_hi_E3 : Delta ≤ (∑ d ∈ E3, d) - L3 := by
    have hL3_small : 5 * (26 * Q) < 97344755132625 := by clear * - hQ_lt; omega
    clear * - hDelta_lt hE3_rat' hL3_le_26Q hL3_small hMt_ge hMt_le_n; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hE3_cov Delta hDelta_ge_L3 hDelta_hi_E3
  refine ⟨T, fun d hd => ?_, hT_sum⟩
  have h := hE3_sub d (hT_sub hd)
  rw [hn_eq_MtQ] at h
  exact Nat.mem_properDivisors.mpr h

/- ### Part 4: Certified 462-triple base filter, prime lists, and self-certifying `checkBase` -/

private def checkBaseTriple (e5 e11 e17 : ℕ) : Bool :=
  (e5 == 2 && e11 == 2 && e17 == 2) ||
  (e5 == 2 && e11 == 2 && e17 == 4) ||
  (e5 == 2 && e11 == 4 && e17 == 2) ||
  (e5 == 2 && e11 == 4 && e17 == 4) ||
  (e5 == 2 && e11 == 6 && e17 == 2) ||
  (e5 == 6 && e11 == 2 && e17 == 2) ||
  (e5 == 8 && e11 == 2 && e17 == 2) ||
  let B := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17
  let sB := 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17
  10 ^ 21 ≤ B * 89 * 91 * 93 * 95 * 97 ||
  sB % 3 == 0 || sB % 11 == 0 || sB % 17 == 0 || sB % 25 == 0

private lemma checkBaseTriples_ok :
    ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].all fun e5 =>
      [1, 2, 3, 4, 5, 6, 7].all fun e11 =>
        [1, 2, 3, 4, 5, 6].all fun e17 => checkBaseTriple e5 e11 e17) = true := by decide +kernel

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def primes1500 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
   541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647,
   653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
   787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
   919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033,
   1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151,
   1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277,
   1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399,
   1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493,
   1499]

private def primes200 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199]
private def primes300 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293]
private def primes500 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
private def primes700 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
   293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
   541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647,
   653, 659, 661, 673, 677, 683, 691]

private def checkPrimesRange : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 =>
    (primes1500.any (· == k) || smallDivs.any (fun d => d < k && k % d == 0)) &&
      checkPrimesRange (k + 1) n

private lemma checkPrimesRange_ok : checkPrimesRange 89 1411 = true := by decide +kernel
private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide
private lemma primes200_of : ∀ p ∈ primes1500, p < 200 → p ∈ primes200 := by decide +kernel
private lemma primes300_of : ∀ p ∈ primes1500, p < 300 → p ∈ primes300 := by decide +kernel
private lemma primes500_of : ∀ p ∈ primes1500, p < 500 → p ∈ primes500 := by decide +kernel
private lemma primes700_of : ∀ p ∈ primes1500, p < 700 → p ∈ primes700 := by decide +kernel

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

private lemma prime_mem_primes1500 {p : ℕ} (hp : p.Prime) (hlo : 89 ≤ p) (hhi : p < 1500) :
    p ∈ primes1500 := by
  have h := checkPrimesRange_sound 89 1411 p checkPrimesRange_ok hlo (by clear * - hhi; omega)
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

private def modOk (s : ℕ) (used5 : Bool) : Bool :=
  s % 3 != 0 && s % 11 != 0 && s % 17 != 0 && s % 25 != 0 && (if used5 then s % 5 != 0 else true)

private def checkLeaf (M4 sM4 p4 : ℕ) (used5 : Bool) : Bool :=
  if 2 * M4 ≤ sM4 then true
  else
    let D := 2 * M4 - sM4
    let ok2 :=
      if used5 || sM4 ≤ 2 || (sM4 - 2) % D != 0 then true
      else
        let p5 := (sM4 - 2) / D
        !(p4 < p5 && M4 * p5 < 10 ^ 21 && modOk (p5 + 1) true)
    let ok10 :=
      if sM4 ≤ 10 || (sM4 - 10) % D != 0 then true
      else
        let p5 := (sM4 - 10) / D
        let s5 := p5 + 1
        let ok5 := if used5 then s5 % 5 != 0 else (s5 % 5 == 0 && s5 % 25 != 0)
        !(p4 < p5 && M4 * p5 < 10 ^ 21 && s5 % 3 != 0 && s5 % 11 != 0 && s5 % 17 != 0 && ok5)
    let okSq :=
      if 10 ^ 21 ≤ M4 * (p4 + 2) ^ 2 || sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
      else
        (10 ^ 21 ≤ M4 * 1500 ^ 2 || sM4 * 1500 ≤ 2 * M4 * 1499) &&
        primes1500.all fun p5 =>
          if p5 ≤ p4 || 10 ^ 21 ≤ M4 * p5 ^ 2 || sM4 * p5 ≤ 2 * M4 * (p5 - 1) then true
          else
            [2, 3].all fun a5 =>
              let pa5 := p5 ^ a5
              if 10 ^ 21 ≤ M4 * pa5 then true
              else
                let s5 := sigmaPE p5 a5
                sM4 * s5 != 2 * M4 * pa5 + 2 && sM4 * s5 != 2 * M4 * pa5 + 10
    ok2 && ok10 && okSq

private def checkBase (B sB : ℕ) : Bool :=
  let u0 := (sB % 5 == 0)
  (10 ^ 21 ≤ B * 200 ^ 5 || sB * 200 ^ 5 ≤ 2 * B * 199 ^ 5) &&
  primes200.all fun p1 =>
    if 10 ^ 21 ≤ B * p1 ^ 5 || sB * p1 ^ 5 ≤ 2 * B * (p1 - 1) ^ 5 then true
    else
      [1, 2, 3].all fun a1 =>
        let pa1 := p1 ^ a1
        let s1 := sigmaPE p1 a1
        if 10 ^ 21 ≤ B * pa1 * (p1 + 2) ^ 4 || !modOk s1 u0 then true
        else
          let M1 := B * pa1; let sM1 := sB * s1; let u1 := u0 || (s1 % 5 == 0)
          if sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4 || 2 * M1 ≤ sM1 then true
          else
            (10 ^ 21 ≤ M1 * 300 ^ 4 || sM1 * 300 ^ 4 ≤ 2 * M1 * 299 ^ 4) &&
            primes300.all fun p2 =>
              if p2 ≤ p1 || 10 ^ 21 ≤ M1 * p2 ^ 4 || sM1 * p2 ^ 4 ≤ 2 * M1 * (p2 - 1) ^ 4 then true
              else
                [1, 2, 3].all fun a2 =>
                  let pa2 := p2 ^ a2
                  let s2 := sigmaPE p2 a2
                  if 10 ^ 21 ≤ M1 * pa2 * (p2 + 2) ^ 3 || !modOk s2 u1 then true
                  else
                    let M2 := M1 * pa2; let sM2 := sM1 * s2; let u2 := u1 || (s2 % 5 == 0)
                    if sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3 || 2 * M2 ≤ sM2 then true
                    else
                      (10 ^ 21 ≤ M2 * 500 ^ 3 || sM2 * 500 ^ 3 ≤ 2 * M2 * 499 ^ 3) &&
                      primes500.all fun p3 =>
                        if p3 ≤ p2 || 10 ^ 21 ≤ M2 * p3 ^ 3 || sM2 * p3 ^ 3 ≤ 2 * M2 * (p3 - 1) ^ 3 then true
                        else
                          [1, 2, 3].all fun a3 =>
                            let pa3 := p3 ^ a3
                            let s3 := sigmaPE p3 a3
                            if 10 ^ 21 ≤ M2 * pa3 * (p3 + 2) ^ 2 || !modOk s3 u2 then true
                            else
                              let M3 := M2 * pa3; let sM3 := sM2 * s3; let u3 := u2 || (s3 % 5 == 0)
                              if sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2 || 2 * M3 ≤ sM3 then true
                              else
                                (10 ^ 21 ≤ M3 * 700 ^ 2 || sM3 * 700 ^ 2 ≤ 2 * M3 * 699 ^ 2) &&
                                primes700.all fun p4 =>
                                  if p4 ≤ p3 || 10 ^ 21 ≤ M3 * p4 ^ 2 || sM3 * p4 ^ 2 ≤ 2 * M3 * (p4 - 1) ^ 2 then true
                                  else
                                    [1, 2, 3].all fun a4 =>
                                      let pa4 := p4 ^ a4
                                      let s4 := sigmaPE p4 a4
                                      if 10 ^ 21 ≤ M3 * pa4 * (p4 + 2) || !modOk s4 u3 then true
                                      else
                                        let M4 := M3 * pa4; let sM4 := sM3 * s4; let u4 := u3 || (s4 % 5 == 0)
                                        if sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
                                        else checkLeaf M4 sM4 p4 u4

private lemma checkB222_ok : checkBase 2622675 5063044 = true := by decide +kernel
private lemma checkB224_ok : checkBase 757953075 1463516572 = true := by decide +kernel
private lemma checkB242_ok : checkBase 317343675 613085140 = true := by decide +kernel
private lemma checkB244_ok : checkBase 91712322075 177217551820 = true := by decide +kernel
private lemma checkB262_ok : checkBase 38398584675 74183758756 = true := by decide +kernel
private lemma checkB622_ok : checkBase 1639171875 3189881044 = true := by decide +kernel
private lemma checkB822_ok : checkBase 40979296875 79748006044 = true := by decide +kernel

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
  have hqpos : 0 < q ^ k := Nat.pow_pos (by omega)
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

private lemma case_B_false
    {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Delta : ℕ}
    (hchk : checkBase B sB = true)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 89 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1_lo : 1 ≤ a1) (ha1_hi : a1 ≤ 3)
    (ha2_lo : 1 ≤ a2) (ha2_hi : a2 ≤ 3)
    (ha3_lo : 1 ≤ a3) (ha3_hi : a3 ≤ 3)
    (ha4_lo : 1 ≤ a4) (ha4_hi : a4 ≤ 3)
    (ha5_lo : 1 ≤ a5) (ha5_hi : a5 ≤ 3)
    (hDelta : Delta = 2 ∨ Delta = 10)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hsig_eq : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Delta)
    (hnd3 : ¬ 3 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd11 : ¬ 11 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd17 : ¬ 17 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hnd25 : ¬ 25 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (h5_d2 : Delta = 2 → ¬ 5 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (h5_d10 : Delta = 10 → 5 ∣ sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    False := by
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set S := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hab : 2 * n < S := by rcases hDelta with rfl | rfl <;> clear * - hsig_eq <;> omega
  have hp1_le : p1 ≤ p1 ^ a1 := le_pow_of_pos (by omega) ha1_lo
  have hp2_le : p2 ≤ p2 ^ a2 := le_pow_of_pos (by omega) ha2_lo
  have hp3_le : p3 ≤ p3 ^ a3 := le_pow_of_pos (by omega) ha3_lo
  have hp4_le : p4 ≤ p4 ^ a4 := le_pow_of_pos (by omega) ha4_lo
  have hp5_le : p5 ≤ p5 ^ a5 := le_pow_of_pos (by omega) ha5_lo
  -- General abundancy helper for k remaining tail factors bounded below by q
  have htail5 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p1 → 2 * B * (q - 1) ^ 5 < sB * q ^ 5 := fun {q} hq hqp => by
    have r1 := sigmaPE_le_ratio (p := p1) (a := a1) hq hqp
    have r2 := sigmaPE_le_ratio (p := p2) (a := a2) hq (by omega)
    have r3 := sigmaPE_le_ratio (p := p3) (a := a3) hq (by omega)
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq (by omega)
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r1 r2) r3) r4) r5
    have hpos : 0 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
    have hfull : (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * B * (q - 1) ^ 5) <
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sB * q ^ 5) := by
      calc (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (2 * B * (q - 1) ^ 5)
          = 2 * n * (q - 1) ^ 5 := by dsimp only [n]; ring
        _ < S * (q - 1) ^ 5 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sB * ((q - 1) * sigmaPE p1 a1 * ((q - 1) * sigmaPE p2 a2) * ((q - 1) * sigmaPE p3 a3) *
              ((q - 1) * sigmaPE p4 a4) * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [S]; ring
        _ < sB * (q * p1 ^ a1 * (q * p2 ^ a2) * (q * p3 ^ a3) * (q * p4 ^ a4) * (q * p5 ^ a5)) :=
            Nat.mul_lt_mul_of_pos_left hp (by
              by_contra h0; have : sB = 0 := by omega
              have hS0 : S = 0 := by dsimp only [S]; rw [this]; ring
              omega)
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sB * q ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hmodOk_of : ∀ {sP sQ : ℕ} {u : Bool},
      (u = true → 5 ∣ sP) → (sP * sQ ∣ S) → modOk sQ u = true := fun {sP sQ u} hu hdvd => by
    have hQ : sQ ∣ S := dvd_trans ⟨sP, mul_comm sP sQ⟩ hdvd
    have h3 : ¬ 3 ∣ sQ := fun h => hnd3 (dvd_trans h hQ)
    have h11 : ¬ 11 ∣ sQ := fun h => hnd11 (dvd_trans h hQ)
    have h17 : ¬ 17 ∣ sQ := fun h => hnd17 (dvd_trans h hQ)
    have h25 : ¬ 25 ∣ sQ := fun h => hnd25 (dvd_trans h hQ)
    unfold modOk
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨fun h => h3 (Nat.dvd_of_mod_eq_zero h), fun h => h11 (Nat.dvd_of_mod_eq_zero h)⟩,
      fun h => h17 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h25 (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩
    cases u
    · simp
    · simp only [↓reduceIte, bne_iff_ne, ne_eq]
      intro h5
      have h5P := hu rfl
      have h5Q := Nat.dvd_of_mod_eq_zero h5
      exact hnd25 (dvd_trans (Nat.mul_dvd_mul h5P h5Q) hdvd)
  -- Unpack root of checkBase
  unfold checkBase at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  set u0 := (sB % 5 == 0)
  have hu0_iff : u0 = true ↔ 5 ∣ sB := by
    dsimp only [u0]; simp [Nat.dvd_iff_mod_eq_zero]
  have hp1_sz : B * p1 ^ 5 < 10 ^ 21 := by
    have hle : B * p1 ^ 5 ≤ n := by
      dsimp only [n]
      have h2 : p1 ≤ p2 ^ a2 := le_trans (by omega) hp2_le
      have h3 : p1 ≤ p3 ^ a3 := le_trans (by omega) hp3_le
      have h4 : p1 ≤ p4 ^ a4 := le_trans (by omega) hp4_le
      have h5 : p1 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ 5 = B * p1 * p1 * p1 * p1 * p1 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1_le) h2) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp1_ab := htail5 (by omega) (le_refl p1)
  have hp1_lt200 : p1 < 200 := cap_lt_of_guard (by decide) hchk.1 hp1_sz hp1_ab
  have hp1_m : p1 ∈ primes200 := primes200_of p1 (prime_mem_primes1500 hp1_p hp1_lo (by omega)) hp1_lt200
  have hc1 := List.all_eq_true.mp hchk.2 p1 hp1_m
  simp only [show (10 ^ 21 ≤ B * p1 ^ 5 || sB * p1 ^ 5 ≤ 2 * B * (p1 - 1) ^ 5) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc1
  have ha1_m : a1 ∈ [1, 2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc1a := List.all_eq_true.mp hc1 a1 ha1_m
  set M1 := B * p1 ^ a1; set sM1 := sB * sigmaPE p1 a1; set u1 := u0 || (sigmaPE p1 a1 % 5 == 0)
  have hu1_iff : u1 = true ↔ 5 ∣ sM1 := by
    dsimp only [u1, sM1]; simp only [Bool.or_eq_true, hu0_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5))).symm
  have hM1_sz4 : M1 * (p1 + 2) ^ 4 < 10 ^ 21 := by
    have hle : M1 * (p1 + 2) ^ 4 ≤ n := by
      dsimp only [M1, n]
      have h2 : p1 + 2 ≤ p2 ^ a2 := le_trans hp12 hp2_le
      have h3 : p1 + 2 ≤ p3 ^ a3 := le_trans (by omega) hp3_le
      have h4 : p1 + 2 ≤ p4 ^ a4 := le_trans (by omega) hp4_le
      have h5 : p1 + 2 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * (p1 + 2) ^ 4 = B * p1 ^ a1 * (p1 + 2) * (p1 + 2) * (p1 + 2) * (p1 + 2) := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hmod1 : modOk (sigmaPE p1 a1) u0 = true :=
    hmodOk_of hu0_iff.mp ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [S]; ring⟩
  simp only [show (10 ^ 21 ≤ M1 * (p1 + 2) ^ 4 || !modOk (sigmaPE p1 a1) u0) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']; exact ⟨Nat.not_le.mpr hM1_sz4, hmod1⟩,
    Bool.false_eq_true, ↓reduceIte] at hc1a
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
            Nat.mul_lt_mul_of_pos_left hp (by
              by_contra h0; have : sM1 = 0 := by omega
              have hS0 : S = 0 := by
                calc S = sM1 * (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM1, S]; ring
                  _ = 0 := by rw [this, zero_mul]
              omega)
        _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM1 * q ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM1_ab4 : 2 * M1 * (p1 + 1) ^ 4 < sM1 * (p1 + 2) ^ 4 := by
    have := htail4 (q := p1 + 2) (by omega) hp12; simpa [show p1 + 2 - 1 = p1 + 1 by omega] using this
  simp only [show (sM1 * (p1 + 2) ^ 4 ≤ 2 * M1 * (p1 + 1) ^ 4 || 2 * M1 ≤ sM1) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc1a
  -- Level 2: p2, a2
  have hp2_sz : M1 * p2 ^ 4 < 10 ^ 21 := by
    have hle : M1 * p2 ^ 4 ≤ n := by
      dsimp only [M1, n]
      have h3 : p2 ≤ p3 ^ a3 := le_trans (by omega) hp3_le
      have h4 : p2 ≤ p4 ^ a4 := le_trans (by omega) hp4_le
      have h5 : p2 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * p2 ^ 4 = B * p1 ^ a1 * p2 * p2 * p2 * p2 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2_le) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp2_ab := htail4 (by omega) (le_refl p2)
  have hp2_lt300 : p2 < 300 := cap_lt_of_guard (by decide) hc1a.1 hp2_sz hp2_ab
  have hp2_m : p2 ∈ primes300 := primes300_of p2 (prime_mem_primes1500 hp2_p (by omega) (by omega)) hp2_lt300
  have hc2 := List.all_eq_true.mp hc1a.2 p2 hp2_m
  simp only [show (p2 ≤ p1 || 10 ^ 21 ≤ M1 * p2 ^ 4 || sM1 * p2 ^ 4 ≤ 2 * M1 * (p2 - 1) ^ 4) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc2
  have ha2_m : a2 ∈ [1, 2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc2a := List.all_eq_true.mp hc2 a2 ha2_m
  set M2 := M1 * p2 ^ a2; set sM2 := sM1 * sigmaPE p2 a2; set u2 := u1 || (sigmaPE p2 a2 % 5 == 0)
  have hu2_iff : u2 = true ↔ 5 ∣ sM2 := by
    dsimp only [u2, sM2]; simp only [Bool.or_eq_true, hu1_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5))).symm
  have hM2_sz3 : M2 * (p2 + 2) ^ 3 < 10 ^ 21 := by
    have hle : M2 * (p2 + 2) ^ 3 ≤ n := by
      dsimp only [M2, M1, n]
      have h3 : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 hp3_le
      have h4 : p2 + 2 ≤ p4 ^ a4 := le_trans (by omega) hp4_le
      have h5 : p2 + 2 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * p2 ^ a2 * (p2 + 2) ^ 3 = B * p1 ^ a1 * p2 ^ a2 * (p2 + 2) * (p2 + 2) * (p2 + 2) := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hmod2 : modOk (sigmaPE p2 a2) u1 = true :=
    hmodOk_of hu1_iff.mp ⟨sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [sM1, S]; ring⟩
  simp only [show (10 ^ 21 ≤ M2 * (p2 + 2) ^ 3 || !modOk (sigmaPE p2 a2) u1) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']; exact ⟨Nat.not_le.mpr hM2_sz3, hmod2⟩,
    Bool.false_eq_true, ↓reduceIte] at hc2a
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
        _ < sM2 * (q * p3 ^ a3 * (q * p4 ^ a4) * (q * p5 ^ a5)) :=
            Nat.mul_lt_mul_of_pos_left hp (by
              by_contra h0; have : sM2 = 0 := by omega
              have hS0 : S = 0 := by
                calc S = sM2 * (sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM2, sM1, S]; ring
                  _ = 0 := by rw [this, zero_mul]
              omega)
        _ = (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * (sM2 * q ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM2_ab3 : 2 * M2 * (p2 + 1) ^ 3 < sM2 * (p2 + 2) ^ 3 := by
    have := htail3 (q := p2 + 2) (by omega) hp23; simpa [show p2 + 2 - 1 = p2 + 1 by omega] using this
  simp only [show (sM2 * (p2 + 2) ^ 3 ≤ 2 * M2 * (p2 + 1) ^ 3 || 2 * M2 ≤ sM2) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc2a
  -- Level 3: p3, a3
  have hp3_sz : M2 * p3 ^ 3 < 10 ^ 21 := by
    have hle : M2 * p3 ^ 3 ≤ n := by
      dsimp only [M2, M1, n]
      have h4 : p3 ≤ p4 ^ a4 := le_trans (by omega) hp4_le
      have h5 : p3 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ 3 = B * p1 ^ a1 * p2 ^ a2 * p3 * p3 * p3 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp3_le) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp3_ab := htail3 (by omega) (le_refl p3)
  have hp3_lt500 : p3 < 500 := cap_lt_of_guard (by decide) hc2a.1 hp3_sz hp3_ab
  have hp3_m : p3 ∈ primes500 := primes500_of p3 (prime_mem_primes1500 hp3_p (by omega) (by omega)) hp3_lt500
  have hc3 := List.all_eq_true.mp hc2a.2 p3 hp3_m
  simp only [show (p3 ≤ p2 || 10 ^ 21 ≤ M2 * p3 ^ 3 || sM2 * p3 ^ 3 ≤ 2 * M2 * (p3 - 1) ^ 3) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc3
  have ha3_m : a3 ∈ [1, 2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc3a := List.all_eq_true.mp hc3 a3 ha3_m
  set M3 := M2 * p3 ^ a3; set sM3 := sM2 * sigmaPE p3 a3; set u3 := u2 || (sigmaPE p3 a3 % 5 == 0)
  have hu3_iff : u3 = true ↔ 5 ∣ sM3 := by
    dsimp only [u3, sM3]; simp only [Bool.or_eq_true, hu2_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5))).symm
  have hM3_sz2 : M3 * (p3 + 2) ^ 2 < 10 ^ 21 := by
    have hle : M3 * (p3 + 2) ^ 2 ≤ n := by
      dsimp only [M3, M2, M1, n]
      have h4 : p3 + 2 ≤ p4 ^ a4 := le_trans hp34 hp4_le
      have h5 : p3 + 2 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * (p3 + 2) ^ 2 = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * (p3 + 2) * (p3 + 2) := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hmod3 : modOk (sigmaPE p3 a3) u2 = true :=
    hmodOk_of hu2_iff.mp ⟨sigmaPE p4 a4 * sigmaPE p5 a5, by dsimp only [sM2, sM1, S]; ring⟩
  simp only [show (10 ^ 21 ≤ M3 * (p3 + 2) ^ 2 || !modOk (sigmaPE p3 a3) u2) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']; exact ⟨Nat.not_le.mpr hM3_sz2, hmod3⟩,
    Bool.false_eq_true, ↓reduceIte] at hc3a
  have htail2 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p4 → 2 * M3 * (q - 1) ^ 2 < sM3 * q ^ 2 := fun {q} hq hqp => by
    have r4 := sigmaPE_le_ratio (p := p4) (a := a4) hq hqp
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq (by omega)
    have hp := Nat.mul_lt_mul'' r4 r5
    have hfull : (p4 ^ a4 * p5 ^ a5) * (2 * M3 * (q - 1) ^ 2) <
        (p4 ^ a4 * p5 ^ a5) * (sM3 * q ^ 2) := by
      calc (p4 ^ a4 * p5 ^ a5) * (2 * M3 * (q - 1) ^ 2)
          = 2 * n * (q - 1) ^ 2 := by dsimp only [M3, M2, M1, n]; ring
        _ < S * (q - 1) ^ 2 := Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos (by omega))
        _ = sM3 * ((q - 1) * sigmaPE p4 a4 * ((q - 1) * sigmaPE p5 a5)) := by dsimp only [sM3, sM2, sM1, S]; ring
        _ < sM3 * (q * p4 ^ a4 * (q * p5 ^ a5)) :=
            Nat.mul_lt_mul_of_pos_left hp (by
              by_contra h0; have : sM3 = 0 := by omega
              have hS0 : S = 0 := by
                calc S = sM3 * (sigmaPE p4 a4 * sigmaPE p5 a5) := by dsimp only [sM3, sM2, sM1, S]; ring
                  _ = 0 := by rw [this, zero_mul]
              omega)
        _ = (p4 ^ a4 * p5 ^ a5) * (sM3 * q ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM3_ab2 : 2 * M3 * (p3 + 1) ^ 2 < sM3 * (p3 + 2) ^ 2 := by
    have := htail2 (q := p3 + 2) (by omega) hp34; simpa [show p3 + 2 - 1 = p3 + 1 by omega] using this
  simp only [show (sM3 * (p3 + 2) ^ 2 ≤ 2 * M3 * (p3 + 1) ^ 2 || 2 * M3 ≤ sM3) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩,
    Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc3a
  -- Level 4: p4, a4
  have hp4_sz : M3 * p4 ^ 2 < 10 ^ 21 := by
    have hle : M3 * p4 ^ 2 ≤ n := by
      dsimp only [M3, M2, M1, n]
      have h5 : p4 ≤ p5 ^ a5 := le_trans (by omega) hp5_le
      calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ 2 = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 * p4 := by ring
        _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hp4_le) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp4_ab := htail2 (by omega) (le_refl p4)
  have hp4_lt700 : p4 < 700 := cap_lt_of_guard (by decide) hc3a.1 hp4_sz hp4_ab
  have hp4_m : p4 ∈ primes700 := primes700_of p4 (prime_mem_primes1500 hp4_p (by omega) (by omega)) hp4_lt700
  have hc4 := List.all_eq_true.mp hc3a.2 p4 hp4_m
  simp only [show (p4 ≤ p3 || 10 ^ 21 ≤ M3 * p4 ^ 2 || sM3 * p4 ^ 2 ≤ 2 * M3 * (p4 - 1) ^ 2) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc4
  have ha4_m : a4 ∈ [1, 2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hc4a := List.all_eq_true.mp hc4 a4 ha4_m
  set M4 := M3 * p4 ^ a4; set sM4 := sM3 * sigmaPE p4 a4; set u4 := u3 || (sigmaPE p4 a4 % 5 == 0)
  have hu4_iff : u4 = true ↔ 5 ∣ sM4 := by
    dsimp only [u4, sM4]; simp only [Bool.or_eq_true, hu3_iff, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero]
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5))).symm
  have hM4_sz1 : M4 * (p4 + 2) < 10 ^ 21 := by
    have hle : M4 * (p4 + 2) ≤ n := by
      dsimp only [M4, M3, M2, M1, n]
      exact Nat.mul_le_mul_left _ (le_trans hp45 hp5_le)
    exact lt_of_le_of_lt hle hn_lt
  have hmod4 : modOk (sigmaPE p4 a4) u3 = true :=
    hmodOk_of hu3_iff.mp ⟨sigmaPE p5 a5, rfl⟩
  simp only [show (10 ^ 21 ≤ M4 * (p4 + 2) || !modOk (sigmaPE p4 a4) u3) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false']; exact ⟨Nat.not_le.mpr hM4_sz1, hmod4⟩,
    Bool.false_eq_true, ↓reduceIte] at hc4a
  have htail1 : ∀ {q : ℕ}, 2 ≤ q → q ≤ p5 → 2 * M4 * (q - 1) < sM4 * q := fun {q} hq hqp => by
    have r5 := sigmaPE_le_ratio (p := p5) (a := a5) hq hqp
    have hfull : p5 ^ a5 * (2 * M4 * (q - 1)) < p5 ^ a5 * (sM4 * q) := by
      calc p5 ^ a5 * (2 * M4 * (q - 1)) = 2 * n * (q - 1) := by dsimp only [M4, M3, M2, M1, n]; ring
        _ < S * (q - 1) := Nat.mul_lt_mul_of_pos_right hab (by omega)
        _ = sM4 * ((q - 1) * sigmaPE p5 a5) := by dsimp only [sM4, sM3, sM2, sM1, S]; ring
        _ < sM4 * (q * p5 ^ a5) := Nat.mul_lt_mul_of_pos_left r5 (by
            by_contra h0; have : sM4 = 0 := by omega
            have hS0 : S = 0 := by
              calc S = sM4 * sigmaPE p5 a5 := rfl
                _ = 0 := by rw [this, zero_mul]
            omega)
        _ = p5 ^ a5 * (sM4 * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have hM4_ab1 : 2 * M4 * (p4 + 1) < sM4 * (p4 + 2) := by
    have := htail1 (q := p4 + 2) (by omega) hp45; simpa [show p4 + 2 - 1 = p4 + 1 by omega] using this
  rw [if_neg (Nat.not_le.mpr hM4_ab1)] at hc4a
  -- Evaluate checkLeaf
  unfold checkLeaf at hc4a
  rw [if_neg (by clear * - hM4_def; omega)] at hc4a
  dsimp only at hc4a
  simp only [Bool.and_eq_true] at hc4a
  rcases hc4a with ⟨⟨hok2, hok10⟩, hokSq⟩
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by clear * - hM4_def; omega
  have hM4p5_eq : M4 * p5 ^ a5 = n := rfl
  have hsM4_eq : sM4 * sigmaPE p5 a5 = S := rfl
  by_cases ha5_1 : a5 = 1
  · -- Case a5 = 1
    have hs5_eq : sigmaPE p5 a5 = p5 + 1 := by rw [ha5_1]; simp [sigmaPE, add_comm]
    have hp5_pow1 : p5 ^ a5 = p5 := by rw [ha5_1, pow_one]
    have hmul_eq : sM4 * (p5 + 1) = 2 * (M4 * p5) + Delta := by
      rw [← hs5_eq, hsM4_eq, ← hp5_pow1, hM4p5_eq]; exact hsig_eq
    have hDp5 : D * p5 = sM4 - Delta ∧ Delta < sM4 := by
      have h1 : sM4 * p5 + sM4 = 2 * M4 * p5 + Delta := by
        calc sM4 * p5 + sM4 = sM4 * (p5 + 1) := by ring
          _ = 2 * (M4 * p5) + Delta := hmul_eq
          _ = 2 * M4 * p5 + Delta := by ring
      have h2 : (D + sM4) * p5 = 2 * M4 * p5 := by rw [Nat.sub_add_cancel (le_of_lt hM4_def)]
      have h3 : D * p5 + sM4 * p5 = 2 * M4 * p5 := by rw [← add_mul]; exact h2
      have hDp5_pos : 0 < D * p5 := Nat.mul_pos hD_pos (by omega)
      constructor <;> clear * - h1 h3 hDp5_pos <;> omega
    have hmod : (sM4 - Delta) % D = 0 := by rw [← hDp5.1, Nat.mul_mod_right]
    have hdiv : (sM4 - Delta) / D = p5 := by rw [← hDp5.1, Nat.mul_div_cancel_left p5 hD_pos]
    have hM4p5_lt : M4 * p5 < 10 ^ 21 := by rw [← hp5_pow1, hM4p5_eq]; exact hn_lt
    have hp4_lt_p5 : p4 < p5 := by omega
    rcases hDelta with hD2 | hD10
    · -- Delta = 2
      subst hD2
      have hu4_f : u4 = false := by
        cases hu4 : u4
        · rfl
        · exfalso; exact h5_d2 rfl (dvd_trans (hu4_iff.mp hu4) ⟨sigmaPE p5 a5, hsM4_eq.symm⟩)
      have h5_ndvd_s5 : ¬ 5 ∣ p5 + 1 := fun h => h5_d2 rfl (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h3_ndvd_s5 : ¬ 3 ∣ p5 + 1 := fun h => hnd3 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h11_ndvd_s5 : ¬ 11 ∣ p5 + 1 := fun h => hnd11 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h17_ndvd_s5 : ¬ 17 ∣ p5 + 1 := fun h => hnd17 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h25_ndvd_s5 : ¬ 25 ∣ p5 + 1 := fun h => hnd25 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have hmod5 : modOk (p5 + 1) true = true := by
        unfold modOk; simp only [↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨⟨⟨⟨fun h => h3_ndvd_s5 (Nat.dvd_of_mod_eq_zero h), fun h => h11_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)⟩,
          fun h => h17_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => h25_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)⟩,
          fun h => h5_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)⟩
      have hcond2 : (u4 || decide (sM4 ≤ 2) || ((sM4 - 2) % (2 * M4 - sM4) != 0)) = false := by
        dsimp only [D] at hmod
        simp only [hu4_f, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
        exact ⟨by clear * - hDp5; omega, hmod⟩
      rw [if_neg (by rw [hcond2]; decide)] at hok2
      have hdiv' : (sM4 - 2) / (2 * M4 - sM4) = p5 := hdiv
      rw [hdiv'] at hok2
      simp only [hp4_lt_p5, hM4p5_lt, hmod5, decide_true, Bool.and_true, Bool.not_true] at hok2
      exact Bool.false_ne_true hok2
    · -- Delta = 10
      subst hD10
      have h3_ndvd_s5 : ¬ 3 ∣ p5 + 1 := fun h => hnd3 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h11_ndvd_s5 : ¬ 11 ∣ p5 + 1 := fun h => hnd11 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h17_ndvd_s5 : ¬ 17 ∣ p5 + 1 := fun h => hnd17 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have h25_ndvd_s5 : ¬ 25 ∣ p5 + 1 := fun h => hnd25 (dvd_trans h ⟨sM4, by rw [← hs5_eq, mul_comm]⟩)
      have hok5_true : (if u4 = true then (p5 + 1) % 5 != 0 else ((p5 + 1) % 5 == 0 && (p5 + 1) % 25 != 0)) = true := by
        cases hu4 : u4
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
          have h5_not_sM4 : ¬ 5 ∣ sM4 := fun h => by have := hu4_iff.mpr h; rw [hu4] at this; exact Bool.false_ne_true this
          have h5_S : 5 ∣ sM4 * (p5 + 1) := by rw [← hs5_eq, hsM4_eq]; exact h5_d10 rfl
          have h5_s5 : 5 ∣ p5 + 1 := ((Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp h5_S).resolve_left h5_not_sM4
          exact ⟨Nat.mod_eq_zero_of_dvd h5_s5, fun h => h25_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)⟩
        · simp only [↓reduceIte, bne_iff_ne, ne_eq]
          intro h5
          have h5_sM4 := hu4_iff.mp hu4
          have h5_s5 := Nat.dvd_of_mod_eq_zero h5
          exact hnd25 (by rw [← hsM4_eq, hs5_eq]; exact Nat.mul_dvd_mul h5_sM4 h5_s5)
      have hcond10 : (decide (sM4 ≤ 10) || ((sM4 - 10) % (2 * M4 - sM4) != 0)) = false := by
        dsimp only [D] at hmod
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
        exact ⟨by clear * - hDp5; omega, hmod⟩
      rw [if_neg (by rw [hcond10]; decide)] at hok10
      have hdiv' : (sM4 - 10) / (2 * M4 - sM4) = p5 := hdiv
      rw [hdiv'] at hok10
      have h3m : ((p5 + 1) % 3 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => h3_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)
      have h11m : ((p5 + 1) % 11 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => h11_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)
      have h17m : ((p5 + 1) % 17 != 0) = true := by simp only [bne_iff_ne, ne_eq]; exact fun h => h17_ndvd_s5 (Nat.dvd_of_mod_eq_zero h)
      simp only [hp4_lt_p5, hM4p5_lt, h3m, h11m, h17m, hok5_true, decide_true, Bool.and_true, Bool.not_true] at hok10
      exact Bool.false_ne_true hok10
  · -- Case a5 ∈ {2, 3}
    have ha5_23 : a5 ∈ [2, 3] := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hp5_sq_le : p5 ^ 2 ≤ p5 ^ a5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hM4_p5sq : M4 * p5 ^ 2 < 10 ^ 21 := by
      have hle : M4 * p5 ^ 2 ≤ n := by rw [← hM4p5_eq]; exact Nat.mul_le_mul_left M4 hp5_sq_le
      exact lt_of_le_of_lt hle hn_lt
    have hM4_p4sq : M4 * (p4 + 2) ^ 2 < 10 ^ 21 := by
      have hle : M4 * (p4 + 2) ^ 2 ≤ M4 * p5 ^ 2 := Nat.mul_le_mul_left M4 (Nat.pow_le_pow_left hp45 2)
      exact lt_of_le_of_lt hle hM4_p5sq
    have hp5_ab := htail1 (by omega) (le_refl p5)
    have hcond_sq : (decide (10 ^ 21 ≤ M4 * (p4 + 2) ^ 2) || decide (sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1))) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩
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
    have hp5_m : p5 ∈ primes1500 := prime_mem_primes1500 hp5_p (by omega) hp5_lt1500
    have hc5 := List.all_eq_true.mp hokSq.2 p5 hp5_m
    simp only [show (p5 ≤ p4 || 10 ^ 21 ≤ M4 * p5 ^ 2 || sM4 * p5 ≤ 2 * M4 * (p5 - 1)) = false by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
      Bool.false_eq_true, ↓reduceIte] at hc5
    have hc5a := List.all_eq_true.mp hc5 a5 ha5_23
    have hM4_pa5_lt : M4 * p5 ^ a5 < 10 ^ 21 := by rwa [hM4p5_eq]
    rw [if_neg (Nat.not_le.mpr hM4_pa5_lt)] at hc5a
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc5a
    rcases hDelta with rfl | rfl
    · exact hc5a.1 (by rw [hsM4_eq, mul_assoc, hM4p5_eq]; exact hsig_eq)
    · exact hc5a.2 (by rw [hsM4_eq, mul_assoc, hM4p5_eq]; exact hsig_eq)

/- ### Part 5: Box closure and main theorem -/

private lemma box_false
    (e5 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he17 : 1 ≤ e17)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge85 : 85 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hn_weird : (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Weird)
    (hdef : ∀ d ∈ (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 89 ≤ p1 := by
    by_contra hlt
    have h85 : p1 ≠ 85 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 17 ≠ 1) hp1_p
    have h87 : p1 ≠ 87 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 29 ≠ 1) hp1_p
    rcases hp1_odd with ⟨k, hk⟩
    clear * - hp1_ge85 hlt hk h85 h87; omega
  set n := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have h5_lo : 25 ≤ 5 ^ e5 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_right (by decide) he5)
  have h11_lo : 11 ≤ 11 ^ e11 := le_pow_of_pos (by decide) he11
  have h17_lo : 17 ≤ 17 ^ e17 := le_pow_of_pos (by decide) he17
  have hp1_pow : 89 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 91 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 93 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 95 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 97 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  have hB_ge : 14025 ≤ 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 := by
    have h0 : 3 * 25 * 11 * 17 = 14025 := by decide
    rw [← h0]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lo) h11_lo) h17_lo
  have hn_gt5 : 5 < n := by
    have hle : 14025 * 89 * 91 * 93 * 95 * 97 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have h5 : 5 < 14025 * 89 * 91 * 93 * 95 * 97 := by decide
    exact lt_of_lt_of_le h5 hle
  have hn_pos : 0 < n := by clear * - hn_gt5; omega
  -- Pure size caps for p2..p5
  have hp2_hi : p2 < 5322 := by
    by_contra hge
    have h2 : 5322 ≤ p2 ^ a2 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    have h3 : 5322 ≤ p3 ^ a3 := le_trans (by clear * - hge hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 5322 ≤ p4 ^ a4 := le_trans (by clear * - hge hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 5322 ≤ p5 ^ a5 := le_trans (by clear * - hge hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 14025 * 89 * 5322 * 5322 * 5322 * 5322 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) h2) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 14025 * 89 * 5322 * 5322 * 5322 * 5322 := by decide
    clear * - hle hbig hn_lt; omega
  have hp3_hi : p3 < 20650 := by
    by_contra hge
    have h3 : 20650 ≤ p3 ^ a3 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 20650 ≤ p4 ^ a4 := le_trans (by clear * - hge hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 20650 ≤ p5 ^ a5 := le_trans (by clear * - hge hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 14025 * 89 * 91 * 20650 * 20650 * 20650 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 14025 * 89 * 91 * 20650 * 20650 * 20650 := by decide
    clear * - hle hbig hn_lt; omega
  have hp4_hi : p4 < 307675 := by
    by_contra hge
    have h4 : 307675 ≤ p4 ^ a4 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 307675 ≤ p5 ^ a5 := le_trans (by clear * - hge hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 14025 * 89 * 91 * 93 * 307675 * 307675 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) h4) h5
    have hbig : 10 ^ 21 ≤ 14025 * 89 * 91 * 93 * 307675 * 307675 := by decide
    clear * - hle hbig hn_lt; omega
  have hp5_hi : p5 < 996458411 := by
    by_contra hge
    have h5 : 996458411 ≤ p5 ^ a5 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 14025 * 89 * 91 * 93 * 95 * 996458411 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) h5
    have hbig : 10 ^ 21 ≤ 14025 * 89 * 91 * 93 * 95 * 996458411 := by decide
    clear * - hle hbig hn_lt; omega
  -- Exact sigma(n) via coprimality
  have hcop_5 : (3 : ℕ).Coprime (5 ^ e5) := (by decide : Nat.Coprime 3 5).pow_right e5
  have hcop_11 : (3 * 5 ^ e5).Coprime (11 ^ e11) :=
    ((by decide : Nat.Coprime 3 11).mul_left ((by decide : Nat.Coprime 5 11).pow_left e5)).pow_right e11
  have hcop_17 : (3 * 5 ^ e5 * 11 ^ e11).Coprime (17 ^ e17) :=
    (((by decide : Nat.Coprime 3 17).mul_left ((by decide : Nat.Coprime 5 17).pow_left e5)).mul_left
      ((by decide : Nat.Coprime 11 17).pow_left e11)).pow_right e17
  have hcop_B : ∀ {q : ℕ}, q.Prime → 17 < q → (3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17).Coprime q :=
    fun {q} hqp hq17 => by
      have hc3 : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)
      have hc5 : (5 ^ e5).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).pow_left e5
      have hc11 : (11 ^ e11).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq17; omega)).pow_left e11
      have hc17 : (17 ^ e17).Coprime q := (prime_coprime_of_lt (by decide) hqp hq17).pow_left e17
      exact ((hc3.mul_left hc5).mul_left hc11).mul_left hc17
  have hcop_p1 := (hcop_B hp1_p (by clear * - hp1_lo; omega)).pow_right a1
  have hcop_p2 := ((hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1)).pow_right a2
  have hcop_p3 := (((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2)).pow_right a3
  have hcop_p4 := ((((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
    ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)).pow_right a4
  have hcop_p5 := (((((hcop_B hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp5_p (by clear * - hp12 hp23 hp34 hp45; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp5_p (by clear * - hp23 hp34 hp45; omega)).pow_left a2)).mul_left
    ((prime_coprime_of_lt hp3_p hp5_p (by clear * - hp34 hp45; omega)).pow_left a3)).mul_left
    ((prime_coprime_of_lt hp4_p hp5_p (by clear * - hp45; omega)).pow_left a4)).pow_right a5
  have hsig3 : ∑ d ∈ (3 : ℕ).divisors, d = 4 := by decide
  have hsign : ∑ d ∈ n.divisors, d =
      4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcop_p5, sum_divisors_mul_coprime hcop_p4,
      sum_divisors_mul_coprime hcop_p3, sum_divisors_mul_coprime hcop_p2,
      sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_17,
      sum_divisors_mul_coprime hcop_11, sum_divisors_mul_coprime hcop_5, hsig3,
      sum_divisors_prime_pow (by decide : Nat.Prime 5),
      sum_divisors_prime_pow (by decide : Nat.Prime 11),
      sum_divisors_prime_pow (by decide : Nat.Prime 17),
      sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p,
      sum_divisors_prime_pow hp3_p, sum_divisors_prime_pow hp4_p,
      sum_divisors_prime_pow hp5_p]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have ha := hn_weird.1
    rw [Nat.Abundant] at ha
    have hdiv_eq : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    clear * - ha hdiv_eq; omega
  -- Abundancy cap p1 < 190
  have hp1_hi : p1 < 190 := by
    by_contra hge
    have r5 := sigmaPE_lt_mul 5 e5 (by decide)
    have r11 := sigmaPE_lt_mul 11 e11 (by decide)
    have r17 := sigmaPE_lt_mul 17 e17 (by decide)
    have rp1 := sigmaPE_le_ratio (p := p1) (a := a1) (q := 190) (by decide) (by clear * - hge; omega)
    have rp2 := sigmaPE_le_ratio (p := p2) (a := a2) (q := 190) (by decide) (by clear * - hge hp12; omega)
    have rp3 := sigmaPE_le_ratio (p := p3) (a := a3) (q := 190) (by decide) (by clear * - hge hp12 hp23; omega)
    have rp4 := sigmaPE_le_ratio (p := p4) (a := a4) (q := 190) (by decide) (by clear * - hge hp12 hp23 hp34; omega)
    have rp5 := sigmaPE_le_ratio (p := p5) (a := a5) (q := 190) (by decide) (by clear * - hge hp12 hp23 hp34 hp45; omega)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r5 r11) r17) rp1) rp2) rp3) rp4) rp5
    have h1 : (4 * 10 * 16 * 189 ^ 5 * 3) * (∑ d ∈ n.divisors, d) <
        (4 * 10 * 16 * 189 ^ 5 * 3) * (2 * n) := by
      have hc : 4 * (5 * 11 * 17 * 190 ^ 5) ≤ 2 * (4 * 10 * 16 * 189 ^ 5 * 3) := by decide
      have hmul_c := Nat.mul_le_mul_right (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) hc
      have hmul_l := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 4 * 3)
      calc (4 * 10 * 16 * 189 ^ 5 * 3) * (∑ d ∈ n.divisors, d)
          = 4 * 3 * ((5 - 1) * sigmaPE 5 e5 * ((11 - 1) * sigmaPE 11 e11) * ((17 - 1) * sigmaPE 17 e17) *
              ((190 - 1) * sigmaPE p1 a1) * ((190 - 1) * sigmaPE p2 a2) * ((190 - 1) * sigmaPE p3 a3) *
              ((190 - 1) * sigmaPE p4 a4) * ((190 - 1) * sigmaPE p5 a5)) := by rw [hsign]; ring
        _ < 4 * 3 * (5 * 5 ^ e5 * (11 * 11 ^ e11) * (17 * 17 ^ e17) * (190 * p1 ^ a1) *
              (190 * p2 ^ a2) * (190 * p3 ^ a3) * (190 * p4 ^ a4) * (190 * p5 ^ a5)) := hmul_l
        _ = 3 * (4 * (5 * 11 * 17 * 190 ^ 5) *
              (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
        _ ≤ 3 * (2 * (4 * 10 * 16 * 189 ^ 5 * 3) *
              (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
            Nat.mul_le_mul_left 3 hmul_c
        _ = (4 * 10 * 16 * 189 ^ 5 * 3) * (2 * n) := by dsimp only [n]; ring
    have h2 : ∑ d ∈ n.divisors, d < 2 * n := Nat.lt_of_mul_lt_mul_left h1
    clear * - h2 hab_n; omega
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  -- Unconditional abundancy bound: 10 * sigma(n) < 21 * n => 10 * Delta < n
  have hDelta_lt10 : 10 * Delta < n := by
    have r5 := sigmaPE_lt_mul 5 e5 (by decide)
    have r11 := sigmaPE_lt_mul 11 e11 (by decide)
    have r17 := sigmaPE_lt_mul 17 e17 (by decide)
    have rp1 := sigmaPE_le_ratio (p := p1) (a := a1) (q := 89) (by decide) hp1_lo
    have rp2 := sigmaPE_le_ratio (p := p2) (a := a2) (q := 91) (by decide) (by clear * - hp1_lo hp12; omega)
    have rp3 := sigmaPE_le_ratio (p := p3) (a := a3) (q := 93) (by decide) (by clear * - hp1_lo hp12 hp23; omega)
    have rp4 := sigmaPE_le_ratio (p := p4) (a := a4) (q := 95) (by decide) (by clear * - hp1_lo hp12 hp23 hp34; omega)
    have rp5 := sigmaPE_le_ratio (p := p5) (a := a5) (q := 97) (by decide) (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r5 r11) r17) rp1) rp2) rp3) rp4) rp5
    have h1 : (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) * (10 * ∑ d ∈ n.divisors, d) <
        (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) * (21 * n) := by
      have hc : 10 * (4 * (5 * 11 * 17 * 89 * 91 * 93 * 95 * 97)) ≤
          21 * (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) := by decide
      have hmul_c := Nat.mul_le_mul_right (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) hc
      have hmul_l := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 10 * 4 * 3)
      calc (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) * (10 * ∑ d ∈ n.divisors, d)
          = 10 * 4 * 3 * ((5 - 1) * sigmaPE 5 e5 * ((11 - 1) * sigmaPE 11 e11) * ((17 - 1) * sigmaPE 17 e17) *
              ((89 - 1) * sigmaPE p1 a1) * ((91 - 1) * sigmaPE p2 a2) * ((93 - 1) * sigmaPE p3 a3) *
              ((95 - 1) * sigmaPE p4 a4) * ((97 - 1) * sigmaPE p5 a5)) := by rw [hsign]; ring
        _ < 10 * 4 * 3 * (5 * 5 ^ e5 * (11 * 11 ^ e11) * (17 * 17 ^ e17) * (89 * p1 ^ a1) *
              (91 * p2 ^ a2) * (93 * p3 ^ a3) * (95 * p4 ^ a4) * (97 * p5 ^ a5)) := hmul_l
        _ = 3 * (10 * (4 * (5 * 11 * 17 * 89 * 91 * 93 * 95 * 97)) *
              (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
        _ ≤ 3 * (21 * (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) *
              (5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
            Nat.mul_le_mul_left 3 hmul_c
        _ = (4 * 10 * 16 * 88 * 90 * 92 * 94 * 96 * 3) * (21 * n) := by dsimp only [n]; ring
    have h2 : 10 * ∑ d ∈ n.divisors, d < 21 * n := Nat.lt_of_mul_lt_mul_left h1
    clear * - h2 hab_n; omega
  -- Close Delta >= 14 symbolically!
  have hDelta_lt14 : Delta < 14 := by
    by_contra hge
    obtain ⟨T, hT_sub, hT_sum⟩ := cover_full_ge_14 he5 he11 he17
      hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45
      hp1_hi hp2_hi hp3_hi hp4_hi hp5_hi ha1 ha2 ha3 ha4 ha5 hn_lt (by clear * - hge; omega) hDelta_lt10
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Close Delta = 6 by {1, 5}
  have hDelta_ne6 : Delta ≠ 6 := fun h6 => by
    have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hn_gt5; omega⟩
    have h5_dvd : 5 ∣ n := by
      rcases (dvd_pow_self 5 (by clear * - he5; omega) : 5 ∣ 5 ^ e5) with ⟨k, hk⟩
      refine ⟨3 * k * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
      dsimp only [n]; rw [hk]; ring
    have h5_mem : 5 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h5_dvd, hn_gt5⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 5} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1_mem
      · exact h5_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; exact h6.symm
  -- Congruence Delta % 4 = 2 => Delta = 2 or Delta = 10
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_2_10 : Delta = 2 ∨ Delta = 10 := by
    have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by clear * - h2; omega)
    have hn_odd : Odd n := by
      dsimp only [n]
      exact (((((((Odd.mul (by decide : Odd 3) ((by decide : Odd 5).pow)).mul
        ((by decide : Odd 11).pow)).mul ((by decide : Odd 17).pow)).mul
        ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
        ((hodd_p hp2_p (by clear * - hp1_lo hp12; omega)).pow)).mul
        ((hodd_p hp3_p (by clear * - hp1_lo hp12 hp23; omega)).pow)).mul
        ((hodd_p hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).pow)).mul
        ((hodd_p hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).pow)
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsign]
      exact ⟨sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    rcases hn_odd with ⟨k, hk⟩; rcases h4_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq hDelta_lt14 hDelta_ne6; omega
  -- Size bounds on e5, e11, e17
  have he5_le12 : e5 ≤ 12 := by
    by_contra hgt
    have h5 : 5 ^ 13 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 5 ^ 13 * 11 * 17 * 89 * 91 * 93 * 95 * 97 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5) h11_lo) h17_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 3 * 5 ^ 13 * 11 * 17 * 89 * 91 * 93 * 95 * 97 := by decide
    clear * - hle hbig hn_lt; omega
  have he11_le7 : e11 ≤ 7 := by
    by_contra hgt
    have h11 : 11 ^ 8 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 11 ^ 8 * 17 * 89 * 91 * 93 * 95 * 97 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lo) h11) h17_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 3 * 25 * 11 ^ 8 * 17 * 89 * 91 * 93 * 95 * 97 := by decide
    clear * - hle hbig hn_lt; omega
  have he17_le6 : e17 ≤ 6 := by
    by_contra hgt
    have h17 : 17 ^ 7 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 3 * 25 * 11 * 17 ^ 7 * 89 * 91 * 93 * 95 * 97 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h5_lo) h11_lo) h17)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 3 * 25 * 11 * 17 ^ 7 * 89 * 91 * 93 * 95 * 97 := by decide
    clear * - hle hbig hn_lt; omega
  -- Non-divisibility of sigma(n) by 3, 11, 17, 25 (and 5 for Delta = 2 / 5 | sigma(n) for Delta = 10)
  have h3_dvd_n : 3 ∣ n := ⟨5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have h25_dvd_n : 25 ∣ n := by
    have h25 : 25 ∣ 5 ^ e5 := ⟨5 ^ (e5 - 2), by rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' he5]⟩
    rcases h25 with ⟨k, hk⟩
    refine ⟨3 * k * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h11_dvd_n : 11 ∣ n := by
    rcases (dvd_pow_self 11 (by clear * - he11; omega) : 11 ∣ 11 ^ e11) with ⟨k, hk⟩
    refine ⟨3 * 5 ^ e5 * k * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h17_dvd_n : 17 ∣ n := by
    rcases (dvd_pow_self 17 (by clear * - he17; omega) : 17 ∣ 17 ^ e17) with ⟨k, hk⟩
    refine ⟨3 * 5 ^ e5 * 11 ^ e11 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h3_ndvd_sig : ¬ 3 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h3_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_10 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h11_ndvd_sig : ¬ 11 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h11_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_10 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h17_ndvd_sig : ¬ 17 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h17_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_10 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h25_ndvd_sig : ¬ 25 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h25_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_10 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h5_d2 : Delta = 2 → ¬ 5 ∣ ∑ d ∈ n.divisors, d := fun h2 hs => by
    rcases h25_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks h2; omega
  have h5_d10 : Delta = 10 → 5 ∣ ∑ d ∈ n.divisors, d := fun h10 => by
    rcases h25_dvd_n with ⟨kn, hkn⟩
    refine ⟨10 * kn + 2, ?_⟩
    clear * - hsig_eq hkn h10; omega
  -- Apply 462-triple base filter => 7 surviving bases!
  have hsB_dvd_sig : 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hbase_7 :
      (e5 = 2 ∧ e11 = 2 ∧ e17 = 2) ∨ (e5 = 2 ∧ e11 = 2 ∧ e17 = 4) ∨
      (e5 = 2 ∧ e11 = 4 ∧ e17 = 2) ∨ (e5 = 2 ∧ e11 = 4 ∧ e17 = 4) ∨
      (e5 = 2 ∧ e11 = 6 ∧ e17 = 2) ∨ (e5 = 6 ∧ e11 = 2 ∧ e17 = 2) ∨
      (e5 = 8 ∧ e11 = 2 ∧ e17 = 2) := by
    have he5_m : e5 ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he5 he5_le12; omega
    have he11_m : e11 ∈ [1, 2, 3, 4, 5, 6, 7] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he11 he11_le7; omega
    have he17_m : e17 ∈ [1, 2, 3, 4, 5, 6] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he17 he17_le6; omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkBaseTriples_ok e5 he5_m) e11 he11_m) e17 he17_m
    have hB_lt : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 89 * 91 * 93 * 95 * 97 < 10 ^ 21 := by
      have hle : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * 89 * 91 * 93 * 95 * 97 ≤ n := by
        dsimp only [n]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (le_refl _) hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      exact lt_of_le_of_lt hle hn_lt
    unfold checkBaseTriple at hchk
    dsimp only at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hchk
    rcases hchk with h1 | h2 | h3 | h4 | h5 | h6 | h7 | hbig | h3d | h11d | h17d | h25d
    · exact Or.inl ⟨h1.1.1, h1.1.2, h1.2⟩
    · exact Or.inr (Or.inl ⟨h2.1.1, h2.1.2, h2.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3.1.1, h3.1.2, h3.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1.1, h4.1.2, h4.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5.1.1, h5.1.2, h5.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1.1, h6.1.2, h6.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h7.1.1, h7.1.2, h7.2⟩)))))
    · exfalso; clear * - hbig hB_lt; omega
    · exfalso; exact h3_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h3d) hsB_dvd_sig)
    · exfalso; exact h11_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h11d) hsB_dvd_sig)
    · exfalso; exact h17_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h17d) hsB_dvd_sig)
    · exfalso; exact h25_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h25d) hsB_dvd_sig)
  -- In all 7 surviving bases, 2622675 <= B => a1..a5 <= 3 (since 2622675 * 89^8 >= 10^21)!
  have hB_ge222 : 2622675 ≤ 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 := by
    rcases hbase_7 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have h1_89 : 89 ≤ p1 ^ a1 := hp1_pow
  have h2_89 : 89 ≤ p2 ^ a2 := le_trans (by decide) hp2_pow
  have h3_89 : 89 ≤ p3 ^ a3 := le_trans (by decide) hp3_pow
  have h4_89 : 89 ≤ p4 ^ a4 := le_trans (by decide) hp4_pow
  have h5_89 : 89 ≤ p5 ^ a5 := le_trans (by decide) hp5_pow
  have hno_a4 : 10 ^ 21 ≤ 2622675 * 89 ^ 8 := by decide
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have h4 : 89 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_lo 4) (Nat.pow_le_pow_right (by clear * - hp1_lo; omega) (by clear * - hgt; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h4 h2_89) h3_89) h4_89) h5_89
    rw [show 89 ^ 4 * 89 * 89 * 89 * 89 = 89 ^ 8 by decide] at hmul
    have hfull := Nat.mul_le_mul hB_ge222 hmul
    have heq : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [heq] at hfull; clear * - hfull hno_a4 hn_lt; omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have h4 : 89 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12; omega) 4) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12; omega) (by clear * - hgt; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_89 h4) h3_89) h4_89) h5_89
    rw [show 89 * 89 ^ 4 * 89 * 89 * 89 = 89 ^ 8 by decide] at hmul
    have hfull := Nat.mul_le_mul hB_ge222 hmul
    have heq : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [heq] at hfull; clear * - hfull hno_a4 hn_lt; omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 89 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23; omega) 4) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hgt; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_89 h2_89) h4) h4_89) h5_89
    rw [show 89 * 89 * 89 ^ 4 * 89 * 89 = 89 ^ 8 by decide] at hmul
    have hfull := Nat.mul_le_mul hB_ge222 hmul
    have heq : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [heq] at hfull; clear * - hfull hno_a4 hn_lt; omega
  have ha4_le3 : a4 ≤ 3 := by
    by_contra hgt
    have h4 : 89 ^ 4 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34; omega) 4) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hgt; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_89 h2_89) h3_89) h4) h5_89
    rw [show 89 * 89 * 89 * 89 ^ 4 * 89 = 89 ^ 8 by decide] at hmul
    have hfull := Nat.mul_le_mul hB_ge222 hmul
    have heq : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [heq] at hfull; clear * - hfull hno_a4 hn_lt; omega
  have ha5_le3 : a5 ≤ 3 := by
    by_contra hgt
    have h4 : 89 ^ 4 ≤ p5 ^ a5 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) 4) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - hgt; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_89 h2_89) h3_89) h4_89) h4
    rw [show 89 * 89 * 89 * 89 * 89 ^ 4 = 89 ^ 8 by decide] at hmul
    have hfull := Nat.mul_le_mul hB_ge222 hmul
    have heq : 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [heq] at hfull; clear * - hfull hno_a4 hn_lt; omega
  -- Proper-divisor deficiency for M1, M2, M3, M4
  have hdef_of_prop : ∀ {m : ℕ}, 0 < m → m ∈ n.properDivisors → ∑ d ∈ m.divisors, d < 2 * m := fun {m} hm hmem => by
    have hd := hdef m hmem
    rw [Nat.Deficient] at hd
    have hdiv_eq : ∑ d ∈ m.divisors, d = m + ∑ d ∈ m.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hm.ne', Finset.sum_cons]
    clear * - hd hdiv_eq; omega
  set B := 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17
  set sB := 4 * sigmaPE 5 e5 * sigmaPE 11 e11 * sigmaPE 17 e17
  have hB_pos : 0 < B := by clear * - hB_ge222; omega
  have hM1_pos : 0 < B * p1 ^ a1 := Nat.mul_pos hB_pos (by clear * - h1_89; omega)
  have hM2_pos : 0 < B * p1 ^ a1 * p2 ^ a2 := Nat.mul_pos hM1_pos (by clear * - h2_89; omega)
  have hM3_pos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_pos hM2_pos (by clear * - h3_89; omega)
  have hM4_pos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_pos hM3_pos (by clear * - h4_89; omega)
  have hM1_sig : ∑ d ∈ (B * p1 ^ a1).divisors, d = sB * sigmaPE p1 a1 := by
    dsimp only [B, sB]
    rw [sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_17,
      sum_divisors_mul_coprime hcop_11, sum_divisors_mul_coprime hcop_5, hsig3,
      sum_divisors_prime_pow (by decide : Nat.Prime 5),
      sum_divisors_prime_pow (by decide : Nat.Prime 11),
      sum_divisors_prime_pow (by decide : Nat.Prime 17),
      sum_divisors_prime_pow hp1_p]
  have hM2_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [sum_divisors_mul_coprime hcop_p2, hM1_sig, sum_divisors_prime_pow hp2_p]
  have hM3_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d = sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [sum_divisors_mul_coprime hcop_p3, hM2_sig, sum_divisors_prime_pow hp3_p]
  have hM4_sig : ∑ d ∈ (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [sum_divisors_mul_coprime hcop_p4, hM3_sig, sum_divisors_prime_pow hp4_p]
  have hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
    rw [← hM1_sig]
    refine hdef_of_prop hM1_pos (Nat.mem_properDivisors.mpr ⟨⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM1_pos (by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2_89 h3_89) h4_89) h5_89
      clear * - this; omega)
  have hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
    rw [← hM2_sig]
    refine hdef_of_prop hM2_pos (Nat.mem_properDivisors.mpr ⟨⟨p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM2_pos (by
      have := Nat.mul_le_mul (Nat.mul_le_mul h3_89 h4_89) h5_89
      clear * - this; omega)
  have hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    rw [← hM3_sig]
    refine hdef_of_prop hM3_pos (Nat.mem_properDivisors.mpr ⟨⟨p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; ring⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (p4 ^ a4 * p5 ^ a5) := by dsimp only [n, B]; ring
    rw [this]; exact lt_mul_of_one_lt_right hM3_pos (by
      have := Nat.mul_le_mul h4_89 h5_89; clear * - this; omega)
  have hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    rw [← hM4_sig]
    refine hdef_of_prop hM4_pos (Nat.mem_properDivisors.mpr ⟨⟨p5 ^ a5, rfl⟩, ?_⟩)
    have : n = (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * p5 ^ a5 := rfl
    rw [this]; exact lt_mul_of_one_lt_right hM4_pos (by clear * - h5_89; omega)
  -- Dispatch the 7 surviving bases to case_B_false!
  have hdispatch : checkBase B sB = true → False := fun hchk =>
    case_B_false hchk hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45
      ha1 ha1_le3 ha2 ha2_le3 ha3 ha3_le3 ha4 ha4_le3 ha5 ha5_le3 hDelta_2_10
      hn_lt hM1_def hM2_def hM3_def hM4_def
      (by rw [← hsign]; exact hsig_eq)
      (by rwa [← hsign]) (by rwa [← hsign]) (by rwa [← hsign]) (by rwa [← hsign])
      (fun h => by rw [← hsign]; exact h5_d2 h) (fun h => by rw [← hsign]; exact h5_d10 h)
  rcases hbase_7 with ⟨h5, h11, h17⟩ | ⟨h5, h11, h17⟩ | ⟨h5, h11, h17⟩ | ⟨h5, h11, h17⟩ |
      ⟨h5, h11, h17⟩ | ⟨h5, h11, h17⟩ | ⟨h5, h11, h17⟩
  · exact hdispatch (by
      have hBe : B = 2622675 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 5063044 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB222_ok)
  · exact hdispatch (by
      have hBe : B = 757953075 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 1463516572 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB224_ok)
  · exact hdispatch (by
      have hBe : B = 317343675 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 613085140 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB242_ok)
  · exact hdispatch (by
      have hBe : B = 91712322075 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 177217551820 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB244_ok)
  · exact hdispatch (by
      have hBe : B = 38398584675 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 74183758756 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB262_ok)
  · exact hdispatch (by
      have hBe : B = 1639171875 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 3189881044 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB622_ok)
  · exact hdispatch (by
      have hBe : B = 40979296875 := by dsimp only [B]; rw [h5, h11, h17]; decide
      have hsBe : sB = 79748006044 := by dsimp only [sB]; rw [h5, h11, h17]; decide
      rw [hBe, hsBe]; exact checkB822_ok)

end Erdos470Cutoff85H2Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q5, e5⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q11, e11⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q17, e17⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq5, he5, _⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq11, he11, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq17, he17, _⟩, _⟩
    dsimp only at hq3 he3_eq hq5 he5 hq11 he11 hq17 he17
    have he3 : e3 = 1 := (he3_eq rfl).symm
    subst hq3; subst he3; subst hq5; subst hq11; subst hq17
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩; · simp at hys_len
    rcases ys5 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge85, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4,
        hp45, _, hp5_p, _, ha5, _⟩
      have hprod :
          n = 3 * 5 ^ e5 * 11 ^ e11 * 17 ^ e17 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird hdef
      exact Erdos470Cutoff85H2Proof.box_false e5 e11 e17 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
        he5 he11 he17 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge85 hp1_odd hp12 hp23 hp34 hp45
        ha1 ha2 ha3 ha4 ha5 hn_lt hn_weird hdef
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
