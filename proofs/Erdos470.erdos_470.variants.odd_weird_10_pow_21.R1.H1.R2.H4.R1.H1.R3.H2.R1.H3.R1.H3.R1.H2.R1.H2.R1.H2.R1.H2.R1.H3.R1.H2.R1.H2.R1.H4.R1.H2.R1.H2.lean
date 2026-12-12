import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2`

Closes `[(3, 3, true), (7, 2, false), (19, 1, false), (23, 1, false), (29, 1, false)]` with cutoff `129`,
`5` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `4c6d8e72e09f5effc44979ae8171afa8d8b5eb0d`
  (blob `16b96658f7f0e0716be2a56348432716868220d1`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), fixed-divisor and symbolic
  prime-power lifting (`cover_pow_fixed`, `cover_pow_self`), AM–GM proper-divisor deficiency, and
  pure-`Nat` `decide +kernel` low-excess certificate framework, formalized by Math Neon 3 for `@bdolan02`.

## Proof Structure
1. Composite `129 = 3 * 43` and odd prime `p₁` force `131 ≤ p₁`, `133 ≤ p₂`, `135 ≤ p₃`,
   `137 ≤ p₄`, `139 ≤ p₅`. Size `n < 10 ^ 21` gives `p₁ < 570`, `p₅ < 185091`, and unconditional
   abundancy gives `10 * σ(n) < 21 * n` (`10 * Δ < n`).
2. Certified proper-divisor seed `listM23` for `27 * 49 * 19 * 23 = 578151` (47 divisors, `S = 516249`,
   `[19, 516230]`) directly closes `19 ≤ Δ ≤ 516230`. Lifting at `L = 46` across `29 ^ e29` (`cover_pow_self`),
   `7 ^ (e7 - 2)`, `19 ^ (e19 - 1)`, `23 ^ (e23 - 1)` (`cover_pow_fixed` with 12/16/18-divisor sets `listF7`,
   `listF19`, `listF23`), and `p₁ ^ a₁ .. p₅ ^ a₅` (`cover_pow_self`) closes all `Δ ≥ 46` symbolically.
3. For `Δ < 19`: `8 ∣ σ(27) = 40 ∣ σ(n)` + `Odd n` forces `Δ % 4 = 2`, `{1, 9}` closes `Δ = 10`, leaving
   `Δ ∈ {2, 6, 14, 18}`. Divisibility by `19, 3, 7, 27` and `n < 10 ^ 21` eliminate `Δ ∈ {2, 14}` and force
   `(e7, e19, e23, e29) ∈ {(3, 1, 1, 2), (3, 1, 1, 1), (4, 1, 1, 1)}`.
4. `(3, 1, 1, 2)` is closed symbolically by 4-variable AM–GM on proper-divisor deficiency of `n / p₅`.
5. `(3, 1, 1, 1)` and `(4, 1, 1, 1)` have `9 ∣ σ(n)` (killing `Δ = 6`), leaving only `Δ = 18` with
   `a₁ = a₂ = a₃ = a₄ = a₅ = 1` and `p₁ < p₂ < p₃ < p₄ < 1458` in the 72-element certified `goodPrimes`
   list (`3, 7, 19, 23, 29 ∤ p + 1`), closed with 0 hits (`1,330 + 378 = 1,708` leaves) via `decide +kernel`.
-/

namespace Erdos470Cutoff129H2Proof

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

/- Certified seed `listM23` for `27 * 49 * 19 * 23 = 578151` and `q`-free lifting sets `F7`, `F19`, `F23` -/

private def listM23 : List ℕ :=
  [192717, 82593, 64239, 30429, 27531, 25137, 21413, 11799, 10143, 9177, 8379, 4347, 3933, 3591,
   3381, 3059, 2793, 1449, 1323, 1311, 1197, 1127, 931, 621, 513, 483, 441, 437, 399, 207, 189,
   171, 161, 147, 133, 69, 63, 57, 49, 27, 23, 21, 19, 9, 7, 3, 1]

private lemma listM23_nodup : listM23.Nodup := by decide
private lemma listM23_sub : ∀ d ∈ listM23, d ∣ 578151 ∧ d < 578151 := by decide
private lemma listM23_sum : listM23.sum = 516249 := by decide
private lemma listM23_iv : (19, 516230) ∈ subsetSumIvs listM23 := by decide +kernel

private def listF7 : List ℕ := [207, 171, 87, 69, 57, 29, 27, 23, 19, 9, 3, 1]
private lemma listF7_nodup : listF7.Nodup := by decide
private lemma listF7_sub : ∀ d ∈ listF7, d ∣ 342171 ∧ d < 342171 ∧ ¬ 7 ∣ d := by decide
private lemma listF7_sum : listF7.sum = 702 := by decide
private lemma listF7_iv : (45, 657) ∈ subsetSumIvs listF7 := by decide +kernel

private def listF19 : List ℕ := [203, 189, 161, 147, 87, 69, 63, 49, 29, 27, 23, 21, 9, 7, 3, 1]
private lemma listF19_nodup : listF19.Nodup := by decide
private lemma listF19_sub : ∀ d ∈ listF19, d ∣ 882441 ∧ d < 882441 ∧ ¬ 19 ∣ d := by decide
private lemma listF19_sum : listF19.sum = 1088 := by decide
private lemma listF19_iv : (19, 1069) ∈ subsetSumIvs listF19 := by decide +kernel

private def listF23 : List ℕ :=
  [261, 203, 189, 171, 147, 133, 87, 63, 57, 49, 29, 27, 21, 19, 9, 7, 3, 1]
private lemma listF23_nodup : listF23.Nodup := by decide
private lemma listF23_sub : ∀ d ∈ listF23, d ∣ 728973 ∧ d < 728973 ∧ ¬ 23 ∣ d := by decide
private lemma listF23_sum : listF23.sum = 1476 := by decide
private lemma listF23_iv : (19, 1457) ∈ subsetSumIvs listF23 := by decide +kernel

/- ### Part 3: Symbolic interval lifting (`L = 46`) -/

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
    (hq : 2 ≤ q) (hm : 578151 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 46 + q * 46 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ D, d) - 46 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 46 ≤ t → t ≤ (∑ d ∈ D', d) - 46 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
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
    have hDr_2L : 2 * 46 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 46) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_pow_fixed {m q : ℕ} {D F : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 578151 ≤ m)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ D, d) - 46 → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hF_sub : ∀ d ∈ F, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hstep : 2 * 46 + q * 46 ≤ (∑ d ∈ F, d) + 1)
    (hF_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ F, d) - 46 → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 46 ≤ t → t ≤ (∑ d ∈ D', d) - 46 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 46 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ F, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hF_sub d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 46) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hF_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ F, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_full_ge_19
    {e7 e19 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (he7 : 2 ≤ e7) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 131 ≤ p1) (hp1_hi : p1 < 570)
    (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5)
    (hp5_hi : p5 < 185091) (ha1 : 1 ≤ a1)
    {Delta : ℕ} (hDelta_ge : 19 ≤ Delta)
    (hDelta_lt : 10 * Delta < 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :
    ∃ T ⊆ (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      ∑ d ∈ T, d = Delta := by
  set n := 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hM23_dvd_n : 578151 ∣ n := by
    have h7 : 49 ∣ 7 ^ e7 := ⟨7 ^ (e7 - 2), by
      have : 49 = 7 ^ 2 := by decide
      rw [this, ← pow_add, Nat.add_sub_cancel' he7]⟩
    have h19 : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by clear * - he19; omega)
    have h23 : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by clear * - he23; omega)
    rcases h7 with ⟨k7, hk7⟩; rcases h19 with ⟨k19, hk19⟩; rcases h23 with ⟨k23, hk23⟩
    refine ⟨k7 * k19 * k23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk7, hk19, hk23]; ring
  have hM23_lt_n : 578151 < n := by
    have h7 : 49 ≤ 7 ^ e7 := by
      calc 49 = 7 ^ 2 := by decide
        _ ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
    have h19 : 19 ≤ 19 ^ e19 := le_pow_of_pos (by decide) he19
    have h23 : 23 ≤ 23 ^ e23 := le_pow_of_pos (by decide) he23
    have h29 : 29 ≤ 29 ^ e29 := le_pow_of_pos (by decide) he29
    have hp1_1 : 1 ≤ p1 ^ a1 := Nat.pos_of_ne_zero (pow_ne_zero a1 (by clear * - hp1_lo; omega))
    have hp2_1 : 1 ≤ p2 ^ a2 := Nat.pos_of_ne_zero (pow_ne_zero a2 (by clear * - hp1_lo hp12; omega))
    have hp3_1 : 1 ≤ p3 ^ a3 := Nat.pos_of_ne_zero (pow_ne_zero a3 (by clear * - hp1_lo hp12 hp23; omega))
    have hp4_1 : 1 ≤ p4 ^ a4 := Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))
    have hp5_1 : 1 ≤ p5 ^ a5 := Nat.pos_of_ne_zero (pow_ne_zero a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega))
    have hle : 27 * 49 * 19 * 23 * 29 * 1 * 1 * 1 * 1 * 1 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7) h19) h23) h29)
        hp1_1) hp2_1) hp3_1) hp4_1) hp5_1
    have hlt : 578151 < 27 * 49 * 19 * 23 * 29 * 1 * 1 * 1 * 1 * 1 := by decide
    exact lt_of_lt_of_le hlt hle
  -- Fast path: 19 <= Delta <= 516230 is directly covered by listM23!
  by_cases hsmall : Delta ≤ 516230
  · obtain ⟨T, hT_sub, hT_sum⟩ :=
      subsetSumIvs_sound listM23 listM23_nodup Delta ⟨(19, 516230), listM23_iv, hDelta_ge, hsmall⟩
    refine ⟨T, fun d hd => ?_, hT_sum⟩
    have hd_m := listM23_sub d (List.mem_toFinset.mp (hT_sub hd))
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd_m.1 hM23_dvd_n, lt_trans hd_m.2 hM23_lt_n⟩
  -- Large path: Delta >= 46 via L = 46 symbolic lifting!
  have hDelta_ge46 : 46 ≤ Delta := by clear * - hsmall; omega
  have hD0_sub : ∀ d ∈ listM23.toFinset, d ∣ 578151 ∧ d < 578151 := fun d hd =>
    listM23_sub d (List.mem_toFinset.mp hd)
  have hD0_sum : ∑ d ∈ listM23.toFinset, d = 516249 := by
    simp only [List.sum_toFinset _ listM23_nodup, List.map_id', listM23_sum]
  have hD0_rat : 578151 ≤ 2 * ∑ d ∈ listM23.toFinset, d := by rw [hD0_sum]; decide
  have hD0_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ listM23.toFinset, d) - 46 →
      ∃ T ⊆ listM23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hD0_sum] at ht2
    exact subsetSumIvs_sound listM23 listM23_nodup t
      ⟨(19, 516230), listM23_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  -- Step 1: lift 29 ^ e29 via cover_pow_self
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self (q := 29) e29 (by decide) (le_refl 578151) (by decide)
      (by rw [hD0_sum]; decide) hD0_sub hD0_rat hD0_cov
  set M1 := 578151 * 29 ^ e29
  have hM1_ge : 16766379 ≤ M1 := by
    calc 16766379 = 578151 * 29 := by decide
      _ ≤ 578151 * 29 ^ e29 := Nat.mul_le_mul_left _ (le_pow_of_pos (by decide) he29)
  have h29_dvd_e29 : 29 ∣ 29 ^ e29 := dvd_pow_self 29 (by clear * - he29; omega)
  -- Step 2: lift 7 ^ (e7 - 2) via cover_pow_fixed using listF7
  have h342171_dvd_M1 : 342171 ∣ M1 := by
    rcases h29_dvd_e29 with ⟨k29, hk29⟩
    refine ⟨49 * k29, ?_⟩
    dsimp only [M1]; rw [hk29]; ring
  have hF7_sub : ∀ d ∈ listF7.toFinset, d ∣ M1 ∧ d < M1 ∧ ¬ 7 ∣ d := fun d hd => by
    have h := listF7_sub d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans h.1 h342171_dvd_M1, lt_of_lt_of_le h.2.1 (by clear * - hM1_ge; omega), h.2.2⟩
  have hF7_sum : ∑ d ∈ listF7.toFinset, d = 702 := by
    simp only [List.sum_toFinset _ listF7_nodup, List.map_id', listF7_sum]
  have hF7_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ listF7.toFinset, d) - 46 →
      ∃ T ⊆ listF7.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hF7_sum] at ht2
    exact subsetSumIvs_sound listF7 listF7_nodup t
      ⟨(45, 657), listF7_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_fixed (q := 7) (e7 - 2) (by decide) (by clear * - hM1_ge; omega)
      hD1_sub hD1_rat hD1_cov hF7_sub (by rw [hF7_sum]; decide) hF7_cov
  set M2 := M1 * 7 ^ (e7 - 2)
  have hM2_ge : 16766379 ≤ M2 :=
    le_trans hM1_ge (Nat.le_mul_of_pos_right M1 (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
  -- Step 3: lift 19 ^ (e19 - 1) via cover_pow_fixed using listF19
  have h882441_dvd_M2 : 882441 ∣ M2 := by
    rcases h29_dvd_e29 with ⟨k29, hk29⟩
    refine ⟨19 * k29 * 7 ^ (e7 - 2), ?_⟩
    dsimp only [M2, M1]; rw [hk29]; ring
  have hF19_sub : ∀ d ∈ listF19.toFinset, d ∣ M2 ∧ d < M2 ∧ ¬ 19 ∣ d := fun d hd => by
    have h := listF19_sub d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans h.1 h882441_dvd_M2, lt_of_lt_of_le h.2.1 (by clear * - hM2_ge; omega), h.2.2⟩
  have hF19_sum : ∑ d ∈ listF19.toFinset, d = 1088 := by
    simp only [List.sum_toFinset _ listF19_nodup, List.map_id', listF19_sum]
  have hF19_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ listF19.toFinset, d) - 46 →
      ∃ T ⊆ listF19.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hF19_sum] at ht2
    exact subsetSumIvs_sound listF19 listF19_nodup t
      ⟨(19, 1069), listF19_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_fixed (q := 19) (e19 - 1) (by decide) (by clear * - hM2_ge; omega)
      hD2_sub hD2_rat hD2_cov hF19_sub (by rw [hF19_sum]; decide) hF19_cov
  set M3 := M2 * 19 ^ (e19 - 1)
  have hM3_ge : 16766379 ≤ M3 :=
    le_trans hM2_ge (Nat.le_mul_of_pos_right M2 (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
  -- Step 4: lift 23 ^ (e23 - 1) via cover_pow_fixed using listF23
  have h728973_dvd_M3 : 728973 ∣ M3 := by
    rcases h29_dvd_e29 with ⟨k29, hk29⟩
    refine ⟨23 * k29 * 7 ^ (e7 - 2) * 19 ^ (e19 - 1), ?_⟩
    dsimp only [M3, M2, M1]; rw [hk29]; ring
  have hF23_sub : ∀ d ∈ listF23.toFinset, d ∣ M3 ∧ d < M3 ∧ ¬ 23 ∣ d := fun d hd => by
    have h := listF23_sub d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans h.1 h728973_dvd_M3, lt_of_lt_of_le h.2.1 (by clear * - hM3_ge; omega), h.2.2⟩
  have hF23_sum : ∑ d ∈ listF23.toFinset, d = 1476 := by
    simp only [List.sum_toFinset _ listF23_nodup, List.map_id', listF23_sum]
  have hF23_cov : ∀ t, 46 ≤ t → t ≤ (∑ d ∈ listF23.toFinset, d) - 46 →
      ∃ T ⊆ listF23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hF23_sum] at ht2
    exact subsetSumIvs_sound listF23 listF23_nodup t
      ⟨(19, 1457), listF23_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_fixed (q := 23) (e23 - 1) (by decide) (by clear * - hM3_ge; omega)
      hD3_sub hD3_rat hD3_cov hF23_sub (by rw [hF23_sum]; decide) hF23_cov
  have hM4_eq : M3 * 23 ^ (e23 - 1) = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 := by
    have h7 : 49 * 7 ^ (e7 - 2) = 7 ^ e7 := by
      rw [show (49 : ℕ) = 7 ^ 2 by decide, ← pow_add, Nat.add_sub_cancel' he7]
    have h19 : 19 * 19 ^ (e19 - 1) = 19 ^ e19 := by
      rw [← pow_succ', Nat.sub_add_cancel he19]
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
      rw [← pow_succ', Nat.sub_add_cancel he23]
    dsimp only [M3, M2, M1]
    have h578151 : (578151 : ℕ) = 27 * 49 * 19 * 23 := by decide
    rw [h578151]
    calc 27 * 49 * 19 * 23 * 29 ^ e29 * 7 ^ (e7 - 2) * 19 ^ (e19 - 1) * 23 ^ (e23 - 1)
        = 27 * (49 * 7 ^ (e7 - 2)) * (19 * 19 ^ (e19 - 1)) * (23 * 23 ^ (e23 - 1)) * 29 ^ e29 := by ring
      _ = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 := by rw [h7, h19, h23]
  set B := 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29
  rw [hM4_eq] at hD4_sub hD4_rat
  have hB_ge : 16766379 ≤ B := by
    rw [← hM4_eq]
    exact le_trans hM3_ge (Nat.le_mul_of_pos_right M3 (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
  have hcop_B : ∀ {q : ℕ}, q.Prime → 29 < q → q.Coprime B := fun {q} hqp hq29 => by
    have hc27 : q.Coprime 27 := by
      have : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).symm
      simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using this.pow_right 3
    have hc7 : q.Coprime (7 ^ e7) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).symm.pow_right e7
    have hc19 : q.Coprime (19 ^ e19) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).symm.pow_right e19
    have hc23 : q.Coprime (23 ^ e23) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).symm.pow_right e23
    have hc29 : q.Coprime (29 ^ e29) := (prime_coprime_of_lt (by decide) hqp hq29).symm.pow_right e29
    exact (((hc27.mul_right hc7).mul_right hc19).mul_right hc23).mul_right hc29
  -- Step 5: lift p1 ^ a1 (p1 < 570) via cover_pow_self
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hB_ge; omega)
      (hcop_B hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hB_ge hD4_rat hp1_hi; omega) hD4_sub hD4_rat hD4_cov
  have hA1_ge : 2196395649 ≤ B * p1 ^ a1 := by
    calc 2196395649 = 16766379 * 131 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge (le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1))
  have hcop_A1 : ∀ {q : ℕ}, q.Prime → p1 < q → q.Coprime (B * p1 ^ a1) := fun {q} hqp hqp1 =>
    (hcop_B hqp (by clear * - hp1_lo hqp1; omega)).mul_right ((prime_coprime_of_lt hp1_p hqp hqp1).symm.pow_right a1)
  -- Step 6: lift p2 ^ a2 .. p5 ^ a5 (p_i < 185091) via cover_pow_self
  obtain ⟨D6, hD6_sub, hD6_rat, hD6_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hA1_ge; omega)
      (hcop_A1 hp2_p hp12)
      (by clear * - hA1_ge hD5_rat hp23 hp34 hp45 hp5_hi; omega) hD5_sub hD5_rat hD5_cov
  have hA2_ge : 2196395649 ≤ B * p1 ^ a1 * p2 ^ a2 :=
    le_trans hA1_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a2 (by clear * - hp1_lo hp12; omega))))
  have hcop_A2 : ∀ {q : ℕ}, q.Prime → p2 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2) := fun {q} hqp hqp2 =>
    (hcop_A1 hqp (by clear * - hp12 hqp2; omega)).mul_right ((prime_coprime_of_lt hp2_p hqp hqp2).symm.pow_right a2)
  obtain ⟨D7, hD7_sub, hD7_rat, hD7_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hA2_ge; omega)
      (hcop_A2 hp3_p hp23)
      (by clear * - hA2_ge hD6_rat hp34 hp45 hp5_hi; omega) hD6_sub hD6_rat hD6_cov
  have hA3_ge : 2196395649 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    le_trans hA2_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a3 (by clear * - hp1_lo hp12 hp23; omega))))
  have hcop_A3 : ∀ {q : ℕ}, q.Prime → p3 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := fun {q} hqp hqp3 =>
    (hcop_A2 hqp (by clear * - hp23 hqp3; omega)).mul_right ((prime_coprime_of_lt hp3_p hqp hqp3).symm.pow_right a3)
  obtain ⟨D8, hD8_sub, hD8_rat, hD8_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hA3_ge; omega)
      (hcop_A3 hp4_p hp34)
      (by clear * - hA3_ge hD7_rat hp45 hp5_hi; omega) hD7_sub hD7_rat hD7_cov
  have hA4_ge : 2196395649 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    le_trans hA3_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))))
  have hcop_A4 : ∀ {q : ℕ}, q.Prime → p4 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := fun {q} hqp hqp4 =>
    (hcop_A3 hqp (by clear * - hp34 hqp4; omega)).mul_right ((prime_coprime_of_lt hp4_p hqp hqp4).symm.pow_right a4)
  obtain ⟨D9, hD9_sub, hD9_rat, hD9_cov⟩ :=
    cover_pow_self a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - hA4_ge; omega)
      (hcop_A4 hp5_p hp45)
      (by clear * - hA4_ge hD8_rat hp5_hi; omega) hD8_sub hD8_rat hD8_cov
  have hA5_ge : 2196395649 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
    le_trans hA4_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega))))
  have hDelta_hi : Delta ≤ (∑ d ∈ D9, d) - 46 := by
    dsimp only [B] at hA5_ge hD9_rat
    clear * - hA5_ge hD9_rat hDelta_lt; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD9_cov Delta hDelta_ge46 hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD9_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Symbolic AM–GM proper-divisor closure for `(3, 1, 1, 2)` -/

private lemma amgm2_nat (a b : ℕ) : 4 * a * b ≤ (a + b) ^ 2 := by
  have : 4 * a * b ≤ (a + b) * (a + b) := by
    rcases le_total a b with h | h
    · have := Nat.mul_le_mul_left (b - a) (show 0 ≤ b - a by omega)
      nlinarith
    · have := Nat.mul_le_mul_left (a - b) (show 0 ≤ a - b by omega)
      nlinarith
  simpa [sq] using this

private lemma amgm4_nat (a b c d : ℕ) : 256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * a * b ≤ (a + b) ^ 2 := amgm2_nat a b
  have h2 : 4 * c * d ≤ (c + d) ^ 2 := amgm2_nat c d
  have h3 : 4 * (a + b) * (c + d) ≤ ((a + b) + (c + d)) ^ 2 := amgm2_nat (a + b) (c + d)
  have h12 : 16 * (a * b * c * d) ≤ (a + b) ^ 2 * (c + d) ^ 2 := by
    calc 16 * (a * b * c * d) = (4 * a * b) * (4 * c * d) := by ring
      _ ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
  have h3sq : 16 * ((a + b) ^ 2 * (c + d) ^ 2) ≤ (a + b + c + d) ^ 4 := by
    calc 16 * ((a + b) ^ 2 * (c + d) ^ 2) = (4 * (a + b) * (c + d)) * (4 * (a + b) * (c + d)) := by ring
      _ ≤ ((a + b) + (c + d)) ^ 2 * ((a + b) + (c + d)) ^ 2 := Nat.mul_le_mul h3 h3
      _ = (a + b + c + d) ^ 4 := by ring
  calc 256 * (a * b * c * d) = 16 * (16 * (a * b * c * d)) := by ring
    _ ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := Nat.mul_le_mul_left 16 h12
    _ ≤ (a + b + c + d) ^ 4 := h3sq

private lemma case_3112_false
    {p1 p2 p3 p4 p5 : ℕ} (hp1_pos : 0 < p1)
    (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5)
    (hn_lt : 3403574937 * p1 * p2 * p3 * p4 * p5 < 10 ^ 21)
    (hM4_def : 6689280000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) <
      2 * (3403574937 * p1 * p2 * p3 * p4)) :
    False := by
  set P := p1 * p2 * p3 * p4
  have hP_pos : 0 < P := by
    have h2 : 0 < p2 := by clear * - hp1_pos hp12; omega
    have h3 : 0 < p3 := by clear * - h2 hp23; omega
    have h4 : 0 < p4 := by clear * - h3 hp34; omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_pos h2) h3) h4
  have hprod_lt : P * p5 < 197 ^ 5 := by
    have h1 : 3403574937 * (P * p5) < 3403574937 * 197 ^ 5 := by
      have h2 : 10 ^ 21 ≤ 3403574937 * 197 ^ 5 := by decide
      have h3 : 3403574937 * (P * p5) = 3403574937 * p1 * p2 * p3 * p4 * p5 := by dsimp only [P]; ring
      clear * - hn_lt h2 h3; omega
    exact Nat.lt_of_mul_lt_mul_left h1
  have hP_lt_p54 : P < p5 ^ 4 := by
    have h1 : p1 < p5 := by clear * - hp12 hp23 hp34 hp45; omega
    have h2 : p2 < p5 := by clear * - hp23 hp34 hp45; omega
    have h3 : p3 < p5 := by clear * - hp34 hp45; omega
    have h12 : p1 * p2 < p5 * p5 := Nat.mul_lt_mul'' h1 h2
    have h123 : p1 * p2 * p3 < p5 * p5 * p5 := Nat.mul_lt_mul'' h12 h3
    have h1234 : p1 * p2 * p3 * p4 < p5 * p5 * p5 * p5 := Nat.mul_lt_mul'' h123 hp45
    simpa [P, pow_succ, pow_zero] using h1234
  have hP_lt_197 : P < 197 ^ 4 := by
    by_contra hge
    have hP5_ge : (197 ^ 4) ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left (by clear * - hge; omega) 5
    have hP5_lt : P ^ 5 < (P * p5) ^ 4 := by
      calc P ^ 5 = P ^ 4 * P := by ring
        _ < P ^ 4 * p5 ^ 4 := Nat.mul_lt_mul_of_pos_left hP_lt_p54 (Nat.pow_pos hP_pos)
        _ = (P * p5) ^ 4 := by ring
    have hPp5_lt : (P * p5) ^ 4 < (197 ^ 5) ^ 4 := Nat.pow_lt_pow_left hprod_lt (by decide)
    have heq : (197 ^ 4) ^ 5 = (197 ^ 5) ^ 4 := by ring
    clear * - hP5_ge hP5_lt hPp5_lt heq; omega
  set Q := p2 * p3 * p4 + p1 * p3 * p4 + p1 * p2 * p4 + p1 * p2 * p3
  have hamgm : 256 * P ^ 3 ≤ Q ^ 4 := by
    have h := amgm4_nat (p2 * p3 * p4) (p1 * p3 * p4) (p1 * p2 * p4) (p1 * p2 * p3)
    have hprod : (p2 * p3 * p4) * (p1 * p3 * p4) * (p1 * p2 * p4) * (p1 * p2 * p3) = P ^ 3 := by
      dsimp only [P]; ring
    rw [hprod] at h; exact h
  have h4P_lt_197Q : 4 * P < 197 * Q := by
    by_contra hle
    have hpow : (197 * Q) ^ 4 ≤ (4 * P) ^ 4 := Nat.pow_le_pow_left (by clear * - hle; omega) 4
    have h1 : (4 * P) ^ 4 < 197 ^ 4 * Q ^ 4 := by
      calc (4 * P) ^ 4 = 256 * P ^ 3 * P := by ring
        _ ≤ Q ^ 4 * P := Nat.mul_le_mul_right P hamgm
        _ < Q ^ 4 * 197 ^ 4 := Nat.mul_lt_mul_of_pos_left hP_lt_197 (by
          have : 0 < 256 * P ^ 3 := Nat.mul_pos (by decide) (Nat.pow_pos hP_pos)
          clear * - this hamgm; omega)
        _ = 197 ^ 4 * Q ^ 4 := by ring
    have h2 : (197 * Q) ^ 4 = 197 ^ 4 * Q ^ 4 := by ring
    clear * - hpow h1 h2; omega
  have hexpand : P + Q ≤ (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    dsimp only [P, Q]; nlinarith
  have h201 : 201 * P < 197 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by
    have h1 : 197 * P + 4 * P < 197 * P + 197 * Q := Nat.add_lt_add_left h4P_lt_197Q _
    have h2 : 197 * (P + Q) ≤ 197 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) :=
      Nat.mul_le_mul_left 197 hexpand
    clear * - h1 h2; omega
  have hstep1 : 6689280000 * (201 * P) < 6689280000 * (197 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) :=
    Nat.mul_lt_mul_of_pos_left h201 (by decide)
  have hstep2 : 197 * (2 * (3403574937 * P)) < 6689280000 * (201 * P) := by
    have hc : 197 * 2 * 3403574937 < 6689280000 * 201 := by decide
    have hmul := Nat.mul_lt_mul_of_pos_right hc hP_pos
    calc 197 * (2 * (3403574937 * P)) = (197 * 2 * 3403574937) * P := by ring
      _ < (6689280000 * 201) * P := hmul
      _ = 6689280000 * (201 * P) := by ring
  have hstep3 : 197 * (6689280000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) <
      197 * (2 * (3403574937 * P)) := by
    have h := Nat.mul_lt_mul_of_pos_left hM4_def (by decide : 0 < 197)
    have heq : 3403574937 * p1 * p2 * p3 * p4 = 3403574937 * P := by dsimp only [P]; ring
    rw [heq] at h; exact h
  have hcomm : 6689280000 * (197 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))) =
      197 * (6689280000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
  clear * - hstep1 hstep2 hstep3 hcomm; omega

/- ### Part 5: Certified `goodPrimes` and `decide +kernel` check for `(3,1,1,1)` and `(4,1,1,1)` at `Δ = 18` -/

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def goodPrimes : List ℕ :=
  [157, 163, 193, 199, 211, 241, 271, 277, 283, 313, 331, 337, 373, 397, 409, 421, 439, 457,
   487, 499, 523, 541, 547, 571, 577, 613, 619, 631, 661, 673, 691, 709, 733, 739, 751, 757,
   787, 823, 829, 859, 877, 883, 907, 967, 991, 997, 1009, 1033, 1039, 1051, 1069, 1087, 1093,
   1117, 1123, 1129, 1153, 1171, 1201, 1213, 1237, 1249, 1279, 1297, 1303, 1321, 1327, 1381,
   1423, 1429, 1447, 1453]

private def isGoodCand (p : ℕ) : Bool :=
  (p + 1) % 3 != 0 && (p + 1) % 7 != 0 && (p + 1) % 19 != 0 && (p + 1) % 23 != 0 && (p + 1) % 29 != 0

private def checkGoodRange : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 =>
    (!isGoodCand k || goodPrimes.any (· == k) || smallDivs.any (fun d => d < k && k % d == 0)) &&
      checkGoodRange (k + 1) n

private lemma checkGoodRange_ok : checkGoodRange 131 1327 = true := by decide +kernel
private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide
private lemma goodPrimes_ge157 : ∀ p ∈ goodPrimes, 157 ≤ p := by decide

private lemma checkGoodRange_sound :
    ∀ (k n p : ℕ), checkGoodRange k n = true → k ≤ p → p < k + n →
      (!isGoodCand p || goodPrimes.any (· == p) || smallDivs.any (fun d => d < p && p % d == 0)) = true
  | _, 0, _, _, h1, h2 => by omega
  | k, n + 1, p, hchk, h1, h2 => by
    unfold checkGoodRange at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases heq : p = k
    · subst heq; exact hchk.1
    · exact checkGoodRange_sound (k + 1) n p hchk.2 (by omega) (by omega)

private lemma prime_mem_goodPrimes {p : ℕ} (hp : p.Prime) (hlo : 131 ≤ p) (hhi : p < 1458)
    (hgood : isGoodCand p = true) : p ∈ goodPrimes := by
  have h := checkGoodRange_sound 131 1327 p checkGoodRange_ok hlo (by clear * - hhi; omega)
  simp only [hgood, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hmem | hdiv
  · rcases List.any_eq_true.mp hmem with ⟨q, hq_mem, hq_eq⟩
    exact (beq_iff_eq.mp hq_eq) ▸ hq_mem
  · exfalso
    rcases List.any_eq_true.mp hdiv with ⟨d, hd_mem, hd_cond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_cond
    have hd2 : 2 ≤ d := smallDivs_ge2 d hd_mem
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hd_cond.2
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private lemma prime_ge157_of_good {p : ℕ} (hp : p.Prime) (hlo : 131 ≤ p)
    (hgood : isGoodCand p = true) : 157 ≤ p := by
  by_cases hlt : p < 1458
  · exact goodPrimes_ge157 p (prime_mem_goodPrimes hp hlo hlt hgood)
  · omega

private def checkLeaf (M4 sM4 p4 : ℕ) : Bool :=
  if 2 * M4 ≤ sM4 then true
  else
    let D := 2 * M4 - sM4
    if sM4 ≤ 18 then true
    else if (sM4 - 18) % D != 0 then true
    else
      let p5 := (sM4 - 18) / D
      !(p4 < p5 && M4 * p5 < 10 ^ 21 && isGoodCand p5)

private def checkBase (B sB : ℕ) : Bool :=
  goodPrimes.all fun p1 =>
    if sB * (p1 + 1) ^ 5 ≤ 2 * B * p1 ^ 5 || 10 ^ 21 ≤ B * p1 ^ 5 then true
    else
      let M1 := B * p1
      let sM1 := sB * (p1 + 1)
      goodPrimes.all fun p2 =>
        if p2 ≤ p1 || sM1 * (p2 + 1) ^ 4 ≤ 2 * M1 * p2 ^ 4 || 10 ^ 21 ≤ M1 * p2 ^ 4 then true
        else
          let M2 := M1 * p2
          let sM2 := sM1 * (p2 + 1)
          goodPrimes.all fun p3 =>
            if p3 ≤ p2 || sM2 * (p3 + 1) ^ 3 ≤ 2 * M2 * p3 ^ 3 || 10 ^ 21 ≤ M2 * p3 ^ 3 then true
            else
              let M3 := M2 * p3
              let sM3 := sM2 * (p3 + 1)
              goodPrimes.all fun p4 =>
                if p4 ≤ p3 || sM3 * (p4 + 1) ^ 2 ≤ 2 * M3 * p4 ^ 2 || 10 ^ 21 ≤ M3 * p4 ^ 2 then true
                else checkLeaf (M3 * p4) (sM3 * (p4 + 1)) p4

private lemma checkB3111_ok : checkBase 117364653 230400000 = true := by decide +kernel
private lemma checkB4111_ok : checkBase 821552571 1613376000 = true := by decide +kernel

private lemma ratio_mono_le {p q : ℕ} (hpq : p ≤ q) : (q + 1) * p ≤ q * (p + 1) := by
  have h1 : (q + 1) * p = q * p + p := by ring
  have h2 : q * (p + 1) = q * p + q := by ring
  omega

private lemma case_B_delta18_false
    {B sB p1 p2 p3 p4 p5 : ℕ}
    (hchk : checkBase B sB = true)
    (hp1_m : p1 ∈ goodPrimes) (hp2_m : p2 ∈ goodPrimes)
    (hp3_m : p3 ∈ goodPrimes) (hp4_m : p4 ∈ goodPrimes)
    (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5)
    (hp5_good : isGoodCand p5 = true)
    (hn_lt : B * p1 * p2 * p3 * p4 * p5 < 10 ^ 21)
    (hM4_def : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B * p1 * p2 * p3 * p4))
    (hsig_eq : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B * p1 * p2 * p3 * p4 * p5) + 18) :
    False := by
  have hab : 2 * (B * p1 * p2 * p3 * p4 * p5) <
      sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    clear * - hsig_eq; omega
  have hp1_pos : 0 < p1 := by have := goodPrimes_ge157 p1 hp1_m; omega
  have hp2_pos : 0 < p2 := by clear * - hp1_pos hp12; omega
  have hp3_pos : 0 < p3 := by clear * - hp2_pos hp23; omega
  have hp4_pos : 0 < p4 := by clear * - hp3_pos hp34; omega
  have hp5_pos : 0 < p5 := by clear * - hp4_pos hp45; omega
  -- Bound for p1
  have h1_ab : 2 * B * p1 ^ 5 < sB * (p1 + 1) ^ 5 := by
    have r2 := ratio_mono_le (le_of_lt hp12)
    have r3 := ratio_mono_le (le_of_lt (lt_trans hp12 hp23))
    have r4 := ratio_mono_le (le_of_lt (lt_trans (lt_trans hp12 hp23) hp34))
    have r5 := ratio_mono_le (le_of_lt (lt_trans (lt_trans (lt_trans hp12 hp23) hp34) hp45))
    have hmul : (p2 + 1) * p1 * ((p3 + 1) * p1) * ((p4 + 1) * p1) * ((p5 + 1) * p1) ≤
        p2 * (p1 + 1) * (p3 * (p1 + 1)) * (p4 * (p1 + 1)) * (p5 * (p1 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4) r5
    have hpos : 0 < p2 * p3 * p4 * p5 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp2_pos hp3_pos) hp4_pos) hp5_pos
    have hfull : (p2 * p3 * p4 * p5) * (2 * B * p1 ^ 5) <
        (p2 * p3 * p4 * p5) * (sB * (p1 + 1) ^ 5) := by
      calc (p2 * p3 * p4 * p5) * (2 * B * p1 ^ 5)
          = 2 * (B * p1 * p2 * p3 * p4 * p5) * p1 ^ 4 := by ring
        _ < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * p1 ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos hp1_pos)
        _ = sB * (p1 + 1) * ((p2 + 1) * p1 * ((p3 + 1) * p1) * ((p4 + 1) * p1) * ((p5 + 1) * p1)) := by ring
        _ ≤ sB * (p1 + 1) * (p2 * (p1 + 1) * (p3 * (p1 + 1)) * (p4 * (p1 + 1)) * (p5 * (p1 + 1))) :=
            Nat.mul_le_mul_left _ hmul
        _ = (p2 * p3 * p4 * p5) * (sB * (p1 + 1) ^ 5) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have h1_sz : B * p1 ^ 5 < 10 ^ 21 := by
    have hle : B * p1 ^ 5 ≤ B * p1 * p2 * p3 * p4 * p5 := by
      have h2 : p1 ≤ p2 := le_of_lt hp12
      have h3 : p1 ≤ p3 := le_of_lt (lt_trans hp12 hp23)
      have h4 : p1 ≤ p4 := le_of_lt (lt_trans (lt_trans hp12 hp23) hp34)
      have h5 : p1 ≤ p5 := le_of_lt (lt_trans (lt_trans (lt_trans hp12 hp23) hp34) hp45)
      calc B * p1 ^ 5 = B * p1 * p1 * p1 * p1 * p1 := by ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hc1 := List.all_eq_true.mp hchk p1 hp1_m
  simp only [show (sB * (p1 + 1) ^ 5 ≤ 2 * B * p1 ^ 5 || 10 ^ 21 ≤ B * p1 ^ 5) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨by omega, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc1
  -- Bound for p2
  set M1 := B * p1; set sM1 := sB * (p1 + 1)
  have h2_ab : 2 * M1 * p2 ^ 4 < sM1 * (p2 + 1) ^ 4 := by
    have r3 := ratio_mono_le (le_of_lt hp23)
    have r4 := ratio_mono_le (le_of_lt (lt_trans hp23 hp34))
    have r5 := ratio_mono_le (le_of_lt (lt_trans (lt_trans hp23 hp34) hp45))
    have hmul : (p3 + 1) * p2 * ((p4 + 1) * p2) * ((p5 + 1) * p2) ≤
        p3 * (p2 + 1) * (p4 * (p2 + 1)) * (p5 * (p2 + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul r3 r4) r5
    have hpos : 0 < p3 * p4 * p5 := Nat.mul_pos (Nat.mul_pos hp3_pos hp4_pos) hp5_pos
    have hfull : (p3 * p4 * p5) * (2 * M1 * p2 ^ 4) < (p3 * p4 * p5) * (sM1 * (p2 + 1) ^ 4) := by
      calc (p3 * p4 * p5) * (2 * M1 * p2 ^ 4)
          = 2 * (B * p1 * p2 * p3 * p4 * p5) * p2 ^ 3 := by dsimp only [M1]; ring
        _ < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * p2 ^ 3 :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos hp2_pos)
        _ = sM1 * (p2 + 1) * ((p3 + 1) * p2 * ((p4 + 1) * p2) * ((p5 + 1) * p2)) := by dsimp only [sM1]; ring
        _ ≤ sM1 * (p2 + 1) * (p3 * (p2 + 1) * (p4 * (p2 + 1)) * (p5 * (p2 + 1))) := Nat.mul_le_mul_left _ hmul
        _ = (p3 * p4 * p5) * (sM1 * (p2 + 1) ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have h2_sz : M1 * p2 ^ 4 < 10 ^ 21 := by
    have hle : M1 * p2 ^ 4 ≤ B * p1 * p2 * p3 * p4 * p5 := by
      have h3 : p2 ≤ p3 := le_of_lt hp23
      have h4 : p2 ≤ p4 := le_of_lt (lt_trans hp23 hp34)
      have h5 : p2 ≤ p5 := le_of_lt (lt_trans (lt_trans hp23 hp34) hp45)
      calc M1 * p2 ^ 4 = B * p1 * p2 * p2 * p2 * p2 := by dsimp only [M1]; ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hc2 := List.all_eq_true.mp hc1 p2 hp2_m
  simp only [show (p2 ≤ p1 || sM1 * (p2 + 1) ^ 4 ≤ 2 * M1 * p2 ^ 4 || 10 ^ 21 ≤ M1 * p2 ^ 4) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc2
  -- Bound for p3
  set M2 := M1 * p2; set sM2 := sM1 * (p2 + 1)
  have h3_ab : 2 * M2 * p3 ^ 3 < sM2 * (p3 + 1) ^ 3 := by
    have r4 := ratio_mono_le (le_of_lt hp34)
    have r5 := ratio_mono_le (le_of_lt (lt_trans hp34 hp45))
    have hmul : (p4 + 1) * p3 * ((p5 + 1) * p3) ≤ p4 * (p3 + 1) * (p5 * (p3 + 1)) :=
      Nat.mul_le_mul r4 r5
    have hpos : 0 < p4 * p5 := Nat.mul_pos hp4_pos hp5_pos
    have hfull : (p4 * p5) * (2 * M2 * p3 ^ 3) < (p4 * p5) * (sM2 * (p3 + 1) ^ 3) := by
      calc (p4 * p5) * (2 * M2 * p3 ^ 3)
          = 2 * (B * p1 * p2 * p3 * p4 * p5) * p3 ^ 2 := by dsimp only [M2, M1]; ring
        _ < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * p3 ^ 2 :=
            Nat.mul_lt_mul_of_pos_right hab (Nat.pow_pos hp3_pos)
        _ = sM2 * (p3 + 1) * ((p4 + 1) * p3 * ((p5 + 1) * p3)) := by dsimp only [sM2, sM1]; ring
        _ ≤ sM2 * (p3 + 1) * (p4 * (p3 + 1) * (p5 * (p3 + 1))) := Nat.mul_le_mul_left _ hmul
        _ = (p4 * p5) * (sM2 * (p3 + 1) ^ 3) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have h3_sz : M2 * p3 ^ 3 < 10 ^ 21 := by
    have hle : M2 * p3 ^ 3 ≤ B * p1 * p2 * p3 * p4 * p5 := by
      have h4 : p3 ≤ p4 := le_of_lt hp34
      have h5 : p3 ≤ p5 := le_of_lt (lt_trans hp34 hp45)
      calc M2 * p3 ^ 3 = B * p1 * p2 * p3 * p3 * p3 := by dsimp only [M2, M1]; ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hc3 := List.all_eq_true.mp hc2 p3 hp3_m
  simp only [show (p3 ≤ p2 || sM2 * (p3 + 1) ^ 3 ≤ 2 * M2 * p3 ^ 3 || 10 ^ 21 ≤ M2 * p3 ^ 3) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc3
  -- Bound for p4
  set M3 := M2 * p3; set sM3 := sM2 * (p3 + 1)
  have h4_ab : 2 * M3 * p4 ^ 2 < sM3 * (p4 + 1) ^ 2 := by
    have r5 := ratio_mono_le (le_of_lt hp45)
    have hfull : p5 * (2 * M3 * p4 ^ 2) < p5 * (sM3 * (p4 + 1) ^ 2) := by
      calc p5 * (2 * M3 * p4 ^ 2)
          = 2 * (B * p1 * p2 * p3 * p4 * p5) * p4 := by dsimp only [M3, M2, M1]; ring
        _ < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * p4 :=
            Nat.mul_lt_mul_of_pos_right hab hp4_pos
        _ = sM3 * (p4 + 1) * ((p5 + 1) * p4) := by dsimp only [sM3, sM2, sM1]; ring
        _ ≤ sM3 * (p4 + 1) * (p5 * (p4 + 1)) := Nat.mul_le_mul_left _ r5
        _ = p5 * (sM3 * (p4 + 1) ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hfull
  have h4_sz : M3 * p4 ^ 2 < 10 ^ 21 := by
    have hle : M3 * p4 ^ 2 ≤ B * p1 * p2 * p3 * p4 * p5 := by
      calc M3 * p4 ^ 2 = B * p1 * p2 * p3 * p4 * p4 := by dsimp only [M3, M2, M1]; ring
        _ ≤ B * p1 * p2 * p3 * p4 * p5 := Nat.mul_le_mul_left _ (le_of_lt hp45)
    exact lt_of_le_of_lt hle hn_lt
  have hc4 := List.all_eq_true.mp hc3 p4 hp4_m
  simp only [show (p4 ≤ p3 || sM3 * (p4 + 1) ^ 2 ≤ 2 * M3 * p4 ^ 2 || 10 ^ 21 ≤ M3 * p4 ^ 2) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨by omega, by omega⟩, by omega⟩,
    Bool.false_eq_true, ↓reduceIte] at hc4
  -- Evaluate checkLeaf
  set M4 := M3 * p4; set sM4 := sM3 * (p4 + 1)
  have hM4_lt : sM4 < 2 * M4 := by simpa only [M4, M3, M2, M1, sM4, sM3, sM2, sM1] using hM4_def
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by clear * - hM4_lt; omega
  have hmul_eq : sM4 * (p5 + 1) = 2 * (M4 * p5) + 18 := by
    have h1 : M4 * p5 = B * p1 * p2 * p3 * p4 * p5 := rfl
    have h2 : sM4 = sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := rfl
    rw [h1, h2]; exact hsig_eq
  have hDp5 : D * p5 = sM4 - 18 ∧ 18 < sM4 := by
    have h1 : sM4 * p5 + sM4 = 2 * M4 * p5 + 18 := by
      calc sM4 * p5 + sM4 = sM4 * (p5 + 1) := by ring
        _ = 2 * (M4 * p5) + 18 := hmul_eq
        _ = 2 * M4 * p5 + 18 := by ring
    have h2 : (D + sM4) * p5 = 2 * M4 * p5 := by
      rw [Nat.sub_add_cancel (le_of_lt hM4_lt)]
    have h3 : D * p5 + sM4 * p5 = 2 * M4 * p5 := by rw [← add_mul]; exact h2
    have hDp5_pos : 0 < D * p5 := Nat.mul_pos hD_pos hp5_pos
    constructor <;> clear * - h1 h3 hDp5_pos <;> omega
  have hmod : (sM4 - 18) % D = 0 := by rw [← hDp5.1, Nat.mul_mod_right]
  have hdiv : (sM4 - 18) / D = p5 := by rw [← hDp5.1, Nat.mul_div_cancel_left p5 hD_pos]
  have hM4p5_lt : M4 * p5 < 10 ^ 21 := by
    simpa only [M4, M3, M2, M1] using hn_lt
  have hleaf_false : checkLeaf M4 sM4 p4 = false := by
    unfold checkLeaf
    rw [if_neg (by clear * - hM4_lt; omega)]
    dsimp only
    rw [if_neg (by clear * - hDp5; omega)]
    have hmod_ne : ((sM4 - 18) % (2 * M4 - sM4) != 0) = false := by
      dsimp only [D] at hmod
      simp [hmod]
    rw [if_neg (by simp [hmod_ne])]
    have hdiv' : (sM4 - 18) / (2 * M4 - sM4) = p5 := hdiv
    rw [hdiv']
    simp only [hp45, hM4p5_lt, hp5_good, decide_true, Bool.and_true, Bool.not_true]
  rw [hleaf_false] at hc4
  exact Bool.false_ne_true hc4

/- ### Part 6: Box closure and main theorem -/

private lemma box_false
    (e7 e19 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (he7 : 2 ≤ e7) (he19 : 1 ≤ e19) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge129 : 129 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hn_weird : (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Weird)
    (hdef : ∀ d ∈ (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors, d.Deficient) :
    False := by
  have hp1_ne129 : p1 ≠ 129 := fun h => by
    subst h; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 43 ≠ 1) hp1_p
  have hp1_ne130 : p1 ≠ 130 := fun h => by
    subst h; rcases hp1_odd with ⟨k, hk⟩; omega
  have hp1_lo : 131 ≤ p1 := by clear * - hp1_ge129 hp1_ne129 hp1_ne130; omega
  set n := 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have h7_lo : 49 ≤ 7 ^ e7 := le_trans (by decide : 49 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he7)
  have h19_lo : 19 ≤ 19 ^ e19 := le_pow_of_pos (by decide) he19
  have h23_lo : 23 ≤ 23 ^ e23 := le_pow_of_pos (by decide) he23
  have h29_lo : 29 ≤ 29 ^ e29 := le_pow_of_pos (by decide) he29
  have hp1_pow : 131 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 133 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 135 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 137 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 139 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  have hp1_lt570 : p1 < 570 := by
    by_contra hge
    have h1 : 570 ≤ p1 ^ a1 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
    have h2 : 570 ≤ p2 ^ a2 := le_trans (by clear * - hge hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    have h3 : 570 ≤ p3 ^ a3 := le_trans (by clear * - hge hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 570 ≤ p4 ^ a4 := le_trans (by clear * - hge hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 570 ≤ p5 ^ a5 := le_trans (by clear * - hge hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 27 * 49 * 19 * 23 * 29 * 570 * 570 * 570 * 570 * 570 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_lo) h19_lo) h23_lo) h29_lo)
        h1) h2) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 27 * 49 * 19 * 23 * 29 * 570 * 570 * 570 * 570 * 570 := by decide
    clear * - hle hbig hn_lt; omega
  have hp5_lt : p5 < 185091 := by
    by_contra hge
    have h5 : 185091 ≤ p5 ^ a5 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 27 * 49 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 185091 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_lo) h19_lo) h23_lo) h29_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) h5
    have hbig : 10 ^ 21 ≤ 27 * 49 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 185091 := by decide
    clear * - hle hbig hn_lt; omega
  have hn_gt9 : 9 < n := by
    have hle : 27 * 49 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_lo) h19_lo) h23_lo) h29_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have h9 : 9 < 27 * 49 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139 := by decide
    exact lt_of_lt_of_le h9 hle
  have hn_pos : 0 < n := by clear * - hn_gt9; omega
  -- Exact sigma(n) via coprimality
  have hcop_7 : (27 : ℕ).Coprime (7 ^ e7) := (by decide : Nat.Coprime 27 7).pow_right e7
  have hcop_19 : (27 * 7 ^ e7).Coprime (19 ^ e19) :=
    ((by decide : Nat.Coprime 27 19).mul_left ((by decide : Nat.Coprime 7 19).pow_left e7)).pow_right e19
  have hcop_23 : (27 * 7 ^ e7 * 19 ^ e19).Coprime (23 ^ e23) :=
    (((by decide : Nat.Coprime 27 23).mul_left ((by decide : Nat.Coprime 7 23).pow_left e7)).mul_left
      ((by decide : Nat.Coprime 19 23).pow_left e19)).pow_right e23
  have hcop_29 : (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23).Coprime (29 ^ e29) :=
    ((((by decide : Nat.Coprime 27 29).mul_left ((by decide : Nat.Coprime 7 29).pow_left e7)).mul_left
      ((by decide : Nat.Coprime 19 29).pow_left e19)).mul_left
      ((by decide : Nat.Coprime 23 29).pow_left e23)).pow_right e29
  have hcop_B : ∀ {q : ℕ}, q.Prime → 29 < q → (27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29).Coprime q :=
    fun {q} hqp hq29 => by
      have hc27 : (27 : ℕ).Coprime q := by
        have : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)
        simpa only [show (3 : ℕ) ^ 3 = 27 by decide] using this.pow_left 3
      have hc7 : (7 ^ e7).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).pow_left e7
      have hc19 : (19 ^ e19).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).pow_left e19
      have hc23 : (23 ^ e23).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq29; omega)).pow_left e23
      have hc29 : (29 ^ e29).Coprime q := (prime_coprime_of_lt (by decide) hqp hq29).pow_left e29
      exact (((hc27.mul_left hc7).mul_left hc19).mul_left hc23).mul_left hc29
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
  have hsig27 : ∑ d ∈ (27 : ℕ).divisors, d = 40 := by decide
  have hsign : ∑ d ∈ n.divisors, d =
      40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcop_p5, sum_divisors_mul_coprime hcop_p4,
      sum_divisors_mul_coprime hcop_p3, sum_divisors_mul_coprime hcop_p2,
      sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_29,
      sum_divisors_mul_coprime hcop_23, sum_divisors_mul_coprime hcop_19,
      sum_divisors_mul_coprime hcop_7, hsig27,
      sum_divisors_prime_pow (by decide : Nat.Prime 7),
      sum_divisors_prime_pow (by decide : Nat.Prime 19),
      sum_divisors_prime_pow (by decide : Nat.Prime 23),
      sum_divisors_prime_pow (by decide : Nat.Prime 29),
      sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p,
      sum_divisors_prime_pow hp3_p, sum_divisors_prime_pow hp4_p,
      sum_divisors_prime_pow hp5_p]
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := by
    have ha := hn_weird.1
    rw [Nat.Abundant] at ha
    have hdiv_eq : ∑ d ∈ n.divisors, d = n + ∑ d ∈ n.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hn_pos.ne', Finset.sum_cons]
    clear * - ha hdiv_eq; omega
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  -- Unconditional abundancy bound: 10 * sigma(n) < 21 * n => 10 * Delta < n
  have hDelta_lt10 : 10 * Delta < n := by
    have r7 := sigmaPE_lt_mul 7 e7 (by decide)
    have r19 := sigmaPE_lt_mul 19 e19 (by decide)
    have r23 := sigmaPE_lt_mul 23 e23 (by decide)
    have r29 := sigmaPE_lt_mul 29 e29 (by decide)
    have rp1 := sigmaPE_le_ratio (p := p1) (a := a1) (q := 131) (by decide) hp1_lo
    have rp2 := sigmaPE_le_ratio (p := p2) (a := a2) (q := 133) (by decide) (by clear * - hp1_lo hp12; omega)
    have rp3 := sigmaPE_le_ratio (p := p3) (a := a3) (q := 135) (by decide) (by clear * - hp1_lo hp12 hp23; omega)
    have rp4 := sigmaPE_le_ratio (p := p4) (a := a4) (q := 137) (by decide) (by clear * - hp1_lo hp12 hp23 hp34; omega)
    have rp5 := sigmaPE_le_ratio (p := p5) (a := a5) (q := 139) (by decide) (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r7 r19) r23) r29)
      rp1) rp2) rp3) rp4) rp5
    have h1 : (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) * (10 * ∑ d ∈ n.divisors, d) <
        (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) * (21 * n) := by
      have hc : 10 * (40 * (7 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139)) ≤
          21 * (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) := by decide
      have hmul_c := Nat.mul_le_mul_right (7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) hc
      have hmul_l := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 10 * 40 * 27)
      calc (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) * (10 * ∑ d ∈ n.divisors, d)
          = 10 * 40 * 27 * ((7 - 1) * sigmaPE 7 e7 * ((19 - 1) * sigmaPE 19 e19) *
              ((23 - 1) * sigmaPE 23 e23) * ((29 - 1) * sigmaPE 29 e29) *
              ((131 - 1) * sigmaPE p1 a1) * ((133 - 1) * sigmaPE p2 a2) *
              ((135 - 1) * sigmaPE p3 a3) * ((137 - 1) * sigmaPE p4 a4) *
              ((139 - 1) * sigmaPE p5 a5)) := by rw [hsign]; ring
        _ < 10 * 40 * 27 * (7 * 7 ^ e7 * (19 * 19 ^ e19) * (23 * 23 ^ e23) * (29 * 29 ^ e29) *
              (131 * p1 ^ a1) * (133 * p2 ^ a2) * (135 * p3 ^ a3) * (137 * p4 ^ a4) *
              (139 * p5 ^ a5)) := hmul_l
        _ = 27 * (10 * (40 * (7 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139)) *
              (7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
        _ ≤ 27 * (21 * (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) *
              (7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
            Nat.mul_le_mul_left 27 hmul_c
        _ = (6 * 18 * 22 * 28 * 130 * 132 * 134 * 136 * 138 * 27) * (21 * n) := by dsimp only [n]; ring
    have h2 : 10 * ∑ d ∈ n.divisors, d < 21 * n := Nat.lt_of_mul_lt_mul_left h1
    clear * - h2 hab_n; omega
  -- Close Delta >= 19 symbolically!
  have hDelta_lt19 : Delta < 19 := by
    by_contra hge
    obtain ⟨T, hT_sub, hT_sum⟩ := cover_full_ge_19 he7 he19 he23 he29
      hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp1_lt570
      (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
      hp5_lt ha1 (by clear * - hge; omega) hDelta_lt10
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Close Delta = 10 by {1, 9}
  have hDelta_ne10 : Delta ≠ 10 := fun h10 => by
    have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hn_gt9; omega⟩
    have h9_dvd : 9 ∣ n := ⟨3 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      dsimp only [n]; ring⟩
    have h9_mem : 9 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h9_dvd, hn_gt9⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 9} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1_mem
      · exact h9_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 9)]; exact h10.symm
  -- Congruence Delta % 4 = 2 from 8 | 40 | sigma(n) and Odd n
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_mod4 : Delta % 4 = 2 := by
    have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by clear * - h2; omega)
    have hn_odd : Odd n := by
      dsimp only [n]
      exact ((((((((Odd.mul (by decide : Odd 27) ((by decide : Odd 7).pow)).mul
        ((by decide : Odd 19).pow)).mul ((by decide : Odd 23).pow)).mul
        ((by decide : Odd 29).pow)).mul ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
        ((hodd_p hp2_p (by clear * - hp1_lo hp12; omega)).pow)).mul
        ((hodd_p hp3_p (by clear * - hp1_lo hp12 hp23; omega)).pow)).mul
        ((hodd_p hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).pow)).mul
        ((hodd_p hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).pow)
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsign]
      exact ⟨10 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq; omega
  have hDelta_pos : 0 < Delta := by clear * - hab_n; omega
  -- Helper: if q | n and q ∤ Delta then q ∤ sigma(n)
  have h19_dvd_n : 19 ∣ n := by
    rcases (dvd_pow_self 19 (by clear * - he19; omega) : 19 ∣ 19 ^ e19) with ⟨k, hk⟩
    refine ⟨27 * 7 ^ e7 * k * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h19_ndvd_sig : ¬ 19 ∣ ∑ d ∈ n.divisors, d := fun h19s => by
    rcases h19_dvd_n with ⟨kn, hkn⟩; rcases h19s with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks hDelta_pos hDelta_lt19; omega
  -- Size bound e7 <= 5, and 19 ∤ sigma(n) eliminates e7 = 2 (57) and e7 = 5 (19608) => e7 ∈ {3, 4}!
  have he7_le5 : e7 ≤ 5 := by
    by_contra hgt
    have h7 : 7 ^ 6 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 ^ 6 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7) h19_lo) h23_lo) h29_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 ^ 6 * 19 * 23 * 29 * 131 * 133 * 135 * 137 * 139 := by decide
    clear * - hle hbig hn_lt; omega
  have he7_ne2 : e7 ≠ 2 := fun h => h19_ndvd_sig (by
    rw [hsign, h]
    exact ⟨40 * 3 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
      have : sigmaPE 7 2 = 19 * 3 := by decide
      rw [this]; ring⟩)
  have he7_ne5 : e7 ≠ 5 := fun h => h19_ndvd_sig (by
    rw [hsign, h]
    exact ⟨40 * 1032 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
      have : sigmaPE 7 5 = 19 * 1032 := by decide
      rw [this]; ring⟩)
  have he7_34 : e7 = 3 ∨ e7 = 4 := by clear * - he7 he7_le5 he7_ne2 he7_ne5; omega
  have h7_ge3 : 7 ^ 3 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by clear * - he7_34; omega)
  -- With e7 >= 3, size bounds force e19 <= 2, e23 <= 2, e29 <= 2
  have he19_le2 : e19 ≤ 2 := by
    by_contra hgt
    have h19 : 19 ^ 3 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 ^ 3 * 19 ^ 3 * 23 * 29 * 131 * 133 * 135 * 137 * 139 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_ge3) h19) h23_lo) h29_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 ^ 3 * 23 * 29 * 131 * 133 * 135 * 137 * 139 := by decide
    clear * - hle hbig hn_lt; omega
  have he23_le2 : e23 ≤ 2 := by
    by_contra hgt
    have h23 : 23 ^ 3 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 ^ 3 * 19 * 23 ^ 3 * 29 * 131 * 133 * 135 * 137 * 139 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_ge3) h19_lo) h23) h29_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 * 23 ^ 3 * 29 * 131 * 133 * 135 * 137 * 139 := by decide
    clear * - hle hbig hn_lt; omega
  have he29_le2 : e29 ≤ 2 := by
    by_contra hgt
    have h29 : 29 ^ 3 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 27 * 7 ^ 3 * 19 * 23 * 29 ^ 3 * 131 * 133 * 135 * 137 * 139 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_ge3) h19_lo) h23_lo) h29)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 * 23 * 29 ^ 3 * 131 * 133 * 135 * 137 * 139 := by decide
    clear * - hle hbig hn_lt; omega
  -- Eliminate Delta ∈ {2, 14}: 3 ∤ Delta => 3 ∤ sigma(n) => e23 = 2 and e29 = 2, contradicting n < 10^21!
  have h27_dvd_n : 27 ∣ n :=
    ⟨7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have hDelta_6_18 : Delta = 6 ∨ Delta = 18 := by
    have hfour : Delta = 2 ∨ Delta = 6 ∨ Delta = 14 ∨ Delta = 18 := by
      clear * - hDelta_lt19 hDelta_mod4 hDelta_ne10; omega
    rcases hfour with h2 | h6 | h14 | h18
    · exfalso
      have h3_ndvd_sig : ¬ 3 ∣ ∑ d ∈ n.divisors, d := fun h3s => by
        rcases h27_dvd_n with ⟨kn, hkn⟩; rcases h3s with ⟨ks, hks⟩
        clear * - hsig_eq hkn hks h2; omega
      have he23_2 : e23 = 2 := by
        by_contra hne
        have h1 : e23 = 1 := by clear * - he23 he23_le2 hne; omega
        exact h3_ndvd_sig (by rw [hsign, h1]; exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 8 * sigmaPE 29 e29 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
          have : sigmaPE 23 1 = 3 * 8 := by decide
          rw [this]; ring⟩)
      have he29_2 : e29 = 2 := by
        by_contra hne
        have h1 : e29 = 1 := by clear * - he29 he29_le2 hne; omega
        exact h3_ndvd_sig (by rw [hsign, h1]; exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * 10 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
          have : sigmaPE 29 1 = 3 * 10 := by decide
          rw [this]; ring⟩)
      have hle : 27 * 7 ^ 3 * 19 * 23 ^ 2 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 ≤ n := by
        dsimp only [n]; rw [he23_2, he29_2]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right (29 ^ 2) (Nat.mul_le_mul_right (23 ^ 2)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_ge3) h19_lo)))
          hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 * 23 ^ 2 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 := by decide
      clear * - hle hbig hn_lt; omega
    · exact Or.inl h6
    · exfalso
      have h3_ndvd_sig : ¬ 3 ∣ ∑ d ∈ n.divisors, d := fun h3s => by
        rcases h27_dvd_n with ⟨kn, hkn⟩; rcases h3s with ⟨ks, hks⟩
        clear * - hsig_eq hkn hks h14; omega
      have he23_2 : e23 = 2 := by
        by_contra hne
        have h1 : e23 = 1 := by clear * - he23 he23_le2 hne; omega
        exact h3_ndvd_sig (by rw [hsign, h1]; exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 8 * sigmaPE 29 e29 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
          have : sigmaPE 23 1 = 3 * 8 := by decide
          rw [this]; ring⟩)
      have he29_2 : e29 = 2 := by
        by_contra hne
        have h1 : e29 = 1 := by clear * - he29 he29_le2 hne; omega
        exact h3_ndvd_sig (by rw [hsign, h1]; exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * 10 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
          have : sigmaPE 29 1 = 3 * 10 := by decide
          rw [this]; ring⟩)
      have hle : 27 * 7 ^ 3 * 19 * 23 ^ 2 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 ≤ n := by
        dsimp only [n]; rw [he23_2, he29_2]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right (29 ^ 2) (Nat.mul_le_mul_right (23 ^ 2)
          (Nat.mul_le_mul (Nat.mul_le_mul_left 27 h7_ge3) h19_lo)))
          hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 * 23 ^ 2 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 := by decide
      clear * - hle hbig hn_lt; omega
    · exact Or.inr h18
  -- Now Delta ∈ {6, 18}: 7 ∤ sigma(n) => e23 = 1; 27 ∤ sigma(n) => e19 = 1!
  have h7_dvd_n : 7 ∣ n := by
    rcases (dvd_pow_self 7 (by clear * - he7; omega) : 7 ∣ 7 ^ e7) with ⟨k, hk⟩
    refine ⟨27 * k * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h7_ndvd_sig : ¬ 7 ∣ ∑ d ∈ n.divisors, d := fun h7s => by
    rcases h7_dvd_n with ⟨kn, hkn⟩; rcases h7s with ⟨ks, hks⟩
    rcases hDelta_6_18 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h23_dvd_n : 23 ∣ n := by
    rcases (dvd_pow_self 23 (by clear * - he23; omega) : 23 ∣ 23 ^ e23) with ⟨k, hk⟩
    refine ⟨27 * 7 ^ e7 * 19 ^ e19 * k * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h23_ndvd_sig : ¬ 23 ∣ ∑ d ∈ n.divisors, d := fun h23s => by
    rcases h23_dvd_n with ⟨kn, hkn⟩; rcases h23s with ⟨ks, hks⟩
    rcases hDelta_6_18 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h29_dvd_n : 29 ∣ n := by
    rcases (dvd_pow_self 29 (by clear * - he29; omega) : 29 ∣ 29 ^ e29) with ⟨k, hk⟩
    refine ⟨27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h29_ndvd_sig : ¬ 29 ∣ ∑ d ∈ n.divisors, d := fun h29s => by
    rcases h29_dvd_n with ⟨kn, hkn⟩; rcases h29s with ⟨ks, hks⟩
    rcases hDelta_6_18 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h27_ndvd_sig : ¬ 27 ∣ ∑ d ∈ n.divisors, d := fun h27s => by
    rcases h27_dvd_n with ⟨kn, hkn⟩; rcases h27s with ⟨ks, hks⟩
    rcases hDelta_6_18 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have he23_eq1 : e23 = 1 := by
    by_contra hne
    have h2 : e23 = 2 := by clear * - he23 he23_le2 hne; omega
    exact h7_ndvd_sig (by rw [hsign, h2]; exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 79 * sigmaPE 29 e29 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
      have : sigmaPE 23 2 = 7 * 79 := by decide
      rw [this]; ring⟩)
  have he19_eq1 : e19 = 1 := by
    by_contra hne
    have h2 : e19 = 2 := by clear * - he19 he19_le2 hne; omega
    by_cases he29_2 : e29 = 2
    · have hle : 27 * 7 ^ 3 * 19 ^ 2 * 23 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 ≤ n := by
        dsimp only [n]; rw [h2, he23_eq1, he29_2]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right (29 ^ 2) (Nat.mul_le_mul_right (23 ^ 1)
          (Nat.mul_le_mul_right (19 ^ 2) (Nat.mul_le_mul_left 27 h7_ge3))))
          hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      have hbig : 10 ^ 21 ≤ 27 * 7 ^ 3 * 19 ^ 2 * 23 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 := by decide
      clear * - hle hbig hn_lt; omega
    · have he29_1 : e29 = 1 := by clear * - he29 he29_le2 he29_2; omega
      exact h27_ndvd_sig (by
        rw [hsign, h2, he23_eq1, he29_1]
        exact ⟨40 * sigmaPE 7 e7 * 127 * 8 * 10 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
          have h1 : sigmaPE 19 2 = 3 * 127 := by decide
          have h2' : sigmaPE 23 1 = 3 * 8 := by decide
          have h3 : sigmaPE 29 1 = 3 * 10 := by decide
          rw [h1, h2', h3]; ring⟩)
  -- Split on e29 = 2 vs e29 = 1
  by_cases he29_2 : e29 = 2
  · -- Case (3, 1, 1, 2): e7 must be 3, all a_i = 1, closed symbolically by AM-GM!
    have he7_3 : e7 = 3 := by
      rcases he7_34 with h3 | h4
      · exact h3
      · exfalso
        have hle : 27 * 7 ^ 4 * 19 * 23 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 ≤ n := by
          dsimp only [n]; rw [h4, he19_eq1, he23_eq1, he29_2]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (le_of_eq (by ring)) hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
        have hbig : 10 ^ 21 ≤ 27 * 7 ^ 4 * 19 * 23 * 29 ^ 2 * 131 * 133 * 135 * 137 * 139 := by decide
        clear * - hle hbig hn_lt; omega
    have hno_sq : ∀ {k : ℕ}, 131 ^ 6 ≤ k →
        3403574937 * k < 10 ^ 21 → False := fun {k} hk hlt => by
      have h1 : 3403574937 * 131 ^ 6 ≤ 3403574937 * k := Nat.mul_le_mul_left _ hk
      have h2 : 10 ^ 21 ≤ 3403574937 * 131 ^ 6 := by decide
      clear * - h1 h2 hlt; omega
    have h1_131 : 131 ≤ p1 ^ a1 := hp1_pow
    have h2_131 : 131 ≤ p2 ^ a2 := le_trans (by decide) hp2_pow
    have h3_131 : 131 ≤ p3 ^ a3 := le_trans (by decide) hp3_pow
    have h4_131 : 131 ≤ p4 ^ a4 := le_trans (by decide) hp4_pow
    have h5_131 : 131 ≤ p5 ^ a5 := le_trans (by decide) hp5_pow
    have hn_3112 : n = 3403574937 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
      dsimp only [n]; rw [he7_3, he19_eq1, he23_eq1, he29_2]; ring
    have ha1_1 : a1 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by clear * - hp1_lo; omega) (by clear * - ha1 hne; omega))
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq h2_131) h3_131) h4_131) h5_131
      have heq : 131 ^ 2 * 131 * 131 * 131 * 131 = 131 ^ 6 := by decide
      rw [heq] at hle; exact hno_sq hle (by rw [← hn_3112]; exact hn_lt)
    have ha2_1 : a2 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12; omega) (by clear * - ha2 hne; omega))
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_131 hsq) h3_131) h4_131) h5_131
      have heq : 131 * 131 ^ 2 * 131 * 131 * 131 = 131 ^ 6 := by decide
      rw [heq] at hle; exact hno_sq hle (by rw [← hn_3112]; exact hn_lt)
    have ha3_1 : a3 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23; omega) (by clear * - ha3 hne; omega))
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_131 h2_131) hsq) h4_131) h5_131
      have heq : 131 * 131 * 131 ^ 2 * 131 * 131 = 131 ^ 6 := by decide
      rw [heq] at hle; exact hno_sq hle (by rw [← hn_3112]; exact hn_lt)
    have ha4_1 : a4 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - ha4 hne; omega))
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_131 h2_131) h3_131) hsq) h5_131
      have heq : 131 * 131 * 131 * 131 ^ 2 * 131 = 131 ^ 6 := by decide
      rw [heq] at hle; exact hno_sq hle (by rw [← hn_3112]; exact hn_lt)
    have ha5_1 : a5 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p5 ^ a5 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - ha5 hne; omega))
      have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_131 h2_131) h3_131) h4_131) hsq
      have heq : 131 * 131 * 131 * 131 * 131 ^ 2 = 131 ^ 6 := by decide
      rw [heq] at hle; exact hno_sq hle (by rw [← hn_3112]; exact hn_lt)
    -- M4 = 3403574937 * p1 * p2 * p3 * p4 is a proper divisor of n => Deficient!
    set M4 := 3403574937 * p1 * p2 * p3 * p4
    have hM4_eq : M4 = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      dsimp only [M4]; rw [he7_3, he19_eq1, he23_eq1, he29_2, ha1_1, ha2_1, ha3_1, ha4_1]; ring
    have hM4_prop : M4 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      have hn_eq_M4p5 : n = M4 * p5 := by rw [hn_3112, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; dsimp only [M4]; ring
      refine ⟨⟨p5, hn_eq_M4p5⟩, ?_⟩
      rw [hn_eq_M4p5]
      have hM4_pos : 0 < M4 := by
        have h1 : 0 < p1 := by clear * - hp1_lo; omega
        have h2 : 0 < p2 := by clear * - h1 hp12; omega
        have h3 : 0 < p3 := by clear * - h2 hp23; omega
        have h4 : 0 < p4 := by clear * - h3 hp34; omega
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) h3) h4
      exact lt_mul_of_one_lt_right hM4_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)
    have hM4_def_raw := hdef M4 hM4_prop
    rw [Nat.Deficient] at hM4_def_raw
    have hM4_pos : 0 < M4 := by
      have h1 : 0 < p1 := by clear * - hp1_lo; omega
      have h2 : 0 < p2 := by clear * - h1 hp12; omega
      have h3 : 0 < p3 := by clear * - h2 hp23; omega
      have h4 : 0 < p4 := by clear * - h3 hp34; omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) h3) h4
    have hsigM4 : ∑ d ∈ M4.divisors, d = 6689280000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      rw [hM4_eq, sum_divisors_mul_coprime hcop_p4, sum_divisors_mul_coprime hcop_p3,
        sum_divisors_mul_coprime hcop_p2, sum_divisors_mul_coprime hcop_p1,
        sum_divisors_mul_coprime hcop_29, sum_divisors_mul_coprime hcop_23,
        sum_divisors_mul_coprime hcop_19, sum_divisors_mul_coprime hcop_7, hsig27,
        sum_divisors_prime_pow (by decide : Nat.Prime 7),
        sum_divisors_prime_pow (by decide : Nat.Prime 19),
        sum_divisors_prime_pow (by decide : Nat.Prime 23),
        sum_divisors_prime_pow (by decide : Nat.Prime 29),
        sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p,
        sum_divisors_prime_pow hp3_p, sum_divisors_prime_pow hp4_p,
        he7_3, he19_eq1, he23_eq1, he29_2, ha1_1, ha2_1, ha3_1, ha4_1]
      have h1 : 40 * sigmaPE 7 3 * sigmaPE 19 1 * sigmaPE 23 1 * sigmaPE 29 2 = 6689280000 := by decide
      have hs1 : sigmaPE p1 1 = 1 + p1 := by simp [sigmaPE]
      have hs2 : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
      have hs3 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
      have hs4 : sigmaPE p4 1 = 1 + p4 := by simp [sigmaPE]
      rw [h1, hs1, hs2, hs3, hs4]; ring
    have hM4_div_eq : ∑ d ∈ M4.divisors, d = M4 + ∑ d ∈ M4.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hM4_pos.ne', Finset.sum_cons]
    have hM4_lt : 6689280000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * M4 := by
      rw [← hsigM4, hM4_div_eq]; clear * - hM4_def_raw; omega
    have hn_lt' : 3403574937 * p1 * p2 * p3 * p4 * p5 < 10 ^ 21 := by
      have : 3403574937 * p1 * p2 * p3 * p4 * p5 = n := by
        rw [hn_3112, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; ring
      rw [this]; exact hn_lt
    exact case_3112_false (by clear * - hp1_lo; omega)
      (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
      hn_lt' hM4_lt
  · -- Case e29 = 1: (3, 1, 1, 1) or (4, 1, 1, 1)!
    have he29_eq1 : e29 = 1 := by clear * - he29 he29_le2 he29_2; omega
    -- 9 | sigma(n) from sigma(23)=24 and sigma(29)=30 => Delta != 6 => Delta = 18!
    have hDelta_eq18 : Delta = 18 := by
      rcases hDelta_6_18 with h6 | h18
      · exfalso
        have h9_sig : 9 ∣ ∑ d ∈ n.divisors, d := by
          rw [hsign, he23_eq1, he29_eq1]
          exact ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 8 * 10 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by
            have h1 : sigmaPE 23 1 = 3 * 8 := by decide
            have h2 : sigmaPE 29 1 = 3 * 10 := by decide
            rw [h1, h2]; ring⟩
        rcases h27_dvd_n with ⟨kn, hkn⟩; rcases h9_sig with ⟨ks, hks⟩
        clear * - hsig_eq hkn hks h6; omega
      · exact h18
    -- Since 9 | sB and 27 ∤ sigma(n), NO tail sigmaPE can be divisible by 3, 7, 19, 23, or 29!
    have htail_ndvd3 : ∀ {s : ℕ}, (s ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) →
        ¬ 3 ∣ s := fun {s} hs h3 => by
      rcases hs with ⟨k, hk⟩; rcases h3 with ⟨m, hm⟩
      exact h27_ndvd_sig (by
        rw [hsign, he23_eq1, he29_eq1]
        have h1 : sigmaPE 23 1 = 3 * 8 := by decide
        have h2 : sigmaPE 29 1 = 3 * 10 := by decide
        refine ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 8 * 10 * m * k, ?_⟩
        calc 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 1 * sigmaPE 29 1 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
            = 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * (3 * 8) * (3 * 10) *
              (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by rw [h1, h2]; ring
          _ = 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * (3 * 8) * (3 * 10) * (3 * m * k) := by rw [hk, hm]
          _ = 27 * (40 * sigmaPE 7 e7 * sigmaPE 19 e19 * 8 * 10 * m * k) := by ring)
    have htail_good_of_a1 : ∀ {p a : ℕ}, p.Prime → 131 ≤ p → a = 1 →
        (sigmaPE p a ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) →
        isGoodCand p = true := fun {p a} _ _ ha hdvd => by
      have hsig_eq_p1 : sigmaPE p a = p + 1 := by rw [ha]; simp [sigmaPE, add_comm]
      have hnd3 : ¬ 3 ∣ p + 1 := fun h => htail_ndvd3 hdvd (by rwa [hsig_eq_p1])
      have hdvd_sig : p + 1 ∣ ∑ d ∈ n.divisors, d := by
        rw [hsign]
        rcases hdvd with ⟨k, hk⟩
        refine ⟨40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * k, ?_⟩
        calc 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
            = 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
              (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by ring
          _ = 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * (sigmaPE p a * k) := by rw [hk]
          _ = (p + 1) * (40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 * k) := by rw [hsig_eq_p1]; ring
      have hnd7 : ¬ 7 ∣ p + 1 := fun h => h7_ndvd_sig (dvd_trans h hdvd_sig)
      have hnd19 : ¬ 19 ∣ p + 1 := fun h => h19_ndvd_sig (dvd_trans h hdvd_sig)
      have hnd23 : ¬ 23 ∣ p + 1 := fun h => h23_ndvd_sig (dvd_trans h hdvd_sig)
      have hnd29 : ¬ 29 ∣ p + 1 := fun h => h29_ndvd_sig (dvd_trans h hdvd_sig)
      unfold isGoodCand
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨⟨⟨fun h => hnd3 (Nat.dvd_of_mod_eq_zero h), fun h => hnd7 (Nat.dvd_of_mod_eq_zero h)⟩,
        fun h => hnd19 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => hnd23 (Nat.dvd_of_mod_eq_zero h)⟩,
        fun h => hnd29 (Nat.dvd_of_mod_eq_zero h)⟩
    have hpow_ge157 : ∀ {p a : ℕ}, p.Prime → 131 ≤ p → 1 ≤ a →
        (sigmaPE p a ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) →
        157 ≤ p ^ a := fun {p a} hp hlo ha hdvd => by
      by_cases ha1' : a = 1
      · have hg := htail_good_of_a1 hp hlo ha1' hdvd
        rw [ha1', pow_one]; exact prime_ge157_of_good hp hlo hg
      · have hsq : 131 ^ 2 ≤ p ^ a := le_trans (Nat.pow_le_pow_left hlo 2) (Nat.pow_le_pow_right (by clear * - hlo; omega) (by clear * - ha ha1'; omega))
        clear * - hsq; omega
    have h1_157 : 157 ≤ p1 ^ a1 := hpow_ge157 hp1_p hp1_lo ha1
      ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have h2_157 : 157 ≤ p2 ^ a2 := hpow_ge157 hp2_p (by clear * - hp1_lo hp12; omega) ha2
      ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have h3_157 : 157 ≤ p3 ^ a3 := hpow_ge157 hp3_p (by clear * - hp1_lo hp12 hp23; omega) ha3
      ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have h4_157 : 157 ≤ p4 ^ a4 := hpow_ge157 hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4
      ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
    have h5_157 : 157 ≤ p5 ^ a5 := hpow_ge157 hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5
      ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
    -- Since B3111 * 131^2 * 157^4 >= 10^21, ALL a_i = 1!
    have hB_ge3111 : 117364653 ≤ 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 := by
      rw [he19_eq1, he23_eq1, he29_eq1]
      have h1 : 27 * 7 ^ 3 * 19 ^ 1 * 23 ^ 1 * 29 ^ 1 = 117364653 := by decide
      rw [← h1]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 h7_ge3)))
    have hno_sq2 : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≥ 10 ^ 21 := by decide
    have ha1_1 : a1 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by clear * - hp1_lo; omega) (by clear * - ha1 hne; omega))
      have hle : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq h2_157) h3_157) h4_157) h5_157
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq] at hfull; exact hfull
      clear * - hle hno_sq2 hn_lt; omega
    have ha2_1 : a2 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12; omega) (by clear * - ha2 hne; omega))
      have hle : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_157 hsq) h3_157) h4_157) h5_157
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq1 : 157 * 131 ^ 2 * 157 * 157 * 157 = 131 ^ 2 * 157 * 157 * 157 * 157 := by ring
        have heq2 : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq1, heq2] at hfull; exact hfull
      clear * - hle hno_sq2 hn_lt; omega
    have ha3_1 : a3 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23; omega) (by clear * - ha3 hne; omega))
      have hle : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_157 h2_157) hsq) h4_157) h5_157
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq1 : 157 * 157 * 131 ^ 2 * 157 * 157 = 131 ^ 2 * 157 * 157 * 157 * 157 := by ring
        have heq2 : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq1, heq2] at hfull; exact hfull
      clear * - hle hno_sq2 hn_lt; omega
    have ha4_1 : a4 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - ha4 hne; omega))
      have hle : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_157 h2_157) h3_157) hsq) h5_157
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq1 : 157 * 157 * 157 * 131 ^ 2 * 157 = 131 ^ 2 * 157 * 157 * 157 * 157 := by ring
        have heq2 : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq1, heq2] at hfull; exact hfull
      clear * - hle hno_sq2 hn_lt; omega
    have ha5_1 : a5 = 1 := by
      by_contra hne
      have hsq : 131 ^ 2 ≤ p5 ^ a5 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - ha5 hne; omega))
      have hle : 117364653 * (131 ^ 2 * 157 * 157 * 157 * 157) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_157 h2_157) h3_157) h4_157) hsq
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq1 : 157 * 157 * 157 * 157 * 131 ^ 2 = 131 ^ 2 * 157 * 157 * 157 * 157 := by ring
        have heq2 : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq1, heq2] at hfull; exact hfull
      clear * - hle hno_sq2 hn_lt; omega
    -- All five primes are good; p4 < 1458 unconditionally!
    have hg1 : isGoodCand p1 = true := htail_good_of_a1 hp1_p hp1_lo ha1_1 ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have hg2 : isGoodCand p2 = true := htail_good_of_a1 hp2_p (by clear * - hp1_lo hp12; omega) ha2_1 ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have hg3 : isGoodCand p3 = true := htail_good_of_a1 hp3_p (by clear * - hp1_lo hp12 hp23; omega) ha3_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    have hg4 : isGoodCand p4 = true := htail_good_of_a1 hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
    have hg5 : isGoodCand p5 = true := htail_good_of_a1 hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
    have hp1_157 : 157 ≤ p1 := by simpa [ha1_1] using h1_157
    have hp4_lt1458 : p4 < 1458 := by
      by_contra hge
      have h2' : 159 ≤ p2 ^ a2 := by rw [ha2_1, pow_one]; clear * - hp1_157 hp12; omega
      have h3' : 161 ≤ p3 ^ a3 := by rw [ha3_1, pow_one]; clear * - hp1_157 hp12 hp23; omega
      have h4' : 1458 ≤ p4 ^ a4 := by rw [ha4_1, pow_one]; clear * - hge; omega
      have h5' : 1458 ≤ p5 ^ a5 := by rw [ha5_1, pow_one]; clear * - hge hp45; omega
      have hle : 117364653 * (157 * 159 * 161 * 1458 * 1458) ≤ n := by
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_157 h2') h3') h4') h5'
        have hfull := Nat.mul_le_mul hB_ge3111 hmul
        have heq : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
        rw [heq] at hfull; exact hfull
      have hbig : 10 ^ 21 ≤ 117364653 * (157 * 159 * 161 * 1458 * 1458) := by decide
      clear * - hle hbig hn_lt; omega
    have hp1_m : p1 ∈ goodPrimes := prime_mem_goodPrimes hp1_p hp1_lo (by clear * - hp12 hp23 hp34 hp4_lt1458; omega) hg1
    have hp2_m : p2 ∈ goodPrimes := prime_mem_goodPrimes hp2_p (by clear * - hp1_lo hp12; omega) (by clear * - hp23 hp34 hp4_lt1458; omega) hg2
    have hp3_m : p3 ∈ goodPrimes := prime_mem_goodPrimes hp3_p (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hp34 hp4_lt1458; omega) hg3
    have hp4_m : p4 ∈ goodPrimes := prime_mem_goodPrimes hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega) hp4_lt1458 hg4
    -- Proper-divisor deficiency of M4 = B * p1 * p2 * p3 * p4
    set M4 := 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    have hM4_pos : 0 < M4 := by
      have hB_pos : 0 < 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 := by clear * - hB_ge3111; omega
      have h1 : 0 < p1 ^ a1 := by clear * - h1_157; omega
      have h2 : 0 < p2 ^ a2 := by clear * - h2_157; omega
      have h3 : 0 < p3 ^ a3 := by clear * - h3_157; omega
      have h4 : 0 < p4 ^ a4 := by clear * - h4_157; omega
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos h1) h2) h3) h4
    have hM4_prop : M4 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨p5 ^ a5, rfl⟩, ?_⟩
      have : n = M4 * p5 ^ a5 := rfl
      rw [this]; exact lt_mul_of_one_lt_right hM4_pos (by clear * - h5_157; omega)
    have hM4_def_raw := hdef M4 hM4_prop
    rw [Nat.Deficient] at hM4_def_raw
    have hM4_div_eq : ∑ d ∈ M4.divisors, d = M4 + ∑ d ∈ M4.properDivisors, d := by
      rw [← Nat.cons_self_properDivisors hM4_pos.ne', Finset.sum_cons]
    have hM4_sig_lt : ∑ d ∈ M4.divisors, d < 2 * M4 := by rw [hM4_div_eq]; clear * - hM4_def_raw; omega
    have hsigM4_gen : ∑ d ∈ M4.divisors, d =
        40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 *
          (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      dsimp only [M4]
      rw [sum_divisors_mul_coprime hcop_p4, sum_divisors_mul_coprime hcop_p3,
        sum_divisors_mul_coprime hcop_p2, sum_divisors_mul_coprime hcop_p1,
        sum_divisors_mul_coprime hcop_29, sum_divisors_mul_coprime hcop_23,
        sum_divisors_mul_coprime hcop_19, sum_divisors_mul_coprime hcop_7, hsig27,
        sum_divisors_prime_pow (by decide : Nat.Prime 7),
        sum_divisors_prime_pow (by decide : Nat.Prime 19),
        sum_divisors_prime_pow (by decide : Nat.Prime 23),
        sum_divisors_prime_pow (by decide : Nat.Prime 29),
        sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p,
        sum_divisors_prime_pow hp3_p, sum_divisors_prime_pow hp4_p,
        ha1_1, ha2_1, ha3_1, ha4_1]
      have hs1 : sigmaPE p1 1 = 1 + p1 := by simp [sigmaPE]
      have hs2 : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
      have hs3 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
      have hs4 : sigmaPE p4 1 = 1 + p4 := by simp [sigmaPE]
      rw [hs1, hs2, hs3, hs4]; ring
    have hs1 : sigmaPE p1 1 = 1 + p1 := by simp [sigmaPE]
    have hs2 : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
    have hs3 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
    have hs4 : sigmaPE p4 1 = 1 + p4 := by simp [sigmaPE]
    have hs5 : sigmaPE p5 1 = 1 + p5 := by simp [sigmaPE]
    rcases he7_34 with he7_3 | he7_4
    · -- Base (3, 1, 1, 1)
      have hB_eq : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 = 117364653 := by
        rw [he7_3, he19_eq1, he23_eq1, he29_eq1]; decide
      have hsB_eq : 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 = 230400000 := by
        rw [he7_3, he19_eq1, he23_eq1, he29_eq1]; decide
      have hn_eq : n = 117364653 * p1 * p2 * p3 * p4 * p5 := by
        dsimp only [n]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; ring
      have hM4_eq' : M4 = 117364653 * p1 * p2 * p3 * p4 := by
        dsimp only [M4]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1]; ring
      have hsig_eq' : 230400000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (117364653 * p1 * p2 * p3 * p4 * p5) + 18 := by
        rw [← hn_eq, ← hDelta_eq18, ← hsig_eq, hsign, hsB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1,
          hs1, hs2, hs3, hs4, hs5]; ring
      exact case_B_delta18_false checkB3111_ok hp1_m hp2_m hp3_m hp4_m
        (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
        hg5 (by rw [← hn_eq]; exact hn_lt)
        (by rw [← hM4_eq', ← hsB_eq, ← hsigM4_gen]; exact hM4_sig_lt) hsig_eq'
    · -- Base (4, 1, 1, 1)
      have hB_eq : 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 = 821552571 := by
        rw [he7_4, he19_eq1, he23_eq1, he29_eq1]; decide
      have hsB_eq : 40 * sigmaPE 7 e7 * sigmaPE 19 e19 * sigmaPE 23 e23 * sigmaPE 29 e29 = 1613376000 := by
        rw [he7_4, he19_eq1, he23_eq1, he29_eq1]; decide
      have hn_eq : n = 821552571 * p1 * p2 * p3 * p4 * p5 := by
        dsimp only [n]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; ring
      have hM4_eq' : M4 = 821552571 * p1 * p2 * p3 * p4 := by
        dsimp only [M4]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1]; ring
      have hsig_eq' : 1613376000 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (821552571 * p1 * p2 * p3 * p4 * p5) + 18 := by
        rw [← hn_eq, ← hDelta_eq18, ← hsig_eq, hsign, hsB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1,
          hs1, hs2, hs3, hs4, hs5]; ring
      exact case_B_delta18_false checkB4111_ok hp1_m hp2_m hp3_m hp4_m
        (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
        hg5 (by rw [← hn_eq]; exact hn_lt)
        (by rw [← hM4_eq', ← hsB_eq, ← hsigM4_gen]; exact hM4_sig_lt) hsig_eq'

end Erdos470Cutoff129H2Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q19, e19⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q23, e23⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q29, e29⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq7, he7, _⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq19, he19, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq23, he23, _⟩, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq29, he29, _⟩, _⟩
    dsimp only at hq3 he3_eq hq7 he7 hq19 he19 hq23 he23 hq29 he29
    have he3 : e3 = 3 := (he3_eq rfl).symm
    subst hq3; subst he3; subst hq7; subst hq19; subst hq23; subst hq29
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩; · simp at hys_len
    rcases ys5 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge129, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4,
        hp45, _, hp5_p, _, ha5, _⟩
      have hprod :
          n = 27 * 7 ^ e7 * 19 ^ e19 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      rw [hprod] at hn_lt hn_weird hdef
      exact Erdos470Cutoff129H2Proof.box_false e7 e19 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
        he7 he19 he23 he29 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge129 hp1_odd hp12 hp23 hp34 hp45
        ha1 ha2 ha3 ha4 ha5 hn_lt hn_weird hdef
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
