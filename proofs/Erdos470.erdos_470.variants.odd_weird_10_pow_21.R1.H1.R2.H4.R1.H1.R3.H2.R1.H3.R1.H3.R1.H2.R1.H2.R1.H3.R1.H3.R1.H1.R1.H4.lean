import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4`

Closes `[(3, 2, true), (7, 1, true), (11, 1, false), (23, 1, false), (31, 1, false)]` with cutoff `115`,
`5` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `834016ccf56551c5b13718ad0943fa627b7f4f18`
  (blob `def435c278a7c0b8fc3bce06dae2816875837925`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`), fixed-divisor and symbolic
  prime-power lifting (`cover_pow_fixed`, `cover_pow_self`), and pure-`Nat` `decide +kernel`
  low-excess certificate framework, formalized by Math Neon 3 for `@bdolan02`.

## Proof Structure
1. Composites `115, 117, 119, 121, 123, 125` and odd prime `p₁` force `127 ≤ p₁`, `129 ≤ p₂`,
   `131 ≤ p₃`, `133 ≤ p₄`, `135 ≤ p₅`. Size `n < 10 ^ 21` gives pure size caps `p₁ < 1153`,
   `p₂ < 1998`, `p₃ < 4981`, `p₄ < 30713`, `p₅ < 7090239`, and unconditional abundancy gives
   `10 * σ(n) < 21 * n` (`10 * Δ < n`).
2. Certified 23-divisor seed `listM23` for `9 * 7 * 11 * 23 = 15939` (`S = 14013`, `[7, 14006]`)
   directly closes `7 ≤ Δ ≤ 14006`. Lifting at `L = 50` across `31 ^ e31` (`cover_pow_self`),
   `11 ^ (e11 - 1)` and `23 ^ (e23 - 1)` (`cover_pow_fixed` with 13/16-divisor sets `listF11`,
   `listF23`), and `p₁ ^ a₁ .. p₅ ^ a₅` (`cover_pow_self`) closes all `Δ ≥ 50` symbolically.
3. For `Δ < 7`: `8 ∣ σ(7) = 8 ∣ σ(n)` + `Odd n` forces `Δ ∈ {2, 6}`. Size `n < 10 ^ 21` forces
   `e11 ≤ 5`, `e23 ≤ 4`, `e31 ≤ 4`, and `9, 7, 11, 23, 31 ∤ σ(n)`. A certified check over all 80
   triples `(e11, e23, e31) ∈ [1..5] × [1..4] × [1..4]` eliminates 78 triples, leaving only
   `(1, 4, 1)` and `(4, 1, 1)`.
4. Both surviving bases satisfy `3 ∣ sB` (killing `Δ = 2`, leaving `Δ = 6`), `B * 127 ^ 6 ≥ 10 ^ 21`
   (forcing `a₁ = a₂ = a₃ = a₄ = a₅ = 1`), and `p₁ < p₂ < p₃ < p₄ < 842` in the 39-element certified
   `goodPrimes` list (`3, 7, 11, 23, 31 ∤ p + 1`, certified via 10 `smallDivs`). `checkB141_ok`
   (`16` leaves) and `checkB411_ok` (`630` leaves) close all `646` leaves with `0` hits via `decide +kernel`.
-/

namespace Erdos470Cutoff115H4Proof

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

/- Certified seed `listM23` for `9 * 7 * 11 * 23 = 15939` and `q`-free lifting sets `F11`, `F23` -/

private def listM23 : List ℕ :=
  [5313, 2277, 1771, 1449, 759, 693, 483, 253, 231, 207, 161, 99, 77, 69, 63, 33, 23, 21, 11, 9, 7, 3, 1]

private lemma listM23_nodup : listM23.Nodup := by decide
private lemma listM23_sub : ∀ d ∈ listM23, d ∣ 15939 ∧ d < 15939 := by decide
private lemma listM23_sum : listM23.sum = 14013 := by decide
private lemma listM23_iv : (7, 14006) ∈ subsetSumIvs listM23 := by decide +kernel

private def listF11 : List ℕ := [217, 207, 161, 93, 69, 63, 31, 23, 21, 9, 7, 3, 1]
private lemma listF11_nodup : listF11.Nodup := by decide
private lemma listF11_sub : ∀ d ∈ listF11, d ∣ 44919 ∧ d < 44919 ∧ ¬ 11 ∣ d := by decide
private lemma listF11_sum : listF11.sum = 905 := by decide
private lemma listF11_iv : (50, 855) ∈ subsetSumIvs listF11 := by decide +kernel

private def listF23 : List ℕ := [341, 279, 231, 217, 99, 93, 77, 63, 33, 31, 21, 11, 9, 7, 3, 1]
private lemma listF23_nodup : listF23.Nodup := by decide
private lemma listF23_sub : ∀ d ∈ listF23, d ∣ 21483 ∧ d < 21483 ∧ ¬ 23 ∣ d := by decide
private lemma listF23_sum : listF23.sum = 1516 := by decide
private lemma listF23_iv : (27, 1489) ∈ subsetSumIvs listF23 := by decide +kernel

/- ### Part 3: Symbolic interval lifting (`L = 50`) -/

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
    (hq : 2 ≤ q) (hm : 15939 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 50 + q * 50 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ D, d) - 50 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 50 ≤ t → t ≤ (∑ d ∈ D', d) - 50 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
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
    have hDr_2L : 2 * 50 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 50) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_pow_fixed {m q : ℕ} {D F : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 15939 ≤ m)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ D, d) - 50 → ∃ T ⊆ D, ∑ d ∈ T, d = t)
    (hF_sub : ∀ d ∈ F, d ∣ m ∧ d < m ∧ ¬ q ∣ d)
    (hstep : 2 * 50 + q * 50 ≤ (∑ d ∈ F, d) + 1)
    (hF_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ F, d) - 50 → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 50 ≤ t → t ≤ (∑ d ∈ D', d) - 50 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 50 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ F, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hF_sub d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 50) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hF_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ F, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_full_ge_7
    {e11 e23 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 127 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1_hi : p1 < 1153) (hp2_hi : p2 < 1998) (hp3_hi : p3 < 4981) (hp4_hi : p4 < 30713) (hp5_hi : p5 < 7090239)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    {Delta : ℕ} (hDelta_ge : 7 ≤ Delta)
    (hDelta_lt : 10 * Delta < 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :
    ∃ T ⊆ (9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      ∑ d ∈ T, d = Delta := by
  set n := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hM23_dvd_n : 15939 ∣ n := by
    rcases (dvd_pow_self 11 (by clear * - he11; omega) : 11 ∣ 11 ^ e11) with ⟨k11, hk11⟩
    rcases (dvd_pow_self 23 (by clear * - he23; omega) : 23 ∣ 23 ^ e23) with ⟨k23, hk23⟩
    refine ⟨k11 * k23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk11, hk23]; ring
  have hM23_lt_n : 15939 < n := by
    have h11 : 11 ≤ 11 ^ e11 := le_pow_of_pos (by decide) he11
    have h23 : 23 ≤ 23 ^ e23 := le_pow_of_pos (by decide) he23
    have h31 : 31 ≤ 31 ^ e31 := le_pow_of_pos (by decide) he31
    have hp1_1 : 1 ≤ p1 ^ a1 := Nat.pos_of_ne_zero (pow_ne_zero a1 (by clear * - hp1_lo; omega))
    have hp2_1 : 1 ≤ p2 ^ a2 := Nat.pos_of_ne_zero (pow_ne_zero a2 (by clear * - hp1_lo hp12; omega))
    have hp3_1 : 1 ≤ p3 ^ a3 := Nat.pos_of_ne_zero (pow_ne_zero a3 (by clear * - hp1_lo hp12 hp23; omega))
    have hp4_1 : 1 ≤ p4 ^ a4 := Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))
    have hp5_1 : 1 ≤ p5 ^ a5 := Nat.pos_of_ne_zero (pow_ne_zero a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega))
    have hle : 9 * 7 * 11 * 23 * 31 * 1 * 1 * 1 * 1 * 1 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11) h23) h31)
        hp1_1) hp2_1) hp3_1) hp4_1) hp5_1
    have hlt : 15939 < 9 * 7 * 11 * 23 * 31 * 1 * 1 * 1 * 1 * 1 := by decide
    exact lt_of_lt_of_le hlt hle
  -- Fast path: 7 <= Delta <= 14006 directly from listM23
  by_cases hsmall : Delta ≤ 14006
  · obtain ⟨T, hT_sub, hT_sum⟩ :=
      subsetSumIvs_sound listM23 listM23_nodup Delta ⟨(7, 14006), listM23_iv, hDelta_ge, hsmall⟩
    refine ⟨T, fun d hd => ?_, hT_sum⟩
    have hd_m := listM23_sub d (List.mem_toFinset.mp (hT_sub hd))
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hd_m.1 hM23_dvd_n, lt_trans hd_m.2 hM23_lt_n⟩
  -- Large path: Delta >= 50 via L = 50 symbolic lifting
  have hDelta_ge50 : 50 ≤ Delta := by clear * - hsmall; omega
  have hD0_sub : ∀ d ∈ listM23.toFinset, d ∣ 15939 ∧ d < 15939 := fun d hd =>
    listM23_sub d (List.mem_toFinset.mp hd)
  have hD0_sum : ∑ d ∈ listM23.toFinset, d = 14013 := by
    simp only [List.sum_toFinset _ listM23_nodup, List.map_id', listM23_sum]
  have hD0_rat : 15939 ≤ 2 * ∑ d ∈ listM23.toFinset, d := by rw [hD0_sum]; decide
  have hD0_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ listM23.toFinset, d) - 50 →
      ∃ T ⊆ listM23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hD0_sum] at ht2
    exact subsetSumIvs_sound listM23 listM23_nodup t
      ⟨(7, 14006), listM23_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  -- Step 1: lift 31 ^ e31 via cover_pow_self
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self (q := 31) e31 (by decide) (le_refl 15939) (by decide)
      (by rw [hD0_sum]; decide) hD0_sub hD0_rat hD0_cov
  set M1 := 15939 * 31 ^ e31
  have hM1_ge : 494109 ≤ M1 := by
    calc 494109 = 15939 * 31 := by decide
      _ ≤ 15939 * 31 ^ e31 := Nat.mul_le_mul_left _ (le_pow_of_pos (by decide) he31)
  have h31_dvd_e31 : 31 ∣ 31 ^ e31 := dvd_pow_self 31 (by clear * - he31; omega)
  -- Step 2: lift 11 ^ (e11 - 1) via cover_pow_fixed using listF11
  have h44919_dvd_M1 : 44919 ∣ M1 := by
    rcases h31_dvd_e31 with ⟨k31, hk31⟩
    refine ⟨11 * k31, ?_⟩
    dsimp only [M1]; rw [hk31]; ring
  have hF11_sub : ∀ d ∈ listF11.toFinset, d ∣ M1 ∧ d < M1 ∧ ¬ 11 ∣ d := fun d hd => by
    have h := listF11_sub d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans h.1 h44919_dvd_M1, lt_of_lt_of_le h.2.1 (by clear * - hM1_ge; omega), h.2.2⟩
  have hF11_sum : ∑ d ∈ listF11.toFinset, d = 905 := by
    simp only [List.sum_toFinset _ listF11_nodup, List.map_id', listF11_sum]
  have hF11_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ listF11.toFinset, d) - 50 →
      ∃ T ⊆ listF11.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hF11_sum] at ht2
    exact subsetSumIvs_sound listF11 listF11_nodup t
      ⟨(50, 855), listF11_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_fixed (q := 11) (e11 - 1) (by decide) (by clear * - hM1_ge; omega)
      hD1_sub hD1_rat hD1_cov hF11_sub (by rw [hF11_sum]; decide) hF11_cov
  set M2 := M1 * 11 ^ (e11 - 1)
  have hM2_ge : 494109 ≤ M2 :=
    le_trans hM1_ge (Nat.le_mul_of_pos_right M1 (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
  -- Step 3: lift 23 ^ (e23 - 1) via cover_pow_fixed using listF23
  have h21483_dvd_M2 : 21483 ∣ M2 := by
    rcases h31_dvd_e31 with ⟨k31, hk31⟩
    refine ⟨23 * k31 * 11 ^ (e11 - 1), ?_⟩
    dsimp only [M2, M1]; rw [hk31]; ring
  have hF23_sub : ∀ d ∈ listF23.toFinset, d ∣ M2 ∧ d < M2 ∧ ¬ 23 ∣ d := fun d hd => by
    have h := listF23_sub d (List.mem_toFinset.mp hd)
    exact ⟨dvd_trans h.1 h21483_dvd_M2, lt_of_lt_of_le h.2.1 (by clear * - hM2_ge; omega), h.2.2⟩
  have hF23_sum : ∑ d ∈ listF23.toFinset, d = 1516 := by
    simp only [List.sum_toFinset _ listF23_nodup, List.map_id', listF23_sum]
  have hF23_cov : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ listF23.toFinset, d) - 50 →
      ∃ T ⊆ listF23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 => by
    rw [hF23_sum] at ht2
    exact subsetSumIvs_sound listF23 listF23_nodup t
      ⟨(27, 1489), listF23_iv, by clear * - ht1; omega, by clear * - ht2; omega⟩
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_fixed (q := 23) (e23 - 1) (by decide) (by clear * - hM2_ge; omega)
      hD2_sub hD2_rat hD2_cov hF23_sub (by rw [hF23_sum]; decide) hF23_cov
  have hM3_eq : M2 * 23 ^ (e23 - 1) = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 := by
    have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by rw [← pow_succ', Nat.sub_add_cancel he11]
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by rw [← pow_succ', Nat.sub_add_cancel he23]
    dsimp only [M2, M1]
    have h15939 : (15939 : ℕ) = 9 * 7 * 11 * 23 := by decide
    rw [h15939]
    calc 9 * 7 * 11 * 23 * 31 ^ e31 * 11 ^ (e11 - 1) * 23 ^ (e23 - 1)
        = 9 * 7 * (11 * 11 ^ (e11 - 1)) * (23 * 23 ^ (e23 - 1)) * 31 ^ e31 := by ring
      _ = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 := by rw [h11, h23]
  set B := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31
  rw [hM3_eq] at hD3_sub hD3_rat
  have hB_ge : 494109 ≤ B := by
    rw [← hM3_eq]
    exact le_trans hM2_ge (Nat.le_mul_of_pos_right M2 (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))))
  have hcop_B : ∀ {q : ℕ}, q.Prime → 31 < q → q.Coprime B := fun {q} hqp hq31 => by
    have hc9 : q.Coprime 9 := by
      have : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).symm
      simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using this.pow_right 2
    have hc7 : q.Coprime 7 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).symm
    have hc11 : q.Coprime (11 ^ e11) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).symm.pow_right e11
    have hc23 : q.Coprime (23 ^ e23) := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).symm.pow_right e23
    have hc31 : q.Coprime (31 ^ e31) := (prime_coprime_of_lt (by decide) hqp hq31).symm.pow_right e31
    exact (((hc9.mul_right hc7).mul_right hc11).mul_right hc23).mul_right hc31
  -- Step 4: lift p1..p5 via cover_pow_self
  have hp1_pow : 127 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 129 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 131 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 133 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 135 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hB_ge; omega)
      (hcop_B hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hB_ge hD3_rat hp1_hi; omega) hD3_sub hD3_rat hD3_cov
  have hA1_ge : 62751843 ≤ B * p1 ^ a1 := by
    calc 62751843 = 494109 * 127 := by decide
      _ ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1_pow
  have hcop_A1 : ∀ {q : ℕ}, q.Prime → p1 < q → q.Coprime (B * p1 ^ a1) := fun {q} hqp hqp1 =>
    (hcop_B hqp (by clear * - hp1_lo hqp1; omega)).mul_right ((prime_coprime_of_lt hp1_p hqp hqp1).symm.pow_right a1)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hA1_ge; omega)
      (hcop_A1 hp2_p (by clear * - hp12; omega))
      (by clear * - hA1_ge hD4_rat hp2_hi; omega) hD4_sub hD4_rat hD4_cov
  have hA2_ge : 8094987747 ≤ B * p1 ^ a1 * p2 ^ a2 := by
    calc 8094987747 = 62751843 * 129 := by decide
      _ ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hA1_ge hp2_pow
  have hcop_A2 : ∀ {q : ℕ}, q.Prime → p2 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2) := fun {q} hqp hqp2 =>
    (hcop_A1 hqp (by clear * - hp12 hqp2; omega)).mul_right ((prime_coprime_of_lt hp2_p hqp hqp2).symm.pow_right a2)
  obtain ⟨D6, hD6_sub, hD6_rat, hD6_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hA2_ge; omega)
      (hcop_A2 hp3_p (by clear * - hp23; omega))
      (by clear * - hA2_ge hD5_rat hp3_hi; omega) hD5_sub hD5_rat hD5_cov
  have hA3_ge : 1060443394857 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    calc 1060443394857 = 8094987747 * 131 := by decide
      _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hA2_ge hp3_pow
  have hcop_A3 : ∀ {q : ℕ}, q.Prime → p3 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := fun {q} hqp hqp3 =>
    (hcop_A2 hqp (by clear * - hp23 hqp3; omega)).mul_right ((prime_coprime_of_lt hp3_p hqp hqp3).symm.pow_right a3)
  obtain ⟨D7, hD7_sub, hD7_rat, hD7_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hA3_ge; omega)
      (hcop_A3 hp4_p (by clear * - hp34; omega))
      (by clear * - hA3_ge hD6_rat hp4_hi; omega) hD6_sub hD6_rat hD6_cov
  have hA4_ge : 141038971515981 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    calc 141038971515981 = 1060443394857 * 133 := by decide
      _ ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul hA3_ge hp4_pow
  have hcop_A4 : ∀ {q : ℕ}, q.Prime → p4 < q → q.Coprime (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := fun {q} hqp hqp4 =>
    (hcop_A3 hqp (by clear * - hp34 hqp4; omega)).mul_right ((prime_coprime_of_lt hp4_p hqp hqp4).symm.pow_right a4)
  obtain ⟨D8, hD8_sub, hD8_rat, hD8_cov⟩ :=
    cover_pow_self a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - hA4_ge; omega)
      (hcop_A4 hp5_p (by clear * - hp45; omega))
      (by clear * - hA4_ge hD7_rat hp5_hi; omega) hD7_sub hD7_rat hD7_cov
  have hA5_ge : 141038971515981 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
    le_trans hA4_ge (Nat.le_mul_of_pos_right _ (by clear * - hp5_pow; omega))
  have hDelta_hi : Delta ≤ (∑ d ∈ D8, d) - 50 := by
    dsimp only [B] at hA5_ge hD8_rat
    clear * - hA5_ge hD8_rat hDelta_lt; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD8_cov Delta hDelta_ge50 hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD8_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Certified 80-triple base filter and 646-leaf `decide +kernel` check for `Δ = 6` -/

private def checkBaseTriple (e11 e23 e31 : ℕ) : Bool :=
  (e11 == 1 && e23 == 4 && e31 == 1) || (e11 == 4 && e23 == 1 && e31 == 1) ||
  let B := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31
  let sB := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31
  10 ^ 21 ≤ B * 127 * 129 * 131 * 133 * 135 ||
  sB % 9 == 0 || sB % 7 == 0 || sB % 11 == 0 || sB % 23 == 0 || sB % 31 == 0

private lemma checkBaseTriples_ok :
    ([1, 2, 3, 4, 5].all fun e11 =>
      [1, 2, 3, 4].all fun e23 =>
        [1, 2, 3, 4].all fun e31 => checkBaseTriple e11 e23 e31) = true := by decide +kernel

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

private def goodPrimes : List ℕ :=
  [127, 151, 157, 163, 193, 199, 211, 271, 277, 283, 313, 331, 337, 379, 397, 409, 421, 457,
   463, 487, 499, 523, 541, 547, 577, 607, 613, 631, 661, 673, 691, 709, 733, 739, 751, 757,
   787, 823, 829]

private def isGoodCand (p : ℕ) : Bool :=
  (p + 1) % 3 != 0 && (p + 1) % 7 != 0 && (p + 1) % 11 != 0 && (p + 1) % 23 != 0 && (p + 1) % 31 != 0

private def checkGoodRange : ℕ → ℕ → Bool
  | _, 0 => true
  | k, n + 1 =>
    (!isGoodCand k || goodPrimes.any (· == k) || smallDivs.any (fun d => d < k && k % d == 0)) &&
      checkGoodRange (k + 1) n

private lemma checkGoodRange_ok : checkGoodRange 127 715 = true := by decide +kernel
private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide
private lemma goodPrimes_ge127 : ∀ p ∈ goodPrimes, 127 ≤ p := by decide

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

private lemma prime_mem_goodPrimes {p : ℕ} (hp : p.Prime) (hlo : 127 ≤ p) (hhi : p < 842)
    (hgood : isGoodCand p = true) : p ∈ goodPrimes := by
  have h := checkGoodRange_sound 127 715 p checkGoodRange_ok hlo (by clear * - hhi; omega)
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

private def checkLeaf (M4 sM4 p4 : ℕ) : Bool :=
  if 2 * M4 ≤ sM4 then true
  else
    let D := 2 * M4 - sM4
    if sM4 ≤ 6 then true
    else if (sM4 - 6) % D != 0 then true
    else
      let p5 := (sM4 - 6) / D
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

private lemma checkB141_ok : checkBase 6011824203 11683716096 = true := by decide +kernel
private lemma checkB411_ok : checkBase 657659079 1286338560 = true := by decide +kernel

private lemma ratio_mono_le {p q : ℕ} (hpq : p ≤ q) : (q + 1) * p ≤ q * (p + 1) := by
  have h1 : (q + 1) * p = q * p + p := by ring
  have h2 : q * (p + 1) = q * p + q := by ring
  omega

private lemma case_B_delta6_false
    {B sB p1 p2 p3 p4 p5 : ℕ}
    (hchk : checkBase B sB = true)
    (hp1_m : p1 ∈ goodPrimes) (hp2_m : p2 ∈ goodPrimes)
    (hp3_m : p3 ∈ goodPrimes) (hp4_m : p4 ∈ goodPrimes)
    (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5)
    (hp5_good : isGoodCand p5 = true)
    (hn_lt : B * p1 * p2 * p3 * p4 * p5 < 10 ^ 21)
    (hM4_def : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (B * p1 * p2 * p3 * p4))
    (hsig_eq : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
      2 * (B * p1 * p2 * p3 * p4 * p5) + 6) :
    False := by
  have hab : 2 * (B * p1 * p2 * p3 * p4 * p5) <
      sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    clear * - hsig_eq; omega
  have hp1_pos : 0 < p1 := by have := goodPrimes_ge127 p1 hp1_m; omega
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
  have hmul_eq : sM4 * (p5 + 1) = 2 * (M4 * p5) + 6 := by
    have h1 : M4 * p5 = B * p1 * p2 * p3 * p4 * p5 := rfl
    have h2 : sM4 = sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := rfl
    rw [h1, h2]; exact hsig_eq
  have hDp5 : D * p5 = sM4 - 6 ∧ 6 < sM4 := by
    have h1 : sM4 * p5 + sM4 = 2 * M4 * p5 + 6 := by
      calc sM4 * p5 + sM4 = sM4 * (p5 + 1) := by ring
        _ = 2 * (M4 * p5) + 6 := hmul_eq
        _ = 2 * M4 * p5 + 6 := by ring
    have h2 : (D + sM4) * p5 = 2 * M4 * p5 := by rw [Nat.sub_add_cancel (le_of_lt hM4_lt)]
    have h3 : D * p5 + sM4 * p5 = 2 * M4 * p5 := by rw [← add_mul]; exact h2
    have hDp5_pos : 0 < D * p5 := Nat.mul_pos hD_pos hp5_pos
    constructor <;> clear * - h1 h3 hDp5_pos <;> omega
  have hmod : (sM4 - 6) % D = 0 := by rw [← hDp5.1, Nat.mul_mod_right]
  have hdiv : (sM4 - 6) / D = p5 := by rw [← hDp5.1, Nat.mul_div_cancel_left p5 hD_pos]
  have hM4p5_lt : M4 * p5 < 10 ^ 21 := by simpa only [M4, M3, M2, M1] using hn_lt
  have hleaf_false : checkLeaf M4 sM4 p4 = false := by
    unfold checkLeaf
    rw [if_neg (by clear * - hM4_lt; omega)]
    dsimp only
    rw [if_neg (by clear * - hDp5; omega)]
    have hmod_ne : ((sM4 - 6) % (2 * M4 - sM4) != 0) = false := by
      dsimp only [D] at hmod; simp [hmod]
    rw [if_neg (by simp [hmod_ne])]
    have hdiv' : (sM4 - 6) / (2 * M4 - sM4) = p5 := hdiv
    rw [hdiv']
    simp only [hp45, hM4p5_lt, hp5_good, decide_true, Bool.and_true, Bool.not_true]
  rw [hleaf_false] at hc4
  exact Bool.false_ne_true hc4

/- ### Part 5: Box closure and main theorem -/

private lemma box_false
    (e11 e23 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge115 : 115 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hn_weird : (9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Weird)
    (hdef : ∀ d ∈ (9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors, d.Deficient) :
    False := by
  have hp1_lo : 127 ≤ p1 := by
    by_contra hlt
    have h115 : p1 ≠ 115 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 23 ≠ 1) hp1_p
    have h117 : p1 ≠ 117 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 9 ≠ 1) (by decide : 13 ≠ 1) hp1_p
    have h119 : p1 ≠ 119 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 7 ≠ 1) (by decide : 17 ≠ 1) hp1_p
    have h121 : p1 ≠ 121 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 11 ≠ 1) (by decide : 11 ≠ 1) hp1_p
    have h123 : p1 ≠ 123 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 41 ≠ 1) hp1_p
    have h125 : p1 ≠ 125 := fun h => by subst h; exact Nat.not_prime_mul (by decide : 5 ≠ 1) (by decide : 25 ≠ 1) hp1_p
    rcases hp1_odd with ⟨k, hk⟩
    clear * - hp1_ge115 hlt hk h115 h117 h119 h121 h123 h125; omega
  set n := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have h11_lo : 11 ≤ 11 ^ e11 := le_pow_of_pos (by decide) he11
  have h23_lo : 23 ≤ 23 ^ e23 := le_pow_of_pos (by decide) he23
  have h31_lo : 31 ≤ 31 ^ e31 := le_pow_of_pos (by decide) he31
  have hp1_pow : 127 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 129 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 131 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 133 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 135 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  have hB_ge : 494109 ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 := by
    have h0 : 9 * 7 * 11 * 23 * 31 = 494109 := by decide
    rw [← h0]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11_lo) h23_lo) h31_lo
  -- Pure size caps for p1..p5
  have hp1_hi : p1 < 1153 := by
    by_contra hge
    have h1 : 1153 ≤ p1 ^ a1 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
    have h2 : 1153 ≤ p2 ^ a2 := le_trans (by clear * - hge hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    have h3 : 1153 ≤ p3 ^ a3 := le_trans (by clear * - hge hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 1153 ≤ p4 ^ a4 := le_trans (by clear * - hge hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 1153 ≤ p5 ^ a5 := le_trans (by clear * - hge hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 494109 * 1153 * 1153 * 1153 * 1153 * 1153 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge h1) h2) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 494109 * 1153 * 1153 * 1153 * 1153 * 1153 := by decide
    clear * - hle hbig hn_lt; omega
  have hp2_hi : p2 < 1998 := by
    by_contra hge
    have h2 : 1998 ≤ p2 ^ a2 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
    have h3 : 1998 ≤ p3 ^ a3 := le_trans (by clear * - hge hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 1998 ≤ p4 ^ a4 := le_trans (by clear * - hge hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 1998 ≤ p5 ^ a5 := le_trans (by clear * - hge hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 494109 * 127 * 1998 * 1998 * 1998 * 1998 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) h2) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 494109 * 127 * 1998 * 1998 * 1998 * 1998 := by decide
    clear * - hle hbig hn_lt; omega
  have hp3_hi : p3 < 4981 := by
    by_contra hge
    have h3 : 4981 ≤ p3 ^ a3 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
    have h4 : 4981 ≤ p4 ^ a4 := le_trans (by clear * - hge hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 4981 ≤ p5 ^ a5 := le_trans (by clear * - hge hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 494109 * 127 * 129 * 4981 * 4981 * 4981 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) h3) h4) h5
    have hbig : 10 ^ 21 ≤ 494109 * 127 * 129 * 4981 * 4981 * 4981 := by decide
    clear * - hle hbig hn_lt; omega
  have hp4_hi : p4 < 30713 := by
    by_contra hge
    have h4 : 30713 ≤ p4 ^ a4 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
    have h5 : 30713 ≤ p5 ^ a5 := le_trans (by clear * - hge hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 494109 * 127 * 129 * 131 * 30713 * 30713 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) h4) h5
    have hbig : 10 ^ 21 ≤ 494109 * 127 * 129 * 131 * 30713 * 30713 := by decide
    clear * - hle hbig hn_lt; omega
  have hp5_hi : p5 < 7090239 := by
    by_contra hge
    have h5 : 7090239 ≤ p5 ^ a5 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have hle : 494109 * 127 * 129 * 131 * 133 * 7090239 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) h5
    have hbig : 10 ^ 21 ≤ 494109 * 127 * 129 * 131 * 133 * 7090239 := by decide
    clear * - hle hbig hn_lt; omega
  have hn_pos : 0 < n := by
    have hle : 494109 * 127 * 129 * 131 * 133 * 135 ≤ n := by
      dsimp only [n]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have h0 : 0 < 494109 * 127 * 129 * 131 * 133 * 135 := by decide
    exact lt_of_lt_of_le h0 hle
  -- Exact sigma(n) via coprimality
  have hcop_9_7 : (9 : ℕ).Coprime 7 := by decide
  have hcop_11 : (9 * 7).Coprime (11 ^ e11) := (by decide : Nat.Coprime (9 * 7) 11).pow_right e11
  have hcop_23 : (9 * 7 * 11 ^ e11).Coprime (23 ^ e23) :=
    ((by decide : Nat.Coprime (9 * 7) 23).mul_left ((by decide : Nat.Coprime 11 23).pow_left e11)).pow_right e23
  have hcop_31 : (9 * 7 * 11 ^ e11 * 23 ^ e23).Coprime (31 ^ e31) :=
    (((by decide : Nat.Coprime (9 * 7) 31).mul_left ((by decide : Nat.Coprime 11 31).pow_left e11)).mul_left
      ((by decide : Nat.Coprime 23 31).pow_left e23)).pow_right e31
  have hcop_B : ∀ {q : ℕ}, q.Prime → 31 < q → (9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31).Coprime q :=
    fun {q} hqp hq31 => by
      have hc9 : (9 : ℕ).Coprime q := by
        have : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)
        simpa only [show (3 : ℕ) ^ 2 = 9 by decide] using this.pow_left 2
      have hc7 : (7 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)
      have hc11 : (11 ^ e11).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).pow_left e11
      have hc23 : (23 ^ e23).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq31; omega)).pow_left e23
      have hc31 : (31 ^ e31).Coprime q := (prime_coprime_of_lt (by decide) hqp hq31).pow_left e31
      exact (((hc9.mul_left hc7).mul_left hc11).mul_left hc23).mul_left hc31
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
  have hsig9 : ∑ d ∈ (9 : ℕ).divisors, d = 13 := by decide
  have hsig7 : ∑ d ∈ (7 : ℕ).divisors, d = 8 := by decide
  have hsign : ∑ d ∈ n.divisors, d =
      13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcop_p5, sum_divisors_mul_coprime hcop_p4,
      sum_divisors_mul_coprime hcop_p3, sum_divisors_mul_coprime hcop_p2,
      sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_31,
      sum_divisors_mul_coprime hcop_23, sum_divisors_mul_coprime hcop_11,
      sum_divisors_mul_coprime hcop_9_7, hsig9, hsig7,
      sum_divisors_prime_pow (by decide : Nat.Prime 11),
      sum_divisors_prime_pow (by decide : Nat.Prime 23),
      sum_divisors_prime_pow (by decide : Nat.Prime 31),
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
    have r11 := sigmaPE_lt_mul 11 e11 (by decide)
    have r23 := sigmaPE_lt_mul 23 e23 (by decide)
    have r31 := sigmaPE_lt_mul 31 e31 (by decide)
    have rp1 := sigmaPE_le_ratio (p := p1) (a := a1) (q := 127) (by decide) hp1_lo
    have rp2 := sigmaPE_le_ratio (p := p2) (a := a2) (q := 129) (by decide) (by clear * - hp1_lo hp12; omega)
    have rp3 := sigmaPE_le_ratio (p := p3) (a := a3) (q := 131) (by decide) (by clear * - hp1_lo hp12 hp23; omega)
    have rp4 := sigmaPE_le_ratio (p := p4) (a := a4) (q := 133) (by decide) (by clear * - hp1_lo hp12 hp23 hp34; omega)
    have rp5 := sigmaPE_le_ratio (p := p5) (a := a5) (q := 135) (by decide) (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)
    have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
      (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' r11 r23) r31) rp1) rp2) rp3) rp4) rp5
    have h1 : (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) * (10 * ∑ d ∈ n.divisors, d) <
        (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) * (21 * n) := by
      have hc : 10 * (13 * 8 * (11 * 23 * 31 * 127 * 129 * 131 * 133 * 135)) ≤
          21 * (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) := by decide
      have hmul_c := Nat.mul_le_mul_right (11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) hc
      have hmul_l := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 10 * 13 * 8 * 9 * 7)
      calc (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) * (10 * ∑ d ∈ n.divisors, d)
          = 10 * 13 * 8 * 9 * 7 * ((11 - 1) * sigmaPE 11 e11 * ((23 - 1) * sigmaPE 23 e23) *
              ((31 - 1) * sigmaPE 31 e31) * ((127 - 1) * sigmaPE p1 a1) *
              ((129 - 1) * sigmaPE p2 a2) * ((131 - 1) * sigmaPE p3 a3) *
              ((133 - 1) * sigmaPE p4 a4) * ((135 - 1) * sigmaPE p5 a5)) := by rw [hsign]; ring
        _ < 10 * 13 * 8 * 9 * 7 * (11 * 11 ^ e11 * (23 * 23 ^ e23) * (31 * 31 ^ e31) *
              (127 * p1 ^ a1) * (129 * p2 ^ a2) * (131 * p3 ^ a3) *
              (133 * p4 ^ a4) * (135 * p5 ^ a5)) := hmul_l
        _ = 9 * 7 * (10 * (13 * 8 * (11 * 23 * 31 * 127 * 129 * 131 * 133 * 135)) *
              (11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
        _ ≤ 9 * 7 * (21 * (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) *
              (11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) :=
            Nat.mul_le_mul_left (9 * 7) hmul_c
        _ = (10 * 22 * 30 * 126 * 128 * 130 * 132 * 134 * 9 * 7) * (21 * n) := by dsimp only [n]; ring
    have h2 : 10 * ∑ d ∈ n.divisors, d < 21 * n := Nat.lt_of_mul_lt_mul_left h1
    clear * - h2 hab_n; omega
  -- Close Delta >= 7 symbolically!
  have hDelta_lt7 : Delta < 7 := by
    by_contra hge
    obtain ⟨T, hT_sub, hT_sum⟩ := cover_full_ge_7 he11 he23 he31
      hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo hp12 hp23 hp34 hp45
      hp1_hi hp2_hi hp3_hi hp4_hi hp5_hi ha1 ha2 ha3 ha4 ha5 (by clear * - hge; omega) hDelta_lt10
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Congruence Delta % 4 = 2 => Delta = 2 or Delta = 6
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_2_6 : Delta = 2 ∨ Delta = 6 := by
    have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by clear * - h2; omega)
    have hn_odd : Odd n := by
      dsimp only [n]
      exact ((((((((Odd.mul (by decide : Odd 9) (by decide : Odd 7)).mul
        ((by decide : Odd 11).pow)).mul ((by decide : Odd 23).pow)).mul
        ((by decide : Odd 31).pow)).mul ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
        ((hodd_p hp2_p (by clear * - hp1_lo hp12; omega)).pow)).mul
        ((hodd_p hp3_p (by clear * - hp1_lo hp12 hp23; omega)).pow)).mul
        ((hodd_p hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).pow)).mul
        ((hodd_p hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).pow)
    have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsign]
      exact ⟨13 * 2 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
    rcases hn_odd with ⟨k, hk⟩; rcases h4_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq hDelta_lt7; omega
  -- Size bounds on e11, e23, e31
  have he11_le5 : e11 ≤ 5 := by
    by_contra hgt
    have h11 : 11 ^ 6 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 9 * 7 * 11 ^ 6 * 23 * 31 * 127 * 129 * 131 * 133 * 135 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11) h23_lo) h31_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 9 * 7 * 11 ^ 6 * 23 * 31 * 127 * 129 * 131 * 133 * 135 := by decide
    clear * - hle hbig hn_lt; omega
  have he23_le4 : e23 ≤ 4 := by
    by_contra hgt
    have h23 : 23 ^ 5 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 9 * 7 * 11 * 23 ^ 5 * 31 * 127 * 129 * 131 * 133 * 135 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11_lo) h23) h31_lo)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 9 * 7 * 11 * 23 ^ 5 * 31 * 127 * 129 * 131 * 133 * 135 := by decide
    clear * - hle hbig hn_lt; omega
  have he31_le4 : e31 ≤ 4 := by
    by_contra hgt
    have h31 : 31 ^ 5 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
    have hle : 9 * 7 * 11 * 23 * 31 ^ 5 * 127 * 129 * 131 * 133 * 135 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11_lo) h23_lo) h31)
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have hbig : 10 ^ 21 ≤ 9 * 7 * 11 * 23 * 31 ^ 5 * 127 * 129 * 131 * 133 * 135 := by decide
    clear * - hle hbig hn_lt; omega
  -- Non-divisibility of sigma(n) by 9, 7, 11, 23, 31
  have h9_dvd_n : 9 ∣ n := ⟨7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have h7_dvd_n : 7 ∣ n := ⟨9 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have h11_dvd_n : 11 ∣ n := by
    rcases (dvd_pow_self 11 (by clear * - he11; omega) : 11 ∣ 11 ^ e11) with ⟨k, hk⟩
    refine ⟨9 * 7 * k * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h23_dvd_n : 23 ∣ n := by
    rcases (dvd_pow_self 23 (by clear * - he23; omega) : 23 ∣ 23 ^ e23) with ⟨k, hk⟩
    refine ⟨9 * 7 * 11 ^ e11 * k * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h31_dvd_n : 31 ∣ n := by
    rcases (dvd_pow_self 31 (by clear * - he31; omega) : 31 ∣ 31 ^ e31) with ⟨k, hk⟩
    refine ⟨9 * 7 * 11 ^ e11 * 23 ^ e23 * k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [hk]; ring
  have h9_ndvd_sig : ¬ 9 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h9_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h7_ndvd_sig : ¬ 7 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h7_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h11_ndvd_sig : ¬ 11 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h11_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h23_ndvd_sig : ¬ 23 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h23_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  have h31_ndvd_sig : ¬ 31 ∣ ∑ d ∈ n.divisors, d := fun hs => by
    rcases h31_dvd_n with ⟨kn, hkn⟩; rcases hs with ⟨ks, hks⟩
    rcases hDelta_2_6 with hD | hD <;> clear * - hsig_eq hkn hks hD <;> omega
  -- Apply 80-triple filter => (e11, e23, e31) ∈ {(1, 4, 1), (4, 1, 1)}!
  have hsB_dvd_sig : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hbase_two : (e11 = 1 ∧ e23 = 4 ∧ e31 = 1) ∨ (e11 = 4 ∧ e23 = 1 ∧ e31 = 1) := by
    have he11_m : e11 ∈ [1, 2, 3, 4, 5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he11 he11_le5; omega
    have he23_m : e23 ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he23 he23_le4; omega
    have he31_m : e31 ∈ [1, 2, 3, 4] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; clear * - he31 he31_le4; omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checkBaseTriples_ok e11 he11_m) e23 he23_m) e31 he31_m
    have hB_lt : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 127 * 129 * 131 * 133 * 135 < 10 ^ 21 := by
      have hle : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 127 * 129 * 131 * 133 * 135 ≤ n := by
        dsimp only [n]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (le_refl _) hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
      exact lt_of_le_of_lt hle hn_lt
    unfold checkBaseTriple at hchk
    dsimp only at hchk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at hchk
    rcases hchk with h141 | h411 | hbig | h9 | h7 | h11 | h23 | h31
    · exact Or.inl ⟨h141.1.1, h141.1.2, h141.2⟩
    · exact Or.inr ⟨h411.1.1, h411.1.2, h411.2⟩
    · exfalso; clear * - hbig hB_lt; omega
    · exfalso; exact h9_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h9) hsB_dvd_sig)
    · exfalso; exact h7_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h7) hsB_dvd_sig)
    · exfalso; exact h11_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h11) hsB_dvd_sig)
    · exfalso; exact h23_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h23) hsB_dvd_sig)
    · exfalso; exact h31_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h31) hsB_dvd_sig)
  -- In both surviving bases, 3 | sB and 657659079 <= B!
  have h3_dvd_sB : 3 ∣ 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 := by
    rcases hbase_two with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have hB_ge411 : 657659079 ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 := by
    rcases hbase_two with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  -- 3 | sB kills Delta = 2 => Delta = 6!
  have hDelta_eq6 : Delta = 6 := by
    rcases hDelta_2_6 with h2 | h6
    · exfalso
      have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := dvd_trans h3_dvd_sB hsB_dvd_sig
      rcases h9_dvd_n with ⟨kn, hkn⟩; rcases h3_sig with ⟨ks, hks⟩
      clear * - hsig_eq hkn hks h2; omega
    · exact h6
  -- 657659079 * 127^6 >= 10^21 => a1 = a2 = a3 = a4 = a5 = 1!
  have hno_sq : 10 ^ 21 ≤ 657659079 * 127 ^ 6 := by decide
  have h1_127 : 127 ≤ p1 ^ a1 := hp1_pow
  have h2_127 : 127 ≤ p2 ^ a2 := le_trans (by decide) hp2_pow
  have h3_127 : 127 ≤ p3 ^ a3 := le_trans (by decide) hp3_pow
  have h4_127 : 127 ≤ p4 ^ a4 := le_trans (by decide) hp4_pow
  have h5_127 : 127 ≤ p5 ^ a5 := le_trans (by decide) hp5_pow
  have ha1_1 : a1 = 1 := by
    by_contra hne
    have hsq : 127 ^ 2 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_lo 2) (Nat.pow_le_pow_right (by clear * - hp1_lo; omega) (by clear * - ha1 hne; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsq h2_127) h3_127) h4_127) h5_127
    have heq : 127 ^ 2 * 127 * 127 * 127 * 127 = 127 ^ 6 := by decide
    rw [heq] at hmul
    have hfull := Nat.mul_le_mul hB_ge411 hmul
    have hn_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [hn_eq] at hfull; clear * - hfull hno_sq hn_lt; omega
  have ha2_1 : a2 = 1 := by
    by_contra hne
    have hsq : 127 ^ 2 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12; omega) (by clear * - ha2 hne; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_127 hsq) h3_127) h4_127) h5_127
    have heq : 127 * 127 ^ 2 * 127 * 127 * 127 = 127 ^ 6 := by decide
    rw [heq] at hmul
    have hfull := Nat.mul_le_mul hB_ge411 hmul
    have hn_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [hn_eq] at hfull; clear * - hfull hno_sq hn_lt; omega
  have ha3_1 : a3 = 1 := by
    by_contra hne
    have hsq : 127 ^ 2 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23; omega) (by clear * - ha3 hne; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_127 h2_127) hsq) h4_127) h5_127
    have heq : 127 * 127 * 127 ^ 2 * 127 * 127 = 127 ^ 6 := by decide
    rw [heq] at hmul
    have hfull := Nat.mul_le_mul hB_ge411 hmul
    have hn_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [hn_eq] at hfull; clear * - hfull hno_sq hn_lt; omega
  have ha4_1 : a4 = 1 := by
    by_contra hne
    have hsq : 127 ^ 2 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - ha4 hne; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_127 h2_127) h3_127) hsq) h5_127
    have heq : 127 * 127 * 127 * 127 ^ 2 * 127 = 127 ^ 6 := by decide
    rw [heq] at hmul
    have hfull := Nat.mul_le_mul hB_ge411 hmul
    have hn_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [hn_eq] at hfull; clear * - hfull hno_sq hn_lt; omega
  have ha5_1 : a5 = 1 := by
    by_contra hne
    have hsq : 127 ^ 2 ≤ p5 ^ a5 := le_trans (Nat.pow_le_pow_left (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) 2) (Nat.pow_le_pow_right (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - ha5 hne; omega))
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1_127 h2_127) h3_127) h4_127) hsq
    have heq : 127 * 127 * 127 * 127 * 127 ^ 2 = 127 ^ 6 := by decide
    rw [heq] at hmul
    have hfull := Nat.mul_le_mul hB_ge411 hmul
    have hn_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
    rw [hn_eq] at hfull; clear * - hfull hno_sq hn_lt; omega
  -- All five primes satisfy isGoodCand (since 3 | sB and 9,7,11,23,31 ∤ sigma(n))!
  have htail_good : ∀ {p a : ℕ}, a = 1 →
      (sigmaPE p a ∣ sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) →
      isGoodCand p = true := fun {p a} ha hdvd => by
    have hsig_eq_p1 : sigmaPE p a = p + 1 := by rw [ha]; simp [sigmaPE, add_comm]
    have hnd3 : ¬ 3 ∣ p + 1 := fun h3 => by
      rcases h3_dvd_sB with ⟨m1, hm1⟩; rcases h3 with ⟨m2, hm2⟩; rcases hdvd with ⟨k, hk⟩
      exact h9_ndvd_sig (by
        rw [hsign]
        refine ⟨m1 * m2 * k, ?_⟩
        calc 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 *
              sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
            = (13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31) *
              (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by ring
          _ = (3 * m1) * (sigmaPE p a * k) := by rw [hm1, hk]
          _ = (3 * m1) * (3 * m2 * k) := by rw [hsig_eq_p1, hm2]
          _ = 9 * (m1 * m2 * k) := by ring)
    have hdvd_sig : p + 1 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsign]; rcases hdvd with ⟨k, hk⟩
      refine ⟨13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * k, ?_⟩
      calc 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
          = (13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31) *
            (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) := by ring
        _ = (13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31) * (sigmaPE p a * k) := by rw [hk]
        _ = (p + 1) * (13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * k) := by rw [hsig_eq_p1]; ring
    have hnd7 : ¬ 7 ∣ p + 1 := fun h => h7_ndvd_sig (dvd_trans h hdvd_sig)
    have hnd11 : ¬ 11 ∣ p + 1 := fun h => h11_ndvd_sig (dvd_trans h hdvd_sig)
    have hnd23 : ¬ 23 ∣ p + 1 := fun h => h23_ndvd_sig (dvd_trans h hdvd_sig)
    have hnd31 : ¬ 31 ∣ p + 1 := fun h => h31_ndvd_sig (dvd_trans h hdvd_sig)
    unfold isGoodCand
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨⟨⟨fun h => hnd3 (Nat.dvd_of_mod_eq_zero h), fun h => hnd7 (Nat.dvd_of_mod_eq_zero h)⟩,
      fun h => hnd11 (Nat.dvd_of_mod_eq_zero h)⟩, fun h => hnd23 (Nat.dvd_of_mod_eq_zero h)⟩,
      fun h => hnd31 (Nat.dvd_of_mod_eq_zero h)⟩
  have hg1 : isGoodCand p1 = true := htail_good ha1_1 ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hg2 : isGoodCand p2 = true := htail_good ha2_1 ⟨sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hg3 : isGoodCand p3 = true := htail_good ha3_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have hg4 : isGoodCand p4 = true := htail_good ha4_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by ring⟩
  have hg5 : isGoodCand p5 = true := htail_good ha5_1 ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by ring⟩
  -- p4 < 842 unconditionally since 657659079 * 127 * 129 * 131 * 842^2 >= 10^21!
  have hp4_lt842 : p4 < 842 := by
    by_contra hge
    have h4' : 842 ≤ p4 ^ a4 := by rw [ha4_1, pow_one]; clear * - hge; omega
    have h5' : 842 ≤ p5 ^ a5 := by rw [ha5_1, pow_one]; clear * - hge hp45; omega
    have hle : 657659079 * (127 * 129 * 131 * 842 * 842) ≤ n := by
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow hp2_pow) hp3_pow) h4') h5'
      have hfull := Nat.mul_le_mul hB_ge411 hmul
      have heq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) = n := by dsimp only [n]; ring
      rw [heq] at hfull; exact hfull
    have hbig : 10 ^ 21 ≤ 657659079 * (127 * 129 * 131 * 842 * 842) := by decide
    clear * - hle hbig hn_lt; omega
  have hp1_m : p1 ∈ goodPrimes := prime_mem_goodPrimes hp1_p hp1_lo (by clear * - hp12 hp23 hp34 hp4_lt842; omega) hg1
  have hp2_m : p2 ∈ goodPrimes := prime_mem_goodPrimes hp2_p (by clear * - hp1_lo hp12; omega) (by clear * - hp23 hp34 hp4_lt842; omega) hg2
  have hp3_m : p3 ∈ goodPrimes := prime_mem_goodPrimes hp3_p (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hp34 hp4_lt842; omega) hg3
  have hp4_m : p4 ∈ goodPrimes := prime_mem_goodPrimes hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega) hp4_lt842 hg4
  -- Proper-divisor deficiency of M4
  set M4 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hM4_pos : 0 < M4 := by
    have hB_pos : 0 < 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 := by clear * - hB_ge411; omega
    have h1 : 0 < p1 ^ a1 := by clear * - h1_127; omega
    have h2 : 0 < p2 ^ a2 := by clear * - h2_127; omega
    have h3 : 0 < p3 ^ a3 := by clear * - h3_127; omega
    have h4 : 0 < p4 ^ a4 := by clear * - h4_127; omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos h1) h2) h3) h4
  have hM4_prop : M4 ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p5 ^ a5, rfl⟩, ?_⟩
    have : n = M4 * p5 ^ a5 := rfl
    rw [this]; exact lt_mul_of_one_lt_right hM4_pos (by clear * - h5_127; omega)
  have hM4_def_raw := hdef M4 hM4_prop
  rw [Nat.Deficient] at hM4_def_raw
  have hM4_div_eq : ∑ d ∈ M4.divisors, d = M4 + ∑ d ∈ M4.properDivisors, d := by
    rw [← Nat.cons_self_properDivisors hM4_pos.ne', Finset.sum_cons]
  have hM4_sig_lt : ∑ d ∈ M4.divisors, d < 2 * M4 := by rw [hM4_div_eq]; clear * - hM4_def_raw; omega
  have hs1 : sigmaPE p1 1 = 1 + p1 := by simp [sigmaPE]
  have hs2 : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
  have hs3 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
  have hs4 : sigmaPE p4 1 = 1 + p4 := by simp [sigmaPE]
  have hs5 : sigmaPE p5 1 = 1 + p5 := by simp [sigmaPE]
  have hsigM4_gen : ∑ d ∈ M4.divisors, d =
      13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 *
        (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    dsimp only [M4]
    rw [sum_divisors_mul_coprime hcop_p4, sum_divisors_mul_coprime hcop_p3,
      sum_divisors_mul_coprime hcop_p2, sum_divisors_mul_coprime hcop_p1,
      sum_divisors_mul_coprime hcop_31, sum_divisors_mul_coprime hcop_23,
      sum_divisors_mul_coprime hcop_11, sum_divisors_mul_coprime hcop_9_7, hsig9, hsig7,
      sum_divisors_prime_pow (by decide : Nat.Prime 11),
      sum_divisors_prime_pow (by decide : Nat.Prime 23),
      sum_divisors_prime_pow (by decide : Nat.Prime 31),
      sum_divisors_prime_pow hp1_p, sum_divisors_prime_pow hp2_p,
      sum_divisors_prime_pow hp3_p, sum_divisors_prime_pow hp4_p,
      ha1_1, ha2_1, ha3_1, ha4_1, hs1, hs2, hs3, hs4]
    ring
  rcases hbase_two with ⟨h11, h23, h31⟩ | ⟨h11, h23, h31⟩
  · -- Base (1, 4, 1)
    have hB_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 = 6011824203 := by rw [h11, h23, h31]; decide
    have hsB_eq : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 = 11683716096 := by rw [h11, h23, h31]; decide
    have hn_eq : n = 6011824203 * p1 * p2 * p3 * p4 * p5 := by
      dsimp only [n]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; ring
    have hM4_eq' : M4 = 6011824203 * p1 * p2 * p3 * p4 := by
      dsimp only [M4]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1]; ring
    have hsig_eq' : 11683716096 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
        2 * (6011824203 * p1 * p2 * p3 * p4 * p5) + 6 := by
      rw [← hn_eq, ← hDelta_eq6, ← hsig_eq, hsign, hsB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1,
        hs1, hs2, hs3, hs4, hs5]; ring
    exact case_B_delta6_false checkB141_ok hp1_m hp2_m hp3_m hp4_m
      (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
      hg5 (by rw [← hn_eq]; exact hn_lt)
      (by rw [← hM4_eq', ← hsB_eq, ← hsigM4_gen]; exact hM4_sig_lt) hsig_eq'
  · -- Base (4, 1, 1)
    have hB_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 = 657659079 := by rw [h11, h23, h31]; decide
    have hsB_eq : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 = 1286338560 := by rw [h11, h23, h31]; decide
    have hn_eq : n = 657659079 * p1 * p2 * p3 * p4 * p5 := by
      dsimp only [n]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1]; ring
    have hM4_eq' : M4 = 657659079 * p1 * p2 * p3 * p4 := by
      dsimp only [M4]; rw [hB_eq, ha1_1, ha2_1, ha3_1, ha4_1]; ring
    have hsig_eq' : 1286338560 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
        2 * (657659079 * p1 * p2 * p3 * p4 * p5) + 6 := by
      rw [← hn_eq, ← hDelta_eq6, ← hsig_eq, hsign, hsB_eq, ha1_1, ha2_1, ha3_1, ha4_1, ha5_1,
        hs1, hs2, hs3, hs4, hs5]; ring
    exact case_B_delta6_false checkB411_ok hp1_m hp2_m hp3_m hp4_m
      (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
      hg5 (by rw [← hn_eq]; exact hn_lt)
      (by rw [← hM4_eq', ← hsB_eq, ← hsigM4_gen]; exact hM4_sig_lt) hsig_eq'

end Erdos470Cutoff115H4Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird hdef
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q7, e7⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q11, e11⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q23, e23⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q31, e31⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq7, _, he7_eq⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq11, he11, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq23, he23, _⟩, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq31, he31, _⟩, _⟩
    dsimp only at hq3 he3_eq hq7 he7_eq hq11 he11 hq23 he23 hq31 he31
    have he3 : e3 = 2 := (he3_eq rfl).symm
    have he7 : e7 = 1 := (he7_eq rfl).symm
    subst hq3; subst he3; subst hq7; subst he7; subst hq11; subst hq23; subst hq31
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩; · simp at hys_len
    rcases ys5 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge115, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4,
        hp45, _, hp5_p, _, ha5, _⟩
      have hprod :
          n = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird hdef
      exact Erdos470Cutoff115H4Proof.box_false e11 e23 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
        he11 he23 he31 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge115 hp1_odd hp12 hp23 hp34 hp45
        ha1 ha2 ha3 ha4 ha5 hn_lt hn_weird hdef
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
