import OMAStatements.S_mo_221633

/-!
# Exact sliding weighted medians

Formalizes the correctness and operation-count bounds for sliding weighted
medians: dense Karatsuba multiplication on balanced coefficient trees,
windowed group queries via polynomial products, the `85 * 4^d * 3^d` work bound,
and the segment-tree moment invariant for linear-weight sliding windows.
-/

namespace Mo221633Proof

open OMA.S_mo_221633
open Polynomial
open scoped BigOperators

section Karatsuba

private lemma decode_zipCoeffs_add :
    ∀ (h : ℕ) (a b : Coeffs h),
      decode h (zipCoeffs (· + ·) h a b) = decode h a + decode h b := by
  intro h
  induction h with
  | zero =>
    intro a b
    dsimp [Coeffs] at a b
    simp only [decode, zipCoeffs]
    exact map_add (C : ℝ →+* Poly) a b
  | succ h ih =>
    intro a b
    simp only [decode, zipCoeffs, ih]
    ring

private lemma decode_zipCoeffs_sub :
    ∀ (h : ℕ) (a b : Coeffs h),
      decode h (zipCoeffs (· - ·) h a b) = decode h a - decode h b := by
  intro h
  induction h with
  | zero =>
    intro a b
    dsimp [Coeffs] at a b
    simp only [decode, zipCoeffs]
    exact map_sub (C : ℝ →+* Poly) a b
  | succ h ih =>
    intro a b
    simp only [decode, zipCoeffs, ih]
    ring

lemma multiply_spec :
    ∀ (h : ℕ) (a b : Coeffs h),
      decode (h + 1) (multiply h a b).1 = decode h a * decode h b ∧
      (multiply h a b).2 + 8 * 2 ^ h = 9 * 3 ^ h := by
  intro h
  induction h with
  | zero =>
    intro a b
    dsimp [Coeffs] at a b
    constructor
    · simp only [multiply, decode, pow_zero, pow_one, map_zero, mul_zero, add_zero]
      exact map_mul (C : ℝ →+* Poly) a b
    · simp [multiply]
  | succ h ih =>
    intro a b
    obtain ⟨hl_dec, hl_cnt⟩ := ih a.1 b.1
    obtain ⟨hu_dec, hu_cnt⟩ := ih a.2 b.2
    obtain ⟨hm_dec, hm_cnt⟩ := ih (zipCoeffs (· + ·) h a.1 a.2) (zipCoeffs (· + ·) h b.1 b.2)
    set l := multiply h a.1 b.1
    set u := multiply h a.2 b.2
    set m := multiply h (zipCoeffs (· + ·) h a.1 a.2) (zipCoeffs (· + ·) h b.1 b.2)
    set cross := zipCoeffs (· - ·) (h + 1) (zipCoeffs (· - ·) (h + 1) m.1 l.1) u.1
    constructor
    · have hcross : decode (h + 1) cross =
          decode (h + 1) m.1 - decode (h + 1) l.1 - decode (h + 1) u.1 := by
        simp only [cross, decode_zipCoeffs_sub]
      have hcross_split : decode (h + 1) cross =
          decode h cross.1 + X ^ (2 ^ h) * decode h cross.2 := rfl
      have hl_split : decode (h + 1) l.1 =
          decode h l.1.1 + X ^ (2 ^ h) * decode h l.1.2 := rfl
      have hu_split : decode (h + 1) u.1 =
          decode h u.1.1 + X ^ (2 ^ h) * decode h u.1.2 := rfl
      have hX2 : (X : Poly) ^ (2 ^ (h + 1)) = X ^ (2 ^ h) * X ^ (2 ^ h) := by
        rw [← pow_add, show 2 ^ h + 2 ^ h = 2 ^ (h + 1) by rw [pow_succ]; ring]
      have hm_eval : decode (h + 1) m.1 =
          (decode h a.1 + decode h a.2) * (decode h b.1 + decode h b.2) := by
        rw [hm_dec, decode_zipCoeffs_add, decode_zipCoeffs_add]
      change decode (h + 2)
          ((l.1.1, zipCoeffs (· + ·) h l.1.2 cross.1),
           (zipCoeffs (· + ·) h u.1.1 cross.2, u.1.2)) =
        (decode h a.1 + X ^ (2 ^ h) * decode h a.2) *
          (decode h b.1 + X ^ (2 ^ h) * decode h b.2)
      simp only [decode, decode_zipCoeffs_add]
      have hgoal :
          (decode h l.1.1 + X ^ (2 ^ h) * (decode h l.1.2 + decode h cross.1)) +
              X ^ (2 ^ (h + 1)) * ((decode h u.1.1 + decode h cross.2) + X ^ (2 ^ h) * decode h u.1.2) =
            decode (h + 1) l.1 + X ^ (2 ^ h) * decode (h + 1) cross +
              X ^ (2 ^ (h + 1)) * decode (h + 1) u.1 := by
        rw [hl_split, hu_split, hcross_split, hX2]
        ring
      rw [hgoal, hcross, hl_dec, hu_dec, hm_eval, hX2]
      ring
    · change l.2 + u.2 + m.2 + 8 * 2 ^ h + 8 * 2 ^ (h + 1) = 9 * 3 ^ (h + 1)
      have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ']
      have h3 : 3 ^ (h + 1) = 3 * 3 ^ h := by rw [pow_succ']
      rw [h2, h3]
      omega

end Karatsuba

section GroupTableAndScan

private lemma coeff_decode_pack :
    ∀ (h : ℕ) (f : ℕ → ℝ) (n : ℕ),
      (decode h (pack h f)).coeff n = if n < 2 ^ h then f n else 0 := by
  intro h
  induction h with
  | zero =>
    intro f n
    cases n with
    | zero => simp [decode, pack]
    | succ n => simp [decode, pack]
  | succ h ih =>
    intro f n
    simp only [decode, pack, coeff_add, coeff_X_pow_mul', ih]
    by_cases hn : n < 2 ^ h
    · have hn1 : n < 2 ^ (h + 1) := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ h))
      have hnot : ¬ 2 ^ h ≤ n := Nat.not_le_of_lt hn
      simp [hn, hn1, hnot]
    · have hle : 2 ^ h ≤ n := Nat.le_of_not_lt hn
      have h2 : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
      by_cases hn2 : n < 2 ^ (h + 1)
      · have hsub : n - 2 ^ h < 2 ^ h := by omega
        have hadd : 2 ^ h + (n - 2 ^ h) = n := Nat.add_sub_cancel' hle
        simp [hn, hle, hn2, hsub, hadd]
      · have hsub : ¬ n - 2 ^ h < 2 ^ h := by omega
        simp [hn, hle, hn2, hsub]

private lemma decode_pack_eq_of_coeff_zero {h : ℕ} {P : Poly}
    (hP : ∀ n, 2 ^ h ≤ n → P.coeff n = 0) :
    decode h (pack h P.coeff) = P := by
  ext n
  rw [coeff_decode_pack]
  by_cases hn : n < 2 ^ h
  · simp [hn]
  · simp [hn, hP n (Nat.le_of_not_lt hn)]

private lemma groupPoly_nil : groupPoly [] = 0 := by simp [groupPoly]

private lemma groupPoly_cons (a : ℕ) (as : List ℕ) :
    groupPoly (a :: as) = X ^ a + groupPoly as := by
  simp [groupPoly]

private lemma mass_nil (f : ℕ → ℝ) : mass f [] = 0 := by simp [mass]

private lemma mass_cons (f : ℕ → ℝ) (a : ℕ) (as : List ℕ) :
    mass f (a :: as) = f a + mass f as := by
  simp [mass]

private lemma groupPoly_coeff_zero {h : ℕ} {g : List ℕ} (hg : ∀ i ∈ g, i < 2 ^ h)
    {n : ℕ} (hn : 2 ^ h ≤ n) :
    (groupPoly g).coeff n = 0 := by
  induction g with
  | nil => simp [groupPoly]
  | cons a as ih =>
    rw [groupPoly_cons, coeff_add, coeff_X_pow]
    have ha : a < 2 ^ h := hg a (by simp)
    have hne : n ≠ a := by omega
    rw [if_neg hne, zero_add]
    exact ih (fun i hi => hg i (by simp [hi]))

private lemma weightPoly_coeff {k : ℕ} (w : ℕ → ℝ) (n : ℕ) :
    (weightPoly k w).coeff n = if n < k then w (k - 1 - n) else 0 := by
  simp only [weightPoly, finsetSum_coeff, coeff_monomial]
  by_cases hn : n < k
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp
    · intro q _ hqn
      simp [hqn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [if_neg hn]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hqk : q < k := Finset.mem_range.mp hq
    have hne : q ≠ n := by omega
    simp [hne]

private lemma weightPoly_coeff_zero {h k : ℕ} (w : ℕ → ℝ) (hk : k ≤ 2 ^ h)
    {n : ℕ} (hn : 2 ^ h ≤ n) :
    (weightPoly k w).coeff n = 0 := by
  rw [weightPoly_coeff]
  have hnot : ¬ n < k := by omega
  simp [hnot]

private lemma groupPoly_mul_weightPoly_coeff {k t : ℕ} (hk : 0 < k) (w : ℕ → ℝ) (g : List ℕ) :
    (groupPoly g * weightPoly k w).coeff (t + k - 1) = mass (charge k t w) g := by
  induction g with
  | nil => simp [groupPoly, mass]
  | cons a as ih =>
    rw [groupPoly_cons, add_mul, coeff_add, mass_cons]
    have hsingle : ((X : Poly) ^ a * weightPoly k w).coeff (t + k - 1) = charge k t w a := by
      rw [coeff_X_pow_mul']
      by_cases ha : a ≤ t + k - 1
      · rw [if_pos ha, weightPoly_coeff]
        by_cases hsub : t + k - 1 - a < k
        · have hrange : t ≤ a ∧ a < t + k := by omega
          have heq : k - 1 - (t + k - 1 - a) = a - t := by omega
          simp [charge, hsub, hrange, heq]
        · have hnot : ¬ (t ≤ a ∧ a < t + k) := by omega
          simp [charge, hsub, hnot]
      · have hnot : ¬ (t ≤ a ∧ a < t + k) := by omega
        simp [charge, ha, hnot]
    rw [hsingle, ih]

private lemma groupTable_coeff_eq {d k t : ℕ} (w : ℕ → ℝ) (g : List ℕ)
    (hk : 0 < k) (hkd : k ≤ 4 ^ d) (hg : ∀ i ∈ g, i < 2 * 4 ^ d) :
    (groupTable (2 * d + 1) k w g).coeff (t + k - 1) = mass (charge k t w) g := by
  have hpow : 2 * 4 ^ d = 2 ^ (2 * d + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 d, pow_succ']
  have hkd' : k ≤ 2 ^ (2 * d + 1) := by omega
  have hg' : ∀ i ∈ g, i < 2 ^ (2 * d + 1) := by
    intro i hi
    rw [← hpow]
    exact hg i hi
  unfold groupTable
  rw [(multiply_spec (2 * d + 1) _ _).1]
  rw [decode_pack_eq_of_coeff_zero (fun n hn => groupPoly_coeff_zero hg' hn)]
  rw [decode_pack_eq_of_coeff_zero (fun n hn => weightPoly_coeff_zero w hkd' hn)]
  exact groupPoly_mul_weightPoly_coeff hk w g

private lemma buckets_length :
    ∀ (c w : ℕ) (xs : List ℕ), (buckets c w xs).length = c := by
  intro c
  induction c with
  | zero => intro w xs; simp [buckets]
  | succ c ih =>
    intro w xs
    simp [buckets, ih]

private lemma buckets_elem_length_le :
    ∀ (c w : ℕ) (xs : List ℕ) (g : List ℕ), g ∈ buckets c w xs → g.length ≤ w := by
  intro c
  induction c with
  | zero => intro w xs g hg; simp [buckets] at hg
  | succ c ih =>
    intro w xs g hg
    simp only [buckets, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact List.length_take_le w xs
    · exact ih w (xs.drop w) g hg

private lemma buckets_flatten :
    ∀ (c w : ℕ) (xs : List ℕ), xs.length ≤ c * w → (buckets c w xs).flatten = xs := by
  intro c
  induction c with
  | zero =>
    intro w xs hlen
    simp only [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hlen
    subst hlen
    simp [buckets]
  | succ c ih =>
    intro w xs hlen
    simp only [buckets, List.flatten_cons]
    have hdrop : (xs.drop w).length ≤ c * w := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at hlen
      omega
    rw [ih w (xs.drop w) hdrop, List.take_append_drop]

private lemma mass_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (xs : List ℕ) : 0 ≤ mass f xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    rw [mass_cons]
    exact add_nonneg (hf a) ih

private lemma mass_append (f : ℕ → ℝ) (xs ys : List ℕ) :
    mass f (xs ++ ys) = mass f xs + mass f ys := by
  simp [mass]

private lemma mass_le_of_le {f g : ℕ → ℝ} (hfg : ∀ i, f i ≤ g i) (xs : List ℕ) :
    mass f xs ≤ mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    rw [mass_cons, mass_cons]
    exact add_le_add (hfg a) ih

private lemma mass_eq_of_forall {f g : ℕ → ℝ} (xs : List ℕ) (h : ∀ i ∈ xs, f i = g i) :
    mass f xs = mass g xs := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    rw [mass_cons, mass_cons]
    rw [h a (by simp), ih (fun i hi => h i (by simp [hi]))]

private lemma mass_eq_zero_of_forall {f : ℕ → ℝ} (xs : List ℕ) (h : ∀ i ∈ xs, f i = 0) :
    mass f xs = 0 := by
  induction xs with
  | nil => simp [mass]
  | cons a as ih =>
    rw [mass_cons]
    rw [h a (by simp), zero_add, ih (fun i hi => h i (by simp [hi]))]

private lemma mass_perm {f : ℕ → ℝ} {xs ys : List ℕ} (h : xs.Perm ys) :
    mass f xs = mass f ys :=
  (h.map f).sum_eq

private lemma scan_spec (x f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∀ (xs : List ℕ) (target : ℝ),
      xs.Pairwise (fun i j => x i ≤ x j) →
      0 < target → target ≤ mass f xs →
      ∃ i, (scan f xs target).1 = some i ∧ i ∈ xs ∧ 0 < f i ∧
        lowerMedian x f xs target (x i) ∧ (scan f xs target).2 ≤ xs.length := by
  intro xs
  induction xs with
  | nil =>
    intro target _ hpos hle
    simp [mass] at hle
    linarith
  | cons a as ih =>
    intro target hpair hpos hle
    rw [List.pairwise_cons] at hpair
    obtain ⟨hhead, htail⟩ := hpair
    by_cases hhit : target ≤ f a
    · refine ⟨a, ?_, by simp, lt_of_lt_of_le hpos hhit, ?_, ?_⟩
      · simp [scan, hhit]
      · constructor
        · have hz : mass (fun i => if x i < x a then f i else 0) (a :: as) = 0 := by
            refine mass_eq_zero_of_forall _ fun i hi => ?_
            simp only [List.mem_cons] at hi
            rcases hi with rfl | hi
            · simp
            · have hle_a : x a ≤ x i := hhead i hi
              simp [not_lt_of_ge hle_a]
          rw [hz]
          exact hpos
        · rw [mass_cons, if_pos le_rfl]
          have hnonneg : 0 ≤ mass (fun i => if x i ≤ x a then f i else 0) as :=
            mass_nonneg (fun i => by split_ifs <;> [exact hf i; exact le_rfl]) as
          linarith
      · simp [scan, hhit]
    · have hlt : f a < target := lt_of_not_ge hhit
      have hpos' : 0 < target - f a := sub_pos.mpr hlt
      have hle' : target - f a ≤ mass f as := by
        rw [mass_cons] at hle
        linarith
      obtain ⟨r, hr_eq, hr_mem, hr_f, hr_med, hr_cnt⟩ := ih (target - f a) htail hpos' hle'
      have har : x a ≤ x r := hhead r hr_mem
      refine ⟨r, ?_, by simp [hr_mem], hr_f, ?_, ?_⟩
      · simp [scan, hhit, hr_eq]
      · constructor
        · rw [mass_cons]
          rcases lt_or_eq_of_le har with har_lt | har_eq
          · rw [if_pos har_lt]
            linarith [hr_med.1]
          · rw [har_eq, if_neg (lt_irrefl _), zero_add]
            linarith [hr_med.1, hf a]
        · rw [mass_cons, if_pos har]
          linarith [hr_med.2]
      · simp only [scan, hhit, ↓reduceIte, List.length_cons]
        omega

private lemma chooseGroup_spec (x f : ℕ → ℝ) (table : List ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (W : ℕ) :
    ∀ (gs : List (List ℕ)) (target : ℝ),
      gs.flatten.Pairwise (fun i j => x i ≤ x j) →
      (∀ g ∈ gs, g.length ≤ W) →
      (∀ g ∈ gs, table g = mass f g) →
      0 < target → target ≤ mass f gs.flatten →
      ∃ i, (chooseGroup f table gs target).1 = some i ∧ i ∈ gs.flatten ∧ 0 < f i ∧
        lowerMedian x f gs.flatten target (x i) ∧
        (chooseGroup f table gs target).2 ≤ gs.length + W := by
  intro gs
  induction gs with
  | nil =>
    intro target _ _ _ hpos hle
    simp [mass] at hle
    linarith
  | cons g gs ih =>
    intro target hpair hlen htab hpos hle
    simp only [List.flatten_cons] at hpair hle ⊢
    have hpair_g : g.Pairwise (fun i j => x i ≤ x j) :=
      hpair.sublist (List.sublist_append_left g gs.flatten)
    have hpair_gs : gs.flatten.Pairwise (fun i j => x i ≤ x j) :=
      hpair.sublist (List.sublist_append_right g gs.flatten)
    have hcross : ∀ a ∈ g, ∀ b ∈ gs.flatten, x a ≤ x b := by
      intro a ha b hb
      exact (List.pairwise_append.mp hpair).2.2 a ha b hb
    have htab_g : table g = mass f g := htab g (by simp)
    have hlen_g : g.length ≤ W := hlen g (by simp)
    by_cases hhit : target ≤ table g
    · have hle_g : target ≤ mass f g := by rw [← htab_g]; exact hhit
      obtain ⟨r, hr_eq, hr_mem, hr_f, hr_med, hr_cnt⟩ :=
        scan_spec x f hf g target hpair_g hpos hle_g
      refine ⟨r, ?_, List.mem_append_left _ hr_mem, hr_f, ?_, ?_⟩
      · simp [chooseGroup, hhit, hr_eq]
      · constructor
        · rw [mass_append]
          have hz : mass (fun i => if x i < x r then f i else 0) gs.flatten = 0 := by
            refine mass_eq_zero_of_forall _ fun b hb => ?_
            have hrb : x r ≤ x b := hcross r hr_mem b hb
            simp [not_lt_of_ge hrb]
          rw [hz, add_zero]
          exact hr_med.1
        · rw [mass_append]
          have hnonneg : 0 ≤ mass (fun i => if x i ≤ x r then f i else 0) gs.flatten :=
            mass_nonneg (fun i => by split_ifs <;> [exact hf i; exact le_rfl]) _
          linarith [hr_med.2]
      · simp only [chooseGroup, hhit, ↓reduceIte, List.length_cons]
        omega
    · have hlt : mass f g < target := by
        rw [← htab_g]
        exact lt_of_not_ge hhit
      have hpos' : 0 < target - mass f g := sub_pos.mpr hlt
      have hle' : target - mass f g ≤ mass f gs.flatten := by
        rw [mass_append] at hle
        linarith
      obtain ⟨r, hr_eq, hr_mem, hr_f, hr_med, hr_cnt⟩ :=
        ih (target - table g) hpair_gs (fun g' hg' => hlen g' (by simp [hg']))
          (fun g' hg' => htab g' (by simp [hg'])) (by rw [htab_g]; exact hpos')
          (by rw [htab_g]; exact hle')
      rw [htab_g] at hr_med
      refine ⟨r, ?_, List.mem_append_right _ hr_mem, hr_f, ?_, ?_⟩
      · simp [chooseGroup, hhit, hr_eq]
      · constructor
        · rw [mass_append]
          have hle_part : mass (fun i => if x i < x r then f i else 0) g ≤ mass f g := by
            refine mass_le_of_le (fun i => ?_) g
            split_ifs
            · exact le_rfl
            · exact hf i
          linarith [hr_med.1]
        · rw [mass_append]
          have heq_part : mass (fun i => if x i ≤ x r then f i else 0) g = mass f g := by
            refine mass_eq_of_forall g fun a ha => ?_
            rw [if_pos (hcross a ha r hr_mem)]
          rw [heq_part]
          linarith [hr_med.2]
      · simp only [chooseGroup, hhit, ↓reduceIte, List.length_cons]
        omega

private lemma mass_range_eq_sum (f : ℕ → ℝ) :
    ∀ m : ℕ, mass f (List.range m) = ∑ i ∈ Finset.range m, f i := by
  intro m
  induction m with
  | zero => simp [mass]
  | succ m ih =>
    rw [List.range_succ, mass, List.map_append, List.sum_append, Finset.sum_range_succ, ← ih]
    simp [mass]

private lemma mass_charge_range {k m t : ℕ} (w : ℕ → ℝ) (htm : t + k ≤ m) :
    mass (charge k t w) (List.range m) = ∑ j ∈ Finset.range k, w j := by
  rw [mass_range_eq_sum]
  have hsub : Finset.range m =
      Finset.filter (fun i => t ≤ i ∧ i < t + k) (Finset.range m) ∪
      Finset.filter (fun i => ¬ (t ≤ i ∧ i < t + k)) (Finset.range m) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have hdisj : Disjoint
      (Finset.filter (fun i => t ≤ i ∧ i < t + k) (Finset.range m))
      (Finset.filter (fun i => ¬ (t ≤ i ∧ i < t + k)) (Finset.range m)) :=
    Finset.disjoint_filter_filter_not _ _ _
  rw [hsub, Finset.sum_union hdisj]
  have hz : ∑ i ∈ Finset.filter (fun i => ¬ (t ≤ i ∧ i < t + k)) (Finset.range m),
      charge k t w i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot := (Finset.mem_filter.mp hi).2
    simp [charge, hnot]
  rw [hz, add_zero]
  refine Finset.sum_nbij' (fun i => i - t) (fun j => t + j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, by omega⟩⟩
  · intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    omega
  · intro j _
    omega
  · intro i hi
    have hcond := (Finset.mem_filter.mp hi).2
    simp [charge, hcond]

private lemma lowerMedian_perm {x f : ℕ → ℝ} {xs ys : List ℕ} (hperm : xs.Perm ys)
    {target v : ℝ} (h : lowerMedian x f xs target v) :
    lowerMedian x f ys target v := by
  refine ⟨?_, ?_⟩
  · rw [← mass_perm hperm]
    exact h.1
  · rw [← mass_perm hperm]
    exact h.2

lemma group_scan_spec :
    ∀ (d k m t : ℕ) (x w : ℕ → ℝ), 0 < k → k ≤ 4 ^ d → m ≤ 2 * 4 ^ d → t + k ≤ m →
      (∀ j < k, 0 ≤ w j) → 0 < (∑ j ∈ Finset.range k, w j) →
      let gs := buckets (groupCount d) (3 ^ d) (inOrder x m)
      let f := charge k t w
      let half := (∑ j ∈ Finset.range k, w j) / 2
      let table := fun g => (groupTable (2 * d + 1) k w g).coeff (t + k - 1)
      let out := chooseGroup f table gs half
      ∃ i, out.1 = some i ∧ t ≤ i ∧ i < t + k ∧
        lowerMedian x f (List.range m) half (x i) ∧ out.2 ≤ groupCount d + 3 ^ d := by
  intro d k m t x w hk hkd hm htm hw_nonneg hw_pos
  dsimp only
  set gs := buckets (groupCount d) (3 ^ d) (inOrder x m)
  set f := charge k t w
  set half := (∑ j ∈ Finset.range k, w j) / 2
  set table := fun g => (groupTable (2 * d + 1) k w g).coeff (t + k - 1)
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f, charge]
    split_ifs with hi
    · exact hw_nonneg (i - t) (by omega)
    · exact le_rfl
  have hperm : (inOrder x m).Perm (List.range m) := List.mergeSort_perm _ _
  have hlen_ord : (inOrder x m).length = m := by
    rw [hperm.length_eq, List.length_range]
  have hmul_le : m ≤ groupCount d * 3 ^ d := by
    have h3pos : 0 < 3 ^ d := pow_pos (by norm_num) d
    have hlt := Nat.lt_div_mul_add h3pos (a := 2 * 4 ^ d)
    have hgc : groupCount d = 2 * 4 ^ d / 3 ^ d + 1 := rfl
    rw [hgc, add_mul, one_mul]
    omega
  have hflat : gs.flatten = inOrder x m := buckets_flatten _ _ _ (by rw [hlen_ord]; exact hmul_le)
  have hpair_ord : (inOrder x m).Pairwise (fun i j => x i ≤ x j) := by
    have hpw : (inOrder x m).Pairwise (fun i j => decide (x i ≤ x j) = true) :=
      List.pairwise_mergeSort
        (le := fun i j : ℕ => decide (x i ≤ x j))
        (fun a b c => by simp only [decide_eq_true_eq]; exact le_trans)
        (fun a b => by
          by_cases hab : x a ≤ x b
          · simp [hab]
          · simp [hab, le_of_not_ge])
        (List.range m)
    exact hpw.imp fun {a b} hab => of_decide_eq_true hab
  have hpair_flat : gs.flatten.Pairwise (fun i j => x i ≤ x j) := by
    rw [hflat]
    exact hpair_ord
  have htab : ∀ g ∈ gs, table g = mass f g := by
    intro g hg
    apply groupTable_coeff_eq w g hk hkd
    intro i hi
    have hi_flat : i ∈ gs.flatten := List.mem_flatten.mpr ⟨g, hg, hi⟩
    rw [hflat] at hi_flat
    have hi_range : i ∈ List.range m := hperm.subset hi_flat
    have hi_m : i < m := List.mem_range.mp hi_range
    omega
  have hlen_gs : gs.length = groupCount d := buckets_length _ _ _
  have hlen_elem : ∀ g ∈ gs, g.length ≤ 3 ^ d := fun g hg => buckets_elem_length_le _ _ _ g hg
  have hhalf_pos : 0 < half := by dsimp [half]; linarith
  have hhalf_le : half ≤ mass f gs.flatten := by
    rw [hflat, mass_perm hperm, mass_charge_range w htm]
    dsimp [half]
    linarith
  obtain ⟨i, hi_eq, hi_mem, hi_pos, hi_med, hi_cnt⟩ :=
    chooseGroup_spec x f table hf_nonneg (3 ^ d) gs half hpair_flat hlen_elem htab hhalf_pos hhalf_le
  have hi_range : t ≤ i ∧ i < t + k := by
    by_contra hnot
    have hz : f i = 0 := by simp [f, charge, hnot]
    linarith
  refine ⟨i, hi_eq, hi_range.1, hi_range.2, ?_, ?_⟩
  · rw [hflat] at hi_med
    exact lowerMedian_perm hperm hi_med
  · rw [hlen_gs] at hi_cnt
    exact hi_cnt

end GroupTableAndScan

section ArithmeticAndTree

lemma work_bound (d : ℕ) :
    groupCount d * (9 * 3 ^ (2 * d + 1)) + 4 ^ d * (groupCount d + 3 ^ d) ≤ 85 * 4 ^ d * 3 ^ d := by
  have hdiv : (2 * 4 ^ d / 3 ^ d) * 3 ^ d ≤ 2 * 4 ^ d := Nat.div_mul_le_self (2 * 4 ^ d) (3 ^ d)
  have h3le4 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have hgc_mul : groupCount d * 3 ^ d ≤ 3 * 4 ^ d := by
    unfold groupCount
    rw [add_mul, one_mul]
    omega
  have hpow3 : 3 ^ (2 * d + 1) = 3 * 3 ^ d * 3 ^ d := by
    rw [pow_succ', two_mul, pow_add]
    ring
  have hterm1 : groupCount d * (9 * 3 ^ (2 * d + 1)) ≤ 81 * 4 ^ d * 3 ^ d := by
    rw [hpow3]
    calc groupCount d * (9 * (3 * 3 ^ d * 3 ^ d))
        = 27 * (groupCount d * 3 ^ d) * 3 ^ d := by ring
      _ ≤ 27 * (3 * 4 ^ d) * 3 ^ d := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 27 hgc_mul)
      _ = 81 * 4 ^ d * 3 ^ d := by ring
  have h4le9 : 4 ^ d ≤ 3 ^ d * 3 ^ d := by
    have h : 4 ^ d ≤ 9 ^ d := Nat.pow_le_pow_left (by norm_num) d
    have h9 : 9 ^ d = 3 ^ d * 3 ^ d := by
      rw [show (9 : ℕ) = 3 * 3 by norm_num, mul_pow]
    omega
  have h3pos : 0 < 3 ^ d := pow_pos (by norm_num) d
  have hdiv2 : 2 * 4 ^ d / 3 ^ d ≤ 2 * 3 ^ d := by
    rw [Nat.div_le_iff_le_mul_add_pred h3pos]
    nlinarith
  have h1le3 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
  have hgc_le : groupCount d ≤ 3 * 3 ^ d := by
    unfold groupCount
    omega
  have hterm2 : 4 ^ d * (groupCount d + 3 ^ d) ≤ 4 * 4 ^ d * 3 ^ d := by
    calc 4 ^ d * (groupCount d + 3 ^ d)
        ≤ 4 ^ d * (4 * 3 ^ d) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * 4 ^ d * 3 ^ d := by ring
  calc groupCount d * (9 * 3 ^ (2 * d + 1)) + 4 ^ d * (groupCount d + 3 ^ d)
      ≤ 81 * 4 ^ d * 3 ^ d + 4 * 4 ^ d * 3 ^ d := Nat.add_le_add hterm1 hterm2
    _ = 85 * 4 ^ d * 3 ^ d := by ring

lemma triangleWeight_eq (t r i : ℕ) :
    triangleWeight t r i =
      (if t ≤ i ∧ i ≤ t + r then (i : ℤ) + 1 - t else 0) +
      (if t + r < i ∧ i ≤ t + 2 * r then (t : ℤ) + 2 * r + 1 - i else 0) := by
  unfold triangleWeight
  by_cases h1 : t ≤ i ∧ i ≤ t + r
  · have h2 : ¬ (t + r < i ∧ i ≤ t + 2 * r) := by omega
    have h3 : t ≤ i ∧ i ≤ t + 2 * r := by omega
    have hsub1 : i - (t + r) = 0 := by omega
    have hsub2 : t + r - i ≤ r := by omega
    rw [if_pos h3, if_pos h1, if_neg h2, hsub1, zero_add]
    have hle : t + r - i ≤ r + 1 := by omega
    rw [Int.ofNat_sub hle, Int.ofNat_sub (by omega : i ≤ t + r)]
    push_cast
    ring
  · by_cases h2 : t + r < i ∧ i ≤ t + 2 * r
    · have h3 : t ≤ i ∧ i ≤ t + 2 * r := by omega
      have hsub2 : t + r - i = 0 := by omega
      rw [if_pos h3, if_neg h1, if_pos h2, hsub2, add_zero]
      have hle : i - (t + r) ≤ r + 1 := by omega
      rw [Int.ofNat_sub hle, Int.ofNat_sub (by omega : t + r ≤ i)]
      push_cast
      ring
    · have h3 : ¬ (t ≤ i ∧ i ≤ t + 2 * r) := by omega
      simp [h1, h2, h3]

lemma buildTree_consistent (F : ℕ → ℕ → Moments) (labels : ℕ → ℕ) :
    ∀ (h off : ℕ), consistent F h off (buildTree F labels h off) := by
  intro h
  induction h with
  | zero =>
    intro off
    simp [buildTree, consistent]
  | succ h ih =>
    intro off
    simp only [buildTree, joinTree, consistent]
    exact ⟨trivial, ih off, ih (off + 2 ^ h)⟩

private lemma readMoments_add (t r : ℕ) (z₁ z₂ : Moments) :
    readMoments t r (z₁ + z₂) = readMoments t r z₁ + readMoments t r z₂ := by
  simp only [readMoments, Prod.fst_add, Prod.snd_add]
  push_cast
  ring

private lemma readMoments_moments (t r i : ℕ) :
    readMoments t r (moments t r i) = (triangleWeight t r i : ℝ) := by
  rw [triangleWeight_eq]
  unfold moments readMoments
  by_cases h1 : t ≤ i ∧ i ≤ t + r
  · have h2 : ¬ (t + r < i ∧ i ≤ t + 2 * r) := by omega
    simp only [h1, and_self, ↓reduceIte, h2, add_zero]
    push_cast
    ring
  · by_cases h2 : t + r < i ∧ i ≤ t + 2 * r
    · simp [h1, h2]
    · simp [h1, h2]

private lemma readMoments_totals {t r h off : ℕ} {tree : RankTree h}
    (hc : consistent (fun _ => moments t r) h off tree) :
    readMoments t r (totals tree) = mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) := by
  induction tree generalizing off with
  | leaf i s =>
    simp only [consistent] at hc
    subst hc
    simp [totals, positions, mass, readMoments_moments]
  | fork l u s ihl ihu =>
    simp only [consistent] at hc
    rcases hc with ⟨hs, hcl, hcu⟩
    change readMoments t r s = _
    rw [hs, readMoments_add, ihl hcl, ihu hcu, ← mass_append]
    rfl

private lemma triangleWeight_nonneg (t r i : ℕ) : 0 ≤ (triangleWeight t r i : ℝ) := by
  unfold triangleWeight
  split_ifs
  · exact_mod_cast Int.natCast_nonneg _
  · simp

private lemma rankSearch_mem {t r h : ℕ} (tree : RankTree h) (a : ℝ) :
    (rankSearch t r h tree a).1 ∈ positions tree := by
  induction tree generalizing a with
  | leaf i s => simp [rankSearch, positions]
  | fork l u s ihl ihu =>
    simp only [rankSearch, positions, List.mem_append]
    split_ifs
    · exact Or.inl (ihl a)
    · exact Or.inr (ihu (a - readMoments t r (totals l)))

lemma rankSearch_spec :
    ∀ (t r h off : ℕ) (tree : RankTree h) (x : ℕ → ℝ) (a : ℝ),
      consistent (fun _ => moments t r) h off tree →
      (positions tree).Pairwise (fun i j => x i ≤ x j) → 0 < a →
      a ≤ mass (fun i => (triangleWeight t r i : ℝ)) (positions tree) →
      let answer := rankSearch t r h tree a
      lowerMedian x (fun i => (triangleWeight t r i : ℝ)) (positions tree) a (x answer.1) ∧
        answer.2 = h := by
  intro t r h
  induction h with
  | zero =>
    intro off tree x a hc hpair ha hle
    cases tree with
    | leaf i s =>
      simp only [rankSearch, positions, mass, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero] at hle ⊢
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · simp [mass, ha]
      · simp [mass, hle]
  | succ h ih =>
    intro off tree x a hc hpair ha hle
    cases tree with
    | fork l u s =>
      simp only [consistent] at hc
      rcases hc with ⟨_, hcl, hcu⟩
      simp only [positions] at hpair hle ⊢
      have hpair_l : (positions l).Pairwise (fun i j => x i ≤ x j) :=
        hpair.sublist (List.sublist_append_left _ _)
      have hpair_u : (positions u).Pairwise (fun i j => x i ≤ x j) :=
        hpair.sublist (List.sublist_append_right _ _)
      have hcross : ∀ c ∈ positions l, ∀ b ∈ positions u, x c ≤ x b :=
        fun c hc' b hb' => (List.pairwise_append.mp hpair).2.2 c hc' b hb'
      set f : ℕ → ℝ := fun i => (triangleWeight t r i : ℝ)
      have hf_nonneg : ∀ i, 0 ≤ f i := triangleWeight_nonneg t r
      have hleft_mass : readMoments t r (totals l) = mass f (positions l) :=
        readMoments_totals hcl
      by_cases hhit : a ≤ readMoments t r (totals l)
      · have hle_l : a ≤ mass f (positions l) := by rw [← hleft_mass]; exact hhit
        obtain ⟨hmed_l, hcnt_l⟩ := ih off l x a hcl hpair_l ha hle_l
        have hmem_l : (rankSearch t r h l a).1 ∈ positions l := rankSearch_mem l a
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [rankSearch, hhit, ↓reduceIte]
          rw [mass_append]
          have hz : mass (fun i => if x i < x (rankSearch t r h l a).1 then f i else 0)
              (positions u) = 0 := by
            refine mass_eq_zero_of_forall _ fun b hb => ?_
            have hle_b := hcross _ hmem_l b hb
            simp [not_lt_of_ge hle_b]
          rw [hz, add_zero]
          exact hmed_l.1
        · simp only [rankSearch, hhit, ↓reduceIte]
          rw [mass_append]
          have hnonneg : 0 ≤ mass (fun i => if x i ≤ x (rankSearch t r h l a).1 then f i else 0)
              (positions u) :=
            mass_nonneg (fun i => by split_ifs <;> [exact hf_nonneg i; exact le_rfl]) _
          linarith [hmed_l.2]
        · simp only [rankSearch, hhit, ↓reduceIte]
          omega
      · have hlt : mass f (positions l) < a := by
          rw [← hleft_mass]
          exact lt_of_not_ge hhit
        have ha' : 0 < a - mass f (positions l) := sub_pos.mpr hlt
        have hle_u : a - mass f (positions l) ≤ mass f (positions u) := by
          rw [mass_append] at hle
          linarith
        obtain ⟨hmed_u, hcnt_u⟩ :=
          ih (off + 2 ^ h) u x (a - readMoments t r (totals l)) hcu hpair_u
            (by rw [hleft_mass]; exact ha') (by rw [hleft_mass]; exact hle_u)
        have hmem_u : (rankSearch t r h u (a - readMoments t r (totals l))).1 ∈ positions u :=
          rankSearch_mem u _
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [rankSearch, hhit, ↓reduceIte]
          rw [mass_append]
          have hle_part :
              mass (fun i => if x i < x (rankSearch t r h u (a - readMoments t r (totals l))).1
                then f i else 0) (positions l) ≤ mass f (positions l) := by
            refine mass_le_of_le (fun i => ?_) _
            split_ifs
            · exact le_rfl
            · exact hf_nonneg i
          linarith [hmed_u.1, hle_part, hleft_mass]
        · simp only [rankSearch, hhit, ↓reduceIte]
          rw [mass_append]
          have heq_part :
              mass (fun i => if x i ≤ x (rankSearch t r h u (a - readMoments t r (totals l))).1
                then f i else 0) (positions l) = mass f (positions l) := by
            refine mass_eq_of_forall _ fun c hc' => ?_
            rw [if_pos (hcross c hc' _ hmem_u)]
          rw [heq_part]
          linarith [hmed_u.2, hleft_mass]
        · simp only [rankSearch, hhit, ↓reduceIte]
          omega

private lemma consistent_congr {F G : ℕ → ℕ → Moments} {h off : ℕ} {tree : RankTree h}
    (hc : consistent F h off tree)
    (hfg : ∀ p, off ≤ p → p < off + 2 ^ h → F p = G p) :
    consistent G h off tree := by
  induction tree generalizing off with
  | leaf i s =>
    simp only [consistent] at hc ⊢
    rw [hc, hfg off le_rfl (by simp)]
  | fork l u s ihl ihu =>
    simp only [consistent] at hc ⊢
    rcases hc with ⟨hs, hcl, hcu⟩
    refine ⟨hs, ?_, ?_⟩
    · exact ihl hcl (fun p hp1 hp2 => hfg p hp1 (by rw [pow_succ]; omega))
    · exact ihu hcu (fun p hp1 hp2 => hfg p (by omega) (by rw [pow_succ]; omega))

lemma rankWrite_spec :
    ∀ (h off rank : ℕ) (z : ℕ → Moments) (F : ℕ → ℕ → Moments) (tree : RankTree h),
      consistent F h off tree →
      let updated := rankWrite rank z h off tree
      consistent (fun p i => if p = rank then z i else F p i) h off updated.1 ∧
        positions updated.1 = positions tree ∧ updated.2 = h := by
  intro h
  induction h with
  | zero =>
    intro off rank z F tree hc
    cases tree with
    | leaf i s =>
      simp only [rankWrite, consistent, positions] at hc ⊢
      refine ⟨?_, trivial, trivial⟩
      by_cases hor : off = rank
      · simp [hor]
      · simp [hor, hc]
  | succ h ih =>
    intro off rank z F tree hc
    cases tree with
    | fork l u s =>
      simp only [consistent] at hc
      rcases hc with ⟨_, hcl, hcu⟩
      simp only [rankWrite]
      by_cases hlt : rank < off + 2 ^ h
      · simp only [hlt, ↓reduceIte, joinTree, consistent, positions]
        obtain ⟨hcl', hpos_l, hcnt_l⟩ := ih off rank z F l hcl
        refine ⟨⟨trivial, hcl', ?_⟩, by rw [hpos_l], by omega⟩
        exact consistent_congr hcu fun p hp1 hp2 => by
          have hne : p ≠ rank := by omega
          simp [hne]
      · simp only [hlt, ↓reduceIte, joinTree, consistent, positions]
        obtain ⟨hcu', hpos_u, hcnt_u⟩ := ih (off + 2 ^ h) rank z F u hcu
        refine ⟨⟨trivial, ?_, hcu'⟩, by rw [hpos_u], by omega⟩
        exact consistent_congr hcl fun p hp1 hp2 => by
          have hne : p ≠ rank := by omega
          simp [hne]

lemma moments_shift (t r i : ℕ) (h1 : i ≠ t) (h2 : i ≠ t + r + 1) (h3 : i ≠ t + 2 * r + 1) :
    moments (t + 1) r i = moments t r i := by
  unfold moments
  split_ifs <;> first | rfl | omega

end ArithmeticAndTree

theorem main_proof : type_of% @OMA.S_mo_221633.main := by
  refine ⟨multiply_spec, group_scan_spec, work_bound, triangleWeight_eq,
    buildTree_consistent, rankSearch_spec, rankWrite_spec, moments_shift⟩

end Mo221633Proof

theorem OMA.solution : type_of% @OMA.S_mo_221633.main :=
  Mo221633Proof.main_proof
