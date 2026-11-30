import OMAStatements.S_oeis_a368945

namespace OMA_oeis_a368945_proof

open OMA.S_oeis_a368945

private lemma odd_of_dvd_odd {a b : ℕ} (hb : b % 2 = 1) (h : a ∣ b) : a % 2 = 1 := by
  by_contra ha
  have ⟨s, hs⟩ : 2 ∣ a := by omega
  rcases h with ⟨t, ht⟩
  have : b = 2 * (s * t) := by rw [ht, hs]; ring
  omega

private lemma srsRowLen_bounds (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧
      2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  set s := Nat.sqrt (8 * j + 1)
  have hs1 : s * s ≤ 8 * j + 1 := Nat.sqrt_le (8 * j + 1)
  have hs2 : 8 * j + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (8 * j + 1)
  have hs_pos : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    rw [this] at hs2
    omega
  set r := (s - 1) / 2
  have hr1 : 2 * r + 1 ≤ s := by omega
  have hr2 : s ≤ 2 * r + 2 := by omega
  constructor <;> nlinarith

private lemma srsLegTail_antitone (j : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    srsLegTail j (K + 1) ≤ srsLegTail j K := by
  unfold srsLegTail
  split_ifs with h1 h2
  · have hK2 : (K + 1) * (K + 2) ≤ 2 * j := h1.2
    have hK1 : K * (K + 1) ≤ 2 * j := h2.2
    have hnum : 2 * (j + 1) - (K + 1) * (K + 2) + 2 * (K + 1) - 1 ≤
        2 * (j + 1) - K * (K + 1) + 2 * K - 1 := by
      have : (K + 1) * (K + 2) = K * (K + 1) + 2 * K + 2 := by ring
      omega
    exact le_trans (Nat.div_le_div_right hnum) (Nat.div_le_div_left (by omega) (by omega))
  · exfalso
    exact h2 ⟨hK, le_trans (by nlinarith) h1.2⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _

private lemma srsLegTail_succ_rowLen (j : ℕ) :
    srsLegTail j (srsRowLen j + 1) = 0 := by
  unfold srsLegTail
  have h := (srsRowLen_bounds j).2
  rw [if_neg]
  intro ⟨_, hle⟩
  nlinarith

private lemma two_mul_dvd_sub_iff {n d : ℕ} (hn : n % 2 = 1) (hdn : d ≤ n) :
    2 * d ∣ n - d ↔ d ∣ n := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨2 * t + 1, ?_⟩
    have : d * (2 * t + 1) = 2 * d * t + d := by ring
    omega
  · rintro ⟨m, hm⟩
    have hm_odd : m % 2 = 1 := odd_of_dvd_odd hn ⟨d, by rw [hm, mul_comm]⟩
    refine ⟨m / 2, ?_⟩
    have hm1 : m = 2 * (m / 2) + 1 := by omega
    have hmul : n = 2 * d * (m / 2) + d := by rw [hm]; nlinarith
    omega

private lemma srsLegWidth_eq_card_sub {n K : ℕ} (hn : n % 2 = 1) (hKn : K ≤ n) :
    srsLegWidth n K =
      (((Finset.Icc 1 K).filter (· ∣ n)).card : ℤ) -
        (((Finset.Icc 1 (K / 2)).filter (· ∣ n)).card : ℤ) := by
  unfold srsLegWidth
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun i => i % 2 = 1)]
  have hodd :
      ∑ i ∈ (Finset.Icc 1 K).filter (fun i => i % 2 = 1),
        (if i % 2 = 1 then a237048 n i else -a237048 n i) =
      (((Finset.Icc 1 K).filter (· ∣ n)).card : ℤ) := by
    have h1 :
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i => i % 2 = 1),
          (if i % 2 = 1 then a237048 n i else -a237048 n i) =
        ∑ i ∈ (Finset.Icc 1 K).filter (fun i => i % 2 = 1),
          (if i ∣ n then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun i hi => by simp [a237048, (Finset.mem_filter.mp hi).2]
    rw [h1, Finset.sum_boole]
    congr 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨hi, _⟩, hd⟩ => ⟨hi, hd⟩, fun ⟨hi, hd⟩ => ⟨⟨hi, odd_of_dvd_odd hn hd⟩, hd⟩⟩
  have heven_set :
      (Finset.Icc 1 K).filter (fun i => ¬ i % 2 = 1) =
        (Finset.Icc 1 (K / 2)).image (2 * ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩
      exact ⟨i / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨d, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have heven :
      ∑ i ∈ (Finset.Icc 1 K).filter (fun i => ¬ i % 2 = 1),
        (if i % 2 = 1 then a237048 n i else -a237048 n i) =
      -(((Finset.Icc 1 (K / 2)).filter (· ∣ n)).card : ℤ) := by
    rw [heven_set, Finset.sum_image (fun a _ b _ h => by omega)]
    have h2 :
        ∑ d ∈ Finset.Icc 1 (K / 2),
          (if (2 * d) % 2 = 1 then a237048 n (2 * d) else -a237048 n (2 * d)) =
        ∑ d ∈ Finset.Icc 1 (K / 2), -(if d ∣ n then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ n := by have := (Finset.mem_Icc.mp hd).2; omega
      have hdiv : (2 * d) / 2 = d := by omega
      simp [a237048, hdiv, two_mul_dvd_sub_iff hn hd_le]
    rw [h2, Finset.sum_neg_distrib, Finset.sum_boole]
  rw [hodd, heven]
  ring

private lemma takeWhile_eq_zero_append_cons_ne {xs ys : List ℤ} {w : ℤ}
    (hxs : ∀ x ∈ xs, x = 0) (hw : w ≠ 0) :
    (xs ++ w :: ys).takeWhile (· = 0) = xs := by
  induction xs with
  | nil => simp [hw]
  | cons x xs ih =>
    have hx : x = 0 := hxs x (by simp)
    simp [hx, ih (fun y hy => hxs y (by simp [hy]))]

private lemma length_flatten_replicate_sub (g : ℕ → ℕ) (v : ℕ → ℤ) (s : ℕ)
    (hanti : ∀ t, g (s + t + 1) ≤ g (s + t)) :
    ∀ m : ℕ,
      (((List.range m).map fun t =>
        List.replicate (g (s + t) - g (s + t + 1)) (v t)).flatten).length =
      g s - g (s + m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp only [List.map_singleton, List.flatten_singleton, List.length_replicate]
    rw [show s + (m + 1) = s + m + 1 by omega]
    have h1 : g (s + m + 1) ≤ g (s + m) := hanti m
    have h2 : g (s + m) ≤ g s := by
      clear ih h1
      induction m with
      | zero => simp
      | succ m ihm => exact le_trans (hanti m) ihm
    omega

private lemma no_div_in_gap {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hpge : 2 * k + 1 ≤ p)
    {d : ℕ} (hd : d ∣ p * (2 * p + 2 * k + 1)) (hd_le : d ≤ 2 * p + k) :
    d ≤ p := by
  set q := 2 * p + 2 * k + 1
  have hq_odd : q % 2 = 1 := by omega
  by_contra hlt
  have hgt : p < d := by omega
  by_cases hpd : p ∣ d
  · rcases hpd with ⟨e, rfl⟩
    have heq : e ∣ q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    have he_ge2 : 2 ≤ e := by nlinarith
    have he_odd : e % 2 = 1 := odd_of_dvd_odd hq_odd heq
    have he_ge3 : 3 ≤ e := by omega
    have : 3 * p ≤ p * e := by nlinarith
    omega
  · have hdq : d ∣ q := (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
    rcases hdq with ⟨e, he⟩
    have he_odd : e % 2 = 1 := odd_of_dvd_odd hq_odd ⟨d, by rw [he, mul_comm]⟩
    have he_ne1 : e ≠ 1 := by intro h1; rw [h1, mul_one] at he; omega
    have he_ge3 : 3 ≤ e := by omega
    have h3d : 3 * d ≤ q := by rw [he]; nlinarith
    dsimp [q] at h3d
    omega

end OMA_oeis_a368945_proof

open OMA.S_oeis_a368945 OMA_oeis_a368945_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a368945.main := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, le_refl 1, ?_⟩
    have h1 : srsRowLen 1 = 1 := by
      have ⟨ha, hb⟩ := srsRowLen_bounds 1
      nlinarith
    have h2 : srsLegTail 1 1 = 1 := by decide
    have h3 : srsLegTail 1 2 = 0 := by decide
    have h4 : srsLegWidth 1 1 = 1 := by simp [srsLegWidth, a237048]
    simp [a368945, centralHalfZeros, srsWidthsHalf, h1, h2, h3, h4]
  have hk : 1 ≤ k := by omega
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (2 * k + 1)
  have hp3 : 3 ≤ p := by omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set q := 2 * p + 2 * k + 1
  set n := p * q
  have hq_odd : q % 2 = 1 := by omega
  have hn_odd : n % 2 = 1 := by
    rw [show n = p * q from rfl, Nat.mul_mod, hp_odd, hq_odd]
  refine ⟨n, by dsimp [n, q]; nlinarith, ?_⟩
  set r := srsRowLen n
  have ⟨hr_le, hr_gt⟩ : r * (r + 1) ≤ 2 * n ∧ 2 * n < (r + 1) * (r + 2) := srsRowLen_bounds n
  have hr_ge_2p : 2 * p ≤ r := by
    by_contra h
    have h1 : (r + 1) * (r + 2) ≤ (2 * p) * (2 * p + 1) := by nlinarith
    have h2 : (2 * p) * (2 * p + 1) ≤ 2 * n := by dsimp [n, q]; nlinarith
    exact not_lt.mpr (le_trans h1 h2) hr_gt
  have hr_le_2pk : r ≤ 2 * p + k := by
    by_contra h
    have h1 : (2 * p + k + 1) * (2 * p + k + 2) ≤ r * (r + 1) := by nlinarith
    have h2 : 2 * n < (2 * p + k + 1) * (2 * p + k + 2) := by dsimp [n, q]; nlinarith
    exact not_lt.mpr hr_le (lt_of_lt_of_le h2 h1)
  have hr_le_n : r ≤ n := by dsimp [n, q]; nlinarith
  have htail_2p : srsLegTail n (2 * p) = k + 1 := by
    unfold srsLegTail
    rw [if_pos ⟨by omega, by dsimp [n, q]; nlinarith⟩]
    have hnum : 2 * (n + 1) - (2 * p) * (2 * p + 1) + 2 * (2 * p) - 1 =
        (4 * p) * (k + 1) + 1 := by
      have h1 : 2 * (n + 1) = (2 * p) * (2 * p + 1) + 4 * p * k + 2 := by dsimp [n, q]; ring
      have h2 : (4 * p) * (k + 1) = 4 * p * k + 2 * (2 * p) := by ring
      omega
    have hden : 2 * (2 * p) = 4 * p := by ring
    rw [hnum, hden, Nat.mul_add_div (by omega : 0 < 4 * p)]
    have : 1 / (4 * p) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  have htail_2pm1 : k + 2 ≤ srsLegTail n (2 * p - 1) := by
    unfold srsLegTail
    set m := 2 * p - 1
    have hm1 : m + 1 = 2 * p := by omega
    rw [if_pos ⟨by omega, by dsimp [n, q]; nlinarith⟩, Nat.le_div_iff_mul_le (by omega : 0 < 2 * m)]
    have h1 : m * (m + 1) ≤ 2 * (n + 1) := by dsimp [n, q]; nlinarith
    have h2 : 2 * (n + 1) = 4 * p * p + 4 * p * k + 2 * p + 2 := by dsimp [n, q]; ring
    have h3 : (k + 2) * (2 * m) + m * (m + 1) + 1 ≤ 2 * (n + 1) + 2 * m := by nlinarith
    omega
  have hwidth_pos : srsLegWidth n (2 * p - 1) ≠ 0 := by
    rw [srsLegWidth_eq_card_sub hn_odd (by omega)]
    have hsub : (Finset.Icc 1 ((2 * p - 1) / 2)).filter (· ∣ n) ⊆
        (Finset.Icc 1 (2 * p - 1)).filter (· ∣ n) := fun d hd => by
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
    have hmem : p ∈ (Finset.Icc 1 (2 * p - 1)).filter (· ∣ n) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, ⟨q, rfl⟩⟩
    have hnmem : p ∉ (Finset.Icc 1 ((2 * p - 1) / 2)).filter (· ∣ n) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnmem (heq ▸ hmem)⟩)
    omega
  have hwidth_zero : ∀ K, 2 * p ≤ K → K ≤ r → srsLegWidth n K = 0 := by
    intro K hK1 hK2
    rw [srsLegWidth_eq_card_sub hn_odd (le_trans hK2 hr_le_n)]
    have heq : (Finset.Icc 1 K).filter (· ∣ n) = (Finset.Icc 1 (K / 2)).filter (· ∣ n) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hd1, hd2⟩, hdn⟩ => ⟨⟨hd1, by
        have := no_div_in_gap hk hp hpge hdn (by omega); omega⟩, hdn⟩,
        fun ⟨⟨hd1, hd2⟩, hdn⟩ => ⟨⟨hd1, by omega⟩, hdn⟩⟩
    rw [heq, sub_self]
  have hzeros : centralHalfZeros n = k + 1 := by
    unfold centralHalfZeros srsWidthsHalf
    set a := 2 * p - 2
    set m := r + 1 - 2 * p
    have hr_split : srsRowLen n = (a + 1) + m := by change r = (a + 1) + m; omega
    rw [hr_split, List.range_add, List.range_succ]
    simp only [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
    set l1 := ((List.range a).map fun idx =>
      List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 2))
        (srsLegWidth n (idx + 1))).flatten
    set c := srsLegTail n (a + 1) - srsLegTail n (a + 2)
    set w := srsLegWidth n (a + 1)
    set l2 := (((List.range m).map (a + 1 + ·)).map fun idx =>
      List.replicate (srsLegTail n (idx + 1) - srsLegTail n (idx + 2))
        (srsLegWidth n (idx + 1))).flatten
    have ha1 : a + 1 = 2 * p - 1 := by omega
    have ha2 : a + 2 = 2 * p := by omega
    have hc_pos : 1 ≤ c := by dsimp [c]; rw [ha1, ha2]; omega
    have hw_ne : w ≠ 0 := by dsimp [w]; rw [ha1]; exact hwidth_pos
    have hl2_zero : ∀ x ∈ l2, x = 0 := by
      intro x hx
      dsimp [l2] at hx
      rw [List.mem_flatten] at hx
      rcases hx with ⟨ys, hys, hxy⟩
      rw [List.mem_map] at hys; rcases hys with ⟨idx, hidx, rfl⟩
      rw [List.mem_map] at hidx; rcases hidx with ⟨t, ht, rfl⟩
      rw [List.mem_range] at ht
      rw [(List.mem_replicate.mp hxy).2]
      exact hwidth_zero (a + 1 + t + 1) (by omega) (by omega)
    have hrev : ((l1 ++ List.replicate c w) ++ l2).reverse =
        l2.reverse ++ w :: (List.replicate (c - 1) w ++ l1.reverse) := by
      rw [List.reverse_append, List.reverse_append, List.reverse_replicate]
      have hrep : List.replicate c w = w :: List.replicate (c - 1) w := by
        conv_lhs => rw [← Nat.sub_add_cancel hc_pos]
        exact List.replicate_succ
      rw [hrep]
      simp [List.append_assoc]
    rw [hrev, takeWhile_eq_zero_append_cons_ne (fun x hx => hl2_zero x (List.mem_reverse.mp hx)) hw_ne]
    rw [List.length_reverse]
    have hl2_eq : l2 = ((List.range m).map fun t =>
        List.replicate (srsLegTail n (2 * p + t) - srsLegTail n (2 * p + t + 1))
          (srsLegWidth n (2 * p + t))).flatten := by
      dsimp [l2]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      have h1 : a + 1 + t + 1 = 2 * p + t := by omega
      have h2 : a + 1 + t + 2 = 2 * p + t + 1 := by omega
      simp only [Function.comp_apply, h1, h2]
    rw [hl2_eq, length_flatten_replicate_sub (srsLegTail n) (fun t => srsLegWidth n (2 * p + t))
      (2 * p) (fun t => srsLegTail_antitone n (by omega)) m]
    have hsm : 2 * p + m = srsRowLen n + 1 := by change 2 * p + m = r + 1; omega
    rw [hsm, htail_2p, srsLegTail_succ_rowLen]
    omega
  unfold a368945
  rw [hzeros]
  simp
