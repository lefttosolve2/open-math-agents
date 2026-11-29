import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1
import Mathlib

namespace E396P53695H2
open Finset

lemma few_high_digits_card (p b D t r : ℕ) (hp : 0 < p) (hb1 : 1 ≤ b) :
    ((range (D * p ^ t)).filter (fun x =>
      ((range t).filter (fun j => b ≤ x / p ^ j % p)).card < r)).card ≤
      D * (t + 1) ^ r * p ^ r * b ^ t := by
  induction t generalizing r with
  | zero =>
    rcases r with _ | r
    · simp
    · simp only [pow_zero, mul_one, zero_add, one_pow]
      calc ((range D).filter (fun _ => (∅ : Finset ℕ).card < r + 1)).card
          ≤ (range D).card := card_filter_le _ _
        _ = D := card_range D
        _ = D * 1 := (mul_one D).symm
        _ ≤ D * p ^ (r + 1) := Nat.mul_le_mul_left D (one_le_pow₀ hp)
  | succ t ih =>
    rcases r with _ | r
    · simp
    · let S := fun u s => (range (D * p ^ u)).filter (fun x =>
        ((range u).filter (fun j => b ≤ x / p ^ j % p)).card < s)
      have hcount_split : ∀ x : ℕ,
          ((range (t + 1)).filter (fun j => b ≤ x / p ^ j % p)).card =
            ((range t).filter (fun j => b ≤ (x / p) / p ^ j % p)).card +
              if b ≤ x % p then 1 else 0 := by
        intro x
        have hsum : ∀ u (y : ℕ),
            ((range u).filter (fun j => b ≤ y / p ^ j % p)).card =
              ∑ j ∈ range u, if b ≤ y / p ^ j % p then 1 else 0 := by
          intro u y
          rw [card_filter]
        rw [hsum, hsum, sum_range_succ']
        simp only [pow_zero, Nat.div_one]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hinj_bound : (S (t + 1) (r + 1)).card ≤
          (S t (r + 1) ×ˢ range b ∪ S t r ×ˢ range p).card := by
        apply card_le_card_of_injOn (fun x => (x / p, x % p))
        · intro x hx
          dsimp only
          obtain ⟨hx_rng, hx_cnt⟩ := mem_filter.mp hx
          have hx_lt : x < D * p ^ (t + 1) := mem_range.mp hx_rng
          have hdiv_lt : x / p < D * p ^ t :=
            (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ, mul_assoc] using hx_lt)
          rw [hcount_split x] at hx_cnt
          by_cases hbx : b ≤ x % p
          · rw [if_pos hbx] at hx_cnt
            have hx_r : ((range t).filter (fun j => b ≤ (x / p) / p ^ j % p)).card < r := by omega
            exact mem_union_right _ (mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_range.mpr hdiv_lt, hx_r⟩,
               mem_range.mpr (Nat.mod_lt x hp)⟩)
          · rw [if_neg hbx] at hx_cnt
            have hx_r1 : ((range t).filter (fun j => b ≤ (x / p) / p ^ j % p)).card < r + 1 := hx_cnt
            exact mem_union_left _ (mem_product.mpr
              ⟨mem_filter.mpr ⟨mem_range.mpr hdiv_lt, hx_r1⟩,
               mem_range.mpr (by omega)⟩)
        · intro x _ y _ hxy
          dsimp only at hxy
          have hd : x / p = y / p := congrArg Prod.fst hxy
          have hm : x % p = y % p := congrArg Prod.snd hxy
          have hx_eq := Nat.mod_add_div x p
          rw [hd, hm] at hx_eq
          exact hx_eq.symm.trans (Nat.mod_add_div y p)
      have hunion : (S t (r + 1) ×ˢ range b ∪ S t r ×ˢ range p).card ≤
          (S t (r + 1)).card * b + (S t r).card * p := by
        calc (S t (r + 1) ×ˢ range b ∪ S t r ×ˢ range p).card
            ≤ (S t (r + 1) ×ˢ range b).card + (S t r ×ˢ range p).card := card_union_le _ _
          _ = (S t (r + 1)).card * b + (S t r).card * p := by
              simp [card_product, card_range]
      have ih1 := ih (r + 1)
      have ih2 := ih r
      have hb_pow : b ^ t ≤ b ^ (t + 1) := Nat.pow_le_pow_right hb1 (Nat.le_succ t)
      have ht_pow : (t + 1) ^ r ≤ (t + 2) ^ r := Nat.pow_le_pow_left (by omega) r
      calc (S (t + 1) (r + 1)).card
          ≤ (S t (r + 1)).card * b + (S t r).card * p := hinj_bound.trans hunion
        _ ≤ (D * (t + 1) ^ (r + 1) * p ^ (r + 1) * b ^ t) * b +
              (D * (t + 1) ^ r * p ^ r * b ^ t) * p :=
            Nat.add_le_add (Nat.mul_le_mul_right b ih1) (Nat.mul_le_mul_right p ih2)
        _ = D * (t + 1) ^ (r + 1) * p ^ (r + 1) * b ^ (t + 1) +
              D * (t + 1) ^ r * p ^ (r + 1) * b ^ t := by ring
        _ ≤ D * (t + 1) ^ (r + 1) * p ^ (r + 1) * b ^ (t + 1) +
              D * (t + 1) ^ r * p ^ (r + 1) * b ^ (t + 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hb_pow) _
        _ = D * ((t + 2) * (t + 1) ^ r) * p ^ (r + 1) * b ^ (t + 1) := by ring
        _ ≤ D * ((t + 2) * (t + 2) ^ r) * p ^ (r + 1) * b ^ (t + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left D (Nat.mul_le_mul_left (t + 2) ht_pow)))
        _ = D * (t + 1 + 1) ^ (r + 1) * p ^ (r + 1) * b ^ (t + 1) := by ring

lemma linear_shrink (b p h : ℕ) (hp : 3 * b ≤ 2 * p) : (h + 1) * b ^ h ≤ 2 * p ^ h := by
  have bp : b ≤ p := by omega
  induction h with
  | zero => simp
  | succ h ih =>
    have H := Nat.mul_le_mul_right b ih
    have move := Nat.mul_le_mul_left (b ^ h) hp
    have weak := Nat.mul_le_mul_right b (Nat.pow_le_pow_left bp h)
    simp only [pow_succ]
    nlinarith

lemma carries_ge_high_digits (p m t : ℕ) (hp : p.Prime) (_hm : 0 < m) :
    ((range t).filter (fun j => (p + 1) / 2 ≤ m / p ^ j % p)).card ≤
      m.centralBinom.factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have hval : padicValNat p m.centralBinom =
      ((Ico 1 (Nat.log p (2 * m) + 1)).filter (fun r => p ^ r ≤ 2 * (m % p ^ r))).card := by
    simpa only [Nat.centralBinom, two_mul] using
      (padicValNat_choose' (p := p) (n := m) (k := m) (Nat.lt_succ_self (Nat.log p (m + m))))
  rw [hval]
  apply card_le_card_of_injOn (fun j => j + 1)
  · intro j hj
    dsimp only
    obtain ⟨_, hdig⟩ := mem_filter.mp hj
    have hp_div := Nat.div_add_mod (p + 1) 2
    have hp2 : p ≤ 2 * (m / p ^ j % p) := by omega
    have hcarry : p ^ (j + 1) ≤ 2 * (m % p ^ (j + 1)) := by
      rw [pow_succ, Nat.mod_mul]
      calc p ^ j * p ≤ p ^ j * (2 * (m / p ^ j % p)) := Nat.mul_le_mul_left _ hp2
        _ = 2 * (p ^ j * (m / p ^ j % p)) := by ring
        _ ≤ 2 * (m % p ^ j + p ^ j * (m / p ^ j % p)) := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    have hlog : j + 1 ≤ Nat.log p (2 * m) :=
      Nat.le_log_of_pow_le hp.one_lt (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩
  · intro x _ y _ hxy
    dsimp only at hxy
    omega

lemma prime_bad_zero_density (p J : ℕ) (hp : p.Prime) :
    ∃ M : ℕ, ∀ X ≥ M, J *
      ((range X).filter (fun m => m.centralBinom.factorization p < m.factorization p)).card ≤ X := by
  by_cases hJ : J = 0
  · subst hJ
    exact ⟨0, fun _ _ => by simp⟩
  have hJp : 0 < J := Nat.pos_of_ne_zero hJ
  let R := 2 * J + 1
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : 0 < p := hp.pos
  let b := (p + 1) / 2
  have hb_div := Nat.div_add_mod (p + 1) 2
  have hb1 : 1 ≤ b := by dsimp [b]; omega
  have h3b : 3 * b ≤ 2 * p := by dsimp [b]; omega
  let C := (R + 1) ^ R * 2 ^ (R + 1) * p ^ R
  let h := 8 * J * C + 1
  let t := (R + 1) * h
  have ht_pos : 0 < p ^ t := pow_pos hp_pos t
  refine ⟨max (p ^ t) (8 * J), fun X hX => ?_⟩
  have hX_pt : p ^ t ≤ X := (le_max_left _ _).trans hX
  have hX_8J : 8 * J ≤ X := (le_max_right _ _).trans hX
  let Bad := (range X).filter (fun m => m.centralBinom.factorization p < m.factorization p)
  let High := (range X).filter (fun m => 0 < m ∧ R ≤ m.factorization p)
  let Low := (range X).filter (fun m =>
    ((range t).filter (fun j => b ≤ m / p ^ j % p)).card < R)
  have hsub : Bad ⊆ High ∪ Low := by
    intro m hm
    obtain ⟨hmX, hlt⟩ := mem_filter.mp hm
    have hm0 : 0 < m := by
      by_contra hm_z
      have h0 : m = 0 := by omega
      subst h0
      simp at hlt
    by_cases hR : R ≤ m.factorization p
    · exact mem_union_left _ (mem_filter.mpr ⟨hmX, hm0, hR⟩)
    · apply mem_union_right
      refine mem_filter.mpr ⟨hmX, ?_⟩
      exact (carries_ge_high_digits p m t hp hm0).trans_lt (by omega)
  have hHigh_card : High.card ≤ X / p ^ R + 1 := by
    have hinj : High.card ≤ (range (X / p ^ R + 1)).card := by
      apply card_le_card_of_injOn (fun m => m / p ^ R)
      · intro m hm
        dsimp only
        obtain ⟨hmX, _, _⟩ := mem_filter.mp hm
        have hm_lt : m < X := mem_range.mp hmX
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hm_lt.le))
      · intro x hx y hy hxy
        dsimp only at hxy
        obtain ⟨_, hx0, hxR⟩ := mem_filter.mp hx
        obtain ⟨_, hy0, hyR⟩ := mem_filter.mp hy
        have hdx : p ^ R ∣ x := (hp.pow_dvd_iff_le_factorization hx0.ne').mpr hxR
        have hdy : p ^ R ∣ y := (hp.pow_dvd_iff_le_factorization hy0.ne').mpr hyR
        calc x = x / p ^ R * p ^ R := (Nat.div_mul_cancel hdx).symm
          _ = y / p ^ R * p ^ R := by rw [hxy]
          _ = y := Nat.div_mul_cancel hdy
    simpa using hinj
  have hpR_ge : 4 * J ≤ p ^ R := by
    have h2R : ∀ n : ℕ, 4 * n ≤ 2 ^ (2 * n + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
          ring
        rw [hstep]
        by_cases hn : n = 0
        · subst hn; norm_num
        · omega
    exact (h2R J).trans (Nat.pow_le_pow_left hp2 R)
  have hHigh_mul : J * High.card ≤ X / 4 + J := by
    have hdiv : X / p ^ R ≤ X / (4 * J) := Nat.div_le_div_left hpR_ge (by omega)
    have hmul : J * (X / (4 * J)) ≤ X / 4 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      have := Nat.div_mul_le_self X (4 * J)
      nlinarith
    calc J * High.card ≤ J * (X / p ^ R + 1) := Nat.mul_le_mul_left J hHigh_card
      _ ≤ J * (X / (4 * J) + 1) := Nat.mul_le_mul_left J (Nat.add_le_add_right hdiv 1)
      _ = J * (X / (4 * J)) + J := by ring
      _ ≤ X / 4 + J := Nat.add_le_add_right hmul J
  let Dblk := X / p ^ t + 1
  have hLow_sub : Low ⊆ (range (Dblk * p ^ t)).filter (fun x =>
      ((range t).filter (fun j => b ≤ x / p ^ j % p)).card < R) := by
    intro x hx
    obtain ⟨hxX, hcnt⟩ := mem_filter.mp hx
    have hx_lt : x < X := mem_range.mp hxX
    have hX_lt : X < Dblk * p ^ t := by
      have hrem := Nat.mod_lt X ht_pos
      have hdiv := Nat.mod_add_div X (p ^ t)
      dsimp [Dblk]
      rw [Nat.add_mul, one_mul, Nat.mul_comm (X / p ^ t)]
      omega
    exact mem_filter.mpr ⟨mem_range.mpr (hx_lt.trans hX_lt), hcnt⟩
  have hLow_raw : Low.card ≤ Dblk * (t + 1) ^ R * p ^ R * b ^ t :=
    (card_le_card hLow_sub).trans (few_high_digits_card p b Dblk t R hp_pos hb1)
  have hshrink := Nat.pow_le_pow_left (linear_shrink b p h h3b) (R + 1)
  have hshrink' : (h + 1) ^ (R + 1) * b ^ t ≤ 2 ^ (R + 1) * p ^ t := by
    calc (h + 1) ^ (R + 1) * b ^ t
        = (h + 1) ^ (R + 1) * (b ^ h) ^ (R + 1) := by rw [← pow_mul, mul_comm h (R + 1)]
      _ = ((h + 1) * b ^ h) ^ (R + 1) := (mul_pow _ _ _).symm
      _ ≤ (2 * p ^ h) ^ (R + 1) := hshrink
      _ = 2 ^ (R + 1) * (p ^ h) ^ (R + 1) := mul_pow _ _ _
      _ = 2 ^ (R + 1) * p ^ t := by rw [← pow_mul, mul_comm h (R + 1)]
  have ht1_le : t + 1 ≤ (R + 1) * (h + 1) := by dsimp [t]; nlinarith
  have hpoly : (h + 1) * ((t + 1) ^ R * p ^ R * b ^ t) ≤ C * p ^ t := by
    calc (h + 1) * ((t + 1) ^ R * p ^ R * b ^ t)
        ≤ (h + 1) * (((R + 1) * (h + 1)) ^ R * p ^ R * b ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht1_le R)))
      _ = (R + 1) ^ R * p ^ R * ((h + 1) ^ (R + 1) * b ^ t) := by
          rw [mul_pow, pow_succ']; ring
      _ ≤ (R + 1) ^ R * p ^ R * (2 ^ (R + 1) * p ^ t) :=
          Nat.mul_le_mul_left _ hshrink'
      _ = C * p ^ t := by dsimp [C]; ring
  have hDblk_le : Dblk ≤ 2 * (X / p ^ t) := by
    have hge1 : 1 ≤ X / p ^ t := (Nat.le_div_iff_mul_le ht_pos).mpr (by simpa using hX_pt)
    dsimp [Dblk]; omega
  have hLow_mul : J * Low.card ≤ X / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hstep1 : (h + 1) * (J * Low.card * 4) ≤ (h + 1) * X := by
      calc (h + 1) * (J * Low.card * 4)
          ≤ (h + 1) * (J * (Dblk * (t + 1) ^ R * p ^ R * b ^ t) * 4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left J hLow_raw))
        _ = 4 * J * Dblk * ((h + 1) * ((t + 1) ^ R * p ^ R * b ^ t)) := by ring
        _ ≤ 4 * J * Dblk * (C * p ^ t) := Nat.mul_le_mul_left _ hpoly
        _ ≤ 4 * J * (2 * (X / p ^ t)) * (C * p ^ t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (4 * J) hDblk_le)
        _ = (8 * J * C) * (X / p ^ t * p ^ t) := by ring
        _ ≤ (h + 1) * (X / p ^ t * p ^ t) :=
            Nat.mul_le_mul_right _ (by dsimp [h]; omega)
        _ ≤ (h + 1) * X := Nat.mul_le_mul_left _ (Nat.div_mul_le_self X (p ^ t))
    exact Nat.le_of_mul_le_mul_left hstep1 (by positivity)
  have hBad_card : Bad.card ≤ High.card + Low.card :=
    (card_le_card hsub).trans (card_union_le _ _)
  calc J * Bad.card ≤ J * (High.card + Low.card) := Nat.mul_le_mul_left J hBad_card
    _ = J * High.card + J * Low.card := Nat.mul_add _ _ _
    _ ≤ (X / 4 + J) + X / 4 := Nat.add_le_add hHigh_mul hLow_mul
    _ ≤ X := by omega

lemma h2_sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H2 := by
  classical
  intro k D
  by_cases hD : D = 0
  · subst hD
    exact ⟨0, fun _ _ => by simp⟩
  let Pset := (range (k + 3)).filter Nat.Prime
  let J := 2 * D * (k + 2) * (Pset.card + 1)
  have hM_exists : ∀ p : ℕ, ∃ M : ℕ, p ∈ Pset → ∀ X ≥ M, J *
      ((range X).filter (fun m => m.centralBinom.factorization p < m.factorization p)).card ≤ X := by
    intro p
    by_cases hp : p ∈ Pset
    · obtain ⟨M, hM⟩ := prime_bad_zero_density p J (mem_filter.mp hp).2
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose Mfn hMfn using hM_exists
  let Mmax := Pset.sup Mfn
  refine ⟨max Mmax (k + 3), fun N hN => ?_⟩
  have hN_M : Mmax ≤ N := (le_max_left _ _).trans hN
  have hN_k : k + 3 ≤ N := (le_max_right _ _).trans hN
  let X := N + k + 3
  have hX_le : X ≤ 2 * N := by dsimp [X]; omega
  let Badp := fun p => (range X).filter (fun m =>
    m.centralBinom.factorization p < m.factorization p)
  let Shift := fun (ip : ℕ × ℕ) => (Badp ip.2).filter (fun m => ip.1 + 1 ≤ m) |>.image
    (fun m => m - (ip.1 + 1))
  let Target := (range N).filter fun a => ∃ i ∈ range (k + 2), ∃ p ≤ k + 2,
    (a + i + 1).centralBinom.factorization p < (a + i + 1).factorization p
  have hShift_card : ∀ ip ∈ range (k + 2) ×ˢ Pset, (Shift ip).card ≤ (Badp ip.2).card := by
    intro ip _
    exact card_image_le.trans (card_filter_le _ _)
  have hp_bound : ∀ p ∈ Pset, J * (Badp p).card ≤ 2 * N := by
    intro p hp
    have hMp : Mfn p ≤ X := (le_sup hp).trans (hN_M.trans (by dsimp [X]; omega))
    have h1 := hMfn p hp X hMp
    simpa only [Badp, Finset.filter_congr_decidable] using (h1.trans hX_le)
  have hsum_bound : J * ∑ p ∈ Pset, (Badp p).card ≤ Pset.card * (2 * N) := by
    rw [mul_sum]
    calc ∑ p ∈ Pset, J * (Badp p).card
        ≤ ∑ _p ∈ Pset, 2 * N := sum_le_sum hp_bound
      _ = Pset.card * (2 * N) := by simp
  have hTarget_card : Target.card ≤ (k + 2) * ∑ p ∈ Pset, (Badp p).card := by
    calc Target.card
        ≤ ((range (k + 2) ×ˢ Pset).biUnion Shift).card := by
          apply card_le_card
          intro a ha
          simp only [Target, mem_filter] at ha
          obtain ⟨haN, i, hi, p, hp_le, hlt⟩ := ha
          have ha_lt : a < N := mem_range.mp haN
          have hi_lt : i < k + 2 := mem_range.mp hi
          have hp_prime : p.Prime := by
            by_contra hnp
            rw [Nat.factorization_eq_zero_of_not_prime (a + i + 1) hnp] at hlt
            omega
          have hp_mem : p ∈ Pset := mem_filter.mpr ⟨mem_range.mpr (by omega), hp_prime⟩
          have hm_mem : a + i + 1 ∈ Badp p :=
            mem_filter.mpr ⟨mem_range.mpr (by dsimp [X]; omega), hlt⟩
          refine mem_biUnion.mpr ⟨(i, p), mem_product.mpr ⟨hi, hp_mem⟩, ?_⟩
          refine mem_image.mpr ⟨a + i + 1, mem_filter.mpr ⟨hm_mem, by omega⟩, by omega⟩
      _ ≤ ∑ ip ∈ range (k + 2) ×ˢ Pset, (Shift ip).card := card_biUnion_le
      _ ≤ ∑ ip ∈ range (k + 2) ×ˢ Pset, (Badp ip.2).card := sum_le_sum hShift_card
      _ = ∑ _i ∈ range (k + 2), ∑ p ∈ Pset, (Badp p).card := sum_product _ _ _
      _ = (k + 2) * ∑ p ∈ Pset, (Badp p).card := by simp
  have hmain : (2 * (k + 2) * (Pset.card + 1)) * (D * Target.card) ≤
      (2 * (k + 2) * (Pset.card + 1)) * N := by
    calc (2 * (k + 2) * (Pset.card + 1)) * (D * Target.card)
        ≤ (2 * (k + 2) * (Pset.card + 1)) * (D * ((k + 2) * ∑ p ∈ Pset, (Badp p).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hTarget_card)
      _ = (k + 2) * (J * ∑ p ∈ Pset, (Badp p).card) := by dsimp [J]; ring
      _ ≤ (k + 2) * (Pset.card * (2 * N)) := Nat.mul_le_mul_left (k + 2) hsum_bound
      _ ≤ (k + 2) * ((Pset.card + 1) * (2 * N)) :=
          Nat.mul_le_mul_left (k + 2) (Nat.mul_le_mul_right (2 * N) (Nat.le_succ _))
      _ = (2 * (k + 2) * (Pset.card + 1)) * N := by ring
  have hres := Nat.le_of_mul_le_mul_left hmain (by positivity)
  simpa only [Finset.filter_congr_decidable] using hres

end E396P53695H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H2 :=
  E396P53695H2.h2_sol
