import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2

/-!
# Proof of Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H4.R2.H2

For `w ≥ 1` and `T ≥ 1`, put `P = 2 ^ T`, `J = 128 * w * T`, and `X = 2 ^ (128 * w * T ^ 2)`.
For every prime `p ≤ P`, we have `p ^ J ≤ X`.
- Multiples of `p ^ (3 * T)` in `Icc 1 X` have count `≤ X / p ^ (3 * T) ≤ X / 2 ^ (3 * T)`.
- Among `range (p ^ J)`, weighting each base-`p` digit `d` with `p ≤ 2 * d` (at least `p / 3`
  such digits since `p ≥ 2`) by `1 / 2` gives exact exponential-tilt sum `≤ ((5 / 6) * p) ^ J`.
  Hence at most `2 ^ (3 * T * w) * (5 / 6) ^ J * p ^ J ≤ (1 / 2) ^ (29 * T) * p ^ J` residues
  mod `p ^ J` have fewer than `3 * T * w` high digits, giving at most
  `2 * (X / p ^ J) * (1 / 2) ^ (29 * T) * p ^ J ≤ X / 2 ^ (3 * T)` bad `m ∈ Icc 1 X`.
Summing over at most `P` primes yields `b.card ≤ P * (2 * X / P ^ 3)`, so `P * b.card ≤ X`.
-/

namespace OMA.Proof_Erdos396_Up76328_H2

open Finset

private lemma exp_tilt_base_sum_rat (p : ℕ) (hp : 0 < p) (good : Finset ℕ) (hgood_sub : good ⊆ range p) :
    ∀ J : ℕ,
      ∑ y ∈ range (p ^ J),
        ((1 / 2 : ℚ) ^ (((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card)) =
        ((p : ℚ) - (good.card : ℚ) / 2) ^ J := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : range (p ^ (J + 1)) = (range (p ^ J) ×ˢ range p).image (fun q => q.1 * p + q.2) := by
      ext y
      simp only [mem_range, mem_image, mem_product]
      constructor
      · intro hy
        refine ⟨(y / p, y % p), ⟨?_, Nat.mod_lt y hp⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul hp]
          simpa [pow_succ] using hy
        · rw [mul_comm, Nat.div_add_mod]
      · rintro ⟨⟨a, r⟩, ⟨ha, hr⟩, rfl⟩
        rw [pow_succ]
        nlinarith
    have hinj : Set.InjOn (fun q : ℕ × ℕ => q.1 * p + q.2)
        ((range (p ^ J) ×ˢ range p : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, r₁⟩ h₁ ⟨a₂, r₂⟩ h₂ heq
      simp only [mem_coe, mem_product, mem_range] at h₁ h₂
      dsimp only at heq
      have hr : r₁ = r₂ := by
        have h1 : (a₁ * p + r₁) % p = r₁ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h₁.2]
        have h2 : (a₂ * p + r₂) % p = r₂ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h₂.2]
        rw [← h1, heq, h2]
      have ha : a₁ = a₂ := by nlinarith
      exact Prod.ext ha hr
    have hcard_step : ∀ a r : ℕ, r < p →
        ((range (J + 1)).filter (fun d => ((a * p + r) / p ^ d) % p ∈ good)).card =
          ((range J).filter (fun d => (a / p ^ d) % p ∈ good)).card + (if r ∈ good then 1 else 0) := by
      intro a r hr
      have h0 : ((a * p + r) / p ^ 0) % p = r := by
        rw [pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have hsucc : ∀ d : ℕ, ((a * p + r) / p ^ (d + 1)) % p = (a / p ^ d) % p := by
        intro d
        have hdiv : (a * p + r) / p = a := by
          rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      let f : ℕ → ℕ := fun d => d + 1
      have himg_eq :
          (range (J + 1)).filter (fun d => ((a * p + r) / p ^ d) % p ∈ good) =
            (((range J).filter (fun d => (a / p ^ d) % p ∈ good)).image f) ∪
              (if r ∈ good then {0} else ∅) := by
        ext d
        simp only [mem_filter, mem_range, mem_union, mem_image]
        cases d with
        | zero =>
          simp only [Nat.zero_lt_succ, true_and, h0, f, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, exists_false, false_or]
          split_ifs with hrg <;> simp [hrg]
        | succ d' =>
          have h0ne : d' + 1 ∉ (if r ∈ good then ({0} : Finset ℕ) else ∅) := by
            split_ifs <;> simp
          simp only [h0ne, or_false, hsucc, Nat.succ_lt_succ_iff, f, Nat.add_right_cancel_iff,
            exists_eq_right]
      have hdisj : Disjoint
          (((range J).filter (fun d => (a / p ^ d) % p ∈ good)).image f)
          (if r ∈ good then ({0} : Finset ℕ) else ∅) := by
        rw [Finset.disjoint_left]
        intro x hx
        rcases mem_image.mp hx with ⟨d', _, rfl⟩
        split_ifs <;> simp [f]
      rw [himg_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => Nat.succ.inj h)]
      split_ifs <;> simp
    have hone : ∑ r ∈ range p, (if r ∈ good then (1 / 2 : ℚ) else (1 : ℚ)) =
        (p : ℚ) - (good.card : ℚ) / 2 := by
      have hrewrite : ∀ r ∈ range p,
          (if r ∈ good then (1 / 2 : ℚ) else (1 : ℚ)) =
            (1 : ℚ) - (if r ∈ good then (1 / 2 : ℚ) else (0 : ℚ)) := by
        intro r _
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hgood_sub,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsplit, Finset.sum_image hinj, Finset.sum_product]
    have hinner : ∀ a ∈ range (p ^ J),
        ∑ r ∈ range p,
          (1 / 2 : ℚ) ^ (((range (J + 1)).filter (fun d => ((a * p + r) / p ^ d) % p ∈ good)).card) =
          (1 / 2 : ℚ) ^ (((range J).filter (fun d => (a / p ^ d) % p ∈ good)).card) *
            ((p : ℚ) - (good.card : ℚ) / 2) := by
      intro a _
      rw [← hone, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hcard_step a r (mem_range.mp hr), pow_add]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ih, pow_succ]

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2.H2 := by
  classical
  intro w hw
  refine ⟨1, fun T hT => ?_⟩
  dsimp only
  set X : ℕ := 2 ^ (128 * w * T ^ 2)
  set P : ℕ := 2 ^ T
  set J : ℕ := 128 * w * T
  set Pr : Finset ℕ := (Icc 1 P).filter Nat.Prime
  let b1 (p : ℕ) : Finset ℕ := (Icc 1 X).filter (fun m => p ^ (3 * T) ∣ m)
  let b2 (p : ℕ) : Finset ℕ := (Icc 1 X).filter (fun m =>
    ((range J).filter (fun d => p ≤ 2 * ((m / p ^ d) % p))).card < (3 * T) * w)
  let b : Finset ℕ := Pr.biUnion (fun p => b1 p ∪ b2 p)
  have hP_ge2 : 2 ≤ P := by
    dsimp [P]
    exact Nat.le_self_pow (by omega : T ≠ 0) 2
  have hP_pos : 0 < P := by omega
  have hPr_card : Pr.card ≤ P :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Nat.card_Icc])
  have hper_p : ∀ p ∈ Pr, (((b1 p ∪ b2 p).card : ℚ)) ≤ 2 * (X : ℚ) / (P : ℚ) ^ 3 := by
    intro p hpPr
    rcases mem_filter.mp hpPr with ⟨hpIcc, hp⟩
    have hp_le_P : p ≤ P := (mem_Icc.mp hpIcc).2
    have hP3_eq : (2 : ℕ) ^ (3 * T) = P ^ 3 := by
      dsimp [P]; rw [← pow_mul, mul_comm]
    -- Part 1: multiples of p^(3*T) in Icc 1 X
    have hb1_card : (b1 p).card ≤ X / 2 ^ (3 * T) := by
      have hp3_pos : 0 < p ^ (3 * T) := pow_pos hp.pos _
      have himg : (b1 p).image (fun m => m / p ^ (3 * T)) ⊆ Icc 1 (X / p ^ (3 * T)) := by
        intro q hq
        rcases mem_image.mp hq with ⟨m, hm, rfl⟩
        rcases mem_filter.mp hm with ⟨hmI, hdvd⟩
        rcases mem_Icc.mp hmI with ⟨hm1, hmX⟩
        have hpos : 0 < m / p ^ (3 * T) :=
          Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp3_pos
        exact mem_Icc.mpr ⟨hpos, Nat.div_le_div_right hmX⟩
      have hinj : Set.InjOn (fun m => m / p ^ (3 * T)) ((b1 p : Finset ℕ) : Set ℕ) := by
        intro m₁ h₁ m₂ h₂ heq
        dsimp only at heq
        have hd1 := (mem_filter.mp (mem_coe.mp h₁)).2
        have hd2 := (mem_filter.mp (mem_coe.mp h₂)).2
        calc m₁ = p ^ (3 * T) * (m₁ / p ^ (3 * T)) := (Nat.mul_div_cancel' hd1).symm
          _ = p ^ (3 * T) * (m₂ / p ^ (3 * T)) := by rw [heq]
          _ = m₂ := Nat.mul_div_cancel' hd2
      have h1 : (b1 p).card ≤ X / p ^ (3 * T) := by
        calc (b1 p).card = ((b1 p).image (fun m => m / p ^ (3 * T))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Icc 1 (X / p ^ (3 * T))).card := Finset.card_le_card himg
          _ = X / p ^ (3 * T) := by simp [Nat.card_Icc]
      have h2le : 2 ^ (3 * T) ≤ p ^ (3 * T) := Nat.pow_le_pow_left hp.two_le _
      exact h1.trans (Nat.div_le_div_left h2le (by positivity))
    have hb1_Q : ((b1 p).card : ℚ) ≤ (X : ℚ) / (P : ℚ) ^ 3 := by
      have hP3_pos : (0 : ℚ) < (P : ℚ) ^ 3 := by positivity
      rw [le_div_iff₀ hP3_pos]
      have hnat : (b1 p).card * P ^ 3 ≤ X := by
        rw [← hP3_eq]
        exact (Nat.mul_le_mul_right _ hb1_card).trans (Nat.div_mul_le_self X _)
      exact_mod_cast hnat
    -- Part 2: few high base-p digits
    have hpJ_le_X : p ^ J ≤ X := by
      calc p ^ J ≤ P ^ J := Nat.pow_le_pow_left hp_le_P J
        _ = (2 ^ T) ^ (128 * w * T) := rfl
        _ = 2 ^ (T * (128 * w * T)) := (pow_mul 2 T _).symm
        _ = X := by dsimp [X]; congr 1; ring
    have hpJ_pos : 0 < p ^ J := pow_pos hp.pos J
    let good : Finset ℕ := (range p).filter (fun r => p ≤ 2 * r)
    have hgood_sub : good ⊆ range p := Finset.filter_subset _ _
    have hgood_ge : p ≤ 3 * good.card := by
      have hcomp : (range p \ good) ⊆ range ((p + 1) / 2) := by
        intro r hr
        rcases mem_sdiff.mp hr with ⟨hrp, hrng⟩
        have hr_lt : r < p := mem_range.mp hrp
        have hlt : 2 * r < p := by
          have : ¬ (p ≤ 2 * r) := fun h => hrng (mem_filter.mpr ⟨hrp, h⟩)
          omega
        exact mem_range.mpr (by omega)
      have hdiff_le : (range p \ good).card ≤ (p + 1) / 2 :=
        (Finset.card_le_card hcomp).trans (by rw [card_range])
      have hpart := Finset.card_sdiff_add_card_eq_card hgood_sub
      rw [card_range] at hpart
      have hp2 : 2 ≤ p := hp.two_le
      omega
    let F : Finset ℕ := (range (p ^ J)).filter (fun y =>
      ((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card < (3 * T) * w)
    have hF_bound : (F.card : ℚ) ≤ ((1 / 2 : ℚ) ^ (29 * T)) * ((p : ℚ) ^ J) := by
      have hlow : (F.card : ℚ) * ((1 / 2 : ℚ) ^ ((3 * T) * w)) ≤
          ∑ y ∈ F, (1 / 2 : ℚ) ^ (((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hy => ?_
        have hlt : ((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card < (3 * T) * w :=
          (mem_filter.mp hy).2
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hbase_le : (p : ℚ) - (good.card : ℚ) / 2 ≤ ((5 : ℚ) / 6) * (p : ℚ) := by
        have hgQ : (p : ℚ) ≤ 3 * (good.card : ℚ) := by exact_mod_cast hgood_ge
        linarith
      have hbase_nn : (0 : ℚ) ≤ (p : ℚ) - (good.card : ℚ) / 2 := by
        have hg_le : (good.card : ℚ) ≤ (p : ℚ) := by
          exact_mod_cast ((Finset.card_le_card hgood_sub).trans (by rw [card_range]))
        linarith
      have hsum_le : ∑ y ∈ F, (1 / 2 : ℚ) ^ (((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card) ≤
          ((5 : ℚ) / 6) ^ J * ((p : ℚ) ^ J) := by
        calc ∑ y ∈ F, (1 / 2 : ℚ) ^ (((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card)
            ≤ ∑ y ∈ range (p ^ J), (1 / 2 : ℚ) ^ (((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = ((p : ℚ) - (good.card : ℚ) / 2) ^ J := exp_tilt_base_sum_rat p hp.pos good hgood_sub J
          _ ≤ (((5 : ℚ) / 6) * (p : ℚ)) ^ J := pow_le_pow_left₀ hbase_nn hbase_le J
          _ = ((5 : ℚ) / 6) ^ J * ((p : ℚ) ^ J) := mul_pow _ _ J
      have h56_le : ((5 : ℚ) / 6) ^ J ≤ ((1 / 2 : ℚ) ^ (32 * w * T)) := by
        have hJ_eq : J = 4 * (32 * w * T) := by dsimp [J]; ring
        rw [hJ_eq, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num : ((5 : ℚ) / 6) ^ 4 ≤ 1 / 2) _
      have hcomb : (F.card : ℚ) * ((1 / 2 : ℚ) ^ ((3 * T) * w)) ≤
          ((1 / 2 : ℚ) ^ (32 * w * T)) * ((p : ℚ) ^ J) :=
        (hlow.trans hsum_le).trans (mul_le_mul_of_nonneg_right h56_le (by positivity))
      have hsplit2 : ((1 / 2 : ℚ) ^ (32 * w * T)) =
          ((1 / 2 : ℚ) ^ (29 * w * T)) * ((1 / 2 : ℚ) ^ ((3 * T) * w)) := by
        rw [← pow_add]; congr 1; ring
      rw [hsplit2] at hcomb
      have hpos2 : (0 : ℚ) < (1 / 2 : ℚ) ^ ((3 * T) * w) := by positivity
      have hcancel : (F.card : ℚ) ≤ ((1 / 2 : ℚ) ^ (29 * w * T)) * ((p : ℚ) ^ J) := by
        have hcomb' : (F.card : ℚ) * ((1 / 2 : ℚ) ^ ((3 * T) * w)) ≤
            (((1 / 2 : ℚ) ^ (29 * w * T)) * ((p : ℚ) ^ J)) * ((1 / 2 : ℚ) ^ ((3 * T) * w)) := by
          linarith
        exact le_of_mul_le_mul_right hcomb' hpos2
      have h29_le : (1 / 2 : ℚ) ^ (29 * w * T) ≤ (1 / 2 : ℚ) ^ (29 * T) := by
        refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        have h1 : 29 * 1 * T ≤ 29 * w * T := Nat.mul_le_mul_right T (Nat.mul_le_mul_left 29 hw)
        simpa using h1
      exact hcancel.trans (mul_le_mul_of_nonneg_right h29_le (by positivity))
    have hb2_le : (b2 p).card ≤ (X / p ^ J + 1) * F.card := by
      have hsub : b2 p ⊆ (range (X / p ^ J + 1) ×ˢ F).image (fun q => q.1 * p ^ J + q.2) := by
        intro m hm
        rcases mem_filter.mp hm with ⟨hmI, hlt⟩
        have hmX : m ≤ X := (mem_Icc.mp hmI).2
        let q := m / p ^ J
        let y := m % p ^ J
        have hq_lt : q < X / p ^ J + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hmX)
        have hy_lt : y < p ^ J := Nat.mod_lt m hpJ_pos
        have hm_eq : q * p ^ J + y = m := by rw [mul_comm]; exact Nat.div_add_mod m (p ^ J)
        have hcard_eq : ((range J).filter (fun d => (y / p ^ d) % p ∈ good)).card =
            ((range J).filter (fun d => p ≤ 2 * ((m / p ^ d) % p))).card := by
          congr 1
          refine Finset.filter_congr fun d hd => ?_
          have hd_lt : d < J := mem_range.mp hd
          have hpow_split : p ^ J = p ^ d * (p * p ^ (J - 1 - d)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hmod_eq : (m / p ^ d) % p = (y / p ^ d) % p := by
            rw [← hm_eq, hpow_split, show q * (p ^ d * (p * p ^ (J - 1 - d))) + y =
                y + p ^ d * (q * p ^ (J - 1 - d) * p) by ring,
              Nat.add_mul_div_left _ _ (pow_pos hp.pos d), Nat.add_mul_mod_self_right]
          rw [← hmod_eq]
          simp only [good, mem_filter, mem_range, Nat.mod_lt _ hp.pos, true_and]
        refine mem_image.mpr ⟨(q, y), mem_product.mpr ⟨mem_range.mpr hq_lt,
          mem_filter.mpr ⟨mem_range.mpr hy_lt, hcard_eq.symm ▸ hlt⟩⟩, hm_eq⟩
      calc (b2 p).card
          ≤ ((range (X / p ^ J + 1) ×ˢ F).image (fun q => q.1 * p ^ J + q.2)).card :=
            Finset.card_le_card hsub
        _ ≤ (range (X / p ^ J + 1) ×ˢ F).card := Finset.card_image_le
        _ = (X / p ^ J + 1) * F.card := by rw [Finset.card_product, Finset.card_range]
    have hb2_Q : ((b2 p).card : ℚ) ≤ (X : ℚ) / (P : ℚ) ^ 3 := by
      have hdiv_ge1 : 1 ≤ X / p ^ J := (Nat.le_div_iff_mul_le hpJ_pos).mpr (by simpa using hpJ_le_X)
      have hblk_le : ((X / p ^ J + 1 : ℕ) : ℚ) ≤ 2 * ((X : ℚ) / ((p : ℚ) ^ J)) := by
        have h1 : X / p ^ J + 1 ≤ 2 * (X / p ^ J) := by omega
        have h1Q : ((X / p ^ J + 1 : ℕ) : ℚ) ≤ 2 * ((X / p ^ J : ℕ) : ℚ) := by exact_mod_cast h1
        have h2Q : ((X / p ^ J : ℕ) : ℚ) ≤ (X : ℚ) / ((p : ℚ) ^ J) := by
          rw [le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos) J)]
          exact_mod_cast Nat.div_mul_le_self X (p ^ J)
        linarith
      have hpJ_ne : ((p : ℚ) ^ J) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hp.pos) J).ne'
      have h29_vs_3 : 2 * ((1 / 2 : ℚ) ^ (29 * T)) ≤ 1 / (P : ℚ) ^ 3 := by
        have hP3Q : (P : ℚ) ^ 3 = (2 : ℚ) ^ (3 * T) := by
          dsimp [P]; push_cast; rw [← pow_mul, mul_comm]
        rw [hP3Q, one_div_pow]
        have hge : 3 * T + 1 ≤ 29 * T := by omega
        have hpow : (2 : ℚ) ^ (3 * T + 1) ≤ (2 : ℚ) ^ (29 * T) :=
          pow_le_pow_right₀ (by norm_num) hge
        have hpos29 : (0 : ℚ) < (2 : ℚ) ^ (29 * T) := by positivity
        have hpos3 : (0 : ℚ) < (2 : ℚ) ^ (3 * T) := by positivity
        have hlhs : (2 : ℚ) * (1 / (2 : ℚ) ^ (29 * T)) = 2 / (2 : ℚ) ^ (29 * T) := by ring
        rw [hlhs, div_le_div_iff₀ hpos29 hpos3]
        rw [pow_succ] at hpow
        linarith
      calc ((b2 p).card : ℚ)
          ≤ ((X / p ^ J + 1 : ℕ) : ℚ) * (F.card : ℚ) := by exact_mod_cast hb2_le
        _ ≤ (2 * ((X : ℚ) / ((p : ℚ) ^ J))) * (((1 / 2 : ℚ) ^ (29 * T)) * ((p : ℚ) ^ J)) :=
            mul_le_mul hblk_le hF_bound (Nat.cast_nonneg _) (by positivity)
        _ = (2 * ((1 / 2 : ℚ) ^ (29 * T))) * (X : ℚ) := by
            field_simp [hpJ_ne]
        _ ≤ (1 / (P : ℚ) ^ 3) * (X : ℚ) :=
            mul_le_mul_of_nonneg_right h29_vs_3 (Nat.cast_nonneg X)
        _ = (X : ℚ) / (P : ℚ) ^ 3 := by ring
    have hunion_le : ((b1 p ∪ b2 p).card : ℚ) ≤ ((b1 p).card : ℚ) + ((b2 p).card : ℚ) := by
      exact_mod_cast Finset.card_union_le (b1 p) (b2 p)
    have hsum_eq : (X : ℚ) / (P : ℚ) ^ 3 + (X : ℚ) / (P : ℚ) ^ 3 = 2 * (X : ℚ) / (P : ℚ) ^ 3 := by ring
    linarith
  refine ⟨b, ?_, ?_⟩
  · have hb_Q : (b.card : ℚ) ≤ (P : ℚ) * (2 * (X : ℚ) / (P : ℚ) ^ 3) := by
      have hcard_le : (b.card : ℚ) ≤ ∑ p ∈ Pr, (((b1 p ∪ b2 p).card : ℚ)) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (b.card : ℚ) ≤ ∑ p ∈ Pr, (((b1 p ∪ b2 p).card : ℚ)) := hcard_le
        _ ≤ ∑ _p ∈ Pr, (2 * (X : ℚ) / (P : ℚ) ^ 3) := Finset.sum_le_sum hper_p
        _ = (Pr.card : ℚ) * (2 * (X : ℚ) / (P : ℚ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P : ℚ) * (2 * (X : ℚ) / (P : ℚ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hPr_card) (by positivity)
    have hP_rpos : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
    have hP2_le : (2 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP_ge2
    have hPb_Q : ((P * b.card : ℕ) : ℚ) ≤ (X : ℚ) := by
      have h1 : (P : ℚ) * (b.card : ℚ) ≤ (P : ℚ) * ((P : ℚ) * (2 * (X : ℚ) / (P : ℚ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hb_Q hP_rpos.le
      have h2 : (P : ℚ) * ((P : ℚ) * (2 * (X : ℚ) / (P : ℚ) ^ 3)) = (2 / (P : ℚ)) * (X : ℚ) := by
        field_simp [hP_rpos.ne']
      have h3 : (2 / (P : ℚ)) * (X : ℚ) ≤ 1 * (X : ℚ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg X)
        rw [div_le_one hP_rpos]
        exact hP2_le
      push_cast
      linarith
    exact_mod_cast hPb_Q
  · intro m hm0 hmX p hp hpP hcond
    have hpPr : p ∈ Pr := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hpP⟩, hp⟩
    refine mem_biUnion.mpr ⟨p, hpPr, ?_⟩
    rcases hcond with hdvd | hlow
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0, hmX⟩, hdvd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hm0, hmX⟩, hlow⟩)

end OMA.Proof_Erdos396_Up76328_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2.H2 :=
  OMA.Proof_Erdos396_Up76328_H2.solution_aux
