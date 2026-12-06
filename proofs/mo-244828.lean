import OMAStatements.S_mo_244828

namespace OMA.S_mo_244828

noncomputable section
open Classical Filter
open scoped Matrix Topology

private lemma bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma signBit_add_one (x : Bit) : signBit (x + 1) = - signBit x := by
  have h11 : (1 : Bit) + 1 = 0 := by decide
  have h10 : (1 : Bit) ≠ 0 := by decide
  rcases bit_cases x with rfl | rfl <;> simp [signBit, h11, h10]

private lemma sum_signBit_dot {t : ℕ} (v : Site t → Bit) :
    (∑ b : Site t → Bit, signBit (v ⬝ᵥ b)) / (Fintype.card (Site t → Bit) : ℝ) =
      if v = 0 then 1 else 0 := by
  by_cases hv : v = 0
  · subst hv
    have hcard : (Fintype.card (Site t → Bit) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [signBit, hcard]
  · simp only [hv, if_false]
    have hex : ∃ y₀ : Site t, v y₀ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    rcases hex with ⟨y₀, hy₀⟩
    have hv1 : v y₀ = 1 := by
      generalize hval : v y₀ = z at hy₀ ⊢
      fin_cases z
      · exact absurd rfl hy₀
      · rfl
    let flip : (Site t → Bit) → (Site t → Bit) := fun b => Function.update b y₀ (b y₀ + 1)
    have hinv : Function.Involutive flip := by
      intro b
      ext y
      by_cases hy : y = y₀
      · subst hy
        simp only [flip, Function.update_self]
        have : (1 : Bit) + 1 = 0 := by decide
        rw [add_assoc, this, add_zero]
      · simp [flip, Function.update_of_ne hy]
    have hdot : ∀ b : Site t → Bit, v ⬝ᵥ flip b = v ⬝ᵥ b + 1 := by
      intro b
      simp only [dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
      have hrest : ∑ x ∈ Finset.univ.erase y₀, v x * flip b x =
          ∑ x ∈ Finset.univ.erase y₀, v x * b x := by
        apply Finset.sum_congr rfl
        intro x hx
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]
      simp only [flip, Function.update_self, hv1, one_mul]
      ring
    have hsum : ∑ b : Site t → Bit, signBit (v ⬝ᵥ b) = 0 := by
      have heq : ∑ b : Site t → Bit, signBit (v ⬝ᵥ flip b) =
          ∑ b : Site t → Bit, signBit (v ⬝ᵥ b) :=
        Equiv.sum_comp hinv.toPerm (fun b => signBit (v ⬝ᵥ b))
      have hneg : ∑ b : Site t → Bit, signBit (v ⬝ᵥ flip b) =
          - ∑ b : Site t → Bit, signBit (v ⬝ᵥ b) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        rw [hdot b, signBit_add_one]
      linarith
    rw [hsum, zero_div]

private lemma part1 (p : ℝ) (t : ℕ) : extinctBy p t = dualMean p t := by
  unfold extinctBy dualMean
  apply Finset.sum_congr rfl
  intro h _
  congr 1
  have hmul : ∀ b : Site t → Bit, (transfer h *ᵥ b) 0 = transfer h 0 ⬝ᵥ b := by
    intro b
    rfl
  simp_rw [hmul]
  exact (sum_signBit_dot (transfer h 0)).symm

private lemma part2 (p : ℝ) (l r : Bit) :
    (∑ a : Fin 3, weight p a * (if backwardBit a l r = 1 then 1 else 0)) =
      if l = 0 ∧ r = 0 then 0 else if l = r then 1 - p else (1 + p) / 2 := by
  have h11 : (1 : Bit) + 1 = 0 := by decide
  have h10 : (1 : Bit) ≠ 0 := by decide
  have h01 : (0 : Bit) ≠ 1 := by decide
  rcases bit_cases l with rfl | rfl <;> rcases bit_cases r with rfl | rfl <;>
    simp [Fin.sum_univ_three, weight, backwardBit, h11, h10, h01] <;> ring

private lemma avoid_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n x, 0 ≤ avoid p n x ∧ avoid p n x ≤ 1
  | 0, _ => ⟨by norm_num [avoid], by norm_num [avoid]⟩
  | n + 1, x => by
    have ih := avoid_mem_Icc hp0 hp1 n
    have hq : ∀ y, 0 ≤ (if y = 0 then (0 : ℝ) else avoid p n y) ∧
        (if y = 0 then (0 : ℝ) else avoid p n y) ≤ 1 := by
      intro y
      split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ih y
    simp only [avoid]
    constructor
    · apply div_nonneg
      · apply Finset.sum_nonneg
        intro k _
        rcases hq (x + Pi.single k 1) with ⟨ha0, ha1⟩
        rcases hq (x - Pi.single k 1) with ⟨hb0, hb1⟩
        have hab : 0 ≤ (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) *
            (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1)) :=
          mul_nonneg ha0 hb0
        nlinarith
      · norm_num
    · rw [div_le_one (by norm_num)]
      have hle : ∀ k : Fin 3,
          (1 - p) / 2 *
              ((if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) +
                (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1))) +
            p * (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) *
              (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1)) ≤ 1 := by
        intro k
        rcases hq (x + Pi.single k 1) with ⟨ha0, ha1⟩
        rcases hq (x - Pi.single k 1) with ⟨hb0, hb1⟩
        have hab : (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) *
            (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1)) ≤ 1 := by
          nlinarith
        nlinarith
      calc
        ∑ k : Fin 3,
            ((1 - p) / 2 *
                ((if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) +
                  (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1))) +
              p * (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) *
                (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1)))
          ≤ ∑ _k : Fin 3, (1 : ℝ) := Finset.sum_le_sum (fun k _ => hle k)
        _ = 3 := by norm_num

private lemma avoid_antitone_step {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n x, avoid p (n + 1) x ≤ avoid p n x
  | 0, x => (avoid_mem_Icc hp0 hp1 1 x).2
  | n + 1, x => by
    have ih := avoid_antitone_step hp0 hp1 n
    have hmem := avoid_mem_Icc hp0 hp1
    simp only [avoid]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply Finset.sum_le_sum
    intro k _
    have hq_le : ∀ y, (if y = 0 then (0 : ℝ) else avoid p (n + 1) y) ≤
        (if y = 0 then (0 : ℝ) else avoid p n y) := by
      intro y
      split_ifs
      · exact le_rfl
      · exact ih y
    have hq_nn : ∀ m y, 0 ≤ (if y = 0 then (0 : ℝ) else avoid p m y) := by
      intro m y
      split_ifs
      · exact le_rfl
      · exact (hmem m y).1
    have ha1 := hq_le (x + Pi.single k 1)
    have hb1 := hq_le (x - Pi.single k 1)
    have ha0 := hq_nn (n + 1) (x + Pi.single k 1)
    have hb0 := hq_nn (n + 1) (x - Pi.single k 1)
    have ha0' := hq_nn n (x + Pi.single k 1)
    have hb0' := hq_nn n (x - Pi.single k 1)
    have hab : (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p (n + 1) (x + Pi.single k 1)) *
        (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p (n + 1) (x - Pi.single k 1)) ≤
        (if x + Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x + Pi.single k 1)) *
        (if x - Pi.single k 1 = 0 then (0 : ℝ) else avoid p n (x - Pi.single k 1)) :=
      mul_le_mul ha1 hb1 hb0 ha0'
    have hpab := mul_le_mul_of_nonneg_left hab hp0.le
    rw [mul_assoc p, mul_assoc p]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add ha1 hb1) (by linarith)) hpab

private lemma avoid_antitone {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) :
    Antitone (fun n => avoid p n x) :=
  antitone_nat_of_succ_le (fun n => avoid_antitone_step hp0 hp1 n x)

private def avoidLim (p : ℝ) (x : Point) : ℝ := ⨅ n, avoid p n x

private lemma tendsto_avoidLim {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) :
    Tendsto (fun n => avoid p n x) atTop (𝓝 (avoidLim p x)) := by
  apply tendsto_atTop_ciInf (avoid_antitone hp0 hp1 x)
  exact ⟨0, by rintro _ ⟨n, rfl⟩; exact (avoid_mem_Icc hp0 hp1 n x).1⟩

private lemma avoidLim_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) :
    0 ≤ avoidLim p x ∧ avoidLim p x ≤ 1 := by
  constructor
  · exact le_ciInf (fun n => (avoid_mem_Icc hp0 hp1 n x).1)
  · exact (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact (avoid_mem_Icc hp0 hp1 n x).1⟩ 0).trans
      (avoid_mem_Icc hp0 hp1 0 x).2

private def gLim (p : ℝ) (y : Point) : ℝ := if y = 0 then 0 else avoidLim p y

private lemma avoidLim_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) :
    avoidLim p x =
      (∑ k : Fin 3,
        ((1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) +
          p * gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1))) / 3 := by
  have h1 : Tendsto (fun n => avoid p (n + 1) x) atTop (𝓝 (avoidLim p x)) :=
    (tendsto_avoidLim hp0 hp1 x).comp (tendsto_add_atTop_nat 1)
  have hq : ∀ y, Tendsto (fun n => if y = 0 then (0 : ℝ) else avoid p n y) atTop (𝓝 (gLim p y)) := by
    intro y
    by_cases hy : y = 0
    · simp [hy, gLim]
    · simp only [hy, if_false, gLim]
      exact tendsto_avoidLim hp0 hp1 y
  have h2 : Tendsto (fun n => avoid p (n + 1) x) atTop
      (𝓝 ((∑ k : Fin 3,
        ((1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) +
          p * gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1))) / 3)) := by
    simp only [avoid]
    apply Tendsto.div_const
    apply tendsto_finset_sum
    intro k _
    have ha := hq (x + Pi.single k 1)
    have hb := hq (x - Pi.single k 1)
    exact ((tendsto_const_nhds.mul (ha.add hb)).add ((tendsto_const_nhds.mul ha).mul hb))
  exact tendsto_nhds_unique h1 h2

private def uLim (p : ℝ) (x : Point) : ℝ := 1 - gLim p x

private def Fop (p a b : ℝ) : ℝ := (1 + p) / 2 * (a + b) - p * a * b

private lemma Fop_eq (p a b : ℝ) :
    Fop p a b = 1 - ((1 - p) / 2 * ((1 - a) + (1 - b)) + p * (1 - a) * (1 - b)) := by
  unfold Fop; ring

private lemma Fop_mono {p a a' b b' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : a ≤ a') (ha1 : a' ≤ 1) (hb : b ≤ b') (hb1 : b' ≤ 1) :
    Fop p a b ≤ Fop p a' b' := by
  rw [Fop_eq, Fop_eq, mul_assoc p, mul_assoc p]
  have hprod : (1 - a') * (1 - b') ≤ (1 - a) * (1 - b) := by nlinarith
  have hpprod := mul_le_mul_of_nonneg_left hprod hp0.le
  have hlin : (1 - p) / 2 * ((1 - a') + (1 - b')) ≤ (1 - p) / 2 * ((1 - a) + (1 - b)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

private lemma Fop_ge_linear {p a b : ℝ} (hp0 : 0 < p)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (1 - p) / 2 * (a + b) ≤ Fop p a b := by
  unfold Fop
  have hab : a * b ≤ a := by nlinarith
  have hpab := mul_le_mul_of_nonneg_left hab hp0.le
  rw [mul_assoc p]
  nlinarith

private lemma Fop_ge_bound {p c a b : ℝ} (hp0 : 0 < p)
    (ha0 : 0 ≤ a) (ha : a ≤ c) (hb0 : 0 ≤ b) (hb : b ≤ c) :
    (1 + p - p * c) / 2 * (a + b) ≤ Fop p a b := by
  unfold Fop
  have hab : 2 * (a * b) ≤ c * (a + b) := by nlinarith
  have hpab := mul_le_mul_of_nonneg_left hab hp0.le
  rw [mul_assoc p]
  linarith

private lemma uLim_mem_Icc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) :
    0 ≤ uLim p x ∧ uLim p x ≤ 1 := by
  unfold uLim gLim
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · have h := avoidLim_mem_Icc hp0 hp1 x
    exact ⟨by linarith, by linarith⟩

private lemma uLim_zero (p : ℝ) : uLim p 0 = 1 := by
  simp [uLim, gLim]

private lemma uLim_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : Point} (hx : x ≠ 0) :
    uLim p x = (∑ k : Fin 3, Fop p (uLim p (x + Pi.single k 1)) (uLim p (x - Pi.single k 1))) / 3 := by
  have hgx : gLim p x = avoidLim p x := by simp [gLim, hx]
  unfold uLim
  rw [hgx, avoidLim_eq hp0 hp1 x]
  have hterm : ∀ k : Fin 3,
      Fop p (1 - gLim p (x + Pi.single k 1)) (1 - gLim p (x - Pi.single k 1)) =
        1 - ((1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) +
          p * gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1)) := by
    intro k
    rw [Fop_eq]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_ofNat]
  ring

private lemma uLim_pos_of_norm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ n : ℕ, ∀ x : Point, (∑ k : Fin 3, (x k).natAbs) = n → 0 < uLim p x
  | 0, x, hx => by
    have hx0 : x = 0 := by
      ext k
      have hk : (x k).natAbs = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j : Fin 3 => (x j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hx.le)
      exact Int.natAbs_eq_zero.mp hk
    rw [hx0, uLim_zero]
    norm_num
  | n + 1, x, hx => by
    have hxne : x ≠ 0 := by
      intro h0
      simp [h0] at hx
    have hex : ∃ k₀ : Fin 3, x k₀ ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hxne (funext hall)
    rcases hex with ⟨k₀, hk₀⟩
    have hstep : 0 < uLim p (x + Pi.single k₀ 1) + uLim p (x - Pi.single k₀ 1) := by
      by_cases hpos : 0 < x k₀
      · let y : Point := x - Pi.single k₀ 1
        have hnorm : (∑ k : Fin 3, (y k).natAbs) = n := by
          have h1 : ∀ k : Fin 3, k ≠ k₀ → (y k).natAbs = (x k).natAbs := by
            intro k hk; simp [y, Pi.single_eq_of_ne hk]
          have h2 : (y k₀).natAbs + 1 = (x k₀).natAbs := by
            simp only [y, Pi.sub_apply, Pi.single_eq_same]
            omega
          have hs := Finset.add_sum_erase Finset.univ (fun k : Fin 3 => (y k).natAbs)
            (Finset.mem_univ k₀)
          have hs' := Finset.add_sum_erase Finset.univ (fun k : Fin 3 => (x k).natAbs)
            (Finset.mem_univ k₀)
          have hrest : ∑ k ∈ Finset.univ.erase k₀, (y k).natAbs =
              ∑ k ∈ Finset.univ.erase k₀, (x k).natAbs :=
            Finset.sum_congr rfl (fun k hk => h1 k (Finset.ne_of_mem_erase hk))
          omega
        have hpos_y := uLim_pos_of_norm hp0 hp1 n y hnorm
        have hnn := (uLim_mem_Icc hp0 hp1 (x + Pi.single k₀ 1)).1
        linarith
      · have hneg : x k₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hk₀
        let y : Point := x + Pi.single k₀ 1
        have hnorm : (∑ k : Fin 3, (y k).natAbs) = n := by
          have h1 : ∀ k : Fin 3, k ≠ k₀ → (y k).natAbs = (x k).natAbs := by
            intro k hk; simp [y, Pi.single_eq_of_ne hk]
          have h2 : (y k₀).natAbs + 1 = (x k₀).natAbs := by
            simp only [y, Pi.add_apply, Pi.single_eq_same]
            omega
          have hs := Finset.add_sum_erase Finset.univ (fun k : Fin 3 => (y k).natAbs)
            (Finset.mem_univ k₀)
          have hs' := Finset.add_sum_erase Finset.univ (fun k : Fin 3 => (x k).natAbs)
            (Finset.mem_univ k₀)
          have hrest : ∑ k ∈ Finset.univ.erase k₀, (y k).natAbs =
              ∑ k ∈ Finset.univ.erase k₀, (x k).natAbs :=
            Finset.sum_congr rfl (fun k hk => h1 k (Finset.ne_of_mem_erase hk))
          omega
        have hpos_y := uLim_pos_of_norm hp0 hp1 n y hnorm
        have hnn := (uLim_mem_Icc hp0 hp1 (x - Pi.single k₀ 1)).1
        linarith
    rw [uLim_eq hp0 hp1 hxne]
    apply div_pos _ (by norm_num)
    have hnn_term : ∀ k : Fin 3,
        0 ≤ Fop p (uLim p (x + Pi.single k 1)) (uLim p (x - Pi.single k 1)) := by
      intro k
      rcases uLim_mem_Icc hp0 hp1 (x + Pi.single k 1) with ⟨ha0, _⟩
      rcases uLim_mem_Icc hp0 hp1 (x - Pi.single k 1) with ⟨hb0, hb1⟩
      exact le_trans (by nlinarith) (Fop_ge_linear hp0 ha0 hb0 hb1)
    have hpos_k0 : 0 < Fop p (uLim p (x + Pi.single k₀ 1)) (uLim p (x - Pi.single k₀ 1)) := by
      rcases uLim_mem_Icc hp0 hp1 (x + Pi.single k₀ 1) with ⟨ha0, _⟩
      rcases uLim_mem_Icc hp0 hp1 (x - Pi.single k₀ 1) with ⟨hb0, hb1⟩
      exact lt_of_lt_of_le (by nlinarith) (Fop_ge_linear hp0 ha0 hb0 hb1)
    exact lt_of_lt_of_le hpos_k0
      (Finset.single_le_sum (fun k _ => hnn_term k) (Finset.mem_univ k₀))

private lemma uLim_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : Point) : 0 < uLim p x :=
  uLim_pos_of_norm hp0 hp1 _ x rfl

private def phi (L : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs < L then Real.cos ((n : ℝ) * (Real.pi / (2 * (L : ℝ)))) else 0

private lemma phi_pos {L : ℕ} {n : ℤ} (hn : n.natAbs < L) : 0 < phi L n := by
  unfold phi
  rw [if_pos hn]
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |(n : ℝ)| < (L : ℝ) := by
    rw [← Int.cast_abs]
    exact_mod_cast (abs_lt.mpr ⟨by omega, by omega⟩ : |n| < (L : ℤ))
  have hlt : |(n : ℝ) * (Real.pi / (2 * (L : ℝ)))| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (div_pos hpi (by positivity))]
    calc
      |(n : ℝ)| * (Real.pi / (2 * (L : ℝ)))
        < (L : ℝ) * (Real.pi / (2 * (L : ℝ))) :=
          mul_lt_mul_of_pos_right habs (div_pos hpi (by positivity))
      _ = Real.pi / 2 := by field_simp
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)

private lemma phi_nonneg (L : ℕ) (n : ℤ) : 0 ≤ phi L n := by
  by_cases hn : n.natAbs < L
  · exact (phi_pos hn).le
  · simp [phi, hn]

private lemma phi_le_one (L : ℕ) (n : ℤ) : phi L n ≤ 1 := by
  unfold phi
  split_ifs
  · exact Real.cos_le_one _
  · exact zero_le_one

private lemma phi_zero {L : ℕ} (hL : 0 < L) : phi L 0 = 1 := by
  simp [phi, hL]

private lemma phi_eq_cos_of_le {L : ℕ} (hL : 0 < L) {m : ℤ} (hm : m.natAbs ≤ L) :
    phi L m = Real.cos ((m : ℝ) * (Real.pi / (2 * (L : ℝ)))) := by
  by_cases hlt : m.natAbs < L
  · simp [phi, hlt]
  · have heq : m.natAbs = L := le_antisymm hm (not_lt.mp hlt)
    simp only [phi, hlt, if_false]
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
    have hcases : m = (L : ℤ) ∨ m = -(L : ℤ) := by omega
    rcases hcases with hmpos | hmneg
    · have hm' : (m : ℝ) = (L : ℝ) := by exact_mod_cast hmpos
      rw [hm']
      have : (L : ℝ) * (Real.pi / (2 * (L : ℝ))) = Real.pi / 2 := by field_simp
      rw [this, Real.cos_pi_div_two]
    · have hm' : (m : ℝ) = -(L : ℝ) := by exact_mod_cast hmneg
      rw [hm']
      have : -(L : ℝ) * (Real.pi / (2 * (L : ℝ))) = -(Real.pi / 2) := by field_simp
      rw [this, Real.cos_neg, Real.cos_pi_div_two]

private lemma phi_laplacian {L : ℕ} (hL : 0 < L) (n : ℤ) :
    2 * Real.cos (Real.pi / (2 * (L : ℝ))) * phi L n ≤ phi L (n + 1) + phi L (n - 1) := by
  by_cases hn : n.natAbs < L
  · have h1 : (n + 1).natAbs ≤ L := by omega
    have h2 : (n - 1).natAbs ≤ L := by omega
    rw [phi_eq_cos_of_le hL h1, phi_eq_cos_of_le hL h2, phi_eq_cos_of_le hL hn.le]
    set θ := Real.pi / (2 * (L : ℝ))
    have e1 : ((n + 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    have e2 : ((n - 1 : ℤ) : ℝ) * θ = (n : ℝ) * θ - θ := by push_cast; ring
    rw [e1, e2, Real.cos_add, Real.cos_sub]
    linarith
  · simp only [phi, hn, if_false, mul_zero]
    exact add_nonneg (phi_nonneg L (n + 1)) (phi_nonneg L (n - 1))

private def bump (L : ℕ) (x : Point) : ℝ := ∏ k : Fin 3, phi L (x k)

private lemma bump_nonneg (L : ℕ) (x : Point) : 0 ≤ bump L x :=
  Finset.prod_nonneg (fun k _ => phi_nonneg L (x k))

private lemma bump_le_one (L : ℕ) (x : Point) : bump L x ≤ 1 :=
  Finset.prod_le_one (fun k _ => phi_nonneg L (x k)) (fun k _ => phi_le_one L (x k))

private lemma bump_zero {L : ℕ} (hL : 0 < L) : bump L 0 = 1 := by
  simp [bump, phi_zero hL]

private lemma bump_laplacian {L : ℕ} (hL : 0 < L) (x : Point) :
    6 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L x ≤
      ∑ k : Fin 3, (bump L (x + Pi.single k 1) + bump L (x - Pi.single k 1)) := by
  have hterm : ∀ k : Fin 3,
      2 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L x ≤
        bump L (x + Pi.single k 1) + bump L (x - Pi.single k 1) := by
    intro k
    let xp : Point := x + Pi.single k 1
    let xm : Point := x - Pi.single k 1
    change 2 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L x ≤ bump L xp + bump L xm
    unfold bump
    rw [← Finset.mul_prod_erase Finset.univ (fun j => phi L (x j)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j => phi L (xp j)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase Finset.univ (fun j => phi L (xm j)) (Finset.mem_univ k)]
    have hrest1 : ∏ j ∈ Finset.univ.erase k, phi L (xp j) =
        ∏ j ∈ Finset.univ.erase k, phi L (x j) :=
      Finset.prod_congr rfl (fun j hj => by simp [xp, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])
    have hrest2 : ∏ j ∈ Finset.univ.erase k, phi L (xm j) =
        ∏ j ∈ Finset.univ.erase k, phi L (x j) :=
      Finset.prod_congr rfl (fun j hj => by simp [xm, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])
    rw [hrest1, hrest2]
    simp only [xp, xm, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    rw [← add_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (phi_laplacian hL (x k))
      (Finset.prod_nonneg (fun j _ => phi_nonneg L (x j)))
  calc
    6 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L x
      = ∑ _k : Fin 3, (2 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L x) := by
        simp [Fin.sum_univ_three]; ring
    _ ≤ ∑ k : Fin 3, (bump L (x + Pi.single k 1) + bump L (x - Pi.single k 1)) :=
        Finset.sum_le_sum (fun k _ => hterm k)

private def boxFinset (L : ℕ) : Finset Point :=
  Fintype.piFinset (fun _ : Fin 3 => Finset.Ioo (-(L : ℤ)) (L : ℤ))

private lemma mem_boxFinset {L : ℕ} {x : Point} :
    x ∈ boxFinset L ↔ ∀ k : Fin 3, (x k).natAbs < L := by
  simp only [boxFinset, Fintype.mem_piFinset, Finset.mem_Ioo]
  constructor <;> intro h k <;> have := h k <;> omega

private lemma bump_pos_of_mem {L : ℕ} {x : Point} (hx : x ∈ boxFinset L) : 0 < bump L x :=
  Finset.prod_pos (fun k _ => phi_pos (mem_boxFinset.mp hx k))

private lemma bump_eq_zero_of_not_mem {L : ℕ} {x : Point} (hx : x ∉ boxFinset L) : bump L x = 0 := by
  have hex : ∃ k : Fin 3, ¬ (x k).natAbs < L := by
    by_contra hall
    push_neg at hall
    exact hx (mem_boxFinset.mpr hall)
  rcases hex with ⟨k, hk⟩
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  simp [phi, hk]

private lemma exists_large_L {p : ℝ} (hp0 : 0 < p) :
    ∃ L : ℕ, 0 < L ∧ 1 ≤ (1 + p / 2) * Real.cos (Real.pi / (2 * (L : ℝ))) := by
  have h1 : Tendsto (fun L : ℕ => (1 + p / 2) * Real.cos (Real.pi / (2 * (L : ℝ))))
      atTop (𝓝 ((1 + p / 2) * 1)) := by
    have hdiv : Tendsto (fun L : ℕ => Real.pi / (2 * (L : ℝ))) atTop (𝓝 0) := by
      have hdiv' : Tendsto (fun L : ℕ => (Real.pi / 2) / (L : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      exact hdiv'.congr (fun L => by rw [div_mul_eq_div_div])
    have hcos : Tendsto (fun L : ℕ => Real.cos (Real.pi / (2 * (L : ℝ)))) atTop (𝓝 (Real.cos 0)) :=
      Real.continuous_cos.continuousAt.tendsto.comp hdiv
    rw [Real.cos_zero] at hcos
    exact hcos.const_mul (1 + p / 2)
  have hlt : (1 : ℝ) < (1 + p / 2) * 1 := by linarith
  have hev := (tendsto_order.mp h1).1 1 hlt
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨max N 1, by omega, (hN (max N 1) (le_max_left _ _)).le⟩

private lemma uLim_ge_half {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (y : Point) :
    (1 : ℝ) / 2 ≤ uLim p y := by
  rcases exists_large_L hp0 with ⟨L, hLpos, hLcos⟩
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (L : ℝ))) := by nlinarith
  have h0B : (0 : Point) ∈ boxFinset L := mem_boxFinset.mpr (fun _ => by simp [hLpos])
  let S : Finset ℝ := (boxFinset L).image (fun z => uLim p (z + y) / bump L z)
  have hS : S.Nonempty := ⟨uLim p (0 + y) / bump L 0, Finset.mem_image_of_mem _ h0B⟩
  let c : ℝ := S.min' hS
  have hc_mem : c ∈ S := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hc_mem with ⟨z₀, hz₀B, hz₀eq⟩
  have hc_pos : 0 < c := by
    rw [← hz₀eq]
    exact div_pos (uLim_pos hp0 hp1 (z₀ + y)) (bump_pos_of_mem hz₀B)
  have hc_le : ∀ x : Point, c * bump L (x - y) ≤ uLim p x := by
    intro x
    by_cases hx : x - y ∈ boxFinset L
    · have hmem : uLim p ((x - y) + y) / bump L (x - y) ∈ S :=
        Finset.mem_image_of_mem _ hx
      have hmin : c ≤ uLim p ((x - y) + y) / bump L (x - y) := Finset.min'_le S _ hmem
      rw [sub_add_cancel] at hmin
      exact (le_div_iff₀ (bump_pos_of_mem hx)).mp hmin
    · rw [bump_eq_zero_of_not_mem hx, mul_zero]
      exact (uLim_mem_Icc hp0 hp1 x).1
  have hc_half : (1 : ℝ) / 2 ≤ c := by
    by_contra hlt
    push_neg at hlt
    set x₀ := z₀ + y
    have hux₀ : uLim p x₀ = c * bump L z₀ := by
      have hbpos := bump_pos_of_mem hz₀B
      exact (div_eq_iff hbpos.ne').mp hz₀eq
    have hx₀ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, uLim_zero] at hux₀
      have hble : bump L z₀ ≤ 1 := bump_le_one L z₀
      nlinarith
    have hF_ge : ∀ k : Fin 3,
        (1 + p - p * c) / 2 * (c * bump L (x₀ + Pi.single k 1 - y) +
            c * bump L (x₀ - Pi.single k 1 - y)) ≤
          Fop p (uLim p (x₀ + Pi.single k 1)) (uLim p (x₀ - Pi.single k 1)) := by
      intro k
      have h1 := hc_le (x₀ + Pi.single k 1)
      have h2 := hc_le (x₀ - Pi.single k 1)
      have hm1 := uLim_mem_Icc hp0 hp1 (x₀ + Pi.single k 1)
      have hm2 := uLim_mem_Icc hp0 hp1 (x₀ - Pi.single k 1)
      have hmono := Fop_mono hp0 hp1 h1 hm1.2 h2 hm2.2
      have ha0 : 0 ≤ c * bump L (x₀ + Pi.single k 1 - y) :=
        mul_nonneg hc_pos.le (bump_nonneg L _)
      have ha1 : c * bump L (x₀ + Pi.single k 1 - y) ≤ c :=
        mul_le_of_le_one_right hc_pos.le (bump_le_one L _)
      have hb0 : 0 ≤ c * bump L (x₀ - Pi.single k 1 - y) :=
        mul_nonneg hc_pos.le (bump_nonneg L _)
      have hb1 : c * bump L (x₀ - Pi.single k 1 - y) ≤ c :=
        mul_le_of_le_one_right hc_pos.le (bump_le_one L _)
      exact (Fop_ge_bound hp0 ha0 ha1 hb0 hb1).trans hmono
    have hsum_ge : (1 + p - p * c) * Real.cos (Real.pi / (2 * (L : ℝ))) * (c * bump L z₀) ≤
        uLim p x₀ := by
      rw [uLim_eq hp0 hp1 hx₀ne]
      have h1 : (∑ k : Fin 3, (1 + p - p * c) / 2 *
            (c * bump L (x₀ + Pi.single k 1 - y) + c * bump L (x₀ - Pi.single k 1 - y))) / 3 ≤
          (∑ k : Fin 3, Fop p (uLim p (x₀ + Pi.single k 1)) (uLim p (x₀ - Pi.single k 1))) / 3 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k _ => hF_ge k)) (by norm_num)
      have hshift : ∀ k : Fin 3,
          x₀ + Pi.single k 1 - y = z₀ + Pi.single k 1 ∧
          x₀ - Pi.single k 1 - y = z₀ - Pi.single k 1 := by
        intro k
        constructor <;> ext j <;> simp [x₀] <;> ring
      have h2 : (∑ k : Fin 3, (1 + p - p * c) / 2 *
            (c * bump L (x₀ + Pi.single k 1 - y) + c * bump L (x₀ - Pi.single k 1 - y))) / 3 =
          ((1 + p - p * c) / 6) * c *
            ∑ k : Fin 3, (bump L (z₀ + Pi.single k 1) + bump L (z₀ - Pi.single k 1)) := by
        have hs : ∑ k : Fin 3, (1 + p - p * c) / 2 *
              (c * bump L (x₀ + Pi.single k 1 - y) + c * bump L (x₀ - Pi.single k 1 - y)) =
            ((1 + p - p * c) / 2 * c) *
              ∑ k : Fin 3, (bump L (z₀ + Pi.single k 1) + bump L (z₀ - Pi.single k 1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [(hshift k).1, (hshift k).2]
          ring
        rw [hs]
        ring
      have h3 := bump_laplacian hLpos z₀
      have hcoef : 0 ≤ (1 + p - p * c) / 6 * c := by
        have hpos : 0 < 1 + p - p * c := by nlinarith
        positivity
      calc
        (1 + p - p * c) * Real.cos (Real.pi / (2 * (L : ℝ))) * (c * bump L z₀)
          = ((1 + p - p * c) / 6 * c) * (6 * Real.cos (Real.pi / (2 * (L : ℝ))) * bump L z₀) := by
            ring
        _ ≤ ((1 + p - p * c) / 6 * c) *
              ∑ k : Fin 3, (bump L (z₀ + Pi.single k 1) + bump L (z₀ - Pi.single k 1)) :=
            mul_le_mul_of_nonneg_left h3 hcoef
        _ = (∑ k : Fin 3, (1 + p - p * c) / 2 *
              (c * bump L (x₀ + Pi.single k 1 - y) + c * bump L (x₀ - Pi.single k 1 - y))) / 3 :=
            h2.symm
        _ ≤ (∑ k : Fin 3, Fop p (uLim p (x₀ + Pi.single k 1)) (uLim p (x₀ - Pi.single k 1))) / 3 :=
            h1
    have hstrict : 1 < (1 + p - p * c) * Real.cos (Real.pi / (2 * (L : ℝ))) := by
      have hlt1 : 1 + p / 2 < 1 + p - p * c := by nlinarith
      have hlt2 := mul_lt_mul_of_pos_right hlt1 hcos_pos
      linarith
    have hcbpos : 0 < c * bump L z₀ := mul_pos hc_pos (bump_pos_of_mem hz₀B)
    have hgt := lt_mul_of_one_lt_left hcbpos hstrict
    linarith
  have h0y := hc_le y
  rw [sub_self, bump_zero hLpos, mul_one] at h0y
  exact hc_half.trans h0y

private lemma part3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => avoid p n 0) atTop (𝓝 0) := by
  have hg_le_half : ∀ x : Point, gLim p x ≤ 1 / 2 := by
    intro x
    have := uLim_ge_half hp0 hp1 x
    unfold uLim at this
    linarith
  have hg_nn : ∀ x : Point, 0 ≤ gLim p x := by
    intro x
    unfold gLim
    split_ifs
    · exact le_rfl
    · exact (avoidLim_mem_Icc hp0 hp1 x).1
  let M : ℝ := ⨆ x : Point, gLim p x
  have hbdd : BddAbove (Set.range (gLim p)) := ⟨1 / 2, by rintro _ ⟨x, rfl⟩; exact hg_le_half x⟩
  have hM_nn : 0 ≤ M := le_ciSup_of_le hbdd 0 (hg_nn 0)
  have hM_half : M ≤ 1 / 2 := ciSup_le hg_le_half
  have hf_le : ∀ x : Point, avoidLim p x ≤ (1 - p) * M + p * M ^ 2 := by
    intro x
    rw [avoidLim_eq hp0 hp1 x]
    have hterm : ∀ k : Fin 3,
        (1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) +
          p * gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1) ≤
        (1 - p) * M + p * M ^ 2 := by
      intro k
      have ha0 := hg_nn (x + Pi.single k 1)
      have hb0 := hg_nn (x - Pi.single k 1)
      have haM : gLim p (x + Pi.single k 1) ≤ M := le_ciSup hbdd _
      have hbM : gLim p (x - Pi.single k 1) ≤ M := le_ciSup hbdd _
      have hab : gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1) ≤ M ^ 2 := by nlinarith
      have hpab := mul_le_mul_of_nonneg_left hab hp0.le
      have hlin : (1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) ≤ (1 - p) * M := by
        have := mul_le_mul_of_nonneg_left (add_le_add haM hbM) (show 0 ≤ (1 - p) / 2 by linarith)
        linarith
      rw [mul_assoc p]
      linarith
    calc
      (∑ k : Fin 3,
          ((1 - p) / 2 * (gLim p (x + Pi.single k 1) + gLim p (x - Pi.single k 1)) +
            p * gLim p (x + Pi.single k 1) * gLim p (x - Pi.single k 1))) / 3
        ≤ (∑ _k : Fin 3, ((1 - p) * M + p * M ^ 2)) / 3 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun k _ => hterm k)) (by norm_num)
      _ = (1 - p) * M + p * M ^ 2 := by simp [Fin.sum_univ_three]; ring
  have hM_le : M ≤ (1 - p) * M + p * M ^ 2 := by
    apply ciSup_le
    intro x
    unfold gLim
    split_ifs
    · have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
      nlinarith
    · exact hf_le x
  have hM0 : M = 0 := by
    have hpm : 0 ≤ p * M := mul_nonneg hp0.le hM_nn
    nlinarith
  have hf0 : avoidLim p 0 = 0 := by
    have h1 := hf_le 0
    rw [hM0] at h1
    have h2 := (avoidLim_mem_Icc hp0 hp1 0).1
    linarith
  have ht := tendsto_avoidLim hp0 hp1 0
  rwa [hf0] at ht

end
end OMA.S_mo_244828

theorem OMA.solution : type_of% @OMA.S_mo_244828.main := by
  intro p hp0 hp1
  exact ⟨OMA.S_mo_244828.part1 p, OMA.S_mo_244828.part2 p, OMA.S_mo_244828.part3 hp0 hp1⟩
