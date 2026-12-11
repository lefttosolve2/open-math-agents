import OMAReductions.R_mo_426102_R1

-- Step mo-426102.R1.H2: hypothesis H2 of reduction mo-426102.R1
-- Credit: @ordinarybob

open OMA.S_mo_426102

namespace OMA.P_mo_426102_R1_H2

private abbrev Step (x y : ℝ × ℝ) : Prop :=
  y = aProcess x ∨ y = bProcess x

private def inBox (p : ℝ × ℝ) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1

private def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private lemma distSq_symm (p q : ℝ × ℝ) : distSq p q = distSq q p := by
  unfold distSq
  ring

private lemma inBox_aProcess {p : ℝ × ℝ} (hp : inBox p) : inBox (aProcess p) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  have hden : 0 < 2 * (1 + p.1) := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [aProcess]
    exact div_nonneg h1 (le_of_lt hden)
  · dsimp only [aProcess]
    rw [div_le_iff₀ hden]
    linarith
  · dsimp only [aProcess]
    have hnn : 0 ≤ p.2 / (2 * (1 + p.1)) := div_nonneg (by linarith) (le_of_lt hden)
    linarith
  · dsimp only [aProcess]
    have hle : p.2 / (2 * (1 + p.1)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      linarith
    linarith

private lemma inBox_bProcess {p : ℝ × ℝ} (hp : inBox p) : inBox (bProcess p) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  dsimp only [inBox, bProcess]
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

private lemma distSq_bProcess (p q : ℝ × ℝ) : distSq (bProcess p) (bProcess q) = distSq p q := by
  unfold distSq bProcess
  ring

private lemma distSq_aProcess_le {p q : ℝ × ℝ} (hp : inBox p) (hq : inBox q) :
    distSq (aProcess p) (aProcess q) ≤ (3 / 4 : ℝ) * distSq p q := by
  rcases hp with ⟨hp1, _, _, _⟩
  rcases hq with ⟨hq1, _, hq3, hq4⟩
  have h1p : (0 : ℝ) < 1 + p.1 := by linarith
  have h1q : (0 : ℝ) < 1 + q.1 := by linarith
  have hD : (0 : ℝ) < 2 * (1 + p.1) * (1 + q.1) := by positivity
  have hdx : (aProcess p).1 - (aProcess q).1 =
      (p.1 - q.1) / (2 * (1 + p.1) * (1 + q.1)) := by
    dsimp only [aProcess]
    field_simp
    ring
  have hdy : (aProcess p).2 - (aProcess q).2 =
      ((1 + q.1) * (p.2 - q.2) - q.2 * (p.1 - q.1)) / (2 * (1 + p.1) * (1 + q.1)) := by
    dsimp only [aProcess]
    field_simp
    ring
  have hds : distSq (aProcess p) (aProcess q) =
      ((p.1 - q.1) ^ 2 + ((1 + q.1) * (p.2 - q.2) - q.2 * (p.1 - q.1)) ^ 2) /
        (2 * (1 + p.1) * (1 + q.1)) ^ 2 := by
    unfold distSq
    rw [hdx, hdy, div_pow, div_pow, ← add_div]
  rw [hds, div_le_iff₀ (sq_pos_of_pos hD)]
  set x : ℝ := p.1 - q.1
  set y : ℝ := p.2 - q.2
  have h1p_sq : (1 : ℝ) ≤ (1 + p.1) ^ 2 := by nlinarith
  have h1q_sq : (1 : ℝ) ≤ (1 + q.1) ^ 2 := by nlinarith
  have hq2_sq : q.2 ^ 2 ≤ 1 := by nlinarith
  have hcoeff_x : (0 : ℝ) ≤ 2 * (1 + q.1) ^ 2 - 1 - q.2 ^ 2 := by linarith
  have hcoeff_y : (0 : ℝ) ≤ 2 * (1 + q.1) ^ 2 - q.2 ^ 2 := by linarith
  have hstep1 : x ^ 2 + ((1 + q.1) * y - q.2 * x) ^ 2 ≤
      3 * (1 + q.1) ^ 2 * (x ^ 2 + y ^ 2) := by
    have hident : 3 * (1 + q.1) ^ 2 * (x ^ 2 + y ^ 2) -
        (x ^ 2 + ((1 + q.1) * y - q.2 * x) ^ 2) =
        ((1 + q.1) * x + q.2 * y) ^ 2 +
          (2 * (1 + q.1) ^ 2 - 1 - q.2 ^ 2) * x ^ 2 +
          (2 * (1 + q.1) ^ 2 - q.2 ^ 2) * y ^ 2 := by ring
    have hnn1 : 0 ≤ ((1 + q.1) * x + q.2 * y) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ (2 * (1 + q.1) ^ 2 - 1 - q.2 ^ 2) * x ^ 2 :=
      mul_nonneg hcoeff_x (sq_nonneg x)
    have hnn3 : 0 ≤ (2 * (1 + q.1) ^ 2 - q.2 ^ 2) * y ^ 2 :=
      mul_nonneg hcoeff_y (sq_nonneg y)
    linarith
  have hstep2 : 3 * (1 + q.1) ^ 2 * (x ^ 2 + y ^ 2) ≤
      (3 / 4 : ℝ) * (x ^ 2 + y ^ 2) * (2 * (1 + p.1) * (1 + q.1)) ^ 2 := by
    have hrhs : (3 / 4 : ℝ) * (x ^ 2 + y ^ 2) * (2 * (1 + p.1) * (1 + q.1)) ^ 2 =
        (1 + p.1) ^ 2 * (3 * (1 + q.1) ^ 2 * (x ^ 2 + y ^ 2)) := by ring
    rw [hrhs]
    have hnn : 0 ≤ 3 * (1 + q.1) ^ 2 * (x ^ 2 + y ^ 2) := by positivity
    nlinarith
  exact le_trans hstep1 hstep2

private lemma aProcess_zero_one : aProcess ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp [aProcess] <;> norm_num

private lemma bProcess_zero_one : bProcess ((0 : ℝ), (1 : ℝ)) = ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  ext <;> simp [bProcess] <;> norm_num

private lemma bProcess_aProcess_half :
    bProcess (aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ))) = aProcess ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
  ext <;> simp [aProcess, bProcess] <;> norm_num

private lemma exists_chain (m : ℕ) :
    ∃ (N : ℕ) (c : ℕ → ℝ × ℝ),
      0 < N ∧ c 0 = (0, 1) ∧ c N = (1 / 2, 1 / 2) ∧
      (∀ i ≤ N, inBox (c i) ∧ Relation.ReflTransGen Step (0, 1) (c i)) ∧
      (∀ i < N, distSq (c i) (c (i + 1)) ≤ (3 / 4 : ℝ) ^ m) := by
  induction m with
  | zero =>
    let c : ℕ → ℝ × ℝ := fun i => if i = 0 then (0, 1) else (1 / 2, 1 / 2)
    refine ⟨1, c, by omega, rfl, by simp [c], ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · subst h0
        refine ⟨?_, Relation.ReflTransGen.refl⟩
        simp only [c, ↓reduceIte, inBox]
        norm_num
      · refine ⟨?_, ?_⟩
        · simp only [c, h0, ↓reduceIte, inBox]
          norm_num
        · simp only [c, h0, ↓reduceIte]
          exact Relation.ReflTransGen.refl.tail (Or.inr bProcess_zero_one.symm)
    · intro i hi
      have h0 : i = 0 := by omega
      subst h0
      simp only [c, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, distSq, pow_zero]
      norm_num
  | succ m ih =>
    obtain ⟨N, c, hNpos, hc0, hcN, hinv, hdist⟩ := ih
    let c' : ℕ → ℝ × ℝ := fun i =>
      if i ≤ N then aProcess (c i) else bProcess (aProcess (c (2 * N - i)))
    have hseam : c' N = bProcess (aProcess (c N)) := by
      simp only [c', le_refl, ↓reduceIte, hcN]
      exact bProcess_aProcess_half.symm
    refine ⟨2 * N, c', by omega, ?_, ?_, ?_, ?_⟩
    · simp only [c', Nat.zero_le, ↓reduceIte, hc0, aProcess_zero_one]
    · have hnot : ¬ (2 * N ≤ N) := by omega
      simp only [c', hnot, ↓reduceIte, Nat.sub_self, hc0, aProcess_zero_one, bProcess_zero_one]
    · intro i hi
      dsimp only [c']
      split_ifs with hle
      · obtain ⟨hb, hr⟩ := hinv i hle
        exact ⟨inBox_aProcess hb, hr.tail (Or.inl rfl)⟩
      · obtain ⟨hb, hr⟩ := hinv (2 * N - i) (by omega)
        exact ⟨inBox_bProcess (inBox_aProcess hb), (hr.tail (Or.inl rfl)).tail (Or.inr rfl)⟩
    · intro i hi
      by_cases hilt : i < N
      · have h1 : c' i = aProcess (c i) := if_pos (by omega)
        have h2 : c' (i + 1) = aProcess (c (i + 1)) := if_pos (by omega)
        rw [h1, h2]
        have hle := distSq_aProcess_le (hinv i (by omega)).1 (hinv (i + 1) (by omega)).1
        have hd := hdist i hilt
        rw [pow_succ']
        linarith
      · let k : ℕ := 2 * N - (i + 1)
        have hklt : k < N := by omega
        have h1 : c' i = bProcess (aProcess (c (k + 1))) := by
          by_cases hieq : i = N
          · rw [hieq, hseam]
            have hk1 : k + 1 = N := by dsimp only [k]; omega
            rw [hk1]
          · have hnot : ¬ (i ≤ N) := by omega
            have heq : 2 * N - i = k + 1 := by dsimp only [k]; omega
            simp only [c', hnot, ↓reduceIte, heq]
        have h2 : c' (i + 1) = bProcess (aProcess (c k)) := by
          have hnot : ¬ (i + 1 ≤ N) := by omega
          simp only [c', hnot, ↓reduceIte, k]
        rw [h1, h2, distSq_bProcess, distSq_symm]
        have hle := distSq_aProcess_le (hinv k (by omega)).1 (hinv (k + 1) (by omega)).1
        have hd := hdist k hklt
        rw [pow_succ']
        linarith

private lemma discrete_ivt (g : ℕ → ℝ) :
    ∀ N : ℕ, 0 < g 0 → g N ≤ 0 → ∃ i < N, 0 ≤ g i ∧ g (i + 1) ≤ 0 := by
  intro N
  induction N with
  | zero =>
    intro h0 h1
    linarith
  | succ N ih =>
    intro h0 hN1
    by_cases hN : g N ≤ 0
    · obtain ⟨i, hi, ha, hb⟩ := ih h0 hN
      exact ⟨i, by omega, ha, hb⟩
    · exact ⟨N, Nat.lt_succ_self N, by linarith, hN1⟩

end OMA.P_mo_426102_R1_H2

theorem OMA.solution : OMA.R_mo_426102_R1.H2 := by
  intro r hr5 ε hε
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  let B : ℝ := 4 * (r : ℝ) ^ 2 * (1 + (r : ℝ) ^ 2)
  have hBpos : 0 < B := by dsimp only [B]; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos (sq_pos_of_pos hε) hBpos)
    (by norm_num : (3 / 4 : ℝ) < 1)
  have hBm : B * (3 / 4 : ℝ) ^ m < ε ^ 2 := by
    have := (lt_div_iff₀ hBpos).mp hm
    linarith
  obtain ⟨N, c, _, hc0, hcN, hinv, hdist⟩ := OMA.P_mo_426102_R1_H2.exists_chain m
  let g : ℕ → ℝ := fun i => (c i).2 - (r : ℝ) * (c i).1
  have hg0 : 0 < g 0 := by
    dsimp only [g]
    rw [hc0]
    norm_num
  have hgN : g N ≤ 0 := by
    dsimp only [g]
    rw [hcN]
    dsimp only
    linarith
  obtain ⟨i, hilt, hgi, hgi1⟩ := OMA.P_mo_426102_R1_H2.discrete_ivt g N hg0 hgN
  let p : ℝ × ℝ := c (i + 1)
  let q : ℝ × ℝ := c i
  obtain ⟨hpbox, hpreach⟩ := hinv (i + 1) (by omega)
  have hp1_lb : 1 / 2 ≤ (r : ℝ) * p.1 := by
    have hp2 : 1 / 2 ≤ p.2 := hpbox.2.2.1
    have hle : p.2 - (r : ℝ) * p.1 ≤ 0 := hgi1
    linarith
  have hp1_pos : 0 < p.1 := by nlinarith
  have hp1_ne : p.1 ≠ 0 := ne_of_gt hp1_pos
  refine ⟨p, hpreach, hp1_ne, ?_⟩
  have hdiff_nn : 0 ≤ (r : ℝ) * p.1 - p.2 := by
    have : p.2 - (r : ℝ) * p.1 ≤ 0 := hgi1
    linarith
  have hdiff_le : (r : ℝ) * p.1 - p.2 ≤ (q.2 - p.2) - (r : ℝ) * (q.1 - p.1) := by
    have h1 : 0 ≤ q.2 - (r : ℝ) * q.1 := hgi
    linarith
  have hsq1 : ((r : ℝ) * p.1 - p.2) ^ 2 ≤ ((q.2 - p.2) - (r : ℝ) * (q.1 - p.1)) ^ 2 := by
    nlinarith
  have hcs : ((q.2 - p.2) - (r : ℝ) * (q.1 - p.1)) ^ 2 ≤
      (1 + (r : ℝ) ^ 2) * OMA.P_mo_426102_R1_H2.distSq q p := by
    unfold OMA.P_mo_426102_R1_H2.distSq
    have hnn := sq_nonneg ((r : ℝ) * (q.2 - p.2) + (q.1 - p.1))
    nlinarith
  have hds : OMA.P_mo_426102_R1_H2.distSq q p ≤ (3 / 4 : ℝ) ^ m := hdist i hilt
  have hsq2 : ((r : ℝ) * p.1 - p.2) ^ 2 ≤ (1 + (r : ℝ) ^ 2) * (3 / 4 : ℝ) ^ m := by
    have h1r : (0 : ℝ) ≤ 1 + (r : ℝ) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hds h1r
    linarith
  have hratio_sq : (p.2 / p.1 - (r : ℝ)) ^ 2 < ε ^ 2 := by
    have heq : (p.2 / p.1 - (r : ℝ)) ^ 2 = ((r : ℝ) * p.1 - p.2) ^ 2 / p.1 ^ 2 := by
      field_simp [hp1_ne]
      ring
    rw [heq, div_lt_iff₀ (sq_pos_of_pos hp1_pos)]
    have h4rp : 1 ≤ 4 * (r : ℝ) ^ 2 * p.1 ^ 2 := by nlinarith
    have hstepA : ((r : ℝ) * p.1 - p.2) ^ 2 ≤
        4 * (r : ℝ) ^ 2 * p.1 ^ 2 * ((1 + (r : ℝ) ^ 2) * (3 / 4 : ℝ) ^ m) := by
      have hnn : 0 ≤ (1 + (r : ℝ) ^ 2) * (3 / 4 : ℝ) ^ m := by positivity
      have hmul := mul_le_mul_of_nonneg_right h4rp hnn
      linarith
    have hstepB : 4 * (r : ℝ) ^ 2 * p.1 ^ 2 * ((1 + (r : ℝ) ^ 2) * (3 / 4 : ℝ) ^ m) =
        (B * (3 / 4 : ℝ) ^ m) * p.1 ^ 2 := by
      dsimp only [B]
      ring
    have hstepC : (B * (3 / 4 : ℝ) ^ m) * p.1 ^ 2 < ε ^ 2 * p.1 ^ 2 :=
      mul_lt_mul_of_pos_right hBm (sq_pos_of_pos hp1_pos)
    linarith
  rw [← sq_abs] at hratio_sq
  nlinarith [abs_nonneg (p.2 / p.1 - (r : ℝ))]
