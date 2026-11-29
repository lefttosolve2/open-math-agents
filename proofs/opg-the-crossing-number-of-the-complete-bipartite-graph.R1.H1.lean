import OMAReductions.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1

-- Step opg-the-crossing-number-of-the-complete-bipartite-graph.R1.H1: hypothesis H1 of reduction opg-the-crossing-number-of-the-complete-bipartite-graph.R1
-- Credit: @xor2k

open scoped Classical

namespace OMA.Proof_opg_the_crossing_number_of_the_complete_bipartite_graph_R1_H1

private noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma mkPt_eq_iff {x₁ y₁ x₂ y₂ : ℝ} :
    mkPt x₁ y₁ = mkPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa [mkPt_zero] using congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => (p : Fin 2 → ℝ)) h) 0,
           by simpa [mkPt_one] using congrFun (congrArg (fun p : EuclideanSpace ℝ (Fin 2) => (p : Fin 2 → ℝ)) h) 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma continuous_mkPt {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => mkPt (f a) (g a)) := by
  have hpi : Continuous (fun a => (![f a, g a] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · simpa using hf
    · simpa using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

private noncomputable def xCoord (m : ℕ) (i : Fin m) : ℝ :=
  if i.1 < m / 2 then -((4 : ℝ) ^ i.1) else (4 : ℝ) ^ (i.1 - m / 2)

private noncomputable def yCoord (n : ℕ) (j : Fin n) : ℝ :=
  if j.1 < n / 2 then -((4 : ℝ) ^ (n - j.1)) else (4 : ℝ) ^ (n - (j.1 - n / 2))

private lemma xCoord_ne_zero (m : ℕ) (i : Fin m) : xCoord m i ≠ 0 := by
  unfold xCoord
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  · exact pow_ne_zero _ (by norm_num)

private lemma yCoord_ne_zero (n : ℕ) (j : Fin n) : yCoord n j ≠ 0 := by
  unfold yCoord
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  · exact pow_ne_zero _ (by norm_num)

private lemma pow4_inj {a b : ℕ} (h : (4 : ℝ) ^ a = (4 : ℝ) ^ b) : a = b := by
  have h' : (4 : ℕ) ^ a = (4 : ℕ) ^ b := by exact_mod_cast h
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 4) h'

private lemma xCoord_inj (m : ℕ) : Function.Injective (xCoord m) := by
  intro i₁ i₂ h
  unfold xCoord at h
  split_ifs at h with h1 h2 h3
  · exact Fin.ext (pow4_inj (neg_inj.mp h))
  · linarith [show (0 : ℝ) < 4 ^ i₁.1 by positivity, show (0 : ℝ) < 4 ^ (i₂.1 - m / 2) by positivity]
  · linarith [show (0 : ℝ) < 4 ^ (i₁.1 - m / 2) by positivity, show (0 : ℝ) < 4 ^ i₂.1 by positivity]
  · have := pow4_inj h
    exact Fin.ext (by omega)

private lemma yCoord_inj (n : ℕ) : Function.Injective (yCoord n) := by
  intro j₁ j₂ h
  unfold yCoord at h
  split_ifs at h with h1 h2 h3
  · have := pow4_inj (neg_inj.mp h)
    have hj1 := j₁.2; have hj2 := j₂.2
    exact Fin.ext (by omega)
  · linarith [show (0 : ℝ) < 4 ^ (n - j₁.1) by positivity,
              show (0 : ℝ) < 4 ^ (n - (j₂.1 - n / 2)) by positivity]
  · linarith [show (0 : ℝ) < 4 ^ (n - (j₁.1 - n / 2)) by positivity,
              show (0 : ℝ) < 4 ^ (n - j₂.1) by positivity]
  · have := pow4_inj h
    have hj1 := j₁.2; have hj2 := j₂.2
    exact Fin.ext (by omega)

private lemma xCoord_abs_eq (m : ℕ) (i : Fin m) :
    |xCoord m i| = (4 : ℝ) ^ (if i.1 < m / 2 then i.1 else i.1 - m / 2) := by
  unfold xCoord
  split_ifs <;> simp [abs_of_pos (show (0 : ℝ) < 4 ^ _ by positivity)]

private lemma yCoord_abs_eq (n : ℕ) (j : Fin n) :
    |yCoord n j| = (4 : ℝ) ^ (if j.1 < n / 2 then n - j.1 else n - (j.1 - n / 2)) := by
  unfold yCoord
  split_ifs <;> simp [abs_of_pos (show (0 : ℝ) < 4 ^ _ by positivity)]

private lemma pow4_mul_le_of_lt {a b : ℕ} (h : (4 : ℝ) ^ a < (4 : ℝ) ^ b) :
    4 * (4 : ℝ) ^ a ≤ (4 : ℝ) ^ b := by
  have hab : a < b := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hle) h
  have h1 : a + 1 ≤ b := hab
  calc 4 * (4 : ℝ) ^ a = (4 : ℝ) ^ (a + 1) := by rw [pow_succ, mul_comm]
    _ ≤ (4 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) h1

-- Core 3-line no-triple-intersection algebraic impossibility!
private lemma no_triple_pow4 {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    {k₁ k₂ k₃ d₁ d₂ d₃ : ℕ}
    (hk12 : k₁ < k₂) (hk23 : k₂ < k₃)
    (he1 : X / (4 : ℝ) ^ k₁ + Y / (4 : ℝ) ^ d₁ = 1)
    (he2 : X / (4 : ℝ) ^ k₂ + Y / (4 : ℝ) ^ d₂ = 1)
    (he3 : X / (4 : ℝ) ^ k₃ + Y / (4 : ℝ) ^ d₃ = 1) : False := by
  set a₁ : ℝ := (4 : ℝ) ^ k₁
  set a₂ : ℝ := (4 : ℝ) ^ k₂
  set a₃ : ℝ := (4 : ℝ) ^ k₃
  set b₁ : ℝ := (4 : ℝ) ^ d₁
  set b₂ : ℝ := (4 : ℝ) ^ d₂
  set b₃ : ℝ := (4 : ℝ) ^ d₃
  have ha1 : 0 < a₁ := by positivity
  have ha2 : 0 < a₂ := by positivity
  have ha3 : 0 < a₃ := by positivity
  have hb1 : 0 < b₁ := by positivity
  have hb2 : 0 < b₂ := by positivity
  have hb3 : 0 < b₃ := by positivity
  have ha12 : 4 * a₁ ≤ a₂ := pow4_mul_le_of_lt (pow_lt_pow_right₀ (by norm_num) hk12)
  have ha23 : 4 * a₂ ≤ a₃ := pow4_mul_le_of_lt (pow_lt_pow_right₀ (by norm_num) hk23)
  have hb21_lt : b₂ < b₁ := by
    have h1 : X / a₂ < X / a₁ := div_lt_div_of_pos_left hX ha1 (by linarith)
    have h2 : Y / b₁ < Y / b₂ := by linarith
    exact (div_lt_div_iff_of_pos_left hY hb1 hb2).mp h2
  have hb32_lt : b₃ < b₂ := by
    have h1 : X / a₃ < X / a₂ := div_lt_div_of_pos_left hX ha2 (by linarith)
    have h2 : Y / b₂ < Y / b₃ := by linarith
    exact (div_lt_div_iff_of_pos_left hY hb2 hb3).mp h2
  have hb21 : 4 * b₂ ≤ b₁ := pow4_mul_le_of_lt hb21_lt
  have hb32 : 4 * b₃ ≤ b₂ := pow4_mul_le_of_lt hb32_lt
  set u₁ : ℝ := 1 / a₁
  set u₂ : ℝ := 1 / a₂
  set u₃ : ℝ := 1 / a₃
  set v₁ : ℝ := 1 / b₁
  set v₂ : ℝ := 1 / b₂
  set v₃ : ℝ := 1 / b₃
  have hu_lt : u₂ - u₃ < u₁ - u₂ := by
    have h1 : 4 * u₂ ≤ u₁ := by
      dsimp [u₁, u₂]; rw [mul_one_div, div_le_div_iff₀ ha2 ha1]; linarith
    have h2 : 0 < u₃ := by positivity
    have h3 : 0 < u₂ := by positivity
    linarith
  have hv_lt : v₂ - v₁ < v₃ - v₂ := by
    have h1 : 4 * v₂ ≤ v₃ := by
      dsimp [v₂, v₃]; rw [mul_one_div, div_le_div_iff₀ hb2 hb3]; linarith
    have h2 : 0 < v₁ := by positivity
    have h3 : 0 < v₂ := by positivity
    linarith
  have hu23_pos : 0 < u₂ - u₃ := by
    dsimp [u₂, u₃]; rw [sub_pos, div_lt_div_iff₀ ha3 ha2]; linarith
  have hv21_pos : 0 < v₂ - v₁ := by
    dsimp [v₁, v₂]; rw [sub_pos, div_lt_div_iff₀ hb1 hb2]; linarith
  have hmul_lt : (u₂ - u₃) * (v₂ - v₁) < (u₁ - u₂) * (v₃ - v₂) :=
    mul_lt_mul'' hu_lt hv_lt hu23_pos.le hv21_pos.le
  have hrel1 : (u₁ - u₂) * X = (v₂ - v₁) * Y := by
    have h1 : u₁ * X + v₁ * Y = 1 := by dsimp [u₁, v₁]; linarith [show X / a₁ = 1 / a₁ * X by ring, show Y / b₁ = 1 / b₁ * Y by ring]
    have h2 : u₂ * X + v₂ * Y = 1 := by dsimp [u₂, v₂]; linarith [show X / a₂ = 1 / a₂ * X by ring, show Y / b₂ = 1 / b₂ * Y by ring]
    linarith
  have hrel2 : (u₂ - u₃) * X = (v₃ - v₂) * Y := by
    have h2 : u₂ * X + v₂ * Y = 1 := by dsimp [u₂, v₂]; linarith [show X / a₂ = 1 / a₂ * X by ring, show Y / b₂ = 1 / b₂ * Y by ring]
    have h3 : u₃ * X + v₃ * Y = 1 := by dsimp [u₃, v₃]; linarith [show X / a₃ = 1 / a₃ * X by ring, show Y / b₃ = 1 / b₃ * Y by ring]
    linarith
  have hmul_eq : (u₂ - u₃) * (v₂ - v₁) * (X * Y) = (u₁ - u₂) * (v₃ - v₂) * (X * Y) := by
    calc (u₂ - u₃) * (v₂ - v₁) * (X * Y)
        = ((u₂ - u₃) * X) * ((v₂ - v₁) * Y) := by ring
      _ = ((v₃ - v₂) * Y) * ((u₁ - u₂) * X) := by rw [hrel2, ← hrel1]
      _ = (u₁ - u₂) * (v₃ - v₂) * (X * Y) := by ring
  have hXY : 0 < X * Y := mul_pos hX hY
  have heq : (u₂ - u₃) * (v₂ - v₁) = (u₁ - u₂) * (v₃ - v₂) :=
    mul_right_cancel₀ hXY.ne' hmul_eq
  linarith

-- Characterization of when two non-adjacent Zarankiewicz edges cross
private lemma cross_iff {m n : ℕ} (e₁ e₂ : Fin m × Fin n)
    (hne1 : e₁.1 ≠ e₂.1) (hne2 : e₁.2 ≠ e₂.2) :
    (Set.range (fun t : unitInterval =>
        mkPt ((1 - (t : ℝ)) * xCoord m e₁.1) ((t : ℝ) * yCoord n e₁.2)) ∩
     Set.range (fun s : unitInterval =>
        mkPt ((1 - (s : ℝ)) * xCoord m e₂.1) ((s : ℝ) * yCoord n e₂.2))).Nonempty ↔
    ((e₁.1.1 < m / 2 ↔ e₂.1.1 < m / 2) ∧ (e₁.2.1 < n / 2 ↔ e₂.2.1 < n / 2) ∧
     ((e₁.1.1 < e₂.1.1 ∧ e₁.2.1 < e₂.2.1) ∨ (e₂.1.1 < e₁.1.1 ∧ e₂.2.1 < e₁.2.1))) := by
  set x₁ := xCoord m e₁.1
  set x₂ := xCoord m e₂.1
  set y₁ := yCoord n e₁.2
  set y₂ := yCoord n e₂.2
  have hx1 : x₁ ≠ 0 := xCoord_ne_zero m e₁.1
  have hx2 : x₂ ≠ 0 := xCoord_ne_zero m e₂.1
  have hy1 : y₁ ≠ 0 := yCoord_ne_zero n e₁.2
  have hy2 : y₂ ≠ 0 := yCoord_ne_zero n e₂.2
  have hxne : x₁ ≠ x₂ := fun h => hne1 (xCoord_inj m h)
  have hyne : y₁ ≠ y₂ := fun h => hne2 (yCoord_inj n h)
  constructor
  · rintro ⟨p, ⟨t, ht⟩, ⟨s, hs⟩⟩
    have hts := mkPt_eq_iff.mp (ht.trans hs.symm)
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ht_pos : 0 < (t : ℝ) := by
      by_contra h
      have h0 : (t : ℝ) = 0 := by linarith
      have hs0' : (s : ℝ) = 0 := by
        have := hts.2; rw [h0, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_right hy2
      have := hts.1; rw [h0, hs0'] at this; simp at this
      exact hxne this
    have ht_lt1 : (t : ℝ) < 1 := by
      by_contra h
      have h1 : (t : ℝ) = 1 := by linarith
      have hs1' : (s : ℝ) = 1 := by
        have := hts.1; rw [h1, sub_self, zero_mul] at this
        have := (mul_eq_zero.mp this.symm).resolve_right hx2
        linarith
      have := hts.2; rw [h1, hs1'] at this; simp at this
      exact hyne this
    have hs_pos : 0 < (s : ℝ) := by
      by_contra h
      have h0 : (s : ℝ) = 0 := by linarith
      have := hts.2; rw [h0, zero_mul] at this
      exact (mul_ne_zero ht_pos.ne' hy1) this
    have hs_lt1 : (s : ℝ) < 1 := by
      by_contra h
      have h1 : (s : ℝ) = 1 := by linarith
      have := hts.1; rw [h1, sub_self, zero_mul] at this
      exact (mul_ne_zero (by linarith : 1 - (t : ℝ) ≠ 0) hx1) this
    -- Same x-half:
    have hxhalf : e₁.1.1 < m / 2 ↔ e₂.1.1 < m / 2 := by
      have hsame_sign : 0 < x₁ * x₂ := by
        have h1 : (1 - (t : ℝ)) * (1 - (s : ℝ)) * (x₁ * x₂) = ((1 - (t : ℝ)) * x₁) ^ 2 := by
          calc (1 - (t : ℝ)) * (1 - (s : ℝ)) * (x₁ * x₂)
              = ((1 - (t : ℝ)) * x₁) * ((1 - (s : ℝ)) * x₂) := by ring
            _ = ((1 - (t : ℝ)) * x₁) ^ 2 := by rw [← hts.1]; ring
        have hpos1 : 0 < (1 - (t : ℝ)) * (1 - (s : ℝ)) := mul_pos (by linarith) (by linarith)
        have hpos2 : 0 < ((1 - (t : ℝ)) * x₁) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (by linarith) hx1)
        exact pos_of_mul_pos_right (h1.symm ▸ hpos2) hpos1.le
      dsimp only [x₁, x₂, xCoord] at hsame_sign
      split_ifs at hsame_sign with h1 h2 h3
      · simp [h1, h2]
      · exfalso; nlinarith [show (0 : ℝ) < 4 ^ e₁.1.1 by positivity,
                            show (0 : ℝ) < 4 ^ (e₂.1.1 - m / 2) by positivity]
      · exfalso; nlinarith [show (0 : ℝ) < 4 ^ (e₁.1.1 - m / 2) by positivity,
                            show (0 : ℝ) < 4 ^ e₂.1.1 by positivity]
      · simp [h1, h3]
    -- Same y-half:
    have hyhalf : e₁.2.1 < n / 2 ↔ e₂.2.1 < n / 2 := by
      have hsame_sign : 0 < y₁ * y₂ := by
        have h1 : (t : ℝ) * (s : ℝ) * (y₁ * y₂) = ((t : ℝ) * y₁) ^ 2 := by
          calc (t : ℝ) * (s : ℝ) * (y₁ * y₂)
              = ((t : ℝ) * y₁) * ((s : ℝ) * y₂) := by ring
            _ = ((t : ℝ) * y₁) ^ 2 := by rw [← hts.2]; ring
        have hpos1 : 0 < (t : ℝ) * (s : ℝ) := mul_pos ht_pos hs_pos
        have hpos2 : 0 < ((t : ℝ) * y₁) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht_pos.ne' hy1)
        exact pos_of_mul_pos_right (h1.symm ▸ hpos2) hpos1.le
      dsimp only [y₁, y₂, yCoord] at hsame_sign
      split_ifs at hsame_sign with h1 h2 h3
      · simp [h1, h2]
      · exfalso; nlinarith [show (0 : ℝ) < 4 ^ (n - e₁.2.1) by positivity,
                            show (0 : ℝ) < 4 ^ (n - (e₂.2.1 - n / 2)) by positivity]
      · exfalso; nlinarith [show (0 : ℝ) < 4 ^ (n - (e₁.2.1 - n / 2)) by positivity,
                            show (0 : ℝ) < 4 ^ (n - e₂.2.1) by positivity]
      · simp [h1, h3]
    refine ⟨hxhalf, hyhalf, ?_⟩
    -- Compare |x₁|, |x₂| and |y₁|, |y₂|:
    have habs_x : (1 - (t : ℝ)) * |x₁| = (1 - (s : ℝ)) * |x₂| := by
      have h := congrArg abs hts.1
      rwa [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - (t : ℝ)),
           abs_of_pos (by linarith : 0 < 1 - (s : ℝ))] at h
    have habs_y : (t : ℝ) * |y₁| = (s : ℝ) * |y₂| := by
      have h := congrArg abs hts.2
      rwa [abs_mul, abs_mul, abs_of_pos ht_pos, abs_of_pos hs_pos] at h
    have hlt_or_gt : e₁.1.1 < e₂.1.1 ∨ e₂.1.1 < e₁.1.1 :=
      lt_or_gt_of_ne (fun h => hne1 (Fin.ext h))
    rcases hlt_or_gt with hxlt | hxgt
    · left
      refine ⟨hxlt, ?_⟩
      have hax : |x₁| < |x₂| := by
        rw [xCoord_abs_eq, xCoord_abs_eq]
        split_ifs with h1 h2 h3
        · exact pow_lt_pow_right₀ (by norm_num) hxlt
        · exact (h2 (hxhalf.mp h1)).elim
        · exact (h1 (hxhalf.mpr h3)).elim
        · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      have hts_lt : (t : ℝ) < (s : ℝ) := by
        have hpos_x2 : 0 < |x₂| := abs_pos.mpr hx2
        nlinarith
      have hay : |y₂| < |y₁| := by
        have hpos_y1 : 0 < |y₁| := abs_pos.mpr hy1
        nlinarith
      rw [yCoord_abs_eq, yCoord_abs_eq] at hay
      split_ifs at hay with h1 h2 h3
      · have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hay
        have := e₁.2.2; have := e₂.2.2; omega
      · exact (h2 (hyhalf.mpr h1)).elim
      · exact (h1 (hyhalf.mp h3)).elim
      · have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hay
        have := e₁.2.2; have := e₂.2.2; omega
    · right
      refine ⟨hxgt, ?_⟩
      have hax : |x₂| < |x₁| := by
        rw [xCoord_abs_eq, xCoord_abs_eq]
        split_ifs with h1 h2 h3
        · exact pow_lt_pow_right₀ (by norm_num) hxgt
        · exact (h2 (hxhalf.mpr h1)).elim
        · exact (h1 (hxhalf.mp h3)).elim
        · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      have hts_lt : (s : ℝ) < (t : ℝ) := by
        have hpos_x1 : 0 < |x₁| := abs_pos.mpr hx1
        nlinarith
      have hay : |y₁| < |y₂| := by
        have hpos_y2 : 0 < |y₂| := abs_pos.mpr hy2
        nlinarith
      rw [yCoord_abs_eq, yCoord_abs_eq] at hay
      split_ifs at hay with h1 h2 h3
      · have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hay
        have := e₁.2.2; have := e₂.2.2; omega
      · exact (h2 (hyhalf.mp h1)).elim
      · exact (h1 (hyhalf.mpr h3)).elim
      · have hlt := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp hay
        have := e₁.2.2; have := e₂.2.2; omega
  · rintro ⟨hxhalf, hyhalf, hord⟩
    -- Construct the explicit intersection parameters t, s ∈ (0, 1)!
    have hsolve : ∀ (a₁ a₂ b₁ b₂ : ℝ), 0 < a₁ → a₁ < a₂ → 0 < b₂ → b₂ < b₁ →
        ∃ (t s : unitInterval), (1 - (t : ℝ)) * a₁ = (1 - (s : ℝ)) * a₂ ∧ (t : ℝ) * b₁ = (s : ℝ) * b₂ := by
      intro a₁ a₂ b₁ b₂ ha1 ha12 hb2 hb21
      have hD : 0 < a₂ * b₁ - a₁ * b₂ := by nlinarith
      let tR : ℝ := b₂ * (a₂ - a₁) / (a₂ * b₁ - a₁ * b₂)
      let sR : ℝ := b₁ * (a₂ - a₁) / (a₂ * b₁ - a₁ * b₂)
      have ht0 : 0 ≤ tR := div_nonneg (by nlinarith) hD.le
      have ht1 : tR ≤ 1 := (div_le_one hD).mpr (by nlinarith)
      have hs0 : 0 ≤ sR := div_nonneg (by nlinarith) hD.le
      have hs1 : sR ≤ 1 := (div_le_one hD).mpr (by nlinarith)
      refine ⟨⟨tR, ht0, ht1⟩, ⟨sR, hs0, hs1⟩, ?_, ?_⟩
      · dsimp [tR, sR]
        have hD' : a₂ * b₁ - a₁ * b₂ ≠ 0 := hD.ne'
        calc (1 - b₂ * (a₂ - a₁) / (a₂ * b₁ - a₁ * b₂)) * a₁
            = ((a₂ * b₁ - a₁ * b₂) - b₂ * (a₂ - a₁)) * a₁ / (a₂ * b₁ - a₁ * b₂) := by
              rw [one_sub_div hD', div_mul_eq_mul_div]
          _ = ((a₂ * b₁ - a₁ * b₂) - b₁ * (a₂ - a₁)) * a₂ / (a₂ * b₁ - a₁ * b₂) := by
              congr 1; ring
          _ = (1 - b₁ * (a₂ - a₁) / (a₂ * b₁ - a₁ * b₂)) * a₂ := by
              rw [one_sub_div hD', div_mul_eq_mul_div]
      · dsimp [tR, sR]; ring
    have hax_lt : e₁.1.1 < e₂.1.1 → |x₁| < |x₂| := by
      intro hlt; rw [xCoord_abs_eq, xCoord_abs_eq]
      split_ifs with h1 h2 h3
      · exact pow_lt_pow_right₀ (by norm_num) hlt
      · exact (h2 (hxhalf.mp h1)).elim
      · exact (h1 (hxhalf.mpr h3)).elim
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hay_gt : e₁.2.1 < e₂.2.1 → |y₂| < |y₁| := by
      intro hlt; rw [yCoord_abs_eq, yCoord_abs_eq]
      have := e₁.2.2; have := e₂.2.2
      split_ifs with h1 h2 h3
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      · exact (h2 (hyhalf.mpr h1)).elim
      · exact (h1 (hyhalf.mp h3)).elim
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hax_gt : e₂.1.1 < e₁.1.1 → |x₂| < |x₁| := by
      intro hlt; rw [xCoord_abs_eq, xCoord_abs_eq]
      split_ifs with h1 h2 h3
      · exact pow_lt_pow_right₀ (by norm_num) hlt
      · exact (h2 (hxhalf.mpr h1)).elim
      · exact (h1 (hxhalf.mp h3)).elim
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hay_lt : e₂.2.1 < e₁.2.1 → |y₁| < |y₂| := by
      intro hlt; rw [yCoord_abs_eq, yCoord_abs_eq]
      have := e₁.2.2; have := e₂.2.2
      split_ifs with h1 h2 h3
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
      · exact (h2 (hyhalf.mp h1)).elim
      · exact (h1 (hyhalf.mpr h3)).elim
      · exact pow_lt_pow_right₀ (by norm_num) (by omega)
    have hsign_x : ∀ (c₁ c₂ : ℝ), c₁ * |x₁| = c₂ * |x₂| → c₁ * x₁ = c₂ * x₂ := by
      intro c₁ c₂ h
      by_cases hx : e₁.1.1 < m / 2
      · have hx' := hxhalf.mp hx
        have h1 : x₁ = -|x₁| := by
          dsimp [x₁, xCoord]; rw [if_pos hx, abs_neg, abs_of_pos (by positivity)]
        have h2 : x₂ = -|x₂| := by
          dsimp [x₂, xCoord]; rw [if_pos hx', abs_neg, abs_of_pos (by positivity)]
        rw [h1, h2]; linarith
      · have hx' : ¬ e₂.1.1 < m / 2 := fun h' => hx (hxhalf.mpr h')
        have h1 : x₁ = |x₁| := by
          dsimp [x₁, xCoord]; rw [if_neg hx, abs_of_pos (by positivity)]
        have h2 : x₂ = |x₂| := by
          dsimp [x₂, xCoord]; rw [if_neg hx', abs_of_pos (by positivity)]
        rw [h1, h2]; exact h
    have hsign_y : ∀ (c₁ c₂ : ℝ), c₁ * |y₁| = c₂ * |y₂| → c₁ * y₁ = c₂ * y₂ := by
      intro c₁ c₂ h
      by_cases hy : e₁.2.1 < n / 2
      · have hy' := hyhalf.mp hy
        have h1 : y₁ = -|y₁| := by
          dsimp [y₁, yCoord]; rw [if_pos hy, abs_neg, abs_of_pos (by positivity)]
        have h2 : y₂ = -|y₂| := by
          dsimp [y₂, yCoord]; rw [if_pos hy', abs_neg, abs_of_pos (by positivity)]
        rw [h1, h2]; linarith
      · have hy' : ¬ e₂.2.1 < n / 2 := fun h' => hy (hyhalf.mpr h')
        have h1 : y₁ = |y₁| := by
          dsimp [y₁, yCoord]; rw [if_neg hy, abs_of_pos (by positivity)]
        have h2 : y₂ = |y₂| := by
          dsimp [y₂, yCoord]; rw [if_neg hy', abs_of_pos (by positivity)]
        rw [h1, h2]; exact h
    rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨t, s, he1, he2⟩ := hsolve |x₁| |x₂| |y₁| |y₂| (abs_pos.mpr hx1) (hax_lt h1)
        (abs_pos.mpr hy2) (hay_gt h2)
      refine ⟨mkPt ((1 - (t : ℝ)) * x₁) ((t : ℝ) * y₁), ⟨t, rfl⟩, ⟨s, ?_⟩⟩
      exact mkPt_eq_iff.mpr ⟨(hsign_x _ _ he1).symm, (hsign_y _ _ he2).symm⟩
    · obtain ⟨s, t, he1, he2⟩ := hsolve |x₂| |x₁| |y₂| |y₁| (abs_pos.mpr hx2) (hax_gt h1)
        (abs_pos.mpr hy1) (hay_lt h2)
      refine ⟨mkPt ((1 - (t : ℝ)) * x₁) ((t : ℝ) * y₁), ⟨t, rfl⟩, ⟨s, ?_⟩⟩
      exact mkPt_eq_iff.mpr ⟨hsign_x _ _ he1.symm |>.symm, hsign_y _ _ he2.symm |>.symm⟩

-- Counting helper: number of ordered pairs (i1, i2) in same half with i1 < i2
private lemma half_pairs_card (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m =>
      (p.1.1 < m / 2 ↔ p.2.1 < m / 2) ∧ p.1.1 < p.2.1).card =
    (m / 2) * ((m - 1) / 2) := by
  have h1 : ∀ m a : ℕ, a ≤ m → (Finset.univ.filter fun p : Fin m × Fin m =>
      (p.1.1 < a ↔ p.2.1 < a) ∧ p.1.1 < p.2.1).card =
      a.choose 2 + (m - a).choose 2 := by
    intro m a ham
    let S := Finset.univ.filter fun p : Fin m × Fin m =>
      (p.1.1 < a ↔ p.2.1 < a) ∧ p.1.1 < p.2.1
    let S₁ := S.filter fun p => p.1.1 < a
    let S₂ := S.filter fun p => ¬ p.1.1 < a
    have hsplit : S.card = S₁.card + S₂.card := by
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : S₁ ∪ S₂ = S := Finset.filter_union_filter_not_eq _ S
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hcard_lt : ∀ k : ℕ,
        (Finset.univ.filter fun p : Fin k × Fin k => p.1.1 < p.2.1).card = k.choose 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let A := Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1.1 < p.2.1
        let A₁ := A.filter fun p => p.2.1 < k
        let A₂ := A.filter fun p => ¬ p.2.1 < k
        have hdisj : Disjoint A₁ A₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : A₁ ∪ A₂ = A := Finset.filter_union_filter_not_eq _ A
        have hA₁ : A₁.card = k.choose 2 := by
          rw [← ih]
          refine Finset.card_bij (fun p hp =>
            (⟨p.1.1, by simp [A₁, A] at hp; omega⟩, ⟨p.2.1, by simp [A₁] at hp; exact hp.2⟩))
            ?_ ?_ ?_
          · intro p hp; simp [A₁, A] at hp ⊢; exact hp.1
          · intro p _ q _ h; simp only [Prod.mk.injEq, Fin.ext_iff] at h
            exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
          · intro q hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, by simp⟩
            simp [A₁, A, hq, q.2.2]
        have hA₂ : A₂.card = k := by
          trans (Finset.univ : Finset (Fin k)).card
          · refine Finset.card_bij (fun p hp =>
              (⟨p.1.1, by simp [A₂, A] at hp; have := p.2.2; omega⟩ : Fin k))
              (fun _ _ => Finset.mem_univ _) ?_ ?_
            · intro p hp q hq h
              simp only [Fin.ext_iff] at h
              simp [A₂, A] at hp hq
              have hp2 := p.2.2; have hq2 := q.2.2
              exact Prod.ext (Fin.ext h) (Fin.ext (by omega))
            · intro i _
              refine ⟨(⟨i.1, by omega⟩, ⟨k, by omega⟩), ?_, by simp⟩
              simp [A₂, A, i.2]
          · simp
        change A.card = _
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hA₁, hA₂, Nat.choose_succ_succ,
            Nat.choose_one_right, add_comm]
    have hS₁ : S₁.card = a.choose 2 := by
      rw [← hcard_lt a]
      refine Finset.card_bij (fun p hp =>
        (⟨p.1.1, by simp [S₁] at hp; exact hp.2⟩,
         ⟨p.2.1, by simp [S₁, S] at hp; exact hp.1.1.mp hp.2⟩))
        ?_ ?_ ?_
      · intro p hp; simp [S₁, S] at hp ⊢; exact hp.1.2
      · intro p _ q _ h; simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨q.1.1, by omega⟩, ⟨q.2.1, by omega⟩), ?_, by simp⟩
        simp [S₁, S, hq, q.1.2, q.2.2]
    have hS₂ : S₂.card = (m - a).choose 2 := by
      rw [← hcard_lt (m - a)]
      have hS₂_bnd : ∀ p ∈ S₂, p.1.1 - a < m - a ∧ p.2.1 - a < m - a := by
        intro p hp; simp [S₂, S] at hp
        have hp2 : a ≤ p.2.1 := by
          by_contra hlt; push Not at hlt; have := hp.1.1.mpr hlt; omega
        have := p.1.2; have := p.2.2; omega
      refine Finset.card_bij (fun p hp =>
        (⟨p.1.1 - a, (hS₂_bnd p hp).1⟩, ⟨p.2.1 - a, (hS₂_bnd p hp).2⟩))
        ?_ ?_ ?_
      · intro p hp; simp [S₂, S] at hp ⊢; omega
      · intro p hp q hq h
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        simp [S₂, S] at hp hq
        have hp2 : a ≤ p.2.1 := by
          by_contra hlt; push Not at hlt; have := hp.1.1.mpr hlt; omega
        have hq2 : a ≤ q.2.1 := by
          by_contra hlt; push Not at hlt; have := hq.1.1.mpr hlt; omega
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨a + q.1.1, by omega⟩, ⟨a + q.2.1, by omega⟩), ?_, ?_⟩
        · simp [S₂, S]; omega
        · simp
    rw [hsplit, hS₁, hS₂]
  rw [h1 m (m / 2) (Nat.div_le_self m 2)]
  have hch : ∀ k : ℕ, k.choose 2 = k * (k - 1) / 2 := fun k => Nat.choose_two_right k
  rw [hch, hch]
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    have h2' : k + k - (k + k) / 2 = k := by omega
    have h1' : (k + k) / 2 = k := by omega
    have h3' : (k + k - 1) / 2 = k - 1 := by omega
    rw [h2', h1', h3']
    have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
    obtain ⟨t, ht⟩ := hev
    omega
  · subst hk
    have h2' : 2 * k + 1 - (2 * k + 1) / 2 = k + 1 := by omega
    have h1' : (2 * k + 1) / 2 = k := by omega
    have h3' : (2 * k + 1 - 1) / 2 = k := by omega
    rw [h2', h1', h3', Nat.add_sub_cancel]
    have h1e : Even (k * (k - 1)) := Nat.even_mul_pred_self k
    have h2e : Even ((k + 1) * k) := by
      simpa [Nat.mul_comm] using Nat.even_mul_pred_self (k + 1)
    obtain ⟨t₁, ht₁⟩ := h1e
    obtain ⟨t₂, ht₂⟩ := h2e
    have hsum : k * (k - 1) + (k + 1) * k = 2 * (k * k) := by
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    omega

end OMA.Proof_opg_the_crossing_number_of_the_complete_bipartite_graph_R1_H1

theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_complete_bipartite_graph_R1.H1 := by
  intro m n _
  open OMA.Proof_opg_the_crossing_number_of_the_complete_bipartite_graph_R1_H1 in
  let pos : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin 2) :=
    Sum.elim (fun i => mkPt (xCoord m i) 0) (fun j => mkPt 0 (yCoord n j))
  let arc : Fin m × Fin n → unitInterval → EuclideanSpace ℝ (Fin 2) :=
    fun e t => mkPt ((1 - (t : ℝ)) * xCoord m e.1) ((t : ℝ) * yCoord n e.2)
  have hpos_inj : Function.Injective pos := by
    intro v₁ v₂ h
    cases v₁ with
    | inl i₁ =>
      cases v₂ with
      | inl i₂ => exact congrArg Sum.inl (xCoord_inj m (mkPt_eq_iff.mp h).1)
      | inr j₂ => exact (xCoord_ne_zero m i₁ (mkPt_eq_iff.mp h).1).elim
    | inr j₁ =>
      cases v₂ with
      | inl i₂ => exact (yCoord_ne_zero n j₁ (mkPt_eq_iff.mp h).2).elim
      | inr j₂ => exact congrArg Sum.inr (yCoord_inj n (mkPt_eq_iff.mp h).2)
  have harc_cont : ∀ e, Continuous (arc e) := fun e =>
    continuous_mkPt ((continuous_const.sub continuous_subtype_val).mul continuous_const)
      (continuous_subtype_val.mul continuous_const)
  have harc_inj : ∀ e, Function.Injective (arc e) := by
    intro e t₁ t₂ h
    have h1 := (mkPt_eq_iff.mp h).1
    have h2 := mul_right_cancel₀ (xCoord_ne_zero m e.1) h1
    exact Subtype.ext (by linarith)
  have harc_zero : ∀ e, arc e 0 = pos (Sum.inl e.1) := fun e => by
    simp [arc, pos]
  have harc_one : ∀ e, arc e 1 = pos (Sum.inr e.2) := fun e => by
    simp [arc, pos]
  have hno_vertex : ∀ e v, v ≠ Sum.inl e.1 → v ≠ Sum.inr e.2 → pos v ∉ Set.range (arc e) := by
    rintro e v hv1 hv2 ⟨t, ht⟩
    cases v with
    | inl i =>
      have h := mkPt_eq_iff.mp ht
      have ht0 : (t : ℝ) = 0 := (mul_eq_zero.mp h.2).resolve_right (yCoord_ne_zero n e.2)
      rw [ht0, sub_zero, one_mul] at h
      exact hv1 (congrArg Sum.inl (xCoord_inj m h.1.symm))
    | inr j =>
      have h := mkPt_eq_iff.mp ht
      have ht1 : (t : ℝ) = 1 := by
        have := (mul_eq_zero.mp h.1).resolve_right (xCoord_ne_zero m e.1); linarith
      rw [ht1, one_mul] at h
      exact hv2 (congrArg Sum.inr (yCoord_inj n h.2.symm))
  have hadj1 : ∀ e e', e ≠ e' → e.1 = e'.1 →
      Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inl e.1)} := by
    intro e e' hne h1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
      have h := mkPt_eq_iff.mp hs
      rw [← h1] at h
      have hts : (s : ℝ) = (t : ℝ) := by
        have := mul_right_cancel₀ (xCoord_ne_zero m e.1) h.1; linarith
      rw [hts] at h
      have hjne : yCoord n e'.2 ≠ yCoord n e.2 := by
        intro heq; apply hne; exact Prod.ext h1 (yCoord_inj n heq).symm
      have ht0 : (t : ℝ) = 0 := by
        by_contra ht0
        exact hjne (mul_left_cancel₀ ht0 h.2)
      simp [arc, pos, ht0]
    · rintro rfl
      exact ⟨⟨0, harc_zero e⟩, ⟨0, by rw [harc_zero e', ← h1]⟩⟩
  have hadj2 : ∀ e e', e ≠ e' → e.2 = e'.2 →
      Set.range (arc e) ∩ Set.range (arc e') = {pos (Sum.inr e.2)} := by
    intro e e' hne h2
    ext p
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, ⟨s, hs⟩⟩
      have h := mkPt_eq_iff.mp hs
      rw [← h2] at h
      have hts : (s : ℝ) = (t : ℝ) := mul_right_cancel₀ (yCoord_ne_zero n e.2) h.2
      rw [hts] at h
      have hine : xCoord m e'.1 ≠ xCoord m e.1 := by
        intro heq; apply hne; exact Prod.ext (xCoord_inj m heq).symm h2
      have ht1 : (t : ℝ) = 1 := by
        by_contra ht1
        exact hine (mul_left_cancel₀ (fun h0 => ht1 (by linarith)) h.1)
      simp [arc, pos, ht1]
    · rintro rfl
      exact ⟨⟨1, harc_one e⟩, ⟨1, by rw [harc_one e', ← h2]⟩⟩
  have hnonadj : ∀ e e', ¬ (e.1 = e'.1 ∨ e.2 = e'.2) →
      (Set.range (arc e) ∩ Set.range (arc e')).Subsingleton := by
    intro e e' hdisj p hp q hq
    push Not at hdisj
    obtain ⟨⟨t₁, ht₁⟩, ⟨s₁, hs₁⟩⟩ := hp
    obtain ⟨⟨t₂, ht₂⟩, ⟨s₂, hs₂⟩⟩ := hq
    have h1 := mkPt_eq_iff.mp (ht₁.trans hs₁.symm)
    have h2 := mkPt_eq_iff.mp (ht₂.trans hs₂.symm)
    have hx1 := xCoord_ne_zero m e.1
    have hx2 := xCoord_ne_zero m e'.1
    have hy1 := yCoord_ne_zero n e.2
    have hy2 := yCoord_ne_zero n e'.2
    have hline : ∀ (r : EuclideanSpace ℝ (Fin 2)) (f : Fin m × Fin n) (u : unitInterval),
        arc f u = r → r 0 / xCoord m f.1 + r 1 / yCoord n f.2 = 1 := by
      intro r f u hu
      rw [← hu]
      simp only [arc, mkPt_zero, mkPt_one]
      have hx := xCoord_ne_zero m f.1
      have hy := yCoord_ne_zero n f.2
      field_simp
      ring
    have hp1 := hline p e t₁ ht₁
    have hp2 := hline p e' s₁ hs₁
    have hq1 := hline q e t₂ ht₂
    have hq2 := hline q e' s₂ hs₂
    have hdet : xCoord m e'.1 * yCoord n e.2 - xCoord m e.1 * yCoord n e'.2 ≠ 0 := by
      intro hd
      have hts_eq : (1 - (t₁ : ℝ)) * (s₁ : ℝ) = (1 - (s₁ : ℝ)) * (t₁ : ℝ) := by
        have hprod : ((1 - (t₁ : ℝ)) * xCoord m e.1) * ((s₁ : ℝ) * yCoord n e'.2) =
            ((1 - (s₁ : ℝ)) * xCoord m e'.1) * ((t₁ : ℝ) * yCoord n e.2) := by
          rw [h1.1, h1.2]
        have heq : xCoord m e.1 * yCoord n e'.2 = xCoord m e'.1 * yCoord n e.2 := by linarith
        have hnz : xCoord m e'.1 * yCoord n e.2 ≠ 0 := mul_ne_zero hx2 hy1
        have hlin : ((1 - (t₁ : ℝ)) * (s₁ : ℝ) - (1 - (s₁ : ℝ)) * (t₁ : ℝ)) *
            (xCoord m e'.1 * yCoord n e.2) = 0 := by
          calc _ = ((1 - (t₁ : ℝ)) * (s₁ : ℝ)) * (xCoord m e.1 * yCoord n e'.2) -
                   ((1 - (s₁ : ℝ)) * (t₁ : ℝ)) * (xCoord m e'.1 * yCoord n e.2) := by rw [heq]; ring
            _ = 0 := by linarith
        have := (mul_eq_zero.mp hlin).resolve_right hnz
        linarith
      have hts : (t₁ : ℝ) = (s₁ : ℝ) := by linarith
      by_cases ht0 : (t₁ : ℝ) = 0
      · rw [ht0, ← hts, ht0] at h1
        have : xCoord m e.1 = xCoord m e'.1 := by linarith [h1.1]
        exact hdisj.1 (xCoord_inj m this)
      · rw [← hts] at h1
        exact hdisj.2 (yCoord_inj n (mul_left_cancel₀ ht0 h1.2))
    have hdx : (p 0 - q 0) / xCoord m e.1 + (p 1 - q 1) / yCoord n e.2 = 0 := by
      have : (p 0 - q 0) / xCoord m e.1 + (p 1 - q 1) / yCoord n e.2 =
          (p 0 / xCoord m e.1 + p 1 / yCoord n e.2) - (q 0 / xCoord m e.1 + q 1 / yCoord n e.2) := by ring
      rw [this, hp1, hq1, sub_self]
    have hdy : (p 0 - q 0) / xCoord m e'.1 + (p 1 - q 1) / yCoord n e'.2 = 0 := by
      have : (p 0 - q 0) / xCoord m e'.1 + (p 1 - q 1) / yCoord n e'.2 =
          (p 0 / xCoord m e'.1 + p 1 / yCoord n e'.2) - (q 0 / xCoord m e'.1 + q 1 / yCoord n e'.2) := by ring
      rw [this, hp2, hq2, sub_self]
    have hlin1 : (p 0 - q 0) * yCoord n e.2 + (p 1 - q 1) * xCoord m e.1 = 0 := by
      have := mul_eq_zero_of_left hdx (xCoord m e.1 * yCoord n e.2)
      field_simp at this
      linarith
    have hlin2 : (p 0 - q 0) * yCoord n e'.2 + (p 1 - q 1) * xCoord m e'.1 = 0 := by
      have := mul_eq_zero_of_left hdy (xCoord m e'.1 * yCoord n e'.2)
      field_simp at this
      linarith
    have hpq0 : p 0 = q 0 := by
      have : (p 0 - q 0) * (xCoord m e'.1 * yCoord n e.2 - xCoord m e.1 * yCoord n e'.2) = 0 := by
        linear_combination xCoord m e'.1 * hlin1 - xCoord m e.1 * hlin2
      have := (mul_eq_zero.mp this).resolve_right hdet
      linarith
    have hpq1 : p 1 = q 1 := by
      rw [hpq0, sub_self, zero_mul, zero_add] at hlin1
      have := (mul_eq_zero.mp hlin1).resolve_right hx1
      linarith
    ext i
    fin_cases i
    · exact hpq0
    · exact hpq1
  have hno_triple : ∀ p, p ∉ Set.range pos → ∀ e₁ e₂ e₃,
      p ∈ Set.range (arc e₁) → p ∈ Set.range (arc e₂) → p ∈ Set.range (arc e₃) →
      e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
    intro p hp e₁ e₂ e₃ h1 h2 h3
    by_contra hne
    push Not at hne
    obtain ⟨hne12, hne13, hne23⟩ := hne
    -- None of the pairs can share a vertex since p ∉ range pos
    have hno_share : ∀ f g, f ≠ g → p ∈ Set.range (arc f) → p ∈ Set.range (arc g) →
        f.1 ≠ g.1 ∧ f.2 ≠ g.2 := by
      intro f g hfg hf hg
      constructor
      · intro heq
        have hmem : p ∈ Set.range (arc f) ∩ Set.range (arc g) := ⟨hf, hg⟩
        rw [hadj1 f g hfg heq, Set.mem_singleton_iff] at hmem
        exact hp ⟨Sum.inl f.1, hmem.symm⟩
      · intro heq
        have hmem : p ∈ Set.range (arc f) ∩ Set.range (arc g) := ⟨hf, hg⟩
        rw [hadj2 f g hfg heq, Set.mem_singleton_iff] at hmem
        exact hp ⟨Sum.inr f.2, hmem.symm⟩
    obtain ⟨h12_1, h12_2⟩ := hno_share e₁ e₂ hne12 h1 h2
    obtain ⟨h13_1, h13_2⟩ := hno_share e₁ e₃ hne13 h1 h3
    obtain ⟨h23_1, h23_2⟩ := hno_share e₂ e₃ hne23 h2 h3
    -- For each r, |p 0| / |x_r| + |p 1| / |y_r| = 1 and |p 0| > 0, |p 1| > 0
    have habs_eq : ∀ f, p ∈ Set.range (arc f) →
        0 < |p 0| ∧ 0 < |p 1| ∧ |p 0| / |xCoord m f.1| + |p 1| / |yCoord n f.2| = 1 := by
      rintro f ⟨t, rfl⟩
      have ht0 : 0 < (t : ℝ) := by
        by_contra h
        have h0 : (t : ℝ) = 0 := by linarith [t.2.1]
        have : arc f t = pos (Sum.inl f.1) := by simp [arc, pos, h0]
        exact hp ⟨Sum.inl f.1, this.symm⟩
      have ht1 : (t : ℝ) < 1 := by
        by_contra h
        have h1' : (t : ℝ) = 1 := by linarith [t.2.2]
        have : arc f t = pos (Sum.inr f.2) := by simp [arc, pos, h1']
        exact hp ⟨Sum.inr f.2, this.symm⟩
      have hx := abs_pos.mpr (xCoord_ne_zero m f.1)
      have hy := abs_pos.mpr (yCoord_ne_zero n f.2)
      simp only [arc, mkPt_zero, mkPt_one, abs_mul, abs_of_pos (by linarith : 0 < 1 - (t : ℝ)),
        abs_of_pos ht0]
      refine ⟨mul_pos (by linarith) hx, mul_pos ht0 hy, ?_⟩
      field_simp [hx.ne', hy.ne']
      ring
    obtain ⟨hX, hY, heq1⟩ := habs_eq e₁ h1
    obtain ⟨_, _, heq2⟩ := habs_eq e₂ h2
    obtain ⟨_, _, heq3⟩ := habs_eq e₃ h3
    -- All three lie in the same x-half, so their exponents k_r are pairwise distinct!
    have hxh12 := ((cross_iff e₁ e₂ h12_1 h12_2).mp ⟨p, h1, h2⟩).1
    have hxh13 := ((cross_iff e₁ e₃ h13_1 h13_2).mp ⟨p, h1, h3⟩).1
    let kx : Fin m → ℕ := fun i => if i.1 < m / 2 then i.1 else i.1 - m / 2
    let ky : Fin n → ℕ := fun j => if j.1 < n / 2 then n - j.1 else n - (j.1 - n / 2)
    have hkx_ne : ∀ i j : Fin m, i ≠ j → (i.1 < m / 2 ↔ j.1 < m / 2) → kx i ≠ kx j := by
      intro i j hij hhalf heq
      dsimp only [kx] at heq
      split_ifs at heq with ha hb hc
      · exact hij (Fin.ext heq)
      · exact hb (hhalf.mp ha)
      · exact ha (hhalf.mpr hc)
      · exact hij (Fin.ext (by omega))
    have hk12 : kx e₁.1 ≠ kx e₂.1 := hkx_ne e₁.1 e₂.1 h12_1 hxh12
    have hk13 : kx e₁.1 ≠ kx e₃.1 := hkx_ne e₁.1 e₃.1 h13_1 hxh13
    have hk23 : kx e₂.1 ≠ kx e₃.1 := hkx_ne e₂.1 e₃.1 h23_1 (hxh12.symm.trans hxh13)
    rw [xCoord_abs_eq, yCoord_abs_eq] at heq1 heq2 heq3
    -- Sort the 3 distinct naturals kx e₁.1, kx e₂.1, kx e₃.1 and apply no_triple_pow4!
    rcases lt_or_gt_of_ne hk12 with h12 | h21
    · rcases lt_or_gt_of_ne hk23 with h23 | h32
      · exact no_triple_pow4 hX hY h12 h23 heq1 heq2 heq3
      · rcases lt_or_gt_of_ne hk13 with h13 | h31
        · exact no_triple_pow4 hX hY h13 h32 heq1 heq3 heq2
        · exact no_triple_pow4 hX hY h31 h12 heq3 heq1 heq2
    · rcases lt_or_gt_of_ne hk13 with h13 | h31
      · exact no_triple_pow4 hX hY h21 h13 heq2 heq1 heq3
      · rcases lt_or_gt_of_ne hk23 with h23 | h32
        · exact no_triple_pow4 hX hY h23 h31 heq2 heq3 heq1
        · exact no_triple_pow4 hX hY h32 h21 heq3 heq2 heq1
  refine ⟨pos, arc, hpos_inj, harc_cont, harc_inj, harc_zero, harc_one, hno_vertex,
    hadj1, hadj2, hnonadj, hno_triple, ?_⟩
  -- Finally, exact crossing count!
  let Q := Finset.univ.filter fun q : (Fin m × Fin n) × (Fin m × Fin n) =>
    ¬ (q.1.1 = q.2.1 ∨ q.1.2 = q.2.2) ∧ (Set.range (arc q.1) ∩ Set.range (arc q.2)).Nonempty
  let PX := Finset.univ.filter fun p : Fin m × Fin m =>
    (p.1.1 < m / 2 ↔ p.2.1 < m / 2) ∧ p.1.1 < p.2.1
  let PY := Finset.univ.filter fun p : Fin n × Fin n =>
    (p.1.1 < n / 2 ↔ p.2.1 < n / 2) ∧ p.1.1 < p.2.1
  have hQ_eq : Q.card = 2 * (PX.card * PY.card) := by
    let Q₁ := Q.filter fun q => q.1.1.1 < q.2.1.1
    let Q₂ := Q.filter fun q => ¬ q.1.1.1 < q.2.1.1
    have hdisj : Disjoint Q₁ Q₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : Q₁ ∪ Q₂ = Q := Finset.filter_union_filter_not_eq _ Q
    have hQ₁ : Q₁.card = PX.card * PY.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqQ, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hdisj', hne⟩ := Finset.mem_filter.mp hqQ
        push Not at hdisj'
        have hc := (cross_iff q.1 q.2 hdisj'.1 hdisj'.2).mp hne
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hlt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2.1, ?_⟩⟩
        rcases hc.2.2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · omega
      · intro q₁ _ q₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)
      · intro r hr
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hr
        obtain ⟨_, hxh, hxlt⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hyh, hylt⟩ := Finset.mem_filter.mp hy
        refine ⟨((r.1.1, r.2.1), (r.1.2, r.2.2)), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hxlt⟩
        · rintro (h | h)
          · have h' := congrArg Fin.val h; dsimp at h'; omega
          · have h' := congrArg Fin.val h; dsimp at h'; omega
        · exact (cross_iff (r.1.1, r.2.1) (r.1.2, r.2.2)
            (fun h => by have h' := congrArg Fin.val h; dsimp at h'; omega)
            (fun h => by have h' := congrArg Fin.val h; dsimp at h'; omega)).mpr ⟨hxh, hyh, Or.inl ⟨hxlt, hylt⟩⟩
    have hQ₂ : Q₂.card = Q₁.card := by
      refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
      · intro q hq
        obtain ⟨hqQ, hge⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hdisj', hne⟩ := Finset.mem_filter.mp hqQ
        push Not at hdisj'
        have hlt : q.2.1.1 < q.1.1.1 := by
          have : q.1.1.1 ≠ q.2.1.1 := fun h => hdisj'.1 (Fin.ext h)
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hlt⟩
        · rintro (h | h)
          · exact hdisj'.1 h.symm
          · exact hdisj'.2 h.symm
        · rwa [Set.inter_comm]
      · intro q₁ _ q₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2 h.1
      · intro q hq
        obtain ⟨hqQ, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨_, hdisj', hne⟩ := Finset.mem_filter.mp hqQ
        push Not at hdisj'
        refine ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          by dsimp; omega⟩, rfl⟩
        · rintro (h | h)
          · exact hdisj'.1 h.symm
          · exact hdisj'.2 h.symm
        · rwa [Set.inter_comm]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hQ₂, hQ₁, two_mul]
  change Q.card / 2 = _
  rw [hQ_eq, Nat.mul_div_cancel_left _ (by decide : 0 < 2), half_pairs_card m, half_pairs_card n]
  ring
