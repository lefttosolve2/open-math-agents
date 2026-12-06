import OMAStatements.S_mo_498751
import Mathlib

namespace OMA.P498751

def cc (b : ℕ) : ℕ := min (827 * b % 991) (991 - 827 * b % 991)

def G (b : ℕ) : ℕ := if b = 2 then 663 else if b = 3 then 499 else cc b

def Lres : List ℕ := [0, 139, 284, 423, 568, 707, 852]

def ok (b : ℕ) : Bool :=
  decide (G b * (b - 6) < G (b - 6) * b ∧ G b * (b + 6) < G (b + 6) * b) ==
    decide (b % 991 ∈ Lres)

def okRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => ok (a + n) && okRange a n

theorem okRange_spec (a n : ℕ) (h : okRange a n = true) : ∀ b, a ≤ b → b < a + n → ok b = true := by
  induction n with
  | zero => intro b h1 h2; omega
  | succ n ih =>
    intro b h1 h2
    simp only [okRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge b (a + n) with h3 | h3
    · exact ih h.2 b h1 h3
    · have : b = a + n := by omega
      subst this; exact h.1

theorem c1 : okRange 8 500 = true := by decide +kernel
theorem c2 : okRange 508 500 = true := by decide +kernel
theorem c3 : okRange 1008 500 = true := by decide +kernel
theorem c4 : okRange 1508 500 = true := by decide +kernel
theorem c5 : okRange 2008 500 = true := by decide +kernel
theorem c6 : okRange 2508 500 = true := by decide +kernel

def RP (r : ℕ) : Bool :=
  decide ((cc r < cc (r + 985) ∨ (cc r = cc (r + 985) ∧ 0 < cc r)) ∧ cc r < cc (r + 6)) ==
    decide (r ∈ Lres)

def rpRange : ℕ → Bool
  | 0 => true
  | n + 1 => RP n && rpRange n

theorem rpRange_spec (n : ℕ) (h : rpRange n = true) : ∀ r, r < n → RP r = true := by
  induction n with
  | zero => intro r h1; omega
  | succ n ih =>
    intro r h1
    simp only [rpRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge r n with h3 | h3
    · exact ih h.2 r h3
    · have : r = n := by omega
      subst this; exact h.1

theorem rp_all : rpRange 991 = true := by decide +kernel

theorem gap_eq (b : ℕ) (hb : 2 ≤ b) : OMA.S_mo_498751.gap b = G b := by
  rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with rfl | rfl | h4
  · decide
  · decide
  · have hG : G b = cc b := by
      simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hG]
    unfold OMA.S_mo_498751.gap
    rw [dif_pos (by omega)]
    apply le_antisymm
    · by_cases hr : 827 * b % 991 < 496
      · refine (Finset.inf'_le _ (show 827 * b / 991 ∈ Finset.Ico 1 b from
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans ?_
        simp only [cc, Nat.min_def]; split_ifs <;> omega
      · refine (Finset.inf'_le _ (show 827 * b / 991 + 1 ∈ Finset.Ico 1 b from
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans ?_
        simp only [cc, Nat.min_def]; split_ifs <;> omega
    · refine Finset.le_inf' _ _ fun a ha => ?_
      have := Finset.mem_Ico.mp ha
      simp only [cc, Nat.min_def]
      rcases Nat.lt_or_ge (827 * b / 991) a with h | h <;> split_ifs <;> omega

theorem err_lt (x y : ℕ) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    OMA.S_mo_498751.err x < OMA.S_mo_498751.err y ↔ G x * y < G y * x := by
  unfold OMA.S_mo_498751.err
  rw [gap_eq x hx, gap_eq y hy]
  have hx' : (0 : ℝ) < 991 * (x : ℝ) := by positivity
  have hy' : (0 : ℝ) < 991 * (y : ℝ) := by positivity
  rw [div_lt_div_iff₀ hx' hy']
  constructor
  · intro h
    have : ((G x * y : ℕ) : ℝ) < ((G y * x : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  · intro h
    have : ((G x * y : ℕ) : ℝ) < ((G y * x : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this; nlinarith

theorem big (x y z b : ℕ) (hx : x ≤ 495) (hb : 2976 ≤ b) :
    (x * (b - 6) < y * b ∧ x * (b + 6) < z * b) ↔ ((x < y ∨ (x = y ∧ 0 < x)) ∧ x < z) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 6 := ⟨b - 6, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hc
      push Not at hc
      rcases Nat.lt_or_ge y x with hyx | hyx
      · nlinarith
      · have hxy : x = y := le_antisymm hyx hc.1
        have := hc.2 hxy
        subst hxy
        have : x = 0 := by omega
        subst this; simp at h1
    · by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by nlinarith⟩
    rcases h1 with h1 | ⟨rfl, h1⟩
    · nlinarith
    · nlinarith

theorem cc_mod (b : ℕ) : cc b = cc (b % 991) := by
  simp only [cc]
  have : 827 * b % 991 = 827 * (b % 991) % 991 := by omega
  rw [this]

theorem cc_sub (b : ℕ) (hb : 6 ≤ b) : cc (b - 6) = cc (b % 991 + 985) := by
  simp only [cc]
  have : 827 * (b - 6) % 991 = 827 * (b % 991 + 985) % 991 := by omega
  rw [this]

theorem cc_add (b : ℕ) : cc (b + 6) = cc (b % 991 + 6) := by
  simp only [cc]
  have : 827 * (b + 6) % 991 = 827 * (b % 991 + 6) % 991 := by omega
  rw [this]

theorem cc_le (b : ℕ) : cc b ≤ 495 := by
  simp only [cc, Nat.min_def]; split_ifs <;> omega

theorem part3 (b : ℕ) (hb : 8 ≤ b) :
    OMA.S_mo_498751.localMinimum b ↔ b % 991 ∈ Lres := by
  unfold OMA.S_mo_498751.localMinimum
  rw [err_lt b (b - 6) (by omega) (by omega), err_lt b (b + 6) (by omega) (by omega)]
  rcases Nat.lt_or_ge b 2976 with hs | hl
  · have hok : ok b = true := by
      rcases Nat.lt_or_ge b 508 with h1 | h1
      · exact okRange_spec 8 500 c1 b hb (by omega)
      rcases Nat.lt_or_ge b 1008 with h2 | h2
      · exact okRange_spec 508 500 c2 b h1 (by omega)
      rcases Nat.lt_or_ge b 1508 with h3 | h3
      · exact okRange_spec 1008 500 c3 b h2 (by omega)
      rcases Nat.lt_or_ge b 2008 with h4 | h4
      · exact okRange_spec 1508 500 c4 b h3 (by omega)
      rcases Nat.lt_or_ge b 2508 with h5 | h5
      · exact okRange_spec 2008 500 c5 b h4 (by omega)
      · exact okRange_spec 2508 500 c6 b h5 (by omega)
    simp only [ok, beq_iff_eq, decide_eq_decide] at hok
    exact hok
  · have hGb : G b = cc b := by simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    have hGs : G (b - 6) = cc (b - 6) := by simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    have hGa : G (b + 6) = cc (b + 6) := by simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hGb, hGs, hGa, big _ _ _ _ (cc_le b) hl, cc_mod b, cc_sub b (by omega), cc_add b]
    have := rpRange_spec 991 rp_all (b % 991) (Nat.mod_lt _ (by norm_num))
    simp only [RP, beq_iff_eq, decide_eq_decide] at this
    exact this

theorem norm_shift (y : ℝ) (m : ℤ) (hy : |y| ≤ 1 / 2) :
    ‖((y + m : ℝ) : UnitAddCircle)‖ = |y| := by
  have hz : ((m : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨m, by simp⟩
  rw [AddCircle.coe_add, hz, add_zero]
  exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hy)

theorem norm_eq (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle)‖ =
      (cc b : ℝ) / 991 := by
  have hb6 : (b : ℝ) = 6 * ((b / 6 : ℕ) : ℝ) + ((b % 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod b 6).symm
  have h991 : (827 * (b : ℝ)) = 991 * ((827 * b / 991 : ℕ) : ℝ) + ((827 * b % 991 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (827 * b) 991).symm
  have hx : 5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) =
      ((827 * b % 991 : ℕ) : ℝ) / 991 + (((827 * b / 991 : ℕ) : ℤ) - 5 * ((b / 6 : ℕ) : ℤ) : ℤ) := by
    generalize 827 * b / 991 = Q at h991 ⊢
    generalize 827 * b % 991 = ρ at h991 ⊢
    generalize b / 6 = q at hb6 ⊢
    generalize b % 6 = s at hb6 ⊢
    push_cast
    linarith
  have hr := Nat.mod_lt (827 * b) (show 991 > 0 by norm_num)
  by_cases hρ : 827 * b % 991 ≤ 495
  · rw [hx, norm_shift]
    · have : cc b = 827 * b % 991 := by simp only [cc]; omega
      rw [this, abs_of_nonneg (by positivity)]
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ (by norm_num)]
      have : ((827 * b % 991 : ℕ) : ℝ) ≤ 495 := by exact_mod_cast hρ
      linarith
  · have hx' : 5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) =
        (((827 * b % 991 : ℕ) : ℝ) / 991 - 1) +
          ((((827 * b / 991 : ℕ) : ℤ) - 5 * ((b / 6 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by
      rw [hx]; push_cast; ring
    have hcc : cc b = 991 - 827 * b % 991 := by simp only [cc]; omega
    have hc' : ((cc b : ℕ) : ℝ) = 991 - ((827 * b % 991 : ℕ) : ℝ) := by
      rw [hcc]; push_cast [show 827 * b % 991 ≤ 991 by omega]; ring
    have h1 : (496 : ℝ) ≤ ((827 * b % 991 : ℕ) : ℝ) := by exact_mod_cast (by omega : 496 ≤ 827 * b % 991)
    have h2 : ((827 * b % 991 : ℕ) : ℝ) < 991 := by exact_mod_cast hr
    have h3 : ((827 * b % 991 : ℕ) : ℝ) / 991 < 1 := by rw [div_lt_one (by norm_num)]; exact h2
    have h4 : (496 : ℝ) / 991 ≤ ((827 * b % 991 : ℕ) : ℝ) / 991 := by gcongr
    rw [hx', norm_shift, hc', abs_of_neg (by linarith)]
    · ring
    · rw [abs_le]; constructor <;> linarith

theorem G_max (b : ℕ) (hb : 2 ≤ b) : (G b : ℝ) = max (cc b : ℝ) (991 - 164 * (b : ℝ)) := by
  rcases (show b = 2 ∨ b = 3 ∨ 4 ≤ b by omega) with rfl | rfl | h4
  · simp only [G, cc]; norm_num
  · simp only [G, cc]; norm_num
  · have hG : G b = cc b := by simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    rw [hG, eq_comm, max_eq_left]
    have : 991 ≤ cc b + 164 * b := by
      rcases Nat.lt_or_ge b 7 with h7 | h7
      · interval_cases b <;> decide
      · have := Nat.div_add_mod (827 * b) 991
        have := Nat.mod_lt (827 * b) (show 991 > 0 by norm_num)
        simp only [cc, Nat.min_def]; split_ifs <;> omega
    have : (991 : ℝ) ≤ (cc b : ℝ) + 164 * (b : ℝ) := by exact_mod_cast this
    linarith

end OMA.P498751

open OMA.P498751 in
theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨?_, ?_, fun b hb => part3 b hb⟩
  · intro r
    unfold OMA.S_mo_498751.branch
    refine ContinuousOn.div (Continuous.continuousOn ?_) continuousOn_id
      (fun x hx => ne_of_gt (Set.mem_Ioi.mp hx))
    refine Continuous.max (continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (by fun_prop))) (by fun_prop)
  · intro b hb
    unfold OMA.S_mo_498751.branch OMA.S_mo_498751.err
    rw [gap_eq b hb, G_max b hb]
    have hn := norm_eq b
    simp only at hn ⊢
    rw [hn, show (1 : ℝ) - 164 * (b : ℝ) / 991 = (991 - 164 * (b : ℝ)) / 991 by ring,
      max_div_div_right (by norm_num : (0 : ℝ) ≤ 991), div_div]
