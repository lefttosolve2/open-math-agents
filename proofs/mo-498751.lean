import OMAStatements.S_mo_498751

namespace OMA.X_mo_498751

open Finset OMA.S_mo_498751

def freeGap (b : ℕ) : ℕ := min ((827 * b) % 991) (991 - (827 * b) % 991)

def exactGap (b : ℕ) : ℕ := if b ≤ 3 then 991 - 164 * b else freeGap b

lemma freeGap_bound (b : ℕ) : freeGap b ≤ 495 := by
  unfold freeGap
  have hr := Nat.mod_lt (827 * b) (by decide : 0 < 991)
  omega

lemma gap_lower (b a : ℕ) :
    freeGap b ≤ (991 * a - 827 * b) + (827 * b - 991 * a) := by
  let q := 827 * b / 991
  let r := 827 * b % 991
  have h : 827 * b = r + 991 * q := (Nat.mod_add_div _ _).symm
  have hr : r < 991 := Nat.mod_lt _ (by decide)
  change min r (991 - r) ≤ _
  rcases le_or_gt a q with ha | ha
  · have hm := min_le_left r (991 - r)
    omega
  · have hm := min_le_right r (991 - r)
    omega

lemma gap_correct (b : ℕ) (hb : 2 ≤ b) : gap b = exactGap b := by
  by_cases h : b < 7
  · interval_cases b <;> decide
  have h₇ : 7 ≤ b := by omega
  let q := 827 * b / 991
  let r := 827 * b % 991
  have he : 827 * b = r + 991 * q := (Nat.mod_add_div _ _).symm
  have hr : r < 991 := Nat.mod_lt _ (by decide)
  have hq₁ : q ∈ Ico 1 b := by
    rw [mem_Ico]
    omega
  have hq₂ : q + 1 ∈ Ico 1 b := by
    rw [mem_Ico]
    omega
  have h1 : (991 * q - 827 * b) + (827 * b - 991 * q) = r := by omega
  have h2 : (991 * (q + 1) - 827 * b) + (827 * b - 991 * (q + 1)) = 991 - r := by omega
  rw [gap, dif_pos (by omega : 1 < b), exactGap, if_neg (by omega : ¬b ≤ 3)]
  apply le_antisymm
  · change _ ≤ min r (991 - r)
    refine le_min ?_ ?_
    · rw [← h1]
      exact inf'_le _ hq₁
    · rw [← h2]
      exact inf'_le _ hq₂
  · exact le_inf' _ _ fun a _ => gap_lower b a

lemma circle_formula (b : ℕ) :
    ‖((5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) : ℝ) : UnitAddCircle)‖ =
      (freeGap b : ℝ) / 991 := by
  have hc : (b : ℝ) = ((b % 6 : ℕ) : ℝ) + 6 * ((b / 6 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div b 6).symm
  let k : ℤ := (5 : ℤ) * ((b / 6 : ℕ) : ℤ)
  have hk : (k : ℝ) = 5 * ((b / 6 : ℕ) : ℝ) := by
    unfold k
    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  have he : 5 * ((b % 6 : ℕ) : ℝ) / 6 + 7 * (b : ℝ) / (6 * 991) =
      827 * (b : ℝ) / 991 - (k : ℝ) := by
    rw [hk]
    linarith
  rw [he, UnitAddCircle.norm_eq, round_sub_intCast, Int.cast_sub]
  rw [show ∀ x y z : ℝ, x - y - (z - y) = x - z by intros; ring]
  simpa only [freeGap, Nat.cast_mul, Nat.cast_ofNat] using
    (abs_sub_round_div_natCast_eq (α := ℝ) (m := 827 * b) (n := 991))

lemma branch_correct (b : ℕ) (hb : 2 ≤ b) :
    err b = branch ⟨b % 6, Nat.mod_lt _ (by decide)⟩ b := by
  unfold err branch
  rw [gap_correct b hb, circle_formula]
  have hm : max ((freeGap b : ℝ) / 991) (1 - 164 * (b : ℝ) / 991) =
      (exactGap b : ℝ) / 991 := by
    by_cases h : b < 7
    · interval_cases b <;> norm_num [exactGap, freeGap, max_def]
    have h₇ : (7 : ℝ) ≤ b := by exact_mod_cast (by omega : 7 ≤ b)
    have hn : 1 - 164 * (b : ℝ) / 991 ≤ 0 := by linarith
    have hz : 0 ≤ (freeGap b : ℝ) / 991 := by positivity
    rw [max_eq_left (hn.trans hz), exactGap, if_neg (by omega : ¬b ≤ 3)]
  rw [hm]
  ring

lemma branch_cont (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  have h₁ : Continuous fun x : ℝ => 5 * (r.val : ℝ) / 6 + 7 * x / (6 * 991) := by fun_prop
  have h₂ : Continuous fun x : ℝ => 1 - 164 * x / 991 := by fun_prop
  have h₃ := ((AddCircle.continuous_mk' (1 : ℝ)).comp h₁).norm
  exact (h₃.max h₂).continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)

def localNat (b : ℕ) : Prop :=
  exactGap b * (b - 6) < exactGap (b - 6) * b ∧
    exactGap b * (b + 6) < exactGap (b + 6) * b

instance (b : ℕ) : Decidable (localNat b) := by unfold localNat; infer_instance

lemma localNat_iff (b : ℕ) (hb : 8 ≤ b) : localMinimum b ↔ localNat b := by
  have comp (a : ℕ) (ha : 2 ≤ a) :
      err b < err a ↔ exactGap b * a < exactGap a * b := by
    unfold err
    rw [gap_correct b (by omega), gap_correct a ha, div_lt_div_iff₀ (by positivity) (by positivity)]
    rw [mul_left_comm (exactGap b : ℝ), mul_left_comm (exactGap a : ℝ)]
    rw [mul_lt_mul_iff_right₀ (by norm_num : (0 : ℝ) < 991)]
    exact_mod_cast Iff.rfl
  unfold localMinimum localNat
  rw [comp _ (by omega), comp _ (by omega)]

lemma previous_comparison {g p b : ℕ} (hb : 8 ≤ b) (hg : 6 * g < b) :
    g * (b - 6) < p * b ↔ g < p ∨ g = p ∧ 0 < g := by
  rcases lt_trichotomy g p with h | h | h
  · have h₁ := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < b)
    have h₂ := Nat.mul_le_mul_left g (Nat.sub_le b 6)
    omega
  · subst p
    by_cases hz : g = 0
    · simp [hz]
    have hl := Nat.mul_lt_mul_of_pos_left (by omega : b - 6 < b) (by omega : 0 < g)
    omega
  · have h₁ := Nat.mul_le_mul_right b (by omega : p + 1 ≤ g)
    simp only [Nat.add_mul, Nat.one_mul] at h₁
    rw [Nat.mul_sub_left_distrib]
    rw [mul_comm g 6]
    omega

lemma next_comparison {g p b : ℕ} (hg : 6 * g < b) :
    g * (b + 6) < p * b ↔ g < p := by
  by_cases h : g < p
  · have hp := Nat.mul_le_mul_right b (by omega : g + 1 ≤ p)
    simp only [Nat.add_mul, Nat.one_mul] at hp
    rw [Nat.mul_add, mul_comm g 6]
    omega
  · have hp := Nat.mul_le_mul_right b (by omega : p ≤ g)
    rw [Nat.mul_add]
    omega

lemma freeGap_mod (b : ℕ) : freeGap b = freeGap (b % 991) := by
  unfold freeGap
  have h : (827 * b) % 991 = (827 * (b % 991)) % 991 := by
    rw [Nat.mul_mod 827 b, Nat.mul_mod 827 (b % 991), Nat.mod_mod]
  rw [h]

lemma freeGap_add_reduce (b d : ℕ) : freeGap (b + d) = freeGap (b % 991 + d) := by
  rw [freeGap_mod (b + d), freeGap_mod (b % 991 + d)]
  congr 1
  rw [Nat.add_mod b d, Nat.add_mod (b % 991) d, Nat.mod_mod]

lemma freeGap_period (b : ℕ) : freeGap (b + 991) = freeGap b := by
  rw [freeGap_mod (b + 991), freeGap_mod b]
  simp

def profile (b : ℕ) : Prop :=
  (freeGap b < freeGap (b + 985) ∨ freeGap b = freeGap (b + 985) ∧ 0 < freeGap b) ∧
    freeGap b < freeGap (b + 6)

instance (b : ℕ) : Decidable (profile b) := by unfold profile; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checked_profile : ∀ b : Fin 991, profile b.val ↔
    b.val ∈ ([0, 139, 284, 423, 568, 707, 852] : List ℕ) := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma checked_initial : ∀ b : Fin 3000, 8 ≤ b.val → (localNat b.val ↔
    b.val % 991 ∈ ([0, 139, 284, 423, 568, 707, 852] : List ℕ)) := by decide

lemma local_classification (b : ℕ) (hb : 8 ≤ b) :
    localMinimum b ↔ b % 991 ∈ ([0, 139, 284, 423, 568, 707, 852] : List ℕ) := by
  rw [localNat_iff b hb]
  by_cases h : b < 3000
  · exact checked_initial ⟨b, h⟩ hb
  have hgb : 6 * freeGap b < b := by
    have := freeGap_bound b
    omega
  unfold localNat
  rw [exactGap, if_neg (by omega : ¬ b ≤ 3)]
  rw [exactGap, if_neg (by omega : ¬ b - 6 ≤ 3)]
  rw [exactGap, if_neg (by omega : ¬ b + 6 ≤ 3)]
  rw [previous_comparison hb hgb, next_comparison hgb]
  have hprev : freeGap (b - 6) = freeGap (b % 991 + 985) := by
    rw [← freeGap_period (b - 6), show b - 6 + 991 = b + 985 by omega, freeGap_add_reduce]
  rw [hprev, freeGap_add_reduce b 6]
  rw [freeGap_mod b]
  exact checked_profile ⟨b % 991, Nat.mod_lt _ (by decide)⟩

end OMA.X_mo_498751

open OMA.X_mo_498751

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  exact ⟨branch_cont, branch_correct, local_classification⟩
