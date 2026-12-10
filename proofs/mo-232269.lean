import OMAStatements.S_mo_232269

open OMA.S_mo_232269
open scoped unitInterval Topology

namespace OMA.P_mo_232269

noncomputable def hookBounds (m : ℕ) : ℝ × ℝ :=
  let p := (Nat.unpair m).1
  let qs := Nat.unpair (Nat.unpair m).2
  let q := qs.1
  let s := qs.2
  let a : ℝ := (p + 1 : ℝ) / (s + 1 : ℝ)
  let b : ℝ := (q + 1 : ℝ) / (s + 1 : ℝ)
  if a < b ∧ b ≤ 2 ∧ b ≤ 2 * a then (a, b) else (1, 2)

noncomputable def hookA (m : ℕ) : ℝ := (hookBounds m).1
noncomputable def hookB (m : ℕ) : ℝ := (hookBounds m).2
noncomputable def hookH (m : ℕ) : ℝ := 1 / (6 * (m + 1 : ℝ))

lemma hookA_pos (m : ℕ) : 0 < hookA m := by
  dsimp only [hookA, hookBounds]
  split_ifs with h
  · positivity
  · norm_num

lemma hookA_lt_hookB (m : ℕ) : hookA m < hookB m := by
  dsimp only [hookA, hookB, hookBounds]
  split_ifs with h
  · exact h.1
  · norm_num

lemma hookB_le_two (m : ℕ) : hookB m ≤ 2 := by
  dsimp only [hookB, hookBounds]
  split_ifs with h
  · exact h.2.1
  · norm_num

lemma hookB_le_two_mul_hookA (m : ℕ) : hookB m ≤ 2 * hookA m := by
  dsimp only [hookA, hookB, hookBounds]
  split_ifs with h
  · exact h.2.2
  · norm_num

lemma hookH_pos (m : ℕ) : 0 < hookH m := by
  unfold hookH
  positivity

lemma hookH_le (m : ℕ) : hookH m ≤ 1 / 6 := by
  unfold hookH
  have hm : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have h1 : (6 : ℝ) ≤ 6 * (m + 1 : ℝ) := by linarith
  exact one_div_le_one_div_of_le (by norm_num) h1

lemma hookBounds_of_pair (p q s : ℕ)
    (h1 : (p + 1 : ℝ) / (s + 1 : ℝ) < (q + 1 : ℝ) / (s + 1 : ℝ))
    (h2 : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2)
    (h3 : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2 * ((p + 1 : ℝ) / (s + 1 : ℝ))) :
    hookA (Nat.pair p (Nat.pair q s)) = (p + 1 : ℝ) / (s + 1 : ℝ) ∧
      hookB (Nat.pair p (Nat.pair q s)) = (q + 1 : ℝ) / (s + 1 : ℝ) := by
  unfold hookA hookB hookBounds
  simp only [Nat.unpair_pair, h1, h2, h3, and_self, ↓reduceIte, and_self]

lemma exists_hook (r : ℝ) (hr0 : 0 < r) (hr2 : r ≤ 2) (M : ℕ) :
    ∃ m ≥ M, hookA m < r ∧ r ≤ hookB m := by
  by_cases hr_eq : r = 2
  · subst hr_eq
    let s := 2 * M + 1
    let p := 3 * M + 2
    let q := 4 * M + 3
    refine ⟨Nat.pair p (Nat.pair q s), ?_, ?_⟩
    · calc M ≤ s := by omega
        _ ≤ Nat.pair q s := Nat.right_le_pair q s
        _ ≤ Nat.pair p (Nat.pair q s) := Nat.right_le_pair p (Nat.pair q s)
    · have ha : (p + 1 : ℝ) / (s + 1 : ℝ) = 3 / 2 := by
        have hs : (s + 1 : ℝ) = 2 * ((M : ℝ) + 1) := by
          dsimp [s]; push_cast; ring
        have hp : (p + 1 : ℝ) = 3 * ((M : ℝ) + 1) := by
          dsimp [p]; push_cast; ring
        rw [hp, hs]
        have hM : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hM]
      have hb : (q + 1 : ℝ) / (s + 1 : ℝ) = 2 := by
        have hs : (s + 1 : ℝ) = 2 * ((M : ℝ) + 1) := by
          dsimp [s]; push_cast; ring
        have hq : (q + 1 : ℝ) = 4 * ((M : ℝ) + 1) := by
          dsimp [q]; push_cast; ring
        rw [hq, hs]
        have hM : (M : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hM]; ring
      have hpair := hookBounds_of_pair p q s (by linarith) (by linarith) (by linarith)
      rw [hpair.1, hpair.2, ha, hb]
      constructor <;> norm_num
  · have hr_lt : r < 2 := lt_of_le_of_ne hr2 hr_eq
    obtain ⟨N0, hN0⟩ := exists_nat_gt (max (4 / r) (2 / (2 - r)))
    let N := max N0 (M + 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (Nat.succ_pos M) (le_max_right N0 (M + 1))
      exact_mod_cast this
    have hN_gt1 : 4 / r < (N : ℝ) := by
      have h1 : 4 / r ≤ max (4 / r) (2 / (2 - r)) := le_max_left _ _
      have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 (M + 1)
      linarith
    have hN_gt2 : 2 / (2 - r) < (N : ℝ) := by
      have h1 : 2 / (2 - r) ≤ max (4 / r) (2 / (2 - r)) := le_max_right _ _
      have h2 : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 (M + 1)
      linarith
    have hrN_gt : 4 < r * (N : ℝ) := by
      have := (div_lt_iff₀ hr0).mp hN_gt1
      linarith
    have h2rN_gt : 2 < (2 - r) * (N : ℝ) := by
      have := (div_lt_iff₀ (by linarith : 0 < 2 - r)).mp hN_gt2
      linarith
    let s := N - 1
    have hs_eq : (s + 1 : ℝ) = (N : ℝ) := by
      have hN1 : 1 ≤ N := le_trans (Nat.succ_pos M) (le_max_right N0 (M + 1))
      have : s + 1 = N := Nat.sub_add_cancel hN1
      exact_mod_cast this
    have hs_ge : M ≤ s := by
      have : M + 1 ≤ N := le_max_right N0 (M + 1)
      omega
    let k := Nat.floor (r * (N : ℝ))
    have hk_ge4 : 4 ≤ k := by
      exact Nat.le_floor (by push_cast; linarith)
    have hk_le : (k : ℝ) ≤ r * (N : ℝ) := Nat.floor_le (by positivity)
    have hk_lt : r * (N : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (r * (N : ℝ))
    by_cases hkr : (k : ℝ) / (N : ℝ) < r
    · let p := k - 1
      let q := k
      have hp_eq : (p + 1 : ℝ) = (k : ℝ) := by
        have : p + 1 = k := Nat.sub_add_cancel (by omega)
        exact_mod_cast this
      have hq_eq : (q + 1 : ℝ) = (k : ℝ) + 1 := rfl
      have ha_lt_hb : (p + 1 : ℝ) / (s + 1 : ℝ) < (q + 1 : ℝ) / (s + 1 : ℝ) := by
        rw [hp_eq, hq_eq, hs_eq]
        exact div_lt_div_of_pos_right (by linarith) hN_pos
      have hb_le2 : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2 := by
        rw [hq_eq, hs_eq, div_le_iff₀ hN_pos]
        linarith
      have hb_le2a : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2 * ((p + 1 : ℝ) / (s + 1 : ℝ)) := by
        rw [hp_eq, hq_eq, hs_eq, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      refine ⟨Nat.pair p (Nat.pair q s), ?_, ?_⟩
      · calc M ≤ s := hs_ge
          _ ≤ Nat.pair q s := Nat.right_le_pair q s
          _ ≤ Nat.pair p (Nat.pair q s) := Nat.right_le_pair p (Nat.pair q s)
      · have hpair := hookBounds_of_pair p q s ha_lt_hb hb_le2 hb_le2a
        rw [hpair.1, hpair.2, hp_eq, hq_eq, hs_eq]
        refine ⟨hkr, ?_⟩
        rw [le_div_iff₀ hN_pos]
        linarith
    · have hkr_eq : (k : ℝ) / (N : ℝ) = r := by
        have hle : (k : ℝ) / (N : ℝ) ≤ r := (div_le_iff₀ hN_pos).mpr hk_le
        linarith
      let p := k - 2
      let q := k - 1
      have hp_eq : (p + 1 : ℝ) = (k : ℝ) - 1 := by
        have : p + 1 = k - 1 := by omega
        rw [← Nat.cast_one, ← Nat.cast_add, this]
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hq_eq : (q + 1 : ℝ) = (k : ℝ) := by
        have : q + 1 = k := Nat.sub_add_cancel (by omega)
        exact_mod_cast this
      have ha_lt_hb : (p + 1 : ℝ) / (s + 1 : ℝ) < (q + 1 : ℝ) / (s + 1 : ℝ) := by
        rw [hp_eq, hq_eq, hs_eq]
        exact div_lt_div_of_pos_right (by linarith) hN_pos
      have hb_le2 : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2 := by
        rw [hq_eq, hs_eq, hkr_eq]; exact hr2
      have hb_le2a : (q + 1 : ℝ) / (s + 1 : ℝ) ≤ 2 * ((p + 1 : ℝ) / (s + 1 : ℝ)) := by
        rw [hp_eq, hq_eq, hs_eq, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (le_of_lt hN_pos)
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        linarith
      refine ⟨Nat.pair p (Nat.pair q s), ?_, ?_⟩
      · calc M ≤ s := hs_ge
          _ ≤ Nat.pair q s := Nat.right_le_pair q s
          _ ≤ Nat.pair p (Nat.pair q s) := Nat.right_le_pair p (Nat.pair q s)
      · have hpair := hookBounds_of_pair p q s ha_lt_hb hb_le2 hb_le2a
        rw [hpair.1, hpair.2, hp_eq, hq_eq, hs_eq, hkr_eq]
        refine ⟨?_, le_rfl⟩
        rw [← hkr_eq]
        exact div_lt_div_of_pos_right (by linarith) hN_pos

def BaseSet : Set (ℝ × ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2.1 = 0 ∧ p.2.2 = 0 }

def IsoSet : Set (ℝ × ℝ × ℝ) :=
  { p | ∃ k : ℕ, p = (2 + 1 / (k + 1 : ℝ), 0, 0) }

def HookVert (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  { p | p.1 = hookB m ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ hookH m ∧ p.2.2 = p.2.1 / (m + 1 : ℝ) }

def HookHoriz (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  { p | hookA m ≤ p.1 ∧ p.1 ≤ hookB m ∧ p.2.1 = hookH m ∧ p.2.2 = hookH m / (m + 1 : ℝ) }

def HookSet (m : ℕ) : Set (ℝ × ℝ × ℝ) :=
  HookVert m ∪ HookHoriz m

def SpaceSet : Set (ℝ × ℝ × ℝ) :=
  BaseSet ∪ IsoSet ∪ ⋃ m : ℕ, HookSet m

abbrev X0 : Type := SpaceSet

lemma hookSet_z {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) :
    p.2.2 = p.2.1 / (m + 1 : ℝ) := by
  rcases hp with h | h
  · exact h.2.2.2
  · rw [h.2.2.1, h.2.2.2]

lemma hookSet_x_bounds {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) :
    hookA m ≤ p.1 ∧ p.1 ≤ hookB m := by
  rcases hp with h | h
  · exact ⟨le_of_lt (by rw [h.1]; exact hookA_lt_hookB m), le_of_eq h.1⟩
  · exact ⟨h.1, h.2.1⟩

lemma hookSet_y_bounds {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) :
    0 ≤ p.2.1 ∧ p.2.1 ≤ hookH m := by
  rcases hp with h | h
  · exact ⟨h.2.1, h.2.2.1⟩
  · rw [h.2.2.1]; exact ⟨le_of_lt (hookH_pos m), le_rfl⟩

lemma spaceSet_nonneg (p : X0) : 0 ≤ p.1.1 ∧ 0 ≤ p.1.2.1 ∧ 0 ≤ p.1.2.2 := by
  rcases p.2 with (h | h) | h
  · exact ⟨h.1, by rw [h.2.2.1], by rw [h.2.2.2]⟩
  · rcases h with ⟨k, hk⟩
    rw [hk]
    refine ⟨by positivity, le_rfl, le_rfl⟩
  · rcases Set.mem_iUnion.mp h with ⟨m, hm⟩
    have hx := hookSet_x_bounds hm
    have hy := hookSet_y_bounds hm
    have hz := hookSet_z hm
    refine ⟨le_trans (le_of_lt (hookA_pos m)) hx.1, hy.1, ?_⟩
    rw [hz]; exact div_nonneg hy.1 (by positivity)

lemma spaceSet_z_zero_of_y_zero (p : X0) (hy : p.1.2.1 = 0) : p.1.2.2 = 0 := by
  rcases p.2 with (h | h) | h
  · exact h.2.2.2
  · rcases h with ⟨k, hk⟩; rw [hk]
  · rcases Set.mem_iUnion.mp h with ⟨m, hm⟩
    rw [hookSet_z hm, hy, zero_div]

lemma mem_hook_of_y_pos (p : X0) (hy : 0 < p.1.2.1) : ∃ m : ℕ, p.1 ∈ HookSet m := by
  rcases p.2 with (h | h) | h
  · linarith [h.2.2.1]
  · rcases h with ⟨k, hk⟩; rw [hk] at hy; linarith
  · exact Set.mem_iUnion.mp h

lemma hook_unique {m₁ m₂ : ℕ} {p : ℝ × ℝ × ℝ} (h1 : p ∈ HookSet m₁) (h2 : p ∈ HookSet m₂)
    (hy : 0 < p.2.1) : m₁ = m₂ := by
  have hz1 := hookSet_z h1
  have hz2 := hookSet_z h2
  have heq : p.2.1 / (m₁ + 1 : ℝ) = p.2.1 / (m₂ + 1 : ℝ) := hz1.symm.trans hz2
  have h1' : (m₁ + 1 : ℝ) ≠ 0 := by positivity
  have h2' : (m₂ + 1 : ℝ) ≠ 0 := by positivity
  have hmul : p.2.1 * (m₂ + 1 : ℝ) = p.2.1 * (m₁ + 1 : ℝ) := by
    have := (div_eq_div_iff h1' h2').mp heq
    linarith
  have hm : (m₂ + 1 : ℝ) = (m₁ + 1 : ℝ) := mul_left_cancel₀ (ne_of_gt hy) hmul
  have : (m₂ : ℝ) = (m₁ : ℝ) := by linarith
  exact (Nat.cast_inj.mp this).symm

lemma hook_inter_y_zero {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) (hy : p.2.1 = 0) :
    p = (hookB m, 0, 0) := by
  rcases hp with h | h
  · ext
    · exact h.1
    · exact hy
    · rw [h.2.2.2, hy, zero_div]
  · linarith [hookH_pos m, h.2.2.1]

lemma inv_diff_ge (j m : ℕ) (hjm : j ≠ m) :
    1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) ≤ |1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)| := by
  have hm1 : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hj1 : (0 : ℝ) < (j + 1 : ℝ) := by positivity
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · have hjm' : (j + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlt
    have hdiff : 1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ) ≥ 1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
      have h1 : (m : ℝ) + 1 - (j + 1 : ℝ) ≥ 1 := by linarith
      have h2 : (j + 1 : ℝ) * (m + 1 : ℝ) ≤ (m + 1 : ℝ) * (m + 2 : ℝ) := by
        nlinarith
      rw [ge_iff_le, div_sub_div _ _ (ne_of_gt hj1) (ne_of_gt hm1)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (1 : ℝ) * ((j + 1 : ℝ) * (m + 1 : ℝ)) ≤
          ((m + 1 : ℝ) - (j + 1 : ℝ)) * ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
        calc (1 : ℝ) * ((j + 1 : ℝ) * (m + 1 : ℝ))
            ≤ 1 * ((m + 1 : ℝ) * (m + 2 : ℝ)) := by linarith
          _ ≤ ((m + 1 : ℝ) - (j + 1 : ℝ)) * ((m + 1 : ℝ) * (m + 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    rw [abs_of_nonneg (by linarith [show (0 : ℝ) < 1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) by positivity])]
    exact hdiff
  · have hmj' : (m + 2 : ℝ) ≤ (j + 1 : ℝ) := by
      have : m + 2 ≤ j + 1 := by omega
      exact_mod_cast this
    have hdiff : 1 / (m + 1 : ℝ) - 1 / (j + 1 : ℝ) ≥ 1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
      have hle : 1 / (j + 1 : ℝ) ≤ 1 / (m + 2 : ℝ) := one_div_le_one_div_of_le hm2 hmj'
      have heq : 1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ) = 1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) := by
        field_simp [ne_of_gt hm1, ne_of_gt hm2]; ring
      linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith [show (0 : ℝ) < 1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) by positivity])]
    exact hdiff

lemma isOpen_hook_pos (m : ℕ) : IsOpen { p : X0 | p.1 ∈ HookSet m ∧ 0 < p.1.2.1 } := by
  rw [Metric.isOpen_iff]
  intro p ⟨hpm, hpy⟩
  let ε := min (p.1.2.1 / 2) (p.1.2.1 / (4 * ((m + 1 : ℝ) * (m + 2 : ℝ))))
  have hε : 0 < ε := by
    apply lt_min
    · linarith
    · positivity
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hdist : dist q.1 p.1 < ε := hq
  have hy_diff : |q.1.2.1 - p.1.2.1| < ε := by
    calc |q.1.2.1 - p.1.2.1| = dist q.1.2.1 p.1.2.1 := (Real.dist_eq _ _).symm
      _ ≤ dist q.1.2 p.1.2 := le_max_left _ _
      _ ≤ dist q.1 p.1 := le_max_right _ _
      _ < ε := hdist
  have hz_diff : |q.1.2.2 - p.1.2.2| < ε := by
    calc |q.1.2.2 - p.1.2.2| = dist q.1.2.2 p.1.2.2 := (Real.dist_eq _ _).symm
      _ ≤ dist q.1.2 p.1.2 := le_max_right _ _
      _ ≤ dist q.1 p.1 := le_max_right _ _
      _ < ε := hdist
  have hε1 : ε ≤ p.1.2.1 / 2 := min_le_left _ _
  have hε2 : ε ≤ p.1.2.1 / (4 * ((m + 1 : ℝ) * (m + 2 : ℝ))) := min_le_right _ _
  have hqy : 0 < q.1.2.1 := by
    have := abs_lt.mp hy_diff
    linarith
  obtain ⟨j, hqj⟩ := mem_hook_of_y_pos q hqy
  suffices hjm : j = m by subst hjm; exact ⟨hqj, hqy⟩
  by_contra hne
  have hinv := inv_diff_ge j m hne
  have hzp := hookSet_z hpm
  have hzq := hookSet_z hqj
  have htri : p.1.2.1 * |1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)| ≤
      |q.1.2.1 - p.1.2.1| / (j + 1 : ℝ) + |q.1.2.2 - p.1.2.2| := by
    have h1 : p.1.2.1 * (1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)) =
        (p.1.2.1 - q.1.2.1) / (j + 1 : ℝ) + (q.1.2.2 - p.1.2.2) := by
      rw [hzp, hzq]; ring
    calc p.1.2.1 * |1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)|
        = |p.1.2.1 * (1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ))| := by
          rw [abs_mul, abs_of_pos hpy]
      _ = |(p.1.2.1 - q.1.2.1) / (j + 1 : ℝ) + (q.1.2.2 - p.1.2.2)| := by rw [h1]
      _ ≤ |(p.1.2.1 - q.1.2.1) / (j + 1 : ℝ)| + |q.1.2.2 - p.1.2.2| := abs_add_le _ _
      _ = |q.1.2.1 - p.1.2.1| / (j + 1 : ℝ) + |q.1.2.2 - p.1.2.2| := by
          rw [abs_div, abs_sub_comm, abs_of_pos (by positivity : (0 : ℝ) < (j + 1 : ℝ))]
  have hj1 : (1 : ℝ) ≤ (j + 1 : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hdiv_le : |q.1.2.1 - p.1.2.1| / (j + 1 : ℝ) ≤ |q.1.2.1 - p.1.2.1| :=
    div_le_self (abs_nonneg _) hj1
  have hbound1 : p.1.2.1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) ≤
      p.1.2.1 * |1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)| := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (le_of_lt hpy)
  have hbound2 : |q.1.2.1 - p.1.2.1| / (j + 1 : ℝ) + |q.1.2.2 - p.1.2.2| < 2 * ε := by
    linarith
  have hbound3 : 2 * ε ≤ p.1.2.1 / (2 * ((m + 1 : ℝ) * (m + 2 : ℝ))) := by
    have : 2 * (p.1.2.1 / (4 * ((m + 1 : ℝ) * (m + 2 : ℝ)))) =
        p.1.2.1 / (2 * ((m + 1 : ℝ) * (m + 2 : ℝ))) := by
      have hm12 : ((m + 1 : ℝ) * (m + 2 : ℝ)) ≠ 0 := by positivity
      field_simp [hm12]; ring
    linarith
  have hhalf : p.1.2.1 / (2 * ((m + 1 : ℝ) * (m + 2 : ℝ))) =
      (p.1.2.1 / ((m + 1 : ℝ) * (m + 2 : ℝ))) / 2 := by
    have hm12 : ((m + 1 : ℝ) * (m + 2 : ℝ)) ≠ 0 := by positivity
    field_simp [hm12]
  have hpos : 0 < p.1.2.1 / ((m + 1 : ℝ) * (m + 2 : ℝ)) := by positivity
  linarith

lemma isClosed_hookSet (m : ℕ) : IsClosed (HookSet m) := by
  unfold HookSet HookVert HookHoriz
  apply IsClosed.union
  · have h1 : IsClosed { p : ℝ × ℝ × ℝ | p.1 = hookB m } :=
      isClosed_eq continuous_fst continuous_const
    have h2 : IsClosed { p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 } :=
      isClosed_le continuous_const (continuous_fst.comp continuous_snd)
    have h3 : IsClosed { p : ℝ × ℝ × ℝ | p.2.1 ≤ hookH m } :=
      isClosed_le (continuous_fst.comp continuous_snd) continuous_const
    have h4 : IsClosed { p : ℝ × ℝ × ℝ | p.2.2 = p.2.1 / (m + 1 : ℝ) } :=
      isClosed_eq (continuous_snd.comp continuous_snd)
        ((continuous_fst.comp continuous_snd).div_const _)
    exact h1.inter (h2.inter (h3.inter h4))
  · have h1 : IsClosed { p : ℝ × ℝ × ℝ | hookA m ≤ p.1 } :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed { p : ℝ × ℝ × ℝ | p.1 ≤ hookB m } :=
      isClosed_le continuous_fst continuous_const
    have h3 : IsClosed { p : ℝ × ℝ × ℝ | p.2.1 = hookH m } :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    have h4 : IsClosed { p : ℝ × ℝ × ℝ | p.2.2 = hookH m / (m + 1 : ℝ) } :=
      isClosed_eq (continuous_snd.comp continuous_snd) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))

lemma isOpen_iso_singleton (k : ℕ) (p : X0) (hp : p.1 = (2 + 1 / (k + 1 : ℝ), 0, 0)) :
    IsOpen ({p} : Set X0) := by
  rw [Metric.isOpen_iff]
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst q
  let ε := 1 / ((k + 1 : ℝ) * (k + 2 : ℝ))
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, fun r hr => ?_⟩
  rw [Set.mem_singleton_iff]
  have hdist : dist r.1 p.1 < ε := hr
  have hx_diff : |r.1.1 - p.1.1| < ε := by
    calc |r.1.1 - p.1.1| = dist r.1.1 p.1.1 := (Real.dist_eq _ _).symm
      _ ≤ dist r.1 p.1 := le_max_left _ _
      _ < ε := hdist
  have hp1 : p.1.1 = 2 + 1 / (k + 1 : ℝ) := by rw [hp]
  have hr1_gt : 2 < r.1.1 := by
    have h1 : ε < 1 / (k + 1 : ℝ) := by
      dsimp [ε]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      nlinarith
    have := abs_lt.mp hx_diff
    linarith
  rcases r.2 with (h | h) | h
  · linarith [h.2.1]
  · rcases h with ⟨j, hj⟩
    by_cases hjk : j = k
    · subst hjk
      exact Subtype.ext (hj.trans hp.symm)
    · have hinv := inv_diff_ge j k hjk
      have hr1 : r.1.1 = 2 + 1 / (j + 1 : ℝ) := by rw [hj]
      have hdiff : |r.1.1 - p.1.1| = |1 / (j + 1 : ℝ) - 1 / (k + 1 : ℝ)| := by
        rw [hr1, hp1]; ring_nf
      linarith
  · rcases Set.mem_iUnion.mp h with ⟨m, hm⟩
    linarith [(hookSet_x_bounds hm).2, hookB_le_two m]

-- Base homotopy function xBase
def targetX (x : ℝ) : ℝ := max x (min 2 (2 * x))

def endX (x : ℝ) : ℝ := x * min 1 (max 0 (x - 1))

noncomputable def xBase (x t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then
    min (targetX x) (x + 3 * t)
  else if t ≤ 5 / 6 then
    (1 - 2 * (t - 1 / 3)) * targetX x + (2 * (t - 1 / 3)) * endX x
  else
    endX x

lemma targetX_le_add_one (x : ℝ) : targetX x ≤ x + 1 := by
  unfold targetX
  apply max_le (by linarith)
  by_cases h : x ≤ 1
  · exact le_trans (min_le_right _ _) (by linarith)
  · exact le_trans (min_le_left _ _) (by linarith)

lemma targetX_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : 0 ≤ targetX x ∧ targetX x ≤ 2 := by
  unfold targetX
  constructor
  · exact le_trans hx0 (le_max_left _ _)
  · exact max_le hx2 (min_le_left _ _)

lemma endX_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) : 0 ≤ endX x ∧ endX x ≤ 2 := by
  unfold endX
  have h1 : 0 ≤ min 1 (max 0 (x - 1)) := le_min (by norm_num) (le_max_left _ _)
  have h2 : min 1 (max 0 (x - 1)) ≤ 1 := min_le_left _ _
  constructor
  · exact mul_nonneg hx0 h1
  · nlinarith

lemma xBase_zero_t (x : ℝ) : xBase x 0 = x := by
  unfold xBase targetX
  rw [if_pos (by norm_num)]
  simp [le_max_left]

lemma xBase_zero_x {t : ℝ} (ht : 0 ≤ t) : xBase 0 t = 0 := by
  unfold xBase targetX endX
  split_ifs
  · simp [min_eq_left (by linarith : (0 : ℝ) ≤ 3 * t)]
  · norm_num
  · norm_num

lemma xBase_of_ge_two {x t : ℝ} (hx : 2 ≤ x) (ht : 0 ≤ t) : xBase x t = x := by
  have htar : targetX x = x := by
    unfold targetX
    rw [min_eq_left (by linarith), max_eq_left hx]
  have hend : endX x = x := by
    unfold endX
    rw [max_eq_right (by linarith), min_eq_left (by linarith), mul_one]
  unfold xBase
  rw [htar, hend]
  split_ifs
  · exact min_eq_left (by linarith)
  · ring
  · rfl

lemma xBase_of_le_one_at_ge {x t : ℝ} (hx : x ≤ 1) (ht : 5 / 6 ≤ t) : xBase x t = 0 := by
  have hend : endX x = 0 := by
    unfold endX
    rw [max_eq_left (by linarith), min_eq_right (by norm_num), mul_zero]
  unfold xBase
  by_cases h1 : t ≤ 1 / 3
  · linarith
  · rw [if_neg h1]
    by_cases h2 : t ≤ 5 / 6
    · rw [if_pos h2]
      have ht_eq : t = 5 / 6 := le_antisymm h2 ht
      rw [ht_eq, hend]; ring
    · rw [if_neg h2, hend]

lemma xBase_bounds {x t : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ xBase x t ∧ xBase x t ≤ 2 := by
  have htar := targetX_bounds hx0 hx2
  have hend := endX_bounds hx0 hx2
  unfold xBase
  split_ifs with h1 h2
  · constructor
    · exact le_min htar.1 (by linarith)
    · exact le_trans (min_le_left _ _) htar.2
  · have hs0 : 0 ≤ 2 * (t - 1 / 3) := by linarith
    have hs1 : 2 * (t - 1 / 3) ≤ 1 := by linarith
    constructor <;> nlinarith
  · exact hend

lemma continuous_xBase : Continuous (fun p : ℝ × ℝ => xBase p.1 p.2) := by
  have htar : Continuous (fun p : ℝ × ℝ => targetX p.1) := by
    unfold targetX; fun_prop
  have hend : Continuous (fun p : ℝ × ℝ => endX p.1) := by
    unfold endX; fun_prop
  have hf1 : Continuous (fun p : ℝ × ℝ => min (targetX p.1) (p.1 + 3 * p.2)) := by
    fun_prop
  have hf2 : Continuous (fun p : ℝ × ℝ =>
      (1 - 2 * (p.2 - 1 / 3)) * targetX p.1 + (2 * (p.2 - 1 / 3)) * endX p.1) := by
    fun_prop
  have hf23 : Continuous (fun p : ℝ × ℝ =>
      if p.2 ≤ 5 / 6 then
        (1 - 2 * (p.2 - 1 / 3)) * targetX p.1 + (2 * (p.2 - 1 / 3)) * endX p.1
      else endX p.1) := by
    apply Continuous.if_le hf2 hend continuous_snd continuous_const
    intro p hp
    rw [hp]; ring
  have hfun : (fun p : ℝ × ℝ => xBase p.1 p.2) =
      fun p : ℝ × ℝ =>
        if p.2 ≤ 1 / 3 then min (targetX p.1) (p.1 + 3 * p.2)
        else if p.2 ≤ 5 / 6 then
          (1 - 2 * (p.2 - 1 / 3)) * targetX p.1 + (2 * (p.2 - 1 / 3)) * endX p.1
        else endX p.1 := rfl
  rw [hfun]
  apply Continuous.if_le hf1 hf23 continuous_snd continuous_const
  intro p hp
  rw [hp, if_pos (by norm_num)]
  have hle : targetX p.1 ≤ p.1 + 3 * (1 / 3) := by
    have := targetX_le_add_one p.1; linarith
  rw [min_eq_left hle]; ring

lemma xBase_lipschitz_t_le {x t₁ t₂ : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (h12 : t₁ ≤ t₂) : |xBase x t₁ - xBase x t₂| ≤ 4 * (t₂ - t₁) := by
  have htar := targetX_bounds hx0 hx2
  have hend := endX_bounds hx0 hx2
  have hseg1 : ∀ a b : ℝ, a ≤ b → b ≤ 1 / 3 → |xBase x a - xBase x b| ≤ 4 * (b - a) := by
    intro a b hab hb
    unfold xBase
    rw [if_pos (le_trans hab hb), if_pos hb]
    have hle1 : min (targetX x) (x + 3 * a) ≤ min (targetX x) (x + 3 * b) :=
      min_le_min_left _ (by linarith)
    have hle2 : min (targetX x) (x + 3 * b) ≤ min (targetX x) (x + 3 * a) + 3 * (b - a) := by
      rcases le_total (targetX x) (x + 3 * a) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h]
        exact le_trans (min_le_right _ _) (by linarith)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hseg2 : ∀ a b : ℝ, 1 / 3 ≤ a → a ≤ b → b ≤ 5 / 6 →
      |xBase x a - xBase x b| ≤ 4 * (b - a) := by
    intro a b ha hab hb
    have hval : ∀ t, 1 / 3 ≤ t → t ≤ 5 / 6 →
        xBase x t = (1 - 2 * (t - 1 / 3)) * targetX x + (2 * (t - 1 / 3)) * endX x := by
      intro t ht1 ht2
      unfold xBase
      by_cases ht' : t ≤ 1 / 3
      · have hteq : t = 1 / 3 := le_antisymm ht' ht1
        rw [if_pos ht', hteq]
        have := targetX_le_add_one x
        rw [min_eq_left (by linarith)]; ring
      · rw [if_neg ht', if_pos ht2]
    rw [hval a ha (le_trans hab hb), hval b (le_trans ha hab) hb]
    have hdiff : ((1 - 2 * (a - 1 / 3)) * targetX x + 2 * (a - 1 / 3) * endX x) -
        ((1 - 2 * (b - 1 / 3)) * targetX x + 2 * (b - 1 / 3) * endX x) =
        2 * (b - a) * (targetX x - endX x) := by ring
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (b - a))]
    have habs : |targetX x - endX x| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith
  have hseg3 : ∀ a b : ℝ, 5 / 6 ≤ a → a ≤ b → |xBase x a - xBase x b| ≤ 4 * (b - a) := by
    intro a b ha hab
    have hval : ∀ t, 5 / 6 ≤ t → xBase x t = endX x := by
      intro t ht
      unfold xBase
      rw [if_neg (by linarith)]
      by_cases ht' : t ≤ 5 / 6
      · rw [if_pos ht', le_antisymm ht' ht]; ring
      · rw [if_neg ht']
    rw [hval a ha, hval b (le_trans ha hab), sub_self, abs_zero]
    linarith
  by_cases h1 : t₂ ≤ 1 / 3
  · exact hseg1 t₁ t₂ h12 h1
  · by_cases h2 : t₁ ≤ 1 / 3
    · by_cases h3 : t₂ ≤ 5 / 6
      · calc |xBase x t₁ - xBase x t₂|
            ≤ |xBase x t₁ - xBase x (1 / 3)| + |xBase x (1 / 3) - xBase x t₂| := abs_sub_le _ _ _
          _ ≤ 4 * (1 / 3 - t₁) + 4 * (t₂ - 1 / 3) :=
            add_le_add (hseg1 t₁ (1 / 3) h2 le_rfl) (hseg2 (1 / 3) t₂ le_rfl (by linarith) h3)
          _ = 4 * (t₂ - t₁) := by ring
      · calc |xBase x t₁ - xBase x t₂|
            ≤ |xBase x t₁ - xBase x (1 / 3)| + |xBase x (1 / 3) - xBase x t₂| := abs_sub_le _ _ _
          _ ≤ |xBase x t₁ - xBase x (1 / 3)| +
              (|xBase x (1 / 3) - xBase x (5 / 6)| + |xBase x (5 / 6) - xBase x t₂|) :=
            add_le_add le_rfl (abs_sub_le _ _ _)
          _ ≤ 4 * (1 / 3 - t₁) + (4 * (5 / 6 - 1 / 3) + 4 * (t₂ - 5 / 6)) :=
            add_le_add (hseg1 t₁ (1 / 3) h2 le_rfl)
              (add_le_add (hseg2 (1 / 3) (5 / 6) le_rfl (by norm_num) le_rfl)
                (hseg3 (5 / 6) t₂ le_rfl (by linarith)))
          _ = 4 * (t₂ - t₁) := by ring
    · by_cases h3 : t₂ ≤ 5 / 6
      · exact hseg2 t₁ t₂ (by linarith) h12 h3
      · by_cases h4 : t₁ ≤ 5 / 6
        · calc |xBase x t₁ - xBase x t₂|
              ≤ |xBase x t₁ - xBase x (5 / 6)| + |xBase x (5 / 6) - xBase x t₂| := abs_sub_le _ _ _
            _ ≤ 4 * (5 / 6 - t₁) + 4 * (t₂ - 5 / 6) :=
              add_le_add (hseg2 t₁ (5 / 6) (by linarith) h4 le_rfl)
                (hseg3 (5 / 6) t₂ le_rfl (by linarith))
            _ = 4 * (t₂ - t₁) := by ring
        · exact hseg3 t₁ t₂ (by linarith) h12

lemma xBase_lipschitz_t {x t₁ t₂ : ℝ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    |xBase x t₁ - xBase x t₂| ≤ 4 * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h | h
  · have : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [this]
    exact xBase_lipschitz_t_le hx0 hx2 h
  · have : |t₁ - t₂| = t₁ - t₂ := abs_of_nonneg (by linarith)
    rw [this, abs_sub_comm]
    exact xBase_lipschitz_t_le hx0 hx2 h

-- Homotopy on a single hook m
noncomputable def HHook (m : ℕ) (p : ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  let b := hookB m
  let t0 := (b - p.1) / 3
  let y := p.2.1
  if t ≤ t0 then
    (p.1 + 3 * t, y, y / (m + 1 : ℝ))
  else if t ≤ t0 + y then
    (b, y - (t - t0), (y - (t - t0)) / (m + 1 : ℝ))
  else
    (xBase p.1 (t - y), 0, 0)

lemma hook_t0_bounds {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) :
    0 ≤ (hookB m - p.1) / 3 ∧ (hookB m - p.1) / 3 ≤ 1 / 3 := by
  have hx := hookSet_x_bounds hp
  have hb2 := hookB_le_two m
  have hb2a := hookB_le_two_mul_hookA m
  constructor
  · linarith
  · have hdiff : hookB m - p.1 ≤ 1 := by
      by_cases ha1 : hookA m ≤ 1
      · linarith
      · linarith
    linarith

lemma hook_xBase_at_t0 {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) :
    xBase p.1 ((hookB m - p.1) / 3) = hookB m := by
  have hx := hookSet_x_bounds hp
  have ht0 := hook_t0_bounds hp
  have hb2 := hookB_le_two m
  have hb2a := hookB_le_two_mul_hookA m
  unfold xBase
  rw [if_pos ht0.2]
  have h1 : p.1 + 3 * ((hookB m - p.1) / 3) = hookB m := by ring
  rw [h1]
  apply min_eq_right
  unfold targetX
  exact le_trans (le_min hb2 (by linarith)) (le_max_right _ _)

lemma HHook_mem_spaceSet {m : ℕ} {p : ℝ × ℝ × ℝ} (hp : p ∈ HookSet m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : HHook m p t ∈ SpaceSet := by
  have hx := hookSet_x_bounds hp
  have hy := hookSet_y_bounds hp
  have hb2 := hookB_le_two m
  have ha0 := hookA_pos m
  dsimp only [HHook]
  split_ifs with h1 h2
  · right
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    rcases hp with hv | hh
    · left
      have ht_zero : t = 0 := by linarith [hv.1]
      rw [ht_zero, mul_zero, add_zero]
      exact ⟨hv.1, hv.2.1, hv.2.2.1, rfl⟩
    · right
      refine ⟨by linarith [hh.1], by linarith, hh.2.2.1, by rw [hh.2.2.1]⟩
  · right
    refine Set.mem_iUnion.mpr ⟨m, Or.inl ?_⟩
    refine ⟨rfl, by linarith, by linarith, rfl⟩
  · left; left
    have hx0 : 0 ≤ p.1 := le_trans (le_of_lt ha0) hx.1
    have hx2 : p.1 ≤ 2 := le_trans hx.2 hb2
    have hty0 : 0 ≤ t - p.2.1 := by linarith [hook_t0_bounds hp]
    have hty1 : t - p.2.1 ≤ 1 := by linarith
    have hxb := xBase_bounds hx0 hx2 hty0 hty1
    exact ⟨hxb.1, hxb.2, rfl, rfl⟩

lemma continuousOn_HHook (m : ℕ) :
    ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ => HHook m q.1 q.2)
      (HookSet m ×ˢ Set.univ) := by
  let b := hookB m
  let t0 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ := fun q => (b - q.1.1) / 3
  let f1 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ :=
    fun q => (q.1.1 + 3 * q.2, q.1.2.1, q.1.2.1 / (m + 1 : ℝ))
  let f2 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ :=
    fun q => (b, q.1.2.1 - (q.2 - t0 q), (q.1.2.1 - (q.2 - t0 q)) / (m + 1 : ℝ))
  let f3 : ((ℝ × ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ :=
    fun q => (xBase q.1.1 (q.2 - q.1.2.1), 0, 0)
  have hf1 : Continuous f1 := by dsimp [f1]; fun_prop
  have hf2 : Continuous f2 := by dsimp [f2, t0]; fun_prop
  have hf3 : Continuous f3 := by
    dsimp [f3]
    have hxb : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => xBase q.1.1 (q.2 - q.1.2.1)) :=
      continuous_xBase.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (continuous_snd.sub (continuous_fst.comp (continuous_snd.comp continuous_fst))))
    exact Continuous.prodMk hxb (Continuous.prodMk continuous_const continuous_const)
  have ht0_cont : Continuous t0 := by dsimp [t0]; fun_prop
  have ht0y_cont : Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => t0 q + q.1.2.1) :=
    ht0_cont.add (continuous_fst.comp (continuous_snd.comp continuous_fst))
  let S := HookSet m ×ˢ (Set.univ : Set ℝ)
  have hf23 : ContinuousOn (fun q => if q.2 ≤ t0 q + q.1.2.1 then f2 q else f3 q) S := by
    intro q hq
    by_cases hlt : q.2 < t0 q + q.1.2.1
    · have hopen : IsOpen { r : (ℝ × ℝ × ℝ) × ℝ | r.2 < t0 r + r.1.2.1 } :=
        isOpen_lt continuous_snd ht0y_cont
      have hmem : q ∈ { r : (ℝ × ℝ × ℝ) × ℝ | r.2 < t0 r + r.1.2.1 } := hlt
      exact (hf2.continuousWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) fun r hr =>
          if_pos (le_of_lt hr))
        (if_pos (le_of_lt hlt))
    · by_cases hgt : t0 q + q.1.2.1 < q.2
      · have hopen : IsOpen { r : (ℝ × ℝ × ℝ) × ℝ | t0 r + r.1.2.1 < r.2 } :=
          isOpen_lt ht0y_cont continuous_snd
        have hmem : q ∈ { r : (ℝ × ℝ × ℝ) × ℝ | t0 r + r.1.2.1 < r.2 } := hgt
        exact (hf3.continuousWithinAt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem)) fun r hr =>
            if_neg (not_le_of_gt hr))
          (if_neg (not_le_of_gt hgt))
      · have heq : q.2 = t0 q + q.1.2.1 := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        have hval : f2 q = f3 q := by
          dsimp [f2, f3]
          have hsub1 : q.1.2.1 - (q.2 - t0 q) = 0 := by linarith
          have hsub2 : q.2 - q.1.2.1 = t0 q := by linarith
          rw [hsub1, zero_div, hsub2]
          ext
          · exact (hook_xBase_at_t0 hq.1).symm
          · rfl
          · rfl
        rw [ContinuousWithinAt, if_pos (le_of_eq heq)]
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hf2_ev := (Metric.tendsto_nhds.mp ((hf2.continuousAt (x := q)).tendsto)) ε hε
        have hf3_ev := (Metric.tendsto_nhds.mp ((hf3.continuousAt (x := q)).tendsto)) ε hε
        filter_upwards [nhdsWithin_le_nhds hf2_ev, nhdsWithin_le_nhds hf3_ev] with r hr2 hr3
        split_ifs
        · exact hr2
        · rwa [hval]
  intro q hq
  by_cases hlt : q.2 < t0 q
  · have hopen : IsOpen { r : (ℝ × ℝ × ℝ) × ℝ | r.2 < t0 r } :=
      isOpen_lt continuous_snd ht0_cont
    exact (hf1.continuousWithinAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hlt)) fun r hr =>
        if_pos (le_of_lt hr))
      (if_pos (le_of_lt hlt))
  · by_cases hgt : t0 q < q.2
    · have hopen : IsOpen { r : (ℝ × ℝ × ℝ) × ℝ | t0 r < r.2 } :=
        isOpen_lt ht0_cont continuous_snd
      exact (hf23 q hq).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds hgt)) fun r hr =>
          if_neg (not_le_of_gt hr))
        (if_neg (not_le_of_gt hgt))
    · have heq : q.2 = t0 q := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hval : f1 q = (if q.2 ≤ t0 q + q.1.2.1 then f2 q else f3 q) := by
        have hy0 := (hookSet_y_bounds hq.1).1
        rw [if_pos (by linarith)]
        dsimp [f1, f2, t0]
        rw [heq]; dsimp [t0]
        ext <;> ring
      rw [ContinuousWithinAt]
      change Filter.Tendsto (fun r => if r.2 ≤ t0 r then f1 r else
          if r.2 ≤ t0 r + r.1.2.1 then f2 r else f3 r) (𝓝[S] q)
          (𝓝 (if q.2 ≤ t0 q then f1 q else if q.2 ≤ t0 q + q.1.2.1 then f2 q else f3 q))
      rw [if_pos (le_of_eq heq), Metric.tendsto_nhds]
      intro ε hε
      have hf1_ev := (Metric.tendsto_nhds.mp ((hf1.continuousAt (x := q)).tendsto)) ε hε
      have hf23_ev := (Metric.tendsto_nhds.mp (hf23 q hq)) ε hε
      filter_upwards [nhdsWithin_le_nhds hf1_ev, hf23_ev] with r hr1 hr23
      by_cases h : r.2 ≤ t0 r
      · rw [if_pos h]; exact hr1
      · rw [if_neg h, hval]; exact hr23

-- Full homotopy H0 on X0
noncomputable def H0Val (p : X0) (t : I) : ℝ × ℝ × ℝ :=
  if hy : 0 < p.1.2.1 then
    HHook (Classical.choose (mem_hook_of_y_pos p hy)) p.1 (t : ℝ)
  else
    (xBase p.1.1 (t : ℝ), 0, 0)

lemma H0Val_eq_HHook {m : ℕ} (p : X0) (hm : p.1 ∈ HookSet m) (hy : 0 < p.1.2.1) (t : I) :
    H0Val p t = HHook m p.1 (t : ℝ) := by
  unfold H0Val
  rw [dif_pos hy]
  have hch := Classical.choose_spec (mem_hook_of_y_pos p hy)
  rw [hook_unique hch hm hy]

lemma H0Val_mem (p : X0) (t : I) : H0Val p t ∈ SpaceSet := by
  unfold H0Val
  split_ifs with hy
  · exact HHook_mem_spaceSet (Classical.choose_spec (mem_hook_of_y_pos p hy)) t.2.1 t.2.2
  · have hy0 : p.1.2.1 = 0 := le_antisymm (not_lt.mp hy) (spaceSet_nonneg p).2.1
    rcases p.2 with (h | h) | h
    · left; left
      have hxb := xBase_bounds h.1 h.2.1 t.2.1 t.2.2
      exact ⟨hxb.1, hxb.2, rfl, rfl⟩
    · left; right
      rcases h with ⟨k, hk⟩
      have hx2 : 2 ≤ p.1.1 := by
        rw [hk]; dsimp; linarith [show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity]
      rw [xBase_of_ge_two hx2 t.2.1]
      exact ⟨k, by rw [hk]⟩
    · rcases Set.mem_iUnion.mp h with ⟨m, hm⟩
      have hp := hook_inter_y_zero hm hy0
      left; left
      have hx0 : 0 ≤ p.1.1 := (spaceSet_nonneg p).1
      have hx2 : p.1.1 ≤ 2 := by rw [hp]; exact hookB_le_two m
      have hxb := xBase_bounds hx0 hx2 t.2.1 t.2.2
      exact ⟨hxb.1, hxb.2, rfl, rfl⟩

lemma H0Val_dist_xBase (p : X0) (t : I) :
    |(H0Val p t).1 - xBase p.1.1 (t : ℝ)| ≤ 4 * p.1.2.1 ∧
      |(H0Val p t).2.1| ≤ p.1.2.1 ∧
      |(H0Val p t).2.2| ≤ p.1.2.1 := by
  unfold H0Val
  split_ifs with hy
  · set m := Classical.choose (mem_hook_of_y_pos p hy)
    have hm : p.1 ∈ HookSet m := Classical.choose_spec (mem_hook_of_y_pos p hy)
    have hx := hookSet_x_bounds hm
    have hx0 : 0 ≤ p.1.1 := le_trans (le_of_lt (hookA_pos m)) hx.1
    have hx2 : p.1.1 ≤ 2 := le_trans hx.2 (hookB_le_two m)
    have ht0 := hook_t0_bounds hm
    have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
    dsimp only [HHook]
    split_ifs with h1 h2
    · have hxb : xBase p.1.1 (t : ℝ) = p.1.1 + 3 * (t : ℝ) := by
        unfold xBase
        rw [if_pos (le_trans h1 ht0.2)]
        apply min_eq_right
        have hle1 : p.1.1 + 3 * (t : ℝ) ≤ hookB m := by linarith
        have hle2 : hookB m ≤ targetX p.1.1 := by
          unfold targetX
          exact le_trans (le_min (hookB_le_two m) (by linarith [hookB_le_two_mul_hookA m]))
            (le_max_right _ _)
        linarith
      rw [hxb, sub_self, abs_zero]
      refine ⟨by linarith, by rw [abs_of_pos hy], ?_⟩
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self (le_of_lt hy) hm1
    · have hxb0 := hook_xBase_at_t0 hm
      have hlip := xBase_lipschitz_t hx0 hx2 (t₁ := (hookB m - p.1.1) / 3) (t₂ := (t : ℝ))
      rw [hxb0] at hlip
      have habs : |(hookB m - p.1.1) / 3 - (t : ℝ)| ≤ p.1.2.1 := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      have hy'0 : 0 ≤ p.1.2.1 - ((t : ℝ) - (hookB m - p.1.1) / 3) := by linarith
      have hy'le : p.1.2.1 - ((t : ℝ) - (hookB m - p.1.1) / 3) ≤ p.1.2.1 := by linarith
      refine ⟨by linarith, by rw [abs_of_nonneg hy'0]; exact hy'le, ?_⟩
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (div_le_self hy'0 hm1) hy'le
    · have hlip := xBase_lipschitz_t hx0 hx2 (t₁ := (t : ℝ) - p.1.2.1) (t₂ := (t : ℝ))
      have habs : |(t : ℝ) - p.1.2.1 - (t : ℝ)| = p.1.2.1 := by
        have : (t : ℝ) - p.1.2.1 - (t : ℝ) = -p.1.2.1 := by ring
        rw [this, abs_neg, abs_of_pos hy]
      rw [habs] at hlip
      exact ⟨hlip, by simp [le_of_lt hy], by simp [le_of_lt hy]⟩
  · have hy0 : 0 ≤ p.1.2.1 := (spaceSet_nonneg p).2.1
    simp [hy0]

lemma continuous_H0Val : Continuous (fun q : X0 × I => H0Val q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨p, t⟩
  by_cases hy : 0 < p.1.2.1
  · obtain ⟨m, hm⟩ := mem_hook_of_y_pos p hy
    let U : Set (X0 × I) := { q : X0 | q.1 ∈ HookSet m ∧ 0 < q.1.2.1 } ×ˢ Set.univ
    have hU_open : IsOpen U := (isOpen_hook_pos m).prod isOpen_univ
    have hU_mem : (p, t) ∈ U := ⟨⟨hm, hy⟩, trivial⟩
    have hcont_at : ContinuousAt (fun q : X0 × I => HHook m q.1.1 (q.2 : ℝ)) (p, t) := by
      have h1 : Continuous (fun q : X0 × I => (q.1.1, (q.2 : ℝ))) :=
        Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
          (continuous_subtype_val.comp continuous_snd)
      have h2 := (continuousOn_HHook m) (p.1, (t : ℝ)) ⟨hm, trivial⟩
      have hmaps : Set.MapsTo (fun q : X0 × I => (q.1.1, (q.2 : ℝ))) U (HookSet m ×ˢ Set.univ) :=
        fun q hq => ⟨hq.1.1, trivial⟩
      have hcw : ContinuousWithinAt
          ((fun r : (ℝ × ℝ × ℝ) × ℝ => HHook m r.1 r.2) ∘ (fun q : X0 × I => (q.1.1, (q.2 : ℝ))))
          U (p, t) :=
        ContinuousWithinAt.comp
          (f := fun q : X0 × I => (q.1.1, (q.2 : ℝ)))
          (g := fun r : (ℝ × ℝ × ℝ) × ℝ => HHook m r.1 r.2)
          h2 h1.continuousWithinAt hmaps
      exact hcw.continuousAt (hU_open.mem_nhds hU_mem)
    exact hcont_at.congr (Filter.eventually_of_mem (hU_open.mem_nhds hU_mem) fun q hq =>
      (H0Val_eq_HHook q.1 hq.1.1 hq.1.2 q.2).symm)
  · have hy0 : p.1.2.1 = 0 := le_antisymm (not_lt.mp hy) (spaceSet_nonneg p).2.1
    have hval : H0Val p t = (xBase p.1.1 (t : ℝ), 0, 0) := by
      unfold H0Val; rw [dif_neg hy]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro ε hε
    have hxb_cont : Continuous (fun q : X0 × I => xBase q.1.1.1 (q.2 : ℝ)) :=
      continuous_xBase.comp (Continuous.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd))
    have hy_cont : Continuous (fun q : X0 × I => q.1.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
    have h1 := (Metric.tendsto_nhds.mp ((hxb_cont.continuousAt (x := (p, t))).tendsto)) (ε / 2) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp ((hy_cont.continuousAt (x := (p, t))).tendsto)) (ε / 8) (by linarith)
    filter_upwards [h1, h2] with q hq1 hq2
    have hq1' : |xBase q.1.1.1 (q.2 : ℝ) - xBase p.1.1 (t : ℝ)| < ε / 2 := by
      rwa [Real.dist_eq] at hq1
    have hq2' : q.1.1.2.1 < ε / 8 := by
      rw [hy0, Real.dist_eq, sub_zero, abs_of_nonneg (spaceSet_nonneg q.1).2.1] at hq2
      exact hq2
    have hbd := H0Val_dist_xBase q.1 q.2
    have hd1 : dist (H0Val q.1 q.2).1 (xBase p.1.1 (t : ℝ)) < ε := by
      rw [Real.dist_eq]
      calc |(H0Val q.1 q.2).1 - xBase p.1.1 (t : ℝ)|
          ≤ |(H0Val q.1 q.2).1 - xBase q.1.1.1 (q.2 : ℝ)| +
            |xBase q.1.1.1 (q.2 : ℝ) - xBase p.1.1 (t : ℝ)| := abs_sub_le _ _ _
        _ < 4 * (ε / 8) + ε / 2 := by linarith [hbd.1]
        _ = ε := by ring
    have hd2 : dist (H0Val q.1 q.2).2.1 0 < ε := by
      rw [Real.dist_eq, sub_zero]; linarith [hbd.2.1]
    have hd3 : dist (H0Val q.1 q.2).2.2 0 < ε := by
      rw [Real.dist_eq, sub_zero]; linarith [hbd.2.2]
    exact max_lt hd1 (max_lt hd2 hd3)

def a0 : X0 := ⟨(0, 0, 0), Or.inl (Or.inl ⟨le_rfl, by norm_num, rfl, rfl⟩)⟩

noncomputable def φ0 : C(X0, I) where
  toFun p := ⟨min 1 (p.1.1 + p.1.2.1),
    ⟨le_min (by norm_num) (add_nonneg (spaceSet_nonneg p).1 (spaceSet_nonneg p).2.1),
     min_le_left _ _⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun p : X0 => p.1.1) := continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun p : X0 => p.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    exact continuous_const.min (h1.add h2)

noncomputable def H0 : C(X0 × I, X0) where
  toFun q := ⟨H0Val q.1 q.2, H0Val_mem q.1 q.2⟩
  continuous_toFun := continuous_H0Val.subtype_mk _

lemma isNDRData_X0 : IsNDRData ({a0} : Set X0) φ0 H0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Set.mem_singleton_iff, Set.mem_preimage]
    constructor
    · intro hp
      subst hp
      apply Subtype.ext
      change min (1 : ℝ) (0 + 0) = 0
      norm_num
    · intro hp
      have h0 : min (1 : ℝ) (p.1.1 + p.1.2.1) = 0 := congrArg Subtype.val hp
      have hnn := spaceSet_nonneg p
      have hsum : p.1.1 + p.1.2.1 = 0 := by
        by_contra hne
        have hpos : 0 < p.1.1 + p.1.2.1 := lt_of_le_of_ne (add_nonneg hnn.1 hnn.2.1) (Ne.symm hne)
        have : 0 < min (1 : ℝ) (p.1.1 + p.1.2.1) := lt_min (by norm_num) hpos
        linarith
      have hx : p.1.1 = 0 := by linarith
      have hy : p.1.2.1 = 0 := by linarith
      have hz : p.1.2.2 = 0 := spaceSet_z_zero_of_y_zero p hy
      apply Subtype.ext
      ext
      · exact hx
      · exact hy
      · exact hz
  · intro p
    apply Subtype.ext
    change H0Val p 0 = p.1
    unfold H0Val
    split_ifs with hy
    · set m := Classical.choose (mem_hook_of_y_pos p hy)
      have hm := Classical.choose_spec (mem_hook_of_y_pos p hy)
      dsimp only [HHook]
      rw [if_pos (by change (0 : ℝ) ≤ _; exact (hook_t0_bounds hm).1)]
      ext
      · change p.1.1 + 3 * (0 : ℝ) = p.1.1; ring
      · rfl
      · exact (hookSet_z hm).symm
    · have hy0 : p.1.2.1 = 0 := le_antisymm (not_lt.mp hy) (spaceSet_nonneg p).2.1
      have hz0 : p.1.2.2 = 0 := spaceSet_z_zero_of_y_zero p hy0
      change (xBase p.1.1 0, 0, 0) = p.1
      rw [xBase_zero_t]
      ext <;> simp [hy0, hz0]
  · intro a ha t
    rw [Set.mem_singleton_iff] at ha
    subst ha
    apply Subtype.ext
    change H0Val a0 t = (0, 0, 0)
    dsimp only [H0Val, a0]
    rw [dif_neg (by norm_num : ¬ (0 : ℝ) < 0)]
    rw [xBase_zero_x t.2.1]
  · intro p hp
    rw [Set.mem_singleton_iff]
    have hlt : min (1 : ℝ) (p.1.1 + p.1.2.1) < 1 := hp
    have hsum : p.1.1 + p.1.2.1 < 1 := by
      by_contra hge
      rw [min_eq_left (not_lt.mp hge)] at hlt
      exact lt_irrefl 1 hlt
    have hnn := spaceSet_nonneg p
    have hx1 : p.1.1 ≤ 1 := by linarith
    apply Subtype.ext
    change H0Val p 1 = (0, 0, 0)
    unfold H0Val
    split_ifs with hy
    · set m := Classical.choose (mem_hook_of_y_pos p hy)
      have hm := Classical.choose_spec (mem_hook_of_y_pos p hy)
      have ht0 := hook_t0_bounds hm
      have hy_le : p.1.2.1 ≤ 1 / 6 := le_trans (hookSet_y_bounds hm).2 (hookH_le m)
      unfold HHook
      rw [if_neg (by change ¬ (1 : ℝ) ≤ _; linarith)]
      rw [if_neg (by change ¬ (1 : ℝ) ≤ _; linarith)]
      rw [xBase_of_le_one_at_ge hx1 (by change 5 / 6 ≤ (1 : ℝ) - p.1.2.1; linarith)]
    · rw [xBase_of_le_one_at_ge hx1 (by change (5 / 6 : ℝ) ≤ 1; norm_num)]

-- No strong NDR data exists on (X0, {a0})
lemma no_path_avoiding_cut {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) {m : ℕ}
    (hrm : r ≤ hookB m) (p : X0) (hp : p.1 ∈ HookSet m ∧ 0 < p.1.2.1)
    (γ : C(I, X0)) (hγ0 : γ 0 = p) (hγ1 : γ 1 = a0)
    (havoid : ∀ t : I, (γ t).1 ≠ (r, 0, 0)) : False := by
  let C : Set X0 := { q : X0 | (q.1.2.1 = 0 ∧ r < q.1.1) ∨
    (∃ j : ℕ, r ≤ hookB j ∧ q.1 ∈ HookSet j ∧ 0 < q.1.2.1) }
  have hC_open : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    rcases hq with ⟨hqy, hqx⟩ | ⟨j, hjb, hqj, hqy⟩
    · refine ⟨{ u : X0 | r < u.1.1 }, ?_, isOpen_lt continuous_const
        (continuous_fst.comp continuous_subtype_val), hqx⟩
      intro u hu
      by_cases huy : 0 < u.1.2.1
      · obtain ⟨j, huj⟩ := mem_hook_of_y_pos u huy
        right
        exact ⟨j, le_trans (le_of_lt hu) (hookSet_x_bounds huj).2, huj, huy⟩
      · left
        exact ⟨le_antisymm (not_lt.mp huy) (spaceSet_nonneg u).2.1, hu⟩
    · refine ⟨{ u : X0 | u.1 ∈ HookSet j ∧ 0 < u.1.2.1 }, ?_, isOpen_hook_pos j, ⟨hqj, hqy⟩⟩
      intro u hu
      exact Or.inr ⟨j, hjb, hu.1, hu.2⟩
  let T : Set ℝ := { t : ℝ | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∈ C }
  let K : Set ℝ := { t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∉ C }
  have hK_nonempty : K.Nonempty := by
    refine ⟨1, ⟨by norm_num, le_rfl⟩, fun ht hmem => ?_⟩
    have h1 : γ ⟨1, ht⟩ = a0 := hγ1
    rw [h1] at hmem
    rcases hmem with ⟨_, hlt⟩ | ⟨_, _, _, hpos⟩
    · change r < 0 at hlt; linarith
    · change (0 : ℝ) < 0 at hpos; linarith
  have hK_bdd : BddBelow K := ⟨0, fun _ ht => ht.1.1⟩
  have hK_closed : IsClosed K := by
    have hC_pre : IsClosed { t : I | γ t ∉ C } := (hC_open.preimage γ.continuous).isClosed_compl
    have heq : K = Subtype.val '' { t : I | γ t ∉ C } := by
      ext t
      constructor
      · intro ⟨ht, hnt⟩
        exact ⟨⟨t, ht⟩, hnt ht, rfl⟩
      · rintro ⟨⟨s, hs⟩, hns, rfl⟩
        exact ⟨hs, fun _ => hns⟩
    rw [heq]
    exact ((isCompact_univ.of_isClosed_subset hC_pre (Set.subset_univ _)).image
      continuous_subtype_val).isClosed
  let tstar := sInf K
  have htstar_mem : tstar ∈ K := hK_closed.csInf_mem hK_nonempty hK_bdd
  have htstar_I : tstar ∈ Set.Icc (0 : ℝ) 1 := htstar_mem.1
  have h0_mem_C : γ 0 ∈ C := by
    rw [hγ0]
    exact Or.inr ⟨m, hrm, hp.1, hp.2⟩
  have htstar_pos : 0 < tstar := by
    rcases eq_or_lt_of_le htstar_I.1 with h0 | hpos
    · exfalso
      exact htstar_mem.2 htstar_I (by convert h0_mem_C using 2; exact Subtype.ext h0.symm)
    · exact hpos
  have hlt_in_C : ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) → t < tstar → γ ⟨t, ht⟩ ∈ C := by
    intro t ht hlt
    by_contra hnot
    have htK : t ∈ K := ⟨ht, fun _ => hnot⟩
    have := csInf_le hK_bdd htK
    linarith
  have hx_lt_r : (γ ⟨tstar, htstar_I⟩).1.1 < r := by
    by_contra hge
    have hge' : r ≤ (γ ⟨tstar, htstar_I⟩).1.1 := not_lt.mp hge
    rcases eq_or_lt_of_le hge' with heq | hgt
    · by_cases hy : 0 < (γ ⟨tstar, htstar_I⟩).1.2.1
      · obtain ⟨j, hj⟩ := mem_hook_of_y_pos (γ ⟨tstar, htstar_I⟩) hy
        have hjb : r ≤ hookB j := by linarith [(hookSet_x_bounds hj).2]
        exact htstar_mem.2 htstar_I (Or.inr ⟨j, hjb, hj, hy⟩)
      · have hy0 : (γ ⟨tstar, htstar_I⟩).1.2.1 = 0 :=
          le_antisymm (not_lt.mp hy) (spaceSet_nonneg _).2.1
        have hz0 : (γ ⟨tstar, htstar_I⟩).1.2.2 = 0 := spaceSet_z_zero_of_y_zero _ hy0
        apply havoid ⟨tstar, htstar_I⟩
        ext
        · exact heq.symm
        · exact hy0
        · exact hz0
    · by_cases hy : 0 < (γ ⟨tstar, htstar_I⟩).1.2.1
      · obtain ⟨j, hj⟩ := mem_hook_of_y_pos (γ ⟨tstar, htstar_I⟩) hy
        have hjb : r ≤ hookB j := le_trans (le_of_lt hgt) (hookSet_x_bounds hj).2
        exact htstar_mem.2 htstar_I (Or.inr ⟨j, hjb, hj, hy⟩)
      · have hy0 : (γ ⟨tstar, htstar_I⟩).1.2.1 = 0 :=
          le_antisymm (not_lt.mp hy) (spaceSet_nonneg _).2.1
        exact htstar_mem.2 htstar_I (Or.inl ⟨hy0, hgt⟩)
  have hcont_x : Continuous (fun t : I => (γ t).1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  have hev := (isOpen_lt hcont_x continuous_const).mem_nhds hx_lt_r
  rw [Metric.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let t0 := max 0 (tstar - δ / 2)
  have ht0_lt : t0 < tstar := max_lt htstar_pos (by linarith)
  have ht0_I : t0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, le_trans (le_of_lt ht0_lt) htstar_I.2⟩
  have hx_on_Icc : ∀ t : ℝ, (ht : t ∈ Set.Icc (0 : ℝ) 1) → t0 ≤ t → t ≤ tstar →
      (γ ⟨t, ht⟩).1.1 < r := by
    intro t ht h1 h2
    apply hball
    change dist (⟨t, ht⟩ : I) ⟨tstar, htstar_I⟩ < δ
    change |t - tstar| < δ
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have : tstar - δ / 2 ≤ t0 := le_max_right _ _
    linarith
  have ht0_in_C : γ ⟨t0, ht0_I⟩ ∈ C := hlt_in_C t0 ht0_I ht0_lt
  have ht0_x_lt : (γ ⟨t0, ht0_I⟩).1.1 < r := hx_on_Icc t0 ht0_I le_rfl (le_of_lt ht0_lt)
  obtain ⟨j, hjb, hj_mem, hj_y⟩ : ∃ j : ℕ, r ≤ hookB j ∧
      (γ ⟨t0, ht0_I⟩).1 ∈ HookSet j ∧ 0 < (γ ⟨t0, ht0_I⟩).1.2.1 := by
    rcases ht0_in_C with ⟨_, hgt⟩ | h
    · linarith
    · exact h
  let Hj : Set X0 := { q : X0 | q.1 ∈ HookSet j ∧ 0 < q.1.2.1 }
  let L : Set ℝ := { t : ℝ | t ∈ Set.Icc t0 tstar ∧
    ∀ ht : t ∈ Set.Icc (0 : ℝ) 1, γ ⟨t, ht⟩ ∉ Hj }
  have hL_nonempty : L.Nonempty := by
    refine ⟨tstar, ⟨le_of_lt ht0_lt, le_rfl⟩, fun ht hmem => ?_⟩
    exact htstar_mem.2 ht (Or.inr ⟨j, hjb, hmem.1, hmem.2⟩)
  have hL_bdd : BddBelow L := ⟨t0, fun _ ht => ht.1.1⟩
  have hL_closed : IsClosed L := by
    have hHj_pre : IsClosed { t : I | (t : ℝ) ∈ Set.Icc t0 tstar ∧ γ t ∉ Hj } :=
      (isClosed_Icc.preimage continuous_subtype_val).inter
        ((isOpen_hook_pos j).preimage γ.continuous).isClosed_compl
    have heq : L = Subtype.val '' { t : I | (t : ℝ) ∈ Set.Icc t0 tstar ∧ γ t ∉ Hj } := by
      ext t
      constructor
      · intro ⟨⟨h1, h2⟩, hnt⟩
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht0_I.1 h1, le_trans h2 htstar_I.2⟩
        exact ⟨⟨t, htI⟩, ⟨⟨h1, h2⟩, hnt htI⟩, rfl⟩
      · rintro ⟨⟨s, hs⟩, ⟨h1, hns⟩, rfl⟩
        exact ⟨h1, fun _ => hns⟩
    rw [heq]
    exact (isCompact_univ.of_isClosed_subset hHj_pre (Set.subset_univ _)).image
      continuous_subtype_val |>.isClosed
  let t' := sInf L
  have ht'_mem : t' ∈ L := hL_closed.csInf_mem hL_nonempty hL_bdd
  have ht'_I : t' ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans ht0_I.1 ht'_mem.1.1, le_trans ht'_mem.1.2 htstar_I.2⟩
  have ht'_gt : t0 < t' := by
    rcases eq_or_lt_of_le ht'_mem.1.1 with h0 | hpos
    · exfalso
      have heq : (⟨t', ht'_I⟩ : I) = ⟨t0, ht0_I⟩ := Subtype.ext h0.symm
      exact ht'_mem.2 ht'_I (by rw [heq]; exact ⟨hj_mem, hj_y⟩)
    · exact hpos
  have ht'_in_hook : (γ ⟨t', ht'_I⟩).1 ∈ HookSet j := by
    have hclosed : IsClosed { t : I | (γ t).1 ∈ HookSet j } :=
      (isClosed_hookSet j).preimage (continuous_subtype_val.comp γ.continuous)
    have hlim_seq : Filter.Tendsto
        (fun n : ℕ => (⟨max t0 (t' - (t' - t0) / (n + 2 : ℝ)), by
          have h1 : t0 ≤ max t0 (t' - (t' - t0) / (n + 2 : ℝ)) := le_max_left _ _
          have h2 : max t0 (t' - (t' - t0) / (n + 2 : ℝ)) ≤ t' :=
            max_le (le_of_lt ht'_gt) (by
              have : 0 < (t' - t0) / (n + 2 : ℝ) := by positivity
              linarith)
          exact ⟨le_trans ht0_I.1 h1, le_trans h2 ht'_I.2⟩⟩ : I))
        Filter.atTop (𝓝 ⟨t', ht'_I⟩) := by
      rw [tendsto_subtype_rng]
      have hlim : Filter.Tendsto (fun n : ℕ => t' - (t' - t0) / (n + 2 : ℝ))
          Filter.atTop (𝓝 (t' - 0)) := by
        apply tendsto_const_nhds.sub
        have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
      rw [sub_zero] at hlim
      have hmax := (tendsto_const_nhds (x := t0)).max hlim
      rwa [max_eq_right (le_of_lt ht'_gt)] at hmax
    apply hclosed.mem_of_tendsto hlim_seq
    refine Filter.Eventually.of_forall fun n => ?_
    have hlt : max t0 (t' - (t' - t0) / (n + 2 : ℝ)) < t' := by
      apply max_lt ht'_gt
      have : 0 < (t' - t0) / (n + 2 : ℝ) := by positivity
      linarith
    by_contra hnot
    have hnotHj : γ ⟨max t0 (t' - (t' - t0) / (n + 2 : ℝ)), _⟩ ∉ Hj :=
      fun h => hnot h.1
    have hmemL : max t0 (t' - (t' - t0) / (n + 2 : ℝ)) ∈ L :=
      ⟨⟨le_max_left _ _, le_trans (le_of_lt hlt) ht'_mem.1.2⟩, fun _ => hnotHj⟩
    have := csInf_le hL_bdd hmemL
    linarith
  have ht'_y0 : (γ ⟨t', ht'_I⟩).1.2.1 = 0 := by
    by_contra hne
    have hpos : 0 < (γ ⟨t', ht'_I⟩).1.2.1 :=
      lt_of_le_of_ne (spaceSet_nonneg _).2.1 (Ne.symm hne)
    exact ht'_mem.2 ht'_I ⟨ht'_in_hook, hpos⟩
  have ht'_eq := hook_inter_y_zero ht'_in_hook ht'_y0
  have ht'_x : (γ ⟨t', ht'_I⟩).1.1 = hookB j := by rw [ht'_eq]
  have ht'_x_lt : (γ ⟨t', ht'_I⟩).1.1 < r :=
    hx_on_Icc t' ht'_I ht'_mem.1.1 ht'_mem.1.2
  linarith

lemma no_strong_NDR_X0 :
    ¬ ∃ (φ : C(X0, I)) (H : C(X0 × I, X0)),
      IsNDRData ({a0} : Set X0) φ H ∧ ∀ (x : X0) (t : I), φ x < 1 → φ (H (x, t)) < 1 := by
  rintro ⟨φ, H, ⟨hA, hH0, hHa, hH1⟩, hstrong⟩
  let U : Set X0 := { p : X0 | φ p < 1 }
  have hU_open : IsOpen U := isOpen_lt φ.continuous continuous_const
  have ha0_U : a0 ∈ U := by
    have : φ a0 = 0 := by
      have h : a0 ∈ ({a0} : Set X0) := Set.mem_singleton a0
      rw [hA] at h
      exact h
    change (φ a0 : ℝ) < 1
    rw [this]; norm_num
  -- Check if (2, 0, 0) ∈ U
  let p2 : X0 := ⟨(2, 0, 0), Or.inl (Or.inl ⟨by norm_num, le_rfl, rfl, rfl⟩)⟩
  by_cases hp2 : p2 ∈ U
  · have hev := hU_open.mem_nhds hp2
    rw [Metric.mem_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    let zk : X0 := ⟨(2 + 1 / (k + 1 : ℝ), 0, 0), Or.inl (Or.inr ⟨k, rfl⟩)⟩
    have hzk_U : zk ∈ U := by
      apply hball
      change dist zk.1 p2.1 < ε
      have h1 : dist zk.1.1 p2.1.1 < ε := by
        change |(2 + 1 / (k + 1 : ℝ)) - 2| < ε
        have : (2 + 1 / (k + 1 : ℝ)) - 2 = 1 / (k + 1 : ℝ) := by ring
        rw [this, abs_of_pos (by positivity)]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k + 1 : ℝ))]
        have h1' := (div_lt_iff₀ hε).mp hk
        linarith
      have h2 : dist zk.1.2 p2.1.2 < ε := by
        change max (dist (0 : ℝ) 0) (dist (0 : ℝ) 0) < ε
        simpa using hε
      exact max_lt h1 h2
    -- Path from zk to a0 in X0 contradicts {zk} clopen
    let γ : C(I, X0) := ⟨fun t => H (zk, t), H.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
    have hopen : IsOpen (γ ⁻¹' {zk}) := (isOpen_iso_singleton k zk rfl).preimage γ.continuous
    have hclosed : IsClosed (γ ⁻¹' {zk}) := isClosed_singleton.preimage γ.continuous
    have h0 : (0 : I) ∈ γ ⁻¹' {zk} := by
      change H (zk, 0) = zk; exact hH0 zk
    have huniv : γ ⁻¹' {zk} = Set.univ :=
      isClopen_iff.mp ⟨hclosed, hopen⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    have h1 : γ 1 = zk := by
      have : (1 : I) ∈ γ ⁻¹' {zk} := by rw [huniv]; trivial
      exact this
    have h1' : γ 1 = a0 := by
      have : H (zk, 1) ∈ ({a0} : Set X0) := hH1 zk hzk_U
      exact Set.mem_singleton_iff.mp this
    have heq : zk = a0 := h1.symm.trans h1'
    have hx : (zk.1.1 : ℝ) = 0 := congrArg (fun p : X0 => p.1.1) heq
    change 2 + 1 / (k + 1 : ℝ) = 0 at hx
    have : (0 : ℝ) < 2 + 1 / (k + 1 : ℝ) := by positivity
    linarith
  · -- Define S = { x ∈ [0, 2] | (x, 0, 0) ∉ U }
    let emb : ℝ → ℝ × ℝ × ℝ := fun x => (x, 0, 0)
    let K : Set ℝ := { x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 2,
      (⟨(x, 0, 0), Or.inl (Or.inl ⟨hx.1, hx.2, rfl, rfl⟩)⟩ : X0) ∉ U }
    have hK_nonempty : K.Nonempty := ⟨2, ⟨by norm_num, le_rfl⟩, hp2⟩
    have hK_bdd : BddBelow K := ⟨0, fun _ hx => hx.1.1⟩
    have hK_closed : IsClosed K := by
      let f : Set.Icc (0 : ℝ) 2 → X0 :=
        fun x => ⟨(x.1, 0, 0), Or.inl (Or.inl ⟨x.2.1, x.2.2, rfl, rfl⟩)⟩
      have hf : Continuous f := by
        apply Continuous.subtype_mk
        exact Continuous.prodMk continuous_subtype_val
          (Continuous.prodMk continuous_const continuous_const)
      have hpre : IsClosed (f ⁻¹' Uᶜ) := hU_open.isClosed_compl.preimage hf
      have heq : K = Subtype.val '' (f ⁻¹' Uᶜ) := by
        ext x
        constructor
        · rintro ⟨hx, hnot⟩
          exact ⟨⟨x, hx⟩, hnot, rfl⟩
        · rintro ⟨⟨y, hy⟩, hnot, rfl⟩
          exact ⟨hy, hnot⟩
      rw [heq]
      haveI : CompactSpace (Set.Icc (0 : ℝ) 2) := isCompact_iff_compactSpace.mp isCompact_Icc
      exact ((isCompact_univ.of_isClosed_subset hpre (Set.subset_univ _)).image
        continuous_subtype_val).isClosed
    let r := sInf K
    have hr_mem : r ∈ K := hK_closed.csInf_mem hK_nonempty hK_bdd
    have hr_I : r ∈ Set.Icc (0 : ℝ) 2 := hr_mem.1
    have hr_pos : 0 < r := by
      rcases eq_or_lt_of_le hr_I.1 with h0 | hpos
      · exfalso
        have heq : (⟨(r, 0, 0), Or.inl (Or.inl ⟨hr_I.1, hr_I.2, rfl, rfl⟩)⟩ : X0) = a0 := by
          apply Subtype.ext; ext <;> simp [a0, ← h0]
        exact hr_mem.2 (heq.symm ▸ ha0_U)
      · exact hpos
    -- Pick a hook with hookA m < r ≤ hookB m and small enough height so (hookA m, hookH m, ...) ∈ U
    obtain ⟨m0, _, ha0_lt, hb0_ge⟩ := exists_hook r hr_pos hr_I.2 0
    -- Actually we need (hookA m, 0, 0) ∈ U first, then pick m with SAME hookA?
    -- Better: fix a = hookA m0, wait: we need h_m small for a FIXED a!
    -- Even better: for ANY x ∈ [0, r), (x, 0, 0) ∈ U!
    -- So we pick (a, b) ONCE, then take a sequence of m with hookA m = a, hookB m = b, hookH m → 0!
    -- Wait: we can get that directly by choosing a rational pair and scaling!
    -- Let's use (p, q, s) from m0:
    let p0 := (Nat.unpair m0).1
    let qs0 := Nat.unpair (Nat.unpair m0).2
    let q0 := qs0.1
    let s0 := qs0.2
    -- Note: hookA m0 < r ≤ hookB m0, so hookA m0 ∈ [0, r), hence (hookA m0, 0, 0) ∈ U!
    have ha0_I : hookA m0 ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨le_of_lt (hookA_pos m0), le_trans (le_of_lt ha0_lt) hr_I.2⟩
    let pa : X0 := ⟨(hookA m0, 0, 0), Or.inl (Or.inl ⟨ha0_I.1, ha0_I.2, rfl, rfl⟩)⟩
    have hpa_U : pa ∈ U := by
      by_contra hnot
      have hmemK : hookA m0 ∈ K := ⟨ha0_I, hnot⟩
      have := csInf_le hK_bdd hmemK
      linarith
    have hev := hU_open.mem_nhds hpa_U
    rw [Metric.mem_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (6 * ε))
    -- Construct m ≥ M with hookA m = hookA m0 and hookB m = hookB m0
    have hex_m : ∃ m ≥ M, hookA m = hookA m0 ∧ hookB m = hookB m0 := by
      by_cases hcond : ((p0 + 1 : ℝ) / (s0 + 1 : ℝ) < (q0 + 1 : ℝ) / (s0 + 1 : ℝ) ∧
          (q0 + 1 : ℝ) / (s0 + 1 : ℝ) ≤ 2 ∧
          (q0 + 1 : ℝ) / (s0 + 1 : ℝ) ≤ 2 * ((p0 + 1 : ℝ) / (s0 + 1 : ℝ)))
      · let c := M + 1
        let p' := c * (p0 + 1) - 1
        let q' := c * (q0 + 1) - 1
        let s' := c * (s0 + 1) - 1
        have hc : (c : ℝ) ≠ 0 := by positivity
        have hp' : (p' + 1 : ℝ) = (c : ℝ) * (p0 + 1 : ℝ) := by
          have : p' + 1 = c * (p0 + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos p0))
          exact_mod_cast this
        have hq' : (q' + 1 : ℝ) = (c : ℝ) * (q0 + 1 : ℝ) := by
          have : q' + 1 = c * (q0 + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos q0))
          exact_mod_cast this
        have hs' : (s' + 1 : ℝ) = (c : ℝ) * (s0 + 1 : ℝ) := by
          have : s' + 1 = c * (s0 + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos M) (Nat.succ_pos s0))
          exact_mod_cast this
        have ha_eq : (p' + 1 : ℝ) / (s' + 1 : ℝ) = (p0 + 1 : ℝ) / (s0 + 1 : ℝ) := by
          rw [hp', hs', mul_div_mul_left _ _ hc]
        have hb_eq : (q' + 1 : ℝ) / (s' + 1 : ℝ) = (q0 + 1 : ℝ) / (s0 + 1 : ℝ) := by
          rw [hq', hs', mul_div_mul_left _ _ hc]
        have hpair := hookBounds_of_pair p' q' s' (by rw [ha_eq, hb_eq]; exact hcond.1)
          (by rw [hb_eq]; exact hcond.2.1) (by rw [ha_eq, hb_eq]; exact hcond.2.2)
        have hm0_a : hookA m0 = (p0 + 1 : ℝ) / (s0 + 1 : ℝ) := by
          unfold hookA hookBounds; dsimp [p0, q0, s0, qs0] at hcond ⊢; rw [if_pos hcond]
        have hm0_b : hookB m0 = (q0 + 1 : ℝ) / (s0 + 1 : ℝ) := by
          unfold hookB hookBounds; dsimp [p0, q0, s0, qs0] at hcond ⊢; rw [if_pos hcond]
        refine ⟨Nat.pair p' (Nat.pair q' s'), ?_, by rw [hpair.1, ha_eq, hm0_a],
          by rw [hpair.2, hb_eq, hm0_b]⟩
        have hs'_ge : M ≤ s' := by
          have : M + 1 ≤ c * (s0 + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos s0)
          omega
        calc M ≤ s' := hs'_ge
          _ ≤ Nat.pair q' s' := Nat.right_le_pair q' s'
          _ ≤ Nat.pair p' (Nat.pair q' s') := Nat.right_le_pair p' (Nat.pair q' s')
      · -- Fallback case: hookBounds m0 = (1, 2)
        have hm0_a : hookA m0 = 1 := by
          unfold hookA hookBounds; dsimp [p0, q0, s0, qs0] at hcond ⊢; rw [if_neg hcond]
        have hm0_b : hookB m0 = 2 := by
          unfold hookB hookBounds; dsimp [p0, q0, s0, qs0] at hcond ⊢; rw [if_neg hcond]
        let s' := M
        let p' := M
        let q' := 2 * M + 1
        have ha_eq : (p' + 1 : ℝ) / (s' + 1 : ℝ) = 1 := div_self (by positivity)
        have hb_eq : (q' + 1 : ℝ) / (s' + 1 : ℝ) = 2 := by
          have : (q' + 1 : ℝ) = 2 * (s' + 1 : ℝ) := by dsimp [q', s']; push_cast; ring
          rw [this, mul_div_cancel_right₀ _ (by positivity)]
        have hpair := hookBounds_of_pair p' q' s' (by linarith) (by linarith) (by linarith)
        refine ⟨Nat.pair p' (Nat.pair q' s'), ?_, by rw [hpair.1, ha_eq, hm0_a],
          by rw [hpair.2, hb_eq, hm0_b]⟩
        calc M = s' := rfl
          _ ≤ Nat.pair q' s' := Nat.right_le_pair q' s'
          _ ≤ Nat.pair p' (Nat.pair q' s') := Nat.right_le_pair p' (Nat.pair q' s')
    obtain ⟨m, hm_ge, hma, hmb⟩ := hex_m
    let pm : X0 := ⟨(hookA m, hookH m, hookH m / (m + 1 : ℝ)),
      Or.inr (Set.mem_iUnion.mpr ⟨m, Or.inr ⟨le_rfl, le_of_lt (hookA_lt_hookB m), rfl, rfl⟩⟩)⟩
    have hpm_U : pm ∈ U := by
      apply hball
      change dist pm.1 pa.1 < ε
      have hhm_lt : hookH m < ε := by
        unfold hookH
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * (m + 1 : ℝ))]
        have h1' := (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * ε)).mp hM
        have hm_cast : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        nlinarith
      have h1 : dist pm.1.1 pa.1.1 < ε := by
        change |hookA m - hookA m0| < ε
        rw [hma, sub_self, abs_zero]; exact hε
      have h2 : dist pm.1.2.1 pa.1.2.1 < ε := by
        change |hookH m - 0| < ε
        rw [sub_zero, abs_of_pos (hookH_pos m)]; exact hhm_lt
      have h3 : dist pm.1.2.2 pa.1.2.2 < ε := by
        change |hookH m / (m + 1 : ℝ) - 0| < ε
        rw [sub_zero, abs_of_pos (div_pos (hookH_pos m) (by positivity))]
        exact lt_of_le_of_lt (div_le_self (le_of_lt (hookH_pos m))
          (by exact_mod_cast Nat.succ_pos m)) hhm_lt
      exact max_lt h1 (max_lt h2 h3)
    let γ : C(I, X0) := ⟨fun t => H (pm, t),
      H.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
    have hγ0 : γ 0 = pm := hH0 pm
    have hγ1 : γ 1 = a0 := Set.mem_singleton_iff.mp (hH1 pm hpm_U)
    have havoid : ∀ t : I, (γ t).1 ≠ (r, 0, 0) := by
      intro t ht
      have hmemU : γ t ∈ U := hstrong pm t hpm_U
      have hEq : γ t = ⟨(r, 0, 0), Or.inl (Or.inl ⟨hr_I.1, hr_I.2, rfl, rfl⟩)⟩ := Subtype.ext ht
      rw [hEq] at hmemU
      exact hr_mem.2 hmemU
    exact no_path_avoiding_cut hr_pos hr_I.2 (by rw [hmb]; exact hb0_ge) pm
      ⟨Or.inr ⟨le_rfl, le_of_lt (hookA_lt_hookB m), rfl, rfl⟩, hookH_pos m⟩
      γ hγ0 hγ1 havoid

end OMA.P_mo_232269

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232269.main) := by
  intro hmain
  haveI : FirstCountableTopology (ULift OMA.P_mo_232269.X0) :=
    Homeomorph.ulift.isInducing.firstCountableTopology
  haveI : T2Space (ULift OMA.P_mo_232269.X0) :=
    Homeomorph.ulift.isEmbedding.t2Space
  let A : Set (ULift OMA.P_mo_232269.X0) := {ULift.up OMA.P_mo_232269.a0}
  let φU : C(ULift OMA.P_mo_232269.X0, I) :=
    OMA.P_mo_232269.φ0.comp ⟨ULift.down, continuous_uliftDown⟩
  let HU : C(ULift OMA.P_mo_232269.X0 × I, ULift OMA.P_mo_232269.X0) :=
    ⟨fun q => ULift.up (OMA.P_mo_232269.H0 (q.1.down, q.2)),
      continuous_uliftUp.comp (OMA.P_mo_232269.H0.continuous.comp
        (Continuous.prodMk (continuous_uliftDown.comp continuous_fst) continuous_snd))⟩
  have hNDR : IsNDRData A φU HU := by
    obtain ⟨hA, h0, ha, h1⟩ := OMA.P_mo_232269.isNDRData_X0
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext ⟨x⟩
      simp only [A, Set.mem_singleton_iff, Set.mem_preimage, ULift.up.injEq]
      have hx := Set.ext_iff.mp hA x
      simpa [φU] using hx
    · intro ⟨x⟩
      exact congrArg ULift.up (h0 x)
    · intro ⟨a⟩ ha' t
      have ha'' : a ∈ ({OMA.P_mo_232269.a0} : Set OMA.P_mo_232269.X0) := by
        simpa [A] using ha'
      exact congrArg ULift.up (ha a ha'' t)
    · intro ⟨x⟩ hx
      have hx' : OMA.P_mo_232269.H0 (x, 1) ∈ ({OMA.P_mo_232269.a0} : Set OMA.P_mo_232269.X0) :=
        h1 x hx
      simpa [A, HU] using hx'
  obtain ⟨φ', H', ⟨hA', h0', ha', h1'⟩, hstrong'⟩ :=
    hmain (ULift OMA.P_mo_232269.X0) A ⟨φU, HU, hNDR⟩
  let φ0' : C(OMA.P_mo_232269.X0, I) := φ'.comp ⟨ULift.up, continuous_uliftUp⟩
  let H0' : C(OMA.P_mo_232269.X0 × I, OMA.P_mo_232269.X0) :=
    ⟨fun q => (H' (ULift.up q.1, q.2)).down,
      continuous_uliftDown.comp (H'.continuous.comp
        (Continuous.prodMk (continuous_uliftUp.comp continuous_fst) continuous_snd))⟩
  apply OMA.P_mo_232269.no_strong_NDR_X0
  refine ⟨φ0', H0', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext x
    have hx := Set.ext_iff.mp hA' (ULift.up x)
    simpa [A, φ0'] using hx
  · intro x
    exact congrArg ULift.down (h0' (ULift.up x))
  · intro a ha t
    have ha_mem : ULift.up a ∈ A := by simpa [A] using ha
    exact congrArg ULift.down (ha' (ULift.up a) ha_mem t)
  · intro x hx
    have h1x : H' (ULift.up x, 1) ∈ A := h1' (ULift.up x) hx
    rcases Set.mem_singleton_iff.mp h1x with hEq
    change (H' (ULift.up x, 1)).down ∈ ({OMA.P_mo_232269.a0} : Set OMA.P_mo_232269.X0)
    rw [hEq]
    exact Set.mem_singleton _
  · intro x t hx
    exact hstrong' (ULift.up x) t hx
