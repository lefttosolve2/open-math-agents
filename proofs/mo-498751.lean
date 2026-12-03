import OMAStatements.S_mo_498751
import Mathlib

namespace P498
open OMA.S_mo_498751
private def d (b : ℕ) := min (827*b%991) (991 - 827*b%991)
private def g (b : ℕ) := max (d b) (991-164*b)
private lemma gap_eq (b : ℕ) (hb : 2 ≤ b) : gap b = g b := by
  rw [gap, dif_pos (by omega : 1 < b)]
  let q := 827*b/991
  have hq : 991*q + 827*b%991 = 827*b := Nat.div_add_mod _ _
  have hr := Nat.mod_lt (827*b) (by decide : 0 < 991)
  unfold g d
  apply le_antisymm
  · let a := min (b-1) (if 827*b%991 ≤ 495 then q else q+1)
    have ha : a ∈ Finset.Ico 1 b := by simp only [Finset.mem_Ico]; dsimp [a]; split <;> omega
    apply (Finset.inf'_le _ ha).trans
    dsimp [a]
    split <;> omega
  · apply Finset.le_inf'
    intro a ha
    simp only [Finset.mem_Ico] at ha
    by_cases hh : a ≤ q <;> omega

private lemma cont (r : Fin 6) : ContinuousOn (branch r) (Set.Ioi 0) := by
  unfold branch
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    apply Continuous.max
    · apply Continuous.norm
      apply (AddCircle.continuous_mk' (1:ℝ)).comp
      fun_prop
    · fun_prop
  · fun_prop
  · intro x hx
    exact ne_of_gt hx
private lemma circ (b : ℕ) : ‖((5*(b%6:ℕ)/6 + 7*(b:ℝ)/(6*991) : ℝ) : UnitAddCircle)‖ = (d b:ℝ)/991 := by
  let r := 827*b%991
  let q := 827*b/991
  let k : ℤ := (q:ℤ) - 5*(b/6:ℕ)
  have hq : 991*q + r = 827*b := Nat.div_add_mod _ _
  have hb : 6*(b/6) + b%6 = b := Nat.div_add_mod _ _
  have hqr : 991*(q:ℝ)+(r:ℝ)=827*(b:ℝ) := by exact_mod_cast hq
  have hbr : 6*((b/6:ℕ):ℝ)+((b%6:ℕ):ℝ) = b := by exact_mod_cast hb
  have hr : r < 991 := Nat.mod_lt _ (by decide)
  have hy : 5*((b%6:ℕ):ℝ)/6+7*(b:ℝ)/(6*991) = (r:ℝ)/991 + (k:ℝ)*1 := by dsimp only [k]; rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat]; linarith only [hqr,hbr]
  rw [hy, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  change ‖(((r:ℝ)/991:ℝ):UnitAddCircle)‖ = ((min r (991-r):ℕ):ℝ)/991
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  by_cases h : r ≤ 495
  · have hh : round ((r:ℝ)/991) = 0 := by rw [round_eq_iff]; push_cast; constructor <;> linarith [show (r:ℝ) ≤ 495 by exact_mod_cast h, Nat.cast_nonneg (α:=ℝ) r]
    rw [hh, min_eq_left (by omega)]
    simp [abs_of_nonneg (show 0 ≤ (r:ℝ)/991 by positivity)]
  · have hh : round ((r:ℝ)/991) = 1 := by rw [round_eq_iff]; push_cast; constructor <;> linarith [show (496:ℝ) ≤ r by exact_mod_cast (show 496 ≤ r by omega), show (r:ℝ) < 991 by exact_mod_cast hr]
    rw [hh, min_eq_right (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [abs_of_nonpos (by linarith [show (r:ℝ) < 991 by exact_mod_cast hr])]; ring

private lemma branch_eq (b : ℕ) (hb : 2 ≤ b) : err b = branch ⟨b%6,Nat.mod_lt _ (by decide)⟩ b := by
  rw [err, branch, gap_eq b hb]
  dsimp only
  rw [circ, g, Nat.cast_max]
  have hpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  by_cases h : 164*b ≤ 991
  · rw [Nat.cast_sub h]; push_cast
    rw [← div_div, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 991)]
    congr 2 <;> ring
  · have hh : (991:ℝ) ≤ 164*b := by exact_mod_cast (show 991 ≤ 164*b by omega)
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, max_eq_left (by positivity), max_eq_left (by linarith [Nat.cast_nonneg (α:=ℝ) (d b)])]; ring
private lemma err_lt (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : err a < err b ↔ g a * b < g b * a := by
  rw [err, err, gap_eq a ha, gap_eq b hb, div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [show (g a:ℝ)*(991*b) = 991*((g a:ℝ)*b) by ring, show (g b:ℝ)*(991*a) = 991*((g b:ℝ)*a) by ring, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<991)]
  exact_mod_cast Iff.rfl

private abbrev hits (x : ℕ) := x%991 ∈ ([0,139,284,423,568,707,852] : List ℕ)
private abbrev test (x : ℕ) := g x * (x-6) < g (x-6)*x ∧ g x*(x+6) < g (x+6)*x
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma small : ∀ i : Fin 991, test (8+i.val) ↔ hits (8+i.val) := by decide

private def cert (x : ℕ) : Prop :=
  if hits x then (test x ∧ g x ≤ g (x-6) ∧ g x ≤ g (x+6)) else
    (g (x-6)*x ≤ g x*(x-6) ∧ g (x-6) ≤ g x) ∨ (g (x+6)*x ≤ g x*(x+6) ∧ g (x+6) ≤ g x)
private instance (x : ℕ) : Decidable (cert x) := by unfold cert; infer_instance
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma large : ∀ i : Fin 991, cert (999+i.val) := by decide

private lemma per (x k : ℕ) (hx : 7 ≤ x) : g (x+991*k) = g x := by
  unfold g d
  have h : 991 - 164*(x+991*k) = 0 := by omega
  rw [h, Nat.sub_eq_zero_of_le (by omega : 991 ≤ 164*x)]
  simp [Nat.mul_add, show 827*(991*k) = (827*k)*991 by ring]

private lemma lift_test (x k : ℕ) (hx : 999 ≤ x) (hc : cert x) : test (x+991*k) ↔ hits (x+991*k) := by
  let n := 991*k
  have hn : (x+991*k)%991 = x%991 := by omega
  unfold test hits
  rw [hn, show x+991*k-6 = (x-6)+991*k by omega, show x+991*k+6 = (x+6)+991*k by omega, per x k (by omega), per (x-6) k (by omega), per (x+6) k (by omega)]
  unfold cert at hc
  by_cases H : hits x
  · rw [if_pos H] at hc
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hc
    rw [Nat.mul_add] at h2
    exact ⟨fun _ => H, fun _ => by simp only [Nat.mul_add]; exact ⟨Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h3), Nat.add_lt_add_of_lt_of_le h2 (Nat.mul_le_mul_right _ h4)⟩⟩
  · rw [if_neg H] at hc
    refine ⟨fun ⟨h1,h2⟩ => ?_, fun hh => (H hh).elim⟩
    simp only [Nat.mul_add] at h1 h2
    rcases hc with ⟨h3,h4⟩ | ⟨h3,h4⟩
    · exact (not_lt_of_ge (Nat.add_le_add h3 (Nat.mul_le_mul_right _ h4)) h1).elim
    · rw [Nat.mul_add] at h3
      exact (not_lt_of_ge (Nat.add_le_add h3 (Nat.mul_le_mul_right _ h4)) h2).elim
end P498

theorem OMA.solution : type_of% @OMA.S_mo_498751.main := by
  refine ⟨P498.cont, P498.branch_eq, ?_⟩
  intro b hb
  rw [OMA.S_mo_498751.localMinimum, P498.err_lt _ _ (by omega) (by omega), P498.err_lt _ _ (by omega) (by omega)]
  change P498.test b ↔ P498.hits b
  by_cases h : b < 999
  · have hs := P498.small ⟨b-8, by omega⟩
    change P498.test (8+(b-8)) ↔ P498.hits (8+(b-8)) at hs
    rwa [show 8+(b-8) = b by omega] at hs
  · let i : Fin 991 := ⟨(b-999)%991, Nat.mod_lt _ (by decide)⟩
    have he : b = (999+i.val)+991*((b-999)/991) := by dsimp [i]; omega
    set_option maxRecDepth 100000 in
    exact he.symm ▸ P498.lift_test (999+i.val) ((b-999)/991) (Nat.le_add_right _ _) (P498.large i)
