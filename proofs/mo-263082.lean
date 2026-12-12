import OMAStatements.S_mo_263082
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_263082 Metric Set Complex Real
namespace ContourChoice

private theorem circles {a b c A C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hg : b^2 = a*c) {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ c})
    (hA : ∀ w : ℂ, ‖w‖ = a → ‖H w‖ ≤ A)
    (hC : ∀ w : ℂ, ‖w‖ = c → ‖H w‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ = b) : ‖H z‖ ^ 2 ≤ A * C := by
  let U : Set ℂ := {w | a ≤ ‖w‖ ∧ ‖w‖ ≤ c}
  have closed : IsClosed U :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have bounded : Bornology.IsBounded U :=
    (isBounded_closedBall (x := (0:ℂ)) (r := c)).subset fun _ h => mem_closedBall_zero_iff.mpr h.2
  let g := fun w : ℂ => z ^ 2 / w
  have gn (w : ℂ) : ‖g w‖ = a*c / ‖w‖ := by
    simp only [g, norm_div, norm_pow, hz, hg]
  have nz : ∀ w ∈ U, w ≠ 0 := fun _ h => norm_pos_iff.mp (ha.trans_le h.1)
  have maps : MapsTo g U U := by
    intro w hw
    have hw' := ha.trans_le hw.1
    change a ≤ ‖g w‖ ∧ ‖g w‖ ≤ c
    rw [gn, le_div_iff₀ hw', div_le_iff₀ hw', mul_comm c]
    exact ⟨mul_le_mul_of_nonneg_left hw.2 ha.le,
      mul_le_mul_of_nonneg_right hw.1 ((ha.trans_le hab).trans_le hbc).le⟩
  have dg : DifferentiableOn ℂ g U := (differentiableOn_const (z^2)).div differentiableOn_id nz
  have d : DiffContOnCl ℂ (fun w => H w * H (g w)) U :=
    DifferentiableOn.diffContOnCl (by rw [closed.closure_eq]; exact hd.mul (hd.comp dg maps))
  have bound (w : ℂ) (hw : w ∈ frontier U) : ‖H w * H (g w)‖ ≤ A*C := by
    have hwU : w ∈ U := closed.closure_eq ▸ hw.1
    rw [norm_mul]
    rcases hwU.1.eq_or_lt with h|h
    · have h' : ‖g w‖ = c := by rw [gn, ← h, mul_div_cancel_left₀ _ ha.ne']
      exact mul_le_mul (hA w h.symm) (hC _ h') (norm_nonneg _) ((norm_nonneg _).trans (hA w h.symm))
    rcases hwU.2.eq_or_lt with e|e
    · have h' : ‖g w‖ = a := by
        rw [gn, e, mul_div_cancel_right₀ _ ((ha.trans_le hab).trans_le hbc).ne']
      rw [mul_comm A]
      exact mul_le_mul (hC w e) (hA _ h') (norm_nonneg _) ((norm_nonneg _).trans (hC w e))
    exfalso
    apply hw.2
    exact mem_interior.mpr ⟨{x : ℂ | a < ‖x‖ ∧ ‖x‖ < c}, fun x hx => ⟨hx.1.le,hx.2.le⟩,
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const), h, e⟩
  have zU : z ∈ U := ⟨hz.symm ▸ hab, hz.symm ▸ hbc⟩
  have t := Complex.norm_le_of_forall_mem_frontier_norm_le bounded d bound (subset_closure zU)
  have gz : g z = z := by dsimp [g]; rw [sq, mul_div_cancel_right₀ _ (nz z zU)]
  simpa only [gz, norm_mul, sq] using t

private theorem chain {N : ℕ} {B : ℕ → ℝ} (hp : ∀ i, i ≤ N → 0 < B i)
    (h : ∀ i, i + 2 ≤ N → B (i+1)^2 ≤ B i * B (i+2)) :
    (∀ i j, i ≤ j → j < N → B i ≤ B (i+1) → B j ≤ B (j+1)) ∧
    (∀ i, i ≤ N → (0 < i → B i ≤ B (i-1)) → (i < N → B i ≤ B (i+1)) →
      ∀ j, j ≤ N → B i ≤ B j) := by
  have right (i j : ℕ) (ij : i ≤ j) (jn : j < N) (hi : B i ≤ B (i+1)) : B j ≤ B (j+1) := by
    induction j, ij using Nat.le_induction with
    | base => exact hi
    | succ j _ ih =>
      apply le_of_mul_le_mul_right _ (hp j (by omega))
      calc
        B (j+1) * B j ≤ B (j+1)^2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (ih (by omega)) (hp _ (by omega)).le
        _ ≤ B (j+2) * B j := by rw [mul_comm]; exact h j jn
  refine ⟨right, ?_⟩
  intro i hi hl hr j hj
  rcases le_total i j with e|e
  · induction j, e using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih => exact (ih (by omega)).trans (right i j ij hj (hr (by omega)))
  · have left (k : ℕ) (hk : k < i) : B (k+1) ≤ B k := by
      have hki : k ≤ i - 1 := by omega
      induction hki using Nat.decreasingInduction with
      | self => simpa only [Nat.sub_add_cancel (show 1 ≤ i by omega)] using hl (by omega)
      | of_succ k _ ih =>
        apply le_of_mul_le_mul_right _ (hp (k+2) (by omega))
        calc
          B (k+1) * B (k+2) ≤ B (k+1)^2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (ih (by omega)) (hp _ (by omega)).le
          _ ≤ B k * B (k+2) := h k (by omega)
    induction e using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact (ih (by omega)).trans (left k hk)

end ContourChoice

open ContourChoice in
theorem OMA.solution : type_of% @OMA.S_mo_263082.main := by
  intro N r R M H hr h0 hR hg hd hp hu he
  have gt (i : ℕ) := lt_of_lt_of_le h0 (hR.monotone (Nat.zero_le i))
  have pos (i : ℕ) := hr.trans_lt (gt i)
  have hc (i : ℕ) (hi : i ≤ N) : 0 < cost r R M i :=
    div_pos (mul_pos (pos i) (hp i hi)) (sub_pos.mpr (gt i))
  have convex (i : ℕ) (hi : i+2 ≤ N) :
      cost r R M (i+1)^2 ≤ cost r R M i * cost r R M (i+2) := by
    obtain ⟨z,hz,hm⟩ := he (i+1) (by omega)
    have d : DifferentiableOn ℂ H {w | R i ≤ ‖w‖ ∧ ‖w‖ ≤ R (i+2)} :=
      hd.mono fun w hw => ⟨(hR.monotone (Nat.zero_le i)).trans hw.1, hw.2.trans (hR.monotone hi)⟩
    have w := circles (pos i) (hR.monotone (Nat.le_succ i)) (hR.monotone (Nat.le_succ (i+1)))
      (hg i hi) d (hu i (by omega)) (hu _ hi) hz
    rw [hm] at w
    have am : 0 ≤ R i + R (i+2) - 2*R (i+1) := by
      apply nonneg_of_mul_nonneg_right _ (pos i)
      nlinarith only [hg i hi, sq_nonneg (R i - R (i+1))]
    unfold cost
    rw [div_pow, mul_pow, hg i hi, div_mul_div_comm, mul_mul_mul_comm (R i) (M i)]
    apply div_le_div₀
    · exact mul_nonneg (mul_pos (pos i) (pos _)).le (mul_pos (hp i (by omega)) (hp _ hi)).le
    · exact mul_le_mul_of_nonneg_left w (mul_pos (pos i) (pos _)).le
    · exact mul_pos (sub_pos.mpr (gt i)) (sub_pos.mpr (gt _))
    · nlinarith only [mul_nonneg hr am, hg i hi]
  exact ⟨by
    rintro i hi z l e hz rfl
    have aux (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (R i)) :
        ‖l * H w / (w-z)‖ ≤ ‖l‖ * M i / (R i - r) := by
      have ew : ‖w‖ = R i := by simpa [mem_sphere, dist_zero_right] using hw
      rw [norm_div, norm_mul]
      apply div_le_div₀ (mul_nonneg (norm_nonneg _) (hp i hi).le)
        (mul_le_mul_of_nonneg_left (hu i hi w ew) (norm_nonneg _)) (sub_pos.mpr (gt i))
      linarith [norm_sub_norm_le w z]
    apply (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (pos i).le aux).trans
    unfold cost
    exact le_of_eq (by ring), convex, chain hc convex⟩

