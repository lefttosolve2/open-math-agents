import OMAStatements.S_mo_47849
import Mathlib

namespace OMA.X_mo_47849

open OMA.S_mo_47849

noncomputable def center : ℝ × ℝ := (1, 3 / 4)
noncomputable def u (q : ℝ × ℝ) : ℝ := q.1 - q.2 - 1 / 4
noncomputable def v (q : ℝ × ℝ) : ℝ := q.2 - 3 / 4
noncomputable def objective (q : ℝ × ℝ) : ℝ := -(u q ^ 2 + v q ^ 2)

lemma continuous_objective : Continuous objective := by
  unfold objective u v
  fun_prop

lemma coords_ne {q r : ℝ × ℝ} (hne : q ≠ r) : u q ≠ u r ∨ v q ≠ v r := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  apply hne
  apply Prod.ext
  · unfold u at h₁
    unfold v at h₂
    linarith
  · unfold v at h₂
    linarith

lemma max_unique {q : ℝ × ℝ} (hq : q ≠ center) : objective q < objective center := by
  have hu : u center = 0 := by norm_num [u, center]
  have hv : v center = 0 := by norm_num [v, center]
  rw [objective, objective, hu, hv]
  rcases coords_ne hq with h | h
  · rw [hu] at h
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (v q)]
  · rw [hv] at h
    nlinarith [sq_nonneg (u q), sq_pos_of_ne_zero h]

lemma derivative_nonzero {q : ℝ × ℝ} (hq : q ≠ center) : fderiv ℝ objective q ≠ 0 := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hu : HasFDerivAt u (A - B) q := (hasFDerivAt_fst.sub hasFDerivAt_snd).sub_const _
  have hv : HasFDerivAt v B q := hasFDerivAt_snd.sub_const _
  have hh : HasFDerivAt objective _ q := ((hu.pow 2).add (hv.pow 2)).neg
  rw [hh.fderiv]
  intro h
  have h' := DFunLike.congr_fun h (q - center)
  have hA (x : ℝ × ℝ) : A x = x.1 := rfl
  have hB (x : ℝ × ℝ) : B x = x.2 := rfl
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
    Nat.reduceSub, pow_one, two_nsmul, ContinuousLinearMap.sub_apply,
    hA, hB, Prod.fst_sub, Prod.snd_sub] at h'
  have h₁ : q.1 - center.1 - (q.2 - center.2) = u q := by simp [center, u]; ring
  have h₂ : q.2 - center.2 = v q := rfl
  rw [h₁, h₂] at h'
  have hm := max_unique hq
  rw [objective, objective] at hm
  norm_num [u, v, center] at hm
  unfold u v at h'
  nlinarith

lemma strict_superlevel (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ objective q} := by
  intro q hq r hr hqr a b ha hb hab
  refine interior_maximal
    (show {z : ℝ × ℝ | c < objective z} ⊆ {z : ℝ × ℝ | c ≤ objective z} from
      fun z h => (show c < objective z from h).le) (isOpen_lt continuous_const continuous_objective) ?_
  change c < objective (a • q + b • r)
  change c ≤ objective q at hq
  change c ≤ objective r at hr
  have hid : objective (a • q + b • r) =
      a * objective q + b * objective r +
      a * b * ((u q - u r) ^ 2 + (v q - v r) ^ 2) := by
    rw [show b = 1 - a by linarith]
    have h₁ (t : ℝ) (x : ℝ × ℝ) : (t • x).1 = t * x.1 := rfl
    have h₂ (t : ℝ) (x : ℝ × ℝ) : (t • x).2 = t * x.2 := rfl
    simp only [objective, u, v, Prod.fst_add, Prod.snd_add, h₁, h₂]
    ring
  rw [hid]
  have hs : 0 < (u q - u r) ^ 2 + (v q - v r) ^ 2 := by
    rcases coords_ne hqr with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  have hle := add_le_add (mul_le_mul_of_nonneg_left hq ha.le) (mul_le_mul_of_nonneg_left hr hb.le)
  rw [← add_mul, hab, one_mul] at hle
  linarith [mul_pos (mul_pos ha hb) hs]

def cost (p : ℤ × ℤ) : ℤ := (4 * p.1 - 4 * p.2 - 1) ^ 2 + (4 * p.2 - 3) ^ 2

lemma objective_cost (p : ℤ × ℤ) : objective (toR p) = -((cost p : ℤ) : ℝ) / 16 := by
  simp only [objective, u, v, cost, toR]
  push_cast
  ring

def states : Fin 10 → (ℤ × ℤ) × (ℤ × ℤ) :=
  ![((1, 1), (2, 1)), ((2, 1), (2, 2)), ((2, 2), (3, 2)), ((3, 2), (3, 1)),
    ((3, 1), (2, 1)), ((2, 1), (1, 1)), ((1, 1), (1, 0)), ((1, 0), (0, 0)),
    ((0, 0), (0, 1)), ((0, 1), (1, 1))]

def walk (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) :=
  states ⟨k % 10, Nat.mod_lt k (by decide)⟩

set_option maxHeartbeats 4000000 in
lemma steps_fin (i : Fin 10) : IsStep 3 objective (states i) (states (i + 1)) := by
  fin_cases i
  all_goals
    refine ⟨by decide, by decide, by decide, by unfold inBox; decide, ?_⟩
    intro d hd hp hn hb
    have h : d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
      simpa [dirs] using hd
    rcases h with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact (hp (by decide)).elim
      | exact (hn (by decide)).elim
      | exfalso
        revert hb
        unfold inBox
        decide
      | left
        simp only [objective_cost, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 16), neg_lt_neg_iff]
        norm_cast <;> decide

lemma steps (k : ℕ) : IsStep 3 objective (walk k) (walk (k + 1)) := by
  have h : (⟨k % 10, Nat.mod_lt k (by decide)⟩ : Fin 10) + 1 =
      ⟨(k + 1) % 10, Nat.mod_lt (k + 1) (by decide)⟩ := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_one]
    omega
  simpa only [walk, h] using steps_fin ⟨k % 10, Nat.mod_lt k (by decide)⟩

end OMA.X_mo_47849

open OMA.S_mo_47849 OMA.X_mo_47849

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  have hd : Differentiable ℝ objective := by unfold objective u v; fun_prop
  obtain ⟨i, j, he, _⟩ := h 3 objective center (by norm_num [center])
    (fun _ => max_unique) hd (fun _ => derivative_nonzero) strict_superlevel
    walk (by decide) steps 0 10 (by decide) (by decide)
  have ha : (0, 0) ∈ {x | ∃ k, 0 ≤ k ∧ x = (walk k).2} := ⟨7, by decide, by decide⟩
  have hb : (3, 2) ∈ {x | ∃ k, 0 ≤ k ∧ x = (walk k).2} := ⟨2, by decide, by decide⟩
  rw [he] at ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at ha hb
  omega
