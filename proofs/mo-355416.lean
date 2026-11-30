import OMAStatements.S_mo_355416

namespace MO355416
open Finset OMA.S_mo_355416

def indicator {k : ℕ} (x y : Fin k) : ℝ := if x = y then 1 else 0

def pts {k : ℕ} (x : Fin k × Fin k) : Fin k ⊕ Fin k → ℝ :=
  Sum.elim (indicator x.1) (indicator x.2)

def ker {k : ℕ} (x y : Fin k × Fin k) : ℝ :=
  -4 + 6 * indicator x.1 y.1 + 6 * indicator x.2 y.2 -
      4 * indicator x.1 y.1 * indicator x.2 y.2

def contrast {k : ℕ} (r : Fin k) (i : Fin (k+1)) : ℝ :=
  indicator r.succ i - indicator 0 i

def rect {k : ℕ} (r : Fin k × Fin k) (x : Fin (k+1) × Fin (k+1)) : ℝ :=
  contrast r.1 x.1 * contrast r.2 x.2

-- Splice in MO355416 after the frozen definitions of indicator, pts and ker.
open Finset OMA.S_mo_355416

theorem gram_pts {k : ℕ} (x y : Fin k × Fin k) : gram pts x y = ker x y := by
  classical
  have mass (p : Fin k) : (∑ t, indicator p t) = 1 := by
    simp [indicator]
  have absInd (p t : Fin k) : |indicator p t| = indicator p t := by
    by_cases h : p = t <;> simp [indicator, h]
  have massAbs (p : Fin k) : (∑ t, |indicator p t|) = 1 := by
    simpa only [absInd] using mass p
  have diff (p q : Fin k) : (∑ t, |indicator p t - indicator q t|) =
      (if p = q then (0 : ℝ) else 2) := by
    by_cases hpq : p = q
    · subst q; simp
    · have entry (t : Fin k) : |indicator p t - indicator q t| = indicator p t + indicator q t := by
        by_cases hp : p = t
        · subst t; simp [indicator, Ne.symm hpq]
        · by_cases hq : q = t <;> norm_num [indicator, hp, hq]
      rw [if_neg hpq]
      simp only [entry, Finset.sum_add_distrib, mass]
      norm_num
  have size (u : Fin k × Fin k) : normOne (pts u) = 2 := by
    simp only [normOne, Fintype.sum_sum_type, pts, Sum.elim_inl, Sum.elim_inr, massAbs]
    norm_num
  have gap : normOne (pts x - pts y) =
      (if x.1 = y.1 then (0 : ℝ) else 2) + (if x.2 = y.2 then (0 : ℝ) else 2) := by
    simp only [normOne, Fintype.sum_sum_type, Pi.sub_apply, pts, Sum.elim_inl, Sum.elim_inr, diff]
  rw [gram, size, size, gap, ker]
  by_cases h1 : x.1 = y.1 <;> by_cases h2 : x.2 = y.2 <;> norm_num [indicator, h1, h2]

-- Splice inside namespace MO355416, after Prefix355416 definitions.
private theorem sumAgainst355 {k : ℕ} (f : Fin (k + 1) → ℝ) (r : Fin k) :
    (∑ i, f i * contrast r i) = f r.succ - f 0 := by
  classical
  simp [contrast, indicator, mul_sub, mul_ite, Finset.sum_sub_distrib]

theorem act {k : ℕ} (r : Fin k × Fin k) (x : Fin (k+1) × Fin (k+1)) :
    (∑ y, ker x y * rect r y) = (-4 : ℝ) * rect r x := by
  classical
  rw [Fintype.sum_prod_type]
  have row (i : Fin (k+1)) :
      (∑ j, ker x (i,j) * rect r (i,j)) =
      (ker x (i,r.2.succ) - ker x (i,0)) * contrast r.1 i := by
    calc
      _ = ∑ j, (ker x (i,j) * contrast r.1 i) * contrast r.2 j := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [rect, mul_assoc]
      _ = _ := by
        rw [sumAgainst355 (fun j => ker x (i,j) * contrast r.1 i) r.2]
        ring
  simp_rw [row]
  rw [sumAgainst355 (fun i => ker x (i,r.2.succ) - ker x (i,0)) r.1]
  have flip (i j : Fin (k+1)) : indicator i j = indicator j i := by
    simp [indicator, eq_comm]
  simp only [ker, rect, contrast, Prod.fst, Prod.snd]
  rw [flip r.1.succ x.1, flip r.2.succ x.2, flip 0 x.1, flip 0 x.2]
  ring

theorem independent {k : ℕ} : LinearIndependent ℝ (@rect k) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c h z
  have entry (r : Fin k × Fin k) : rect r (z.1.succ,z.2.succ) = if r = z then 1 else 0 := by
    by_cases h1 : r.1 = z.1 <;> by_cases h2 : r.2 = z.2 <;>
      simp [rect, contrast, indicator, Prod.ext_iff, h1, h2, Ne.symm (Fin.succ_ne_zero z.1), Ne.symm (Fin.succ_ne_zero z.2)]
  have H := congrFun h (z.1.succ,z.2.succ)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, entry, mul_ite] using H

private theorem pts_injective {k : ℕ} : Function.Injective (@pts k) := by
  intro x y he
  apply Prod.ext
  · by_contra h
    have H := congrFun he (Sum.inl x.1)
    simp [pts, indicator, Ne.symm h] at H
  · by_contra h
    have H := congrFun he (Sum.inr x.2)
    simp [pts, indicator, Ne.symm h] at H

end MO355416

open OMA.S_mo_355416 MO355416

theorem OMA.solution : type_of% @OMA.S_mo_355416.main := by
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  refine ⟨Fin (k+1) × Fin (k+1), Fin k × Fin k, Fin (k+1) ⊕ Fin (k+1),
    inferInstance, inferInstance, inferInstance, pts, pts_injective, by simp, rect, independent, ?_, ?_⟩
  · intro r
    refine ⟨-4, by norm_num, ?_⟩
    intro x
    simpa only [gram_pts] using act r x
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : 2 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    have h2 : (2:ℝ) < ((k:ℝ)+1)*ε := by linarith
    have hp : (0:ℝ) < (k:ℝ)+1 := by positivity
    nlinarith [mul_lt_mul_of_pos_right h2 hp]
