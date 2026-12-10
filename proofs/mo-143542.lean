import OMAStatements.S_mo_143542
import Mathlib

open OMA.S_mo_143542
open Finset

namespace OMA.P_mo_143542

lemma go_sum (f g : Nat → Rat) (n k : Nat) (a : Rat) :
    cauchyMul.go f g n k a = a + ∑ i ∈ range (k+1), f i * g (n-i) := by
  induction k generalizing a with
  | zero => simp [cauchyMul.go]
  | succ k ih =>
    rw [cauchyMul.go, ih]
    conv_rhs => rw [sum_range_succ]
    ring

lemma mk_mul (f g : Nat → Rat) :
    PowerSeries.mk (cauchyMul f g) = PowerSeries.mk f * PowerSeries.mk g := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [cauchyMul, go_sum]

lemma mk_deriv (f : Nat → Rat) :
    PowerSeries.mk (seriesDeriv f) = PowerSeries.derivative Rat (PowerSeries.mk f) := by
  apply PowerSeries.ext
  intro n
  simp [PowerSeries.coeff_derivative, seriesDeriv, mul_comm]

lemma mk_sub (f g : Nat → Rat) :
    PowerSeries.mk (seriesSub f g) = PowerSeries.mk f - PowerSeries.mk g := by
  apply PowerSeries.ext
  intro n
  simp [seriesSub]

lemma mk_const (a : Rat) :
    PowerSeries.mk (qPolyConst a).coeff = PowerSeries.C a := by
  apply PowerSeries.ext
  rintro (_ | n) <;> simp [qPolyConst, PowerSeries.coeff_C]

lemma const_mul (a : Rat) (u : Nat → Rat) (n : Nat) :
    cauchyMul (qPolyConst a).coeff u n = a * u n := by
  have h := congrArg (PowerSeries.coeff n) (mk_mul (qPolyConst a).coeff u)
  simpa [mk_const] using h

lemma end_const (g : QPoly) :
    IsAlgebraicEnd g ↔ ∃ c : Rat, ∀ n : Nat, g.coeff n = (qPolyConst c).coeff n := by
  constructor
  · intro h
    refine ⟨g.coeff 0, ?_⟩
    rintro (_ | n)
    · rfl
    · have hn := h n
      change ((n+1 : Nat) : Rat) * g.coeff (n+1) = 0 at hn
      exact (mul_eq_zero.mp hn).resolve_left (by positivity)
  · rintro ⟨c,h⟩ n
    change ((n+1 : Nat) : Rat) * g.coeff (n+1) = 0
    rw [h]
    simp [qPolyConst]

lemma integral (q : QPoly) : ∃ p : QPoly, ∀ n, (polyDeriv p).coeff n = q.coeff n := by
  refine ⟨⟨fun n => match n with | 0 => 0 | k+1 => q.coeff k / ((k+1 : Nat) : Rat),
    q.bound+1, ?_⟩, ?_⟩
  · rintro (_ | k) hk
    · omega
    · simp [q.vanish k (by omega)]
  · intro n
    change ((n+1 : Nat) : Rat) * (q.coeff n / ((n+1 : Nat) : Rat)) = q.coeff n
    field_simp

def sol (a : Rat) (v : Nat → Rat) (x : Rat) : Nat → Rat
  | 0 => x
  | n+1 => (v n + a * sol a v x n) / ((n+1 : Nat) : Rat)

def modC (a : Rat) : Rank1DMod := ⟨qPolyConst a⟩

lemma nablaC (a : Rat) (u : Nat → Rat) (n : Nat) :
    dmodNabla (modC a) u n = ((n+1 : Nat) : Rat) * u (n+1) - a * u n := by
  simp [dmodNabla, modC, seriesSub, seriesDeriv, const_mul]

lemma sol_eq (a : Rat) (v : Nat → Rat) (x : Rat) (n : Nat) :
    dmodNabla (modC a) (sol a v x) n = v n := by
  rw [nablaC, sol]
  field_simp
  <;> ring

lemma isoC (a : Rat) : HasIsoDeRhamEnd (modC a) := by
  let u0 := sol a (fun _ => 0) 1
  have h0 : IsHorizontal (modC a) u0 := sol_eq a (fun _ => 0) 1
  refine ⟨integral, fun v => ⟨sol a v 0, sol_eq a v 0⟩, ⟨u0,h0,⟨0,by norm_num [u0,sol]⟩,?_⟩,?_⟩
  · intro u hu
    refine ⟨u 0, ?_⟩
    intro n
    induction n with
    | zero => simp [u0,sol,seriesSmul]
    | succ n ih =>
      have h := hu n
      have h' := h0 n
      rw [nablaC] at h h'
      simp only [seriesSmul] at ih ⊢
      have hn : ((n+1 : Nat) : Rat) ≠ 0 := by positivity
      apply (mul_right_inj' hn).mp
      rw [← mul_assoc, mul_comm ((n+1 : Nat) : Rat) (u 0), mul_assoc]
      linear_combination h - u 0 * h' + a * ih
  · intro c
    refine ⟨qPolyConst c, (end_const _).2 ⟨c,fun _ => rfl⟩,fun u _ n => const_mul c u n,?_⟩
    intro g hg hg'
    obtain ⟨d,hd⟩ := (end_const g).1 hg
    have he := hg' u0 h0 0
    rw [show g.coeff = (qPolyConst d).coeff from funext hd, const_mul] at he
    have : d = c := by simpa [seriesSmul, u0,sol] using he
    subst d
    exact hd

lemma thetaC (a : Rat) (f : QLaur) (k : Int) :
    (dmodThetaInfty (modC a) f).coeff k = (k : Rat) * f.coeff k + a * f.coeff (k+1) := by
  simp [dmodThetaInfty,modC,laurMulPolyInv,qPolyConst,laurMulPolyInv.go,laurAdd,laurLogDeriv,laurSmul,laurShiftNeg]

lemma irregular : ¬ IsRegularAtInfty (modC 1) := by
  rintro ⟨f,B,hf,hB⟩
  obtain ⟨b,hb,hle⟩ := Int.exists_least_of_bdd
    (P := fun k => f.coeff k ≠ 0) ⟨f.valBound,fun k hk => le_of_not_gt (fun h => hk (f.vanishBelow k h))⟩ hf
  have hiter : ∀ m : Nat, (iterateTheta (modC 1) m f).coeff (b-m) ≠ 0 ∧
      ∀ k : Int, k < b-m → (iterateTheta (modC 1) m f).coeff k = 0 := by
    intro m
    induction m with
    | zero => exact ⟨by simpa [iterateTheta] using hb,fun k hk => by
        simp only [iterateTheta]; by_contra h; have := hle k h; omega⟩
    | succ m ih =>
      constructor
      · rw [iterateTheta, thetaC, ih.2 _ (by omega)]
        rw [show b-(↑(m+1) : Int)+1 = b-m by omega]
        simpa using ih.1
      · intro k hk
        rw [iterateTheta,thetaC,ih.2 _ (by omega),ih.2 _ (by omega)]
        simp
  let m : Nat := (b-B+1).toNat
  exact (hiter m).1 (hB m _ (by dsimp [m]; omega))

lemma regular : IsRegularAtInfty (modC 0) := by
  let f : QLaur := ⟨fun k => if k = 0 then 1 else 0,0,fun k hk => if_neg (by omega)⟩
  refine ⟨f,0,⟨0,by simp [f]⟩,?_⟩
  intro m
  induction m with
  | zero => exact f.vanishBelow
  | succ m ih =>
    intro k hk
    rw [iterateTheta,thetaC,ih k hk]
    simp

lemma comm (M : Rank1DMod) (g f : QPoly) (n : Nat) :
    seriesSub (dmodNabla M (qPolyMul g f).coeff) (cauchyMul g.coeff (dmodNabla M f.coeff)) n =
      (qPolyMul (polyDeriv g) f).coeff n := by
  change seriesSub (seriesSub (seriesDeriv (cauchyMul g.coeff f.coeff))
    (cauchyMul M.conn.coeff (cauchyMul g.coeff f.coeff)))
    (cauchyMul g.coeff (seriesSub (seriesDeriv f.coeff) (cauchyMul M.conn.coeff f.coeff))) n =
    cauchyMul (seriesDeriv g.coeff) f.coeff n
  have h : PowerSeries.mk (seriesSub (seriesSub (seriesDeriv (cauchyMul g.coeff f.coeff))
    (cauchyMul M.conn.coeff (cauchyMul g.coeff f.coeff)))
    (cauchyMul g.coeff (seriesSub (seriesDeriv f.coeff) (cauchyMul M.conn.coeff f.coeff)))) =
      PowerSeries.mk (cauchyMul (seriesDeriv g.coeff) f.coeff) := by
    simp only [mk_sub,mk_mul,mk_deriv,Derivation.leibniz,smul_eq_mul]
    ring
  simpa using congrArg (PowerSeries.coeff n) h

end OMA.P_mo_143542

open OMA.P_mo_143542

theorem OMA.solution : type_of% @OMA.S_mo_143542.main :=
  ⟨⟨modC 1,isoC 1,irregular⟩,⟨modC 0,isoC 0,regular⟩,comm,end_const,integral⟩
