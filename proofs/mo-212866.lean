import OMAStatements.S_mo_212866
import Mathlib

-- Problem: mo-212866
-- Upstream: https://mathoverflow.net/questions/212866
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_212866

namespace OMA.Aux_mo_212866

variable {R S : Type*} [CommRing R] [Ring S] [Algebra R S]

lemma mc (μ : S →ₗ[R] S →ₗ[R] S) :
    (∀ x y z, assocDefect μ x y z = 0) ↔
    (∀ x y z, hochDiff2 μ x y z = gerstComp μ μ x y z) := by
  apply forall_congr' ; intro x
  apply forall_congr' ; intro y
  apply forall_congr' ; intro z
  have e : assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
    simp only [assocDefect, gerstComp, hochDiff2, add_mul, mul_add, mul_assoc,
      map_add, LinearMap.add_apply]
    abel
  rw [e, sub_eq_zero, eq_comm]

lemma pent (μ : S →ₗ[R] S →ₗ[R] S) (x y z w : S) :
    hochDiff3 (assocDefect μ) x y z w +
      μ x (assocDefect μ y z w) - assocDefect μ (μ x y) z w +
      assocDefect μ x (μ y z) w - assocDefect μ x y (μ z w) +
      μ (assocDefect μ x y z) w = 0 := by
  simp only [hochDiff3, assocDefect, add_mul, mul_add, sub_mul, mul_sub,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

end OMA.Aux_mo_212866

open OMA.Aux_mo_212866

theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  refine ⟨fun _ _ _ _ _ μ => mc μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _ μ ν
    constructor
    · constructor
      · intro h x y z
        have e := congrArg Prod.snd (h x 0 y 0 z 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at e
        unfold hochDiff2
        rw [eq_sub_iff_add_eq.mpr e]
        abel
      · intro h a u b v c w
        refine Prod.ext (mul_assoc a b c) ?_
        change a * b * w + (a * v + u * b + μ a b) * c + μ (a * b) c =
          a * (b * w + v * c + μ b c) + u * (b * c) + μ a (b * c)
        rw [← sub_eq_zero, ← neg_eq_zero, ← h a b c]
        simp only [hochDiff2, add_mul, mul_add, mul_assoc]
        abel
    · intro φ
      constructor
      · intro h x y
        have e := congrArg Prod.snd (h x 0 y 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at e
        rw [eq_sub_iff_add_eq.mpr e, hochDiff1]
        abel
      · intro h a u b v
        refine Prod.ext rfl ?_
        change a * v + u * b + μ a b + φ (a * b) =
          a * (v + φ b) + (u + φ a) * b + ν a b
        rw [sub_eq_iff_eq_add.mp (h a b), hochDiff1, mul_add, add_mul]
        abel
  · intro R S _ _ _ J M le μ hm hj kill van
    have shift (η : S →ₗ[R] S →ₗ[R] S) (he : ∀ x y, η x y ∈ J)
        (hk : ∀ x, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) (x y z : S) :
        assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
      simp only [assocDefect, hochDiff2, LinearMap.add_apply, map_add, mul_add, add_mul,
        (kill z _ (he x y)).2, (kill x _ (he y z)).1,
        (hk z _ (hm x y)).2, (hk x _ (hm y z)).1,
        (hk z _ (le (he x y))).2, (hk x _ (le (he y z))).1]
      abel
    refine ⟨?_, shift, ?_⟩
    · intro x y z w
      simpa only [(kill x _ (hj y z w)).1, (kill w _ (hj x y z)).2,
        (van _ (hm x y) z w).1, (van _ (hm y z) x w).2.1,
        (van _ (hm z w) x y).2.2, add_zero, sub_zero] using pent μ x y z w
    · constructor
      · rintro ⟨η, he, hk, ha⟩
        exact ⟨η, he, hk, fun x y z => sub_eq_zero.mp
          ((shift η he hk x y z).symm.trans (ha x y z))⟩
      · rintro ⟨η, he, hk, ha⟩
        exact ⟨η, he, hk, fun x y z => (shift η he hk x y z).trans
          (sub_eq_zero.mpr (ha x y z))⟩
  · intro R S _ _ _ φ N h
    have hn : (-φ) ^ N = 0 := by rw [neg_pow φ N, h, mul_zero]
    constructor
    · simpa only [sub_neg_eq_add, hn, sub_zero] using mul_neg_geom_sum (-φ) N
    · simpa only [sub_neg_eq_add, hn, sub_zero] using geom_sum_mul_neg (-φ) N
  · intro R S _ _ _ g μ h
    let ν : S →ₗ[R] S →ₗ[R] S := LinearMap.mk₂ R
      (fun x y : S => g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y)
      (by intros; simp only [map_add, add_mul, LinearMap.add_apply]; abel)
      (by intros; simp [smul_sub])
      (by intros; simp only [map_add, mul_add]; abel)
      (by intros; simp [smul_sub])
    refine ⟨ν, fun _ _ => rfl, (mc ν).mp ?_⟩
    intro x y z
    have e (a b : S) : a * b + ν a b =
        g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) := by
      change a * b + (_ - a * b) = _
      abel
    unfold assocDefect
    rw [e, e, e, e, g.symm_apply_apply, g.symm_apply_apply, sub_eq_zero]
    exact congrArg g (sub_eq_zero.mp (h _ _ _))
  · intro R A B C D _ _ _ _ _ _ _ _ _ d b d' b' f k hd hb x hx
    change (2 : R) • d x + b x x = 0 at hx
    change (2 : R) • d' (f x) + b' (f x) (f x) = 0
    simpa only [map_add, map_smul, hd, hb, map_zero] using congrArg k hx
