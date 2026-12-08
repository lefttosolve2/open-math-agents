import OMAStatements.S_mo_269516
import Mathlib

open OMA.S_mo_269516 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  set w := AdjoinRoot.root P
  set x := AdjoinRoot.of P X
  have hw : w ^ 2 = x ^ 4 + x := by
    simpa [P, sub_eq_zero, w, x] using AdjoinRoot.mk_self (f := P)
  have hmul : (w - x ^ 2) * (w + x ^ 2) = x := by linear_combination hw
  have hdeg : P.degree ≠ 0 := by
    rw [show P.degree = 2 from degree_X_pow_sub_C two_pos _]; norm_num
  have hx0 : x ≠ 0 := fun h =>
    X_ne_zero (AdjoinRoot.of.injective_of_degree_ne_zero hdeg (h.trans (map_zero _).symm))
  have hxm : x ∈ Ideal.span {x, w} := Ideal.subset_span (by simp)
  have hwm : w ∈ Ideal.span {x, w} := Ideal.subset_span (by simp)
  have hdx : w - x ^ 2 ∣ x := Dvd.intro _ hmul
  have hs : Ideal.span {w - x ^ 2} = Ideal.span {x, w} := by
    refine le_antisymm (Ideal.span_le.2 (Set.singleton_subset_iff.2
      (Ideal.sub_mem _ hwm (Ideal.pow_mem_of_mem _ hxm 2 two_pos)))) (Ideal.span_le.2 ?_)
    refine Set.insert_subset_iff.2 ⟨Ideal.mem_span_singleton.2 hdx, Set.singleton_subset_iff.2
      (Ideal.mem_span_singleton.2 ?_)⟩
    simpa using dvd_add (dvd_refl (w - x ^ 2)) (dvd_pow hdx two_ne_zero)
  let φ := AdjoinRoot.lift (evalRingHom (0 : ℂ)) (0 : ℂ) (f := P)
    (by dsimp [P]; rw [eval₂_sub, eval₂_X_pow, eval₂_C]; simp)
  have hker : RingHom.ker φ = Ideal.span {x, w} := by
    refine le_antisymm (fun z hz => ?_) (Ideal.span_le.2
      (Set.insert_subset_iff.2 ⟨by simp [φ, x], Set.singleton_subset_iff.2 (AdjoinRoot.lift_root _)⟩))
    induction z using AdjoinRoot.induction_on with
    | ih g =>
      rw [RingHom.mem_ker] at hz
      have h0 : (g.coeff 0).coeff 0 = 0 := by
        rw [coeff_zero_eq_eval_zero]
        simpa [φ, AdjoinRoot.lift_mk, eval₂_at_zero] using hz
      obtain ⟨s, hs1⟩ : X ∣ g - C (g.coeff 0) := X_dvd_iff.2 (by simp)
      obtain ⟨q, hq⟩ : X ∣ g.coeff 0 := X_dvd_iff.2 h0
      have e : g = X * s + C (X * q) := by rw [← hq]; linear_combination hs1
      rw [e, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hwm) (Ideal.mul_mem_right _ _ hxm)
  have hp : (Ideal.span {w - x ^ 2}).IsPrime := by
    rw [hs, ← hker]; exact RingHom.ker_isPrime φ
  rw [show AdjoinRoot.of P (X ^ 2) = x ^ 2 from map_pow _ _ _]
  exact ⟨(Ideal.span_singleton_prime fun h0 => hx0 (by rw [← hmul, h0, zero_mul])).mp hp, hs⟩
