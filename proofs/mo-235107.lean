import OMAStatements.S_mo_235107
import Mathlib

/-!
# Proof of mo-235107: Nilpotent endomorphisms on a line bundle over a reduced ringed space

Transfers each stalk endomorphism `germ u p` across `line p : M p ≃ₗ[R p] R p` to an
endomorphism of `R p`, shows `(germ u p) ^ n = 0` forces its action on `(line p).symm 1`
to be nilpotent in the reduced ring `R p`, and concludes `u = 0` by injectivity of `germ`.
-/

namespace OMA.P_mo_235107

private lemma nilpotent_end_of_equiv {R M : Type*} [CommRing R] [IsReduced R]
    [AddCommGroup M] [Module R M] (e : M ≃ₗ[R] R)
    (T : Module.End R M) (n : ℕ) (hn : 0 < n) (hT : T ^ n = 0) :
    T = 0 := by
  let a : R := e (T (e.symm 1))
  have hpow : ∀ k : ℕ, e ((T ^ k) (e.symm 1)) = a ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcomm : ∀ m : M, T m = e.symm (a * e m) := by
        intro m
        have hm : m = e m • e.symm 1 := by
          apply e.injective
          simp
        calc T m = T (e m • e.symm 1) := by rw [← hm]
          _ = e m • T (e.symm 1) := T.map_smul _ _
          _ = e.symm (e (e m • T (e.symm 1))) := (e.symm_apply_apply _).symm
          _ = e.symm (a * e m) := by simp [a, smul_eq_mul, mul_comm]
      calc e ((T ^ (k + 1)) (e.symm 1))
          = e (T ((T ^ k) (e.symm 1))) := by simp [pow_succ']
        _ = e (e.symm (a * e ((T ^ k) (e.symm 1)))) := by rw [hcomm]
        _ = a * e ((T ^ k) (e.symm 1)) := e.apply_symm_apply _
        _ = a * a ^ k := by rw [ih]
        _ = a ^ (k + 1) := (pow_succ' a k).symm
  have ha_nil : a ^ n = 0 := by
    rw [← hpow n, hT]
    simp
  have ha0 : a = 0 := IsNilpotent.eq_zero ⟨n, ha_nil⟩
  ext m
  have hm : m = e m • e.symm 1 := by
    apply e.injective
    simp
  calc T m = T (e m • e.symm 1) := by rw [← hm]
    _ = e m • T (e.symm 1) := T.map_smul _ _
    _ = e.symm (e (e m • T (e.symm 1))) := (e.symm_apply_apply _).symm
    _ = e.symm (e m * a) := by simp [a, smul_eq_mul]
    _ = 0 := by simp [ha0]

theorem main_proof : ∀ {P : Type*} (R M : P → Type*)
    [∀ p, CommRing (R p)] [∀ p, IsReduced (R p)]
    [∀ p, AddCommGroup (M p)] [∀ p, Module (R p) (M p)]
    (line : ∀ p, M p ≃ₗ[R p] R p)
    {H : Type*} [Zero H]
    (germ : H → ∀ p, Module.End (R p) (M p)),
    Function.Injective germ → germ 0 = 0 →
    ∀ (u : H) (n : ℕ), 0 < n →
      (∀ p, germ u p ^ n = 0) → u = 0 := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n hn hnil
  apply hinj
  rw [h0]
  funext p
  exact nilpotent_end_of_equiv (line p) (germ u p) n hn (hnil p)

end OMA.P_mo_235107

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := OMA.P_mo_235107.main_proof
