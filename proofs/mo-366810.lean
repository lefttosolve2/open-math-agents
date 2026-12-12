import OMAStatements.S_mo_366810
import Mathlib

-- Problem: mo-366810
-- Upstream: https://mathoverflow.net/questions/366810
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Representation Module
open scoped DirectSum TensorProduct


namespace OMA.Aux_mo_366810

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]
  {V : I → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, FiniteDimensional ℂ (V k)]
  {W : Type} [AddCommGroup W] [Module ℂ W]

omit [DecidableEq G] in
theorem card_ne_zero : (Nat.card G : ℂ) ≠ 0 := by
  exact_mod_cast (Nat.card_pos (α := G)).ne'

theorem rank_sum [FiniteDimensional ℂ W] (R : Representation ℂ G W)
    (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0) :
    ∑ k, finrank ℂ (V k) * finrank ℂ (IntertwiningMap R (U k)) = finrank ℂ W := by
  have hc : (Nat.card G : ℂ) ≠ 0 := card_ne_zero
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hc
  suffices h : ∑ k, (finrank ℂ (V k) : ℂ) *
      (finrank ℂ (IntertwiningMap R (U k)) : ℂ) = (finrank ℂ W : ℂ) by
    exact_mod_cast h
  calc
    _ = ∑ k, ∑ g : G, (Nat.card G : ℂ)⁻¹ *
        ((finrank ℂ (V k) : ℂ) * (U k).character g) * R.character g⁻¹ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← card_inv_mul_sum_char_mul_char_eq_finrank R (U k)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      ring
    _ = ∑ g : G, (Nat.card G : ℂ)⁻¹ *
        (∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g) * R.character g⁻¹ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by
      simp only [table]
      rw [Finset.sum_eq_single (1 : G)]
      · simp
      · intro g _ hg
        simp [hg]
      · simp

omit [DecidableEq G] in
theorem subrep_split (R : Representation ℂ G W) (K : Subrepresentation R) :
    ∃ P : IntertwiningMap R K.toRepresentation,
      ∀ x : K.toSubmodule, P (x : W) = x := by
  let : NeZero (Nat.card G : ℂ) := ⟨card_ne_zero⟩
  let inc : IntertwiningMap K.toRepresentation R :=
    K.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap _ _ (by intros; rfl)
  let incG := IntertwiningMap.equivLinearMapAsModule _ _ inc
  have hinc : Function.Injective incG := by
    intro x y h
    exact Subtype.ext h
  obtain ⟨p, hp⟩ := MonoidAlgebra.exists_leftInverse_of_injective incG
    (LinearMap.ker_eq_bot.mpr hinc)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule R K.toRepresentation).symm p, ?_⟩
  intro x
  exact DFunLike.congr_fun hp x

theorem eval_injective [FiniteDimensional ℂ W] (R : Representation ℂ G W)
    (U : ∀ k, Representation ℂ G (V k))
    (table : ∀ g : G, ∑ k, (finrank ℂ (V k) : ℂ) * (U k).character g =
      if g = 1 then (Nat.card G : ℂ) else 0)
    {A : I → Type} [∀ k, Fintype (A k)]
    (b : ∀ k, Basis (A k) ℂ (IntertwiningMap R (U k))) :
    Function.Injective (LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap) := by
  let E : W →ₗ[ℂ] (∀ k, A k → V k) :=
    LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
  change Function.Injective E
  apply LinearMap.ker_eq_bot.mp
  let K : Subrepresentation R :=
    ⟨LinearMap.ker E, by
      intro g x hx
      change E x = 0 at hx
      change E (R g x) = 0
      funext k a
      change b k a (R g x) = 0
      rw [(b k a).isIntertwining]
      have h : b k a x = 0 := congrFun (congrFun hx k) a
      rw [h, map_zero]⟩
  obtain ⟨P, hP⟩ := subrep_split R K
  have hzero (k : I) (f : IntertwiningMap K.toRepresentation (U k)) : f = 0 := by
    ext x
    let h := f.comp P
    change f x = 0
    rw [← hP x]
    change h (x : W) = 0
    have hx : E (x : W) = 0 := x.property
    rw [← (b k).sum_repr h, IntertwiningMap.sum_apply]
    apply Finset.sum_eq_zero
    intro a _
    have ha : b k a (x : W) = 0 := congrFun (congrFun hx k) a
    rw [IntertwiningMap.smul_apply, ha, smul_zero]
  have hrank (k : I) : finrank ℂ (IntertwiningMap K.toRepresentation (U k)) = 0 := by
    apply Module.finrank_zero_iff.mpr
    exact ⟨fun f h => (hzero k f).trans (hzero k h).symm⟩
  have hK := rank_sum K.toRepresentation U table
  simp only [hrank, mul_zero, Finset.sum_const_zero] at hK
  exact Submodule.finrank_eq_zero.mp hK.symm

end OMA.Aux_mo_366810

theorem OMA.solution : type_of% @OMA.S_mo_366810.main := by
  classical
  intro G I groupG fintypeG decEqG fintypeI V addV moduleV finiteV U irreducible table i j X n C
  have hc : (Nat.card G : ℂ) ≠ 0 := OMA.Aux_mo_366810.card_ne_zero
  let : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hc
  refine ⟨?_, ⟨fun k => Module.finBasis ℂ (IntertwiningMap X (U k))⟩, ?_⟩
  · intro k
    change (finrank ℂ (IntertwiningMap X (U k)) : ℂ) = _
    rw [← card_inv_mul_sum_char_mul_char_eq_finrank X (U k)]
    simp only [X, char_tensor, Pi.mul_apply]
  · intro b
    let E : TensorProduct ℂ (V i) (V j) →ₗ[ℂ] (∀ k, Fin (n k) → V k) :=
      LinearMap.pi fun k => LinearMap.pi fun a => (b k a).toLinearMap
    have hinj : Function.Injective E := OMA.Aux_mo_366810.eval_injective X U table b
    have hdim : finrank ℂ (TensorProduct ℂ (V i) (V j)) =
        finrank ℂ (∀ k, Fin (n k) → V k) := by
      rw [Module.finrank_pi_fintype]
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      simpa only [X, n, mul_comm] using (OMA.Aux_mo_366810.rank_sum X U table).symm
    let e := LinearEquiv.ofInjectiveOfFinrankEq E hinj hdim
    refine ⟨e.trans C.symm, ?_⟩
    have he (x : TensorProduct ℂ (V i) (V j)) (k : I) (a : Fin (n k)) :
        C ((e.trans C.symm) x) k a = b k a x := by
      change C (C.symm (e x)) k a = _
      rw [C.apply_symm_apply]
      change (e.toLinearMap x) k a = _
      rw [LinearEquiv.coe_ofInjectiveOfFinrankEq]
      rfl
    exact ⟨he, fun g x k a => by rw [he, he, (b k a).isIntertwining]⟩
