import OMAStatements.S_mo_382740
import Mathlib

-- Problem: mo-382740
-- Upstream: https://mathoverflow.net/questions/382740
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_382740
open OMA.S_mo_382740

section General
variable {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
variable (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
variable (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A)

private theorem transfer_all (hd : IsSuperDGA σ d)
    (hc : IsContraction σ d σH i p h) :
    (∀ a b c : H, transferredM2 i p (transferredM2 i p a b) c =
      transferredM2 i p a (transferredM2 i p b c)) ∧
    IsStasheffA4 σH (transferredM2 i p) (transferredM3 σH i p h) := by
  rcases hd with ⟨hs, _, hanti, hleib⟩
  rcases hc with ⟨_, _, hi, hp, hh, his, _, _⟩
  have cyc_mul (x y : A) (hx : d x = 0) (hy : d y = 0) : d (x*y) = 0 := by
    rw [hleib, hx, hy, zero_mul, mul_zero, add_zero]
  have cyc_sigma (x : A) (hx : d x = 0) : d (σ x) = 0 := by
    rw [hanti, hx, map_zero, neg_zero]
  have bleft (u v : A) (hv : d v = 0) : p (d u * v) = 0 := by
    have e := hp (u*v)
    rwa [hleib, hv, mul_zero, add_zero] at e
  have bright (u v : A) (hu : d u = 0) : p (u * d v) = 0 := by
    have e := hp (σ u * v)
    rwa [hleib, cyc_sigma u hu, hs, zero_mul, zero_add] at e
  have qeq (u : A) : i (p u) = u - d (h u) - h (d u) := by
    apply eq_sub_of_add_eq
    apply eq_sub_of_add_eq ?_ 
    rw [add_assoc, add_comm (h (d u)) (d (h u)), ← hh]
    abel
  have hdh (u : A) (hu : d u = 0) : d (h u) = u - i (p u) := by
    simpa only [hu, map_zero, add_zero] using (hh u).symm
  have lq (u v : A) (hv : d v = 0) :
      p (i (p u) * v) = p (u*v) - p (h (d u)*v) := by
    rw [qeq, sub_mul, sub_mul, map_sub, map_sub, bleft _ _ hv, sub_zero]
  have rq (u v : A) (hu : d u = 0) :
      p (u * i (p v)) = p (u*v) - p (u*h (d v)) := by
    rw [qeq, mul_sub, mul_sub, map_sub, map_sub, bright _ _ hu, sub_zero]
  constructor
  · intro a b c
    unfold transferredM2
    rw [lq _ _ (hi c), rq _ _ (hi a), cyc_mul _ _ (hi a) (hi b),
      cyc_mul _ _ (hi b) (hi c), map_zero, zero_mul, mul_zero, map_zero,
      sub_zero, sub_zero, mul_assoc]
  · let T (x y z : A) := h (x*y)*z - σ x*h (y*z)
    have dt (x y z : A) (hx : d x = 0) (hy : d y = 0) (hz : d z = 0) :
        d (T x y z) = x * i (p (y*z)) - i (p (x*y)) * z := by
      dsimp only [T]
      rw [map_sub, hleib, hleib, cyc_sigma x hx, hz, mul_zero, zero_mul,
        add_zero, zero_add, hs, hdh _ (cyc_mul _ _ hx hy), hdh _ (cyc_mul _ _ hy hz)]
      noncomm_ring
    intro a b c e
    simp only [transferredM2, transferredM3, ← his]
    change p (i (p (T (i a) (i b) (i c))) * i e) +
      p (σ (i a) * i (p (T (i b) (i c) (i e)))) =
      p (T (i (p (i a*i b))) (i c) (i e)) -
      p (T (i a) (i (p (i b*i c))) (i e)) +
      p (T (i a) (i b) (i (p (i c*i e))))
    rw [lq _ _ (hi e), rq _ _ (cyc_sigma _ (hi a))]
    have eqA :
        T (i a) (i b) (i c) * i e - h (d (T (i a) (i b) (i c))) * i e +
        (σ (i a)*T (i b) (i c) (i e) - σ (i a)*h (d (T (i b) (i c) (i e)))) =
        T (i (p (i a*i b))) (i c) (i e) -
        T (i a) (i (p (i b*i c))) (i e) +
        T (i a) (i b) (i (p (i c*i e))) +
        d (σ (h (i a*i b)) * h (i c*i e)) := by
      rw [dt _ _ _ (hi a) (hi b) (hi c), dt _ _ _ (hi b) (hi c) (hi e),
        hleib, hanti, hs, hdh _ (cyc_mul _ _ (hi a) (hi b)),
        hdh _ (cyc_mul _ _ (hi c) (hi e))]
      dsimp only [T]
      simp only [map_sub, map_mul]
      noncomm_ring
    have ep := congrArg p eqA
    simpa only [map_add, map_sub, hp, add_zero] using ep

end General
end OMA.Aux_mo_382740

namespace OMA.Aux_mo_382740
open OMA.S_mo_382740
section GeneralRest
variable {A H : Type} [Ring A] [Algebra ℚ A] [AddCommGroup H] [Module ℚ H]
variable (σ : A →ₐ[ℚ] A) (d : A →ₗ[ℚ] A)
variable (σH : H →ₗ[ℚ] H) (i : H →ₗ[ℚ] A) (p : A →ₗ[ℚ] H) (h : A →ₗ[ℚ] A)

private theorem massey_all (hd : IsSuperDGA σ d)
    (hc : IsContraction σ d σH i p h) :
    ∀ a b c : H,
        transferredM2 i p a b = 0 → transferredM2 i p b c = 0 →
        d (h (i a * i b) * i c - i (σH a) * h (i b * i c)) = 0 ∧
        ∀ u' v' : A, d u' = i a * i b → d v' = i b * i c →
          d (u' * i c - i (σH a) * v') = 0 ∧
          p (u' * i c - i (σH a) * v') - transferredM3 σH i p h a b c =
            transferredM2 i p (p (u' - h (i a * i b))) c -
              transferredM2 i p (σH a) (p (v' - h (i b * i c))) := by
  rcases hd with ⟨hs, _, hanti, hl⟩
  rcases hc with ⟨_, _, hi, hp, hh, his, _, _⟩
  have hdh (u : A) (hu : d u = 0) : d (h u) = u - i (p u) := by
    simpa only [hu, map_zero, add_zero] using (hh u).symm
  have cleft (u v : A) (hu : d u = 0) (hv : d v = 0) :
      p (i (p u) * v) = p (u*v) := by
    have e := hp (h u * v)
    rw [hl, hv, mul_zero, add_zero, hdh _ hu, sub_mul, map_sub, sub_eq_zero] at e
    exact e.symm
  have cright (u v : A) (hu : d u = 0) (hv : d v = 0) :
      p (u * i (p v)) = p (u*v) := by
    have e := hp (σ u * h v)
    rw [hl, hanti, hu, map_zero, neg_zero, hs, zero_mul, zero_add,
      hdh _ hv, mul_sub, map_sub, sub_eq_zero] at e
    exact e.symm
  intro a b c hab hbc
  unfold transferredM2 at hab hbc
  have hab' : d (h (i a*i b)) = i a*i b := by
    rw [hdh, hab, map_zero, sub_zero]
    rw [hl, hi, hi, zero_mul, mul_zero, add_zero]
  have hbc' : d (h (i b*i c)) = i b*i c := by
    rw [hdh, hbc, map_zero, sub_zero]
    rw [hl, hi, hi, zero_mul, mul_zero, add_zero]
  have coc (u v : A) (hu : d u = i a * i b) (hv : d v = i b * i c) :
      d (u*i c - i (σH a)*v) = 0 := by
    rw [map_sub, hl, hl, hu, hv, hi, hi, mul_zero, zero_mul, add_zero, zero_add,
      ← his, hs, mul_assoc, sub_self]
  refine ⟨coc _ _ hab' hbc', ?_⟩
  intro u v hu hv
  refine ⟨coc _ _ hu hv, ?_⟩
  have cu : d (u - h (i a*i b)) = 0 := by rw [map_sub, hu, hab', sub_self]
  have cv : d (v - h (i b*i c)) = 0 := by rw [map_sub, hv, hbc', sub_self]
  unfold transferredM2 transferredM3
  rw [cleft _ _ cu (hi c), cright _ _ (hi _) cv, sub_mul, mul_sub]
  simp only [map_sub]
  abel

private theorem gauge_all (hd : IsSuperDGA σ d)
    (hc : IsContraction σ d σH i p h) :
    ∀ f2 : H →ₗ[ℚ] H →ₗ[ℚ] H,
        (∀ x y : H, σH (f2 x y) = -f2 (σH x) (σH y)) →
        IsStasheffA4 σH (transferredM2 i p)
          (fun a b c =>
            transferredM3 σH i p h a b c +
              hochschildCoboundary σH (transferredM2 i p) f2 a b c) := by
  obtain ⟨assoc, st⟩ := transfer_all σ d σH i p h hd hc
  rcases hc with ⟨_, _, _, _, _, his, hps, _⟩
  let M := transferredM2 i p
  have ma (a b c : H) : M (a+b) c = M a c + M b c := by
    simp only [M, transferredM2, map_add, add_mul]
  have am (a b c : H) : M a (b+c) = M a b + M a c := by
    simp only [M, transferredM2, map_add, mul_add]
  have ms (a b c : H) : M (a-b) c = M a c - M b c := by
    simp only [M, transferredM2, map_sub, sub_mul]
  have sm (a b c : H) : M a (b-c) = M a b - M a c := by
    simp only [M, transferredM2, map_sub, mul_sub]
  have par (a b : H) : σH (M a b) = M (σH a) (σH b) := by
    simp only [M, transferredM2, ← hps, ← his, map_mul]
  change ∀ a b c : H, M (M a b) c = M a (M b c) at assoc
  change IsStasheffA4 σH M (transferredM3 σH i p h) at st
  intro f _
  have cob : IsStasheffA4 σH M (hochschildCoboundary σH M f) := by
    intro a b c e
    simp only [hochschildCoboundary, ma, am, ms, sm, par, assoc]
    abel
  intro a b c e
  change M (transferredM3 σH i p h a b c + hochschildCoboundary σH M f a b c) e +
    M (σH a) (transferredM3 σH i p h b c e + hochschildCoboundary σH M f b c e) =
    (transferredM3 σH i p h (M a b) c e + hochschildCoboundary σH M f (M a b) c e) -
    (transferredM3 σH i p h a (M b c) e + hochschildCoboundary σH M f a (M b c) e) +
    (transferredM3 σH i p h a b (M c e) + hochschildCoboundary σH M f a b (M c e))
  rw [ma, am]
  have hs := st a b c e
  have hh := cob a b c e
  calc
    _ = (M (transferredM3 σH i p h a b c) e + M (σH a) (transferredM3 σH i p h b c e)) +
      (M (hochschildCoboundary σH M f a b c) e + M (σH a) (hochschildCoboundary σH M f b c e)) := by abel
    _ = _ := by rw [hs, hh]; abel

end GeneralRest
end OMA.Aux_mo_382740

namespace OMA.Aux_mo_382740
open OMA.S_mo_382740

private theorem pe_add (a b : PeriodicEnd3) : a+b =
    ⟨a.e0+b.e0,a.e1+b.e1,a.o0+b.o0,a.o1+b.o1⟩ := rfl
private theorem pe_sub (a b : PeriodicEnd3) : a-b =
    ⟨a.e0-b.e0,a.e1-b.e1,a.o0-b.o0,a.o1-b.o1⟩ := rfl
private theorem pe_neg (a : PeriodicEnd3) : -a =
    ⟨-a.e0,-a.e1,-a.o0,-a.o1⟩ := rfl
private theorem pe_zero : (0 : PeriodicEnd3) =
    ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩ := rfl
private theorem pe_mul (a b : PeriodicEnd3) : a*b =
    ⟨a.e0*b.e0+a.o0*b.o1,a.e1*b.e1+a.o1*b.o0,
      a.e0*b.o0+a.o0*b.e1,a.e1*b.o1+a.o1*b.e0⟩ := rfl
private theorem tp_add (a b : TruncPoly3) : a+b =
    ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2⟩ := rfl
private theorem tp_sub (a b : TruncPoly3) : a-b =
    ⟨a.c0-b.c0,a.c1-b.c1,a.c2-b.c2⟩ := rfl
private theorem tp_neg (a : TruncPoly3) : -a = ⟨-a.c0,-a.c1,-a.c2⟩ := rfl
private theorem tp_mul (a b : TruncPoly3) : a*b =
    ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,a.c0*b.c2+a.c1*b.c1+a.c2*b.c0⟩ := rfl
private theorem pd (a : PeriodicEnd3) : periodicDiff a =
    ⟨⟨0,a.o1.c0,a.o1.c1+a.o0.c0⟩,⟨0,a.o1.c0,a.o0.c0+a.o1.c1⟩,
      ⟨0,a.e1.c0-a.e0.c0,a.e1.c1-a.e0.c1⟩,⟨0,0,a.e0.c0-a.e1.c0⟩⟩ := rfl
private theorem ps (a : PeriodicEnd3) : periodicSigma a = ⟨a.e0,a.e1,-a.o0,-a.o1⟩ := rfl
private theorem ei (a : ExtSpace3) : extInc a =
    ⟨⟨a.1.1,0,a.1.2⟩,⟨a.1.1,0,0⟩,⟨a.2.1,0,0⟩,⟨0,-a.2.1,a.2.2⟩⟩ := rfl
private theorem ep (a : PeriodicEnd3) : extProj a =
    ((a.e0.c0,a.e0.c2-a.e1.c2),(a.o0.c0,a.o0.c1+a.o1.c2)) := rfl
private theorem eh (a : PeriodicEnd3) : extHom a =
    ⟨⟨0,0,0⟩,⟨a.o0.c1,a.o0.c2,0⟩,⟨0,0,0⟩,⟨a.e0.c1,a.e1.c2,0⟩⟩ := rfl
private theorem es (a : ExtSpace3) : extSigma a = (a.1,(-a.2.1,-a.2.2)) := rfl
private theorem ezero : (0 : ExtSpace3) = ((0,0),(0,0)) := rfl

private theorem concrete_dga : IsSuperDGA periodicSigma periodicDiff := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intros
    simp only [pd, ps, pe_zero, pe_neg, pe_add, pe_mul, tp_neg, tp_add, tp_mul, neg_neg,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact True.intro | constructor | ring1)

private theorem concrete_contraction :
    IsContraction periodicSigma periodicDiff extSigma extInc extProj extHom := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro a
    try { rcases a with ⟨⟨_,_⟩,⟨_,_⟩⟩ }
    simp only [es, ei, ep, eh, ps, pd, pe_zero, pe_sub, pe_add, pe_neg, tp_sub,
      tp_add, tp_neg, ezero, Prod.mk.injEq, neg_neg, sub_zero, zero_add,
      PeriodicEnd3.mk.injEq, TruncPoly3.mk.injEq]
    repeat' (first | exact True.intro | constructor | rfl | ring1)

private theorem concrete_rest :
     (∀ x : ExtSpace3, extHom (extInc x) = 0) ∧
     (∀ a : PeriodicEnd3, extProj (extHom a) = 0) ∧
     (∀ a : PeriodicEnd3, extHom (extHom a) = 0) ∧
     transferredM2 extInc extProj extY extY = 0 ∧
     transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ ∧
     (-extZ : ExtSpace3) ≠ 0 ∧
     ∀ f2 : ExtSpace3 →ₗ[ℚ] ExtSpace3 →ₗ[ℚ] ExtSpace3,
       (∀ x y : ExtSpace3, extSigma (f2 x y) = -f2 (extSigma x) (extSigma y)) →
       transferredM3 extSigma extInc extProj extHom extY extY extY +
         hochschildCoboundary extSigma (transferredM2 extInc extProj) f2 extY extY extY ≠ 0 := by
  have m2yy : transferredM2 extInc extProj extY extY = 0 := by
    simp only [transferredM2, extY, ei, ep, pe_mul, tp_mul, tp_add, ezero, Prod.mk.injEq]
    norm_num
  have m3yyy : transferredM3 extSigma extInc extProj extHom extY extY extY = -extZ := by
    simp only [transferredM3, extY, extZ, ei, ep, es, eh, pe_mul, tp_mul, tp_add,
      pe_sub, tp_sub, Prod.neg_mk, Prod.mk.injEq]
    norm_num
  refine ⟨?_, ?_, ?_, m2yy, m3yyy, ?_, ?_⟩
  · intro a
    rw [ei, eh, pe_zero]
  · intro a
    simp only [eh, ep, ezero, Prod.mk.injEq]
    norm_num
  · intro a
    rw [eh, eh, pe_zero]
  · intro e
    have he := congrArg (fun x : ExtSpace3 => x.1.1) e
    norm_num [extZ] at he
  · intro f _ e
    rw [m3yyy] at e
    unfold hochschildCoboundary at e
    rw [m2yy, map_zero, LinearMap.zero_apply, map_zero, sub_zero, add_zero] at e
    have he := congrArg (fun x : ExtSpace3 => x.1.1) e
    simp only [Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.fst_zero, extZ,
      transferredM2, extY, ei, es, ep, pe_mul, tp_mul, tp_add] at he
    norm_num at he

end OMA.Aux_mo_382740

open OMA.Aux_mo_382740 in
theorem OMA.solution : type_of% @OMA.S_mo_382740.main := by
  exact ⟨fun _ _ _ _ _ _ σ d σH i p h hd hc => transfer_all σ d σH i p h hd hc,
    fun _ _ _ _ _ _ σ d σH i p h hd hc => massey_all σ d σH i p h hd hc,
    fun _ _ _ _ _ _ σ d σH i p h hd hc => gauge_all σ d σH i p h hd hc,
    concrete_dga, concrete_contraction, concrete_rest⟩
