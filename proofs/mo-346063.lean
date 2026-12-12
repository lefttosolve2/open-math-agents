import OMAStatements.S_mo_346063
import Mathlib

-- Problem: mo-346063
-- Upstream: https://mathoverflow.net/questions/346063
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_346063
open OMA.S_mo_346063
variable {K A B E : Type} {R : PosRingData K}
variable (M : InnerModData R A)

lemma az (x : A) : M.add x M.zero = x := by rw [M.add_comm, M.zero_add]

lemma cancel {x y z : A} (h : M.add x y = M.add x z) : y = z := by
  have t := congrArg (M.add (M.neg x)) h
  rwa [← M.add_assoc, ← M.add_assoc, M.add_comm (M.neg x), M.add_neg,
    M.zero_add, M.zero_add] at t

lemma mz (N : InnerModData R B) (f : A → B)
    (hf : ∀ x y, f (M.add x y) = N.add (f x) (f y)) : f M.zero = N.zero := by
  apply cancel N (x := f M.zero)
  rw [← hf, M.zero_add, az]

lemma iz (x : A) : M.ip M.zero x = R.zero :=
  mz M (lineInnerMod R) (fun y => M.ip y x) (fun a b => M.ip_add_left a b x)

lemma rz (R : PosRingData K) (x : K) : R.add x R.zero = x := az (lineInnerMod R) x

lemma diff (x y z : A) : M.add x (M.neg y) = z ↔ x = M.add y z := by
  constructor
  · intro h
    rw [← h, M.add_comm y, M.add_assoc, M.add_comm (M.neg y), M.add_neg, az]
  · intro h
    rw [h, M.add_comm y, M.add_assoc, M.add_neg, az]

lemma test {x y : A} (hx : M.ip x x = M.ip y x) (hy : M.ip x y = M.ip y y) :
    x = y := by
  have e : M.ip x (M.add x (M.neg y)) = M.ip y (M.add x (M.neg y)) := by
    rw [M.ip_symm x, M.ip_symm y, M.ip_add_left, M.ip_add_left, hx, M.ip_symm y x]
    congr 1
    apply cancel (lineInnerMod R) (x := M.ip y x)
    change R.add _ _ = R.add _ _
    conv => rhs; lhs; rw [M.ip_symm, hy]
    rw [← M.ip_add_left, ← M.ip_add_left, M.add_neg, iz, iz]
  have h : M.add x (M.neg y) = M.zero := by
    apply M.ip_self_zero
    rw [M.ip_add_left, e, ← M.ip_add_left, M.add_neg, iz]
  exact ((diff M _ _ _).mp h).trans (az M y)

variable {L : InnerModData R A} {P : InnerModData R B} {Q : InnerModData R E}
variable (C : DolbeaultComplex L P Q)

lemma energy (x y : B) : P.ip (laplacian C x) y =
    R.add (L.ip (C.d₀s x) (C.d₀s y)) (Q.ip (C.d₁ x) (C.d₁ y)) := by
  rw [laplacian, P.ip_add_left, C.d₀_adj, P.ip_symm (C.d₁s _), ← C.d₁_adj, Q.ip_symm]

lemma harm (x : B) : laplacian C x = P.zero ↔ C.d₁ x = Q.zero ∧ C.d₀s x = L.zero := by
  constructor
  · intro h
    have t := (energy C x x).symm
    rw [h, iz] at t
    obtain ⟨a,b⟩ := R.nonneg_add_eq_zero _ _ (L.ip_nonneg _) (Q.ip_nonneg _) t
    exact ⟨Q.ip_self_zero _ b, L.ip_self_zero _ a⟩
  · rintro ⟨a,b⟩
    rw [laplacian, a, b, mz L P _ C.d₀_add, mz Q P _ C.d₁s_add, P.zero_add]

lemma orth {h : B} (hh : laplacian C h = P.zero) (b : A) (g : E) :
    P.ip h (C.d₀ b) = R.zero ∧ P.ip h (C.d₁s g) = R.zero ∧
    P.ip (C.d₀ b) (C.d₁s g) = R.zero := by
  obtain ⟨u,v⟩ := (harm C h).mp hh
  exact ⟨by rw [P.ip_symm, C.d₀_adj, v, L.ip_symm, iz],
    by rw [← C.d₁_adj, u, iz], by rw [← C.d₁_adj, C.dd_zero, iz]⟩

lemma proj {h t : B} (ht : laplacian C t = P.zero) (b : A) (g : E) :
    P.ip (P.add h (P.add (C.d₀ b) (C.d₁s g))) t = P.ip h t := by
  obtain ⟨u,v,_⟩ := orth C ht b g
  rw [P.ip_add_left, P.ip_add_left, P.ip_symm (C.d₀ b), P.ip_symm (C.d₁s g),
    u, v, R.zero_add, rz]

lemma uniq {x y : B} {a b : A} {g k : E}
    (hx : laplacian C x = P.zero) (hy : laplacian C y = P.zero)
    (e : P.add x (P.add (C.d₀ a) (C.d₁s g)) = P.add y (P.add (C.d₀ b) (C.d₁s k))) :
    x = y ∧ C.d₀ a = C.d₀ b ∧ C.d₁s g = C.d₁s k := by
  have h : ∀ t, laplacian C t = P.zero → P.ip x t = P.ip y t := by
    intro t ht
    rw [← proj C ht a g, e, proj C ht]
  have xy := test P (h x hx) (h y hy)
  subst y
  have d := cancel P e
  have f (t : E) : P.ip (C.d₁s g) (C.d₁s t) = P.ip (C.d₁s k) (C.d₁s t) := by
    have s := congrArg (fun z => P.ip z (C.d₁s t)) d
    rwa [P.ip_add_left, P.ip_add_left, (orth C hx a t).2.2, (orth C hx b t).2.2,
      R.zero_add, R.zero_add] at s
  have w := test P (f g) (f k)
  rw [w, P.add_comm, P.add_comm (C.d₀ b)] at d
  exact ⟨rfl, cancel P d, w⟩

lemma closed {x h : B} {a : A} {g : E} (hx : C.d₁ x = Q.zero)
    (hh : laplacian C h = P.zero)
    (e : x = P.add h (P.add (C.d₀ a) (C.d₁s g))) : CohomEq C x h := by
  have t : P.ip x (C.d₁s g) = R.zero := by rw [← C.d₁_adj, hx, iz]
  obtain ⟨_,u,v⟩ := orth C hh a g
  rw [e, P.ip_add_left, P.ip_add_left, u, v, R.zero_add, R.zero_add] at t
  exact ⟨a, (diff P _ _ _).mpr (by rw [e, P.ip_self_zero _ t, az])⟩

lemma rep {x h : B} (e : CohomEq C x h) :
    ∃ a, x = P.add h (P.add (C.d₀ a) (C.d₁s Q.zero)) := by
  obtain ⟨a,ha⟩ := e
  exact ⟨a, by rw [mz Q P _ C.d₁s_add, az]; exact (diff P _ _ _).mp ha⟩

lemma reflC (x : B) : CohomEq C x x :=
  ⟨L.zero, by rw [P.add_neg, mz L P _ C.d₀_add]⟩

lemma same {x h k : B} (hh : laplacian C h = P.zero) (hk : laplacian C k = P.zero)
    (u : CohomEq C x h) (v : CohomEq C x k) : h = k := by
  obtain ⟨_,a⟩ := rep C u
  obtain ⟨_,b⟩ := rep C v
  exact (uniq C hh hk (a.symm.trans b)).1

lemma combine {x y h : B} (u : CohomEq C x h) (v : CohomEq C y h) :
    CohomEq C x y := by
  obtain ⟨a,ha⟩ := u
  obtain ⟨b,hb⟩ := v
  refine ⟨L.add a (L.neg b), (diff P _ _ _).mpr ?_⟩
  rw [(diff P _ _ _).mp ha, (diff P _ _ _).mp hb, P.add_assoc, ← C.d₀_add,
    ← L.add_assoc, L.add_comm b, L.add_assoc, L.add_neg, az]

lemma trivialD (x : B) :
    x = P.add x (P.add (C.d₀ L.zero) (C.d₁s Q.zero)) := by
  rw [mz L P _ C.d₀_add, mz Q P _ C.d₁s_add, P.zero_add, az]

end OMA.Aux_mo_346063

open OMA.S_mo_346063 OMA.Aux_mo_346063

theorem OMA.solution : type_of% @OMA.S_mo_346063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K A B E R L P Q C
    refine ⟨?_, fun x => energy C x x, harm C, fun _ a g h => orth C h a g,
      fun _ _ _ _ _ _ => uniq C, ?_, ?_⟩
    · intro x y
      rw [P.ip_symm x, energy, energy, L.ip_symm, Q.ip_symm]
    · intro x y hx hy
      exact ⟨same C hx hy (reflC C x), fun e => e ▸ reflC C x⟩
    · intro dec x hx
      obtain ⟨h,a,g,hh,e⟩ := dec x
      have u := closed C hx hh e
      exact ⟨h,hh,u,fun _ hk v => same C hk hh v u⟩
  · intro K A B E F G J R L P Q U V W C D S
    have inter (x : B) : S.star1 (laplacian C x) = laplacian D (S.star1 x) := by
      rw [laplacian, laplacian, S.star1_add, S.star1_d0, S.star1_d1s,
        S.star0_d0s, S.star2_d1, D.d₁s_smul, D.d₀_smul, ← V.smul_mul,
        ← V.smul_mul, S.ε₀_sq, S.ε₁_sq, V.smul_one, V.smul_one, V.add_comm]
    have inj : Function.Injective S.star1 := Function.LeftInverse.injective S.inv1_star1
    have iffH (x : B) : laplacian C x = P.zero ↔ laplacian D (S.star1 x) = V.zero := by
      rw [← inter, ← mz P V _ S.star1_add, inj.eq_iff]
    refine ⟨inter, iffH, ?_⟩
    intro y hy
    exact ⟨S.inv1 y, (iffH _).mpr (by rw [S.star1_inv1, hy]), S.star1_inv1 y,
      fun _ e => inj (e.trans (S.star1_inv1 y).symm)⟩
  · intro K A B E R L P Q C T
    have fixH (x : B) (h : laplacian C x = P.zero) : T.H x = x :=
      (uniq C (T.lap_H x) h ((T.decomp x).symm.trans (trivialD C x))).1
    have z : laplacian C P.zero = P.zero :=
      (harm C _).mpr ⟨mz P Q _ C.d₁_add, mz P L _ C.d₀s_add⟩
    have kill (a : A) (g : E) : T.H (P.add (C.d₀ a) (C.d₁s g)) = P.zero :=
      (uniq C (T.lap_H _) z ((T.decomp _).symm.trans (P.zero_add _).symm)).1
    have cl (x : B) (hx : C.d₁ x = Q.zero) := closed C hx (T.lap_H x) (T.decomp x)
    refine ⟨fun x => fixH _ (T.lap_H x), fixH, ?_, ?_, fun _ => kill _ _, cl, ?_⟩
    · intro a
      have t := kill a Q.zero
      rwa [mz Q P _ C.d₁s_add, az] at t
    · intro g
      have t := kill L.zero g
      rwa [mz L P _ C.d₀_add, P.zero_add] at t
    · intro x y hx hy
      constructor
      · rintro ⟨a,ha⟩
        rw [(diff P _ _ _).mp ha, T.H_add]
        have t := kill a Q.zero
        rw [mz Q P _ C.d₁s_add, az] at t
        rw [t, az]
      · intro e
        exact combine C (cl x hx) (by rw [e]; exact cl y hy)
  · intro K R hn
    have w (x y : K) : laplacian (witnessComplex R) (x,y) = (x,R.zero) :=
      Prod.ext (rz R x) (R.zero_add _)
    have d (x y : K) : laplacian (dualWitnessComplex R) (x,y) = (R.zero,y) :=
      Prod.ext (R.zero_add _) (R.zero_add _)
    refine ⟨w,d,?_,w _ _,fun h => hn (congrArg Prod.snd h),?_,rfl⟩
    · intro x y
      rw [w]
      exact (d y x).symm
    · rintro ⟨a,h⟩
      have t : R.add R.one (R.neg R.zero) = R.zero := congrArg Prod.snd h
      exact hn (((diff (lineInnerMod R) _ _ _).mp t).trans (R.zero_add _))
