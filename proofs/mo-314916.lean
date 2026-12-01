import OMAStatements.S_mo_314916
import Mathlib

open OMA.S_mo_314916 Polynomial

def dgr {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : R →ₗ[k] R) (i : ℤ) : Submodule k R :=
  if i = 0 then LinearMap.ker (LinearMap.id - p) else if i = -1 then LinearMap.ker p else ⊥

lemma dgr_cases {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : R →ₗ[k] R) (i : ℤ) (a : R)
    (h : a ∈ dgr p i) : (i = 0 ∧ p a = a) ∨ (i = -1 ∧ p a = 0) ∨ a = 0 := by
  unfold dgr at h
  split_ifs at h with h0 h1
  · have := LinearMap.mem_ker.1 h
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
    exact Or.inl ⟨h0, this.symm⟩
  · exact Or.inr (Or.inl ⟨h1, LinearMap.mem_ker.1 h⟩)
  · exact Or.inr (Or.inr ((Submodule.mem_bot k).1 h))

lemma dgr_zero {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : R →ₗ[k] R) (a : R)
    (h : p a = a) : a ∈ dgr p 0 := by simp [dgr, h]

lemma dgr_one {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : R →ₗ[k] R) (a : R)
    (h : p a = 0) : a ∈ dgr p (-1) := by simp [dgr, h]

lemma dgr_pos {k R : Type} [Field k] [CommRing R] [Algebra k R] (p : R →ₗ[k] R) (i : ℤ)
    (hi : 0 < i) : dgr p i = ⊥ := by
  unfold dgr
  rw [if_neg (show i ≠ 0 by omega), if_neg (show i ≠ -1 by omega)]

noncomputable def mkC {k R : Type} [Field k] [CommRing R] [Algebra k R] (p d : R →ₗ[k] R)
    (pp : ∀ a, p (p a) = p a) (h1 : p 1 = 1)
    (hPP : ∀ a b, p a = a → p b = b → p (a * b) = a * b)
    (hPQ : ∀ a b, p a = a → p b = 0 → p (a * b) = 0)
    (hQQ : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    (dP : ∀ a, p a = a → d a = 0) (dQ : ∀ a, p (d a) = d a)
    (lP : ∀ a b, p a = a → d (a * b) = a * d b)
    (lQ : ∀ a b, p a = 0 → d (a * b) = d a * b - a * d b) : CDGA k where
  carrier := R
  ring := inferInstance
  algebra := inferInstance
  deg := dgr p
  graded :=
    let f : R →ₗ[k] dgr p 0 := p.codRestrict (dgr p 0) (fun a => dgr_zero p _ (pp a))
    let g : R →ₗ[k] dgr p (-1) := (LinearMap.id - p).codRestrict (dgr p (-1))
      (fun a => dgr_one p _ (show p (a - p a) = 0 by rw [map_sub, pp, sub_self]))
    let D : R →+ DirectSum ℤ (fun i => dgr p i) :=
      (DirectSum.of (fun i => dgr p i) 0).comp f.toAddMonoidHom +
        (DirectSum.of (fun i => dgr p i) (-1)).comp g.toAddMonoidHom
    { one_mem := dgr_zero p _ h1
      mul_mem := by
        intro i j a b ha hb
        rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;>
          rcases dgr_cases p j b hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | rfl
        all_goals try (simp only [zero_mul, mul_zero]; exact zero_mem _)
        · exact dgr_zero p _ (hPP a b h h')
        · exact dgr_one p _ (hPQ a b h h')
        · exact dgr_one p _ (by rw [mul_comm]; exact hPQ b a h' h)
        · rw [hQQ a b h h']; exact zero_mem _
      decompose' := D
      left_inv := fun a => by
        show DirectSum.coeAddMonoidHom (dgr p) (DirectSum.of (fun i => dgr p i) 0 (f a) +
          DirectSum.of (fun i => dgr p i) (-1) (g a)) = a
        rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
        exact add_sub_cancel (p a) a
      right_inv := fun x => by
        show D (DirectSum.coeAddMonoidHom (dgr p) x) = x
        refine DirectSum.induction_on x ?_ ?_ ?_
        · rw [map_zero, map_zero]
        · rintro i ⟨y, hy⟩
          rw [DirectSum.coeAddMonoidHom_of]
          show D y = DirectSum.of (fun i => dgr p i) i ⟨y, hy⟩
          rcases dgr_cases p i y hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
          · have e1 : f y = ⟨y, hy⟩ := Subtype.ext h
            have e2 : g y = 0 := Subtype.ext (show y - p y = 0 by rw [h, sub_self])
            show DirectSum.of (fun i => dgr p i) 0 (f y) +
              DirectSum.of (fun i => dgr p i) (-1) (g y) = _
            rw [e1, e2, map_zero, add_zero]
          · have e1 : f y = 0 := Subtype.ext h
            have e2 : g y = ⟨y, hy⟩ := Subtype.ext (show y - p y = y by rw [h, sub_zero])
            show DirectSum.of (fun i => dgr p i) 0 (f y) +
              DirectSum.of (fun i => dgr p i) (-1) (g y) = _
            rw [e1, e2, map_zero, zero_add]
          · show D 0 = DirectSum.of (fun i => dgr p i) i 0
            rw [map_zero, map_zero]
        · intro x y hx hy
          rw [map_add, map_add, hx, hy] }
  d := d
  d_mem i a ha := by
    rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · rw [dP a h]; exact zero_mem _
    · exact dgr_zero p _ (dQ a)
    · rw [map_zero]; exact zero_mem _
  d_d a := dP _ (dQ a)
  leibniz i a b ha := by
    rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · simp [lP a b h, dP a h]
    · simp [lQ a b h, sub_eq_add_neg, Int.negOnePow_neg, Int.negOnePow_one]
    · simp
  comm i j a b ha hb := by
    rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl <;>
      rcases dgr_cases p j b hb with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | rfl
    all_goals try (simp [mul_comm]; done)
    simp [hQQ a b h h', hQQ b a h' h]
  sq_zero i a ha ho := by
    rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · rw [Int.odd_iff] at ho; omega
    · exact hQQ a a h h
    · simp

lemma homog {k : Type} [Field k] (A : CDGA k) (I : Ideal A.carrier)
    (h : ∀ r ∈ I, ∃ u ∈ A.deg 0, ∃ v ∈ A.deg (-1), r = u + v ∧ u ∈ I) :
    Ideal.IsHomogeneous A.deg I := by
  intro i r hr
  obtain ⟨u, hu, v, hv, rfl, huI⟩ := h r hr
  have hvI : v ∈ I := by simpa using I.sub_mem hr huI
  have key : ∀ j x, x ∈ A.deg j → x ∈ I → (DirectSum.decompose A.deg x i : A.carrier) ∈ I := by
    intro j x hx hxI
    by_cases hj : j = i
    · subst hj; rwa [DirectSum.decompose_of_mem_same A.deg hx]
    · rw [DirectSum.decompose_of_mem_ne A.deg hx hj]; exact I.zero_mem
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  exact I.add_mem (key _ _ hu huI) (key _ _ hv hvI)

def fstT (k R : Type) [Field k] [CommRing R] [Algebra k R] : TrivSqZeroExt R R →ₐ[k] R where
  toFun a := a.fst
  map_one' := rfl
  map_mul' _ _ := TrivSqZeroExt.fst_mul _ _
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_314916.main := by
  intro k _ H
  let p : TrivSqZeroExt k[X] k[X] →ₗ[k] TrivSqZeroExt k[X] k[X] :=
    { toFun := fun a => TrivSqZeroExt.inl a.fst
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp }
  let d : TrivSqZeroExt k[X] k[X] →ₗ[k] TrivSqZeroExt k[X] k[X] :=
    { toFun := fun a => TrivSqZeroExt.inl (X ^ 2 * a.snd)
      map_add' := fun a b => by simp [mul_add]
      map_smul' := fun r a => by simp [mul_smul_comm, TrivSqZeroExt.inl_smul] }
  have dv : ∀ a, d a = TrivSqZeroExt.inl (X ^ 2 * a.snd) := fun _ => rfl
  have eP : ∀ a, p a = a → a.snd = 0 := fun a h => (congrArg TrivSqZeroExt.snd h).symm
  have eQ : ∀ a, p a = 0 → a.fst = 0 := fun a h => congrArg TrivSqZeroExt.fst h
  let A : CDGA k := mkC p d (fun _ => rfl) rfl
    (fun a b ha hb => by
      refine TrivSqZeroExt.ext rfl ?_
      show 0 = (a * b).snd
      simp [eP a ha, eP b hb])
    (fun a b _ hb => by
      show TrivSqZeroExt.inl (a * b).fst = 0
      simp [eQ b hb])
    (fun a b ha hb => by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [eQ a ha, eQ b hb])
    (fun a ha => by
      show TrivSqZeroExt.inl (X ^ 2 * a.snd) = 0
      simp [eP a ha])
    (fun _ => rfl)
    (fun a b ha => by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [dv, eP a ha] <;> ring)
    (fun a b ha => by refine TrivSqZeroExt.ext ?_ ?_ <;> simp [dv, eQ a ha] <;> ring)
  let B : CDGA k := mkC (R := TrivSqZeroExt k k) (LinearMap.id) 0 (fun _ => rfl) rfl
    (fun _ _ _ _ => rfl)
    (fun a b _ hb => show a * b = 0 by rw [show b = 0 from hb, mul_zero])
    (fun a b ha _ => by rw [show a = 0 from ha, zero_mul])
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  let φ : TrivSqZeroExt k[X] k[X] →ₐ[k] TrivSqZeroExt k k :=
    (aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)).comp (fstT k k[X])
  have he2 : (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) ^ 2 = 0 := by
    rw [pow_two, TrivSqZeroExt.inr_mul_inr]
  have hdec : ∀ q : k[X], ∃ r a b, q = X ^ 2 * r + C a + C b * X := fun q =>
    ⟨q.divX.divX, q.coeff 0, q.divX.coeff 0, by
      conv_lhs => rw [← X_mul_divX_add q, ← X_mul_divX_add q.divX]
      ring⟩
  have hv : ∀ (r : k[X]) (a b : k), aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k)
      (X ^ 2 * r + C a + C b * X) = TrivSqZeroExt.inl a + TrivSqZeroExt.inr b := by
    intro r a b
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [he2, TrivSqZeroExt.algebraMap_eq_inl]
  have hg : ∀ q : k[X], (aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) q).fst = q.eval 0 := by
    intro q
    obtain ⟨r, a, b, rfl⟩ := hdec q
    rw [hv]
    simp
  let gA : TrivSqZeroExt k[X] k[X] →+* k := ((fstT k k).comp φ).toRingHom
  let gB : TrivSqZeroExt k k →+* k := (fstT k k).toRingHom
  have sA : Function.Surjective gA := fun c => ⟨algebraMap k _ c, ((fstT k k).comp φ).commutes c⟩
  have sB : Function.Surjective gB := fun c => ⟨algebraMap k _ c, (fstT k k).commutes c⟩
  have bad : ¬ InducesQuasiIso A.d B.d φ.toLinearMap
      (OMA.S_mo_314916.sq (RingHom.ker gA)) (OMA.S_mo_314916.sq (RingHom.ker gB)) := by
    intro h
    let L : TrivSqZeroExt k[X] k[X] →ₗ[k] k :=
      { toFun := fun a => a.snd.eval 0
        map_add' := fun a b => by simp
        map_smul' := fun r a => by simp }
    have key : OMA.S_mo_314916.sq (k := k) (RingHom.ker gA) ≤ LinearMap.ker L := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a.fst.eval 0 = 0 := (hg _).symm.trans (RingHom.mem_ker.1 ha)
      have hb' : b.fst.eval 0 = 0 := (hg _).symm.trans (RingHom.mem_ker.1 hb)
      show (a * b).snd.eval 0 = 0
      simp [ha', hb']
    have hX : (TrivSqZeroExt.inl X : TrivSqZeroExt k[X] k[X]) ∈ RingHom.ker gA := by
      show (aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) (X : k[X])).fst = 0
      rw [hg, eval_X]
    have h1 : d (TrivSqZeroExt.inr 1) ∈ OMA.S_mo_314916.sq (k := k) (RingHom.ker gA) := by
      refine Submodule.subset_span ⟨_, hX, _, hX, ?_⟩
      show (TrivSqZeroExt.inl X * TrivSqZeroExt.inl X : TrivSqZeroExt k[X] k[X])
        = TrivSqZeroExt.inl (X ^ 2 * 1)
      rw [mul_one, pow_two, ← TrivSqZeroExt.inl_mul]
    have e0 : φ (TrivSqZeroExt.inr 1) = 0 :=
      map_zero (aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k))
    have h2 : φ (TrivSqZeroExt.inr 1) - (0 : TrivSqZeroExt k k)
        ∈ OMA.S_mo_314916.sq (k := k) (RingHom.ker gB) := by
      rw [e0, sub_zero]; exact zero_mem _
    obtain ⟨w, hw⟩ := h.2 (TrivSqZeroExt.inr 1 : TrivSqZeroExt k[X] k[X]) h1 ⟨0, h2⟩
    have h3 : L (TrivSqZeroExt.inr 1 - d w) = 0 := key hw
    change (1 - 0 : k[X]).eval 0 = 0 at h3
    simp at h3
  have hdeg : ∀ (i : ℤ) (a : TrivSqZeroExt k[X] k[X]), a ∈ dgr p i →
      φ a ∈ dgr (LinearMap.id : TrivSqZeroExt k k →ₗ[k] TrivSqZeroExt k k) i := by
    intro i a ha
    rcases dgr_cases p i a ha with ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl
    · exact dgr_zero LinearMap.id _ rfl
    · have e0 : φ a = 0 := by
        show aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) a.fst = 0
        rw [eQ a h, map_zero]
      rw [e0]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  have hchain : ∀ a : TrivSqZeroExt k[X] k[X],
      φ (d a) = (0 : TrivSqZeroExt k k →ₗ[k] TrivSqZeroExt k k) (φ a) := by
    intro a
    show aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) (X ^ 2 * a.snd) = 0
    rw [map_mul, map_pow, aeval_X, he2, zero_mul]
  have hq : InducesQuasiIso (k := k) d (0 : TrivSqZeroExt k k →ₗ[k] TrivSqZeroExt k k)
      φ.toLinearMap ⊥ ⊥ := by
    unfold OMA.S_mo_314916.InducesQuasiIso
    refine ⟨fun (y : TrivSqZeroExt k k) _ => ?_,
      fun (x : TrivSqZeroExt k[X] k[X]) hx ⟨z, hz⟩ => ?_⟩
    · refine ⟨(TrivSqZeroExt.inl (C y.fst + C y.snd * X) : TrivSqZeroExt k[X] k[X]),
        (Submodule.mem_bot k).2 ?_, 0, (Submodule.mem_bot k).2 ?_⟩
      · show (TrivSqZeroExt.inl (X ^ 2 * 0) : TrivSqZeroExt k[X] k[X]) = 0
        simp
      · show aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) (C y.fst + C y.snd * X) - y - 0 = 0
        have := hv 0 y.fst y.snd
        rw [mul_zero, zero_add] at this
        rw [this, TrivSqZeroExt.inl_fst_add_inr_snd_eq, sub_self, sub_zero]
    · have hx' : d x = 0 := (Submodule.mem_bot k).1 hx
      have hs : x.snd = 0 :=
        (mul_eq_zero.1 (show X ^ 2 * x.snd = 0 from congrArg TrivSqZeroExt.fst hx')).resolve_left
          (pow_ne_zero 2 X_ne_zero)
      have h2 : φ x - (0 : TrivSqZeroExt k k) = 0 := (Submodule.mem_bot k).1 hz
      rw [sub_zero] at h2
      change aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) x.fst = 0 at h2
      obtain ⟨r, a, b, hr⟩ := hdec x.fst
      rw [hr, hv] at h2
      have ha : a = 0 := by simpa using congrArg TrivSqZeroExt.fst h2
      have hb : b = 0 := by simpa using congrArg TrivSqZeroExt.snd h2
      refine ⟨(TrivSqZeroExt.inr r : TrivSqZeroExt k[X] k[X]), (Submodule.mem_bot k).2 ?_⟩
      show x - (TrivSqZeroExt.inl (X ^ 2 * r) : TrivSqZeroExt k[X] k[X]) = 0
      refine sub_eq_zero.2 (TrivSqZeroExt.ext ?_ hs)
      show x.fst = X ^ 2 * r
      rw [hr, ha, hb]
      simp
  refine bad (H A B (RingHom.ker gA) (RingHom.ker gB) φ (fun i hi => dgr_pos p i hi)
    (fun i hi => dgr_pos _ i hi) (RingHom.ker_isMaximal_of_surjective gA sA)
    (inferInstanceAs (RingHom.ker gA).IsTwoSided) ?_ ?_
    (RingHom.ker_isMaximal_of_surjective gB sB)
    (inferInstanceAs (RingHom.ker gB).IsTwoSided) ?_ ?_ hdeg hchain hq (fun a ha => ha))
  · refine homog A _ (fun (r : TrivSqZeroExt k[X] k[X]) hr =>
      ⟨p r, dgr_zero p _ rfl, r - p r, dgr_one p _ ?_, (add_sub_cancel _ _).symm, hr⟩)
    rw [map_sub]; exact sub_self (p r)
  · refine fun (a : TrivSqZeroExt k[X] k[X]) _ => ?_
    show (aeval (TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) (X ^ 2 * a.snd)).fst = 0
    rw [hg]; simp
  · exact homog B _ (fun (r : TrivSqZeroExt k k) hr =>
      ⟨r, dgr_zero LinearMap.id r rfl, 0, zero_mem _, (add_zero r).symm, hr⟩)
  · exact fun b _ => zero_mem (RingHom.ker gB)
