import OMAStatements.S_mo_146728

namespace OMA.S_mo_146728

section FieldAndVecHelpers

private theorem kf_add_right_neg (k : KField) (a : k.Carrier) :
    k.add a (k.neg a) = k.zero := by
  rw [k.add_comm, k.add_left_neg]

private theorem kf_add_left_cancel (k : KField) {a b c : k.Carrier}
    (h : k.add a b = k.add a c) : b = c := by
  have h1 := congrArg (k.add (k.neg a)) h
  rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
  exact h1

private theorem kf_eq_neg_of_add_eq_zero (k : KField) {a b : k.Carrier}
    (h : k.add a b = k.zero) : a = k.neg b := by
  apply kf_add_left_cancel k (a := b)
  rw [k.add_comm b a, h, kf_add_right_neg]

private theorem kf_neg_neg (k : KField) (a : k.Carrier) : k.neg (k.neg a) = a :=
  (kf_eq_neg_of_add_eq_zero k (kf_add_right_neg k a)).symm

private theorem kf_mul_zero (k : KField) (a : k.Carrier) : k.mul a k.zero = k.zero := by
  have h : k.add (k.mul a k.zero) (k.mul a k.zero) = k.add (k.mul a k.zero) k.zero := by
    rw [← k.left_distrib, k.zero_add, k.add_zero]
  exact kf_add_left_cancel k h

private theorem kf_zero_mul (k : KField) (a : k.Carrier) : k.mul k.zero a = k.zero := by
  rw [k.mul_comm, kf_mul_zero]

private theorem kf_mul_neg (k : KField) (a b : k.Carrier) :
    k.mul a (k.neg b) = k.neg (k.mul a b) := by
  apply kf_eq_neg_of_add_eq_zero k
  rw [← k.left_distrib, k.add_left_neg, kf_mul_zero]

private theorem kf_neg_mul (k : KField) (a b : k.Carrier) :
    k.mul (k.neg a) b = k.neg (k.mul a b) := by
  rw [k.mul_comm, kf_mul_neg, k.mul_comm]

private theorem kf_inv_mul_cancel (k : KField) (a : k.Carrier) (ha : a ≠ k.zero) :
    k.mul (k.inv a) a = k.one := by
  rw [k.mul_comm, k.mul_inv_cancel a ha]

private theorem kf_eq_zero_of_mul_eq_zero (k : KField) {a b : k.Carrier}
    (ha : a ≠ k.zero) (h : k.mul a b = k.zero) : b = k.zero := by
  have h1 := congrArg (k.mul (k.inv a)) h
  rw [← k.mul_assoc, kf_inv_mul_cancel k a ha, k.one_mul, kf_mul_zero] at h1
  exact h1

private theorem kf_sub_eq_zero_iff (k : KField) (a b : k.Carrier) :
    k.add a (k.neg b) = k.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := kf_eq_neg_of_add_eq_zero k h
    rw [kf_neg_neg] at h1
    exact h1
  · intro h
    rw [h, kf_add_right_neg]

private theorem kv_add_left_cancel {k : KField} (V : KVec k) {a b c : V.Carrier}
    (h : V.add a b = V.add a c) : b = c := by
  have h1 := congrArg (V.add (V.neg a)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_left_neg, V.zero_add, V.zero_add] at h1
  exact h1

private theorem kv_zero_smul {k : KField} (V : KVec k) (a : V.Carrier) :
    V.smul k.zero a = V.zero := by
  have h : V.add (V.smul k.zero a) (V.smul k.zero a) = V.add (V.smul k.zero a) V.zero := by
    rw [← V.add_smul, k.zero_add, V.add_zero]
  exact kv_add_left_cancel V h

private theorem kv_map_zero {k : KField} {V W : KVec k} (f : KHom V W) :
    f.toFun V.zero = W.zero := by
  rw [← kv_zero_smul V V.zero, f.map_smul, kv_zero_smul]

private theorem khom_ext {k : KField} {V W : KVec k} {f g : KHom V W}
    (h : ∀ v, f.toFun v = g.toFun v) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  cases hf
  rfl

private theorem kronHom_ext {k : KField} {M N : KronRep k} {f g : KronHom M N}
    (h1 : ∀ v, f.f1.toFun v = g.f1.toFun v)
    (h0 : ∀ v, f.f0.toFun v = g.f0.toFun v) : f = g := by
  cases f; cases g
  have hf1 := khom_ext h1
  have hf0 := khom_ext h0
  cases hf1; cases hf0
  rfl

end FieldAndVecHelpers

section Part1_Semiorthogonality

private def homO1OfVec {k : KField} (M : KronRep k) (v : M.V1.Carrier) :
    KronHom (repO1 k) M where
  f1 := {
    toFun := fun t => M.V1.smul t v
    map_add := fun a b => M.V1.add_smul a b v
    map_smul := fun r a => M.V1.mul_smul r a v
  }
  f0 := {
    toFun := fun p => M.V0.add (M.V0.smul p.1 (M.alpha.toFun v)) (M.V0.smul p.2 (M.beta.toFun v))
    map_add := fun p q => by
      dsimp only [repO1, kVecTwo]
      rw [M.V0.add_smul p.1 q.1, M.V0.add_smul p.2 q.2]
      rw [M.V0.add_assoc (M.V0.smul p.1 (M.alpha.toFun v)) (M.V0.smul q.1 (M.alpha.toFun v)),
        ← M.V0.add_assoc (M.V0.smul q.1 (M.alpha.toFun v)) (M.V0.smul p.2 (M.beta.toFun v)),
        M.V0.add_comm (M.V0.smul q.1 (M.alpha.toFun v)) (M.V0.smul p.2 (M.beta.toFun v)),
        M.V0.add_assoc (M.V0.smul p.2 (M.beta.toFun v)) (M.V0.smul q.1 (M.alpha.toFun v)),
        ← M.V0.add_assoc (M.V0.smul p.1 (M.alpha.toFun v)) (M.V0.smul p.2 (M.beta.toFun v))]
    map_smul := fun r p => by
      dsimp only [repO1, kVecTwo]
      rw [M.V0.smul_add, M.V0.mul_smul, M.V0.mul_smul]
  }
  comm_alpha := fun t => by
    dsimp only [repO1]
    rw [kv_zero_smul, M.V0.add_zero, M.alpha.map_smul]
  comm_beta := fun t => by
    dsimp only [repO1]
    rw [kv_zero_smul, M.V0.zero_add, M.beta.map_smul]

private def homO1Equiv (k : KField) (M : KronRep k) :
    Equiv (KronHom (repO1 k) M) M.V1.Carrier where
  toFun := fun f => f.f1.toFun k.one
  invFun := fun v => homO1OfVec M v
  left_inv := fun f => by
    apply kronHom_ext
    · intro t
      dsimp only [homO1OfVec]
      have ht : t = k.mul t k.one := (k.mul_one t).symm
      calc M.V1.smul t (f.f1.toFun k.one)
          = f.f1.toFun (k.mul t k.one) := (f.f1.map_smul t k.one).symm
        _ = f.f1.toFun t := by rw [← ht]
    · intro p
      rcases p with ⟨u, w⟩
      dsimp only [homO1OfVec]
      have hp : (u, w) = (repO1 k).V0.add ((repO1 k).alpha.toFun u) ((repO1 k).beta.toFun w) := by
        dsimp only [repO1, kVecTwo]
        exact Prod.ext (k.add_zero u).symm (k.zero_add w).symm
      have hf1 : ∀ t, f.f1.toFun t = M.V1.smul t (f.f1.toFun k.one) := fun t => by
        have ht : t = k.mul t k.one := (k.mul_one t).symm
        calc f.f1.toFun t
            = f.f1.toFun (k.mul t k.one) := by rw [← ht]
          _ = M.V1.smul t (f.f1.toFun k.one) := f.f1.map_smul t k.one
      calc M.V0.add (M.V0.smul u (M.alpha.toFun (f.f1.toFun k.one)))
              (M.V0.smul w (M.beta.toFun (f.f1.toFun k.one)))
          = M.V0.add (M.alpha.toFun (M.V1.smul u (f.f1.toFun k.one)))
              (M.beta.toFun (M.V1.smul w (f.f1.toFun k.one))) := by
              rw [M.alpha.map_smul, M.beta.map_smul]
        _ = M.V0.add (M.alpha.toFun (f.f1.toFun u)) (M.beta.toFun (f.f1.toFun w)) := by
              rw [← hf1 u, ← hf1 w]
        _ = M.V0.add (f.f0.toFun ((repO1 k).alpha.toFun u)) (f.f0.toFun ((repO1 k).beta.toFun w)) := by
              rw [← f.comm_alpha u, ← f.comm_beta w]
        _ = f.f0.toFun ((repO1 k).V0.add ((repO1 k).alpha.toFun u) ((repO1 k).beta.toFun w)) :=
              (f.f0.map_add _ _).symm
        _ = f.f0.toFun (u, w) := by rw [← hp]
  right_inv := fun v => M.V1.one_smul v

private theorem homO1_ext_one {k : KField} {M : KronRep k} {f g : KronHom (repO1 k) M}
    (h : f.f1.toFun k.one = g.f1.toFun k.one) : f = g := by
  have h1 := (homO1Equiv k M).left_inv f
  have h2 := (homO1Equiv k M).left_inv g
  dsimp only [homO1Equiv] at h1 h2
  rw [← h1, ← h2, h]

private theorem repO1_projective (k : KField) (L E : KronRep k)
    (i : KronHom L E) (q : KronHom E (repO1 k)) (hex : IsShortExact i q) :
    ∃ s : KronHom (repO1 k) E, kronComp q s = kronId (repO1 k) := by
  rcases hex with ⟨_, _, hq1, _, _, _⟩
  rcases hq1 k.one with ⟨e, he⟩
  refine ⟨homO1OfVec E e, ?_⟩
  apply homO1_ext_one
  dsimp only [kronComp, homO1OfVec, kronId]
  rw [E.V1.one_smul, he]

private theorem hom_O1_O_eq_zero (k : KField) (f : KronHom (repO1 k) (repO k)) :
    f = kronZeroHom (repO1 k) (repO k) := by
  apply homO1_ext_one
  rfl

private def homO_O1_ofPair (k : KField) (p : k.Carrier × k.Carrier) :
    KronHom (repO k) (repO1 k) where
  f1 := {
    toFun := fun _ => k.zero
    map_add := fun _ _ => (k.zero_add k.zero).symm
    map_smul := fun r _ => (kf_mul_zero k r).symm
  }
  f0 := {
    toFun := fun t => (k.mul t p.1, k.mul t p.2)
    map_add := fun a b => Prod.ext
      (by rw [k.mul_comm (k.add a b) p.1, k.left_distrib, k.mul_comm p.1 a, k.mul_comm p.1 b])
      (by rw [k.mul_comm (k.add a b) p.2, k.left_distrib, k.mul_comm p.2 a, k.mul_comm p.2 b])
    map_smul := fun r a => Prod.ext (k.mul_assoc r a p.1) (k.mul_assoc r a p.2)
  }
  comm_alpha := fun _ => Prod.ext (kf_zero_mul k p.1) (kf_zero_mul k p.2)
  comm_beta := fun _ => Prod.ext (kf_zero_mul k p.1) (kf_zero_mul k p.2)

private def homO_O1_equiv (k : KField) :
    Equiv (KronHom (repO k) (repO1 k)) (k.Carrier × k.Carrier) where
  toFun := fun f => f.f0.toFun k.one
  invFun := fun p => homO_O1_ofPair k p
  left_inv := fun f => by
    apply kronHom_ext
    · intro u
      dsimp only [homO_O1_ofPair]
      have hu : u = (repO k).V1.zero := rfl
      rw [hu, kv_map_zero f.f1]
    · intro t
      dsimp only [homO_O1_ofPair]
      have ht : t = k.mul t k.one := (k.mul_one t).symm
      calc (k.mul t (f.f0.toFun k.one).1, k.mul t (f.f0.toFun k.one).2)
          = (repO1 k).V0.smul t (f.f0.toFun k.one) := rfl
        _ = f.f0.toFun (k.mul t k.one) := (f.f0.map_smul t k.one).symm
        _ = f.f0.toFun t := by rw [← ht]
  right_inv := fun p => Prod.ext (k.one_mul p.1) (k.one_mul p.2)

end Part1_Semiorthogonality

section Part2_SkyscraperDecomposition

private theorem sky_short_exact (k : KField) (x : P1Point k) :
    IsShortExact (skyIncl k x) (skyProj k x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v _
    rfl
  · intro u v huv
    dsimp only [skyIncl] at huv
    have h1 : k.mul (k.neg x.b) u = k.mul (k.neg x.b) v := congrArg Prod.fst huv
    have h2 : k.mul x.a u = k.mul x.a v := congrArg Prod.snd huv
    rcases x.nonZero with ha | hb
    · have hd : k.mul x.a (k.add u (k.neg v)) = k.zero := by
        rw [k.left_distrib, kf_mul_neg, h2, kf_add_right_neg]
      exact (kf_sub_eq_zero_iff k u v).mp (kf_eq_zero_of_mul_eq_zero k ha hd)
    · have hnb : k.neg x.b ≠ k.zero := by
        intro h
        have h0 := congrArg k.neg h
        rw [kf_neg_neg] at h0
        have hz : k.neg k.zero = k.zero := (kf_eq_neg_of_add_eq_zero k (k.zero_add k.zero)).symm
        rw [hz] at h0
        exact hb h0
      have hd : k.mul (k.neg x.b) (k.add u (k.neg v)) = k.zero := by
        rw [k.left_distrib, kf_mul_neg, h1, kf_add_right_neg]
      exact (kf_sub_eq_zero_iff k u v).mp (kf_eq_zero_of_mul_eq_zero k hnb hd)
  · intro z
    exact ⟨z, rfl⟩
  · intro z
    rcases x.nonZero with ha | hb
    · refine ⟨(k.mul (k.inv x.a) z, k.zero), ?_⟩
      dsimp only [skyProj]
      rw [← k.mul_assoc, k.mul_inv_cancel x.a ha, k.one_mul, kf_mul_zero, k.add_zero]
    · refine ⟨(k.zero, k.mul (k.inv x.b) z), ?_⟩
      dsimp only [skyProj]
      rw [kf_mul_zero, k.zero_add, ← k.mul_assoc, k.mul_inv_cancel x.b hb, k.one_mul]
  · intro y
    constructor
    · intro hy
      exact ⟨(), hy.symm⟩
    · rintro ⟨_, hx⟩
      exact hx.symm
  · intro p
    rcases p with ⟨u, v⟩
    constructor
    · intro hp
      dsimp only [skyProj] at hp
      rcases x.nonZero with ha | hb
      · refine ⟨k.mul (k.inv x.a) v, Prod.ext ?_ ?_⟩
        · dsimp only [skyIncl]
          have huv : k.mul x.a u = k.neg (k.mul x.b v) := kf_eq_neg_of_add_eq_zero k hp
          calc k.mul (k.neg x.b) (k.mul (k.inv x.a) v)
              = k.mul (k.inv x.a) (k.neg (k.mul x.b v)) := by
                  rw [kf_neg_mul, ← k.mul_assoc, k.mul_comm x.b (k.inv x.a), k.mul_assoc, kf_mul_neg]
            _ = k.mul (k.inv x.a) (k.mul x.a u) := by rw [← huv]
            _ = u := by rw [← k.mul_assoc, kf_inv_mul_cancel k x.a ha, k.one_mul]
        · dsimp only [skyIncl]
          rw [← k.mul_assoc, k.mul_inv_cancel x.a ha, k.one_mul]
      · refine ⟨k.neg (k.mul (k.inv x.b) u), Prod.ext ?_ ?_⟩
        · dsimp only [skyIncl]
          rw [kf_neg_mul, kf_mul_neg, kf_neg_neg, ← k.mul_assoc, k.mul_inv_cancel x.b hb, k.one_mul]
        · dsimp only [skyIncl]
          have huv : k.mul x.b v = k.neg (k.mul x.a u) := by
            rw [k.add_comm] at hp
            exact kf_eq_neg_of_add_eq_zero k hp
          calc k.mul x.a (k.neg (k.mul (k.inv x.b) u))
              = k.mul (k.inv x.b) (k.neg (k.mul x.a u)) := by
                  rw [kf_mul_neg, ← k.mul_assoc, k.mul_comm x.a (k.inv x.b), k.mul_assoc, kf_mul_neg]
            _ = k.mul (k.inv x.b) (k.mul x.b v) := by rw [← huv]
            _ = v := by rw [← k.mul_assoc, kf_inv_mul_cancel k x.b hb, k.one_mul]
    · rintro ⟨t, ht⟩
      dsimp only [skyIncl] at ht
      have hu : k.mul (k.neg x.b) t = u := congrArg Prod.fst ht
      have hv : k.mul x.a t = v := congrArg Prod.snd ht
      dsimp only [skyProj]
      rw [← hu, ← hv, kf_neg_mul, kf_mul_neg, ← k.mul_assoc, ← k.mul_assoc,
        k.mul_comm x.b x.a, k.add_left_neg]

private theorem skyProj_postcomp_bijective (k : KField) (x : P1Point k) :
    Function.Bijective (fun g : KronHom (repO1 k) (repO1 k) => kronComp (skyProj k x) g) := by
  constructor
  · intro g1 g2 h
    apply homO1_ext_one
    have h1 := congrArg (fun f : KronHom (repO1 k) (repSkyscraper k x) => f.f1.toFun k.one) h
    exact h1
  · intro f
    refine ⟨homO1OfVec (repO1 k) (f.f1.toFun k.one), ?_⟩
    apply homO1_ext_one
    dsimp only [kronComp, skyProj, homO1OfVec]
    exact k.one_mul (f.f1.toFun k.one)

end Part2_SkyscraperDecomposition

section Part3_SupportDichotomy

private def homO_sky_ofVal (k : KField) (y : P1Point k) (r : k.Carrier) :
    KronHom (repO k) (repSkyscraper k y) where
  f1 := {
    toFun := fun _ => k.zero
    map_add := fun _ _ => (k.zero_add k.zero).symm
    map_smul := fun s _ => (kf_mul_zero k s).symm
  }
  f0 := {
    toFun := fun t => k.mul t r
    map_add := fun a b => by
      rw [k.mul_comm (k.add a b) r, k.left_distrib, k.mul_comm r a, k.mul_comm r b]
    map_smul := fun s a => k.mul_assoc s a r
  }
  comm_alpha := fun _ => by dsimp only [repO, repSkyscraper]; rw [kf_zero_mul, kf_mul_zero]
  comm_beta := fun _ => by dsimp only [repO, repSkyscraper]; rw [kf_zero_mul, kf_mul_zero]

private theorem homO_sky_ext_one {k : KField} {y : P1Point k}
    {f g : KronHom (repO k) (repSkyscraper k y)}
    (h : f.f0.toFun k.one = g.f0.toFun k.one) : f = g := by
  apply kronHom_ext
  · intro u
    have hu : u = (repO k).V1.zero := rfl
    rw [hu, kv_map_zero f.f1, kv_map_zero g.f1]
  · intro t
    have ht : t = k.mul t k.one := (k.mul_one t).symm
    calc f.f0.toFun t
        = f.f0.toFun (k.mul t k.one) := by rw [← ht]
      _ = k.mul t (f.f0.toFun k.one) := f.f0.map_smul t k.one
      _ = k.mul t (g.f0.toFun k.one) := by rw [h]
      _ = g.f0.toFun (k.mul t k.one) := (g.f0.map_smul t k.one).symm
      _ = g.f0.toFun t := by rw [← ht]

private theorem homO1_sky_nonzero (k : KField) (y : P1Point k) :
    ∃ f : KronHom (repO1 k) (repSkyscraper k y),
      f ≠ kronZeroHom (repO1 k) (repSkyscraper k y) := by
  refine ⟨homO1OfVec (repSkyscraper k y) k.one, ?_⟩
  intro h
  have h1 := congrArg (fun g : KronHom (repO1 k) (repSkyscraper k y) => g.f1.toFun k.one) h
  dsimp only [homO1OfVec, kronZeroHom] at h1
  rw [k.one_mul] at h1
  exact k.zero_ne_one h1.symm

private theorem homO_sky_nonzero (k : KField) (y : P1Point k) :
    ∃ f : KronHom (repO k) (repSkyscraper k y),
      f ≠ kronZeroHom (repO k) (repSkyscraper k y) := by
  refine ⟨homO_sky_ofVal k y k.one, ?_⟩
  intro h
  have h1 := congrArg (fun g : KronHom (repO k) (repSkyscraper k y) => g.f0.toFun k.one) h
  dsimp only [homO_sky_ofVal, kronZeroHom] at h1
  rw [k.one_mul] at h1
  exact k.zero_ne_one h1.symm

private theorem sky_hom_eq_zero_of_ne (k : KField) (x y : P1Point k) (hne : ¬ P1Eq x y)
    (f : KronHom (repSkyscraper k x) (repSkyscraper k y)) :
    f = kronZeroHom (repSkyscraper k x) (repSkyscraper k y) := by
  let r1 := f.f1.toFun k.one
  let r0 := f.f0.toFun k.one
  have halpha : k.mul x.a r0 = k.mul y.a r1 := by
    have h := f.comm_alpha k.one
    dsimp only [repSkyscraper] at h
    rw [k.mul_one] at h
    have h1 : f.f0.toFun x.a = k.mul x.a r0 := by
      have hx : x.a = k.mul x.a k.one := (k.mul_one x.a).symm
      calc f.f0.toFun x.a
          = f.f0.toFun (k.mul x.a k.one) := by rw [← hx]
        _ = k.mul x.a r0 := f.f0.map_smul x.a k.one
    rw [← h1, h]
  have hbeta : k.mul x.b r0 = k.mul y.b r1 := by
    have h := f.comm_beta k.one
    dsimp only [repSkyscraper] at h
    rw [k.mul_one] at h
    have h1 : f.f0.toFun x.b = k.mul x.b r0 := by
      have hx : x.b = k.mul x.b k.one := (k.mul_one x.b).symm
      calc f.f0.toFun x.b
          = f.f0.toFun (k.mul x.b k.one) := by rw [← hx]
        _ = k.mul x.b r0 := f.f0.map_smul x.b k.one
    rw [← h1, h]
  let det := k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))
  have hdet : det ≠ k.zero := by
    intro h
    exact hne ((kf_sub_eq_zero_iff k (k.mul x.a y.b) (k.mul x.b y.a)).mp h)
  have hdet_r0 : k.mul det r0 = k.zero := by
    dsimp only [det]
    rw [k.mul_comm (k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))) r0, k.left_distrib,
      k.mul_comm r0 (k.mul x.a y.b), k.mul_comm r0 (k.neg (k.mul x.b y.a)),
      kf_neg_mul]
    have t1 : k.mul (k.mul x.a y.b) r0 = k.mul y.b (k.mul y.a r1) := by
      rw [k.mul_comm x.a y.b, k.mul_assoc, halpha]
    have t2 : k.mul (k.mul x.b y.a) r0 = k.mul y.b (k.mul y.a r1) := by
      rw [k.mul_comm x.b y.a, k.mul_assoc, hbeta, ← k.mul_assoc, k.mul_comm y.a y.b, k.mul_assoc]
    rw [t1, t2, kf_add_right_neg]
  have hdet_r1 : k.mul det r1 = k.zero := by
    dsimp only [det]
    rw [k.mul_comm (k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))) r1, k.left_distrib,
      k.mul_comm r1 (k.mul x.a y.b), k.mul_comm r1 (k.neg (k.mul x.b y.a)),
      kf_neg_mul]
    have t1 : k.mul (k.mul x.a y.b) r1 = k.mul x.a (k.mul x.b r0) := by
      rw [k.mul_assoc, ← hbeta]
    have t2 : k.mul (k.mul x.b y.a) r1 = k.mul x.a (k.mul x.b r0) := by
      rw [k.mul_assoc, ← halpha, ← k.mul_assoc, k.mul_comm x.b x.a, k.mul_assoc]
    rw [t1, t2, kf_add_right_neg]
  have hr0 : r0 = k.zero := kf_eq_zero_of_mul_eq_zero k hdet hdet_r0
  have hr1 : r1 = k.zero := kf_eq_zero_of_mul_eq_zero k hdet hdet_r1
  apply kronHom_ext
  · intro t
    have ht : t = k.mul t k.one := (k.mul_one t).symm
    calc f.f1.toFun t
        = f.f1.toFun (k.mul t k.one) := by rw [← ht]
      _ = k.mul t r1 := f.f1.map_smul t k.one
      _ = k.zero := by rw [hr1, kf_mul_zero]
  · intro t
    have ht : t = k.mul t k.one := (k.mul_one t).symm
    calc f.f0.toFun t
        = f.f0.toFun (k.mul t k.one) := by rw [← ht]
      _ = k.mul t r0 := f.f0.map_smul t k.one
      _ = k.zero := by rw [hr0, kf_mul_zero]

private def skyHomOfPair (k : KField) (x y : P1Point k) (r1 r0 : k.Carrier)
    (ha : k.mul x.a r0 = k.mul y.a r1) (hb : k.mul x.b r0 = k.mul y.b r1) :
    KronHom (repSkyscraper k x) (repSkyscraper k y) where
  f1 := {
    toFun := fun t => k.mul t r1
    map_add := fun u v => by
      rw [k.mul_comm (k.add u v) r1, k.left_distrib, k.mul_comm r1 u, k.mul_comm r1 v]
    map_smul := fun s u => k.mul_assoc s u r1
  }
  f0 := {
    toFun := fun t => k.mul t r0
    map_add := fun u v => by
      rw [k.mul_comm (k.add u v) r0, k.left_distrib, k.mul_comm r0 u, k.mul_comm r0 v]
    map_smul := fun s u => k.mul_assoc s u r0
  }
  comm_alpha := fun t => by
    dsimp only [repSkyscraper]
    rw [k.mul_comm x.a t, k.mul_assoc, ha, ← k.mul_assoc, k.mul_comm t y.a, k.mul_assoc]
  comm_beta := fun t => by
    dsimp only [repSkyscraper]
    rw [k.mul_comm x.b t, k.mul_assoc, hb, ← k.mul_assoc, k.mul_comm t y.b, k.mul_assoc]

private theorem sky_hom_nonzero_iff (k : KField) (x y : P1Point k) :
    (∃ f : KronHom (repSkyscraper k x) (repSkyscraper k y),
      f ≠ kronZeroHom (repSkyscraper k x) (repSkyscraper k y)) ↔ P1Eq x y := by
  constructor
  · rintro ⟨f, hf⟩
    exact Classical.byContradiction (fun hne => hf (sky_hom_eq_zero_of_ne k x y hne f))
  · intro heq
    rcases x.nonZero with ha | hb
    · refine ⟨skyHomOfPair k x y x.a y.a (k.mul_comm x.a y.a) (by rw [← heq, k.mul_comm x.a y.b]), ?_⟩
      intro h
      have h1 := congrArg (fun g : KronHom (repSkyscraper k x) (repSkyscraper k y) => g.f1.toFun k.one) h
      dsimp only [skyHomOfPair, kronZeroHom] at h1
      rw [k.one_mul] at h1
      exact ha h1
    · refine ⟨skyHomOfPair k x y x.b y.b (by rw [heq, k.mul_comm x.b y.a]) (k.mul_comm x.b y.b), ?_⟩
      intro h
      have h1 := congrArg (fun g : KronHom (repSkyscraper k x) (repSkyscraper k y) => g.f1.toFun k.one) h
      dsimp only [skyHomOfPair, kronZeroHom] at h1
      rw [k.one_mul] at h1
      exact hb h1

private theorem skyIncl_pullback_eval (k : KField) (x y : P1Point k)
    (f : KronHom (repO1 k) (repSkyscraper k y)) :
    (kronComp f (skyIncl k x)).f0.toFun k.one =
      k.mul (f.f1.toFun k.one) (k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))) := by
  have hf := (homO1Equiv k (repSkyscraper k y)).left_inv f
  rw [← hf]
  dsimp only [kronComp, skyIncl, homO1Equiv, homO1OfVec, repSkyscraper]
  rw [k.mul_one, k.mul_one, k.one_mul, k.left_distrib,
    k.mul_comm (f.f1.toFun k.one) (k.mul x.a y.b),
    k.mul_assoc x.a y.b (f.f1.toFun k.one),
    kf_mul_neg, kf_neg_mul,
    k.mul_comm (f.f1.toFun k.one) (k.mul x.b y.a),
    k.mul_assoc x.b y.a (f.f1.toFun k.one),
    k.add_comm]

private theorem skyIncl_pullback_surjective_iff (k : KField) (x y : P1Point k) :
    (∀ g : KronHom (repO k) (repSkyscraper k y),
      ∃ f : KronHom (repO1 k) (repSkyscraper k y),
        kronComp f (skyIncl k x) = g) ↔ ¬ P1Eq x y := by
  constructor
  · intro hsurj heq
    rcases hsurj (homO_sky_ofVal k y k.one) with ⟨f, hf⟩
    have h1 := congrArg (fun h : KronHom (repO k) (repSkyscraper k y) => h.f0.toFun k.one) hf
    rw [skyIncl_pullback_eval] at h1
    dsimp only [homO_sky_ofVal] at h1
    rw [k.one_mul, heq, kf_add_right_neg, kf_mul_zero] at h1
    exact k.zero_ne_one h1
  · intro hne g
    let det := k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))
    have hdet : det ≠ k.zero := by
      intro h
      exact hne ((kf_sub_eq_zero_iff k (k.mul x.a y.b) (k.mul x.b y.a)).mp h)
    refine ⟨homO1OfVec (repSkyscraper k y) (k.mul (g.f0.toFun k.one) (k.inv det)), ?_⟩
    apply homO_sky_ext_one
    rw [skyIncl_pullback_eval]
    dsimp only [homO1OfVec]
    rw [k.one_mul, k.mul_assoc, kf_inv_mul_cancel k det hdet, k.mul_one]

private theorem skyIncl_pullback_bijective_of_ne (k : KField) (x y : P1Point k)
    (hne : ¬ P1Eq x y) :
    Function.Bijective (fun f : KronHom (repO1 k) (repSkyscraper k y) =>
      kronComp f (skyIncl k x)) := by
  constructor
  · intro f1 f2 h
    let det := k.add (k.mul x.a y.b) (k.neg (k.mul x.b y.a))
    have hdet : det ≠ k.zero := by
      intro h0
      exact hne ((kf_sub_eq_zero_iff k (k.mul x.a y.b) (k.mul x.b y.a)).mp h0)
    have hev := congrArg (fun g : KronHom (repO k) (repSkyscraper k y) => g.f0.toFun k.one) h
    rw [skyIncl_pullback_eval, skyIncl_pullback_eval] at hev
    have hdiff : k.mul det (k.add (f1.f1.toFun k.one) (k.neg (f2.f1.toFun k.one))) = k.zero := by
      rw [k.left_distrib, kf_mul_neg, k.mul_comm det (f1.f1.toFun k.one),
        k.mul_comm det (f2.f1.toFun k.one), hev, kf_add_right_neg]
    apply homO1_ext_one
    exact (kf_sub_eq_zero_iff k _ _).mp (kf_eq_zero_of_mul_eq_zero k hdet hdiff)
  · exact (skyIncl_pullback_surjective_iff k x y).mpr hne

end Part3_SupportDichotomy

section Part4_F3Witness

private abbrev f3Field : KField where
  Carrier := Fin 3
  zero := 0
  one := 1
  add := fun a b => a + b
  neg := fun a => -a
  mul := fun a b => a * b
  inv := fun a => a
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide

private def f3Pt0 : P1Point f3Field := ⟨1, 0, Or.inl (by decide)⟩
private def f3PtInf : P1Point f3Field := ⟨0, 1, Or.inr (by decide)⟩

private theorem f3_witness_part4 :
    ∃ (k : KField) (x y : P1Point k),
      ¬ P1Eq x y ∧
      (∀ f : KronHom (repSkyscraper k x) (repSkyscraper k y),
        f = kronZeroHom (repSkyscraper k x) (repSkyscraper k y)) ∧
      Function.Bijective (fun f : KronHom (repO1 k) (repSkyscraper k y) =>
        kronComp f (skyIncl k x)) ∧
      (∃ fB : KronHom (repO1 k) (repSkyscraper k y),
        fB ≠ kronZeroHom (repO1 k) (repSkyscraper k y)) ∧
      (∃ fA : KronHom (repO k) (repSkyscraper k y),
        fA ≠ kronZeroHom (repO k) (repSkyscraper k y)) ∧
      (∃ h1 h2 : KronHom (repO k) (repO1 k),
        h1 ≠ kronZeroHom (repO k) (repO1 k) ∧
        h2 ≠ kronZeroHom (repO k) (repO1 k) ∧
        h1 ≠ h2) := by
  have hne : ¬ P1Eq f3Pt0 f3PtInf := by
    dsimp only [P1Eq, f3Pt0, f3PtInf, f3Field]
    decide
  refine ⟨f3Field, f3Pt0, f3PtInf, hne,
    sky_hom_eq_zero_of_ne f3Field f3Pt0 f3PtInf hne,
    skyIncl_pullback_bijective_of_ne f3Field f3Pt0 f3PtInf hne,
    homO1_sky_nonzero f3Field f3PtInf,
    homO_sky_nonzero f3Field f3PtInf,
    ?_,⟩
  refine ⟨homO_O1_ofPair f3Field (1, 0), homO_O1_ofPair f3Field (0, 1), ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun g : KronHom (repO f3Field) (repO1 f3Field) => (g.f0.toFun 1).1) h
    exact (by decide : (1 : Fin 3) * 1 ≠ 0) h1
  · intro h
    have h1 := congrArg (fun g : KronHom (repO f3Field) (repO1 f3Field) => (g.f0.toFun 1).2) h
    exact (by decide : (1 : Fin 3) * 1 ≠ 0) h1
  · intro h
    have h1 := congrArg (fun g : KronHom (repO f3Field) (repO1 f3Field) => (g.f0.toFun 1).1) h
    exact (by decide : (1 : Fin 3) * 1 ≠ (1 : Fin 3) * 0) h1

end Part4_F3Witness

end OMA.S_mo_146728

open OMA.S_mo_146728 in
theorem OMA.solution : type_of% @OMA.S_mo_146728.main :=
  ⟨fun k =>
    ⟨fun M => ⟨homO1Equiv k M⟩,
      fun L E i q hex => repO1_projective k L E i q hex,
      fun f => hom_O1_O_eq_zero k f,
      ⟨homO_O1_equiv k⟩⟩,
   fun k x => ⟨sky_short_exact k x, skyProj_postcomp_bijective k x⟩,
   fun k x y =>
    ⟨homO1_sky_nonzero k y,
      homO_sky_nonzero k y,
      sky_hom_nonzero_iff k x y,
      skyIncl_pullback_surjective_iff k x y⟩,
   f3_witness_part4⟩
