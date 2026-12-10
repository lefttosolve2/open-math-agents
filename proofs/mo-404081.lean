import OMAStatements.S_mo_404081

namespace OMA.P_mo_404081

open OMA.S_mo_404081

/-!
## Section 1: Abelian Group Algebra Helpers
-/

private theorem ab_neg_add (G : AbGroup) (x : G.Carrier) :
    G.add (G.neg x) x = G.zero := by
  rw [G.add_comm, G.add_neg]

private theorem ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero
  rw [G.zero_add] at h
  exact h

private theorem ab_neg_neg (G : AbGroup) (x : G.Carrier) : G.neg (G.neg x) = x := by
  have h1 := G.add_neg (G.neg x)
  have h2 := congrArg (G.add x) h1
  rw [← G.add_assoc, G.add_neg, G.zero_add, G.add_zero] at h2
  exact h2

private theorem ab_neg_add_distrib (G : AbGroup) (x y : G.Carrier) :
    G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  have h1 : G.add (G.add x y) (G.add (G.neg x) (G.neg y)) = G.zero := by
    rw [G.add_assoc, ← G.add_assoc y, G.add_comm y, G.add_assoc,
        G.add_neg, G.add_zero, G.add_neg]
  have h2 := congrArg (G.add (G.neg (G.add x y))) h1
  rw [← G.add_assoc, ab_neg_add, G.zero_add, G.add_zero] at h2
  exact h2.symm

private theorem ab_add4_rearr (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

private theorem ab_sub_zero (G : AbGroup) (x : G.Carrier) :
    abSub G x G.zero = x := by
  unfold abSub
  rw [ab_neg_zero, G.add_zero]

private theorem ab_sub_self (G : AbGroup) (x : G.Carrier) :
    abSub G x x = G.zero :=
  G.add_neg x

private theorem ab_sub_eq_iff (G : AbGroup) (a b c : G.Carrier) :
    abSub G a b = c ↔ a = G.add c b := by
  unfold abSub
  constructor
  · intro h
    have h1 := congrArg (fun z => G.add z b) h
    rw [G.add_assoc, ab_neg_add, G.add_zero] at h1
    exact h1
  · intro h
    rw [h, G.add_assoc, G.add_neg, G.add_zero]

private theorem ab_neg_sub (G : AbGroup) (a b : G.Carrier) :
    G.neg (abSub G a b) = abSub G b a := by
  unfold abSub
  rw [ab_neg_add_distrib, ab_neg_neg, G.add_comm]

private theorem ab_sub_add_cancel (G : AbGroup) (a b c : G.Carrier) :
    G.add (abSub G a b) (abSub G b c) = abSub G a c := by
  unfold abSub
  rw [G.add_assoc, ← G.add_assoc (G.neg b), ab_neg_add, G.zero_add]

private theorem ab_add_sub_cancel (G : AbGroup) (a b : G.Carrier) :
    G.add (abSub G a b) b = a := by
  unfold abSub
  rw [G.add_assoc, ab_neg_add, G.add_zero]

/-!
## Section 2: General Homotopy-Coherence Theorem (MO 404081)
-/

private theorem pastedLoop_is_cycle {Y Z Y' Z' : ChainComplex}
    (g : ChainMap Y Z) (g' : ChainMap Y' Z')
    (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
    (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
    (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
    (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g)))
    (n : Int) (x : ((homotopyFiber g).obj (n + 1)).Carrier) :
    (Z'.obj (n + 1)).add
      ((Z'.d (n + 1)).toFun ((pastedLoop g g' beta gamma sigma delta tau (n + 1)).toFun x))
      ((pastedLoop g g' beta gamma sigma delta tau n).toFun (((homotopyFiber g).d n).toFun x)) =
    (Z'.obj (n + 1)).zero := by
  let G := Z'.obj (n + 1)
  have h1 : (Z'.d (n + 1)).toFun ((pastedLoop g g' beta gamma sigma delta tau (n + 1)).toFun x) =
      G.add
        (G.add ((Z'.d (n + 1)).toFun ((gamma.f (n + 1 + 1)).toFun x.2))
               (G.neg ((Z'.d (n + 1)).toFun ((sigma.h (n + 1)).toFun x.1))))
        (G.add ((Z'.d (n + 1)).toFun ((g'.f (n + 1 + 1)).toFun ((tau.h (n + 1)).toFun x)))
               (G.neg ((Z'.d (n + 1)).toFun ((delta.f (n + 1)).toFun x).2))) := by
    dsimp only [pastedLoop, abSub]
    rw [(Z'.d (n + 1)).map_add, (Z'.d (n + 1)).map_add, (Z'.d (n + 1)).map_add,
        (Z'.d (n + 1)).map_neg, (Z'.d (n + 1)).map_neg]
  have h2 : (pastedLoop g g' beta gamma sigma delta tau n).toFun (((homotopyFiber g).d n).toFun x) =
      G.add
        (G.add (G.add ((gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1))
                      (G.neg ((gamma.f (n + 1)).toFun ((Z.d (n + 1)).toFun x.2))))
               (G.neg ((sigma.h n).toFun ((Y.d n).toFun x.1))))
        (G.add ((g'.f (n + 1)).toFun ((tau.h n).toFun (((homotopyFiber g).d n).toFun x)))
               (G.neg ((delta.f n).toFun (((homotopyFiber g).d n).toFun x)).2)) := by
    dsimp only [pastedLoop, homotopyFiber, abSub]
    rw [(gamma.f (n + 1)).map_add, (gamma.f (n + 1)).map_neg]
  rw [h1, h2]
  rw [ab_add4_rearr G]
  -- Left pair: gamma/sigma terms
  have hleft :
      G.add
        (G.add ((Z'.d (n + 1)).toFun ((gamma.f (n + 1 + 1)).toFun x.2))
               (G.neg ((Z'.d (n + 1)).toFun ((sigma.h (n + 1)).toFun x.1))))
        (G.add (G.add ((gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1))
                      (G.neg ((gamma.f (n + 1)).toFun ((Z.d (n + 1)).toFun x.2))))
               (G.neg ((sigma.h n).toFun ((Y.d n).toFun x.1)))) =
      (g'.f (n + 1)).toFun ((beta.f (n + 1)).toFun x.1) := by
    rw [gamma.comm (n + 1) x.2]
    rw [ab_add4_rearr G]
    have hcanc : G.add ((gamma.f (n + 1)).toFun ((Z.d (n + 1)).toFun x.2))
                       (G.add ((gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1))
                              (G.neg ((gamma.f (n + 1)).toFun ((Z.d (n + 1)).toFun x.2)))) =
                 (gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1) := by
      rw [G.add_comm ((gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1)),
          ← G.add_assoc, G.add_neg, G.zero_add]
    rw [hcanc, ← ab_neg_add_distrib G]
    have hsig : G.add ((Z'.d (n + 1)).toFun ((sigma.h (n + 1)).toFun x.1))
                      ((sigma.h n).toFun ((Y.d n).toFun x.1)) =
                abSub G ((gamma.f (n + 1)).toFun ((g.f (n + 1)).toFun x.1))
                        ((g'.f (n + 1)).toFun ((beta.f (n + 1)).toFun x.1)) :=
      sigma.eq n x.1
    rw [hsig, ab_neg_sub G, G.add_comm]
    exact ab_add_sub_cancel G _ _
  -- Right pair: g' o tau and delta^Z terms
  have hright :
      G.add
        (G.add ((Z'.d (n + 1)).toFun ((g'.f (n + 1 + 1)).toFun ((tau.h (n + 1)).toFun x)))
               (G.neg ((Z'.d (n + 1)).toFun ((delta.f (n + 1)).toFun x).2)))
        (G.add ((g'.f (n + 1)).toFun ((tau.h n).toFun (((homotopyFiber g).d n).toFun x)))
               (G.neg ((delta.f n).toFun (((homotopyFiber g).d n).toFun x)).2)) =
      G.neg ((g'.f (n + 1)).toFun ((beta.f (n + 1)).toFun x.1)) := by
    rw [g'.comm (n + 1), ab_add4_rearr G, ← (g'.f (n + 1)).map_add, ← ab_neg_add_distrib G]
    have htau : (Y'.obj (n + 1)).add ((Y'.d (n + 1)).toFun ((tau.h (n + 1)).toFun x))
                                     ((tau.h n).toFun (((homotopyFiber g).d n).toFun x)) =
                abSub (Y'.obj (n + 1)) ((delta.f (n + 1)).toFun x).1 ((beta.f (n + 1)).toFun x.1) :=
      tau.eq n x
    rw [htau]
    have hg'_sub : (g'.f (n + 1)).toFun (abSub (Y'.obj (n + 1)) ((delta.f (n + 1)).toFun x).1 ((beta.f (n + 1)).toFun x.1)) =
        abSub G ((g'.f (n + 1)).toFun ((delta.f (n + 1)).toFun x).1)
                ((g'.f (n + 1)).toFun ((beta.f (n + 1)).toFun x.1)) := by
      unfold abSub
      rw [(g'.f (n + 1)).map_add, (g'.f (n + 1)).map_neg]
    rw [hg'_sub]
    have hdel : ((delta.f n).toFun (((homotopyFiber g).d n).toFun x)).2 =
        abSub G ((g'.f (n + 1)).toFun ((delta.f (n + 1)).toFun x).1)
                ((Z'.d (n + 1)).toFun ((delta.f (n + 1)).toFun x).2) :=
      (congrArg Prod.snd (delta.comm n x)).symm
    rw [hdel, G.add_comm ((Z'.d (n + 1)).toFun _), ab_add_sub_cancel G]
    unfold abSub
    rw [G.add_comm ((g'.f (n + 1)).toFun ((delta.f (n + 1)).toFun x).1),
        G.add_assoc, G.add_neg, G.add_zero]
  rw [hleft, hright, G.add_neg]

private theorem coherence_backward {Y Z Y' Z' : ChainComplex}
    (g : ChainMap Y Z) (g' : ChainMap Y' Z')
    (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
    (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
    (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
    (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g)))
    (hH : Nonempty (ChainTwoHomotopy
      (pastedLoop g g' beta gamma sigma delta tau)
      (zeroDeg1 (homotopyFiber g) Z'))) :
    ∃ (k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)),
      Nonempty (ChainTwoHomotopy (postCompDeg1 (fiberProj g') k.h) tau.h) := by
  rcases hH with ⟨H⟩
  let k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma) := {
    h := fun n => {
      toFun := fun x => ((tau.h n).toFun x, (H.H n).toFun x)
      map_add := fun x y => Prod.ext ((tau.h n).map_add x y) ((H.H n).map_add x y)
      map_zero := Prod.ext (tau.h n).map_zero (H.H n).map_zero
      map_neg := fun x => Prod.ext ((tau.h n).map_neg x) ((H.H n).map_neg x)
    }
    eq := fun n x => by
      apply Prod.ext
      · exact tau.eq n x
      · let G := Z'.obj (n + 1 + 1)
        have hHeq : abSub G ((Z'.d (n + 1 + 1)).toFun ((H.H (n + 1)).toFun x))
                            ((H.H n).toFun (((homotopyFiber g).d n).toFun x)) =
                    (pastedLoop g g' beta gamma sigma delta tau (n + 1)).toFun x := by
          have h0 := H.eq n x
          dsimp only [zeroDeg1] at h0
          rw [ab_sub_zero G] at h0
          exact h0
        let a := (gamma.f (n + 1 + 1)).toFun x.2
        let b := (sigma.h (n + 1)).toFun x.1
        let c := (g'.f (n + 1 + 1)).toFun ((tau.h (n + 1)).toFun x)
        let d := ((delta.f (n + 1)).toFun x).2
        change G.add (abSub G c ((Z'.d (n + 1 + 1)).toFun ((H.H (n + 1)).toFun x)))
                     ((H.H n).toFun (((homotopyFiber g).d n).toFun x)) =
               abSub G d (abSub G a b)
        have hstep : G.add (abSub G c ((Z'.d (n + 1 + 1)).toFun ((H.H (n + 1)).toFun x)))
                           ((H.H n).toFun (((homotopyFiber g).d n).toFun x)) =
                     abSub G c (abSub G ((Z'.d (n + 1 + 1)).toFun ((H.H (n + 1)).toFun x))
                                        ((H.H n).toFun (((homotopyFiber g).d n).toFun x))) := by
          unfold abSub
          rw [ab_neg_add_distrib G, ab_neg_neg G, G.add_assoc]
        rw [hstep, hHeq]
        change abSub G c (G.add (abSub G a b) (abSub G c d)) = abSub G d (abSub G a b)
        unfold abSub
        rw [ab_neg_add_distrib G, ab_neg_add_distrib G, ab_neg_add_distrib G,
            ab_neg_neg G, ab_neg_neg G]
        rw [G.add_comm (G.add (G.neg a) b), ← G.add_assoc c, ← G.add_assoc c,
            G.add_neg, G.zero_add, G.add_comm]
  }
  refine ⟨k, ⟨{
    H := fun n => {
      toFun := fun _ => (Y'.obj (n + 1 + 1)).zero
      map_add := fun _ _ => ((Y'.obj (n + 1 + 1)).zero_add _).symm
      map_zero := rfl
      map_neg := fun _ => (ab_neg_zero (Y'.obj (n + 1 + 1))).symm
    }
    eq := fun n x => by
      dsimp only [postCompDeg1, fiberProj, k]
      rw [(Y'.d (n + 1 + 1)).map_zero, ab_sub_self, ab_sub_self]
  }⟩⟩

private theorem coherence_forward {Y Z Y' Z' : ChainComplex}
    (g : ChainMap Y Z) (g' : ChainMap Y' Z')
    (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
    (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
    (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
    (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g)))
    (hk : ∃ (k : ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)),
      Nonempty (ChainTwoHomotopy (postCompDeg1 (fiberProj g') k.h) tau.h)) :
    Nonempty (ChainTwoHomotopy
      (pastedLoop g g' beta gamma sigma delta tau)
      (zeroDeg1 (homotopyFiber g) Z')) := by
  rcases hk with ⟨k, ⟨K⟩⟩
  refine ⟨{
    H := fun n => {
      toFun := fun x =>
        abSub (Z'.obj (n + 1 + 1))
          ((k.h n).toFun x).2
          ((g'.f (n + 1 + 1)).toFun ((K.H n).toFun x))
      map_add := fun x y => by
        let G := Z'.obj (n + 1 + 1)
        have hkz : ((k.h n).toFun (((homotopyFiber g).obj n).add x y)).2 =
                   G.add ((k.h n).toFun x).2 ((k.h n).toFun y).2 :=
          congrArg Prod.snd ((k.h n).map_add x y)
        rw [hkz, (K.H n).map_add, (g'.f (n + 1 + 1)).map_add]
        unfold abSub
        rw [ab_neg_add_distrib G, ab_add4_rearr G]
      map_zero := by
        let G := Z'.obj (n + 1 + 1)
        have hkz : ((k.h n).toFun ((homotopyFiber g).obj n).zero).2 = G.zero :=
          congrArg Prod.snd (k.h n).map_zero
        rw [hkz, (K.H n).map_zero, (g'.f (n + 1 + 1)).map_zero, ab_sub_self G]
      map_neg := fun x => by
        let G := Z'.obj (n + 1 + 1)
        have hkz : ((k.h n).toFun (((homotopyFiber g).obj n).neg x)).2 =
                   G.neg ((k.h n).toFun x).2 :=
          congrArg Prod.snd ((k.h n).map_neg x)
        rw [hkz, (K.H n).map_neg, (g'.f (n + 1 + 1)).map_neg]
        unfold abSub
        rw [ab_neg_add_distrib G]
    }
    eq := fun n x => by
      let G := Z'.obj (n + 1 + 1)
      dsimp only [zeroDeg1]
      rw [ab_sub_zero G]
      have hk2 : G.add (abSub G ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1)
                                ((Z'.d (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).2))
                       ((k.h n).toFun (((homotopyFiber g).d n).toFun x)).2 =
                 abSub G ((delta.f (n + 1)).toFun x).2
                         (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1)) :=
        congrArg Prod.snd (k.eq n x)
      have hKeq : abSub (Y'.obj (n + 1 + 1))
                    ((Y'.d (n + 1 + 1)).toFun ((K.H (n + 1)).toFun x))
                    ((K.H n).toFun (((homotopyFiber g).d n).toFun x)) =
                  abSub (Y'.obj (n + 1 + 1))
                    ((k.h (n + 1)).toFun x).1
                    ((tau.h (n + 1)).toFun x) :=
        K.eq n x
      have hgK : abSub G ((Z'.d (n + 1 + 1)).toFun ((g'.f (n + 1 + 1 + 1)).toFun ((K.H (n + 1)).toFun x)))
                         ((g'.f (n + 1 + 1)).toFun ((K.H n).toFun (((homotopyFiber g).d n).toFun x))) =
                 abSub G ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1)
                         ((g'.f (n + 1 + 1)).toFun ((tau.h (n + 1)).toFun x)) := by
        rw [g'.comm (n + 1 + 1)]
        have h1 := congrArg (g'.f (n + 1 + 1)).toFun hKeq
        unfold abSub at h1 ⊢
        rw [(g'.f (n + 1 + 1)).map_add, (g'.f (n + 1 + 1)).map_neg,
            (g'.f (n + 1 + 1)).map_add, (g'.f (n + 1 + 1)).map_neg] at h1
        exact h1
      -- Expand LHS: d(k^Z - g'(K)) - (k^Z(d) - g'(K(d))) = (d(k^Z) - k^Z(d)) - (d(g'(K)) - g'(K(d)))
      have hlhs : abSub G
                    ((Z'.d (n + 1 + 1)).toFun (abSub (Z'.obj (n + 1 + 1 + 1))
                      ((k.h (n + 1)).toFun x).2
                      ((g'.f (n + 1 + 1 + 1)).toFun ((K.H (n + 1)).toFun x))))
                    (abSub G ((k.h n).toFun (((homotopyFiber g).d n).toFun x)).2
                             ((g'.f (n + 1 + 1)).toFun ((K.H n).toFun (((homotopyFiber g).d n).toFun x)))) =
                  abSub G
                    (abSub G ((Z'.d (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).2)
                             ((k.h n).toFun (((homotopyFiber g).d n).toFun x)).2)
                    (abSub G ((Z'.d (n + 1 + 1)).toFun ((g'.f (n + 1 + 1 + 1)).toFun ((K.H (n + 1)).toFun x)))
                             ((g'.f (n + 1 + 1)).toFun ((K.H n).toFun (((homotopyFiber g).d n).toFun x)))) := by
        unfold abSub
        rw [(Z'.d (n + 1 + 1)).map_add, (Z'.d (n + 1 + 1)).map_neg,
            ab_neg_add_distrib G, ab_neg_add_distrib G, ab_add4_rearr G]
      rw [hlhs, hgK]
      -- From hk2, solve for d(k^Z) - k^Z(d)
      have hkz_diff : abSub G ((Z'.d (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).2)
                              ((k.h n).toFun (((homotopyFiber g).d n).toFun x)).2 =
                      G.add (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1))
                            (abSub G ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1)
                                     ((delta.f (n + 1)).toFun x).2) := by
        let kz := abSub G ((Z'.d (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).2)
                          ((k.h n).toFun (((homotopyFiber g).d n).toFun x)).2
        have hk2' : abSub G ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1) kz =
                    abSub G ((delta.f (n + 1)).toFun x).2
                            (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1)) := by
          unfold kz abSub at hk2 ⊢
          rw [ab_neg_add_distrib G, ab_neg_neg G, ← G.add_assoc]
          exact hk2
        have hk2'' : (g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1 =
                     G.add (abSub G ((delta.f (n + 1)).toFun x).2
                                    (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1)))
                           kz := (ab_sub_eq_iff G _ _ _).mp hk2'
        have hk3 := congrArg (G.add (G.neg (abSub G ((delta.f (n + 1)).toFun x).2
                       (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1))))) hk2''
        rw [← G.add_assoc, ab_neg_add G, G.zero_add, ab_neg_sub G] at hk3
        change kz = G.add (abSub G ((gamma.f (n + 1 + 1)).toFun x.2) ((sigma.h (n + 1)).toFun x.1))
                          (abSub G ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1)
                                   ((delta.f (n + 1)).toFun x).2)
        rw [← hk3]
        unfold abSub
        rw [G.add_assoc, G.add_comm (G.neg ((delta.f (n + 1)).toFun x).2)]
      rw [hkz_diff]
      dsimp only [pastedLoop]
      unfold abSub
      rw [ab_neg_add_distrib G, ab_neg_neg G, G.add_assoc,
          G.add_assoc ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1),
          G.add_comm (G.neg ((delta.f (n + 1)).toFun x).2),
          ← G.add_assoc ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1),
          ← G.add_assoc ((g'.f (n + 1 + 1)).toFun ((k.h (n + 1)).toFun x).1),
          G.add_neg, G.zero_add]
  }⟩

/-!
## Section 3: Concrete Z-Chain Complexes and Negative/Positive Witnesses
-/

private abbrev zeroGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

private abbrev intGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm

private def zeroAbHom (G H : AbGroup) : AbHom G H where
  toFun := fun _ => H.zero
  map_add := fun _ _ => (H.zero_add H.zero).symm
  map_zero := rfl
  map_neg := fun _ => (ab_neg_zero H).symm

private def idAbHom (G : AbGroup) : AbHom G G where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_zero := rfl
  map_neg := fun _ => rfl

private abbrev zeroChainComplex : ChainComplex where
  obj := fun _ => zeroGroup
  d := fun _ => zeroAbHom zeroGroup zeroGroup
  d_sq := fun _ _ => rfl

private def zeroChainMap (C D : ChainComplex) : ChainMap C D where
  f := fun n => zeroAbHom (C.obj n) (D.obj n)
  comm := fun n _ => (D.d n).map_zero

private def idChainMap (C : ChainComplex) : ChainMap C C where
  f := fun n => idAbHom (C.obj n)
  comm := fun _ _ => rfl

/-- Sphere complex S^1(Z): Z concentrated in degree 1, zero elsewhere. -/
private abbrev sphere1Obj : Int → AbGroup
  | Int.ofNat 1 => intGroup
  | _ => zeroGroup

private abbrev sphere1Complex : ChainComplex where
  obj := sphere1Obj
  d := fun n => zeroAbHom (sphere1Obj (n + 1)) (sphere1Obj n)
  d_sq := fun _ _ => rfl

private theorem witness_negative :
    ∃ (Y Z Y' Z' : ChainComplex) (g : ChainMap Y Z) (g' : ChainMap Y' Z')
      (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
      (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
      (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
      (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g))),
    ¬ Nonempty (ChainTwoHomotopy
        (pastedLoop g g' beta gamma sigma delta tau)
        (zeroDeg1 (homotopyFiber g) Z')) ∧
    ¬ Nonempty (ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)) := by
  let g : ChainMap zeroChainComplex sphere1Complex := zeroChainMap zeroChainComplex sphere1Complex
  let beta : ChainMap zeroChainComplex zeroChainComplex := zeroChainMap zeroChainComplex zeroChainComplex
  let gamma : ChainMap sphere1Complex sphere1Complex := idChainMap sphere1Complex
  let sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g beta) := {
    h := fun n => zeroAbHom (zeroChainComplex.obj n) (sphere1Complex.obj (n + 1))
    eq := fun n _ => by
      dsimp only [compChainMap, gamma, idChainMap, idAbHom, g, zeroChainMap, beta, zeroAbHom]
      rw [(sphere1Obj (n + 1)).zero_add, ab_sub_self]
  }
  let delta : ChainMap (homotopyFiber g) (homotopyFiber g) :=
    zeroChainMap (homotopyFiber g) (homotopyFiber g)
  let tau : ChainHomotopy (compChainMap (fiberProj g) delta) (compChainMap beta (fiberProj g)) := {
    h := fun n => zeroAbHom ((homotopyFiber g).obj n) (zeroChainComplex.obj (n + 1))
    eq := fun _ _ => rfl
  }
  refine ⟨zeroChainComplex, sphere1Complex, zeroChainComplex, sphere1Complex,
          g, g, beta, gamma, sigma, delta, tau, ?_, ?_⟩
  · rintro ⟨H⟩
    have h1 : (sphere1Complex.obj ((-1 : Int) + 1 + 1)).Carrier = Int := rfl
    have hEq := H.eq (-1) ((), h1.mpr (1 : Int))
    have hd0 : ((homotopyFiber g).d (-1)).toFun ((), h1.mpr (1 : Int)) = ((homotopyFiber g).obj (-1)).zero := rfl
    rw [hd0, (H.H (-1)).map_zero] at hEq
    change (0 : Int) + -(0 : Int) = (((1 : Int) + -(0 : Int)) + ((0 : Int) + -(0 : Int))) + -(0 : Int) at hEq
    omega
  · rintro ⟨k⟩
    have h1 : (sphere1Complex.obj ((-1 : Int) + 1 + 1)).Carrier = Int := rfl
    have hEq := congrArg Prod.snd (k.eq (-1) ((), h1.mpr (1 : Int)))
    have hd0 : ((homotopyFiber g).d (-1)).toFun ((), h1.mpr (1 : Int)) = ((homotopyFiber g).obj (-1)).zero := rfl
    rw [hd0, (k.h (-1)).map_zero] at hEq
    change ((0 : Int) + -(0 : Int)) + (0 : Int) = (0 : Int) + -((1 : Int) + -(0 : Int)) at hEq
    omega

/-- Contractible disk complex D^1(Z): Z in degrees 0 and 1 with d_0 = id_Z, zero elsewhere. -/
private abbrev diskObj : Int → AbGroup
  | Int.ofNat 0 => intGroup
  | Int.ofNat 1 => intGroup
  | _ => zeroGroup

private def diskD (n : Int) : AbHom (diskObj (n + 1)) (diskObj n) :=
  if h : n = 0 then
    { toFun := fun x => by
        subst h; exact x
      map_add := fun x y => by subst h; rfl
      map_zero := by subst h; rfl
      map_neg := fun x => by subst h; rfl }
  else
    zeroAbHom (diskObj (n + 1)) (diskObj n)

private abbrev diskComplex : ChainComplex where
  obj := diskObj
  d := diskD
  d_sq := fun n x => by
    unfold diskD
    by_cases h0 : n = 0
    · subst h0
      simp [zeroAbHom]
      rfl
    · simp [h0, zeroAbHom]

private theorem witness_positive :
    ∃ (Y Z Y' Z' : ChainComplex) (g : ChainMap Y Z) (g' : ChainMap Y' Z')
      (beta : ChainMap Y Y') (gamma : ChainMap Z Z')
      (sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g' beta))
      (delta : ChainMap (homotopyFiber g) (homotopyFiber g'))
      (tau : ChainHomotopy (compChainMap (fiberProj g') delta) (compChainMap beta (fiberProj g))),
    (∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
      (delta.f n).toFun x ≠ ((fibInducedMap g g' beta gamma sigma).f n).toFun x) ∧
    (∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
      (tau.h n).toFun x ≠ (Y'.obj (n + 1)).zero) ∧
    Nonempty (ChainTwoHomotopy
      (pastedLoop g g' beta gamma sigma delta tau)
      (zeroDeg1 (homotopyFiber g) Z')) ∧
    Nonempty (ChainHomotopy delta (fibInducedMap g g' beta gamma sigma)) := by
  let g : ChainMap diskComplex zeroChainComplex := zeroChainMap diskComplex zeroChainComplex
  let beta : ChainMap diskComplex diskComplex := idChainMap diskComplex
  let gamma : ChainMap zeroChainComplex zeroChainComplex := idChainMap zeroChainComplex
  let sigma : ChainHomotopy (compChainMap gamma g) (compChainMap g beta) := {
    h := fun n => zeroAbHom (diskComplex.obj n) (zeroChainComplex.obj (n + 1))
    eq := fun _ _ => rfl
  }
  let delta : ChainMap (homotopyFiber g) (homotopyFiber g) :=
    zeroChainMap (homotopyFiber g) (homotopyFiber g)
  let tauH : ∀ n : Int, AbHom ((homotopyFiber g).obj n) (diskComplex.obj (n + 1)) := fun n =>
    if h : n = 0 then
      { toFun := fun p => by subst h; exact (diskObj 0).neg p.1
        map_add := fun p q => by
          subst h
          exact ab_neg_add_distrib (diskObj 0) p.1 q.1
        map_zero := by subst h; exact ab_neg_zero (diskObj 0)
        map_neg := fun p => by subst h; rfl }
    else
      zeroAbHom ((homotopyFiber g).obj n) (diskComplex.obj (n + 1))
  let tau : ChainHomotopy (compChainMap (fiberProj g) delta) (compChainMap beta (fiberProj g)) := {
    h := tauH
    eq := fun n x => by
      by_cases hneg1 : n = -1
      · subst hneg1
        have h0 : (-1 : Int) + 1 = 0 := by omega
        have hne : (-1 : Int) ≠ 0 := by omega
        dsimp only [tauH, compChainMap, fiberProj, delta, beta, zeroChainMap, idChainMap,
          idAbHom, zeroAbHom, abSub, diskComplex, diskD]
        simp only [h0, hne, ↓reduceDIte]
        exact (diskObj 0).add_zero _ |>.trans ((diskObj 0).zero_add _).symm
      · by_cases h0 : n = 0
        · subst h0
          have h1ne : (0 : Int) + 1 ≠ 0 := by omega
          dsimp only [tauH, compChainMap, fiberProj, delta, beta, zeroChainMap, idChainMap,
            idAbHom, zeroAbHom, abSub, diskComplex, diskD, homotopyFiber]
          simp only [h1ne, ↓reduceDIte]
          rfl
        · have hunit : ∀ (m : Int), m ≠ 0 → m ≠ 1 → ∀ a b : (diskObj m).Carrier, a = b := by
            intro m hm0 hm1 a b
            cases m with
            | ofNat k =>
              cases k with
              | zero => exact absurd rfl hm0
              | succ k =>
                cases k with
                | zero => exact absurd rfl hm1
                | succ _ => rfl
            | negSucc _ => rfl
          exact hunit (n + 1) (by omega) (by omega) _ _
  }
  have hNull : Nonempty (ChainTwoHomotopy
      (pastedLoop g g beta gamma sigma delta tau)
      (zeroDeg1 (homotopyFiber g) zeroChainComplex)) :=
    ⟨{ H := fun n => zeroAbHom ((homotopyFiber g).obj n) (zeroChainComplex.obj (n + 1 + 1))
       eq := fun _ _ => rfl }⟩
  have hDiff : ∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
      (delta.f n).toFun x ≠ ((fibInducedMap g g beta gamma sigma).f n).toFun x := by
    refine ⟨0, ((1 : Int), ()), ?_⟩
    intro heq
    have h1 := congrArg Prod.fst heq
    change (0 : Int) = 1 at h1
    omega
  have hTauNe : ∃ (n : Int) (x : ((homotopyFiber g).obj n).Carrier),
      (tau.h n).toFun x ≠ (diskComplex.obj (n + 1)).zero := by
    refine ⟨0, ((1 : Int), ()), ?_⟩
    intro heq
    dsimp only [tau, tauH] at heq
    change (-1 : Int) = 0 at heq
    omega
  obtain ⟨k, _⟩ := coherence_backward g g beta gamma sigma delta tau hNull
  exact ⟨diskComplex, zeroChainComplex, diskComplex, zeroChainComplex,
         g, g, beta, gamma, sigma, delta, tau, hDiff, hTauNe, hNull, ⟨k⟩⟩

/-!
## Section 4: Assembly of Main Theorem
-/

theorem main_proof : type_of% @OMA.S_mo_404081.main := by
  refine ⟨?_, witness_negative, witness_positive⟩
  intro Y Z Y' Z' g g' beta gamma sigma delta tau
  exact ⟨pastedLoop_is_cycle g g' beta gamma sigma delta tau,
         ⟨coherence_forward g g' beta gamma sigma delta tau,
          coherence_backward g g' beta gamma sigma delta tau⟩⟩

end OMA.P_mo_404081

theorem OMA.solution : type_of% @OMA.S_mo_404081.main :=
  OMA.P_mo_404081.main_proof
