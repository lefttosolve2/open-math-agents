import OMAStatements.S_mo_258234

/-!
# Proof of `mo-258234` — Chern isomorphism theorem in odd theory

Purely constructive proof (zero `Classical.choice`, axioms `[propext]`) of
`OMA.S_mo_258234.main`.
-/

namespace OMA.P_mo_258234

open OMA.S_mo_258234

/-! ## Section 1: Elementary abelian group lemmas -/

private lemma ab_add_right_neg (A : AbGroup) (x : A.Carrier) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_add_sub_cancel (A : AbGroup) (x y : A.Carrier) :
    A.add (A.add x (A.neg y)) y = x := by
  rw [A.add_assoc, A.add_left_neg, A.add_zero]

private lemma ab_sub_add_cancel (A : AbGroup) (x y : A.Carrier) :
    A.add (A.add x y) (A.neg y) = x := by
  rw [A.add_assoc, ab_add_right_neg, A.add_zero]

private lemma ab_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun (A.neg x)) (f.toFun x) = B.zero := by
    rw [← f.map_add, A.add_left_neg, f.map_zero]
  have h2 := congrArg (fun z => B.add z (B.neg (f.toFun x))) h1
  rw [ab_sub_add_cancel, B.zero_add] at h2
  exact h2

private lemma ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
      A.add_assoc x (A.neg y) y, A.add_left_neg, A.add_zero, A.add_left_neg]
  have h2 := congrArg (fun z => A.add z (A.neg (A.add x y))) h1
  rw [ab_sub_add_cancel, A.zero_add] at h2
  exact h2.symm

/-! ## Section 2: Reduced Chern character and odd Chern isomorphism (Clause 1) -/

private def chRed (S : ChernSuspensionSystem) :
    AbIso (AbKernel S.iK) (AbKernel S.iH) where
  fwd :=
    { toFun := fun x =>
        ⟨S.ch_SM.fwd.toFun x.val, by rw [S.nat_i, x.property, S.ch_pt.fwd.map_zero]⟩
      map_zero := Subtype.ext S.ch_SM.fwd.map_zero
      map_add := fun x y => Subtype.ext (S.ch_SM.fwd.map_add x.val y.val) }
  bwd :=
    { toFun := fun y =>
        ⟨S.ch_SM.bwd.toFun y.val, by
          have h1 : S.ch_pt.fwd.toFun (S.iK.toFun (S.ch_SM.bwd.toFun y.val)) = S.H_ev_pt.zero := by
            rw [← S.nat_i, S.ch_SM.right_inv, y.property]
          have h2 := congrArg S.ch_pt.bwd.toFun h1
          rw [S.ch_pt.left_inv, S.ch_pt.bwd.map_zero] at h2
          exact h2⟩
      map_zero := Subtype.ext S.ch_SM.bwd.map_zero
      map_add := fun x y => Subtype.ext (S.ch_SM.bwd.map_add x.val y.val) }
  left_inv := fun x => Subtype.ext (S.ch_SM.left_inv x.val)
  right_inv := fun y => Subtype.ext (S.ch_SM.right_inv y.val)

private def chOdd (S : ChernSuspensionSystem) : AbIso S.K1_M S.H_odd_M where
  fwd := AbHom.comp S.suspH.bwd (AbHom.comp (chRed S).fwd S.suspK.fwd)
  bwd := AbHom.comp S.suspK.bwd (AbHom.comp (chRed S).bwd S.suspH.fwd)
  left_inv := fun x => by
    dsimp only [AbHom.comp]
    rw [S.suspH.right_inv, (chRed S).left_inv, S.suspK.left_inv]
  right_inv := fun y => by
    dsimp only [AbHom.comp]
    rw [S.suspK.right_inv, (chRed S).right_inv, S.suspH.left_inv]

/-! ## Section 3: Unreduced suspension splitting (Clause 2) -/

private def splitOfRetract {E B K : AbGroup}
    (i : AbHom E B) (r : AbHom B E) (hir : ∀ u, i.toFun (r.toFun u) = u)
    (susp : AbIso K (AbKernel i)) :
    AbIso E (AbProd K B) where
  fwd :=
    { toFun := fun x =>
        (susp.bwd.toFun ⟨E.add x (E.neg (r.toFun (i.toFun x))), by
          rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩,
         i.toFun x)
      map_zero := by
        apply Prod.ext
        · have hz : (⟨E.add E.zero (E.neg (r.toFun (i.toFun E.zero))), by
              rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩ : (AbKernel i).Carrier) =
              (AbKernel i).zero := by
            apply Subtype.ext
            change E.add E.zero (E.neg (r.toFun (i.toFun E.zero))) = E.zero
            rw [i.map_zero, r.map_zero, E.zero_add]
            have h0 : E.add (E.neg E.zero) E.zero = E.zero := E.add_left_neg E.zero
            rw [E.add_zero] at h0
            exact h0
          rw [hz, susp.bwd.map_zero]; rfl
        · exact i.map_zero
      map_add := fun x y => by
        apply Prod.ext
        · let kx : (AbKernel i).Carrier :=
            ⟨E.add x (E.neg (r.toFun (i.toFun x))), by
              rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩
          let ky : (AbKernel i).Carrier :=
            ⟨E.add y (E.neg (r.toFun (i.toFun y))), by
              rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩
          let kxy : (AbKernel i).Carrier :=
            ⟨E.add (E.add x y) (E.neg (r.toFun (i.toFun (E.add x y)))), by
              rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩
          have hker : kxy = (AbKernel i).add kx ky := by
            apply Subtype.ext
            change E.add (E.add x y) (E.neg (r.toFun (i.toFun (E.add x y)))) =
              E.add (E.add x (E.neg (r.toFun (i.toFun x)))) (E.add y (E.neg (r.toFun (i.toFun y))))
            rw [i.map_add, r.map_add, ab_neg_add]
            rw [E.add_assoc, E.add_assoc]
            congr 1
            rw [← E.add_assoc y, E.add_comm y (E.neg (r.toFun (i.toFun x))), E.add_assoc]
          change susp.bwd.toFun kxy = K.add (susp.bwd.toFun kx) (susp.bwd.toFun ky)
          rw [hker, susp.bwd.map_add]
        · exact i.map_add x y }
  bwd :=
    { toFun := fun p => E.add (susp.fwd.toFun p.1).val (r.toFun p.2)
      map_zero := by
        change E.add (susp.fwd.toFun K.zero).val (r.toFun B.zero) = E.zero
        rw [susp.fwd.map_zero, r.map_zero, E.add_zero]
        rfl
      map_add := fun p q => by
        change E.add (susp.fwd.toFun (K.add p.1 q.1)).val (r.toFun (B.add p.2 q.2)) =
          E.add (E.add (susp.fwd.toFun p.1).val (r.toFun p.2))
            (E.add (susp.fwd.toFun q.1).val (r.toFun q.2))
        rw [susp.fwd.map_add, r.map_add]
        change E.add (E.add (susp.fwd.toFun p.1).val (susp.fwd.toFun q.1).val)
            (E.add (r.toFun p.2) (r.toFun q.2)) = _
        rw [E.add_assoc, E.add_assoc]
        congr 1
        rw [← E.add_assoc (susp.fwd.toFun q.1).val,
          E.add_comm (susp.fwd.toFun q.1).val (r.toFun p.2), E.add_assoc] }
  left_inv := fun x => by
    let kx : (AbKernel i).Carrier :=
      ⟨E.add x (E.neg (r.toFun (i.toFun x))), by
        rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩
    change E.add (susp.fwd.toFun (susp.bwd.toFun kx)).val (r.toFun (i.toFun x)) = x
    rw [susp.right_inv kx]
    exact ab_add_sub_cancel E x (r.toFun (i.toFun x))
  right_inv := fun p => by
    apply Prod.ext
    · dsimp only
      have hi : i.toFun (E.add (susp.fwd.toFun p.1).val (r.toFun p.2)) = p.2 := by
        rw [i.map_add, (susp.fwd.toFun p.1).property, hir, B.zero_add]
      have hsub : (⟨E.add (E.add (susp.fwd.toFun p.1).val (r.toFun p.2))
            (E.neg (r.toFun (i.toFun (E.add (susp.fwd.toFun p.1).val (r.toFun p.2))))), by
            rw [i.map_add, ab_map_neg, hir, ab_add_right_neg]⟩ : (AbKernel i).Carrier) =
          susp.fwd.toFun p.1 := by
        apply Subtype.ext
        change E.add (E.add (susp.fwd.toFun p.1).val (r.toFun p.2))
          (E.neg (r.toFun (i.toFun (E.add (susp.fwd.toFun p.1).val (r.toFun p.2))))) =
          (susp.fwd.toFun p.1).val
        rw [hi, ab_sub_add_cancel]
      rw [hsub, susp.left_inv]
    · dsimp only
      rw [i.map_add, (susp.fwd.toFun p.1).property, hir, B.zero_add]

private lemma split_comm (S : ChernSuspensionSystem) (x : S.K0_SM.Carrier) :
    (splitOfRetract S.iH S.rH S.iH_rH S.suspH).fwd.toFun (S.ch_SM.fwd.toFun x) =
      ((chOdd S).fwd.toFun ((splitOfRetract S.iK S.rK S.iK_rK S.suspK).fwd.toFun x).1,
       S.ch_pt.fwd.toFun ((splitOfRetract S.iK S.rK S.iK_rK S.suspK).fwd.toFun x).2) := by
  apply Prod.ext
  · let kx : (AbKernel S.iK).Carrier :=
      ⟨S.K0_SM.add x (S.K0_SM.neg (S.rK.toFun (S.iK.toFun x))), by
        rw [S.iK.map_add, ab_map_neg, S.iK_rK, ab_add_right_neg]⟩
    have hinv := S.suspK.right_inv kx
    dsimp only [splitOfRetract, chOdd, chRed, AbHom.comp]
    apply congrArg S.suspH.bwd.toFun
    apply Subtype.ext
    change S.H_ev_SM.add (S.ch_SM.fwd.toFun x)
        (S.H_ev_SM.neg (S.rH.toFun (S.iH.toFun (S.ch_SM.fwd.toFun x)))) =
      S.ch_SM.fwd.toFun (S.suspK.fwd.toFun (S.suspK.bwd.toFun kx)).val
    rw [hinv]
    change S.H_ev_SM.add (S.ch_SM.fwd.toFun x)
        (S.H_ev_SM.neg (S.rH.toFun (S.iH.toFun (S.ch_SM.fwd.toFun x)))) =
      S.ch_SM.fwd.toFun (S.K0_SM.add x (S.K0_SM.neg (S.rK.toFun (S.iK.toFun x))))
    rw [S.ch_SM.fwd.map_add, ab_map_neg, S.nat_r, S.nat_i]
  · dsimp only [splitOfRetract]
    exact S.nat_i x

/-! ## Section 4: Naturality of `ch_odd` (Clause 3) -/

private lemma ch_odd_natural
    (S₁ S₂ : ChernSuspensionSystem) (Φ : ChernSysHom S₁ S₂)
    (ch₁ : AbIso S₁.K1_M S₁.H_odd_M) (ch₂ : AbIso S₂.K1_M S₂.H_odd_M)
    (h₁ : ∀ x, (S₁.suspH.fwd.toFun (ch₁.fwd.toFun x)).val =
      S₁.ch_SM.fwd.toFun (S₁.suspK.fwd.toFun x).val)
    (h₂ : ∀ x, (S₂.suspH.fwd.toFun (ch₂.fwd.toFun x)).val =
      S₂.ch_SM.fwd.toFun (S₂.suspK.fwd.toFun x).val)
    (x : S₁.K1_M.Carrier) :
    Φ.fHodd.toFun (ch₁.fwd.toFun x) = ch₂.fwd.toFun (Φ.fK1.toFun x) := by
  have hval : (S₂.suspH.fwd.toFun (Φ.fHodd.toFun (ch₁.fwd.toFun x))).val =
      (S₂.suspH.fwd.toFun (ch₂.fwd.toFun (Φ.fK1.toFun x))).val := by
    rw [Φ.comm_suspH, h₁, Φ.comm_ch, ← Φ.comm_suspK, ← h₂]
  have hsub : S₂.suspH.fwd.toFun (Φ.fHodd.toFun (ch₁.fwd.toFun x)) =
      S₂.suspH.fwd.toFun (ch₂.fwd.toFun (Φ.fK1.toFun x)) :=
    Subtype.ext hval
  have hres := congrArg S₂.suspH.bwd.toFun hsub
  rw [S₂.suspH.left_inv, S₂.suspH.left_inv] at hres
  exact hres

/-! ## Section 5: Non-existence of unreduced isomorphisms `ℤ × ℤ ≇ ℤ` and `ℤ ≇ 0` (Clauses 4 & 5) -/

private lemma int_hom_ofNat_left (f : AbHom (AbProd intAb intAb) intAb) :
    ∀ n : Nat, f.toFun ((n : Int), (0 : Int)) = (n : Int) * f.toFun (1, 0)
  | 0 => by
      have hz : f.toFun (((0 : Nat) : Int), (0 : Int)) = (0 : Int) := f.map_zero
      rw [hz]
      exact (Int.zero_mul _).symm
  | n + 1 => by
      have hadd := f.map_add ((n : Int), (0 : Int)) ((1 : Int), (0 : Int))
      change f.toFun ((n : Int) + 1, (0 : Int) + 0) =
        f.toFun ((n : Int), (0 : Int)) + f.toFun (1, 0) at hadd
      rw [Int.add_zero] at hadd
      have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
      rw [hsucc, hadd, int_hom_ofNat_left f n, Int.add_mul, Int.one_mul]

private lemma int_hom_left (f : AbHom (AbProd intAb intAb) intAb) (x : Int) :
    f.toFun (x, (0 : Int)) = x * f.toFun (1, 0) := by
  cases x with
  | ofNat n => exact int_hom_ofNat_left f n
  | negSucc n =>
      have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hneg]
      have h := ab_map_neg f (((n + 1 : Nat) : Int), (0 : Int))
      change f.toFun (-((n + 1 : Nat) : Int), -(0 : Int)) =
        -f.toFun (((n + 1 : Nat) : Int), (0 : Int)) at h
      have hz : -(0 : Int) = 0 := rfl
      rw [hz] at h
      rw [h, int_hom_ofNat_left f (n + 1), Int.neg_mul]

private lemma int_hom_ofNat_right (f : AbHom (AbProd intAb intAb) intAb) :
    ∀ n : Nat, f.toFun ((0 : Int), (n : Int)) = (n : Int) * f.toFun (0, 1)
  | 0 => by
      have hz : f.toFun ((0 : Int), ((0 : Nat) : Int)) = (0 : Int) := f.map_zero
      rw [hz]
      exact (Int.zero_mul _).symm
  | n + 1 => by
      have hadd := f.map_add ((0 : Int), (n : Int)) ((0 : Int), (1 : Int))
      change f.toFun ((0 : Int) + 0, (n : Int) + 1) =
        f.toFun ((0 : Int), (n : Int)) + f.toFun (0, 1) at hadd
      rw [Int.add_zero] at hadd
      have hsucc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := Int.natCast_succ n
      rw [hsucc, hadd, int_hom_ofNat_right f n, Int.add_mul, Int.one_mul]

private lemma int_hom_right (f : AbHom (AbProd intAb intAb) intAb) (y : Int) :
    f.toFun ((0 : Int), y) = y * f.toFun (0, 1) := by
  cases y with
  | ofNat n => exact int_hom_ofNat_right f n
  | negSucc n =>
      have hneg : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hneg]
      have h := ab_map_neg f ((0 : Int), ((n + 1 : Nat) : Int))
      change f.toFun (-(0 : Int), -((n + 1 : Nat) : Int)) =
        -f.toFun ((0 : Int), ((n + 1 : Nat) : Int)) at h
      have hz : -(0 : Int) = 0 := rfl
      rw [hz] at h
      rw [h, int_hom_ofNat_right f (n + 1), Int.neg_mul]

private lemma int_hom_formula (f : AbHom (AbProd intAb intAb) intAb) (x y : Int) :
    f.toFun (x, y) = x * f.toFun (1, 0) + y * f.toFun (0, 1) := by
  have hadd := f.map_add (x, (0 : Int)) ((0 : Int), y)
  change f.toFun (x + 0, 0 + y) = f.toFun (x, 0) + f.toFun (0, y) at hadd
  rw [Int.add_zero, Int.zero_add] at hadd
  rw [hadd, int_hom_left f x, int_hom_right f y]

private lemma not_iso_intProd_int :
    ¬ Nonempty (AbIso (AbProd intAb intAb) intAb) := by
  intro ⟨e⟩
  let a : Int := e.fwd.toFun (1, 0)
  let b : Int := e.fwd.toFun (0, 1)
  have hzero : e.fwd.toFun (b, -a) = e.fwd.toFun (0, 0) := by
    rw [int_hom_formula e.fwd b (-a), int_hom_formula e.fwd 0 0]
    show b * a + (-a) * b = 0 * a + 0 * b
    rw [Int.neg_mul, Int.mul_comm a b, Int.add_comm (b * a) (-(b * a)), Int.add_left_neg,
      Int.zero_mul, Int.zero_mul, Int.add_zero]
  have hpair := congrArg e.bwd.toFun hzero
  have hl1 : e.bwd.toFun (e.fwd.toFun (b, -a)) = (b, -a) := e.left_inv (b, -a)
  have hl2 : e.bwd.toFun (e.fwd.toFun (0, 0)) = (0, 0) := e.left_inv (0, 0)
  rw [hl1, hl2] at hpair
  have hb : b = 0 := congrArg Prod.fst hpair
  have hna : -a = 0 := congrArg Prod.snd hpair
  have ha : a = 0 := by omega
  have h1 := e.right_inv (1 : Int)
  rcases hpair' : e.bwd.toFun (1 : Int) with ⟨u, v⟩
  rw [hpair', int_hom_formula e.fwd u v] at h1
  change u * a + v * b = 1 at h1
  rw [ha, hb, Int.mul_zero, Int.mul_zero, Int.add_zero] at h1
  exact absurd h1 (by decide)

private lemma not_iso_int_zero : ¬ Nonempty (AbIso intAb zeroAb) := by
  intro ⟨e⟩
  have h01 : e.fwd.toFun (0 : Int) = e.fwd.toFun (1 : Int) := by
    cases e.fwd.toFun (0 : Int)
    cases e.fwd.toFun (1 : Int)
    rfl
  have h : (0 : Int) = (1 : Int) :=
    (e.left_inv (0 : Int)).symm.trans ((congrArg e.bwd.toFun h01).trans (e.left_inv (1 : Int)))
  exact absurd h (by decide)

/-! ## Section 6: Final assembly -/

private theorem main_proved : type_of% @OMA.S_mo_258234.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨chRed S, chOdd S, fun _ => rfl, fun _ => rfl⟩
  · intro S
    exact ⟨splitOfRetract S.iK S.rK S.iK_rK S.suspK,
      splitOfRetract S.iH S.rH S.iH_rH S.suspH,
      chOdd S, fun _ => rfl, fun _ => rfl, split_comm S⟩
  · exact ch_odd_natural
  · refine ⟨⟨chOdd circleChernSys, rfl, by decide⟩, not_iso_intProd_int⟩
  · exact ⟨⟨chOdd ptChernSys⟩, not_iso_int_zero⟩

end OMA.P_mo_258234

theorem OMA.solution : type_of% @OMA.S_mo_258234.main :=
  OMA.P_mo_258234.main_proved
