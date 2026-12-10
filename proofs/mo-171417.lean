import OMAStatements.S_mo_171417

namespace OMA.S_mo_171417

section AbelianGroupHelpers

variable {R : RawCommRing} {L : RawLieAlg R}

private theorem lie_add_zero (hL : IsLieAlg L) (x : L.car) : L.add x L.zero = x := by
  rw [hL.add_comm, hL.zero_add]

private theorem lie_neg_add (hL : IsLieAlg L) (x : L.car) : L.add (L.neg x) x = L.zero := by
  rw [hL.add_comm, hL.add_neg]

private theorem lie_add_left_cancel (hL : IsLieAlg L) {a b c : L.car}
    (h : L.add a b = L.add a c) : b = c := by
  have h1 := congrArg (L.add (L.neg a)) h
  rw [← hL.add_assoc, ← hL.add_assoc, lie_neg_add hL, hL.zero_add, hL.zero_add] at h1
  exact h1

private theorem lie_eq_neg_of_add_eq_zero (hL : IsLieAlg L) {a b : L.car}
    (h : L.add a b = L.zero) : b = L.neg a := by
  apply lie_add_left_cancel hL (a := a)
  rw [h, hL.add_neg]

private theorem lie_neg_neg (hL : IsLieAlg L) (x : L.car) : L.neg (L.neg x) = x :=
  (lie_eq_neg_of_add_eq_zero hL (lie_neg_add hL x)).symm

private theorem lie_neg_add_distrib (hL : IsLieAlg L) (a b : L.car) :
    L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
  symm
  apply lie_eq_neg_of_add_eq_zero hL
  rw [hL.add_assoc, ← hL.add_assoc b, hL.add_comm b (L.neg a), hL.add_assoc (L.neg a),
      hL.add_neg, lie_add_zero hL, hL.add_neg]

private theorem lie_add_add_add_comm (hL : IsLieAlg L) (a b c d : L.car) :
    L.add (L.add a b) (L.add c d) = L.add (L.add a c) (L.add b d) := by
  rw [hL.add_assoc, ← hL.add_assoc b, hL.add_comm b c, hL.add_assoc c, ← hL.add_assoc]

private theorem lie_neg_sub (hL : IsLieAlg L) (a b : L.car) :
    L.neg (lieSub L a b) = lieSub L b a := by
  unfold lieSub
  rw [lie_neg_add_distrib hL, lie_neg_neg hL, hL.add_comm]

private theorem lie_smul_zero (hL : IsLieAlg L) (r : R.car) : L.smul r L.zero = L.zero := by
  apply lie_add_left_cancel hL (a := L.smul r L.zero)
  rw [← hL.smul_add, hL.zero_add, lie_add_zero hL]

private theorem lie_smul_neg (hL : IsLieAlg L) (r : R.car) (x : L.car) :
    L.smul r (L.neg x) = L.neg (L.smul r x) := by
  apply lie_eq_neg_of_add_eq_zero hL
  rw [← hL.smul_add, hL.add_neg, lie_smul_zero hL]

private theorem lie_br_zero_left (hL : IsLieAlg L) (y : L.car) : L.br L.zero y = L.zero := by
  apply lie_add_left_cancel hL (a := L.br L.zero y)
  rw [← hL.br_add_left, hL.zero_add, lie_add_zero hL]

private theorem lie_br_zero_right (hL : IsLieAlg L) (x : L.car) : L.br x L.zero = L.zero := by
  apply lie_add_left_cancel hL (a := L.br x L.zero)
  rw [← hL.br_add_right, hL.zero_add, lie_add_zero hL]

private theorem lie_br_neg_right (hL : IsLieAlg L) (x y : L.car) :
    L.br x (L.neg y) = L.neg (L.br x y) := by
  apply lie_eq_neg_of_add_eq_zero hL
  rw [← hL.br_add_right, hL.add_neg, lie_br_zero_right hL]

private theorem lie_br_anticomm (hL : IsLieAlg L) (x y : L.car) :
    L.br y x = L.neg (L.br x y) := by
  apply lie_eq_neg_of_add_eq_zero hL
  have h := hL.br_self (L.add x y)
  rw [hL.br_add_left, hL.br_add_right, hL.br_add_right, hL.br_self, hL.br_self,
      hL.zero_add, lie_add_zero hL] at h
  exact h

private theorem lie_hom_map_zero {L₁ L₂ : RawLieAlg R} {f : L₁.car → L₂.car}
    (hL₁ : IsLieAlg L₁) (hL₂ : IsLieAlg L₂) (hf : IsLieHom L₁ L₂ f) :
    f L₁.zero = L₂.zero := by
  apply lie_add_left_cancel hL₂ (a := f L₁.zero)
  rw [← hf.map_add, hL₁.zero_add, lie_add_zero hL₂]

private theorem lie_hom_map_neg {L₁ L₂ : RawLieAlg R} {f : L₁.car → L₂.car}
    (hL₁ : IsLieAlg L₁) (hL₂ : IsLieAlg L₂) (hf : IsLieHom L₁ L₂ f) (x : L₁.car) :
    f (L₁.neg x) = L₂.neg (f x) := by
  apply lie_eq_neg_of_add_eq_zero hL₂
  rw [← hf.map_add, hL₁.add_neg, lie_hom_map_zero hL₁ hL₂ hf]

private theorem dphi_zero_right {gLie hLie : RawLieAlg R} {dphi : RawLieDerAction gLie hLie}
    (hh : IsLieAlg hLie) (hd : IsLieDerAction dphi) (x : gLie.car) :
    dphi.act x hLie.zero = hLie.zero := by
  apply lie_add_left_cancel hh (a := dphi.act x hLie.zero)
  rw [← hd.act_add_right, hh.zero_add, lie_add_zero hh]

private theorem dphi_neg_right {gLie hLie : RawLieAlg R} {dphi : RawLieDerAction gLie hLie}
    (hh : IsLieAlg hLie) (hd : IsLieDerAction dphi) (x : gLie.car) (y : hLie.car) :
    dphi.act x (hLie.neg y) = hLie.neg (dphi.act x y) := by
  apply lie_eq_neg_of_add_eq_zero hh
  rw [← hd.act_add_right, hh.add_neg, dphi_zero_right hh hd]

private theorem sum3_add (hL : IsLieAlg L)
    (a₁ a₂ a₃ b₁ b₂ b₃ : L.car)
    (ha : L.add (L.add a₁ a₂) a₃ = L.zero)
    (hb : L.add (L.add b₁ b₂) b₃ = L.zero) :
    L.add (L.add (L.add a₁ b₁) (L.add a₂ b₂)) (L.add a₃ b₃) = L.zero := by
  rw [lie_add_add_add_comm hL a₁ b₁ a₂ b₂, lie_add_add_add_comm hL (L.add a₁ a₂) (L.add b₁ b₂) a₃ b₃, ha, hb, hL.zero_add]

private theorem cancel_cyc_fwd (hL : IsLieAlg L) (u v w : L.car) :
    L.add (L.add (L.add u (L.neg v)) (L.add v (L.neg w))) (L.add w (L.neg u)) = L.zero := by
  rw [hL.add_assoc u, ← hL.add_assoc (L.neg v), lie_neg_add hL, hL.zero_add,
      hL.add_assoc u, ← hL.add_assoc (L.neg w), lie_neg_add hL, hL.zero_add, hL.add_neg]

private theorem cancel_cyc_bwd (hL : IsLieAlg L) (u v w : L.car) :
    L.add (L.add (L.add u (L.neg w)) (L.add v (L.neg u))) (L.add w (L.neg v)) = L.zero := by
  rw [hL.add_comm (L.add u (L.neg w)) (L.add v (L.neg u))]
  exact cancel_cyc_fwd hL v u w

end AbelianGroupHelpers

section Part1

private theorem semidirectGrp_isGrp (G H : RawGrp) (φ : RawGrpAction G H)
    (hG : IsGrp G) (hH : IsGrp H) (hφ : IsGrpAction φ) :
    IsGrp (semidirectGrp φ) where
  mul_assoc a b c := by
    apply Prod.ext
    · dsimp [semidirectGrp]
      rw [hφ.act_mul, hφ.act_map_mul, hH.mul_assoc]
    · exact hG.mul_assoc a.2 b.2 c.2
  one_mul a := by
    apply Prod.ext
    · dsimp [semidirectGrp]
      rw [hφ.act_one, hH.one_mul]
    · exact hG.one_mul a.2
  mul_one a := by
    apply Prod.ext
    · dsimp [semidirectGrp]
      rw [hφ.act_map_one, hH.mul_one]
    · exact hG.mul_one a.2
  inv_mul a := by
    apply Prod.ext
    · dsimp [semidirectGrp]
      rw [← hφ.act_map_mul, hH.inv_mul, hφ.act_map_one]
    · exact hG.inv_mul a.2
  mul_inv a := by
    apply Prod.ext
    · dsimp [semidirectGrp]
      rw [← hφ.act_mul, hG.mul_inv, hφ.act_one, hH.mul_inv]
    · exact hG.mul_inv a.2

private theorem semidirectLie_jacobi_fst {R : RawCommRing} {gLie hLie : RawLieAlg R}
    {dphi : RawLieDerAction gLie hLie}
    (hh : IsLieAlg hLie) (hd : IsLieDerAction dphi)
    (p₁ p₂ p₃ : hLie.car × gLie.car) :
    let L := semidirectLie dphi
    hLie.add (hLie.add (L.br p₁ (L.br p₂ p₃)).1 (L.br p₂ (L.br p₃ p₁)).1)
      (L.br p₃ (L.br p₁ p₂)).1 = hLie.zero := by
  intro L
  have expand : ∀ (ya yb yc : hLie.car) (xa xb xc : gLie.car),
      (L.br (ya, xa) (L.br (yb, xb) (yc, xc))).1 =
        hLie.add
          (hLie.add
            (hLie.br ya (hLie.br yb yc))
            (hLie.add
              (hLie.add (hLie.br yb (dphi.act xa yc)) (hLie.neg (hLie.br ya (dphi.act xc yb))))
              (hLie.add (hLie.br (dphi.act xa yb) yc) (hLie.neg (hLie.br (dphi.act xb yc) ya)))))
          (hLie.add
            (hLie.add (dphi.act xa (dphi.act xb yc)) (hLie.neg (dphi.act xb (dphi.act xc ya))))
            (hLie.add (dphi.act xc (dphi.act xb ya)) (hLie.neg (dphi.act xa (dphi.act xc yb))))) := by
    intro ya yb yc xa xb xc
    dsimp [L, semidirectLie, lieSub]
    rw [hh.br_add_right, hh.br_add_right, lie_br_neg_right hh,
        hd.act_add_right, hd.act_add_right, dphi_neg_right hh hd,
        hd.act_der, hd.act_br, lie_neg_sub hh]
    unfold lieSub
    rw [lie_br_anticomm hh (dphi.act xb yc) ya]
    let t0 := hLie.br ya (hLie.br yb yc)
    let t1 := hLie.neg (hLie.br (dphi.act xb yc) ya)
    let t2 := hLie.neg (hLie.br ya (dphi.act xc yb))
    let t3 := hLie.br (dphi.act xa yb) yc
    let t4 := hLie.br yb (dphi.act xa yc)
    let t5 := dphi.act xa (dphi.act xb yc)
    let t6 := hLie.neg (dphi.act xa (dphi.act xc yb))
    let t7 := dphi.act xc (dphi.act xb ya)
    let t8 := hLie.neg (dphi.act xb (dphi.act xc ya))
    change hLie.add
        (hLie.add (hLie.add (hLie.add t0 t1) t2) (hLie.add (hLie.add (hLie.add t3 t4) t5) t6))
        (hLie.add t7 t8) =
      hLie.add
        (hLie.add t0 (hLie.add (hLie.add t4 t2) (hLie.add t3 t1)))
        (hLie.add (hLie.add t5 t8) (hLie.add t7 t6))
    have hA : hLie.add (hLie.add (hLie.add t0 t1) t2) (hLie.add (hLie.add (hLie.add t3 t4) t5) t6) =
        hLie.add (hLie.add (hLie.add t0 (hLie.add (hLie.add t4 t2) (hLie.add t3 t1))) t5) t6 := by
      have step1 : hLie.add (hLie.add t0 t1) t2 = hLie.add t0 (hLie.add t2 t1) := by
        rw [hh.add_assoc, hh.add_comm t1 t2]
      have step2 : hLie.add (hLie.add t3 t4) t5 = hLie.add (hLie.add t4 t3) t5 := by
        rw [hh.add_comm t3 t4]
      rw [step1, step2, ← hh.add_assoc, ← hh.add_assoc]
      apply congrArg (fun z => hLie.add z t6)
      apply congrArg (fun z => hLie.add z t5)
      rw [hh.add_assoc t0, lie_add_add_add_comm hh t2 t1 t4 t3,
          hh.add_comm t2 t4, hh.add_comm t1 t3]
    rw [hA, hh.add_assoc (hLie.add t0 _), hh.add_assoc (hLie.add t0 _),
        hh.add_comm t7 t8, lie_add_add_add_comm hh t5 t6 t8 t7, hh.add_comm t6 t7]
  rw [expand p₁.1 p₂.1 p₃.1 p₁.2 p₂.2 p₃.2,
      expand p₂.1 p₃.1 p₁.1 p₂.2 p₃.2 p₁.2,
      expand p₃.1 p₁.1 p₂.1 p₃.2 p₁.2 p₂.2]
  apply sum3_add hh
  · apply sum3_add hh
    · exact hh.jacobi p₁.1 p₂.1 p₃.1
    · apply sum3_add hh
      · exact cancel_cyc_bwd hh
          (hLie.br p₂.1 (dphi.act p₁.2 p₃.1))
          (hLie.br p₃.1 (dphi.act p₂.2 p₁.1))
          (hLie.br p₁.1 (dphi.act p₃.2 p₂.1))
      · exact cancel_cyc_fwd hh
          (hLie.br (dphi.act p₁.2 p₂.1) p₃.1)
          (hLie.br (dphi.act p₂.2 p₃.1) p₁.1)
          (hLie.br (dphi.act p₃.2 p₁.1) p₂.1)
  · apply sum3_add hh
    · exact cancel_cyc_fwd hh
        (dphi.act p₁.2 (dphi.act p₂.2 p₃.1))
        (dphi.act p₂.2 (dphi.act p₃.2 p₁.1))
        (dphi.act p₃.2 (dphi.act p₁.2 p₂.1))
    · exact cancel_cyc_fwd hh
        (dphi.act p₃.2 (dphi.act p₂.2 p₁.1))
        (dphi.act p₁.2 (dphi.act p₃.2 p₂.1))
        (dphi.act p₂.2 (dphi.act p₁.2 p₃.1))

private theorem semidirectLie_isLieAlg (R : RawCommRing) (gLie hLie : RawLieAlg R)
    (dphi : RawLieDerAction gLie hLie)
    (_hR : IsCommRing R) (hg : IsLieAlg gLie) (hh : IsLieAlg hLie)
    (hd : IsLieDerAction dphi) :
    IsLieAlg (semidirectLie dphi) where
  add_assoc x y z := Prod.ext (hh.add_assoc x.1 y.1 z.1) (hg.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (hh.zero_add x.1) (hg.zero_add x.2)
  add_neg x := Prod.ext (hh.add_neg x.1) (hg.add_neg x.2)
  add_comm x y := Prod.ext (hh.add_comm x.1 y.1) (hg.add_comm x.2 y.2)
  smul_add r x y := Prod.ext (hh.smul_add r x.1 y.1) (hg.smul_add r x.2 y.2)
  add_smul r s x := Prod.ext (hh.add_smul r s x.1) (hg.add_smul r s x.2)
  mul_smul r s x := Prod.ext (hh.mul_smul r s x.1) (hg.mul_smul r s x.2)
  one_smul x := Prod.ext (hh.one_smul x.1) (hg.one_smul x.2)
  br_add_left x y z := by
    apply Prod.ext
    · dsimp [semidirectLie, lieSub]
      rw [hh.br_add_left, hd.act_add_left, hd.act_add_right, lie_neg_add_distrib hh]
      rw [lie_add_add_add_comm hh (hLie.br x.1 z.1) (hLie.br y.1 z.1) (dphi.act x.2 z.1) (dphi.act y.2 z.1),
          lie_add_add_add_comm hh]
    · exact hg.br_add_left x.2 y.2 z.2
  br_add_right x y z := by
    apply Prod.ext
    · dsimp [semidirectLie, lieSub]
      rw [hh.br_add_right, hd.act_add_right, hd.act_add_left, lie_neg_add_distrib hh]
      rw [lie_add_add_add_comm hh (hLie.br x.1 y.1) (hLie.br x.1 z.1) (dphi.act x.2 y.1) (dphi.act x.2 z.1),
          lie_add_add_add_comm hh]
    · exact hg.br_add_right x.2 y.2 z.2
  br_smul_left r x y := by
    apply Prod.ext
    · dsimp [semidirectLie, lieSub]
      rw [hh.br_smul_left, hd.act_smul_left, hd.act_smul_right,
          hh.smul_add, hh.smul_add, lie_smul_neg hh]
    · exact hg.br_smul_left r x.2 y.2
  br_smul_right r x y := by
    apply Prod.ext
    · dsimp [semidirectLie, lieSub]
      rw [hh.br_smul_right, hd.act_smul_right, hd.act_smul_left,
          hh.smul_add, hh.smul_add, lie_smul_neg hh]
    · exact hg.br_smul_right r x.2 y.2
  br_self x := by
    apply Prod.ext
    · dsimp [semidirectLie, lieSub]
      rw [hh.br_self, hh.zero_add, hh.add_neg]
    · exact hg.br_self x.2
  jacobi x y z := Prod.ext (semidirectLie_jacobi_fst hh hd x y z) (hg.jacobi x.2 y.2 z.2)

private theorem proof_part1 : part1_semidirect_structures :=
  ⟨semidirectGrp_isGrp, semidirectLie_isLieAlg⟩

end Part1

section Part2

private theorem semidirectAd_isLieHom (D : RawSemidirectAdjointData) (hD : IsValidAdjointData D)
    (hg : D.H.car × D.G.car) :
    IsLieHom (semidirectLie D.dphi) (semidirectLie D.dphi) (semidirectAdMap D hg) := by
  let h := hg.1
  let g := hg.2
  have hh := hD.hLie_ok
  have hadH := hD.adH_hom h
  have hPhi := hD.Phi_hom g
  have hadG := hD.adG_hom g
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    apply Prod.ext
    · dsimp [semidirectAdMap, semidirectLie]
      rw [hPhi.map_add, hadH.map_add, hadG.map_add, hD.gamma_add, lie_add_add_add_comm hh]
    · exact hadG.map_add p.2 q.2
  · intro r p
    apply Prod.ext
    · dsimp [semidirectAdMap, semidirectLie]
      rw [hPhi.map_smul, hadH.map_smul, hadG.map_smul, hD.gamma_smul, hh.smul_add]
    · exact hadG.map_smul r p.2
  · intro p q
    apply Prod.ext
    · dsimp [semidirectAdMap, semidirectLie, lieSub]
      let Y₁ := D.Phi g p.1
      let Y₂ := D.Phi g q.1
      let X₁ := D.adG g p.2
      let X₂ := D.adG g q.2
      let A₁ := D.adH h Y₁
      let A₂ := D.adH h Y₂
      let G₁ := D.gamma h X₁
      let G₂ := D.gamma h X₂
      have lhs_eq :
          D.hLie.add
            (D.adH h (D.Phi g (D.hLie.add (D.hLie.add (D.hLie.br p.1 q.1) (D.dphi.act p.2 q.1))
              (D.hLie.neg (D.dphi.act q.2 p.1)))))
            (D.gamma h (D.adG g (D.gLie.br p.2 q.2))) =
          D.hLie.add
            (D.hLie.add (D.hLie.add (D.hLie.br A₁ A₂) (D.adH h (D.dphi.act X₁ Y₂)))
              (D.hLie.neg (D.adH h (D.dphi.act X₂ Y₁))))
            (D.gamma h (D.gLie.br X₁ X₂)) := by
        rw [hPhi.map_add, hPhi.map_add, lie_hom_map_neg hh hh hPhi,
            hPhi.map_br, hD.Phi_dphi_equiv, hD.Phi_dphi_equiv,
            hadH.map_add, hadH.map_add, lie_hom_map_neg hh hh hadH,
            hadH.map_br, hadG.map_br]
      rw [lhs_eq]
      have hmix1 : D.adH h (D.dphi.act X₁ Y₂) =
          D.hLie.add (D.hLie.br G₁ A₂) (D.dphi.act X₁ A₂) :=
        (hD.gamma_br_mixed h X₁ Y₂).symm
      have hmix2 : D.hLie.neg (D.adH h (D.dphi.act X₂ Y₁)) =
          D.hLie.add (D.hLie.br A₁ G₂) (D.hLie.neg (D.dphi.act X₂ A₁)) := by
        rw [← hD.gamma_br_mixed h X₂ Y₁, lie_neg_add_distrib hh,
            ← lie_br_anticomm hh G₂ A₁]
      have hmc : D.gamma h (D.gLie.br X₁ X₂) =
          D.hLie.add (D.hLie.br G₁ G₂)
            (D.hLie.add (D.dphi.act X₁ G₂) (D.hLie.neg (D.dphi.act X₂ G₁))) := by
        simpa [lieSub] using (hD.gamma_mc h X₁ X₂).symm
      rw [hmix1, hmix2, hmc]
      change D.hLie.add
          (D.hLie.add (D.hLie.add (D.hLie.br A₁ A₂) (D.hLie.add (D.hLie.br G₁ A₂) (D.dphi.act X₁ A₂)))
            (D.hLie.add (D.hLie.br A₁ G₂) (D.hLie.neg (D.dphi.act X₂ A₁))))
          (D.hLie.add (D.hLie.br G₁ G₂)
            (D.hLie.add (D.dphi.act X₁ G₂) (D.hLie.neg (D.dphi.act X₂ G₁)))) =
        D.hLie.add
          (D.hLie.add (D.hLie.br (D.hLie.add A₁ G₁) (D.hLie.add A₂ G₂))
            (D.dphi.act X₁ (D.hLie.add A₂ G₂)))
          (D.hLie.neg (D.dphi.act X₂ (D.hLie.add A₁ G₁)))
      rw [hh.br_add_left, hh.br_add_right, hh.br_add_right,
          hD.dphi_ok.act_add_right, hD.dphi_ok.act_add_right, lie_neg_add_distrib hh]
      let b1 := D.hLie.br A₁ A₂
      let b2 := D.hLie.br A₁ G₂
      let b3 := D.hLie.br G₁ A₂
      let b4 := D.hLie.br G₁ G₂
      let d1 := D.dphi.act X₁ A₂
      let d2 := D.dphi.act X₁ G₂
      let e1 := D.hLie.neg (D.dphi.act X₂ A₁)
      let e2 := D.hLie.neg (D.dphi.act X₂ G₁)
      change D.hLie.add
          (D.hLie.add (D.hLie.add b1 (D.hLie.add b3 d1)) (D.hLie.add b2 e1))
          (D.hLie.add b4 (D.hLie.add d2 e2)) =
        D.hLie.add
          (D.hLie.add (D.hLie.add (D.hLie.add b1 b2) (D.hLie.add b3 b4)) (D.hLie.add d1 d2))
          (D.hLie.add e1 e2)
      have hL1 : D.hLie.add (D.hLie.add b1 (D.hLie.add b3 d1)) (D.hLie.add b2 e1) =
          D.hLie.add (D.hLie.add (D.hLie.add b1 b2) b3) (D.hLie.add d1 e1) := by
        rw [← hh.add_assoc b1 b3 d1, lie_add_add_add_comm hh (D.hLie.add b1 b3) d1 b2 e1,
            hh.add_assoc b1 b3 b2, hh.add_comm b3 b2, ← hh.add_assoc b1 b2 b3]
      rw [hL1, lie_add_add_add_comm hh (D.hLie.add (D.hLie.add b1 b2) b3) (D.hLie.add d1 e1)
            b4 (D.hLie.add d2 e2),
          hh.add_assoc (D.hLie.add b1 b2) b3 b4,
          lie_add_add_add_comm hh d1 e1 d2 e2, ← hh.add_assoc]
    · exact hadG.map_br p.2 q.2

private theorem semidirectAd_one (D : RawSemidirectAdjointData) (hD : IsValidAdjointData D)
    (yx : D.hLie.car × D.gLie.car) :
    semidirectAdMap D (semidirectGrp D.φ).one yx = yx := by
  apply Prod.ext
  · dsimp [semidirectAdMap, semidirectGrp]
    rw [hD.Phi_one, hD.adH_one, hD.adG_one, hD.gamma_one, lie_add_zero hD.hLie_ok]
  · exact hD.adG_one yx.2

private theorem semidirectAd_mul (D : RawSemidirectAdjointData) (hD : IsValidAdjointData D)
    (p q : D.H.car × D.G.car) (yx : D.hLie.car × D.gLie.car) :
    semidirectAdMap D ((semidirectGrp D.φ).mul p q) yx =
      semidirectAdMap D p (semidirectAdMap D q yx) := by
  apply Prod.ext
  · dsimp [semidirectAdMap, semidirectGrp]
    rw [hD.adH_mul, hD.Phi_mul, hD.adG_mul, hD.gamma_cocycle,
        (hD.Phi_hom p.2).map_add, (hD.adH_hom p.1).map_add,
        hD.Phi_adH_equiv, hD.gamma_equiv, hD.hLie_ok.add_assoc]
  · exact hD.adG_mul p.2 q.2 yx.2

private theorem proof_part2 : part2_canonical_adjoint := by
  intro D hD
  have hSGrp := semidirectGrp_isGrp D.G D.H D.φ hD.G_ok hD.H_ok hD.φ_ok
  refine ⟨semidirectAd_isLieHom D hD, semidirectAd_one D hD, semidirectAd_mul D hD, ?_, ?_, ?_⟩
  · intro p yx
    constructor
    · exact Eq.trans (semidirectAd_mul D hD p ((semidirectGrp D.φ).inv p) yx).symm
        (Eq.trans (congrArg (fun z => semidirectAdMap D z yx) (hSGrp.mul_inv p))
          (semidirectAd_one D hD yx))
    · exact Eq.trans (semidirectAd_mul D hD ((semidirectGrp D.φ).inv p) p yx).symm
        (Eq.trans (congrArg (fun z => semidirectAdMap D z yx) (hSGrp.inv_mul p))
          (semidirectAd_one D hD yx))
  · intro A hmul hH hG p yx
    have hdecomp : (semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2) = p := by
      apply Prod.ext
      · dsimp [semidirectGrp]
        rw [hD.φ_ok.act_one, hD.H_ok.mul_one]
      · exact hD.G_ok.one_mul p.2
    have h1 : A p yx = A ((semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2)) yx :=
      congrArg (fun z => A z yx) hdecomp.symm
    have h2 : A ((semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2)) yx =
        A (p.1, D.G.one) (A (D.H.one, p.2) yx) := hmul (p.1, D.G.one) (D.H.one, p.2) yx
    have h3 : A (p.1, D.G.one) (A (D.H.one, p.2) yx) =
        semidirectAdMap D (p.1, D.G.one) (semidirectAdMap D (D.H.one, p.2) yx) := by
      rw [hG, hH]
    have h4 : semidirectAdMap D (p.1, D.G.one) (semidirectAdMap D (D.H.one, p.2) yx) =
        semidirectAdMap D ((semidirectGrp D.φ).mul (p.1, D.G.one) (D.H.one, p.2)) yx :=
      (semidirectAd_mul D hD (p.1, D.G.one) (D.H.one, p.2) yx).symm
    exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 (Eq.trans h4
      (congrArg (fun z => semidirectAdMap D z yx) hdecomp))))
  · intro hPhi hGamma h g y x
    apply Prod.ext
    · dsimp [semidirectAdMap]
      rw [hPhi, hGamma, lie_add_zero hD.hLie_ok]
    · rfl

end Part2

section Part3

private theorem intRing_ok : IsCommRing intRing where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

private theorem intAddGrp_ok : IsGrp intAddGrp where
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

private theorem int2AddGrp_ok : IsGrp int2AddGrp where
  mul_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  mul_one a := Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  inv_mul a := Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  mul_inv a := Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

private theorem heisGrpAction_ok : IsGrpAction heisGrpAction where
  act_one h := Prod.ext (by dsimp [heisGrpAction]; omega) rfl
  act_mul g₁ g₂ h := Prod.ext (by
    dsimp [heisGrpAction, intAddGrp]
    rw [Int.add_mul, Int.add_assoc, Int.add_comm (g₂ * h.2) (g₁ * h.2)]) rfl
  act_map_one g := Prod.ext (by dsimp [heisGrpAction, int2AddGrp]; omega) rfl
  act_map_mul g h₁ h₂ := Prod.ext (by
    dsimp [heisGrpAction, int2AddGrp]
    rw [Int.mul_add]
    omega) rfl
  act_map_inv g h := Prod.ext (by
    dsimp [heisGrpAction, int2AddGrp]
    rw [Int.mul_neg]
    omega) rfl

private theorem intAbLie_ok : IsLieAlg intAbLie where
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  add_comm := Int.add_comm
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  br_add_left _ _ _ := rfl
  br_add_right _ _ _ := rfl
  br_smul_left r _ _ := (Int.mul_zero r).symm
  br_smul_right r _ _ := (Int.mul_zero r).symm
  br_self _ := rfl
  jacobi _ _ _ := rfl

private theorem int2AbLie_ok : IsLieAlg int2AbLie where
  add_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_neg a := Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)
  add_comm a b := Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  smul_add r a b := Prod.ext (Int.mul_add r a.1 b.1) (Int.mul_add r a.2 b.2)
  add_smul r s a := Prod.ext (Int.add_mul r s a.1) (Int.add_mul r s a.2)
  mul_smul r s a := Prod.ext (Int.mul_assoc r s a.1) (Int.mul_assoc r s a.2)
  one_smul a := Prod.ext (Int.one_mul a.1) (Int.one_mul a.2)
  br_add_left _ _ _ := rfl
  br_add_right _ _ _ := rfl
  br_smul_left r _ _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  br_smul_right r _ _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  br_self _ := rfl
  jacobi _ _ _ := rfl

private theorem heisDerAction_ok : IsLieDerAction heisDerAction where
  act_add_left x₁ x₂ y := Prod.ext (Int.add_mul x₁ x₂ y.2) rfl
  act_smul_left r x y := Prod.ext (Int.mul_assoc r x y.2) (Int.mul_zero r).symm
  act_add_right x y₁ y₂ := Prod.ext (Int.mul_add x y₁.2 y₂.2) rfl
  act_smul_right r x y := Prod.ext (by
    dsimp [heisDerAction, int2AbLie]
    rw [← Int.mul_assoc, Int.mul_comm x r, Int.mul_assoc]) (Int.mul_zero r).symm
  act_der x _ _ := Prod.ext (Int.mul_zero x) rfl
  act_br x₁ x₂ _ := Prod.ext (by
    dsimp [heisDerAction, int2AbLie, intAbLie, lieSub]
    rw [Int.zero_mul, Int.mul_zero, Int.mul_zero]; rfl) rfl

private theorem heisPhi_hom (n : Int) :
    IsLieHom int2AbLie int2AbLie (fun y => (y.1 + n * y.2, y.2)) where
  map_add a b := Prod.ext (by dsimp [int2AbLie]; rw [Int.mul_add]; omega) rfl
  map_smul r a := Prod.ext (by
    dsimp [int2AbLie]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm n r, Int.mul_assoc]) rfl
  map_br _ _ := Prod.ext (by dsimp [int2AbLie]; omega) rfl

private theorem heisRawData_valid : IsValidAdjointData heisRawData where
  ring_ok := intRing_ok
  G_ok := intAddGrp_ok
  H_ok := int2AddGrp_ok
  φ_ok := heisGrpAction_ok
  gLie_ok := intAbLie_ok
  hLie_ok := int2AbLie_ok
  dphi_ok := heisDerAction_ok
  adG_hom _ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  adG_one _ := rfl
  adG_mul _ _ _ := rfl
  adH_hom _ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  adH_one _ := rfl
  adH_mul _ _ _ := rfl
  Phi_hom := heisPhi_hom
  Phi_one y := Prod.ext (by dsimp [heisRawData]; omega) rfl
  Phi_mul g₁ g₂ y := Prod.ext (by
    dsimp [heisRawData, intAddGrp]
    rw [Int.add_mul, Int.add_assoc, Int.add_comm (g₂ * y.2) (g₁ * y.2)]) rfl
  Phi_adH_equiv _ _ _ := rfl
  Phi_dphi_equiv n x y := Prod.ext (by dsimp [heisRawData, heisDerAction]; omega) rfl
  gamma_add h x₁ x₂ := Prod.ext (Int.mul_add (-h.2) x₁ x₂) rfl
  gamma_smul h r x := Prod.ext (by
    dsimp [heisRawData, intAbLie, int2AbLie]
    rw [← Int.mul_assoc, Int.mul_comm (-h.2) r, Int.mul_assoc]) (Int.mul_zero r).symm
  gamma_one x := Prod.ext (by dsimp [heisRawData, int2AddGrp]; omega) rfl
  gamma_cocycle h₁ h₂ x := Prod.ext (by
    dsimp [heisRawData, int2AddGrp, int2AbLie]
    rw [Int.neg_add, Int.add_mul, Int.add_comm]) rfl
  gamma_equiv _ _ _ := Prod.ext (by dsimp [heisRawData, heisGrpAction]; omega) rfl
  gamma_br_mixed _ _ _ := Prod.ext (Int.zero_add _) rfl
  gamma_mc _ x₁ x₂ := Prod.ext (by
    dsimp [heisRawData, heisDerAction, int2AbLie, intAbLie, lieSub]
    rw [Int.mul_zero, Int.mul_zero, Int.mul_zero]; rfl) rfl

private theorem heisZeroGammaRawData_valid : IsValidAdjointData heisZeroGammaRawData where
  ring_ok := intRing_ok
  G_ok := intAddGrp_ok
  H_ok := int2AddGrp_ok
  φ_ok := heisGrpAction_ok
  gLie_ok := intAbLie_ok
  hLie_ok := int2AbLie_ok
  dphi_ok := heisDerAction_ok
  adG_hom _ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  adG_one _ := rfl
  adG_mul _ _ _ := rfl
  adH_hom _ := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  adH_one _ := rfl
  adH_mul _ _ _ := rfl
  Phi_hom := heisPhi_hom
  Phi_one y := Prod.ext (by dsimp [heisZeroGammaRawData]; omega) rfl
  Phi_mul g₁ g₂ y := Prod.ext (by
    dsimp [heisZeroGammaRawData, intAddGrp]
    rw [Int.add_mul, Int.add_assoc, Int.add_comm (g₂ * y.2) (g₁ * y.2)]) rfl
  Phi_adH_equiv _ _ _ := rfl
  Phi_dphi_equiv n x y := Prod.ext (by dsimp [heisZeroGammaRawData, heisDerAction]; omega) rfl
  gamma_add _ _ _ := rfl
  gamma_smul _ r _ := Prod.ext (Int.mul_zero r).symm (Int.mul_zero r).symm
  gamma_one _ := rfl
  gamma_cocycle _ _ _ := rfl
  gamma_equiv _ _ _ := Prod.ext (by dsimp [heisZeroGammaRawData]; omega) rfl
  gamma_br_mixed _ _ _ := Prod.ext (Int.zero_add _) rfl
  gamma_mc _ x₁ x₂ := Prod.ext (by
    dsimp [heisZeroGammaRawData, heisDerAction, int2AbLie, intAbLie, lieSub]
    rw [Int.mul_zero, Int.mul_zero]; rfl) rfl

private theorem proof_part3 : part3_heisenberg_witnesses := by
  refine ⟨heisRawData_valid, heisZeroGammaRawData_valid, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro a b n y₁ y₂ x
    apply Prod.ext
    · apply Prod.ext
      · dsimp [semidirectAdMap, heisRawData, int2AbLie]
        rw [Int.neg_mul, ← Int.sub_eq_add_neg]
      · dsimp [semidirectAdMap, heisRawData, int2AbLie]
        exact Int.add_zero y₂
    · rfl
  · rfl
  · intro h
    cases h
  · intro h
    cases h

end Part3

end OMA.S_mo_171417

theorem OMA.solution : type_of% @OMA.S_mo_171417.main :=
  ⟨OMA.S_mo_171417.proof_part1, OMA.S_mo_171417.proof_part2, OMA.S_mo_171417.proof_part3⟩
