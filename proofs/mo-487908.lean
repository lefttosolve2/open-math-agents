import OMAStatements.S_mo_487908

namespace OMA.P_mo_487908

open OMA.S_mo_487908

private def idOp {K : StarCommRing} {H : InnerSpace K} : LinOp K H where
  toFun := fun x => x
  adj := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  adj_add := fun _ _ => rfl
  adj_smul := fun _ _ => rfl
  adj_spec := fun _ _ => rfl

private def scalarOp {K : StarCommRing} {H : InnerSpace K} (c : K.Carrier) : LinOp K H where
  toFun := fun x => H.smul c x
  adj := fun x => H.smul (K.star c) x
  map_add := fun x y => H.smul_add c x y
  map_smul := fun d x => by
    rw [← H.mul_smul, K.mul_comm, H.mul_smul]
  adj_add := fun x y => H.smul_add (K.star c) x y
  adj_smul := fun d x => by
    rw [← H.mul_smul, K.mul_comm, H.mul_smul]
  adj_spec := fun x y => by
    rw [H.ip_symm (H.smul c x) y, H.ip_smul_right, K.star_mul, ← H.ip_symm, H.ip_smul_right]

/-!
## Section 1: General Structural Theory (Bratteli-Robinson Section 4.3.1)
-/

private theorem ring_neg_add {K : StarCommRing} (a : K.Carrier) :
    K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

private theorem ring_zero_mul {K : StarCommRing} (a : K.Carrier) :
    K.mul K.zero a = K.zero := by
  have h1 : K.mul K.zero a = K.add (K.mul K.zero a) (K.mul K.zero a) := by
    rw [← K.right_distrib, K.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (K.mul K.zero a))) h1
  rw [K.add_neg, K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2.symm

private theorem ring_mul_zero {K : StarCommRing} (a : K.Carrier) :
    K.mul a K.zero = K.zero := by
  rw [K.mul_comm, ring_zero_mul]

private theorem ring_star_zero {K : StarCommRing} :
    K.star K.zero = K.zero := by
  have h1 : K.star K.zero = K.add (K.star K.zero) (K.star K.zero) := by
    rw [← K.star_add, K.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (K.star K.zero))) h1
  rw [K.add_neg, K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2.symm

private theorem space_neg_add {K : StarCommRing} {H : InnerSpace K} (x : H.Carrier) :
    H.add (H.neg x) x = H.zero := by
  rw [H.add_comm, H.add_neg]

private theorem space_zero_smul {K : StarCommRing} {H : InnerSpace K} (x : H.Carrier) :
    H.smul K.zero x = H.zero := by
  have h1 : H.smul K.zero x = H.add (H.smul K.zero x) (H.smul K.zero x) := by
    rw [← H.add_smul, K.zero_add]
  have h2 := congrArg (fun z => H.add z (H.neg (H.smul K.zero x))) h1
  rw [H.add_neg, H.add_assoc, H.add_neg, H.add_zero] at h2
  exact h2.symm

private theorem space_ip_zero_right {K : StarCommRing} {H : InnerSpace K} (x : H.Carrier) :
    H.ip x H.zero = K.zero := by
  have h1 : H.ip x H.zero = K.add (H.ip x H.zero) (H.ip x H.zero) := by
    rw [← H.ip_add_right, H.zero_add]
  have h2 := congrArg (fun z => K.add z (K.neg (H.ip x H.zero))) h1
  rw [K.add_neg, K.add_assoc, K.add_neg, K.add_zero] at h2
  exact h2.symm

private theorem space_ip_neg_right {K : StarCommRing} {H : InnerSpace K} (x y : H.Carrier) :
    H.ip x (H.neg y) = K.neg (H.ip x y) := by
  have h1 : K.add (H.ip x y) (H.ip x (H.neg y)) = K.zero := by
    rw [← H.ip_add_right, H.add_neg, space_ip_zero_right]
  have h2 := congrArg (fun z => K.add (K.neg (H.ip x y)) z) h1
  rw [← K.add_assoc, ring_neg_add, K.zero_add, K.add_zero] at h2
  exact h2

private theorem space_ip_ext {K : StarCommRing} {H : InnerSpace K} {x y : H.Carrier}
    (h : ∀ z : H.Carrier, H.ip z x = H.ip z y) : x = y := by
  have h0 : H.ip (H.add x (H.neg y)) (H.add x (H.neg y)) = K.zero := by
    rw [H.ip_add_right, space_ip_neg_right, h (H.add x (H.neg y)), K.add_neg]
  have hdiff : H.add x (H.neg y) = H.zero := H.ip_pos_def _ h0
  have hadd := congrArg (fun z => H.add z y) hdiff
  rw [H.add_assoc, space_neg_add, H.add_zero, H.zero_add] at hadd
  exact hadd

private theorem opEq_symm {K : StarCommRing} {H : InnerSpace K} {T S : LinOp K H}
    (h : OpEq T S) : OpEq S T := fun x => (h x).symm

private theorem opEq_trans {K : StarCommRing} {H : InnerSpace K} {T S R : LinOp K H}
    (h1 : OpEq T S) (h2 : OpEq S R) : OpEq T R := fun x => (h1 x).trans (h2 x)

private theorem op_adj_eq_of_opEq {K : StarCommRing} {H : InnerSpace K} {T S : LinOp K H}
    (h : OpEq T S) : ∀ y : H.Carrier, T.adj y = S.adj y := by
  intro y
  apply space_ip_ext
  intro x
  rw [← T.adj_spec, ← S.adj_spec, h x]

private theorem omega_separating {K : StarCommRing} {A : StarAlg K} {G : Type} {grp : GroupData G}
    {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (T1 T2 : LinOp K S.H) (h1 : InCommutant S T1) (h2 : InCommutant S T2)
    (hEq : T1.toFun S.omega = T2.toFun S.omega) : OpEq T1 T2 := by
  have hadj : ∀ x : S.H.Carrier, T1.adj x = T2.adj x := by
    intro x
    apply S.omega_cyclic
    intro a
    rw [← T1.adj_spec, ← T2.adj_spec]
    have h1a : T1.toFun ((S.pi a).toFun S.omega) = (S.pi a).toFun (T1.toFun S.omega) := h1 a S.omega
    have h2a : T2.toFun ((S.pi a).toFun S.omega) = (S.pi a).toFun (T2.toFun S.omega) := h2 a S.omega
    rw [h1a, h2a, hEq]
  intro x
  apply space_ip_ext
  intro z
  rw [S.H.ip_symm z (T1.toFun x), T1.adj_spec, hadj z, ← T2.adj_spec, ← S.H.ip_symm]

private theorem inComm_apply {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    {T : LinOp K S.H} (hT : InCommutant S T) (a : A.Carrier) (x : S.H.Carrier) :
    T.toFun ((S.pi a).toFun x) = (S.pi a).toFun (T.toFun x) :=
  hT a x

private theorem inFixedComm_U_apply {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    {T : LinOp K S.H} (hT : InFixedCommutant S T) (g : G) (x : S.H.Carrier) :
    T.toFun ((S.U g).toFun x) = (S.U g).toFun (T.toFun x) :=
  hT.2 g x

private theorem ip_U_right {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (g : G) (w x : S.H.Carrier) :
    S.H.ip w ((S.U g).toFun x) = S.H.ip ((S.U (grp.inv g)).toFun w) x := by
  rw [S.H.ip_symm w, (S.U g).adj_spec, S.U_unitary g w, ← S.H.ip_symm]

private theorem ip_E_right {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (x y : S.H.Carrier) :
    S.H.ip x (S.E.toFun y) = S.H.ip (S.E.toFun x) y := by
  rw [← S.E_selfAdj y, ← S.E.adj_spec x y]

private theorem ip_pi_right {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (a : A.Carrier) (x y : S.H.Carrier) :
    S.H.ip x ((S.pi a).toFun y) = S.H.ip ((S.pi (A.star a)).toFun x) y := by
  rw [S.H.ip_symm x, (S.pi a).adj_spec y x, ← S.H.ip_symm, ← S.pi_star a x]

private theorem inFixedCommutant_adj_U {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    {T : LinOp K S.H} (hT : InFixedCommutant S T) (g : G) (x : S.H.Carrier) :
    T.adj ((S.U g).toFun x) = (S.U g).toFun (T.adj x) := by
  apply space_ip_ext
  intro z
  have h1 : S.H.ip z (T.adj ((S.U g).toFun x)) = S.H.ip ((S.U (grp.inv g)).toFun (T.toFun z)) x := by
    rw [← T.adj_spec, ip_U_right]
  have h2 : S.H.ip z ((S.U g).toFun (T.adj x)) = S.H.ip (T.toFun ((S.U (grp.inv g)).toFun z)) x := by
    rw [ip_U_right, ← T.adj_spec]
  rw [h1, h2, inFixedComm_U_apply S hT (grp.inv g) z]

private theorem fixedCommutant_comm_E {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (T : LinOp K S.H) (hT : InFixedCommutant S T) : OpEq (compOp T S.E) (compOp S.E T) := by
  have hETE : ∀ y : S.H.Carrier, S.E.toFun (T.toFun (S.E.toFun y)) = T.toFun (S.E.toFun y) := by
    intro y
    rw [S.E_fixed_iff]
    intro g
    have hEy : (S.U g).toFun (S.E.toFun y) = S.E.toFun y :=
      (S.E_fixed_iff (S.E.toFun y)).mp (S.E_idem y) g
    have hcomm := (hT.2 g (S.E.toFun y)).symm
    change (S.U g).toFun (T.toFun (S.E.toFun y)) = T.toFun ((S.U g).toFun (S.E.toFun y)) at hcomm
    rw [hcomm, hEy]
  have hETadjE : ∀ x : S.H.Carrier, S.E.toFun (T.adj (S.E.toFun x)) = T.adj (S.E.toFun x) := by
    intro x
    rw [S.E_fixed_iff]
    intro g
    have hEx : (S.U g).toFun (S.E.toFun x) = S.E.toFun x :=
      (S.E_fixed_iff (S.E.toFun x)).mp (S.E_idem x) g
    rw [← inFixedCommutant_adj_U S hT g (S.E.toFun x), hEx]
  intro y
  apply space_ip_ext
  intro x
  change S.H.ip x (T.toFun (S.E.toFun y)) = S.H.ip x (S.E.toFun (T.toFun y))
  calc S.H.ip x (T.toFun (S.E.toFun y))
      = S.H.ip x (S.E.toFun (T.toFun (S.E.toFun y))) := by rw [hETE y]
    _ = S.H.ip (S.E.toFun x) (T.toFun (S.E.toFun y)) := by
        rw [← S.E_selfAdj (T.toFun (S.E.toFun y)), ← S.E.adj_spec]
    _ = S.H.ip (T.adj (S.E.toFun x)) (S.E.toFun y) := by
        rw [S.H.ip_symm (S.E.toFun x), T.adj_spec, ← S.H.ip_symm]
    _ = S.H.ip (S.E.toFun (T.adj (S.E.toFun x))) (S.E.toFun y) := by rw [hETadjE x]
    _ = S.H.ip (T.adj (S.E.toFun x)) (S.E.toFun (S.E.toFun y)) := by
        rw [S.E.adj_spec, S.E_selfAdj]
    _ = S.H.ip (T.adj (S.E.toFun x)) (S.E.toFun y) := by rw [S.E_idem]
    _ = S.H.ip (S.E.toFun (T.adj (S.E.toFun x))) y := by
        rw [← S.E_selfAdj y, ← S.E.adj_spec]
    _ = S.H.ip (T.adj (S.E.toFun x)) y := by rw [hETadjE x]
    _ = S.H.ip (S.E.toFun x) (T.toFun y) := by
        rw [S.H.ip_symm (T.adj (S.E.toFun x)), ← T.adj_spec, ← S.H.ip_symm]
    _ = S.H.ip x (S.E.toFun (T.toFun y)) := by
        rw [S.E.adj_spec, S.E_selfAdj]

private theorem isGErgodic_implies_isGCentral {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (herg : IsGErgodic S) : IsGCentral S := by
  intro T hT R _
  have hfix : ∀ g : G, (S.U g).toFun (T.toFun S.omega) = T.toFun S.omega := by
    intro g
    have hcomm := (hT.2 g S.omega).symm
    change (S.U g).toFun (T.toFun S.omega) = T.toFun ((S.U g).toFun S.omega) at hcomm
    rw [hcomm, S.U_omega g]
  obtain ⟨c, hc⟩ := herg (T.toFun S.omega) hfix
  have hsc_comm : InCommutant S (scalarOp c) := by
    intro a x
    change S.H.smul c ((S.pi a).toFun x) = (S.pi a).toFun (S.H.smul c x)
    exact ((S.pi a).map_smul c x).symm
  have hTeq : OpEq T (scalarOp c) := omega_separating S T (scalarOp c) hT.1 hsc_comm hc
  intro x
  change T.toFun (R.toFun x) = R.toFun (T.toFun x)
  rw [hTeq (R.toFun x), hTeq x]
  change S.H.smul c (R.toFun x) = R.toFun (S.H.smul c x)
  exact (R.map_smul c x).symm

private theorem isGCentral_implies_fixedCommutantAbelian {K : StarCommRing} {A : StarAlg K}
    {G : Type} {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (hcen : IsGCentral S) : FixedCommutantAbelian S := by
  intro T1 T2 h1 h2
  exact hcen T1 h1 T2 h2.1

private theorem fixedComm_E_apply {K : StarCommRing} {A : StarAlg K} {G : Type}
    {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    {T : LinOp K S.H} (hT : InFixedCommutant S T) (x : S.H.Carrier) :
    T.toFun (S.E.toFun x) = S.E.toFun (T.toFun x) :=
  fixedCommutant_comm_E S T hT x

private theorem isGAbelian_implies_fixedCommutantAbelian {K : StarCommRing} {A : StarAlg K}
    {G : Type} {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (hcyc : HasFixedCyclic S) (hab : IsGAbelian S) : FixedCommutantAbelian S := by
  intro T1 T2 h1 h2
  have hEom : S.E.toFun S.omega = S.omega := (S.E_fixed_iff S.omega).mpr S.U_omega
  have hET1 : S.E.toFun (T1.toFun S.omega) = T1.toFun S.omega := by
    rw [← fixedComm_E_apply S h1 S.omega, hEom]
  have hET2 : S.E.toFun (T2.toFun S.omega) = T2.toFun S.omega := by
    rw [← fixedComm_E_apply S h2 S.omega, hEom]
  obtain ⟨a, ha⟩ := hcyc (T1.toFun S.omega) hET1
  obtain ⟨b, hb⟩ := hcyc (T2.toFun S.omega) hET2
  have h12_comm : InCommutant S (compOp T1 T2) := by
    intro c x
    change T1.toFun (T2.toFun ((S.pi c).toFun x)) = (S.pi c).toFun (T1.toFun (T2.toFun x))
    rw [inComm_apply S h2.1 c x, inComm_apply S h1.1 c (T2.toFun x)]
  have h21_comm : InCommutant S (compOp T2 T1) := by
    intro c x
    change T2.toFun (T1.toFun ((S.pi c).toFun x)) = (S.pi c).toFun (T2.toFun (T1.toFun x))
    rw [inComm_apply S h1.1 c x, inComm_apply S h2.1 c (T1.toFun x)]
  apply omega_separating S (compOp T1 T2) (compOp T2 T1) h12_comm h21_comm
  change T1.toFun (T2.toFun S.omega) = T2.toFun (T1.toFun S.omega)
  calc T1.toFun (T2.toFun S.omega)
      = T1.toFun (S.E.toFun ((S.pi b).toFun S.omega)) := by rw [hb]
    _ = S.E.toFun (T1.toFun ((S.pi b).toFun S.omega)) := fixedComm_E_apply S h1 _
    _ = S.E.toFun ((S.pi b).toFun (T1.toFun S.omega)) := by rw [inComm_apply S h1.1 b S.omega]
    _ = S.E.toFun ((S.pi b).toFun (S.E.toFun ((S.pi a).toFun S.omega))) := by rw [ha]
    _ = S.E.toFun ((S.pi b).toFun (S.E.toFun ((S.pi a).toFun (S.E.toFun S.omega)))) := by rw [hEom]
    _ = S.E.toFun ((S.pi a).toFun (S.E.toFun ((S.pi b).toFun (S.E.toFun S.omega)))) := hab b a S.omega
    _ = S.E.toFun ((S.pi a).toFun (S.E.toFun ((S.pi b).toFun S.omega))) := by rw [hEom]
    _ = S.E.toFun ((S.pi a).toFun (T2.toFun S.omega)) := by rw [hb]
    _ = S.E.toFun (T2.toFun ((S.pi a).toFun S.omega)) := by rw [← inComm_apply S h2.1 a S.omega]
    _ = T2.toFun (S.E.toFun ((S.pi a).toFun S.omega)) := (fixedComm_E_apply S h2 _).symm
    _ = T2.toFun (T1.toFun S.omega) := by rw [ha]

private theorem fixedCommutantAbelian_implies_isGAbelian {K : StarCommRing} {A : StarAlg K}
    {G : Type} {grp : GroupData G} {tau : GroupAction A G grp} (S : CovariantGNS K A G grp tau)
    (hdual : HasFixedCommutantCyclic S) (hfc : FixedCommutantAbelian S) : IsGAbelian S := by
  have hon_cyc : ∀ a b c : A.Carrier,
      S.E.toFun ((S.pi a).toFun (S.E.toFun ((S.pi b).toFun (S.E.toFun ((S.pi c).toFun S.omega))))) =
      S.E.toFun ((S.pi b).toFun (S.E.toFun ((S.pi a).toFun (S.E.toFun ((S.pi c).toFun S.omega))))) := by
    intro a b c
    obtain ⟨Ta, hTa, hTa_om⟩ := hdual a
    obtain ⟨Tb, hTb, hTb_om⟩ := hdual b
    obtain ⟨Tc, hTc, hTc_om⟩ := hdual c
    have hstep : ∀ (u v : A.Carrier) (Tu Tv : LinOp K S.H),
        InFixedCommutant S Tu → InFixedCommutant S Tv →
        Tu.toFun S.omega = S.E.toFun ((S.pi u).toFun S.omega) →
        Tv.toFun S.omega = S.E.toFun ((S.pi v).toFun S.omega) →
        S.E.toFun ((S.pi u).toFun (S.E.toFun ((S.pi v).toFun (Tc.toFun S.omega)))) =
        Tc.toFun (Tv.toFun (Tu.toFun S.omega)) := by
      intro u v Tu Tv _ hTv hTu_om hTv_om
      calc S.E.toFun ((S.pi u).toFun (S.E.toFun ((S.pi v).toFun (Tc.toFun S.omega))))
          = S.E.toFun ((S.pi u).toFun (S.E.toFun (Tc.toFun ((S.pi v).toFun S.omega)))) := by
              rw [← inComm_apply S hTc.1 v S.omega]
        _ = S.E.toFun ((S.pi u).toFun (Tc.toFun (S.E.toFun ((S.pi v).toFun S.omega)))) := by
              rw [← fixedComm_E_apply S hTc _]
        _ = S.E.toFun (Tc.toFun ((S.pi u).toFun (S.E.toFun ((S.pi v).toFun S.omega)))) := by
              rw [← inComm_apply S hTc.1 u _]
        _ = Tc.toFun (S.E.toFun ((S.pi u).toFun (S.E.toFun ((S.pi v).toFun S.omega)))) :=
              (fixedComm_E_apply S hTc _).symm
        _ = Tc.toFun (S.E.toFun ((S.pi u).toFun (Tv.toFun S.omega))) := by rw [← hTv_om]
        _ = Tc.toFun (S.E.toFun (Tv.toFun ((S.pi u).toFun S.omega))) := by rw [← inComm_apply S hTv.1 u S.omega]
        _ = Tc.toFun (Tv.toFun (S.E.toFun ((S.pi u).toFun S.omega))) := by
              rw [← fixedComm_E_apply S hTv _]
        _ = Tc.toFun (Tv.toFun (Tu.toFun S.omega)) := by rw [← hTu_om]
    rw [← hTc_om]
    rw [hstep a b Ta Tb hTa hTb hTa_om hTb_om, hstep b a Tb Ta hTb hTa hTb_om hTa_om]
    have hcomm := hfc Tb Ta hTb hTa S.omega
    change Tb.toFun (Ta.toFun S.omega) = Ta.toFun (Tb.toFun S.omega) at hcomm
    rw [hcomm]
  intro a b x
  apply S.omega_cyclic
  intro c
  change S.H.ip ((S.pi c).toFun S.omega) (S.E.toFun ((S.pi a).toFun (S.E.toFun ((S.pi b).toFun (S.E.toFun x))))) =
         S.H.ip ((S.pi c).toFun S.omega) (S.E.toFun ((S.pi b).toFun (S.E.toFun ((S.pi a).toFun (S.E.toFun x)))))
  have hadj_chain : ∀ u v : A.Carrier,
      S.H.ip ((S.pi c).toFun S.omega) (S.E.toFun ((S.pi u).toFun (S.E.toFun ((S.pi v).toFun (S.E.toFun x))))) =
      S.H.ip (S.E.toFun ((S.pi (A.star v)).toFun (S.E.toFun ((S.pi (A.star u)).toFun (S.E.toFun ((S.pi c).toFun S.omega)))))) x := by
    intro u v
    rw [ip_E_right, ip_pi_right, ip_E_right, ip_pi_right, ip_E_right]
  rw [hadj_chain a b, hadj_chain b a, hon_cyc (A.star b) (A.star a) c]

/-!
## Section 2: Constructive Dyadic Ring Z[1/2] (Zero Classical.choice)
-/

private def pow2Int (n : Nat) : Int := (2 ^ n : Nat)

private theorem pow2Int_pos (n : Nat) : 0 < pow2Int n := by
  unfold pow2Int
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide : 0 < 2)
  omega

private theorem pow2Int_ne_zero (n : Nat) : pow2Int n ≠ 0 := by
  have := pow2Int_pos n; omega

private theorem pow2Int_add (m n : Nat) : pow2Int (m + n) = pow2Int m * pow2Int n := by
  unfold pow2Int
  rw [Nat.pow_add]
  exact Int.natCast_mul (2 ^ m) (2 ^ n)

private def dyRel (p q : Int × Nat) : Prop :=
  p.1 * pow2Int q.2 = q.1 * pow2Int p.2

private theorem dyRel_refl (p : Int × Nat) : dyRel p p := rfl

private theorem dyRel_symm {p q : Int × Nat} (h : dyRel p q) : dyRel q p := h.symm

private theorem dyRel_trans {p q r : Int × Nat} (h1 : dyRel p q) (h2 : dyRel q r) : dyRel p r := by
  unfold dyRel at *
  have hmul : p.1 * pow2Int r.2 * pow2Int q.2 = r.1 * pow2Int p.2 * pow2Int q.2 := by
    calc p.1 * pow2Int r.2 * pow2Int q.2
        = (p.1 * pow2Int q.2) * pow2Int r.2 := by rw [Int.mul_assoc, Int.mul_comm (pow2Int r.2), ← Int.mul_assoc]
      _ = (q.1 * pow2Int p.2) * pow2Int r.2 := by rw [h1]
      _ = (q.1 * pow2Int r.2) * pow2Int p.2 := by rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2), ← Int.mul_assoc]
      _ = (r.1 * pow2Int q.2) * pow2Int p.2 := by rw [h2]
      _ = r.1 * pow2Int p.2 * pow2Int q.2 := by rw [Int.mul_assoc, Int.mul_comm (pow2Int q.2), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero q.2) hmul

private def dySetoid : Setoid (Int × Nat) where
  r := dyRel
  iseqv := ⟨dyRel_refl, dyRel_symm, dyRel_trans⟩

private def Dyadic : Type := Quotient dySetoid

private def dyMk (a : Int) (n : Nat) : Dyadic := Quotient.mk dySetoid (a, n)

private def dyZero : Dyadic := dyMk 0 0
private def dyOne : Dyadic := dyMk 1 0
private def dyHalf : Dyadic := dyMk 1 1

private def dyAdd : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun p q => dyMk (p.1 * pow2Int q.2 + q.1 * pow2Int p.2) (p.2 + q.2)) (by
    intro p1 q1 p2 q2 hp hq
    apply Quotient.sound
    change (p1.1 * pow2Int q1.2 + q1.1 * pow2Int p1.2) * pow2Int (p2.2 + q2.2) =
           (p2.1 * pow2Int q2.2 + q2.1 * pow2Int p2.2) * pow2Int (p1.2 + q1.2)
    rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul]
    have h1 : p1.1 * pow2Int q1.2 * (pow2Int p2.2 * pow2Int q2.2) =
              p2.1 * pow2Int q2.2 * (pow2Int p1.2 * pow2Int q1.2) := by
      have hp' : p1.1 * pow2Int p2.2 = p2.1 * pow2Int p1.2 := hp
      calc p1.1 * pow2Int q1.2 * (pow2Int p2.2 * pow2Int q2.2)
          = (p1.1 * pow2Int p2.2) * (pow2Int q1.2 * pow2Int q2.2) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (pow2Int q1.2), Int.mul_comm (pow2Int q1.2) (pow2Int p2.2),
                  Int.mul_assoc (pow2Int p2.2), ← Int.mul_assoc]
        _ = (p2.1 * pow2Int p1.2) * (pow2Int q1.2 * pow2Int q2.2) := by rw [hp']
        _ = p2.1 * pow2Int q2.2 * (pow2Int p1.2 * pow2Int q1.2) := by
              rw [Int.mul_assoc, Int.mul_comm (pow2Int q1.2) (pow2Int q2.2),
                  ← Int.mul_assoc (pow2Int p1.2), Int.mul_comm (pow2Int p1.2) (pow2Int q2.2),
                  Int.mul_assoc (pow2Int q2.2), ← Int.mul_assoc]
    have h2 : q1.1 * pow2Int p1.2 * (pow2Int p2.2 * pow2Int q2.2) =
              q2.1 * pow2Int p2.2 * (pow2Int p1.2 * pow2Int q1.2) := by
      have hq' : q1.1 * pow2Int q2.2 = q2.1 * pow2Int q1.2 := hq
      calc q1.1 * pow2Int p1.2 * (pow2Int p2.2 * pow2Int q2.2)
          = (q1.1 * pow2Int q2.2) * (pow2Int p1.2 * pow2Int p2.2) := by
              rw [Int.mul_comm (pow2Int p2.2) (pow2Int q2.2), Int.mul_assoc,
                  ← Int.mul_assoc (pow2Int p1.2), Int.mul_comm (pow2Int p1.2) (pow2Int q2.2),
                  Int.mul_assoc (pow2Int q2.2), ← Int.mul_assoc]
        _ = (q2.1 * pow2Int q1.2) * (pow2Int p1.2 * pow2Int p2.2) := by rw [hq']
        _ = q2.1 * pow2Int p2.2 * (pow2Int p1.2 * pow2Int q1.2) := by
              rw [Int.mul_comm (pow2Int p1.2) (pow2Int p2.2), Int.mul_assoc,
                  ← Int.mul_assoc (pow2Int q1.2), Int.mul_comm (pow2Int q1.2) (pow2Int p2.2),
                  Int.mul_assoc (pow2Int p2.2), Int.mul_comm (pow2Int q1.2) (pow2Int p1.2), ← Int.mul_assoc]
    rw [h1, h2])

private def dyNeg : Dyadic → Dyadic :=
  Quotient.lift (fun p => dyMk (-p.1) p.2) (by
    intro p1 p2 hp
    apply Quotient.sound
    change (-p1.1) * pow2Int p2.2 = (-p2.1) * pow2Int p1.2
    rw [Int.neg_mul, Int.neg_mul, hp])

private def dyMul : Dyadic → Dyadic → Dyadic :=
  Quotient.lift₂ (fun p q => dyMk (p.1 * q.1) (p.2 + q.2)) (by
    intro p1 q1 p2 q2 hp hq
    apply Quotient.sound
    change (p1.1 * q1.1) * pow2Int (p2.2 + q2.2) = (p2.1 * q2.1) * pow2Int (p1.2 + q1.2)
    rw [pow2Int_add, pow2Int_add]
    have hp' : p1.1 * pow2Int p2.2 = p2.1 * pow2Int p1.2 := hp
    have hq' : q1.1 * pow2Int q2.2 = q2.1 * pow2Int q1.2 := hq
    calc (p1.1 * q1.1) * (pow2Int p2.2 * pow2Int q2.2)
        = (p1.1 * pow2Int p2.2) * (q1.1 * pow2Int q2.2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc q1.1, Int.mul_comm q1.1 (pow2Int p2.2),
                Int.mul_assoc (pow2Int p2.2), ← Int.mul_assoc]
      _ = (p2.1 * pow2Int p1.2) * (q2.1 * pow2Int q1.2) := by rw [hp', hq']
      _ = (p2.1 * q2.1) * (pow2Int p1.2 * pow2Int q1.2) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (pow2Int p1.2), Int.mul_comm (pow2Int p1.2) q2.1,
                Int.mul_assoc q2.1, ← Int.mul_assoc])

private theorem dy_add_assoc (a b c : Dyadic) : dyAdd (dyAdd a b) c = dyAdd a (dyAdd b c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
  apply Quotient.sound
  change ((p.1 * pow2Int q.2 + q.1 * pow2Int p.2) * pow2Int r.2 + r.1 * pow2Int (p.2 + q.2)) * pow2Int (p.2 + (q.2 + r.2)) =
         (p.1 * pow2Int (q.2 + r.2) + (q.1 * pow2Int r.2 + r.1 * pow2Int q.2) * pow2Int p.2) * pow2Int ((p.2 + q.2) + r.2)
  rw [Nat.add_assoc]
  congr 1
  rw [pow2Int_add, pow2Int_add, Int.add_mul, Int.add_mul, Int.add_assoc]
  congr 1
  · exact Int.mul_assoc p.1 (pow2Int q.2) (pow2Int r.2)
  · congr 1
    · rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2) (pow2Int r.2), ← Int.mul_assoc]
    · rw [Int.mul_assoc, Int.mul_comm (pow2Int p.2) (pow2Int q.2), ← Int.mul_assoc]

private theorem dy_zero_add (a : Dyadic) : dyAdd dyZero a = a := by
  refine Quotient.inductionOn a (fun p => ?_)
  apply Quotient.sound
  change (0 * pow2Int p.2 + p.1 * pow2Int 0) * pow2Int p.2 = p.1 * pow2Int (0 + p.2)
  rw [Int.zero_mul, Int.zero_add, Nat.zero_add]
  have h0 : pow2Int 0 = 1 := rfl
  rw [h0, Int.mul_one]

private theorem dy_add_comm (a b : Dyadic) : dyAdd a b = dyAdd b a := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  apply Quotient.sound
  change (p.1 * pow2Int q.2 + q.1 * pow2Int p.2) * pow2Int (q.2 + p.2) =
         (q.1 * pow2Int p.2 + p.1 * pow2Int q.2) * pow2Int (p.2 + q.2)
  rw [Int.add_comm, Nat.add_comm]

private theorem dy_add_zero (a : Dyadic) : dyAdd a dyZero = a := by
  rw [dy_add_comm, dy_zero_add]

private theorem dy_add_neg (a : Dyadic) : dyAdd a (dyNeg a) = dyZero := by
  refine Quotient.inductionOn a (fun p => ?_)
  apply Quotient.sound
  change (p.1 * pow2Int p.2 + (-p.1) * pow2Int p.2) * pow2Int 0 = 0 * pow2Int (p.2 + p.2)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

private theorem dy_mul_assoc (a b c : Dyadic) : dyMul (dyMul a b) c = dyMul a (dyMul b c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
  apply Quotient.sound
  change (p.1 * q.1 * r.1) * pow2Int (p.2 + (q.2 + r.2)) =
         (p.1 * (q.1 * r.1)) * pow2Int ((p.2 + q.2) + r.2)
  rw [Int.mul_assoc p.1 q.1 r.1, Nat.add_assoc]

private theorem dy_one_mul (a : Dyadic) : dyMul dyOne a = a := by
  refine Quotient.inductionOn a (fun p => ?_)
  apply Quotient.sound
  change (1 * p.1) * pow2Int p.2 = p.1 * pow2Int (0 + p.2)
  rw [Int.one_mul, Nat.zero_add]

private theorem dy_mul_comm (a b : Dyadic) : dyMul a b = dyMul b a := by
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  apply Quotient.sound
  change (p.1 * q.1) * pow2Int (q.2 + p.2) = (q.1 * p.1) * pow2Int (p.2 + q.2)
  rw [Int.mul_comm p.1 q.1, Nat.add_comm]

private theorem dy_mul_one (a : Dyadic) : dyMul a dyOne = a := by
  rw [dy_mul_comm, dy_one_mul]

private theorem dy_left_distrib (a b c : Dyadic) :
    dyMul a (dyAdd b c) = dyAdd (dyMul a b) (dyMul a c) := by
  refine Quotient.inductionOn₃ a b c (fun p q r => ?_)
  apply Quotient.sound
  change (p.1 * (q.1 * pow2Int r.2 + r.1 * pow2Int q.2)) * pow2Int ((p.2 + q.2) + (p.2 + r.2)) =
         ((p.1 * q.1) * pow2Int (p.2 + r.2) + (p.1 * r.1) * pow2Int (p.2 + q.2)) * pow2Int (p.2 + (q.2 + r.2))
  have hexp : pow2Int ((p.2 + q.2) + (p.2 + r.2)) = pow2Int p.2 * pow2Int (p.2 + (q.2 + r.2)) := by
    rw [← pow2Int_add]
    congr 1; omega
  rw [hexp, ← Int.mul_assoc]
  congr 1
  rw [Int.mul_add, Int.add_mul, pow2Int_add, pow2Int_add]
  congr 1
  · calc p.1 * (q.1 * pow2Int r.2) * pow2Int p.2
        = (p.1 * q.1) * (pow2Int r.2 * pow2Int p.2) := by rw [← Int.mul_assoc, Int.mul_assoc (p.1 * q.1)]
      _ = (p.1 * q.1) * (pow2Int p.2 * pow2Int r.2) := by rw [Int.mul_comm (pow2Int r.2)]
  · calc p.1 * (r.1 * pow2Int q.2) * pow2Int p.2
        = (p.1 * r.1) * (pow2Int q.2 * pow2Int p.2) := by rw [← Int.mul_assoc, Int.mul_assoc (p.1 * r.1)]
      _ = (p.1 * r.1) * (pow2Int p.2 * pow2Int q.2) := by rw [Int.mul_comm (pow2Int q.2)]

private theorem dy_right_distrib (a b c : Dyadic) :
    dyMul (dyAdd a b) c = dyAdd (dyMul a c) (dyMul b c) := by
  rw [dy_mul_comm, dy_left_distrib, dy_mul_comm c a, dy_mul_comm c b]

private abbrev dyStarCommRing : StarCommRing where
  Carrier := Dyadic
  zero := dyZero
  one := dyOne
  add := dyAdd
  neg := dyNeg
  mul := dyMul
  star := fun a => a
  add_assoc := dy_add_assoc
  zero_add := dy_zero_add
  add_zero := dy_add_zero
  add_neg := dy_add_neg
  add_comm := dy_add_comm
  mul_assoc := dy_mul_assoc
  one_mul := dy_one_mul
  mul_one := dy_mul_one
  mul_comm := dy_mul_comm
  left_distrib := dy_left_distrib
  right_distrib := dy_right_distrib
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => rfl
  star_one := rfl
  star_star := fun _ => rfl

private theorem dy_mul_zero (a : Dyadic) : dyMul a dyZero = dyZero :=
  ring_mul_zero (K := dyStarCommRing) a

private theorem dy_zero_mul (a : Dyadic) : dyMul dyZero a = dyZero :=
  ring_zero_mul (K := dyStarCommRing) a

private theorem dy_one_ne_zero : dyOne ≠ dyZero := by
  intro h
  have hrel : dyRel (1, 0) (0, 0) := Quotient.exact h
  change (1 : Int) * 1 = 0 * 1 at hrel
  omega

private theorem dy_neg_one_ne_one : dyNeg dyOne ≠ dyOne := by
  intro h
  have hrel : dyRel (-1, 0) (1, 0) := Quotient.exact h
  change (-1 : Int) * 1 = 1 * 1 at hrel
  omega

private theorem dy_half_add_half : dyAdd dyHalf dyHalf = dyOne := by
  apply Quotient.sound
  change (1 * pow2Int 1 + 1 * pow2Int 1) * pow2Int 0 = 1 * pow2Int (1 + 1)
  rfl

private theorem dy_mul_half_add_self (a : Dyadic) :
    dyMul dyHalf (dyAdd a a) = a := by
  rw [dy_left_distrib, ← dy_right_distrib, dy_half_add_half, dy_one_mul]

private theorem dy_eq_zero_of_neg_eq_self {a : Dyadic} (h : dyNeg a = a) : a = dyZero := by
  have h1 : dyAdd a a = dyZero := by
    calc dyAdd a a = dyAdd a (dyNeg a) := by rw [h]
      _ = dyZero := dy_add_neg a
  have h2 := congrArg (dyMul dyHalf) h1
  rw [dy_mul_half_add_self, dy_mul_zero] at h2
  exact h2

private theorem dy_half_mul_eq_zero {a : Dyadic} (h : dyMul dyHalf a = dyZero) : a = dyZero := by
  have h1 : dyAdd (dyMul dyHalf a) (dyMul dyHalf a) = dyZero := by
    rw [h, dy_zero_add]
  rw [← dy_right_distrib, dy_half_add_half, dy_one_mul] at h1
  exact h1

private theorem dy_sq_nonneg_aux (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have h : Int.negSucc n * Int.negSucc n = ((n + 1) * (n + 1) : Nat) := Int.negSucc_mul_negSucc n n
    rw [h]
    exact Int.natCast_nonneg _

private theorem int_nonneg_of_mul_pos {a b : Int} (hab : 0 ≤ a * b) (hb : 0 < b) : 0 ≤ a := by
  cases a with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    cases b with
    | ofNat m =>
      cases m with
      | zero => exact absurd hb (by decide)
      | succ k =>
        have ha : Int.negSucc n = -(((n + 1 : Nat) : Int)) := by rw [Int.negSucc_eq]; omega
        have h1 : Int.negSucc n * Int.ofNat (k + 1) = -(((n + 1) * (k + 1) : Nat) : Int) := by
          rw [ha, Int.ofNat_eq_natCast, Int.neg_mul, ← Int.natCast_mul]
        rw [h1] at hab
        have hpos : 0 < (n + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos k)
        omega
    | negSucc m => omega

private def dyNonneg : Dyadic → Prop :=
  Quotient.lift (fun p => 0 ≤ p.1) (by
    intro p q h
    apply propext
    have hp : 0 < pow2Int p.2 := pow2Int_pos p.2
    have hq : 0 < pow2Int q.2 := pow2Int_pos q.2
    have hrel : p.1 * pow2Int q.2 = q.1 * pow2Int p.2 := h
    constructor
    · intro h1
      exact int_nonneg_of_mul_pos (hrel ▸ Int.mul_nonneg h1 (Int.le_of_lt hq)) hp
    · intro h2
      exact int_nonneg_of_mul_pos (hrel.symm ▸ Int.mul_nonneg h2 (Int.le_of_lt hp)) hq)

private theorem dy_sq_nonneg (a : Dyadic) : dyNonneg (dyMul a a) := by
  refine Quotient.inductionOn a (fun p => ?_)
  exact dy_sq_nonneg_aux p.1

private theorem dy_add_nonneg {a b : Dyadic} (ha : dyNonneg a) (hb : dyNonneg b) :
    dyNonneg (dyAdd a b) := by
  refine Quotient.inductionOn₂ a b (fun p q hp hq => ?_) ha hb
  have ht1 : 0 ≤ p.1 * pow2Int q.2 := Int.mul_nonneg hp (Int.le_of_lt (pow2Int_pos q.2))
  have ht2 : 0 ≤ q.1 * pow2Int p.2 := Int.mul_nonneg hq (Int.le_of_lt (pow2Int_pos p.2))
  change 0 ≤ p.1 * pow2Int q.2 + q.1 * pow2Int p.2
  omega

private theorem dy_add_eq_zero_of_nonneg {a b : Dyadic}
    (ha : dyNonneg a) (hb : dyNonneg b) (h : dyAdd a b = dyZero) : a = dyZero ∧ b = dyZero := by
  refine Quotient.inductionOn₂ a b (fun p q hp hq h => ?_) ha hb h
  have hrel : (p.1 * pow2Int q.2 + q.1 * pow2Int p.2) * pow2Int 0 = 0 * pow2Int (p.2 + q.2) :=
    Quotient.exact h
  have h0 : pow2Int 0 = 1 := rfl
  rw [h0, Int.mul_one, Int.zero_mul] at hrel
  have ht1 : 0 ≤ p.1 * pow2Int q.2 := Int.mul_nonneg hp (Int.le_of_lt (pow2Int_pos q.2))
  have ht2 : 0 ≤ q.1 * pow2Int p.2 := Int.mul_nonneg hq (Int.le_of_lt (pow2Int_pos p.2))
  have hz1 : p.1 * pow2Int q.2 = 0 := by omega
  have hz2 : q.1 * pow2Int p.2 = 0 := by omega
  have hp0 : p.1 = 0 := Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero q.2) (by rw [hz1, Int.zero_mul])
  have hq0 : q.1 = 0 := Int.eq_of_mul_eq_mul_right (pow2Int_ne_zero p.2) (by rw [hz2, Int.zero_mul])
  constructor
  · apply Quotient.sound; change p.1 * pow2Int 0 = 0 * pow2Int p.2; rw [hp0, Int.zero_mul, Int.zero_mul]
  · apply Quotient.sound; change q.1 * pow2Int 0 = 0 * pow2Int q.2; rw [hq0, Int.zero_mul, Int.zero_mul]

private theorem dy_sq_eq_zero {a : Dyadic} (h : dyMul a a = dyZero) : a = dyZero := by
  refine Quotient.inductionOn a (fun p h => ?_) h
  have hrel : (p.1 * p.1) * pow2Int 0 = 0 * pow2Int (p.2 + p.2) := Quotient.exact h
  have h0 : pow2Int 0 = 1 := rfl
  rw [h0, Int.mul_one, Int.zero_mul] at hrel
  have hp0 : p.1 = 0 := (Int.mul_eq_zero.mp hrel).elim id id
  apply Quotient.sound
  change p.1 * pow2Int 0 = 0 * pow2Int p.2
  rw [hp0, Int.zero_mul, Int.zero_mul]

private theorem dy_sum_sq_eq_zero {a b : Dyadic}
    (h : dyAdd (dyMul a a) (dyMul b b) = dyZero) : a = dyZero ∧ b = dyZero := by
  obtain ⟨ha, hb⟩ := dy_add_eq_zero_of_nonneg (dy_sq_nonneg a) (dy_sq_nonneg b) h
  exact ⟨dy_sq_eq_zero ha, dy_sq_eq_zero hb⟩

private theorem dy_sum4_sq_eq_zero {a b c d : Dyadic}
    (h : dyAdd (dyAdd (dyMul a a) (dyMul b b)) (dyAdd (dyMul c c) (dyMul d d)) = dyZero) :
    a = dyZero ∧ b = dyZero ∧ c = dyZero ∧ d = dyZero := by
  obtain ⟨h12, h34⟩ := dy_add_eq_zero_of_nonneg
    (dy_add_nonneg (dy_sq_nonneg a) (dy_sq_nonneg b))
    (dy_add_nonneg (dy_sq_nonneg c) (dy_sq_nonneg d)) h
  obtain ⟨ha, hb⟩ := dy_sum_sq_eq_zero h12
  obtain ⟨hc, hd⟩ := dy_sum_sq_eq_zero h34
  exact ⟨ha, hb, hc, hd⟩

private theorem dy_neg_zero : dyNeg dyZero = dyZero := by
  have h := dy_add_neg dyZero
  rw [dy_zero_add] at h
  exact h

private theorem dy_neg_neg (a : Dyadic) : dyNeg (dyNeg a) = a := by
  have h1 : dyAdd (dyNeg a) (dyNeg (dyNeg a)) = dyZero := dy_add_neg (dyNeg a)
  have h2 := congrArg (dyAdd a) h1
  rw [← dy_add_assoc, dy_add_neg, dy_zero_add, dy_add_zero] at h2
  exact h2

private theorem dy_neg_add_distrib (a b : Dyadic) : dyNeg (dyAdd a b) = dyAdd (dyNeg a) (dyNeg b) := by
  have h1 : dyAdd (dyAdd a b) (dyAdd (dyNeg a) (dyNeg b)) = dyZero := by
    calc dyAdd (dyAdd a b) (dyAdd (dyNeg a) (dyNeg b))
        = dyAdd a (dyAdd (dyAdd b (dyNeg a)) (dyNeg b)) := by
            rw [dy_add_assoc, ← dy_add_assoc b]
      _ = dyAdd a (dyAdd (dyAdd (dyNeg a) b) (dyNeg b)) := by rw [dy_add_comm b (dyNeg a)]
      _ = dyAdd a (dyAdd (dyNeg a) (dyAdd b (dyNeg b))) := by rw [dy_add_assoc]
      _ = dyZero := by rw [dy_add_neg, dy_add_zero, dy_add_neg]
  have h2 := congrArg (dyAdd (dyNeg (dyAdd a b))) h1
  rw [← dy_add_assoc, dy_add_comm (dyNeg (dyAdd a b)), dy_add_neg, dy_zero_add, dy_add_zero] at h2
  exact h2.symm

private theorem dy_neg_mul (a b : Dyadic) : dyMul (dyNeg a) b = dyNeg (dyMul a b) := by
  have h1 : dyAdd (dyMul a b) (dyMul (dyNeg a) b) = dyZero := by
    rw [← dy_right_distrib, dy_add_neg, dy_zero_mul]
  have h2 := congrArg (dyAdd (dyNeg (dyMul a b))) h1
  rw [← dy_add_assoc, dy_add_comm (dyNeg (dyMul a b)), dy_add_neg, dy_zero_add, dy_add_zero] at h2
  exact h2

private theorem dy_mul_neg (a b : Dyadic) : dyMul a (dyNeg b) = dyNeg (dyMul a b) := by
  rw [dy_mul_comm, dy_neg_mul, dy_mul_comm]

private theorem dy_add4_rearr (a b c d : Dyadic) :
    dyAdd (dyAdd a b) (dyAdd c d) = dyAdd (dyAdd a c) (dyAdd b d) := by
  calc dyAdd (dyAdd a b) (dyAdd c d)
      = dyAdd a (dyAdd (dyAdd b c) d) := by rw [dy_add_assoc, ← dy_add_assoc b]
    _ = dyAdd a (dyAdd (dyAdd c b) d) := by rw [dy_add_comm b c]
    _ = dyAdd (dyAdd a c) (dyAdd b d) := by rw [dy_add_assoc c, ← dy_add_assoc]

/-!
## Section 3: Concrete Faithful *-Algebras Mat2 and Diag2 over Dyadic
-/

private structure Mat2 where
  a11 : Dyadic
  a12 : Dyadic
  a21 : Dyadic
  a22 : Dyadic

private theorem mat2_ext {X Y : Mat2}
    (h11 : X.a11 = Y.a11) (h12 : X.a12 = Y.a12) (h21 : X.a21 = Y.a21) (h22 : X.a22 = Y.a22) :
    X = Y := by
  cases X; cases Y; cases h11; cases h12; cases h21; cases h22; rfl

private def mZero : Mat2 := ⟨dyZero, dyZero, dyZero, dyZero⟩
private def mOne : Mat2 := ⟨dyOne, dyZero, dyZero, dyOne⟩
private def mE12 : Mat2 := ⟨dyZero, dyOne, dyZero, dyZero⟩
private def mE21 : Mat2 := ⟨dyZero, dyZero, dyOne, dyZero⟩
private def mV1 : Mat2 := ⟨dyOne, dyZero, dyZero, dyNeg dyOne⟩

private def mAdd (X Y : Mat2) : Mat2 :=
  ⟨dyAdd X.a11 Y.a11, dyAdd X.a12 Y.a12, dyAdd X.a21 Y.a21, dyAdd X.a22 Y.a22⟩

private def mNeg (X : Mat2) : Mat2 :=
  ⟨dyNeg X.a11, dyNeg X.a12, dyNeg X.a21, dyNeg X.a22⟩

private def mSmul (c : Dyadic) (X : Mat2) : Mat2 :=
  ⟨dyMul c X.a11, dyMul c X.a12, dyMul c X.a21, dyMul c X.a22⟩

private def mMul (X Y : Mat2) : Mat2 :=
  ⟨dyAdd (dyMul X.a11 Y.a11) (dyMul X.a12 Y.a21),
   dyAdd (dyMul X.a11 Y.a12) (dyMul X.a12 Y.a22),
   dyAdd (dyMul X.a21 Y.a11) (dyMul X.a22 Y.a21),
   dyAdd (dyMul X.a21 Y.a12) (dyMul X.a22 Y.a22)⟩

private def mStar (X : Mat2) : Mat2 :=
  ⟨X.a11, X.a21, X.a12, X.a22⟩

private def mIp (X Y : Mat2) : Dyadic :=
  dyMul dyHalf (dyAdd (dyAdd (dyMul X.a11 Y.a11) (dyMul X.a12 Y.a12))
                      (dyAdd (dyMul X.a21 Y.a21) (dyMul X.a22 Y.a22)))

private theorem mMul_assoc_entry (a b c d e f g h : Dyadic) :
    dyAdd (dyMul (dyAdd (dyMul a b) (dyMul c d)) e) (dyMul (dyAdd (dyMul a f) (dyMul c g)) h) =
    dyAdd (dyMul a (dyAdd (dyMul b e) (dyMul f h))) (dyMul c (dyAdd (dyMul d e) (dyMul g h))) := by
  rw [dy_right_distrib, dy_right_distrib, dy_left_distrib, dy_left_distrib,
      dy_mul_assoc, dy_mul_assoc, dy_mul_assoc, dy_mul_assoc, dy_add4_rearr]

private abbrev mat2Alg : StarAlg dyStarCommRing where
  Carrier := Mat2
  zero := mZero
  one := mOne
  add := mAdd
  neg := mNeg
  mul := mMul
  smul := mSmul
  star := mStar
  add_assoc := fun X Y Z => mat2_ext (dy_add_assoc _ _ _) (dy_add_assoc _ _ _) (dy_add_assoc _ _ _) (dy_add_assoc _ _ _)
  zero_add := fun X => mat2_ext (dy_zero_add _) (dy_zero_add _) (dy_zero_add _) (dy_zero_add _)
  add_zero := fun X => mat2_ext (dy_add_zero _) (dy_add_zero _) (dy_add_zero _) (dy_add_zero _)
  add_neg := fun X => mat2_ext (dy_add_neg _) (dy_add_neg _) (dy_add_neg _) (dy_add_neg _)
  add_comm := fun X Y => mat2_ext (dy_add_comm _ _) (dy_add_comm _ _) (dy_add_comm _ _) (dy_add_comm _ _)
  mul_assoc := fun X Y Z => mat2_ext
    (mMul_assoc_entry X.a11 Y.a11 X.a12 Y.a21 Z.a11 Y.a12 Y.a22 Z.a21)
    (mMul_assoc_entry X.a11 Y.a11 X.a12 Y.a21 Z.a12 Y.a12 Y.a22 Z.a22)
    (mMul_assoc_entry X.a21 Y.a11 X.a22 Y.a21 Z.a11 Y.a12 Y.a22 Z.a21)
    (mMul_assoc_entry X.a21 Y.a11 X.a22 Y.a21 Z.a12 Y.a12 Y.a22 Z.a22)
  one_mul := fun X => mat2_ext
    (by simp [mMul, mOne, dy_one_mul, dy_zero_mul, dy_add_zero])
    (by simp [mMul, mOne, dy_one_mul, dy_zero_mul, dy_add_zero])
    (by simp [mMul, mOne, dy_one_mul, dy_zero_mul, dy_zero_add])
    (by simp [mMul, mOne, dy_one_mul, dy_zero_mul, dy_zero_add])
  mul_one := fun X => mat2_ext
    (by simp [mMul, mOne, dy_mul_one, dy_mul_zero, dy_add_zero])
    (by simp [mMul, mOne, dy_mul_one, dy_mul_zero, dy_zero_add])
    (by simp [mMul, mOne, dy_mul_one, dy_mul_zero, dy_add_zero])
    (by simp [mMul, mOne, dy_mul_one, dy_mul_zero, dy_zero_add])
  left_distrib := fun X Y Z => mat2_ext
    (by simp only [mMul, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _)
  right_distrib := fun X Y Z => mat2_ext
    (by simp only [mMul, mAdd, dy_right_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_right_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_right_distrib]; exact dy_add4_rearr _ _ _ _)
    (by simp only [mMul, mAdd, dy_right_distrib]; exact dy_add4_rearr _ _ _ _)
  smul_add := fun c X Y => mat2_ext (dy_left_distrib _ _ _) (dy_left_distrib _ _ _) (dy_left_distrib _ _ _) (dy_left_distrib _ _ _)
  add_smul := fun c d X => mat2_ext (dy_right_distrib _ _ _) (dy_right_distrib _ _ _) (dy_right_distrib _ _ _) (dy_right_distrib _ _ _)
  mul_smul := fun c d X => mat2_ext (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _)
  one_smul := fun X => mat2_ext (dy_one_mul _) (dy_one_mul _) (dy_one_mul _) (dy_one_mul _)
  smul_mul_assoc := fun c X Y => mat2_ext
    (by simp only [mMul, mSmul, dy_left_distrib, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib, dy_mul_assoc])
  mul_smul_comm := fun c X Y => mat2_ext
    (by simp only [mMul, mSmul, dy_left_distrib]
        congr 1 <;> rw [← dy_mul_assoc, dy_mul_comm _ c, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib]
        congr 1 <;> rw [← dy_mul_assoc, dy_mul_comm _ c, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib]
        congr 1 <;> rw [← dy_mul_assoc, dy_mul_comm _ c, dy_mul_assoc])
    (by simp only [mMul, mSmul, dy_left_distrib]
        congr 1 <;> rw [← dy_mul_assoc, dy_mul_comm _ c, dy_mul_assoc])
  star_add := fun _ _ => rfl
  star_mul := fun X Y => mat2_ext
    (by simp only [mStar, mMul]; congr 1 <;> exact dy_mul_comm _ _)
    (by simp only [mStar, mMul]; congr 1 <;> exact dy_mul_comm _ _)
    (by simp only [mStar, mMul]; congr 1 <;> exact dy_mul_comm _ _)
    (by simp only [mStar, mMul]; congr 1 <;> exact dy_mul_comm _ _)
  star_smul := fun _ _ => rfl
  star_one := rfl
  star_star := fun _ => rfl

private theorem mMul_one (X : Mat2) : mMul X mOne = X := mat2Alg.mul_one X
private theorem mMul_smul (c d : Dyadic) (X : Mat2) : mSmul (dyMul c d) X = mSmul c (mSmul d X) :=
  mat2Alg.mul_smul c d X

private abbrev mat2Space : InnerSpace dyStarCommRing where
  Carrier := Mat2
  zero := mZero
  add := mAdd
  neg := mNeg
  smul := mSmul
  ip := mIp
  add_assoc := mat2Alg.add_assoc
  zero_add := mat2Alg.zero_add
  add_zero := mat2Alg.add_zero
  add_neg := mat2Alg.add_neg
  add_comm := mat2Alg.add_comm
  smul_add := mat2Alg.smul_add
  add_smul := mat2Alg.add_smul
  mul_smul := mat2Alg.mul_smul
  one_smul := mat2Alg.one_smul
  ip_add_right := fun X Y Z => by
    dsimp only [mIp, mAdd]
    rw [← dy_left_distrib]
    congr 1
    rw [dy_left_distrib, dy_left_distrib, dy_left_distrib, dy_left_distrib,
        dy_add4_rearr (dyMul X.a11 Y.a11), dy_add4_rearr (dyMul X.a21 Y.a21), dy_add4_rearr]
  ip_smul_right := fun X c Y => by
    unfold mIp mSmul
    dsimp only
    have hpull : ∀ u v : Dyadic, dyMul u (dyMul c v) = dyMul c (dyMul u v) := by
      intro u v; rw [← dy_mul_assoc, dy_mul_comm u c, dy_mul_assoc]
    rw [hpull, hpull, hpull, hpull, ← dy_left_distrib, ← dy_left_distrib, ← dy_left_distrib,
        ← dy_mul_assoc, dy_mul_comm dyHalf c, dy_mul_assoc]
  ip_symm := fun X Y => by
    unfold mIp
    change dyMul dyHalf _ = dyMul dyHalf _
    congr 1
    congr 1 <;> (congr 1 <;> exact dy_mul_comm _ _)
  ip_pos_def := fun X h => by
    have hsum := dy_half_mul_eq_zero h
    obtain ⟨h11, h12, h21, h22⟩ := dy_sum4_sq_eq_zero hsum
    exact mat2_ext h11 h12 h21 h22

private def leftMulOp (A : Mat2) : LinOp dyStarCommRing mat2Space where
  toFun := fun X => mMul A X
  adj := fun X => mMul (mStar A) X
  map_add := fun X Y => mat2Alg.left_distrib A X Y
  map_smul := fun c X => mat2Alg.mul_smul_comm c A X
  adj_add := fun X Y => mat2Alg.left_distrib (mStar A) X Y
  adj_smul := fun c X => mat2Alg.mul_smul_comm c (mStar A) X
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, mMul, mStar]
    congr 1
    rw [dy_right_distrib, dy_right_distrib, dy_right_distrib, dy_right_distrib,
        dy_left_distrib, dy_left_distrib, dy_left_distrib, dy_left_distrib]
    have hm : ∀ a b c : Dyadic, dyMul (dyMul a b) c = dyMul b (dyMul a c) := by
      intro a b c; rw [dy_mul_comm a b, dy_mul_assoc]
    rw [hm A.a11 X.a11 Y.a11, hm A.a12 X.a21 Y.a11, hm A.a11 X.a12 Y.a12, hm A.a12 X.a22 Y.a12,
        hm A.a21 X.a11 Y.a21, hm A.a22 X.a21 Y.a21, hm A.a21 X.a12 Y.a22, hm A.a22 X.a22 Y.a22]
    calc dyAdd (dyAdd (dyAdd (dyMul X.a11 (dyMul A.a11 Y.a11)) (dyMul X.a21 (dyMul A.a12 Y.a11)))
                      (dyAdd (dyMul X.a12 (dyMul A.a11 Y.a12)) (dyMul X.a22 (dyMul A.a12 Y.a12))))
               (dyAdd (dyAdd (dyMul X.a11 (dyMul A.a21 Y.a21)) (dyMul X.a21 (dyMul A.a22 Y.a21)))
                      (dyAdd (dyMul X.a12 (dyMul A.a21 Y.a22)) (dyMul X.a22 (dyMul A.a22 Y.a22))))
        = dyAdd (dyAdd (dyAdd (dyMul X.a11 (dyMul A.a11 Y.a11)) (dyMul X.a11 (dyMul A.a21 Y.a21)))
                       (dyAdd (dyMul X.a21 (dyMul A.a12 Y.a11)) (dyMul X.a21 (dyMul A.a22 Y.a21))))
                (dyAdd (dyAdd (dyMul X.a12 (dyMul A.a11 Y.a12)) (dyMul X.a12 (dyMul A.a21 Y.a22)))
                       (dyAdd (dyMul X.a22 (dyMul A.a12 Y.a12)) (dyMul X.a22 (dyMul A.a22 Y.a22)))) := by
            rw [dy_add4_rearr]; congr 1 <;> exact dy_add4_rearr _ _ _ _
      _ = dyAdd (dyAdd (dyAdd (dyMul X.a11 (dyMul A.a11 Y.a11)) (dyMul X.a11 (dyMul A.a21 Y.a21)))
                       (dyAdd (dyMul X.a12 (dyMul A.a11 Y.a12)) (dyMul X.a12 (dyMul A.a21 Y.a22))))
                (dyAdd (dyAdd (dyMul X.a21 (dyMul A.a12 Y.a11)) (dyMul X.a21 (dyMul A.a22 Y.a21)))
                       (dyAdd (dyMul X.a22 (dyMul A.a12 Y.a12)) (dyMul X.a22 (dyMul A.a22 Y.a22)))) := by
            exact dy_add4_rearr _ _ _ _

private def rightMulOp (B : Mat2) : LinOp dyStarCommRing mat2Space where
  toFun := fun X => mMul X B
  adj := fun X => mMul X (mStar B)
  map_add := fun X Y => mat2Alg.right_distrib X Y B
  map_smul := fun c X => mat2Alg.smul_mul_assoc c X B
  adj_add := fun X Y => mat2Alg.right_distrib X Y (mStar B)
  adj_smul := fun c X => mat2Alg.smul_mul_assoc c X (mStar B)
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, mMul, mStar]
    congr 1
    rw [dy_right_distrib, dy_right_distrib, dy_right_distrib, dy_right_distrib,
        dy_left_distrib, dy_left_distrib, dy_left_distrib, dy_left_distrib]
    have hm : ∀ a b c : Dyadic, dyMul (dyMul a b) c = dyMul a (dyMul c b) := by
      intro a b c; rw [dy_mul_assoc, dy_mul_comm b c]
    rw [hm X.a11 B.a11 Y.a11, hm X.a12 B.a21 Y.a11, hm X.a11 B.a12 Y.a12, hm X.a12 B.a22 Y.a12,
        hm X.a21 B.a11 Y.a21, hm X.a22 B.a21 Y.a21, hm X.a21 B.a12 Y.a22, hm X.a22 B.a22 Y.a22]
    congr 1 <;> exact dy_add4_rearr _ _ _ _

private theorem mat2_omega_unit : mIp mOne mOne = dyOne := by
  unfold mIp mOne
  dsimp only
  rw [dy_one_mul, dy_zero_mul, dy_add_zero, dy_zero_add, dy_mul_half_add_self]

private theorem mat2_omega_cyclic (X Y : Mat2)
    (h : ∀ A : Mat2, mIp (mMul A mOne) X = mIp (mMul A mOne) Y) : X = Y := by
  apply space_ip_ext (H := mat2Space)
  intro Z
  have hZ := h Z
  rw [mMul_one Z] at hZ
  exact hZ

/-!
### Groups: Unit (Trivial), Bool (Z/2Z), Bool x Bool (Klein 4-group)
-/

private def unitGroup : GroupData Unit where
  one := ()
  mul := fun _ _ => ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  inv_mul := fun _ => rfl
  mul_inv := fun _ => rfl

private def boolGroup : GroupData Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by intro a; cases a <;> rfl
  mul_one := by intro a; cases a <;> rfl
  inv_mul := by intro a; cases a <;> rfl
  mul_inv := by intro a; cases a <;> rfl

private def kleinGroup : GroupData (Bool × Bool) where
  one := (false, false)
  mul := fun g h => (xor g.1 h.1, xor g.2 h.2)
  inv := id
  mul_assoc := by
    intro g h k; cases g with | mk g1 g2 => cases h with | mk h1 h2 => cases k with | mk k1 k2 =>
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;> cases k1 <;> cases k2 <;> rfl
  one_mul := by intro g; cases g with | mk g1 g2 => cases g1 <;> cases g2 <;> rfl
  mul_one := by intro g; cases g with | mk g1 g2 => cases g1 <;> cases g2 <;> rfl
  inv_mul := by intro g; cases g with | mk g1 g2 => cases g1 <;> cases g2 <;> rfl
  mul_inv := by intro g; cases g with | mk g1 g2 => cases g1 <;> cases g2 <;> rfl

private def trivialAction {K : StarCommRing} (A : StarAlg K) : GroupAction A Unit unitGroup where
  act := fun _ => {
    toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl
    map_one := rfl
    map_smul := fun _ _ => rfl
    map_star := fun _ => rfl
  }
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl

/-!
### Witness 1: Mat2 with Trivial Group (Non-G-Abelian)
-/

private abbrev gnsMat2Trivial : CovariantGNS dyStarCommRing mat2Alg Unit unitGroup (trivialAction mat2Alg) where
  H := mat2Space
  pi := leftMulOp
  pi_add := fun A B X => mat2Alg.right_distrib A B X
  pi_mul := fun A B X => mat2Alg.mul_assoc A B X
  pi_one := fun X => mat2Alg.one_mul X
  pi_smul := fun c A X => mat2Alg.smul_mul_assoc c A X
  pi_star := fun _ _ => rfl
  omega := mOne
  omega_unit := mat2_omega_unit
  omega_cyclic := mat2_omega_cyclic
  U := fun _ => idOp
  U_one := fun _ => rfl
  U_mul := fun _ _ _ => rfl
  U_unitary := fun _ _ => rfl
  U_omega := fun _ => rfl
  covariant := fun _ _ _ => rfl
  E := idOp
  E_idem := fun _ => rfl
  E_selfAdj := fun _ => rfl
  E_fixed_iff := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩

private theorem witness1_props :
    HasFixedCyclic gnsMat2Trivial ∧
    ¬ IsGAbelian gnsMat2Trivial ∧
    ¬ FixedCommutantAbelian gnsMat2Trivial ∧
    ¬ IsGCentral gnsMat2Trivial ∧
    ¬ IsGErgodic gnsMat2Trivial := by
  have hcyc : HasFixedCyclic gnsMat2Trivial := by
    intro X _
    exact ⟨X, mat2Alg.mul_one X⟩
  have hnot_ab : ¬ IsGAbelian gnsMat2Trivial := by
    intro hab
    have h := hab mE12 mE21 mOne
    change mMul mE12 (mMul mE21 mOne) = mMul mE21 (mMul mE12 mOne) at h
    have h11 := congrArg Mat2.a11 h
    simp only [mMul, mE12, mE21, mOne, dy_mul_one, dy_mul_zero, dy_zero_add, dy_add_zero] at h11
    exact dy_one_ne_zero h11
  have hnot_fc : ¬ FixedCommutantAbelian gnsMat2Trivial := by
    intro hfc
    have hR1 : InFixedCommutant gnsMat2Trivial (rightMulOp mE12) := by
      refine ⟨fun A X => mat2Alg.mul_assoc A X mE12, fun _ _ => rfl⟩
    have hR2 : InFixedCommutant gnsMat2Trivial (rightMulOp mE21) := by
      refine ⟨fun A X => mat2Alg.mul_assoc A X mE21, fun _ _ => rfl⟩
    have h := hfc (rightMulOp mE12) (rightMulOp mE21) hR1 hR2 mOne
    change mMul (mMul mOne mE21) mE12 = mMul (mMul mOne mE12) mE21 at h
    have h11 := congrArg Mat2.a11 h
    simp only [mMul, mE12, mE21, mOne, dy_mul_one, dy_mul_zero, dy_zero_add, dy_add_zero] at h11
    exact dy_one_ne_zero h11.symm
  have hnot_cen : ¬ IsGCentral gnsMat2Trivial := fun hc =>
    hnot_fc (isGCentral_implies_fixedCommutantAbelian gnsMat2Trivial hc)
  have hnot_erg : ¬ IsGErgodic gnsMat2Trivial := fun he =>
    hnot_cen (isGErgodic_implies_isGCentral gnsMat2Trivial he)
  exact ⟨hcyc, hnot_ab, hnot_fc, hnot_cen, hnot_erg⟩

/-!
### Witness 2: Mat2 with Z/2Z Conjugation by diag(1, -1) (G-Abelian, NOT G-Central!)
-/

private def flipOffDiag (X : Mat2) : Mat2 :=
  ⟨X.a11, dyNeg X.a12, dyNeg X.a21, X.a22⟩

private theorem flipOffDiag_invol (X : Mat2) : flipOffDiag (flipOffDiag X) = X :=
  mat2_ext rfl (dy_neg_neg _) (dy_neg_neg _) rfl

private theorem flipOffDiag_mul (X Y : Mat2) :
    flipOffDiag (mMul X Y) = mMul (flipOffDiag X) (flipOffDiag Y) := by
  apply mat2_ext
  · simp only [flipOffDiag, mMul, dy_neg_mul, dy_mul_neg, dy_neg_neg]
  · simp only [flipOffDiag, mMul, dy_neg_add_distrib, dy_mul_neg, dy_neg_mul]
  · simp only [flipOffDiag, mMul, dy_neg_add_distrib, dy_mul_neg, dy_neg_mul]
  · simp only [flipOffDiag, mMul, dy_neg_mul, dy_mul_neg, dy_neg_neg]

private def z2Aut : StarAut mat2Alg where
  toFun := flipOffDiag
  invFun := flipOffDiag
  left_inv := flipOffDiag_invol
  right_inv := flipOffDiag_invol
  map_add := fun _ _ => mat2_ext rfl (dy_neg_add_distrib _ _) (dy_neg_add_distrib _ _) rfl
  map_mul := flipOffDiag_mul
  map_one := mat2_ext rfl dy_neg_zero dy_neg_zero rfl
  map_smul := fun c X => mat2_ext rfl (dy_mul_neg c X.a12).symm (dy_mul_neg c X.a21).symm rfl
  map_star := fun _ => rfl

private def z2Action : GroupAction mat2Alg Bool boolGroup where
  act := fun b => if b then z2Aut else (trivialAction mat2Alg).act ()
  act_one := fun _ => rfl
  act_mul := fun g h a => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (flipOffDiag_invol a).symm

private def flipOffDiagOp : LinOp dyStarCommRing mat2Space where
  toFun := flipOffDiag
  adj := flipOffDiag
  map_add := z2Aut.map_add
  map_smul := z2Aut.map_smul
  adj_add := z2Aut.map_add
  adj_smul := z2Aut.map_smul
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, flipOffDiag]
    congr 1; congr 1
    · congr 1; rw [dy_neg_mul, dy_mul_neg]
    · congr 1; rw [dy_neg_mul, dy_mul_neg]

private def diagProj (X : Mat2) : Mat2 :=
  ⟨X.a11, dyZero, dyZero, X.a22⟩

private def diagProjOp : LinOp dyStarCommRing mat2Space where
  toFun := diagProj
  adj := diagProj
  map_add := fun _ _ => mat2_ext rfl (dy_add_zero _).symm (dy_add_zero _).symm rfl
  map_smul := fun _ _ => mat2_ext rfl (dy_mul_zero _).symm (dy_mul_zero _).symm rfl
  adj_add := fun _ _ => mat2_ext rfl (dy_add_zero _).symm (dy_add_zero _).symm rfl
  adj_smul := fun _ _ => mat2_ext rfl (dy_mul_zero _).symm (dy_mul_zero _).symm rfl
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, diagProj]
    rw [dy_zero_mul, dy_mul_zero, dy_zero_mul, dy_mul_zero]

private abbrev gnsMat2Z2 : CovariantGNS dyStarCommRing mat2Alg Bool boolGroup z2Action where
  H := mat2Space
  pi := leftMulOp
  pi_add := fun A B X => mat2Alg.right_distrib A B X
  pi_mul := fun A B X => mat2Alg.mul_assoc A B X
  pi_one := fun X => mat2Alg.one_mul X
  pi_smul := fun c A X => mat2Alg.smul_mul_assoc c A X
  pi_star := fun _ _ => rfl
  omega := mOne
  omega_unit := mat2_omega_unit
  omega_cyclic := mat2_omega_cyclic
  U := fun b => if b then flipOffDiagOp else idOp
  U_one := fun _ => rfl
  U_mul := fun g h X => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · exact (flipOffDiag_invol X).symm
  U_unitary := fun g _ => by cases g <;> rfl
  U_omega := fun g => by cases g with | false => rfl | true => exact z2Aut.map_one
  covariant := fun g A X => by
    cases g
    · rfl
    · exact flipOffDiag_mul A X
  E := diagProjOp
  E_idem := fun _ => rfl
  E_selfAdj := fun _ => rfl
  E_fixed_iff := fun X => by
    constructor
    · intro h g
      cases g
      · rfl
      · rw [← h]
        exact mat2_ext rfl dy_neg_zero dy_neg_zero rfl
    · intro h
      have ht := h true
      have h12 : dyNeg X.a12 = X.a12 := congrArg Mat2.a12 ht
      have h21 : dyNeg X.a21 = X.a21 := congrArg Mat2.a21 ht
      exact mat2_ext rfl (dy_eq_zero_of_neg_eq_self h12).symm (dy_eq_zero_of_neg_eq_self h21).symm rfl

private theorem witness2_props :
    HasFixedCyclic gnsMat2Z2 ∧
    IsGAbelian gnsMat2Z2 ∧
    FixedCommutantAbelian gnsMat2Z2 ∧
    ¬ IsGCentral gnsMat2Z2 ∧
    ¬ IsGErgodic gnsMat2Z2 := by
  have hcyc : HasFixedCyclic gnsMat2Z2 := by
    intro X hX
    refine ⟨X, ?_⟩
    change diagProj (mMul X mOne) = X
    rw [mMul_one X]
    exact hX
  have hab : IsGAbelian gnsMat2Z2 := by
    intro A B X
    change diagProj (mMul A (diagProj (mMul B (diagProj X)))) =
           diagProj (mMul B (diagProj (mMul A (diagProj X))))
    apply mat2_ext
    · simp only [diagProj, mMul, dy_mul_zero, dy_add_zero]
      rw [← dy_mul_assoc, dy_mul_comm A.a11 B.a11, dy_mul_assoc]
    · rfl
    · rfl
    · simp only [diagProj, mMul, dy_mul_zero, dy_zero_add]
      rw [← dy_mul_assoc, dy_mul_comm A.a22 B.a22, dy_mul_assoc]
  have hfc : FixedCommutantAbelian gnsMat2Z2 :=
    isGAbelian_implies_fixedCommutantAbelian gnsMat2Z2 hcyc hab
  have hnot_cen : ¬ IsGCentral gnsMat2Z2 := by
    intro hcen
    have hV1 : InFixedCommutant gnsMat2Z2 (rightMulOp mV1) := by
      refine ⟨fun A X => mat2Alg.mul_assoc A X mV1, ?_⟩
      intro g X
      cases g
      · rfl
      · change mMul (flipOffDiag X) mV1 = flipOffDiag (mMul X mV1)
        rw [flipOffDiag_mul]
        have hV1fix : flipOffDiag mV1 = mV1 := mat2_ext rfl dy_neg_zero dy_neg_zero rfl
        rw [hV1fix]
    have hE12 : InCommutant gnsMat2Z2 (rightMulOp mE12) :=
      fun A X => mat2Alg.mul_assoc A X mE12
    have hcomm := hcen (rightMulOp mV1) hV1 (rightMulOp mE12) hE12 mOne
    change mMul (mMul mOne mE12) mV1 = mMul (mMul mOne mV1) mE12 at hcomm
    have h12 := congrArg Mat2.a12 hcomm
    simp only [mMul, mOne, mE12, mV1, dy_one_mul, dy_mul_one, dy_zero_mul, dy_mul_zero,
      dy_zero_add, dy_add_zero] at h12
    exact dy_neg_one_ne_one h12
  have hnot_erg : ¬ IsGErgodic gnsMat2Z2 := fun he =>
    hnot_cen (isGErgodic_implies_isGCentral gnsMat2Z2 he)
  exact ⟨hcyc, hab, hfc, hnot_cen, hnot_erg⟩

/-!
### Witness 3: Commutative Diagonal Algebra Diag2 with Trivial Group (G-Central, NOT G-Ergodic)
-/

private structure Diag2 where
  d1 : Dyadic
  d2 : Dyadic

private theorem diag2_ext {X Y : Diag2} (h1 : X.d1 = Y.d1) (h2 : X.d2 = Y.d2) : X = Y := by
  cases X; cases Y; cases h1; cases h2; rfl

private def dZero : Diag2 := ⟨dyZero, dyZero⟩
private def dOne : Diag2 := ⟨dyOne, dyOne⟩
private def dAdd (X Y : Diag2) : Diag2 := ⟨dyAdd X.d1 Y.d1, dyAdd X.d2 Y.d2⟩
private def dNeg (X : Diag2) : Diag2 := ⟨dyNeg X.d1, dyNeg X.d2⟩
private def dMul (X Y : Diag2) : Diag2 := ⟨dyMul X.d1 Y.d1, dyMul X.d2 Y.d2⟩
private def dSmul (c : Dyadic) (X : Diag2) : Diag2 := ⟨dyMul c X.d1, dyMul c X.d2⟩
private def dIp (X Y : Diag2) : Dyadic := dyMul dyHalf (dyAdd (dyMul X.d1 Y.d1) (dyMul X.d2 Y.d2))

private abbrev diag2Alg : StarAlg dyStarCommRing where
  Carrier := Diag2
  zero := dZero
  one := dOne
  add := dAdd
  neg := dNeg
  mul := dMul
  smul := dSmul
  star := id
  add_assoc := fun _ _ _ => diag2_ext (dy_add_assoc _ _ _) (dy_add_assoc _ _ _)
  zero_add := fun _ => diag2_ext (dy_zero_add _) (dy_zero_add _)
  add_zero := fun _ => diag2_ext (dy_add_zero _) (dy_add_zero _)
  add_neg := fun _ => diag2_ext (dy_add_neg _) (dy_add_neg _)
  add_comm := fun _ _ => diag2_ext (dy_add_comm _ _) (dy_add_comm _ _)
  mul_assoc := fun _ _ _ => diag2_ext (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _)
  one_mul := fun _ => diag2_ext (dy_one_mul _) (dy_one_mul _)
  mul_one := fun _ => diag2_ext (dy_mul_one _) (dy_mul_one _)
  left_distrib := fun _ _ _ => diag2_ext (dy_left_distrib _ _ _) (dy_left_distrib _ _ _)
  right_distrib := fun _ _ _ => diag2_ext (dy_right_distrib _ _ _) (dy_right_distrib _ _ _)
  smul_add := fun _ _ _ => diag2_ext (dy_left_distrib _ _ _) (dy_left_distrib _ _ _)
  add_smul := fun _ _ _ => diag2_ext (dy_right_distrib _ _ _) (dy_right_distrib _ _ _)
  mul_smul := fun _ _ _ => diag2_ext (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _)
  one_smul := fun _ => diag2_ext (dy_one_mul _) (dy_one_mul _)
  smul_mul_assoc := fun _ _ _ => diag2_ext (dy_mul_assoc _ _ _) (dy_mul_assoc _ _ _)
  mul_smul_comm := fun c X Y => diag2_ext
    (by dsimp only [dMul, dSmul]; rw [← dy_mul_assoc, dy_mul_comm X.d1 c, dy_mul_assoc])
    (by dsimp only [dMul, dSmul]; rw [← dy_mul_assoc, dy_mul_comm X.d2 c, dy_mul_assoc])
  star_add := fun _ _ => rfl
  star_mul := fun _ _ => diag2_ext (dy_mul_comm _ _) (dy_mul_comm _ _)
  star_smul := fun _ _ => rfl
  star_one := rfl
  star_star := fun _ => rfl

private theorem dMul_one (X : Diag2) : dMul X dOne = X := diag2Alg.mul_one X

private abbrev diag2Space : InnerSpace dyStarCommRing where
  Carrier := Diag2
  zero := dZero
  add := dAdd
  neg := dNeg
  smul := dSmul
  ip := dIp
  add_assoc := diag2Alg.add_assoc
  zero_add := diag2Alg.zero_add
  add_zero := diag2Alg.add_zero
  add_neg := diag2Alg.add_neg
  add_comm := diag2Alg.add_comm
  smul_add := diag2Alg.smul_add
  add_smul := diag2Alg.add_smul
  mul_smul := diag2Alg.mul_smul
  one_smul := diag2Alg.one_smul
  ip_add_right := fun X Y Z => by
    dsimp only [dIp, dAdd]
    rw [← dy_left_distrib]
    congr 1
    rw [dy_left_distrib, dy_left_distrib, dy_add4_rearr]
  ip_smul_right := fun X c Y => by
    unfold dIp dSmul; dsimp only
    have hp : ∀ u v : Dyadic, dyMul u (dyMul c v) = dyMul c (dyMul u v) := fun u v => by
      rw [← dy_mul_assoc, dy_mul_comm u c, dy_mul_assoc]
    rw [hp, hp, ← dy_left_distrib, ← dy_mul_assoc, dy_mul_comm dyHalf c, dy_mul_assoc]
  ip_symm := fun X Y => by
    unfold dIp; change dyMul dyHalf _ = dyMul dyHalf _
    congr 1; congr 1 <;> exact dy_mul_comm _ _
  ip_pos_def := fun X h => by
    obtain ⟨h1, h2⟩ := dy_sum_sq_eq_zero (dy_half_mul_eq_zero h)
    exact diag2_ext h1 h2

private def diagLeftOp (A : Diag2) : LinOp dyStarCommRing diag2Space where
  toFun := fun X => dMul A X
  adj := fun X => dMul A X
  map_add := fun X Y => diag2Alg.left_distrib A X Y
  map_smul := fun c X => diag2Alg.mul_smul_comm c A X
  adj_add := fun X Y => diag2Alg.left_distrib A X Y
  adj_smul := fun c X => diag2Alg.mul_smul_comm c A X
  adj_spec := fun X Y => by
    dsimp only [diag2Space, dIp, dMul]
    congr 1; congr 1
    · rw [dy_mul_comm A.d1, dy_mul_assoc]
    · rw [dy_mul_comm A.d2, dy_mul_assoc]

private abbrev gnsDiag2Trivial : CovariantGNS dyStarCommRing diag2Alg Unit unitGroup (trivialAction diag2Alg) where
  H := diag2Space
  pi := diagLeftOp
  pi_add := fun A B X => diag2Alg.right_distrib A B X
  pi_mul := fun A B X => diag2Alg.mul_assoc A B X
  pi_one := fun X => diag2Alg.one_mul X
  pi_smul := fun c A X => diag2Alg.smul_mul_assoc c A X
  pi_star := fun _ _ => rfl
  omega := dOne
  omega_unit := by
    dsimp only [diag2Space, dyStarCommRing, dIp, dOne]
    rw [dy_one_mul, dy_mul_half_add_self]
  omega_cyclic := fun X Y h => by
    apply space_ip_ext (H := diag2Space)
    intro Z
    have hZ : dIp (dMul Z dOne) X = dIp (dMul Z dOne) Y := h Z
    rw [dMul_one Z] at hZ
    exact hZ
  U := fun _ => idOp
  U_one := fun _ => rfl
  U_mul := fun _ _ _ => rfl
  U_unitary := fun _ _ => rfl
  U_omega := fun _ => rfl
  covariant := fun _ _ _ => rfl
  E := idOp
  E_idem := fun _ => rfl
  E_selfAdj := fun _ => rfl
  E_fixed_iff := fun _ => ⟨fun _ _ => rfl, fun _ => rfl⟩

private theorem witness3_props :
    HasFixedCyclic gnsDiag2Trivial ∧
    IsGCentral gnsDiag2Trivial ∧
    IsGAbelian gnsDiag2Trivial ∧
    FixedCommutantAbelian gnsDiag2Trivial ∧
    ¬ IsGErgodic gnsDiag2Trivial := by
  have hcyc : HasFixedCyclic gnsDiag2Trivial := fun X _ => ⟨X, diag2Alg.mul_one X⟩
  have hcen : IsGCentral gnsDiag2Trivial := by
    intro T hT R hR X
    change T.toFun (R.toFun X) = R.toFun (T.toFun X)
    have hTmul : ∀ Y : Diag2, T.toFun Y = dMul Y (T.toFun dOne) := by
      intro Y
      have h1 := hT.1 Y dOne
      change T.toFun (dMul Y dOne) = dMul Y (T.toFun dOne) at h1
      rw [dMul_one Y] at h1
      exact h1
    have hRmul : ∀ Y : Diag2, R.toFun Y = dMul Y (R.toFun dOne) := by
      intro Y
      have h1 := hR Y dOne
      change R.toFun (dMul Y dOne) = dMul Y (R.toFun dOne) at h1
      rw [dMul_one Y] at h1
      exact h1
    rw [hTmul (R.toFun X), hRmul X, hRmul (T.toFun X), hTmul X]
    apply diag2_ext
    · simp only [dMul]; rw [dy_mul_assoc, dy_mul_comm (R.toFun dOne).d1, ← dy_mul_assoc]
    · simp only [dMul]; rw [dy_mul_assoc, dy_mul_comm (R.toFun dOne).d2, ← dy_mul_assoc]
  have hab : IsGAbelian gnsDiag2Trivial := by
    intro A B X
    change dMul A (dMul B X) = dMul B (dMul A X)
    apply diag2_ext
    · simp only [dMul]; rw [← dy_mul_assoc, dy_mul_comm A.d1 B.d1, dy_mul_assoc]
    · simp only [dMul]; rw [← dy_mul_assoc, dy_mul_comm A.d2 B.d2, dy_mul_assoc]
  have hfc : FixedCommutantAbelian gnsDiag2Trivial :=
    isGCentral_implies_fixedCommutantAbelian gnsDiag2Trivial hcen
  have hnot_erg : ¬ IsGErgodic gnsDiag2Trivial := by
    intro herg
    obtain ⟨c, hc⟩ := herg ⟨dyOne, dyZero⟩ (fun _ => rfl)
    have h1 : dyOne = dyMul c dyOne := congrArg Diag2.d1 hc
    have h2 : dyZero = dyMul c dyOne := congrArg Diag2.d2 hc
    rw [dy_mul_one] at h1 h2
    exact dy_one_ne_zero (h1.trans h2.symm)
  exact ⟨hcyc, hcen, hab, hfc, hnot_erg⟩

/-!
### Witness 4: Mat2 with Klein 4-Group Action (G-Ergodic => G-Central => G-Abelian)
-/

private def swapDiag (X : Mat2) : Mat2 :=
  ⟨X.a22, X.a21, X.a12, X.a11⟩

private theorem swapDiag_invol (X : Mat2) : swapDiag (swapDiag X) = X := rfl

private theorem swapDiag_mul (X Y : Mat2) :
    swapDiag (mMul X Y) = mMul (swapDiag X) (swapDiag Y) := by
  apply mat2_ext <;> (simp only [swapDiag, mMul]; exact dy_add_comm _ _)

private theorem swapDiag_flipOffDiag (X : Mat2) :
    swapDiag (flipOffDiag X) = flipOffDiag (swapDiag X) := rfl

private def swapAut : StarAut mat2Alg where
  toFun := swapDiag
  invFun := swapDiag
  left_inv := swapDiag_invol
  right_inv := swapDiag_invol
  map_add := fun _ _ => rfl
  map_mul := swapDiag_mul
  map_one := rfl
  map_smul := fun _ _ => rfl
  map_star := fun _ => rfl

private def kleinFun (g : Bool × Bool) (X : Mat2) : Mat2 :=
  let X1 := if g.1 then flipOffDiag X else X
  if g.2 then swapDiag X1 else X1

private theorem flipOffDiag_add (X Y : Mat2) : flipOffDiag (mAdd X Y) = mAdd (flipOffDiag X) (flipOffDiag Y) :=
  z2Aut.map_add X Y
private theorem flipOffDiag_one : flipOffDiag mOne = mOne := z2Aut.map_one
private theorem flipOffDiag_smul (c : Dyadic) (X : Mat2) : flipOffDiag (mSmul c X) = mSmul c (flipOffDiag X) :=
  z2Aut.map_smul c X
private theorem flipOffDiag_star (X : Mat2) : flipOffDiag (mStar X) = mStar (flipOffDiag X) := rfl
private theorem swapDiag_add (X Y : Mat2) : swapDiag (mAdd X Y) = mAdd (swapDiag X) (swapDiag Y) := rfl
private theorem swapDiag_one : swapDiag mOne = mOne := rfl
private theorem swapDiag_smul (c : Dyadic) (X : Mat2) : swapDiag (mSmul c X) = mSmul c (swapDiag X) := rfl
private theorem swapDiag_star (X : Mat2) : swapDiag (mStar X) = mStar (swapDiag X) := rfl

private def kleinAut (g : Bool × Bool) : StarAut mat2Alg where
  toFun := kleinFun g
  invFun := kleinFun g
  left_inv := fun X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_invol, swapDiag_invol, swapDiag_flipOffDiag]
  right_inv := fun X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_invol, swapDiag_invol, swapDiag_flipOffDiag]
  map_add := fun X Y => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_add, swapDiag_add]
  map_mul := fun X Y => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_mul, swapDiag_mul]
  map_one := by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_one, swapDiag_one]
  map_smul := fun c X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_smul, swapDiag_smul]
  map_star := fun X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;> simp [kleinFun, flipOffDiag_star, swapDiag_star]

private def kleinAction : GroupAction mat2Alg (Bool × Bool) kleinGroup where
  act := kleinAut
  act_one := fun _ => rfl
  act_mul := fun g h X => by
    cases g with | mk g1 g2 => cases h with | mk h1 h2 =>
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;>
      simp [kleinGroup, kleinAut, kleinFun, flipOffDiag_invol, swapDiag_invol, swapDiag_flipOffDiag]

private def swapDiagOp : LinOp dyStarCommRing mat2Space where
  toFun := swapDiag
  adj := swapDiag
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  adj_add := fun _ _ => rfl
  adj_smul := fun _ _ => rfl
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, swapDiag]
    congr 1
    rw [dy_add_comm (dyMul X.a22 Y.a11), dy_add_comm (dyMul X.a12 Y.a21), dy_add_comm]

private def scalarProj (X : Mat2) : Mat2 :=
  let c := dyMul dyHalf (dyAdd X.a11 X.a22)
  ⟨c, dyZero, dyZero, c⟩

private def scalarProjOp : LinOp dyStarCommRing mat2Space where
  toFun := scalarProj
  adj := scalarProj
  map_add := fun X Y => by
    apply mat2_ext
    · simp only [scalarProj, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _
    · exact (dy_add_zero _).symm
    · exact (dy_add_zero _).symm
    · simp only [scalarProj, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _
  map_smul := fun c X => by
    apply mat2_ext
    · simp only [scalarProj, mSmul, ← dy_left_distrib, ← dy_mul_assoc, dy_mul_comm dyHalf c]
    · exact (dy_mul_zero _).symm
    · exact (dy_mul_zero _).symm
    · simp only [scalarProj, mSmul, ← dy_left_distrib, ← dy_mul_assoc, dy_mul_comm dyHalf c]
  adj_add := fun X Y => by
    apply mat2_ext
    · simp only [scalarProj, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _
    · exact (dy_add_zero _).symm
    · exact (dy_add_zero _).symm
    · simp only [scalarProj, mAdd, dy_left_distrib]; exact dy_add4_rearr _ _ _ _
  adj_smul := fun c X => by
    apply mat2_ext
    · simp only [scalarProj, mSmul, ← dy_left_distrib, ← dy_mul_assoc, dy_mul_comm dyHalf c]
    · exact (dy_mul_zero _).symm
    · exact (dy_mul_zero _).symm
    · simp only [scalarProj, mSmul, ← dy_left_distrib, ← dy_mul_assoc, dy_mul_comm dyHalf c]
  adj_spec := fun X Y => by
    dsimp only [mat2Space, mIp, scalarProj]
    rw [dy_zero_mul, dy_mul_zero, dy_zero_mul, dy_mul_zero, dy_add_zero, dy_zero_add,
        dy_add_zero, dy_zero_add]
    congr 1
    rw [← dy_left_distrib, ← dy_right_distrib, dy_mul_comm (dyMul dyHalf _), ← dy_mul_assoc, dy_mul_comm _ dyHalf, dy_mul_assoc, dy_mul_comm (dyAdd Y.a11 Y.a22), ← dy_mul_assoc, dy_mul_comm dyHalf, dy_mul_assoc]

private def kleinOp (g : Bool × Bool) : LinOp dyStarCommRing mat2Space :=
  match g with
  | (false, false) => idOp
  | (true, false) => flipOffDiagOp
  | (false, true) => swapDiagOp
  | (true, true) => compOp swapDiagOp flipOffDiagOp

private abbrev gnsMat2Klein : CovariantGNS dyStarCommRing mat2Alg (Bool × Bool) kleinGroup kleinAction where
  H := mat2Space
  pi := leftMulOp
  pi_add := fun A B X => mat2Alg.right_distrib A B X
  pi_mul := fun A B X => mat2Alg.mul_assoc A B X
  pi_one := fun X => mat2Alg.one_mul X
  pi_smul := fun c A X => mat2Alg.smul_mul_assoc c A X
  pi_star := fun _ _ => rfl
  omega := mOne
  omega_unit := mat2_omega_unit
  omega_cyclic := mat2_omega_cyclic
  U := kleinOp
  U_one := fun _ => rfl
  U_mul := fun g h X => by
    cases g with | mk g1 g2 => cases h with | mk h1 h2 =>
    cases g1 <;> cases g2 <;> cases h1 <;> cases h2 <;>
      simp [kleinGroup, kleinOp, compOp, idOp, flipOffDiagOp, swapDiagOp,
            flipOffDiag_invol, swapDiag_invol, swapDiag_flipOffDiag]
  U_unitary := fun g X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;>
      simp [kleinGroup, kleinOp, compOp, idOp, flipOffDiagOp, swapDiagOp, swapDiag_flipOffDiag]
  U_omega := fun g => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;>
      simp [kleinOp, compOp, idOp, flipOffDiagOp, swapDiagOp, flipOffDiag_one, swapDiag_one]
  covariant := fun g A X => by
    cases g with | mk g1 g2 =>
    cases g1 <;> cases g2 <;>
      simp [kleinAction, kleinAut, kleinFun, kleinOp, compOp, idOp, flipOffDiagOp, swapDiagOp,
            leftMulOp, flipOffDiag_mul, swapDiag_mul]
  E := scalarProjOp
  E_idem := fun X => by
    apply mat2_ext
    · exact dy_mul_half_add_self _
    · rfl
    · rfl
    · exact dy_mul_half_add_self _
  E_selfAdj := fun _ => rfl
  E_fixed_iff := fun X => by
    constructor
    · intro h g
      rw [← h]
      cases g with | mk g1 g2 =>
      cases g1 <;> cases g2
      · rfl
      · rfl
      · exact mat2_ext rfl dy_neg_zero dy_neg_zero rfl
      · exact mat2_ext rfl dy_neg_zero dy_neg_zero rfl
    · intro h
      have ht1 := h (true, false)
      have ht2 := h (false, true)
      have h12 : X.a12 = dyZero := dy_eq_zero_of_neg_eq_self (congrArg Mat2.a12 ht1)
      have h21 : X.a21 = dyZero := dy_eq_zero_of_neg_eq_self (congrArg Mat2.a21 ht1)
      have hdiag : X.a22 = X.a11 := congrArg Mat2.a11 ht2
      apply mat2_ext
      · change dyMul dyHalf (dyAdd X.a11 X.a22) = X.a11
        rw [hdiag, dy_mul_half_add_self]
      · exact h12.symm
      · exact h21.symm
      · change dyMul dyHalf (dyAdd X.a11 X.a22) = X.a22
        rw [hdiag, dy_mul_half_add_self]

private theorem witness4_props :
    HasFixedCyclic gnsMat2Klein ∧
    IsGErgodic gnsMat2Klein ∧
    IsGCentral gnsMat2Klein ∧
    IsGAbelian gnsMat2Klein ∧
    FixedCommutantAbelian gnsMat2Klein := by
  have hcyc : HasFixedCyclic gnsMat2Klein := by
    intro X hX
    refine ⟨X, ?_⟩
    change scalarProj (mMul X mOne) = X
    rw [mMul_one X]
    exact hX
  have herg : IsGErgodic gnsMat2Klein := by
    intro X hfix
    have hE : scalarProj X = X := (gnsMat2Klein.E_fixed_iff X).mpr hfix
    refine ⟨dyMul dyHalf (dyAdd X.a11 X.a22), ?_⟩
    have hgoal : scalarProj X = mSmul (dyMul dyHalf (dyAdd X.a11 X.a22)) mOne := by
      apply mat2_ext
      · exact (dy_mul_one _).symm
      · exact (dy_mul_zero _).symm
      · exact (dy_mul_zero _).symm
      · exact (dy_mul_one _).symm
    exact hE.symm.trans hgoal
  have hcen : IsGCentral gnsMat2Klein := isGErgodic_implies_isGCentral gnsMat2Klein herg
  have hfc : FixedCommutantAbelian gnsMat2Klein :=
    isGCentral_implies_fixedCommutantAbelian gnsMat2Klein hcen
  have hab : IsGAbelian gnsMat2Klein := by
    intro A B X
    change scalarProj (mMul A (scalarProj (mMul B (scalarProj X)))) =
           scalarProj (mMul B (scalarProj (mMul A (scalarProj X))))
    have hstep : ∀ (M Y : Mat2),
        scalarProj (mMul M (scalarProj Y)) =
        mSmul (dyMul dyHalf (dyAdd M.a11 M.a22)) (scalarProj Y) := by
      intro M Y
      apply mat2_ext
      · simp only [scalarProj, mMul, mSmul, dy_mul_zero, dy_add_zero, dy_zero_add]
        rw [← dy_right_distrib, dy_mul_assoc]
      · exact (dy_mul_zero _).symm
      · exact (dy_mul_zero _).symm
      · simp only [scalarProj, mMul, mSmul, dy_mul_zero, dy_add_zero, dy_zero_add]
        rw [← dy_right_distrib, dy_mul_assoc]
    rw [hstep A _, hstep B _, hstep B _, hstep A _,
        ← mMul_smul, ← mMul_smul, dy_mul_comm]
  exact ⟨hcyc, herg, hcen, hab, hfc⟩

/-!
## Section 4: Assembly of Main Theorem
-/

theorem main_proof : type_of% @OMA.S_mo_487908.main := by
  refine ⟨?_, ⟨dyStarCommRing, ?_, ?_, ?_, ?_⟩⟩
  · intro K A G grp tau S
    exact ⟨omega_separating S, fixedCommutant_comm_E S,
           isGErgodic_implies_isGCentral S,
           isGCentral_implies_fixedCommutantAbelian S,
           isGAbelian_implies_fixedCommutantAbelian S,
           fixedCommutantAbelian_implies_isGAbelian S⟩
  · exact ⟨mat2Alg, Unit, unitGroup, trivialAction mat2Alg, gnsMat2Trivial, witness1_props⟩
  · exact ⟨mat2Alg, Bool, boolGroup, z2Action, gnsMat2Z2, witness2_props⟩
  · exact ⟨diag2Alg, Unit, unitGroup, trivialAction diag2Alg, gnsDiag2Trivial, witness3_props⟩
  · exact ⟨mat2Alg, Bool × Bool, kleinGroup, kleinAction, gnsMat2Klein, witness4_props⟩

end OMA.P_mo_487908

theorem OMA.solution : type_of% @OMA.S_mo_487908.main :=
  OMA.P_mo_487908.main_proof
