import SealedSixOwners
import TwoInteriorFaces
import TwoInteriorArithmetic
import FourSealedDown

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sealed_two_numeric_obstruction {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun p=>p+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1)
    (G : SealedTwoInteriorConfig b t f T i j k)
    (W : ∀ d : {z : Fin n // ¬Nonempty (UpTriangle b (T z))},DownTriangle b (T d.val))
    (F : FourSealedDown W t i j k)
    (ix : ∀ l,0<l →
      levelWidth (t j) (t i) l + levelWidth (t k) (t j-t k) l +
      levelWidth (G.U.a i) G.U.g l + levelWidth (G.R.a i) G.R.g l =
      levelWidth (t j) (W F.A).g l + levelWidth (W F.B).g (W F.B).g l +
      levelWidth (t k) (W F.C).g l + levelWidth ((W F.H).a i) (W F.H).g l)
    (jy : ∀ l,0<l →
      levelWidth (t i) (t j) l + levelWidth (t k) (t i-t k) l +
      levelWidth (G.U.a j) G.U.g l + levelWidth (G.R.a j) G.R.g l =
      levelWidth (W F.A).g (W F.A).g l + levelWidth (t i) (W F.B).g l +
      levelWidth (W F.C).g (W F.C).g l + levelWidth ((W F.H).a j) (W F.H).g l)
    (kz : ∀ l,0<l →
      levelWidth (1-t k) (t k) l + levelWidth (t i) (t j-t k) l + levelWidth (t j) (t i-t k) l +
      levelWidth (G.U.a k) G.U.g l + levelWidth (G.R.a k) G.R.g l =
      levelWidth (t i) (W F.A).g l + levelWidth (t j) (W F.B).g l +
      levelWidth (1-t k) (W F.C).g l + levelWidth ((W F.H).a k) (W F.H).g l) : False := by
  classical
  have sub (z : Fin n) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have un {u v : Fin n} (ne : u≠v) (P : UpTriangle b (T u)) (Q : UpTriangle b (T v)) : P.g≠Q.g := by
    intro eq; obtain ⟨w,he⟩ := P.translate_of_equal_width Q eq; exact per u v ne w he
  have dn {u v : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}} (ne : u≠v) : (W u).g≠(W v).g := by
    intro eq; obtain ⟨w,he⟩ := (W u).translate_of_equal_width (W v) eq; exact per _ _ (fun h => ne (Subtype.ext h)) w he
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  have ub (l) := (clipped_up_bounds res G.eout G.U l).2
  have rb (l) := (clipped_up_bounds res G.rout G.R l).2
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have pp : G.P.g=t j-t k := by linarith
  have qq : G.Q.g=t i-t k := by linarith
  have wpc := un (u:=G.p) (v:=f k) (fun h => G.pout ⟨k,h.symm⟩) G.P (C k)
  have wqb := un (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q (C j)
  rw [pp,cg] at wpc
  rw [qq,cg] at wqb
  have pqm := lower_max_sum G.P G.Q (dis _ _ G.pq)
  rw [sum_at_three _ ij ik jk] at pqm
  simp only [pi,pj,pk,qi,qj,qk,max_eq_left (corn k).1.le,max_eq_right (corn k).1.le,
    max_eq_left ba.le] at pqm
  have psmall : t j-t k<t k := lt_of_le_of_ne (by linarith) wpc
  have qsmall : t i-t k<t j := lt_of_le_of_ne (by linarith [(clipped_up_bounds res G.qout G.Q i).2]) wqb
  obtain ⟨ai,aj,ak⟩ := F.aCaps
  obtain ⟨bi,bj,bk⟩ := F.bCaps
  obtain ⟨ci,cj,ck⟩ := F.cCaps
  obtain ⟨d,D,di,dj,dk,uz,ux,uy⟩ := G.witness
  let d0 : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} := ⟨d,D.not_upright⟩
  obtain ⟨da,dg⟩ := same_down_parameters (W d0) D
  have wi : (W d0).a i=t j := da ▸ di
  have wj : (W d0).a j=t i := da ▸ dj
  have wk : (W d0).a k=(W d0).g := by rw [da,dg,dk]
  have wz : G.U.a k=(W d0).g := uz.trans dg.symm
  have ab : ((W F.B).g=t j ∧ G.U.a k=t j) ∨
      ((W F.H).a i=t j ∧ (W F.H).a j=t i ∧ (W F.H).a k=(W F.H).g ∧ G.U.a k=(W F.H).g) := by
    rcases F.all d0 with dh|dh|dh|dh
    · rw [dh] at wi wj wk wz
      have cap := (W F.A).width_le_cap (sub _) i
      exfalso; linarith
    · rw [dh] at wi wj wk wz
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [dh] at wi wj wk wz; exfalso; linarith
    · rw [dh] at wi wj wk wz; exact Or.inr ⟨wi,wj,wk,wz⟩
  have ep := un G.pe.symm G.U G.P
  have rp := un G.pr.symm G.R G.P
  have eq := un G.qe.symm G.U G.Q
  have rq := un G.qr.symm G.R G.Q
  rw [pp] at ep rp
  rw [qq] at eq rq
  apply twoInteriorProfile_impossible
  refine { a := t i, b := t j, c := t k, v := (W F.A).g, u := (W F.B).g, w := (W F.C).g,
           h := (W F.H).g, m := (W F.H).a i, n := (W F.H).a j, s := (W F.H).a k,
           e := G.U.g, f := G.R.g, x := G.U.a i, y := G.U.a j, z := G.U.a k,
           X := G.R.a i, Y := G.R.a j, Z := G.R.a k, sealed := sealed, ba := ba, cb := cb,
           pos := ⟨(corn k).1,(W F.A).pos,(W F.B).pos,(W F.C).pos,(W F.H).pos,G.U.pos,G.R.pos⟩,
           caps := ⟨bk ▸ (W F.B).width_le_cap (sub _) k,ci ▸ (W F.C).width_le_cap (sub _) i,
             (W F.H).width_le_cap (sub _) i,(W F.H).width_le_cap (sub _) j,(W F.H).width_le_cap (sub _) k⟩,
           order := ⟨psmall,by linarith⟩,
           xlims := ⟨G.inward i,by linarith [ub i,G.U.pos],G.rinward i,by linarith [rb i,G.R.pos]⟩,
           ylims := ⟨G.inward j,by linarith [ub j,G.U.pos],G.rinward j,by linarith [rb j,G.R.pos]⟩,
           zlims := ⟨G.inward k,by linarith [ub k,G.U.pos],G.rinward k,by linarith [rb k,G.R.pos]⟩,
           une := ⟨dn F.ab,dn F.ac,dn F.ah,dn F.bc,dn F.bh,dn F.ch⟩,
           upne := ⟨ep,rp,rq,eq,un G.er G.U G.R⟩,cornerAB := ab,cornerC := F.cornerC,
           witness := ⟨ux,by linarith⟩,ix := ix,jy := jy,kz := kz,full := ?_ }
  intro mx _ rx eh
  apply sole_supplier_caps shape cov dis ori (W F.H) G.U ij ik jk _ eh
  intro z V vz
  apply two_interior_only_x_level G corn sealed (by linarith [G.U.pos]) (fun h => ep (by linarith)) rx z V
  exact vz.trans mx

end TriLower
