import LocalDownWidth
import SealedInteriorSides
import GlobalSealedDown

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- With six upright tiles, the first and last cuts on the two open sides already
exclude the remaining strictly interior upright. -/
theorem all_interior_six_constraints_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sat : t i+t j=1)
    (G : SealedInteriorConfig b t f T i j k)
    (i_ab : G.U.a i+G.U.g=t j) (k_ab : G.U.a k≤t j) (j_ab : G.U.a k<t j → G.U.a j+G.U.g=t i) :
    False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  have neq {a c : Fin n} (ac : a≠c) (A : UpTriangle b (T a)) (B : UpTriangle b (T c)) : A.g≠B.g := by
    intro e
    obtain ⟨v,hv⟩ := A.translate_of_equal_width B e
    exact per _ _ ac v hv
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have cp := (corn k).1
  have ub {v} (out : v∉range f) (V : UpTriangle b (T v)) (l) : V.a l+V.g≤1-t l := by
    have vm := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have h : V.v l∈clipped b t := res ▸ mem_iUnion.mpr ⟨⟨v,out⟩,vm⟩
    simpa [V.coords] using (h l).2
  obtain ⟨xnc,ync⟩ := sealed_interior_unique_sides b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G
  have gr : 1 ≤ max (G.P.a i) (G.Q.a i)+max (G.P.a j) (G.Q.a j)+max (G.P.a k) (G.Q.a k) :=
    by have o := lower_max_sum G.P G.Q (dis _ _ G.pq); rwa [sum_at_three _ ij ik jk] at o
  rw [pi,pj,pk,qi,qj,qk,max_eq_left cp.le,max_eq_right cp.le,max_eq_left ba.le] at gr
  have psmall : G.P.g<t k := by
    apply lt_of_le_of_ne (by linarith)
    intro e
    exact neq (fun h => G.pout ⟨k,h.symm⟩) G.P (C k) (e.trans (cg k).symm)
  let nodes : Fin 6→Fin n := ![f i,f j,f k,G.p,G.q,G.e]
  let Hx : Fin 6→ℝ := ![t j,0,0,t k,0,G.U.a i]
  let Hy : Fin 6→ℝ := ![0,t i,0,0,t k,G.U.a j]
  let Hz : Fin 6→ℝ := ![0,0,1-t k,t i,t j,G.U.a k]
  have tags (v) (V : UpTriangle b (T v)) :
      ∃ r : Fin 6, v=nodes r ∧ V.a i=Hx r ∧ V.a j=Hy r ∧ V.a k=Hz r := by
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl
    · have a (m) := (V.lower_unique (C l) m).trans (ca l m)
      have cl : l=i ∨ l=j ∨ l=k := by omega
      rcases cl with h|h|h <;> subst l
      · exact ⟨0,rfl,by simpa [Hx,sat,show 1-t i=t j by linarith] using a i,
          by simpa [Hy,ij.symm] using a j,by simpa [Hz,ik.symm] using a k⟩
      · exact ⟨1,rfl,by simpa [Hx,ij] using a i,by simpa [Hy,show 1-t j=t i by linarith] using a j,
          by simpa [Hz,jk.symm] using a k⟩
      · exact ⟨2,rfl,by simpa [Hx,ik] using a i,by simpa [Hy,jk] using a j,by simpa [Hz] using a k⟩
    · exact ⟨3,rfl,(V.lower_unique G.P i).trans pi,(V.lower_unique G.P j).trans pj,(V.lower_unique G.P k).trans pk⟩
    · exact ⟨4,rfl,(V.lower_unique G.Q i).trans qi,(V.lower_unique G.Q j).trans qj,(V.lower_unique G.Q k).trans qk⟩
    · exact ⟨5,rfl,V.lower_unique G.U i,V.lower_unique G.U j,V.lower_unique G.U k⟩
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  have cut {r s : Fin 3} (rs : r≠s) : ∃ d, ∃ D : DownTriangle b (T d), cutPoint b t r s ∈T d := by
    obtain ⟨d,nu,h⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn r s rs
    exact ⟨d,(ori d).resolve_left nu |>.some,h⟩
  have sub (d): T d⊆convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  -- At the cut next to C on BC, the inverted width cannot equal C's corner scale.
  obtain ⟨d,D,cd⟩ := cut jk.symm
  obtain ⟨dx,dc⟩ := D.boundary_caps (sub d) cd (show b.coord i (cutPoint b t k j)=0 by simp [cut_coord,ik,ij])
  have dy : D.a j=t k := by simpa [cut_coord,jk] using dc j ij.symm
  have wle := (D.width_le_cap (sub d) j).trans_eq dy
  have wlt : D.g<t k := by
    apply lt_of_le_of_ne wle
    intro h
    have bound := sole_supplier_bounds_width shape cov dis ori D G.P i (by
      intro v V hl
      obtain ⟨r,eq,rh,_,_⟩ := tags v V
      fin_cases r <;> simp [nodes,Hx] at eq rh <;> first | exact eq | (exfalso; linarith only [hl,rh,dx,h,cp,cb]) | exact (xnc (by linarith only [hl,rh,dx,h])).elim)
    linarith
  obtain ⟨u,U,du⟩ := some_supplier_at_cap shape cov dis ori D i
  have onlyE (v) (V : UpTriangle b (T v)) (vh : V.a i=D.a i) : v=G.e ∧ V.a i=G.U.a i := by
    obtain ⟨r,eq,rh,_,_⟩ := tags v V
    fin_cases r <;> simp [nodes,Hx] at eq rh <;> first | exact ⟨eq,rh⟩ | (exfalso; linarith only [vh,rh,dx,wlt,D.pos,cb])
  have xeq := (onlyE u U du).2
  have XE := sole_supplier_bounds_width shape cov dis ori D G.U i (fun v V h => (onlyE v V h).1)
  have xlt : G.U.a i<t k := by linarith
  have xwidth : G.U.a i≤G.U.g := by linarith
  -- On AC the cut next to A has cap a; the single gap owner spans that level.
  obtain ⟨z,Z,hit⟩ := cut ik
  obtain ⟨zy,zc⟩ := Z.boundary_caps (sub z) hit (show b.coord j (cutPoint b t i k)=0 by simp [cut_coord,ij.symm,jk])
  have zcap : Z.a k=t i := by simpa [cut_coord,ik.symm] using zc k jk.symm
  have zp := sole_supplier_bounds_width shape cov dis ori Z G.P k (by
    intro v V vh
    obtain ⟨r,eq,_,_,rh⟩ := tags v V
    fin_cases r <;> simp [nodes,Hz] at eq rh <;> first | exact eq | (exfalso; linarith only [vh,rh,zcap,sat,ba,cb,k_ab,cp]))
  obtain ⟨v,V,vh⟩ := some_supplier_at_cap shape cov dis ori Z j
  obtain ⟨r,_,_,rh,_⟩ := tags v V
  have yz : G.U.a j=Z.g := by fin_cases r <;> simp [Hy] at rh <;> linarith only [rh,vh,zy,zp,psmall,ba,cb,Z.pos]
  have ylt : G.U.a j<t k := by linarith
  have lp := lower_max_sum G.U G.P (dis _ _ G.pe.symm)
  have lq := lower_max_sum G.U G.Q (dis _ _ G.qe.symm)
  rw [sum_at_three _ ij ik jk,pi,pj,pk,max_eq_right xlt.le,max_eq_left (G.inward j).le,
    max_eq_right (le_trans k_ab ba.le)] at lp
  rw [sum_at_three _ ij ik jk,qi,qj,qk,max_eq_left (G.inward i).le,max_eq_right ylt.le,max_eq_right k_ab] at lq
  have y : G.U.a j=t j-t k := by linarith
  have x : t i-t k≤G.U.a i := by linarith
  have base : G.U.a k=t j := by
    apply k_ab.antisymm
    by_contra! h
    have je := j_ab h
    linarith
  have su := G.U.sum_lower
  rw [sum_at_three _ ij ik jk] at su
  have eqq : G.U.g=G.Q.g := by
    have hi := ub G.eout G.U k
    linarith
  exact neq (Ne.symm G.qe) G.U G.Q eqq

theorem sealed_interior_six_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sat : t i+t j=1)
    (G : SealedInteriorConfig b t f T i j k)
    : False := by
  obtain ⟨hi,hk,hj⟩ := sealed_interior_ab_constraints b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G
  exact all_interior_six_constraints_impossible b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G hi hk hj

end TriLower
