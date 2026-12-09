import StrictSevenOwners
import BoundarySevenBalance
import SealedSixClass

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure StrictSevenSplitConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  s : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  S : UpTriangle b (T s)
  pr : p≠r
  qr : q≠r
  pc : P.a i=0 ∧ P.a j=t k ∧ P.a k=t j ∧ P.g=1-t j-t k
  qc : Q.a i=t k ∧ Q.a j=0 ∧ Q.a k=t i ∧ Q.g=1-t i-t k
  rc : R.a i=t j+S.g ∧ R.a j=t i ∧ R.a k=0
  sc : S.a i=t j ∧ S.a j=t i+R.g ∧ S.a k=0
  total : R.g+S.g=1-t i-t j
  exhaust : ∀ v, Nonempty (UpTriangle b (T v)) → v∈range f ∨ v=p ∨ v=q ∨ v=r ∨ v=s

theorem strict_seven_split_config {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (G : StrictSevenOwners b t f T) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ek : G.E.a k=0) : Nonempty (StrictSevenSplitConfig b t f T i j k) := by
  classical
  have ub := clipped_up_bounds res G.eout G.E
  have er := G.E.sum_lower
  rw [sum_at_three _ ij ik jk,ek] at er
  have ei : 0<G.E.a i := by linarith [(ub j).2,(corn j).1]
  have ej : 0<G.E.a j := by linarith [(ub i).2,(corn i).1]
  obtain ⟨pi,pk,pj,pw⟩ := G.dims i j k ij ik jk ei
  obtain ⟨qj,qk,qi,qw⟩ := G.dims j i k ij.symm jk ik ej
  have base : (G.U k).a k=0 := by
    obtain ⟨x,hx,_,_,zero,_,_⟩ := G.contact k
    have h := ((G.U k).mem_iff _).mp hx k
    exact le_antisymm (by linarith) (clipped_up_bounds res (G.p_out k) (G.U k) k).1
  have rest (v) (h : Nonempty (UpTriangle b (T v))) : v∈range f ∨ v=G.p i ∨ v=G.p j ∨ v=G.p k ∨ v=G.e := by
    rcases G.exhaust _ h with h|⟨l,rfl⟩|rfl
    · exact Or.inl h
    · have cases : l=i ∨ l=j ∨ l=k := by omega
      rcases cases with rfl|rfl|rfl <;> simp
    · simp
  have pne (l) : G.p l ≠ G.e := fun e => G.eother ⟨l,e⟩
  have sumw := boundary_seven_balance b t f T shape cov dis
    (fun l => ⟨(corn l).1,(corn l).2.1.le,(corn l).2.2⟩) (fun l => (corn l).2.1)
    (G.U i) (G.U j) (G.U k) G.E (G.p_out _) (G.p_out _) (G.p_out _) G.eout
    (G.p_inj.ne ij) (G.p_inj.ne ik) (G.p_inj.ne jk) (pne i) (pne j) (pne k) rest ik.symm jk.symm ij
  simp [pk,qk,(corn i).1.ne',(corn j).1.ne',base,ek] at sumw
  let R := G.U k
  have rc := boundary_interval_geometry R ik.symm jk.symm ij (clipped_up_bounds res (G.p_out k) R) base
  have sc := boundary_interval_geometry G.E ik.symm jk.symm ij ub ek
  have ap := lower_max_sum R G.E (dis _ _ (pne k))
  rw [sum_at_three _ ij ik jk,base,ek,max_self,add_zero,rc.2.2,sc.2.2] at ap
  rcases boundary_split_numeric rc.1 sc.1 rc.2.1 sc.2.1 R.pos G.E.pos
    (by linarith : R.g+G.E.g=(1-t j)-t i) ap with h|h
  · refine ⟨⟨G.p i,G.p j,G.p k,G.e,G.U i,G.U j,R,G.E,G.p_inj.ne ik,G.p_inj.ne jk,
      ⟨pi,pj,pk,pw⟩,⟨qi,qj,qk,qw⟩,⟨?_,h.1,base⟩,⟨?_,h.2.1,ek⟩,sumw,rest⟩⟩ <;> linarith
  · refine ⟨⟨G.p i,G.p j,G.e,G.p k,G.U i,G.U j,G.E,R,pne i,pne j,
      ⟨pi,pj,pk,pw⟩,⟨qi,qj,qk,qw⟩,⟨?_,h.1,ek⟩,⟨?_,h.2.1,base⟩,by linarith,?_⟩⟩
    · linarith
    · linarith
    · intro v hv; have hh := rest v hv; tauto

end TriLower
