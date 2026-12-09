import SevenFourBalance
import TwoInteriorObstruction
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem sealed_two_interior_four_down_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun p=>p+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1)
    (G : SealedTwoInteriorConfig b t f T i j k)
    (card : Fintype.card {z : Fin n // ¬Nonempty (UpTriangle b (T z))}=4) : False := by
  classical
  let E := {z : Fin n // ¬Nonempty (UpTriangle b (T z))}
  have sub (z : Fin n) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  let W (d : E) := Classical.choice ((ori d.val).resolve_left d.property)
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have corn' (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have hit (u v) (h : u≠v) : ∃ d : E,cutPoint b t u v ∈ T d.val := by
    obtain ⟨d,hd,pt⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn' u v h
    exact ⟨⟨d,hd⟩,pt⟩
  obtain ⟨F⟩ := four_sealed_down card b t (fun e : E => T e.val) W (fun e => sub e.val) hit ij ik jk ba cb sealed
  have bal := seven_four_level_balance b t f T side shape cov dis (fun l => ⟨(corn l).1,(corn l).2.2⟩) G W F.A F.B F.C F.H
    F.ab F.ac F.ah F.bc F.bh F.ch F.all
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  obtain ⟨ai,aj,ak⟩ := F.aCaps
  obtain ⟨bi,bj,bk⟩ := F.bCaps
  obtain ⟨ci,cj,ck⟩ := F.cCaps
  have p : G.P.g=t j-t k := by linarith
  have q : G.Q.g=t i-t k := by linarith
  have I : 1-t i=t j := by linarith
  have J : 1-t j=t i := by linarith
  apply sealed_two_numeric_obstruction b t f T side shape cov dis per corn' res ij ik jk ba cb sealed G W F
  · intro l h; simpa [levelWidth,I,pi,qi,p,q,ai,bi,ci,h.ne] using bal i l h
  · intro l h; simpa [levelWidth,J,pj,qj,p,q,aj,bj,cj,h.ne] using bal j l h
  · intro l h; simpa [levelWidth,pk,qk,p,q,ak,bk,ck] using bal k l h

end TriLower
