import TenStrictConfig
import SixUprightsRequired
import GlobalSealedDown

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem source_on_strict_side {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : AnyStrictBoundaryConfig b t f T)
    (corn : ∀ m, 0<t m ∧ t m≤1 ∧ T (f m)=homothety (b m) (t m) '' convexHull ℝ (range b))
    {m u v : Fin 3} (mu : m≠u) (mv : m≠v) (uv : u≠v) {e : Fin n} (U : UpTriangle b (T e))
    (pos : 0<U.a m) :
    (e=f m ∧ U.a m=1-t m) ∨ (e=G.p u ∧ U.a m=t v) ∨ (e=G.p v ∧ U.a m=t u) := by
  rcases G.exhaust e ⟨U⟩ with ⟨l,rfl⟩|⟨l,rfl⟩
  · let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
    have ca : C.a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
    have e := U.lower_unique C m
    by_cases ml : m=l
    · subst l; exact Or.inl ⟨rfl,by simpa [ca] using e⟩
    · simp [ca,ml] at e; linarith
  · have e := U.lower_unique (G.U l) m
    have alt : l=m ∨ l=u ∨ l=v := by omega
    rcases alt with h|h|h <;> subst l
    · have z := (G.dims m u v mu mv uv).1; linarith
    · exact Or.inr (Or.inl ⟨rfl,e.trans (G.dims u v m uv mu.symm mv.symm).2.1⟩)
    · exact Or.inr (Or.inr ⟨rfl,e.trans (G.dims v u m uv.symm mv.symm mu.symm).2.1⟩)

/-- Six upright triangles cannot fill three strict boundary gaps in a perfect dissection,
independently of the number of inverted tiles. -/
theorem strict_six_uprights_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l,T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (card : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card≤6) : False := by
  classical
  obtain ⟨G⟩ := any_strict_boundary_config b t f T side shape cov dis per corn unique hL sides strict card
  obtain ⟨inj,small,_⟩ := corner_scales b T f t dis per corn
  have rank : ∃ i j k : Fin 3, t i<t j ∧ t j<t k := by
    have n01 := inj.ne (show (0:Fin 3)≠1 by decide)
    have n12 := inj.ne (show (1:Fin 3)≠2 by decide)
    have n02 := inj.ne (show (0:Fin 3)≠2 by decide)
    rcases lt_or_gt_of_ne n01 with h|h <;> rcases lt_or_gt_of_ne n12 with g|g <;>
      rcases lt_or_gt_of_ne n02 with e|e <;>
      first | exact ⟨0,1,2,by linarith,by linarith⟩ | exact ⟨0,2,1,by linarith,by linarith⟩
            | exact ⟨1,0,2,by linarith,by linarith⟩ | exact ⟨1,2,0,by linarith,by linarith⟩
            | exact ⟨2,0,1,by linarith,by linarith⟩ | exact ⟨2,1,0,by linarith,by linarith⟩
  obtain ⟨i,j,k,lessIJ,lessJK⟩ := rank
  have ij : i≠j := fun h => lessIJ.ne (congrArg t h)
  have jk : j≠k := fun h => lessJK.ne (congrArg t h)
  have ik : i≠k := fun h => (lessIJ.trans lessJK).ne (congrArg t h)
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨d,nu,hx⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
    (fun a => ⟨(corn a).1,small a,(corn a).2.2⟩) i k ik
  obtain ⟨D⟩ := (ori d).resolve_left nu
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  obtain ⟨jcap,caps⟩ := D.boundary_caps sub hx (show b.coord j (cutPoint b t i k)=0 by simp [cut_coord,ij.symm,jk])
  have dc : D.a k=t i := by simpa [cut_coord,ik.symm] using caps k jk.symm
  have dg : D.g=t i := by
    have wle := (D.width_le_cap sub k).trans_eq dc
    have cover := down_edge_covered shape cov dis ori D ij.symm jk ik
    obtain ⟨z,_⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
    obtain ⟨V,vh⟩ := z.property
    have pos : 0<V.a j := by rw [vh,jcap]; exact D.pos
    rcases source_on_strict_side G corn ij.symm jk ik V pos with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
      linarith [strict i j ij]
  have cover := down_edge_covered shape cov dis ori D ik.symm jk.symm ij
  have entire {x : Plane} (h : x∈segment ℝ (D.v i) (D.v j)) : x∈T (G.p j) := by
    obtain ⟨z,hm⟩ := mem_iUnion.mp (cover h)
    obtain ⟨U,uh⟩ := z.property
    have eq : U.a k=t i := uh.trans dc
    rcases source_on_strict_side G corn ik.symm jk.symm ij U (eq ▸ (corn i).1)
      with ⟨_,hh⟩ | ⟨_,hh⟩ | ⟨e,_⟩
    · exfalso; linarith [strict i k ik]
    · exfalso; linarith
    · exact e ▸ hm
  have L := ((G.U j).mem_iff _).1 (entire (left_mem_segment ℝ _ _)) i
  have H := (G.U j).upper_bound i _ (entire (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at L
  rw [D.coords,if_neg ij] at H
  have le : t i ≤ (G.U j).g := by linarith
  have gap : t i < (G.U j).g := by
    apply lt_of_le_of_ne le
    intro e
    let C := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
    have w : C.g=t i := UpTriangle.castSet_g ..
    obtain ⟨v,hv⟩ := C.translate_of_equal_width (G.U j) (w.trans e)
    exact per _ _ (fun he => G.p_out j ⟨i,he⟩) v hv
  have low := lower_max_sum (G.U j) (G.U k) (dis _ _ (G.p_inj.ne jk))
  have I := G.dims j i k ij.symm jk ik
  have K := G.dims k i j ik.symm jk.symm ij
  rw [sum_at_three _ ij ik jk,I.1,I.2.1,I.2.2.1,K.1,K.2.1,K.2.2.1] at low
  rw [max_eq_left lessJK.le,max_eq_right (corn i).1.le,max_eq_left (corn i).1.le] at low
  linarith [I.2.2.2]

end TriLower
