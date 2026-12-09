import LevelWidth
import SealedThreeDown
import EightProfile
import MatchUpright
import EightUpOpposite
import FiveDownEdges

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem DownTriangle.capContact {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    (D : DownTriangle b S) (k : Fin 3) : UpperContact b k S (D.a k) := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have v (m) : D.v m ∈ S := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))
  refine ⟨fun x hx => (D.mem_iff _).mp hx k,_,v i,_,v j,?_,by simp [D.coords,ki],by simp [D.coords,kj]⟩
  intro e
  have h := congrArg (b.coord i) e
  simp [D.coords,ij] at h
  linarith [D.pos]

theorem at_most_one {n : ℕ} (F A : Finset (Fin n)) (hf : F.card=5) (ha : A.card≤6) (sub : F⊆A)
    {x y : Fin n} (hx : x∈A) (hy : y∈A) (xf : x∉F) (yf : y∉F) : x=y := by
  by_contra ne
  have h := Finset.card_le_card (show insert x (insert y F) ⊆ A from
    Finset.insert_subset hx (Finset.insert_subset hy sub))
  rw [Finset.card_insert_of_notMem (by simp [ne,xf]),Finset.card_insert_of_notMem yf,hf] at h
  omega

theorem sealed_six_up_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (corn : ∀ i, 0<t i ∧ t i<1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card≤6)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sealed : t i+t j=1) (larger : t j<t i)
    (W : ∀ e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}, DownTriangle b (T e.val))
    (G : SealedDownProfile (S:=fun e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} => T e.val) W t i j k)
    {p q : Fin n} (pn : p ∉ range f) (qn : q ∉ range f) (pq : p≠q)
    (P : UpTriangle b (T p)) (Q : UpTriangle b (T q))
    (pj : P.a j=0) (pw : P.g=1-t i-t k) (qj : Q.a j=t k) : False := by
  classical
  let D := W G.atA
  let w := D.g
  have hi : D.a i=t j := G.aCaps.1
  have hj : D.a j=w := G.aCaps.2.1
  have hp : 0<w := D.pos
  have lt : w<t j := G.aWidth
  have wk : w≠t k := by
    intro h
    obtain ⟨v,ev⟩ := D.translate_of_equal_width (W G.atC) (h.trans G.cCaps.2.2.2.symm)
    exact per G.atA.val G.atC.val (fun e => G.ac (Subtype.ext e)) v ev
  let F := insert p (insert q (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have cardF : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using pn),
      Finset.card_insert_of_notMem (by simpa using qn), Finset.card_image_of_injective _ f.injective]
    decide
  have Fclass {u} (uF : u∈F) : u=p ∨ u=q ∨ u∈range f := by simpa [F] using uF
  have Fsub : F⊆A := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Fclass hz with rfl|rfl|⟨a,rfl⟩
    · exact ⟨P⟩
    · exact ⟨Q⟩
    · exact ⟨C a⟩
  have out (u) (V : UpTriangle b (T u)) (vv : V.a j=w) : u∉F := by
    intro uf
    rcases Fclass uf with rfl | rfl | ⟨a,rfl⟩
    · linarith [V.lower_unique P j]
    · exact wk (vv.symm.trans ((V.lower_unique Q j).trans qj))
    · have ca : (C a).a j=(1-t a)*(if j=a then 1 else 0) := UpTriangle.castSet_a ..
      have m := V.lower_unique (C a) j
      by_cases ja : j=a
      · subst a; rw [ca,if_pos rfl,mul_one] at m; linarith
      · rw [ca,if_neg ja,mul_zero] at m; linarith
  have orient (z) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 z
  have cover := down_edge_covered shape cov dis orient D (k:=j) (Ne.symm ij) jk ik
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover (left_mem_segment ..))
  obtain ⟨U,uh⟩ := z.property
  have uh' : U.a j=w := uh.trans hj
  have uniqueU (l) (V : UpTriangle b (T l)) (vh : V.a j=w) : l=z.val :=
    at_most_one F A cardF num Fsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨V⟩⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨U⟩⟩) (out _ V vh) (out _ U uh')
  have upperAll (l : Fin n) (h : ¬ Nonempty (UpTriangle b (T l))) :
      ∃ a, UpperContact b j (T l) a := ⟨_,(W ⟨l,h⟩).capContact j⟩
  have upperOne (l : Fin n) (h : ¬ Nonempty (UpTriangle b (T l)))
      (con : UpperContact b j (T l) w) : l=G.atA.val := by
    let e := (⟨l,h⟩ : {z : Fin n // ¬Nonempty (UpTriangle b (T z))})
    have ce : (W e).a j=w := upperContact_unique ((W e).capContact j) con
    rcases G.exhaust e with h|h|h
    · exact congrArg Subtype.val h
    · rw [h,G.bCaps.2.1] at ce; linarith
    · rw [h,G.cCaps.2.1] at ce; exact (wk ce.symm).elim
  have uc : UpperContact b j (T G.atA.val) w := hj ▸ D.capContact j
  have face := match_upright_level b j hp (lt.trans (corn j).2.1) shape cov dis
    z.val G.atA.val U uh' uc uniqueU upperAll upperOne
  rw [← uh'] at face
  obtain ⟨low,high⟩ := base_widths U D ij (uh'.trans hj.symm) face
  have upos : 0<U.a i := by linarith
  obtain ⟨e,ce⟩ := up_opposite_exists b T side shape cov dis U upos
  have eh : (W e).a i=U.a i := upperContact_unique ((W e).capContact i) ce
  have emit : U.a i=t k := by
    rcases G.exhaust e with rfl|rfl|rfl
    · rw [G.aCaps.1] at eh; linarith [D.pos]
    · rw [G.bCaps.1] at eh; linarith [D.pos]
    · exact eh.symm.trans G.cCaps.1
  have gw : U.g=P.g := by linarith
  obtain ⟨v,ve⟩ := U.translate_of_equal_width P gw
  have xp : z.val≠p := fun e => out _ U uh' (by simp [F,e])
  exact per z.val p xp v ve

end TriLower
