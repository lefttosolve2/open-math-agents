import NineMiddle
import SealedGapOwners

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem lower_max_sum {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (V : UpTriangle b T) (hd : Disjoint (interior S) (interior T)) :
    1 ≤ ∑ i, max (U.a i) (V.a i) := by
  by_contra! lt
  let m i := max (U.a i) (V.a i)
  let w i := m i + (1-∑ j,m j)/3
  have hw : ∑ i,w i=1 := by simp [w,Finset.sum_add_distrib]; ring
  let p := Finset.univ.affineCombination ℝ b w
  have h (i) : m i < b.coord i p := by
    rw [show b.coord i p=w i from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
    change m i < m i + (1 - ∑ j,max (U.a j) (V.a j))/3
    linarith
  exact disjoint_left.mp hd (U.interior_of_lt (fun i => lt_of_le_of_lt (le_max_left _ _) (h i)))
    (V.interior_of_lt (fun i => lt_of_le_of_lt (le_max_right _ _) (h i)))

theorem sum_at_three (w : Fin 3 → ℝ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ a,w a = w i+w j+w k := by
  have set : (Finset.univ : Finset (Fin 3))={i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  rw [set]; simp [ij,ik,jk]; ring

private theorem extra_vector {a b c w x y z : ℝ} (ba : b<a) (_cb : c<b) (cp : 0<c)
    (xb : x<b) (ya : y<a) (zc : z<1-c) (xz : b≤x+z) (s : x+y+z<1)
    (xyz : x=0 ∨ x=b ∨ x=c) (yy : y=0 ∨ y=w ∨ y=a ∨ y=c)
    (zz : z=0 ∨ z=a ∨ z=b ∨ z=1-c) (yx : 0≤y)
    (pp : 1 ≤ max x c+max y 0+max z a) (qq : 1 ≤ max x 0+max y c+max z b)
    (ac : a+c<1) :
    x=c ∧ y=w ∧ z=b := by
  have X : x=c := by
    rcases xyz with hx|hx|hx
    · rw [hx,max_self] at qq
      have bz : b≤z := by linarith
      rw [max_eq_left bz] at qq
      rcases le_total y c with yc | cy
      · rw [max_eq_right yc] at qq; linarith
      · rw [max_eq_left cy] at qq; linarith
    · linarith
    · exact hx
  have Z : z=b := by
    rcases zz with h|h|h|h
    · linarith
    · rw [X,h,max_self,max_self,max_eq_left yx] at pp; linarith
    · exact h
    · linarith
  have Y : y=w := by
    rcases yy with h|h|h|h
    · rw [X,h,Z,max_self,max_self,max_eq_right ba.le] at pp; linarith
    · exact h
    · linarith
    · rw [X,h,Z,max_self,max_self,max_eq_left cp.le] at qq; linarith
  exact ⟨X,Y,Z⟩

/-- When a pair of corners fills its common outer side, three inverted tiles cannot suffice,
regardless of how many upright tiles the dissection has. -/
theorem sealed_three_inverted_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (pair : ∀ i j, i≠j → t i+t j≤1)
    (card : Fintype.card {z : Fin n // ¬Nonempty (UpTriangle b (T z))}=3)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (sat : t i+t j=1)
    (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1) : False := by
  classical
  obtain ⟨W,⟨G⟩⟩ := tiling_sealed_three_down b t f T side shape cov dis per corn card i j k ij ik jk sat larger gik gjk
  obtain ⟨p,q,P,Q,pn,qn,pq,pc,qc⟩ := sealed_three_gap_owners b t f T side shape cov dis corn
    i j k ij ik jk sat larger gik gjk W G
  let F := insert p (insert q (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have fcard : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using pn),
      Finset.card_insert_of_notMem (by simpa using qn), Finset.card_image_of_injective _ f.injective]
    decide
  have res := clipped_eq_residual b t f T side shape cov dis (fun h => ⟨(corn h).1,(corn h).2.1.le,(corn h).2.2⟩)
    (fun h => (corn h).2.1) pair
  have levels {u : Fin n} (U : UpTriangle b (T u)) (a : Fin 3) (h : U.a a > 0) :
      ∃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, U.a a=(W d).a a := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis U h
    exact ⟨d,upperContact_unique h ((W d).capContact a)⟩
  have frame {u : Fin n} (U : UpTriangle b (T u)) (uf : u ∉ F) :
      U.a i=t k ∧ U.a j=(W G.atA).g ∧ U.a k=t j := by
    have out : u∉range f := fun h => uf (by obtain ⟨r,hr⟩ := h; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)))
    have np : u≠p := fun e => uf (by simp [F,e])
    have nq : u≠q := fun e => uf (by simp [F,e])
    have v (m : Fin 3) : U.v m∈clipped b t := by
      rw [res]
      exact mem_iUnion.mpr ⟨⟨u,out⟩,(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))⟩
    have nonneg (a : Fin 3) : 0≤U.a a := by
      obtain ⟨m,ma⟩ := exists_ne a
      simpa [U.coords,Ne.symm ma] using ((v m) a).1
    have bound (a : Fin 3) : U.a a+U.g≤1-t a := by simpa [U.coords] using ((v a) a).2
    have strict (a : Fin 3) : U.a a<1-t a := by linarith [bound a,U.pos]
    have su := U.sum_lower
    rw [sum_at_three _ ij ik jk] at su
    have lX : U.a i=0 ∨ U.a i=t j ∨ U.a i=t k := by
      rcases (nonneg i).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U i h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.1))
      · exact Or.inr (Or.inl (e.trans G.bCaps.1))
      · exact Or.inr (Or.inr (e.trans G.cCaps.1))
    have lY : U.a j=0 ∨ U.a j=(W G.atA).g ∨ U.a j=t i ∨ U.a j=t k := by
      rcases (nonneg j).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U j h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.2.1))
      · exact Or.inr (Or.inr (Or.inl (e.trans G.bCaps.2.1)))
      · exact Or.inr (Or.inr (Or.inr (e.trans G.cCaps.2.1)))
    have lZ : U.a k=0 ∨ U.a k=t i ∨ U.a k=t j ∨ U.a k=1-t k := by
      rcases (nonneg k).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U k h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.2.2))
      · exact Or.inr (Or.inr (Or.inl (e.trans G.bCaps.2.2.1)))
      · exact Or.inr (Or.inr (Or.inr (e.trans G.cCaps.2.2.1)))
    have pp := lower_max_sum U P (dis _ _ np)
    have qq := lower_max_sum U Q (dis _ _ nq)
    rw [sum_at_three _ ij ik jk,pc.1,pc.2.1,pc.2.2.1] at pp
    rw [sum_at_three _ ij ik jk,qc.1,qc.2.1,qc.2.2.1] at qq
    exact extra_vector larger (by linarith) (corn k).1 (by linarith [strict i]) (by linarith [strict j])
      (strict k) (by linarith [bound j]) (by linarith [U.pos]) lX lY lZ (nonneg j) pp qq gik
  have one : (↑(A \ F) : Set (Fin n)).Subsingleton := by
    intro x hx y hy
    obtain ⟨xa,nx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨ya,ny⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨X⟩ := (Finset.mem_filter.mp xa).2
    obtain ⟨Y⟩ := (Finset.mem_filter.mp ya).2
    have xs := frame X nx
    have ys := frame Y ny
    have lower (m) : X.a m=Y.a m := by
      have e : m=i ∨ m=j ∨ m=k := by omega
      rcases e with e|e|e <;> subst m <;> grind
    have gX := X.sum_lower
    have gY := Y.sum_lower
    simp_rw [lower] at gX
    have eq : X.g=Y.g := by linarith
    by_contra ne
    obtain ⟨v,h⟩ := X.translate_of_equal_width Y eq
    exact per x y ne v h
  have num : A.card≤6 := by
    have h := Finset.card_le_one.mpr (fun x hx y hy => one hx hy)
    have l := Finset.card_sdiff_add_card_inter A F
    have bound := Finset.card_le_card (show A ∩ F ⊆ F from Finset.inter_subset_right)
    omega
  exact sealed_six_up_impossible b t f T side shape cov dis per corn num ij ik jk sat larger W G
    pn qn pq P Q pc.1 pc.2.2.2 qc.2.2.1

end TriLower
