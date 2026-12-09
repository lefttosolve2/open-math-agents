import SealedSplitConfig
import NarrowUprights

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem equal_width {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U V : UpTriangle b T) : U.g=V.g := by
  have h := U.sum_lower
  simp_rw [U.lower_unique V] at h
  linarith [V.sum_lower]

theorem sealed_split_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l,T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (inj : Function.Injective t) (pair : ∀ i j, i≠j → t i+t j≤1)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sat : t i+t j=1) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSplitConfig b t f T i j k) : False := by
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨d,nu,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  obtain ⟨D⟩ := (ori d).resolve_left nu
  have touch : FaceTouch b (T d) k := ⟨_,hd,by simp [cut_coord,ik.symm,jk.symm]⟩
  let C (x) := (UpTriangle.corner b x (t x) (corn x).1).castSet (corn x).2.2.symm
  have ca (x u) : (C x).a u=(1-t x)*(if u=x then 1 else 0) := UpTriangle.castSet_a ..
  have cg (x) : (C x).g=t x := UpTriangle.castSet_g ..
  have res := clipped_eq_residual b t f T side shape cov dis (fun l => ⟨(corn l).1,(corn l).2.1.le,(corn l).2.2⟩)
    (fun l => (corn l).2.1) pair
  have bound {z : Fin n} (nz : z∉range f) (U : UpTriangle b (T z)) (l : Fin 3) : U.a l+U.g≤1-t l := by
    have vm := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have clippedM : U.v l∈clipped b t := res ▸ mem_iUnion.mpr ⟨⟨z,nz⟩,vm⟩
    simpa [U.coords] using (clippedM l).2
  have pWidth : G.P.g<t i := by
    apply lt_of_le_of_ne
    · have h := bound G.p_out G.P j; rw [G.p_side] at h; linarith
    · intro h
      obtain ⟨v,vh⟩ := G.P.translate_of_equal_width (C i) (h.trans (cg _).symm)
      exact per G.p _ (fun e => G.p_out ⟨_,e.symm⟩) v vh
  have qWidth : G.Q.g<t j := by
    apply lt_of_le_of_ne
    · have h := bound G.q_out G.Q i; rw [G.q_side] at h; linarith
    · intro h
      obtain ⟨v,vh⟩ := G.Q.translate_of_equal_width (C j) (h.trans (cg _).symm)
      exact per G.q _ (fun e => G.q_out ⟨_,e.symm⟩) v vh
  have rWidth : G.R.g<t j+G.Q.g := by
    have h := bound G.r_out G.R i; rw [G.r_side] at h; linarith [G.Q.pos]
  have separate : t i≠t j+G.Q.g := by
    intro h
    have gw : G.P.g=G.R.g := by linarith [G.r_end,G.r_base,G.p_width]
    obtain ⟨v,hv⟩ := G.P.translate_of_equal_width G.R gw
    exact per _ _ G.pr v hv
  let z : Fin 4→Fin n := ![f k,G.p,G.q,G.r]
  let hts : Fin 4→ℝ := ![1-t k,t i,t j,t j+G.Q.g]
  let widths : Fin 4→ℝ := ![t k,G.P.g,G.Q.g,G.R.g]
  have injh : Function.Injective hts := by
    intro a c h
    have ti := inj.ne ij
    have ht : t j+G.Q.g<1-t k := by linarith [G.r_end,G.r_base,G.R.pos]
    fin_cases a <;> fin_cases c <;> first | rfl |
      (exfalso; simp [hts] at h; grind [G.Q.pos])
  have less (r : Fin 4) : widths r<hts r := by fin_cases r <;> simp [widths,hts] <;> linarith
  have classes (u) (V : UpTriangle b (T u)) (vp : 0<V.a k) :
      ∃ r : Fin 4, u=z r ∧ V.a k=hts r ∧ V.g=widths r := by
    rcases G.exhaust u ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl
    · have v := V.lower_unique (C l) k
      rw [ca] at v
      by_cases eq : k=l
      · subst l; exact ⟨0,rfl,by simpa [hts] using v,(equal_width V (C k)).trans (cg _)⟩
      · simp [eq] at v; linarith
    · exact ⟨1,rfl,(V.lower_unique G.P k).trans G.p_base,equal_width V G.P⟩
    · exact ⟨2,rfl,(V.lower_unique G.Q k).trans G.q_base,equal_width V G.Q⟩
    · exact ⟨3,rfl,(V.lower_unique G.R k).trans G.r_base,equal_width V G.R⟩
  apply narrow_uprights_impossible b T side shape cov dis ori D touch
  · intro u V vu e U uh
    obtain ⟨a,az,ah,_⟩ := classes u V vu
    obtain ⟨m,mz,mh,_⟩ := classes e U (by rw [uh]; exact vu)
    have am := injh ((ah.symm.trans uh.symm).trans mh)
    exact mz.trans ((congrArg z am.symm).trans az.symm)
  · intro u V vu
    obtain ⟨r,_,rh,rw⟩ := classes u V vu
    simpa [rw,rh] using less r

end TriLower
