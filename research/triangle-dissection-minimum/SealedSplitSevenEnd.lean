import SplitRowProjection
import SealedSevenSplitArithmetic
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem up_width_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U V : UpTriangle b T) : U.g=V.g := by
  have s := U.sum_lower
  simp_rw [U.lower_unique V] at s
  linarith [V.sum_lower]

set_option maxHeartbeats 1250000 in
theorem sealed_seven_one_interior_impossible {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ v,IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v,u≠v → ∀ w : Plane,T v≠(fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f},T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (inj : Function.Injective t) (sat : t i+t j=1) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k) (card : Fintype.card {v : Fin n // ¬Nonempty (UpTriangle b (T v))}=4) : False := by
  classical
  have ori (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  let D (v : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) := ((ori v.val).resolve_left v.property).some
  obtain ⟨g,z,U,zz,levels,caps,alone,only,refl⟩ := sealed_split_row_data shape cov dis per corn ij ik jk inj gik gjk G card D
  subst z
  let C := (UpTriangle.corner b k (t k) (corn k).1).castSet (corn k).2.2.symm
  have width0 : (U 0).g=t k := (up_width_eq (U 0) C).trans (UpTriangle.castSet_g ..)
  have edge0 (l) (lk : l≠k) : (U 0).a l+(U 0).g=t k := by
    have lc := (U 0).lower_unique C l
    have cc : C.a l=(1-t k)*(if l=k then 1 else 0) := UpTriangle.castSet_a ..
    simp [lc,cc,lk,width0]
  have H1 (l) : (U 1).a l+(U 1).g=G.P.a l+G.P.g := by rw [(U 1).lower_unique G.P, up_width_eq (U 1) G.P]
  have H2 (l) : (U 2).a l+(U 2).g=G.Q.a l+G.Q.g := by rw [(U 2).lower_unique G.Q, up_width_eq (U 2) G.Q]
  have H3 (l) : (U 3).a l+(U 3).g=G.R.a l+G.R.g := by rw [(U 3).lower_unique G.R, up_width_eq (U 3) G.R]
  have corn' (l) := And.intro (corn l).1 (corn l).2.2
  rcases lt_or_gt_of_ne (inj.ne ij) with big|big
  · obtain ⟨d,dh,dk,mu,reach,le⟩ := split_meeting_owner shape cov dis per corn res ij.symm jk ik
      (by linarith) big gjk G D
    have least (r : Fin 4) (ne : r≠1) : t i<(U r).a k := by
      rw [levels]; fin_cases r <;> simp_all <;> linarith [G.Q.pos]
    obtain ⟨eq,opts⟩ := split_row_projection shape cov dis D g G.E _ U jk (G.inward j) caps alone only refl
      1 (levels 1) least G.pe d dh dk mu reach le
    apply sealed_split_big_j ij ik jk G corn' per sat reach (eq.trans (up_width_eq (U 1) G.P))
    rcases opts with opt|⟨r,ne,opt⟩
    · exact Or.inl opt
    fin_cases r
    · exact Or.inr (Or.inr (Or.inr (opt.trans (edge0 j jk))))
    · exact (ne rfl).elim
    · exact Or.inr (Or.inl (opt.trans (H2 j)))
    · exact Or.inr (Or.inr (Or.inl (opt.trans (H3 j))))
  · obtain ⟨d,dh,dk,mu,reach,le⟩ := split_meeting_owner shape cov dis per corn res ij ik jk sat big gik G D
    have least (r : Fin 4) (ne : r≠2) : t j<(U r).a k := by
      rw [levels]; fin_cases r <;> simp_all <;> linarith [G.Q.pos]
    obtain ⟨eq,opts⟩ := split_row_projection shape cov dis D g G.E _ U ik (G.inward i) caps alone only refl
      2 (levels 2) least G.qe d dh dk mu reach le
    apply sealed_split_big_i ij ik jk G corn' per sat (eq.trans (up_width_eq (U 2) G.Q))
    rcases opts with opt|⟨r,ne,opt⟩
    · exact Or.inl opt
    fin_cases r
    · exact Or.inr (Or.inr (Or.inr (opt.trans (edge0 i ik))))
    · exact Or.inr (Or.inr (Or.inl (opt.trans (H1 i))))
    · exact (ne rfl).elim
    · exact Or.inr (Or.inl (opt.trans (H3 i)))

end TriLower
