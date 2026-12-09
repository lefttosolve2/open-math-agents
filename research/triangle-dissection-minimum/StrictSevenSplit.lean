import StrictSevenSplitConfig
import FourCandidates

open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_split_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (inj : Function.Injective t) (strict : ∀ a c, a≠c → t a+t c<1)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (G : StrictSevenSplitConfig b t f T i j k)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l m) : (C l).a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
  have ce (l) : (C l).a l=1-t l := by simp [ca]
  obtain ⟨pi,pj,pk,pw⟩ := G.pc
  obtain ⟨qi,qj,qk,qw⟩ := G.qc
  obtain ⟨ri,rj,rk⟩ := G.rc
  obtain ⟨si,sj,sk⟩ := G.sc
  have sw := G.total
  have cp (l) : 0<(C l).a l ∧ (C l).a l<1 := by rw [ce]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
  have apart {u v l} (V : UpTriangle b (T v)) (U : UpTriangle b (T u)) (h : 0<V.a l) (h0 : U.a l=0) : v≠u := by
    rintro rfl; linarith [V.lower_unique U l]
  have ex (l v) (V : UpTriangle b (T v)) (h : 0<V.a l) : v=f l ∨ v=G.p ∨ v=G.q ∨ v=G.r ∨ v=G.s := by
    rcases G.exhaust v ⟨V⟩ with ⟨m,eq⟩|H
    · by_cases e : l=m
      · exact Or.inl (e ▸ eq.symm)
      · have hV := V.lower_unique ((C m).castSet (congrArg T eq)) l
        rw [UpTriangle.castSet_a,ca,if_neg e,mul_zero] at hV; linarith
    · exact Or.inr H
  let D (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) :=
    ((orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2 d.val).resolve_left d.property).some
  have W : ThreeLevelRow b T k k := by
    refine weak_three_of_classification (C k) G.P G.Q (cp k) (pk ▸ ⟨(corn j).1,(corn j).2.1⟩)
      (qk ▸ ⟨(corn i).1,(corn i).2.1⟩) ?_ ?_ ?_ 0 ?_
    · rw [ce,pk]; linarith [strict k j jk.symm]
    · rw [ce,qk]; linarith [strict k i ik.symm]
    · rw [pk,qk]; exact inj.ne ij.symm
    · intro v V h
      have opt := ex k v V h
      have noR := apart V G.R h rk
      have noS := apart V G.S h sk
      tauto
  have allX (h : t j+G.S.g≠t k) : SingleLevelRow b T i 4 := by
    let F : FourCandidates b T i := ⟨f i,G.q,G.s,G.r,C i,G.Q,G.S,G.R,cp i,
      qi ▸ ⟨(corn k).1,(corn k).2.1⟩,si ▸ ⟨(corn j).1,(corn j).2.1⟩,
      by rw [ce,qi]; linarith [strict i k ik],by rw [ce,si]; linarith [strict i j ij],
      by rw [qi,si]; exact inj.ne jk.symm,fun v V hv => by
        have opt := ex i v V hv
        have noP := apart V G.P hv pi
        tauto⟩
    apply F.strong
    · change 0<G.R.a i ∧ G.R.a i<1
      rw [ri]; exact ⟨by linarith [G.S.pos,(corn j).1],by linarith [G.R.pos,(corn i).1]⟩
    · change G.R.a i≠(C i).a i
      rw [ri,ce]; linarith [G.R.pos]
    · change G.R.a i≠G.Q.a i
      rw [ri,qi]; exact h
    · change G.R.a i≠G.S.a i
      rw [ri,si]; linarith [G.S.pos]
  by_cases h : t j+G.S.g=t k
  · have sep : t i+G.R.g≠t k := by
      intro h'
      have eq : G.Q.g=G.R.g := by linarith
      obtain ⟨w,hw⟩ := G.Q.translate_of_equal_width G.R eq
      exact per G.q G.r G.qr w hw
    let F : FourCandidates b T j := ⟨f j,G.p,G.r,G.s,C j,G.P,G.R,G.S,cp j,
      pj ▸ ⟨(corn k).1,(corn k).2.1⟩,rj ▸ ⟨(corn i).1,(corn i).2.1⟩,
      by rw [ce,pj]; linarith [strict j k jk],by rw [ce,rj]; linarith [strict j i ij.symm],
      by rw [pj,rj]; exact inj.ne ik.symm,fun v V hv => by
        have opt := ex j v V hv
        have noQ := apart V G.Q hv qj
        tauto⟩
    apply four_with_weak_three b T side shape cov dis per card D jk _ W
    apply F.strong
    · change 0<G.S.a j ∧ G.S.a j<1
      rw [sj]; exact ⟨by linarith [G.R.pos,(corn i).1],by linarith [G.S.pos,(corn j).1]⟩
    · change G.S.a j≠(C j).a j
      rw [sj,ce]; linarith [G.S.pos]
    · change G.S.a j≠G.P.a j
      rw [sj,pj]; exact sep
    · change G.S.a j≠G.R.a j
      rw [sj,rj]; linarith [G.R.pos]
  · exact four_with_weak_three b T side shape cov dis per card D ik (allX h) W

end TriLower
