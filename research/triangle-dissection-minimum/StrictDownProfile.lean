import SealedGapOwners
open Set OMA.S_oeis_a290653
namespace TriLower

structure StrictDownProfile {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e, DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  A : E
  B : E
  C : E
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  exhaust : ∀ e, e=A ∨ e=B ∨ e=C
  capA : (W A).a i=1-t i ∧ (W A).a j=t i ∧ (W A).a k=t i ∧ (W A).g=t i
  capB : (W B).a i=t j ∧ (W B).a j=1-t j ∧ (W B).a k=t j ∧ (W B).g=t j
  capC : (W C).a i=t k ∧ (W C).a j=t k ∧ (W C).a k=1-t k ∧ (W C).g=t k

theorem strict_down_profile {E : Type*} [Fintype E] (card : Fintype.card E=3)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E → Set Plane)
    (W : ∀ e, DownTriangle b (S e)) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (hit : ∀ i j, i ≠ j → ∃ e, cutPoint b t i j ∈ S e) (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ba : t j<t i) (cb : t k<t j)
    (strict : ∀ x y, x≠y → t x+t y<1) : Nonempty (StrictDownProfile W t i j k) := by
  classical
  have ij' := strict i j ij
  have ik' := strict i k ik
  have jk' := strict j k jk
  have data (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ e, (W e).a z = (W e).g ∧ (W e).a x = 1-t x ∧ (W e).a y = t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Aj⟩ := data i j k ij ik jk
  obtain ⟨B,Bg,Bj,Bi⟩ := data j i k ij.symm jk ik
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A ≠ B := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  have ac : A ≠ C := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  have bc : B ≠ C := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  let g : Fin 3 → E := ![A,B,C]
  have inj : Function.Injective g := by intro x y he; fin_cases x <;> fin_cases y <;> simp_all [g]
  have sur : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [card]⟩).2
  have all (e : E) : e=A ∨ e=B ∨ e=C := by
    obtain ⟨m,rfl⟩ := sur e
    fin_cases m <;> simp [g]
  have ha : (W A).g=t i := by
    obtain ⟨e,ew,ei,ek⟩ := data i k j ik ij jk.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have hb : (W B).g=t j := by
    obtain ⟨e,ew,ej,ek⟩ := data j k i jk ij.symm ik.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have hc : (W C).g=t k := by
    obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  exact ⟨⟨A,B,C,ab,ac,bc,all,⟨Ai,Aj,Ag.trans ha,ha⟩,⟨Bi,Bj,Bg.trans hb,hb⟩,⟨Ci,Cg.trans hc,Ck,hc⟩⟩⟩

end TriLower
