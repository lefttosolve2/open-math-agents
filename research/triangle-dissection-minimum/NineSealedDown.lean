import DownTouch
import Clip

open Set OMA.S_oeis_a290653
namespace TriLower

/-- The three inverted tiles at the cut points of a sealed side. The larger sealed-side
corner is `i`, the smaller is `j`, and `k` is opposite the sealed side. -/
structure SealedDownProfile {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e, DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  atA : E
  atB : E
  atC : E
  ab : atA ≠ atB
  ac : atA ≠ atC
  bc : atB ≠ atC
  exhaust : ∀ e, e = atA ∨ e = atB ∨ e = atC
  aCaps : (W atA).a i = t j ∧ (W atA).a j = (W atA).g ∧ (W atA).a k = t i
  aWidth : (W atA).g < t j
  bCaps : (W atB).a i = t j ∧ (W atB).a j = t i ∧ (W atB).a k = t j ∧ (W atB).g = t j
  cCaps : (W atC).a i = t k ∧ (W atC).a j = t k ∧ (W atC).a k = 1-t k ∧ (W atC).g = t k

theorem sealed_down_profile {E : Type*} [Fintype E] (card : Fintype.card E=3)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E → Set Plane)
    (W : ∀ e, DownTriangle b (S e)) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, S d ≠ (fun x => x+v) '' S e)
    (hit : ∀ i j, i ≠ j → ∃ e, cutPoint b t i j ∈ S e) (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (sealed : t i+t j=1) (larger : t j<t i)
    (gik : t i+t k<1) (gjk : t j+t k<1) : Nonempty (SealedDownProfile W t i j k) := by
  classical
  have data (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ e, (W e).a z = (W e).g ∧ (W e).a x = 1-t x ∧ (W e).a y = t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Ak⟩ := data i k j ik ij jk.symm
  obtain ⟨B,Bg,Bj,Bk⟩ := data j k i jk ij.symm ik.symm
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A ≠ B := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  have ac : A ≠ C := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  have bc : B ≠ C := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  let g : Fin 3 → E := ![A,B,C]
  have inj : Function.Injective g := by intro x y he; fin_cases x <;> fin_cases y <;> simp_all [g]
  have sur : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [card]⟩).2
  have all (d : E) : d = A ∨ d = B ∨ d = C := by
    obtain ⟨m,rfl⟩ := sur d
    fin_cases m <;> simp [g]
  have hb : (W B).g = t j := by
    obtain ⟨e,ew,ei,ej⟩ := data i j k ij ik jk
    rcases all e with rfl|rfl|rfl
    · have h := (W e).width_le_cap (sub e) i
      linarith
    · linarith
    · linarith
  have hc : (W C).g = t k := by
    obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have ha : (W A).g < t j := by
    have ub := (W A).width_le_cap (sub A) i
    have diff : (W A).g ≠ (W B).g := by
      intro eq
      obtain ⟨v,hv⟩ := (W A).translate_of_equal_width (W B) eq
      exact per A B ab v hv
    rw [hb] at diff
    exact lt_of_le_of_ne (by linarith) diff
  exact ⟨⟨A,B,C,ab,ac,bc,all,⟨by linarith,Ag,Ak⟩,ha,⟨by linarith,by linarith,Bk,hb⟩,
    ⟨Ci,by linarith,Ck,hc⟩⟩⟩

end TriLower
