import OMAStatements.S_mo_410078
import Mathlib.Tactic.Ring

open Set OMA.S_mo_410078

theorem OMA.solution : type_of% @OMA.S_mo_410078.main := by
  intro X _ four mid
  have onSide (x y p q : X) (hp : between x y p) (hq : between x y q) :
      dist p q = |dist x p-dist x q| := by
    unfold between at hp hq
    have h := four p q x y
    rw [dist_comm p x,dist_comm q x] at h
    apply le_antisymm
    · rcases le_max_iff.mp h with l | l
      · linarith [le_abs_self (dist x p-dist x q)]
      · linarith [neg_le_abs (dist x p-dist x q)]
    · rw [abs_le]
      constructor <;> linarith [dist_triangle x p q,dist_triangle x q p,dist_comm p q]
  constructor
  · intro x y
    let s := Icc (0:ℝ) (dist x y)
    let L : s := ⟨0,left_mem_Icc.mpr dist_nonneg⟩
    let R : s := ⟨dist x y,right_mem_Icc.mpr dist_nonneg⟩
    choose γ hγ using (fun t : s => mid x y t t.property)
    have iso : Isometry γ := by
      apply Isometry.of_dist_eq
      intro u v
      rw [onSide _ _ _ _ (hγ u).1 (hγ v).1,(hγ u).2,(hγ v).2]
      exact (Real.dist_eq _ _).symm
    have l : γ L = x := (dist_eq_zero.mp (hγ L).2).symm
    have r : γ R = y := by
      have h := (hγ R).1
      unfold between at h
      rw [(hγ R).2] at h
      exact dist_eq_zero.mp (add_left_cancel (h.trans (add_zero _).symm))
    refine ⟨γ,⟨iso,l,r⟩,?_⟩
    rintro f ⟨i,hL,hR⟩
    funext t
    have u : dist x (f t) = t := by
      calc
        _ = dist (f L) (f t) := by rw [show f L = x from hL]
        _ = _ := by
          rw [i.dist_eq]
          change dist (0:ℝ) (t:ℝ) = _
          simp [Real.dist_eq,abs_of_nonneg t.property.1]
    have v : dist (f t) y = dist x y-t := by
      calc
        _ = dist (f t) (f R) := by rw [show f R = y from hR]
        _ = _ := by
          rw [i.dist_eq]
          change dist (t:ℝ) (dist x y) = _
          rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr t.property.2)]
    have st : between x y (f t) := by unfold between; rw [u,v]; ring
    exact dist_eq_zero.mp (by rw [onSide x y _ _ st (hγ t).1,u,(hγ t).2,sub_self,abs_zero])
  · intro x y z p q hp hq Y _ a b c u v ab ac bc hu hv au av
    unfold between at hp hq hu hv
    have h := four p q x y
    have k := four q y x z
    rw [dist_comm p x,dist_comm q x] at h
    rw [dist_comm q x,dist_comm y x] at k
    rcases le_max_iff.mp h with h | h
    · rcases le_max_iff.mp k with k | k
      · linarith [dist_triangle b u c,dist_triangle u v c,dist_comm b u]
      · linarith [dist_triangle a v u,dist_comm v u]
    · linarith [dist_triangle a u v]
