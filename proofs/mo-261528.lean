import OMAStatements.S_mo_261528
import Mathlib

open OMA.S_mo_261528

namespace OMA.P_mo_261528

lemma branch_eq (p : Plucker4) (h : OnKleinQuadric p) :
    antiInv p * antiInv p = branchQuad (quotMap p) := by
  unfold OnKleinQuadric at h
  unfold antiInv branchQuad quotMap
  dsimp
  linear_combination 4 * h

lemma orbit (p q : Plucker4) (hp : OnKleinQuadric p) (hq : OnKleinQuadric q) :
    quotMap p = quotMap q ↔ (p = q ∨ p = sympSigma q) := by
  constructor
  · intro h
    rcases p with ⟨a,b,c,d,e,f⟩
    rcases q with ⟨A,B,C,D,E,F⟩
    simp [quotMap] at h
    rcases h with ⟨h0,h1,h2,h3,h4⟩
    subst B C D E
    simp [OnKleinQuadric] at hp hq
    have hm : a*f = A*F := by linarith
    have hz : (a-A)*(a+F) = 0 := by
      calc
        _ = a*f - A*F + a*((a-f)-(A-F)) := by ring
        _ = 0 := by rw [hm, h0]; ring
    rcases mul_eq_zero.mp hz with h1 | h1
    · left
      have ha : a = A := by omega
      have hf : f = F := by omega
      subst A F
      rfl
    · right
      have ha : a = -F := by omega
      have hf : f = -A := by omega
      simp [sympSigma, ha, hf]
  · rintro (rfl | rfl)
    · rfl
    · cases q
      simp [quotMap, sympSigma]
      omega

end OMA.P_mo_261528

open OMA.P_mo_261528

theorem OMA.solution : type_of% @OMA.S_mo_261528.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W omega V h
    constructor
    · intro v hv w hw
      rw [h w v, hw v hv, neg_zero]
    · constructor
      · intro he
        exact ⟨fun u v hu hv => (he v).2 hv u hu, fun w => (he w).1⟩
      · rintro ⟨hi, hm⟩ w
        exact ⟨hm w, fun hw u hu => hi u w hu hw⟩
  · constructor
    · intro v
      unfold omega2
      ring
    · intro v w
      simp [omega2, sub_eq_zero]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      unfold OnKleinQuadric pluckerOf
      dsimp
      ring
    · intro p
      cases p
      simp [sympSigma]
    · intro p hp
      unfold OnKleinQuadric sympSigma at *
      dsimp at *
      linear_combination hp
    · intro p
      cases p
      simp [sympSigma, antiInv, Plucker4.mk.injEq]
      omega
    · intro u v
      rfl
    · exact branch_eq
    · intro p hp
      rw [← branch_eq p hp]
      simp
    · intro p
      cases p
      simp [quotMap, sympSigma]
      omega
    · intro p
      unfold antiInv sympSigma
      dsimp
      ring
    · exact orbit
    · norm_num [omega4, pluckerOf, sympSigma, Plucker4.mk.injEq]
