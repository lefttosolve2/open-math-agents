import OMAStatements.S_mo_463592
import Mathlib

open OMA.S_mo_463592

namespace OMA.P_mo_463592

def r0 (chi v : Vec2) : Prop := raySpace omegaFilt 0 chi v
def r1 (chi v : Vec2) : Prop := raySpace omegaFilt 1 chi v
def r2 (chi v : Vec2) : Prop := raySpace omegaFilt 2 chi v

lemma r0_eq (a b x y : Int) :
    r0 (a,b) (x,y) ↔ (if a ≤ -1 then True else if a = 0 then x = 0 else x = 0 ∧ y = 0) := by
  simp [r0, raySpace, omegaFilt, pair2, p2Ray, Prod.ext_iff]
lemma r1_eq (a b x y : Int) :
    r1 (a,b) (x,y) ↔ (if b ≤ -1 then True else if b = 0 then y = 0 else x = 0 ∧ y = 0) := by
  simp [r1, raySpace, omegaFilt, pair2, p2Ray, Prod.ext_iff]
lemma r2_eq (a b x y : Int) :
    r2 (a,b) (x,y) ↔ (if -a-b ≤ -1 then True else if -a-b = 0 then x+y = 0 else x = 0 ∧ y = 0) := by
  simp only [r2, raySpace, omegaFilt, pair2, p2Ray, Prod.ext_iff, Prod.fst, Prod.snd]
  simp only [mul_neg, mul_one]
  have h (u v : Int) : -u + -v = -u-v := by omega
  simp only [h]
  split_ifs <;> simp_all <;> omega

lemma omega_valid : IsDecreasingSubgroupFilt (0, 0) add2 (fun x => (-x.1, -x.2)) omegaFilt := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases r <;> simp [omegaFilt, pair2, p2Ray]
  · intro i ⟨x,y⟩ ⟨u,v⟩
    fin_cases r <;> simp [omegaFilt, pair2, p2Ray, add2, Prod.ext_iff] <;> split_ifs <;> omega
  · intro i ⟨x,y⟩
    fin_cases r <;> simp [omegaFilt, pair2, p2Ray, Prod.ext_iff] <;> split_ifs <;> omega
  · intro i j hij ⟨x,y⟩
    fin_cases r <;> simp [omegaFilt, pair2, p2Ray, Prod.ext_iff] <;> split_ifs <;> omega

lemma c0_eq (chi x y z : Vec2) :
    inC0 omegaFilt chi (x,y,z) ↔
    (r0 chi x ∧ r1 chi x) ∧ (r1 chi y ∧ r2 chi y) ∧ (r2 chi z ∧ r0 chi z) := Iff.rfl
lemma c1_eq (chi x y z : Vec2) :
    inC1 omegaFilt chi (x,y,z) ↔ r1 chi x ∧ r2 chi y ∧ r0 chi z := Iff.rfl

lemma cone_zero (k : Fin 3) (v : Vec2) :
    coneSpace omegaFilt k (0,0) v → v = (0,0) := by
  rcases v with ⟨x,y⟩
  fin_cases k <;> simp [coneSpace, raySpace, omegaFilt, pair2, p2Ray, Prod.ext_iff] <;> omega

lemma c0_zero (x y z : Vec2) (h : inC0 omegaFilt (0,0) (x,y,z)) :
    x = (0,0) ∧ y = (0,0) ∧ z = (0,0) :=
  ⟨cone_zero 0 x h.1, cone_zero 1 y h.2.1, cone_zero 2 z h.2.2⟩

lemma exact_nonzero (chi : Vec2) (hn : chi ≠ (0,0)) :
    (∀ c : Vec2 × Vec2 × Vec2,
          inC0 omegaFilt chi c → d0 sub2 c = ((0, 0), (0, 0), (0, 0)) →
          c = ((0, 0), (0, 0), (0, 0))) ∧
        (∀ y : Vec2 × Vec2 × Vec2,
          inC1 omegaFilt chi y → d1 add2 y = (0, 0) →
          ∃ c : Vec2 × Vec2 × Vec2, inC0 omegaFilt chi c ∧ d0 sub2 c = y) ∧
        (∀ w : Vec2, ∃ y : Vec2 × Vec2 × Vec2, inC1 omegaFilt chi y ∧ d1 add2 y = w) := by
  rcases chi with ⟨a,b⟩
  have hab : ¬ (a = 0 ∧ b = 0) := fun h => hn (Prod.ext h.1 h.2)
  have hp : 0 < a ∨ 0 < b ∨ 0 < -a-b := by omega
  have hm : a ≤ -1 ∨ b ≤ -1 ∨ -a-b ≤ -1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨x,u⟩,⟨y,v⟩,⟨z,w⟩⟩ hc hd
    simp only [c0_eq, r0_eq, r1_eq, r2_eq] at hc
    simp [d0, sub2, Prod.ext_iff] at hd ⊢
    rcases hp with h|h|h <;> split_ifs at hc <;> omega
  · rintro ⟨⟨x,u⟩,⟨y,v⟩,⟨z,w⟩⟩ hc hd
    simp only [c1_eq, r0_eq, r1_eq, r2_eq] at hc
    simp [d1, add2, Prod.ext_iff] at hd
    rcases hm with h|h|h
    · refine ⟨((-x,-u),(0,0),(y,v)), ?_, ?_⟩
      · simp only [c0_eq, r0_eq, r1_eq, r2_eq]
        simp [h]
        split_ifs at * <;> omega
      · simp [d0, sub2, Prod.ext_iff]; omega
    · refine ⟨((z,w),(-y,-v),(0,0)), ?_, ?_⟩
      · simp only [c0_eq, r0_eq, r1_eq, r2_eq]
        simp [h]
        split_ifs at * <;> omega
      · simp [d0, sub2, Prod.ext_iff]; omega
    · refine ⟨((0,0),(x,u),(-z,-w)), ?_, ?_⟩
      · simp only [c0_eq, r0_eq, r1_eq, r2_eq]
        simp [h]
        split_ifs at * <;> omega
      · simp [d0, sub2, Prod.ext_iff]; omega
  · rintro ⟨x,y⟩
    rcases hm with h|h|h
    · refine ⟨((0,0),(0,0),(x,y)), ?_, ?_⟩
      · simp [c1_eq, r0_eq, r1_eq, r2_eq, h]<;> split_ifs <;> simp_all
      · simp [d1, add2]
    · refine ⟨((x,y),(0,0),(0,0)), ?_, ?_⟩
      · simp [c1_eq, r0_eq, r1_eq, r2_eq, h]<;> split_ifs <;> simp_all
      · simp [d1, add2]
    · refine ⟨((0,0),(x,y),(0,0)), ?_, ?_⟩
      · simp [c1_eq, r0_eq, r1_eq, r2_eq, h]<;> split_ifs <;> simp_all
      · simp [d1, add2]

end OMA.P_mo_463592

open OMA.P_mo_463592

theorem OMA.solution : type_of% @OMA.S_mo_463592.main := by
  refine ⟨?_, ⟨omega_valid, cone_zero, ?_, ?_, ?_, ?_, ?_, exact_nonzero⟩, ?_⟩
  · intro F hf chi ⟨x,y,z⟩ hc
    have hsub (r : Fin 3) (a b : Vec2)
        (ha : raySpace F r chi a) (hb : raySpace F r chi b) :
        raySpace F r chi (sub2 a b) := by
      have hh := hf r
      exact hh.2.1 _ _ _ ha (hh.2.2.1 _ _ hb)
    change (raySpace F 0 chi x ∧ raySpace F 1 chi x) ∧
      (raySpace F 1 chi y ∧ raySpace F 2 chi y) ∧
      (raySpace F 2 chi z ∧ raySpace F 0 chi z) at hc
    refine ⟨⟨hsub 1 y x hc.2.1.1 hc.1.2, hsub 2 z y hc.2.2.1 hc.2.1.2,
      hsub 0 x z hc.1.1 hc.2.2.2⟩, ?_⟩
    simp [d1, d0, add2, sub2, Prod.ext_iff] <;> omega
  · rintro ⟨x,y⟩
    exact ⟨((x,0),(0,0),(0,y)), by simp [c1_eq,r0_eq,r1_eq,r2_eq], by simp [d1,add2]⟩
  · intro t
    simp [omegaH1Gen,c1_eq,r0_eq,r1_eq,r2_eq,d1,add2]
  · rintro ⟨⟨x,u⟩,⟨y,v⟩,⟨z,w⟩⟩ hc hd
    simp [c1_eq,r0_eq,r1_eq,r2_eq] at hc
    simp [d1,add2,Prod.ext_iff] at hd
    exact ⟨y, by simp [omegaH1Gen,Prod.ext_iff]; omega⟩
  · intro t1 t2 h
    exact congrArg (fun q => q.2.1.1) h
  · rintro ⟨⟨x,y,z⟩,hc,hd⟩
    obtain ⟨rfl,rfl,rfl⟩ := c0_zero x y z hc
    norm_num [d0,sub2,omegaH1Gen] at hd
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      simp [structFilt]; constructor <;> intros <;> omega
    · norm_num [inC0, coneSpace, raySpace, structFilt, pair2, p2Ray]
    · rfl
    · rintro ⟨x,y,z⟩ hc hd
      refine ⟨(0,x,x+y), ?_, ?_⟩
      · norm_num [inC0,coneSpace,raySpace,structFilt,pair2,p2Ray]
      · simp [d0,d1,Prod.ext_iff] at hd ⊢; omega
    · intro w
      exact ⟨(w,0,0), by norm_num [inC1,raySpace,structFilt,pair2,p2Ray], by simp [d1]⟩
    · intro r
      simp [canonFilt]; constructor <;> intros <;> omega
    · rintro ⟨x,y,z⟩ h
      simpa [inC0,coneSpace,raySpace,canonFilt,pair2,p2Ray,Prod.ext_iff] using h
    · rintro ⟨x,y,z⟩ h
      simpa [inC1,raySpace,canonFilt,pair2,p2Ray,Prod.ext_iff] using h
    · rintro ⟨⟨x,y,z⟩,h,hd⟩
      simp [inC1,raySpace,canonFilt,pair2,p2Ray] at h
      simp [d1,h.1,h.2.1,h.2.2] at hd
