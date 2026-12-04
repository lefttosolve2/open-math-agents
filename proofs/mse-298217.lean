import OMAStatements.S_mse_298217

namespace D8Turmite
open OMA.S_mse_298217

def advance : ℕ → Board → Board
  | 0,b => b
  | k+1,b => step (advance k b)

lemma run_add (n k : ℕ) : run (n+k)=advance k (run n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change step (run (n+k))=step (advance k (run n))
    exact congrArg step ih

lemma at10 : run 10= ⟨(-1,1),3,true,[(0,-1)]⟩ := by
  rfl

lemma at20 : run 20= ⟨(-1,1),0,false,[(-1,0),(1,1),(0,-1)]⟩ := by
  rw [show 20 = 10+10 by decide,run_add,at10]
  rfl

lemma at30 : run 30= ⟨(-2,0),3,true,[(0,0),(-1,2),(1,1),(0,-1)]⟩ := by
  rw [show 30 = 20+10 by decide,run_add,at20]
  rfl

lemma at40 : run 40= ⟨(-1,-1),3,true,[(1,-1),(-2,0),(0,0),(-1,2),(1,1)]⟩ := by
  rw [show 40 = 30+10 by decide,run_add,at30]
  rfl

lemma at50 : run 50= ⟨(1,-1),0,false,[(1,-2),(1,0),(-1,-1),(-2,0),(0,0),(-1,2),(1,1)]⟩ := by
  rw [show 50 = 40+10 by decide,run_add,at40]
  rfl

lemma at60 : run 60= ⟨(0,0),2,false,[(1,-2),(-1,-1),(-2,0),(-1,2),(1,1)]⟩ := by
  rw [show 60 = 50+10 by decide,run_add,at50]
  rfl

lemma at70 : run 70= ⟨(-1,-1),2,false,[(0,1),(0,-1),(1,-2),(-2,0),(-1,2),(1,1)]⟩ := by
  rw [show 70 = 60+10 by decide,run_add,at60]
  rfl

lemma at80 : run 80= ⟨(0,-2),1,true,[(-1,0),(0,1),(0,-1),(1,-2),(-2,0),(-1,2),(1,1)]⟩ := by
  rw [show 80 = 70+10 by decide,run_add,at70]
  rfl

lemma at90 : run 90= ⟨(1,-1),1,true,[(-2,-2),(-1,0),(0,1),(0,-1),(1,-2),(-2,0),(-1,2),(1,1)]⟩ := by
  rw [show 90 = 80+10 by decide,run_add,at80]
  rfl

lemma at100 : run 100= ⟨(0,0),1,true,[(1,-1),(-1,-1),(-2,-2),(-1,0),(0,1),(1,-2),(-2,0),(-1,2),(1,1)]⟩ := by
  rw [show 100 = 90+10 by decide,run_add,at90]
  rfl

lemma at110 : run 110= ⟨(-2,0),0,false,[(-2,-1),(1,-1),(-1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 110 = 100+10 by decide,run_add,at100]
  rfl

lemma at120 : run 120= ⟨(-1,-1),0,false,[(-1,-2),(-2,1),(1,-1),(-1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 120 = 110+10 by decide,run_add,at110]
  rfl

lemma at130 : run 130= ⟨(0,0),1,false,[(0,0),(-1,-2),(-2,1),(1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 130 = 120+10 by decide,run_add,at120]
  rfl

lemma at140 : run 140= ⟨(-1,1),1,false,[(-1,1),(0,0),(-2,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 140 = 130+10 by decide,run_add,at130]
  rfl

lemma at150 : run 150= ⟨(-3,1),2,false,[(-1,1),(0,0),(-2,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 150 = 140+10 by decide,run_add,at140]
  rfl

lemma at160 : run 160= ⟨(-2,0),1,true,[(-3,2),(-1,1),(0,0),(-2,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 160 = 150+10 by decide,run_add,at150]
  rfl

lemma at170 : run 170= ⟨(-1,1),1,true,[(-2,-1),(-2,1),(-3,2),(-1,1),(0,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(-1,2),(1,1)]⟩ := by
  rw [show 170 = 160+10 by decide,run_add,at160]
  rfl

lemma at180 : run 180= ⟨(-2,2),3,true,[(-2,-1),(-2,1),(-3,2),(0,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(1,1)]⟩ := by
  rw [show 180 = 170+10 by decide,run_add,at170]
  rfl

lemma at190 : run 190= ⟨(-3,1),3,true,[(0,2),(-2,-1),(-2,1),(-3,2),(0,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(1,1)]⟩ := by
  rw [show 190 = 180+10 by decide,run_add,at180]
  rfl

lemma at200 : run 200= ⟨(-1,1),0,false,[(-1,0),(-3,1),(-1,1),(0,2),(-2,-1),(-3,2),(0,0),(-1,-2),(1,-1),(-2,-2),(0,1),(1,-2),(1,1)]⟩ := by
  rw [show 200 = 190+10 by decide,run_add,at190]
  rfl

lemma whole : snapshot 50 = ((1,-1),0,false,7) ∧
    snapshot 100 = ((0,0),1,true,9) ∧
    snapshot 200 = ((-1,1),0,false,13) := by
  simp only [snapshot,at50,at100,at200]
  decide +kernel

end D8Turmite

theorem OMA.solution : type_of% @OMA.S_mse_298217.main := D8Turmite.whole
