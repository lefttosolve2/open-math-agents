import OMAStatements.S_mo_49139

namespace P

open SimpleGraph OMA.S_mo_49139

def tL : List (ℤ × ℤ) :=
  [(0,0),(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]

def nb (i : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  if i=(0,0) then {(1,0),(0,1)}
  else if i=(1,0) then {(0,0),(2,0),(1,1)}
  else if i=(0,1) then {(0,0),(1,1),(0,2)}
  else if i=(2,0) then {(1,0),(3,0),(2,1)}
  else if i=(1,1) then {(1,0),(0,1),(2,1),(1,2)}
  else if i=(0,2) then {(0,1),(1,2),(0,3)}
  else if i=(3,0) then {(2,0)}
  else if i=(2,1) then {(2,0),(1,1)}
  else if i=(1,2) then {(1,1),(0,2)}
  else if i=(0,3) then {(0,2)}
  else ∅

def pQ (i j : ℤ × ℤ) : ℚ :=
  if i=(1,0) then
    if j=(0,0) then 1 / 12 else if j=(2,0) then 8 / 9 else if j=(1,1) then 1 / 36 else 0
  else if i=(0,1) then
    if j=(0,0) then 7 / 24 else if j=(1,1) then 3 / 8 else if j=(0,2) then 1 / 3 else 0
  else if i=(2,0) then
    if j=(1,0) then 1 / 2 else 1 / 4
  else if i=(1,1) then
    if j=(0,1) then 7 / 12 else if j=(1,0) then 1 / 4 else 1 / 12
  else if i=(0,2) then
    if j=(0,1) then 1 / 2 else 1 / 4
  else 1 / (nb i).card

def fQ (v : ℤ × ℤ) : ℚ :=
  if v=(0,0) then 1
  else if v=(1,0) then 1 / 6
  else if v=(0,1) then 1 / 2
  else if v=(2,0) then 1 / 12
  else if v=(1,1) then 1 / 3
  else if v=(0,2) then 1 / 4
  else 0

lemma mTl (v : ℤ × ℤ) : v ∈ Tri 4 ↔ v ∈ tL := by
  simp only [Tri,Set.mem_ofPred_eq,tL,List.mem_cons,List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨hx,hy,hxy⟩
    rcases v with ⟨x,y⟩
    dsimp at hx hy hxy
    have hx3 : x ≤ 3 := by omega
    have hy3 : y ≤ 3 := by omega
    interval_cases x <;> interval_cases y <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

lemma mNb (i j : ℤ × ℤ) :
    j ∈ nb i ↔ i ∈ Tri 4 ∧ j ∈ Tri 4 ∧
      |i.1 - j.1|+|i.2 - j.2|=1 := by
  simp only [mTl]
  by_cases hi : i ∈ tL
  · rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hi :
      i=(0,0) ∨ i=(1,0) ∨ i=(0,1) ∨ i=(2,0) ∨ i=(1,1) ∨
      i=(0,2) ∨ i=(3,0) ∨ i=(2,1) ∨ i=(1,2) ∨ i=(0,3)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · constructor
      · intro hj
        simp only [nb,if_pos,Prod.mk.injEq,and_self,Finset.mem_insert,
          Finset.mem_singleton] at hj
        norm_num at hj
        rcases hj with rfl | rfl | rfl | rfl <;> exact ⟨by decide,by decide,by decide⟩
      · rintro ⟨_,hj,hadj⟩
        rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hj :
          j=(0,0) ∨ j=(1,0) ∨ j=(0,1) ∨ j=(2,0) ∨ j=(1,1) ∨
          j=(0,2) ∨ j=(3,0) ∨ j=(2,1) ∨ j=(1,2) ∨ j=(0,3)) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        · revert hadj; simp [nb]
  · simp only [hi,false_and,iff_false]
    simp only [nb]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    all_goals first | (exfalso; apply hi; simp [tL, *]; done) | simp

lemma nsN (i : ℤ × ℤ) :
    (G 4).neighborSet i=(nb i : Set (ℤ × ℤ)) := by
  ext j
  simp only [mem_neighborSet,G,Finset.mem_coe,mNb]

lemma pPc :
    ∀ i ∈ tL,∀ j ∈ nb i,0 < pQ i j := by
  intro i hi j hj
  rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hi :
    i=(0,0) ∨ i=(1,0) ∨ i=(0,1) ∨ i=(2,0) ∨ i=(1,1) ∨
    i=(0,2) ∨ i=(3,0) ∨ i=(2,1) ∨ i=(1,2) ∨ i=(0,3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [nb,if_pos,Finset.mem_insert,Finset.mem_singleton] at hj
    norm_num at hj
    rcases hj with rfl | rfl | rfl | rfl <;> simp [pQ,nb]

lemma pSc :
    ∀ i ∈ tL,∑ j ∈ nb i,pQ i j=1 := by
  intro i hi
  rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hi :
    i=(0,0) ∨ i=(1,0) ∨ i=(0,1) ∨ i=(2,0) ∨ i=(1,1) ∨
    i=(0,2) ∨ i=(3,0) ∨ i=(2,1) ∨ i=(1,2) ∨ i=(0,3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [nb,pQ]
    try norm_num

lemma fSk :
    ∀ v ∈ tL,v.1+v.2=3 → fQ v=0 := by
  intro v hv hsum
  rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hv :
    v=(0,0) ∨ v=(1,0) ∨ v=(0,1) ∨ v=(2,0) ∨ v=(1,1) ∨
    v=(0,2) ∨ v=(3,0) ∨ v=(2,1) ∨ v=(1,2) ∨ v=(0,3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | (simp [fQ]; done) | (exfalso; revert hsum; norm_num)

lemma fHm :
    ∀ i ∈ tL,i ≠ (0,0) → i.1+i.2 ≠ 3 →
      fQ i=∑ j ∈ nb i,pQ i j*fQ j := by
  intro i hi h0 h3
  rcases (by simpa only [tL,List.mem_cons,List.not_mem_nil,or_false] using hi :
    i=(0,0) ∨ i=(1,0) ∨ i=(0,1) ∨ i=(2,0) ∨ i=(1,1) ∨
    i=(0,2) ∨ i=(3,0) ∨ i=(2,1) ∨ i=(1,2) ∨ i=(0,3)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · simp [nb,pQ,fQ]; norm_num
  · simp [nb,pQ,fQ]; norm_num
  · simp [nb,pQ,fQ]; norm_num
  · simp [nb,pQ,fQ]; norm_num
  · simp [nb,pQ,fQ]; norm_num
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)
  · exfalso; exact h3 (by norm_num)

theorem da : ¬ (type_of% @OMA.S_mo_49139.main) := by
  intro hmain
  let p : ℤ × ℤ → ℤ × ℤ → ℝ := fun i j => (pQ i j : ℝ)
  let f : ℤ × ℤ → ℝ := fun v => (fQ v : ℝ)
  have hp_pos : ∀ i j,(G 4).Adj i j → 0 < p i j := by
    intro i j hadj
    have hi : i ∈ tL := (mTl i).mp hadj.1
    have hj : j ∈ nb i := by
      rw [← Finset.mem_coe,← nsN i]
      exact hadj
    exact Rat.cast_pos.mpr (pPc i hi j hj)
  have hp_sum : ∀ i ∈ Tri 4,
      ∑ᶠ j ∈ (G 4).neighborSet i,p i j=1 := by
    intro i hi
    rw [nsN i,finsum_mem_coe_finset]
    have hq := pSc i ((mTl i).mp hi)
    dsimp only [p]
    exact_mod_cast hq
  have hf_src : f (0,0)=1 := by simp [f,fQ]
  have hf_sink : ∀ v ∈ Tri 4,v.1+v.2=(4 : ℤ) - 1 → f v=0 := by
    intro v hv hsum
    have h0 := fSk v ((mTl v).mp hv) (by omega)
    simp [f,h0]
  have hf_harm : ∀ i,Interior 4 i →
      f i=∑ᶠ j ∈ (G 4).neighborSet i,p i j*f j := by
    intro i hi
    rw [nsN i,finsum_mem_coe_finset]
    have hq := fHm i ((mTl i).mp hi.1) hi.2.1 (by have := hi.2.2; omega)
    dsimp only [p,f]
    exact_mod_cast hq
  have hi10 : Interior 4 (1,0) := by
    refine ⟨?_,by decide,by decide⟩
    simp [Tri]
  have hi11 : Interior 4 (1,1) := by
    refine ⟨?_,by decide,by decide⟩
    simp [Tri]
  have hadj_10_00 : (G 4).Adj (1,0) (0,0) := by
    refine ⟨hi10.1,?_,by decide⟩
    simp [Tri]
  have hadj_11_10 : (G 4).Adj (1,1) (1,0) :=
    ⟨hi11.1,hi10.1,by decide⟩
  have hadj_10_11 : (G 4).Adj (1,0) (1,1) :=
    hadj_11_10.symm
  have hdist10 : (G 4).dist (1,0) (0,0) ≤ 1 :=
    SimpleGraph.dist_le (Walk.cons hadj_10_00 Walk.nil)
  have hreach11 : (G 4).Reachable (1,1) (0,0) :=
    hadj_11_10.reachable.trans hadj_10_00.reachable
  have hdist11_ne0 : (G 4).dist (1,1) (0,0) ≠ 0 := by
    intro h0
    have heq := (hreach11.dist_eq_zero_iff).mp h0
    exact absurd heq (by decide)
  have hdist11_ne1 : (G 4).dist (1,1) (0,0) ≠ 1 := by
    intro h1
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp h1
    have hnorm : |(1 : ℤ) - 0|+|(1 : ℤ) - 0|=1 := hadj.2.2
    norm_num at hnorm
  have hdist_lt : (G 4).dist (1,0) (0,0) <
      (G 4).dist (1,1) (0,0) := by
    omega
  have hlt := hmain 4 (by omega) p hp_pos hp_sum f hf_src hf_sink hf_harm
    (1,0) (1,1) hi10 hi11 hadj_10_11 hdist_lt
  have hf10 : f (1,0)=1 / 6 := by simp [f,fQ]
  have hf11 : f (1,1)=1 / 3 := by simp [f,fQ]
  rw [hf10,hf11] at hlt
  norm_num at hlt

end P

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49139.main) := P.da
