import OMAStatements.S_arxiv_2412_10214

namespace OMA.VincularProof
open OMA.S_arxiv_2412_10214

private theorem bounds {n} {f i : Letter n} {b a : ℕ} (h : Side f i b a) :
    b ≤ a + bit i f ∧ a + bit i f ≤ b + 1 := by
  unfold Side at h
  unfold bit
  split <;> split_ifs at h <;> omega

private theorem endBounds {n} {f : Letter n} {b : ℕ} (h : Side f (Fin.last n) b 0) :
    b = 0 := by
  have H := bounds h
  have hle := Fin.le_last f
  simp [bit, not_lt_of_ge hle] at H
  omega

private theorem sideRev {n} (f i : Letter n) (b a : ℕ) :
    Side f.rev i.rev a b ↔ Side f i b a := by
  rcases lt_trichotomy i f with h | h | h
  · simp [Side,h,not_lt_of_gt h,ne_of_lt h]
  · subst f; simp [Side,and_comm]
  · simp [Side,h,not_lt_of_gt h,ne_of_gt h]

private theorem revNext {n} (i j : Letter n) (h : i.val + 1 = j.val) :
    j.rev.val + 1 = i.rev.val := by
  have := i.isLt
  have := j.isLt
  simp only [Fin.val_rev]
  omega

private theorem bitEdge {n} (f i j : Letter n) (h : i.val + 1 = j.val) :
    bit i f.rev + bit j.rev f = 1 := by
  have := f.isLt
  have := j.isLt
  simp only [bit, Fin.lt_iff_val_lt_val, Fin.val_rev]
  split_ifs <;> omega

private def mirror {n} (w : Gaps n) : Gaps n :=
  ⟨w.last, w.first, w.rightAfter, w.rightBefore, w.leftBefore, w.leftAfter⟩

private def complement {n} (w : Gaps n) : Gaps n :=
  ⟨w.first.rev, w.last.rev, fun i => w.leftBefore i.rev, fun i => w.leftAfter i.rev,
   fun i => w.rightAfter i.rev, fun i => w.rightBefore i.rev⟩

private theorem validM {n} {w : Gaps n} (h : Valid w) : Valid (mirror w) := by
  rcases h with ⟨L,R,B,C,A,D,link⟩
  refine ⟨R,L,C,B,D,A,?_⟩
  intro i j hij
  have H := link i j hij
  simp only [mirror]
  omega

private theorem validC {n} {w : Gaps n} (h : Valid w) : Valid (complement w) := by
  rcases h with ⟨L,R,B,C,A,D,link⟩
  refine ⟨fun i => ?_,fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa [complement] using (sideRev w.first i.rev _ _).2 (L i.rev)
  · simpa [complement] using (sideRev w.last i.rev _ _).2 (R i.rev)
  · simpa [complement] using A
  · simpa [complement] using D
  · simpa [complement] using B
  · simpa [complement] using C
  · intro i j hij
    have := link j.rev i.rev (revNext i j hij)
    have := bitEdge w.first i j hij
    have := bitEdge w.last i j hij
    simp only [complement]
    omega

private structure Three (n : ℕ) where
  m : Letter n
  b : Letter n → ℕ
  c : Letter n → ℕ
  d : Letter n → ℕ

private def Legal {n} (t : Three n) : Prop :=
  (∀ i, Side t.m i (t.c i) (t.d i)) ∧
  t.b 0 = 0 ∧ t.c 0 = 0 ∧ t.b (Fin.last n) = 0 ∧ t.d (Fin.last n) = 0 ∧
  ∀ i j : Letter n, i.val + 1 = j.val →
    t.b i + t.d i + bit i t.m ≤ t.b j + t.c j + 1 ∧
    t.b j + t.c j + 1 ≤ t.b i + t.d i + bit i t.m + 1

private def drop {n} (w : Gaps n) : Three n := ⟨w.last,w.leftBefore,w.rightBefore,w.rightAfter⟩

private theorem legalDrop {n} {w : Gaps n} (h : Valid w) : Legal (drop w) := by
  rcases h with ⟨L,R,B,C,A,D,link⟩
  refine ⟨R,B,C,?_,D,?_⟩
  · exact endBounds (A ▸ L (Fin.last n))
  · intro i j hij
    have := bounds (L i)
    have := link i j hij
    simp only [drop]
    omega

private def flip {n} (t : Three n) : Three n :=
  ⟨t.m.rev, fun i => t.b i.rev, fun i => t.d i.rev, fun i => t.c i.rev⟩

private theorem legalFlip {n} {t : Three n} (h : Legal t) : Legal (flip t) := by
  rcases h with ⟨R,B,C,Z,D,link⟩
  refine ⟨fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa [flip] using (sideRev t.m i.rev _ _).2 (R i.rev)
  · simpa [flip] using Z
  · simpa [flip] using D
  · simpa [flip] using B
  · simpa [flip] using C
  · intro i j hij
    have := link j.rev i.rev (revNext i j hij)
    have := bitEdge t.m i j hij
    simp only [flip]
    omega


private def leftTotal {n} (t : Three n) (i : Letter n) : ℕ :=
  if hi : i.val < n then
    let j : Letter n := ⟨i.val + 1, by omega⟩
    t.b j + t.c j + 1 - (t.d i + bit i t.m)
  else 0

private theorem leftRange {n} {t : Three n} (h : Legal t) (i : Letter n) :
    t.b i ≤ leftTotal t i ∧ leftTotal t i ≤ t.b i + 1 := by
  unfold leftTotal
  split
  next hi =>
    let j : Letter n := ⟨i.val + 1, by omega⟩
    have := h.2.2.2.2.2 i j rfl
    change t.b i ≤ t.b j + t.c j + 1 - (t.d i + bit i t.m) ∧ _
    change _ ∧ t.b j + t.c j + 1 - (t.d i + bit i t.m) ≤ t.b i + 1
    omega
  next hi =>
    have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega)
    simp [hi',h.2.2.2.1]

private theorem leftLink {n} {t : Three n} (h : Legal t) (i j : Letter n)
    (hij : i.val + 1 = j.val) :
    t.b j + t.c j + 1 = leftTotal t i + t.d i + bit i t.m := by
  have hj := j.isLt
  have hi : i.val < n := by omega
  have he : (⟨i.val + 1, by omega⟩ : Letter n) = j := Fin.ext hij
  simp only [leftTotal,dif_pos hi,he]
  have := h.2.2.2.2.2 i j hij
  omega

private noncomputable def firstZero {n} (t : Three n) : Letter n :=
  (Finset.univ.filter (fun i => leftTotal t i = 0)).min'
    ⟨Fin.last n, by simp [leftTotal]⟩

private theorem firstZero_spec {n} (t : Three n) :
    leftTotal t (firstZero t) = 0 ∧
      ∀ i, leftTotal t i = 0 → firstZero t ≤ i := by
  let S := Finset.univ.filter (fun i : Letter n => leftTotal t i = 0)
  have hS : S.Nonempty := ⟨Fin.last n,by simp [S,leftTotal]⟩
  change leftTotal t (S.min' hS) = 0 ∧ _
  constructor
  · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
  · intro i h
    exact S.min'_le i (by simp [S,h])

private noncomputable def restore {n} (t : Three n) : Gaps n :=
  ⟨firstZero t,t.m,fun i => leftTotal t i - bit i (firstZero t),t.b,t.c,t.d⟩

private theorem restoredTotal {n} (t : Three n) (i : Letter n) :
    (restore t).leftAfter i + bit i (firstZero t) = leftTotal t i := by
  dsimp [restore]
  by_cases hi : i < firstZero t
  · have hh : leftTotal t i ≠ 0 := fun hz => (not_le_of_gt hi) ((firstZero_spec t).2 i hz)
    simp [bit,hi]
    omega
  · simp [bit,hi]

private theorem validRestore {n} {t : Three n} (h : Legal t) : Valid (restore t) := by
  rcases h with ⟨R,B,C,Z,D,link⟩
  have ht : Legal t := ⟨R,B,C,Z,D,link⟩
  refine ⟨fun i => ?_,R,B,C,?_,D,?_⟩
  · have hr := leftRange ht i
    have hs := restoredTotal t i
    change Side (firstZero t) i (t.b i) ((restore t).leftAfter i)
    unfold Side
    split
    next hi => simp [hi,bit] at hs; omega
    next hi =>
      split
      next he =>
        subst i
        have := (firstZero_spec t).1
        simp [bit] at hs
        omega
      next he => simp [bit,hi] at hs; omega
  · simp [restore,leftTotal]
  · intro i j hij
    have := leftLink ht i j hij
    have := restoredTotal t i
    change t.b j + t.c j + 1 =
      (restore t).leftAfter i + t.d i + bit i (firstZero t) + bit i t.m
    omega

private theorem totalDrop {n} {w : Gaps n} (h : Valid w) (i : Letter n) :
    leftTotal (drop w) i = w.leftAfter i + bit i w.first := by
  by_cases hi : i.val < n
  · let j : Letter n := ⟨i.val + 1, by omega⟩
    have H := leftLink (legalDrop h) i j rfl
    change w.leftBefore j + w.rightBefore j + 1 =
      leftTotal (drop w) i + w.rightAfter i + bit i w.last at H
    have := h.2.2.2.2.2.2 i j rfl
    omega
  · have he : i = Fin.last n := Fin.ext (by have := i.isLt; change i.val = n; omega)
    subst i
    simp [leftTotal,h.2.2.2.2.1,bit,not_lt_of_ge (Fin.le_last w.first)]

private theorem restoreDrop {n} {w : Gaps n} (h : Valid w) : restore (drop w) = w := by
  have hf : firstZero (drop w) = w.first := by
    apply le_antisymm
    · apply (firstZero_spec _).2
      have := h.1 w.first
      simpa [Side,bit,totalDrop h] using (show w.leftAfter w.first = 0 from
        (by simpa [Side] using this : w.leftBefore w.first = 0 ∧ w.leftAfter w.first = 0).2)
    · by_contra! hlt
      have := (firstZero_spec (drop w)).1
      rw [totalDrop h] at this
      simp [hlt,bit] at this
  have ha : (restore (drop w)).leftAfter = w.leftAfter := by
    funext i
    simp [restore,hf,totalDrop h]
  rcases w with ⟨f,m,a,b,c,d⟩
  exact congrArg₂ (fun ff aa => Gaps.mk ff m aa b c d) hf ha

private noncomputable def dropEquiv (n : ℕ) :
    Words (n+1) ≃ {t : Three n // Legal t} where
  toFun w := ⟨drop w.val,legalDrop w.property⟩
  invFun t := ⟨restore t.val,validRestore t.property⟩
  left_inv w := Subtype.ext (restoreDrop w.property)
  right_inv t := by cases t with | mk v h => cases v; rfl

private noncomputable def middle (n : ℕ) : Words (n+1) ≃ Words (n+1) :=
  let e : {t : Three n // Legal t} ≃ {t : Three n // Legal t} :=
    ⟨fun t => ⟨flip t.val,legalFlip t.property⟩,
     fun t => ⟨flip t.val,legalFlip t.property⟩,
     fun ⟨⟨m,b,c,d⟩,_⟩ => by apply Subtype.ext; simp [flip],
     fun ⟨⟨m,b,c,d⟩,_⟩ => by apply Subtype.ext; simp [flip]⟩
  ((dropEquiv n).trans e).trans (dropEquiv n).symm

private def mirrorE (n : ℕ) : Words (n+1) ≃ Words (n+1) :=
  ⟨fun w => ⟨mirror w.val,validM w.property⟩,fun w => ⟨mirror w.val,validM w.property⟩,
   fun w => rfl,fun w => rfl⟩

private def compE (n : ℕ) : Words (n+1) ≃ Words (n+1) :=
  ⟨fun w => ⟨complement w.val,validC w.property⟩,
   fun w => ⟨complement w.val,validC w.property⟩,
   fun ⟨⟨f,m,a,b,c,d⟩,_⟩ => by apply Subtype.ext; simp [complement],
   fun ⟨⟨f,m,a,b,c,d⟩,_⟩ => by apply Subtype.ext; simp [complement]⟩

private theorem sumRev {n} (f : Letter n → ℕ) : (∑ i : Letter n, f i.rev) = ∑ i, f i := by
  exact Equiv.sum_comp Fin.revPerm f

private theorem midCounts {n} (w : Words (n+1)) :
    (counts _ (middle n w)).q = (counts _ w).q ∧
    (counts _ (middle n w)).r = (counts _ w).s ∧
    (counts _ (middle n w)).s = (counts _ w).r := by
  exact ⟨sumRev _,sumRev _,sumRev _⟩

private theorem compCounts {n} (w : Words (n+1)) :
    (counts _ (compE n w)).p = (counts _ w).q ∧
    (counts _ (compE n w)).q = (counts _ w).p ∧
    (counts _ (compE n w)).r = (counts _ w).s ∧
    (counts _ (compE n w)).s = (counts _ w).r := by
  exact ⟨sumRev _,sumRev _,sumRev _,sumRev _⟩

private theorem mirCounts {n} (w : Words (n+1)) :
    (counts _ (mirrorE n w)).p = (counts _ w).s ∧
    (counts _ (mirrorE n w)).q = (counts _ w).r ∧
    (counts _ (mirrorE n w)).r = (counts _ w).q ∧
    (counts _ (mirrorE n w)).s = (counts _ w).p :=
  ⟨rfl,rfl,rfl,rfl⟩

private noncomputable def other (n : ℕ) := ((compE n).trans (middle n)).trans (compE n)

private theorem otherCounts {n} (w : Words (n+1)) :
    (counts _ (other n w)).p = (counts _ w).p ∧
    (counts _ (other n w)).r = (counts _ w).s ∧
    (counts _ (other n w)).s = (counts _ w).r := by
  obtain ⟨a,b,c,d⟩ := compCounts w
  obtain ⟨e,f,g⟩ := midCounts (compE n w)
  obtain ⟨i,j,k,l⟩ := compCounts (middle n (compE n w))
  dsimp [other]
  exact ⟨i.trans (e.trans b),k.trans (g.trans c),l.trans (f.trans d)⟩

end OMA.VincularProof

open OMA.VincularProof OMA.S_arxiv_2412_10214 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2412_10214.main := by
  intro n
  cases n with
  | zero =>
    exact ⟨⟨Equiv.refl _,fun _ => rfl⟩,⟨Equiv.refl _,fun _ => rfl⟩,
      ⟨Equiv.refl _,fun _ => rfl⟩,⟨Equiv.refl _,fun _ => rfl⟩⟩
  | succ n =>
    refine ⟨⟨middle n,fun w => ?_⟩,⟨other n,fun w => ?_⟩,
      ⟨((mirrorE n).trans (other n)).trans (mirrorE n),fun w => ?_⟩,
      ⟨((mirrorE n).trans (middle n)).trans (mirrorE n),fun w => ?_⟩⟩
    · obtain ⟨a,b,c⟩ := midCounts w
      simp [a,b,c]
    · obtain ⟨a,b,c⟩ := otherCounts w
      simp [a,b,c]
    · obtain ⟨a,b,c,d⟩ := mirCounts w
      obtain ⟨e,f,g⟩ := otherCounts (mirrorE n w)
      obtain ⟨i,j,k,l⟩ := mirCounts (other n (mirrorE n w))
      simp [i,j,l,e,f,g,a,b,c,d]
    · obtain ⟨a,b,c,d⟩ := mirCounts w
      obtain ⟨e,f,g⟩ := midCounts (mirrorE n w)
      obtain ⟨i,j,k,l⟩ := mirCounts (middle n (mirrorE n w))
      simp [i,j,k,e,f,g,a,b,c,d]
