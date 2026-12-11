import OMAStatements.S_mo_72815
import Mathlib

open OMA.S_mo_72815

namespace OMA.P_mo_72815

def predecessor {N : Nat} (j : Fin N) : Fin N :=
  ⟨if j.val=0 then N-1 else j.val-1, by have hj := j.isLt; split_ifs <;> omega⟩

variable {R : CommRingData} {t : R.Carrier} {N : Nat} {hN : 0 < N}

lemma shiftval (n : Nat) (i : Fin N) :
    (cycShift hN n i).val = (i.val+n)%N := by
  induction n with
  | zero => simp [cycShift, Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    simp only [cycShift, cycNext, ih, Nat.mod_add_mod, Nat.add_assoc]

lemma shiftN (i : Fin N) : cycShift hN N i = i := by
  apply Fin.ext
  rw [shiftval, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma nextval (i : Fin N) :
    (cycNext hN i).val = if i.val+1 = N then 0 else i.val+1 := by
  change (i.val+1)%N = if i.val+1=N then 0 else i.val+1
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma prevNext (i : Fin N) : predecessor (cycNext hN i) = i := by
  apply Fin.ext
  change (if (cycNext hN i).val=0 then N-1 else (cycNext hN i).val-1) = i.val
  rw [nextval]
  have hi := i.isLt
  by_cases hh : i.val+1=N <;> simp [hh] <;> omega

lemma nextPrev (j : Fin N) : cycNext hN (predecessor j) = j := by
  apply Fin.ext
  rw [nextval]
  change (if (if j.val=0 then N-1 else j.val-1)+1=N then 0 else
    (if j.val=0 then N-1 else j.val-1)+1) = j.val
  have hj := j.isLt
  split_ifs <;> omega

def rotate (pos : 0 < N) : Fin N ≃ Fin N where
  toFun := cycNext pos
  invFun := predecessor
  left_inv := prevNext (hN := pos)
  right_inv := nextPrev (hN := pos)

lemma nextSurj : Function.Surjective (cycNext hN) := fun j => ⟨predecessor j,nextPrev j⟩
lemma nextInj : Function.Injective (cycNext hN) := by
  intro a b h
  have hh := congrArg (predecessor) h
  rw [prevNext,prevNext] at hh
  exact hh

variable (E : Fin N → RMod R)
variable (tr : ∀ i, RModHom R (E i) (E (cycNext hN i)))

abbrev put (i : Fin N) (x : (E i).Carrier) : ∀ j, (E j).Carrier := embed E i x

def opFun (s : ∀ i, (E i).Carrier) : ∀ i, (E i).Carrier :=
  Equiv.piCongrLeft (fun j => (E j).Carrier) (rotate hN) (fun i => by change (E (cycNext hN i)).Carrier; exact (tr i).toFun (s i))

lemma opAt (s : ∀ i, (E i).Carrier) (i : Fin N) :
    opFun E tr s (cycNext hN i) = (tr i).toFun (s i) := by
  change opFun E tr s ((rotate hN) i) = _
  exact Equiv.piCongrLeft_apply_apply _ _ _ _

def op : RModHom R (directSum E) (directSum E) where
  toFun := opFun E tr
  map_zero := by
    funext j
    obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
    change opFun E tr (fun a => (E a).zero) (cycNext hN i) = (E (cycNext hN i)).zero
    rw [opAt]; exact (tr i).map_zero
  map_add x y := by
    change (∀ a, (E a).Carrier) at x y
    funext j
    obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
    change opFun E tr (fun a => (E a).add (x a) (y a)) (cycNext hN i) =
      (E (cycNext hN i)).add (opFun E tr x (cycNext hN i)) (opFun E tr y (cycNext hN i))
    rw [opAt,opAt,opAt]; exact (tr i).map_add _ _
  map_smul r x := by
    change (∀ a, (E a).Carrier) at x
    funext j
    obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
    change opFun E tr (fun a => (E a).smul r (x a)) (cycNext hN i) =
      (E (cycNext hN i)).smul r (opFun E tr x (cycNext hN i))
    rw [opAt,opAt]; exact (tr i).map_smul _ _

lemma embedAt (i : Fin N) (x : (E i).Carrier) : put E i x i = x := by simp [put,embed]

lemma embedZero (i : Fin N) : put E i (E i).zero = (directSum E).zero := by
  funext j
  by_cases hj : i=j
  · subst j; simp [put,embed,directSum]
  · simp [put,embed,hj,directSum]

lemma embedAdd (i : Fin N) (x y : (E i).Carrier) :
    put E i ((E i).add x y) = (directSum E).add (put E i x) (put E i y) := by
  funext j
  by_cases hj : i=j
  · subst j; simp [put,embed,directSum]
  · simp [put,embed,hj,directSum,(E j).zero_add]

lemma embedSmul (i : Fin N) (r : R.Carrier) (x : (E i).Carrier) :
    put E i ((E i).smul r x) = (directSum E).smul r (put E i x) := by
  funext j
  by_cases hj : i=j
  · subst j; simp [put,embed,directSum]
  · simp [put,embed,hj,directSum,(E j).smul_zero]

lemma iterAt (U : (∀ j, (E j).Carrier) → (∀ j, (E j).Carrier))
    (hu : ∀ s i, U s (cycNext hN i) = (tr i).toFun (s i))
    (n : Nat) (i : Fin N) (s : ∀ j, (E j).Carrier) :
    iterFun U n s (cycShift hN n i) = parIter hN E tr n i (s i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change U (iterFun U n s) (cycNext hN (cycShift hN n i)) = _
    rw [hu,ih]; rfl

lemma castAt (s : ∀ j, (E j).Carrier) (i j : Fin N) (h : i=j) :
    (h ▸ s i) = s j := by subst j; rfl

def F (P : ParObj R t hN) : OrbObj R t hN where
  piece := P.piece
  uOp := op P.piece P.trans
  uOp_deg1 i x j hj := by
    obtain ⟨a,rfl⟩ := nextSurj (hN := hN) j
    change opFun (hN := hN) P.piece P.trans (put P.piece i x) (cycNext hN a) = _
    rw [opAt]
    have ha : i ≠ a := fun h => hj (congrArg (cycNext hN) h.symm)
    simp [put,embed,ha,(P.trans a).map_zero]
  uOp_pow_N s := by
    change (∀ j, (P.piece j).Carrier) at s
    funext i
    change iterFun (opFun (hN := hN) P.piece P.trans) N s i = _
    rw [← castAt P.piece (iterFun (opFun (hN := hN) P.piece P.trans) N s) _ i (shiftN i)]
    rw [iterAt _ _ _ (opAt _ _)]
    exact P.cycle_eq_t i (s i) (shiftN i)

def gtr (A : OrbObj R t hN) (i : Fin N) : RModHom R (A.piece i) (A.piece (cycNext hN i)) where
  toFun x := A.uOp.toFun (put A.piece i x) (cycNext hN i)
  map_zero := by rw [embedZero,A.uOp.map_zero]; rfl
  map_add x y := by rw [embedAdd,A.uOp.map_add]; rfl
  map_smul r x := by rw [embedSmul,A.uOp.map_smul]; rfl

def nsmulF (M : RMod R) : Nat → M.Carrier → M.Carrier
  | 0,_ => M.zero
  | n+1,x => M.add (nsmulF M n x) x

def modAdd (M : RMod R) : AddCommMonoid M.Carrier where
  zero := M.zero
  add := M.add
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm x M.zero).trans (M.zero_add x)
  nsmul := nsmulF M
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

lemma orbAt (A : OrbObj R t hN) (s : ∀ j, (A.piece j).Carrier) (i : Fin N) :
    A.uOp.toFun s (cycNext hN i) = (gtr A i).toFun (s i) := by
  letI : ∀ j, AddCommMonoid (A.piece j).Carrier := fun j => modAdd (A.piece j)
  let f : (∀ j, (A.piece j).Carrier) →+ (∀ j, (A.piece j).Carrier) :=
    { toFun := A.uOp.toFun, map_zero' := A.uOp.map_zero, map_add' := A.uOp.map_add }
  have hs : (∑ a : Fin N, (put A.piece a (s a) : ∀ j, (A.piece j).Carrier)) = s := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · exact embedAt _ _ _
    · intro a _ ha; simp [put,embed,ha]; rfl
    · simp
  change f s (cycNext hN i) = f (put A.piece i (s i)) (cycNext hN i)
  calc
    f s (cycNext hN i) = f (∑ a : Fin N, put A.piece a (s a)) (cycNext hN i) := congrArg (fun v => f v (cycNext hN i)) hs.symm
    _ = ∑ a : Fin N, f (put A.piece a (s a)) (cycNext hN i) := by rw [map_sum,Finset.sum_apply]
    _ = f (put A.piece i (s i)) (cycNext hN i) := ?_
  apply Finset.sum_eq_single i
  · intro a _ ha
    exact A.uOp_deg1 a (s a) _ (fun hh => ha (nextInj (hN := hN) hh.symm))
  · simp

def G (A : OrbObj R t hN) : ParObj R t hN where
  piece := A.piece
  trans := gtr A
  cycle_eq_t i x h := by
    have ht := iterAt A.piece (gtr A) _ (orbAt A) N i (put A.piece i x)
    rw [embedAt] at ht
    rw [← ht, castAt]
    have hp := congrArg (fun z : (directSum A.piece).Carrier => z i) (A.uOp_pow_N (put A.piece i x))
    exact hp.trans (congrArg ((A.piece i).smul t) (embedAt _ _ _))

lemma homEq {M L : RMod R} (f g : RModHom R M L) (h : f.toFun = g.toFun) : f=g := by
  cases f; cases g; cases h; rfl

lemma parEq (P Q : ParObj R t hN) (h : P.piece=Q.piece) (ht : HEq P.trans Q.trans) : P=Q := by
  cases P; cases Q; cases h; cases ht; rfl

lemma orbEq (A B : OrbObj R t hN) (h : A.piece=B.piece) (ht : HEq A.uOp B.uOp) : A=B := by
  cases A; cases B; cases h; cases ht; rfl

lemma GF (P : ParObj R t hN) : G (F P) = P := by
  apply parEq (G (F P)) P rfl
  apply heq_of_eq
  funext i
  apply homEq
  funext x
  change (P.piece i).Carrier at x
  change opFun (hN := hN) P.piece P.trans (put P.piece i x) (cycNext hN i) = _
  rw [opAt,embedAt]

lemma FG (A : OrbObj R t hN) : F (G A) = A := by
  apply orbEq (F (G A)) A rfl
  apply heq_of_eq
  apply homEq
  funext s j
  change (∀ j, (A.piece j).Carrier) at s
  obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
  change opFun (hN := hN) A.piece (gtr A) s (cycNext hN i) = _
  rw [opAt]
  exact (orbAt A s i).symm

def FH {P Q : ParObj R t hN} (f : ParHom P Q) : OrbHom (F P) (F Q) where
  comp := f.comp
  comm_u s j := by
    change (∀ a, (P.piece a).Carrier) at s
    obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
    change (f.comp (cycNext hN i)).toFun (opFun (hN := hN) P.piece P.trans s (cycNext hN i)) =
      opFun (hN := hN) Q.piece Q.trans (fun a => (f.comp a).toFun (s a)) (cycNext hN i)
    rw [opAt,opAt]; exact f.comm i (s i)

def GH {A B : OrbObj R t hN} (f : OrbHom A B) : ParHom (G A) (G B) where
  comp := f.comp
  comm i x := by
    change (A.piece i).Carrier at x
    change (f.comp (cycNext hN i)).toFun ((gtr A i).toFun x) = _
    have h := f.comm_u (put A.piece i x) (cycNext hN i)
    change (f.comp (cycNext hN i)).toFun ((gtr A i).toFun x) = _ at h
    let s : ∀ a, (B.piece a).Carrier := fun a => (f.comp a).toFun (put A.piece i x a)
    change _ = B.uOp.toFun s (cycNext hN i) at h
    have hs : s i = (f.comp i).toFun x := congrArg (f.comp i).toFun (embedAt _ _ _)
    exact h.trans ((orbAt B s i).trans (congrArg (gtr B i).toFun hs))

lemma parHEq {P Q : ParObj R t hN} (f g : ParHom P Q) (h : f.comp=g.comp) : f=g := by
  cases f; cases g; cases h; rfl

lemma orbHEq {A B : OrbObj R t hN} (f g : OrbHom A B) (h : f.comp=g.comp) : f=g := by
  cases f; cases g; cases h; rfl

def twTr (t : R.Carrier) (E : RMod R) (k i : Fin N) : RModHom R E E where
  toFun x := if i=k then E.smul t x else x
  map_zero := by split_ifs <;> simp [E.smul_zero]
  map_add x y := by by_cases h : i=k <;> simp [h,E.smul_add]
  map_smul r x := by
    by_cases h : i=k
    · simp only [h,if_true,← E.mul_smul,R.mul_comm t r]
    · simp [h]

lemma shifts_inj (i : Fin N) :
    Function.Injective (fun k : Fin N => cycShift hN k.val i) := by
  intro a b h
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [shiftval,shiftval] at hv
  have hm := Nat.ModEq.add_left_cancel' i.val (show i.val+a.val ≡ i.val+b.val [MOD N] from hv)
  change a.val % N = b.val % N at hm
  simpa only [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hm

lemma twIter (E : RMod R) (k i : Fin N) (x : E.Carrier) (m : Nat) (hm : m ≤ N) :
    parIter hN (fun _ => E) (twTr t E k) m i x =
    if ∃ l < m, cycShift hN l i = k then E.smul t x else x := by
  classical
  induction m with
  | zero => simp [parIter]
  | succ m ih =>
    have hm' : m < N := by omega
    have hp : (∃ l < m+1, cycShift hN l i = k) ↔
      cycShift hN m i = k ∨ ∃ l < m, cycShift hN l i = k := by
      constructor
      · rintro ⟨l,hl,h⟩
        by_cases he : l=m
        · exact Or.inl (he ▸ h)
        · exact Or.inr ⟨l,by omega,h⟩
      · rintro (h|⟨l,hl,h⟩)
        · exact ⟨m,by omega,h⟩
        · exact ⟨l,by omega,h⟩
    have hn : cycShift hN m i = k → ¬ ∃ l < m, cycShift hN l i = k := by
      rintro h ⟨l,hl,he⟩
      have hh := shifts_inj (hN := hN) i (a₁ := ⟨l,by omega⟩) (a₂ := ⟨m,hm'⟩) (he.trans h.symm)
      exact (Nat.ne_of_lt hl) (congrArg Fin.val hh)
    simp only [parIter,ih (by omega),twTr,hp]
    by_cases h : cycShift hN m i = k
    · simp [h,hn h]
    · simp [h]

lemma constCast {α : Type} {i j : Fin N} (h : i=j) (x : α) :
    Eq.rec (motive := fun _ _ => α) x h = x := by cases h; rfl

def tw (t : R.Carrier) (E : RMod R) (k : Fin N) : ParObj R t hN where
  piece := fun _ => E
  trans := twTr t E k
  cycle_eq_t i x h := by
    have hc : ∃ l < N, cycShift hN l i = k := by
      obtain ⟨l,hl⟩ := Finite.surjective_of_injective (shifts_inj i) k
      exact ⟨l.val,l.isLt,hl⟩
    have ht := twIter (hN := hN) (t := t) E k i x N le_rfl
    rw [if_pos hc] at ht
    exact (constCast h _).trans ht

end OMA.P_mo_72815

open OMA.P_mo_72815

theorem OMA.solution : type_of% @OMA.S_mo_72815.main := by
  intro R t N hN
  refine ⟨⟨F,G,@FH R t N hN,@GH R t N hN,GF,FG,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro P; apply orbHEq; rfl
  · intro P Q S g f; apply orbHEq; rfl
  · intro A; apply parHEq; rfl
  · intro A B C g f; apply parHEq; rfl
  · intro P Q f g h
    apply parHEq
    exact congrArg OrbHom.comp h
  · intro P Q f
    refine ⟨⟨f.comp,?_⟩,?_⟩
    · intro i x
      let c : ∀ a, RModHom R (P.piece a) (Q.piece a) := f.comp
      have hh := f.comm_u (put P.piece i x) (cycNext hN i)
      change (c (cycNext hN i)).toFun (opFun (hN := hN) P.piece P.trans (put P.piece i x) (cycNext hN i)) =
        opFun (hN := hN) Q.piece Q.trans (fun a => (c a).toFun (put P.piece i x a)) (cycNext hN i) at hh
      rwa [opAt,opAt,embedAt] at hh
    · apply orbHEq; rfl
  · intro E
    let k : Fin N := ⟨N-1,by omega⟩
    refine ⟨F (tw t E k),rfl,?_⟩
    intro s j
    change opFun (hN := hN) (fun _ => E) (twTr t E k) s j = _
    obtain ⟨i,rfl⟩ := nextSurj (hN := hN) j
    rw [opAt]
    change (if i=k then E.smul t (s i) else s i) = _
    by_cases h : i.val+1=N
    · have hi : i=k := Fin.ext (by dsimp [k]; omega)
      have hj : (cycNext hN i).val=0 := by simp [nextval,h]
      rw [if_pos hi,if_pos hj,hi]
    · have hi : i≠k := fun he => h (by rw [he]; dsimp [k]; omega)
      have hj : (cycNext hN i).val=i.val+1 := by simp [nextval,h]
      have hj' : (cycNext hN i).val≠0 := by omega
      have he : (⟨(cycNext hN i).val-1,by omega⟩ : Fin N)=i := by apply Fin.ext; simp [hj]
      simp [hi,hj',he]
  · intro E k
    exact ⟨tw t E k,rfl,fun i x => rfl⟩
