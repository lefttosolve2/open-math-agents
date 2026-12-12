import OMAStatements.S_mo_194415
import Mathlib

-- Problem: mo-194415
-- Upstream: https://mathoverflow.net/questions/194415
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_194415
open OMA.S_mo_194415
abbrev M (a b : Nat) := memHF a b = true
lemma ext {x y : Nat} (h : ∀ a, M a x ↔ M a y) : x = y :=
  Nat.eq_of_testBit_eq fun a => Bool.eq_iff_iff.mpr (h a)
lemma emp (a : Nat) : ¬ M a 0 := by simp [M, memHF]
lemma small {a b : Nat} (h : M a b) : a < b := by
  by_contra! e
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (e.trans_lt (Nat.lt_two_pow_self (n := a)))).symm.trans h)
lemma mor (a x y : Nat) : M a (x ||| y) ↔ M a x ∨ M a y := by
  simp [M, memHF, Nat.testBit_or]
lemma pow (a x : Nat) : M a (2^x) ↔ a = x := by
  simp [M, memHF, Nat.testBit_two_pow, eq_comm]
lemma pair (a x y : Nat) : M a (pairHF x y) ↔ a = x ∨ a = y := by
  simp [pairHF, mor, pow]
lemma diff (a x y : Nat) : M a (diffHF x y) ↔ M a x ∧ ¬ M a y := by
  simp [M, memHF, diffHF, Nat.testBit_bitwise (f := fun a b => a && !b) rfl]
lemma un (a x : Nat) : M a (unionHF x) ↔ ∃ z, M z x ∧ M a z := by
  have aux (n) : M a (unionHFAux x n) ↔ ∃ z, z < n ∧ M z x ∧ M a z := by
    induction n with
    | zero => simp [unionHFAux, emp]
    | succ n ih =>
      rw [unionHFAux]
      split <;> simp only [mor, ih, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq] <;> unfold M at * <;> grind
  unfold unionHF
  rw [aux]
  exact ⟨fun ⟨z,_,h⟩ => ⟨z,h⟩, fun ⟨z,h,t⟩ => ⟨z,small h,h,t⟩⟩
lemma ord (n z : Nat) : M z (vnOrd n) ↔ ∃ i, i < n ∧ z = vnOrd i := by
  induction n with
  | zero => simp [vnOrd, emp]
  | succ n ih =>
    rw [vnOrd, mor, pow, ih]
    simp only [Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
    grind
lemma mono : StrictMono vnOrd := fun i j h => small ((ord j _).mpr ⟨i,h,rfl⟩)
lemma pred (n) : unionHF (vnOrd (n+1)) = vnOrd n := by
  apply ext
  intro a
  rw [un, ord]
  constructor
  · rintro ⟨z,h,t⟩
    obtain ⟨i,hi,rfl⟩ := (ord _ _).mp h
    obtain ⟨j,hj,rfl⟩ := (ord _ _).mp t
    exact ⟨j,by omega,rfl⟩
  · exact fun h => ⟨_,(ord _ _).mpr ⟨n,by omega,rfl⟩,(ord _ _).mpr h⟩
lemma image (x a : Nat) (f : Nat → Nat) (n) :
    M a (collectImage x n (fun j _ => f j)) ↔ ∃ j, j < n ∧ M j x ∧ a = f j := by
  induction n with
  | zero => simp [collectImage, emp]
  | succ n ih =>
    rw [collectImage]
    split <;> simp only [mor, pow, ih, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq] <;> unfold M at * <;> grind

def hist (f : Nat → Nat) (n : Nat) :=
  collectImage (vnOrd n) (vnOrd n) (fun j _ => f j)
lemma mh (f n a) : M a (hist f n) ↔ ∃ i, i < n ∧ a = f (vnOrd i) := by
  unfold hist
  rw [image]
  constructor
  · rintro ⟨j,_,h,rfl⟩
    obtain ⟨i,t,rfl⟩ := (ord _ _).mp h
    exact ⟨i,t,rfl⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_,mono h,(ord _ _).mpr ⟨i,h,rfl⟩,rfl⟩
def joinHF (x y : Nat) := unionHF (pairHF x y)
lemma joinM (a x y) : M a (joinHF x y) ↔ M a x ∨ M a y := by
  simp only [joinHF, un, pair]
  grind
def pack (s v : Nat) := joinHF s (pairHF 0 (vnOrd (v+2)))
lemma mpk (a s v) : M a (pack s v) ↔ M a s ∨ a = 0 ∨ a = vnOrd (v+2) := by
  rw [pack, joinM, pair]
def readHF (s : Nat) :=
  unionHF (unionHF (unionHF (diffHF (unionHF (diffHF s (unionHF s)))
    (joinHF s (pairHF 0 0)))))
lemma single {x y : Nat} (h : ∀ a, M a x ↔ a = y) : unionHF x = y := by
  apply ext
  intro a
  simp only [un, h, exists_eq_left]
lemma decode (f v : Nat → Nat) (n : Nat)
    (h : ∀ i, i ≤ n → f (vnOrd i) = pack (hist f i) (v i)) :
    readHF (hist f (n+1)) = vnOrd (v n) := by
  have last : unionHF (diffHF (hist f (n+1)) (unionHF (hist f (n+1)))) = f (vnOrd n) := by
    apply single
    intro a
    rw [diff, mh, un]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,t⟩
      by_cases e : i = n
      · rw [e]
      exfalso
      apply t
      refine ⟨_,(mh _ _ _).mpr ⟨n,by omega,rfl⟩,?_⟩
      conv => rhs; rw [h n le_rfl]
      exact (mpk _ _ _).mpr (.inl ((mh _ _ _).mpr ⟨i,by omega,rfl⟩))
    · rintro rfl
      refine ⟨⟨n,by omega,rfl⟩,?_⟩
      rintro ⟨z,hz,t⟩
      obtain ⟨i,hi,rfl⟩ := (mh _ _ _).mp hz
      have l := small t
      by_cases e : i = n
      · subst i; omega
      have b : M (f (vnOrd i)) (f (vnOrd n)) := by
        rw [h n le_rfl, mpk, mh]
        exact .inl ⟨i,by omega,rfl⟩
      exact (small b).not_ge l.le
  have high (i : Nat) : vnOrd 1 < vnOrd (v i + 2) := mono (by omega)
  have miss : ¬ M (vnOrd (v n+2)) (hist f (n+1)) := by
    rw [mh]
    rintro ⟨i,hi,e⟩
    have t : M (vnOrd 1) (f (vnOrd i)) := e ▸ (ord _ _).mpr ⟨1,by omega,rfl⟩
    rw [h i (by omega), mpk, mh] at t
    rcases t with ⟨j,hj,ej⟩|t|t
    · have b : M (vnOrd (v j+2)) (f (vnOrd j)) := by
        rw [h j (by omega), mpk]
        exact .inr (.inr rfl)
      exact (high j).not_ge ((small b).le.trans ej.ge)
    · exact (mono (Nat.zero_lt_succ 0)).ne' t
    · exact (high i).ne t
  unfold readHF
  rw [last, h n le_rfl]
  have r : unionHF (diffHF (pack (hist f n) (v n))
      (joinHF (hist f (n+1)) (pairHF 0 0))) = vnOrd (v n+2) := by
    apply single
    intro a
    rw [diff, mpk, joinM, pair]
    have sub : M a (hist f n) → M a (hist f (n+1)) := by
      simp only [mh]
      grind
    have nz : 0 < vnOrd (v n+2) := mono (show 0 < v n+2 by omega)
    grind
  rw [r, pred, pred]

variable {k : Nat}
def P (x y : PRSet k) := PRSet.comp PRSet.pair ![x,y]
def U (x : PRSet k) := PRSet.comp PRSet.union ![x]
def D (x y : PRSet k) := PRSet.comp PRSet.diff ![x,y]
def C (x y a b : PRSet k) := PRSet.comp PRSet.cond ![x,y,a,b]
def J (x y : PRSet k) := U (P x y)
def S (x : PRSet k) := J x (P x x)
def R (s : PRSet k) := U (U (U (D (U (D s (U s))) (J s (P (.empty k) (.empty k))))))
lemma ep (x y : PRSet k) (v) : evalPRSet (P x y) v = pairHF (evalPRSet x v) (evalPRSet y v) := by
  rw [P, evalPRSet, evalPRSet]; rfl
lemma eu (x : PRSet k) (v) : evalPRSet (U x) v = unionHF (evalPRSet x v) := by
  rw [U, evalPRSet, evalPRSet]; rfl
lemma ed (x y : PRSet k) (v) : evalPRSet (D x y) v = diffHF (evalPRSet x v) (evalPRSet y v) := by
  rw [D, evalPRSet, evalPRSet]; rfl
lemma ec (x y a b : PRSet k) (v) : evalPRSet (C x y a b) v =
    if memHF (evalPRSet x v) (evalPRSet y v) then evalPRSet a v else evalPRSet b v := by
  rw [C, evalPRSet, evalPRSet]; rfl
lemma ej (x y : PRSet k) (v) : evalPRSet (J x y) v = joinHF (evalPRSet x v) (evalPRSet y v) := by
  rw [J, eu, ep, joinHF]
lemma er (x : PRSet k) (v) : evalPRSet (R x) v = readHF (evalPRSet x v) := by
  simp only [R, eu, ed, ej, ep, evalPRSet, readHF]
lemma es (x : PRSet k) (v n) (h : evalPRSet x v = vnOrd n) :
    evalPRSet (S x) v = vnOrd (n+1) := by
  rw [S, ej, ep, h, vnOrd]
  apply ext
  intro a
  simp [joinM, pair, mor, pow]

def env (w : Fin (k+2) → Nat) (y s : Nat) (i : Fin (k+3)) :=
  if h : i.val < k+1 then w ⟨i.val,by omega⟩ else if i.val = k+1 then y else s
def dupV (v : Fin (k+1) → Nat) (i : Fin (k+2)) :=
  if h : i.val < k then vnOrd (v ⟨i.val,by omega⟩) else vnOrd (v ⟨k,by omega⟩)
def Y (k : Nat) : PRSet (k+3) := .proj ⟨k+1,by omega⟩
def H (k : Nat) : PRSet (k+3) := .proj ⟨k+2,by omega⟩
def body (b : PRSet k) (t : PRSet (k+2)) : PRSet (k+3) :=
  C (.empty _) (Y k)
    (.comp t (fun i => if h : i.val < k then .proj ⟨i.val,by omega⟩
      else if i.val = k then U (Y k) else R (H k)))
    (.comp b (fun i => .proj ⟨i.val,by omega⟩))
def wrap (x : PRSet (k+3)) :=
  C (Y k) (.proj ⟨k,by omega⟩) (J (H k) (P (.empty _) (S (S x)))) x
def front (v : Fin (k+1) → Nat) (i : Fin k) := v ⟨i.val,by omega⟩
def Sim (a : PRNat k) (b : PRSet k) :=
  ∀ v, evalPRSet b (fun i => vnOrd (v i)) = vnOrd (evalPRNat a v)
lemma ey (v : Fin (k+1) → Nat) (y s) :
    evalPRSet (Y k) (env (dupV v) y s) = y := by
  simp [Y, evalPRSet, env]
lemma eh (v : Fin (k+1) → Nat) (y s) :
    evalPRSet (H k) (env (dupV v) y s) = s := by
  simp [H, evalPRSet, env]
lemma runBody {a : PRNat k} {t : PRNat (k+2)} {b : PRSet k} {u : PRSet (k+2)}
    (hb : Sim a b) (hu : Sim t u) (v : Fin (k+1) → Nat) (f : Nat → Nat) (n)
    (ih : ∀ i, i < n → f (vnOrd i) = pack (hist f i)
      (evalPRNatRec (evalPRNat a) (evalPRNat t) (front v) i)) :
    evalPRSet (body b u) (env (dupV v) (vnOrd n) (hist f n)) =
      vnOrd (evalPRNatRec (evalPRNat a) (evalPRNat t) (front v) n) := by
  rw [body, ec, ey, evalPRSet]
  cases n with
  | zero =>
    rw [if_neg (show memHF 0 (vnOrd 0) ≠ true from emp 0), evalPRSet, evalPRNatRec, ← hb]
    congr 1
    funext i
    simp [evalPRSet, env, dupV, front, i.isLt, Nat.lt_succ_of_lt i.isLt]
  | succ n =>
    have h : M 0 (vnOrd (n+1)) := (ord _ _).mpr ⟨0,by omega,rfl⟩
    unfold M at h
    rw [if_pos h, evalPRSet, evalPRNatRec, ← hu]
    congr 1
    funext i
    by_cases e : i.val < k
    · simp [e, evalPRSet, env, dupV, front, Nat.lt_succ_of_lt e]
    · have d := decode f (evalPRNatRec (evalPRNat a) (evalPRNat t) (front v)) n
        (fun i hi => ih i (by omega))
      by_cases q : i.val = k <;> simp [e, q, eu, ey, pred, er, eh, d]
lemma recSim {a : PRNat k} {t : PRNat (k+2)} {b : PRSet k} {u : PRSet (k+2)}
    (hb : Sim a b) (hu : Sim t u) : ∃ x, Sim (.prec a t) x := by
  refine ⟨.comp (.epsRec (wrap (body b u))) (fun i =>
    if h : i.val < k then .proj ⟨i.val,by omega⟩ else .proj ⟨k,by omega⟩), ?_⟩
  intro v
  rw [evalPRSet, evalPRNat]
  have e : (fun i : Fin (k+2) => evalPRSet
      (if h : i.val < k then PRSet.proj (k := k+1) ⟨i.val,by omega⟩ else .proj ⟨k,by omega⟩)
      (fun j => vnOrd (v j))) = dupV v := by
    funext i
    unfold dupV
    split <;> rw [evalPRSet]
  rw [e, evalPRSet]
  let N := v ⟨k,by omega⟩
  let g := evalPRNatRec (evalPRNat a) (evalPRNat t) (front v)
  let step := fun y s => evalPRSet (wrap (body b u)) (env (dupV v) y s)
  let f := evalEpsRec step
  have eq (n) (ih : ∀ i, i < n → f (vnOrd i) = pack (hist f i) (g i)) :
      f (vnOrd n) = if M (vnOrd n) (vnOrd N) then pack (hist f n) (g n) else vnOrd (g n) := by
    have r := runBody hb hu v f n ih
    have z : f (vnOrd n) = step (vnOrd n) (hist f n) := by
      unfold f
      rw [evalEpsRec]
      rfl
    rw [z]
    unfold step wrap
    rw [ec, ey, ej, eh, ep, evalPRSet, es _ _ _ (es _ _ _ r), r, evalPRSet]
    have w : env (dupV v) (vnOrd n) (hist f n) ⟨k,by omega⟩ = vnOrd N := by
      simp [env, dupV, N]
    rw [w]
    rfl
  have aux (n) (hn : n < N) : f (vnOrd n) = pack (hist f n) (g n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [eq n (fun i hi => ih i hi (by omega)), if_pos ((ord _ _).mpr ⟨n,hn,rfl⟩)]
  have l : dupV v ⟨k+1,by omega⟩ = vnOrd N := by simp [dupV, N]
  rw [l]
  change f (vnOrd N) = vnOrd (g N)
  rw [eq N aux, if_neg (fun h => (small h).false)]
lemma sim (a : PRNat k) : ∃ b, Sim a b := by
  induction a with
  | zero => exact ⟨.empty _,fun v => by rw [evalPRSet, evalPRNat, vnOrd]⟩
  | succ =>
    refine ⟨S (.proj ⟨0,by decide⟩),fun v => ?_⟩
    rw [evalPRNat]
    exact es _ _ _ (by rw [evalPRSet])
  | proj i => exact ⟨.proj i,fun v => by rw [evalPRSet, evalPRNat]⟩
  | comp g hs ig ih =>
    obtain ⟨b,hb⟩ := ig
    choose u hu using ih
    refine ⟨.comp b u,fun v => ?_⟩
    rw [evalPRSet, evalPRNat, ← hb]
    exact congrArg (evalPRSet b) (funext fun i => hu i v)
  | prec _ _ ia it =>
    obtain ⟨b,hb⟩ := ia
    obtain ⟨u,hu⟩ := it
    exact recSim hb hu

lemma same (m n) : OMA.S_mo_194415.ack m n = _root_.ack m n := by
  induction m generalizing n with
  | zero => rw [OMA.S_mo_194415.ack, ack_zero]
  | succ m ih =>
    induction n with
    | zero => rw [OMA.S_mo_194415.ack, ack_succ_zero, ih]
    | succ n j => rw [OMA.S_mo_194415.ack, ack_succ_succ, ih, j]

lemma tuple (v : Fin k → Nat) (N) : maxTuple v ≤ N ↔ ∀ i, v i ≤ N := by
  induction k with
  | zero => simp [maxTuple]
  | succ k ih =>
    rw [maxTuple, show Nat.max = (max : Nat → Nat → Nat) from rfl, max_le_iff] 
    have e := ih (fun i => v ⟨i.val,by omega⟩)
    constructor
    · intro h i
      by_cases l : i.val < k
      · exact e.mp h.1 ⟨i.val,l⟩
      · have q : i = ⟨k,by omega⟩ := Fin.ext (by simp; omega)
        rw [q]
        exact h.2
    · intro h
      exact ⟨e.mpr (fun i => h _), h _⟩
lemma coord (v : Fin k → Nat) (i) : v i ≤ maxTuple v :=
  (tuple v _).mp le_rfl i
lemma bound (a : PRNat k) : ∃ r, ∀ v, evalPRNat a v < _root_.ack r (maxTuple v) := by
  induction a with
  | zero =>
    exact ⟨0,fun v => by rw [evalPRNat]; exact ack_pos _ _⟩
  | succ =>
    refine ⟨1,fun v => ?_⟩
    rw [evalPRNat, ack_one]
    have := coord v ⟨0,by decide⟩
    omega
  | proj i =>
    refine ⟨0,fun v => ?_⟩
    rw [evalPRNat]
    exact (coord v i).trans_lt (lt_ack_right _ _)
  | comp g hs ig ih =>
    obtain ⟨r,hr⟩ := ig
    choose s h using ih
    let m := maxTuple s
    refine ⟨max r m + 2,fun v => ?_⟩
    rw [evalPRNat]
    apply lt_trans _ (ack_ack_lt_ack_max_add_two r m _)
    apply lt_of_lt_of_le (hr _)
    apply ack_mono_right
    apply (tuple _ _).mpr
    intro i
    exact (h i v).le.trans (ack_mono_left _ (coord s i))
  | @prec k a t ia it =>
    obtain ⟨r,hr⟩ := ia
    obtain ⟨s,hs⟩ := it
    let m := max r s
    refine ⟨max (m+1) 2 + 2,fun v => ?_⟩
    let w := front v
    let N := maxTuple v
    have le : maxTuple w ≤ N := (tuple _ _).mpr (fun i => coord v _)
    have aux (n) : evalPRNatRec (evalPRNat a) (evalPRNat t) w n <
        _root_.ack (m+1) (N+n) := by
      induction n with
      | zero =>
        rw [evalPRNatRec]
        exact (hr w).trans_le (ack_le_ack ((le_max_left r s).trans (Nat.le_succ m)) le)
      | succ n ih =>
        rw [evalPRNatRec, ← Nat.add_assoc, ack_succ_succ]
        apply lt_of_lt_of_le (hs _)
        apply ack_le_ack (le_max_right r s)
        apply (tuple _ _).mpr
        intro i
        have big := lt_ack_right (m+1) (N+n)
        split
        · exact (coord w _).trans (le.trans (by omega))
        · split
          · omega
          · exact ih.le
    rw [evalPRNat]
    apply lt_trans _ (ack_ack_lt_ack_max_add_two (m+1) 2 N)
    apply lt_of_lt_of_le (aux (v ⟨k,by omega⟩))
    apply ack_mono_right
    rw [ack_two]
    have h : v ⟨k,by omega⟩ ≤ N := coord v _
    omega

end OMA.Aux_mo_194415

open OMA.Aux_mo_194415 OMA.S_mo_194415

theorem OMA.solution : type_of% @OMA.S_mo_194415.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ord, pred⟩, fun _ a => sim a, ?_, ?_⟩
  · exact fun _ _ h => Nat.eq_of_testBit_eq h
  · intro a
    simp [memHF]
  · exact fun x y a => pair a x y
  · exact fun x a => un a x
  · intro x y a
    simpa only [M, Bool.not_eq_true] using diff a x y
  · exact fun _ _ h => small h
  · exact fun _ _ h => mono.injective h
  · intro k a
    obtain ⟨r,h⟩ := bound a
    exact ⟨r,fun v => by rw [same]; exact h v⟩
  · rintro ⟨a,h⟩
    obtain ⟨r,b⟩ := bound a
    have e := b (fun _ => r)
    rw [h, same] at e
    exact e.not_ge (ack_mono_right _ ((tuple _ _).mpr (fun _ => le_rfl)))
