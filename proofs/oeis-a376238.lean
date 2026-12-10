import OMAStatements.S_oeis_a376238
import Mathlib.Data.Nat.Find
import Mathlib.Tactic

namespace Conjectures.ColumnDeletion
export OMA.S_oeis_a376238 (Word Board tri skip initial oldCol oldSlot advance choose board game kept erase layers entry firstOfRun)
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
open Classical

def q0 (w : Word) : ℕ → ℕ → ℕ
  | 0,x => x
  | t+1,x => q0 w t (skip (w t) x)
def address (w : Word) (t : ℕ) := q0 w t (w t)
noncomputable def place (w : Word) (j : ℕ) :=
  if h : ∃ t,address w t=j then w (Nat.find h) else 0

theorem q1 (j : ℕ) : StrictMono (skip j) := by
  intro a b h;unfold skip;split_ifs <;> omega
theorem q2 (j x : ℕ) : skip j x≠j := by unfold skip;split_ifs <;> omega
theorem q3 (j x : ℕ) : x≤skip j x ∧ skip j x≤x+1 := by unfold skip;split_ifs <;> omega
theorem q4 (w : Word) (t : ℕ) : StrictMono (q0 w t) := by
  induction t with
  | zero => exact strictMono_id
  | succ t ih => exact ih.comp (q1 _)

theorem q5 (w : Word) (t x : ℕ) : x≤q0 w t x ∧ q0 w t x≤t+x := by
  induction t generalizing x with
  | zero => simp [q0]
  | succ t ih =>
    rw [q0];have a:=ih (skip (w t) x);have b:=q3 (w t) x;omega

theorem q6 (w : Word) {t u : ℕ} (h : t≤u) (x : ℕ) :
    q0 w t x≤q0 w u x := by
  induction u,h using Nat.le_induction with
  | base => rfl
  | succ u _ ih => exact ih.trans ((q4 w u).monotone (q3 _ _).1)

theorem q7 {w : Word} {t u : ℕ} (h : t≤u) (x : ℕ) :
    ∃ y,q0 w u x=q0 w t y := by
  induction u,h using Nat.le_induction generalizing x with
  | base => exact ⟨x,rfl⟩
  | succ u _ ih => exact ih (skip (w u) x)

theorem q8 (w : Word) {t u : ℕ} (h : t<u) (x : ℕ) :
    address w t≠q0 w u x := by
  obtain ⟨y,e⟩:=q7 (w:=w) (show t+1≤u by omega) x
  rw [e,q0,address];exact fun bad => (q2 (w t) y) ((q4 w t).injective bad).symm

theorem q9 (w : Word) : Function.Injective (address w) := by
  intro t u e
  rcases lt_trichotomy t u with h|h|h
  · exact ((q8 w h (w u)) e).elim
  · exact h
  · exact ((q8 w h (w t)) e.symm).elim

theorem qa (w : Word) (t : ℕ) : place w (address w t)=w t := by
  have h : ∃ u,address w u=address w t := ⟨t,rfl⟩
  rw [place,dif_pos h,(q9 w) (Nat.find_spec h)]

theorem qb {w : Word} {j : ℕ} (h : ¬∃ t,address w t=j) : place w j=0 := by
  rw [place,dif_neg h]

theorem qc (w : Word) (t j : ℕ) :
    (∃ u,u<t ∧ address w u=j) ∨ ∃ x,q0 w t x=j := by
  induction t with
  | zero => exact Or.inr ⟨j,rfl⟩
  | succ t ih =>
    rcases ih with ⟨u,lt,e⟩|⟨x,e⟩
    · exact Or.inl ⟨u,by omega,e⟩
    · rcases lt_trichotomy x (w t) with h|h|h
      · exact Or.inr ⟨x,by simpa [q0,skip,h] using e⟩
      · exact Or.inl ⟨t,by omega,by simpa only [address,←h] using e⟩
      · exact Or.inr ⟨x-1,by rwa [q0,skip,if_neg (by omega),Nat.sub_add_cancel (by omega)]⟩

theorem qd {w : Word} {t b : ℕ} (h : ∀ s<t,w s≤b) :
    ∀ x,b≤x → q0 w t x=t+x := by
  induction t with
  | zero => intro x _;simp [q0]
  | succ t ih =>
    intro x hx
    rw [q0,skip,if_neg (by have:=h t (by omega);omega),
      ih (fun s hs => h s (by omega)) _ (by omega)]
    omega

end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion

def qe (r t : ℕ) := r*t+tri t
def embed (r t i : ℕ) := i+tri (min t (i/r))

def qf (r : ℕ) (w : Word) := ∀ t,
  (∀ u<r,w (qe r t+u)≤t) ∧
  (∀ j<t+1,w (qe r t+r+j)=t+1)

theorem qg : Monotone tri := monotone_nat_of_le_succ (by intro n;rw [tri];omega)
theorem qh (t : ℕ) : 2*tri t=t*(t+1) := by
  induction t with | zero => rfl | succ t ih => rw [tri];nlinarith

theorem qi (r t : ℕ) : qe r (t+1)=qe r t+r+t+1 := by
  unfold qe;rw [tri];ring
theorem qj (r : ℕ) : StrictMono (qe r) :=
  strictMono_nat_of_lt_succ (by intro t;rw [qi];omega)

theorem qk (r n : ℕ) : ∃ t u,u<r+t+1 ∧ n=qe r t+u := by
  induction n with
  | zero => exact ⟨0,0,by omega,rfl⟩
  | succ n ih =>
    obtain ⟨t,u,hu,e⟩:=ih
    by_cases z : u+1<r+t+1
    · exact ⟨t,u+1,z,by omega⟩
    · exact ⟨t+1,0,by omega,by rw [qi];omega⟩

theorem ql {r t s u v : ℕ} (hu : u<r+t+1) (hv : v<r+s+1)
    (e : qe r t+u=qe r s+v) : t=s ∧ u=v := by
  have one (a b f g : ℕ) (lt : a<b) (small : f<r+a+1) :
      qe r a+f<qe r b+g := by
    have h:=(qj r).monotone (show a+1≤b by omega)
    rw [qi] at h;omega
  rcases lt_trichotomy t s with h|h|h
  · have:=one t s u v h hu;omega
  · subst s;omega
  · have:=one s t v u h hv;omega

theorem qm {r : ℕ} (hr : 0<r) (i : ℕ) :
    kept r i=qe r (i/r)+i%r := by
  have :=Nat.mod_add_div i r;unfold kept qe;omega

theorem qn {r t u : ℕ} (hu : u<r) : kept r (r*t+u)=qe r t+u := by
  have e : (r*t+u)/r=t := by
    rw [Nat.mul_add_div (by omega : 0<r),Nat.div_eq_of_lt hu,Nat.add_zero]
  rw [kept,e,qe];omega

theorem qo {r : ℕ} (hr : 0<r) (i : ℕ) : i%r<r+i/r+1 :=
  lt_of_lt_of_le (Nat.mod_lt i hr) ((Nat.le_add_right r (i/r)).trans (Nat.le_succ _))

theorem qp {r : ℕ} (hr : 0<r) : Function.Injective (kept r) := by
  intro a b e
  rw [qm hr,qm hr] at e
  have dr:=ql (r:=r) (t:=a/r) (s:=b/r) (u:=a%r) (v:=b%r) (qo hr a) (qo hr b) e
  have eq : r*(a/r)=r*(b/r) := congrArg (r*·) dr.1
  have :=Nat.mod_add_div a r;have :=Nat.mod_add_div b r;omega

theorem qq {r t j i : ℕ} (hr : 0<r) (hj : j<t+1) :
    kept r i≠qe r t+r+j := by
  rw [qm hr];intro e
  have :=ql (r:=r) (t:=i/r) (s:=t) (u:=i%r) (v:=r+j) (qo hr i) (by omega : r+j<r+t+1)
    (show qe r (i/r)+i%r=qe r t+(r+j) by omega)
  have :=Nat.mod_lt i hr;omega

theorem qr {r t i : ℕ} (hr : 0<r) (h : i<r*(t+1)) :
    embed r t i=kept r i := by
  have lt : i/r<t+1 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [Nat.mul_comm] using h)
  rw [embed,kept,min_eq_right (by omega)]
theorem qs {r t i : ℕ} (hr : 0<r) (h : r*t≤ i) :
    embed r t i=i+tri t := by
  have le : t≤ i/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using h)
  rw [embed,min_eq_left le]

end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion

theorem qt {w v : Word} {a b l : ℕ} {f : ℕ → ℕ}
    (init : ∀ x,q0 w a x=f (q0 v b x))
    (labels : ∀ j<l,w (a+j)=v (b+j)) :
    ∀ j≤l, ∀ x,q0 w (a+j) x=f (q0 v (b+j) x) := by
  intro j;induction j with
  | zero => intro _ x;exact init x
  | succ j ih =>
    intro le x
    change q0 w (a+j) (skip (w (a+j)) x)=f (q0 v (b+j) (skip (v (b+j)) x))
    rw [labels j (by omega)];exact ih (by omega) _

theorem qu {w : Word} {a l k : ℕ} (h : ∀ j<l,w (a+j)=k) :
    ∀ j≤l, ∀ x,q0 w (a+j) x=q0 w a (if x<k then x else x+j) := by
  intro j;induction j with
  | zero => intro _ x;simp
  | succ j ih =>
    intro le x
    change q0 w (a+j) (skip (w (a+j)) x)=_
    rw [h j (by omega),ih (by omega),skip]
    by_cases lt : x<k
    · simp [lt]
    · simp [lt,show ¬x+1<k by omega];congr 1;omega

theorem qv {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) (t : ℕ) :
    ∀ j<r*(t+1),erase r w j≤t := by
  intro j hj
  have q : j/r<t+1 := (Nat.div_lt_iff_lt_mul hr).mpr (by simpa [mul_comm] using hj)
  exact le_trans (by simpa only [erase,qm hr] using (h (j/r)).1 (j%r) (Nat.mod_lt _ hr)) (by omega)

theorem qw {w : Word} {r t : ℕ} (hr : 0<r)
    (h : ∀ x,q0 w (qe r t) x=embed (r+1) t (q0 (erase r w) (r*t) x)) :
    ∀ j≤r, ∀ x,q0 w (qe r t+j) x=
      embed (r+1) t (q0 (erase r w) (r*t+j) x) := by
  apply qt h
  intro j hj;rw [erase,qn hj]

theorem qx {r t : ℕ} {v : Word}
    (tail : ∀ x,t≤x → q0 v (r*(t+1)) x=r*(t+1)+x) (x : ℕ) :
    embed (r+1) t (q0 v (r*(t+1)) (if x<t+1 then x else x+(t+1)))=
      embed (r+1) (t+1) (q0 v (r*(t+1)) x) := by
  have e : (r+1)*(t+1)=r*(t+1)+(t+1) := by ring
  by_cases h : x<t+1
  · rw [if_pos h]
    have ub:=(q5 v (r*(t+1)) x).2
    have b : q0 v (r*(t+1)) x<(r+1)*(t+1) := by omega
    rw [qr (by omega) b,qr (by omega) (show q0 v (r*(t+1)) x<(r+1)*(t+1+1) by nlinarith)]
  · rw [if_neg h,tail (x+(t+1)) (by omega),tail x (by omega)]
    have a : (r+1)*t≤r*(t+1)+(x+(t+1)) := by nlinarith
    have b : (r+1)*(t+1)≤r*(t+1)+x := by omega
    rw [qs (by omega) a,qs (by omega) b,tri];omega

theorem qy {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) (t : ℕ) :
    ∀ x,q0 w (qe r t) x=embed (r+1) t (q0 (erase r w) (r*t) x) := by
  induction t with
  | zero => intro x;simp [qe,q0,embed,tri]
  | succ t ih =>
    intro x
    have m:=qw hr ih r le_rfl
    have b:=qu ((h t).2) (t+1) le_rfl x
    rw [qi,show qe r t+r+t+1=(qe r t+r)+(t+1) by omega,b,m,
      show r*t+r=r*(t+1) by ring]
    exact qx (qd (qv hr h t)) x

theorem qz {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w)
    (t : ℕ) {u : ℕ} (hu : u<r) :
    address w (qe r t+u)=kept (r+1) (address (erase r w) (r*t+u)) := by
  have word : w (qe r t+u)=erase r w (r*t+u) := by rw [erase,qn hu]
  unfold address;rw [qw hr (qy hr h t) u hu.le,word]
  apply qr (by omega)
  have b:=(q5 (erase r w) (r*t+u) (erase r w (r*t+u))).2
  have a:=qv hr h t (r*t+u) (by nlinarith)
  nlinarith

theorem qA {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) (t : ℕ) {j : ℕ} (hj : j<t+1) :
    address w (qe r t+r+j)=qe (r+1) t+(r+1)+j := by
  rw [address,(h t).2 j hj,qu ((h t).2) j hj.le,
    if_neg (by omega : ¬t+1<t+1),qw hr (qy hr h t) r le_rfl,
    show r*t+r=r*(t+1) by ring,qd (qv hr h t) (t+1+j) (by omega)]
  rw [qs (by omega) (show (r+1)*t≤r*(t+1)+(t+1+j) by nlinarith)]
  unfold qe;ring

end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem qB {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) (i : ℕ) :
    address w (kept r i)=kept (r+1) (address (erase r w) i) := by
  have m:=Nat.mod_add_div i r
  have a:=qz hr h (i/r) (Nat.mod_lt i hr)
  rw [qm hr];simpa only [show r*(i/r)+i%r=i by omega] using a

theorem qC {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) {i : ℕ}
    (missing : ¬∃ t,address (erase r w) t=i) : ¬∃ s,address w s=kept (r+1) i := by
  rintro ⟨s,eq⟩
  obtain ⟨t,u,hu,rfl⟩:=qk r s
  by_cases small : u<r
  · rw [qz hr h t small] at eq
    exact missing ⟨r*t+u,qp (by omega : 0<r+1) eq⟩
  · have j : u-r<t+1 := by omega
    rw [show qe r t+u=qe r t+r+(u-r) by omega,qA hr h t j] at eq
    exact qq (by omega : 0<r+1) j eq.symm

theorem qD {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) :
    erase (r+1) (place w)=place (erase r w) := by
  funext i;unfold erase
  change place w (kept (r+1) i)=place (erase r w) i
  by_cases assigned : ∃ t,address (erase r w) t=i
  · obtain ⟨t,rfl⟩:=assigned
    rw [←qB hr h,qa,qa];rfl
  · rw [qb assigned,qb (qC hr h assigned)]

theorem qE {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w)
    {t j : ℕ} (hj : j<(r+1)*(t+1)) : place (erase r w) j≤t := by
  let v:=erase r w
  by_cases a : ∃ i,address v i=j
  · obtain ⟨i,rfl⟩:=a
    change place v (address v i)≤t
    rw [qa]
    have bound:=qv hr h t
    by_cases z : i<r*(t+1)
    · exact bound i z
    · by_contra! big
      have late:=q6 v (show r*(t+1)≤ i by omega) (v i)
      have tail:=qd (w:=v) bound (v i) (by omega)
      change q0 v i (v i)<(r+1)*(t+1) at hj
      rw [tail] at late
      have e : (r+1)*(t+1)=r*(t+1)+t+1 := by ring
      omega
  · change place v j≤t
    rw [qb a];omega

theorem qF {w : Word} {r : ℕ} (hr : 0<r) (h : qf r w) :
    qf (r+1) (place w) := by
  intro t;constructor
  · intro u hu
    have eq:=congrFun (qD hr h) ((r+1)*t+u)
    change place w (kept (r+1) ((r+1)*t+u))=_ at eq
    rw [qn hu] at eq;rw [eq]
    apply qE hr h
    nlinarith
  · intro j hj
    rw [←qA hr h t hj,qa];exact (h t).2 j hj

theorem qG {first : Word} (base : qf 1 first) (eq : erase 1 first=place first)
    (n : ℕ) : qf (n+1) (layers first n) ∧ layers first (n+1)=place (layers first n) := by
  induction n with
  | zero => exact ⟨base,eq⟩
  | succ n ih =>
    have l:=qF (by omega : 0<n+1) ih.1
    have e:=qD (by omega : 0<n+1) ih.1
    constructor
    · rwa [ih.2]
    · change erase (n+1+1) (layers first (n+1))=place (layers first (n+1))
      calc
        _=erase (n+1+1) (place (layers first n)) := by rw [ih.2]
        _=place (erase (n+1) (layers first n)) := e
        _=_ := rfl

end
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem qH (b : Board) (i c : ℕ) : advance b i c c=b (skip i c) (skip i c) := by
  simp [advance,oldCol,oldSlot]
theorem qI (b : Board) (i c s : ℕ) (h : s<c) :
    advance b i c s=b c (if c=i then s+1 else s) := by
  simp [advance,oldCol,oldSlot,Nat.ne_of_lt h]

theorem qJ (i c s : ℕ) (v : s≤c) :
    oldSlot i c s≤oldCol i c s ∧ (oldCol i c s≠i ∨ oldSlot i c s≠0) := by
  unfold oldCol oldSlot skip;split_ifs <;> omega
theorem qK {i c s d t : ℕ} (vs : s≤c) (vt : t≤d)
    (hc : oldCol i c s=oldCol i d t) (hs : oldSlot i c s=oldSlot i d t) :
    c=d ∧ s=t := by
  simp only [oldCol,oldSlot,skip] at hc hs
  split_ifs at * <;> omega

theorem qL {i c s : ℕ} (valid : s≤c) (away : c≠i ∨ s≠0) :
    ∃ d t,t≤d ∧ oldCol i d t=c ∧ oldSlot i d t=s := by
  by_cases z : i<c ∧ s=c
  · use c-1,c-1
    simp only [oldCol,oldSlot,if_pos rfl,skip]
    split_ifs <;> omega
  by_cases same : c=i
  · have lt : s-1<c := by omega
    refine ⟨c,s-1,lt.le,?_,?_⟩
    · rw [oldCol,if_neg (Nat.ne_of_lt lt)]
    · rw [oldSlot,if_neg (Nat.ne_of_lt lt),if_pos same];omega
  · use c,s
    simp only [oldCol,oldSlot,skip];split_ifs <;> omega

structure Correct (n : ℕ) (b : Board) : Prop where
  lower : ∀ c s,s≤c → n≤b c s
  covers : ∀ v,n≤v → ∃ c s,s≤c ∧ b c s=v
  unique : ∀ {c s d t},s≤c → t≤d → b c s=b d t → c=d ∧ s=t
  column : ∀ c s t,s<t → t≤c → b c s<b c t
  top : StrictMono (fun c => b c c)

theorem qM : Correct 0 initial := by
  constructor
  · intros;omega
  · intro v _
    obtain ⟨c,s,sz,e⟩:=qk 0 v
    exact ⟨c,s,by omega,by simpa [qe,initial] using e.symm⟩
  · intro c s d t vs vt h
    exact ql (r:=0) (t:=c) (s:=d) (u:=s) (v:=t) (by omega) (by omega)
      (by simpa [qe,initial] using h)
  · intro c s t st _;unfold initial;omega
  · intro c d cd;change tri c+c<tri d+d;have m:=qg cd.le;omega

theorem qN {n : ℕ} {b : Board} (h : Correct n b) : ∃ i,b i 0=n := by
  obtain ⟨c,s,sz,e⟩:=h.covers n le_rfl
  by_cases z : s=0
  · exact ⟨c,z ▸ e⟩
  · have :=h.column c 0 s (by omega) sz
    have :=h.lower c 0 (by omega);omega

theorem qO {n i : ℕ} {b : Board} (h : Correct n b) (hit : b i 0=n) :
    Correct (n+1) (advance b i) := by
  constructor
  · intro c s vs;unfold advance
    obtain ⟨v,away⟩:=qJ i c s vs
    have l:=h.lower _ _ v
    by_contra! bad
    have eq:=h.unique v (Nat.zero_le i) (show b (oldCol i c s) (oldSlot i c s)=b i 0 by omega)
    omega
  · intro v hv
    obtain ⟨c,s,sz,eq⟩:=h.covers v (by omega)
    have away : c≠i ∨ s≠0 := by
      by_contra! z;obtain ⟨rfl,rfl⟩:=z;omega
    obtain ⟨d,t,sd,a,f⟩:=qL sz away
    exact ⟨d,t,sd,by simp only [advance,a,f,eq]⟩
  · intro c s d t vs vt e
    have pr:=h.unique (qJ i c s vs).1 (qJ i d t vt).1 e
    exact qK vs vt pr.1 pr.2
  · intro c s t st tc
    have sc : s<c := by omega
    rw [qI b i c s sc]
    by_cases last : t=c
    · subst t;rw [qH]
      by_cases left : c< i
      · rw [skip,if_pos left,if_neg (by omega : c≠i)]
        exact h.column _ _ _ sc le_rfl
      · rw [skip,if_neg left]
        have hi:=h.top (Nat.lt_succ_self c)
        by_cases same : c=i
        · rw [if_pos same]
          rcases Nat.eq_or_lt_of_le (by omega : s+1≤c) with eq|lt
          · rwa [eq]
          · exact (h.column _ _ _ lt le_rfl).trans hi
        · rw [if_neg same];exact (h.column _ _ _ sc le_rfl).trans hi
    · rw [qI b i c t (by omega)]
      by_cases same : c=i
      · rw [if_pos same,if_pos same];exact h.column _ _ _ (by omega) (by omega)
      · rw [if_neg same,if_neg same];exact h.column _ _ _ st tc
  · intro c d cd;change advance b i c c<advance b i d d
    rw [qH,qH];exact h.top (q1 i cd)

theorem qP {n : ℕ} {b : Board} (h : Correct n b) : b (choose b n) 0=n := by
  have ex:=qN h
  rw [choose,dif_pos ex];exact Nat.find_spec ex

theorem qQ (n : ℕ) : Correct n (board n) := by
  induction n with
  | zero => exact qM
  | succ n ih => exact qO ih (qP ih)
theorem hit (n : ℕ) : board n (game n) 0=n := qP (qQ n)

end
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
open Classical
noncomputable section

theorem qR {n c s : ℕ} (hs : s<c) (future : n<board n c s) :
    ∃ t,t<c ∧ board (n+1) c t=board n c s := by
  change ∃ t,t<c ∧ advance (board n) (game n) c t=board n c s
  by_cases same : c=game n
  · have nz : s≠0 := by
      intro z;rw [z,same,hit] at future;omega
    use s-1
    have lt : s-1<c := by omega
    rw [qI _ _ _ _ lt,if_pos same,Nat.sub_add_cancel (by omega)]
    exact ⟨lt,rfl⟩
  · exact ⟨s,hs,by rw [qI _ _ _ _ hs,if_neg same]⟩

theorem qS (d n c s : ℕ) (sc : s<c) (value : board n c s=n+d) :
    game (n+d)=c := by
  induction d generalizing n s with
  | zero =>
    simp only [Nat.add_zero] at value ⊢
    exact ((qQ n).unique (Nat.zero_le (game n)) sc.le ((hit n).trans value.symm)).1
  | succ d ih =>
    obtain ⟨t,ht,e⟩:=qR (n:=n) sc (by omega)
    rw [show n+d.succ=(n+1)+d by omega]
    apply ih (n+1) t ht;omega

theorem qT (n c s : ℕ) (sc : s<c) : game (board n c s)=c := by
  have ge:=(qQ n).lower c s sc.le
  have e : board n c s=n+(board n c s-n) := by omega
  nth_rw 1 [e];exact qS _ n c s sc e

theorem qU (n c : ℕ) : board n c c=kept 1 (q0 game n c) := by
  induction n generalizing c with
  | zero => simp [board,initial,kept,q0,add_comm]
  | succ n ih =>
    change advance (board n) (game n) c c=kept 1 (q0 game n (skip (game n) c))
    rw [qH,ih]

theorem qV (n : ℕ) : game (kept 1 (address game n))=game n := by
  rw [address,←qU]
  let c:=game n
  change game (board n c c)=c
  by_cases zero : c=0
  · have eq : board n c c=n := by
      have h : board n c 0=n := hit n
      rwa [zero] at h ⊢
    rw [eq]
  · have lt : c-1<c := by omega
    have e : board (n+1) c (c-1)=board n c c := by
      change advance (board n) c c (c-1)=_
      rw [qI _ _ _ _ lt,if_pos rfl,Nat.sub_add_cancel (by omega)]
    rw [←e];exact qT _ _ _ lt

theorem qW (j : ℕ) : ∃ n,address game n=j := by
  let n:=kept 1 j+1
  rcases qc game n j with ⟨s,_,e⟩|⟨c,e⟩
  · exact ⟨s,e⟩
  · have l:=(qQ n).lower c c le_rfl
    rw [qU,e] at l
    dsimp [n] at l;omega

theorem qX : erase 1 game=place game := by
  funext j;obtain ⟨n,rfl⟩:=qW j
  rw [qa];exact qV n

theorem qY : qf 1 game := by
  intro t;constructor
  · intro u hu
    have e : qe 1 t+u=kept 1 t := by simp [qe,kept,show u=0 by omega]
    rw [e]
    obtain ⟨n,hn⟩:=qW t
    have lower:=(q5 game n (game n)).1
    change game n≤address game n at lower
    rwa [←hn,qV]
  · intro j hj
    have e : qe 1 t+1+j=board 0 (t+1) j := by
      change qe 1 t+1+j=tri (t+1)+j
      unfold qe;rw [tri];ring
    rw [e];exact qT 0 (t+1) j hj

theorem qZ (r : ℕ) : qf (r+1) (layers game r) :=
  (qG qY qX r).1

end
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
noncomputable section

theorem z0 (r k : ℕ) (hr : 1≤r) (hk : 2≤k) :
    (∀ u<r,entry r (firstOfRun r k-r+u)<k) ∧
    (∀ j<k-1,entry r (firstOfRun r k+j)=k) := by
  let t:=k-2
  have ek : k=t+2 := by dsimp [t];omega
  have start : firstOfRun r k=qe r t+r+1 := by
    unfold firstOfRun qe
    rw [ek,show t+2-1=t+1 by omega,show t+2-2=t by omega];ring
  have h:=qZ (r-1)
  rw [show r-1+1=r by omega] at h
  constructor
  · intro u hu
    rw [entry,start,show qe r t+r+1-r+u-1=qe r t+u by omega]
    have b:=(h t).1 u hu;omega
  · intro j hj
    rw [entry,start,show qe r t+r+1+j-1=qe r t+r+j by omega,
      (h t).2 j (by omega)]
    omega

end
end Conjectures.ColumnDeletion

namespace Conjectures.ColumnDeletion
noncomputable section

theorem z1 (n : ℕ) (hn : 1≤n) : entry 2 n=entry 1 (n*(n+1)/2) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have a:=qh (t+1)
  have e : (t+1)*(t+1+1)/2=tri (t+1) := by omega
  change game (kept 1 t)+1=game (((t+1)*(t+1+1)/2)-1)+1
  rw [e,tri];simp [kept,add_comm]

theorem companion : (∀ n,1≤n → entry 2 n=entry 1 (n*(n+1)/2)) ∧
    ∀ r k,2≤r → 2≤k →
      (∀ u<r,entry r (firstOfRun r k-r+u)<k) ∧
      (∀ j<k-1,entry r (firstOfRun r k+j)=k) :=
  ⟨z1,fun r k hr hk => z0 r k (by omega) hk⟩

end
end Conjectures.ColumnDeletion

theorem OMA.solution : type_of% @OMA.S_oeis_a376238.main := Conjectures.ColumnDeletion.companion
