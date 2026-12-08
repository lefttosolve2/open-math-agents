import OMAStatements.S_oeis_a308180

open OMA.S_oeis_a308180
namespace QACert

abbrev Lines := List Nat × List Nat × List Nat
abbrev State := Lines × List Nat × List Nat

def mex (b : Nat) : Nat := Nat.log2 (b ^^^ (b+1))

def sweep : Nat → List Nat → List Nat → List Nat → Nat → Lines × Nat
  | 0, r, c, d, _ => (⟨r,c,d⟩, 0)
  | n+1, r, c, d, anti =>
    let rv := r.headD 0
    let cv := c.headD 0
    let dv := d.headD 0
    let v := mex (rv ||| cv ||| dv ||| anti)
    let b := 1 <<< v
    let ((rr, cc, dd), w) := sweep n r.tail c.tail d.tail (anti ||| b)
    (⟨(rv ||| b) :: rr, (cv ||| b) :: cc, (dv ||| b) :: dd⟩, if n = 0 then v else w)

def step (s : Nat) (t : State) : State :=
  let ((r,c,prev), d, ws) := t
  let ((rr,cc,dd), v) := sweep (s/2+1) (0::r) c (0::d) 0
  (⟨rr,cc,dd⟩,prev,v::ws)

def run : Nat → State
  | 0 => (⟨[],[],[]⟩,[],[])
  | s+1 => step s (run s)

lemma xorOdd (b : Nat) : (b ^^^ (b + 1)) % 2 = 1 := by
  rw [Nat.xor_mod_two_eq_one]
  omega

lemma mex_spec (b : Nat) : b.testBit (mex b) = false ∧ ∀ k < mex b, b.testBit k = true := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have ho := xorOdd b
    rcases Nat.mod_two_eq_zero_or_one b with he | he
    · have hd : (b ^^^ (b+1)) / 2 = 0 := by
        rw [Nat.xor_div_two, show (b+1)/2 = b/2 by omega, Nat.xor_self]
      have hm : mex b = 0 := by
        unfold mex
        rw [show b ^^^ (b+1) = 1 by omega]
        decide
      simp [hm, Nat.testBit_zero, he]
    · have hd : (b ^^^ (b+1)) / 2 = (b/2) ^^^ (b/2+1) := by
        rw [Nat.xor_div_two, show (b+1)/2 = b/2+1 by omega]
      have hp := xorOdd (b/2)
      have hm : mex b = mex (b/2) + 1 := by
        unfold mex
        rw [Nat.log2_def (b ^^^ (b+1)), if_pos (by omega), hd]
      obtain ⟨h₁,h₂⟩ := ih (b/2) (by omega)
      refine ⟨?_, ?_⟩
      · simpa only [hm, Nat.testBit_add_one] using h₁
      · intro k hk
        cases k with
        | zero => simp [Nat.testBit_zero, he]
        | succ k => rw [Nat.testBit_succ]; exact h₂ _ (by omega)

def cell (T : Nat → Nat → Nat) (s y : Nat) : Nat := T (s-y) y

def Past (T : Nat → Nat → Nat) (s y : Nat) (P : Nat → Nat → Prop) (k : Nat) : Prop :=
  ∃ t u, 2*u ≤ t ∧ (t<s ∨ t=s ∧ u<y) ∧ P t u ∧ cell T t u = k

def Row (s j i t u : Nat) : Prop := t-u+j+i=s
def Col (j i _ u : Nat) : Prop := u=j+i
def Diff (s j i t u : Nat) : Prop := t-2*u+2*(j+i)=s
def Att (s y t u : Nat) : Prop := Row s y 0 t u ∨ Col y 0 t u ∨ Diff s y 0 t u ∨ t=s

lemma cell_mex {T : Nat → Nat → Nat} (H : IsQueenTriangle T) {s y : Nat}
    (hy : 2*y ≤ s) (b : Nat)
    (hb : ∀ k, b.testBit k = true ↔ Past T s y (Att s y) k) : cell T s y = mex b := by
  let A : Set Nat := {k | ∀ x u, u ≤ x → Precedes x u (s-y) y →
    SameLine x u (s-y) y → T x u ≠ k}
  have hpre (x u : Nat) : Precedes x u (s-y) y ↔ x+u<s ∨ x+u=s ∧ u<y := by
    unfold Precedes
    omega
  have hatt (x u : Nat) (hu : u ≤ x) : SameLine x u (s-y) y ↔ Att s y (x+u) u := by
    unfold SameLine Att Row Col Diff
    omega
  have hav (k : Nat) : k ∈ A ↔ ¬ Past T s y (Att s y) k := by
    constructor
    · rintro hh ⟨t,u,hu,hp,ha,hk⟩
      have he : t-u+u=t := by omega
      exact hh (t-u) u (by omega) ((hpre _ _).mpr (by simpa only [he] using hp))
        ((hatt _ _ (by omega)).mpr (by simpa only [he] using ha)) hk
    · intro hh x u hu hp ha hk
      apply hh
      exact ⟨x+u,u,by omega,(hpre _ _).mp hp,(hatt _ _ hu).mp ha,by simpa [cell] using hk⟩
  unfold cell
  rw [H (s-y) y (by omega)]
  change sInf A = mex b
  obtain ⟨hm, hlt⟩ := mex_spec b
  have hgood : mex b ∈ A := by
    rw [hav, ← hb, hm]
    decide
  refine le_antisymm (Nat.sInf_le hgood) (le_csInf ⟨_, hgood⟩ ?_)
  intro k hk
  by_contra! h
  exact (hav _).mp hk ((hb _).mp (hlt _ h))

variable {T : Nat → Nat → Nat}

lemma past_or {s y k : Nat} {P Q : Nat → Nat → Prop} :
    Past T s y (fun t u => P t u ∨ Q t u) k ↔ Past T s y P k ∨ Past T s y Q k := by
  constructor
  · rintro ⟨t,u,hu,hpre,hp|hq,hk⟩
    · exact Or.inl ⟨t,u,hu,hpre,hp,hk⟩
    · exact Or.inr ⟨t,u,hu,hpre,hq,hk⟩
  · rintro (⟨t,u,hu,hpre,hp,hk⟩ | ⟨t,u,hu,hpre,hq,hk⟩)
    · exact ⟨t,u,hu,hpre,Or.inl hp,hk⟩
    · exact ⟨t,u,hu,hpre,Or.inr hq,hk⟩

lemma past_cut {s j z k : Nat} {P : Nat → Nat → Prop}
    (hj : 2*j ≤ s) (hz : j < z)
    (hP : ∀ u, 2*u ≤ s → j ≤ u → u < z → P s u → u = j) :
    Past T s z P k ↔ Past T s j P k ∨ (P s j ∧ cell T s j = k) := by
  constructor
  · rintro ⟨t,u,hu,hpre,hp,hk⟩
    by_cases h : t<s ∨ t=s ∧ u<j
    · exact Or.inl ⟨t,u,hu,h,hp,hk⟩
    · obtain rfl : t = s := by omega
      obtain rfl : u = j := hP u hu (by omega) (by omega) hp
      exact Or.inr ⟨hp,hk⟩
  · rintro (⟨t,u,hu,hpre,hp,hk⟩ | ⟨hp,hk⟩)
    · exact ⟨t,u,hu,by omega,hp,hk⟩
    · exact ⟨s,j,hj,Or.inr ⟨rfl,hz⟩,hp,hk⟩

lemma past_one {s j k : Nat} (hj : 2*j ≤ s) (P : Nat → Nat → Prop) :
    Past T s (j+1) P k ↔ Past T s j P k ∨ (P s j ∧ cell T s j = k) :=
  past_cut hj (by omega) (by intros; omega)

abbrev get (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

@[local simp] lemma get_head (xs : List Nat) : get xs 0 = xs.headD 0 := by cases xs <;> rfl
lemma get_tail (xs : List Nat) (i : Nat) : get xs.tail i = get xs (i+1) := by cases xs <;> rfl

lemma bit_or (a b k : Nat) : (a ||| b).testBit k = true ↔
    a.testBit k = true ∨ b.testBit k = true := by simp
lemma bit_single (v k : Nat) : (1 <<< v).testBit k = true ↔ v = k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp

abbrev Spec (T : Nat → Nat → Nat) (s p : Nat) (P : Nat → Nat → Nat → Prop) (xs : List Nat) :=
  ∀ i k, (get xs i).testBit k = true ↔ Past T s p (P i) k

lemma spec_tail {s j : Nat} {P : Nat → Nat → Nat → Prop} {xs : List Nat}
    (hj : 2*j ≤ s) (h : Spec T s j P xs) (hp : ∀ i, ¬ P (i+1) s j) :
    Spec T s (j+1) (fun i => P (i+1)) xs.tail := by
  intro i k
  rw [get_tail, h, past_one hj]
  simp [hp]

lemma spec_cons {s j z : Nat} {P : Nat → Nat → Nat → Prop} {xs ys : List Nat}
    (hj : 2*j ≤ s) (hz : j < z) (h : Spec T s j P xs)
    (hp : P 0 s j) (huniq : ∀ u, 2*u ≤ s → P 0 s u → u = j)
    (hh : Spec T s z (fun i => P (i+1)) ys) :
    Spec T s z P ((xs.headD 0 ||| (1 <<< cell T s j)) :: ys) := by
  intro i k
  cases i with
  | zero =>
    have hzero := h 0 k
    rw [get_head] at hzero
    change (xs.headD 0 ||| (1 <<< cell T s j)).testBit k = true ↔ _
    rw [bit_or, bit_single, hzero, past_cut hj hz (fun u hu _ _ hq => huniq u hu hq)]
    simp only [hp, true_and]
  | succ i => exact hh i k

def Good (T : Nat → Nat → Nat) (s j p : Nat) (ls : Lines) : Prop :=
  Spec T s p (Row s j) ls.1 ∧ Spec T s p (Col j) ls.2.1 ∧ Spec T s p (Diff s j) ls.2.2

lemma row_succ (s j i : Nat) : Row s j (i+1) = Row s (j+1) i := by
  funext t u; unfold Row; congr 1; omega
lemma col_succ (j i : Nat) : Col j (i+1) = Col (j+1) i := by
  funext t u; unfold Col; congr 1; omega
lemma diff_succ (s j i : Nat) : Diff s j (i+1) = Diff s (j+1) i := by
  funext t u; unfold Diff; congr 1; omega

set_option maxHeartbeats 1000000 in
lemma sweep_spec (H : IsQueenTriangle T) {s j n : Nat} {r c d : List Nat} {anti : Nat}
    (hbound : j+n ≤ s/2+1) (h : Good T s j j (r,c,d))
    (ha : ∀ k, anti.testBit k = true ↔ Past T s j (fun t _ => t=s) k) :
    Good T s j (j+n) (sweep n r c d anti).1 ∧
      (0<n → (sweep n r c d anti).2 = cell T s (j+n-1)) := by
  induction n generalizing j r c d anti with
  | zero => exact ⟨h, fun hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ n ih =>
    have hj : 2*j ≤ s := by omega
    rcases h with ⟨hr,hc,hd⟩
    have hv : mex (r.headD 0 ||| c.headD 0 ||| d.headD 0 ||| anti) = cell T s j := by
      symm
      apply cell_mex H hj
      intro k
      have hr0 := hr 0 k
      have hc0 := hc 0 k
      have hd0 := hd 0 k
      simp only [get_head] at hr0 hc0 hd0
      change _ ↔ Past T s j (fun t u => Row s j 0 t u ∨ Col j 0 t u ∨ Diff s j 0 t u ∨ t=s) k
      simp only [bit_or, hr0, hc0, hd0, ha, past_or]
      tauto
    have htail : Good T s (j+1) (j+1) (r.tail,c.tail,d.tail) := by
      refine ⟨?_,?_,?_⟩
      · simpa only [row_succ] using spec_tail hj hr (by intro i; unfold Row; omega)
      · simpa only [col_succ] using spec_tail hj hc (by intro i; unfold Col; omega)
      · simpa only [diff_succ] using spec_tail hj hd (by intro i; unfold Diff; omega)
    have ha' (k : Nat) : (anti ||| (1 <<< cell T s j)).testBit k = true ↔
        Past T s (j+1) (fun t _ => t=s) k := by
      simp only [bit_or, bit_single, ha, past_one hj, true_and]
    obtain ⟨hh, hlast⟩ := ih (j := j+1) (by omega) htail ha'
    generalize he : sweep n r.tail c.tail d.tail (anti ||| (1 <<< cell T s j)) = ans at hh hlast
    rcases ans with ⟨⟨rr,cc,dd⟩,w⟩
    simp only [sweep, hv, he]
    refine ⟨?_, ?_⟩
    · rcases hh with ⟨hrr,hcc,hdd⟩
      have hz : j < j+(n+1) := by omega
      have hs : j+1+n = j+(n+1) := by omega
      rw [hs] at hrr hcc hdd
      refine ⟨spec_cons hj hz hr (by unfold Row; omega) (by intros; unfold Row at *; omega) ?_,
        spec_cons hj hz hc (by unfold Col; omega) (by intros; unfold Col at *; omega) ?_,
        spec_cons hj hz hd (by unfold Diff; omega) (by intros; unfold Diff at *; omega) ?_⟩
      · simpa only [row_succ] using hrr
      · simpa only [col_succ] using hcc
      · simpa only [diff_succ] using hdd
    · intro _
      split
      next hn => subst n; simp
      next hn =>
        have hv' := hlast (by omega)
        have E : j+1+n-1 = j+(n+1)-1 := by omega
        simpa only [E] using hv'

lemma past_next (s : Nat) (P : Nat → Nat → Prop) (k : Nat) :
    Past T (s+1) 0 P k ↔ Past T s (s/2+1) P k := by
  constructor <;> rintro ⟨t,u,hu,hpre,hp,hk⟩ <;> exact ⟨t,u,hu,by omega,hp,hk⟩

lemma past_empty {s k : Nat} {P : Nat → Nat → Prop}
    (h : ∀ t u, t < s → 2*u ≤ t → ¬ P t u) : ¬ Past T s 0 P k := by
  rintro ⟨t,u,hu,ht,hp,_⟩
  exact h t u (by omega) hu hp

def Inv (T : Nat → Nat → Nat) (s : Nat) (t : State) : Prop :=
  Spec T s 0 (fun i b u => b-u+i+1=s) t.1.1 ∧
  Spec T s 0 (Col 0) t.1.2.1 ∧
  Spec T s 0 (fun i b u => b-2*u+2*i+1=s) t.1.2.2 ∧
  Spec T s 0 (fun i b u => b-2*u+2*i+2=s) t.2.1 ∧
  ∀ b, b < s → get t.2.2 (s-1-b) = cell T b (b/2)

lemma init_spec : Inv T 0 (run 0) := by
  refine ⟨?_,?_,?_,?_,by omega⟩ <;> intro i k <;>
    change (0 : Nat).testBit k = true ↔ _ <;> rw [Nat.zero_testBit] <;>
    exact ⟨by simp, fun h => (past_empty (by omega) h).elim⟩

lemma step_spec (H : IsQueenTriangle T) {s : Nat} {st : State} (h : Inv T s st) :
    Inv T (s+1) (step s st) := by
  rcases st with ⟨⟨r,c,prev⟩,d,ws⟩
  rcases h with ⟨hr,hc,hprev,hd,hw⟩
  have hstart : Good T s 0 0 (0::r,c,0::d) := by
    refine ⟨?_,hc,?_⟩
    · intro i k
      cases i with
      | zero =>
        change (0 : Nat).testBit k = true ↔ _
        rw [Nat.zero_testBit]
        exact ⟨by simp, fun h => (past_empty (by intros; unfold Row at *; omega) h).elim⟩
      | succ i =>
        change (get r i).testBit k = true ↔ Past T s 0 (Row s 0 (i+1)) k
        exact hr i k
    · intro i k
      cases i with
      | zero =>
        change (0 : Nat).testBit k = true ↔ _
        rw [Nat.zero_testBit]
        exact ⟨by simp, fun h => (past_empty (by intros; unfold Diff at *; omega) h).elim⟩
      | succ i =>
        change (get d i).testBit k = true ↔ Past T s 0 (Diff s 0 (i+1)) k
        have he : Diff s 0 (i+1) = (fun t u => t-2*u+2*i+2=s) := by
          funext t u; unfold Diff; congr 1; omega
        rw [he]
        exact hd i k
  have hant (k : Nat) : (0 : Nat).testBit k = true ↔ Past T s 0 (fun t _ => t=s) k := by
    rw [Nat.zero_testBit]
    exact ⟨by simp, fun h => (past_empty (by intros; omega) h).elim⟩
  obtain ⟨hl,hval⟩ := sweep_spec H (n := s/2+1) (by omega) hstart hant
  generalize he : sweep (s/2+1) (0::r) c (0::d) 0 = ans at hl hval
  rcases ans with ⟨⟨rr,cc,dd⟩,v⟩
  have hv : v = cell T s (s/2) := by
    simpa only [Nat.zero_add, Nat.add_sub_cancel] using hval (by omega)
  rcases hl with ⟨hrr,hcc,hdd⟩
  simp only [step, he]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i k
    change (get rr i).testBit k = true ↔ Past T (s+1) 0 (fun t u => t-u+i+1=s+1) k
    rw [past_next]
    have hp : (fun t u => t-u+i+1=s+1) = Row s 0 i := by
      funext t u; unfold Row; apply propext; omega
    rw [hp]
    simpa only [Nat.zero_add] using hrr i k
  · intro i k
    rw [past_next]
    simpa only [Nat.zero_add] using hcc i k
  · intro i k
    change (get dd i).testBit k = true ↔ Past T (s+1) 0 (fun t u => t-2*u+2*i+1=s+1) k
    rw [past_next]
    have hp : (fun t u => t-2*u+2*i+1=s+1) = Diff s 0 i := by
      funext t u; unfold Diff; apply propext; omega
    rw [hp]
    simpa only [Nat.zero_add] using hdd i k
  · intro i k
    change (get prev i).testBit k = true ↔ Past T (s+1) 0 (fun t u => t-2*u+2*i+2=s+1) k
    have hp : (fun t u => t-2*u+2*i+2=s+1) = (fun t u => t-2*u+2*i+1=s) := by
      funext t u; apply propext; omega
    rw [hp, hprev]
    constructor <;> rintro ⟨t,u,hu,ht,hl,hk⟩
    · exact ⟨t,u,hu,by omega,hl,hk⟩
    · exact ⟨t,u,hu,by omega,hl,hk⟩
  · intro b hb
    by_cases hb' : b=s
    · subst b
      have E : s+1-1-s=0 := by omega
      rw [E]
      exact hv
    · have E : s+1-1-b=(s-1-b)+1 := by omega
      rw [E]
      exact hw b (by omega)

lemma run_spec (H : IsQueenTriangle T) (s : Nat) : Inv T s (run s) := by
  induction s with
  | zero => exact init_spec
  | succ s ih => exact step_spec H ih

abbrev value (n : Nat) : Nat := get (run 607).2.2 (606-2*n)

def values : List Nat := [value 64,value 82,value 114,value 160,value 218,value 303,value 137]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem computed : values = [82,114,160,218,303,137,64] := by
  decide +kernel

lemma diag_read (H : IsQueenTriangle T) (n : Nat) (hn : n ≤ 303) : value n = T n n := by
  refine ((run_spec H 607).2.2.2.2 (2*n) (by omega)).trans ?_
  unfold cell
  rw [show (2*n)/2 = n by omega, show 2*n-n = n by omega]

lemma diag_values (H : IsQueenTriangle T) :
    [T 64 64,T 82 82,T 114 114,T 160 160,T 218 218,T 303 303,T 137 137] =
      [82,114,160,218,303,137,64] := by
  refine Eq.trans ?_ computed
  exact congrArg₂ List.cons (diag_read H 64 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 82 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 114 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 160 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 218 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 303 (by decide)).symm
    (congrArg₂ List.cons (diag_read H 137 (by decide)).symm rfl))))))

def RankRel (q p : Nat × Nat) : Prop :=
  Prod.Lex (· < ·) (· < ·) (q.1+q.2, q.2) (p.1+p.2, p.2)

lemma rankRel_iff (q p : Nat × Nat) : RankRel q p ↔ Precedes q.1 q.2 p.1 p.2 :=
  Prod.lex_iff

lemma triangle_exists : ∃ T, IsQueenTriangle T := by
  let wf : WellFounded RankRel :=
    InvImage.wf (fun p : Nat × Nat => (p.1+p.2,p.2)) (Nat.lt_wfRel.wf.prod_lex Nat.lt_wfRel.wf)
  let F (p : Nat × Nat) (r : ∀ q, RankRel q p → Nat) : Nat :=
    sInf {v : Nat | ∀ q : Nat × Nat, q.2 ≤ q.1 → ∀ h : RankRel q p,
      SameLine q.1 q.2 p.1 p.2 → r q h ≠ v}
  let A := wf.fix F
  refine ⟨fun x y => A (x,y), ?_⟩
  intro x y _
  change A (x,y) = _
  have he : A (x,y) = F (x,y) (fun q _ => A q) := WellFounded.fix_eq wf F (x,y)
  refine he.trans ?_
  change sInf _ = sInf _
  apply congrArg (sInf : Set Nat → Nat)
  ext v
  constructor
  · intro h u w hw hp hl
    exact h (u,w) hw ((rankRel_iff (u,w) (x,y)).mpr hp) hl
  · intro h q hq hp hl
    exact h q.1 q.2 hq ((rankRel_iff q (x,y)).mp hp) hl

lemma admissible (H : IsQueenTriangle T) (x y : Nat) (hy : y ≤ x) :
    ∀ u v, v ≤ u → Precedes u v x y → SameLine u v x y → T u v ≠ T x y := by
  let r := Finset.range (x+y+1)
  let F := (r.product r).image (fun p : Nat × Nat => T p.1 p.2)
  have hn : {k : Nat | ∀ u v, v ≤ u → Precedes u v x y → SameLine u v x y → T u v ≠ k}.Nonempty := by
    refine ⟨F.sup id + 1, ?_⟩
    intro u v _ hp _
    have hm : T u v ∈ F := by
      apply Finset.mem_image.mpr
      refine ⟨(u,v), Finset.mem_product.mpr ⟨?_,?_⟩, rfl⟩
      all_goals
        apply Finset.mem_range.mpr
        unfold Precedes at hp
        dsimp
        omega
    have hb := Finset.le_sup (f := id) hm
    dsimp at hb
    omega
  rw [H x y hy]
  exact Nat.sInf_mem hn

lemma diag_inj (H : IsQueenTriangle T) : Function.Injective (fun n => T n n) := by
  intro a b he
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (admissible H b b le_rfl a a le_rfl (Or.inl (by omega))
      (Or.inr (Or.inr (Or.inl (by omega)))) he).elim
  · exact hab
  · exact (admissible H a a le_rfl b b le_rfl (Or.inl (by omega))
      (Or.inr (Or.inr (Or.inl (by omega)))) he.symm).elim

lemma cycle_refute (H : IsQueenTriangle T) :
    ¬ (∃ k : Nat, (fun i => T i i)^[k] 64 = 1 ∨ (fun i => T i i)^[k] 1 = 64) := by
  let f := fun i => T i i
  have hv := diag_values H
  change [f 64,f 82,f 114,f 160,f 218,f 303,f 137] = _ at hv
  simp only [List.cons.injEq, and_true] at hv
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇⟩ := hv
  let S : Finset Nat := {64,82,114,160,218,303,137}
  have himg : S.image f = S := by
    ext x
    simp only [S, Finset.image_insert, Finset.image_singleton, e₁,e₂,e₃,e₄,e₅,e₆,e₇,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hpres (n : Nat) : f n ∈ S ↔ n ∈ S := by
    constructor
    · intro hn
      rw [← himg] at hn
      obtain ⟨m,hm,he⟩ := Finset.mem_image.mp hn
      exact diag_inj H he ▸ hm
    · intro hn
      rw [← himg]
      exact Finset.mem_image.mpr ⟨n,hn,rfl⟩
  have hout (k n : Nat) : f^[k] n ∈ S ↔ n ∈ S := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hpres, ih]
  have hm : 64 ∈ S := by decide
  have hn : 1 ∉ S := by decide
  rintro ⟨k,hk|hk⟩
  · exact hn (hk ▸ (hout k 64).mpr hm)
  · exact hn ((hout k 1).mp (hk.symm ▸ hm))

end QACert

open QACert in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308180.main) := by
  intro h
  obtain ⟨T,hT⟩ := triangle_exists
  exact cycle_refute hT ((h T hT).2.2 64 1 (by decide) (by decide))