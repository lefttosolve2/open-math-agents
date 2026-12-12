import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2

-- Credit: @Tina-Sprant

/- The degree-sum-19 weighted cut after @Heavenyygq's reduction.
The five vertices left over from the two neighborhoods span at most three
edges. At three edges one of a proper coloring and its reverse is cheap.
At two or fewer, independently reversing connected components forces at
least two isolated vertices with five neighbors of each color.

Normalize those vertices to bits 0 and 1. The other three vertices span
an empty graph, an edge or a path. Encode the core neighborhoods as masks.
Triangle-freeness and saturation specify every cross-edge by disjointness.
The arithmetic profile checks degrees, all 32 outside colorings and the
cost of deleting each of two independent sets in the empty case.

For fixed right-hand masks the inequalities are linear in multiplicities
of left-hand masks. Each certificate node refutes an interval or checks
all choices for the next element of the multiset. Each of the 105 pieces
and the coverage of their prefix lists is checked by the Lean kernel. -/


namespace MaskArithmetic

def bit (s i : Nat) : Nat := if s.testBit i then 1 else 0
def pop (s : Nat) : Nat := bit s 0 + bit s 1 + bit s 2 + bit s 3 + bit s 4
def allBits : List Nat := [0,1,2,3,4]
def masks := List.range 32
def disj (s t : Nat) : Bool := s &&& t == 0
def sumVal (f : Nat → Nat) (xs : List Nat) := (xs.map f).sum
def degreeOut (kind i : Nat) : Nat :=
  (if kind != 0 && (i == 2 || i == 3) then 1 else 0) +
  (if kind == 2 && (i == 3 || i == 4) then 1 else 0)
def fits (kind s : Nat) : Bool :=
  !(kind != 0 && s &&& 12 == 12) && !(kind == 2 && s &&& 24 == 24)
def outerMonochrome (kind t : Nat) : Nat :=
  (if kind != 0 && bit t 2 == bit t 3 then 1 else 0) +
  (if kind == 2 && bit t 3 == bit t 4 then 1 else 0)

/-- Sorted masks in each of the four groups determined by the two anchor bits. -/
def multichoose : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, g => (List.range g.length).flatMap fun j =>
      match g.drop j with
      | [] => []
      | x::rest => (multichoose n (x::rest)).map (x :: ·)

def grouped (side k : Nat) (allowed : List Nat) : List (Nat × List Nat) :=
  [(side+k-10,allowed.filter (fun s => s%4 == 0)),
   (5-k,allowed.filter (fun s => s%4 == 1)),
   (5-k,allowed.filter (fun s => s%4 == 2)),
   (k,allowed.filter (fun s => s%4 == 3))]
def allGroups : List (Nat × List Nat) → List (List Nat)
  | [] => [[]]
  | (n,g)::rs =>
    let tails := allGroups rs
    (multichoose n g).flatMap (fun front => tails.map (front ++ ·))

abbrev Bound := (Nat → Nat) × Nat × Nat
def Bound.wt (b : Bound) := b.1
def Bound.lo (b : Bound) := b.2.1
def Bound.hi (b : Bound) := b.2.2

/-- Every completion must satisfy these inequalities. The last 32 are the
costs of all colorings of the five points outside the two neighborhoods. -/
def bounds (kind : Nat) (R : List Nat) : List Bound := Id.run do
  let q i := sumVal (fun t => bit t i) R
  let conditions := R.map fun t =>
    (⟨fun s => if disj s t then 1 else 0, 7-pop t, 8-pop t⟩ : Bound)
  let conditions := conditions ++ allBits.map fun i =>
    ⟨fun s => bit s i, 8-(q i + degreeOut kind i), 10-(q i + degreeOut kind i)⟩
  let k := R.count 31
  let conditions := conditions ++ (if kind == 0 then
    [⟨fun s => if s == 0 then 0 else 1+(R.countP (disj s)), 22, 200⟩,
     ⟨fun s => if s == 0 then 10-k else 0, 22-((10-k)+(sumVal q allBits-5*k)), 200⟩]
    else [])
  return conditions ++ masks.map fun t =>
    ⟨fun s => pop (s &&& t),
     22-(outerMonochrome kind t + sumVal (fun i => if t.testBit i then 0 else q i) allBits), 100⟩

def possibleRight (kind : Nat) (R : List Nat) : Bool :=
  let q i := sumVal (fun t => bit t i) R
  22 ≤ kind + sumVal (fun i => min (q i) (10-(q i+degreeOut kind i))) allBits
def leftAllowed (kind : Nat) (R : List Nat) := masks.filter fun s =>
  let degree := 1 + pop s + R.countP (disj s)
  fits kind s && (s%4 == 0 || 3 ≤ pop s) &&
    8 ≤ degree && degree ≤ (if s%4 == 0 then 10 else 9)

def leftGroups (kind : Nat) (R : List Nat) (k : Nat) :=
  let g := fun i => (leftAllowed kind R).filter fun s => s%4 == i
  [(5-k,g 1),(5-k,g 2),(8+k-10,g 0),(k,g 3)]

def minWt (w : Nat → Nat) : List Nat → Nat
  | [] => 1000
  | h::t => min (w h) (minWt w t)
def maxWt (w : Nat → Nat) : List Nat → Nat
  | [] => 0
  | h::t => max (w h) (maxWt w t)
def remWt (limit : List Nat → Nat) (gs : List (Nat × List Nat)) : Nat :=
  (gs.map fun g => g.1 * limit g.2).sum

def inRange (B : Bound) (used : List Nat) (groups : List (Nat × List Nat)) : Bool :=
  sumVal B.wt used + remWt (minWt B.wt) groups ≤ B.hi &&
    B.lo ≤ sumVal B.wt used + remWt (maxWt B.wt) groups

/-- Check a complete search tree, always discarding a state only if one linear
inequality already fails for every remaining multiset. -/
def closes (Bs : List Bound) (fuel : Nat) (selected : List Nat) (gs : List (Nat × List Nat)) : Bool :=
  if !Bs.all (fun b => inRange b selected gs) then true else
  match fuel, gs with
  | _, [] => false
  | 0, _ => false
  | n+1, (k,g)::tail =>
    if k == 0 then closes Bs n selected tail else
    (List.range g.length).all fun j =>
      match g.drop j with
      | [] => true
      | x::xs => closes Bs n (x::selected) ((k-1,x::xs)::tail)
termination_by structural fuel

def checkR (kind : Nat) (R : List Nat) : Bool :=
  if !possibleRight kind R then true else
    let bs := bounds kind R
    [4,5].all fun k =>
      let gs := leftGroups kind R k
      closes bs 13 [] gs

def rightGroups (kind k : Nat) :=
  grouped 9 k (masks.filter fun t => fits kind t && (t%4 == 0 || 4 ≤ pop t))

def rightSection (kind k : Nat) :=
  (allGroups (rightGroups kind k)).all (checkR kind)


theorem mem_minmax (w : Nat → Nat) {x : Nat} {g : List Nat} (h : x ∈ g) :
    minWt w g ≤ w x ∧ w x ≤ maxWt w g := by
  induction g with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · exact ⟨Nat.min_le_left ..,Nat.le_max_left ..⟩
    · obtain ⟨l,r⟩ := ih hx
      exact ⟨Nat.le_trans (Nat.min_le_right ..) l,Nat.le_trans r (Nat.le_max_right ..)⟩

theorem choice_spec {n : Nat} {g xs : List Nat} (h : xs ∈ multichoose n g) :
    xs.length = n ∧ xs ⊆ g := by
  induction n generalizing g xs with
  | zero =>
    have hx : xs = [] := by simpa [multichoose] using h
    simp [hx]
  | succ n ih =>
    rw [multichoose] at h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    cases hd : g.drop j with
    | nil => simp [hd] at h
    | cons a rest =>
      simp only [hd] at h
      obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp h
      obtain ⟨len,sub⟩ := ih hys
      refine ⟨by simp [len],?_⟩
      intro x hx
      apply List.mem_of_mem_drop (i := j)
      rw [hd]
      rcases List.mem_cons.mp hx with rfl | h
      · simp
      · exact sub h

theorem list_weight (w : Nat → Nat) {g xs : List Nat} (hs : xs ⊆ g) :
    xs.length * minWt w g ≤ sumVal w xs ∧ sumVal w xs ≤ xs.length * maxWt w g := by
  induction xs with
  | nil => simp [sumVal]
  | cons y ys ih =>
    have mem : y ∈ g := hs (by simp)
    have sub : ys ⊆ g := fun _ h => hs (List.mem_cons_of_mem _ h)
    obtain ⟨l,r⟩ := ih sub
    obtain ⟨lo,hi⟩ := mem_minmax w mem
    simp only [List.length_cons,Nat.succ_mul,sumVal,List.map_cons,List.sum_cons] at *
    omega

theorem weights_of_groups (w : Nat → Nat) {gs : List (Nat × List Nat)} {xs : List Nat}
    (h : xs ∈ allGroups gs) :
    remWt (minWt w) gs ≤ sumVal w xs ∧ sumVal w xs ≤ remWt (maxWt w) gs := by
  induction gs generalizing xs with
  | nil =>
    have hx : xs = [] := by simpa [allGroups] using h
    simp [remWt,sumVal,hx]
  | cons a rest ih =>
    rcases a with ⟨k,g⟩
    rw [allGroups] at h
    obtain ⟨front,hfront,h⟩ := List.mem_flatMap.mp h
    obtain ⟨tail,htail,rfl⟩ := List.mem_map.mp h
    obtain ⟨len,sub⟩ := choice_spec hfront
    obtain ⟨lo,hi⟩ := list_weight w sub
    obtain ⟨l,r⟩ := ih htail
    simp only [sumVal,List.map_append,List.sum_append_nat,remWt,List.map_cons,List.sum_cons] at *
    rw [len] at lo hi
    omega

def satisfies (Bs : List Bound) (xs : List Nat) : Prop :=
  ∀ B ∈ Bs, B.lo ≤ sumVal B.wt xs ∧ sumVal B.wt xs ≤ B.hi

theorem ranges_of_witness (Bs : List Bound) {selected xs : List Nat}
    {gs : List (Nat × List Nat)} (h : xs ∈ allGroups gs) (ok : satisfies Bs (selected ++ xs)) :
    Bs.all (fun b => inRange b selected gs) = true := by
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨l,r⟩ := ok b hb
  obtain ⟨low,high⟩ := weights_of_groups b.wt h
  simp only [sumVal,List.map_append,List.sum_append_nat] at l r
  simp only [inRange,Bool.and_eq_true,decide_eq_true_eq]
  change sumVal b.wt selected + remWt (minWt b.wt) gs ≤ b.hi ∧
    b.lo ≤ sumVal b.wt selected + remWt (maxWt b.wt) gs
  unfold sumVal at *
  omega

theorem closes_sound (Bs : List Bound) (fuel : Nat) {selected xs : List Nat}
    {gs : List (Nat × List Nat)} (h : xs ∈ allGroups gs) (ok : satisfies Bs (selected ++ xs)) :
    closes Bs fuel selected gs = false := by
  have ranges := ranges_of_witness Bs h ok
  induction fuel generalizing selected xs gs with
  | zero => cases gs <;> simp [closes,ranges]
  | succ n ih =>
    cases gs with
    | nil => simp [closes,ranges]
    | cons a tail =>
      rcases a with ⟨k,g⟩
      obtain ⟨front,hfront,hrest⟩ := List.mem_flatMap.mp h
      obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp hrest
      cases k with
      | zero =>
        have hf : front = [] := by simpa [multichoose] using hfront
        subst front
        simp only [List.nil_append] at *
        simpa [closes,ranges] using ih hr ok (ranges_of_witness Bs hr ok)
      | succ k =>
        obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp hfront
        cases hd : g.drop j with
        | nil => simp [hd] at hf
        | cons x r =>
          simp only [hd] at hf
          obtain ⟨sub,hs,rfl⟩ := List.mem_map.mp hf
          have next : sub ++ rest ∈ allGroups ((k,x::r)::tail) :=
            List.mem_flatMap.mpr ⟨sub,hs,List.mem_map.mpr ⟨rest,hr,rfl⟩⟩
          have nextOK : satisfies Bs ((x::selected) ++ sub ++ rest) := by
            intro b hb
            have H := ok b hb
            simp only [sumVal,List.map_append,List.map_cons,List.sum_append_nat,List.sum_cons] at *
            omega
          rw [List.append_assoc] at nextOK
          have no := ih next nextOK (ranges_of_witness Bs next nextOK)
          simp only [closes,ranges,Bool.not_true,Bool.false_eq_true,if_false,Nat.add_one_sub_one]
          apply List.all_eq_false.mpr
          refine ⟨j,hj,?_⟩
          simp [hd,no]

theorem multi_skip {n : Nat} {xs g : List Nat} (a : Nat) (h : xs ∈ multichoose n g) :
    xs ∈ multichoose n (a::g) := by
  cases n with
  | zero => exact h
  | succ n =>
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨j+1,List.mem_range.mpr (by have hj' := List.mem_range.mp hj; simp; omega),?_⟩
    simpa using h

theorem multi_take {n a : Nat} {xs g : List Nat} (h : xs ∈ multichoose n (a::g)) :
    a::xs ∈ multichoose (n+1) (a::g) := by
  apply List.mem_flatMap.mpr
  refine ⟨0,by simp,?_⟩
  exact List.mem_map.mpr ⟨xs,h,rfl⟩

theorem normalize_one (g : List Nat) : ∀ (n : Nat) (xs : List Nat),
    xs.length = n → xs ⊆ g → ∃ ys ∈ multichoose n g, ys.Perm xs := by
  induction g with
  | nil =>
    intro n xs hn h
    cases xs with
    | nil => subst n; exact ⟨[],by simp [multichoose],.nil⟩
    | cons a as => exact False.elim (List.not_mem_nil (h (by simp : a ∈ a::as)))
  | cons a g ih =>
    intro n
    induction n with
    | zero =>
      intro xs hn _
      obtain rfl := List.length_eq_zero_iff.mp hn
      exact ⟨[],by simp [multichoose],.nil⟩
    | succ n step =>
      intro xs hn sub
      by_cases ha : a ∈ xs
      · have le : (xs.erase a).length = n := by simp [List.length_erase_of_mem ha,hn]
        obtain ⟨ys,hm,hp⟩ := step (xs.erase a) le (fun _ hu => sub (List.mem_of_mem_erase hu))
        exact ⟨a::ys,multi_take hm,(hp.cons a).trans (List.perm_cons_erase ha).symm⟩
      · have small : xs ⊆ g := by
          intro x hx
          rcases List.mem_cons.mp (sub hx) with rfl | h
          · exact False.elim (ha hx)
          · exact h
        obtain ⟨ys,hm,hp⟩ := ih _ xs hn small
        exact ⟨ys,multi_skip a hm,hp⟩

inductive FitsBlocks : List (List Nat) → List (Nat × List Nat) → Prop where
  | nil : FitsBlocks [] []
  | cons {x : List Nat} {n : Nat} {g : List Nat} {xs gs} :
      x.length = n → x ⊆ g → FitsBlocks xs gs → FitsBlocks (x::xs) ((n,g)::gs)

theorem normalize_groups {blocks : List (List Nat)} {gs : List (Nat × List Nat)}
    (h : FitsBlocks blocks gs) :
    ∃ ys ∈ allGroups gs, ys.Perm blocks.flatten := by
  induction h with
  | nil => exact ⟨[],by simp [allGroups],.nil⟩
  | @cons front n g rest groups len sub _ ih =>
    obtain ⟨p,hm,hp⟩ := normalize_one g n front len sub
    obtain ⟨q,hn,hq⟩ := ih
    exact ⟨p++q,List.mem_flatMap.mpr ⟨p,hm,List.mem_map.mpr ⟨q,hn,rfl⟩⟩,hp.append hq⟩

inductive Hint where
  | fail (which : Nat)
  | children (hints : List Hint)

def vacant (gs : List (Nat × List Nat)) := gs.any (fun g => g.1 != 0 && g.2.isEmpty)

def replay (bs : List Bound) (fuel : Nat) (selected : List Nat)
    (gs : List (Nat × List Nat)) (h : Hint) : Bool :=
  match fuel, gs with
  | _, [] => match h with
      | .fail i => match bs[i]? with
        | some b => !(inRange b selected [])
        | none => false
      | .children _ => false
  | 0, _ => false
  | n+1, (k,g)::tail =>
    if k == 0 then replay bs n selected tail h else
    match h with
    | .fail i => match bs[i]? with
      | some b => !(inRange b selected ((k,g)::tail))
      | none => false
    | .children kids =>
      (List.range g.length).all fun j =>
        match g.drop j, kids[j]? with
        | x::xs, some c => replay bs n (x::selected) ((k-1,x::xs)::tail) c
        | _,_ => false
termination_by structural fuel

theorem reject_fail {bs : List Bound} {sel xs : List Nat} {gs : List (Nat × List Nat)}
    (pick : xs ∈ allGroups gs) (ok : satisfies bs (sel ++ xs)) (i : Nat) :
    (match bs[i]? with | some b => !(inRange b sel gs) | none => false) = false := by
  cases hb : bs[i]? with
  | none => rfl
  | some b =>
    have mem : b ∈ bs := List.mem_of_getElem? hb
    have h := List.all_eq_true.mp (ranges_of_witness bs pick ok) b mem
    simp [h]

theorem replay_sound (bs : List Bound) (fuel : Nat) {sel xs : List Nat}
    {gs : List (Nat × List Nat)} (pick : xs ∈ allGroups gs) (ok : satisfies bs (sel ++ xs))
    (hint : Hint) : replay bs fuel sel gs hint = false := by
  induction fuel generalizing sel xs gs hint with
  | zero =>
    cases gs with
    | nil => cases hint with
      | fail i => exact reject_fail pick ok i
      | children _ => rfl
    | cons p ps => rfl
  | succ n ih =>
    cases gs with
    | nil => cases hint with
      | fail i => exact reject_fail pick ok i
      | children _ => rfl
    | cons p tail =>
      rcases p with ⟨k,g⟩
      obtain ⟨front,hf,tt⟩ := List.mem_flatMap.mp pick
      obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp tt
      cases k with
      | zero =>
        have he : front = [] := by simpa [multichoose] using hf
        subst front
        exact ih hr ok hint
      | succ k =>
        cases hint with
        | fail i => exact reject_fail pick ok i
        | children kids =>
          obtain ⟨j,hj,hf⟩ := List.mem_flatMap.mp hf
          cases hd : g.drop j with
          | nil => simp [hd] at hf
          | cons x r =>
            simp only [hd] at hf
            obtain ⟨sub,hs,rfl⟩ := List.mem_map.mp hf
            have next : sub++rest ∈ allGroups ((k,x::r)::tail) :=
              List.mem_flatMap.mpr ⟨sub,hs,List.mem_map.mpr ⟨rest,hr,rfl⟩⟩
            have nextOK : satisfies bs ((x::sel) ++ (sub++rest)) := by
              intro b hb
              have H := ok b hb
              simp only [sumVal,List.map_append,List.map_cons,List.sum_append_nat,List.sum_cons] at *
              omega
            apply List.all_eq_false.mpr
            refine ⟨j,hj,?_⟩
            cases hc : kids[j]? with
            | none => simp [hd,hc]
            | some c => simp [hd,hc,ih next nextOK c]

theorem vacant_of_member {gs : List (Nat × List Nat)} {xs : List Nat} (h : xs ∈ allGroups gs) :
    vacant gs = false := by
  induction gs generalizing xs with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨k,g⟩
    obtain ⟨front,hf,tt⟩ := List.mem_flatMap.mp h
    obtain ⟨rest,hr,_⟩ := List.mem_map.mp tt
    have no := ih hr
    cases k with
    | zero => simpa [vacant] using no
    | succ k =>
      cases g with
      | nil => simp [multichoose] at hf
      | cons x g => simpa [vacant] using no

def jobsFor (kind : Nat) (R : List Nat) : List (List Nat × Nat) :=
  if possibleRight kind R then
    ([4,5] : List Nat).filterMap fun k =>
      if vacant (leftGroups kind R k) then none else some (R,k)
  else []

def prefixJobs (kind kr : Nat) (front : List Nat) : List (List Nat × Nat) :=
  (allGroups (rightGroups kind kr).tail).flatMap fun back => jobsFor kind (front ++ back)

def batchOK (kind : Nat) : List (List Nat × Nat) → List Hint → Bool
  | [],_ => true
  | _ :: _,[] => false
  | (R,k)::jobs,h::more =>
      replay (bounds kind R) 13 [] (leftGroups kind R k) h && batchOK kind jobs more

theorem batch_impossible {kind : Nat} {jobs : List (List Nat × Nat)} {hints : List Hint}
    {R L : List Nat} {k : Nat} (checked : batchOK kind jobs hints = true)
    (job : (R,k) ∈ jobs) (left : L ∈ allGroups (leftGroups kind R k))
    (feasible : satisfies (bounds kind R) L) : False := by
  induction jobs generalizing hints with
  | nil => simp at job
  | cons p jobs ih =>
    rcases p with ⟨R',k'⟩
    cases hints with
    | nil => simp [batchOK] at checked
    | cons h hs =>
      simp only [batchOK,Bool.and_eq_true] at checked
      rcases List.mem_cons.mp job with eq | tl
      · cases eq
        have contra := replay_sound (bounds kind R) 13 (sel := []) left (by simpa using feasible) h
        rw [contra] at checked
        exact Bool.noConfusion checked.1
      · exact ih checked.2 tl

def col (xs : List Nat) (i : Nat) := xs.filter fun s => s%4 == i

def rowsOK (n k : Nat) (xs allowed : List Nat) : Prop :=
  xs ⊆ allowed ∧ (col xs 0).length = n+k-10 ∧ (col xs 1).length = 5-k ∧
    (col xs 2).length = 5-k ∧ (col xs 3).length = k

def rightAllowed (kind : Nat) :=
  masks.filter fun t => fits kind t && (t%4 == 0 || 4 ≤ pop t)

theorem count_col (xs : List Nat) (i a : Nat) :
    (col xs i).count a = if a%4 = i then xs.count a else 0 := by
  by_cases h : a%4 = i
  · rw [if_pos h]
    exact List.count_filter (by simpa using h : (fun s : Nat => s%4 == i) a = true)
  · rw [if_neg h]
    apply List.count_eq_zero.mpr
    intro hm
    exact h (by simpa using (List.mem_filter.mp hm).2)

theorem col_perm (xs : List Nat) :
    (([col xs 0,col xs 1,col xs 2,col xs 3] : List (List Nat)).flatten.Perm xs) ∧
    (([col xs 1,col xs 2,col xs 0,col xs 3] : List (List Nat)).flatten.Perm xs) := by
  constructor <;> apply List.perm_iff_count.mpr <;> intro a <;>
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.count_append,count_col] <;>
    have m : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  all_goals rcases m with h | h | h | h <;> simp [h]

theorem col_sub {xs allowed : List Nat} (sub : xs ⊆ allowed) (i : Nat) :
    col xs i ⊆ col allowed i := by
  intro a ha
  obtain ⟨mem,test⟩ := List.mem_filter.mp ha
  exact List.mem_filter.mpr ⟨sub mem,test⟩

theorem right_normal {kind k : Nat} {xs : List Nat} (hh : rowsOK 9 k xs (rightAllowed kind)) :
    ∃ R ∈ allGroups (rightGroups kind k), R.Perm xs := by
  obtain ⟨sub,h0,h1,h2,h3⟩ := hh
  have fitsB : FitsBlocks [col xs 0,col xs 1,col xs 2,col xs 3] (rightGroups kind k) :=
    .cons h0 (col_sub sub 0) (.cons h1 (col_sub sub 1)
      (.cons h2 (col_sub sub 2) (.cons h3 (col_sub sub 3) .nil)))
  obtain ⟨R,hR,hp⟩ := normalize_groups fitsB
  exact ⟨R,hR,hp.trans (col_perm xs).1⟩

theorem left_normal {kind k : Nat} {xs R : List Nat} (hh : rowsOK 8 k xs (leftAllowed kind R)) :
    ∃ L ∈ allGroups (leftGroups kind R k), L.Perm xs := by
  obtain ⟨sub,h0,h1,h2,h3⟩ := hh
  have fitsB : FitsBlocks [col xs 1,col xs 2,col xs 0,col xs 3] (leftGroups kind R k) :=
    .cons h1 (col_sub sub 1) (.cons h2 (col_sub sub 2)
      (.cons h0 (col_sub sub 0) (.cons h3 (col_sub sub 3) .nil)))
  obtain ⟨L,hL,hp⟩ := normalize_groups fitsB
  exact ⟨L,hL,hp.trans (col_perm xs).2⟩

theorem sum_perm {a b : List Nat} (h : a.Perm b) (f : Nat → Nat) :
    sumVal f a = sumVal f b := (h.map f).sum_nat

theorem leftAllowed_perm {a b : List Nat} (h : a.Perm b) (kind : Nat) :
    leftAllowed kind a = leftAllowed kind b := by
  simp only [leftAllowed,h.countP_eq]

theorem possibleRight_perm {a b : List Nat} (h : a.Perm b) (kind : Nat) :
    possibleRight kind a = possibleRight kind b := by
  simp only [possibleRight,sum_perm h]

theorem bounds_perm {a b : List Nat} (h : a.Perm b) (kind : Nat) :
    (bounds kind a).Perm (bounds kind b) := by
  unfold bounds
  dsimp only [Id.run]
  simp only [sum_perm h,h.count_eq,h.countP_eq]
  exact ((h.map _).append_right _ |>.append_right _).append_right _

theorem satisfies_perm {a b : List Nat} {A B : List Bound} (hp : a.Perm b) (hw : A.Perm B) :
    satisfies A a → satisfies B b := by
  intro h bound hb
  rw [← sum_perm hp]
  exact h bound (hw.mem_iff.mpr hb)


def firstLists (kind k : Nat) : List (List Nat) :=
  match rightGroups kind k with
  | [] => []
  | (n,g)::_ => multichoose n g

def PrefixesClean (kind k : Nat) (fronts : List (List Nat)) : Prop :=
  ∀ j ∈ fronts.flatMap (prefixJobs kind k), ∀ L ∈ allGroups (leftGroups kind j.1 j.2),
    satisfies (bounds kind j.1) L → False

theorem clean_append {kind k : Nat} {a b : List (List Nat)}
    (ua : PrefixesClean kind k a) (ub : PrefixesClean kind k b) :
    PrefixesClean kind k (a++b) := by
  intro j hj
  rw [List.flatMap_append,List.mem_append] at hj
  exact hj.elim (ua j) (ub j)

theorem clean_of_batch {kind k : Nat} {fronts : List (List Nat)} {cert : List Hint}
    (checked : batchOK kind (fronts.flatMap (prefixJobs kind k)) cert = true) :
    PrefixesClean kind k fronts := by
  rintro ⟨R,kl⟩ hj L hl ok
  exact batch_impossible checked hj hl ok

private def empty3x0 : List (List Nat) := [[0,0],[0,4],[0,8],[0,12],[0,16],[0,20],[0,24],[0,28],[4,4],[4,8],[4,12],[4,16]]

private def empty3x0h : List Hint := [.fail 11,.fail 11,.fail 11,.fail 11,.fail 12,.fail 11,.fail 12]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty3x0_checked : batchOK 0 (empty3x0.flatMap (prefixJobs 0 3)) empty3x0h = true := by decide +kernel

private theorem empty3x0_clean : PrefixesClean 0 3 empty3x0 := @clean_of_batch 0 3 empty3x0 empty3x0h empty3x0_checked

private def empty3x1 : List (List Nat) := [[4,20],[4,24],[4,28],[8,8],[8,12],[8,16],[8,20],[8,24],[8,28],[12,12],[12,16],[12,20]]

private def empty3x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty3x1_checked : batchOK 0 (empty3x1.flatMap (prefixJobs 0 3)) empty3x1h = true := by decide +kernel

private theorem empty3x1_clean : PrefixesClean 0 3 empty3x1 := @clean_of_batch 0 3 empty3x1 empty3x1h empty3x1_checked

private def empty3x2 : List (List Nat) := [[12,24],[12,28],[16,16],[16,20],[16,24],[16,28],[20,20],[20,24],[20,28],[24,24],[24,28],[28,28]]

private def empty3x2h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty3x2_checked : batchOK 0 (empty3x2.flatMap (prefixJobs 0 3)) empty3x2h = true := by decide +kernel

private theorem empty3x2_clean : PrefixesClean 0 3 empty3x2 := @clean_of_batch 0 3 empty3x2 empty3x2h empty3x2_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty3_cover : firstLists 0 3 = empty3x0 ++ empty3x1 ++ empty3x2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem empty3_clean : PrefixesClean 0 3 (firstLists 0 3) := by
  rw [empty3_cover]
  exact @clean_append 0 3 empty3x0 (empty3x1 ++ empty3x2) empty3x0_clean (@clean_append 0 3 empty3x1 (empty3x2) empty3x1_clean (empty3x2_clean))

private def empty4x0 : List (List Nat) := [[0,0,0],[0,0,4]]

private def empty4x0h : List Hint := [.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.children [.children [.children [.fail 14,.fail 3],.fail 3],.fail 3],.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 3,.fail 14,.fail 14,.fail 14,.fail 12,.fail 12,.fail 14,.fail 14,.fail 14,.fail 14,.fail 14,.fail 12,.fail 12,.fail 12,.fail 12,.fail 13,.fail 13,.fail 13,.fail 13,.fail 13,.fail 13,.fail 12,.fail 12,.fail 12]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x0_checked : batchOK 0 (empty4x0.flatMap (prefixJobs 0 4)) empty4x0h = true := by decide +kernel

private theorem empty4x0_clean : PrefixesClean 0 4 empty4x0 := @clean_of_batch 0 4 empty4x0 empty4x0h empty4x0_checked

private def empty4x1 : List (List Nat) := [[0,0,8],[0,0,12],[0,0,16],[0,0,20]]

private def empty4x1h : List Hint := [.fail 11,.fail 14,.fail 11,.fail 14,.fail 11,.fail 14,.fail 11,.fail 14,.fail 14,.fail 11,.fail 14,.fail 14,.fail 11,.fail 13,.fail 11,.fail 13,.fail 13,.fail 11,.fail 13,.fail 13,.fail 11,.fail 13,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 11,.fail 12,.fail 11,.fail 11,.fail 14,.fail 11,.fail 12,.fail 12,.fail 11,.fail 14,.fail 11,.fail 14,.fail 14,.fail 11,.fail 12,.fail 12,.fail 11,.fail 14,.fail 14,.fail 14,.fail 11,.fail 12,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x1_checked : batchOK 0 (empty4x1.flatMap (prefixJobs 0 4)) empty4x1h = true := by decide +kernel

private theorem empty4x1_clean : PrefixesClean 0 4 empty4x1 := @clean_of_batch 0 4 empty4x1 empty4x1h empty4x1_checked

private def empty4x2 : List (List Nat) := [[0,0,24],[0,0,28],[0,4,4],[0,4,8],[0,4,12],[0,4,16],[0,4,20],[0,4,24],[0,4,28],[0,8,8],[0,8,12],[0,8,16]]

private def empty4x2h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x2_checked : batchOK 0 (empty4x2.flatMap (prefixJobs 0 4)) empty4x2h = true := by decide +kernel

private theorem empty4x2_clean : PrefixesClean 0 4 empty4x2 := @clean_of_batch 0 4 empty4x2 empty4x2h empty4x2_checked

private def empty4x3 : List (List Nat) := [[0,8,20],[0,8,24],[0,8,28],[0,12,12],[0,12,16],[0,12,20],[0,12,24],[0,12,28],[0,16,16],[0,16,20],[0,16,24],[0,16,28]]

private def empty4x3h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x3_checked : batchOK 0 (empty4x3.flatMap (prefixJobs 0 4)) empty4x3h = true := by decide +kernel

private theorem empty4x3_clean : PrefixesClean 0 4 empty4x3 := @clean_of_batch 0 4 empty4x3 empty4x3h empty4x3_checked

private def empty4x4 : List (List Nat) := [[0,20,20],[0,20,24],[0,20,28],[0,24,24],[0,24,28],[0,28,28],[4,4,4],[4,4,8],[4,4,12],[4,4,16],[4,4,20],[4,4,24]]

private def empty4x4h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x4_checked : batchOK 0 (empty4x4.flatMap (prefixJobs 0 4)) empty4x4h = true := by decide +kernel

private theorem empty4x4_clean : PrefixesClean 0 4 empty4x4 := @clean_of_batch 0 4 empty4x4 empty4x4h empty4x4_checked

private def empty4x5 : List (List Nat) := [[4,4,28],[4,8,8],[4,8,12],[4,8,16],[4,8,20],[4,8,24],[4,8,28],[4,12,12],[4,12,16],[4,12,20],[4,12,24],[4,12,28]]

private def empty4x5h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x5_checked : batchOK 0 (empty4x5.flatMap (prefixJobs 0 4)) empty4x5h = true := by decide +kernel

private theorem empty4x5_clean : PrefixesClean 0 4 empty4x5 := @clean_of_batch 0 4 empty4x5 empty4x5h empty4x5_checked

private def empty4x6 : List (List Nat) := [[4,16,16],[4,16,20],[4,16,24],[4,16,28],[4,20,20],[4,20,24],[4,20,28],[4,24,24],[4,24,28],[4,28,28],[8,8,8],[8,8,12]]

private def empty4x6h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x6_checked : batchOK 0 (empty4x6.flatMap (prefixJobs 0 4)) empty4x6h = true := by decide +kernel

private theorem empty4x6_clean : PrefixesClean 0 4 empty4x6 := @clean_of_batch 0 4 empty4x6 empty4x6h empty4x6_checked

private def empty4x7 : List (List Nat) := [[8,8,16],[8,8,20],[8,8,24],[8,8,28],[8,12,12],[8,12,16],[8,12,20],[8,12,24],[8,12,28],[8,16,16],[8,16,20],[8,16,24]]

private def empty4x7h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x7_checked : batchOK 0 (empty4x7.flatMap (prefixJobs 0 4)) empty4x7h = true := by decide +kernel

private theorem empty4x7_clean : PrefixesClean 0 4 empty4x7 := @clean_of_batch 0 4 empty4x7 empty4x7h empty4x7_checked

private def empty4x8 : List (List Nat) := [[8,16,28],[8,20,20],[8,20,24],[8,20,28],[8,24,24],[8,24,28],[8,28,28],[12,12,12],[12,12,16],[12,12,20],[12,12,24],[12,12,28]]

private def empty4x8h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x8_checked : batchOK 0 (empty4x8.flatMap (prefixJobs 0 4)) empty4x8h = true := by decide +kernel

private theorem empty4x8_clean : PrefixesClean 0 4 empty4x8 := @clean_of_batch 0 4 empty4x8 empty4x8h empty4x8_checked

private def empty4x9 : List (List Nat) := [[12,16,16],[12,16,20],[12,16,24],[12,16,28],[12,20,20],[12,20,24],[12,20,28],[12,24,24],[12,24,28],[12,28,28],[16,16,16],[16,16,20]]

private def empty4x9h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x9_checked : batchOK 0 (empty4x9.flatMap (prefixJobs 0 4)) empty4x9h = true := by decide +kernel

private theorem empty4x9_clean : PrefixesClean 0 4 empty4x9 := @clean_of_batch 0 4 empty4x9 empty4x9h empty4x9_checked

private def empty4x10 : List (List Nat) := [[16,16,24],[16,16,28],[16,20,20],[16,20,24],[16,20,28],[16,24,24],[16,24,28],[16,28,28],[20,20,20],[20,20,24],[20,20,28],[20,24,24]]

private def empty4x10h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x10_checked : batchOK 0 (empty4x10.flatMap (prefixJobs 0 4)) empty4x10h = true := by decide +kernel

private theorem empty4x10_clean : PrefixesClean 0 4 empty4x10 := @clean_of_batch 0 4 empty4x10 empty4x10h empty4x10_checked

private def empty4x11 : List (List Nat) := [[20,24,28],[20,28,28],[24,24,24],[24,24,28],[24,28,28],[28,28,28]]

private def empty4x11h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4x11_checked : batchOK 0 (empty4x11.flatMap (prefixJobs 0 4)) empty4x11h = true := by decide +kernel

private theorem empty4x11_clean : PrefixesClean 0 4 empty4x11 := @clean_of_batch 0 4 empty4x11 empty4x11h empty4x11_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty4_cover : firstLists 0 4 = empty4x0 ++ empty4x1 ++ empty4x2 ++ empty4x3 ++ empty4x4 ++ empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem empty4_clean : PrefixesClean 0 4 (firstLists 0 4) := by
  rw [empty4_cover]
  exact @clean_append 0 4 empty4x0 (empty4x1 ++ empty4x2 ++ empty4x3 ++ empty4x4 ++ empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x0_clean (@clean_append 0 4 empty4x1 (empty4x2 ++ empty4x3 ++ empty4x4 ++ empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x1_clean (@clean_append 0 4 empty4x2 (empty4x3 ++ empty4x4 ++ empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x2_clean (@clean_append 0 4 empty4x3 (empty4x4 ++ empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x3_clean (@clean_append 0 4 empty4x4 (empty4x5 ++ empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x4_clean (@clean_append 0 4 empty4x5 (empty4x6 ++ empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x5_clean (@clean_append 0 4 empty4x6 (empty4x7 ++ empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x6_clean (@clean_append 0 4 empty4x7 (empty4x8 ++ empty4x9 ++ empty4x10 ++ empty4x11) empty4x7_clean (@clean_append 0 4 empty4x8 (empty4x9 ++ empty4x10 ++ empty4x11) empty4x8_clean (@clean_append 0 4 empty4x9 (empty4x10 ++ empty4x11) empty4x9_clean (@clean_append 0 4 empty4x10 (empty4x11) empty4x10_clean (empty4x11_clean)))))))))))

private def empty5x0 : List (List Nat) := [[0,0,0,0]]

private def empty5x0h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 44,.fail 4],.fail 7,.fail 4],.fail 7,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 6,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 6,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 44,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 12,.fail 44,.fail 4],.fail 7,.fail 4],.fail 7,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 6,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 44,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.fail 11,.fail 44,.fail 4],.fail 7,.fail 4],.fail 7,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 44,.fail 4],.fail 6,.fail 4],.fail 6,.fail 4],.fail 4,.children [.children [.children [.fail 44,.fail 4],.fail 4],.fail 4],.fail 15,.fail 15]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x0_checked : batchOK 0 (empty5x0.flatMap (prefixJobs 0 5)) empty5x0h = true := by decide +kernel

private theorem empty5x0_clean : PrefixesClean 0 5 empty5x0 := @clean_of_batch 0 5 empty5x0 empty5x0h empty5x0_checked

private def empty5x1 : List (List Nat) := [[0,0,0,4]]

private def empty5x1h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 20,.children [.fail 12,.fail 20,.fail 3],.fail 20,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 24,.fail 24,.children [.fail 11,.fail 3],.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 24,.fail 28,.fail 3],.children [.fail 20,.fail 3],.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 28,.fail 28,.fail 3],.children [.fail 20,.fail 3],.fail 3],.children [.children [.fail 13,.fail 13,.fail 20,.fail 28,.fail 20,.fail 3],.children [.fail 13,.fail 28,.children [.fail 3,.fail 28,.fail 3],.children [.fail 20,.fail 3],.fail 3],.fail 28,.children [.fail 28,.fail 28,.fail 3],.children [.fail 20,.fail 3],.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 20,.children [.fail 13,.fail 12,.fail 12,.fail 20,.fail 3],.fail 12,.fail 12,.fail 20,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 13,.fail 11,.children [.fail 12,.fail 11,.fail 3],.fail 11,.fail 3],.children [.fail 13,.children [.fail 11,.fail 12,.fail 11,.fail 3],.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 12,.fail 11,.fail 3],.children [.fail 12,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 20,.children [.fail 12,.fail 20,.fail 3],.fail 20,.fail 3],.children [.fail 13,.children [.fail 12,.fail 12,.fail 20,.fail 3],.children [.fail 3,.children [.fail 20,.fail 3],.fail 3],.children [.fail 20,.fail 3],.fail 3],.children [.fail 12,.fail 12,.fail 20,.fail 3],.children [.fail 12,.children [.fail 20,.fail 3],.fail 3],.children [.fail 20,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 20,.children [.fail 12,.fail 20,.fail 3],.fail 20,.fail 3],.children [.fail 13,.children [.fail 12,.fail 12,.fail 20,.fail 3],.children [.fail 3,.children [.fail 20,.fail 3],.fail 3],.children [.fail 20,.fail 3],.fail 3],.children [.fail 12,.fail 12,.fail 20,.fail 3],.children [.fail 12,.children [.fail 20,.fail 3],.fail 3],.children [.fail 20,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 11,.children [.fail 13,.fail 11,.fail 24,.fail 11,.fail 3],.fail 11,.fail 24,.fail 11,.fail 3],.fail 4],.fail 4],.fail 3],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 13,.fail 11,.children [.fail 24,.fail 11,.fail 3],.fail 11,.fail 3],.children [.fail 13,.children [.fail 11,.fail 24,.fail 11,.fail 3],.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 24,.fail 11,.fail 3],.children [.fail 24,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 28,.fail 28,.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 13,.children [.fail 28,.fail 28,.fail 28,.fail 3],.children [.fail 3,.children [.fail 28,.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3],.children [.fail 28,.fail 28,.fail 28,.fail 3],.children [.children [.fail 3,.fail 28,.fail 3],.children [.fail 28,.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 28,.fail 28,.fail 3],.children [.fail 20,.fail 3],.fail 3],.children [.fail 13,.children [.fail 28,.fail 28,.fail 28,.fail 3],.children [.fail 3,.children [.fail 28,.fail 3],.fail 3],.children [.children [.fail 20,.fail 3],.fail 3],.fail 3],.children [.fail 28,.fail 28,.fail 28,.fail 3],.children [.children [.fail 3,.fail 28,.fail 3],.children [.fail 28,.fail 3],.fail 3],.children [.children [.fail 20,.fail 3],.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 32,.fail 32,.fail 12,.fail 12,.children [.fail 11,.fail 3],.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 36,.children [.fail 32,.fail 12,.fail 12,.fail 36,.fail 3],.fail 12,.fail 12,.children [.fail 20,.fail 3],.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 36,.children [.fail 36,.fail 12,.fail 12,.fail 36,.fail 3],.fail 12,.fail 12,.children [.fail 20,.fail 3],.fail 3],.children [.fail 36,.children [.fail 36,.fail 36,.children [.fail 3,.fail 36,.fail 3],.fail 36,.fail 3],.children [.fail 12,.fail 12,.fail 20,.fail 3],.children [.fail 12,.children [.fail 20,.fail 3],.fail 3],.children [.fail 20,.fail 3],.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 11,.fail 32,.fail 11,.children [.fail 12,.fail 11,.fail 3],.fail 11,.fail 3],.fail 4],.fail 4],.fail 3],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 32,.fail 11,.children [.fail 12,.fail 11,.fail 3],.fail 11,.fail 3],.children [.fail 32,.children [.fail 11,.fail 12,.fail 11,.fail 3],.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 12,.fail 11,.fail 3],.children [.fail 12,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 36,.children [.fail 12,.fail 36,.fail 3],.fail 36,.fail 3],.children [.children [.fail 3,.fail 36,.fail 3,.fail 36,.fail 3],.children [.fail 12,.fail 12,.fail 36,.fail 3],.children [.fail 3,.children [.fail 36,.fail 3],.fail 3],.children [.fail 36,.fail 3],.fail 3],.children [.fail 12,.fail 12,.children [.fail 11,.fail 3],.fail 3],.children [.fail 12,.children [.children [.fail 11,.fail 3],.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 36,.children [.fail 12,.fail 36,.fail 3],.fail 36,.fail 3],.children [.children [.fail 3,.fail 36,.fail 3,.fail 36,.fail 3],.children [.fail 12,.fail 12,.fail 36,.fail 3],.children [.fail 3,.children [.fail 36,.fail 3],.fail 3],.children [.fail 36,.fail 3],.fail 3],.children [.fail 12,.fail 12,.children [.fail 20,.fail 3],.fail 3],.children [.fail 12,.children [.children [.fail 20,.fail 3],.fail 3],.fail 3],.children [.children [.fail 20,.fail 3],.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.children [.fail 11,.fail 32,.fail 11,.fail 24,.fail 11,.fail 3]],.fail 8],.fail 3],.fail 4,.children [.children [.children [.children [.fail 11,.children [.fail 32,.fail 11,.fail 40,.fail 11,.fail 3],.fail 11,.children [.fail 24,.fail 11,.fail 3],.fail 11,.fail 3],.children [.children [.fail 11,.fail 32,.fail 11,.fail 40,.fail 11,.fail 3],.children [.fail 3,.fail 40,.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 24,.fail 11,.fail 3],.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3]],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.children [.fail 11,.children [.fail 13,.fail 11,.fail 40,.fail 11,.fail 3],.fail 11,.children [.fail 40,.fail 11,.fail 3],.fail 11,.fail 3],.children [.children [.fail 3,.fail 40,.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 40,.fail 11,.fail 3],.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.children [.fail 12,.fail 11,.fail 3],.fail 11,.fail 3],.children [.children [.fail 3,.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.fail 11,.fail 3],.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.children [.fail 13,.fail 36,.fail 44,.fail 36,.fail 3],.fail 44,.children [.fail 44,.fail 44,.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.children [.fail 3,.fail 44,.fail 3,.children [.fail 36,.fail 3],.fail 3],.children [.fail 28,.fail 44,.fail 44,.fail 3],.children [.fail 3,.children [.fail 44,.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3],.children [.fail 28,.children [.fail 12,.fail 28,.fail 3],.children [.fail 11,.fail 3],.fail 3],.children [.children [.fail 3,.children [.fail 28,.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3],.children [.children [.fail 11,.fail 3],.fail 3],.fail 3]]]],.fail 15,.fail 15]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x1_checked : batchOK 0 (empty5x1.flatMap (prefixJobs 0 5)) empty5x1h = true := by decide +kernel

private theorem empty5x1_clean : PrefixesClean 0 5 empty5x1 := @clean_of_batch 0 5 empty5x1 empty5x1h empty5x1_checked

private def empty5x2 : List (List Nat) := [[0,0,0,8]]

private def empty5x2h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 20,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 24,.fail 24,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.children [.fail 13,.fail 13,.fail 24,.fail 24,.fail 3,.fail 3],.children [.fail 13,.fail 28,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 28,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 12,.children [.fail 13,.fail 12,.fail 12,.fail 3,.fail 3],.fail 12,.fail 12,.fail 3,.fail 3],.fail 4],.fail 4],.fail 3],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 13,.children [.fail 11,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 13,.children [.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 24,.children [.fail 13,.fail 11,.fail 24,.fail 3,.fail 3],.fail 11,.fail 24,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 24,.fail 24,.fail 3,.fail 3],.children [.fail 13,.children [.fail 11,.fail 24,.fail 3,.fail 3],.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.fail 24,.fail 3,.fail 3],.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 13,.children [.fail 28,.fail 28,.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 28,.fail 28,.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 24,.fail 24,.fail 3,.fail 3],.children [.fail 13,.children [.fail 11,.fail 24,.fail 3,.fail 3],.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.fail 24,.fail 3,.fail 3],.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 28,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 13,.children [.fail 28,.fail 28,.fail 3,.fail 3],.children [.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 28,.fail 28,.fail 3,.fail 3],.children [.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.children [.fail 12,.fail 32,.fail 12,.fail 12,.fail 3,.fail 3]],.fail 8],.fail 3],.fail 4,.children [.children [.children [.children [.fail 12,.fail 32,.fail 12,.fail 12,.fail 3,.fail 3],.fail 7],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.fail 12,.children [.fail 32,.fail 12,.fail 12,.fail 3,.fail 3],.fail 12,.fail 12,.fail 3,.fail 3],.children [.children [.fail 12,.fail 32,.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 3,.fail 36,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3]],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.fail 32,.fail 32,.fail 11,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 32,.children [.fail 11,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.children [.fail 13,.fail 12,.fail 12,.fail 3,.fail 3],.fail 12,.fail 12,.fail 3,.fail 3],.children [.children [.fail 3,.fail 36,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 12,.fail 12,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 40,.children [.fail 32,.fail 11,.fail 40,.fail 3,.fail 3],.fail 11,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 40,.fail 3,.fail 3],.children [.children [.fail 3,.fail 40,.fail 40,.fail 3,.fail 3],.children [.fail 11,.fail 40,.fail 3,.fail 3],.children [.fail 40,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.children [.fail 13,.fail 40,.fail 40,.fail 3,.fail 3],.fail 44,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.children [.fail 3,.fail 44,.children [.fail 40,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 28,.fail 44,.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 28,.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 40,.children [.fail 40,.fail 11,.fail 40,.fail 3,.fail 3],.fail 11,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 40,.children [.fail 40,.fail 40,.fail 40,.fail 3,.fail 3],.children [.fail 11,.fail 24,.fail 3,.fail 3],.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 40,.fail 3,.fail 3],.children [.children [.fail 3,.fail 40,.fail 40,.fail 3,.fail 3],.children [.fail 11,.fail 40,.fail 3,.fail 3],.children [.fail 40,.fail 3,.fail 3],.fail 3,.fail 3],.children [.fail 11,.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.children [.children [.fail 24,.fail 3,.fail 3],.fail 3,.fail 3],.fail 3,.fail 3]]]],.fail 15,.fail 15]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x2_checked : batchOK 0 (empty5x2.flatMap (prefixJobs 0 5)) empty5x2h = true := by decide +kernel

private theorem empty5x2_clean : PrefixesClean 0 5 empty5x2 := @clean_of_batch 0 5 empty5x2 empty5x2h empty5x2_checked

private def empty5x3 : List (List Nat) := [[0,0,0,12]]

private def empty5x3h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 20,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 24,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 12,.fail 3,.fail 3,.fail 3],.fail 12,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 11,.fail 3,.fail 3,.fail 3],.fail 11,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.fail 8],.fail 8],.fail 8],.fail 4,.children [.children [.children [.children [.fail 32,.fail 12,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.children [.fail 32,.fail 12,.fail 3,.fail 3,.fail 3],.fail 12,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 12,.fail 3,.fail 3,.fail 3],.fail 12,.fail 3,.fail 3,.fail 3],.children [.children [.fail 36,.fail 36,.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 32,.fail 11,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 32,.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 36,.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 36,.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 12,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 32,.fail 11,.fail 3,.fail 3,.fail 3],.fail 11,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 40,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 44,.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 44,.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 11,.fail 3,.fail 3,.fail 3],.fail 11,.fail 3,.fail 3,.fail 3],.children [.children [.fail 40,.fail 40,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 40,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.children [.fail 13,.fail 44,.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 15,.children [.children [.children [.children [.children [.children [.fail 13,.fail 44,.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 28,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x3_checked : batchOK 0 (empty5x3.flatMap (prefixJobs 0 5)) empty5x3h = true := by decide +kernel

private theorem empty5x3_clean : PrefixesClean 0 5 empty5x3 := @clean_of_batch 0 5 empty5x3 empty5x3h empty5x3_checked

private def empty5x4 : List (List Nat) := [[0,0,0,16]]

private def empty5x4h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3]],.fail 8],.fail 3],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]],.fail 7],.fail 3],.fail 4,.children [.children [.children [.children [.fail 12,.fail 20,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 24,.fail 11,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 13,.fail 3,.fail 3,.fail 3],.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 32,.fail 11,.fail 32,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 32,.fail 3,.fail 3,.fail 3],.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 36,.fail 36,.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 3,.fail 3,.fail 3],.children [.fail 11,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 36,.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.children [.fail 12,.fail 32,.fail 32,.fail 3,.fail 3,.fail 3],.fail 36,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 3,.fail 3,.fail 3],.children [.fail 11,.fail 32,.fail 3,.fail 3,.fail 3],.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 36,.fail 36,.fail 3,.fail 3,.fail 3],.children [.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.fail 40,.children [.fail 11,.fail 32,.fail 3,.fail 3,.fail 3],.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 3,.fail 3,.fail 3],.children [.fail 11,.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.children [.children [.fail 32,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3]]]],.fail 15,.fail 15]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x4_checked : batchOK 0 (empty5x4.flatMap (prefixJobs 0 5)) empty5x4h = true := by decide +kernel

private theorem empty5x4_clean : PrefixesClean 0 5 empty5x4 := @clean_of_batch 0 5 empty5x4 empty5x4h empty5x4_checked

private def empty5x5 : List (List Nat) := [[0,0,0,20]]

private def empty5x5h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 8],.fail 8],.fail 8],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 20,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 32,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 15,.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x5_checked : batchOK 0 (empty5x5.flatMap (prefixJobs 0 5)) empty5x5h = true := by decide +kernel

private theorem empty5x5_clean : PrefixesClean 0 5 empty5x5 := @clean_of_batch 0 5 empty5x5 empty5x5h empty5x5_checked

private def empty5x6 : List (List Nat) := [[0,0,0,24]]

private def empty5x6h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 8],.fail 8],.fail 8],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 24,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 32,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]],.fail 15,.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 3,.fail 3,.fail 3],.fail 3,.fail 3,.fail 3,.fail 3]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x6_checked : batchOK 0 (empty5x6.flatMap (prefixJobs 0 5)) empty5x6h = true := by decide +kernel

private theorem empty5x6_clean : PrefixesClean 0 5 empty5x6 := @clean_of_batch 0 5 empty5x6 empty5x6h empty5x6_checked

private def empty5x7 : List (List Nat) := [[0,0,0,28]]

private def empty5x7h : List Hint := [.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x7_checked : batchOK 0 (empty5x7.flatMap (prefixJobs 0 5)) empty5x7h = true := by decide +kernel

private theorem empty5x7_clean : PrefixesClean 0 5 empty5x7 := @clean_of_batch 0 5 empty5x7 empty5x7h empty5x7_checked

private def empty5x8 : List (List Nat) := [[0,0,4,4]]

private def empty5x8h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 20,.fail 20,.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 24,.children [.fail 11,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 20,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 20,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 20,.fail 12,.fail 20,.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 20,.fail 20,.fail 2],.children [.fail 12,.fail 20,.fail 2],.children [.fail 20,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 20,.fail 20,.fail 2],.children [.fail 12,.fail 20,.fail 2],.children [.fail 20,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.fail 4],.fail 4],.fail 2],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 11,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 11,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 20,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 20,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 20,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 20,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 12,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 32,.fail 12,.children [.fail 11,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 36,.fail 12,.children [.fail 20,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 36,.fail 12,.children [.fail 20,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.fail 4],.fail 4],.fail 2],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 36,.fail 2],.children [.fail 12,.children [.fail 11,.fail 2],.fail 2],.children [.children [.fail 11,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 36,.fail 2],.children [.fail 12,.children [.fail 20,.fail 2],.fail 2],.children [.children [.fail 20,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 36,.fail 2],.children [.fail 12,.children [.fail 20,.fail 2],.fail 2],.children [.children [.fail 20,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 11,.children [.fail 11,.fail 11,.fail 11,.fail 2]],.children [.children [.fail 32,.fail 24,.children [.fail 11,.fail 2],.fail 2]]],.fail 2],.fail 4,.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 2],.fail 2]],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.children [.fail 11,.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 11,.fail 2],.children [.fail 11,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 44,.children [.fail 11,.fail 2],.fail 2],.children [.fail 28,.children [.fail 11,.fail 2],.fail 2],.children [.children [.fail 11,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 36,.fail 44,.children [.fail 36,.fail 2],.fail 2],.children [.fail 28,.children [.fail 28,.fail 2],.fail 2],.children [.children [.children [.fail 11,.fail 14],.fail 2],.fail 2],.fail 2]]]],.fail 15,.children [.children [.children [.children [.children [.fail 36,.fail 44,.children [.fail 36,.fail 2],.fail 2],.children [.fail 28,.children [.fail 28,.fail 2],.fail 2],.children [.children [.children [.fail 20,.fail 14],.fail 2],.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x8_checked : batchOK 0 (empty5x8.flatMap (prefixJobs 0 5)) empty5x8h = true := by decide +kernel

private theorem empty5x8_clean : PrefixesClean 0 5 empty5x8 := @clean_of_batch 0 5 empty5x8 empty5x8h empty5x8_checked

private def empty5x9 : List (List Nat) := [[0,0,4,8]]

private def empty5x9h : List Hint := [.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.fail 20,.fail 14,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 24,.fail 24,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 4],.fail 4],.fail 3],.children [.children [.children [.children [.children [.fail 11,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 24,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 24,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 28,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 28,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 24,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 28,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 28,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 12,.fail 8],.fail 8],.fail 3],.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 3],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.children [.children [.fail 11,.fail 24,.fail 3,.fail 2],.children [.fail 2,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x9_checked : batchOK 0 (empty5x9.flatMap (prefixJobs 0 5)) empty5x9h = true := by decide +kernel

private theorem empty5x9_clean : PrefixesClean 0 5 empty5x9 := @clean_of_batch 0 5 empty5x9 empty5x9h empty5x9_checked

private def empty5x10 : List (List Nat) := [[0,0,4,12]]

private def empty5x10h : List Hint := [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x10_checked : batchOK 0 (empty5x10.flatMap (prefixJobs 0 5)) empty5x10h = true := by decide +kernel

private theorem empty5x10_clean : PrefixesClean 0 5 empty5x10 := @clean_of_batch 0 5 empty5x10 empty5x10h empty5x10_checked

private def empty5x11 : List (List Nat) := [[0,0,4,16]]

private def empty5x11h : List Hint := [.children [.children [.children [.fail 13,.fail 8],.fail 8],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 3],.children [.children [.children [.children [.fail 20,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 32,.fail 32,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 11,.fail 32,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 32,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.children [.fail 11,.fail 32,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 36,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.children [.children [.fail 11,.fail 32,.fail 3,.fail 2],.children [.fail 2,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x11_checked : batchOK 0 (empty5x11.flatMap (prefixJobs 0 5)) empty5x11h = true := by decide +kernel

private theorem empty5x11_clean : PrefixesClean 0 5 empty5x11 := @clean_of_batch 0 5 empty5x11 empty5x11h empty5x11_checked

private def empty5x12 : List (List Nat) := [[0,0,4,20]]

private def empty5x12h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x12_checked : batchOK 0 (empty5x12.flatMap (prefixJobs 0 5)) empty5x12h = true := by decide +kernel

private theorem empty5x12_clean : PrefixesClean 0 5 empty5x12 := @clean_of_batch 0 5 empty5x12 empty5x12h empty5x12_checked

private def empty5x13 : List (List Nat) := [[0,0,4,24],[0,0,4,28]]

private def empty5x13h : List Hint := [.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x13_checked : batchOK 0 (empty5x13.flatMap (prefixJobs 0 5)) empty5x13h = true := by decide +kernel

private theorem empty5x13_clean : PrefixesClean 0 5 empty5x13 := @clean_of_batch 0 5 empty5x13 empty5x13h empty5x13_checked

private def empty5x14 : List (List Nat) := [[0,0,8,8]]

private def empty5x14h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.children [.fail 13,.fail 20,.children [.fail 12,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 24,.fail 24,.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 24,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 24,.fail 2],.fail 2],.fail 6],.fail 6],.fail 6],.fail 4,.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.fail 4],.fail 4],.fail 2],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.fail 11,.fail 12,.fail 2],.children [.fail 12,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 24,.fail 11,.fail 24,.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 24,.fail 24,.fail 2],.children [.fail 11,.fail 24,.fail 2],.children [.fail 24,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 12,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 12,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 24,.fail 24,.fail 2],.children [.fail 11,.fail 24,.fail 2],.children [.fail 24,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 24,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 24,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 28,.children [.fail 24,.fail 2],.fail 2],.children [.fail 28,.fail 28,.fail 2],.children [.children [.fail 24,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 12,.children [.fail 12,.fail 12,.fail 12,.fail 2]],.children [.children [.fail 32,.fail 20,.children [.fail 12,.fail 2],.fail 2]]],.fail 2],.fail 4,.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.fail 8],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 2],.fail 2]],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.fail 32,.fail 11,.children [.fail 12,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.fail 11,.fail 12,.fail 2],.children [.fail 12,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 12,.fail 2],.children [.fail 12,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 24,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 12,.fail 2],.fail 2],.children [.children [.fail 12,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 12,.fail 2],.fail 2],.children [.fail 28,.children [.fail 12,.fail 2],.fail 2],.children [.children [.fail 12,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 24,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 24,.fail 2],.fail 2],.children [.children [.fail 24,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 40,.fail 2],.fail 2],.children [.fail 28,.children [.fail 28,.fail 2],.fail 2],.children [.children [.children [.fail 12,.fail 14],.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 24,.fail 2],.fail 2],.children [.children [.fail 24,.fail 2],.fail 2],.fail 2]]]],.fail 15,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 40,.fail 2],.fail 2],.children [.fail 28,.children [.fail 28,.fail 2],.fail 2],.children [.children [.children [.fail 24,.fail 14],.fail 2],.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x14_checked : batchOK 0 (empty5x14.flatMap (prefixJobs 0 5)) empty5x14h = true := by decide +kernel

private theorem empty5x14_clean : PrefixesClean 0 5 empty5x14 := @clean_of_batch 0 5 empty5x14 empty5x14h empty5x14_checked

private def empty5x15 : List (List Nat) := [[0,0,8,12]]

private def empty5x15h : List Hint := [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 8],.fail 8],.fail 2],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x15_checked : batchOK 0 (empty5x15.flatMap (prefixJobs 0 5)) empty5x15h = true := by decide +kernel

private theorem empty5x15_clean : PrefixesClean 0 5 empty5x15 := @clean_of_batch 0 5 empty5x15 empty5x15h empty5x15_checked

private def empty5x16 : List (List Nat) := [[0,0,8,16]]

private def empty5x16h : List Hint := [.children [.children [.children [.fail 13,.fail 8],.fail 8],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 3],.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 3],.children [.children [.children [.children [.fail 12,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 24,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.fail 12,.fail 32,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.fail 12,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.fail 32,.fail 32,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 14,.fail 3,.fail 2],.children [.children [.fail 12,.fail 32,.fail 3,.fail 2],.children [.fail 2,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 7],.fail 2],.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 14,.fail 3,.fail 2],.fail 14,.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x16_checked : batchOK 0 (empty5x16.flatMap (prefixJobs 0 5)) empty5x16h = true := by decide +kernel

private theorem empty5x16_clean : PrefixesClean 0 5 empty5x16 := @clean_of_batch 0 5 empty5x16 empty5x16h empty5x16_checked

private def empty5x17 : List (List Nat) := [[0,0,8,20]]

private def empty5x17h : List Hint := [.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x17_checked : batchOK 0 (empty5x17.flatMap (prefixJobs 0 5)) empty5x17h = true := by decide +kernel

private theorem empty5x17_clean : PrefixesClean 0 5 empty5x17 := @clean_of_batch 0 5 empty5x17 empty5x17h empty5x17_checked

private def empty5x18 : List (List Nat) := [[0,0,8,24]]

private def empty5x18h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 7],.fail 7],.fail 7],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 4],.fail 4],.fail 2],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x18_checked : batchOK 0 (empty5x18.flatMap (prefixJobs 0 5)) empty5x18h = true := by decide +kernel

private theorem empty5x18_clean : PrefixesClean 0 5 empty5x18 := @clean_of_batch 0 5 empty5x18 empty5x18h empty5x18_checked

private def empty5x19 : List (List Nat) := [[0,0,8,28]]

private def empty5x19h : List Hint := [.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x19_checked : batchOK 0 (empty5x19.flatMap (prefixJobs 0 5)) empty5x19h = true := by decide +kernel

private theorem empty5x19_clean : PrefixesClean 0 5 empty5x19 := @clean_of_batch 0 5 empty5x19 empty5x19h empty5x19_checked

private def empty5x20 : List (List Nat) := [[0,0,12,12]]

private def empty5x20h : List Hint := [.children [.children [.children [.children [.fail 28,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.fail 28,.fail 2],.fail 6],.fail 6],.fail 6],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 2],.fail 8],.fail 8],.fail 8],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 28,.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x20_checked : batchOK 0 (empty5x20.flatMap (prefixJobs 0 5)) empty5x20h = true := by decide +kernel

private theorem empty5x20_clean : PrefixesClean 0 5 empty5x20 := @clean_of_batch 0 5 empty5x20 empty5x20h empty5x20_checked

private def empty5x21 : List (List Nat) := [[0,0,12,16],[0,0,12,20]]

private def empty5x21h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x21_checked : batchOK 0 (empty5x21.flatMap (prefixJobs 0 5)) empty5x21h = true := by decide +kernel

private theorem empty5x21_clean : PrefixesClean 0 5 empty5x21 := @clean_of_batch 0 5 empty5x21 empty5x21h empty5x21_checked

private def empty5x22 : List (List Nat) := [[0,0,12,24],[0,0,12,28]]

private def empty5x22h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x22_checked : batchOK 0 (empty5x22.flatMap (prefixJobs 0 5)) empty5x22h = true := by decide +kernel

private theorem empty5x22_clean : PrefixesClean 0 5 empty5x22 := @clean_of_batch 0 5 empty5x22 empty5x22h empty5x22_checked

private def empty5x23 : List (List Nat) := [[0,0,16,16]]

private def empty5x23h : List Hint := [.fail 4,.children [.children [.children [.fail 13,.children [.fail 13,.fail 13,.fail 13,.fail 2]],.children [.children [.fail 24,.fail 20,.children [.fail 13,.fail 2],.fail 2]]],.fail 2],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.fail 8],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.fail 8],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 2],.fail 2]],.fail 8],.fail 2],.fail 4,.children [.children [.children [.children [.fail 12,.fail 20,.children [.fail 13,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 13,.fail 2],.children [.fail 11,.fail 13,.fail 2],.children [.fail 13,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 24,.fail 11,.children [.fail 13,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.children [.fail 11,.fail 13,.fail 2],.children [.fail 13,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 13,.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 13,.fail 2],.children [.fail 13,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 12,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 32,.fail 11,.fail 32,.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 2],.children [.fail 11,.fail 32,.fail 2],.children [.fail 32,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 13,.fail 2],.fail 2],.children [.fail 36,.fail 36,.fail 2],.children [.children [.fail 13,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.fail 11,.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 32,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 13,.fail 2],.fail 2],.children [.children [.fail 13,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 13,.fail 2],.fail 2],.children [.fail 36,.children [.fail 13,.fail 2],.fail 2],.children [.children [.fail 13,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 32,.fail 32,.fail 2],.children [.fail 11,.fail 32,.fail 2],.children [.fail 32,.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 2],.fail 2],.children [.fail 36,.fail 36,.fail 2],.children [.children [.fail 32,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.fail 40,.fail 11,.children [.fail 32,.fail 2],.fail 2],.fail 4],.fail 4],.fail 4],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 32,.fail 2],.fail 2],.children [.children [.fail 32,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 40,.fail 2],.fail 2],.children [.fail 36,.children [.fail 36,.fail 2],.fail 2],.children [.children [.children [.fail 13,.fail 14],.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 12,.fail 36,.children [.fail 32,.fail 2],.fail 2],.children [.fail 36,.fail 36,.fail 2],.children [.children [.fail 32,.fail 2],.fail 2],.fail 2]]]],.fail 4,.children [.children [.children [.children [.children [.fail 40,.fail 40,.fail 40,.fail 2],.children [.fail 11,.children [.fail 32,.fail 2],.fail 2],.children [.children [.fail 32,.fail 2],.fail 2],.fail 2]]]],.fail 15,.children [.children [.children [.children [.children [.fail 40,.fail 44,.children [.fail 40,.fail 2],.fail 2],.children [.fail 36,.children [.fail 36,.fail 2],.fail 2],.children [.children [.children [.fail 32,.fail 14],.fail 2],.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x23_checked : batchOK 0 (empty5x23.flatMap (prefixJobs 0 5)) empty5x23h = true := by decide +kernel

private theorem empty5x23_clean : PrefixesClean 0 5 empty5x23 := @clean_of_batch 0 5 empty5x23 empty5x23h empty5x23_checked

private def empty5x24 : List (List Nat) := [[0,0,16,20]]

private def empty5x24h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 8],.fail 8],.fail 2],.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x24_checked : batchOK 0 (empty5x24.flatMap (prefixJobs 0 5)) empty5x24h = true := by decide +kernel

private theorem empty5x24_clean : PrefixesClean 0 5 empty5x24 := @clean_of_batch 0 5 empty5x24 empty5x24h empty5x24_checked

private def empty5x25 : List (List Nat) := [[0,0,16,24]]

private def empty5x25h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 8],.fail 8],.fail 2],.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]],.fail 8],.fail 2],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 3,.fail 2],.fail 3,.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x25_checked : batchOK 0 (empty5x25.flatMap (prefixJobs 0 5)) empty5x25h = true := by decide +kernel

private theorem empty5x25_clean : PrefixesClean 0 5 empty5x25 := @clean_of_batch 0 5 empty5x25 empty5x25h empty5x25_checked

private def empty5x26 : List (List Nat) := [[0,0,16,28]]

private def empty5x26h : List Hint := [.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3,.fail 3]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x26_checked : batchOK 0 (empty5x26.flatMap (prefixJobs 0 5)) empty5x26h = true := by decide +kernel

private theorem empty5x26_clean : PrefixesClean 0 5 empty5x26 := @clean_of_batch 0 5 empty5x26 empty5x26h empty5x26_checked

private def empty5x27 : List (List Nat) := [[0,0,20,20]]

private def empty5x27h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 2],.fail 8],.fail 8],.fail 8],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 36,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 11,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 11,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 36,.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x27_checked : batchOK 0 (empty5x27.flatMap (prefixJobs 0 5)) empty5x27h = true := by decide +kernel

private theorem empty5x27_clean : PrefixesClean 0 5 empty5x27 := @clean_of_batch 0 5 empty5x27 empty5x27h empty5x27_checked

private def empty5x28 : List (List Nat) := [[0,0,20,24],[0,0,20,28]]

private def empty5x28h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x28_checked : batchOK 0 (empty5x28.flatMap (prefixJobs 0 5)) empty5x28h = true := by decide +kernel

private theorem empty5x28_clean : PrefixesClean 0 5 empty5x28 := @clean_of_batch 0 5 empty5x28 empty5x28h empty5x28_checked

private def empty5x29 : List (List Nat) := [[0,0,24,24]]

private def empty5x29h : List Hint := [.children [.children [.children [.children [.fail 13,.fail 2],.fail 8],.fail 8],.fail 8],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 13,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 12,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.fail 40,.fail 2],.fail 4],.fail 4],.fail 4],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 12,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]],.children [.children [.children [.children [.children [.fail 40,.fail 2],.fail 2]]]]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x29_checked : batchOK 0 (empty5x29.flatMap (prefixJobs 0 5)) empty5x29h = true := by decide +kernel

private theorem empty5x29_clean : PrefixesClean 0 5 empty5x29 := @clean_of_batch 0 5 empty5x29 empty5x29h empty5x29_checked

private def empty5x30 : List (List Nat) := [[0,0,24,28],[0,0,28,28],[0,4,4,4]]

private def empty5x30h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 4,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x30_checked : batchOK 0 (empty5x30.flatMap (prefixJobs 0 5)) empty5x30h = true := by decide +kernel

private theorem empty5x30_clean : PrefixesClean 0 5 empty5x30 := @clean_of_batch 0 5 empty5x30 empty5x30h empty5x30_checked

private def empty5x31 : List (List Nat) := [[0,4,4,8],[0,4,4,12],[0,4,4,16]]

private def empty5x31h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x31_checked : batchOK 0 (empty5x31.flatMap (prefixJobs 0 5)) empty5x31h = true := by decide +kernel

private theorem empty5x31_clean : PrefixesClean 0 5 empty5x31 := @clean_of_batch 0 5 empty5x31 empty5x31h empty5x31_checked

private def empty5x32 : List (List Nat) := [[0,4,4,20],[0,4,4,24],[0,4,4,28]]

private def empty5x32h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 3,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 3,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x32_checked : batchOK 0 (empty5x32.flatMap (prefixJobs 0 5)) empty5x32h = true := by decide +kernel

private theorem empty5x32_clean : PrefixesClean 0 5 empty5x32 := @clean_of_batch 0 5 empty5x32 empty5x32h empty5x32_checked

private def empty5x33 : List (List Nat) := [[0,4,8,8],[0,4,8,12],[0,4,8,16],[0,4,8,20],[0,4,8,24],[0,4,8,28],[0,4,12,12],[0,4,12,16],[0,4,12,20],[0,4,12,24],[0,4,12,28],[0,4,16,16]]

private def empty5x33h : List Hint := [.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 12,.fail 12,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 13,.fail 13,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x33_checked : batchOK 0 (empty5x33.flatMap (prefixJobs 0 5)) empty5x33h = true := by decide +kernel

private theorem empty5x33_clean : PrefixesClean 0 5 empty5x33 := @clean_of_batch 0 5 empty5x33 empty5x33h empty5x33_checked

private def empty5x34 : List (List Nat) := [[0,4,16,20],[0,4,16,24],[0,4,16,28],[0,4,20,20],[0,4,20,24],[0,4,20,28],[0,4,24,24],[0,4,24,28],[0,4,28,28],[0,8,8,8]]

private def empty5x34h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 4,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x34_checked : batchOK 0 (empty5x34.flatMap (prefixJobs 0 5)) empty5x34h = true := by decide +kernel

private theorem empty5x34_clean : PrefixesClean 0 5 empty5x34 := @clean_of_batch 0 5 empty5x34 empty5x34h empty5x34_checked

private def empty5x35 : List (List Nat) := [[0,8,8,12],[0,8,8,16],[0,8,8,20]]

private def empty5x35h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 3,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 3,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x35_checked : batchOK 0 (empty5x35.flatMap (prefixJobs 0 5)) empty5x35h = true := by decide +kernel

private theorem empty5x35_clean : PrefixesClean 0 5 empty5x35 := @clean_of_batch 0 5 empty5x35 empty5x35h empty5x35_checked

private def empty5x36 : List (List Nat) := [[0,8,8,24],[0,8,8,28],[0,8,12,12],[0,8,12,16],[0,8,12,20],[0,8,12,24],[0,8,12,28],[0,8,16,16],[0,8,16,20]]

private def empty5x36h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 13,.fail 13,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x36_checked : batchOK 0 (empty5x36.flatMap (prefixJobs 0 5)) empty5x36h = true := by decide +kernel

private theorem empty5x36_clean : PrefixesClean 0 5 empty5x36 := @clean_of_batch 0 5 empty5x36 empty5x36h empty5x36_checked

private def empty5x37 : List (List Nat) := [[0,8,16,24],[0,8,16,28],[0,8,20,20],[0,8,20,24],[0,8,20,28],[0,8,24,24],[0,8,24,28],[0,8,28,28],[0,12,12,12],[0,12,12,16],[0,12,12,20],[0,12,12,24]]

private def empty5x37h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x37_checked : batchOK 0 (empty5x37.flatMap (prefixJobs 0 5)) empty5x37h = true := by decide +kernel

private theorem empty5x37_clean : PrefixesClean 0 5 empty5x37 := @clean_of_batch 0 5 empty5x37 empty5x37h empty5x37_checked

private def empty5x38 : List (List Nat) := [[0,12,12,28],[0,12,16,16],[0,12,16,20],[0,12,16,24],[0,12,16,28],[0,12,20,20],[0,12,20,24],[0,12,20,28],[0,12,24,24],[0,12,24,28],[0,12,28,28],[0,16,16,16]]

private def empty5x38h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 4,.fail 13,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x38_checked : batchOK 0 (empty5x38.flatMap (prefixJobs 0 5)) empty5x38h = true := by decide +kernel

private theorem empty5x38_clean : PrefixesClean 0 5 empty5x38 := @clean_of_batch 0 5 empty5x38 empty5x38h empty5x38_checked

private def empty5x39 : List (List Nat) := [[0,16,16,20],[0,16,16,24],[0,16,16,28],[0,16,20,20],[0,16,20,24],[0,16,20,28]]

private def empty5x39h : List Hint := [.fail 13,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 13,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x39_checked : batchOK 0 (empty5x39.flatMap (prefixJobs 0 5)) empty5x39h = true := by decide +kernel

private theorem empty5x39_clean : PrefixesClean 0 5 empty5x39 := @clean_of_batch 0 5 empty5x39 empty5x39h empty5x39_checked

private def empty5x40 : List (List Nat) := [[0,16,24,24],[0,16,24,28],[0,16,28,28],[0,20,20,20],[0,20,20,24],[0,20,20,28],[0,20,24,24],[0,20,24,28],[0,20,28,28],[0,24,24,24],[0,24,24,28],[0,24,28,28]]

private def empty5x40h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x40_checked : batchOK 0 (empty5x40.flatMap (prefixJobs 0 5)) empty5x40h = true := by decide +kernel

private theorem empty5x40_clean : PrefixesClean 0 5 empty5x40 := @clean_of_batch 0 5 empty5x40 empty5x40h empty5x40_checked

private def empty5x41 : List (List Nat) := [[0,28,28,28],[4,4,4,4],[4,4,4,8],[4,4,4,12],[4,4,4,16]]

private def empty5x41h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 11,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 11,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x41_checked : batchOK 0 (empty5x41.flatMap (prefixJobs 0 5)) empty5x41h = true := by decide +kernel

private theorem empty5x41_clean : PrefixesClean 0 5 empty5x41 := @clean_of_batch 0 5 empty5x41 empty5x41h empty5x41_checked

private def empty5x42 : List (List Nat) := [[4,4,4,20],[4,4,4,24],[4,4,4,28],[4,4,8,8],[4,4,8,12],[4,4,8,16],[4,4,8,20],[4,4,8,24],[4,4,8,28]]

private def empty5x42h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 2,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x42_checked : batchOK 0 (empty5x42.flatMap (prefixJobs 0 5)) empty5x42h = true := by decide +kernel

private theorem empty5x42_clean : PrefixesClean 0 5 empty5x42 := @clean_of_batch 0 5 empty5x42 empty5x42h empty5x42_checked

private def empty5x43 : List (List Nat) := [[4,4,12,12],[4,4,12,16],[4,4,12,20],[4,4,12,24],[4,4,12,28],[4,4,16,16],[4,4,16,20],[4,4,16,24],[4,4,16,28],[4,4,20,20],[4,4,20,24],[4,4,20,28]]

private def empty5x43h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 2,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x43_checked : batchOK 0 (empty5x43.flatMap (prefixJobs 0 5)) empty5x43h = true := by decide +kernel

private theorem empty5x43_clean : PrefixesClean 0 5 empty5x43 := @clean_of_batch 0 5 empty5x43 empty5x43h empty5x43_checked

private def empty5x44 : List (List Nat) := [[4,4,24,24],[4,4,24,28],[4,4,28,28],[4,8,8,8],[4,8,8,12],[4,8,8,16],[4,8,8,20],[4,8,8,24],[4,8,8,28],[4,8,12,12],[4,8,12,16],[4,8,12,20]]

private def empty5x44h : List Hint := [.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x44_checked : batchOK 0 (empty5x44.flatMap (prefixJobs 0 5)) empty5x44h = true := by decide +kernel

private theorem empty5x44_clean : PrefixesClean 0 5 empty5x44 := @clean_of_batch 0 5 empty5x44 empty5x44h empty5x44_checked

private def empty5x45 : List (List Nat) := [[4,8,12,24],[4,8,12,28],[4,8,16,16],[4,8,16,20],[4,8,16,24],[4,8,16,28],[4,8,20,20],[4,8,20,24],[4,8,20,28],[4,8,24,24],[4,8,24,28],[4,8,28,28]]

private def empty5x45h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x45_checked : batchOK 0 (empty5x45.flatMap (prefixJobs 0 5)) empty5x45h = true := by decide +kernel

private theorem empty5x45_clean : PrefixesClean 0 5 empty5x45 := @clean_of_batch 0 5 empty5x45 empty5x45h empty5x45_checked

private def empty5x46 : List (List Nat) := [[4,12,12,12],[4,12,12,16],[4,12,12,20],[4,12,12,24],[4,12,12,28],[4,12,16,16],[4,12,16,20],[4,12,16,24],[4,12,16,28],[4,12,20,20],[4,12,20,24],[4,12,20,28]]

private def empty5x46h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x46_checked : batchOK 0 (empty5x46.flatMap (prefixJobs 0 5)) empty5x46h = true := by decide +kernel

private theorem empty5x46_clean : PrefixesClean 0 5 empty5x46 := @clean_of_batch 0 5 empty5x46 empty5x46h empty5x46_checked

private def empty5x47 : List (List Nat) := [[4,12,24,24],[4,12,24,28],[4,12,28,28],[4,16,16,16],[4,16,16,20],[4,16,16,24],[4,16,16,28],[4,16,20,20],[4,16,20,24],[4,16,20,28],[4,16,24,24],[4,16,24,28]]

private def empty5x47h : List Hint := [.fail 13,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x47_checked : batchOK 0 (empty5x47.flatMap (prefixJobs 0 5)) empty5x47h = true := by decide +kernel

private theorem empty5x47_clean : PrefixesClean 0 5 empty5x47 := @clean_of_batch 0 5 empty5x47 empty5x47h empty5x47_checked

private def empty5x48 : List (List Nat) := [[4,16,28,28],[4,20,20,20],[4,20,20,24],[4,20,20,28],[4,20,24,24],[4,20,24,28],[4,20,28,28],[4,24,24,24],[4,24,24,28],[4,24,28,28],[4,28,28,28],[8,8,8,8]]

private def empty5x48h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x48_checked : batchOK 0 (empty5x48.flatMap (prefixJobs 0 5)) empty5x48h = true := by decide +kernel

private theorem empty5x48_clean : PrefixesClean 0 5 empty5x48 := @clean_of_batch 0 5 empty5x48 empty5x48h empty5x48_checked

private def empty5x49 : List (List Nat) := [[8,8,8,12],[8,8,8,16],[8,8,8,20],[8,8,8,24],[8,8,8,28]]

private def empty5x49h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 12,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x49_checked : batchOK 0 (empty5x49.flatMap (prefixJobs 0 5)) empty5x49h = true := by decide +kernel

private theorem empty5x49_clean : PrefixesClean 0 5 empty5x49 := @clean_of_batch 0 5 empty5x49 empty5x49h empty5x49_checked

private def empty5x50 : List (List Nat) := [[8,8,12,12],[8,8,12,16],[8,8,12,20],[8,8,12,24],[8,8,12,28],[8,8,16,16],[8,8,16,20],[8,8,16,24],[8,8,16,28],[8,8,20,20],[8,8,20,24],[8,8,20,28]]

private def empty5x50h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 2,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x50_checked : batchOK 0 (empty5x50.flatMap (prefixJobs 0 5)) empty5x50h = true := by decide +kernel

private theorem empty5x50_clean : PrefixesClean 0 5 empty5x50 := @clean_of_batch 0 5 empty5x50 empty5x50h empty5x50_checked

private def empty5x51 : List (List Nat) := [[8,8,24,24],[8,8,24,28],[8,8,28,28],[8,12,12,12],[8,12,12,16],[8,12,12,20],[8,12,12,24],[8,12,12,28],[8,12,16,16],[8,12,16,20],[8,12,16,24],[8,12,16,28]]

private def empty5x51h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x51_checked : batchOK 0 (empty5x51.flatMap (prefixJobs 0 5)) empty5x51h = true := by decide +kernel

private theorem empty5x51_clean : PrefixesClean 0 5 empty5x51 := @clean_of_batch 0 5 empty5x51 empty5x51h empty5x51_checked

private def empty5x52 : List (List Nat) := [[8,12,20,20],[8,12,20,24],[8,12,20,28],[8,12,24,24],[8,12,24,28],[8,12,28,28],[8,16,16,16],[8,16,16,20],[8,16,16,24],[8,16,16,28],[8,16,20,20],[8,16,20,24]]

private def empty5x52h : List Hint := [.fail 13,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 1,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x52_checked : batchOK 0 (empty5x52.flatMap (prefixJobs 0 5)) empty5x52h = true := by decide +kernel

private theorem empty5x52_clean : PrefixesClean 0 5 empty5x52 := @clean_of_batch 0 5 empty5x52 empty5x52h empty5x52_checked

private def empty5x53 : List (List Nat) := [[8,16,20,28],[8,16,24,24],[8,16,24,28],[8,16,28,28],[8,20,20,20],[8,20,20,24],[8,20,20,28],[8,20,24,24],[8,20,24,28],[8,20,28,28],[8,24,24,24],[8,24,24,28]]

private def empty5x53h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x53_checked : batchOK 0 (empty5x53.flatMap (prefixJobs 0 5)) empty5x53h = true := by decide +kernel

private theorem empty5x53_clean : PrefixesClean 0 5 empty5x53 := @clean_of_batch 0 5 empty5x53 empty5x53h empty5x53_checked

private def empty5x54 : List (List Nat) := [[8,24,28,28],[8,28,28,28],[12,12,12,12],[12,12,12,16],[12,12,12,20],[12,12,12,24],[12,12,12,28],[12,12,16,16],[12,12,16,20],[12,12,16,24],[12,12,16,28],[12,12,20,20]]

private def empty5x54h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x54_checked : batchOK 0 (empty5x54.flatMap (prefixJobs 0 5)) empty5x54h = true := by decide +kernel

private theorem empty5x54_clean : PrefixesClean 0 5 empty5x54 := @clean_of_batch 0 5 empty5x54 empty5x54h empty5x54_checked

private def empty5x55 : List (List Nat) := [[12,12,20,24],[12,12,20,28],[12,12,24,24],[12,12,24,28],[12,12,28,28],[12,16,16,16],[12,16,16,20],[12,16,16,24],[12,16,16,28],[12,16,20,20],[12,16,20,24],[12,16,20,28]]

private def empty5x55h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x55_checked : batchOK 0 (empty5x55.flatMap (prefixJobs 0 5)) empty5x55h = true := by decide +kernel

private theorem empty5x55_clean : PrefixesClean 0 5 empty5x55 := @clean_of_batch 0 5 empty5x55 empty5x55h empty5x55_checked

private def empty5x56 : List (List Nat) := [[12,16,24,24],[12,16,24,28],[12,16,28,28],[12,20,20,20],[12,20,20,24],[12,20,20,28],[12,20,24,24],[12,20,24,28],[12,20,28,28],[12,24,24,24],[12,24,24,28],[12,24,28,28]]

private def empty5x56h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x56_checked : batchOK 0 (empty5x56.flatMap (prefixJobs 0 5)) empty5x56h = true := by decide +kernel

private theorem empty5x56_clean : PrefixesClean 0 5 empty5x56 := @clean_of_batch 0 5 empty5x56 empty5x56h empty5x56_checked

private def empty5x57 : List (List Nat) := [[12,28,28,28],[16,16,16,16],[16,16,16,20],[16,16,16,24],[16,16,16,28],[16,16,20,20],[16,16,20,24],[16,16,20,28],[16,16,24,24],[16,16,24,28],[16,16,28,28]]

private def empty5x57h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x57_checked : batchOK 0 (empty5x57.flatMap (prefixJobs 0 5)) empty5x57h = true := by decide +kernel

private theorem empty5x57_clean : PrefixesClean 0 5 empty5x57 := @clean_of_batch 0 5 empty5x57 empty5x57h empty5x57_checked

private def empty5x58 : List (List Nat) := [[16,20,20,20],[16,20,20,24],[16,20,20,28],[16,20,24,24],[16,20,24,28],[16,20,28,28],[16,24,24,24],[16,24,24,28],[16,24,28,28],[16,28,28,28],[20,20,20,20],[20,20,20,24]]

private def empty5x58h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x58_checked : batchOK 0 (empty5x58.flatMap (prefixJobs 0 5)) empty5x58h = true := by decide +kernel

private theorem empty5x58_clean : PrefixesClean 0 5 empty5x58 := @clean_of_batch 0 5 empty5x58 empty5x58h empty5x58_checked

private def empty5x59 : List (List Nat) := [[20,20,20,28],[20,20,24,24],[20,20,24,28],[20,20,28,28],[20,24,24,24],[20,24,24,28],[20,24,28,28],[20,28,28,28],[24,24,24,24],[24,24,24,28],[24,24,28,28],[24,28,28,28]]

private def empty5x59h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x59_checked : batchOK 0 (empty5x59.flatMap (prefixJobs 0 5)) empty5x59h = true := by decide +kernel

private theorem empty5x59_clean : PrefixesClean 0 5 empty5x59 := @clean_of_batch 0 5 empty5x59 empty5x59h empty5x59_checked

private def empty5x60 : List (List Nat) := [[28,28,28,28]]

private def empty5x60h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5x60_checked : batchOK 0 (empty5x60.flatMap (prefixJobs 0 5)) empty5x60h = true := by decide +kernel

private theorem empty5x60_clean : PrefixesClean 0 5 empty5x60 := @clean_of_batch 0 5 empty5x60 empty5x60h empty5x60_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem empty5_cover : firstLists 0 5 = empty5x0 ++ empty5x1 ++ empty5x2 ++ empty5x3 ++ empty5x4 ++ empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem empty5_clean : PrefixesClean 0 5 (firstLists 0 5) := by
  rw [empty5_cover]
  exact @clean_append 0 5 empty5x0 (empty5x1 ++ empty5x2 ++ empty5x3 ++ empty5x4 ++ empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x0_clean (@clean_append 0 5 empty5x1 (empty5x2 ++ empty5x3 ++ empty5x4 ++ empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x1_clean (@clean_append 0 5 empty5x2 (empty5x3 ++ empty5x4 ++ empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x2_clean (@clean_append 0 5 empty5x3 (empty5x4 ++ empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x3_clean (@clean_append 0 5 empty5x4 (empty5x5 ++ empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x4_clean (@clean_append 0 5 empty5x5 (empty5x6 ++ empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x5_clean (@clean_append 0 5 empty5x6 (empty5x7 ++ empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x6_clean (@clean_append 0 5 empty5x7 (empty5x8 ++ empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x7_clean (@clean_append 0 5 empty5x8 (empty5x9 ++ empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x8_clean (@clean_append 0 5 empty5x9 (empty5x10 ++ empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x9_clean (@clean_append 0 5 empty5x10 (empty5x11 ++ empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x10_clean (@clean_append 0 5 empty5x11 (empty5x12 ++ empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x11_clean (@clean_append 0 5 empty5x12 (empty5x13 ++ empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x12_clean (@clean_append 0 5 empty5x13 (empty5x14 ++ empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x13_clean (@clean_append 0 5 empty5x14 (empty5x15 ++ empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x14_clean (@clean_append 0 5 empty5x15 (empty5x16 ++ empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x15_clean (@clean_append 0 5 empty5x16 (empty5x17 ++ empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x16_clean (@clean_append 0 5 empty5x17 (empty5x18 ++ empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x17_clean (@clean_append 0 5 empty5x18 (empty5x19 ++ empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x18_clean (@clean_append 0 5 empty5x19 (empty5x20 ++ empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x19_clean (@clean_append 0 5 empty5x20 (empty5x21 ++ empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x20_clean (@clean_append 0 5 empty5x21 (empty5x22 ++ empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x21_clean (@clean_append 0 5 empty5x22 (empty5x23 ++ empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x22_clean (@clean_append 0 5 empty5x23 (empty5x24 ++ empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x23_clean (@clean_append 0 5 empty5x24 (empty5x25 ++ empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x24_clean (@clean_append 0 5 empty5x25 (empty5x26 ++ empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x25_clean (@clean_append 0 5 empty5x26 (empty5x27 ++ empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x26_clean (@clean_append 0 5 empty5x27 (empty5x28 ++ empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x27_clean (@clean_append 0 5 empty5x28 (empty5x29 ++ empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x28_clean (@clean_append 0 5 empty5x29 (empty5x30 ++ empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x29_clean (@clean_append 0 5 empty5x30 (empty5x31 ++ empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x30_clean (@clean_append 0 5 empty5x31 (empty5x32 ++ empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x31_clean (@clean_append 0 5 empty5x32 (empty5x33 ++ empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x32_clean (@clean_append 0 5 empty5x33 (empty5x34 ++ empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x33_clean (@clean_append 0 5 empty5x34 (empty5x35 ++ empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x34_clean (@clean_append 0 5 empty5x35 (empty5x36 ++ empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x35_clean (@clean_append 0 5 empty5x36 (empty5x37 ++ empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x36_clean (@clean_append 0 5 empty5x37 (empty5x38 ++ empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x37_clean (@clean_append 0 5 empty5x38 (empty5x39 ++ empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x38_clean (@clean_append 0 5 empty5x39 (empty5x40 ++ empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x39_clean (@clean_append 0 5 empty5x40 (empty5x41 ++ empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x40_clean (@clean_append 0 5 empty5x41 (empty5x42 ++ empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x41_clean (@clean_append 0 5 empty5x42 (empty5x43 ++ empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x42_clean (@clean_append 0 5 empty5x43 (empty5x44 ++ empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x43_clean (@clean_append 0 5 empty5x44 (empty5x45 ++ empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x44_clean (@clean_append 0 5 empty5x45 (empty5x46 ++ empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x45_clean (@clean_append 0 5 empty5x46 (empty5x47 ++ empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x46_clean (@clean_append 0 5 empty5x47 (empty5x48 ++ empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x47_clean (@clean_append 0 5 empty5x48 (empty5x49 ++ empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x48_clean (@clean_append 0 5 empty5x49 (empty5x50 ++ empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x49_clean (@clean_append 0 5 empty5x50 (empty5x51 ++ empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x50_clean (@clean_append 0 5 empty5x51 (empty5x52 ++ empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x51_clean (@clean_append 0 5 empty5x52 (empty5x53 ++ empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x52_clean (@clean_append 0 5 empty5x53 (empty5x54 ++ empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x53_clean (@clean_append 0 5 empty5x54 (empty5x55 ++ empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x54_clean (@clean_append 0 5 empty5x55 (empty5x56 ++ empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x55_clean (@clean_append 0 5 empty5x56 (empty5x57 ++ empty5x58 ++ empty5x59 ++ empty5x60) empty5x56_clean (@clean_append 0 5 empty5x57 (empty5x58 ++ empty5x59 ++ empty5x60) empty5x57_clean (@clean_append 0 5 empty5x58 (empty5x59 ++ empty5x60) empty5x58_clean (@clean_append 0 5 empty5x59 (empty5x60) empty5x59_clean (empty5x60_clean))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def one3x0 : List (List Nat) := [[0,0],[0,4],[0,8],[0,16],[0,20],[0,24],[4,4],[4,8],[4,16],[4,20],[4,24],[8,8]]

private def one3x0h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one3x0_checked : batchOK 1 (one3x0.flatMap (prefixJobs 1 3)) one3x0h = true := by decide +kernel

private theorem one3x0_clean : PrefixesClean 1 3 one3x0 := @clean_of_batch 1 3 one3x0 one3x0h one3x0_checked

private def one3x1 : List (List Nat) := [[8,16],[8,20],[8,24],[16,16],[16,20],[16,24],[20,20],[20,24],[24,24]]

private def one3x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one3x1_checked : batchOK 1 (one3x1.flatMap (prefixJobs 1 3)) one3x1h = true := by decide +kernel

private theorem one3x1_clean : PrefixesClean 1 3 one3x1 := @clean_of_batch 1 3 one3x1 one3x1h one3x1_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one3_cover : firstLists 1 3 = one3x0 ++ one3x1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem one3_clean : PrefixesClean 1 3 (firstLists 1 3) := by
  rw [one3_cover]
  exact @clean_append 1 3 one3x0 (one3x1) one3x0_clean (one3x1_clean)

private def one4x0 : List (List Nat) := [[0,0,0],[0,0,4],[0,0,8],[0,0,16],[0,0,20],[0,0,24],[0,4,4],[0,4,8],[0,4,16],[0,4,20],[0,4,24],[0,8,8]]

private def one4x0h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4x0_checked : batchOK 1 (one4x0.flatMap (prefixJobs 1 4)) one4x0h = true := by decide +kernel

private theorem one4x0_clean : PrefixesClean 1 4 one4x0 := @clean_of_batch 1 4 one4x0 one4x0h one4x0_checked

private def one4x1 : List (List Nat) := [[0,8,16],[0,8,20],[0,8,24],[0,16,16],[0,16,20],[0,16,24],[0,20,20],[0,20,24],[0,24,24],[4,4,4],[4,4,8],[4,4,16]]

private def one4x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4x1_checked : batchOK 1 (one4x1.flatMap (prefixJobs 1 4)) one4x1h = true := by decide +kernel

private theorem one4x1_clean : PrefixesClean 1 4 one4x1 := @clean_of_batch 1 4 one4x1 one4x1h one4x1_checked

private def one4x2 : List (List Nat) := [[4,4,20],[4,4,24],[4,8,8],[4,8,16],[4,8,20],[4,8,24],[4,16,16],[4,16,20],[4,16,24],[4,20,20],[4,20,24],[4,24,24]]

private def one4x2h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4x2_checked : batchOK 1 (one4x2.flatMap (prefixJobs 1 4)) one4x2h = true := by decide +kernel

private theorem one4x2_clean : PrefixesClean 1 4 one4x2 := @clean_of_batch 1 4 one4x2 one4x2h one4x2_checked

private def one4x3 : List (List Nat) := [[8,8,8],[8,8,16],[8,8,20],[8,8,24],[8,16,16],[8,16,20],[8,16,24],[8,20,20],[8,20,24],[8,24,24],[16,16,16],[16,16,20]]

private def one4x3h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4x3_checked : batchOK 1 (one4x3.flatMap (prefixJobs 1 4)) one4x3h = true := by decide +kernel

private theorem one4x3_clean : PrefixesClean 1 4 one4x3 := @clean_of_batch 1 4 one4x3 one4x3h one4x3_checked

private def one4x4 : List (List Nat) := [[16,16,24],[16,20,20],[16,20,24],[16,24,24],[20,20,20],[20,20,24],[20,24,24],[24,24,24]]

private def one4x4h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4x4_checked : batchOK 1 (one4x4.flatMap (prefixJobs 1 4)) one4x4h = true := by decide +kernel

private theorem one4x4_clean : PrefixesClean 1 4 one4x4 := @clean_of_batch 1 4 one4x4 one4x4h one4x4_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one4_cover : firstLists 1 4 = one4x0 ++ one4x1 ++ one4x2 ++ one4x3 ++ one4x4 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem one4_clean : PrefixesClean 1 4 (firstLists 1 4) := by
  rw [one4_cover]
  exact @clean_append 1 4 one4x0 (one4x1 ++ one4x2 ++ one4x3 ++ one4x4) one4x0_clean (@clean_append 1 4 one4x1 (one4x2 ++ one4x3 ++ one4x4) one4x1_clean (@clean_append 1 4 one4x2 (one4x3 ++ one4x4) one4x2_clean (@clean_append 1 4 one4x3 (one4x4) one4x3_clean (one4x4_clean))))

private def one5x0 : List (List Nat) := [[0,0,0,0],[0,0,0,4],[0,0,0,8],[0,0,0,16],[0,0,0,20],[0,0,0,24],[0,0,4,4],[0,0,4,8],[0,0,4,16],[0,0,4,20],[0,0,4,24],[0,0,8,8]]

private def one5x0h : List Hint := [.fail 4,.children [.children [.children [.fail 26,.fail 7],.fail 7],.fail 7],.fail 4,.children [.children [.children [.fail 26,.fail 4,.fail 6],.fail 4,.fail 6],.fail 4,.fail 6],.fail 4,.children [.children [.children [.fail 26,.fail 4],.fail 4],.fail 3],.fail 4,.children [.children [.children [.fail 26,.fail 8],.fail 8],.fail 3],.fail 4,.children [.children [.children [.fail 26,.fail 4,.fail 7],.fail 4,.fail 7],.fail 4,.fail 3],.fail 4,.children [.children [.children [.fail 26,.fail 4],.fail 4],.fail 4],.fail 2,.fail 2,.fail 2,.fail 2,.fail 4,.fail 11,.fail 4,.fail 11,.children [.children [.children [.fail 26,.fail 8],.fail 8],.fail 3],.children [.children [.children [.fail 26,.fail 7],.fail 7],.fail 3],.children [.children [.children [.fail 26,.fail 4],.fail 4],.fail 2],.children [.children [.children [.fail 26,.fail 4],.fail 4],.fail 2],.fail 2,.fail 11,.fail 2,.fail 3,.fail 4,.fail 12,.fail 4,.fail 12,.fail 2,.fail 2,.fail 2,.fail 2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x0_checked : batchOK 1 (one5x0.flatMap (prefixJobs 1 5)) one5x0h = true := by decide +kernel

private theorem one5x0_clean : PrefixesClean 1 5 one5x0 := @clean_of_batch 1 5 one5x0 one5x0h one5x0_checked

private def one5x1 : List (List Nat) := [[0,0,8,16],[0,0,8,20],[0,0,8,24],[0,0,16,16],[0,0,16,20],[0,0,16,24],[0,0,20,20],[0,0,20,24],[0,0,24,24],[0,4,4,4],[0,4,4,8],[0,4,4,16]]

private def one5x1h : List Hint := [.fail 3,.fail 2,.fail 12,.fail 2,.fail 1,.fail 1,.fail 1,.fail 1,.fail 4,.fail 11,.fail 1,.fail 1,.fail 11,.fail 1,.fail 11]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x1_checked : batchOK 1 (one5x1.flatMap (prefixJobs 1 5)) one5x1h = true := by decide +kernel

private theorem one5x1_clean : PrefixesClean 1 5 one5x1 := @clean_of_batch 1 5 one5x1 one5x1h one5x1_checked

private def one5x2 : List (List Nat) := [[0,4,4,20],[0,4,4,24],[0,4,8,8],[0,4,8,16],[0,4,8,20],[0,4,8,24],[0,4,16,16],[0,4,16,20],[0,4,16,24],[0,4,20,20],[0,4,20,24],[0,4,24,24]]

private def one5x2h : List Hint := [.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 3,.fail 12,.fail 2,.fail 2,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x2_checked : batchOK 1 (one5x2.flatMap (prefixJobs 1 5)) one5x2h = true := by decide +kernel

private theorem one5x2_clean : PrefixesClean 1 5 one5x2 := @clean_of_batch 1 5 one5x2 one5x2h one5x2_checked

private def one5x3 : List (List Nat) := [[0,8,8,8],[0,8,8,16],[0,8,8,20],[0,8,8,24],[0,8,16,16],[0,8,16,20],[0,8,16,24],[0,8,20,20],[0,8,20,24],[0,8,24,24],[0,16,16,16],[0,16,16,20]]

private def one5x3h : List Hint := [.fail 4,.fail 12,.fail 1,.fail 1,.fail 1,.fail 1,.fail 12,.fail 1,.fail 3,.fail 1,.fail 1,.fail 11,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x3_checked : batchOK 1 (one5x3.flatMap (prefixJobs 1 5)) one5x3h = true := by decide +kernel

private theorem one5x3_clean : PrefixesClean 1 5 one5x3 := @clean_of_batch 1 5 one5x3 one5x3h one5x3_checked

private def one5x4 : List (List Nat) := [[0,16,16,24],[0,16,20,20],[0,16,20,24],[0,16,24,24],[0,20,20,20],[0,20,20,24],[0,20,24,24],[0,24,24,24],[4,4,4,4],[4,4,4,8],[4,4,4,16],[4,4,4,20]]

private def one5x4h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 11,.fail 0,.fail 0,.fail 11,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x4_checked : batchOK 1 (one5x4.flatMap (prefixJobs 1 5)) one5x4h = true := by decide +kernel

private theorem one5x4_clean : PrefixesClean 1 5 one5x4 := @clean_of_batch 1 5 one5x4 one5x4h one5x4_checked

private def one5x5 : List (List Nat) := [[4,4,4,24],[4,4,8,8],[4,4,8,16],[4,4,8,20],[4,4,8,24],[4,4,16,16],[4,4,16,20],[4,4,16,24],[4,4,20,20],[4,4,20,24],[4,4,24,24],[4,8,8,8]]

private def one5x5h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 2,.fail 0,.fail 0,.fail 0,.fail 12,.fail 1,.fail 1,.fail 1]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x5_checked : batchOK 1 (one5x5.flatMap (prefixJobs 1 5)) one5x5h = true := by decide +kernel

private theorem one5x5_clean : PrefixesClean 1 5 one5x5 := @clean_of_batch 1 5 one5x5 one5x5h one5x5_checked

private def one5x6 : List (List Nat) := [[4,8,8,16],[4,8,8,20],[4,8,8,24],[4,8,16,16],[4,8,16,20],[4,8,16,24],[4,8,20,20],[4,8,20,24],[4,8,24,24],[4,16,16,16],[4,16,16,20],[4,16,16,24]]

private def one5x6h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x6_checked : batchOK 1 (one5x6.flatMap (prefixJobs 1 5)) one5x6h = true := by decide +kernel

private theorem one5x6_clean : PrefixesClean 1 5 one5x6 := @clean_of_batch 1 5 one5x6 one5x6h one5x6_checked

private def one5x7 : List (List Nat) := [[4,16,20,20],[4,16,20,24],[4,16,24,24],[4,20,20,20],[4,20,20,24],[4,20,24,24],[4,24,24,24],[8,8,8,8],[8,8,8,16],[8,8,8,20],[8,8,8,24],[8,8,16,16]]

private def one5x7h : List Hint := [.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 11,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x7_checked : batchOK 1 (one5x7.flatMap (prefixJobs 1 5)) one5x7h = true := by decide +kernel

private theorem one5x7_clean : PrefixesClean 1 5 one5x7 := @clean_of_batch 1 5 one5x7 one5x7h one5x7_checked

private def one5x8 : List (List Nat) := [[8,8,16,20],[8,8,16,24],[8,8,20,20],[8,8,20,24],[8,8,24,24],[8,16,16,16],[8,16,16,20],[8,16,16,24],[8,16,20,20],[8,16,20,24],[8,16,24,24],[8,20,20,20]]

private def one5x8h : List Hint := [.fail 0,.fail 0,.fail 0]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x8_checked : batchOK 1 (one5x8.flatMap (prefixJobs 1 5)) one5x8h = true := by decide +kernel

private theorem one5x8_clean : PrefixesClean 1 5 one5x8 := @clean_of_batch 1 5 one5x8 one5x8h one5x8_checked

private def one5x9 : List (List Nat) := [[8,20,20,24],[8,20,24,24],[8,24,24,24],[16,16,16,16],[16,16,16,20],[16,16,16,24],[16,16,20,20],[16,16,20,24],[16,16,24,24],[16,20,20,20],[16,20,20,24],[16,20,24,24]]

private def one5x9h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x9_checked : batchOK 1 (one5x9.flatMap (prefixJobs 1 5)) one5x9h = true := by decide +kernel

private theorem one5x9_clean : PrefixesClean 1 5 one5x9 := @clean_of_batch 1 5 one5x9 one5x9h one5x9_checked

private def one5x10 : List (List Nat) := [[16,24,24,24],[20,20,20,20],[20,20,20,24],[20,20,24,24],[20,24,24,24],[24,24,24,24]]

private def one5x10h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5x10_checked : batchOK 1 (one5x10.flatMap (prefixJobs 1 5)) one5x10h = true := by decide +kernel

private theorem one5x10_clean : PrefixesClean 1 5 one5x10 := @clean_of_batch 1 5 one5x10 one5x10h one5x10_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem one5_cover : firstLists 1 5 = one5x0 ++ one5x1 ++ one5x2 ++ one5x3 ++ one5x4 ++ one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem one5_clean : PrefixesClean 1 5 (firstLists 1 5) := by
  rw [one5_cover]
  exact @clean_append 1 5 one5x0 (one5x1 ++ one5x2 ++ one5x3 ++ one5x4 ++ one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x0_clean (@clean_append 1 5 one5x1 (one5x2 ++ one5x3 ++ one5x4 ++ one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x1_clean (@clean_append 1 5 one5x2 (one5x3 ++ one5x4 ++ one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x2_clean (@clean_append 1 5 one5x3 (one5x4 ++ one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x3_clean (@clean_append 1 5 one5x4 (one5x5 ++ one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x4_clean (@clean_append 1 5 one5x5 (one5x6 ++ one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x5_clean (@clean_append 1 5 one5x6 (one5x7 ++ one5x8 ++ one5x9 ++ one5x10) one5x6_clean (@clean_append 1 5 one5x7 (one5x8 ++ one5x9 ++ one5x10) one5x7_clean (@clean_append 1 5 one5x8 (one5x9 ++ one5x10) one5x8_clean (@clean_append 1 5 one5x9 (one5x10) one5x9_clean (one5x10_clean))))))))))

private def path3x0 : List (List Nat) := [[0,0],[0,4],[0,8],[0,16],[0,20],[4,4],[4,8],[4,16],[4,20],[8,8],[8,16],[8,20]]

private def path3x0h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path3x0_checked : batchOK 2 (path3x0.flatMap (prefixJobs 2 3)) path3x0h = true := by decide +kernel

private theorem path3x0_clean : PrefixesClean 2 3 path3x0 := @clean_of_batch 2 3 path3x0 path3x0h path3x0_checked

private def path3x1 : List (List Nat) := [[16,16],[16,20],[20,20]]

private def path3x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path3x1_checked : batchOK 2 (path3x1.flatMap (prefixJobs 2 3)) path3x1h = true := by decide +kernel

private theorem path3x1_clean : PrefixesClean 2 3 path3x1 := @clean_of_batch 2 3 path3x1 path3x1h path3x1_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path3_cover : firstLists 2 3 = path3x0 ++ path3x1 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem path3_clean : PrefixesClean 2 3 (firstLists 2 3) := by
  rw [path3_cover]
  exact @clean_append 2 3 path3x0 (path3x1) path3x0_clean (path3x1_clean)

private def path4x0 : List (List Nat) := [[0,0,0],[0,0,4],[0,0,8],[0,0,16],[0,0,20],[0,4,4],[0,4,8],[0,4,16],[0,4,20],[0,8,8],[0,8,16],[0,8,20]]

private def path4x0h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path4x0_checked : batchOK 2 (path4x0.flatMap (prefixJobs 2 4)) path4x0h = true := by decide +kernel

private theorem path4x0_clean : PrefixesClean 2 4 path4x0 := @clean_of_batch 2 4 path4x0 path4x0h path4x0_checked

private def path4x1 : List (List Nat) := [[0,16,16],[0,16,20],[0,20,20],[4,4,4],[4,4,8],[4,4,16],[4,4,20],[4,8,8],[4,8,16],[4,8,20],[4,16,16],[4,16,20]]

private def path4x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path4x1_checked : batchOK 2 (path4x1.flatMap (prefixJobs 2 4)) path4x1h = true := by decide +kernel

private theorem path4x1_clean : PrefixesClean 2 4 path4x1 := @clean_of_batch 2 4 path4x1 path4x1h path4x1_checked

private def path4x2 : List (List Nat) := [[4,20,20],[8,8,8],[8,8,16],[8,8,20],[8,16,16],[8,16,20],[8,20,20],[16,16,16],[16,16,20],[16,20,20],[20,20,20]]

private def path4x2h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path4x2_checked : batchOK 2 (path4x2.flatMap (prefixJobs 2 4)) path4x2h = true := by decide +kernel

private theorem path4x2_clean : PrefixesClean 2 4 path4x2 := @clean_of_batch 2 4 path4x2 path4x2h path4x2_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path4_cover : firstLists 2 4 = path4x0 ++ path4x1 ++ path4x2 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem path4_clean : PrefixesClean 2 4 (firstLists 2 4) := by
  rw [path4_cover]
  exact @clean_append 2 4 path4x0 (path4x1 ++ path4x2) path4x0_clean (@clean_append 2 4 path4x1 (path4x2) path4x1_clean (path4x2_clean))

private def path5x0 : List (List Nat) := [[0,0,0,0],[0,0,0,4],[0,0,0,8],[0,0,0,16],[0,0,0,20],[0,0,4,4],[0,0,4,8],[0,0,4,16],[0,0,4,20],[0,0,8,8],[0,0,8,16],[0,0,8,20]]

private def path5x0h : List Hint := [.fail 4,.fail 12]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x0_checked : batchOK 2 (path5x0.flatMap (prefixJobs 2 5)) path5x0h = true := by decide +kernel

private theorem path5x0_clean : PrefixesClean 2 5 path5x0 := @clean_of_batch 2 5 path5x0 path5x0h path5x0_checked

private def path5x1 : List (List Nat) := [[0,0,16,16],[0,0,16,20],[0,0,20,20],[0,4,4,4],[0,4,4,8],[0,4,4,16],[0,4,4,20],[0,4,8,8],[0,4,8,16],[0,4,8,20],[0,4,16,16],[0,4,16,20]]

private def path5x1h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x1_checked : batchOK 2 (path5x1.flatMap (prefixJobs 2 5)) path5x1h = true := by decide +kernel

private theorem path5x1_clean : PrefixesClean 2 5 path5x1 := @clean_of_batch 2 5 path5x1 path5x1h path5x1_checked

private def path5x2 : List (List Nat) := [[0,4,20,20],[0,8,8,8],[0,8,8,16],[0,8,8,20],[0,8,16,16],[0,8,16,20],[0,8,20,20],[0,16,16,16],[0,16,16,20],[0,16,20,20],[0,20,20,20],[4,4,4,4]]

private def path5x2h : List Hint := [.fail 4,.children [.fail 12,.fail 1]]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x2_checked : batchOK 2 (path5x2.flatMap (prefixJobs 2 5)) path5x2h = true := by decide +kernel

private theorem path5x2_clean : PrefixesClean 2 5 path5x2 := @clean_of_batch 2 5 path5x2 path5x2h path5x2_checked

private def path5x3 : List (List Nat) := [[4,4,4,8],[4,4,4,16],[4,4,4,20],[4,4,8,8],[4,4,8,16],[4,4,8,20],[4,4,16,16],[4,4,16,20],[4,4,20,20],[4,8,8,8],[4,8,8,16],[4,8,8,20]]

private def path5x3h : List Hint := [.fail 13]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x3_checked : batchOK 2 (path5x3.flatMap (prefixJobs 2 5)) path5x3h = true := by decide +kernel

private theorem path5x3_clean : PrefixesClean 2 5 path5x3 := @clean_of_batch 2 5 path5x3 path5x3h path5x3_checked

private def path5x4 : List (List Nat) := [[4,8,16,16],[4,8,16,20],[4,8,20,20],[4,16,16,16],[4,16,16,20],[4,16,20,20],[4,20,20,20],[8,8,8,8],[8,8,8,16],[8,8,8,20],[8,8,16,16],[8,8,16,20]]

private def path5x4h : List Hint := [.fail 0,.fail 0,.fail 11]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x4_checked : batchOK 2 (path5x4.flatMap (prefixJobs 2 5)) path5x4h = true := by decide +kernel

private theorem path5x4_clean : PrefixesClean 2 5 path5x4 := @clean_of_batch 2 5 path5x4 path5x4h path5x4_checked

private def path5x5 : List (List Nat) := [[8,8,20,20],[8,16,16,16],[8,16,16,20],[8,16,20,20],[8,20,20,20],[16,16,16,16],[16,16,16,20],[16,16,20,20],[16,20,20,20],[20,20,20,20]]

private def path5x5h : List Hint := []

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5x5_checked : batchOK 2 (path5x5.flatMap (prefixJobs 2 5)) path5x5h = true := by decide +kernel

private theorem path5x5_clean : PrefixesClean 2 5 path5x5 := @clean_of_batch 2 5 path5x5 path5x5h path5x5_checked

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
private theorem path5_cover : firstLists 2 5 = path5x0 ++ path5x1 ++ path5x2 ++ path5x3 ++ path5x4 ++ path5x5 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 13000000 in
theorem path5_clean : PrefixesClean 2 5 (firstLists 2 5) := by
  rw [path5_cover]
  exact @clean_append 2 5 path5x0 (path5x1 ++ path5x2 ++ path5x3 ++ path5x4 ++ path5x5) path5x0_clean (@clean_append 2 5 path5x1 (path5x2 ++ path5x3 ++ path5x4 ++ path5x5) path5x1_clean (@clean_append 2 5 path5x2 (path5x3 ++ path5x4 ++ path5x5) path5x2_clean (@clean_append 2 5 path5x3 (path5x4 ++ path5x5) path5x3_clean (@clean_append 2 5 path5x4 (path5x5) path5x4_clean (path5x5_clean)))))

theorem clean_section {kind kr : Nat} (hk : kind ≤ 2) (hr : 3 ≤ kr ∧ kr ≤ 5) :
    PrefixesClean kind kr (firstLists kind kr) := by
  have I : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
  have J : kr = 3 ∨ kr = 4 ∨ kr = 5 := by omega
  rcases I with rfl | rfl | rfl <;> rcases J with rfl | rfl | rfl
  · exact empty3_clean
  · exact empty4_clean
  · exact empty5_clean
  · exact one3_clean
  · exact one4_clean
  · exact one5_clean
  · exact path3_clean
  · exact path4_clean
  · exact path5_clean

theorem normalized_impossible {kind kr kl : Nat} {R L : List Nat}
    (hk : kind ≤ 2) (rr : 3 ≤ kr ∧ kr ≤ 5) (lr : kl = 4 ∨ kl = 5)
    (right : R ∈ allGroups (rightGroups kind kr)) (necessary : possibleRight kind R = true)
    (left : L ∈ allGroups (leftGroups kind R kl)) (feasible : satisfies (bounds kind R) L) :
    False := by
  have jk : kl ∈ ([4,5] : List Nat) := by rcases lr with rfl | rfl <;> simp
  have job : (R,kl) ∈ jobsFor kind R := by
    rw [jobsFor,if_pos necessary]
    exact List.mem_filterMap.mpr ⟨kl,jk,by simp [vacant_of_member left]⟩
  obtain ⟨front,hf,hh⟩ := List.mem_flatMap.mp right
  obtain ⟨back,hb,rfl⟩ := List.mem_map.mp hh
  apply clean_section hk rr (front++back,kl) (?_) L left feasible
  exact List.mem_flatMap.mpr ⟨front,hf,List.mem_flatMap.mpr ⟨back,hb,job⟩⟩

theorem arbitrary_impossible {kind kr kl : Nat} {R L : List Nat}
    (hk : kind ≤ 2) (rr : 3 ≤ kr ∧ kr ≤ 5) (lr : kl = 4 ∨ kl = 5)
    (right : rowsOK 9 kr R (rightAllowed kind)) (necessary : possibleRight kind R = true)
    (left : rowsOK 8 kl L (leftAllowed kind R)) (feasible : satisfies (bounds kind R) L) :
    False := by
  obtain ⟨R',hr,hpr⟩ := right_normal right
  rw [← leftAllowed_perm hpr] at left
  obtain ⟨L',hl,hpl⟩ := left_normal left
  exact normalized_impossible hk rr lr hr ((possibleRight_perm hpr kind).trans necessary) hl
    (satisfies_perm hpl.symm (bounds_perm hpr.symm kind) feasible)


def compactProfile := fun (k r l : Nat) (R L : List Nat) =>
 let D := List.range 5
 let M := List.range 32
 let b (s i : Nat) := (s.testBit i).toNat
 let S (X : List Nat) (f : Nat → Nat) := (X.map f).sum
 let p s := S D (b s)
 let q i := S R (b · i)
 let a i := S L (b · i)
 let n (X : List Nat) s := X.countP (fun t => s &&& t == 0)
 let d X s := 1+p s+n X s
 let e i := (if k>0 ∧ (i=2 ∨ i=3) then 1 else 0)+(if k=2 ∧ (i=3 ∨ i=4) then 1 else 0)
 let g (X : List Nat) j := X.countP (fun s => s%4==j)
 let G X m z := g X 0=m+z-10 ∧ g X 1=5-z ∧ g X 2=5-z ∧ g X 3=z
 let A s := s<32 ∧ (k=0 ∨ s &&& 12≠12) ∧ (k≠2 ∨ s &&& 24≠24)
 let F := R.count 31
 k≤2 ∧ 3≤r ∧ r≤5 ∧ (l=4 ∨ l=5) ∧ R.length=9 ∧ L.length=8 ∧ G R 9 r ∧ G L 8 l ∧
 (∀ t∈R, A t ∧ (t%4=0 ∨ 4≤p t) ∧ 8≤d L t ∧ d L t≤9) ∧
 (∀ s∈L, A s ∧ (s%4=0 ∨ 3≤p s) ∧ 8≤d R s ∧ d R s≤(if s%4=0 then 10 else 9)) ∧
 (∀ i∈D, 8≤a i+q i+e i ∧ a i+q i+e i≤10) ∧
 22≤k+S D (fun i => min (q i) (10-(q i+e i))) ∧
 (k=0 → 22≤S L (fun s => if s=0 then 0 else 1+n R s) ∧
  22≤(10-F)+(S D q-5*F)+L.count 0*(10-F)) ∧
 ∀ t∈M, 22≤(if k>0 ∧ b t 2=b t 3 then 1 else 0)+(if k=2 ∧ b t 3=b t 4 then 1 else 0)+
   S D (fun i => if t.testBit i then 0 else q i)+S L (fun s => p (s &&& t))

private def compactBit (s i : Nat) := (s.testBit i).toNat
private def compactPop (s : Nat) := ((List.range 5).map (compactBit s)).sum
private def compactDegree (k i : Nat) : Nat :=
  (if k>0 ∧ (i=2 ∨ i=3) then 1 else 0) + (if k=2 ∧ (i=3 ∨ i=4) then 1 else 0)
private def compactSame (k t : Nat) : Nat :=
  (if k>0 ∧ compactBit t 2=compactBit t 3 then 1 else 0) +
  (if k=2 ∧ compactBit t 3=compactBit t 4 then 1 else 0)
private def compactColumn (X : List Nat) (i : Nat) := (X.map (fun t => compactBit t i)).sum
private def compactAllowed (k t : Nat) :=
  t < 32 ∧ (k=0 ∨ t &&& 12≠12) ∧ (k≠2 ∨ t &&& 24≠24)

private theorem compact_bit_eq (s i : Nat) : compactBit s i = bit s i := by
  unfold compactBit bit
  cases s.testBit i <;> rfl

private theorem compact_pop_eq (s : Nat) : compactPop s = pop s := by
  change ([0,1,2,3,4].map (compactBit s)).sum = pop s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,compact_bit_eq,pop]
  omega

private theorem compact_col_eq (X : List Nat) (i : Nat) :
    compactColumn X i = sumVal (fun s => bit s i) X := by
  simp only [compactColumn,compact_bit_eq,sumVal]

private theorem compact_degree_eq (k i : Nat) : compactDegree k i = degreeOut k i := by
  simp [compactDegree,degreeOut,Nat.pos_iff_ne_zero]

private theorem compact_same_eq (k t : Nat) : compactSame k t = outerMonochrome k t := by
  simp [compactSame,outerMonochrome,compact_bit_eq,Nat.pos_iff_ne_zero]

private theorem compact_fits {k t : Nat} (h : compactAllowed k t) :
    t ∈ masks ∧ fits k t = true := by
  obtain ⟨small,left,right⟩ := h
  refine ⟨List.mem_range.mpr small,?_⟩
  rcases left with a | a <;> rcases right with b | b <;> simp [fits,a,b] <;> omega

private theorem pop_le_five (t : Nat) : pop t ≤ 5 := by
  have one (i : Nat) : bit t i ≤ 1 := by unfold bit; split <;> omega
  unfold pop
  have := one 0
  have := one 1
  have := one 2
  have := one 3
  have := one 4
  omega

private theorem eight_total {X : List Nat} (len : X.length = 8) (w : Nat → Nat)
    (small : ∀ s, w s ≤ 10) : sumVal w X ≤ 80 := by
  have aux (l : List Nat) : sumVal w l ≤ l.length * 10 := by
    induction l with
    | nil => simp [sumVal]
    | cons x xs ih =>
      change w x + sumVal w xs ≤ (xs.length + 1) * 10
      have := small x
      omega
  simpa only [len] using aux X

private theorem cross_total (L : List Nat) (t : Nat) :
    sumVal (fun s => if disj s t then 1 else 0) L = L.countP (disj t) := by
  induction L with
  | nil => rfl
  | cons s xs ih =>
    have swap : disj s t = disj t s := by simp only [disj,Nat.and_comm s t]
    change (if disj s t then 1 else 0) + sumVal (fun v => if disj v t then 1 else 0) xs = _
    rw [ih,List.countP_cons,swap,Nat.add_comm]

private theorem zero_total (L : List Nat) (n : Nat) :
    sumVal (fun s => if s == 0 then n else 0) L = L.count 0 * n := by
  induction L with
  | nil => simp [sumVal]
  | cons s xs ih =>
    change (if s == 0 then n else 0) + sumVal (fun v => if v == 0 then n else 0) xs = _
    rw [ih,List.count_cons]
    by_cases h : s = 0 <;> simp [h,Nat.add_mul,Nat.add_comm]

theorem compact_to_mask {k r l : Nat} {R L : List Nat} (h : compactProfile k r l R L) :
    k ≤ 2 ∧ (3 ≤ r ∧ r ≤ 5) ∧ (l = 4 ∨ l = 5) ∧
    rowsOK 9 r R (rightAllowed k) ∧ possibleRight k R = true ∧
    rowsOK 8 l L (leftAllowed k R) ∧ satisfies (bounds k R) L := by
  obtain ⟨hk,rl,rh,lh,nR,nL,gR,gL,right,left,columns,necessary,independent,cuts⟩ := h
  change ∀ t ∈ R, compactAllowed k t ∧ (t%4=0 ∨ 4≤compactPop t) ∧
    8 ≤ 1+compactPop t+L.countP (disj t) ∧ 1+compactPop t+L.countP (disj t) ≤ 9 at right
  change ∀ s ∈ L, compactAllowed k s ∧ (s%4=0 ∨ 3≤compactPop s) ∧
    8 ≤ 1+compactPop s+R.countP (disj s) ∧
      1+compactPop s+R.countP (disj s) ≤ (if s%4=0 then 10 else 9) at left
  change ∀ i ∈ allBits, 8 ≤ compactColumn L i+compactColumn R i+compactDegree k i ∧
    compactColumn L i+compactColumn R i+compactDegree k i ≤ 10 at columns
  change 22 ≤ k + sumVal (fun i => min (compactColumn R i)
    (10-(compactColumn R i+compactDegree k i))) allBits at necessary
  change k = 0 →
    22 ≤ sumVal (fun s => if s=0 then 0 else 1+R.countP (disj s)) L ∧
    22 ≤ (10-R.count 31)+(sumVal (compactColumn R) allBits-5*R.count 31)+L.count 0*(10-R.count 31)
    at independent
  change ∀ t ∈ masks, 22 ≤ compactSame k t +
    sumVal (fun i => if t.testBit i then 0 else compactColumn R i) allBits +
    sumVal (fun s => compactPop (s &&& t)) L at cuts
  simp only [compact_pop_eq] at right left
  simp only [compact_col_eq,compact_degree_eq] at columns necessary
  simp only [compact_same_eq,compact_col_eq,compact_pop_eq] at cuts
  refine ⟨hk,⟨rl,rh⟩,lh,?_,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · intro t ht
      obtain ⟨allowed,large,_⟩ := right t ht
      obtain ⟨mem,ok⟩ := compact_fits allowed
      exact List.mem_filter.mpr ⟨mem,by simp [ok,large]⟩
    · simpa only [col,List.countP_eq_length_filter] using gR
  · exact decide_eq_true necessary
  · refine ⟨?_,?_⟩
    · intro s hs
      obtain ⟨allowed,large,lo,hi⟩ := left s hs
      obtain ⟨mem,ok⟩ := compact_fits allowed
      apply List.mem_filter.mpr
      exact ⟨mem,by simp [ok,large,lo,hi]⟩
    · simpa only [col,List.countP_eq_length_filter] using gL
  · intro B hb
    have choices := List.mem_append.mp hb
    simp only [List.mem_append,List.mem_map] at choices
    rcases choices with ((⟨t,ht,rfl⟩ | ⟨i,hi,rfl⟩) | extra) | ⟨t,ht,rfl⟩
    · obtain ⟨_,_,lo,hi⟩ := right t ht
      simp only [Bound.lo,Bound.hi,Bound.wt,cross_total]
      omega
    · obtain ⟨lo,hi'⟩ := columns i hi
      simp only [Bound.lo,Bound.hi,Bound.wt]
      omega
    · by_cases empty : k = 0
      · obtain ⟨first,second⟩ := independent empty
        have eq : compactColumn R = (fun i => sumVal (fun t => bit t i) R) :=
          funext (compact_col_eq R)
        rw [eq] at second
        simp only [empty,beq_self_eq_true,if_true,List.mem_cons,List.not_mem_nil,or_false] at extra
        rcases extra with rfl | rfl
        · simp only [Bound.lo,Bound.hi,Bound.wt,beq_iff_eq]
          refine ⟨first,Nat.le_trans (eight_total nL _ ?_) (by decide)⟩
          intro s
          have size : R.countP (disj s) ≤ R.length := List.countP_le_length
          split <;> omega
        · simp only [Bound.lo,Bound.hi,Bound.wt]
          constructor
          · rw [zero_total]
            omega
          · refine Nat.le_trans (eight_total nL _ ?_) (by decide)
            intro s
            split <;> omega
      · simp [empty] at extra
    · have low := cuts t ht
      simp only [Bound.lo,Bound.hi,Bound.wt]
      refine ⟨by omega,Nat.le_trans (eight_total nL _ ?_) (by decide)⟩
      intro s
      exact Nat.le_trans (pop_le_five _) (by decide)

end MaskArithmetic

private theorem excluded (k r l : Nat) (R L : List Nat)
    (h : MaskArithmetic.compactProfile k r l R L) : False := by
  obtain ⟨hk,hr,hl,right,necessary,left,feasible⟩ :=
    MaskArithmetic.compact_to_mask (k := k) (r := r) (l := l) (R := R) (L := L) h
  exact MaskArithmetic.arbitrary_impossible hk hr hl right necessary left feasible


open Finset

namespace SparseBits

def encode (S : Finset (Fin 5)) : Nat := ∑ i ∈ S, 2^i.val

def bit (s i : Nat) : Nat := if s.testBit i then 1 else 0
def ones (s : Nat) := bit s 0 + bit s 1 + bit s 2 + bit s 3 + bit s 4

theorem encode_lt : ∀ S : Finset (Fin 5), encode S < 32 := by decide +kernel

theorem digit : ∀ (S : Finset (Fin 5)) (i : Fin 5),
    (encode S).testBit i.val = decide (i ∈ S) := by decide +kernel

theorem ones_encode : ∀ S : Finset (Fin 5), ones (encode S) = S.card := by decide +kernel

theorem first_two : ∀ S : Finset (Fin 5),
    encode S % 4 = (if 0 ∈ S then 1 else 0) + (if 1 ∈ S then 2 else 0) := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem mask_disjoint : ∀ S T : Finset (Fin 5),
    encode S &&& encode T == 0 ↔ Disjoint S T := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem overlap_card : ∀ S T : Finset (Fin 5), ones (encode S &&& encode T) = (S ∩ T).card := by
  decide +kernel

theorem zero_mask : ∀ S : Finset (Fin 5), encode S = 0 ↔ S = ∅ := by decide +kernel
theorem full_mask : ∀ S : Finset (Fin 5), encode S = 31 ↔ S = univ := by decide +kernel

theorem surj : ∀ t : Fin 32, ∃ S : Finset (Fin 5), encode S = t.val := by decide +kernel

end SparseBits

open Finset SimpleGraph
open scoped Classical

namespace SparseProfile

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem no_triangle (tri : G.CliqueFree 3) {a b c : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False :=
  tri {a,b,c} (is3Clique_triple_iff.2 ⟨ab, ac, bc⟩)

theorem common_of_nonadjacent
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {x y : V} (hne : x ≠ y) (hxy : ¬G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  classical
  have hm : Maximal (fun K : SimpleGraph V => K.CliqueFree (2+1)) G :=
    ⟨maximal.1, fun K hK hle => (maximal.2 K hle hK).le⟩
  obtain ⟨s,hx,hy,hcx,hcy⟩ := exists_of_maximal_cliqueFree_not_adj hm hne hxy
  have hs : s.card = 1 := by
    have h := hcx.card_eq
    rw [card_insert_of_notMem hx] at h
    omega
  obtain ⟨z,rfl⟩ := card_eq_one.mp hs
  have nx : x ≠ z := by simpa using hx
  have ny : y ≠ z := by simpa using hy
  refine ⟨z, ?_, ?_⟩
  · exact hcx.isClique (by simp) (by simp) nx
  · exact hcy.isClique (by simp) (by simp) ny

/-- Vertices from opposite neighborhoods are adjacent exactly when their
sets of neighbors among the five remaining vertices are disjoint. -/
theorem cross_iff
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b l r : V} (ab : G.Adj a b) (al : G.Adj a l) (br : G.Adj b r) :
    G.Adj l r ↔ ¬∃ z, ¬G.Adj a z ∧ ¬G.Adj b z ∧ G.Adj l z ∧ G.Adj r z := by
  constructor
  · rintro lr ⟨z,_,_,lz,rz⟩
    exact no_triangle maximal.1 lr lz rz
  · intro h
    by_contra no
    have ne : l ≠ r := fun eq => no_triangle maximal.1 ab al (eq ▸ br)
    obtain ⟨z,lz,rz⟩ := common_of_nonadjacent maximal ne no
    exact h ⟨z, fun az => no_triangle maximal.1 al az lz,
      fun bz => no_triangle maximal.1 br bz rz,lz,rz⟩

/-- Two independent sets used to exclude the empty remainder case. -/
theorem positive_full_independent (tri : G.CliqueFree 3)
    {a b : V} (O : Finset V) :
    let positive := fun u => G.Adj a u ∧ ∃ z ∈ O, G.Adj u z
    let full := fun u => G.Adj b u ∧ ∀ z ∈ O, G.Adj u z
    ∀ u v, (positive u ∨ full u) → (positive v ∨ full v) → ¬G.Adj u v := by
  intro positive full u v hu hv uv
  rcases hu with ⟨au,z,hz,uz⟩ | ⟨bu,allU⟩ <;>
    rcases hv with ⟨av,w,hw,vw⟩ | ⟨bv,allV⟩
  · exact no_triangle tri au av uv
  · exact no_triangle tri uv uz (allV z hz)
  · exact no_triangle tri uv (allU w hw) vw
  · exact no_triangle tri bu bv uv

theorem outside_zero_independent (tri : G.CliqueFree 3)
    {a b : V} (ab : G.Adj a b) (O : Finset V)
    (indO : ∀ u ∈ O, ∀ v ∈ O, ¬G.Adj u v)
    (outside : ∀ u ∈ O, ¬G.Adj b u) :
    let zero := fun u => G.Adj a u ∧ ∀ z ∈ O, ¬G.Adj u z
    ∀ u v, (u ∈ O ∨ u = b ∨ zero u) → (v ∈ O ∨ v = b ∨ zero v) → ¬G.Adj u v := by
  intro zero u v hu hv uv
  rcases hu with ou | rfl | ⟨au,zeroU⟩ <;>
    rcases hv with ov | rfl | ⟨av,zeroV⟩
  · exact indO u ou v ov uv
  · exact outside u ou uv.symm
  · exact zeroV u ou uv.symm
  · exact outside v ov uv
  · exact uv.ne rfl
  · exact no_triangle tri ab av uv
  · exact zeroU v ov uv
  · exact no_triangle tri au ab uv
  · exact no_triangle tri au av uv

theorem group_sizes {S A B : Finset V} (asub : A ⊆ S) (bsub : B ⊆ S)
    (hA : A.card = 5) (hB : B.card = 5) :
    let k := (A ∩ B).card
    (S \ (A ∪ B)).card = S.card + k - 10 ∧
    (A \ B).card = 5-k ∧ (B \ A).card = 5-k := by
  intro k
  have sum := Finset.card_union_add_card_inter A B
  have aCount := Finset.card_sdiff_add_card_inter A B
  have bCount := Finset.card_sdiff_add_card_inter B A
  rw [inter_comm B A] at bCount
  rw [Finset.card_sdiff_of_subset (Finset.union_subset asub bsub)]
  dsimp only [k]
  omega

theorem dual_overlap {S A B : Finset V} (asub : A ⊆ S) (bsub : B ⊆ S)
    (hA : A.card = 5) (hB : B.card = 5) (opposite : 2 ≤ (S \ (A ∪ B)).card) :
    12 ≤ S.card + (A ∩ B).card := by
  have h := (group_sizes asub bsub hA hB).1
  omega

noncomputable def outsideMask (G : SimpleGraph V) (O : Finset V) (v : V) : Finset V :=
  O.filter (G.Adj v)

theorem mask_cross (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b l r : V} (ab : G.Adj a b) (al : G.Adj a l) (br : G.Adj b r) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    G.Adj l r ↔ Disjoint (outsideMask G O l) (outsideMask G O r) := by
  intro O
  rw [cross_iff maximal ab al br,Finset.disjoint_left]
  constructor
  · intro no z zl zr
    obtain ⟨out,lz⟩ := mem_filter.mp zl
    have hr := (mem_filter.mp zr).2
    have neither := Finset.notMem_union.mp (Finset.mem_compl.mp out)
    exact no ⟨z,fun h => neither.1 ((G.mem_neighborFinset _ _).2 h),
      fun h => neither.2 ((G.mem_neighborFinset _ _).2 h),lz,hr⟩
  · rintro no ⟨z,na,nb,lz,rz⟩
    have oz : z ∈ O := by
      simp only [O,Finset.mem_compl,Finset.mem_union,G.mem_neighborFinset]
      exact not_or_intro na nb
    exact no (mem_filter.mpr ⟨oz,lz⟩) (mem_filter.mpr ⟨oz,rz⟩)

theorem neighbor_partition
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b l : V} (ab : G.Adj a b) (al : G.Adj a l) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let R := (G.neighborFinset b).erase a
    G.neighborFinset l = insert a (outsideMask G O l ∪
      R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))) := by
  classical
  intro O R
  ext v
  constructor
  · intro hl
    have lv := (G.mem_neighborFinset _ _).1 hl
    by_cases va : v = a
    · exact mem_insert.mpr (.inl va)
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    by_cases ob : G.Adj b v
    · right
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨va,(G.mem_neighborFinset _ _).2 ob⟩,
        (mask_cross maximal ab al ob).1 lv⟩
    · left
      apply mem_filter.mpr
      refine ⟨?_,lv⟩
      simp only [O,mem_compl,mem_union,G.mem_neighborFinset]
      exact not_or_intro (fun av => no_triangle maximal.1 al av lv) ob
  · intro hr
    apply (G.mem_neighborFinset _ _).2
    rcases mem_insert.mp hr with rfl | rest
    · exact al.symm
    rcases mem_union.mp rest with out | core
    · exact (mem_filter.mp out).2
    obtain ⟨rv,ds⟩ := mem_filter.mp core
    exact (mask_cross maximal ab al ((G.mem_neighborFinset _ _).1 (mem_erase.mp rv).2)).2 ds

theorem mask_degree
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b l : V} (ab : G.Adj a b) (al : G.Adj a l) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let R := (G.neighborFinset b).erase a
    G.degree l = 1 + (outsideMask G O l).card +
      (R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))).card := by
  classical
  intro O R
  let C := R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))
  have outside (r : V) (h : r ∈ outsideMask G O l) : r ∉ G.neighborFinset b :=
    (notMem_union.mp (mem_compl.mp (mem_filter.mp h).1)).2
  have dis : Disjoint (outsideMask G O l) C := by
    rw [Finset.disjoint_left]
    intro r ro rc
    exact outside r ro (mem_erase.mp (mem_filter.mp rc).1).2
  have away : a ∉ outsideMask G O l ∪ C := by
    intro h
    rcases mem_union.mp h with ha | ha
    · exact outside a ha ((G.mem_neighborFinset _ _).2 ab.symm)
    · exact (mem_erase.mp (mem_filter.mp ha).1).1 rfl
  have ident : G.neighborFinset l = insert a (outsideMask G O l ∪ C) :=
    neighbor_partition maximal ab al
  change G.degree l = 1 + (outsideMask G O l).card + C.card
  rw [← G.card_neighborFinset_eq_degree,ident,card_insert_of_notMem away,card_union_of_disjoint dis]
  omega

theorem marked_pop_lower {a b l x : V} (ab : G.Adj a b) (al : G.Adj a l)
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (lo : 8 ≤ G.degree l) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let R := (G.neighborFinset b).erase a
    x ∈ outsideMask G O l → (R.filter (fun r => x ∈ outsideMask G O r)).card = 5 →
    12 ≤ (outsideMask G O l).card + R.card := by
  classical
  intro O R xl count
  let A := R.filter (fun r => x ∈ outsideMask G O r)
  let C := R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))
  have d : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro r ar cr
    exact Finset.disjoint_left.mp (mem_filter.mp cr).2 xl (mem_filter.mp ar).2
  have ub : A.card + C.card ≤ R.card := by
    rw [← card_union_of_disjoint d]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have deg : G.degree l = 1 + (outsideMask G O l).card + C.card := mask_degree maximal ab al
  change A.card = 5 at count
  omega

theorem opposite_misses_two {a b l x y : V} (ab : G.Adj a b) (al : G.Adj a l)
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (lo : 8 ≤ G.degree l) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let R := (G.neighborFinset b).erase a
    O.card = 5 → x ∈ outsideMask G O l → y ∈ outsideMask G O l →
    2 ≤ (R.filter (fun r => x ∉ outsideMask G O r ∧ y ∉ outsideMask G O r)).card := by
  classical
  intro O R size xl yl
  let C := R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))
  have sub : C ⊆ R.filter (fun r => x ∉ outsideMask G O r ∧ y ∉ outsideMask G O r) := by
    intro r h
    obtain ⟨hr,hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hr,Finset.disjoint_left.mp hd xl,Finset.disjoint_left.mp hd yl⟩
  have d := mask_degree maximal ab al
  change G.degree l = 1 + (outsideMask G O l).card + C.card at d
  have cap : (outsideMask G O l).card ≤ O.card := card_le_card (filter_subset _ _)
  exact (show 2 ≤ C.card by omega).trans (card_le_card sub)

theorem boundary_masks (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let inside (v : V) := decide (v ∈ G.neighborFinset a)
    ∀ u ∈ O,
      (∑ v, if v ∉ O ∧ G.Adj u v ∧ true = inside v then 1 else (0 : ℕ)) =
        (A.filter (fun v => u ∈ outsideMask G O v)).card ∧
      (∑ v, if v ∉ O ∧ G.Adj u v ∧ false = inside v then 1 else (0 : ℕ)) =
        (C.filter (fun v => u ∈ outsideMask G O v)).card := by
  classical
  intro A C O inside u ou
  have outside := Finset.notMem_union.mp (Finset.mem_compl.mp ou)
  have ua : ¬G.Adj u a := fun h => outside.1 ((G.mem_neighborFinset _ _).2 h.symm)
  have ub : ¬G.Adj u b := fun h => outside.2 ((G.mem_neighborFinset _ _).2 h.symm)
  have on (v : V) : inside v = true ↔ v ∈ G.neighborFinset a := by simp [inside]
  have off (v : V) : inside v = false ↔ v ∉ G.neighborFinset a := by simp [inside]
  have cut (v : V) : v ∉ O ↔ v ∈ G.neighborFinset a ∨ v ∈ G.neighborFinset b := by
    simp only [O,mem_compl,not_not,mem_union]
  have mask (v : V) : u ∈ outsideMask G O v ↔ G.Adj u v := by simp [outsideMask,ou,G.adj_comm]
  constructor
  · rw [← Finset.card_filter]
    apply congrArg Finset.card
    ext v
    simp only [mem_filter,mem_univ,true_and,A,mem_erase,mask]
    constructor
    · rintro ⟨_,adj,eq⟩
      exact ⟨⟨fun h => ub (h ▸ adj),(on v).mp eq.symm⟩,adj⟩
    · rintro ⟨⟨_,av⟩,adj⟩
      exact ⟨(cut v).mpr (.inl av),adj,((on v).mpr av).symm⟩
  · rw [← Finset.card_filter]
    apply congrArg Finset.card
    ext v
    simp only [mem_filter,mem_univ,true_and,C,mem_erase,mask]
    constructor
    · rintro ⟨out,adj,eq⟩
      have na := (off v).mp eq.symm
      exact ⟨⟨fun h => ua (h ▸ adj),((cut v).mp out).resolve_left na⟩,adj⟩
    · rintro ⟨⟨_,bv⟩,adj⟩
      have na : v ∉ G.neighborFinset a := fun av =>
        no_triangle tri ab ((G.mem_neighborFinset _ _).1 av) ((G.mem_neighborFinset _ _).1 bv)
      exact ⟨(cut v).mpr (.inr bv),adj,((off v).mpr na).symm⟩

theorem card_opposite (G : SimpleGraph V) {a b : V} (ab : G.Adj a b) :
    ((G.neighborFinset a).erase b).card + 1 = G.degree a := by
  rw [card_erase_add_one ((G.mem_neighborFinset _ _).2 ab),G.card_neighborFinset_eq_degree]

theorem row_sum {X : Type*} (C : Finset X) (m : X → ℕ) (w : ℕ → ℕ) :
    ((C.toList.map m).map w).sum = ∑ x ∈ C, w (m x) := by
  simpa [List.map_map,Function.comp_def] using Finset.sum_map_toList C (fun x => w (m x))

private theorem countP_sum {X : Type*} (l : List X) (p : X → Bool) :
    l.countP p = (l.map (fun x => if p x then 1 else (0 : ℕ))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [List.countP_cons,h,ih,Nat.add_comm]

theorem row_count {X : Type*} (C : Finset X) (m : X → ℕ) (p : ℕ → Bool) :
    (C.toList.map m).countP p = (C.filter (fun x => p (m x))).card := by
  rw [countP_sum,row_sum,Finset.card_filter]

theorem row_filter {X : Type*} (C : Finset X) (m : X → ℕ) (p : ℕ → Bool) :
    ((C.toList.map m).filter p).length = (C.filter (fun x => p (m x))).card := by
  rw [← List.countP_eq_length_filter,row_count]

theorem labelled_mask_card {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (u : V) :
    ((univ : Finset (Fin 5)).filter (fun i => G.Adj u (e i).val)).card =
    (outsideMask G O u).card := by
  classical
  let obj : Fin 5 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : ((univ : Finset (Fin 5)).filter (fun i => G.Adj u (e i).val)).map obj =
      outsideMask G O u := by
    ext v
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨(e i).property,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨hz,hv⟩ := mem_filter.mp h
      obtain ⟨i,ei⟩ := e.surjective (⟨v,hz⟩ : ↥(O : Set V))
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simpa only [ei] using hv⟩,
        show (e i).val = v by rw [ei]⟩
  simpa only [card_map] using congrArg Finset.card eq


noncomputable def labelsMask (G : SimpleGraph V) {O : Finset V}
    (e : Fin 5 ≃ ↥(O : Set V)) (v : V) : Finset (Fin 5) :=
  univ.filter (fun i => G.Adj v (e i).val)

noncomputable def code (G : SimpleGraph V) {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (v : V) :=
  SparseBits.encode (labelsMask G e v)

theorem labelled_disjoint {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (u v : V) :
    Disjoint (labelsMask G e u) (labelsMask G e v) ↔ Disjoint (outsideMask G O u) (outsideMask G O v) := by
  rw [Finset.disjoint_left,Finset.disjoint_left]
  constructor
  · intro h z zu zv
    obtain ⟨hz,uz⟩ := mem_filter.mp zu
    obtain ⟨_,vz⟩ := mem_filter.mp zv
    obtain ⟨i,eq⟩ := e.surjective (⟨z,hz⟩ : ↥(O : Set V))
    exact h (mem_filter.mpr ⟨mem_univ i,by simpa only [eq] using uz⟩)
      (mem_filter.mpr ⟨mem_univ i,by simpa only [eq] using vz⟩)
  · intro h i iu iv
    exact h (mem_filter.mpr ⟨(e i).property,(mem_filter.mp iu).2⟩)
      (mem_filter.mpr ⟨(e i).property,(mem_filter.mp iv).2⟩)

theorem code_disjoint {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (u v : V) :
    (code G e u &&& code G e v == 0) = true ↔ Disjoint (outsideMask G O u) (outsideMask G O v) := by
  exact (SparseBits.mask_disjoint (labelsMask G e u) (labelsMask G e v)).trans (labelled_disjoint e u v)

theorem code_pop {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (v : V) :
    SparseBits.ones (code G e v) = (outsideMask G O v).card :=
  (SparseBits.ones_encode _).trans (labelled_mask_card e v)

theorem code_degree (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b l : V} (ab : G.Adj a b) (al : G.Adj a l) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ e : Fin 5 ≃ ↥(O : Set V),
    let R := (G.neighborFinset b).erase a
    let rs := R.toList.map (code G e)
    G.degree l = 1 + SparseBits.ones (code G e l) +
      rs.countP (fun t => code G e l &&& t == 0) := by
  classical
  intro O e R rs
  have splitCount := mask_degree maximal ab al
  change G.degree l = 1 + (outsideMask G O l).card +
    (R.filter (fun r => Disjoint (outsideMask G O l) (outsideMask G O r))).card at splitCount
  dsimp only [rs]
  rw [code_pop,row_count]
  refine splitCount.trans ?_
  congr 2
  ext r
  simp only [mem_filter,code_disjoint]

theorem grouped_rows {X : Type*} [Fintype X] [DecidableEq X] (C : Finset X) (M : X → Finset (Fin 5))
    (h0 : (C.filter (fun x => 0 ∈ M x)).card = 5)
    (h1 : (C.filter (fun x => 1 ∈ M x)).card = 5) :
    let A := C.filter (fun x => 0 ∈ M x)
    let B := C.filter (fun x => 1 ∈ M x)
    let k := (A ∩ B).card
    let xs := C.toList.map (fun x => SparseBits.encode (M x))
    let m (i : Nat) := (xs.filter fun s => s%4 == i).length
    m 0 = C.card + k - 10 ∧ m 1 = 5-k ∧ m 2 = 5-k ∧ m 3 = k := by
  classical
  intro A B k xs m
  have groups := group_sizes (filter_subset _ _ : A ⊆ C) (filter_subset _ _ : B ⊆ C) h0 h1
  let Xs (i : ℕ) := C.filter (fun x => SparseBits.encode (M x) % 4 == i)
  have count (i : ℕ) : m i = (Xs i).card := row_filter _ _ _
  have e0 : Xs 0 = C \ (A ∪ B) := by
    ext x
    by_cases p : 0 ∈ M x <;> by_cases q : 1 ∈ M x <;>
      simp [Xs,A,B,SparseBits.first_two,p,q]
  have e1 : Xs 1 = A \ B := by
    ext x
    by_cases p : 0 ∈ M x <;> by_cases q : 1 ∈ M x <;>
      simp [Xs,A,B,SparseBits.first_two,p,q]
  have e2 : Xs 2 = B \ A := by
    ext x
    by_cases p : 0 ∈ M x <;> by_cases q : 1 ∈ M x <;>
      simp [Xs,A,B,SparseBits.first_two,p,q]
  have e3 : Xs 3 = A ∩ B := by
    ext x
    by_cases p : 0 ∈ M x <;> by_cases q : 1 ∈ M x <;>
      simp [Xs,A,B,SparseBits.first_two,p,q]
  rw [count,count,count,count,e0,e1,e2,e3]
  exact ⟨groups.1,groups.2.1,groups.2.2,rfl⟩


noncomputable def boundary (G : SimpleGraph V) (O : Finset V) (inside : V → Bool)
    (u : V) (b : Bool) : ℕ :=
  ∑ v, if v ∉ O ∧ G.Adj u v ∧ b = inside v then 1 else 0

theorem induced_degree (G : SimpleGraph V) (O : Finset V) (u : (O : Set V)) :
    (G.induce (O : Set V)).degree u = ∑ v, if v ∈ O ∧ G.Adj u.val v then 1 else (0 : ℕ) := by
  classical
  have mapped := congrArg Finset.card (SimpleGraph.map_neighborFinset_induce (G := G)
    (s := (O : Set V)) u)
  rw [Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree] at mapped
  have eq : G.neighborFinset u.val ∩ (O : Set V).toFinset =
      univ.filter (fun v => v ∈ O ∧ G.Adj u.val v) := by
    ext v
    simp [and_comm]
  calc
    _ = (G.neighborFinset u.val ∩ (O : Set V).toFinset).card := by
      convert mapped using 1 <;> congr <;> apply Subsingleton.elim
    _ = _ := by rw [eq,card_filter]

theorem split_degree (G : SimpleGraph V) (O : Finset V) (inside : V → Bool) (u : (O : Set V)) :
    boundary G O inside u.val true + boundary G O inside u.val false +
      (G.induce (O : Set V)).degree u = G.degree u.val := by
  classical
  rw [induced_degree, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter]
  unfold boundary
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : v ∈ O <;> cases h : inside v <;> simp [hv,h]


theorem labels_bit {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (u : V) (i : Fin 5) :
    (code G e u).testBit i.val = decide (G.Adj (e i).val u) := by
  rw [code,SparseBits.digit]
  simp [labelsMask,G.adj_comm]

theorem column_volume {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (C : Finset V) (i : Fin 5) :
    (((C.toList.map (code G e)).map (fun s => SparseBits.bit s i.val)).sum) =
      (C.filter (fun u => G.Adj (e i).val u)).card := by
  classical
  rw [row_sum,Finset.card_filter]
  apply sum_congr rfl
  intro u _
  simp [SparseBits.bit,labels_bit]

theorem boundary_card (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ u : ↥(O : Set V), G.degree u.val =
      (A.filter (fun v => G.Adj u.val v)).card + (C.filter (fun v => G.Adj u.val v)).card +
        (G.induce (O : Set V)).degree u := by
  classical
  intro A C O u
  let inside (v : V) := decide (v ∈ G.neighborFinset a)
  have h := split_degree G O inside u
  obtain ⟨one,zero⟩ := boundary_masks tri ab u.val u.property
  have m (r : V) : u.val ∈ outsideMask G O r ↔ G.Adj u.val r := by
    simp [outsideMask,u.property,G.adj_comm]
  unfold boundary at h
  change (∑ v, if v ∉ O ∧ G.Adj u.val v ∧ true = inside v then 1 else (0 : ℕ)) =
    (A.filter (fun v => u.val ∈ outsideMask G O v)).card at one
  change (∑ v, if v ∉ O ∧ G.Adj u.val v ∧ false = inside v then 1 else (0 : ℕ)) =
    (C.filter (fun v => u.val ∈ outsideMask G O v)).card at zero
  rw [one,zero] at h
  simpa only [m] using h.symm

def outsideDegree (k i : Nat) :=
  (if k != 0 && (i == 2 || i == 3) then 1 else 0) +
  (if k == 2 && (i == 3 || i == 4) then 1 else 0)

def outsideEdge (k : Nat) (i j : Fin 5) : Bool :=
  (k != 0 && ((i == 2 && j == 3) || (i == 3 && j == 2))) ||
    (k == 2 && ((i == 3 && j == 4) || (i == 4 && j == 3)))

theorem small_graph_degree : ∀ (k : Fin 3) (i : Fin 5),
    ((univ : Finset (Fin 5)).filter fun j => outsideEdge k.val i j).card = outsideDegree k.val i.val := by
  decide +kernel

theorem canonical_outside_degree {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V))
    (k : Nat) (hk : k ≤ 2)
    (adj : ∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j) (i : Fin 5) :
    (G.induce (O : Set V)).degree (e i) = outsideDegree k i.val := by
  classical
  have h : (G.induce (O : Set V)).degree (e i) = (outsideMask G O (e i).val).card := by
    rw [induced_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [outsideMask]
  rw [h,← labelled_mask_card e (e i).val]
  simpa only [adj] using small_graph_degree ⟨k,by omega⟩ i

theorem rows_recover_degree (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ (e : Fin 5 ≃ ↥(O : Set V)) (k : Nat), k ≤ 2 →
    (∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j) → ∀ i : Fin 5,
      G.degree (e i).val = ((A.toList.map (code G e)).map (fun s => SparseBits.bit s i.val)).sum +
        ((C.toList.map (code G e)).map (fun s => SparseBits.bit s i.val)).sum + outsideDegree k i.val := by
  classical
  intro A C O e k hk adj i
  rw [column_volume,column_volume,← canonical_outside_degree e k hk adj i]
  exact boundary_card tri ab (e i)

def rulesFit (k s : ℕ) : Bool :=
  !(k != 0 && s &&& 12 == 12) && !(k == 2 && s &&& 24 == 24)

private theorem finite_fit : ∀ (k : Fin 3) (S : Finset (Fin 5)),
    (k.val ≠ 0 → ¬(2 ∈ S ∧ 3 ∈ S)) → (k.val = 2 → ¬(3 ∈ S ∧ 4 ∈ S)) →
      rulesFit k.val (SparseBits.encode S) = true := by decide +kernel

theorem mask_fits (tri : G.CliqueFree 3) {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V))
    (k : ℕ) (hk : k ≤ 2) (obj : ∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j)
    (u : V) : rulesFit k (code G e u) = true := by
  classical
  apply finite_fit ⟨k,by omega⟩ (labelsMask G e u)
  · intro active ⟨i,j⟩
    have ae : G.Adj (e 2).val (e 3).val := (obj 2 3).2 (by simp [outsideEdge,active])
    exact no_triangle tri (mem_filter.mp i).2 (mem_filter.mp j).2 ae
  · intro active ⟨i,j⟩
    change k = 2 at active
    have ae : G.Adj (e 3).val (e 4).val := (obj 3 4).2 (by simp [outsideEdge,active])
    exact no_triangle tri (mem_filter.mp i).2 (mem_filter.mp j).2 ae

theorem active_first_two (S : Finset (Fin 5)) (active : SparseBits.encode S % 4 ≠ 0) :
    0 ∈ S ∨ 1 ∈ S := by
  rw [SparseBits.first_two] at active
  by_contra! both
  simp [both.1,both.2] at active

theorem common_mark {X : Type*} [DecidableEq X] {C A B : Finset X}
    (a : A ⊆ C) (b : B ⊆ C) (a5 : A.card = 5) (b5 : B.card = 5) (small : C.card ≤ 9) :
    ∃ x ∈ A, x ∈ B := by
  have sub := card_le_card (union_subset a b)
  have count := card_union_add_card_inter A B
  have pos : 0 < (A ∩ B).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  exact ⟨x,(mem_inter.mp hx).1,(mem_inter.mp hx).2⟩

theorem min_column_bound (p q d : Fin 5 → ℕ) (k : ℕ)
    (upper : ∀ i, p i + q i + d i ≤ 10)
    (price : ∀ S : Finset (Fin 5), 22 ≤ k + ∑ i, if i ∈ S then p i else q i) :
    22 ≤ k + ∑ i, min (q i) (10-(q i + d i)) := by
  classical
  let small := (univ : Finset (Fin 5)).filter fun i => p i ≤ q i
  refine (price small).trans (Nat.add_le_add_left (sum_le_sum (fun i _ => ?_)) k)
  have hi := upper i
  by_cases le : p i ≤ q i
  · simp only [small,mem_filter,mem_univ,true_and,le,if_true]
    exact le_min le (by omega)
  · simp only [small,mem_filter,mem_univ,true_and,le,if_false]
    exact le_min (by omega) (by omega)

theorem five_overlap (tri : G.CliqueFree 3)
    (maximal : ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b : V} (ab : G.Adj a b) (minimum : ∀ v, 8 ≤ G.degree v) :
    let A := (G.neighborFinset a).erase b
    let R := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ x y : V, O.card = 5 → A.card ≤ 9 →
    (A.filter fun l => x ∈ outsideMask G O l).card = 5 →
    (A.filter fun l => y ∈ outsideMask G O l).card = 5 →
    (R.filter fun r => x ∈ outsideMask G O r).card = 5 →
    (R.filter fun r => y ∈ outsideMask G O r).card = 5 →
    12 ≤ R.card + ((R.filter fun r => x ∈ outsideMask G O r) ∩
        (R.filter fun r => y ∈ outsideMask G O r)).card := by
  classical
  intro A R O x y five ac ax ay rx ry
  obtain ⟨l,lx,ly⟩ := common_mark (filter_subset _ _) (filter_subset _ _) ax ay ac
  have al := (G.mem_neighborFinset _ _).1 (mem_erase.mp (mem_filter.mp lx).1).2
  have missing := opposite_misses_two ab al ⟨tri,maximal⟩ (minimum l) five
    (mem_filter.mp lx).2 (mem_filter.mp ly).2
  let X := R.filter fun r => x ∈ outsideMask G O r
  let Y := R.filter fun r => y ∈ outsideMask G O r
  have complement : R.filter (fun r => x ∉ outsideMask G O r ∧ y ∉ outsideMask G O r) = R \ (X ∪ Y) := by
    ext r
    by_cases hr : r ∈ R <;> simp [X,Y,hr,not_or]
  apply dual_overlap (filter_subset _ _ : X ⊆ R) (filter_subset _ _ : Y ⊆ R) rx ry
  rwa [← complement]
noncomputable def loss (G : SimpleGraph V) (O : Finset V) (inside f : V → Bool) : ℕ :=
  2*(∑ u, ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ)) +
    (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v ∧ f u = f v then 1 else (0 : ℕ))

theorem loss_reverse {O : Finset V} {p q : V → Bool} (f : V → Bool)
    (swap : ∀ v ∉ O, q v = !(p v)) :
    loss G O q f = loss G O p (fun v => !(f v)) := by
  classical
  have cross (u v : V) :
      (if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = q v then 1 else 0) =
      (if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ (!(f u)) = p v then 1 else 0) := by
    by_cases inside : v ∈ O
    · simp [inside]
    · rw [swap v inside]
      cases h : f u <;> cases g : p v <;> simp [h,g]
  have int (u v : V) : (f u = f v) ↔ (!(f u)) = !(f v) := by simp
  unfold loss
  simp_rw [cross,int]

theorem neighbor_colors (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ v ∉ O, decide (v ∈ G.neighborFinset b) = !(decide (v ∈ G.neighborFinset a)) := by
  classical
  intro O v core
  have either : v ∈ G.neighborFinset a ∨ v ∈ G.neighborFinset b := by
    simpa only [O,mem_compl,not_not,mem_union] using core
  by_cases va : v ∈ G.neighborFinset a
  · have vb : v ∉ G.neighborFinset b := fun bv =>
      no_triangle tri ab ((G.mem_neighborFinset _ _).1 va) ((G.mem_neighborFinset _ _).1 bv)
    simp [va,vb]
  · simp [va,either.resolve_left va]

theorem boundary_reverse {O : Finset V} {p q : V → Bool}
    (swap : ∀ v ∉ O, q v = !(p v)) (u : V) (c : Bool) :
    boundary G O q u c = boundary G O p u (!c) := by
  classical
  unfold boundary
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ O
  · simp [hv]
  · rw [swap v hv]
    cases c <;> cases h : p v <;> simp [h]

theorem orient_degrees {i j : ℕ} (hi : i ≤ 10) (hj : j ≤ 10) (e : i+j=19) :
    (i=9 ∧ j=10) ∨ (j=9 ∧ i=10) := by omega
theorem anchor_volumes (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let inside (v : V) := decide (v ∈ G.neighborFinset a)
    ∀ x : ↥(O : Set V), (G.induce (O : Set V)).degree x = 0 →
    boundary G O inside x.val true = 5 → boundary G O inside x.val false = 5 →
    G.degree x.val = 10 ∧ (A.filter fun v => x.val ∈ outsideMask G O v).card = 5 ∧
      (C.filter fun v => x.val ∈ outsideMask G O v).card = 5 := by
  classical
  intro O A C inside x isolated p q
  have totals := split_degree G O inside x
  obtain ⟨l,r⟩ := boundary_masks tri ab x.val x.property
  change boundary G O inside x.val true = _ at l
  change boundary G O inside x.val false = _ at r
  exact ⟨by omega,l.symm.trans p,r.symm.trans q⟩

theorem encode_mark {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (u : V) (i : Fin 5) :
    i ∈ labelsMask G e u ↔ (e i).val ∈ outsideMask G O u := by
  simp [labelsMask,outsideMask,(e i).property]

theorem active_row_class (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (minimum : ∀ u, 8 ≤ G.degree u)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19) {a b : V} (ab : G.Adj a b) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let R := (G.neighborFinset b).erase a
    ∀ (e : Fin 5 ≃ ↥(O : Set V)),
      (∀ i : Fin 5, i < 2 → G.degree (e i).val = 10 ∧
        (R.filter fun r => (e i).val ∈ outsideMask G O r).card = 5) →
      ∀ l, G.Adj a l → code G e l % 4 ≠ 0 →
        12 ≤ SparseBits.ones (code G e l) + R.card ∧ G.degree l ≤ 9 := by
  classical
  intro O R e marked l al active
  have existsMark : ∃ i : Fin 5, i < 2 ∧ i ∈ labelsMask G e l := by
    rcases active_first_two (labelsMask G e l) active with left | right
    · exact ⟨0,by decide,left⟩
    · exact ⟨1,by decide,right⟩
  obtain ⟨i,hi,li⟩ := existsMark
  have xm := (encode_mark e l i).1 li
  have lr : G.Adj l (e i).val := (mem_filter.mp xm).2
  obtain ⟨ten,five⟩ := marked i hi
  have cap := edge l (e i).val lr
  constructor
  · rw [code_pop]
    exact marked_pop_lower ab al maximal (minimum l) xm five
  · omega

theorem range_group_intersection {X : Type*} [DecidableEq X] {A B : Finset X} (h : A.card = 5) :
    (A ∩ B).card ≤ 5 := (card_le_card inter_subset_left).trans_eq h

theorem encode_range {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (l : V) :
    code G e l ∈ List.range 32 := List.mem_range.mpr (SparseBits.encode_lt _)

theorem in_rows {X : Type*} [DecidableEq X] {C : Finset X} (f : X → ℕ) {n : ℕ}
    (h : n ∈ C.toList.map f) : ∃ x ∈ C, f x = n := by
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  exact ⟨x,Finset.mem_toList.mp hx,eq⟩

end SparseProfile


open Finset SimpleGraph
open scoped Classical

namespace ComponentCharges

def pay {V : Type*} [Fintype V] (p q : V → ℕ) (c : V → Bool) :=
  ∑ v, if c v then p v else q v

theorem pay_complement {V : Type*} [Fintype V] (p q : V → ℕ) (c : V → Bool) :
    pay p q c + pay p q (fun v => !(c v)) = ∑ v, (p v + q v) := by
  unfold pay
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  cases h : c v <;> simp [h,Nat.add_comm]

/-- A connected component with at least one edge costs at most four times its
size under the cheaper of the two global orientations. -/
theorem connected_charge {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (conn : F.Connected)
    (p q : V → ℕ) (c : V → Bool)
    (hdegree : ∀ v, p v + q v + F.degree v ≤ 10)
    (hedge : ∀ v w, F.Adj v w →
      (p v + q v + F.degree v) + (p w + q w + F.degree w) ≤ 19)
    (nontrivial : ∃ u v, F.Adj u v) :
    min (pay p q c) (pay p q fun v => !(c v)) ≤ 4 * Fintype.card V := by
  classical
  let d (v : V) := p v + q v + F.degree v
  obtain ⟨u,v,h⟩ := nontrivial
  have hsum := hedge u v h
  have low : ∃ x, d x ≤ 9 := by
    by_cases hu : d u ≤ 9
    · exact ⟨u,hu⟩
    · exact ⟨v,by change p v + q v + F.degree v ≤ 9; dsimp [d] at hu; omega⟩
  obtain ⟨x,hx⟩ := low
  have eraseCard : ((univ : Finset V).erase x).card + 1 = Fintype.card V := by
    rw [card_erase_add_one (mem_univ x),card_univ]
  have small : (∑ v ∈ univ.erase x, d v) ≤ (univ.erase x).card * 10 := calc
    _ ≤ ∑ _v ∈ univ.erase x, (10 : ℕ) := sum_le_sum fun v _ => hdegree v
    _ = _ := by simp
  have split := sum_erase_add (univ : Finset V) d (mem_univ x)
  have all : (∑ v, d v) + 1 ≤ 10 * Fintype.card V := by omega
  have hand := F.sum_degrees_eq_twice_card_edges
  have tree := conn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← F.edgeFinset_card] at tree
  have totals := pay_complement p q c
  simp only [d,sum_add_distrib] at all
  rw [sum_add_distrib] at totals
  omega


private theorem component_degree {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (C : F.ConnectedComponent) (v : C) :
    C.toSimpleGraph.degree v = F.degree v.val := by
  classical
  rw [← C.toSimpleGraph.card_neighborSet_eq_degree v, ← F.card_neighborSet_eq_degree v.val]
  apply Fintype.card_congr
  exact {
    toFun := fun w => ⟨w.val.val, w.property⟩
    invFun := fun w => ⟨⟨w.val, C.mem_supp_of_adj_mem_supp v.property w.property⟩, w.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

set_option maxHeartbeats 1200000 in
/-- Reverse each connected component separately. Only an isolated vertex
having five neighbors of each boundary color can cost more than four. -/
theorem component_charge {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (p q : V → ℕ) (c : V → Bool)
    (proper : ∀ u v, F.Adj u v → c u ≠ c v)
    (hdegree : ∀ v, p v + q v + F.degree v ≤ 10)
    (hedge : ∀ u v, F.Adj u v →
      (p u + q u + F.degree u) + (p v + q v + F.degree v) ≤ 19) :
    ∃ g : V → Bool, (∀ u v, F.Adj u v → g u ≠ g v) ∧
      pay p q g ≤ 4 * Fintype.card V +
        (univ.filter fun v => F.degree v = 0 ∧ p v = 5 ∧ q v = 5).card := by
  classical
  let : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let budget (v : V) : ℕ := 4 + if F.degree v = 0 ∧ p v = 5 ∧ q v = 5 then 1 else 0
  have deg (C : F.ConnectedComponent) (v : C) := component_degree F C v
  have each (C : F.ConnectedComponent) :
      ∃ f : C → Bool, (∀ u v, C.toSimpleGraph.Adj u v → f u ≠ f v) ∧
        pay (fun v : C => p v) (fun v : C => q v) f ≤ ∑ v : C, budget v := by
    by_cases has : ∃ u v : C, C.toSimpleGraph.Adj u v
    · have bound := connected_charge C.toSimpleGraph C.connected_toSimpleGraph
          (fun v : C => p v) (fun v : C => q v) (fun v : C => c v)
          (fun v => by rw [deg]; exact hdegree v)
          (fun u v huv => by rw [deg, deg]; exact hedge u v huv) has
      have room : 4 * Fintype.card C ≤ ∑ v : C, budget v := calc
        _ = ∑ _v : C, (4 : ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun v _ => Nat.le_add_right _ _
      rcases le_total
          (pay (fun v : C => p v) (fun v : C => q v) (fun v : C => c v))
          (pay (fun v : C => p v) (fun v : C => q v) (fun v : C => !(c v))) with h | h
      · rw [min_eq_left h] at bound
        exact ⟨fun v => c v, fun u v huv => proper u v huv, bound.trans room⟩
      · rw [min_eq_right h] at bound
        exact ⟨fun v => !(c v), fun u v huv => by simpa using proper u v huv, bound.trans room⟩
    · refine ⟨fun v => decide (p v ≤ q v), fun u v huv => (has ⟨u, v, huv⟩).elim, ?_⟩
      unfold pay
      apply sum_le_sum
      intro v _
      have zero : F.degree v.val = 0 := by
        by_contra h
        obtain ⟨w, hvw⟩ := (F.degree_pos_iff_exists_adj v.val).mp (Nat.pos_of_ne_zero h)
        exact has ⟨v, ⟨w, C.mem_supp_of_adj_mem_supp v.property hvw⟩, hvw⟩
      have cap := hdegree v.val
      simp only [budget, zero, true_and, decide_eq_true_eq]
      split_ifs <;> omega
  choose color color_proper color_cost using each
  let g (v : V) := color (F.connectedComponentMk v) ⟨v, rfl⟩
  have restrict (C : F.ConnectedComponent) (v : C) : g v.val = color C v := by
    obtain ⟨v, hv⟩ := v
    change F.connectedComponentMk v = C at hv
    subst C
    rfl
  refine ⟨g, ?_, ?_⟩
  · intro u v huv
    let K := F.connectedComponentMk u
    let x : K := ⟨u, rfl⟩
    let y : K := ⟨v, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm⟩
    change g x.val ≠ g y.val
    rw [restrict K x, restrict K y]
    exact color_proper K x y huv
  · have partition (f : V → ℕ) : (∑ C : F.ConnectedComponent, ∑ v : C, f v.val) = ∑ v, f v :=
      Fintype.sum_fiberwise F.connectedComponentMk f
    calc
      pay p q g = ∑ C : F.ConnectedComponent, ∑ v : C, if g v.val then p v else q v :=
        (partition _).symm
      _ ≤ ∑ C : F.ConnectedComponent, ∑ v : C, budget v := by
        apply sum_le_sum
        intro C _
        simpa only [pay, restrict] using color_cost C
      _ = ∑ v, budget v := partition _
      _ = _ := by simp [budget, sum_add_distrib, Nat.mul_comm]

end ComponentCharges


open Finset SimpleGraph
open scoped Classical

namespace SparseLabels

/-- Assign the first two labels to prescribed distinct vertices. -/
theorem marked_labels {V : Type*} [Fintype V] {x y : V} (ne : x ≠ y)
    (card : Fintype.card V = 5) :
    ∃ e : Fin 5 ≃ V, e 0 = x ∧ e 1 = y := by
  classical
  let l := Fintype.equivFinOfCardEq card
  let f := l.trans (Equiv.swap (l x) 0)
  have fx : f x = 0 := by simp [f]
  have fy : f y ≠ 0 := fun h => ne (f.injective (fx.trans h.symm))
  let g := f.trans (Equiv.swap (f y) 1)
  have gx : g x = 0 := by
    change Equiv.swap (f y) 1 (f x) = 0
    rw [fx, Equiv.swap_apply_of_ne_of_ne (Ne.symm fy) (by decide)]
  have gy : g y = 1 := by simp [g]
  exact ⟨g.symm, (g.symm_apply_eq.mpr gx.symm), (g.symm_apply_eq.mpr gy.symm)⟩

def shapeEdge (kind : Nat) (i j : Fin 5) : Prop :=
  (kind ≠ 0 ∧ ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2))) ∨
  (kind = 2 ∧ ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)))

theorem among_three (F : SimpleGraph (Fin 5)) (i0 : ∀ j, ¬F.Adj 0 j)
    (i1 : ∀ j, ¬F.Adj 1 j) (tri : F.CliqueFree 3) :
    ∃ (kind : Nat) (p : Equiv.Perm (Fin 5)), kind ≤ 2 ∧ p 0 = 0 ∧ p 1 = 1 ∧
      ∀ i j, F.Adj (p i) (p j) ↔ shapeEdge kind i j := by
  classical
  have table (i j : Fin 5) : F.Adj i j ↔
      (F.Adj 2 3 ∧ ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2))) ∨
      (F.Adj 2 4 ∧ ((i=2 ∧ j=4) ∨ (i=4 ∧ j=2))) ∨
      (F.Adj 3 4 ∧ ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3))) := by
    fin_cases i <;> fin_cases j <;> simp [i0,i1,SimpleGraph.adj_comm] <;> aesop
  have blocked (a : F.Adj 2 3) (b : F.Adj 2 4) (c : F.Adj 3 4) : False :=
    tri {2,3,4} (is3Clique_triple_iff.2 ⟨a,b,c⟩)
  by_cases a : F.Adj 2 3 <;> by_cases b : F.Adj 2 4 <;> by_cases c : F.Adj 3 4
  · exact (blocked a b c).elim
  · refine ⟨2,Equiv.swap 2 3,by decide,by decide,by decide,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨2,Equiv.refl _,by decide,rfl,rfl,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨1,Equiv.refl _,by decide,rfl,rfl,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨2,Equiv.swap 3 4,by decide,by decide,by decide,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨1,Equiv.swap 3 4,by decide,by decide,by decide,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨1,Equiv.swap 2 4,by decide,by decide,by decide,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide
  · refine ⟨0,Equiv.refl _,by decide,rfl,rfl,?_⟩
    intro i j
    rw [table]
    fin_cases i <;> fin_cases j <;> simp [a,b,c,shapeEdge] <;> decide

end SparseLabels

namespace SparseProfile
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem charge_subtype (G : SimpleGraph V) (O : Finset V) (inside : V → Bool)
    (g : ↥(O : Set V) → Bool) :
    let f (u : V) := if h : u ∈ O then g ⟨u,h⟩ else false
    (∑ u : (O : Set V), if g u then boundary G O inside u.val true
      else boundary G O inside u.val false) =
    ∑ u, ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ) := by
  classical
  intro f
  let cost (u : V) := if h : u ∈ O then boundary G O inside u (g ⟨u,h⟩) else 0
  have row (u : V) : cost u =
      ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ) := by
    by_cases hu : u ∈ O <;> simp [cost,f,boundary,hu]
  calc
    _ = ∑ u : (O : Set V), cost u.val := by
      apply sum_congr rfl
      intro u _
      cases h : g u <;> simp [cost,u.property,h]
    _ = ∑ u ∈ O, cost u := by exact Finset.sum_coe_sort O cost
    _ = ∑ u, cost u := by
      apply Finset.sum_subset (Finset.subset_univ O)
      intro u _ hu
      simp [cost,hu]
    _ = _ := Finset.sum_congr rfl (fun u _ => row u)

theorem bad_proper_lower (G : SimpleGraph V) (O : Finset V) (inside : V → Bool)
    (bad : ∀ f : V → Bool,
      42 < 2*(∑ u, ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ)) +
        (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v ∧ f u = f v then 1 else (0 : ℕ)))
    (g : ↥(O : Set V) → Bool)
    (proper : ∀ u v, (G.induce (O : Set V)).Adj u v → g u ≠ g v) :
    22 ≤ ∑ u : (O : Set V), if g u then boundary G O inside u.val true else boundary G O inside u.val false := by
  classical
  let f (u : V) := if h : u ∈ O then g ⟨u,h⟩ else false
  have charge := charge_subtype G O inside g
  have zero :
      (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v ∧ f u = f v then 1 else (0 : ℕ)) = 0 := by
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    apply if_neg
    rintro ⟨hu,hv,e,col⟩
    exact proper ⟨u,hu⟩ ⟨v,hv⟩ e (by simpa [f,hu,hv] using col)
  have h := bad f
  rw [zero, Nat.add_zero] at h
  rw [charge]
  change 22 ≤ ∑ u, ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ)
  omega

theorem induced_twice_edges (G : SimpleGraph V) (O : Finset V) :
    2 * (G.induce (O : Set V)).edgeFinset.card =
      ∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ) := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp_rw [induced_degree]
  calc
    _ = ∑ u ∈ O, ∑ v, if v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ) :=
      Finset.sum_coe_sort O (fun u => ∑ v, if v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ))
    _ = ∑ u ∈ O, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro u hu
      simp [hu]
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ O)
      intro u _ hu
      simp [hu]

theorem proper_outside (G : SimpleGraph V) (O : Finset V)
    (small : (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4) :
    ∃ g : ↥(O : Set V) → Bool, ∀ u v, (G.induce (O : Set V)).Adj u v → g u ≠ g v := by
  classical
  have count := induced_twice_edges G O
  have e : (G.induce (O : Set V)).edgeFinset.card ≤ 2 := by omega
  have ac : (G.induce (O : Set V)).IsAcyclic := by
    intro v p hp
    have h1 := hp.three_le_length
    have h2 := hp.isTrail.length_le_card_edgeFinset
    omega
  obtain ⟨c⟩ := ac.colorable_two
  have injective : Function.Injective (fun x : Fin 2 => decide (x=0)) := by
    intro x y eq
    fin_cases x <;> fin_cases y <;> simp_all
  exact ⟨fun u => decide (c u=0),fun _ _ h hc => c.valid h (injective hc)⟩

end SparseProfile

namespace SparseProfile

open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 24)}

theorem order_bad_edge (tri : G.CliqueFree 3) (maxD : ∀ v, G.degree v ≤ 10)
    {a b : Fin 24} (ab : G.Adj a b) (total : G.degree a + G.degree b = 19) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let inside (v : Fin 24) := decide (v ∈ G.neighborFinset a)
    (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4 →
    (∀ f : Fin 24 → Bool, 42 < loss G O inside f) →
    ∃ x y, G.Adj x y ∧ G.degree x = 9 ∧ G.degree y = 10 ∧
      let Q := (G.neighborFinset x ∪ G.neighborFinset y)ᶜ
      let c (v : Fin 24) := decide (v ∈ G.neighborFinset x)
      (∑ u, ∑ v, if u ∈ Q ∧ v ∈ Q ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4 ∧
        (∀ f : Fin 24 → Bool, 42 < loss G Q c f) := by
  classical
  intro O inside small bad
  rcases orient_degrees (maxD a) (maxD b) total with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact ⟨a,b,ab,ha,hb,small,bad⟩
  · refine ⟨b,a,ab.symm,hb,ha,?_⟩
    rw [Finset.union_comm (G.neighborFinset b)]
    refine ⟨small,?_⟩
    intro f
    rw [loss_reverse f (neighbor_colors tri ab)]
    exact bad _

theorem balanced_marks (G : SimpleGraph (Fin 24)) (O : Finset (Fin 24))
    (inside : Fin 24 → Bool) (size : O.card = 5) (upper : ∀ u, G.degree u ≤ 10)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19)
    (small : (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4)
    (bad : ∀ f : Fin 24 → Bool, 42 < loss G O inside f) :
    2 ≤ ((univ : Finset ↥(O : Set (Fin 24))).filter fun u =>
      (G.induce (O : Set (Fin 24))).degree u = 0 ∧
      boundary G O inside u.val true = 5 ∧ boundary G O inside u.val false = 5).card := by
  classical
  let F := G.induce (O : Set (Fin 24))
  let p (u : ↥(O : Set (Fin 24))) := boundary G O inside u.val true
  let q (u : ↥(O : Set (Fin 24))) := boundary G O inside u.val false
  have split (u : ↥(O : Set (Fin 24))) : p u + q u + F.degree u = G.degree u.val :=
    split_degree G O inside u
  obtain ⟨c, proper⟩ := proper_outside G O small
  obtain ⟨g,hg,room⟩ := ComponentCharges.component_charge F p q c proper
    (fun v => (split v).trans_le (upper v.val))
    (fun u v h => by rw [split,split]; exact edge u.val v.val h)
  have floor : 22 ≤ ComponentCharges.pay p q g := bad_proper_lower G O inside bad g hg
  have num : Fintype.card ↥(O : Set (Fin 24)) = 5 := by simpa using size
  rw [num] at room
  change 2 ≤ ((univ : Finset ↥(O : Set (Fin 24))).filter
    fun v => F.degree v = 0 ∧ p v = 5 ∧ q v = 5).card
  omega

/-- Orient the chosen edge, then label the five outside vertices so that
the first two are balanced isolates and the last three have canonical shape. -/
theorem balanced_labels (tri : G.CliqueFree 3) (upper : ∀ u, G.degree u ≤ 10)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19)
    {a b : Fin 24} (ab : G.Adj a b) (nine : G.degree a = 9) (ten : G.degree b = 10) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let inside (v : Fin 24) := decide (v ∈ G.neighborFinset a)
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4 →
    (∀ f : Fin 24 → Bool, 42 < loss G O inside f) →
    ∃ (k : ℕ) (e : Fin 5 ≃ ↥(O : Set (Fin 24))), k ≤ 2 ∧
      (∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j) ∧
      (∀ i : Fin 5, i < 2 → G.degree (e i).val = 10 ∧
        (A.filter fun v => (e i).val ∈ outsideMask G O v).card = 5 ∧
        (C.filter fun v => (e i).val ∈ outsideMask G O v).card = 5) := by
  classical
  intro O inside A C small bad
  let F := G.induce (O : Set (Fin 24))
  let B (u : ↥(O : Set (Fin 24))) := F.degree u = 0 ∧
    boundary G O inside u.val true = 5 ∧ boundary G O inside u.val false = 5
  have ds : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro v av bv
    exact no_triangle tri ab ((G.mem_neighborFinset _ _).1 av) ((G.mem_neighborFinset _ _).1 bv)
  have count : O.card = 5 := by
    rw [show O = (G.neighborFinset a ∪ G.neighborFinset b)ᶜ from rfl,Finset.card_compl,
      card_union_of_disjoint ds,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,nine,ten]
    decide
  have many := balanced_marks G O inside count upper edge small bad
  obtain ⟨x,hx,y,hy,ne⟩ := (Finset.one_lt_card.mp
    (show 1 < ((univ : Finset ↥(O : Set (Fin 24))).filter B).card from many))
  have bx : B x := (mem_filter.mp hx).2
  have by' : B y := (mem_filter.mp hy).2
  have oc : Fintype.card ↥(O : Set (Fin 24)) = 5 := by simpa using count
  obtain ⟨e,ex,ey⟩ := SparseLabels.marked_labels ne oc
  let v : Fin 5 ↪ Fin 24 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let L := G.comap v
  have isolated (i : Fin 5) (h : B (e i)) (j : Fin 5) : ¬L.Adj i j := by
    intro adj
    have eadj : F.Adj (e i) (e j) := adj
    have pos := (F.degree_pos_iff_exists_adj (e i)).2 ⟨e j,eadj⟩
    exact (Nat.ne_of_gt pos) h.1
  have ltri : L.CliqueFree 3 := SimpleGraph.CliqueFree.comap
    (SimpleGraph.Embedding.comap v G).isContained tri
  obtain ⟨k,p,hk,p0,p1,pat⟩ := SparseLabels.among_three L
    (fun j => isolated 0 (by simpa only [ex] using bx) j)
    (fun j => isolated 1 (by simpa only [ey] using by') j) ltri
  let E := p.trans e
  refine ⟨k,E,hk,?_,?_⟩
  · intro i j
    change L.Adj (p i) (p j) ↔ outsideEdge k i j = true
    rw [pat]
    simp only [outsideEdge,SparseLabels.shapeEdge,Bool.or_eq_true,Bool.and_eq_true,
      bne_iff_ne,beq_iff_eq]
  · intro i hi
    have marked : B (E i) := by
      have alt : i = 0 ∨ i = 1 := by omega
      rcases alt with rfl | rfl
      · change B (e (p 0))
        simpa only [p0,ex] using bx
      · change B (e (p 1))
        simpa only [p1,ey] using by'
    exact anchor_volumes tri ab (E i) marked.1 marked.2.1 marked.2.2

end SparseProfile


open Finset SimpleGraph

namespace SparseCuts

def bit (s i : ℕ) : ℕ := if s.testBit i then 1 else 0
def pop (s : ℕ) : ℕ := bit s 0 + bit s 1 + bit s 2 + bit s 3 + bit s 4
def total (w : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map w).sum
def digits : List ℕ := [0,1,2,3,4]
def same (k t : ℕ) : ℕ :=
  (if k != 0 && bit t 2 == bit t 3 then 1 else 0) +
  (if k == 2 && bit t 3 == bit t 4 then 1 else 0)
def shape (k : ℕ) (i j : Fin 5) : Prop :=
  (k ≠ 0 ∧ ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2))) ∨
  (k = 2 ∧ ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)))

instance (k : ℕ) (i j : Fin 5) : Decidable (shape k i j) := by unfold shape; infer_instance

set_option maxHeartbeats 1600000 in
private theorem shape_count : ∀ k : Fin 3, ∀ t : Fin 32,
    (∑ i : Fin 5, ∑ j : Fin 5, if shape k.val i j ∧
      t.val.testBit i.val = t.val.testBit j.val then 1 else (0 : ℕ)) = 2*same k.val t.val := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem overlap : ∀ s t : Fin 32, pop (s.val &&& t.val) =
    ∑ i : Fin 5, if t.val.testBit i.val then bit s.val i.val else 0 := by decide +kernel

private theorem digit_sum (f : ℕ → ℕ) : total f digits = ∑ i : Fin 5, f i.val := by
  simp [total,digits,Fin.sum_univ_succ,Nat.add_assoc]

theorem left_sum (L : List ℕ) (valid : ∀ s ∈ L, s < 32) (t : Fin 32) :
    total (fun s => pop (s &&& t.val)) L =
      ∑ i : Fin 5, if t.val.testBit i.val then total (fun s => bit s i.val) L else 0 := by
  induction L with
  | nil => simp [total]
  | cons s L ih =>
    have hs := valid s (by simp)
    have tail := ih (fun a ha => valid a (by simp [ha]))
    change pop (s &&& t.val) + total (fun a => pop (a &&& t.val)) L = _
    rw [show pop (s &&& t.val) = _ from overlap ⟨s,hs⟩ t,tail,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : t.val.testBit i.val <;> simp [h,total]

private theorem pop_bound (s : ℕ) : pop s ≤ 5 := by
  have term (i : ℕ) : bit s i ≤ 1 := by unfold bit; split <;> omega
  unfold pop
  have h0 := term 0
  have h1 := term 1
  have h2 := term 2
  have h3 := term 3
  have h4 := term 4
  omega

private theorem total_bound (L : List ℕ) (t : ℕ) :
    total (fun s => pop (s &&& t)) L ≤ 5*L.length := by
  induction L with
  | nil => simp [total]
  | cons s L ih =>
    change pop (s &&& t) + total (fun x => pop (x &&& t)) L ≤ 5*(L.length+1)
    have := pop_bound (s &&& t)
    omega

variable {V : Type*} [Fintype V] [DecidableEq V]

def paint (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V)) (t : ℕ) (u : V) : Bool :=
  if hu : u ∈ O then t.testBit (e.symm ⟨u,hu⟩).val else false

private theorem labeled_sum (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V)) (f : V → ℕ) :
    (∑ u, if u ∈ O then f u else 0) = ∑ i, f (e i).val := by
  calc _ = ∑ u ∈ O, f u := by rw [← Finset.sum_filter]; simp
       _ = ∑ u : ↥(O : Set V), f u.val := (Finset.sum_coe_sort O f).symm
       _ = ∑ i : Fin 5, f (e i).val := (Equiv.sum_comp e (fun u => f u.val)).symm

open scoped Classical

theorem internal_cost (G : SimpleGraph V) (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V))
    (k : ℕ) (hk : k ≤ 2) (pat : ∀ i j, G.Adj (e i).val (e j).val ↔ shape k i j) (t : Fin 32) :
    (∑ u, ∑ v, if u∈O ∧ v∈O ∧ G.Adj u v ∧ paint O e t.val u = paint O e t.val v then 1 else (0:ℕ))
      = 2*same k t.val := by
  classical
  let edge (u v : V) := if G.Adj u v ∧ paint O e t.val u = paint O e t.val v then 1 else (0:ℕ)
  calc _ = ∑ u, if u∈O then ∑ v, if v∈O then edge u v else 0 else 0 := by
             apply sum_congr rfl
             intro u _
             by_cases hu : u∈O
             · rw [if_pos hu]
               apply sum_congr rfl
               intro v _
               by_cases hv : v∈O <;> simp [hu,hv,edge]
             · simp [hu]
       _ = ∑ i : Fin 5, ∑ j : Fin 5, if shape k i j ∧
             t.val.testBit i.val = t.val.testBit j.val then 1 else 0 := by
             rw [labeled_sum O e]
             apply sum_congr rfl
             intro i _
             rw [labeled_sum O e]
             apply sum_congr rfl
             intro j _
             simp [edge,pat,paint,(e i).property,(e j).property]
       _ = 2*same k t.val := shape_count ⟨k,by omega⟩ t

noncomputable def sideCount (G : SimpleGraph V) (O : Finset V) (inside : V → Bool) (u : V) (side : Bool) : ℕ :=
  ∑ v, if v∉O ∧ G.Adj u v ∧ side = inside v then 1 else 0

theorem boundary_cost (G : SimpleGraph V) (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V))
    (inside : V → Bool) (t : Fin 32) :
    (∑ u, ∑ v, if u∈O ∧ v∉O ∧ G.Adj u v ∧ paint O e t.val u = inside v then 1 else (0:ℕ)) =
    ∑ i, if t.val.testBit i.val then sideCount G O inside (e i).val true
                              else sideCount G O inside (e i).val false := by
  classical
  calc _ = ∑ u, if u∈O then sideCount G O inside u (paint O e t.val u) else 0 := by
             apply sum_congr rfl
             intro u _
             by_cases hu : u∈O <;> simp [hu,sideCount]
       _ = _ := by
             rw [labeled_sum O e]
             apply sum_congr rfl
             intro i _
             cases h : t.val.testBit i.val <;> simp [paint,(e i).property,h]

theorem row_cost (G : SimpleGraph V) (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V))
    (inside : V → Bool) (k : ℕ) (hk : k ≤ 2) (pat : ∀ i j, G.Adj (e i).val (e j).val ↔ shape k i j)
    (L R : List ℕ) (valid : ∀ s ∈ L, s < 32)
    (lc : ∀ i, sideCount G O inside (e i).val true = total (fun s => bit s i.val) L)
    (rc : ∀ i, sideCount G O inside (e i).val false = total (fun s => bit s i.val) R)
    (t : Fin 32) :
    2*(∑ u, ∑ v, if u∈O ∧ v∉O ∧ G.Adj u v ∧ paint O e t.val u = inside v then 1 else (0:ℕ)) +
      (∑ u, ∑ v, if u∈O ∧ v∈O ∧ G.Adj u v ∧ paint O e t.val u = paint O e t.val v then 1 else (0:ℕ)) =
    2*(total (fun s => pop (s &&& t.val)) L +
        total (fun i => if t.val.testBit i then 0 else total (fun s => bit s i) R) digits + same k t.val) := by
  classical
  rw [boundary_cost G O e inside t,internal_cost G O e k hk pat t]
  have split : (∑ i, if t.val.testBit i.val then sideCount G O inside (e i).val true
                             else sideCount G O inside (e i).val false) =
      total (fun s => pop (s &&& t.val)) L +
        total (fun i => if t.val.testBit i then 0 else total (fun s => bit s i) R) digits := by
    rw [left_sum L valid t,digit_sum,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases h : t.val.testBit i.val <;> simp [h,lc,rc]
  rw [split]
  omega

theorem mask_row (G : SimpleGraph V) (O : Finset V) (e : Fin 5 ≃ ↥(O : Set V))
    (inside : V → Bool) (k : ℕ) (hk : k ≤ 2) (pat : ∀ i j, G.Adj (e i).val (e j).val ↔ shape k i j)
    (L R : List ℕ) (valid : ∀ s ∈ L, s < 32) (size : L.length ≤ 20)
    (lc : ∀ i, sideCount G O inside (e i).val true = total (fun s => bit s i.val) L)
    (rc : ∀ i, sideCount G O inside (e i).val false = total (fun s => bit s i.val) R)
    (bad : ∀ f : V → Bool, 42 < 2*(∑ u, ∑ v,
      if u∈O ∧ v∉O ∧ G.Adj u v ∧ f u = inside v then 1 else (0:ℕ)) +
      (∑ u, ∑ v, if u∈O ∧ v∈O ∧ G.Adj u v ∧ f u=f v then 1 else (0:ℕ)))
    (t : Fin 32) :
    22-(same k t.val + total (fun i => if t.val.testBit i then 0 else total (fun s => bit s i) R) digits)
        ≤ total (fun s => pop (s &&& t.val)) L ∧ total (fun s => pop (s &&& t.val)) L ≤ 100 := by
  classical
  have cost := bad (paint O e t.val)
  rw [row_cost G O e inside k hk pat L R valid lc rc t] at cost
  have high := total_bound L t.val
  omega

/-- Convert the cardinality in `boundary_masks` to a digit sum of the actual
encoded list. The hypothesis is the digit identity for each labeled mask. -/
theorem encoded_count {X : Type*} (A : Finset X) (m : X → ℕ) (P : X → Prop)
    [DecidablePred P] (i : Fin 5) (digit : ∀ v ∈ A, (m v).testBit i.val = decide (P v)) :
    total (fun s => bit s i.val) (A.toList.map m) = (A.filter P).card := by
  classical
  calc _ = ∑ v ∈ A, bit (m v) i.val := by
             simpa [total,List.map_map,Function.comp_def] using
               Finset.sum_map_toList A (fun v => bit (m v) i.val)
       _ = _ := by
             rw [Finset.card_filter]
             apply sum_congr rfl
             intro v hv
             by_cases h : P v <;> simp [bit,digit v hv,h]

/-- The `List.range 32` block in the profile predicate, with precisely the
published lower and upper bounds. -/
theorem constraint_block (k : ℕ) (L R : List ℕ)
    (rows : ∀ t : Fin 32,
      22-(same k t.val + total (fun i => if t.val.testBit i then 0 else total (fun s => bit s i) R) digits)
          ≤ total (fun s => pop (s &&& t.val)) L ∧ total (fun s => pop (s &&& t.val)) L ≤ 100) :
    ∀ B ∈ ((List.range 32).map (fun t =>
      ((fun s => pop (s &&& t)), 22-(same k t + total (fun i => if t.testBit i then 0
        else total (fun s => bit s i) R) digits), 100)) : List ((ℕ → ℕ) × ℕ × ℕ)),
      B.2.1 ≤ total B.1 L ∧ total B.1 L ≤ B.2.2 := by
  intro B hB
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hB
  exact rows ⟨t,List.mem_range.mp ht⟩

end SparseCuts


open Finset

namespace SparseMinimum

def bit (s i : ℕ) : ℕ := if s.testBit i then 1 else 0
def pop (s : ℕ) : ℕ := bit s 0 + bit s 1 + bit s 2 + bit s 3 + bit s 4
def total (w : ℕ → ℕ) (xs : List ℕ) : ℕ := (xs.map w).sum
def digits : List ℕ := [0,1,2,3,4]
def same (k t : ℕ) : ℕ :=
  (if k != 0 && bit t 2 == bit t 3 then 1 else 0) +
  (if k == 2 && bit t 3 == bit t 4 then 1 else 0)
def outsideDegree (k i : ℕ) : ℕ :=
  (if k != 0 && (i == 2 || i == 3) then 1 else 0) +
  (if k == 2 && (i == 3 || i == 4) then 1 else 0)

private def word (c : Fin 5 → Bool) : ℕ :=
  (if c 0 then 1 else 0) + (if c 1 then 2 else 0) + (if c 2 then 4 else 0) +
  (if c 3 then 8 else 0) + (if c 4 then 16 else 0)

private theorem word_bound : ∀ c : Fin 5 → Bool, word c < 32 := by decide +kernel

private theorem word_digits : ∀ (c : Fin 5 → Bool) (i : Fin 5),
    (word c).testBit i.val = c i := by decide +kernel

private theorem internal_le : ∀ (k : Fin 3) (t : Fin 32), same k.val t.val ≤ k.val := by decide +kernel

private theorem digit_sum (f : ℕ → ℕ) : total f digits = ∑ i : Fin 5, f i.val := by
  simp [total,digits,Fin.sum_univ_succ,Nat.add_assoc]

/-- Color each outside vertex according to the cheaper of its two boundary
counts. All internal monochromatic edges together cost at most k. -/
theorem cut_minimum (k : ℕ) (hk : k ≤ 2) (p q : ℕ → ℕ)
    (rows : ∀ t : Fin 32, 22 ≤ same k t.val +
      total (fun i => if t.val.testBit i then p i else q i) digits) :
    22 ≤ k + total (fun i => min (p i) (q i)) digits := by
  let c (i : Fin 5) := decide (p i.val ≤ q i.val)
  let t : Fin 32 := ⟨word c,word_bound c⟩
  have eq : total (fun i => if t.val.testBit i then p i else q i) digits =
      total (fun i => min (p i) (q i)) digits := by
    rw [digit_sum,digit_sum]
    apply sum_congr rfl
    intro i _
    change (if (word c).testBit i.val then p i.val else q i.val) = _
    rw [word_digits]
    by_cases h : p i.val ≤ q i.val
    · simp [c,h,min_eq_left h]
    · simp [c,h,min_eq_right (by omega : q i.val ≤ p i.val)]
  have lower := rows t
  rw [eq] at lower
  exact lower.trans (Nat.add_le_add_right (internal_le ⟨k,by omega⟩ t) _)

/-- Convert the lower bounds in `SparseCuts.mask_row` into the `possibleRight`
Boolean clause. `left_sum` is the bit identity `SparseCuts.left_sum L valid`.
The degree hypothesis is the actual upper bound of ten at each of the five
outside vertices. -/
theorem possibleRight (k : ℕ) (hk : k ≤ 2) (L R : List ℕ)
    (left_sum : ∀ t : Fin 32, total (fun s => pop (s &&& t.val)) L =
      ∑ i : Fin 5, if t.val.testBit i.val then total (fun s => bit s i.val) L else 0)
    (rows : ∀ t : Fin 32,
      22-(same k t.val + total (fun i => if t.val.testBit i then 0 else total (fun s => bit s i) R) digits)
        ≤ total (fun s => pop (s &&& t.val)) L)
    (degree : ∀ i : Fin 5, total (fun s => bit s i.val) L + total (fun s => bit s i.val) R +
        outsideDegree k i.val ≤ 10) :
    decide (22 ≤ k + total (fun i => min (total (fun s => bit s i) R)
      (10-(total (fun s => bit s i) R + outsideDegree k i))) digits) = true := by
  let p (i : ℕ) := total (fun s => bit s i) L
  let q (i : ℕ) := total (fun s => bit s i) R
  have row (t : Fin 32) : 22 ≤ same k t.val + total (fun i => if t.val.testBit i then p i else q i) digits := by
    have lower := rows t
    rw [left_sum t,digit_sum] at lower
    rw [digit_sum]
    have split : (∑ i : Fin 5, if t.val.testBit i.val then p i.val else q i.val) =
        (∑ i : Fin 5, if t.val.testBit i.val then p i.val else 0) +
        (∑ i : Fin 5, if t.val.testBit i.val then 0 else q i.val) := by
      rw [← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro i _
      cases t.val.testBit i.val <;> simp
    rw [split]
    change 22 - (same k t.val + ∑ i : Fin 5, if t.val.testBit i.val then 0 else q i.val) ≤
      ∑ i : Fin 5, if t.val.testBit i.val then p i.val else 0 at lower
    omega
  have best := cut_minimum k hk p q row
  have weaken : total (fun i => min (p i) (q i)) digits ≤
      total (fun i => min (q i) (10-(q i+outsideDegree k i))) digits := by
    rw [digit_sum,digit_sum]
    apply Finset.sum_le_sum
    intro i _
    have d : p i.val + q i.val + outsideDegree k i.val ≤ 10 := degree i
    exact le_min (min_le_right _ _) ((min_le_left _ _).trans (by omega))
  apply decide_eq_true
  exact best.trans (Nat.add_le_add_left weaken k)

end SparseMinimum

namespace SparseProfile

open Finset SimpleGraph
open scoped Classical

def mass (L : List ℕ) (w : ℕ → ℕ) := (L.map w).sum
def digit (s i : ℕ) := (s.testBit i).toNat
def weight (s : ℕ) := mass (List.range 5) (digit s)
def rowsAt (L : List ℕ) (i : ℕ) := mass L (fun s => digit s i)
def otherCount (L : List ℕ) (s : ℕ) := L.countP (fun t => s &&& t == 0)
def rowDeg (L : List ℕ) (s : ℕ) := 1 + weight s + otherCount L s
def maskValid (k s : ℕ) := s<32 ∧ (k=0 ∨ s &&& 12≠12) ∧ (k≠2 ∨ s &&& 24≠24)
def extra (k i : ℕ) := (if k>0 ∧ (i=2 ∨ i=3) then 1 else 0)+(if k=2 ∧ (i=3 ∨ i=4) then 1 else 0)
def bins (X : List ℕ) (j : ℕ) := X.countP (fun s => s%4==j)
def grouped (X : List ℕ) (m z : ℕ) := bins X 0=m+z-10 ∧ bins X 1=5-z ∧ bins X 2=5-z ∧ bins X 3=z
def cost (k t : ℕ) :=
  (if k>0 ∧ digit t 2=digit t 3 then 1 else 0)+(if k=2 ∧ digit t 3=digit t 4 then 1 else 0)

theorem digit_eq (s i : ℕ) : digit s i = SparseBits.bit s i := by
  unfold digit SparseBits.bit
  cases s.testBit i <;> rfl

theorem weight_eq (s : ℕ) : weight s = SparseBits.ones s := by
  change (digit s 0 + (digit s 1 + (digit s 2 + (digit s 3 + (digit s 4 + 0))))) = _
  simp only [digit_eq,SparseBits.ones,Nat.add_zero,Nat.add_assoc]

theorem rowsAt_eq (L : List ℕ) (i : ℕ) :
    rowsAt L i = SparseCuts.total (fun s => SparseCuts.bit s i) L := by
  unfold rowsAt mass
  simp_rw [digit_eq]
  rfl

theorem extra_eq (k i : ℕ) : extra k i = outsideDegree k i := by
  simp only [extra,outsideDegree,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  simp only [Nat.pos_iff_ne_zero,gt_iff_lt]

theorem cost_eq (k t : ℕ) : cost k t = SparseCuts.same k t := by
  simp only [cost,SparseCuts.same,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,gt_iff_lt,
    Nat.pos_iff_ne_zero,digit_eq]
  rfl

theorem grouping {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (C : Finset V)
    (h0 : (C.filter (fun x => (e 0).val ∈ outsideMask G O x)).card = 5)
    (h1 : (C.filter (fun x => (e 1).val ∈ outsideMask G O x)).card = 5) :
    grouped (C.toList.map (code G e)) C.card
      ((C.filter (fun x => (e 0).val ∈ outsideMask G O x)) ∩
        (C.filter (fun x => (e 1).val ∈ outsideMask G O x))).card := by
  classical
  have eq (i : Fin 5) : C.filter (fun x => i ∈ labelsMask G e x) =
      C.filter (fun x => (e i).val ∈ outsideMask G O x) := by
    ext x
    simp only [mem_filter,encode_mark]
  have h := grouped_rows C (labelsMask G e) (by rw [eq]; exact h0) (by rw [eq]; exact h1)
  dsimp only at h
  rw [eq,eq] at h
  simp only [grouped,bins,List.countP_eq_length_filter]
  exact h

theorem valid_all {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (tri : G.CliqueFree 3) {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V))
    (k : ℕ) (hk : k ≤ 2) (obj : ∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j)
    (u : V) : maskValid k (code G e u) := by
  have fit := mask_fits tri e k hk obj u
  unfold maskValid
  refine ⟨SparseBits.encode_lt _,?_⟩
  simp [rulesFit] at fit
  exact fit

theorem cut_to_rows (k : ℕ) (L R : List ℕ)
    (h : ∀ t : Fin 32, 22-(SparseCuts.same k t.val +
      SparseCuts.total (fun i => if t.val.testBit i then 0 else SparseCuts.total
        (fun s => SparseCuts.bit s i) R) SparseCuts.digits) ≤
          SparseCuts.total (fun s => SparseCuts.pop (s &&& t.val)) L) :
    ∀ t ∈ List.range 32, 22 ≤ cost k t +
      mass (List.range 5) (fun i => if t.testBit i then 0 else rowsAt R i) +
      mass L (fun s => weight (s &&& t)) := by
  intro t ht
  have tt := h ⟨t,List.mem_range.mp ht⟩
  simp_rw [cost_eq,rowsAt_eq,weight_eq]
  change 22 ≤ SparseCuts.same k t + SparseCuts.total
    (fun i => if t.testBit i then 0 else SparseCuts.total (fun s => SparseCuts.bit s i) R)
      SparseCuts.digits + SparseCuts.total (fun s => SparseCuts.pop (s &&& t)) L
  exact Nat.sub_le_iff_le_add'.mp tt

theorem column_cost (k : ℕ) (L R : List ℕ) (hk : k ≤ 2) (valid : ∀ s ∈ L, s < 32)
    (upper : ∀ i : Fin 5, rowsAt L i.val + rowsAt R i.val + extra k i.val ≤ 10)
    (h : ∀ t : Fin 32, 22-(SparseCuts.same k t.val +
      SparseCuts.total (fun i => if t.val.testBit i then 0 else SparseCuts.total
        (fun s => SparseCuts.bit s i) R) SparseCuts.digits) ≤
          SparseCuts.total (fun s => SparseCuts.pop (s &&& t.val)) L) :
    22 ≤ k + mass (List.range 5) (fun i => min (rowsAt R i) (10-(rowsAt R i+extra k i))) := by
  simp_rw [rowsAt_eq,extra_eq] at upper ⊢
  exact of_decide_eq_true (SparseMinimum.possibleRight k hk L R (SparseCuts.left_sum L valid) h upper)

end SparseProfile


open Finset SimpleGraph
open scoped Classical

namespace SparseProfile

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def outsideEdges (I : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∉ I)

private theorem independent_incidence_disjoint (I : Finset V)
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (I : Set V).PairwiseDisjoint (fun v => G.incidenceFinset v) := by
  classical
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro e hea heb
  have ha' : e ∈ G.edgeFinset ∧ a ∈ e := by
    simpa only [G.incidenceFinset_eq_filter,mem_filter] using hea
  have hb' : e ∈ G.edgeFinset ∧ b ∈ e := by
    simpa only [G.incidenceFinset_eq_filter,mem_filter] using heb
  obtain ⟨edge,ae⟩ := ha'
  have be := hb'.2
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := G.mem_edgeFinset.mp edge
    rcases Sym2.mem_iff.mp ae with h | h <;> rcases Sym2.mem_iff.mp be with q | q
    · exact hab (h.trans q.symm)
    · exact hi a ha b hb (by simpa only [h,q] using hxy)
    · exact hi a ha b hb (by simpa only [h,q] using hxy.symm)
    · exact hab (h.trans q.symm)

theorem outsideEdges_add_degree_sum (I : Finset V)
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (outsideEdges G I).card + (∑ u ∈ I, G.degree u) = G.edgeFinset.card := by
  classical
  let E := I.biUnion (fun v => G.incidenceFinset v)
  have he : E ⊆ G.edgeFinset := by
    intro e h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    exact G.incidenceFinset_subset v hv
  have hE : E.card = ∑ u ∈ I, G.degree u := by
    change (I.biUnion (fun v => G.incidenceFinset v)).card = _
    rw [card_biUnion (independent_incidence_disjoint G I hi)]
    simp
  have hkeep : outsideEdges G I = G.edgeFinset \ E := by
    ext e
    simp only [outsideEdges, mem_filter, mem_sdiff, E, mem_biUnion,
      G.incidenceFinset_eq_filter]
    constructor
    · rintro ⟨he,h⟩
      refine ⟨he,?_⟩
      rintro ⟨v,hv,_,ev⟩
      exact h v ev hv
    · rintro ⟨he,h⟩
      exact ⟨he,fun v ev hv => h ⟨v,hv,he,ev⟩⟩
  rw [hkeep,← hE]
  exact card_sdiff_add_card_eq_card he

theorem outsideEdges_eq_edge_count_sub (I : Finset V)
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (outsideEdges G I).card = G.edgeFinset.card - ∑ u ∈ I, G.degree u := by
  have := outsideEdges_add_degree_sum G I hi
  omega

theorem independent_volume_lower (I : Finset V) (b : ℕ)
    (hi : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hvol : (∑ u ∈ I, G.degree u) + b ≤ G.edgeFinset.card) :
    b ≤ (outsideEdges G I).card := by
  have := outsideEdges_add_degree_sum G I hi
  omega

/-- Count a graph induced by two independent classes by summing the rows of
the bipartite adjacency matrix. -/
theorem outsideEdges_eq_bipartite_sum (I L R : Finset V)
    (cover : ∀ v, v ∉ I ↔ v ∈ L ∨ v ∈ R)
    (disj : Disjoint L R)
    (indL : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v)
    (indR : ∀ u ∈ R, ∀ v ∈ R, ¬G.Adj u v) :
    (outsideEdges G I).card = ∑ u ∈ L, (G.neighborFinset u ∩ R).card := by
  classical
  let row (u : V) := (G.neighborFinset u ∩ R).image (fun v => s(u,v))
  have hr (u : V) : (row u).card = (G.neighborFinset u ∩ R).card := by
    apply Finset.card_image_of_injective
    exact fun x y he => by
      rcases Sym2.eq_iff.mp he with h | h
      · exact h.2
      · exact h.2.trans h.1
  have coverRows : outsideEdges G I = L.biUnion row := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · intro he
        obtain ⟨edge,keep⟩ := mem_filter.mp he
        have xy : G.Adj x y := G.mem_edgeFinset.mp edge
        have hx := (cover x).mp (keep x (Sym2.mem_mk_left _ _))
        have hy := (cover y).mp (keep y (Sym2.mem_mk_right _ _))
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (indL x hx y hy xy).elim
        · exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_inter.mpr
            ⟨(G.mem_neighborFinset x y).mpr xy,hy⟩,rfl⟩⟩
        · exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,mem_inter.mpr
            ⟨(G.mem_neighborFinset y x).mpr xy.symm,hx⟩,Sym2.eq_swap⟩⟩
        · exact (indR x hx y hy xy).elim
      · intro h
        obtain ⟨l,hl,th⟩ := mem_biUnion.mp h
        obtain ⟨r,hr,he⟩ := mem_image.mp th
        rw [←he]
        obtain ⟨ha,hr⟩ := mem_inter.mp hr
        refine mem_filter.mpr ⟨G.mem_edgeFinset.mpr ((G.mem_neighborFinset l r).mp ha),?_⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact (cover _).mpr (Or.inl hl)
        · exact (cover _).mpr (Or.inr hr)
  have hdis : (L : Set V).PairwiseDisjoint row := by
    intro u hu v hv hne
    apply Finset.disjoint_left.mpr
    intro e eu ev
    obtain ⟨x,hx,xe⟩ := mem_image.mp eu
    obtain ⟨y,hy,ye⟩ := mem_image.mp ev
    rcases Sym2.eq_iff.mp (xe.trans ye.symm) with h | h
    · exact hne h.1
    · exact (Finset.disjoint_left.mp disj hu) (by simpa only [h.1] using (mem_inter.mp hy).2)
  rw [coverRows,card_biUnion hdis]
  exact sum_congr rfl (fun u _ => hr u)

/-- Removing all outsiders, the endpoint b, and the zero-mask left vertices
leaves one edge to a and one edge per compatible right vertex in each row. -/
theorem outside_zero_count (I P R : Finset V) (a : V)
    (cover : ∀ v, v ∉ I ↔ v ∈ P ∨ v ∈ insert a R)
    (sep : Disjoint P (insert a R)) (aR : a ∉ R)
    (ip : ∀ u ∈ P, ∀ v ∈ P, ¬G.Adj u v)
    (ir : ∀ u ∈ insert a R, ∀ v ∈ insert a R, ¬G.Adj u v)
    (toA : ∀ l ∈ P, G.Adj l a) :
    (outsideEdges G I).card = ∑ l ∈ P, (1 + (R.filter (G.Adj l)).card) := by
  classical
  rw [outsideEdges_eq_bipartite_sum G I P (insert a R) cover sep ip ir]
  apply sum_congr rfl
  intro u hu
  have he : G.neighborFinset u ∩ insert a R = insert a (R.filter (G.Adj u)) := by
    ext x
    by_cases ha : x = a
    · subst x
      simp [toA u hu]
    · simp [ha, and_comm]
  rw [he,card_insert_of_notMem (fun h => aR (mem_filter.mp h).1),Nat.add_comm]

/-- Removing the positive-mask left and full-mask right guests leaves the
complete bipartite graph from {a} ∪ R_nonfull to {b} ∪ L_zero, together
with exactly the edges from R_nonfull to their outsider masks. -/
theorem positive_full_count (I Z R O : Finset V) (a b : V)
    (cover : ∀ v, v ∉ I ↔ v ∈ insert a R ∨ v ∈ insert b (Z ∪ O))
    (sep : Disjoint (insert a R) (insert b (Z ∪ O))) (aR : a ∉ R)
    (bZO : b ∉ Z ∪ O) (zo : Disjoint Z O)
    (il : ∀ u ∈ insert a R, ∀ v ∈ insert a R, ¬G.Adj u v)
    (ir : ∀ u ∈ insert b (Z ∪ O), ∀ v ∈ insert b (Z ∪ O), ¬G.Adj u v)
    (toB : ∀ u ∈ insert a R, G.Adj u b)
    (toZ : ∀ u ∈ insert a R, ∀ z ∈ Z, G.Adj u z)
    (aO : ∀ z ∈ O, ¬G.Adj a z) :
    (outsideEdges G I).card = (1+R.card)*(1+Z.card) +
      ∑ u ∈ R, (O.filter (G.Adj u)).card := by
  classical
  rw [outsideEdges_eq_bipartite_sum G I (insert a R) (insert b (Z ∪ O)) cover sep il ir]
  have row (u : V) (hu : u ∈ insert a R) :
      (G.neighborFinset u ∩ insert b (Z ∪ O)).card =
        (1+Z.card)+(O.filter (G.Adj u)).card := by
    have he : G.neighborFinset u ∩ insert b (Z ∪ O) =
        insert b (Z ∪ O.filter (G.Adj u)) := by
      ext x
      by_cases hb : x = b
      · subst x
        simp [toB u hu]
      by_cases hz : x ∈ Z
      · simp [hb,hz,toZ u hu x hz]
      · simp [hb,hz,and_comm]
    have notb : b ∉ Z ∪ O.filter (G.Adj u) := by
      intro hb
      exact bZO ((union_subset_union (Subset.rfl : Z ⊆ Z) (filter_subset _ _)) hb)
    rw [he,card_insert_of_notMem notb,card_union_of_disjoint (zo.mono_right (filter_subset _ _))]
    omega
  have emptyA : O.filter (G.Adj a) = ∅ := filter_eq_empty_iff.mpr (fun z hz => aO z hz)
  calc
    _ = ∑ u ∈ insert a R, ((1+Z.card)+(O.filter (G.Adj u)).card) :=
      sum_congr rfl (fun u hu => row u hu)
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_insert_of_notMem aR,
        sum_insert aR,emptyA,card_empty,Nat.zero_add]
      simp [Nat.cast_id, Nat.add_comm, Nat.mul_comm]

/-- Summing the remaining right masks removes one full column for each full
right vertex. This form uses addition so it also works with natural counts. -/
theorem nonfull_mass (R O : Finset V) :
    let full (r : V) := ∀ z ∈ O, G.Adj r z
    (∑ r ∈ R.filter (fun r => ¬full r), (O.filter (G.Adj r)).card) +
      (R.filter full).card * O.card =
      ∑ z ∈ O, (R.filter fun r => G.Adj r z).card := by
  classical
  intro full
  have h : (∑ r ∈ R.filter full, (O.filter (G.Adj r)).card) =
      (R.filter full).card * O.card := by
    calc
      _ = ∑ r ∈ R.filter full, O.card := by
        apply sum_congr rfl
        intro r hr
        exact congrArg card (filter_eq_self.mpr (mem_filter.mp hr).2)
      _ = _ := by simp
  rw [←h,Nat.add_comm, sum_filter_add_sum_filter_not]
  simp_rw [card_filter]
  rw [sum_comm]


/-- For an adjacent anchor pair, both exceptional independent sets give
explicit tests on the left/right outsider masks when the outsider graph
has no edges. The only saturation input is adjacency to a zero-mask row. -/
theorem empty_profile_losses {a b : V} (ab : G.Adj a b) (tri : G.CliqueFree 3) (price : ℕ)
    (volume : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) →
       (∑ u ∈ I, G.degree u) + price ≤ G.edgeFinset.card) :
    let L := (G.neighborFinset a).erase b
    let R := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let Z := L.filter fun u => ∀ o ∈ O, ¬G.Adj u o
    let P := L \ Z
    let F := R.filter fun u => ∀ o ∈ O, G.Adj u o
    let N := R \ F
    (∀ u ∈ O, ∀ v ∈ O, ¬G.Adj u v) →
    (∀ l ∈ Z, ∀ r ∈ R, G.Adj l r) →
    price ≤ (∑ l ∈ P, (1+(R.filter (G.Adj l)).card)) ∧
    price ≤ (1+N.card)*(1+Z.card)+(∑ r ∈ N, (O.filter (G.Adj r)).card) := by
  classical
  intro L R O Z P F N indO cross
  have nt {x y z : V} (xy : G.Adj x y) (xz : G.Adj x z) (yz : G.Adj y z) : False :=
    tri {x,y,z} (is3Clique_triple_iff.2 ⟨xy,xz,yz⟩)
  have left {v : V} (h : v ∈ L) : G.Adj a v :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp h).2
  have right {v : V} (h : v ∈ R) : G.Adj b v :=
    (G.mem_neighborFinset _ _).mp (mem_erase.mp h).2
  have outside {v : V} (h : v ∈ O) : ¬G.Adj a v ∧ ¬G.Adj b v := by
    simpa only [O,mem_compl,mem_union,G.mem_neighborFinset,not_or] using h
  have outsideB : ∀ v ∈ O, ¬G.Adj b v := fun _ h => (outside h).2
  have outsideA : ∀ v ∈ O, ¬G.Adj a v := fun _ h => (outside h).1
  have zero {v : V} (h : v ∈ Z) : v ∈ L ∧ ∀ o ∈ O, ¬G.Adj v o := mem_filter.mp h
  have positive {v : V} (h : v ∈ P) : v ∈ L ∧ ∃ o ∈ O, G.Adj v o := by
    obtain ⟨hv,no⟩ := mem_sdiff.mp h
    refine ⟨hv,?_⟩
    by_contra! nh
    exact no (mem_filter.mpr ⟨hv,nh⟩)
  have full {v : V} (h : v ∈ F) : v ∈ R ∧ ∀ o ∈ O, G.Adj v o := mem_filter.mp h
  have nright {v : V} (h : v ∈ N) : v ∈ R := (mem_sdiff.mp h).1
  have casesV (x : V) : x = a ∨ x = b ∨ x ∈ P ∨ x ∈ Z ∨ x ∈ N ∨ x ∈ F ∨ x ∈ O := by
    by_cases xa : x = a
    · exact Or.inl xa
    by_cases xb : x = b
    · exact Or.inr (Or.inl xb)
    by_cases ax : G.Adj a x
    · have mL : x ∈ L := mem_erase.mpr ⟨xb,(G.mem_neighborFinset _ _).mpr ax⟩
      by_cases xz : x ∈ Z
      · exact .inr (.inr (.inr (.inl xz)))
      · exact .inr (.inr (.inl (mem_sdiff.mpr ⟨mL,xz⟩)))
    by_cases bx : G.Adj b x
    · have mR : x ∈ R := mem_erase.mpr ⟨xa,(G.mem_neighborFinset _ _).mpr bx⟩
      by_cases xf : x ∈ F
      · exact .inr (.inr (.inr (.inr (.inr (.inl xf)))))
      · exact .inr (.inr (.inr (.inr (.inl (mem_sdiff.mpr ⟨mR,xf⟩)))))
    exact .inr (.inr (.inr (.inr (.inr (.inr (by simp [O,ax,bx]))))))
  let U := insert a N
  let W := insert b (Z ∪ O)
  have Uright {u : V} (h : u ∈ U) : G.Adj b u := by
    rcases mem_insert.mp h with rfl | h
    · exact ab.symm
    · exact right (nright h)
  have wtype {u : V} (h : u ∈ W) :
      u ∈ O ∨ (G.Adj a u ∧ ∀ z ∈ O, ¬G.Adj u z) := by
    rcases mem_insert.mp h with rfl | h
    · exact .inr ⟨ab,outsideB⟩
    rcases mem_union.mp h with hz | ho
    · exact .inr ⟨left (zero hz).1,(zero hz).2⟩
    · exact .inl ho
  have indW : ∀ u ∈ W, ∀ v ∈ W, ¬G.Adj u v := by
    intro u hu v hv edge
    rcases wtype hu with uh | ⟨au,un⟩ <;> rcases wtype hv with vh | ⟨av,vn⟩
    · exact indO u uh v vh edge
    · exact vn u uh edge.symm
    · exact un v vh edge
    · exact nt au av edge
  have indPF : ∀ u ∈ P ∪ F, ∀ v ∈ P ∪ F, ¬G.Adj u v := by
    intro u hu v hv uv
    rcases mem_union.mp hu with pu | fu <;> rcases mem_union.mp hv with pv | fv
    · exact nt (left (positive pu).1) (left (positive pv).1) uv
    · obtain ⟨_,z,zo,uz⟩ := positive pu
      exact nt uv uz ((full fv).2 z zo)
    · obtain ⟨_,z,zo,vz⟩ := positive pv
      exact nt uv ((full fu).2 z zo) vz
    · exact nt (right (full fu).1) (right (full fv).1) uv
  constructor
  · let I := (P ∪ insert a R)ᶜ
    have sub : I ⊆ W := by
      intro x hx
      have miss := notMem_union.mp (mem_compl.mp hx)
      rcases casesV x with rfl | rfl | xp | xz | xn | xf | xo
      · exact (miss.2 (mem_insert_self _ _)).elim
      · exact mem_insert_self _ _
      · exact (miss.1 xp).elim
      · exact mem_insert_of_mem (mem_union_left _ xz)
      · exact (miss.2 (mem_insert_of_mem (nright xn))).elim
      · exact (miss.2 (mem_insert_of_mem (full xf).1)).elim
      · exact mem_insert_of_mem (mem_union_right _ xo)
    have VR {u : V} (h : u ∈ insert a R) : G.Adj b u := by
      rcases mem_insert.mp h with rfl | r
      · exact ab.symm
      · exact right r
    have ineq := independent_volume_lower G I price
      (fun u hu v hv => indW u (sub hu) v (sub hv))
      (volume I (fun u hu v hv => indW u (sub hu) v (sub hv)))
    rw [outside_zero_count G I P R a (fun v => by simp only [I,mem_compl,not_not,mem_union])
      (Finset.disjoint_left.mpr (fun _ hp hv => nt ab (left (positive hp).1) (VR hv)))
      (by simp [R])
      (fun _ hu _ hv e => nt (left (positive hu).1) (left (positive hv).1) e)
      (fun _ hu _ hv e => nt (VR hu) (VR hv) e)
      (fun _ hu => (left (positive hu).1).symm)] at ineq
    exact ineq
  · let I := (U ∪ W)ᶜ
    have sub : I ⊆ P ∪ F := by
      intro x hx
      have miss := notMem_union.mp (mem_compl.mp hx)
      rcases casesV x with rfl | rfl | xp | xz | xn | xf | xo
      · exact (miss.1 (mem_insert_self _ _)).elim
      · exact (miss.2 (mem_insert_self _ _)).elim
      · exact mem_union_left _ xp
      · exact (miss.2 (mem_insert_of_mem (mem_union_left _ xz))).elim
      · exact (miss.1 (mem_insert_of_mem xn)).elim
      · exact mem_union_right _ xf
      · exact (miss.2 (mem_insert_of_mem (mem_union_right _ xo))).elim
    have hvol := independent_volume_lower G I price
      (fun u hu v hv => indPF u (sub hu) v (sub hv))
      (volume I (fun u hu v hv => indPF u (sub hu) v (sub hv)))
    have sep : Disjoint U W := by
      apply Finset.disjoint_left.mpr
      intro u hu hw
      rcases wtype hw with ho | ⟨au,_⟩
      · exact (outside ho).2 (Uright hu)
      · exact nt ab au (Uright hu)
    have nbz : b ∉ Z ∪ O := by
      intro h
      rcases mem_union.mp h with hz | ho
      · exact (mem_erase.mp (zero hz).1).1 rfl
      · exact (outside ho).1 ab
    have rowZ : ∀ u ∈ U, ∀ z ∈ Z, G.Adj u z := by
      intro u hu z hz
      rcases mem_insert.mp hu with rfl | hn
      · exact left (zero hz).1
      · exact (cross z hz _ (nright hn)).symm
    rw [positive_full_count G I Z N O a b (fun v => by simp only [I,U,W,mem_compl,not_not,mem_union])
      sep (fun h => (mem_erase.mp (nright h)).1 rfl) nbz
      (Finset.disjoint_left.mpr (fun _ hz ho => (outside ho).1 (left (zero hz).1)))
      (fun _ hu _ hv e => nt (Uright hu) (Uright hv) e) indW
      (fun _ hu => (Uright hu).symm) rowZ outsideA] at hvol
    exact hvol


end SparseProfile

namespace SparseProfile

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem code_zero_iff {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (v : V) :
    code G e v = 0 ↔ ∀ z ∈ O, ¬G.Adj v z := by
  classical
  rw [code,SparseBits.zero_mask,labelsMask,filter_eq_empty_iff]
  constructor
  · intro h z hz vz
    obtain ⟨i,hi⟩ := e.surjective (⟨z,hz⟩ : ↥(O : Set V))
    exact h (mem_univ i) (by simpa only [hi] using vz)
  · intro h i _
    exact h _ (e i).property

theorem code_full_iff {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (v : V) :
    code G e v = 31 ↔ ∀ z ∈ O, G.Adj v z := by
  classical
  rw [code,SparseBits.full_mask,labelsMask,filter_eq_self]
  constructor
  · intro h z hz
    obtain ⟨i,hi⟩ := e.surjective (⟨z,hz⟩ : ↥(O : Set V))
    simpa only [hi] using h i (mem_univ i)
  · intro h i _
    exact h _ (e i).property

private theorem column_mass_eq_pop (R : List ℕ) :
    ((List.range 5).map (fun i => (R.map (fun s => (s.testBit i).toNat)).sum)).sum =
      (R.map SparseBits.ones).sum := by
  have digit (s i : ℕ) : (s.testBit i).toNat = SparseBits.bit s i := by
    unfold SparseBits.bit
    cases s.testBit i <;> rfl
  rw [show List.range 5 = [0,1,2,3,4] by decide]
  induction R with
  | nil => rfl
  | cons s R ih =>
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,digit,
      SparseBits.ones] at ih ⊢
    omega

private theorem nonfull_code_mass {O : Finset V} (e : Fin 5 ≃ ↥(O : Set V)) (C : Finset V) :
    let R := C.toList.map (code G e)
    let F := C.filter (fun u => ∀ o ∈ O, G.Adj u o)
    ((List.range 5).map (fun i => (R.map (fun s => (s.testBit i).toNat)).sum)).sum -
        5 * F.card = ∑ r ∈ C \ F, (O.filter (G.Adj r)).card := by
  classical
  intro R F
  have size : O.card = 5 := by
    simpa using (Fintype.card_congr e).symm
  have raw : (R.map SparseBits.ones).sum = ∑ r ∈ C, (O.filter (G.Adj r)).card := by
    dsimp only [R]
    rw [row_sum]
    exact sum_congr rfl (fun r _ => code_pop e r)
  have all : (∑ r ∈ F, (O.filter (G.Adj r)).card) = 5 * F.card := by
    calc
      _ = ∑ _r ∈ F, (5 : ℕ) := by
        apply sum_congr rfl
        intro r hr
        rw [filter_eq_self.mpr (mem_filter.mp hr).2,size]
      _ = _ := by simp [Nat.mul_comm]
  rw [column_mass_eq_pop,raw,← all,← Finset.sum_sdiff (filter_subset _ _ : F ⊆ C)]
  exact Nat.add_sub_cancel _ _

private theorem positive_code_sum
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b : V} (ab : G.Adj a b) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ e : Fin 5 ≃ ↥(O : Set V),
    let R := C.toList.map (code G e)
    let L := A.toList.map (code G e)
    let Z := A.filter (fun u => ∀ o ∈ O, ¬G.Adj u o)
    (L.map (fun s => if s=0 then 0 else 1+R.countP (fun t => s &&& t == 0))).sum =
      ∑ l ∈ A \ Z, (1+(C.filter (G.Adj l)).card) := by
  classical
  intro A C O e R L Z
  have rows : A \ Z = A.filter (fun l => code G e l ≠ 0) := by
    ext l
    by_cases hl : l ∈ A <;> simp [Z,hl,code_zero_iff]
  dsimp only [L]
  rw [row_sum,rows,Finset.sum_filter]
  apply sum_congr rfl
  intro l hl
  by_cases hz : code G e l = 0
  · simp only [hz,ite_true,ne_eq,not_true_eq_false,ite_false]
  rw [if_neg hz,if_pos hz]
  have al := (G.mem_neighborFinset _ _).mp (mem_erase.mp hl).2
  dsimp only [R]
  rw [row_count]
  congr 2
  ext r
  rw [mem_filter,mem_filter]
  refine and_congr_right (fun hr => ?_)
  have br := (G.mem_neighborFinset _ _).mp (mem_erase.mp hr).2
  exact (code_disjoint e l r).trans (mask_cross maximal ab al br).symm

/-- For an edgeless remainder, the independent-set bound yields two extra
inequalities in the numerical profile. The first sums the surviving edges
by positive left masks. The second counts the complete rectangle involving
the zero left masks and then the outside incidence of nonfull right masks. -/
theorem compact_empty_losses
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    {a b : V} (ab : G.Adj a b) (ten : G.degree b = 10)
    (volume : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) →
       (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    ∀ (e : Fin 5 ≃ ↥(O : Set V)) (k : ℕ),
    (∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j) →
    let R := C.toList.map (code G e)
    let L := A.toList.map (code G e)
    let F := R.count 31
    let q i := (R.map (fun s => (s.testBit i).toNat)).sum
    k=0 →
      22 ≤ (L.map (fun s => if s=0 then 0 else 1+R.countP (fun t => s &&& t == 0))).sum ∧
      22 ≤ (10-F)+(((List.range 5).map q).sum-5*F)+L.count 0*(10-F) := by
  classical
  intro A C O e k pat R L F q empty
  let Z := A.filter (fun u => ∀ o ∈ O, ¬G.Adj u o)
  let T := C.filter (fun u => ∀ o ∈ O, G.Adj u o)
  have ind : ∀ u ∈ O, ∀ v ∈ O, ¬G.Adj u v := by
    intro u hu v hv uv
    obtain ⟨i,hi⟩ := e.surjective (⟨u,hu⟩ : ↥(O : Set V))
    obtain ⟨j,hj⟩ := e.surjective (⟨v,hv⟩ : ↥(O : Set V))
    have no := (pat i j).mp (by simpa only [hi,hj] using uv)
    simp [outsideEdge,empty] at no
  have cross : ∀ l ∈ Z, ∀ r ∈ C, G.Adj l r := by
    intro l hl r hr
    obtain ⟨left,zero⟩ := mem_filter.mp hl
    have al := (G.mem_neighborFinset _ _).mp (mem_erase.mp left).2
    have br := (G.mem_neighborFinset _ _).mp (mem_erase.mp hr).2
    apply (mask_cross maximal ab al br).mpr
    rw [Finset.disjoint_left]
    intro z hz _
    exact zero z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  obtain ⟨one,two⟩ := empty_profile_losses G ab maximal.1 22 volume ind cross
  constructor
  · exact one.trans_eq (positive_code_sum maximal ab e).symm
  · have count0 : L.count 0 = Z.card := by
      dsimp only [L]
      rw [List.count_eq_countP,row_count]
      congr 1
      ext v
      simp only [Z,mem_filter,beq_iff_eq,code_zero_iff]
    have count31 : F = T.card := by
      dsimp only [F,R]
      rw [List.count_eq_countP,row_count]
      congr 1
      ext v
      simp only [T,mem_filter,beq_iff_eq,code_full_iff]
    have sizes : 1+(C \ T).card = 10-T.card := by
      have hC : C.card + 1 = 10 := (card_opposite G ab.symm).trans ten
      have hT : (C \ T).card + T.card = C.card :=
        card_sdiff_add_card_eq_card (filter_subset _ _ : T ⊆ C)
      omega
    have other : ((List.range 5).map q).sum - 5*T.card =
        ∑ r ∈ C \ T, (O.filter (G.Adj r)).card := nonfull_code_mass e C
    change 22 ≤ (1+(C \ T).card)*(1+Z.card)+(∑ r ∈ C \ T, (O.filter (G.Adj r)).card) at two
    rw [count0,count31,other,← sizes]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ Z.card] at two
    omega

end SparseProfile

namespace SparseProfile

open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem row_degrees_aux
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (minimum : ∀ u, 8 ≤ G.degree u)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19)
    {a b : V} (ab : G.Adj a b) (O : Finset V) (ho : O = (G.neighborFinset a ∪ G.neighborFinset b)ᶜ)
    (e : Fin 5 ≃ ↥(O : Set V))
    (marks : ∀ i : Fin 5, i < 2 → G.degree (e i).val = 10 ∧
      (((G.neighborFinset b).erase a).filter fun r => (e i).val ∈ outsideMask G O r).card = 5)
    (l : V) (al : G.Adj a l) :
    let C := (G.neighborFinset b).erase a
    let L := C.toList.map (code G e)
    G.degree l = rowDeg L (code G e l) ∧
      (code G e l % 4 ≠ 0 → 12 ≤ weight (code G e l) + C.card ∧ G.degree l ≤ 9) := by
  subst O
  intro C L
  unfold rowDeg
  rw [weight_eq]
  exact ⟨code_degree maximal ab al e,active_row_class maximal minimum edge ab e marks l al⟩

theorem overlap_aux
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (minimum : ∀ u, 8 ≤ G.degree u) {a b : V} (ab : G.Adj a b)
    (O : Finset V) (ho : O = (G.neighborFinset a ∪ G.neighborFinset b)ᶜ) (five : O.card = 5)
    (x y : V) :
    let A := (G.neighborFinset a).erase b
    let R := (G.neighborFinset b).erase a
    let group := fun (C : Finset V) (i : V) => C.filter (fun l => i ∈ outsideMask G O l)
    A.card ≤ 9 → (group A x).card = 5 → (group A y).card = 5 →
      (group R x).card = 5 → (group R y).card = 5 →
      12 ≤ R.card + (group R x ∩ group R y).card := by
  subst O
  exact five_overlap maximal.1 maximal.2 ab minimum x y five

theorem two_sides (tri : G.CliqueFree 3) {a b : V} (ab : G.Adj a b) :
    let A := (G.neighborFinset a).erase b
    let C := (G.neighborFinset b).erase a
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let inside (v : V) := decide (v ∈ G.neighborFinset a)
    ∀ (e : Fin 5 ≃ ↥(O : Set V)) (i : Fin 5),
    SparseCuts.sideCount G O inside (e i).val true =
      SparseCuts.total (fun s => SparseCuts.bit s i.val) (A.toList.map (code G e)) ∧
    SparseCuts.sideCount G O inside (e i).val false =
      SparseCuts.total (fun s => SparseCuts.bit s i.val) (C.toList.map (code G e)) := by
  classical
  intro A C O inside e i
  have mk (X : Finset V) :
      SparseCuts.total (fun s => SparseCuts.bit s i.val) (X.toList.map (code G e)) =
      (X.filter (fun v => (e i).val ∈ outsideMask G O v)).card := by
    apply SparseCuts.encoded_count
    intro v _
    rw [code,SparseBits.digit]
    simp only [encode_mark]
  rw [mk,mk]
  exact boundary_masks tri ab (e i).val (e i).property

set_option maxHeartbeats 1800000 in
theorem oriented_model
    (maximal : G.CliqueFree 3 ∧ ∀ K : SimpleGraph V, G ≤ K → K.CliqueFree 3 → K = G)
    (minimum : ∀ u, 8 ≤ G.degree u) (maximum : ∀ u, G.degree u ≤ 10)
    (edge : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19)
    (volume : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) →
       (∑ u ∈ I, G.degree u) + 22 ≤ G.edgeFinset.card)
    {a b : V} (ab : G.Adj a b) (nine : G.degree a = 9) (ten : G.degree b = 10) :
    let O := (G.neighborFinset a ∪ G.neighborFinset b)ᶜ
    let inside (v : V) := decide (v ∈ G.neighborFinset a)
    ∀ (k : ℕ) (e : Fin 5 ≃ ↥(O : Set V)), k ≤ 2 →
    (∀ i : Fin 5, i < 2 → G.degree (e i).val = 10 ∧
      (((G.neighborFinset a).erase b).filter fun v => (e i).val ∈ outsideMask G O v).card = 5 ∧
      (((G.neighborFinset b).erase a).filter fun v => (e i).val ∈ outsideMask G O v).card = 5) →
    (∀ i j, G.Adj (e i).val (e j).val ↔ outsideEdge k i j) →
    (∀ f : V → Bool, 42 < loss G O inside f) →
    ∃ k r l R L, MaskArithmetic.compactProfile k r l R L := by
  classical
  intro O inside k e hk balanced pat bad
  let A := (G.neighborFinset a).erase b
  let C := (G.neighborFinset b).erase a
  let R := C.toList.map (code G e)
  let L := A.toList.map (code G e)
  let blocks (X : Finset V) (i : Fin 5) := X.filter (fun u => (e i).val ∈ outsideMask G O u)
  let r := (blocks C 0 ∩ blocks C 1).card
  let l := (blocks A 0 ∩ blocks A 1).card
  have ac : A.card = 8 := by have h : A.card + 1 = G.degree a := card_opposite G ab; omega
  have cc : C.card = 9 := by have h : C.card + 1 = G.degree b := card_opposite G ab.symm; omega
  have nr : R.length = 9 := by simp [R,cc]
  have nl : L.length = 8 := by simp [L,ac]
  have oc : O.card = 5 := by simpa using Fintype.card_congr e.symm
  have marks (i : Fin 5) (hi : i < 2) :
      G.degree (e i).val = 10 ∧ (blocks A i).card = 5 ∧ (blocks C i).card = 5 := by
    exact balanced i hi
  obtain ⟨_,a0,c0⟩ := marks 0 (by decide)
  obtain ⟨_,a1,c1⟩ := marks 1 (by decide)
  have os : O = (G.neighborFinset b ∪ G.neighborFinset a)ᶜ := by rw [union_comm]
  have lowR : 12 ≤ C.card + r := overlap_aux maximal minimum ab O rfl oc
    (e 0).val (e 1).val (show A.card ≤ 9 by omega) a0 a1 c0 c1
  have lowL : 12 ≤ A.card + l := overlap_aux maximal minimum ab.symm O os oc
    (e 0).val (e 1).val (show C.card ≤ 9 by omega) c0 c1 a0 a1
  have hiR : r ≤ 5 := range_group_intersection c0
  have hiL : l ≤ 5 := range_group_intersection a0
  have gr : grouped R 9 r := by rw [← cc]; exact grouping G e C c0 c1
  have gl : grouped L 8 l := by rw [← ac]; exact grouping G e A a0 a1
  have right (t : ℕ) (ht : t ∈ R) : maskValid k t ∧ (t%4=0 ∨ 4 ≤ weight t) ∧
      8 ≤ rowDeg L t ∧ rowDeg L t ≤ 9 := by
    obtain ⟨u,hu,rfl⟩ := in_rows (code G e) ht
    have bu := (G.mem_neighborFinset _ _).1 (mem_erase.mp hu).2
    obtain ⟨deg,act⟩ := row_degrees_aux maximal minimum edge ab.symm O os e
      (fun i hi => ⟨(marks i hi).1,(marks i hi).2.1⟩) u bu
    change G.degree u = rowDeg L (code G e u) at deg
    rw [← deg]
    refine ⟨valid_all maximal.1 e k hk pat u,?_,minimum u,by have h := edge b u bu; omega⟩
    refine or_iff_not_imp_left.mpr (fun h => ?_)
    have bound : 12 ≤ weight (code G e u) + A.card := (act h).1
    omega
  have left (s : ℕ) (hs : s ∈ L) : maskValid k s ∧ (s%4=0 ∨ 3 ≤ weight s) ∧
      8 ≤ rowDeg R s ∧ rowDeg R s ≤ (if s%4=0 then 10 else 9) := by
    obtain ⟨u,hu,rfl⟩ := in_rows (code G e) hs
    have au := (G.mem_neighborFinset _ _).1 (mem_erase.mp hu).2
    obtain ⟨deg,act⟩ := row_degrees_aux maximal minimum edge ab O rfl e
      (fun i hi => ⟨(marks i hi).1,(marks i hi).2.2⟩) u au
    change G.degree u = rowDeg R (code G e u) at deg
    rw [← deg]
    by_cases h : code G e u % 4 = 0
    · exact ⟨valid_all maximal.1 e k hk pat u,.inl h,minimum u,by rw [if_pos h]; exact maximum u⟩
    · have bound : 12 ≤ weight (code G e u) + C.card := (act h).1
      exact ⟨valid_all maximal.1 e k hk pat u,.inr (by omega),minimum u,by rw [if_neg h]; exact (act h).2⟩
  have columns (i : Fin 5) : 8 ≤ rowsAt L i.val + rowsAt R i.val + extra k i.val ∧
      rowsAt L i.val + rowsAt R i.val + extra k i.val ≤ 10 := by
    have column : G.degree (e i).val = rowsAt L i.val + rowsAt R i.val + extra k i.val := by
      rw [rowsAt_eq,rowsAt_eq,extra_eq]
      exact rows_recover_degree maximal.1 ab e k hk pat i
    rw [← column]
    exact ⟨minimum _,maximum _⟩
  have valL (s : ℕ) (hs : s ∈ L) : s < 32 := (left s hs).1.1
  have shape (i j : Fin 5) : G.Adj (e i).val (e j).val ↔ SparseCuts.shape k i j := by
    rw [pat]
    simp only [outsideEdge,SparseCuts.shape,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  have cuts := SparseCuts.mask_row G O e inside k hk shape L R valL (by omega)
    (fun i => (two_sides maximal.1 ab e i).1) (fun i => (two_sides maximal.1 ab e i).2) bad
  exact ⟨k,r,l,R,L,hk,by omega,hiR,by omega,nr,nl,gr,gl,right,left,
    fun i hi => columns ⟨i,List.mem_range.mp hi⟩,
    column_cost k L R hk valL (fun i => (columns i).2) (fun t => (cuts t).1),
    compact_empty_losses maximal ab ten volume e k pat,cut_to_rows k L R (fun t => (cuts t).1)⟩

end SparseProfile


-- Credit: @Tina-Sprant

open Finset SimpleGraph
open scoped Classical

namespace SparseRemainder

private theorem forest_of_three_edges {V : Type} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (tri : K.CliqueFree 3)
    (he : K.edgeFinset.card ≤ 3) : K.IsAcyclic := by
  intro v p hp
  have hlow := hp.three_le_length
  have hhigh := hp.isTrail.length_le_card_edgeFinset
  have hlen : p.length = 3 := by omega
  have hcopy : cycleGraph 3 ⊑ K :=
    (cycleGraph_isContained_iff (by decide : 2 < 3)).2 ⟨v,p,hp,hlen⟩
  rw [cycleGraph_three_eq_top] at hcopy
  exact hcopy.not_cliqueFree tri

end SparseRemainder

private theorem forest : ∀ (G : SimpleGraph (Fin 24)), G.CliqueFree 3 →
  ∀ W : Finset (Fin 24),
    (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 7 →
    Even (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) ∧
      ∃ g : Fin 24 → Bool, ∀ u v, u ∉ W → v ∉ W → G.Adj u v → g u ≠ g v := by
  classical
  intro G ht W hw
  let K : SimpleGraph (Fin 24) := {
    Adj := fun u v => u ∉ W ∧ v ∉ W ∧ G.Adj u v
    symm := ⟨fun u v h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
    loopless := ⟨fun u h => G.loopless.irrefl u h.2.2⟩ }
  have hsub : K ≤ G := fun _ _ h => h.2.2
  have hd (u : Fin 24) : K.degree u =
      ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ) := by
    rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, Finset.card_filter]
  have hsum := K.sum_degrees_eq_twice_card_edges
  simp_rw [hd] at hsum
  have hcard : K.edgeFinset.card ≤ 3 := by omega
  refine ⟨⟨K.edgeFinset.card, by omega⟩, ?_⟩
  obtain ⟨c⟩ := (SparseRemainder.forest_of_three_edges K (SimpleGraph.CliqueFree.anti hsub ht) hcard).colorable_two
  refine ⟨fun u => decide (c u = 0), ?_⟩
  intro u v hu hv huv
  have hc := c.valid (show K.Adj u v from ⟨hu,hv,huv⟩)
  have injective : Function.Injective (fun x : Fin 2 => decide (x = 0)) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  exact fun h => hc (injective h)



private theorem complement_charges (G : SimpleGraph (Fin 24)) (W : Finset (Fin 24))
    (inside g : Fin 24 → Bool) :
    (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ g i = inside j then 1 else (0 : ℕ)) + (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ (!(g i)) = inside j then 1 else (0 : ℕ)) = (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ)) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  cases hu : g u <;> cases hv : inside v <;> simp [hu,hv]

private theorem zero_internal (G : SimpleGraph (Fin 24)) (W : Finset (Fin 24))
    (g : Fin 24 → Bool) (proper : ∀ u v, u ∉ W → v ∉ W → G.Adj u v → g u ≠ g v) :
    (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ g u = g v then 1 else (0 : ℕ)) = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  apply if_neg
  rintro ⟨hu,hv,h,e⟩
  exact proper u v hu hv h e

private theorem count_degrees (G : SimpleGraph (Fin 24)) (W : Finset (Fin 24)) :
    (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ)) + (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∉ W ∧ G.Adj i j then 1 else (0 : ℕ)) = ∑ u ∈ Wᶜ, G.degree u := by
  have row (u : Fin 24) : (∑ v, if u ∉ W ∧ v ∈ W ∧ G.Adj u v then 1 else (0 : ℕ)) +
      (∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v then 1 else (0 : ℕ)) =
        if u ∈ W then 0 else G.degree u := by
    by_cases hu : u ∈ W
    · simp [hu]
    · rw [if_neg hu, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
        Finset.card_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ W <;> simp [hu,hv]
  calc
    (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ)) + (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∉ W ∧ G.Adj i j then 1 else (0 : ℕ)) = ∑ u, if u ∈ W then 0 else G.degree u := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun u _ => row u)
    _ = _ := by
      have complement : Wᶜ = Finset.univ.filter (fun u => u ∉ W) := by ext u; simp
      rw [complement, Finset.sum_filter]
      simp only [ite_not]

private theorem outside_edge_bound (G : SimpleGraph (Fin 24)) (W : Finset (Fin 24))
    (hcard : Wᶜ.card = 5) (maxD : ∀ u, G.degree u ≤ 10)
    (edgeD : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 19)
    (evenCount : Even ((∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∉ W ∧ G.Adj i j then 1 else (0 : ℕ)))) (hcross : 44 ≤ (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ))) :
    (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∉ W ∧ G.Adj i j then 1 else (0 : ℕ)) ≤ 4 := by
  by_contra! many
  have existsEdge : ∃ u v, u ∉ W ∧ v ∉ W ∧ G.Adj u v := by
    by_contra none
    have hz : (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∉ W ∧ G.Adj i j then 1 else (0 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      apply Finset.sum_eq_zero
      intro v _
      exact if_neg (fun h => none ⟨u,v,h⟩)
    omega
  obtain ⟨u,v,hu,hv,ha⟩ := existsEdge
  have hdeg := edgeD u v ha
  have low : ∃ x ∈ Wᶜ, G.degree x ≤ 9 := by
    by_cases small : G.degree u ≤ 9
    · exact ⟨u,Finset.mem_compl.mpr hu,small⟩
    · exact ⟨v,Finset.mem_compl.mpr hv,by omega⟩
  obtain ⟨x,hx,hd⟩ := low
  have erased : (Wᶜ.erase x).card = 4 := by
    rw [Finset.card_erase_of_mem hx,hcard]
  have upper : (∑ v ∈ Wᶜ.erase x, G.degree v) ≤ 40 := calc
    _ ≤ ∑ _v ∈ Wᶜ.erase x, (10 : ℕ) := Finset.sum_le_sum fun v _ => maxD v
    _ = 40 := by simp [erased]
  have total := Finset.sum_erase_add Wᶜ (fun v => G.degree v) hx
  have count := count_degrees G W
  obtain ⟨k,hk⟩ := evenCount
  omega


set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro G maximal minD exactD maxD cycle no5 no8 no11 classes
    edgeLo edgeHi independent cover greedy edgeD high sparse
  classical
  by_contra failed
  obtain ⟨a,b,hab,hdegree⟩ := high
  let W := G.neighborFinset a ∪ G.neighborFinset b
  let inside (v : Fin 24) := decide (v ∈ G.neighborFinset a)
  let proper (g : Fin 24 → Bool) := ∀ u v, u ∉ W → v ∉ W → G.Adj u v → g u ≠ g v
  have lower (g : Fin 24 → Bool) (hg : proper g) : 22 ≤ (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ g i = inside j then 1 else (0 : ℕ)) := by
    by_contra! small
    apply failed
    refine ⟨a,b,hab,g,?_⟩
    change 2 * (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ g i = inside j then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∉ W ∧ v ∉ W ∧ G.Adj u v ∧ g u = g v then 1 else (0 : ℕ)) ≤ 42
    rw [zero_internal G W g hg]
    omega
  have gap (g : Fin 24 → Bool) (hg : proper g) :
      44 + ((∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ g i = inside j then 1 else (0 : ℕ)) - (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ (!(g i)) = inside j then 1 else (0 : ℕ))) +
        ((∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ (!(g i)) = inside j then 1 else (0 : ℕ)) - (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j ∧ g i = inside j then 1 else (0 : ℕ))) ≤ (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ)) := by
    have hn : proper (fun u => !(g u)) := by
      intro u v hu hv h
      have e := hg u v hu hv h
      cases x : g u <;> cases y : g v <;> simp_all
    have hsum := complement_charges G W inside g
    have hpos := lower g hg
    have hneg := lower (fun u => !(g u)) hn
    omega
  obtain ⟨heven,g,hg⟩ := forest G maximal.1 W (sparse a b hab hdegree)
  have hcross : 44 ≤ (∑ i : Fin 24, ∑ j : Fin 24, if i ∉ W ∧ j ∈ W ∧ G.Adj i j then 1 else (0 : ℕ)) := by have h := gap g hg; omega
  have dis : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
    rw [Finset.disjoint_left]
    intro v hav hbv
    exact maximal.1 {a,b,v} (is3Clique_triple_iff.2
      ⟨hab,(G.mem_neighborFinset _ _).1 hav,(G.mem_neighborFinset _ _).1 hbv⟩)
  have Wcard : W.card = 19 := by
    change (G.neighborFinset a ∪ G.neighborFinset b).card = 19
    rw [card_union_of_disjoint dis,G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,hdegree]
  have Rcard : Wᶜ.card = 5 := by simp [Finset.card_compl,Wcard]
  let O := Wᶜ
  have small : (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v then 1 else (0 : ℕ)) ≤ 4 := by
    simpa only [O,Finset.mem_compl] using outside_edge_bound G W Rcard maxD edgeD heven hcross
  have bad : (∀ f : Fin 24 → Bool,
    42 < 2*(∑ u, ∑ v, if u ∈ O ∧ v ∉ O ∧ G.Adj u v ∧ f u = inside v then 1 else (0 : ℕ)) +
      (∑ u, ∑ v, if u ∈ O ∧ v ∈ O ∧ G.Adj u v ∧ f u = f v then 1 else (0 : ℕ))) := by
    intro f
    have h := Nat.lt_of_not_ge (fun h => failed ⟨a,b,hab,f,h⟩)
    simpa only [O,Finset.mem_compl,not_not,W,inside] using h
  obtain ⟨x,y,xy,nine,ten,thin,loss⟩ :=
    SparseProfile.order_bad_edge maximal.1 maxD hab hdegree small bad
  obtain ⟨k,e,hk,pat,marks⟩ :=
    SparseProfile.balanced_labels maximal.1 maxD edgeD xy nine ten thin loss
  obtain ⟨z,r,l,R,L,info⟩ :=
    SparseProfile.oriented_model maximal minD maxD edgeD independent xy nine ten k e hk marks pat loss
  exact excluded z r l R L info
