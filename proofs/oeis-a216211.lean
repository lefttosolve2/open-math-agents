import OMAStatements.S_oeis_a216211

-- Credit: @DavidHallgren
namespace FourColumn

/-- A run through a list of labelled transitions. -/
def q0 {E S : Type*} (q21 q22 : E → S) : S → List E → S → Prop
  | s, [], t => s = t
  | s, e :: w, t => s = q21 e ∧ q0 q21 q22 (q22 e) w t

/-- Internal port or a labelled crossing of the seam. -/
inductive q1 (A C : Type*) where
  | inner (a : A)
  | seam (c : C)
deriving DecidableEq, Repr

namespace q1

def q2 {A C : Type*} : q1 A C → Option A
  | .inner a => some a
  | .seam _ => none

def q3 {A C : Type*} : q1 A C → List C
  | .inner _ => []
  | .seam c => [c]

end q1

inductive Control (A B C : Type*) where
  | left (a : A)
  | right (b : B)
  | enterLeft (c : C)
  | enterRight (c : C)
deriving DecidableEq, Repr

namespace Glue

variable {A B C L R : Type}
variable (li lo : L → q1 A C) (ri ro : R → q1 B C)

def q4 : L ⊕ R → Control A B C
  | .inl e => match li e with | .inner a => .left a | .seam c => .enterLeft c
  | .inr e => match ri e with | .inner b => .right b | .seam c => .enterRight c

def q5 : L ⊕ R → Control A B C
  | .inl e => match lo e with | .inner a => .left a | .seam c => .enterRight c
  | .inr e => match ro e with | .inner b => .right b | .seam c => .enterLeft c

def q6 {E S : Type} (i o : E → q1 S C) (w : List E) : List C :=
  w.flatMap (fun e => (i e).q3 ++ (o e).q3)

def q7 (w : List (L ⊕ R)) : List L := w.filterMap Sum.getLeft?
def q8 (w : List (L ⊕ R)) : List R := w.filterMap Sum.getRight?

def q9 : Control A B C → Option A
  | .left a => some a
  | _ => none

def q10 : Control A B C → Option B
  | .right b => some b
  | _ => none

def q11 (s : Control A B C) (u v : List C) : Prop :=
  match s with
  | .enterLeft c => u = c :: v
  | .enterRight c => c :: u = v
  | _ => u = v

def q12 (s : Control A B C) (u : List L) (v : List R) (b : B) : Prop :=
  q0 (q1.q2 ∘ li) (q1.q2 ∘ lo) (q9 s) u none ∧
  q0 (q1.q2 ∘ ri) (q1.q2 ∘ ro) (q10 s) v (some b) ∧
  q11 s (q6 li lo u) (q6 ri ro v)

theorem ready_left (e : L) (u : List L) (v : List R) (b : B)
    (s : Control A B C) (h : (∃ a, s = .left a) ∨ (∃ c, s = .enterLeft c)) :
    q12 li lo ri ro s (e :: u) v b ↔
      s = q4 li ri (.inl e) ∧ q12 li lo ri ro (q5 lo ro (.inl e)) u v b := by
  rcases h with ⟨a, rfl⟩ | ⟨c, rfl⟩ <;> cases hi : li e <;> cases ho : lo e <;>
    simp [q12, q0, q9, q10, q4, q5, q11, q6, hi, ho,
      q1.q2, q1.q3, and_assoc, and_left_comm] <;> grind

theorem ready_right (e : R) (u : List L) (v : List R) (b : B)
    (s : Control A B C) (h : (∃ a, s = .right a) ∨ (∃ c, s = .enterRight c)) :
    q12 li lo ri ro s u (e :: v) b ↔
      s = q4 li ri (.inr e) ∧ q12 li lo ri ro (q5 lo ro (.inr e)) u v b := by
  rcases h with ⟨a, rfl⟩ | ⟨c, rfl⟩ <;> cases hi : ri e <;> cases ho : ro e <;>
    simp [q12, q0, q9, q10, q4, q5, q11, q6, hi, ho,
      q1.q2, q1.q3, and_assoc, and_left_comm, and_comm]

def q13 : Control A B C → Bool
  | .left _ | .enterLeft _ => true
  | _ => false

theorem onLeft_yes (s : Control A B C) (h : q13 s = true) :
    (∃ a, s = .left a) ∨ (∃ c, s = .enterLeft c) := by
  cases s <;> simp_all [q13]

theorem onLeft_no (s : Control A B C) (h : ¬ q13 s = true) :
    (∃ a, s = .right a) ∨ (∃ c, s = .enterRight c) := by
  cases s <;> simp_all [q13]

def q14 : ℕ → Control A B C → List L → List R → List (L ⊕ R)
  | 0, _, _, _ => []
  | k+1, s, u, v =>
    if q13 s then
      match u with
      | [] => []
      | e::es => .inl e :: q14 k (q5 lo ro (.inl e)) es v
    else
      match v with
      | [] => []
      | e::es => .inr e :: q14 k (q5 lo ro (.inr e)) u es

theorem proj_run {s : Control A B C} {w : List (L ⊕ R)} {b : B}
    (h : q0 (q4 li ri) (q5 lo ro) s w (.right b)) :
    q12 li lo ri ro s (q7 w) (q8 w) b ∧
    ∀ fuel ≥ w.length, q14 lo ro fuel s (q7 w) (q8 w) = w := by
  induction w generalizing s with
  | nil =>
    subst s
    refine ⟨by simp [q12, q0, q7, q8, q9, q10, q11, q6], ?_⟩
    intro fuel _
    cases fuel <;> rfl
  | cons e w ih =>
    obtain ⟨rfl, ht⟩ := h
    obtain ⟨hr, hw⟩ := ih ht
    cases e with
    | inl e =>
      have side : q13 (q4 li ri (.inl e)) = true := by cases he : li e <;> simp [q4, he, q13]
      refine ⟨(ready_left li lo ri ro _ _ _ _ _ (onLeft_yes _ side)).2 ⟨rfl, hr⟩, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => simp at hf
      | succ k => simp [q7, q8, q14, side] at *; exact hw k (by omega)
    | inr e =>
      have side : q13 (q4 li ri (.inr e)) = false := by cases he : ri e <;> simp [q4, he, q13]
      refine ⟨(ready_right li lo ri ro _ _ _ _ _ (onLeft_no _ (by simp [side]))).2 ⟨rfl, hr⟩, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => simp at hf
      | succ k => simp [q7, q8, q14, side] at *; exact hw k (by omega)

theorem finish_ready {s : Control A B C} {u : List L} {v : List R} {b : B}
    (h : q12 li lo ri ro s u v b) (hempty : if q13 s then u = [] else v = []) :
    u = [] ∧ v = [] ∧ s = .right b := by
  cases s with
  | left a => simp [q13] at hempty; subst u; simp [q12, q9, q0] at h
  | enterLeft c => simp [q13] at hempty; subst u; simp [q12, q6, q11] at h
  | enterRight c => simp [q13] at hempty; subst v; simp [q12, q10, q0] at h
  | right a =>
    simp [q13] at hempty; subst v
    cases u with
    | nil => simpa [q12, q0, q9, q10, q11, q6] using h
    | cons e es =>
      cases he : li e <;> cases ho : lo e <;>
        simp [q12, q0, q9, q10, q11, q6, he, ho, q1.q3, q1.q2] at h

theorem weave_ready (fuel : ℕ) (s : Control A B C) (u : List L) (v : List R) (b : B)
    (hf : u.length + v.length ≤ fuel) (h : q12 li lo ri ro s u v b) :
    let w := q14 lo ro fuel s u v
    q0 (q4 li ri) (q5 lo ro) s w (.right b) ∧ q7 w = u ∧ q8 w = v := by
  induction fuel generalizing s u v with
  | zero =>
    have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst u; subst v
    obtain ⟨_, _, rfl⟩ := finish_ready li lo ri ro h (by simp)
    exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    by_cases side : q13 s = true
    · cases u with
      | nil =>
        obtain ⟨_, rfl, rfl⟩ := finish_ready li lo ri ro h (by simp [side])
        simp [q13] at side
      | cons e es =>
        obtain ⟨hs, ht⟩ := (ready_left li lo ri ro _ _ _ _ _ (onLeft_yes _ side)).1 h
        obtain ⟨hw, hu, hv⟩ := ih (q5 lo ro (.inl e)) es v (by simp at hf; omega) ht
        simp [q14, side, q0, q7, q8] at * <;> exact ⟨⟨hs,hw⟩,hu,hv⟩
    · cases v with
      | nil =>
        obtain ⟨rfl, _, rfl⟩ := finish_ready li lo ri ro h (by simp [side])
        exact ⟨rfl,rfl,rfl⟩
      | cons e es =>
        obtain ⟨hs, ht⟩ := (ready_right li lo ri ro _ _ _ _ _ (onLeft_no _ side)).1 h
        obtain ⟨hw, hu, hv⟩ := ih (q5 lo ro (.inr e)) u es (by simp at hf; omega) ht
        simp [q14, side, q0, q7, q8] at * <;> exact ⟨⟨hs,hw⟩,hu,hv⟩

end Glue
@[simp] theorem q15 {L R : Type} (e : L) (w : List (L ⊕ R)) :
    e ∈ Glue.q7 w ↔ Sum.inl e ∈ w := by
  simp [Glue.q7, List.mem_filterMap]
@[simp] theorem q16 {L R : Type} (e : R) (w : List (L ⊕ R)) :
    e ∈ Glue.q8 w ↔ Sum.inr e ∈ w := by
  simp [Glue.q8, List.mem_filterMap]

theorem run_map {E F S T : Type} (i o : E → S) (j p : F → T)
    (f : E → F) (g : S → T) (hg : Function.Injective g)
    (hi : ∀ e, j (f e) = g (i e)) (ho : ∀ e, p (f e) = g (o e))
    (w : List E) (s t : S) :
    q0 j p (g s) (w.map f) (g t) ↔ q0 i o s w t := by
  induction w generalizing s with
  | nil => exact hg.eq_iff
  | cons e es ih => simp [q0, hi, ho, hg.eq_iff, ih]

inductive q17 | north | south | west | east
  deriving DecidableEq, Repr

structure q18 where
  col : Fin 4
  prev : q17
  next : q17
  deriving DecidableEq, Repr

abbrev Ev := ℕ × q18

inductive q19
  | top | bot
  | horiz (row q61 : ℕ) (forward : Bool)
  | vert (q61 : ℕ) (col : Fin 4) (forward : Bool)
  deriving DecidableEq, Repr

def q20 (h r : ℕ) (c : Fin 4) (incoming : Bool) : q17 → q19
  | .north => if r = 0 then .top else .vert r c incoming
  | .south => if r+1 = h then .bot else .vert (r+1) c (!incoming)
  | .west => .horiz r c.val incoming
  | .east => .horiz r (c.val+1) (!incoming)

def q21 (h : ℕ) (e : Ev) := q20 h e.1 e.2.col true e.2.prev
def q22 (h : ℕ) (e : Ev) := q20 h e.1 e.2.col false e.2.next

def q23 (p : q17) (t : q18) : List (Fin 4) :=
  (if t.prev = p then [t.col] else []) ++ (if t.next = p then [t.col] else [])

def q24 (w : List Ev) := w.flatMap fun e => if e.1 = 0 then q23 .north e.2 else []
def q25 (h : ℕ) (w : List Ev) := w.flatMap fun e => if e.1+1 = h then q23 .south e.2 else []

def q26 (w : List Ev) : Prop :=
  w.Pairwise (fun e f => e.1 ≠ f.1 ∨ e.2.col ≠ f.2.col)

def q27 (h : ℕ) (w : List Ev) : Prop :=
  q26 w ∧ ∀ e ∈ w, e.1 < h ∧ e.2.prev ≠ e.2.next

def q28 (h : ℕ) (p q : List (Fin 4)) := {w : List Ev //
  q27 h w ∧ q0 (q21 h) (q22 h) .top w .bot ∧ q24 w = p ∧ q25 h w = q}

def q29 : q18 ⊕ Ev → Ev
  | .inl t => (0,t)
  | .inr (r,t) => (r+1,t)

def q30 : Ev → q18 ⊕ Ev
  | (0,t) => .inl t
  | (r+1,t) => .inr (r,t)

@[simp] theorem untag_tag (e : Ev) : q29 (q30 e) = e := by
  rcases e with ⟨r,t⟩; cases r <;> rfl
@[simp] theorem tag_untag (x : q18 ⊕ Ev) : q30 (q29 x) = x := by
  rcases x with t | ⟨r,t⟩ <;> rfl

def q31 : q19 → Control q19 q19 (Fin 4)
  | .top => .left .top
  | .bot => .right .bot
  | .horiz 0 c b => .left (.horiz 0 c b)
  | .horiz (r+1) c b => .right (.horiz r c b)
  | .vert 0 c b => .left (.vert 0 c b)
  | .vert 1 c true => .enterRight c
  | .vert 1 c false => .enterLeft c
  | .vert (r+2) c b => .right (.vert (r+1) c b)

def q32 : Control q19 q19 (Fin 4) → q19
  | .left k => k
  | .right (.horiz r c b) => .horiz (r+1) c b
  | .right (.vert r c b) => .vert (r+1) c b
  | .right k => k
  | .enterRight c => .vert 1 c true
  | .enterLeft c => .vert 1 c false

theorem q33 : Function.Injective q31 := by
  apply Function.LeftInverse.injective (g := q32)
  intro k
  cases k with
  | top | bot => rfl
  | horiz r c b => cases r <;> rfl
  | vert r c b => rcases r with _ | _ | r <;> cases b <;> rfl

def q34 (t : q18) (b : Bool) (d : q17) : q1 q19 (Fin 4) :=
  if d = .south then .seam t.col else .inner (q20 1 0 t.col b d)

def q35 (h : ℕ) (e : Ev) (b : Bool) (d : q17) : q1 q19 (Fin 4) :=
  if e.1 = 0 ∧ d = .north then .seam e.2.col else .inner (q20 h e.1 e.2.col b d)

def li (t : q18) := q34 t true t.prev
def lo (t : q18) := q34 t false t.next
def ri (h : ℕ) (e : Ev) := q35 h e true e.2.prev
def ro (h : ℕ) (e : Ev) := q35 h e false e.2.next

theorem q36 (n : ℕ) (e : q18 ⊕ Ev) :
    q31 (q21 (n+2) (q29 e)) = Glue.q4 li (ri (n+1)) e := by
  rcases e with ⟨c,d,f⟩ | ⟨r,c,d,f⟩
  · cases d <;> simp [q29, q21, q20, q31, Glue.q4, li, q34]
  · by_cases h : r+1 = n+1
    · have := Nat.succ.inj h; subst n
      cases d <;> cases r <;> simp [q29, q21, q20, q31, Glue.q4, ri, q35]
    · cases d <;> cases r <;> simp_all [q29, q21, q20, q31, Glue.q4, ri, q35]

theorem q37 (n : ℕ) (e : q18 ⊕ Ev) :
    q31 (q22 (n+2) (q29 e)) = Glue.q5 lo (ro (n+1)) e := by
  rcases e with ⟨c,d,f⟩ | ⟨r,c,d,f⟩
  · cases f <;> simp [q29, q22, q20, q31, Glue.q5, lo, q34]
  · by_cases h : r+1 = n+1
    · have := Nat.succ.inj h; subst n
      cases f <;> cases r <;> simp [q29, q22, q20, q31, Glue.q5, ro, q35]
    · cases f <;> cases r <;> simp_all [q29, q22, q20, q31, Glue.q5, ro, q35]

def q38 (k : q19) : Option q19 := if k = .top then none else some k
def q39 (k : q19) : Option q19 := if k = .bot then none else some k

theorem q40 : Function.Injective q38 := by
  intro a b; cases a <;> cases b <;> simp [q38]
theorem q41 : Function.Injective q39 := by
  intro a b; cases a <;> cases b <;> simp [q39]

lemma q42 (n : ℕ) (e : Ev) (b : Bool) (d : q17) :
    (q35 (n+1) e b d).q2 = q38 (q20 (n+1) e.1 e.2.col b d) := by
  rcases e with ⟨r,t⟩
  cases d <;> cases r <;> simp [q35, q20, q1.q2, q38] <;> split <;> simp_all

lemma q43 (h : ℕ) (e : Ev) (b : Bool) (d : q17) :
    (q35 h e b d).q3 = (if e.1 = 0 ∧ d = .north then [e.2.col] else []) := by
  unfold q35; split <;> simp_all [q1.q3]

lemma q44 (h : ℕ) (w : List Ev) : Glue.q6 (ri h) (ro h) w = q24 w := by
  unfold Glue.q6 q24
  apply List.flatMap_congr
  intro e _
  by_cases h0 : e.1 = 0 <;> simp [ri, ro, q43, h0, q23]

def q45 (w : List q18) := w.flatMap (q23 .north)
def q46 (w : List q18) := w.flatMap (q23 .south)

lemma q47 (w : List q18) : Glue.q6 li lo w = q46 w := by
  unfold Glue.q6 q46
  apply List.flatMap_congr
  rintro ⟨c,d,f⟩ _
  cases d <;> cases f <;> rfl

def q48 (w : List q18) : Prop :=
  (w.map q18.col).Nodup ∧ ∀ t ∈ w, t.prev ≠ t.next

def q49 (w : List q18) :=
  q0 (q1.q2 ∘ li) (q1.q2 ∘ lo) (some .top) w none

@[simp] lemma q50 (t : q18) (w : List (q18 ⊕ Ev)) :
    Glue.q7 (.inl t :: w) = t :: Glue.q7 w := rfl
@[simp] lemma q51 (e : Ev) (w : List (q18 ⊕ Ev)) :
    Glue.q7 (.inr e :: w) = Glue.q7 w := rfl
@[simp] lemma q52 (e : Ev) (w : List (q18 ⊕ Ev)) :
    Glue.q8 (.inr e :: w) = e :: Glue.q8 w := rfl
@[simp] lemma q53 (t : q18) (w : List (q18 ⊕ Ev)) :
    Glue.q8 (.inl t :: w) = Glue.q8 w := rfl

lemma q54 {P : q18 ⊕ Ev → Prop} {w : List (q18 ⊕ Ev)} :
    (∀ e ∈ w, P e) ↔ (∀ t ∈ Glue.q7 w, P (.inl t)) ∧ (∀ t ∈ Glue.q8 w, P (.inr t)) := by
  simp only [q15, q16]
  constructor
  · intro h; exact ⟨fun t => h _, fun t => h _⟩
  · rintro ⟨h₁,h₂⟩ (t | t); exact h₁ t; exact h₂ t

lemma q55 (e : Ev) (w : List Ev) : q26 (e::w) ↔
    (∀ f ∈ w, e.1 ≠ f.1 ∨ e.2.col ≠ f.2.col) ∧ q26 w := List.pairwise_cons

lemma q56 (w : List (q18 ⊕ Ev)) :
    q26 (w.map q29) ↔ (w |> Glue.q7 |>.map q18.col).Nodup ∧ q26 (Glue.q8 w) := by
  induction w with
  | nil => simp [q26, Glue.q7, Glue.q8]
  | cons e w ih =>
    rcases e with t | ⟨r,t⟩
    · simp only [List.map_cons, q50, q53, List.nodup_cons, q55]
      change ((∀ f ∈ w.map q29, (0 : ℕ) ≠ f.1 ∨ t.col ≠ f.2.col) ∧ q26 (w.map q29)) ↔ _
      rw [List.forall_mem_map, q54, ih]
      simp [q29, List.mem_map, eq_comm, and_assoc]
    · simp only [List.map_cons, q51, q52, q55]
      change ((∀ f ∈ w.map q29, r+1 ≠ f.1 ∨ t.col ≠ f.2.col) ∧ q26 (w.map q29)) ↔
        _ ∧ ((∀ f ∈ Glue.q8 w, r ≠ f.1 ∨ t.col ≠ f.2.col) ∧ q26 (Glue.q8 w))
      rw [List.forall_mem_map, q54, ih]
      simp [q29, and_left_comm]

lemma bounds_split (n : ℕ) (w : List (q18 ⊕ Ev)) :
    q27 (n+2) (w.map q29) ↔ q48 (Glue.q7 w) ∧ q27 (n+1) (Glue.q8 w) := by
  simp only [q27, q48, q56, List.forall_mem_map, q54, q29,
    Nat.zero_lt_succ, true_and, Nat.succ_lt_succ_iff]
  tauto

lemma histories_split (n : ℕ) (w : List (q18 ⊕ Ev)) :
    q24 (w.map q29) = q45 (Glue.q7 w) ∧
    q25 (n+2) (w.map q29) = q25 (n+1) (Glue.q8 w) := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih =>
    rcases e with t | ⟨r,t⟩ <;> simp only [List.map_cons, q50, q53, q51, q52]
    all_goals simp [q24, q25, q29, q45] at * <;> simp_all

lemma run_split (n : ℕ) (w : List (q18 ⊕ Ev)) (s t : q19) :
    q0 (Glue.q4 li (ri (n+1))) (Glue.q5 lo (ro (n+1))) (q31 s) w (q31 t) ↔
    q0 (q21 (n+2)) (q22 (n+2)) s (w.map q29) t := by
  induction w generalizing s with
  | nil => exact q33.eq_iff
  | cons e es ih =>
    simp only [List.map_cons, q0, ← q36, ← q37, q33.eq_iff, ih]

lemma q57 (n : ℕ) (w : List Ev) (s t : q19) :
    q0 (q1.q2 ∘ ri (n+1)) (q1.q2 ∘ ro (n+1)) (q38 s) w (q38 t) ↔
    q0 (q21 (n+1)) (q22 (n+1)) s w t := by
  induction w generalizing s with
  | nil => exact q40.eq_iff
  | cons e es ih =>
    simp only [q0, Function.comp_apply, ri, ro, q42, q40.eq_iff, q21, q22] at *
    exact and_congr_right (fun _ => ih _)

lemma ready_grid (n : ℕ) (u : List q18) (v : List Ev) :
    Glue.q12 li lo (ri (n+1)) (ro (n+1)) (.left .top) u v .bot ↔
      q49 u ∧ q0 (q21 (n+1)) (q22 (n+1)) .top v .bot ∧ q46 u = q24 v := by
  change q49 u ∧ q0 _ _ (q38 .top) v (q38 .bot) ∧ _ ↔ _
  change _ ∧ _ ∧ Glue.q6 li lo u = Glue.q6 (ri (n+1)) (ro (n+1)) v ↔ _
  rw [q57, q47, q44]

@[simp] lemma q58 (w : List (q18 ⊕ Ev)) : (w.map q29).map q30 = w := by
  simp [List.map_map, Function.comp_def]
@[simp] lemma proj_tag (w : List Ev) : (w.map q30).map q29 = w := by
  simp [List.map_map, Function.comp_def]

lemma q59 (w : List (q18 ⊕ Ev)) : (Glue.q7 w).length + (Glue.q8 w).length = w.length := by
  induction w with
  | nil => rfl
  | cons e w ih => cases e <;> simp only [q50, q51, q52, q53, List.length_cons] <;> omega

def q60 (p : List (Fin 4)) := {w : List q18 // q48 w ∧ q49 w ∧ q45 w = p}

def q61 {n : ℕ} {p q : List (Fin 4)} (x : q28 (n+2) p q) :
    (t : q60 p) × q28 (n+1) (q46 t.val) q := by
  let w := x.val.map q30
  have hback : w.map q29 = x.val := proj_tag _
  refine ⟨⟨Glue.q7 w, ?_⟩, ⟨Glue.q8 w, ?_⟩⟩ <;>
   (obtain ⟨fit, hw, hp, hq⟩ := x.property
    rw [← hback] at fit hw hp hq
    obtain ⟨hf, hg⟩ := (bounds_split n w).1 fit
    have hr := (Glue.proj_run li lo (ri (n+1)) (ro (n+1))
      ((run_split n w .top .bot).2 hw)).1
    obtain ⟨ha, hb, hc⟩ := (ready_grid n _ _).1 hr
    obtain ⟨ht,hd⟩ := histories_split n w
    first | exact ⟨hf, ha, ht.symm.trans hp⟩ | exact ⟨hg, hb, hc.symm, hd.symm.trans hq⟩)

def q62 {n : ℕ} {p q : List (Fin 4)} (x : (t : q60 p) × q28 (n+1) (q46 t.val) q) :
    q28 (n+2) p q := by
  let u := x.1.val
  let v := x.2.val
  let w := Glue.q14 lo (ro (n+1)) (u.length + v.length) (.left .top) u v
  refine ⟨w.map q29, ?_⟩
  obtain ⟨hu,hr,hp⟩ := x.1.property
  obtain ⟨hv,hs,ht,hq⟩ := x.2.property
  obtain ⟨hw, h₁, h₂⟩ := Glue.weave_ready li lo (ri (n+1)) (ro (n+1))
    (u.length+v.length) (.left .top) u v .bot (by rfl)
    ((ready_grid n u v).2 ⟨hr,hs,ht.symm⟩)
  change Glue.q7 w = u at h₁
  change Glue.q8 w = v at h₂
  refine ⟨(bounds_split n w).2 ?_, (run_split n w .top .bot).1 hw, ?_, ?_⟩
  · simpa [h₁,h₂] using And.intro hu hv
  · rw [(histories_split n w).1, h₁, hp]
  · rw [(histories_split n w).2, h₂, hq]

def cutEquiv (n : ℕ) (p q : List (Fin 4)) :
    q28 (n+2) p q ≃ ((t : q60 p) × q28 (n+1) (q46 t.val) q) where
  toFun := q61
  invFun := q62
  left_inv x := by
    apply Subtype.ext
    let w := x.val.map q30
    have hback : w.map q29 = x.val := proj_tag _
    have hr := x.property.2.1
    rw [← hback] at hr
    have h := (Glue.proj_run li lo (ri (n+1)) (ro (n+1))
      ((run_split n w .top .bot).2 hr)).2 ((Glue.q7 w).length + (Glue.q8 w).length) (by rw [q59])
    change (Glue.q14 lo (ro (n+1)) _ _ _ _).map q29 = _
    exact (congrArg (List.map q29) h).trans hback
  right_inv x := by
    obtain ⟨⟨u,hu,hr,hp⟩, ⟨v,hv,hs,ht,hq⟩⟩ := x
    let w := Glue.q14 lo (ro (n+1)) (u.length + v.length) (.left .top) u v
    obtain ⟨_, h₁, h₂⟩ := Glue.weave_ready li lo (ri (n+1)) (ro (n+1))
      (u.length+v.length) (.left .top) u v .bot (by rfl)
      ((ready_grid n u v).2 ⟨hr,hs,ht.symm⟩)
    change Glue.q7 w = u at h₁
    change Glue.q8 w = v at h₂
    have htop : (q61 (q62 (n := n) (q := q) ⟨⟨u,hu,hr,hp⟩,⟨v,hv,hs,ht,hq⟩⟩)).1 = (⟨u,hu,hr,hp⟩ : q60 p) := by
      apply Subtype.ext
      change Glue.q7 ((w.map q29).map q30) = u
      rw [q58, h₁]
    apply Sigma.ext htop
    apply (Subtype.heq_iff_coe_eq (fun w => by rw [congrArg (fun z : q60 p => q46 z.val) htop])).2
    change Glue.q8 ((w.map q29).map q30) = v
    rw [q58, h₂]

def q63 : List q17 := [.north,.south,.west,.east]

def q64 : List q18 :=
  (List.finRange 4).flatMap fun c => q63.flatMap fun d => q63.map fun f => ⟨c,d,f⟩

@[simp] lemma q65 (t : q18) : t ∈ q64 := by
  rcases t with ⟨c,d,f⟩
  simp only [q64, List.mem_flatMap, List.mem_map]
  refine ⟨c, by simp, d, ?_, f, ?_, rfl⟩
  · cases d <;> decide
  · cases f <;> decide

def q66 (s : Option q19) : List (List q18) := if s = none then [[]] else []

def q67 : ℕ → Option q19 → List (Fin 4) → List (List q18)
  | 0, s, _ => q66 s
  | k+1, s, used => q66 s ++ q64.flatMap fun t =>
      if t.col ∉ used ∧ t.prev ≠ t.next ∧ s = (li t).q2 then
        (q67 k (lo t).q2 (t.col::used)).map (t::·)
      else []

lemma q68 (k : ℕ) (s : Option q19) (used : List (Fin 4)) (w : List q18) :
    w ∈ q67 k s used ↔ w.length ≤ k ∧ q48 w ∧
    (∀ t ∈ w, t.col ∉ used) ∧ q0 (q1.q2 ∘ li) (q1.q2 ∘ lo) s w none := by
  induction k generalizing s used w with
  | zero => cases w <;> cases s <;> simp [q67, q66, q48, q0]
  | succ k ih =>
    cases w with
    | nil =>
      simp only [q67, List.mem_append, List.mem_flatMap]
      have hem (t : q18) : [] ∉ (if t.col ∉ used ∧ t.prev ≠ t.next ∧ s = (li t).q2 then
          (q67 k (lo t).q2 (t.col::used)).map (t::·) else []) := by split <;> simp
      cases s <;> simp [hem, q66, q48, q0]
    | cons e es =>
      have he : e::es ∉ q66 s := by cases s <;> simp [q66]
      simp only [q67, List.mem_append, he, false_or, List.mem_flatMap, q65,
        true_and]
      have hm (t : q18) :
          e::es ∈ (if t.col ∉ used ∧ t.prev ≠ t.next ∧ s = (li t).q2 then
            (q67 k (lo t).q2 (t.col::used)).map (t::·) else []) ↔
          t = e ∧ (t.col ∉ used ∧ t.prev ≠ t.next ∧ s = (li t).q2) ∧
            es ∈ q67 k (lo t).q2 (t.col::used) := by
        split <;> rename_i htest <;> simp only [List.mem_map, List.cons.injEq, List.not_mem_nil] <;> grind
      simp only [hm, ih, q48, List.map_cons, List.nodup_cons,
        List.mem_cons, not_or, List.mem_map, not_exists,
        List.length_cons, Nat.succ_le_succ_iff, q0, Function.comp_apply]
      grind

def q69 (p : List (Fin 4)) : Finset (List q18) :=
  ((q67 4 (some .top) []).filter (fun w => q45 w == p)).toFinset

@[simp] lemma q70 (p : List (Fin 4)) (w : List q18) :
    w ∈ q69 p ↔ q48 w ∧ q49 w ∧ q45 w = p := by
  simp only [q69, List.mem_toFinset, List.mem_filter, beq_iff_eq, q68,
    List.not_mem_nil, not_false_eq_true, implies_true, true_and, q49]
  have h (hf : q48 w) : w.length ≤ 4 := by simpa using hf.1.length_le_card
  tauto

def rowEquiv (p : List (Fin 4)) : q60 p ≃ ↥(q69 p) :=
  Equiv.subtypeEquivRight fun w => (q70 p w).symm

instance (p : List (Fin 4)) : Finite (q60 p) := Finite.of_equiv _ (rowEquiv p).symm

def q71 (t : q18) : Ev := (0,t)

lemma q72 (t : q18) (b : Bool) (d : q17) :
    (q34 t b d).q2 = q39 (q20 1 0 t.col b d) := by cases d <;> rfl

lemma oneRun (u : List q18) (s t : q19) :
    q0 (q21 1) (q22 1) s (u.map q71) t ↔
      q0 (q1.q2 ∘ li) (q1.q2 ∘ lo) (q39 s) u (q39 t) := by
  induction u generalizing s with
  | nil => exact q41.eq_iff.symm
  | cons e es ih =>
    simp only [List.map_cons, q0, q71, Function.comp_apply, li, lo, q72,
      q21, q22, ih, q41.eq_iff]

lemma oneFits (u : List q18) : q27 1 (u.map q71) ↔ q48 u := by
  simp only [q27, q26, List.pairwise_map, q71, ne_self_iff_false, false_or,
    List.forall_mem_map, Nat.zero_lt_one, true_and, q48, List.nodup_iff_pairwise_ne]

lemma oneHist (u : List q18) :
    q24 (u.map q71) = q45 u ∧ q25 1 (u.map q71) = q46 u := by
  simp [q24, q25, q71, q45, q46, List.flatMap_map]

lemma oneBack {w : List Ev} (h : q27 1 w) : (w.map Prod.snd).map q71 = w := by
  rw [List.map_map]
  calc
   _ = w.map id := ?_
   _ = w := List.map_id w
  apply List.map_congr_left
  rintro ⟨r,t⟩ ht
  have hr := (h.2 (r,t) ht).1
  have : r = 0 := by omega
  subst r; rfl

def oneEquiv (p q : List (Fin 4)) :
    q28 1 p q ≃ {t : q60 p // q46 t.val = q} where
  toFun x := by
    let u := x.val.map Prod.snd
    have hb : u.map q71 = x.val := oneBack x.property.1
    refine ⟨⟨u, ?_⟩, ?_⟩
    · exact ⟨(oneFits u).1 (hb ▸ x.property.1), (oneRun u .top .bot).1 (hb ▸ x.property.2.1),
        (oneHist u).1.symm.trans (hb ▸ x.property.2.2.1)⟩
    · exact (oneHist u).2.symm.trans (hb ▸ x.property.2.2.2)
  invFun x := by
    let u := x.val.val
    refine ⟨u.map q71, (oneFits u).2 x.val.property.1,
      (oneRun u .top .bot).2 x.val.property.2.1, ?_, ?_⟩
    · exact (oneHist u).1.trans x.val.property.2.2
    · exact (oneHist u).2.trans x.property
  left_inv x := by apply Subtype.ext; exact oneBack x.property.1
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext
    change (x.val.val.map q71).map Prod.snd = x.val.val
    simp [List.map_map, q71, Function.comp_def]

instance boardFinite (n : ℕ) (p q : List (Fin 4)) : Finite (q28 (n+1) p q) := by
  induction n generalizing p with
  | zero => exact Finite.of_equiv _ (oneEquiv p q).symm
  | succ n ih =>
    let (t : q60 p) : Finite (q28 (n+1) (q46 t.val) q) := ih _
    exact Finite.of_equiv _ (cutEquiv n p q).symm

/-- An ordered list records the columns crossed at the q90 between q74.
Of the twenty profiles reached from the northwest corner, twelve can return to
the southwest corner. Reflecting the columns pairs those twelve profiles. The
symmetric and antisymmetric transition matrices each have size six, accounting
for the two factors in the denominator. -/
def q73 : Fin 20 → List (Fin 4) :=
  ![[0],[0,1,2],[0,1,3],[0,2,1],[0,2,3],[0,3,1],[0,3,2],[1],[1,2,3],[1,3,2],[2],[3],[2,0,1],[2,1,0],[3,0,1],[3,1,0],[3,0,2],[3,1,2],[3,2,0],[3,2,1]]

def edges : Fin 20 → List (Fin 20) :=
  ![[0,1,2,3,4,6,5,7,8,9,10,11],[1,2,10,11],[2,1,4,11,10],[3,5],[2,4,8,11],[3,5,6],[6,5,9],[7,8,9,0,4,6,10,11],[8,4,11],[9,6],[10,12,13,7,0,11,14,15],[11,14,16,15,17,19,18,10,12,13,7,0],[12,14],[13,0,15],[14,16,12],[15,18,13,0],[16,14,17],[16,17],[15,18,19,0,7],[19,18,7,0]]

def q74 (i : Fin 20) := (q67 4 (some .top) []).filter fun w => q45 w == q73 i

lemma rows_mem (i : Fin 20) (w : List q18) :
    w ∈ q74 i ↔ q48 w ∧ q49 w ∧ q45 w = q73 i := by
  rw [← q70]
  simp [q74, q69]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
lemma rowTable : ∀ i : Fin 20, (q74 i).Nodup ∧
    (q74 i).map q46 = (edges i).map q73 := by decide

lemma q75 (i : Fin 20) : (edges i).length = (q74 i).length := by
  simpa using congrArg List.length (rowTable i).2.symm

def ithRow (i : Fin 20) : Fin (edges i).length ≃ q60 (q73 i) :=
  ((finCongr (q75 i)).trans ((rowTable i).1.getEquiv _)).trans
    (Equiv.subtypeEquivRight fun w => rows_mem i w)

lemma ithLower (i : Fin 20) (k : Fin (edges i).length) :
    q46 ((ithRow i k).val) = q73 ((edges i).get k) := by
  have a := congrArg (fun l : List (List (Fin 4)) => l[k.val]?) (rowTable i).2
  have h₁ : k.val < (q74 i).length := by rw [← q75]; exact k.isLt
  change q46 ((q74 i)[k.val]) = q73 ((edges i)[k.val])
  simpa [List.getElem?_map, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem k.isLt] using a

def q76 : ℕ → List (Fin 4) → Type
  | 0, p => PLift (p = [0])
  | n+1, p => q28 (n+1) p [0]

instance (n : ℕ) (p : List (Fin 4)) : Finite (q76 n p) := by
  cases n with
  | zero => change Finite (PLift _); infer_instance
  | succ n => exact boardFinite _ _ _

def peel (n : ℕ) (p : List (Fin 4)) :
    q76 (n+1) p ≃ ((t : q60 p) × q76 n (q46 t.val)) := by
  cases n with
  | zero =>
    refine (oneEquiv p [0]).trans ?_
    exact { toFun := fun t => ⟨t.val, ⟨t.property⟩⟩
            invFun := fun t => ⟨t.1, t.2.down⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  | succ n => exact cutEquiv n p [0]

def nextEquiv (n : ℕ) (i : Fin 20) : q76 (n+1) (q73 i) ≃
    ((k : Fin (edges i).length) × q76 n (q73 ((edges i).get k))) :=
  (peel n (q73 i)).trans (((Equiv.sigmaCongrLeft (ithRow i)).symm).trans
    (Equiv.sigmaCongrRight fun k => Equiv.cast (congrArg (q76 n) (ithLower i k))))

abbrev q77 := Fin 20 → ℤ

def q78 (v : q77) (i : Fin 20) : ℤ := ∑ k : Fin (edges i).length, v ((edges i).get k)

noncomputable def q79 (n : ℕ) (i : Fin 20) : ℤ := Nat.card (q76 n (q73 i))

lemma q80 (n : ℕ) : q79 (n+1) = q78 (q79 n) := by
  funext i
  simp only [q79, q78, Nat.card_congr (nextEquiv n i), Nat.card_sigma, Nat.cast_sum]

def q81 : q77 →ₗ[ℤ] q77 where
  toFun := q78
  map_add' u v := by funext i; simp [q78, Finset.sum_add_distrib]
  map_smul' a v := by funext i; exact (Finset.mul_sum _ _ _).symm

/-- Periodic checkpoints keep the kernel computation of the transfer q119 small. -/
def q82 : Fin 5 → q77 :=
  ![![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![28,18,19,0,12,0,0,24,10,0,29,38,0,11,0,16,0,0,21,17],
    ![5493,2935,3374,0,2367,0,0,4314,1738,0,4276,5382,0,1732,0,2323,0,0,3317,2902],
    ![895519,480598,551019,0,386425,0,0,707538,286004,0,707963,896476,0,286290,0,386979,0,0,551567,480926],
    ![147666219,79232389,90856957,0,63731851,0,0,116641175,47159367,0,116638419,147657866,0,47156755,0,63726656,0,0,90849836,79226622]]

def q83 (k : Fin 13) : q77 :=
  q78^[k.val % 3] (q82 ⟨k.val / 3, by omega⟩)

lemma total_zero : q79 0 = q83 0 := by
  have h : ∀ i : Fin 20, (if q73 i = [0] then (1 : ℤ) else 0) = q83 0 i := by decide
  funext i
  rw [← h i]
  change (Nat.card (PLift (q73 i = [0])) : ℤ) = _
  split <;> rename_i he
  · letI : Nonempty (PLift (q73 i = [0])) := ⟨⟨he⟩⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩]
    rfl
  · letI : IsEmpty (PLift (q73 i = [0])) := ⟨fun x => he x.down⟩
    simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma q84 : ∀ k : Fin 12, ∀ i : Fin 20,
    q78 (q83 k.castSucc) i = q83 k.succ i := by decide

lemma q85 (k : Fin 13) : q79 k.val = q83 k := by
  obtain ⟨k,hk⟩ := k
  induction k with
  | zero => exact total_zero
  | succ k ih =>
    have ht : k < 12 := by omega
    rw [q80, ih (by omega)]
    exact funext (q84 ⟨k,ht⟩)

def q86 (f : ℕ → q77) (n : ℕ) : q77 :=
  -(f (n+0)) - 4 • (f (n+1)) + 12 • (f (n+2)) + 40 • (f (n+3)) - 69 • (f (n+4)) - 94 • (f (n+5)) + 175 • (f (n+6)) - 16 • (f (n+7)) - 133 • (f (n+8)) + 124 • (f (n+9)) - 54 • (f (n+10)) + 12 • (f (n+11))

lemma base_relation : q79 12 = q86 q79 0 := by
  have h (k : ℕ) (hk : k < 13) : q79 k = q83 ⟨k,hk⟩ := q85 ⟨k,hk⟩
  simp (disch := decide) only [q86, Nat.zero_add, h]
  funext i
  revert i
  decide

lemma q87 (n : ℕ) : q79 (n+12) = q86 q79 n := by
  induction n with
  | zero => exact base_relation
  | succ n ih =>
    have h := congrArg q81 ih
    change q81 (q79 (n+12)) = q81 (q86 q79 n) at h
    simp only [q86, map_add, map_sub, map_neg, map_nsmul] at h
    simp only [show ∀ v, q81 v = q78 v from fun _ => rfl, ← q80] at h
    simpa only [q86, Nat.succ_add] using h


def q88 {E : Type} (f : E → q19) (k : q19) (w : List E) := (w.filter (fun e => f e == k)).length

lemma q89 {E : Type} (f : E → q19) (k : q19) (e : E) (w : List E) :
    q88 f k (e::w) = (if f e = k then 1 else 0) + q88 f k w := by
  by_cases h : f e = k <;> simp [q88, h, Nat.add_comm]

lemma flow {E : Type} {i o : E → q19} {s t : q19} {w : List E} (h : q0 i o s w t) (k : q19) :
    q88 i k w + (if t = k then 1 else 0) = q88 o k w + (if s = k then 1 else 0) := by
  induction w generalizing s with
  | nil => subst s; rfl
  | cons e es ih =>
    obtain ⟨rfl,hr⟩ := h
    have a := ih hr
    simp only [q89]
    omega

def q90 (k : q19) (h : ℕ) (w : List Ev) := w.flatMap fun e =>
  (if q21 h e = k then [e.2.col] else []) ++ (if q22 h e = k then [e.2.col] else [])

lemma topKey (n : ℕ) (e : Ev) (b : Bool) (d : q17) :
    q20 (n+1) e.1 e.2.col b d = .top ↔ e.1 = 0 ∧ d = .north := by
  cases d <;> simp [q20] <;> split <;> simp_all
lemma botKey (n : ℕ) (e : Ev) (b : Bool) (d : q17) :
    q20 (n+1) e.1 e.2.col b d = .bot ↔ e.1+1=n+1 ∧ d = .south := by
  cases d <;> simp [q20] <;> split <;> simp_all

lemma bound_top (n : ℕ) (w : List Ev) : q90 .top (n+1) w = q24 w := by
  apply List.flatMap_congr
  intro e _
  simp only [q21, q22, topKey n e]
  by_cases h : e.1 = 0 <;> simp [h, q23]
lemma bound_bot (n : ℕ) (w : List Ev) : q90 .bot (n+1) w = q25 (n+1) w := by
  apply List.flatMap_congr
  intro e _
  simp only [q21, q22, botKey n e, Nat.add_right_cancel_iff]
  by_cases h : e.1=n <;> simp [h, q23]

lemma q91 (k : q19) (h : ℕ) (w : List Ev) :
    (q90 k h w).length = q88 (q21 h) k w + q88 (q22 h) k w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    by_cases hi : q21 h e = k <;> by_cases ho : q22 h e = k <;>
      simp [q90, q89, hi, ho] at * <;> omega

lemma col_mem {h : ℕ} {w : List Ev} {k : q19} {e : Ev} (he : e ∈ w)
    (hc : q21 h e = k ∨ q22 h e = k) : e.2.col ∈ q90 k h w := by
  apply List.mem_flatMap.mpr
  refine ⟨e,he,?_⟩
  rcases hc with h | h <;> simp [h]

lemma q92 {E : Type} {f : E → q19} {k : q19} {w : List E} (h : q88 f k w = 0) :
    ∀ e ∈ w, f e ≠ k := by
  simpa [q88, List.filter_eq_nil_iff] using h

lemma noOuter {n : ℕ} {w : List Ev} (hr : q0 (q21 (n+1)) (q22 (n+1)) .top w .bot)
    (hu : q24 w = [0]) (hl : q25 (n+1) w = [0]) :
    ∀ e ∈ w, q22 (n+1) e ≠ .top ∧ q21 (n+1) e ≠ .bot ∧
      (q21 (n+1) e = .top → e.2.col = 0) ∧ (q22 (n+1) e = .bot → e.2.col = 0) := by
  rw [← bound_top n] at hu
  rw [← bound_bot n] at hl
  have a := q91 .top (n+1) w
  have b := q91 .bot (n+1) w
  rw [hu] at a
  rw [hl] at b
  have c := flow hr .top
  have d := flow hr .bot
  simp only [List.length_singleton, reduceCtorEq, ↓reduceIte, Nat.add_zero] at a b c d
  intro e he
  refine ⟨q92 (by omega : q88 (q22 (n+1)) .top w = 0) e he,
    q92 (by omega : q88 (q21 (n+1)) .bot w = 0) e he, ?_, ?_⟩
  · intro ht; simpa [hu] using col_mem he (Or.inl ht)
  · intro ht; simpa [hl] using col_mem he (Or.inr ht)

abbrev q93 := ℤ × ℤ

def q94 (e : Ev) : q93 := (e.1, (e.2.col.val : ℤ))
def q95 (p : q93) : q17 → q93
  | .north => (p.1-1,p.2)
  | .south => (p.1+1,p.2)
  | .west => (p.1,p.2-1)
  | .east => (p.1,p.2+1)

def q96 (e : Ev) : q93 × q93 := (q95 (q94 e) e.2.prev, q94 e)
def q97 (e : Ev) : q93 × q93 := (q94 e, q95 (q94 e) e.2.next)

def q98 : q93 × q93 := ((-1,0),(0,0))
def q99 (n : ℕ) : q93 × q93 := ((n,0),((n:ℤ)+1,0))

def q100 (r : ℕ) (c : Fin 4) (b : Bool) : q93 × q93 :=
  let u : q93 := ((r:ℤ)-1,(c.val:ℤ))
  let v : q93 := (r,(c.val:ℤ))
  if b then (u,v) else (v,u)

def q101 (r c : ℕ) (b : Bool) : q93 × q93 :=
  let u : q93 := (r,(c:ℤ)-1)
  let v : q93 := (r,c)
  if b then (u,v) else (v,u)

def q102 (n : ℕ) : q19 → q93 × q93
  | .top => q98
  | .bot => q99 n
  | .vert r c b => q100 r c b
  | .horiz r c b => q101 r c b

lemma realize_src (n : ℕ) (e : Ev) (hb : q21 (n+1) e ≠ .bot)
    (ht : q21 (n+1) e = .top → e.2.col = 0) :
    q102 n (q21 (n+1) e) = q96 e := by
  rcases e with ⟨r,c,d,f⟩
  by_cases h : r = 0 <;> by_cases hh : r = n <;> cases d <;>
    simp_all [q21, q20, q102, q96, q94, q95, q100, q101, q98]

lemma realize_dst (n : ℕ) (e : Ev) (ht : q22 (n+1) e ≠ .top)
    (hb : q22 (n+1) e = .bot → e.2.col = 0) :
    q102 n (q22 (n+1) e) = q97 e := by
  rcases e with ⟨r,c,d,f⟩
  by_cases h : r = 0 <;> by_cases hh : r = n <;> have hrev : n = r ↔ r = n := eq_comm <;> cases f <;>
    simp_all [q22, q20, q102, q97, q94, q95, q100, q101, q99]

lemma q103 {E S T : Type} {i o : E → S} {j p : E → T} (f : S → T)
    {s t : S} {w : List E} (hr : q0 i o s w t)
    (hi : ∀ e ∈ w, f (i e) = j e) (ho : ∀ e ∈ w, f (o e) = p e) :
    q0 j p (f s) w (f t) := by
  induction w generalizing s with
  | nil => exact congrArg f hr
  | cons e w ih =>
    obtain ⟨rfl,hs⟩ := hr
    simp only [List.forall_mem_cons] at hi ho
    exact ⟨hi.1, ho.1 ▸ ih hs hi.2 ho.2⟩

lemma raw_of_board {n : ℕ} (x : q28 (n+1) [0] [0]) :
    q0 q96 q97 q98 x.val (q99 n) := by
  obtain ⟨_,hs,ht,hb⟩ := x.property
  have h := noOuter hs ht hb
  exact q103 (q102 n) hs (fun e he => realize_src n e (h e he).2.1 (h e he).2.2.1)
    (fun e he => realize_dst n e (h e he).1 (h e he).2.2.2)

def q104 (p : q93) : Fin 4 := Fin.ofNat 4 p.2.toNat

def q105 (n : ℕ) (x : q93 × q93) : q19 :=
  if x.1.1 = x.2.1 then
    .horiz x.1.1.toNat (max x.1.2 x.2.2).toNat (decide (x.1.2 < x.2.2))
  else
    let q61 := (max x.1.1 x.2.1).toNat
    if q61 = 0 then .top else if q61 = n+1 then .bot
    else .vert q61 (q104 x.1) (decide (x.1.1 < x.2.1))

lemma classify_enter (n : ℕ) (e : Ev) (hr : e.1 < n+1) : q105 n (q96 e) = q21 (n+1) e := by
  rcases e with ⟨r,c,d,f⟩
  change r < n+1 at hr
  have hne : r ≠ n+1 := by omega
  cases d <;> simp [q105, q96, q21, q20, q95, q94, q104, hne, Fin.ofNat_eq_cast]

lemma classify_leave (n : ℕ) (e : Ev) (hr : e.1 < n+1) : q105 n (q97 e) = q22 (n+1) e := by
  rcases e with ⟨r,c,d,f⟩
  change r < n+1 at hr
  have hne : r ≠ n+1 := by omega
  have h₁ : ¬ (r:ℤ) = (r:ℤ)-1 := by omega
  have h₂ : ¬ (r:ℤ) < (r:ℤ)-1 := by omega
  have h₃ : ¬ (c.val:ℤ) < (c.val:ℤ)-1 := by omega
  cases f <;> simp [h₁,h₂,h₃,q105, q97, q22, q20, q95, q94, q104, hne, Fin.ofNat_eq_cast]

def q106 (out : q93 → Prop) [DecidablePred out] (w : List Ev) := w.flatMap fun e =>
  (if out (q96 e).1 then [q104 (q94 e)] else []) ++
  (if out (q97 e).2 then [q104 (q94 e)] else [])

lemma marked_run (out : q93 → Prop) [DecidablePred out] (e : Ev) (w : List Ev)
    (s t : q93 × q93) (hr : q0 q96 q97 s (e::w) t)
    (h : ∀ f ∈ e::w, ¬out (q94 f)) :
    q106 out (e::w) =
      (if out s.1 then [q104 s.2] else []) ++ (if out t.2 then [q104 t.1] else []) := by
  induction w generalizing e s with
  | nil =>
    obtain ⟨rfl,ht⟩ := hr
    change q97 e = t at ht
    subst t
    simp [q106, q96, q97]
  | cons f w ih =>
    obtain ⟨rfl,hs⟩ := hr
    have heq := hs.1
    have ho : ¬out (q97 e).2 := by
      rw [heq]; exact h f (by simp)
    have hi : ¬out (q97 e).1 := h e (by simp)
    have hx := ih f (q97 e) hs (fun g hg => h g (by simp [hg]))
    change ((_ ++ _) ++ q106 out (f::w)) = _
    rw [hx]
    simp [ho,hi,q96]

lemma q107 (w : List Ev) : q24 w = q106 (fun p => p.1 < 0) w := by
  apply List.flatMap_congr
  rintro ⟨r,c,d,f⟩ _
  cases r <;> cases d <;> cases f <;>
    simp [q23, q96, q97, q94, q95, q104, Fin.ofNat_eq_cast] <;> omega

lemma lower_mark (n : ℕ) (w : List Ev) (hr : ∀ e ∈ w, e.1 < n+1) :
    q25 (n+1) w = q106 (fun p => (n:ℤ) < p.1) w := by
  apply List.flatMap_congr
  rintro ⟨r,c,d,f⟩ he
  have h := hr _ he
  change r < n+1 at h
  by_cases hh : r = n
  · subst r; cases d <;> cases f <;> simp [q23, q96, q97, q94, q95, q104, Fin.ofNat_eq_cast]
  · have h₁ : ¬(n:ℤ) < r := by omega
    have h₂ : ¬(n:ℤ) < (r:ℤ)+1 := by omega
    have h₃ : ¬(n:ℤ) < (r:ℤ)-1 := by omega
    cases d <;> cases f <;> simp [q96, q97, q94, q95, hh, h₁,h₂,h₃]

lemma board_of_raw {n : ℕ} {w : List Ev} (hf : q27 (n+1) w)
    (hr : q0 q96 q97 q98 w (q99 n)) :
    q0 (q21 (n+1)) (q22 (n+1)) .top w .bot ∧ q24 w = [0] ∧ q25 (n+1) w = [0] := by
  have h₀ : q105 n q98 = .top := by simp [q105, q98]
  have h₁ : q105 n (q99 n) = .bot := by simp [q105, q99]
  refine ⟨h₀ ▸ h₁ ▸ q103 (q105 n) hr (fun e he => classify_enter n e (hf.2 _ he).1)
    (fun e he => classify_leave n e (hf.2 _ he).1), ?_⟩
  cases w with
  | nil =>
    change q98 = q99 n at hr
    have := congrArg (fun p : q93 × q93 => p.1.1) hr
    simp [q98,q99] at this
  | cons e es =>
    rw [q107, lower_mark n _ (fun f h => (hf.2 f h).1)]
    rw [marked_run _ e es _ _ hr (by intro f _; simp [q94])]
    rw [marked_run _ e es _ _ hr (by intro f hh; have hb := (hf.2 f hh).1; change ¬(n:ℤ) < (f.1:ℤ); omega)]
    simp [q98, q99, q104] <;> omega

open OMA.S_oeis_a216211

def q108 (e : Ev) : Site := (e.1,e.2.col.val)
def q109 (a : Site) : q93 := (a.1,a.2)

lemma q110 (e : Ev) : q109 (q108 e) = q94 e := rfl

lemma loc_inj : Function.Injective q109 := by
  rintro ⟨r,c⟩ ⟨t,d⟩ h; simpa [q109] using h

def q111 (p q : q93) : Prop := ∃ d, q95 p d = q

lemma adj_loc (u v : Site) : adjacent u v ↔ q111 (q109 u) (q109 v) := by
  rcases u with ⟨r,c⟩; rcases v with ⟨t,d⟩
  unfold adjacent q111
  constructor
  · simp only [Nat.dist]
    intro h
    by_cases a : r=t
    · subst t
      by_cases b : c<d
      · exact ⟨.east, by simp [q95,q109]; omega⟩
      · exact ⟨.west, by simp [q95,q109]; omega⟩
    · by_cases b : r<t
      · exact ⟨.south, by simp [q95,q109]; constructor <;> omega⟩
      · exact ⟨.north, by simp [q95,q109]; constructor <;> omega⟩
  · rintro ⟨f,h⟩
    cases f <;> simp [q95,q109] at h <;> simp [Nat.dist] <;> omega

def q112 (p q : q93) : q17 :=
  if q.1<p.1 then .north else if p.1<q.1 then .south else if q.2<p.2 then .west else .east

@[simp] lemma q113 (p : q93) (d : q17) : q112 p (q95 p d) = d := by
  cases d <;> simp [q112, q95]

lemma q114 {p q : q93} (h : q111 p q) : q95 p (q112 p q) = q := by
  obtain ⟨d,rfl⟩ := h
  rw [q113]

lemma adj_rev {p q : q93} (h : q111 p q) : q111 q p := by
  obtain ⟨d,rfl⟩ := h
  cases d with
  | north => exact ⟨.south, by cases p; simp [q95]⟩
  | south => exact ⟨.north, by cases p; simp [q95]⟩
  | east => exact ⟨.west, by cases p; simp [q95]⟩
  | west => exact ⟨.east, by cases p; simp [q95]⟩

def q115 (p q : q93) : List Ev → Prop
  | [] => True
  | e::w => q95 (q94 e) e.2.prev = p ∧
    q95 (q94 e) e.2.next = (w.map q94).headD q ∧ q115 (q94 e) q w

lemma raw_match (p c l q : q93) (w : List Ev) :
    q0 q96 q97 (p,c) w (l,q) ↔
      c = (w.map q94).headD q ∧ l = (w.map q94).getLastD p ∧ q115 p q w := by
  induction w generalizing p c with
  | nil => simp [q0, q115, eq_comm, and_comm]
  | cons e es ih =>
    change ((_ = q96 e) ∧ q0 q96 q97 (q94 e, q95 (q94 e) e.2.next) es (l,q)) ↔ _
    rw [ih]
    cases es <;> simp [q96, q115, List.getLast?_cons, eq_comm, and_assoc, and_left_comm, and_comm]

def q116 (a : Site) (p q : q93) : Ev :=
  (a.1,⟨Fin.ofNat 4 a.2, q112 (q109 a) p, q112 (q109 a) q⟩)

def q117 (p q : q93) : List Site → List Ev
  | [] => []
  | a::w => q116 a p ((w.map q109).headD q) :: q117 (q109 a) q w

lemma site_shape (a : Site) (p q : q93) (hc : a.2 < 4) : q108 (q116 a p q) = a := by
  rcases a with ⟨r,c⟩; simp [q108,q116,Fin.ofNat, Nat.mod_eq_of_lt hc]

lemma paint_sites (p q : q93) (w : List Site) (hb : ∀ a ∈ w, a.2 < 4) :
    (q117 p q w).map q108 = w := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => simp only [List.forall_mem_cons] at hb; simp [q117, site_shape _ _ _ hb.1, ih _ hb.2]

lemma paint_centers (p q : q93) (w : List Site) (hb : ∀ a ∈ w, a.2 < 4) :
    (q117 p q w).map q94 = w.map q109 := by
  calc
    _ = ((q117 p q w).map q108).map q109 := by rw [List.map_map]; rfl
    _ = w.map q109 := by rw [paint_sites _ _ _ hb]

lemma paint_back (p q : q93) (w : List Ev) (hm : q115 p q w) :
    q117 p q (w.map q108) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨h₁,h₂,h₃⟩ := hm
    simp only [List.map_cons, q117, List.map_map]
    change q116 (q108 e) p ((w.map q94).headD q) :: q117 (q94 e) q (w.map q108) = _
    rw [ih _ h₃, ← h₁, ← h₂]
    rcases e with ⟨r,c,d,f⟩
    simp [q116, q108, q109, q94, Fin.ofNat_eq_cast, q113]

lemma sites_distinct (w : List Ev) : q26 w ↔ (w.map q108).Nodup := by
  simp only [q26, List.nodup_iff_pairwise_ne, List.pairwise_map]
  constructor <;> intro h <;> apply h.imp <;> rintro a b hh <;> simp_all [q108, Prod.ext_iff] <;> grind

lemma paint_valid (p q : q93) (w : List Site) (hb : ∀ a ∈ w, a.2 < 4)
    (hc : (p :: (w.map q109 ++ [q])).IsChain q111) (hn : (p :: (w.map q109 ++ [q])).Nodup) :
    q115 p q (q117 p q w) ∧ ∀ e ∈ q117 p q w, e.2.prev ≠ e.2.next := by
  induction w generalizing p with
  | nil => simp [q115, q117]
  | cons a w ih =>
    simp only [List.map_cons, List.cons_append, List.isChain_cons_cons] at hc
    simp only [List.map_cons, List.cons_append, List.nodup_cons] at hn
    simp only [List.forall_mem_cons] at hb
    let z := (w.map q109).headD q
    have hz : z ∈ w.map q109 ++ [q] := by cases w <;> simp [z]
    have hstep : q111 (q109 a) z := by cases w <;> simpa [z, List.isChain_cons_cons] using hc.2.rel_head? (by simp)
    have hpz : p ≠ z := by intro h; exact hn.1 (by simp [h,hz])
    have htail := ih (q109 a) hb.2 hc.2 (List.nodup_cons.mpr hn.2)
    have cen : q94 (q116 a p z) = q109 a := by
      rw [← q110, site_shape _ _ _ hb.1]
    have h₁ := q114 (adj_rev hc.1)
    have h₂ := q114 hstep
    have hnturn : q112 (q109 a) p ≠ q112 (q109 a) z := by
      intro h; exact hpz (h₁.symm.trans ((congrArg (q95 (q109 a)) h).trans h₂))
    change q115 p q (q116 a p z :: q117 (q109 a) q w) ∧ _
    refine ⟨⟨?_, ?_, cen ▸ htail.1⟩, ?_⟩
    · change q95 (q94 (q116 a p z)) (q112 (q109 a) p) = p
      rw [cen]; exact h₁
    · change q95 (q94 (q116 a p z)) (q112 (q109 a) z) = _
      rw [cen, paint_centers _ _ _ hb.2]; exact h₂
    · exact List.forall_mem_cons.mpr ⟨hnturn,htail.2⟩

lemma match_chain (p q : q93) (w : List Ev) (hm : q115 p q w) : (w.map q108).IsChain adjacent := by
  induction w generalizing p with
  | nil => exact .nil
  | cons e es ih =>
    cases es with
    | nil => exact .singleton _
    | cons f fs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨(adj_loc _ _).2 ⟨e.2.next, hm.2.1⟩, ih _ hm.2.2⟩

lemma padded_walk {n : ℕ} {w : List Site} (hw : isWalk (n+1) 4 (0,0) (n,0) w) :
    (q98.1 :: (w.map q109 ++ [(q99 n).2])).IsChain q111 ∧
    (q98.1 :: (w.map q109 ++ [(q99 n).2])).Nodup := by
  obtain ⟨hh,hl,hn,hc,hb⟩ := hw
  have hn₁ : (w.map q109).Nodup := hn.map loc_inj
  have hc₁ : (w.map q109).IsChain q111 :=
    (List.isChain_map q109).mpr ((List.IsChain.iff adj_loc).mp hc)
  have hfirst : (w.map q109).head? = some (0,0) := by simp [hh,q109]
  have hlast : (w.map q109).getLast? = some ((n:ℤ),0) := by simp [hl,q109]
  have hg : (w.map q109 ++ [(q99 n).2]).head? = some (0,0) := by simp [List.head?_append,hfirst]
  refine ⟨List.isChain_cons.mpr ⟨?_, List.isChain_append.mpr ⟨hc₁,.singleton _,?_⟩⟩,?_⟩
  · simpa [hg] using (show q111 q98.1 (0,0) from ⟨.south, by decide⟩)
  · simp only [hlast, List.head?_cons, Option.mem_some_iff]
    rintro x rfl y rfl
    exact ⟨.south,rfl⟩
  · simp only [List.nodup_cons, List.mem_append, List.mem_singleton, List.mem_map,
      not_or, not_exists, List.nodup_append, hn₁, true_and]
    simp [q98, q99, q109] at *
    grind

def Walks (n : ℕ) := {w : List Site // isWalk (n+1) 4 (0,0) (n,0) w}

def ofWalk (n : ℕ) (x : Walks n) : q28 (n+1) [0] [0] := by
  let w := q117 q98.1 (q99 n).2 x.val
  refine ⟨w, ?_⟩
  obtain ⟨hp,ht,hn,_,hb⟩ := x.property
  have hc : ∀ a ∈ x.val, a.2 < 4 := fun a ha => (hb a ha).2
  have hcent : w.map q94 = x.val.map q109 := paint_centers _ _ _ hc
  have hsite : w.map q108 = x.val := paint_sites _ _ _ hc
  obtain ⟨hchain,hnod⟩ := padded_walk x.property
  obtain ⟨hm,hnturn⟩ := paint_valid _ _ _ hc hchain hnod
  have hfit : q27 (n+1) w := by
    refine ⟨(sites_distinct w).2 (hsite ▸ hn), fun e he => ⟨?_,hnturn e he⟩⟩
    exact (hb (q108 e) (hsite ▸ List.mem_map_of_mem he)).1
  have hraw : q0 q96 q97 q98 w (q99 n) := by
    apply (raw_match _ _ _ _ _).2
    refine ⟨?_,?_,hm⟩
    · simp [hcent,hp,q98,q109]
    · simp [hcent, ht,q109]
  exact ⟨hfit, board_of_raw hfit hraw⟩

def toWalk (n : ℕ) (x : q28 (n+1) [0] [0]) : Walks n := by
  refine ⟨x.val.map q108, ?_⟩
  have hraw := raw_of_board x
  obtain ⟨hh,hl,hm⟩ := (raw_match _ _ _ _ _).1 hraw
  have hne : x.val ≠ [] := by
    intro he
    rw [he] at hraw
    change q98 = q99 n at hraw
    have := congrArg (fun x : q93 × q93 => x.1.1) hraw
    simp [q98, q99] at this
  have hhead := List.head?_eq_some_head hne
  have hlast := List.getLast?_eq_some_getLast hne
  refine ⟨?_,?_, (sites_distinct _).1 x.property.1.1, match_chain _ _ _ hm,?_⟩
  · simp [hhead] at hh
    simp [hhead]
    apply loc_inj
    exact hh.symm
  · simp [hlast] at hl
    simp [hlast]
    apply loc_inj
    exact hl.symm
  · simp only [List.forall_mem_map]
    intro e he; exact ⟨(x.property.1.2 e he).1, e.2.col.isLt⟩

def walksEquiv (n : ℕ) : Walks n ≃ q28 (n+1) [0] [0] where
  toFun := ofWalk n
  invFun := toWalk n
  left_inv x := Subtype.ext (paint_sites _ _ x.val (fun a h => (x.property.2.2.2.2 a h).2))
  right_inv x := Subtype.ext (paint_back _ _ x.val ((raw_match _ _ _ _ _).1 (raw_of_board x)).2.2)

lemma q118 (n : ℕ) : count (n+1) = q79 (n+1) 0 := by
  change (Nat.card (Walks n) : ℤ) = (Nat.card (q28 (n+1) [0] [0]) : ℤ)
  rw [Nat.card_congr (walksEquiv n)]

lemma count_none : count 0 = 0 := by
  let : IsEmpty {w : List Site // isWalk 0 4 (0,0) (0-1,0) w} :=
    ⟨fun x => Nat.not_lt_zero _ (x.property.2.2.2.2 _ (List.mem_of_head? x.property.1)).1⟩
  simp [count]

lemma q119 (n : ℕ) : count (n+13) =
    12*count (n+12) - 54*count (n+11) + 124*count (n+10) - 133*count (n+9) -
    16*count (n+8) + 175*count (n+7) - 94*count (n+6) - 69*count (n+5) +
    40*count (n+4) + 12*count (n+3) - 4*count (n+2) - count (n+1) := by
  have h := congrFun (q87 (n+1)) 0
  simp only [q86, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  simp only [Nat.add_assoc, Nat.reduceAdd, Pi.mul_apply, Pi.ofNat_apply] at h
  simp only [q118, Nat.add_assoc, Nat.reduceAdd]
  linarith only [h]


lemma q120 (k : Fin 13) : count k.val = (if k.val = 0 then 0 else q83 k 0) := by
  rcases k with ⟨j,hj⟩
  cases j with
  | zero => exact count_none
  | succ j =>
    rw [q118]
    exact congrFun (q85 ⟨j+1,hj⟩) 0

set_option maxHeartbeats 4000000 in
lemma q121 : ∀ k : Fin 13, q83 k 0 =
    ![1,1,4,28,178,1008,5493,29879,163357,895519,4911542,26932856,147666219] k := by decide

open PowerSeries

noncomputable def q122 := PowerSeries.mk count

lemma q123 :
    (let x : PowerSeries ℤ := X
     q122 * ((1-8*x+15*x^2-5*x^3-9*x^4+2*x^5+x^6) *
        (1-4*x+7*x^2-3*x^3-7*x^4+2*x^5+x^6)) =
       x*(1-8*x+34*x^2-66*x^3+21*x^4+85*x^5-64*x^6-45*x^7+26*x^8+11*x^9-3*x^10-x^11)) := by
  let x : PowerSeries ℤ := X
  have hD : q122 * ((1-8*x+15*x^2-5*x^3-9*x^4+2*x^5+x^6) *
      (1-4*x+7*x^2-3*x^3-7*x^4+2*x^5+x^6)) =
      (1 : ℤ) • (q122 * x^0) +
      (-12 : ℤ) • (q122 * x^1) +
      (54 : ℤ) • (q122 * x^2) +
      (-124 : ℤ) • (q122 * x^3) +
      (133 : ℤ) • (q122 * x^4) +
      (16 : ℤ) • (q122 * x^5) +
      (-175 : ℤ) • (q122 * x^6) +
      (94 : ℤ) • (q122 * x^7) +
      (69 : ℤ) • (q122 * x^8) +
      (-40 : ℤ) • (q122 * x^9) +
      (-12 : ℤ) • (q122 * x^10) +
      (4 : ℤ) • (q122 * x^11) +
      (1 : ℤ) • (q122 * x^12) := by simp only [zsmul_eq_mul]; push_cast; ring
  have hN : x*(1-8*x+34*x^2-66*x^3+21*x^4+85*x^5-64*x^6-45*x^7+26*x^8+11*x^9-3*x^10-x^11) =
      (1 : ℤ) • (x^1) +
      (-8 : ℤ) • (x^2) +
      (34 : ℤ) • (x^3) +
      (-66 : ℤ) • (x^4) +
      (21 : ℤ) • (x^5) +
      (85 : ℤ) • (x^6) +
      (-64 : ℤ) • (x^7) +
      (-45 : ℤ) • (x^8) +
      (26 : ℤ) • (x^9) +
      (11 : ℤ) • (x^10) +
      (-3 : ℤ) • (x^11) +
      (-1 : ℤ) • (x^12) := by simp only [zsmul_eq_mul]; push_cast; ring
  refine hD.trans (Eq.trans ?_ hN.symm)
  ext k
  simp only [map_add, map_zsmul, x, coeff_mul_X_pow', coeff_X_pow, q122, coeff_mk]
  simp only [zsmul_eq_mul, Int.cast_id]
  by_cases hk : k < 13
  · have init (j : ℕ) (hj : j < 13) : count j = (if j = 0 then 0 else q83 ⟨j,hj⟩ 0) := q120 ⟨j,hj⟩
    interval_cases k <;> norm_num [init, q121]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 13 ≤ k)
    have hr := q119 m
    simp (disch := omega) only [if_pos, if_neg]
    simp (disch := decide) only [Nat.add_comm 13 m, Nat.add_sub_assoc, Nat.reduceSub]
    linarith only [hr]

end FourColumn

theorem OMA.solution : type_of% @OMA.S_oeis_a216211.main :=
  ⟨FourColumn.q123, FourColumn.q119⟩
