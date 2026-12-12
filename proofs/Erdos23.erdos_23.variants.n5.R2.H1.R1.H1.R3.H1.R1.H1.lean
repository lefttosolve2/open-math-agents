import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1
import Mathlib

/-! # Four independent exceptions at a dominating pentagon

For each of the five cyclic cuts, count the one possible monochromatic
core pair and the four types of exceptional incidences. The slack in a
cut bounds both the missing edges of its core pair and the shortfall of
each incidence count. Triangle-freeness couples these bounds across cuts.
The endpoint degree bound leaves just 2k units to distribute among five
class sizes when there are k exceptions. We check those distributions and
the distribution of the k exceptions directly, with no external certificate.
-/

namespace FiveCuts
open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3
  (pentagon_profiles endpoint_cap cut_of_large_independent)

abbrev V := Fin 25
abbrev I := Fin 5
abbrev Sizes := I → ℕ

/-- The core sizes include the roots. An exception cannot use a root
in either of the two opposite classes. -/
def cap (s t : Sizes) (i : I) : ℕ :=
  s i * s (i+1) + t i * (s (i+2)-1) + t (i+4) * (s (i+1)-1) +
    t (i+1) * (s (i+4)-1) + t (i+2) * (s i-1)

def feasible (s t : Sizes) (i : I) : Prop :=
  let d j := cap s t j - 26
  let z := min (d i) (d (i+1)) + min (d (i+4)) (d (i+3))
  let b := s (i+2)-1
  let c := s (i+3)-1
  26 ≤ cap s t i ∧
  t i * (s i + b + c) ≤ z + t i * 12 ∧
  t i * (b*c) ≤ max b c * z + t i * d (i+2)

def sizes (k : ℕ) (t y : Sizes) : Sizes :=
  fun i => 5-k + t (i+2) + t (i+3) + y i

/-- Iterate over weak compositions of n, using only small natural numbers. -/
def upto (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => f (n+1) && upto f n

def tuples (n : ℕ) (f : Sizes → Bool) : Bool :=
  upto (fun a => upto (fun b => upto (fun c => upto (fun d =>
    f ![a,b,c,d,n-a-b-c-d]) (n-a-b-c)) (n-a-b)) (n-a)) n

lemma at_upto {f : ℕ → Bool} {n a : ℕ} (h : upto f n) (ha : a ≤ n) : f a := by
  induction n with
  | zero =>
    have e : a=0 := by omega
    subst a; exact h
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le ha with e|e
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

lemma at_tuple {n : ℕ} {f : Sizes → Bool} (h : tuples n f) (s : Sizes)
    (hs : ∑ i, s i = n) : f s := by
  simp only [I, Fin.sum_univ_succ, Fin.sum_univ_zero] at hs
  have eq : s 0 + s 1 + s 2 + s 3 + s 4 = n := by
    change s 0 + (s 1 + (s 2 + (s 3 + (s 4 + 0)))) = n at hs
    omega
  have hv : s = ![s 0,s 1,s 2,s 3,n-s 0-s 1-s 2-s 3] := by
    funext i
    fin_cases i <;> first | rfl | change s 4 = n-s 0-s 1-s 2-s 3; omega
  unfold tuples at h
  have ha := at_upto (a:=s 0) h (by omega)
  have hb := at_upto (a:=s 1) ha (by omega)
  have hc := at_upto (a:=s 2) hb (by omega)
  have hd := at_upto (a:=s 3) hc (by omega)
  exact (congrArg f hv).trans hd

def impossible (s t : Sizes) : Bool :=
  let fails (i : I) := !(@decide (feasible s t i) (by unfold feasible; infer_instance))
  fails 0 || fails 1 || fails 2 || fails 3 || fails 4

/-- Splitting the computation bounds peak memory. Each class of tuples
is checked by the kernel, with the largest exception class rotated to 0. -/
def bucket (t : Sizes) := (t 0 + 2*t 1 + 4*t 2 + 6*t 3) % 8

def part (j : ℕ) : Bool :=
  upto (fun k => tuples k fun t =>
    if bucket t = j ∧ (∀ i, t i ≤ t 0) then
      tuples (2*k) fun y => impossible (sizes k t y) t
    else true) 4

set_option maxHeartbeats 8000000 in
private lemma block0 : part 0 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block1 : part 1 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block2 : part 2 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block3 : part 3 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block4 : part 4 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block5 : part 5 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block6 : part 6 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma block7 : part 7 = true := by decide +kernel

private lemma checked (j : ℕ) (hj : j < 8) : part j = true := by
  interval_cases j
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7

/-- By the endpoint degree bound, there are just twice as many units of
slack among the five class sizes as there are exceptional vertices. -/
lemma eliminate (s t : Sizes) (k : ℕ) (hk : k ≤ 4) (ht : ∑ i,t i = k)
    (hs : (∑ i,s i) + k = 25) (base : ∀ i, 5-k+t (i+2)+t (i+3) ≤ s i)
    (ok : ∀ i, feasible s t i) : False := by
  obtain ⟨a,_,hm⟩ := exists_max_image univ t univ_nonempty
  let T (i : I) := t (a+i)
  let S (i : I) := s (a+i)
  have big (i : I) : T i ≤ T 0 := by simpa [T] using hm (a+i) (mem_univ _)
  have st : ∑ i, T i = k := (Equiv.sum_comp (Equiv.addLeft a) t).trans ht
  have ss : ∑ i, S i = ∑ i, s i := Equiv.sum_comp (Equiv.addLeft a) s
  let y (i : I) := S i - (5-k+T (i+2)+T (i+3))
  have eq : sizes k T y = S := by
    funext i
    apply Nat.add_sub_of_le
    simpa only [S,T,add_assoc] using base (a+i)
  have sy := congrArg (fun f : Sizes => ∑ i, f i) eq
  have tr (j : I) : (∑ i, T (i+j)) = k := (Equiv.sum_comp (Equiv.addRight j) T).trans st
  have card : (univ : Finset I).card = 5 := by decide
  simp only [sizes, sum_add_distrib, sum_const, card, smul_eq_mul, tr, ss] at sy
  have hy : ∑ i, y i = 2*k := by omega
  have h := checked (bucket T) (Nat.mod_lt _ (by decide))
  unfold part at h
  have h₁ := at_upto h hk
  have q := at_tuple h₁ T st
  rw [if_pos ⟨rfl,big⟩] at q
  have hit := at_tuple q y hy
  rw [eq] at hit
  have no (i : I) : feasible S T i := by
    simpa only [feasible,cap,S,T,add_assoc] using ok (a+i)
  simp [impossible,no] at hit

structure Partition5 (G : SimpleGraph V) where
  v : I → V
  e : V → Bool
  g : V → I
  cyc : ∀ i, G.Adj (v i) (v (i+1))
  root : ∀ i, e (v i) = false ∧ g (v i) = i
  touch : ∀ x i, G.Adj x (v i) ↔
    if e x then i = g x else i = g x + 1 ∨ g x = i+1
  regular : ∀ x y, e x = false → e y = false → G.Adj x y → g y = g x+1 ∨ g x = g y+1
  ind : ∀ x y, e x = true → e y = true → ¬G.Adj x y

variable {G : SimpleGraph V} (A : Partition5 G)
namespace Partition5

def core (i : I) := univ.filter (fun x => A.e x = false ∧ A.g x = i)
def exc (i : I) := univ.filter (fun x => A.e x = true ∧ A.g x = i)
def s (i : I) := (A.core i).card
def t (i : I) := (A.exc i).card

lemma totals (b : Bool) :
    (∑ i : I, (univ.filter (fun x => A.e x = b ∧ A.g x = i)).card) =
      (univ.filter (fun x => A.e x = b)).card := by
  simpa [filter_filter] using
    sum_card_fiberwise_eq_card_filter (univ.filter (fun x => A.e x = b)) univ A.g

def Bad (G : SimpleGraph V) : Prop :=
  ∀ f : V → Bool, 50 < ∑ i,∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0

lemma lower (tri : G.CliqueFree 3) (bad : Bad G) (mass : (∑ i,A.s i) + (∑ i,A.t i) = 25)
    (k : ℕ) (few : k ≤ 4) (size : ∑ i,A.t i = k) (i : I) :
    5-k + A.t (i+2) + A.t (i+3) ≤ A.s i := by
  classical
  have deg (j : I) :
      (∑ x, if G.Adj (A.v j) x then (1:ℕ) else 0) = A.s (j+1) + A.s (j+4) + A.t j := by
    have row : ∀ (b : Bool) (a j : I),
        (if (if b then j=a else j=a+1 ∨ a=j+1) then (1:ℕ) else 0) =
        (if b=false ∧ a=j+1 then 1 else 0) + (if b=false ∧ a=j+4 then 1 else 0) +
        (if b=true ∧ a=j then 1 else 0) := by decide +kernel
    simp_rw [G.adj_comm (A.v j), A.touch, row, sum_add_distrib, sum_boole]
    rfl
  have ep := endpoint_cap G tri bad _ _ (A.cyc (i+2))
  have rot : (∑ j, A.s (i+j)) = ∑ j,A.s j := Equiv.sum_comp (Equiv.addLeft i) A.s
  rw [← rot, size] at mass
  simp only [I, Fin.sum_univ_succ, Fin.sum_univ_zero] at mass
  change A.s (i+0) + (A.s (i+1)+(A.s (i+2)+(A.s (i+3)+(A.s (i+4)+0)))) + k = 25 at mass
  dsimp only at ep
  rw [deg,deg] at ep
  have tab : ∀ j : I, j+2+1=j+3 ∧ j+2+4=j+1 ∧ j+3+1=j+4 ∧ j+3+4=j+2 := by decide +kernel
  obtain ⟨e,f,g,h⟩ := tab i
  rw [e,f,g,h] at ep
  rw [add_zero] at mass
  omega

noncomputable def hit (G : SimpleGraph V) (x : V) (B : Finset V) : ℕ :=
  (B.filter (G.Adj x)).card
noncomputable def edges (G : SimpleGraph V) (B C : Finset V) :=
  ∑ x ∈ B, hit G x C

noncomputable def m (i : I) := edges G (A.core i) (A.core (i+1))
noncomputable def p (i : I) := edges G (A.exc i) (A.core (i+2))
noncomputable def q (i : I) := edges G (A.exc i) (A.core (i+3))

lemma core_le (i : I) : A.m i ≤ A.s i * A.s (i+1) :=
  sum_le_card_nsmul (A.core i) (fun x => hit G x (A.core (i+1))) (A.s (i+1))
    (fun x _ => card_filter_le (A.core (i+1)) (G.Adj x))

lemma root_free {i j : I} (ne : j ≠ i) {x : V} (hx : x ∈ A.exc i) :
    hit G x (A.core j) ≤ A.s j - 1 := by
  obtain ⟨_,ex,gx⟩ := mem_filter.mp hx
  have root := A.root j
  have mem : A.v j ∈ A.core j := mem_filter.mpr ⟨mem_univ _,root⟩
  have na : ¬G.Adj x (A.v j) := by simpa [A.touch,ex,gx] using ne
  have lt : hit G x (A.core j) < A.s j :=
    card_lt_card ⟨filter_subset _ _,fun h => na (mem_filter.mp (h mem)).2⟩
  omega

lemma exc_le {i j : I} (ne : j ≠ i) :
    edges G (A.exc i) (A.core j) ≤ A.t i * (A.s j-1) :=
  sum_le_card_nsmul _ _ _ (fun _ hx => A.root_free ne hx)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R2.H1.lean#L816-L831 (via LTS Wiki)
/-- Every pair in the two neighbor sets is a missing edge. -/
lemma rectangle (tri : G.CliqueFree 3) (x : V) (B C : Finset V) :
    edges G B C + hit G x B * hit G x C ≤ B.card * C.card := by
  classical
  let w (a b : V) : ℕ := if G.Adj a b then 1 else 0
  have each (u v : V) : w u v + w x u * w x v ≤ 1 := by
    by_cases hu : G.Adj x u <;> by_cases hv : G.Adj x v
    · have h : ¬G.Adj u v := fun h => tri _ (is3Clique_triple_iff.mpr ⟨hu,hv,h⟩)
      simp [w,h,hu,hv]
    all_goals by_cases h : G.Adj u v <;> simp [w,h,hu,hv]
  have z := sum_le_sum (s:=B) (fun u _ => sum_le_sum (s:=C) (fun v _ => each u v))
  simp only [sum_add_distrib, ← Finset.mul_sum] at z
  rw [← Finset.sum_mul] at z
  simpa [w, edges, hit, sum_boole] using z

/-- All of class i, together with the neighbors of x in the two opposite
classes, forms an independent set. -/
lemma independent (tri : G.CliqueFree 3) (bad : Bad G) (x : V) (i : I) :
    A.s i + hit G x (A.core (i+2)) + hit G x (A.core (i+3)) ≤ 12 := by
  let B (j : I) := (A.core j).filter (G.Adj x)
  let W := A.core i ∪ B (i+2) ∪ B (i+3)
  have separate {j k : I} (ne : j ≠ k) : Disjoint (A.core j) (A.core k) := by
    exact Finset.disjoint_left.mpr fun _ h k =>
      ne ((mem_filter.mp h).2.2.symm.trans (mem_filter.mp k).2.2)
  have tab : ∀ i : I, i ≠ i+2 ∧ i ≠ i+3 ∧ i+2 ≠ i+3 := by decide +kernel
  obtain ⟨a,b,c⟩ := tab i
  have cd {j k} (ne : j ≠ k) : Disjoint (A.core j) (B k) :=
    (separate ne).mono_right (filter_subset _ _)
  have card : W.card = A.s i + hit G x (A.core (i+2)) + hit G x (A.core (i+3)) := by
    unfold W
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨cd b,(cd c).mono_left (filter_subset _ _)⟩),card_union_of_disjoint (cd a)]
    rfl
  have data {u} (hu : u ∈ W) :
      A.e u = false ∧ (A.g u = i ∨ (G.Adj x u ∧ (A.g u = i+2 ∨ A.g u = i+3))) := by
    simp only [W,B,core,mem_union,mem_filter,mem_univ,true_and] at hu
    tauto
  have ind : ∀ u ∈ W,∀ v ∈ W,¬ G.Adj u v := by
    intro u hu v hv h
    obtain ⟨eu,gu⟩ := data hu
    obtain ⟨ev,gv⟩ := data hv
    have only : ∀ i a b : I, (a=i ∨ a=i+2 ∨ a=i+3) → (b=i ∨ b=i+2 ∨ b=i+3) →
        (b=a+1 ∨ a=b+1) → a≠i ∧ b≠i := by decide +kernel
    obtain ⟨au,av⟩ := only i (A.g u) (A.g v) (by tauto) (by tauto) (A.regular u v eu ev h)
    exact tri _ (is3Clique_triple_iff.mpr ⟨(gu.resolve_left au).1,(gv.resolve_left av).1,h⟩)
  by_contra! h
  obtain ⟨f,hf⟩ := cut_of_large_independent G tri W (by omega) ind
  exact (not_lt_of_ge hf) (bad f)

/-- Color each exception opposite its anchor. Core classes i and i+1
have the same color. Every other consecutive pair is separated. -/
def shade (i a : I) (u : Bool) := u != decide (a=i ∨ a=i+1 ∨ a=i+3)

noncomputable def box (G : SimpleGraph V) (B C : Finset V) (x y : V) : ℕ :=
  if x ∈ B then (if y ∈ C then (if G.Adj x y then 1 else 0) else 0) else 0

lemma box_sum (G : SimpleGraph V) (B C : Finset V) :
    (∑ x,∑ y,box G B C x y) = edges G B C := by
  simp only [box, ← ite_sum_zero]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp [hit,sum_boole]

set_option maxHeartbeats 1800000 in
lemma cut (tri : G.CliqueFree 3) (bad : Bad G) (i : I) :
    26 ≤ A.m i + A.p i + A.p (i+4) + A.q (i+1) + A.q (i+2) := by
  classical
  let f (x : V) := shade i (A.g x) (A.e x)
  let charge (x y : V) :=
    box G (A.core i) (A.core (i+1)) x y +
    box G (A.exc i) (A.core (i+2)) x y +
    box G (A.exc (i+4)) (A.core (i+4+2)) x y +
    box G (A.exc (i+1)) (A.core (i+1+3)) x y +
    box G (A.exc (i+2)) (A.core (i+2+3)) x y
  let count (k a b : I) (u w : Bool) :=
    let cell (z : Bool) (j l : I) := if u=z ∧ a=j then
      (if w=false ∧ b=l then (1:ℕ) else 0) else 0
    cell false k (k+1) + cell true k (k+2) + cell true (k+4) (k+4+2) +
      cell true (k+1) (k+1+3) + cell true (k+2) (k+2+3)
  have table : ∀ (k a b : I) (u w : Bool), ¬(u=true ∧ w=true) →
      ((b=a+1 ∨ a=b+1) ↔ u=false ∧ w=false) → shade k a u = shade k b w →
      1 ≤ count k a b u w + count k b a w u := by decide +kernel
  have far {x y : V} (h : G.Adj x y) (ex : A.e x = true) (ey : A.e y = false)
      (near : A.g y = A.g x+1 ∨ A.g x = A.g y+1) : False := by
    have ax : G.Adj x (A.v (A.g x)) := by simp [A.touch,ex]
    have ay : G.Adj y (A.v (A.g x)) := by simpa [A.touch,ey] using near.symm
    exact tri _ (is3Clique_triple_iff.mpr ⟨h,ax,ay⟩)
  have step (x y : V) :
      (if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ charge x y + charge y x := by
    split_ifs with h
    · obtain ⟨h,hf⟩ := h
      have ind : ¬(A.e x=true ∧ A.e y=true) := fun z => A.ind x y z.1 z.2 h
      have rel : (A.g y=A.g x+1 ∨ A.g x=A.g y+1) ↔ A.e x=false ∧ A.e y=false := by
        refine ⟨fun near => ?_,fun z => A.regular x y z.1 z.2 h⟩
        cases u : A.e x <;> cases w : A.e y
        · exact ⟨rfl,rfl⟩
        · exact (far h.symm w u near.symm).elim
        · exact (far h u w near).elim
        · exact (ind ⟨u,w⟩).elim
      simpa only [charge,box,core,exc,mem_filter,mem_univ,true_and,h,h.symm,
        if_true,count] using table i (A.g x) (A.g y) (A.e x) (A.e y) ind rel hf
    · exact Nat.zero_le _
  have bound := sum_le_sum (s:=univ) (fun x _ => sum_le_sum (s:=univ) (fun y _ => step x y))
  simp only [sum_add_distrib] at bound
  rw [show (∑ x,∑ y,charge y x) = ∑ x,∑ y,charge x y from sum_comm] at bound
  have low : 50 < (∑ x,∑ y,charge x y) + (∑ x,∑ y,charge x y) := lt_of_lt_of_le (bad f) bound
  simp only [charge,sum_add_distrib,box_sum] at low
  unfold m p q
  omega

/-- Slack in a cut bounds each missing term in its capacity. -/
lemma slack (tri : G.CliqueFree 3) (bad : Bad G) (i : I) :
    let d := cap A.s A.t i - 26
    26 ≤ cap A.s A.t i ∧ A.s i * A.s (i+1) ≤ A.m i + d ∧
    A.t i * (A.s (i+2)-1) ≤ A.p i + d ∧
    A.t (i+4) * (A.s (i+1)-1) ≤ A.p (i+4) + d ∧
    A.t (i+1) * (A.s (i+4)-1) ≤ A.q (i+1) + d ∧
    A.t (i+2) * (A.s i-1) ≤ A.q (i+2) + d := by
  have P (j : I) : A.p j ≤ A.t j * (A.s (j+2)-1) :=
    A.exc_le ((show ∀ j : I, j+2≠j by decide +kernel) j)
  have Q (j : I) : A.q j ≤ A.t j * (A.s (j+3)-1) :=
    A.exc_le ((show ∀ j : I, j+3≠j by decide +kernel) j)
  have h := A.cut tri bad i
  have m := A.core_le i
  have p := P i
  have r := P (i+4)
  have q := Q (i+1)
  have u := Q (i+2)
  have tab : ∀ i : I, i+4+2=i+1 ∧ i+1+3=i+4 ∧ i+2+3=i := by decide +kernel
  obtain ⟨a,b,c⟩ := tab i
  rw [a] at r
  rw [b] at q
  rw [c] at u
  dsimp only [cap]
  omega

lemma product_bound (b c u v : ℕ) (hu : u ≤ b) (hv : v ≤ c) :
    b*c + max b c * (u+v) ≤ u*v + max b c * (b+c) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
  have hj : v ≤ max (u+j) (v+k) := le_trans (Nat.le_add_right _ _) (le_max_right _ _)
  nlinarith only [Nat.mul_le_mul_right j hj,
    Nat.mul_le_mul_right k (le_max_left (u+j) (v+k))]

set_option maxHeartbeats 1500000 in
/-- For an exception at i, write u and v for its two opposite neighbor
counts. The missing rectangle bounds u*v. The smaller of the two relevant
cut slacks bounds the total deficit in each of u and v. -/
lemma necessary (tri : G.CliqueFree 3) (bad : Bad G) (i : I) : feasible A.s A.t i := by
  let d (j : I) := cap A.s A.t j - 26
  let z := min (d i) (d (i+1)) + min (d (i+4)) (d (i+3))
  let b := A.s (i+2)-1
  let c := A.s (i+3)-1
  have tab : ∀ i : I, i+1+4=i ∧ i+1+1=i+2 ∧ i+4+1=i ∧ i+4+4=i+3 ∧
      i+3+2=i ∧ i+2+1=i+3 := by decide +kernel
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆⟩ := tab i
  have h := A.slack tri bad i
  have P₁ := (A.slack tri bad (i+1)).2.2.2.1
  have Q₁ := (A.slack tri bad (i+4)).2.2.2.2.1
  have Q₂ := (A.slack tri bad (i+3)).2.2.2.2.2
  rw [e₁,e₂] at P₁
  rw [e₃,e₄] at Q₁
  rw [e₅] at Q₂
  have deficit : A.t i * b + A.t i * c ≤ A.p i + A.q i + z := by
    dsimp only [b,c,z,d]
    omega
  have ind := sum_le_sum (s:=A.exc i) (fun x _ => A.independent tri bad x i)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at ind
  change A.t i * A.s i + A.p i + A.q i ≤ A.t i * 12 at ind
  refine ⟨h.1, ?_, ?_⟩
  · change A.t i * (A.s i + b + c) ≤ z + A.t i * 12
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have holes := (A.slack tri bad (i+2)).2.1
  rw [e₆] at holes
  have point (x) (hx : x ∈ A.exc i) :
      b*c + max b c * (hit G x (A.core (i+2)) + hit G x (A.core (i+3))) ≤
        d (i+2) + max b c * (b+c) := by
    have ub := A.root_free ((show ∀ j : I, j+2≠j by decide +kernel) i) hx
    have vc := A.root_free ((show ∀ j : I, j+3≠j by decide +kernel) i) hx
    refine le_trans (product_bound b c _ _ ub vc) (Nat.add_le_add_right ?_ _)
    have rect := rectangle tri x (A.core (i+2)) (A.core (i+3))
    unfold m at holes
    rw [e₆] at holes
    change edges G (A.core (i+2)) (A.core (i+3)) + _ ≤ A.s (i+2) * A.s (i+3) at rect
    unfold d
    omega
  have sum := sum_le_sum (s:=A.exc i) point
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul] at sum
  change b * (A.t i * c) + max b c * (A.p i+A.q i) ≤
    A.t i * d (i+2) + max b c * (A.t i * b + A.t i * c) at sum
  change A.t i * (b*c) ≤ max b c * z + A.t i * d (i+2)
  nlinarith only [sum,Nat.mul_le_mul_left (max b c) deficit]

end Partition5

set_option maxHeartbeats 1500000 in
theorem four : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1.H1 := by
  classical
  intro G tri v cyc dom X few ind
  by_contra! bad
  obtain ⟨g,profile,maps⟩ := pentagon_profiles G tri v cyc dom
  choose a ha using dom
  let e (x : V) := decide (x ∈ X)
  let r (x : V) := if e x then a x else g x
  have reg {x} (hx : e x = false) : ¬∃! i, G.Adj x (v i) := by
    simpa [e,X] using hx
  have touch (x i) : G.Adj x (v i) ↔
      if e x then i=r x else i=r x+1 ∨ r x=i+1 := by
    cases ex : e x with
    | false => simpa [r,ex] using profile x (reg ex) i
    | true =>
      have one : ∃! k, G.Adj x (v k) := by simpa [e,X] using ex
      simp only [r,ex,if_true]
      exact ⟨fun h => one.unique h (ha x), by rintro rfl; exact ha x⟩
  have root (i : I) : e (v i)=false ∧ r (v i)=i := by
    have left := (cyc (i+4)).symm
    rw [show i+4+1=i from (show ∀ j : I, j+4+1=j by decide +kernel) i] at left
    have pin : ∀ (i j : I) (b : Bool),
        (if b then i+1=j else i+1=j+1 ∨ j=i+1+1) →
        (if b then i+4=j else i+4=j+1 ∨ j=i+4+1) → b=false ∧ j=i := by decide +kernel
    exact pin i _ _ ((touch _ _).mp (cyc i)) ((touch _ _).mp left)
  have regular (x y : V) (hx : e x = false) (hy : e y = false) (h : G.Adj x y) :
      r y=r x+1 ∨ r x=r y+1 := by
    simpa [r,hx,hy] using maps x (reg hx) y (reg hy) h
  let A : Partition5 G := ⟨v,e,r,cyc,root,touch,regular,
    fun x y hx hy => ind x (of_decide_eq_true hx) y (of_decide_eq_true hy)⟩
  have ht : ∑ i,A.t i = X.card := by
    have set : univ.filter (fun x => A.e x = true) = X := by ext x; simp [A,e]
    exact (A.totals true).trans (congrArg card set)
  have mass : (∑ i,A.s i) + (∑ i,A.t i) = 25 := by
    unfold Partition5.s Partition5.t Partition5.core Partition5.exc
    rw [A.totals false,A.totals true,add_comm]
    simpa [V] using card_filter_add_card_filter_not (s:=univ) (fun x => A.e x = true)
  exact eliminate A.s A.t X.card few ht (ht ▸ mass) (A.lower tri bad mass _ few ht)
    (A.necessary tri bad)

end FiveCuts

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H1_R1_H1_R3_H1_R1.H1 :=
  FiveCuts.four
