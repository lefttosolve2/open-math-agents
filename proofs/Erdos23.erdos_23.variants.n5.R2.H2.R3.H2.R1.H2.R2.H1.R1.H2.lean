import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1

-- Credit: @thehalvo

/-
The five exterior vertices

Assume that every cut leaves at least seventeen edges. Partition the exterior
into at most three sets. Each vertex in the two large sides gives a row
whose coordinates are its numbers of neighbours in those sets. An edge
between rows requires disjoint exterior neighbourhoods, so each coordinate
sum is at most the size of its set. This preserves just enough information
to bound degrees and to price several different cuts.

The proof uses the rank cuts discussed in note 2424328 and in the sibling
proof 228312, and the weighted incidence idea from notes 2425834 and
2426964 by @para1lel. The argument below also uses the degree seven cap,
the singleton columns forced by maximality and the exterior partition.

Each finite obstruction is a short tree of linear inequalities. A term
bounds the sum of a weight over the seventeen rows. At a leaf a nonnegative
integer combination has nonnegative weight on every possible row and
strictly negative bound. An internal node chooses a proved disjunction,
then branches on its entries, remembering each earlier entry was false.
Only the following soundness argument and kernel evaluation are needed
to check the numerical certificates.
-/

namespace Exterior

open Finset

structure Term (α : Type) where
  wt : α → ℤ
  cap : ℤ

variable {α V : Type}

def Good (D : Finset V) (f : V → α) (a : Term α) : Prop :=
  (∑ x ∈ D, a.wt (f x)) ≤ a.cap

def Fires (D : Finset V) (f : V → α) (cs : List (Term α)) : Prop :=
  ∃ a ∈ cs, Good D f a

def opposite (a : Term α) : Term α := ⟨fun x => -a.wt x, -a.cap - 1⟩

lemma opposite_good {D : Finset V} {f : V → α} {a : Term α}
    (h : ¬ Good D f a) : Good D f (opposite a) := by
  simp only [Good, opposite, sum_neg_distrib] at *
  omega

def blank : Term α := ⟨fun _ => 0, 0⟩

def plus (a b : Term α) (k : ℕ) : Term α :=
  ⟨fun x => (k:ℤ) * a.wt x + b.wt x, (k:ℤ) * a.cap + b.cap⟩

def lin (L : List (Term α)) : ℕ → ℕ → Term α
  | 0, _ => blank
  | n+1, t =>
    let a := L[t % 128]?.getD blank
    plus a (lin L n (t / 65536)) (t / 128 % 512)

lemma lin_good {D : Finset V} {f : V → α} {L : List (Term α)}
    (h : ∀ a ∈ L, Good D f a) (n t : ℕ) : Good D f (lin L n t) := by
  have hb : Good D f blank := by simp [Good,blank]
  induction n generalizing t with
  | zero => exact hb
  | succ n ih =>
    have ha : Good D f (L[t % 128]?.getD blank) := by
      cases e : L[t % 128]? with
      | none => exact hb
      | some a => exact h _ (List.mem_of_getElem? e)
    have hrest := ih (t / 65536)
    simp only [lin,plus,Good,sum_add_distrib,← mul_sum] at ha hrest ⊢
    exact add_le_add (Int.mul_le_mul_of_nonneg_left ha (by omega)) hrest

def conflict (S : List α) (a : Term α) : Bool :=
  decide (a.cap < 0) && S.all (fun x => decide (0 ≤ a.wt x))

lemma no_conflict {D : Finset V} {f : V → α} {a : Term α}
    {S : List α} (hs : ∀ x ∈ D, f x ∈ S) (h : Good D f a)
    (hh : conflict S a = true) : False := by
  simp only [conflict,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hh
  exact (not_lt_of_ge ((sum_nonneg fun i hi => hh.2 _ (hs i hi)).trans h)) hh.1

def check (S : List α) (R : ℕ → List (Term α)) :
    ℕ → List (Term α) → Option (List (Term α)) → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, L, none, w =>
    let j := w % 256
    if j < 64 then conflict S (lin L j (w / 256))
    else check S R fuel L (some (R (w / 256 % 65536))) (w / 16777216)
  | _+1, _, some [], _ => true
  | fuel+1, L, some [a], w => check S R fuel (a::L) none w
  | fuel+1, L, some (a::b::cs), w =>
    let t := w / 1048576
    let M := 2^(w % 1048576)
    check S R fuel (a::L) none (t % M) &&
      check S R fuel (opposite a::L) (some (b::cs)) (t / M)

lemma check_sound {D : Finset V} {f : V → α}
    {S : List α} (hs : ∀ x ∈ D, f x ∈ S)
    {R : ℕ → List (Term α)} (hr : ∀ i, Fires D f (R i))
    {fuel w : ℕ} {L : List (Term α)} (hL : ∀ a ∈ L, Good D f a)
    {opt : Option (List (Term α))} (ho : ∀ cs, opt = some cs → Fires D f cs)
    (h : check S R fuel L opt w = true) : False := by
  induction fuel generalizing w L opt with
  | zero => simp [check] at h
  | succ n ih =>
    cases opt with
    | none =>
      rw [check] at h
      split at h
      · exact no_conflict hs (lin_good hL _ _) h
      · exact ih hL (by rintro _ ⟨⟩; exact hr _) h
    | some cs =>
      have he := ho cs rfl
      cases cs with
      | nil => simp [Fires] at he
      | cons a cs =>
        cases cs with
        | nil =>
          simp only [Fires,List.mem_singleton,exists_eq_left] at he
          rw [check] at h
          exact ih (by simp only [List.forall_mem_cons]; exact ⟨he,hL⟩) (by simp) h
        | cons b cs =>
          rw [check,Bool.and_eq_true] at h
          by_cases ha : Good D f a
          · exact ih (by simp only [List.forall_mem_cons]; exact ⟨ha,hL⟩) (by simp) h.1
          have hrest : Fires D f (b::cs) := by
            rcases he with ⟨j,hj,hg⟩
            rcases List.mem_cons.mp hj with rfl|hj
            · contradiction
            · exact ⟨j,hj,hg⟩
          exact ih (by simp only [List.forall_mem_cons]; exact ⟨opposite_good ha,hL⟩)
            (by rintro _ ⟨⟩; exact hrest) h.2

end Exterior

/-
The graph interface records the two large independent sides and their
common exterior. We only use the other hypotheses when constructing this
interface at the end.
-/

namespace Exterior

open Finset

abbrev Point := Fin 22
abbrev Bag := Finset Point

def hits (A : Bag) (f : Point → Bool) : ℕ := (A.filter fun x => f x).card

def touch (A : Bag) (t : Point → Bag) (x : Point) : Bag :=
  A.filter fun i => x ∈ t i

structure Board where
  L : Bool → Bag
  t : Point → Bag
  e : Point → Point → Bool
  X : Bag
  part : ∀ b, L b ∪ L (!b) = Xᶜ
  apart : ∀ b, Disjoint (L b) (L (!b))
  size : ∀ b, 8 ≤ (L b).card
  sizeX : X.card = 5
  sub : ∀ i, t i ⊆ X
  empty : ∀ b, ∃ i ∈ L b, t i = ∅
  independent : ∀ b, ∀ i ∈ L b, ∀ j ∈ L b, e i j = false
  cross : ∀ b, ∀ i ∈ L b, ∀ j ∈ L (!b), e i j = true ↔ Disjoint (t i) (t j)
  ext : ∀ i, ∀ x ∈ X, e i x = true ↔ x ∈ t i
  symmetric : ∀ i j, e i j = e j i
  loopless : ∀ i, e i i = false
  tri : ∀ i j k, e i j = true → e i k = true → e j k = false
  sat : ∀ i j, i ≠ j → e i j = false → ∃ k, e i k = true ∧ e j k = true
  minD : ∀ i, 7 ≤ hits univ (e i)
  low : (univ.filter fun i => hits univ (e i) ≤ 7).card ≤ 9
  bad : ∀ c : Point → Bool,
    34 ≤ ∑ i, ∑ j, if e i j = true ∧ c i = c j then (1 : ℕ) else 0

namespace Board

variable (G : Board)

def deg (i : Point) : ℕ := hits univ (G.e i)
def nt (b : Bool) (x : Point) : ℕ := (touch (G.L b) G.t x).card
def tally (b : Bool) (Z : Bag) : ℕ := ∑ i ∈ G.L b, (G.t i ∩ Z).card

lemma sides (b : Bool) : (G.L b).card + (G.L (!b)).card = 17 := by
  rw [← card_union_of_disjoint (G.apart b), G.part, card_compl, G.sizeX]
  decide

lemma bounds (b : Bool) : (G.L b).card = 8 ∨ (G.L b).card = 9 := by
  have := G.sides b
  have := G.size b
  have := G.size (!b)
  omega

lemma out {b : Bool} {i : Point} (h : i ∈ G.L b) : i ∉ G.X := by
  rw [← mem_compl, ← G.part b]
  exact mem_union_left _ h

lemma partition {M : Type} [AddCommMonoid M] (b : Bool) (f : Point → M) :
    ∑ i, f i = (∑ i ∈ G.L b, f i) + (∑ i ∈ G.L (!b), f i) + ∑ i ∈ G.X, f i := by
  rw [← sum_union (G.apart b),G.part,add_comm,sum_add_sum_compl]

lemma deg_partition (b : Bool) (i : Point) :
    G.deg i = hits (G.L b) (G.e i) + hits (G.L (!b)) (G.e i) + (G.t i).card := by
  have he : (G.X.filter fun j => G.e i j) = G.t i := by
    ext x
    exact ⟨fun h => (G.ext i x (mem_filter.mp h).1).mp (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨G.sub i h,(G.ext i x (G.sub i h)).mpr h⟩⟩
  rw [← he]
  simp only [deg,hits,card_filter]
  exact G.partition b _

lemma deg_row {b : Bool} {i : Point} (hi : i ∈ G.L b) :
    G.deg i = hits (G.L (!b)) (G.e i) + (G.t i).card := by
  rw [G.deg_partition b]
  have h : hits (G.L b) (G.e i) = 0 := by
    simp only [hits, card_eq_zero, filter_eq_empty_iff]
    intro j hj
    simp [G.independent b i hi j hj]
  rw [h,zero_add]

lemma deg_x (b : Bool) {x : Point} (hx : x ∈ G.X) :
    G.deg x = G.nt b x + G.nt (!b) x + (G.t x).card := by
  have he (a : Bool) : hits (G.L a) (G.e x) = G.nt a x := by
    unfold hits nt touch
    congr 1
    ext i
    rw [mem_filter,mem_filter,G.symmetric x i,G.ext i x hx]
  rw [G.deg_partition b,he,he]

lemma indep {i x y : Point} (hx : x ∈ G.t i) (hy : y ∈ G.t i) :
    y ∉ G.t x := by
  intro h
  have hxy := G.tri i x y ((G.ext i x (G.sub i hx)).mpr hx)
    ((G.ext i y (G.sub i hy)).mpr hy)
  rw [(G.ext x y (G.sub i hy)).mpr h] at hxy
  contradiction

lemma missing {b : Bool} {i x : Point} (hi : i ∈ G.L b) (hx : x ∈ G.X)
    (ho : x ∉ G.t i) (hn : Disjoint (G.t i) (G.t x)) :
    ∃ j ∈ G.L (!b), x ∈ G.t j ∧ Disjoint (G.t i) (G.t j) := by
  have hne : i ≠ x := fun h => G.out hi (h.symm ▸ hx)
  have hno : G.e i x = false := Bool.eq_false_iff.mpr fun h => ho ((G.ext i x hx).mp h)
  obtain ⟨j,hij,hxj⟩ := G.sat i x hne hno
  have hout : j ∉ G.X := fun h => disjoint_left.mp hn
    ((G.ext i j h).mp hij) ((G.ext x j h).mp hxj)
  rw [← mem_compl,← G.part b,mem_union] at hout
  rcases hout with h|h
  · rw [G.independent b i hi j h] at hij
    contradiction
  rw [G.symmetric x j,G.ext j x hx] at hxj
  exact ⟨j,h,hxj,(G.cross b i hi j h).mp hij⟩

lemma pos (b : Bool) {x : Point} (hx : x ∈ G.X) : 1 ≤ G.nt b x := by
  obtain ⟨i,hi,he⟩ := G.empty (!b)
  obtain ⟨j,hj,hxj,_⟩ := G.missing hi hx (by simp [he]) (by simp [he])
  rw [Bool.not_not] at hj
  exact card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hxj⟩⟩

lemma degree_touch {b : Bool} {i x : Point} (hi : i ∈ G.L b) (hx : x ∈ G.t i) :
    G.deg i + G.nt (!b) x ≤ (G.L (!b)).card + (G.t i).card := by
  have hd : Disjoint ((G.L (!b)).filter fun j => G.e i j)
      (touch (G.L (!b)) G.t x) := by
    rw [disjoint_left]
    intro j hj hk
    exact disjoint_left.mp ((G.cross b i hi j (mem_filter.mp hj).1).mp
      (mem_filter.mp hj).2) hx (mem_filter.mp hk).2
  have hc := card_le_card (union_subset (filter_subset (fun j => G.e i j = true) (G.L (!b)))
    (show touch (G.L (!b)) G.t x ⊆ G.L (!b) from filter_subset _ _))
  rw [G.deg_row hi,add_right_comm]
  exact Nat.add_le_add_right ((card_union_of_disjoint hd).symm.le.trans hc) _

lemma tally_eq (b : Bool) (Z : Bag) :
    G.tally b Z = ∑ x ∈ Z, G.nt b x := by
  simp only [tally,nt,touch,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

end Board
end Exterior

/-
Count directed edges by blocks. Once the colors on the large sides are
specified, the contribution from any exterior set is an incidence sum.
-/

namespace Exterior.Board

open Finset
variable (G : Board)

def mark (c : Point → Bool) (i j : Point) : ℕ :=
  if G.e i j = true ∧ c i = c j then 1 else 0

def block (U V : Bag) (c : Point → Bool) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ V, G.mark c i j

lemma block_symm (U V : Bag) (c : Point → Bool) :
    G.block U V c = G.block V U c := by
  unfold block
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mark,G.symmetric j i,eq_comm (a := c j)]

lemma block_zero (b : Bool) (c : Point → Bool) :
    G.block (G.L b) (G.L b) c = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  simp [mark,G.independent b i hi j hj]

lemma block_cut (b : Bool) (c : Point → Bool) :
    34 ≤ 2 * (G.block (G.L b) (G.L (!b)) c +
      G.block (G.L b) G.X c + G.block (G.L (!b)) G.X c) + G.block G.X G.X c := by
  have hz (U : Bag) : (∑ i ∈ U, ∑ j, G.mark c i j) =
      G.block U (G.L b) c + G.block U (G.L (!b)) c + G.block U G.X c := by
    simp only [block,← sum_add_distrib]
    exact sum_congr rfl fun i _ => G.partition b _
  have h : 34 ≤ ∑ i, ∑ j, G.mark c i j := G.bad c
  rw [G.partition b,hz,hz,hz,G.block_zero,G.block_zero,
    G.block_symm (G.L (!b)) (G.L b),G.block_symm G.X (G.L b),
    G.block_symm G.X (G.L (!b))] at h
  omega

def paint (Z : Bag) (u : Point → Bool) (i : Point) : Bool :=
  if i ∈ G.X then decide (i ∈ Z) else u i

def mix (Z : Bag) (u : Point → Bool) (i : Point) : ℕ :=
  if u i then (G.t i ∩ Z).card else (G.t i \ Z).card

def cost (Z : Bag) := G.block G.X G.X (G.paint Z (fun _ => false))

lemma paint_ext (Z : Bag) (u : Point → Bool) (b : Bool) :
    G.block (G.L b) G.X (G.paint Z u) = ∑ i ∈ G.L b, G.mix Z u i := by
  refine sum_congr rfl fun i hi => ?_
  have hn := G.out hi
  have h : ((G.X.filter fun j => G.e i j = true ∧ G.paint Z u i = G.paint Z u j)) =
      if u i then G.t i ∩ Z else G.t i \ Z := by
    ext j
    by_cases hj : j ∈ G.X
    · cases huw : u i <;> simp [paint,hn,hj,huw,G.ext i j hj]
    · have ho : j ∉ G.t i := fun h => hj (G.sub i h)
      cases huw : u i <;> simp [hj,ho]
  simp only [mark,← card_filter,h]
  cases hu : u i <;> simp [mix,hu]

lemma paint_cut (b : Bool) (Z : Bag) (u : Point → Bool)
    (h : ℕ) (hc : G.cost Z ≤ 2 * h) :
    17 ≤ (∑ i ∈ G.L b, (G.L (!b) |>.filter fun j =>
      G.e i j = true ∧ u i = u j).card) +
      (∑ i ∈ G.L b, G.mix Z u i) + (∑ i ∈ G.L (!b), G.mix Z u i) + h := by
  have he : G.block G.X G.X (G.paint Z u) = G.cost Z := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    simp [mark,paint,hi,hj]
  have hp : G.block (G.L b) (G.L (!b)) (G.paint Z u) =
      ∑ i ∈ G.L b, ((G.L (!b)).filter fun j => G.e i j = true ∧ u i = u j).card := by
    refine sum_congr rfl fun i hi => ?_
    rw [card_filter]
    refine sum_congr rfl fun j hj => ?_
    simp [mark,paint,G.out hi,G.out hj]
  have ha := G.block_cut b (G.paint Z u)
  rw [he,hp,G.paint_ext,G.paint_ext] at ha
  omega

lemma basic (b : Bool) (Z : Bag) (h : ℕ) (hc : G.cost Z ≤ 2 * h) :
    17 ≤ G.tally b Z + G.tally (!b) (G.X \ Z) + h := by
  let u (i : Point) := decide (i ∈ G.L b)
  have hu (i : Point) (hi : i ∈ G.L b) : u i = true := by simp [u,hi]
  have hv (i : Point) (hi : i ∈ G.L (!b)) : u i = false := by
    have ho : i ∉ G.L b := fun h => disjoint_left.mp (G.apart b) h hi
    simp [u,ho]
  have he : (∑ i ∈ G.L b, ((G.L (!b)).filter fun j => G.e i j = true ∧ u i = u j).card) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun j hj => by simp [hu i hi,hv j hj]
  have ha : (∑ i ∈ G.L b, G.mix Z u i) = G.tally b Z :=
    sum_congr rfl fun i hi => by simp [mix,hu i hi]
  have hb : (∑ i ∈ G.L (!b), G.mix Z u i) = G.tally (!b) (G.X \ Z) := by
    refine sum_congr rfl fun i hi => ?_
    simp only [mix,hv i hi,Bool.false_eq_true,if_false]
    congr 1
    ext x
    simp only [mem_sdiff,mem_inter]
    exact ⟨fun hx => ⟨hx.1,G.sub i hx.1,hx.2⟩,fun hx => ⟨hx.1,hx.2.2⟩⟩
  have hh := G.paint_cut b Z u h hc
  rw [he,zero_add,ha,hb] at hh
  exact hh

lemma proper (Z : Bag)
    (hp : ∀ i ∈ G.X, ∀ j ∈ G.t i, (i ∈ Z ↔ j ∈ Z) → False) :
    G.cost Z = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  rw [mark,if_neg]
  rintro ⟨he,hc⟩
  simp [paint,hi,hj] at hc
  exact hp i hi j ((G.ext i j hj).mp he) hc

lemma any_cost (Z : Bag) : G.cost Z ≤ ∑ x ∈ G.X, (G.t x).card := by
  refine sum_le_sum fun i hi => ?_
  simp only [mark,← card_filter]
  exact card_le_card fun j hj =>
    (G.ext i j (mem_filter.mp hj).1).mp (mem_filter.mp hj).2.1

lemma total (b : Bool) (h : ℕ) (hh : (∑ i ∈ G.X, (G.t i).card) ≤ 2*h) :
    17 ≤ (∑ i ∈ G.L b, (G.t i).card) + h := by
  have ha := G.basic b G.X h ((G.any_cost G.X).trans hh)
  have he : G.tally b G.X = ∑ i ∈ G.L b, (G.t i).card :=
    sum_congr rfl fun i _ => by rw [inter_eq_left.mpr (G.sub i)]
  simpa [he,show G.tally (!b) ∅ = 0 by simp [tally]] using ha

end Exterior.Board

/-
A frame partitions the exterior into R, S and T. Its rows record the
side and the three intersection sizes.
-/

namespace Exterior

open Finset

structure Cell where
  b : Bool
  i : ℕ
  j : ℕ
  k : ℕ
  deriving DecidableEq

def Cell.rank (x : Cell) : ℕ := x.i + x.j + x.k

def okay (r s t : ℕ) (x y : Cell) : Bool :=
  decide (x.b ≠ y.b ∧ x.i+y.i ≤ r ∧ x.j+y.j ≤ s ∧ x.k+y.k ≤ t)

structure Frame (G : Board) where
  side : Bool
  R : Bag
  S : Bag
  T : Bag
  first : Disjoint R S
  last : Disjoint (R ∪ S) T
  span : R ∪ S ∪ T = G.X

namespace Frame
variable {G : Board} (F : Frame G)

def D : Bag := G.Xᶜ

def L (b : Bool) := G.L (if b then !F.side else F.side)

lemma opp (b : Bool) : F.L (!b) = G.L (!(if b then !F.side else F.side)) := by
  cases b <;> simp [L]

lemma apart (b : Bool) : Disjoint (F.L b) (F.L (!b)) := by
  rw [F.opp]
  exact G.apart _

lemma cover (b : Bool) : F.L b ∪ F.L (!b) = G.Xᶜ := by
  rw [F.opp]
  exact G.part _

lemma parent (b : Bool) : F.L b ⊆ G.Xᶜ := by
  rw [← F.cover b]; exact subset_union_left

lemma lengths (b : Bool) : (F.L b).card + (F.L (!b)).card = 17 := by
  rw [F.opp]
  exact G.sides _

def cell (u : Point) : Cell :=
  ⟨decide (u ∈ F.L true), (G.t u ∩ F.R).card, (G.t u ∩ F.S).card, (G.t u ∩ F.T).card⟩

lemma tag {b : Bool} {u : Point} (hu : u ∈ F.L b) : (F.cell u).b = b := by
  cases b
  · have hn : u ∉ F.L true := disjoint_left.mp (F.apart false) hu
    simp [cell,hn]
  · simp [cell,hu]

lemma locate {u : Point} (hu : u ∈ G.Xᶜ) : u ∈ F.L (F.cell u).b := by
  rw [← F.cover true,mem_union] at hu
  rcases hu with h|h <;> rw [F.tag h] <;> exact h

lemma rank (u : Point) : (F.cell u).rank = (G.t u).card := by
  unfold Cell.rank cell
  change (G.t u ∩ F.R).card + (G.t u ∩ F.S).card + (G.t u ∩ F.T).card = _
  rw [← card_union_of_disjoint (F.first.mono (inter_subset_right) (inter_subset_right)),
    ← inter_union_distrib_left,← card_union_of_disjoint
      (F.last.mono (inter_subset_right) (inter_subset_right)),
    ← inter_union_distrib_left,F.span,inter_eq_left.mpr (G.sub u)]

lemma parts {b : Bool} {u v : Point} (hu : u ∈ F.L b) (hv : v ∈ F.L (!b))
    (h : G.e u v = true) : okay F.R.card F.S.card F.T.card (F.cell u) (F.cell v) = true := by
  have hd := (G.cross _ u hu v (by rw [F.opp] at hv; exact hv)).mp h
  have he (A : Bag) : (G.t u ∩ A).card + (G.t v ∩ A).card ≤ A.card := by
    rw [← card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  rw [okay,decide_eq_true_eq,F.tag hu,F.tag hv]
  exact ⟨by cases b <;> decide,he _,he _,he _⟩

def sum (w : Cell → ℕ) : ℕ := ∑ i ∈ G.Xᶜ, w (F.cell i)

def num (f : Cell → Bool) : ℕ := (G.Xᶜ.filter fun i => f (F.cell i)).card

def pick (b : Bool) (w : Cell → ℕ) (x : Cell) : ℕ := if x.b = b then w x else 0

lemma sum_side (b : Bool) (w : Cell → ℕ) :
    F.sum (pick b w) = ∑ i ∈ F.L b, w (F.cell i) := by
  unfold sum
  rw [← F.cover b, sum_union (F.apart b)]
  have hz : (∑ i ∈ F.L (!b), pick b w (F.cell i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    simp [pick,F.tag hi]
  rw [hz, add_zero]
  exact sum_congr rfl fun i hi => by simp [pick,F.tag hi]

lemma sum_split (b : Bool) (w : Cell → ℕ) : F.sum w =
    (∑ i ∈ F.L b, w (F.cell i)) + ∑ i ∈ F.L (!b), w (F.cell i) := by
  unfold sum
  rw [← F.cover b, sum_union (F.apart b)]

lemma num_iff (f : Cell → Bool) : 0 < F.num f ↔ ∃ i ∈ G.Xᶜ, f (F.cell i) = true := by
  simp [num,card_pos,Finset.Nonempty]

lemma degree {u : Point} (hu : u ∈ G.Xᶜ) :
    G.deg u ≤ (F.cell u).rank + F.num (okay F.R.card F.S.card F.T.card (F.cell u)) := by
  have h := F.locate hu
  have hd : G.deg u = hits (F.L (!(F.cell u).b)) (G.e u) + (G.t u).card := by
    rw [F.opp]; exact G.deg_row h
  rw [hd,F.rank,add_comm]
  refine Nat.add_le_add_left (card_le_card ?_) _
  intro v hv
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨F.parent _ hv,F.parts h hv he⟩

end Frame
end Exterior

namespace Exterior

open Finset

def upper (f : Cell → ℕ) (n : ℕ) : Term Cell := ⟨fun x => f x,n⟩
def lower (f : Cell → ℕ) (n : ℕ) : Term Cell := ⟨fun x => -(f x : ℤ),-(n:ℤ)⟩
def one (p : Cell → Bool) (x : Cell) : ℕ := if p x then 1 else 0
def flag (c : Cell) := one fun x => decide (x = c)
def pop (c : Cell) := lower (flag c) 1
def splitCell (c : Cell) (n : ℕ) := [upper (flag c) n,lower (flag c) (n+1)]

namespace Frame

variable {G : Board} (F : Frame G)

abbrev Real (a : Term Cell) := Good G.Xᶜ F.cell a
abbrev Accept (r : List (Term Cell)) := Fires G.Xᶜ F.cell r

lemma up (w : Cell → ℕ) (n : ℕ) : F.Real (upper w n) ↔ F.sum w ≤ n := by
  simp [Real,Good,upper,sum,← Nat.cast_sum]

lemma down (w : Cell → ℕ) (n : ℕ) : F.Real (lower w n) ↔ n ≤ F.sum w := by
  simp [Real,Good,lower,sum,sum_neg_distrib,← Nat.cast_sum]

lemma one_sum (f : Cell → Bool) : F.sum (one f) = F.num f := by
  simp only [sum,one,num,card_filter]

lemma count_iff (c : Cell) : F.Real (pop c) ↔ ∃ i ∈ G.Xᶜ, F.cell i = c := by
  rw [pop,F.down,flag,F.one_sum]
  change 0 < _ ↔ _
  simp only [F.num_iff,decide_eq_true_eq]

lemma split_accepted (c : Cell) (n : ℕ) : F.Accept (splitCell c n) := by
  by_cases h : F.sum (flag c) ≤ n
  · exact ⟨_, List.mem_cons_self, (F.up _ _).mpr h⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, (F.down _ _).mpr (by omega)⟩

lemma no_cell (c : Cell) (h : ¬ ∃ i ∈ G.Xᶜ, F.cell i = c) :
    F.Real (upper (flag c) 0) := by
  have hn := mt (F.count_iff c).mp h
  rw [F.up]
  rw [pop,F.down] at hn
  omega

lemma empty (b : Bool) : F.Real (pop ⟨b,0,0,0⟩) := by
  obtain ⟨i,hi,he⟩ : ∃ i ∈ F.L b, G.t i = ∅ := G.empty _
  rw [F.count_iff]
  have ht := F.tag hi
  refine ⟨i,F.parent _ hi,?_⟩
  simp only [cell] at ht ⊢
  simp [he,ht]

lemma size_up (b : Bool) :
    F.Real (upper (one fun x => decide (x.b = b)) (F.L b).card) := by
  have h := F.sum_side b (fun _ => 1)
  rw [F.up]
  simpa [sum,pick,one] using h.le

lemma size_low (b : Bool) :
    F.Real (lower (one fun x => decide (x.b = b)) (F.L b).card) := by
  have h := F.sum_side b (fun _ => 1)
  rw [F.down]
  simpa [sum,pick,one] using h.ge

end Frame

def neigh (r s t : ℕ) (c : Cell) := one (okay r s t c)

def localDegree (r s t : ℕ) (c : Cell) :=
  [upper (flag c) 0,lower (neigh r s t c) (7-c.rank)]

def many (r s t : ℕ) (c : Cell) := lower (neigh r s t c) (8-c.rank)

def selectRows (cs : List Cell) := one (fun x => decide (x ∈ cs))

def capRows (r s t : ℕ) (cs : List Cell) :=
  upper (selectRows cs) 9 :: cs.map (many r s t)

namespace Frame

variable {G : Board} (F : Frame G)

lemma push (c : Cell) (r : List (Term Cell))
    (h : ∀ i ∈ G.Xᶜ, F.cell i = c → F.Accept r) :
    F.Accept (upper (flag c) 0 :: r) := by
  by_cases hc : ∃ i ∈ G.Xᶜ, F.cell i = c
  · rcases hc with ⟨i,hi,he⟩
    obtain ⟨a,ha,hg⟩ := h i hi he
    exact ⟨a,List.mem_cons_of_mem _ ha,hg⟩
  exact ⟨_,List.mem_cons_self,F.no_cell c hc⟩

lemma local_degree (c : Cell) :
    F.Accept (localDegree F.R.card F.S.card F.T.card c) := by
  apply F.push
  rintro i hi rfl
  refine ⟨_,List.mem_cons_self,(F.down _ _).mpr ?_⟩
  rw [neigh,F.one_sum]
  have h := F.degree hi
  have hm : 7 ≤ G.deg i := G.minD i
  omega

lemma high (cs : List Cell)
    (h : ¬ F.Accept (cs.map (many F.R.card F.S.card F.T.card))) :
    ∀ i ∈ G.Xᶜ, F.cell i ∈ cs → G.deg i ≤ 7 := by
  intro i hi hc
  by_contra! hm
  apply h
  refine ⟨_,List.mem_map_of_mem (f := many F.R.card F.S.card F.T.card) hc,?_⟩
  apply (F.down _ _).mpr
  rw [neigh,F.one_sum]
  have := F.degree hi
  omega

lemma low (cs : List Cell) :
    F.Accept (capRows F.R.card F.S.card F.T.card cs) := by
  by_cases h : F.Accept (cs.map (many F.R.card F.S.card F.T.card))
  · exact ⟨_,List.mem_cons_of_mem _ h.choose_spec.1,h.choose_spec.2⟩
  refine ⟨_,List.mem_cons_self,(F.up _ _).mpr ?_⟩
  rw [selectRows,F.one_sum]
  apply le_trans _ G.low
  apply card_le_card
  intro i hi
  have hmem := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,F.high cs h i hmem.1 (of_decide_eq_true hmem.2)⟩

end Frame
end Exterior

/-
For any collection of row types forced to have degree seven, its
multiplicity and the degree deficit of the exterior together cost at
most nine vertices.
-/

namespace Exterior

open Finset

def shortfall (h : ℕ) (cs : List Cell) : Term Cell :=
  ⟨fun c => (selectRows cs c : ℤ) - c.rank, (2:ℤ)*h - 31⟩
def capAll (r s t h : ℕ) (cs : List Cell) :=
  shortfall h cs :: cs.map (many r s t)

namespace Frame
variable {G : Board} (F : Frame G)

lemma sum_deg (Z : Bag) (hs : Z ⊆ G.X) :
    (∑ i ∈ Z, G.deg i) =
      (∑ i ∈ G.Xᶜ, (G.t i ∩ Z).card) + (∑ i ∈ Z, (G.t i).card) := by
  have he : (∑ i ∈ Z, G.deg i) =
      ∑ i ∈ Z, (G.nt false i + G.nt true i + (G.t i).card) :=
    sum_congr rfl fun i hi => G.deg_x false (hs hi)
  rw [he, sum_add_distrib, sum_add_distrib, ← G.tally_eq, ← G.tally_eq,
    ← G.part false, sum_union (G.apart false)]
  rfl

lemma global_deg :
    (∑ i ∈ G.X, G.deg i) = F.sum Cell.rank + (∑ i ∈ G.X, (G.t i).card) := by
  rw [sum_deg G.X (Subset.refl _)]
  congr 1
  exact sum_congr rfl fun i _ => by rw [F.rank, inter_eq_left.mpr (G.sub i)]

lemma enough (Z : Bag) (hs : Z ⊆ G.X) :
    7 * Z.card ≤ (∑ i ∈ G.Xᶜ, (G.t i ∩ Z).card) + (∑ i ∈ Z, (G.t i).card) := by
  rw [← sum_deg Z hs]
  calc
    _ = ∑ _ ∈ Z, (7 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => G.minD i

lemma lower_rank (e : ℕ) (he : (∑ i ∈ G.X, (G.t i).card) ≤ e) :
    F.Real (lower Cell.rank (35-e)) := by
  rw [F.down]
  have ha : 7 * G.X.card ≤ ∑ i ∈ G.X, G.deg i := by
    rw [sum_deg G.X (Subset.refl _)]
    exact enough _ (Subset.refl _)
  rw [G.sizeX,F.global_deg] at ha
  omega

lemma budget (cs : List Cell) (h : ℕ) (he : (∑ i ∈ G.X, (G.t i).card) ≤ 2*h)
    (hl : ∀ i ∈ G.Xᶜ, F.cell i ∈ cs → G.deg i ≤ 7) :
    F.Real (shortfall h cs) := by
  let W := G.X.filter fun i => G.deg i ≤ 7
  let B := G.Xᶜ.filter fun i => decide (F.cell i ∈ cs) = true
  have hc : B.card + W.card ≤ 9 := by
    have hd : Disjoint B W := by
      rw [disjoint_left]
      exact fun i hi hj => (mem_compl.mp (mem_filter.mp hi).1) (mem_filter.mp hj).1
    rw [← card_union_of_disjoint hd]
    apply le_trans _ G.low
    refine card_le_card ?_
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with hb|hw
    · exact hl i (mem_filter.mp hb).1 (of_decide_eq_true (mem_filter.mp hb).2)
    exact (mem_filter.mp hw).2
  have hx : 40 ≤ (∑ i ∈ G.X, G.deg i) + W.card := by
    unfold W
    rw [card_filter, ← sum_add_distrib]
    calc
      40 = ∑ _ ∈ G.X, (8 : ℕ) := by simp [G.sizeX]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        have hm : 7 ≤ G.deg i := G.minD i
        split <;> omega
  have hb : F.sum (selectRows cs) = B.card := F.one_sum _
  rw [F.global_deg] at hx
  change ((∑ i ∈ G.Xᶜ, ((selectRows cs (F.cell i) : ℤ) - (F.cell i).rank)) ≤
    (2:ℤ)*h-31)
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  change (F.sum (selectRows cs) : ℤ) - F.sum Cell.rank ≤ _
  omega
lemma cap (cs : List Cell) (h : ℕ) (he : (∑ i ∈ G.X, (G.t i).card) ≤ 2*h) :
    F.Accept (capAll F.R.card F.S.card F.T.card h cs) := by
  by_cases hn : F.Accept (cs.map (many F.R.card F.S.card F.T.card))
  · exact ⟨_,List.mem_cons_of_mem _ hn.choose_spec.1,hn.choose_spec.2⟩
  exact ⟨_, List.mem_cons_self,F.budget cs h he (F.high cs hn)⟩

end Frame
end Exterior

/-
For each row on a chosen side put an allowance on its neighbours of
the same color across the two sides. Either an allowance is exceeded or
the sum of the allowances and the incidence costs is at least seventeen
minus the internal cost in the exterior.
-/

namespace Exterior

open Finset

structure Paint where
  src : Bool
  mono : Bool
  red : Cell → Bool
  quota : Cell → ℕ

def Paint.charge (p : Paint) (x : Cell) : ℕ :=
  if p.mono then (if p.red x then x.rank else 0)
  else if p.red x then x.i else x.j+x.k

def Paint.fee (p : Paint) (x : Cell) : ℕ :=
  (if x.b = p.src then p.quota x else 0) + p.charge x

def Paint.contacts (p : Paint) (r s t : ℕ) (x y : Cell) : Bool :=
  okay r s t x y && decide (p.red x = p.red y)

def Paint.over (p : Paint) (r s t : ℕ) (x : Cell) :=
  lower (one (p.contacts r s t x)) (p.quota x + 1)

namespace Frame

variable {G : Board} (F : Frame G)

def Z (p : Paint) := if p.mono then G.X else F.R

lemma mix_charge (p : Paint) (u : Point) :
    G.mix (F.Z p) (fun i => p.red (F.cell i)) u = p.charge (F.cell u) := by
  have he : (G.t u \ F.R).card = (F.cell u).j + (F.cell u).k := by
    have hs := card_sdiff_add_card_inter (G.t u) F.R
    have hr := F.rank u
    change (G.t u \ F.R).card + (F.cell u).i = (G.t u).card at hs
    unfold Cell.rank at hr
    omega
  have hx : G.t u \ G.X = ∅ := sdiff_eq_empty_iff_subset.mpr (G.sub u)
  cases hm : p.mono <;> cases hc : p.red (F.cell u) <;>
    simp only [Board.mix,Z,Paint.charge,hm,hc,Bool.false_eq_true,if_false,if_true,
      hx,card_empty,he,inter_eq_left.mpr (G.sub u),F.rank]; rfl

def mates (p : Paint) (i : Point) :=
  ((F.L (!p.src)).filter fun j => G.e i j = true ∧ p.red (F.cell i) = p.red (F.cell j)).card

lemma mates_compatible (p : Paint) {i : Point} (hi : i ∈ F.L p.src) :
    F.mates p i ≤ F.num (p.contacts F.R.card F.S.card F.T.card (F.cell i)) := by
  apply card_le_card
  intro j hj
  obtain ⟨hj,hij,hc⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨F.parent _ hj, ?_⟩
  simp [Paint.contacts,F.parts hi hj hij,hc]

lemma charge_bound (p : Paint) (h : ℕ) (hc : G.cost (F.Z p) ≤ 2*h)
    (hq : ∀ i ∈ F.L p.src, F.mates p i ≤ p.quota (F.cell i)) :
    F.Real (lower p.fee (17-h)) := by
  have ha : 17 ≤ (∑ i ∈ F.L p.src, F.mates p i) +
      (∑ i ∈ F.L p.src, p.charge (F.cell i)) +
      (∑ i ∈ F.L (!p.src), p.charge (F.cell i)) + h := by
    simp_rw [← F.mix_charge]
    unfold mates
    rw [F.opp]
    exact G.paint_cut _ _ _ _ hc
  have hb : F.sum p.fee = (∑ i ∈ F.L p.src, p.quota (F.cell i)) + F.sum p.charge := by
    rw [← F.sum_side]
    simp only [sum,Paint.fee,pick,sum_add_distrib]
  have hs := sum_le_sum hq
  rw [F.down,hb,F.sum_split p.src]
  omega

lemma charge_rule (p : Paint) (h : ℕ) (hc : G.cost (F.Z p) ≤ 2*h)
    (xs : List Cell) (he : ∀ i ∈ F.L p.src, F.cell i ∈ xs ∨
      (F.L (!p.src)).card ≤ p.quota (F.cell i)) :
    F.Accept ((xs.map (p.over F.R.card F.S.card F.T.card)) ++ [lower p.fee (17-h)]) := by
  by_cases hq : ∀ i ∈ F.L p.src, F.mates p i ≤ p.quota (F.cell i)
  · exact ⟨_,List.mem_append_right _ List.mem_cons_self,F.charge_bound p h hc hq⟩
  push Not at hq
  obtain ⟨i,hi,hn⟩ := hq
  have hx := (he i hi).resolve_right (fun h => (not_lt_of_ge
    ((card_filter_le _ _).trans h)) hn)
  refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem
    (f := p.over F.R.card F.S.card F.T.card) hx),?_⟩
  apply (F.down _ _).mpr
  rw [F.one_sum]
  exact hn.trans_le (F.mates_compatible p hi)

end Frame
end Exterior

namespace Exterior
open Finset

def capOne (r s t h : ℕ) (w : Cell → ℕ) (cs : List Cell) :=
  (⟨fun c => (selectRows cs c : ℤ) - w c,(h:ℤ)+1⟩ : Term Cell) :: cs.map (many r s t)
namespace Frame
variable {G : Board} (F : Frame G)

lemma oneCap (cs : List Cell) (x : Point) (hx : x ∈ G.X) (h : ℕ) (ht : (G.t x).card = h)
    (w : Cell → ℕ) (hw : ∀ i ∈ G.Xᶜ, w (F.cell i) = (G.t i ∩ {x}).card) :
    F.Accept (capOne F.R.card F.S.card F.T.card h w cs) := by
  by_cases hn : F.Accept (cs.map (many F.R.card F.S.card F.T.card))
  · exact ⟨_,List.mem_cons_of_mem _ hn.choose_spec.1,hn.choose_spec.2⟩
  refine ⟨_, List.mem_cons_self, ?_⟩
  let W := ({x} : Bag).filter fun i => G.deg i ≤ 7
  let B := G.Xᶜ.filter fun i => decide (F.cell i ∈ cs) = true
  have hc : B.card + W.card ≤ 9 := by
    have hd : Disjoint B W := by
      rw [disjoint_left]
      exact fun i hi hj => (mem_compl.mp (mem_filter.mp hi).1) (singleton_subset_iff.mpr hx (mem_filter.mp hj).1)
    rw [← card_union_of_disjoint hd]
    apply le_trans _ G.low
    refine card_le_card ?_
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with hb|hw
    · exact F.high cs hn i (mem_filter.mp hb).1 (of_decide_eq_true (mem_filter.mp hb).2)
    exact (mem_filter.mp hw).2
  have hdeg : G.deg x = F.sum w + h := by
    have hp := sum_deg ({x} : Bag) (singleton_subset_iff.mpr hx)
    rw [sum_singleton,sum_singleton,ht] at hp
    rw [hp,sum,sum_congr rfl hw]
  have hx' : 8 ≤ G.deg x + W.card := by
    by_cases h : G.deg x ≤ 7
    · have he : W.card = 1 := by simp only [W,card_filter,sum_singleton,h,if_true]
      have hm : 7 ≤ G.deg x := G.minD x
      omega
    omega
  have hb : F.sum (selectRows cs) = B.card := F.one_sum _
  change ((∑ i ∈ G.Xᶜ, ((selectRows cs (F.cell i) : ℤ) - w (F.cell i))) ≤ (h:ℤ) + 1)
  rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  change (F.sum (selectRows cs) : ℤ) - F.sum w ≤ _
  omega

end Frame
end Exterior

/-
If the exterior has just one edge, use its two endpoints as separate
coordinates. An opposite row hitting only the shared endpoint consumes a
nonedge but cannot contribute to the degree of an isolated column.
-/

namespace Exterior

open Finset

def off (x y : Cell) : Bool :=
  decide (y.i = 0 ∧ (1 < x.j+y.j ∨ 1 < x.k+y.k))

def spent (x y : Cell) : Bool := decide (y.b ≠ x.b) && off x y
def active (x y : Cell) : Bool := decide (y.b = x.b ∧ 0 < y.i)

def expense (q : ℕ) (x : Cell) : Term Cell :=
  ⟨fun y => (one (spent x) y : ℤ) - one (active x) y, (q:ℤ) + x.rank - 14⟩

def exposure (q : ℕ) (x : Cell) := [upper (flag x) 0, expense q x]

namespace Frame
variable {G : Board} (F : Frame G)

lemma block_bound (A B C U : Bag) (ha : A ⊆ U) (hb : B ⊆ U) (hc : C ⊆ U)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    A.card+B.card+C.card ≤ U.card := by
  rw [← card_union_of_disjoint hab,← card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩)]
  exact card_le_card (union_subset (union_subset ha hb) hc)

lemma exposure_valid (hR : ∀ z ∈ F.R, G.t z = ∅)
    (hs : F.S.card = 1) (ht : F.T.card = 1)
    (x : Cell) (hx : 0 < x.i) :
    F.Accept (exposure (F.L (!x.b)).card x) := by
  apply F.push
  intro i hi he
  have hiL : i ∈ F.L x.b := he ▸ F.locate hi
  have hp : 0 < (G.t i ∩ F.R).card := by
    change 0 < (F.cell i).i
    rw [he]; exact hx
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨hzi,hzR⟩ := mem_inter.mp hz
  have hzX : z ∈ G.X := G.sub i hzi
  let A := touch (F.L x.b) G.t z
  let B := touch (F.L (!x.b)) G.t z
  let C := (F.L (!x.b)).filter fun j => G.e i j = true
  let D := G.Xᶜ.filter fun j => spent x (F.cell j) = true
  have ha : A.card ≤ F.num (active x) := by
    apply card_le_card
    intro j hj
    obtain ⟨hj,hzj⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨F.parent _ hj,?_⟩
    simp only [active,decide_eq_true_eq,F.tag hj,true_and]
    exact card_pos.mpr ⟨z,mem_inter.mpr ⟨hzj,hzR⟩⟩
  have hD : D ⊆ F.L (!x.b) := by
    intro j hj
    have h := F.locate (mem_filter.mp hj).1
    have hh := (mem_filter.mp hj).2
    simp only [spent,Bool.and_eq_true,decide_eq_true_eq] at hh
    have hq : (F.cell j).b = !x.b := by
      revert hh
      cases x.b <;> cases (F.cell j).b <;> simp
    rwa [hq] at h
  have hb : Disjoint B C := by
    rw [disjoint_left]
    intro j hj hj'
    have hxj := (mem_filter.mp hj).2
    have hs := G.tri i j z (mem_filter.mp hj').2 ((G.ext i z hzX).mpr hzi)
    rw [(G.ext j z hzX).mpr hxj] at hs
    contradiction
  have hc : Disjoint C D := by
    rw [disjoint_left]
    intro j hj hj'
    have h := F.parts hiL (hD hj') (mem_filter.mp hj).2
    simp only [he,okay,hs,ht,decide_eq_true_eq] at h
    have hd := (mem_filter.mp hj').2
    simp only [spent,off,Bool.and_eq_true,decide_eq_true_eq] at hd
    omega
  have hd : Disjoint B D := by
    rw [disjoint_left]
    intro j hj hj'
    have hm : 0 < (F.cell j).i :=
      card_pos.mpr ⟨z,mem_inter.mpr ⟨(mem_filter.mp hj).2,hzR⟩⟩
    have hh := (mem_filter.mp hj').2
    simp only [spent,off,Bool.and_eq_true,decide_eq_true_eq] at hh
    omega
  have hsum := block_bound B C D (F.L (!x.b)) (filter_subset _ _) (filter_subset _ _)
    hD hb hd hc
  have hzi' : 7 ≤ A.card + B.card := by
    have hg : 7 ≤ G.deg z := G.minD z
    rw [G.deg_x (if x.b then !F.side else F.side) hzX,hR z hzR,card_empty,add_zero] at hg
    unfold B
    rw [F.opp]
    exact hg
  have hci : 7 ≤ C.card + x.rank := by
    have hg : 7 ≤ G.deg i := G.minD i
    rw [G.deg_row hiL,← F.rank,he] at hg
    unfold C
    rw [F.opp]
    exact hg
  refine ⟨_,List.mem_cons_self,?_⟩
  change (∑ j ∈ G.Xᶜ, ((one (spent x) (F.cell j) : ℤ) - one (active x) (F.cell j))) ≤
    ((F.L (!x.b)).card : ℤ) + x.rank - 14
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
  change (F.sum (one (spent x)) : ℤ) - F.sum (one (active x)) ≤ _
  rw [F.one_sum,F.one_sum]
  change (D.card : ℤ) - F.num (active x) ≤ _
  omega

end Frame
end Exterior

namespace Exterior
open Finset

def toward (b : Bool) (f g : Cell → ℕ) (x : Cell) := if x.b = b then f x else g x

namespace Frame
variable {G : Board} (F : Frame G)

lemma toward_sum (b : Bool) (f g : Cell → ℕ) :
    F.sum (toward b f g) = (∑ i ∈ F.L b, f (F.cell i)) +
      ∑ i ∈ F.L (!b), g (F.cell i) := by
  rw [F.sum_split b]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [toward,F.tag hi]
  · exact sum_congr rfl fun i hi => by simp [toward,F.tag hi]

lemma total_valid (b : Bool) (h : ℕ) (he : (∑ i ∈ G.X, (G.t i).card) ≤ 2*h) :
    F.Real (lower (pick b Cell.rank) (17-h)) := by
  rw [F.down,F.sum_side]
  simp_rw [F.rank]
  exact Nat.sub_le_iff_le_add.mpr (G.total _ _ he)

lemma basic_valid (b : Bool) (Z : Bag) (f g : Cell → ℕ)
    (hf : ∀ i, f (F.cell i) = (G.t i ∩ Z).card)
    (hg : ∀ i, g (F.cell i) = (G.t i ∩ (G.X \ Z)).card)
    (hz : G.cost Z = 0) :
    F.Real (lower (toward b f g) 17) := by
  rw [F.down,F.toward_sum,F.opp]
  simp_rw [hf,hg]
  exact G.basic _ Z 0 (by simp [hz])

lemma primary (b : Bool) (ht : F.T = ∅) (hz : G.cost F.R = 0) :
    F.Real (lower (toward b Cell.i Cell.j) 17) := by
  have hs : G.X \ F.R = F.S := by
    rw [← F.span,ht,union_empty]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun hm => disjoint_left.mp F.first hm h⟩⟩
  apply F.basic_valid b F.R _ _ (fun _ => rfl) _ hz
  intro i
  rw [hs]; rfl

lemma side_min (b : Bool) (x : Point) (hx : x ∈ G.X)
    (f : Cell → ℕ) (hf : ∀ i, f (F.cell i) = (G.t i ∩ {x}).card) :
    F.Real (lower (pick b f) 1) := by
  rw [F.down,F.sum_side]
  simp_rw [hf]
  change 1 ≤ G.tally (if b then !F.side else F.side) {x}
  rw [G.tally_eq,sum_singleton]
  exact G.pos _ hx

lemma side_tot (x : Point) (hx : x ∈ G.X) (h : ℕ) (ht : (G.t x).card = h)
    (f : Cell → ℕ) (hf : ∀ i, f (F.cell i) = (G.t i ∩ {x}).card) :
    F.Real (lower f (7-h)) := by
  have he := enough ({x} : Bag) (singleton_subset_iff.mpr hx)
  rw [card_singleton,sum_singleton,ht] at he
  rw [F.down,sum]
  simp_rw [hf]
  exact Nat.sub_le_iff_le_add.mpr he

lemma main_tot (h : ℕ) (ht : (∑ x ∈ F.R, (G.t x).card) = h) :
    F.Real (lower Cell.i (7*F.R.card-h)) := by
  have hs : F.R ⊆ G.X := by
    rw [← F.span]; exact (subset_union_left.trans subset_union_left)
  have he := enough _ hs
  rw [ht] at he
  rw [F.down]
  exact Nat.sub_le_iff_le_add.mpr he

lemma splitST (b : Bool) (hz : G.cost (F.R ∪ F.S) = 0) :
    F.Real (lower (toward b (fun x => x.i+x.j) Cell.k) 17) := by
  have hs : G.X \ (F.R ∪ F.S) = F.T := by
    rw [← F.span]
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun hm => disjoint_left.mp F.last (mem_union.mpr hm) h⟩⟩
  apply F.basic_valid b (F.R ∪ F.S) _ _ _ _ hz
  · intro i
    rw [inter_union_distrib_left,card_union_of_disjoint
      (F.first.mono inter_subset_right inter_subset_right)]
    rfl
  · intro i; rw [hs]; rfl

lemma splitTS (b : Bool) (hz : G.cost (F.R ∪ F.T) = 0) :
    F.Real (lower (toward b (fun x => x.i+x.k) Cell.j) 17) := by
  have hs : G.X \ (F.R ∪ F.T) = F.S := by
    rw [← F.span]
    ext x
    simp only [mem_sdiff,mem_union,not_or]
    refine ⟨fun h => ?_,fun h => ?_⟩
    · exact (h.1.resolve_right h.2.2).resolve_left h.2.1
    · exact ⟨Or.inl (Or.inr h), fun hm => disjoint_left.mp F.first hm h,
        disjoint_left.mp F.last (mem_union_right _ h)⟩
  apply F.basic_valid b (F.R ∪ F.T) _ _ _ _ hz
  · intro i
    rw [inter_union_distrib_left,card_union_of_disjoint
      (F.last.mono (inter_subset_right.trans subset_union_left) inter_subset_right)]
    rfl
  · intro i; rw [hs]; rfl

end Frame
end Exterior

/-
The seed inequalities and the available branching rules are listed
separately for each shape. A certificate only refers to entries proved
valid for that shape.
-/

namespace Exterior

open Finset

structure Deck where
  rows : List Cell
  basis : List (Term Cell)
  rules : List (List (Term Cell))

def Deck.read (P : Deck) (i : ℕ) := P.rules[i]?.getD [blank]

def Deck.done (P : Deck) (cert : ℕ) :=
  check P.rows P.read 180 P.basis.reverse none cert

namespace Frame

variable {G : Board} (F : Frame G)

theorem finish (P : Deck) (cert : ℕ)
    (rows : ∀ i ∈ G.Xᶜ, F.cell i ∈ P.rows)
    (basis : ∀ a ∈ P.basis, F.Real a)
    (rules : ∀ a ∈ P.rules, F.Accept a)
    (checked : P.done cert = true) : False := by
  refine check_sound rows (R := P.read) ?_ ?_ (by simp) checked
  · intro i
    unfold Deck.read
    cases h : P.rules[i]? with
    | none => exact ⟨_,List.mem_cons_self, by simp [Good,blank]⟩
    | some a => exact rules a (List.mem_of_getElem? h)
  · simpa using basis

lemma coord (i : Point) :
    (F.cell i).i ≤ F.R.card ∧ (F.cell i).j ≤ F.S.card ∧ (F.cell i).k ≤ F.T.card :=
  ⟨card_le_card inter_subset_right,card_le_card inter_subset_right,card_le_card inter_subset_right⟩

end Frame

def ceilSide (b : Bool) (n : ℕ) := upper (one fun x => decide (x.b = b)) n
def floorSide (b : Bool) (n : ℕ) := lower (one fun x => decide (x.b = b)) n
def basisOne (p q : ℕ) : List (Term Cell) :=
  [ceilSide false p, floorSide false p, pop ⟨false,0,0,0⟩, pop ⟨false,3,1,0⟩,
   ceilSide true q, floorSide true q, pop ⟨true,0,0,0⟩,
   lower (Frame.pick false Cell.rank) 16,
   lower (Frame.pick false Cell.j) 1, lower (Frame.pick false Cell.k) 1,
   lower (toward false (fun x => x.i+x.j) Cell.k) 17,
   lower (toward false (fun x => x.i+x.k) Cell.j) 17,
   lower (Frame.pick true Cell.rank) 16,
   lower (Frame.pick true Cell.j) 1, lower (Frame.pick true Cell.k) 1,
   lower (toward true (fun x => x.i+x.j) Cell.k) 17,
   lower (toward true (fun x => x.i+x.k) Cell.j) 17,
   lower Cell.j 6, lower Cell.i 21, lower Cell.k 6]

structure Single {G : Board} (F : Frame G) (p q : ℕ) : Prop where
  pc : (F.L false).card = p
  qc : (F.L true).card = q
  r : F.R.card = 3
  iso : ∀ z ∈ F.R, G.t z = ∅
  sx : ∃ x ∈ G.X, F.S = {x} ∧ (G.t x).card = 1
  tx : ∃ x ∈ G.X, F.T = {x} ∧ (G.t x).card = 1
  dj : ∀ i ∈ G.Xᶜ, (F.cell i).j + (F.cell i).k ≤ 1
  piv : F.Real (pop ⟨false,3,1,0⟩)
  cs : G.cost (F.R ∪ F.S) = 0
  ct : G.cost (F.R ∪ F.T) = 0
  cnt : (∑ x ∈ G.X, (G.t x).card) ≤ 2

namespace Single
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma s (H : Single F p q) : F.S.card = 1 := by obtain ⟨x,_,e,_⟩ := H.sx; rw [e,card_singleton]
lemma t (H : Single F p q) : F.T.card = 1 := by obtain ⟨x,_,e,_⟩ := H.tx; rw [e,card_singleton]

lemma basis (H : Single F p q) : ∀ a ∈ basisOne p q, F.Real a := by
  obtain ⟨x,hx,ex,dx⟩ := H.sx
  obtain ⟨y,hy,ey,dy⟩ := H.tx
  have hj (i : Point) : (F.cell i).j = (G.t i ∩ {x}).card := by rw [← ex]; rfl
  have hk (i : Point) : (F.cell i).k = (G.t i ∩ {y}).card := by rw [← ey]; rfl
  have hz : (∑ i ∈ F.R, (G.t i).card) = 0 :=
    sum_eq_zero fun i hi => by simp [H.iso i hi]
  have hr := F.main_tot 0 hz
  rw [H.r] at hr
  rw [← H.pc,← H.qc]
  simp only [basisOne,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨F.size_up false,F.size_low false,F.empty false,H.piv,F.size_up true,
    F.size_low true,F.empty true,F.total_valid false 1 H.cnt,
    F.side_min false x hx _ hj,F.side_min false y hy _ hk,F.splitST false H.cs,
    F.splitTS false H.ct,F.total_valid true 1 H.cnt,F.side_min true x hx _ hj,
    F.side_min true y hy _ hk,F.splitST true H.cs,F.splitTS true H.ct,
    F.side_tot x hx 1 dx _ hj,hr,F.side_tot y hy 1 dy _ hk⟩

lemma degree (H : Single F p q) (x : Cell) : F.Accept (localDegree 3 1 1 x) := by
  have h := F.local_degree x; rwa [H.r,H.s,H.t] at h

lemma exposure_rule (H : Single F p q) (x : Cell) (hx : 0 < x.i) :
    F.Accept (exposure (if x.b then p else q) x) := by
  have h := F.exposure_valid H.iso H.s H.t x hx
  have he : (F.L (!x.b)).card = if x.b then p else q := by
    cases x.b <;> simp [H.pc,H.qc]
  rwa [he] at h

lemma low (H : Single F p q) (cs : List Cell) : F.Accept (capRows 3 1 1 cs) := by
  have h := F.low cs; rwa [H.r,H.s,H.t] at h

lemma allCap (H : Single F p q) (cs : List Cell) : F.Accept (capAll 3 1 1 1 cs) := by
  have h := F.cap cs 1 H.cnt; rwa [H.r,H.s,H.t] at h

lemma capJ (H : Single F p q) (cs : List Cell) : F.Accept (capOne 3 1 1 1 Cell.j cs) := by
  obtain ⟨x,hx,ex,dx⟩ := H.sx
  have h := F.oneCap cs x hx 1 dx Cell.j (by intro i hi; rw [← ex]; rfl)
  rwa [H.r,H.s,H.t] at h

lemma capK (H : Single F p q) (cs : List Cell) : F.Accept (capOne 3 1 1 1 Cell.k cs) := by
  obtain ⟨x,hx,ex,dx⟩ := H.tx
  have h := F.oneCap cs x hx 1 dx Cell.k (by intro i hi; rw [← ex]; rfl)
  rwa [H.r,H.s,H.t] at h

end Single
end Exterior

namespace Exterior
open Finset

def shifted (b g : Bool) : Paint :=
  ⟨b,g,fun x => decide (x.b = b ∧ x.i ≠ 4),fun x => if x.i = 4 then 3 else 0⟩
def four (b : Bool) (x : Cell) : ℕ :=
  if x.b = b ∧ x.i = 4 then 1 else 0
def shFee (b g : Bool) (x : Cell) : ℕ :=
  (if x.b = b then (if g then x.rank else x.i) else (if g then 0 else x.j)) - four b x
def shiftOr (b g : Bool) (h : ℕ) :=
  [lower (one fun x => decide (x.b ≠ b ∧ x.i = 0)) 4, lower (shFee b g) (if g then 17-h else 17)]

namespace Frame
variable {G : Board} (F : Frame G)

lemma shift (b g : Bool) (h : ℕ) (hr : F.R.card = 4)
    (ht : F.T = ∅) (hm : ∀ i ∈ G.Xᶜ, (F.cell i).rank ≤ 4)
    (hz : G.cost F.R = 0) (he : (∑ i ∈ G.X, (G.t i).card) ≤ 2*h) :
    F.Accept (shiftOr b g h) := by
  let a := one fun x : Cell => decide (x.b ≠ b ∧ x.i = 0)
  by_cases hq : F.Real (lower a 4)
  · exact ⟨_,List.mem_cons_self,hq⟩
  have hb : ∀ i ∈ F.L b, F.mates (shifted b g) i ≤ (shifted b g).quota (F.cell i) := by
    intro i hi
    by_cases hf : (F.cell i).i = 4
    · rw [F.down] at hq
      unfold a at hq
      rw [F.one_sum] at hq
      have hh : (shifted b g).quota (F.cell i) = 3 := by simp [shifted,hf]
      rw [hh]
      apply le_trans _ (Nat.le_of_lt_succ (Nat.lt_of_not_ge hq))
      apply card_le_card
      intro j hj
      obtain ⟨hj,hij,_⟩ := mem_filter.mp hj
      have hp := F.parts hi hj hij
      simp only [okay,decide_eq_true_eq,hf,hr] at hp
      refine mem_filter.mpr ⟨F.parent _ hj, ?_⟩
      rw [decide_eq_true_eq,F.tag hj]
      exact ⟨by simp [shifted],by omega⟩
    · unfold mates
      change ((F.L (!b)).filter _).card ≤ _
      have hh : (shifted b g).quota (F.cell i) = 0 := by simp [shifted,hf]
      rw [hh,nonpos_iff_eq_zero,card_eq_zero,filter_eq_empty_iff]
      intro j hj
      simp [shifted,F.tag hi,F.tag hj,hf]
  have hc : G.cost (F.Z (shifted b g)) ≤ 2*(if g then h else 0) := by
    cases g
    · simp [Z,shifted,hz]
    · exact (G.any_cost _).trans he
  have hj := F.charge_bound _ _ hc hb
  refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
  apply (F.down _ _).mpr
  rw [F.down] at hj
  have hf : F.sum (shifted b g).fee = F.sum (shFee b g) := by
    refine sum_congr rfl fun i hi => ?_
    have hk : (F.cell i).k = 0 := by simp [cell,ht]
    have hl := hm i hi
    unfold Cell.rank at hl
    by_cases hi' : (F.cell i).b = b <;> by_cases hr' : (F.cell i).i = 4 <;>
      cases g <;> simp [shFee,four,Paint.fee,Paint.charge,shifted,Cell.rank,hk,hi',hr'] <;> omega
  rw [hf] at hj
  cases g <;> exact hj

end Frame
end Exterior

namespace Exterior
open Finset

def lookupFee (xs : List (Cell × ℕ)) (q : ℕ) (x : Cell) : ℕ :=
  match xs.find? (fun v => decide (v.1 = x)) with
  | some z => z.2
  | none => q

def rowColors (triple b : Bool) (x : Cell) : Bool :=
  if triple then decide (x.i = 0)
  else if x.b = b then decide (x.i ≤ 2) else decide (x.i = 0 ∧ x.j = 1)

def plan (triple b : Bool) (q : ℕ) (xs : List (Cell × ℕ)) : Paint :=
  ⟨b,false,rowColors triple b,lookupFee xs q⟩

def priceCheck (r s t : ℕ) (triple b : Bool) (q : ℕ) (xs : List (Cell × ℕ)) :=
  let p := plan triple b q xs
  ((xs.map Prod.fst).map (p.over r s t)) ++ [lower p.fee 17]

namespace Frame
variable {G : Board} (F : Frame G)

lemma costed (triple b : Bool) (xs : List (Cell × ℕ)) (hz : G.cost F.R = 0) :
    F.Accept (priceCheck F.R.card F.S.card F.T.card triple b (F.L (!b)).card xs) := by
  let p := plan triple b (F.L (!b)).card xs
  apply F.charge_rule p 0 (show G.cost F.R ≤ 2*0 from hz.le)
  intro i hi
  by_cases h : F.cell i ∈ xs.map Prod.fst
  · exact Or.inl h
  right
  have he : xs.find? (fun v => decide (v.1 = F.cell i)) = none := by
    rw [List.find?_eq_none]
    intro v hv
    simp only [decide_eq_true_eq]
    exact fun e => h (List.mem_map.mpr ⟨v,hv,e⟩)
  change (F.L (!b)).card ≤ lookupFee xs (F.L (!b)).card (F.cell i)
  simp [lookupFee,he]

end Frame

def basisStar (h p q : ℕ) : List (Term Cell) :=
  [ceilSide false p,floorSide false p,pop ⟨false,0,0,0⟩,pop ⟨false,4,0,0⟩,
   ceilSide true q,floorSide true q,pop ⟨true,0,0,0⟩,
   lower (Frame.pick false Cell.rank) (17-h),
   lower (toward false Cell.i Cell.j) 17,lower (Frame.pick false Cell.j) 1,
   lower (Frame.pick true Cell.rank) (17-h),
   lower (toward true Cell.i Cell.j) 17,lower (Frame.pick true Cell.j) 1,
   lower Cell.j (7-h), lower Cell.i (28-h)]

structure Star {G : Board} (F : Frame G) (h p q : ℕ) : Prop where
  pc : (F.L false).card = p
  qc : (F.L true).card = q
  r : F.R.card = 4
  sx : ∃ x ∈ G.X, F.S = {x} ∧ (G.t x).card = h
  t : F.T = ∅
  hz : G.cost F.R = 0
  cnt : (∑ x ∈ G.X, (G.t x).card) ≤ 2*h
  leaves : (∑ x ∈ F.R, (G.t x).card) = h
  rank : ∀ i ∈ G.Xᶜ, (F.cell i).rank ≤ 4
  narrow : ∀ i ∈ G.Xᶜ, (F.cell i).j = 1 → (F.cell i).i + h ≤ 4
  piv : F.Real (pop ⟨false,4,0,0⟩)

namespace Star
variable {G : Board} {F : Frame G} {h p q : ℕ}

lemma s (H : Star F h p q) : F.S.card = 1 := by
  obtain ⟨x,_,e,_⟩ := H.sx; rw [e,card_singleton]

lemma tz (H : Star F h p q) : F.T.card = 0 := by rw [H.t,card_empty]

lemma basis (H : Star F h p q) : ∀ a ∈ basisStar h p q, F.Real a := by
  obtain ⟨x,hx,ex,dx⟩ := H.sx
  have hj (i : Point) : (F.cell i).j = (G.t i ∩ {x}).card := by rw [← ex]; rfl
  have hr := F.main_tot h H.leaves
  rw [H.r] at hr
  rw [← H.pc,← H.qc]
  simp only [basisStar,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨F.size_up false,F.size_low false,F.empty false,H.piv,F.size_up true,
    F.size_low true,F.empty true,F.total_valid false h H.cnt,F.primary false H.t H.hz,
    F.side_min false x hx _ hj,F.total_valid true h H.cnt,F.primary true H.t H.hz,
    F.side_min true x hx _ hj,F.side_tot x hx h dx _ hj,hr⟩

lemma degree (H : Star F h p q) (x : Cell) : F.Accept (localDegree 4 1 0 x) := by
  have he := F.local_degree x; rwa [H.r,H.s,H.tz] at he

lemma shiftedRule (H : Star F h p q) (b g : Bool) : F.Accept (shiftOr b g h) :=
  F.shift b g h H.r H.t H.rank H.hz H.cnt

lemma price (H : Star F h p q) (b : Bool) (xs : List (Cell × ℕ)) :
    F.Accept (priceCheck 4 1 0 false b (if b then p else q) xs) := by
  have he := F.costed false b xs H.hz
  have hq : (F.L (!b)).card = if b then p else q := by
    cases b <;> simp [H.pc,H.qc]
  rwa [H.r,H.s,H.tz,hq] at he

lemma low (H : Star F h p q) (cs : List Cell) : F.Accept (capRows 4 1 0 cs) := by
  have he := F.low cs; rwa [H.r,H.s,H.tz] at he

lemma allCap (H : Star F h p q) (cs : List Cell) : F.Accept (capAll 4 1 0 h cs) := by
  have he := F.cap cs h H.cnt; rwa [H.r,H.s,H.tz] at he

lemma capJ (H : Star F h p q) (cs : List Cell) : F.Accept (capOne 4 1 0 h Cell.j cs) := by
  obtain ⟨x,hx,ex,dx⟩ := H.sx
  have he := F.oneCap cs x hx h dx Cell.j (by intro i hi; rw [← ex]; rfl)
  rwa [H.r,H.s,H.tz] at he

end Star
end Exterior

namespace Exterior

open Finset

def basisTriple (p q : ℕ) : List (Term Cell) :=
  [ceilSide false p,floorSide false p,pop ⟨false,0,0,0⟩,pop ⟨false,3,0,0⟩,
   ceilSide true q,floorSide true q,pop ⟨true,0,0,0⟩,pop ⟨true,0,2,0⟩,pop ⟨true,3,0,0⟩,
   lower (toward false Cell.i Cell.j) 17, lower (toward true Cell.i Cell.j) 17]

structure Triple {G : Board} (F : Frame G) (p q : ℕ) : Prop where
  pc : (F.L false).card = p
  qc : (F.L true).card = q
  r : F.R.card = 3
  s : F.S.card = 2
  t : F.T = ∅
  hz : G.cost F.R = 0
  rank : ∀ i ∈ G.Xᶜ, (F.cell i).rank ≤ 3
  piv : F.Real (pop ⟨false,3,0,0⟩)
  pair : F.Real (pop ⟨true,0,2,0⟩)
  next : F.Real (pop ⟨true,3,0,0⟩)

namespace Triple
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma tz (H : Triple F p q) : F.T.card = 0 := by rw [H.t,card_empty]

lemma basis (H : Triple F p q) : ∀ a ∈ basisTriple p q, F.Real a := by
  rw [← H.pc,← H.qc]
  simp only [basisTriple,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  exact ⟨F.size_up false,F.size_low false,F.empty false,H.piv,F.size_up true,
    F.size_low true,F.empty true,H.pair,H.next,F.primary false H.t H.hz,
    F.primary true H.t H.hz⟩

lemma degree (H : Triple F p q) (x : Cell) : F.Accept (localDegree 3 2 0 x) := by
  have he := F.local_degree x; rwa [H.r,H.s,H.tz] at he

lemma price (H : Triple F p q) (b : Bool) (xs : List (Cell × ℕ)) :
    F.Accept (priceCheck 3 2 0 true b (if b then p else q) xs) := by
  have he := F.costed true b xs H.hz
  have hq : (F.L (!b)).card = if b then p else q := by
    cases b <;> simp [H.pc,H.qc]
  rwa [H.r,H.s,H.tz,hq] at he

lemma low (H : Triple F p q) (cs : List Cell) : F.Accept (capRows 3 2 0 cs) := by
  have he := F.low cs; rwa [H.r,H.s,H.tz] at he

end Triple
end Exterior

/-
The next certificates cover both orders of the side sizes for the
single edge, the stars with two to four leaves and a partition into an
independent triple and an independent pair.
-/

namespace Exterior
def one8 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,0,0,1⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,1,0,1⟩,
  ⟨false,1,1,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,2,0,1⟩,
  ⟨false,2,1,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,3,0,1⟩,
  ⟨false,3,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,0,0,1⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,1,0,1⟩,
  ⟨true,1,1,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,2,0,1⟩,
  ⟨true,2,1,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,3,0,1⟩,
  ⟨true,3,1,0⟩], basisOne 8 9,
  [localDegree 3 1 1 ⟨true,3,0,1⟩,
  localDegree 3 1 1 ⟨true,2,0,1⟩,
  localDegree 3 1 1 ⟨true,1,0,1⟩,
  localDegree 3 1 1 ⟨false,0,0,1⟩,
  localDegree 3 1 1 ⟨false,1,0,1⟩,
  localDegree 3 1 1 ⟨false,2,0,1⟩,
  localDegree 3 1 1 ⟨false,3,0,1⟩,
  localDegree 3 1 1 ⟨true,3,1,0⟩,
  localDegree 3 1 1 ⟨true,0,0,1⟩,
  localDegree 3 1 1 ⟨true,3,0,0⟩,
  localDegree 3 1 1 ⟨true,2,1,0⟩,
  localDegree 3 1 1 ⟨false,3,1,0⟩,
  localDegree 3 1 1 ⟨false,0,1,0⟩,
  localDegree 3 1 1 ⟨true,0,1,0⟩,
  capAll 3 1 1 1 [⟨true,2,1,0⟩,⟨true,2,0,1⟩,⟨false,3,1,0⟩],
  localDegree 3 1 1 ⟨false,3,0,0⟩,
  splitCell ⟨true,2,0,1⟩ 1,
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨true,2,0,1⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩],
  capRows 3 1 1 [⟨true,2,1,0⟩,⟨false,3,1,0⟩,⟨true,2,0,1⟩,⟨false,1,0,1⟩],
  localDegree 3 1 1 ⟨true,1,1,0⟩,
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,0,1⟩],
  capRows 3 1 1 [⟨true,2,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,1⟩],
  splitCell ⟨true,0,0,0⟩ 3,
  localDegree 3 1 1 ⟨true,1,0,0⟩,
  localDegree 3 1 1 ⟨true,2,0,0⟩,
  splitCell ⟨true,3,0,0⟩ 0,
  localDegree 3 1 1 ⟨false,1,0,0⟩,
  localDegree 3 1 1 ⟨false,2,0,0⟩,
  splitCell ⟨false,3,0,1⟩ 1,
  splitCell ⟨false,3,1,0⟩ 1,
  localDegree 3 1 1 ⟨false,2,1,0⟩,
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩],
  splitCell ⟨false,1,0,1⟩ 0,
  splitCell ⟨false,0,0,1⟩ 0,
  splitCell ⟨false,0,1,0⟩ 1,
  localDegree 3 1 1 ⟨false,1,1,0⟩,
  capAll 3 1 1 1 [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩],
  capAll 3 1 1 1 [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩],
  exposure 9 ⟨false,1,0,1⟩,
  capOne 3 1 1 1 Cell.k [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩],
  splitCell ⟨true,0,0,0⟩ 1,
  splitCell ⟨false,0,0,0⟩ 3,
  splitCell ⟨true,3,0,1⟩ 1,
  splitCell ⟨true,3,1,0⟩ 0,
  splitCell ⟨false,3,1,0⟩ 2,
  capRows 3 1 1 [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,2,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
  splitCell ⟨false,1,0,0⟩ 0,
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
  capRows 3 1 1 [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,0,0,1⟩],
  splitCell ⟨true,0,0,1⟩ 1,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨true,0,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,1,1,0⟩,⟨false,2,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,1,0,1⟩],
  splitCell ⟨true,2,1,0⟩ 0,
  splitCell ⟨true,3,0,1⟩ 2,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,1,1,0⟩,⟨true,2,1,0⟩,⟨false,1,0,1⟩],
  splitCell ⟨true,3,1,0⟩ 1,
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨true,0,1,0⟩,⟨true,0,0,1⟩,⟨false,3,0,1⟩],
  splitCell ⟨false,3,0,0⟩ 0,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,0,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩,⟨true,0,1,0⟩,⟨true,3,1,0⟩]]⟩
def one8Proof : ℕ := 0x9d008200990080008a050103029c00850080008b018700980182009209000980008400085009a008d009e008005008800800090009d00a1008d060092020900860191018b01000322010f031e01030a00a100800090008a008c009d0084008e08000880008400015c002340038701100096010001080085020f030900820520018b008d0104051c0e0086021f0101009800830080018a008c009b0900098000540001ac000640003c8000c40009d008c009900840080050080008f009c00a0008c008706009702120310020602270196010f009805230200020b01940c0096010401a007000405011f0195018e032204260301018f030a0d000d8008c01070112018e0094018000960225008d02a10a000a801140082030d030301860193018c032404a00280008f0b000b8058e01130301040505a305820e9f0192068b029402870a800c000c8010b0094008c008d010001a40113008f02a000830088009101060d011000950184018903210080018e018700820086008301a5008a0192008b01941001030094008002240193018d010f0320010801110186010b0c000c8001340001fc001e4000300003240009603220326020d018f010000840108011301950a00a50080008900a1008e009000920094080008800084000950321008201870194018e0100020c011203250a00a00093008d008f008000a40091008808000880008400015c00134000830080008e030112009702a3008f009d0086028001900109011603a700870c000c80096009302a20100010d018f008a01a6008e011500910b000b8009e008c0225008401800500058032000820111010b03240200018d0186009500930a000a8008e00930090008b0112018001a30105029f0087010a0b000b80112009b020a010004090211030b0104009806220201041e020d008f01020f000f8003f40004f800064000808003d4000f780023400080009f008e009b0086008b06068702820680030d018c06a3018902a6030b0494021701840c009f01200086008200a2009702a602000113008d00830b000b800a1008e0083009400a500800600068008b00820080009300a000a4060006800a1008c00940083008000a5060088008000ac00b00090009d060293028502010202040000a80600068009b008800aa00ae0080008e0600068009600a90080009c008b00ad060006800ac008a0093009b00a8008006000680085010f00940096009101270081011a0118008700ab008d0090008e008900801000108003e4000880214021802050380021a03ab04270800a8008a008c0080040080009e00ad00b10091008906009400860080030003800af00890080009c008f00ab0600068008c0097009d008000aa00ae0600068008b00a9009c009400ad0080060006800930090012c0084009201280119011b0088008f008a008e00910095008000861000108003e400035c001a40003d000294000484003d4000a3008b009200900094009600a700800800088000840009c0080008a008b0088050005800064000974001e4000a08003c400116008f009503220088010c0186008b02800085010a019300840d019e029f022106000082021607a500840292018c01830b000b80214008103200680031306a40083019a039e01820a000a8010303950aa104020414020b010a048c010702840209031204a506800e019d04070220040a04090215058001a4021e0211018b01820c000c8000640001dc018f02a4009102a800870115011701840100009800820b00a30092008b00900094009600a7008008000880008400087008805290216008d02020192020501980100008b009403a501900e010702280080020100910184019500990224090009800014000a6008a00a20093009500800091008f080008800084000260001e40009d009f0080008a009200890086008800a300900a000a8000640004cc003c4000948002a4004800314070d0086010a028507130089088b0ba00108019108a400840e011c008c011d010a0084019404a303800110019f01030b000b8019b03120722010b031c041107000103041e02020a000a802110307018101830d80029004920f9d018603050889021b05020d000d8008c022000800094008d01a4018b0113008501020a0089009a00880080008605000580006400085018b00860192020e03a502140182020a009003a1008c02800d022000800081018d0224020b0193010500940900098000a4000990080008800870085050005800064000220001e4000378003c4000700003b4001d6000234001df400054002e2c000c4002eb000044003328000340041e0093018902060202018d021a020b018001040a009b011f00800085008e00830084008c0087090101019a01820106008d0080009e008f009c01850a000a8000a400016c0007400081029d018701090180008201040092010e022100900b008800a20080008f009e050090009700a600aa00800502a90107009602800104008d00a500a3009e0900098008300a800800300038008801120101010b009602800098022702a3008d0a000a800ac00800097008604008100930080030003800ae00800089030003800a900a201ad0180008b00920096008308000880097008100ac0090008000a8060006800ab00a70089008801010093008c008600800092009a0b000b8003a4000ab00800086008f00890500af008d0080009304028000a300a8009b00aa010c02ae009201090900098008000ad0088030003800ac008100890180009d009702280700078042b042704110101018e019400860182011c0108031800800c000c8003540002c00001400034400394002a702a301000110020d008200850081009800880184019400960d000d800384000750003740018c009b008f008101910084008302a2009703260100008b011300890e008d009c00a30227008501120081008000880901a600810084008c008601110080008b009f01020a000a8000c400016c001e4000280002c4001040128010e0180009902240095010b08012c00a8009b009900880080008d07022b00a000a700980087008502000090080008800aa008000840300038010a02a5010100980280009a01a90102009409000980084008e00aa00800400a70090018000850087022b00a0009600980900870085011c0080009e0097008901af0115008600ab00900c00ae0088008003000380085008202800107009a00a902ad00a200960900098011702a80101009b02800092009d022c008d0900098008c00a7008100890082008500910093012b008e008000840118008a009a0f000f80036400039000014000454000240004c800354000700003440008e009e008f00850080011400a50229009609020e00800328010b03240099018100840195010901170b000b8000240018e00820103008802a80104008000930124009d008d011500970d00a500880087008000a90085009600980800ae0081008a0080009b05008e00a90080009c00ad0500058009b00840105008d01a8012c009d00920180090009800a00180009000a7022b00870098009108000880081008000a6008600aa0500058008e0083008401920089010102a9009a0080018f01a5009e01140096018200981000108003340003ac000a400046000074000564001e400070c002c40008800870100019402270111012b009c009809009f01800086022a00a600a400970090008f090009802a900a3009e00850084010000a5009601140900098012800a200840097008e0080009500a4080008800940084018002230083010d0098010a012709000980193009b0082020c02a2010b011100830097008001890326018f00860e000e8003240008b009b00a2008502260180008c0081009300a00a010c009c00a303a700a00380009400a1080080008a0084009100aa008b060092022d00a900a602180083008000900181009a0a000a8000c4000ac00960080008600b0009d06009000a8022f01800400048009100aa00ae0080009b008406000680110008500ad009e02000093010a0229080008800910084008a008b00aa008006008c008500800300b10094009e008700ad008006000680086008200b0008000aa00ac0600068008300870112009401af011a022b010c009002000a000a80088008c0080008d0093008600ac070083008f021800950087009c01af018c0192008000820081011a0114022b0f000f8001e400019c003140003b4000c400044800304000650002f400090008e00a7022b010900a4008a00810180009800960b00b1008e01ad00880097019a00a200800800910080008400b0008a050005800af00830080030003800ae0094008b018000850091009f01aa080008800830116008000920129009000810104008b009e008c008a00880d000d8002e4000960090009300890100009e01a9008400ad008a0a008001ad00b1019a008800a2008e0097080087008d018001ac009600a1009300b00800088022f018000a800900400048012e009d01970094009f010501aa00840080090009801120129011800930103008d01840088009e008001ad00a201160d000d8002d4000330001e4000404002c4000710000a40007f4002b4000850084010601000082011200a9010c009a0225008f0b00ac02280092011501000109009d0088010f00980a019000840227011404810183010e009c0180062b011801a401960d000d800234000a3020f00920080010c009a02290225019601020a000a800014000280000c4000364002a40013680029400141c000940014f00017400196800284002880000440034e000034003564000f40021e00930189008000860081009a0083008b00840a000a800134000a000860080009c008d008306019f0094009b01030184018a00960080008c00990a000a800044001a30098008700800108010e009f0090009d0901a6008700a20080008b00810111009b08020100a30085012a030001040600a500a90085008000960500058008000a4008e00a800950500058009c008000a3010c00860212008b00940227090009800a4009d00a2008c01a80100010d00930095090082008100a3010b008500830080018c00a0019201a700940c000c80001400018c002740003a4000c40008300800200028000440004ac0002400095009c01a00081010b008401050080008d009a0a000a8002640010100930189019e00800103008f0082019a01870a000a8000a40007180007400088000054003fc8000640031d009201190180010400820108011a0106010a008c0b041e00930200010501030094011a01070109008b008d0b0323010a00840100018e0188011f0099009001120a042200970300010b010901070098011e0103008f00910b000b801800082010a018c011001080321011d0097008e0a000a8030b0107031e0622010302910097020003090098030d028f0c0108009801900523020c0192030e0100020a0099021f0b00820287021e0109052201030191020b028d0100009801810c000c8000a40001ac000740002a000244004200095011c0107030b0105009602000109008d008f0b00a10080008a00a500940503a4009900a0008b0109009a008d028000830900098008000a000a300820400048030300a000850109009a008b0099028003a4008d0a00a102040110010a008c008e009a01800087009b03a50b008201a001000189008b0113018d018100830324018f0b000b8000a400019c0007400027000254000a2008d0086008000890082009e008f008500910a008e0087009200a7008000a300940096080426009b010f0122010b009c03000093010d00950a000a800800082009400a500a1050005800910093008a00950080008d008600a200a60900900094008e009600a30080008800a708009500a4008f009700910080008a008900a8090083010c01a3008e01810100011601900087019202a70b000b8000a400017c00074000230001e40002f40024400080009e0089008d008b00a2008f00910800088000c40005840023400065800224000a8000214000b640020400108c00014001170000240041e0093021a018002050182011b0207020b0109018d0b039f00940100018601830188011c010a018c019b010e0b008400800086009100810500058000a400013c000740031b0094061f028e0302030a028c0095030009018d0095010002090520020702010203018f0096021c020b0c01040096011d042101080200010a00970101008e010c00900c008a0084008000890406230098031f030e0300030a02920099030c029003060b030f009903200624030b0293009a03070291030d05010b0080008b0086008a008c008d008707008100800094030080008e00940300038019a018e02270212042b010300a00218028002140a000a8042a02190226021100a0010401970213028001950a000a8008500a70094012b00800092009a0083009800960a0086009500a80084008f009b012c0080009900930a008300a60091008100800089008c00900085008d009200820093008b0e000e8000140001bc000a4000290001f4001a501140083032900820198009f01920190008c011601800c0080008f008b0091008c050094012500800102011201100118009f02290096018c0b000b8001e400013c000a4000230001d40008d0088008f00800089050191009b012200800101010f010d00950226011300890b000b80005400013c001c400087c001b4000920001a4000a0400194000ae8000f4000b5c00184000c5000174000d440016400095021c052002020207018f02000209010b018d00960b008d00800082030099008b01130100018f02a4008d0106009101a00a000a8009f0083008000a3008505000580097021e018f020b0522020901910098030002040a000a8009d008a008100a10080050005801040095011c04200101010601050102018f030b020701000109018d009601081000108001540003bc000140008100900083008500800500058000a400052400074001358000240015a40013400282400084006a84000d40008000930200028000b400080009c0082008b009805051f009402040209021b018e03020106018c009502000b019e0093009a010800800081008400850800088000640009501070205020a021c018f020205200200011e018d00960c0094009b008000890106019f0081009d00850900098000640009602210082010b011d008001070090080108008a00a00083008c0091009d01040080011c0a000a8000940008200830080008100910500058001340001e0000a400039800074000530000d40009f0084009b0080008c050081011e00880080008d0086009a009b008b0900098000840009c00a00080008d0085050421009601090103011d010701000097020b0102008e00900c00a30093008000a600a2009006008600810080030003800a0008300a4008e0080050005801090098012000900085009f02a3008b020000840a000a80097020a0191021e0522018f00980300020c02030a000a80098020b0523020d020401920200021f0105019000990b00a4008000a100a000890091060098010101020100010d010400920323010302050109010700900099010f0f000f80002400018c000a4000270001440005340013400062800084000960200020b021d01900202052102050107011f018e00970c019c0080010a0185022000810086009e010d00960a000a800064001030120009d0108008a0080008f019c00820091008d009e008c0d0202019402000405010a061f0409008d010103070090031b021d0d000d8000640001dc000a40003a400074000a7c000d400101021e01030102011a01080100008b00940900820091008501000121009001090083021d0087008e008d0c009401820113010c02a401000185011102a000900a00a3008700800092008b00890090009f0800088000840009b00a100900080008100870084009d008e00820a000a8000640002300005400086009e0080009100a200880084008f080305021d030b019a0621018000920101010e0109008d0b000b800064000850090008000870083008e00a1009d080086008300970081008005000580006400010c000540002a4000d40005f4000440011d008d01050097008c019901000082010100890a0087019e010301220180010200930086008f008e0a0088008e00a30083018000940087019f08008901a001240090009500800104010c0091090080008700ac009900a805008000a7008b00ab00980500058009f010900a401aa010000a8008700a600970900098008e008901a50180009a00a90082070007800a9008d009a008000ad0500800083009400ac00a80500058008301950102040002ab0427010400a9008d009c0a000a800820094008001a601160112008f0109008700a4009700a801aa0d000d8008101110082008400a300800127008702880186009e0115008e0113008b0116022502a91200128001240003c0001140009d00a4010701a8008000a2008500a6009500920a008c01a302070080019301a100980227010101940a000a80002400017c001040008a008300810080009b050005800044000814000540008d8000f400098c00064002080093020505230600020d0204009201210194061f00900119020f0e00970122008301000086009f0082010f009109000980096021d020b05210202020002090097011f018e01900b000b80080008d009e0101019c01880105008f010202a0010a009d010c0d000d8000e40003640008400407008f020203000306031f0404028e061b01900305018c0219020b0e0103009e0080009b010600880081011a008f008a0a000a8000940001bc000a4000fd8000d40010ac0007400179000034002380000c40009400800200028000b400086021b0107020400820218008c0180018802170a009c00800085009900980089060088021d010902060219008e021a00840080018a01170b0098021a021e010a02070085008f021b01000089018b0b0094008200810083008005000580005400013c00044000220000340002b4000640008000950200028000b400080009a008200870096050080008b0084008500830500058000840010b03000184031b0105030702150317010301020188009102060d021e011a008701820080008601030105008b00940a021d0108019900800117008301890201020600870084018a008e021a0e000e8000a40010801990197008301890087008e0200018a021d0a0087008000880086008e05000580008400012c000940003140007400096008c011c0105019801880086009901020100010901070c021d020001990082011701890087008e00830108018a0b008e008000880086008705000580008400013c000740009a008d011d010601990189008701820100010a01080b008c0096010100800188008b0086011c011a0198010701090c000c80007400216028302810186028200840280008b0105020702140b000b800064000290000540004ec0004400093000034000a3800024000e4000014003820000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma one8_ok : one8.done one8Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma one8_done {G : Board} {F : Frame G} (H : Single F 8 9) : False := by
  refine F.finish one8 one8Proof ?_ H.basis ?_ one8_ok
  · intro i hi
    have hr := (F.coord i).1
    rw [H.r] at hr
    have hj := H.dj i hi
    generalize F.cell i = x at hr hj ⊢
    rcases x with ⟨b,r,j,k⟩
    change r ≤ 3 at hr
    change j+k ≤ 1 at hj
    have h : ∀ a b c : Fin 4, ∀ v : Bool, b.val+c.val ≤ 1 → (⟨v,a,b,c⟩ : Cell) ∈ one8.rows := by decide +kernel
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ b hj
  · simp only [one8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨true,3,0,1⟩,
      H.degree ⟨true,2,0,1⟩,
      H.degree ⟨true,1,0,1⟩,
      H.degree ⟨false,0,0,1⟩,
      H.degree ⟨false,1,0,1⟩,
      H.degree ⟨false,2,0,1⟩,
      H.degree ⟨false,3,0,1⟩,
      H.degree ⟨true,3,1,0⟩,
      H.degree ⟨true,0,0,1⟩,
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.degree ⟨false,3,1,0⟩,
      H.degree ⟨false,0,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      H.allCap [⟨true,2,1,0⟩,⟨true,2,0,1⟩,⟨false,3,1,0⟩],
      H.degree ⟨false,3,0,0⟩,
      F.split_accepted ⟨true,2,0,1⟩ 1,
      H.allCap [⟨false,3,1,0⟩,⟨true,2,0,1⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩],
      H.low [⟨true,2,1,0⟩,⟨false,3,1,0⟩,⟨true,2,0,1⟩,⟨false,1,0,1⟩],
      H.degree ⟨true,1,1,0⟩,
      H.low [⟨true,3,1,0⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,0,1⟩],
      H.low [⟨true,2,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,1⟩],
      F.split_accepted ⟨true,0,0,0⟩ 3,
      H.degree ⟨true,1,0,0⟩,
      H.degree ⟨true,2,0,0⟩,
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.degree ⟨false,1,0,0⟩,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,3,0,1⟩ 1,
      F.split_accepted ⟨false,3,1,0⟩ 1,
      H.degree ⟨false,2,1,0⟩,
      H.low [⟨true,3,1,0⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩],
      F.split_accepted ⟨false,1,0,1⟩ 0,
      F.split_accepted ⟨false,0,0,1⟩ 0,
      F.split_accepted ⟨false,0,1,0⟩ 1,
      H.degree ⟨false,1,1,0⟩,
      H.allCap [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩],
      H.allCap [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩],
      H.exposure_rule ⟨false,1,0,1⟩ (by decide),
      H.capK [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩],
      F.split_accepted ⟨true,0,0,0⟩ 1,
      F.split_accepted ⟨false,0,0,0⟩ 3,
      F.split_accepted ⟨true,3,0,1⟩ 1,
      F.split_accepted ⟨true,3,1,0⟩ 0,
      F.split_accepted ⟨false,3,1,0⟩ 2,
      H.low [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,2,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
      F.split_accepted ⟨false,1,0,0⟩ 0,
      H.allCap [⟨false,3,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩],
      H.low [⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,0,0,1⟩],
      F.split_accepted ⟨true,0,0,1⟩ 1,
      H.low [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨true,0,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,1,1,0⟩,⟨false,2,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,1,1,0⟩,⟨true,3,0,1⟩,⟨false,1,0,1⟩],
      F.split_accepted ⟨true,2,1,0⟩ 0,
      F.split_accepted ⟨true,3,0,1⟩ 2,
      H.low [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,1,1,0⟩,⟨true,2,1,0⟩,⟨false,1,0,1⟩],
      F.split_accepted ⟨true,3,1,0⟩ 1,
      H.allCap [⟨false,3,1,0⟩,⟨true,0,1,0⟩,⟨true,0,0,1⟩,⟨false,3,0,1⟩],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.low [⟨false,3,1,0⟩,⟨true,0,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨true,0,0,1⟩,⟨true,3,0,1⟩,⟨false,2,0,1⟩,⟨true,0,1,0⟩,⟨true,3,1,0⟩]⟩
end Exterior

namespace Exterior
def one9 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,0,0,1⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,1,0,1⟩,
  ⟨false,1,1,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,2,0,1⟩,
  ⟨false,2,1,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,3,0,1⟩,
  ⟨false,3,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,0,0,1⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,1,0,1⟩,
  ⟨true,1,1,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,2,0,1⟩,
  ⟨true,2,1,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,3,0,1⟩,
  ⟨true,3,1,0⟩], basisOne 9 8,
  [localDegree 3 1 1 ⟨false,0,1,0⟩,
  localDegree 3 1 1 ⟨false,1,1,0⟩,
  localDegree 3 1 1 ⟨false,2,1,0⟩,
  localDegree 3 1 1 ⟨false,3,1,0⟩,
  localDegree 3 1 1 ⟨false,0,0,1⟩,
  localDegree 3 1 1 ⟨false,1,0,1⟩,
  localDegree 3 1 1 ⟨false,3,0,1⟩,
  localDegree 3 1 1 ⟨false,2,0,1⟩,
  localDegree 3 1 1 ⟨true,3,0,1⟩,
  localDegree 3 1 1 ⟨true,3,1,0⟩,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,2,0,1⟩,⟨true,3,0,1⟩,⟨true,0,0,1⟩,⟨true,3,1,0⟩],
  splitCell ⟨false,0,0,0⟩ 3,
  localDegree 3 1 1 ⟨false,1,0,0⟩,
  localDegree 3 1 1 ⟨false,2,0,0⟩,
  splitCell ⟨false,3,0,0⟩ 0,
  splitCell ⟨true,0,1,0⟩ 1,
  splitCell ⟨true,0,0,1⟩ 1,
  localDegree 3 1 1 ⟨true,2,0,1⟩,
  localDegree 3 1 1 ⟨true,1,0,1⟩,
  localDegree 3 1 1 ⟨true,1,1,0⟩,
  localDegree 3 1 1 ⟨true,2,1,0⟩,
  localDegree 3 1 1 ⟨true,0,1,0⟩,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,3,0,1⟩,⟨true,3,0,1⟩,⟨true,3,1,0⟩],
  splitCell ⟨true,0,1,0⟩ 0,
  localDegree 3 1 1 ⟨true,3,0,0⟩,
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩],
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩],
  localDegree 3 1 1 ⟨true,0,0,1⟩,
  localDegree 3 1 1 ⟨false,3,0,0⟩,
  splitCell ⟨true,0,0,0⟩ 3,
  splitCell ⟨false,0,0,0⟩ 1,
  splitCell ⟨false,3,0,1⟩ 1,
  capAll 3 1 1 1 [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩],
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨false,1,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩],
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,1,1,0⟩],
  splitCell ⟨false,0,0,1⟩ 1,
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨false,3,0,1⟩,⟨true,2,0,1⟩,⟨false,1,1,0⟩],
  splitCell ⟨true,3,0,1⟩ 2,
  splitCell ⟨false,3,1,0⟩ 1,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩,⟨false,0,0,1⟩,⟨false,3,0,1⟩],
  splitCell ⟨false,3,0,1⟩ 0,
  capAll 3 1 1 1 [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,1,0,1⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩],
  localDegree 3 1 1 ⟨true,1,0,0⟩,
  splitCell ⟨true,2,0,0⟩ 0,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩],
  splitCell ⟨false,3,1,0⟩ 2,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,2,1,0⟩,⟨false,1,0,1⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩,⟨true,0,0,1⟩],
  exposure 9 ⟨true,1,1,0⟩,
  capRows 3 1 1 [⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩],
  capRows 3 1 1 [⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,1,0,1⟩,⟨true,1,1,0⟩],
  capOne 3 1 1 1 Cell.j [⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,1,1,0⟩],
  splitCell ⟨false,1,0,1⟩ 2,
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨false,1,0,1⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩],
  splitCell ⟨false,2,0,1⟩ 0,
  capAll 3 1 1 1 [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨false,0,1,0⟩,⟨true,3,0,1⟩],
  splitCell ⟨true,3,0,0⟩ 0,
  capRows 3 1 1 [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩],
  capRows 3 1 1 [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩,⟨true,3,1,0⟩,⟨false,0,1,0⟩]]⟩
def one9Proof : ℕ := 0x80008400880095009905009c008200800089009805009d0080008c00990086008a00820085080087009e008d0089008b0083011a0080008809019d0092010100970102018900800186008a00990a000a80007400016c00064000220000440041701930304011e0189010d018a0a220a00048f0a070b009d00a1008a0090008400800600068029c0094008b00a0011e008100850096010d008202000b000b8009b008a0082008e009f00800600068008d009100a200800085009e0600a1008e00940092008a0125008200880080008d0a0087008002000280006400095008000a6008900a200910600890216020703a3042702100214038008009b0080008f00a8009500ac0600a7009a00960080008e00ab06000680092008000840300038008e0096008000a900a5008506000680080008f00820300038008e0096008000a9008500a50600830097008d00800087008600a8008f0090008100880095008b0d000d80011400016c003b4000390001d400044400144000a500940082008c0080008e00a1009208008900800200028000340000dc000440005e0001240007080013400080008200880090009f00a30600a400830089009100a00080060095008100800084008a0500058001240000ec001140008b008f00910082009e00a20080008a08008400800200028000640000dc0004400028800084000a50003840010400970086018d0111010b029e02a20085010c010f01800c008c00950101021d00800083060006800084000840080020002800034000860197010400930089009e008a03a20380018f008d03070c069d021603210085039f031001920183008206800a000a8079c029e022001820084018b01940216028d008106000b000b802050316051d0103050c03100089009205000302018e082100880d021e02150182059c058b020f01800220019409000980008400019c009100a000a4008900800082060094008001210225009a0111010e008301100900a2009500830082008f0093008000a6008e09022301020104010b008e010a01060200009400980a008b00800200028000340000fc000740001c0001340002840004400114010e009b01920082020003250321018501100a00a6009500820080008d008f00a20093080080008a0200028000340000dc00044002a20095019302020100009c02a600890186008a00910b008b0198010202160192008005250194008d03a90087020902050d008d008002000280003400091009b011301a20100018a010201a6008901860a000a80007400020000144000a1008e009400a50080008c0092008208008900800200028000340000dc000440003ec001340005c800124001100182018801a30083021f0084010a020000940a008700800200028000340009700930104010b0222010200800087009101260a0080008a0200028000340009100a10103008200800109008d0092009a01a5008e0b008d00a00090009e01000081009901a4009101020a000a80006400018c00074000880090008e0080009f0081009d008c008200a10a000a800114000388001240004b000084000de800384001214000540013f0001f40040505140f1b0f0a00860b0e0b080090121f0700018c010400870d071a0313041e031c01070104040d0192020307000a000a80499019d011b008600830108010201110193010a03800b000b80091021c01980187010b00820108009a01800900098008b018a010e008200800108019b00850094021f0a0182011102a2009801000105010f008b0088029e010d0b00a3008000a0009f0090008306008b02150102019300840189008003a60186008c0522020f02110d008b009401850080010e0225009b02210112009001080b000b8000640011200990223021f01090103008000860090018c010e0b000b8000240002a000124000334001440008200900089009d008000a1008a008e08011c008f010c00950086008001a000810189010b0a000a80006400015c000440005a00013400103008200860100008d01040122008f011f021e00930b010c009001a1008d011d008000960083010a00870a000a800064002230112010c018e0080019f009800850089008f0a009400a601910224009d02280089020702000197010e0b0082009b0200008f01a30086008b0700078018f0226019100800092009b008c01a2011509000980087008000a500a1009200a20600068008a01800224018f008601a0009001130099090009801900114008001a10091018e0086009a0225008b0a01910115008801a20100009b008c0092008f02260a010c02940100009b030b01010109010d0206009a03250103021002210092030e01021100118001440001ec001240002c000224000604001340018f009e008603a50218008702a901920127008a03000b0080008f0081030003801800223008b0092009b050005800a300a600840080009300a2060006800a200a100a50087009200800600068009001a40085010a0120008f009a0082018000930a000a8009200a500a10080008300a206009100950084009200800122009c0087010f010c01a60b0090009601a7008501000092010d009301230088009d0b021200930195010301000326012201020111010d010a009b0107009c010e010c030f010112001280014400020c001340002f000124000384003a4000800190021d020c00960082008d0221020a01070a000a8000440007a800394000eac0002400182010e009201050180021d008c008401a1019e0a009c010901a00080008b010c008100950800088000640009000850080008200810500058001240001e0001140012700008400191000384001c4800264003d88001b4004058001540009800830087009400800500a500850080008200a100920600a200a600800083009305008600a502210090008f0094018800960081008d00800b000b80004400013c000540008502a401a0008200840099010f01130087008b0100008300910d008d019f00970081008b0186008007000780008400017c001b40008f00a90080009504009b00ac0091008e0328009d00880104011403000a000a8008e00a00082009200a70180022b0700078008000a600820300038009e01a5022901180080009001940185008101070a000a8003240009e008300a60094008500a501800229010709008400aa00880080040091009d0081008001a50094009300890102010c0a000a8001b400011c001140001e000254000a600800092008c04008c009e0083022900a50090018007000780100009c010b0090009302a406000680196010100950403028c0311030f02980ca304270c800b000b8008e009b02a6008403a20291009001950080010d009700860182008101090f000f8002d4000340003740008d0106008b0083021f00a3010e00920094008000a10b000b8000840029f00970106008e008d01000083008b0801a60088018d00860094009b009600aa0092008000890b008b00a500910080040004801000083008900a801070093009001a4008600950a000a80123009c008201800092008a0227008f008e09000980081008400a6010e008700970105022202000900098011100a50085008301010080010f00960108012100860b000b800364000830084008d0094008800960221008f0090008600a501000c008001110109008100a4009702a200a6008e00950a0186009a02250102022102100194008c008100910080010400830d000d8000c40001ac000240002a0002e40006d80004400078c003540010c400184000a0009e00820103019c010a0091008f008009021d0095010b0090008000880184008300a109009400a1008000a5008c050093008601a0010e009500a400a201800800088008600980082009f008a0180022307000780100008400960105021e050005800a10085010d00a300920094019f00860100090097008000a800a40093050100010a009b008902230500058009500a2008d008000a605000580094008701a10180009600a5010f00a30800088009301190101038004a4010b010f00950420030700890b000b8008000a4009300a800970500a700a30096008e0080050005800a4020001260115008d0097009002220082090009800a50087010f02210094020800960080008a0900098008700800108010901a2011000820084009a09018a0080008901110096008e009801a301270901a2008d00a600820108018901900095009a0080008700840c000c8001b400018c00054000250003440004980033400075c0002400082000324000a3800044000afc00014000bc0001440008000990200028000340008200800200028003140009c03980106008b0090008d009a038008009f0180019b00890088008200900183080085008000a2008f009e0501a100960101008c0083008d00870080009d090009800044000840180008a0092008b00a1019d07008a0100008600a20093009c019e0085008c090098008000a700ab0088050105008e022600aa0080008d009b0087080008801140225008303a90106011e010b0096008f03000a000a80080009500a4008b00a8050005801a3008a00a70091018000980600068010c010001a400a8009200830099008b00900900a500800096008c00a905008e009f0226008b01150100008a00940105009b010300960084018c012a0f010400a9008c009301a50080008a009a00940900098000840001bc000440002400007400030400304000a10080020002800034000a400910087008000a00500a7008f0084009000a3008d00940085008000960a008800830084009d00800500058000740018a009901a4008f008600a001900080008101020a000a8000c400020000044000284000540008cc000d4000990001c4000a3400184000b7c00064000950220011c010b008f0082008c0080010609019d010400a1008b008a009e009201800083090100019e008c00a200840093009c008a009f0901a30098008f0085008e00830080009f0089090090008900a600880100009100840097008701a200a30b008000a20200028000340008d0080019f01050123008e011d010100940084009001200c000c800114000200000840002c4000d40003880006400044c00184000800084009f03008100a4008a00a0008d008c0085008000930900a30221018502000081010e0096008600a5008f00940b018600a602000097022200a40087009500900900a200800200028000340000ec001c40001d000074000294000440009c008b00ad0080009a012900870700a8008a00ac00800099008406000680080008c00a70300038008e0080008f030003800a7008c0080030080009000ab0301060080008f011a00aa008400ae0085009b008c0a000a800ad009a008b008000a9008506000680080009100900300038009100ab00a70089008c0093009a008300800098008100940c000c8002f40002b000044000314002d400089008e008d0080008c05009f00840086010301990200020b02260082022a01100b009e022902a5021801030182029401010080010f0a000a80001400018c00024000210002e40008c0080008b009004008b008200800099009000a6008100aa009309008300a000860187008c01ab00a70080008200910a008000a70200028000340000fc0006400080008a00a503010b00a8008100aa00990091008a0192009b028002a6008d01130d008700830080008e00aa008c0600980129008300a20093008b022d018008000880080008d00a803000380080008f00900300038008f0080008c0090009105008e00a9008003010d00a10217018802280187019b02120081022c0102008400800d000d80004400013c000240001c0002d4000388000d400048c000c40004f0002c40006dc001c4000750001e400084008002000280008400084009f0080030088008000a0009300a4008300910082008a09008000a00200028000340000ec0004400015000054001054002b40009b008501060080022601110088008c012209009c0086022701230082011200890080010709009b010500a40100008101a2019102a6018609000980008400015c0183008a04a40200028f0185009101220119030404a00b000b80098010201830105019f00a10180008902a30900098008700800086030003802a7009c03230091011600840082009801000192010d01070c009b008c00810080009100a2009201a6008400860a000a80006400082008f009001a20180009a0601a3010000a10091008f0083009b070328011d00840114008c01260203009202a40180009901020113009502080f00a4008002000280003400014c000740001f00006400028400084000990220028401810424010a0082019302080200012100a2021102070e010702a7008b0083011201160080009c008201a30094010d0c008000a30200028000340009b032200810211019501000084018600a401130326010c0c00a7010001120111011600860083009800840085022300820090008d0e06080524050005100a28019d020203970511009e022602060495020e0e010b00a0008f01050080008201ab0084009800a70a00a7008002000280003400114009f0083018a0104022a0215009901020200011b0426008800a801060f00a6008002000280003400014c00084000274000740003880006400049c00044000590001840006d8000240007ec00014000c64002a400116010d008602a70089009c008a0192008b008801a3009401000d01170100008a00870102009d019302a801a400890095008c008b0d03270105020801a50300018601230112009d0194020a020b0c000c8000840001cc0300010301840192042101100325009b01a303050a000a800850099010200910183008701a002a401800186008801220c000c800880080008703000380084008500880087009300a200a40080009100a00a0108032501090106008d022101800210008f0214008e008700830112009a018b1000a400870085008f00880093008000a0009100a20a000a8000840001dc000140002b0002a40009400850080030080009700a6008800aa0086060006800870096008c008b0080008a008d00a908000880117009d008303280095008b010a0180022401840089008c02130d000d80116009c00820088018d008a03270109018302000223008b00940d000d8008a0080008b03000380102008b009101a5009d0080009307008600800200028000340009100ad008e0080008b008f009a00900800a800ac0097009b008000840600068008300ab008000a7009a00910600068008e008f0080030003800820111011a010c009802ab008e01150100010d008b01870094022701160f0082008002000280006400014c002940009c01830081008801a700890092008a00a3008b009401000c000c800284000438000740005300027400086008400a1009f008e00870092008000a300900a000a800084000800099008f0102008701a100880701a2008a0103009a008800800090008908008000a20200028000340000dc0006400085008800870093008000a000a400a200910901a30080008700a10085010e011200990182011f01010084008601090e000e8000140001ac0002400035800264000d28001840014cc00114002554002540038f800124003e34001b4004a90001d400080008c008300810082050005800144004bc800134006cf000154006d74000940009c0088008301180084008b00810089008000860a009f00860087008c0080009b0600900187031c00960103020802a001090186010d008501000c009d009f00800102019b00810087008f008c01040a000a80011400019c001b40009900800200028000340002840008400080009b00810117008a0083008700880085090102019a009e00850080008f0088070080019901810083009100840600068001b400080009802000280003400016000084000224000940009302a3020a0086039f0088009901100102008401000085008d0d00850080021e008700960084010c07000780011400080021c0094008700850083008a070007800094000a20080011e009100890081008e008f008c09008100830095021d018600a100840080008e009e0a000a800084000800093021b00840082010906000680011400020000134000800099020002800034000a0011c008f008c008000810087008d008a090100009100810088021d0082009f00a1008e00850a00a400a00091008b008005008000a100a20092008c00a506020403000526009c02030193020801950201009b021202220c009b00a400a70223008800940200008508009800a80181010a00800092008f022408010f01190107009f01960329030d010a0210009200a70180020105250e010a0228011b00a20199032c0180010501130095011000820c012900a3022d01030180009a0114010b0801000081008401ad009900b1010700a0009809009d009700ad00b000ac008006000680080008900880300038008100aa00ab00ae009200800600068009300ad0082008b00850089008a011a0086009c0096008e00a90094008000990081110011800244000320002340003d400144000b100800087012d009e009800af00a008008a00890080030003800ab0096009c008000af00ac060006800aa00ab0080009b008c00ae06000680129009a0083010b01800114008400a3022d0900098009c010d02280098008e00ac008001130087009201190095008a00900e000e8002240008a0080008b0300ad00ac008000b0009d00970600068008d00ac00ab008000af009c060006800aa010500820095010c020000a4022e080008800b000b100b4009b00a1008006009100b300af00b000a0008006000680085010201160232008603ae01800130011901030a000a8008404000112020f0115009301ad0105020800a704310b000b8008504320210010601ae0116020900a8019b03080113040000940d0084009e018f008c0080023100930081008d0095018802020192012d008e0f000f8001440001fc00214001aa0090011200a2008f00800600068000940005280020400109012902a702180292022b01110180009400a10a000a8001f40007f4000c4000bac001e40010a0001340011b400154001268001d400131c00184001410001240014a4001b40008000a0009f008a009000a306009200a200800101008f00a0008c01060103019e0a000a80012400013c00114001690001c40017640008400080009a02000280003400180021b029700910106021900840282020801010a000a8000640019500007400200008e021e0202051a0204018d008f0206018b01080b009b009d01000399008c008e01810103009101070a000a80009400080009802000280003400091032101020104061d0290009203000306028e0309010b0c009e00a001010100008f039c009101850094010a0a000a8000940009003200308061c028f030000910305028d0203010a0b050900910521020204900a1d05000192050a0406038e0404020b0d009e00a000800101008f00910085019c0083008a0a000a8001440001ac00094000290000240008000990200028000340009100810080008300820500058000640005300007400073c000440025840005400309008d031d01000206028c0619008e0304028a03020b0099008002000280003400308018c031c030702050300018b0603008d0818020202890c019d021901840086008e019a0083010a018009008c009c019800800085009a01030102008900810a000a80012400016c00114000260000840020a008e021e01000207018d008f0204018b0202051a0b0080009a0200028000340008d009d010000860203009b03990102008a00910a009900800200028000340000fc0008400100008f011f008e0102010b02080090041b008c01040b010e011e018101000207008f051a011c008b01830a000a8000840008000990200028000340008a021e00880105009400840186029a020b028002020b0094008400830085008005000580004400192049d03170086019b0304008e0183008204850187028a030003990e009d00a00080009c0082008d06021900830200021b02060090020501040207018c0a000a800044000a100800082008e009d050283021e0280010700960220008602850188008a020d02840c000c8001b4002180280021a0285008f028401830286020b010200810b000b80004400023000124000398001140004ac000840006140005400082000074000a80000640009a009e00840080008b050080009d0081008c0085008a009900890800088001b40009d008900800083008c008800850081008a01190a009e00800084008b009a050089009f008b009b008e008a00870080008c00820a0090008000820081008305000580012400012c001b40001b0001140002840008400202008f011f008e0307041b010b00900100008c01040b018e019e0401019c04060200008f069a0098010b02030b000b800084006220112081e038e0211010a060001030198058f07070b060301110700081d01020621038d0109058e019702100b000b8009001200102008f010c0091041c0300008d01050a000a800830090008000a1009d008d008e008508030a0191010002040093051e0092020e018f022201070b00a10080008a00a50092050085020c011100820114010604a00124011002800a000a8010400900c1f02050101021301940223020f088003880b000b80083020103040322059e0080030a010e020f030202870b000b8001a40002c4000740003a80006400045c001940009f008f0080008a0107008b0082021b008c01040a00900080008800a00082019c0103009a008d008700850b0091008000830089019d008d0104009b00a1008e008800860c0208019001a002020180049c0403029a00910201010d019e0c000c8001840001bc000940002a00011400037400084000a68001740008e031e0302028d0306061a008f028b03000900910102051d0209022102050092018e02070208020001900c0092010302060204020a02220093018f051e0209020001910c010100a10102018901050100009500830092009f039d00900c000c8000940001bc001440010300920122010a010e009101000093041e0106008f02020c0091009500890100009f008200a1039d0205008e01010b000b8000840030f00930323030b030202920307030000940290061f0b051001940524040c020203930503050000950608050f04910a200d00930101018700a1008200a300800090019f09000980011400019c0008400280009200a200a0030a039e00930086080300009300a300820094039f038700a108009803280310010c02970099020406240295030f03000b009701a7010f0181011600800083008b0223018c0a000a800094000a700800096008600830082009400a3009309009600a6010e03a2009a028200a40100008100930a000a80008400016c001340008e0088008d008000840089008a070080008b009200890093008a009407008c008b00800094009505008d008c008000900091050081009700800300920080009b0300038009d00800089008d00ae009b00aa009a0800088009d0380009e03a9030300ad00990088008b090009800970083008400860085009b008a008b00960089009200800099009300980f000f8001640008500a600aa00990096008e009700800800088001540003a400144000428001140004ac00124000550001340009200890080009100880500930092008a008800910089008007009600a600a40101018a0182009801a2009300800a000a80012400014c001140001d0000840007f000074000b4000104000bf4000f4000ca8000e4000f54000d400112c000c4001408000b40008c00820080030111018c0090008501070100009502a001a400930a000a800a30083009f00860080050005800a20082009e008000830500058022100910202051d0204018e00920300020d01900a000a8020c00900120010103080103018f01000091010a010b01050106018d0107041c1000108000a400190032004080202081c018f030000910403028d03070b009301070081019b0082008006000680009400014c000840009300800081008200830500058000740005b800064001ab00005400270c00044000940080020002800034002b48000240039b80001400653c000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma one9_ok : one9.done one9Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma one9_done {G : Board} {F : Frame G} (H : Single F 9 8) : False := by
  refine F.finish one9 one9Proof ?_ H.basis ?_ one9_ok
  · intro i hi
    have hr := (F.coord i).1
    rw [H.r] at hr
    have hj := H.dj i hi
    generalize F.cell i = x at hr hj ⊢
    rcases x with ⟨b,r,j,k⟩
    change r ≤ 3 at hr
    change j+k ≤ 1 at hj
    have h : ∀ a b c : Fin 4, ∀ v : Bool, b.val+c.val ≤ 1 → (⟨v,a,b,c⟩ : Cell) ∈ one9.rows := by decide +kernel
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ b hj
  · simp only [one9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨false,0,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.degree ⟨false,2,1,0⟩,
      H.degree ⟨false,3,1,0⟩,
      H.degree ⟨false,0,0,1⟩,
      H.degree ⟨false,1,0,1⟩,
      H.degree ⟨false,3,0,1⟩,
      H.degree ⟨false,2,0,1⟩,
      H.degree ⟨true,3,0,1⟩,
      H.degree ⟨true,3,1,0⟩,
      H.low [⟨false,3,1,0⟩,⟨false,2,0,1⟩,⟨true,3,0,1⟩,⟨true,0,0,1⟩,⟨true,3,1,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 3,
      H.degree ⟨false,1,0,0⟩,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 0,
      F.split_accepted ⟨true,0,1,0⟩ 1,
      F.split_accepted ⟨true,0,0,1⟩ 1,
      H.degree ⟨true,2,0,1⟩,
      H.degree ⟨true,1,0,1⟩,
      H.degree ⟨true,1,1,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      H.low [⟨false,3,1,0⟩,⟨false,3,0,1⟩,⟨true,3,0,1⟩,⟨true,3,1,0⟩],
      F.split_accepted ⟨true,0,1,0⟩ 0,
      H.degree ⟨true,3,0,0⟩,
      H.allCap [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩],
      H.allCap [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,0,0,1⟩],
      H.degree ⟨true,0,0,1⟩,
      H.degree ⟨false,3,0,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 3,
      F.split_accepted ⟨false,0,0,0⟩ 1,
      F.split_accepted ⟨false,3,0,1⟩ 1,
      H.allCap [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩],
      H.low [⟨true,3,1,0⟩,⟨false,1,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩],
      H.low [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,1,1,0⟩],
      F.split_accepted ⟨false,0,0,1⟩ 1,
      H.low [⟨true,3,1,0⟩,⟨false,3,0,1⟩,⟨true,2,0,1⟩,⟨false,1,1,0⟩],
      F.split_accepted ⟨true,3,0,1⟩ 2,
      F.split_accepted ⟨false,3,1,0⟩ 1,
      H.low [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩,⟨false,0,0,1⟩,⟨false,3,0,1⟩],
      F.split_accepted ⟨false,3,0,1⟩ 0,
      H.allCap [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,1,0,1⟩,⟨true,2,1,0⟩,⟨true,3,0,1⟩],
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨true,2,0,0⟩ 0,
      H.low [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩],
      F.split_accepted ⟨false,3,1,0⟩ 2,
      H.low [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨true,2,1,0⟩,⟨false,1,0,1⟩],
      H.low [⟨false,3,1,0⟩,⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,0,1,0⟩,⟨true,0,0,1⟩],
      H.exposure_rule ⟨true,1,1,0⟩ (by decide),
      H.low [⟨false,1,0,1⟩,⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨false,1,0,1⟩,⟨true,1,1,0⟩],
      H.capJ [⟨true,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩,⟨true,1,1,0⟩],
      F.split_accepted ⟨false,1,0,1⟩ 2,
      H.low [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨false,1,0,1⟩,⟨false,0,1,0⟩,⟨true,2,1,0⟩],
      F.split_accepted ⟨false,2,0,1⟩ 0,
      H.allCap [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨false,0,1,0⟩,⟨true,3,0,1⟩],
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.low [⟨true,3,1,0⟩,⟨false,0,0,1⟩,⟨true,2,0,1⟩,⟨false,3,0,1⟩,⟨false,3,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨false,3,1,0⟩,⟨true,3,0,1⟩,⟨false,3,0,1⟩,⟨true,3,1,0⟩,⟨false,0,1,0⟩]⟩
end Exterior

namespace Exterior
def star28 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,1,0⟩,
  ⟨false,2,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,1,0⟩,
  ⟨true,2,1,0⟩], basisStar 2 8 9,
  [localDegree 4 1 0 ⟨false,0,1,0⟩,
  localDegree 4 1 0 ⟨false,2,1,0⟩,
  localDegree 4 1 0 ⟨false,1,1,0⟩,
  localDegree 4 1 0 ⟨true,0,1,0⟩,
  localDegree 4 1 0 ⟨true,1,1,0⟩,
  localDegree 4 1 0 ⟨true,2,1,0⟩,
  shiftOr false false 2,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  shiftOr true false 2,
  shiftOr false true 2,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,4,0,0⟩,
  splitCell ⟨false,3,0,0⟩ 0,
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  splitCell ⟨false,4,0,0⟩ 2,
  splitCell ⟨false,0,0,0⟩ 2,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 1,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,1,0,0⟩ 2,
  splitCell ⟨true,1,1,0⟩ 1,
  splitCell ⟨true,3,0,0⟩ 4,
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  splitCell ⟨true,3,0,0⟩ 3,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,2,1,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,4,0,0⟩,⟨true,2,1,0⟩,⟨false,2,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,1,1,0⟩,⟨true,0,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩,⟨true,0,1,0⟩,⟨true,2,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  splitCell ⟨false,4,0,0⟩ 3,
  splitCell ⟨true,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  splitCell ⟨true,4,0,0⟩ 3,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨true,2,0,0⟩ 0,
  splitCell ⟨true,0,0,0⟩ 1,
  splitCell ⟨true,4,0,0⟩ 2,
  capAll 4 1 0 2 [⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,2,0,0⟩,⟨true,3,0,0⟩],
  splitCell ⟨true,3,0,0⟩ 0,
  splitCell ⟨true,2,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  capAll 4 1 0 2 [⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,1,0,0⟩,⟨false,0,1,0⟩],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
  splitCell ⟨true,4,0,0⟩ 4,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩],
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
  splitCell ⟨false,1,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
  splitCell ⟨true,1,0,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  capOne 4 1 0 2 Cell.j [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩,⟨true,4,0,0⟩],
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩]]⟩
def star28Proof : ℕ := 0x80008c009e03009800a5008f00a100800093060085008000830081040004800024000a000970080009400a400900600a5009c008000910400a60098009d008000aa05010202a5008902a30300019c0329070007800890080020002801970095008700890229012301050083019c00820186008001250d008000920200028000c400012c00404001950121008700800104008301a7011a01a3090080009b00a800a400920096060093009700a9009c008000a50601800224010903830187008400850218008a021b0202020101280d000d80002400016c00014000200000e40002c4000d4000568000440005dc0005400067000084000778003140008000a1009d008d00940091060095008000a2008e009e0092060282008100800214008304a1021d0211038d09000980004400012c000540001c0000940008001000180080010001800800100018009a0096008d0080008800840600068009500800089030003800940080008803000380093008000870300038003d4000a3009f009600800093008f0600a4009b008000900400a7009a0080009500a30500990080009600a200a60500058008000a500910300038008a008002008400a50129008000850117009a0700078009b00a400a8008000960500058010202a300860300032702a1019a0700078009200a6008003000380091010200840080011f0183008601210198022501930b000b8003f40002dc003e40004180004400048c0005400095008000a2008e009e009206009f008000a3008f00960093060212008000810085020304a20082021e0215038e0a000a80005400013c000440001d0000940008000a0008c0300a10080008d0300900087008200800081008b0600068001740000cc00234000130000840008001000180080010001800800100018008e0080008b0097009b008706019a008000890196010d00850181008f018809000980005400012c009400800088030003800930080008703000380092008000860300038003d4000b38002440010a0082008f0217010802000193018708008b02200104019100900098009e00800103009c0a008c01050112022100910099008a01000104009d0a0081010f008600a0011a0080008e011c0800088000c400015c00084001010088011b0080008e020d009500860190021d02190b000b8000140008e0119019b018d008501120080019f008409009e01a20092010b00850103018007008a01020193008b01a50080011801a1011f0900a1008002000280007400080009900a8008904008300a30080030003800960097010000a201a6008900a40700078010a019a00a500840105008000820092008c012701a90b00a5008002000280007400080008b009400a0009900a6008a0700078000440001b0002040008000a101a501160086008e00880095012309008901810092008a00a401000093009400a0018300820b000b80017400017c001640004a4003c40005bc000c400192019d0080020f021b00820108019f0101090009800024000724000140010e00860104019c01200080009307018c0626030a008e0113008d030903190798010009240220059b09280e008001000180080010001800800100018020002240197008a008101a0021201090800088008000960089019f0123011101070700078008200800200028008100800200028009c009000800300038001140003700001400105010f0087009400800121019d0701890201008b021000910193022000800098021c0a000a8000140008e0086008000a00104019c06009f0096009100a3008005010203000088029c0322029e01950700078008f008300a1008400800500058008000a500a1009300980500880100008a009201a000a40600068009f008000a300930096050005800840090008500a200800500058008f008002009a0095008000a700a3050005800880080008300a6040004800880093008700a50080050005800970112008a00860081012400800108012000890a000a8003b400081008d01100095008800930080011e0122010600870b000b8000c4000314003440004ec003a4000668000e40006fc0012400087400394000cb4000640014c800054000840091020002190182009500890700078000940009000800099009d0084008d008807018f0080008b020a020100910218021c08000880005400080009c00830300880080009d008404008c0080008b008d04009d00aa0095009a00a6008000910700ab009e00a70080009b00920600ab00a2009d008000af0501aa009c008600930180008400ae070007800a000ad00a90080009d0500058008000ac009300970400048019c0186008902880115009601a2009f018000b10207030101ac0d00b000ac00a30080009e050005800850094008700af018001ab009d070007800a100aa00ae0080009e05000580080009800ad0094040004802850321022e01aa0086011200930188021c01990182018002040d00980088008000820401800088009501ac00b001070114009e00860900b3008b00980089018000a101af0700b2008000ae00a200a50500058008a0080020002804800499009d02890188048203140195068a048304a3020b03b0098706810806100010800384000254000e40003180008400038c00024000490003740007540034400092c000440009c00005400090008200a900940093008006009400aa0080008300910501930282019000840080009402a9008108000880004400010c000540001a000094000c3000014000800100018008001000180080010001800870080020002800860080009c008f00850090060006800800082020002800800081020002800800099008d030003800364000ebc00174000f3000234000f94002240010d0080010c0091011e0184019a07009901010095021d0200008d010700880800088000940018e0080008a021b02090201009002170800088000540008000a6008b009400a200990600a500a90080008e009c009706012e008001b001a3010b00880220022c008209012f008001a1010c008901b10124008301ad090091008000aa00860081008306000680017400012c000540009b0080008600ad008101a900830700078000640009600800200028001840029902040103009801810200008502a50129021c01920b000b8000e40003cc00024000a400980228010002020093011200a00801a9009900a5008001830504100081008904980104008004120e280e02042004a40b000b80006400013c000540001f00009400067c000140008001000180080010001800800100018008700800200028009500a3009a00a7008c00800600a4008d009b00a80080009606008c01020127009e009900ab00800700a700800200028000740008000930083008804011e0129008401a7019b0086008001ab010509008000850228021c012a008701ac019f01060900800082009b008a0104008300ad00a901050900a900800200028000740000ec000540001b000174000274000840002e8003540003e0000240004740001400081018000a4009201a001040600068000640008c009e0081009a009202000222070007800094000a000850093008e00810080009c0700078000440006e40080009a008e030003800800099008d030003800800098008c0300038003240009700a5009a018402290099008000920800aa00800083010201a600980601a9009b0086008500ad01000600ac009c009f00a80080050005800800099009500ab00940500058009d00a2008000af00ab0500ae0087009c0086010001aa060006800a9009d008000a000ad050005800ac0095009a008000960500058009600970120010602850095008403290082009e0080022d029b0d009500870080008604000480002400014c0034400032400334000490000e400052400064000a400980228020201000093011200a00800910099008400a50083008000a101a908022a0080009400a6009a00a20104010508021100820080021900860225021304830284022107290b000b80004400016c00174000220000540002d4000940008401b000a30120012c00860100070087008b008000af009d0101012b0700078000c4000aa008002000280007400087008d0083012701990100009101ab01a5011e0a000a8000540008f008100850125010000a900970700078000640008f009700a300810100009f01a707000780009400095008100800087008b050005800174000410000840008001000180080010001800800100018008600800200028010202260080012200970086009e0099008f01160a01830098009500a300970227008000900801070084009400a6018001a206000680006400011c0005400096008d00950085008401230080008900a709008000a3020002800074000a4010000820081012000920085008a0800088000640001a0000840008b009d0081009902000221009107000780009400100022500900121009601040115009d008e00980a00a60083008200880094008c0122008000950900a200800200028000740000ec000840009e008d0101009a00920222010c0200080008800094000860100022001810193020e01020095019c009a0a000a800054000348000440007d400800099008d030003800800098008c030003800800097008b0300038003240016b8002440026a8002240028b4000f40039cc003140052a400104001840109011a00800108008d019607010c019501010091021901890100070007800094000800086021302050201008c018a021708000880005400088009b008f019f0084008b01000700910090009c01a0008000890085008c009e09010e008d0086009f0119008000810089011b09000980008400015c000c40008d0118008f0085019c010c011a0081008800800a000a80001400104009a0180008101960088060006800064001010218009000940084010000880700078000940008a009e00800300970080011c012901ab0082009e0127011b09009f009400a8009a00ac008006011e01ab01a7009c019b012900820086008009000980001400012c00044000850100008100a8009601a4060006800064000a20101009e010a00960200022607000780009400086010400870080009d0118009901a6012a090095010100a2008d018002290600068000940010501a90082019700860080011c01a50103090205020401010596010800a007a8061002000824059b020201060d000d80009400019c00044000a400b1009f008000ad00990600a500a0009a00b200ae008006013300a00131010201a301af009f0083008001260a00a001000083008f01ae00b206000680006400013c000140001d0000240031a01aa009d0081048004ae0192019e012609000980009400080010001800800100018008001000180080008402000280080008202000280080008102000280080009600a20300038000b40004c4002840007e4000540008e0090008600800081008f0600068000e4000bcc00314000800100018008001000180080010001800800091008c0086009e009a06008901190095010a0090008e0080011d0101010d0a000a80001400013c009b008900800300038009a0088008003000380099008700800300038003040019003000184011a02250323009f0227008f09018001830081022401a6009e03a202160800088008000a500a1009500980500058008000830200028009e0084008901a70119012b010007008000a7020002800074001a40086009b01280116010000810700078000640008501ae0089011f00aa00860080009e00ac0901a9009b008b00ad008101000600068000640018200a70186009b00a9022b00a30080021c0900098000e400104022500830080019c00a70229008100a102190a000a80002400084011c01a501270199009a01a90080008309012400810086009100a80096010007000780006400013c0008400042c0001400082012000950080008401a20194011901a6090227009900a50183021a022900a1018008019000a2010c01000227023600ae00a600b20901b1008001a30093012f012801b5011100810900098000440018d012302a400a2010902b3008100ab0100012f039f0b000b8000e400080010001800800100018008001000180180008a009d008c019c01aa01ae01210800088008000820200028008000810200028008000a7009b0300038000b400187012b009d00a9021e0100022d00a50099090108008001a8008a0126019a011f01ac0081090009800044000a00080008c008a008b05008f0080010a018b008e00b3008100a40209041f0a000a80004400080010001800800100018008001000180180008a008c019c01aa0121009d01ae080008800820080020002800810080020002800a7009b00800300038000b4000328000e40004b000124000918001440010d0130010002320225008c009e02a200aa02ae0a0081010d0080012b008f01ad0124019f01b10900098000440009e012d02af03ab020a02a20109008100a70100039b039f0c000c8000e400080010001800800100018008001000180099008601aa019801a60088011d0180080008800820080020002800810080020002800a3008000970300038000b400045c00024000e5400014000f180005400150c002f4000a50100020800a1010d022900990700a300960100022a0189008e0601020101008001970225011c01a9009e008401060a000a80004400013c000540020900a6010000a2010e022a009a07018a00970100022b008f00a406022401010080029802aa01020085009f0226021d0a000a80004400013c000540010000a9010c022d009d00a506009c008000850096008600a8060006800a7009e009900ab0080050005800aa00890080008e0400048018000a102290107009900a500880700078010000a6022e00aa010d009e060087008000a900860097009d060006800a4018000a8022c010a008b009c070007801020580022b01a302090203021e0405020a01a7010403150c000c800800089008e00aa040004800a7009b010a00800098012b0097070081018001aa0097010403260108018901870105011a0b000b80006400015c002e4000430002d4000694002c40008a0002840020900a6010000a2010e022a009a070097010000a4022b008f018a060802050102800b98008a0926008e0baa021f03040089091d0c000c80004400015c000540019704b3008000a201af049201a3031f012b09008001000180080010001800800100018008000880200028008000820200028008000810200028009c008000a80300038000b40009c00800099010b00a80098012c0702000099008b010100ab010402270102008a008f0a000a80006400014c002b40008b0080008103010b00a4010000a8022c009c06000680080009e00a700ab009905000580080008e00aa0089040004800a300a7020a010f0100022b009b0700a50098022c018b01000090060082010000a500a7018300980089022b009900870181018a009e0d000d80004400016c00054000210002a40003b80029400079000284000a30100009f0206010b02270097070187009401000228008c00a10604030201010001950107009f02020111019a03a70105022302060d000d80004400016c0005400021000274000bf8002640018f0090009a010101220086010e0080009e00920a000a8000e40017a400094000800100018008001000180080010001800980090021101000220009c0104010308010401000099021202210091009d008d010509010100800102028e0213021c02a00095011a09000980004400015c000540011900950101010a011d008e008000890090010d0a000a8000140002e40099008b0093021b00970180020c07000780080008202000280080008102000280080008600980300038002540033c8002440042f40023400472c00224004928000d4009cac002140019b0099008b01000086008c0097008308008a011c01090085010001980083008f011909008000980200028000740000ec0008400080010d01960118019a00850082008b018a0901800082019b01880084010a01980197010e09008000970200028000740000ec000540001b000014001960092008100860180050005800094002000082010701810103019100890210019409000980006400098019a00860116008b008d00800082010a090480011701830188010a0419010101110495008c02050b000b80006400102019b00870117008e0080010b070201018901840480041a008d01120496020609000980006400100008400880086009c0099011800850800800098020002800074001000081008300990096008201150085080008800064000190000c40002f8000840010001850215010101080191008d070007800094000800082008700810400048000540005b800044000aa800034001100082008c0080019d018a009202190088090105021a01000107008d008a031e0103008e0093011c00890c008001100219019d018a00920102010808000880008400017c001840008000970200028000740008000820094018d0089021a02070216008f00850a008000960200028000740000fc000540008100850100010902120183008b019608000880006400088008001070084008d0094011a0196008909010800850197008e011b0100008a07008000970200028000740000cc001840008a00810193011700860100010407000780006400302011101050100031702130088008c008701060a020101000105008e008902120216008b010709000980006400016c000940003cc000240008d0117019600840089008000820106011a090096008002000280007400100008a019d008900870199008c008200860084009b0b0080009902000280007400081019c00880100008b0098008300850093090082008a0083008900870119009d0100009a09008000990200028000740000ec000c40001b00008400082010000870085011501040194008b01180900098000640003ac001840008502150081008e018005000580009400086008c009b00800088010200840199019d090103008d008701000089019a0085019e080102009d0086009a00880119008100800800088000c400013c0008400080009702000280007400118008101000087008b0115019401030800088000640008f01980102008000940083008707008a010102170106008f010001020213008c09000980006400013c00094000810080008200880400048000540004e400044000a5800034001800196019a008a010d010b0082018801810900890087009d018001020199060099008002000280007400093009c008400a0009a00800600800083009b03000380180009a0081009c009b008700860118021e0900098009f008700800300a001a2008000920186019c0115008a0101019e0a000a8000e40009e00800086030102010401a1009d00910185009b0114010700890080009f01010d000d8000e400013c00054000820080009a0093008c00890084009c00a009011d0080010701a3008b0082009600a1011f090086008002000280008400080009a008c00930082008900a007000780005400019000184000254000440004f40020400080008e02008d00a0009e008400a4008000850700078029d02000323008d0196010301870104029f0900098009c0122021e008c01800083008e008201060900098008600a1009b00800081008a0600068008a01a00088008e01a4009e0085008c0082010000a20b009700800081009100a5008a00a701290801040090011600ac008c009c022801130280008500870b008000a80200028000740009200800200028000a400016001a7010000850088009a008f012300a508000880080008f0200028008201a7008500a5008005008f00800200028000a40000ac0080008201a80089008500a6060100012900860093008a009900900085009100a701250b008000a502000280007400010c0004400080008e0200028000a40001f4001f40005b400184000810180011d018d008b02a10091011b0084008901070114009f00880e000e8000540007ac001e40010b0085008a0088011a009e01180080080008800084001a9010e01000093009000a3008500840088012500a600870c03280184008d00a201240083011000910088012601000b000b80085022300a100910083010000860082011301a700a40b000b800a40100009200a202260081008e008f0120090009800a3010c03a1018f01a501150080008d010501830207008a0c000c8001d40008a0090008d008700a3008f0100011f008500910a000a8000840008a0087009d01aa0092012600a801000800800092020002800a4008300800300038010000a5008100a10227008f00a300870800088008800a90080030089008001ac00aa00840500058009400800200028008c0080008100aa00a605000580083012700930229008d019900800110008b0109010100a501080d000d8001c40008000900200028000a40002a4001b4000a9008000850084008900a500960700800091020002800a70080008200a30089050005800800094009001a20086008e0082010800a401a60a000a8008100930121008f0125008900a3009500800082008d0087008c00840e000e8001a40002f00019400089008f011e008c0084008600a20100008e00900a000a80008400086c0018400080008b0089009f008301060081009b01040900098000540009a0080020002800074000e84001740019c40016400207000154002158000c40319d0794108b1e00220a151209110f9b0102081921210b0224010e0082020d0094011e02000320009c00970a01170098009a01aa008000ae060618020202000299052f00a201a907ab021f010301270b0222009701230237018000a900ac02390133033500b10b01a100a8010a00a2018000a401380081020b01b40a000a8001440008001000180080010001800800100018008000980200028019b01ae009c009e0117010000b20700078008000990200028008000980200028008000970200028001340003a400124000488000e400080010001800800100018008001000180080008d020002800a7010000910190010c01a300930700078008e00800200028008d00800200028008c00800200028001140007340010400080008d010c00a3019f008f0600970180010e0320028d0094009e00a200850224008202830c009301230102008d019f0180009d00a10081009b010c008f0c000c8000f40001bc000e4000250000d4000a84000c40008001000180080010001800800100018011b008e0085010401970080010707000780082008002000280081008002000280098008400820194019201800600068000b4000d840006400200008e00860104021505000580009400189048000900186031d0499018a01020104021b010d0b008000990200028000740008d0087008300860105011701800196011a0900098000640010f019901090085019c018701980180008409009800800200028000740010c019900820180018401960106019500810900098000a40001b000054002160105008f008101800500058000940019a049c03020186018404180109010a01110180008f0b0101019b008500830080010902170090008e0119008b0b000b8000840009600800200028000740028a031506170205018f06000301018708130204020c0b000b80006400089008000810082040004800054000348000440007a4000340008100800088008204000480002400389400014004bac000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star28_ok : star28.done star28Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star28_done {G : Board} {F : Frame G} (H : Star F 2 8 9) : False := by
  refine F.finish star28 star28Proof ?_ H.basis ?_ star28_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 2 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 2 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star28.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star28,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨false,0,1,0⟩,
      H.degree ⟨false,2,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      H.degree ⟨true,1,1,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.shiftedRule false false,
      H.degree ⟨false,4,0,0⟩,
      H.degree ⟨true,3,0,0⟩,
      H.shiftedRule true false,
      H.shiftedRule false true,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.degree ⟨true,4,0,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,4,0,0⟩ 2,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,1,0,0⟩ 2,
      F.split_accepted ⟨true,1,1,0⟩ 1,
      F.split_accepted ⟨true,3,0,0⟩ 4,
      H.degree ⟨true,2,0,0⟩,
      H.degree ⟨false,3,0,0⟩,
      F.split_accepted ⟨true,3,0,0⟩ 3,
      H.low [⟨true,3,0,0⟩,⟨true,2,1,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,4,0,0⟩,⟨true,2,1,0⟩,⟨false,2,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,1,1,0⟩,⟨true,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,4,0,0⟩,⟨false,1,1,0⟩,⟨true,0,1,0⟩,⟨true,2,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      F.split_accepted ⟨false,4,0,0⟩ 3,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨true,2,0,0⟩ 0,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      H.allCap [⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,2,0,0⟩,⟨true,3,0,0⟩],
      F.split_accepted ⟨true,3,0,0⟩ 0,
      F.split_accepted ⟨true,2,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.allCap [⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.low [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,1,0,0⟩,⟨false,0,1,0⟩],
      H.price true [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
      H.degree ⟨false,1,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
      F.split_accepted ⟨true,4,0,0⟩ 4,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩],
      H.low [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
      F.split_accepted ⟨false,1,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
      F.split_accepted ⟨true,1,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.capJ [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩,⟨true,4,0,0⟩],
      H.low [⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩]⟩
end Exterior

namespace Exterior
def star29 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,1,0⟩,
  ⟨false,2,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,1,0⟩,
  ⟨true,2,1,0⟩], basisStar 2 9 8,
  [localDegree 4 1 0 ⟨true,0,1,0⟩,
  localDegree 4 1 0 ⟨true,2,1,0⟩,
  localDegree 4 1 0 ⟨true,1,1,0⟩,
  localDegree 4 1 0 ⟨false,0,1,0⟩,
  localDegree 4 1 0 ⟨false,1,1,0⟩,
  localDegree 4 1 0 ⟨false,2,1,0⟩,
  shiftOr false false 2,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 1),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
  shiftOr true false 2,
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  localDegree 4 1 0 ⟨true,4,0,0⟩,
  splitCell ⟨true,4,0,0⟩ 3,
  splitCell ⟨true,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  splitCell ⟨false,0,0,0⟩ 1,
  splitCell ⟨false,1,0,0⟩ 1,
  splitCell ⟨false,4,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  splitCell ⟨false,3,0,0⟩ 1,
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 2,
  capAll 4 1 0 2 [⟨false,0,1,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,1,0,0⟩],
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨true,3,0,0⟩],
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
  capOne 4 1 0 2 Cell.j [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨true,3,0,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,2,0,0⟩ 0,
  capAll 4 1 0 2 [⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
  splitCell ⟨false,3,0,0⟩ 0,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 1,
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  capAll 4 1 0 2 [⟨false,0,1,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 2,
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩,⟨true,1,1,0⟩]]⟩
def star29Proof : ℕ := 0x880080008b009400980086060213008f02010080008402030217018a0800088000540008000930085030086008000940300960099008000a600a200940600950080009b00a30402a2022602920101008002190084009e020209000980004400010c000540008000a000ac00b0009e00a306008000b100a100ad00a4009f06009c00ac00ae008300a30080008107000780005400010c0004400318030c00800088012f010200ab009b008302990a008c00800200028000e40000fc0009400080010001800800100018008001000180080008c0200028008000ac008103009a008000a100aa00ae0500058008200800085030003800a800800084009d04000480080009900a70300038009a00a80080009d00840500a0009d00ab00870080050087010000ad0082009c009800a100aa009f0097010300840c000c80005400096009c0109009d008200950080008408000880009400020000044000284002b40008000960081009b009800a400a80700078000240004ec0080008e02000280080008d02000280080008c0200028001f40009540012400093008000a3009f009600910600800094009900a600a200960600920091008600900080050091009300800092040080012300820087011a01100127008102060113009101050c000c80001400013c000240001c000044000820093008000a1008905008e00920084011701020080011002030124010d01a000810c000c80004400014c000640003cc000540004600017400080010001800800100018008001000180080008a008c008f0098009c060006800890080009703000380082008002000280081008002000280094008000840300038001540011d4001140012380018400129c002a40008800830080008500950091060089008600840080009200960600830091008200800088008f008107000780005400010c000440001a0000340019300800097008700830188018407008902120216008e01010107008b0100020309000980009400083008000850194010701840190008901810900098000140010d010c0080008700820198011c0116008f090180008700830097019b00820600068000940008001020091008400a1019d060080009d0200028000740018e008f011501a2019e008a012000800089090094009201110084008c0121011b019d008000810a000a80001400109009d008c019f009b01010087008b008000860a000a800114000240000e40010200880084019c009801800600068000940022101980123008001a5008b0211008d010c0901a2012401a60080008c01920119008e010d09008806230084008004a701240325018d0613049a010f030e0c008000a302000280007400011c001640001e0000140008001000180080010001800800100018011f0089021d01a10108020d00800194008709008200930090008b00a001010089008008000880001400014c0480019b05980082008f10a4008e0a99041d05a80a8a0b00a40080020002800074000800100018008001000180080010001801800109008a01a2021e020e019500880800088008000820200028008000810200028009f008f0080030003800084000308008000990089030003800800098008803000380080009700870300038002940008a000044000c8800054001020180009700870193008c0086070007800064000a200af009b00ab009800800600b200a50080009e009b00ae06012d008201a30086010501af0126008001b309008f00800200028001140000ec000240012b0082008401b100830124008001a101ad00a20a00a301a2008501250084012c008001b201ae0900a400800081009d00af00ad008507000780005400013c00044000210000a40003bc000140009700ae009a008000a100aa06008e01af0103009b008000ab06010e008102000917041a030204210c2e048d00a3062a01830c000c80006400015c000140001f000094000800100018008001000180080010001800950080020002800a200800092030003800a100800091030003800a0008000900300038002840010001a600820086011a009d012a0700920080020002800074000a30100009301a70086008106000680009400200010100a50221009a0095011307000780006400098008e00a5008000a1009106039b02ae043200a3008f00b0029e01910080009f009002250c008001000180080010001800800100018008e01aa01ae0084009f008a019e01210180090009800860080020002800850080020002800840080020002800104001a900a50088008400950081010007000780009400081008700970223009c018000a70700078000640008400a3009700940093010501860080008202270a008800a8009800800224009d020200960807a302010910018805930c270107030401800606009c059a0305018200830f000f8000440001ac00064000280001840006b80001400074c0005400097c002040008d0087008003009d009e02000082008c00a2022e00b208008f00800200028000e40008d008200af00800098050005800094000ab009800af0080008d009b00a20700a300b0009900ac0080009c06030d0081012d042b04220318042f0103008200800084041b0c000c80002400015c000140002000004400038c000540008001000180080010001800800100018009500800200028009b00a8009400a4008000910600920080009500810400048000240000dc0080009100a103000380080009000a003000380080008f009f0300038001f400083008f009f008e008000910600840080008f009204009a00ad008000b1009d00a406009e00ae008000b200a5009b060235022202b9009700b700890198022c008000a60088009602250d008001000180080010001800800100018008700a800a50085008000b500840700078008600800200028008500800200028008400800200028001040002b4000240003480001400180008101aa009e00ae0500058000640022802180115020b022c0089009d019f0080008a00810b000b800094000800100018008001000180080010001800800095020002800a200800092030003800a100800091030003800a000800090030003800284000700000540007740011400080800224000ed0001640008001000180080010001800800100018008000890200028009600800086030003800950080008503000380094008000840300038002740009a01190100009c010201290225009e009409008500800200028000e40009b0180008a0082009a00aa0226009f009509008600800200028000e40008401a30227010601010080011a009f019301020a000a8000440001c0000540009d00ac008001840228009c008c009700980901ab010000860097008a00a70081070007800094000830089008000990101009e00a902250800088000640008400800200028000e40008a00ad0086008004010805ac011b030002b0022e0104008f02250182019c02090c0080008c0200028000e400101009d00a20100022900ad0600068000640001b000ab0080009e009700a7050005800800096009800a600950500058009900a9008000a5009c0500058008c00820098009c00970180022800ac009d09008800800200028000e40008400800089008600ad05008401810100011c0109018b009b010801a8032c01830097010c0d000d8000240008700800200028000e40001b0000940002c8002640009a00ab00aa01000082011700a601ae022c0103010701040c008a00800200028000e4000aa008a008300800400b2010700a2008000a70082022e070080008e0200028000e4000ac0080020002800074001020229010000a200ad009d0600068000640001b400014000228008000aa00a6009d0096050005800a9009c00a500800099050005802a400a6020000940093008800a5009d0081012800980b000b800af0082009f01ab008400a00100009a08008b00800200028000e400088008000ac009c00820500058000940008e00ae00820180009e022a0099009a009f09008a00800200028000e4000a7008a009701ab00820100060006800094000180000540009a0118010000aa0202009f022607008000ab01a7009b0183008b0600820084008a009a0085008301060080009809000980009400012c000540001d00006400050800254000a30002440010a0001840013100012400100009f00ae0082008601aa0099009e080100012f0083008701ab00a2011f07008000ab0200028000740000cc000e4000870097008400a70081018001ab070007800094002000099010100a90225009e01170700078000640018501970098011e01a701ab008700800084090200008a008100aa0226009f009a0098080008800064008020ba400990089030405010280091b022009280b940b000b800044000230000540009a0107022b0084008f009f00a000af0180009b0a009d012c008000a301b000ae00830087011c09010001ad008600a100b1008a008207008000ad0200028000740000cc000a4000190000e40008c00810180009c01a8008400ac0700078000640008402000101009600a200a6022a01050800088000940019e009f01aa00820128008601ae0121008009008901ad01a901070199009a01200083008001ab0a000a800054001ab018000870081010500a7009707000780009400082008900990180009e00a902250700078000640002b4000140008000b7008f008d00b300aa00a30700a901b4008000830082012b013201b801a809009200a7008300b7008005000580009400011c000140008e00b600b2008000a200a90600ab009b008200bb008601b700a6018008009000800200028000e4000a200a4013800b40096010000810700078000940020200a6008000a8023400ad00b800980805b3020103a3020f043702030100023500ac010403aa01170c000c80004400017c00064000328000240003bc0005400080010001800800100018008001000180080009d0200028029f009e010e0200009a00a302aa00ae009909000980080009602000280080009502000280080009402000280023400084011f00820100012f01ab00a207008000860200028000740008700ac00820080009c0500058000940008a00ae008000b200a5009e0600a100a8008d00b500b1008006012e0080008601a401b001030127008101b409000980002400080008e02000280011400018000014000a200ab008500ad00820080009b07000780004400084009700a90099012d008101000700078000940009d00ad008d0080022900a20202009b08039805a80203010d0204042c02020100022a00a1039f010c02010d000d80004400018c00064000514000540006900022400080008c00820300a700ab00970080009e0500058022a020205a8010401170198008a022101a4022c02000b022901970114022b011e0103012001a301a700800a000a8000e400018c0099009c008000a500a905000580080008b00a0008700b0008a0600a4008701ad008501210131010007008000ad0200028000740000cc000a4000830081009d009b01a900ad01800700078000640008600820080009b00ab0500058000940009d00a2008600b100a1022d009c00840100090080011c012e0130012c0087009d00a3008100890a000a8000e40008100830100009e01aa00ae0600068000640008000880200028001140022e0100008c00a60109020400aa009a080085009c010001a9008b009801030088012d0181009d01860084008d0e000e8000240010400a3010100a7012b008000970700078000e4000240000940004c00005400077400214000a50001a400191800184001fe0001240009c01000104009401190225009a009e0129090100012801ac009f00aa008500890119011809019b009c01a70081008001ab01250086011e0900098000140010000950081009300a500820129070007800094000200000e4002000096010100a60222009b011407000780006400108019d00a8018000860097021600a200870226022a0b009400800083008900990181009e00a902250900098000240011500ab008800a7008700a900980080010400970a009a0081018001a6008a00aa06000680006400204051401990189031b02050200052400a0052805810b000b800094000220000e4001800099009a0089008200a90225009e00940900840124009b008901050095012800990114008302000b000b8000e40018701a8008200a4009400800105008301040903a30200010701080227019a020301010405009c0204010201930d000d80006400019c000440003440018400073800054000acc00204003028001740008f0087008003009e009d00820200008a00a200b2022e08008f00800200028000e40030f03ad0089030d03240084039d0102008004310a008e00800200028000e40000fc0009400020400054000800100018008001000180080010001800800097020002800aa008600a60080009d00960600810080009400970400048000240000dc0080009002000280080008f02000280080008e0200028001f4000870092008000950401ac01a80187011f009901980080008608022701000083009b00ab010100a000990800088000640008700800200028000e40019a01a702230101008002130182009f008409000980004400025400054000a900880099012a00ad0082009800a2008000ab00810b009c00ac008300a1022801800600068000640008800800200028000e4000a400a800940080009b050005800a300800093009200950500058009600a6008000a200990500058009c0082009b00ab022700960097018008008000880200028000e400182010401aa00a60096008006008400860180022501a9018301810082008709000980006400012c00094000800085009b008700ab0500a6009d008000aa009605000580099009c00a500a90080050005800800094009600a400930500058008000940095009700a500890600ae00a100aa0080009a05008700800089009d00ad0500058008e009c00990080040080009f00af01ab01830500b3008f008d00a300800500b20084008e00800400048008600800200028008600800200028009e011d00af00830089010b009a011f0080008100ab008c0087008f011b0f000f8001e4000250000940002d400054000348009e00a7009b00ab00800500058009800a60096009500800500058009b008000960098008b00870082009c0083008500990b0097009a008c008004009c00aa008000990085008b009700870081009a0096008300820d000d80005400014c00044000230001d4000754001140007e8001c40009b000184000c10001b4000f2000124001214001a400083009f008e008f00800091060084008f0080009204010a00980180022700880217019e00a300890086022b0b02260080011a009d0083012a0181009f0095090009800024002050514019902150189020305240206031b00a0052805800c000c8000e4002a4022801070083018001050082021b00a0008602940b011300a9008301250087011501080080009c008401060b07240528018901800587020604050202071400a00203051b01960d000d8000640001bc000240002a000044000aa008a0180022c02280089019f00a4009902180a01ab01a901ad0105008a01200080009a01990900ac0082018001a8009c05000580006400011c0001400900029502a5009a008a0105022109290581090009800094000a600b600840232018000a100a700a20800a200b5019f00a500b100920180008e0081011300a10b000b8000e400081018001af00b300a30500058000640009d008000af00920102009f0133008e0800a0009e008b010101100080010e008200ae013201910b000b80006400016c000940008001000180080010001800800100018009a0080020002800990096009c0097008000a7060006800800093020002800800092020002800800091020002800194000590001340008100840080008f0095008306000680018400090400124000e6c00054000ee000114000f74001740026c40016400080010001800800100018008001000180080008902000280085008a009a028b02960200008f00860800088008000820200028008000810200028008000930083030003800154006f9000144009244000f40008b00920100019f011b008201010088010a09010000a0009000850087019c00840091080080009c0200028000740000dc000b400080008d018c0081010f019c01980116008309000980001400480020b01050183010f049a008d041601870186010102140c000c80009400100009800830084009e008f019a008e0800820091008700a10100019d06009d008002000280007400082009a0106010401a0009e031c00850089028000880b01020100009f009b008a00880081009d008709000980007400017c00114000264000e40018001810110019d01990188010a008600850900900086008000a00102019c060080009c0200028000740031b01860094032101870102019201800104049d010a021f01090d00910085008001a00086010101030093019a0089009e019c00880d000d8001140019a01050082021000860220019c0101019309012301990080010e008f008b01a501a9011c090324021d038d031403aa038c038f019200830113018201800c011e019501a901a50093010001900094018d01ab0a0200008f038d00aa009201810083008c028209000980013400016c0012400026000114000800100018008001000180080010001800850093008d008800a3008000960700078008c00800200028008b00800200028008a0080020002800104000500000f40005c4000240007cc000e40008b4000b4000978000140010c0184008201990195010601800081080008800094000d7000054002000096021200810086008b00840700078000640010c0080008200860198011c008f0096008d090115041704800183049b008e0205010c0110018801010b000b8000940010d008000870199011d009001020704800418008f0184049c0206018901110201090009800094000800097020002800074000190000e40020000870097010501010213008c0700078000640008c008200800081040004800054000450000440016140003400b734000d400b960000c40008901080099008e008a011700840080019b09008f01000109008b01180085019c07010000830084009d008c00820119009a08008000990200028000740000dc000b4000180000a4001980081008b00870105010001140700078000940008300800102008700980095008c01940801020217008f010101060213008a008c010009000980009400014c000640011600860185008001980084010b0194008709060002170106008f020d02010083018a08130085011502080c000c8000640020802820215008d01040101008002910113090009800044000250000540010000840086008b008d019a019e0088010209008500800093010101990500058000b4000800098020002800074000820106008500830199009501000088080008800094001820100008e00870085019b0084008c008900900217008a0c021804960481008d0104031a01030180018b018f01090b000b8000b4000950080020002800074000200000540008b008100850180021105000580006400119020a01820304008e041b04970113010001860a020b01830200041c04980114008f0305018709008a00820081009800800117009b01040800088000b400014c000a40008b009001010107021801030214008d010009000980009400080009302000280007400081008b008000820400048000540003ac000440008ac000340008b008a021a0208018d010202160100008f02170a0080009602000280007400180008d019d0082019a010e0199018b011009008000990200028000740010200860084019a0096018006000680009400a930492048a0082040c0815109e0c200f0004170c22088b0c0080009e0200028000740008001000180080010001800800100018008400860105018f0208019c0180021808000880080008202000280080008102000280080009900870096040004800084000328000440004d400054002000211011501030112008b0108008501860900098000640018e008b02180209021b008c010000820090021700860b008000970200028000740018d008a018002080217021a010b008f021600850a008000960200028000740000fc000540018001160212011301040107008c0109008600810a000a8000640008b008a021a0208018d01040216008f010002170a008000960200028000740008d0114008801000105010a01010213011700870a000a80006400081008c00800082040004800054000244000440005780003400085008000820081040004800024000cd800014001cb8000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star29_ok : star29.done star29Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star29_done {G : Board} {F : Frame G} (H : Star F 2 9 8) : False := by
  refine F.finish star29 star29Proof ?_ H.basis ?_ star29_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 2 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 2 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star29.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star29,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨true,0,1,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.degree ⟨true,1,1,0⟩,
      H.degree ⟨false,0,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.degree ⟨false,2,1,0⟩,
      H.shiftedRule false false,
      H.degree ⟨false,4,0,0⟩,
      H.price true [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 1),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0),(⟨true,2,1,0⟩, 0)],
      H.shiftedRule true false,
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨true,4,0,0⟩,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.degree ⟨false,3,0,0⟩,
      H.degree ⟨true,1,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,0,0,0⟩ 1,
      F.split_accepted ⟨false,1,0,0⟩ 1,
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.degree ⟨true,2,0,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 1,
      H.degree ⟨false,1,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 2,
      H.allCap [⟨false,0,1,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,1,0,0⟩],
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨true,3,0,0⟩],
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
      H.capJ [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨true,3,0,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,2,0,0⟩ 0,
      H.allCap [⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 1,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.allCap [⟨false,0,1,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0),(⟨false,2,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩,⟨true,1,1,0⟩]⟩
end Exterior

namespace Exterior
def star38 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,1,0⟩], basisStar 3 8 9,
  [localDegree 4 1 0 ⟨true,0,1,0⟩,
  localDegree 4 1 0 ⟨true,1,1,0⟩,
  localDegree 4 1 0 ⟨false,0,1,0⟩,
  localDegree 4 1 0 ⟨false,1,1,0⟩,
  shiftOr true false 3,
  shiftOr false false 3,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 2,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 0,
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  splitCell ⟨false,1,0,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  localDegree 4 1 0 ⟨true,4,0,0⟩,
  capOne 4 1 0 3 Cell.j [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  splitCell ⟨false,0,0,0⟩ 1,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 4,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩],
  splitCell ⟨false,4,0,0⟩ 2,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 1,
  splitCell ⟨false,3,0,0⟩ 2,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩],
  capOne 4 1 0 3 Cell.j [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨true,1,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  splitCell ⟨true,0,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 3,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨true,0,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 3,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 7),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩,⟨true,4,0,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,0,1,0⟩ 2,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,1,1,0⟩],
  capOne 4 1 0 3 Cell.j [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨true,4,0,0⟩],
  splitCell ⟨true,2,0,0⟩ 0,
  splitCell ⟨true,4,0,0⟩ 2,
  splitCell ⟨true,3,0,0⟩ 0,
  splitCell ⟨true,4,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  capOne 4 1 0 3 Cell.j [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,0,1,0⟩ 1,
  splitCell ⟨true,1,1,0⟩ 1,
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
  splitCell ⟨true,4,0,0⟩ 4,
  splitCell ⟨true,1,0,0⟩ 1,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,2,0,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,1,0,0⟩ 1,
  splitCell ⟨false,1,1,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨false,0,1,0⟩],
  splitCell ⟨false,0,1,0⟩ 1,
  splitCell ⟨false,0,0,0⟩ 3,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  splitCell ⟨true,1,0,0⟩ 0,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 4),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 3),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)]]⟩
def star38Proof : ℕ := 0x80009a00a3008d04028c0080020102a20083028e021e009702150900098000140008000a2008c030080008d00a3030099012200a701ab0197009a008007008a00800296008100a604aa00990414009804210a000a80005400080010001800800100018008600800200028008000a100930300038008000a0009203000380080009f00910300038005740002dc00084000340001940003a4002a40008000a0008a030080009800a1008b04008000a2008c030088008004a800970412041f0294070080010001800800100018020f008502870088022500860211009401a1008001980b000b8008000a0009203000380080009f009103000380080009e0090030003800574000298001940002fc00014000370000840003d4003940008001000180080010001800800091009a0084040004800850080008300990400048008400800082009804000480083009700810080040004800524001830197008f009300820180008507018400900101018700830198008600940801990180009100840095018800870701010092019a00850096018901860088080097008000a0019400a402280085019f009609019000800101011a019102230103009c00850900098000140009602270193009f008400a30080011e00950900a00221008000aa019e0232008f00ae08012b0080019b008101ad01a4021a07000780001400080010001800800100018008000950200028008000940095009304000480080009502000280080009402000280080009302000280056400231008000a9008e019d00ad009f022008012a0080019a008101a301ac02190700078000140008001000180080010001800800094020002800800093009400920400048008000940200028008000930200028008000920200028005640002e8003840005fc001940006c0002a40009f008000ad019d01b101a0060f000101012802830a02039911ac043002a5031c01a30b000b8000540010004180081049703aa00a303a10309080008800014000800100018008001000180080009202000280080009100920090040004800800092020002800800091020002800800090020002800554000a8009a00a6008002ac011b010901a300a4008401180b0080010001800800100018008500800200028009a019b008000a8019801ac060200009400890095018300a001870227080008800054000a7009900800122009a019701ab070081010600a600820080009806000680005400010c00194000254008000820200028008000810200028008000a100930300038001a4000490002a4000878000d4000aa011d011a0080008b01ae009c0701160097008100a001a90100028c0700078000540008001000180080010001800800091020002800920080020002800910080020002800900080020002800544000a9009b0080008a01ad0119011c07009f0096008101a8028b0115010007000780005400080010001800800100018008000900200028009100800200028009000800200028008f008002000280054400027c0027400224009402260180009f0093020207008601af01a100ad008205a20100041f008d06b301ab0b008c0080020002800194000800100018008001000180088008000810300038008402a90097020000a200960285009b0800088008000820200028008000810200028008000a600980300038001a400032800454000a70099019a008001ab019706021301840200021402260183009f019d08000880005400080008202000280019400017000324000aa009c0080019d01ae019a06028c0097008101a9011600a00100070007800054000800100018008001000180080009102000280080009202000280080009102000280080009002000280054400026c00534000a10080019401a50191009306020d02000197020e02200181009907000780005400010c0041400093800084000e88003940008001000180080010001800800085020002800800086020002800800085020002800800084020002800524002100002540021b4005140022580003400230c005040023b0002d40009c012001a9010b01ab01ad008701800800870080020002800a70089008200a900ab0080060006800a400a800810180008400a6022a070007800a700990109018001ab008506008000a8008a012a011b01ac0086009a0800a502290119009401090080029a0102010101a7022b0105009c0d000d80008400018c00124000220004f4001a101a5009601050180018201a70081011a0900098000140019c092903880316008d032b04ad0127008001250489018b0c00800100018008001000180080008f02000280184010e0092010001a5009900a907000780080009002000280080008f02000280080008e0200028001a40002b4000540008000830200028001b400113011e01840095009601a7008000a308020301800281018f0086019204a200a0009e022600950b000b8000540008400800200028001b40009a00aa009b0100008901ac008400a80801a5011c011401000117009a008501a9008801ab0083011603270d000d800074001a301a70098011c0115018201a90081018000860a000a80001400083008100900080009701a300a70700078000540008000850200028001b4000a300a901a70125008501150103008000820900a400800081008d0400048000540008000a2008200a000a6050005800950083008400a500800500058018001030095009c010700ac01a807008000a8020002800064001a3011c0115018201a901a70081018000980900098000140010201800090009701a300a706000680005400080008f00a600980085050088008000840300910087008000a8008305008b00800200028001b40000ac000840001100088008200aa0080008905010301a5008100920180012301270126009401a901150b000b80007400013c008000970085008600a70500058008a00890080009c00ac008b06009000a0008201160086008c008f0080008e008b00870b00ad00800200028000640008400ae018000a00091008501b207009c008000ad00960086008c009f0700078000740008000ac02000280006400017000034000800083009100a8009a05000580005400032c0008400080009a020087008000ab0094008a0500058008c00ae0080008304000480080009d008b008c00ad0500058009100ac009501840103009c008a00810107012800800b000b8004e4001050080008f0093008400aa009a0126009901010182008a0c000c800124000334000140008700800200028001b4000774004d4000ad800194000d28004c4000f38000d40012bc001440014a8004940019400a100930086009101a500800123008209018200850101018d012203000093022401830520009c009000920d000d8000540029004170293061e060106a4008602000682052204050b00820100008c00a30093019f06000680005400014c000140019300a00092010500a201a400820084010009080403160292049d048205a3010501810283058002a10b000b8000140009b0400018a02a10110049d0083009901010382011f0b000b800054000260000d40005a0000c400080010001800800100018009d0080008900a604030a01800388010e029100940321008104a5031803230b000b8000140008001000180080010001800920191008a0180011401a1019d070007800900089019c00a0018501800600068008f0088019b009f018401800600068008e0087019a009e018301800600068004b40060c03090180021004a50627029a0196019f021806230b2b8b2ba23c260e8f28081d991015108002010e1e38240b000b800014000800100018008001000180093019e0115008b018001a2019207000780082008002000280081008002000280184019b008f0088009f01800600068000b400188019f0284008c0102039204230400011b030f00940b0097008f0087011501a2008201120080008301a4010b01a60c00950100008e00a5008101a106000680005400080009200b100a00400ad00ae00990095022c0082009c00a300b001800a000a8009400ab0200022f0081009200a7009e080008802a10193009b00a3033001970332010001ae021e0a010200b1009a018000a101ad060006800054000a100b10080008f009205012c0115022000990230012300800082010100830a000a80012400012c000140002940013400091008b008c008000820501010090012d00800082008e011c010a08000880001400010c001040008001000180080010001801980091018001a8011b009901a4070007800a701000090008c009701a30198070007800820080020002800810080020002801890094008d00a4018001a00600068000f4000814000d400099c001440010901a00100008d0193010502240090009c00840082009501220d01080193008c0116008101a3019f00800800088000140018601040191008a040501a10110011903010200019d00920c000c8000d4000280000c400507079e0100028b010401950422020e011a01030282029303200d010601910114008a01a10081019d008008000880001400096008800a3008100800500a00087008b008e00a2021e008200950180009f0a000a8008b00840083008004000480295030e020b04a0018406070180061e04a202130a00800090020084008e018001a501a1010a0118070007801a0008d01000083009400a406000680086008d0085008004000480789010d0393010c049a06aa010007a6020b03080a0080010001800800100018008601970090010001a7011a01a3070007801a20100008f009600a600850117070007800820080020002800810080020002801880093008c018000a3019f060006800344000324003640004dc000540005b00013400074c000d4000904004a400165c00494001a14002d4001ddc0080008202000280080008102000280080009400860300038000940008e020002160182009200840600068000440008b018a0080019a010d01840196070600008a0089019106990203008e021503010900098000440020d008002230213019f008601960701a20081008c008b01800085010f07000780004400080010001800800100018008000810200028008b0104008000a100910192019d07009c008100980220008d02000087008a0800088000440008000850081008e009a009e00910700078000140001d000820080020002800810080020002800960084008000810400048004840020c008002220212019e00860195070085010e0081008a0180008b01a107000780004400080010001800800100018008100800200028020a018c0182019806a0018f00900095021c0081048000910c020b018d01830199030a06a1019000910096021d0101048000920d008a0101008000a000900095009c0188009109000980008400019c0007400180008501010190020d019900920087021d0900098000140003540082008002000280081008002000280081008900990183008e0180019507000780048400063400274000ae0004740008c018b008001050182019b010e01970800980080008a0182019c0501840080008b01930217069b01850090018204810a000a80005400012c0004400106008201800090019c00a006009c0080020002800064000990081008b0180019d0500058000440008b009b0181021700900200060006800054001990090018f008201090085010e059f010b011701040108019b02000e0185031e018f0103031c00930111020a0180031a010604a00c0109008f00820085009f019b018007000780005400016c000740008500940098021c00810100008a0700078000440009701220098008a0083022800920082009401800a00800082008b008f0408a80b920300062616a200a5089b0b8a008602820b030b000b80003400012c00074001800081009501a100a5010f0600068000540020c008d02910081009d0290029f08800085029b0aa30b000b80004400080010001800800100018008700800200028009200a000940180008400930090022408008b008d008c0080008205010e0084010801a2009600a6018007008000a20200028000640000cc000340001500007400081009d008f01a101800500058000440008d0107008100800086009b06000680005400031c00800099008b030003800800098008a030003800800097008903000380046400083800084000b8800454000d88002a40008000ae009e00a100aa0096060090032f010700830180011200ad0131008401b300860b00af00800200028000640008d012e01aa008301b001800123008101820900098000140008d01000082009e01aa00ae060006800054000264000340049904a710ab0608008101980a800423009c09000980004400080010001800800100018009300ab0080009b00a7009e06018206050628029f02030180062c01a40189020a021d032a0c008a0080019b0082011e010401a701ab08000880001400017c000340022800a00105009000a40081008601000800088000440002c4008000820200028008000810200028008000a00092030003800094001850222009700800104009000a6009600940900930081009d02250092020000a10085080008800044001840095008000a501a100820103008f080b8301810185009c08820200090c02240c20058f070e01040c000c80004400017c000140002f4000840018200960080018400a601a2060403009500860421030d00800092020100a5090009800044000a503000086009500940421021f0403080096008000920093008600a6060080009a009000ae04008f04b1031e00850481008000ad0403009f039d0a000a8000340008c008a0099009d008b00800600068000740008000b30095009f040916032400b803000281093209340302008303980a008000b703970324008600b10082032308000880004400015c0003400080010001800800100018008f00800200028008e009f00ad009b008f0080060006800ac0080009e030003800ab0080009d030003800aa0080009c0300038002f40003dc002d40008001000180080010001800860080020002800a400800096030003800a300800095030003800a2008000940300038002c4000748000840007dc00444000890002a4000a300980085008f0080050094008200800084040080008b009700850087050184018b010505000294011a06260903012a060103880b000b800084001000087009c01a800ac018206009a008700800300830082022a00ac00980200008900ae0800088008900800200028008e0080009a0088008a05018d018100820088010000970199012c0186009d018701890c000c80008400014c00434000288004240008000a6020002800064000370004140004d80007400054c00034000910081009c0224020000a000920700078000440008300900084008004010702270097008301800096008600850093090180008602280084009400870098009708009400930082008300800501240186019b0089008401a8010001a601050192030102020c000c80003400014c00074000200000840002c4001b40028a009803b8032b028c008003170082039609009f0080020002800124000800100018008001000180080009e02000280080009d0090009c0400048009000800200028008f00800200028008e00800200028004040008000ab0097009a008c0503810084011b0080010d018c020e0121019a012e0a000a80003400012c000c400099009a008000ae00bb0500a5009900a40098008005000580082008400b900800400048008500ba008000830400bb00800086008404008100ba00a50118008000a4008500b500aa009900820b000b80008400012c000740001a0003f40008400bc00800082040080009d009e00b200bf0500a9009c00a80080009d0500058008300bd008500800400048008600be0084008004008500a800a7008100b800820080009b0800088000740000fc003e4000248000840019a01bb018000b3008200aa0199012e0800be0080009d009c00b10500a800a70080009b009c0500058008200ac008000bc0400048008100a700a600a30082009800ab009b00800900098003e40001e400144000298001d4000a40080009600a100b5050096018100b000800097011800a4020208000880003400010c001e40006b800184000a1008000b2009e009305013501150114012800800193008200a1020109000980003400011c00104000800100018008001000180080009b0200028009a0099008d00800400048008d00800200028008c00800200028008b0080020002800334000cd4002d400080010001800800100018008000920200028008000850200028008000840200028008000830200028003d4001260000540015c400014001c6400324002678000d4000800100018008001000180089008002000280080009b008b03000380080009a008a03000380080009900890300038003c40011a0300009c0084010b018604ab010201a7019b01170b008000870200028000740009801a400810100008700a80600068000540008000a0022800950088009600a4020208008400800102011f0401008f02070223009c042701060b000b80001400016c00044000b101b5008601240133008300800082008f0900810080009000b0008e050005800054000a0008000820084040080009002000280007400009c0003400a8004ac0083019d10b000a106010428049e090009800044000aa008a00800098008d009c06000680008400080010001800800100018008600800200028008000820200028008000810200028008000a300950300038000940012d009b00800082009c012b008500a90801aa009e00800102008d00ae0600a901000102009b00a5022d0600068000440000fc00054004ae030001020108009e02aa012600a300830228011a00840c0080008a0200028000740012500a70081008000ab009b00a0008601020900098000140001e0009c012b008200a900840085012d008008008800a80083008b00960080060006800084000a600810080008604000480005400019000a800830082008400860180022c009801260900880080020002800074000a90081010001a50088009e008407000780005400019000970080009400a70093050005800aa009c010001ae0086008e008207008a00800200028000740009e00ab0082009d009f022f00870100009b090080008b0200028000740008b00a800800096009a008806000680008400018000124001a900810089009700a50180060006800044000990080008801a5010200a90600880104008100950092008000830082009609000980004400012c00054000464003b4000be8003a40010c0002a4000a60180010501aa0082008a009807012500800085009a0087011901290123009c0900098001240008500970083018001a3009200a7008108000880005400093008200840080040193019b01860184032601050100009d010203240228032a0c0113008a0085020001250084019200990383011a00a90b000b80008400081009700a70083009001230100070007800054000250000740002c4000340008000a1009702290096008900a502060808010280008909202428021012080924021d030324050b000b8000140061104ad10b1108e0080019e00a2049f0429090080010001800800100018008000880200028008000820200028008000810200028008000a70099030003800094000800099008b00a7018801ab060302018b00a2010a0207028403010580022a06260a000a80005400013c003940060e04aa10ae0080019b009f0426108b049c09008001000180080010001800850080020002800800082020002800800081020002800a400800096030003800094000208003840005a4002a4002030080009e02260093008600a2009408088301800186009d0581040f0202010500a1028e022502900c000c80001400017c003740008e400044000df000294000800092008603008000860200870080020002800870080020002800800090020080008702000280080008802000280080008802000280086008001230088013300a2008f0700078003640001800013400024c000840009e008000af008604000480087008002000280100009d00890085009e00ad01a907000780208021b029c08ac008406000106008101a4019802280b000b8030900a00182018500810200022d009900a503290104010d039e0d0100021c00860084022c0108019f0128008100830a000a8000140001ac0035400097008400800082040080008802000280007400009c0003400096008000a1022900a500970202070086008002040220009008280202009d022408010a000a80001400014c00044000850097022300a7009c0200020307008800950080009400830500990080009600a900890095060089009300a6013a019501290080011a08008001000180080010001800a2008002000280080008f00a000a10400048008f00800200028008e00800200028008d00800200028003440018a0081020c0131010b01110124009d00800900098000340008001000180080010001800980080020002800970096008500800400048008000850200028008000840200028008000830200028003340004c400084000558000140005dc0032400068000104001800227008200970095010700a3009300960900980094008300960180022800a4009708008500800200028000740000dc0008400093009600a60092008000860600800086009300a5009705008000aa00820097009605008700800200028000740000ac00800097009400a70093050005800880080008700a70400940087008000a60098050005800820098009700ab008005008000880200028000740000ac00a8009800950080009405000580080008902009400b3040700930388040b02b704a6022700800317041000a3020a0e0080010001800800100018009100800200028008300af00800300038008200ae00800300038008100ad0080030003800314000278008c008000ab008b04000480080009d00ae008404000480099009d009a00ad00800500058008300a8009b0087018801090100008208000880030400098008200840080040080008902000280007400009c00034000ad008d008e0082031e040004b10489009f09009600a8009703ba01a703920300008200b6090099008003a1008400bb00c1032e032d080080010001800800100018009b0080020002800ab011a008000b900a700990600068008b00800200028008a00800200028008900800200028002f4000264001840008001000180080010001800920080020002800b402300191009200a4018000a90210080008800800082020002800800081020002800ad0080009f0300038002e4000534002d40008001000180080010001800890080020002800a700800099030003800a600800098030003800a5008000970300038002c400078800044000d08002b4000f14002140010c40008400115800054001324002a400090009300a300800083008f060082008e00830080008f0500970186008000a7009100a300980095019001050a0081009e02260093020000a20094070007800044000800085018e00810303010d0202010f0800088000140002000003400028400084000318002940025f8000d400080010001800800100018008900800200028028a02000093029b008b0097008700890800088008200800200028008100800200028008800980080030003800284004a7000274007db800194008d78002640099ec0025400dc80000a40009101860112008701a4008000a007018501120302018e008604800081051f0223009b00900b000b8000540060502000823018e049d018204120296049f021b03010b008302220402018d009c01000191049e0204009a01810b000b80019400019c0001400083009f0111008601a3008001850090080181018d0222009c0191049e0280009a020401020a000a80005400082008f00850199018001030222009a009e00840a03820114008c02a1019b019d008500990101010301000b000b80001400018c000d4000314001b40008e008000a600af0400b00080008f03020901a200980188048a02b70080009404b300b502160b0080010001800800100018009b00800200028009a00800084008504000480080009c02000280080009b02000280080009a020002800244000274001940002d8000140008d00800200028001b400080010001800800100018008f0080020002800a1009701000092019801a300a707000780080009002000280080008f02000280080008e02000280023400095008d008501220112011c011e009300800900098000740008d008000b100a80400890080020002800a0008b009a00a900af010001ab008508000880080008a008c00ae0400048012900a700900098010300a000870080012d008b01890b000b800224000a50127008000960081008e0085009c00ab00870a000a800074000b20089008b00a5008000ac06008a00800200028008300ac0080030003800af0080008b008d040004800800083008100850086012e00ac0700078001740008000ae008a008c0400a70110009800800084011d012d010100a000a90a000a80008400011c00164000a4012600950084009d011a008d012a008100800a000a80007400040c000140008400960100009b01a700ab06009501a60083008000aa0104060006800850087008000a904000480080008f009301240098008b018100a80086090009800214000204000540008000830200028001b4001950092009801a1032701a3010003020800a000830280011101a60322009e0181080008800054001aa009900ae0084018005008000840200028008000840200028008e01280082009601810127010001a50085008401ab0b000b800204000a9022500a6009400a30082018000a70800088008000a800a500820400048008000ab00a8008504010d0111009500aa0080009a010300a6018101040a000a800084000a500800200028000640001700011400080008b02008000ae00b20084008a008700ac070007800a4009c0131010000ab008a008401ad080008801ac009b00b000a00089008000830700078008d00af00ac0089008005000580080009100990101008b009e012e0085012a00ac00890b000b8001f40008000a90200028000640009b0095009d011a0124012a0126008d0080090009800074000810100009300a8009801a4060006800054006a80508019906ae052c04aa02040c0b008004a607890b0080010001800800100018008100800200028020b012c00990209009e01ae00800102010801aa01280b008000aa0200028000640018000960112009b00ab01a701010700078000540001b0008000930200028008000920200028008000910200028001c40003dc000d40008e0001e4000d54000a4000ebc001d400084008a009800a70082008001ad008601a900ab008c0b008000a90200028000640009b00a4008000950126008d009a00aa008509000980007400089008a00a40080012a0082008300a800840900a3012500940081009c01190084008c012900800a000a80007400016c00014000a6008100910080009601a200830700078000540008000850200028001b40031101ae009d01900292008c0232022c0180018400820b00ab0282019c011004000181008f023104ad00a900830b000b800054001a9020d019a03af030f04ab020e0200008501a7020103030c000c800014002310180023701a2048b020601980082009504b300b50b00b0018000a000b601150085009400ae00b40900098001d40008001000180080010001800990080020002800910113011200b300b1012d008d0080008109009d01ae00a2011900b20180010107000780005400013c009a00800200028009900800200028009800800200028001c400042c0014400080008c0200028001b400080010001800800100018008e0080020002801a60095009a00aa01110180010407008000a602000280006400180009200a70097010e01a30101070007800054000170008f00800200028008e00800200028008d00800200028001a4000a20000d4000eac001040027b00018400120008000910088009701a201a60082008400a400860b0223032101800190010701880098019603250101031f01050c000c80007400084008e019f0100008100a300930700078000540019b0100008c019d029803010203042101190092011f0b000b8000d400104011001060323021f0101018704a503210182018000980c01a6008700a000860100008300a4008408011f01210090008601180195008801a5008009000980007400014c001940019e0100008d00a200920081060006800054008060585049e031705a401080180028402a204810a018e0285048000a10181008702230083049f09000980005400180008b00a10082010300990081009f080008800184000220000d400052000014000880000c40036d80012400080010001800800100018020e061904820208061d018002900195060409020100800087021c010f0198009401830800088000140048206250214062901800304021a01a1029c06100a018301a400930228011b0080020100a00085018f0a000a80001400086009b012301a001b001ac019700800809851416039a0aab08a2142f082d060102270800020c0b000b8000d400080010001800800100018008d0080020002800a800b5009c0080008205008900800200028008500af00800300038011900b00232008100ae0180008600870800088012f012d013101180183008c0080008500a400a20a000a8001740008400af009f00a200960080060006800014000800089009e030180031704b0011b032e00a30121032c0184018b01010b0102009600af009a0080009f00a000ab010109000980008400017c001240001e0001640009601a7009b00ab010d018001010700078000540005940080008e02000280080008d02000280080008c0200028001540008740014400102020004ac00970083019c019301a80104009d01080b01ab00960098019b011201a7009c011e00800900098000740010300a9009400800099009001a5009a08000880008400081009200a70097010001a30600068000540008000b3008100a6009a050180009d00af008200b0022e00b20099080008800a100ad00960081020002b100a9008d009809000980300009f01b001a404b400a501020110019b0900a40080009e012601a301b300a001af011a09000980007400099008000a20301b6011d00a10180012901b200850701b100a0010000b5008400a50600068009b02000234008100ac009000b007000780084009e0123008000810133012f0102080008800134000234001240002980005400042000114000820096008b008c00800501960280009a01ab01a20401040a0202042f020b0a000a80001400012c0010400080010001800800100018008c0080020002800900094010001a5009900a9019a07000780080008d02000280080008c02000280080008b0200028000f4000930000d4000c20000e4000970084009102260099010201a200a4009e0080018d0b0323018302120210021606250301040c0621019d029802000c000c800074000800082009001a50118019501a1010c0808220aa0038f1424089709810603021c080028020a8b0b000b8000d400016c00014000344000c400080010001800800100018008f0089019e018e019a0111018007000780082008002000280081008002000280086009b008b0197018001820600068000b4001bc8000a4001d400080008202000280080008102000280190018000810096008601920600068000940060000850081018c04020083018e0614008902100a000a8000440008900800081030003800034005d58000240009801970084010c008a02020180010601090119039b0b009700800200028000640018a0084031c0085019800800081011601070102021a0b011b01990086010e01800082009000880083019d00840b0080009902000280006400010c00034001000103019b008401980082010e018a019700950a049a06180205040d0182028f0187049c060009009800800200028000640000ec000340001c0000840003dc000740019600810092018000830500058000440020002110203018502100089018702140800088000540010d019a00840196018901970180010b08008000960200028000640010a01940186008101970108019301800800088000540008e01800084021501020500058000440008a00800081030003800034000278000240008000810084030003800014000954000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star38_ok : star38.done star38Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star38_done {G : Board} {F : Frame G} (H : Star F 3 8 9) : False := by
  refine F.finish star38 star38Proof ?_ H.basis ?_ star38_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 3 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 3 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star38.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star38,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨true,0,1,0⟩,
      H.degree ⟨true,1,1,0⟩,
      H.degree ⟨false,0,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.shiftedRule true false,
      H.shiftedRule false false,
      H.degree ⟨false,4,0,0⟩,
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨true,2,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,1,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      H.degree ⟨true,4,0,0⟩,
      H.capJ [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 4,
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩],
      F.split_accepted ⟨false,4,0,0⟩ 2,
      H.degree ⟨true,1,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.degree ⟨false,3,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 1,
      F.split_accepted ⟨false,3,0,0⟩ 2,
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨false,4,0,0⟩],
      H.capJ [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨true,1,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 7),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,1,1,0⟩,⟨true,4,0,0⟩],
      H.price false [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,0,1,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,4,0,0⟩,⟨true,0,1,0⟩,⟨false,1,1,0⟩],
      H.capJ [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩,⟨true,4,0,0⟩],
      F.split_accepted ⟨true,2,0,0⟩ 0,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      F.split_accepted ⟨true,3,0,0⟩ 0,
      F.split_accepted ⟨true,4,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.price true [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      H.capJ [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,0,1,0⟩ 1,
      F.split_accepted ⟨true,1,1,0⟩ 1,
      H.low [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
      F.split_accepted ⟨true,4,0,0⟩ 4,
      F.split_accepted ⟨true,1,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,2,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,1,0,0⟩ 1,
      F.split_accepted ⟨false,1,1,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩,⟨false,0,1,0⟩],
      F.split_accepted ⟨false,0,1,0⟩ 1,
      F.split_accepted ⟨false,0,0,0⟩ 3,
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      F.split_accepted ⟨true,1,0,0⟩ 0,
      H.price true [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 4),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 3),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)]⟩
end Exterior

namespace Exterior
def star39 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,1,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,1,1,0⟩], basisStar 3 9 8,
  [localDegree 4 1 0 ⟨false,0,1,0⟩,
  localDegree 4 1 0 ⟨false,1,1,0⟩,
  localDegree 4 1 0 ⟨true,0,1,0⟩,
  localDegree 4 1 0 ⟨true,1,1,0⟩,
  shiftOr false false 3,
  shiftOr true false 3,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  localDegree 4 1 0 ⟨true,4,0,0⟩,
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  splitCell ⟨false,4,0,0⟩ 4,
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,3,0,0⟩],
  splitCell ⟨false,0,0,0⟩ 2,
  splitCell ⟨false,1,1,0⟩ 2,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,1,0,0⟩ 1,
  splitCell ⟨false,4,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 1,
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 1),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  splitCell ⟨true,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  splitCell ⟨false,2,0,0⟩ 0,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 0,
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨false,0,1,0⟩ 2,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 2,
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 2,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 4),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩,⟨true,1,1,0⟩],
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 0,
  capOne 4 1 0 3 Cell.j [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨false,4,0,0⟩],
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 5),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,4,0,0⟩],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,4,0,0⟩],
  splitCell ⟨false,4,0,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,0,0,0⟩ 1,
  splitCell ⟨true,4,0,0⟩ 3,
  splitCell ⟨true,2,0,0⟩ 0,
  splitCell ⟨false,0,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,1,0,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨false,2,0,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
  splitCell ⟨true,4,0,0⟩ 2,
  splitCell ⟨false,1,1,0⟩ 0,
  splitCell ⟨false,1,0,0⟩ 0,
  splitCell ⟨false,1,1,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)]]⟩
def star39Proof : ℕ := 0xab0099008001a70197009a011f07009400a60116009d008501aa00810100080008800054000800100018008001000180080008c0200028008f008000a100940400048008200800200028008100800200028009e0080008c008e04000480040400098008000aa00a20400850219019701a901a00080012b008101ad090009800014000800100018008001000180080008f02000280092008000a4009704000480080008202000280080008102000280080008f009100a1040004800404000800091009b00a30401810083022202120080021001a6009e019909000980001400080009000a203008000a3009103019f008000b001ac019c009e0600850180009b008b008101af060006800054000800100018008001000180080009102000280094008000a60099040004800800082020002800800081020002800800091009300a30400048004040002d8000d400033c001a40003a0001640004d80024400080008d009f030080009800a0008e04008000a1008f0300a000900081008e0183009c0102008002040900098001a40000fc00014000170000d40001d4002240009ec0014400080008a009c030080009d008b030080009e0096008c0402240097021401a8019b00870212028a012600800a00800100018008001000180080008b02000280082008002000280081008002000280080009e008c008e0400048003e40002280001400029c001a4000300000d4000364001d4000800100018008001000180096008e008400800400048008500800083009504000480084008000820094040004800830080008100930400048003d400080008d009a00a20402a1028e021800830291008002250201009d028c0a000a8000140008c008000a103008f008d00a200800401ab0080019e00af019b009d0601800085009a0081008b01ae060006800054000800100018008001000180080008d02000280080009200a5009800900500058008200800200028008100800200028008f008000a2008d00920500058004040002f8000d400036c001a40003d0001640008c008a009f008004008b008000a0030080008c009900a104009a01ab02140227028a02170087019e0129021200800b00800100018008001000180080008b0200028008000820200028008000810200028008e008000a1008c00910500058003e4000248000140002bc001a4000320000d4000394001d4000800100018008001000180099008000840091008605000580080008202000280080008102000280206020002160088009a008f00830700078003d40008001a9009b019c00ad019906051b0aa801a403940a980300060903a10181041f0aac0b000b800054000800100018008001000180080008c020002802230095018002160093009000a7009c080008800800082020002800800081020002801a001800190008c009200a4009907000780045400118009b0094009a01a800ac00a100a0008009019d009f008001a001ad00b106019f008e0098019c0201010300a5010601ac038004300b000b8000540008001a400a600b801b401a7060085018000a30095008101b70600068000540008001000180080010001800970080020002801a1010000a0009a00a701ae009e00b20800088008e00800200028008d00800200028008c00800200028004040002f8004340019c0080019f009e00b001ac06019b032f009701270201028000a400ad010301ab009e0b000b8000540008001a600a501a300b701b30600850180009400a2008101b60600068000540008001000180080010001800800096020002800990100009d01ad009f00a601a000b108000880080008d02000280080008c02000280080008b0200028004040002f8004340004700024400090c000d4000800100018008001000180080008b02000280094018002150092008f00a6009b02220800088008200800200028008100800200028019f0180008b009100a30098018f070007800454000c1c001640010e009100800096009000a20097008a019e090191008000940093011901a100a50701a0009300a20190008c03010099011c042403800a000a8000540019400800096011c01a4009700a80701a300960193040003030095030104a7009c011f008f0b000b8000540019500800098009701a5011d00a90701a40097019404000090009604a80301009d01200a000a8000540019b019e0080009d01ab00af06029d04ae078e032a018a031a011600a10123030001810b000b800054000800100018008001000180080008e020002800800082020002800800081020002801a301800095008f00a7009c01930700078003e40002fc00444000474004340039904aa078a0626021206160187029d021f032801800b00800100018008001000180080008b02000280080008202000280080008102000280180008c01a000a40099009201900700078003e40002680042400089000134000a08000d4000acc001d400080010001800800100018008b019801800084008a009c00910110080008800820080020002800810080020002801850081019500870099008e01800700078003d4001ce80041400111009401000199008f0093009a022100a5090a200493050602070401059702001024029908050a100a030c000c800014000930100008e0098009200990220011000a4090096009b00800097009a012800ac011800a0090400078c010d022701090217021a00a00c2b078a01810b000b800054000800100018008001000180080008d020002800800082020002800800081020002801060200009200a40099021002200700078003e400032c001a40003f000164001170127009f0080009a0096009900ab00950904160baa00a8020c04260a800501011f02a2019900830b000b8000540009900aa01000116022600940098009f019e09009a00ab010000950117022700a0009f0099090628062c030e020d020c06180203019b01a102240400029f0c0226030405140289050b028a07b300a80280022f051f01150c00800100018008001000180080008102000280111009d0180009b00af00a4022b021e0800088008d00800200028008c00800200028008b00800200028004040002c4001640003b8001a400047c00014000540003f4000800100018008001000180080008a0200028008200800200028008100800200028021d01030200020d008f00a100960700078003e4000898001440009a008d008a01080080008c009e009301890900098000b4000800100018008001000180089011601000084008e0088009a008f010509000980080008202000280080008102000280203020000850097008c02130600068003d4001140002d4003938003740008000840102019b008d009f060080009b0200028000640008f01180083011c00890080008d008a00870082019a019e0c008e008d009b01080086010100800099019d0900098000d400018c000840008a0083019a0096018001020600068000540010e0091018a0080019c018101a00115019e090a2f0a230080019f0d1201ad010812330526051c018c0b0080010001800800100018009300800200028008800800200028008200800200028008100800200028009c00a80080030003800284000800100018008001000180080008b02000280086008c00a50080008205008000a50200028000640000ac0080009002000280080008f02000280080008e0200028003c40020a120513a60086068001820820019b0123060f06220b0108008000a501a900990092060080009f02010000a400b001b40093009d0600068008000af0096008c04000480111020100af028608ae03320a800227008200a2020d0b000b8019215a9018d010001a50a2c1a18020915b50a2224390b008001000180080010001800990080020002800890080020002800800082020002800800081020002800ae00a20080030003800284000264002e40008001000180080010001800800090020002800a800870085010f009c00800600068008000950200028008000940200028008000930200028003c4000638000b40008000a3020002800064000720003b40010401a500950080008e00a1060208030304a40084050103800121019e019401990682010d01200d000d8000b400016c002d400099c00374000e4c0005400080010001800800100018008500860209019d01900400019b02010207090009842212a14078d0202058e10a500982a09101a10a312000b00a100800200028000640008001000180080010001801820200008a008b01a2061e03910197008e04060a0080009e0200028000640000fc0080008202000280080008102000280080009d008b03000380017400035000800097008b030003800800096008a03000380080009500890300038003a4001474000140021200840096008b020001820600068000440020000920216008b021a018d020a0701850080018b0197010e019b008c070098008c00940200021c02060600800085009903008000860084009a008b0500870080009b03019206ab061f041900970522008001270095052f0a008001000180080010001800990080020002800980080009300a700910500058008b00800200028008a00800200028008900800200028002340008e01160081008c00890119030001a201080126008a0b000b8001d4000800100018008001000180080008f0200028008000820200028008000810200028008f0080009b0300038000e40004c8000d400052c000140005b0001a4000614001f40006a80004400074c0039400185019b0080018b0197010e008c070183008a0092048005160181008b021a018f02040a000a80004400186019c010f0080018c0198008d070600008b0093021b0697008c018101900205090009800044002000093018e0217008c021b020b07008c009402000098021c0206060181021d06000095048403050189018c008e020d0192081902070d00800086008a0085008b05008c008f00800087008b009b0604a30497008204270311008a03000096041a09008002a002ac02230093019a00a8023008062b061f05220419052f019200810127008009000980003400080010001800800100018008000980200028009a008000a600960099009706000680080008a02000280080008902000280080008802000280023400032800144000800100018008001000180080008f0200028008000820200028008000810200028008f0080009b0300038000e400055c000d40005f000014000674001a4000778001f400080c003940008b0001e4000a1800384000b90003740019b0080018b01820105010e0197008c08009c0080008a0198018205018501840093018204810080008b01900697021b0a000a80005400012c00044001a001060108010e049e0111030000820093019201a20b0089009a009000a6012801aa008a010d019b00800a069a0219028f0388008006a9008102090225040c05270b000b80003400080010001800800100018009601a10089010b009800940180008501a301a50a000a8008000a0009403000380080009f009303000380080009e009203000380012400039c00084000830180019b008d009f050005800044001050082019f021b01920080019d020f08009c008200810180019a008306000680004400011c000140009700930200008b021b01810600068000540018e031d018001050092031901840102049b02090110031f0c0108019e00810084008e009a01800700078000540008500810100008a00910218009c0700078000440008000a9009c009900a5008606009600800084008204018001a9011e018501ab01150183009c00840900a9022d00ab0082009e008600a7018008008600800200028019c008c038b00b4029a008000a5021b080080010001800800100018008000870200028008a00800200028008900800200028008800800200028000a40019b008b00a4021a00b302990080038a080080010001800800100018008000860200028008900800200028008800800200028008700800200028000a40001e8000b40003fc000f40004ec003640005b000084000624000340008100a6009401a201800500058000440018c00940093008300a00424020e0400030109000980005400180008400b2009e00a000a1022e00a208009f0098008f00800099009706000680008400180008300a0009d008200a1022d00af008409008000970096008100af008e008307000780008400013c000140009700820080008300af05011801160281008402ae008001820700078000340000fc0005400233008000a300a500b700a702020088080081008700b20100011d019c00a6019e008301360a000a80005400080009c0089009a00a2009b0600068000840008001000180080010001800810080020002800a10080022f009f022200a300b3018408011c00a2008100ae018001b2060006800054000ac008100a00080009c011d0600068000440001b00080008b02000280080008a0200028008000890200028002a4000514002440008001000180080010001800940080020002800930095009200a200800096060006800800082020002800800081020002800800093009f030003800354000ad800144000800100018008001000180080008b02000280080008d009903000380080008c009803000380080008b0097030003800204001494000d40016d000134001ddc0016400100008200a901a500860097060080008e0200028000640008e01a600a20096008101800600068000540008000940182008300a6009b022200930802a3018d0084080104250080030b041a102108020a000a80001400015c000440008a00800200028000d400080010001800800100018008b008002000280080008d009903000380080008c009803000380080008b009703000380020400204049f0082010601a3010f01120094008b01180093010001880d0187021e0080008101a201950212008a0800088000140008000a2010200830085021e00970090008f0904010091009904040206008002210216089d008301090b000b80001400017c000440009101200087008001050110011c0093008209008000a1021d008f008401820096008e08020100900098010700820080012001150105049c02030b000b80001400016c00044000230000840008000840200028000d40022000a4008400900092009300940082010009010000a50085009301a1008306008800800200028000640000bc000840008900800200028000d40019f00810087008f009b0180060006800054001ac0080009e00b001930501150092009f009c02000113022f008100ab0900098000540008001000180080010001800800098020002800960080009a00a6008d011706000680080008b02000280080008a02000280080008902000280023400080009501a3018a00a705010c00a2009600820200010a02260089020100930a000a80005400012c001d400080010001800800100018008e00800200028008200800200028008100800200028008e0080009a0300038000e40005c0000440020e0080009b008a00ab009900970227080183009a00850190008900a60181008d028002aa0a000a80005400215022e008000b2009e009100a000a208011700a10200010a009000ad02310094008101150a000a800054000800100018008001000180080008c02000280080008b02000280080008202000280080008102000280099008000a50300038003440003080022400094020b00800087009600a80098022408008a02170082018d00860223058005a7019f01810a000a80005400015c0033400080010001800800100018008f00800200028022300800096009300970095018a00a70801800081008e009600a201a6060006800054000a0008000820091009405000580004400080008e008f008104000480003400021400800090009c03000380080008f009b03000380080008e009a0300038002a400093019e012200840120011c008000820091008700860b008100830100008f019d00a10600068000440008000870200028000d400099009501000102011d0081008d07000780005400024400084000c40002440014c000164001ad0001440021b0080008f008b008d008e0182009f080104009a0085008e019e018006000680005400080008a0084008b008905009200910180009d008f0088010a008b022109008d0080020084008002000280080009002000280081009400870080009300850600068003240008300a500800300038008c00800200028008000a5008a009100850098008d0082008601030a00a40085018100860195010400900092018001820a000a80007400017c003140009201800091008f009d00880185010a008b00a10a000a8000c4000438000b40004fc00034000990084008d019d010301800600068000540006140008400180009800820083019c008c010500860800810080009e03008a00830080008e0400a500830094009100950180022100850800800086020080008e02000280089010f010e0083018200940091010a01150104018001810105008b01210f000f8003040001880008400023c0018400121009d0080008100850091060006800054000344008000870200028009c009e0080009a00820500058008a009900800089008d0500058009200800201a900a5008f01800090009900930700078019b0100008f010c018e012400a6009100a809000980096009400810113008b02800223009c0800088009a011700950080029402aa009801880113009d019e0b008001000180080010001800960080020002800950090009400800400048008000820200028008000810200028010b008e010d010000820110008100910800088002f40002d4002e4003090700028a0101008b00a401970111008d022000a20108021001130e000e8002d400080010001800800100018008b00800200028008200800200028008100800200028011b008400810180011d0500058002c40007a0002b4000c70000b4000d240001400083008000ad02150229009b00a2009a081a810102061c06240828029707801b2c00a1018311950a1602140d000d8000140010a0200063e00b3019602c201940082062a0900a90200022b032c008f00bd00b1032a024101010a000a8000540008001000180080010001800aa008002000280080008a0200028008000990200028008000980200028008000970200028002a4001a100a7008000b901b50500a80102008600a006010621020000b4052202380a000a80005400012c001640008001000180080010001800810080020002800ae00a2011f009a0080009e06000680080008f02000280080008e02000280080008d020002800264000af00a300ab02040082023302000700a2008000b4021c023000a900a107043d010200a504300086020004ad020e04b9010a0a022e008d02b40100012f01110237032d02c000ac02440b008001000180080010001800ae008002000280089008002000280080009d02000280080009c02000280080009b0200028002a4000254002940008001000180080010001800a50080020002800b300a700a30080009f0124060006800800094020002800800093020002800800092020002800284000504000140005a8001f4000a0008000b2021a022e00a7009f0700ad00a100a9018102040080011a009b08000880001400012c002740019d0082008000b501b105008100b4008000860400048000540008000a000b2009c008405000580080009e00ad0099040004800a0008000ac009d009c050005801a100a7008000b901b505062100a80522008500b40200060a010100a002380a000a80005400080010001800800100018008100800200028009f009b00a3008000af012006000680080009002000280080008f02000280080008e0200028002640003080025400053400164000d0400244000ab0097009c01000204009f012f0086011800990a04a0018004b4010b00820136023800a90800a4010c00a7008101200100009f013700a1012200b30b000b80005400080010001800800100018008000a00200028009e0080009a00a200ae011f06000680080008f02000280080008e02000280080008d020002800234000348001f40008000ae0216009c00a3022a009b07009a00a9009d010103020118008000840216019700950b000b80001400015c001440005a40022400193c000b400080010001800800100018009300800200028019200a50093020d02210180009a07000780080008202000280080008102000280080009e009203000380021400083008000a4022000920099020c0091080281021f01020184058e0180032300980903020b070d088c0c000c80001400092008000a502210093009a020d07010f00850124040c0080010101190304020d018e04200b000b800014000a0008c00910085020d010f012401000304018e00940b008300800091008400920500930098011e030b009601a70087012b019b0194011500800c0080010001800800100018008000950200028008000a300970300038008000a2009603000380080009500a1030003800204000258000140002dc001f40003c0001e4000548000b40006f0001d400080010001800800100018008000890200028008b009700800300038008a0096008003000380089009500800300038001c400259c00044003a74001b4005a58001a4007a6c00104008e440009400a6ac00194001800109008800820098009b019707008000970200028000640019801020083018000940088060006800054001a1018d011600800112019f0184018108008204a20203018d0191021e00a00097028101800a000a80005400200062203010295020d0491061e042001970603020c0b038101a10084008c01000102029d019f00960114010b0b000b8000b400019c0018400080009b020002800064000800100018008001000180182019c0087018b0200010f00910218008609008000980200028000640000ec00800082020002800800081020002800800097008400940400048001740005bc00014002000210008100940091008901820700078000440008000810086030003800034000850000240018001810188010c010a0082019501990801980087010200890080009c06009800800200028000640031901000108018b0217008400820086011b0083019d0b0103009a008701980101008f0085008a00800196019c0b000b8000d400085019c008b0082008d010000a0070080009c020002800064001020083030100880197008a0180018603040199019b051d0c000c8000d400600018a04a0018f049e06240297020d08008201a30092009400a701000600a3008002000280006400122018e008603a801800184011201110202038f0a00a3010301a70100008f01a9009300920800860200008e00a80284038f018107000780013400012c0016400083010d00a50092019a01a10085018e02a701a302000b01b4019e00a3020701ab033801360100051f011401b20b0080010001800800100018009600800200028008200800200028008100800200028008000ac009c030003800154000aa010000b0009600ae00990117009a008c0900098001440020a039500940180010b00ae0081070007800134000800100018008001000180080008b0200028008000a300930300038008000a200920300038008000a10091030003800124000520000c400060400114000830000d40009180010400080010001800800100018019f008e010400900111008000a307059c18100294068f040007a502890e29021206070627078a0c00800100018008001000180080009400900300038008f008600800300038008e00850080030003800840080008d0300038000e4000268000d40008300a5008003008e00800200028018b008e0089010300a300900088018001810900098000f40008900830088008d0080050293061001a7038f0187010003a90092021c028a0a00800100018008001000180094008000900300038008f008600800300038008e00850080030003800800084008d0300038000e4000248000d40002cc000c4000430000b4000768008800800200028008700800200028008600800200028000a400126c0009400145800034001620000840017080007400081018000830192009605000580004400185020004900616028906120407018b060201840a02010104008d0088041103000186010a021509000980004400016c000540010701800082009700860196009a07008000960200028000640019104970086018102130088008c02870480090009800054001820095008400920081008a0211018008000880004400087008100800300038000340002a8000240008100870080030003800014001d10000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star39_ok : star39.done star39Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star39_done {G : Board} {F : Frame G} (H : Star F 3 9 8) : False := by
  refine F.finish star39 star39Proof ?_ H.basis ?_ star39_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 3 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 3 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star39.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star39,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨false,0,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      H.degree ⟨true,1,1,0⟩,
      H.shiftedRule false false,
      H.shiftedRule true false,
      H.degree ⟨false,4,0,0⟩,
      H.degree ⟨true,4,0,0⟩,
      H.degree ⟨false,3,0,0⟩,
      H.degree ⟨true,1,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.degree ⟨true,2,0,0⟩,
      F.split_accepted ⟨false,4,0,0⟩ 4,
      H.degree ⟨false,2,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨false,4,0,0⟩,⟨true,3,0,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 2,
      F.split_accepted ⟨false,1,1,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,1,0,0⟩ 1,
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.price true [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 1),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.degree ⟨true,3,0,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨false,2,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨false,0,1,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 2,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 4),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,4,0,0⟩,⟨true,0,1,0⟩,⟨true,1,1,0⟩],
      H.price true [(⟨true,0,0,0⟩, 3),(⟨true,1,0,0⟩, 3),(⟨true,2,0,0⟩, 3),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.capJ [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨false,4,0,0⟩],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 5),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0),(⟨true,1,1,0⟩, 0)],
      H.low [⟨false,4,0,0⟩,⟨true,4,0,0⟩],
      H.low [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
      H.low [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,4,0,0⟩],
      F.split_accepted ⟨false,4,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,0,0,0⟩ 1,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      F.split_accepted ⟨true,2,0,0⟩ 0,
      F.split_accepted ⟨false,0,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,1,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨false,2,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)],
      F.split_accepted ⟨true,4,0,0⟩ 2,
      F.split_accepted ⟨false,1,1,0⟩ 0,
      F.split_accepted ⟨false,1,0,0⟩ 0,
      F.split_accepted ⟨false,1,1,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0),(⟨false,1,1,0⟩, 0)]⟩
end Exterior

namespace Exterior
def star48 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩], basisStar 4 8 9,
  [localDegree 4 1 0 ⟨true,0,1,0⟩,
  localDegree 4 1 0 ⟨false,0,1,0⟩,
  splitCell ⟨false,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  splitCell ⟨true,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  splitCell ⟨true,2,0,0⟩ 0,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
  shiftOr true false 4,
  splitCell ⟨true,3,0,0⟩ 0,
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  splitCell ⟨true,0,1,0⟩ 2,
  shiftOr false false 4,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨false,4,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 2,
  splitCell ⟨true,3,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 1,
  splitCell ⟨true,3,0,0⟩ 3,
  splitCell ⟨true,0,0,0⟩ 1,
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 7),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  localDegree 4 1 0 ⟨true,4,0,0⟩,
  splitCell ⟨true,1,0,0⟩ 1,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 1,
  capRows 4 1 0 [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
  splitCell ⟨false,4,0,0⟩ 3,
  splitCell ⟨false,2,0,0⟩ 0,
  splitCell ⟨false,3,0,0⟩ 1,
  splitCell ⟨true,4,0,0⟩ 3,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  capOne 4 1 0 4 Cell.j [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,1,0,0⟩ 1,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,0⟩],
  capRows 4 1 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
  splitCell ⟨true,2,0,0⟩ 1,
  priceCheck 4 1 0 false true 8 [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 3),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨true,1,0,0⟩ 0,
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 9 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)]]⟩
def star48Proof : ℕ := 0x29204a600800410049d0500800100018039604aa0080039404a105008001000180080008800a800a40092009b008a0094080008800800082020002800800081020002800a1008700810085008005000580041400021c0080009f009103000380080009e009003000380080009d008f030003800424004a900800413029504a00500800100018039904ad0080039704a405008001000180080008a008800a70095009e00ab00970800088008000820200028008000810200028008700a400850081008005000580041400021c008000a200940300038008000a100930300038008000a000920300038004240018201a2009200a600840090009b018008018001a3022700850211019a009c02130800a80092008003039904ad0080039704a405008001000180080008502000280080008502000280080008402000280080008302000280041400018c000540001f0000440002a4000b40008000a5008f0304aa00800296041404a10500800100018008500800200028008000a300950300038008000a200940300038008000a100930300038004240001bc00054000220001740005a400134000a20080008c03008000a3008d03008e00a20182010100800203008c00970800088000540000ec0022400015000114000afc002b4000a10080008b03008000a2008c0304a7008002930411049e050080010001801a1008900850288008001860600068008000a0009203000380080009f009103000380080009e00900300038004240001fc00054000260002240009000a60080030397008004ab039504a20500800100018018a028c01a500850100019c06000680080008a0200028008000890200028008000880200028004140001cc00224000800100018008000880200028008000820200028008000810200028008b00800089009f0400048003a4000384000b400067400094000800100018009a008000910084040004800850099008300800400048008400980082008004000480083008000970081040004800394002a1008002aa0211011600930600800100018022f0080011b0116022605008001000180200020a01ad00a50229009801a0020c019909000980080008502000280080008202000280080008102000280086008100a5008000880500058003f4000268020402000193009f0092019a01a7020602230900098008000820200028008000810200028008000a0009203000380040400114008001190224022d050080010001802000207019e00a30227009601ab02050197090009802060200019600a20095022601aa019d020409000980080008202000280080008102000280097008002a5021502ae011a0600800100018008800a80085008000860500058008000a7008500840087050005800820080020002800810080020002800a400800096030003800404000248003f40011c01a901a500a100840180009e0195009409011a02330080022a011f0500800100018008000890200028019c020001a300a8022c009b01b0020402060900098008200800200028008100800200028008600a90081008300800500058003f40011902320080011e02290500800100018008000880200028079b060005a202a7082b029a0208022407af02050a000a800820080020002800810080020002800950605062800a40580022c0221021802010900098003f40002b800154000940080009200ab04009d01aa012600a20100010303050201011f019600950b000b80022400012c001440006a4000440008f00a8008003019500a3008001a901a0008106009300aa008000910400990080021702a702b0011c0600800100018008000880200028008600800087030003800800082020002800800081020002800a6008000980300038004040001f80022400026c000c40003000005400036400174000af8001340008e00a50080008c04008d00a6008003008e018200a5020301010080008c009a00910900098000540000fc0022400017000114001188002b400185019b00800106028801a40600800100018008000890200028008200800200028008100800200028020c08230780021b02010098080f021f0800088003a40008c00a30080008a04008b00a400800300950080011802a3021302ac06008001000180185008b028a0088008001a606000680080008800860300038008200800200028008100800200028008000a200940300038004040022b011200800117022205008001000180080008802000280080008700850300038008000830200028008000820200028008000810200028003f40001d8000b400043c000540004a0002240005140004400073c00094000800100018009d00800086008400940500058008000820200028008000810200028008300880092021a020002060096070007800394005a9008004150186011101a105a007008001000180085008701a7009f0080019e0193008f00a30900098020402060222009e019902000192008e01a609000980080008202000280080008102000280080009f00910300038003d4005a3008004180186011405ac01a4070080010001800870085019600a2008001a101aa009200a6090009802060225019500a1019c020001a900910204090009800800082020002800800081020002800a2008000940300038003d4004a6018e01a2019e00820180009b0492041d0904a7018f01a3019f0493008301a1009c0100041e0a01a8009000a400a001140080011f0096080116008005a5041a018605ae01a60700800100018008700800200028008600850080030003800800082020002800800081020002800a4008000960300038003d4000208002240002bc003e400039000174000454001340008c01a4009c0110008000a0011b0092080112008005a10416018605aa01a207008001000180194018001a800a00285010105870406019d009000a40b000b8061300870223021f00a1059e0180009c020f06270a000a8008000820200028008000810200028008000a000920300038003d4000308002240003bc00114000b40002b4001a1008901180099010d0080009d008f080622020a0599021a021e021c01800097060e09008001100414018605a8059f01a00700800100018049204a60088019e008602870080049d018e01a20a000a806110221059c021d00840200009a020d062509000980080008202000280080008102000280080009e00900300038003d40002e8002440003ac0022400046000094000800100018019c01800094008400980193008a070007800800082020002800800081020002801800087009101990081018500950700078003940014a40012400288031f019201a0012200800424028a0328031303140b008001000180080008c0200028008000820200028008000810200028010602230200009b020f009f00910700078003a40011a0223009b010f0100009f008d009108021902220086011a0101008003040282041e010c020e020d0c000c80005400017c0006401712149e0b910b9f0ba300820500029c17270b2117130b010000a001140092009600a40228011f08008b01a0011301210100021401a5009e0229008a02150b0108008001890191008701ab0600800100018008000930200028010f018000a4009800a80223022c009a0800088008b00800200028008a00800200028008900800200028003c40002380017400031c000540003d0003b40008001000180080008902000280080008202000280080008102000280103022002000098009c020c008e0700078003a4000638002b400089009d009501880099010700800094008b0900098000a4000800100018011a0100009201050096008401110088080008800800082020002800800081020002802030085008f021702000093060006800394000ce0000e4004144002840011101a30183008000a100820600a00080008900810400048000c400080009e00a2009c0082050005800820081009d009b009f008902210099018009000980100008e0095009f00a50081012107011201a40183008000a20082060081008000a1008a0400048000c40000dc010400a300a00081008000a701a90700850091018001a400a80500058000c40008700800200028001d4001030081008d0180011e01220121008f01a401a001100b000b8001c40002340183019e008b019c01a00622019a011904800900098008000900201a500a30113018300800082060080008b008100a20400048000c40000dc008000a000a4009e0082050005800840081009f009d00a1008b0223009b0180090009800a20083011401a80082018006008300840090012101a7011a0093008001230081012500860c000c80023400082008e01800121008a00830600068000c400082009200990086010001a500a907008900800200028001d4000820481008f01a0018701a401a20626019e0180011d0b000b8000a40008100a601a8009f00a20080010207008c00900123018000850500058000c400180008a008e012101020083018101900800088001c40001b00022400038c000540005a80038400080400374000c8c00364006a2069902010520008502000404021c028e090081008a0100008b019d009f0600068000c4005a1028201810803010401800598019b029f09009a0700028902a0011e079c00830098010103820a000a8000c400016c000a40002c4000e4000800100018019f0204019d0192008001020201070181021e02070580061a00960083021c0800088000c40020501930083019e0080010c01a002010800810088009f008f019b01000600068000c40010a0480018f01260185009004a200820189018b0a030c01250301010a029a008302a7008008010a04a2018f018900900126008204800800088000c400013c001d40008001000180080008102000280406039b02140326008000a003a807008001000180180008f009601a200a6019a060006801a10100008e008a009500a501990700078008200800200028008100800200028019e008b01010087009200a201800700078003540002c80185018000890090019c00a00600068018401800088008f019b009f0600068018301800087008e019a009e0600068003440006e0000a40008280033400098000820080020002800810080020002800940086008003000380021400084008e02000182009202160600068000840009a008000880114011e01a600aa0701b2018f0130008001a50500800100018008000920200028009f0100008d01a301ab00af009907000780080008b02000280080008a0200028008000890200028002e40019d01aa01280187030000820600068000e40002ac000a400080010001800800088020002800800082020002800800081020002800930180008100a3019f018d060006800324003090081010e048004a1050005800084000800100018030a030600800420041805008001000180080008f0200028008200800200028008100800200028008f009f008003000380031400019c00800082020002800800081020002800850080008100970400048002f400309018d00820480010e04a106008a008000a20301880101008b009d009100950096008000a10900098002240000fc001c4000800100018042003070080041801060119010b07008001000180080008f02000280080008e008d03000380080008202000280080008102000280080008e009e030003800304000208008200800200028008100800200028018400810180008a0196008f009a0700078002f40004f4002b40008000820107008d009d0111019907008300800200028000a40020402010212008a0216008f06000203069a09000980008400080008a008303019d02000085018b019402210601800084008a00a0009e0082009d021c0800088008000840200028020000860222019e0195018c06008b010000850091019d00a1009507000780080008502000280310018e018a01890322018703190280018f062603a40b00800100018008000810200028010000870093019f00a3008d019707000780082008002000280081008002000280084018a009000a0019c01800600068002e40002b8002d4000414001f4000580001c40020508000213008b02170090089b02010800088000840018e0080020a010f018b01890600800100018008000810200028008400800097009b01860107008b0208080008800820080020002800810080020002800860081009800800400048002c40018d018a00800209010e0188060080010001800800081020002806070100019604850088008e019a009300840306018a009e0c000c800820080020002800810080020002801850180008b019700900081009b0700078002c40002c8002b400054c002a4000c1000294000dcc002840008000890083030487049c0185082001810293020902180200030a041e0b008601010084009f019b0080008f00930800088002240020601920201019d0080019f060083008e009e019a018001080600068000c40000fc000a4000294001c400184060002120203008a0216008f0201089a090009800084000800083008c030107009100830180019d00a1060080009d0200028001e40000bc001c40009700810180019d008205000580008400200009b008b0217009001810600068000c400080008b008303049a018302930205041e049c0200030a062001860a009f018000820085008f019b01090700078000c400014c001c40008a00940085009800810100021c07000780008400080008300910301800083010c01a20096008d00a607008000810095030226008200870200008300aa00910700078008700800200028018000850184010e01a70206008f0194018300810a000a800274000a302120126018000850281011d070007800264000278000a400031c001c40020b02900081028f029e0880029a0aa208000880008400080010001800870080020002800800086008503000380080008b009903000380080008a009803000380080008900970300038002540005e40022400086400244000ac80017400080008c008303018701a1018100850114011f00800700880082019c009000a001800600068000c400010c001c400105040102150400008d021900920203089d09000980008400083008002000280022400080008b008303008501a401000082009e008406008000880200028002340008000890200028002240008701800082009f008f019b0600068000c40001a4001c40060000820191040710a4041c0a88070080008b020002800224000800100018008000870200028008200800200028008100800200028008b008000990300038002140002100008400084061006020409041c019110a40a8008012300800084008d01250121009a008201a700850a008400820100008100a001a6060006800084001000081010a00940120009900a40700078000c40001e0001c400089008002000280022400080010001800800085020002800800082020002800800081020002800890080009703000380021400042c0013400089c001740018000910082008b019d00a1010a070199020002260087018401a2060095008f008600a5018001a1060006800860080020002800910087008003038d0c0b09ad09a001020c01028003ab080900030c0081030d020e0928012c02980800088000c400080010001800800094020002800800092009303000380080009500a303000380080009400a203000380080009300a10300038002040002ec001c4000350001f4000800085008f0301000087020d028e012003020203070100008a03050123020602100191070180010600920081018300820600068001e4000870120020d0100018e030202030700078000c40001b0001d4000254001c40002b800174000780000a4000820612039302080925021e0900011408038b0080009500b30320031f06008001000180080008102000280080009c019401b20082008106008001250206091a023009380600800100018008000a10200028009f008000a003000380082008002000280081008002000280088008600ae008200800500058000f4000218000c40002ac00ab0080009d030003800aa0080009c030003800a90080009b0300038001b400084008000ac01300085023400ae009302160900af00860080008404000480080009f00b200940400048009e0090009d00800400048012600800207031b0339050080010001800a20080020002800a0008000a1030003800820080020002800810080020002801a70080030803ba039c0500800100018008b008000b400850089050005800a200a10080030003800800082020002800800081020002800b0008000a20300038001a4000218000f40009e00a90081013100840100019307000780012400046c001840020202300093008400a9020006008002070127093a0232091c060080010001800a30080020002800a1008000a20300038008300800200028008200800200028008100800200028000f40001e8000b4000b40080019a008201b805008100b3008000860400048000c400094009f0231008500aa0200060006800a1008000b40096040004800a0009f009200800400048049a040a00800406042104220407043307250390032400b80c0080010001800800085020002800b1008000a3030003800b0008000a2030003800af008000a103000380019400022c0018400045800174002010118008e00a40099018006000680016400079400154001150096008b00a101800201060006800144000e9800134001290086010002040116009706012000800315033302080500800100018009c00800200028009a0080009b0300038008300800200028008200800200028008100800200028000f40001d8000b400100032a01220083011300940126030c0201090009800124000330001140016ac000a400080010001800920080020002800800091009003000380080008202000280080008102000280091008000a103000380010400084030a028b011d0302020c01000703030085018c020b011e0100010d0701850080008201a3040229011e02100913008009310600800100018009a008002000280080009800990300038008c00800200028008b00800200028008a00800200028000f4000810216010b03800209019501290700078000e4000800100018009100800200028008400800200028008300800200028008200800200028000d40003c0000c4000434000b40004d8000a400057c00094001e98000840008001000180080008802000280080008a009a0300038008000890099030003800800088009803000380007400284c000640033c8000540042a400044005df800034007af0000240008000880200028000140008000830200028000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star48_ok : star48.done star48Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star48_done {G : Board} {F : Frame G} (H : Star F 4 8 9) : False := by
  refine F.finish star48 star48Proof ?_ H.basis ?_ star48_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 4 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 4 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star48.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star48,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨true,0,1,0⟩,
      H.degree ⟨false,0,1,0⟩,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨true,2,0,0⟩ 0,
      H.price true [(⟨true,0,0,0⟩, 4),(⟨true,1,0,0⟩, 4),(⟨true,2,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
      H.shiftedRule true false,
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨true,0,1,0⟩ 2,
      H.shiftedRule false false,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 6),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨false,4,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      F.split_accepted ⟨true,3,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 1,
      F.split_accepted ⟨true,3,0,0⟩ 3,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 7),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 1),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨false,3,0,0⟩,
      H.degree ⟨false,4,0,0⟩,
      H.low [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.degree ⟨true,2,0,0⟩,
      H.degree ⟨true,4,0,0⟩,
      F.split_accepted ⟨true,1,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 5),(⟨false,1,0,0⟩, 5),(⟨false,2,0,0⟩, 5),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.low [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨false,4,0,0⟩],
      F.split_accepted ⟨false,4,0,0⟩ 3,
      F.split_accepted ⟨false,2,0,0⟩ 0,
      F.split_accepted ⟨false,3,0,0⟩ 1,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.capJ [⟨true,4,0,0⟩,⟨false,3,0,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,1,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨false,3,0,0⟩],
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,1,0⟩,⟨true,4,0,0⟩],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
      F.split_accepted ⟨true,2,0,0⟩ 1,
      H.price true [(⟨true,0,0,0⟩, 1),(⟨true,1,0,0⟩, 1),(⟨true,2,0,0⟩, 1),(⟨true,3,0,0⟩, 3),(⟨true,4,0,0⟩, 3),(⟨true,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨true,1,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)]⟩
end Exterior

namespace Exterior
def star49 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,0,1,0⟩], basisStar 4 9 8,
  [localDegree 4 1 0 ⟨false,0,1,0⟩,
  localDegree 4 1 0 ⟨true,0,1,0⟩,
  splitCell ⟨true,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨true,1,0,0⟩,
  splitCell ⟨false,0,0,0⟩ 2,
  localDegree 4 1 0 ⟨false,1,0,0⟩,
  splitCell ⟨false,4,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  localDegree 4 1 0 ⟨true,2,0,0⟩,
  splitCell ⟨false,3,0,0⟩ 1,
  localDegree 4 1 0 ⟨false,2,0,0⟩,
  splitCell ⟨false,4,0,0⟩ 2,
  splitCell ⟨false,0,0,0⟩ 1,
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  shiftOr true false 4,
  localDegree 4 1 0 ⟨false,3,0,0⟩,
  shiftOr false false 4,
  splitCell ⟨false,0,1,0⟩ 2,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,2,0,0⟩ 0,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,3,0,0⟩ 0,
  localDegree 4 1 0 ⟨true,3,0,0⟩,
  localDegree 4 1 0 ⟨false,4,0,0⟩,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 1,
  capRows 4 1 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,4,0,0⟩ 4,
  splitCell ⟨false,1,0,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,4,0,0⟩],
  splitCell ⟨true,4,0,0⟩ 3,
  splitCell ⟨true,2,0,0⟩ 0,
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨false,0,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
  capRows 4 1 0 [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
  capOne 4 1 0 4 Cell.j [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 4,
  splitCell ⟨false,0,1,0⟩ 1,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 0,
  splitCell ⟨true,4,0,0⟩ 2,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 4),(⟨false,0,1,0⟩, 0)],
  splitCell ⟨true,0,1,0⟩ 1,
  splitCell ⟨true,0,0,0⟩ 3,
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false false 8 [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
  priceCheck 4 1 0 false true 9 [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)]]⟩
def star49Proof : ℕ := 0x202020000840096008b021206008402230216028e0200009b06008f0200022400850203009c06008000a1008e03008f008000a20303970394008004a7049f05008001000180080008702000280085008002000280084008002000280083008002000280039400018c000a40001f000054000254001240002e80004400080009e008b030080008c009f03019f00800081019701a700a906008a0180008101aa0400048000f40008001000180080008c02000280080008f009a00a20400048009000800200028008f00800200028008e008002000280037400026c000a40002d000054000334000c400080008b009e030080009f008c0301a80188028a0126008005008001000180080008b0200028009000800200028008f00800200028008e008002000280035400018c000540001f0000a4000a300800090030080009100a40303990396008004a104a90500800100018019e01960100028d01ab008606000680080008b02000280080008a0200028008000890200028003940001cc00054000230000a40008001000180080008802000280080008d02000280080008c02000280080008b0200028003540003c80012400064800164000800100018009700840080008f040004800800085020002800800084020002800800083020002800344001940180018c00860098008d00820701010195018500870099008e0083018d0803200101029803100102010002240119009c010e00840b0106008005280418012105200600800100018008a0085009d008000aa009506000680080009c0089009400a90084060006800800082020002800800081020002800860084008000a60081050005800364001060080052b041b012405230600800100018008700980085008000ad00a00600068009f00800084009700ac0086060006800800082020002800800081020002800830087008100a900800500058003640009401870180008201a900a106019d008301aa018000a20215060101008001ab01890084019700a000a30227011e0a01a8010900960084018000a1009407010a00800526041e0127052e06008001000180087008002000280080008500860300038008000860200028008000850200028008000840200028003640001e8000a400028c00054000360000440003f400124000488000b4000920080008f0084009005059c02000206008808240181021d00a0061402280a00920182009f01010080020306000680005400013c000a40001c00009400092800064000bdc00084003870a1e00a20e2603aa0328039f008002080a960a008001000180080009102000280090008f00800300038009100800200028009000800200028008f008002000280038400319012b018904a9019701ad01a20080032109008001000180080009402000280080009300920300038009400800200028009300800200028009200800200028003740012a04a8031801ac032001a10080018801960900800100018008000930200028008000920091030003800930080020002800920080020002800910080020002800374000218000b400086009500a700800084008506010b008c008001ad018805008001000180080009402000280080009300920300038008000940200028008000930200028008000920200028003740001d80008400085009400a60080008300840601000181009300a5009a008d020f07000780008400010c001740003a4000a400082c00054000a80000c40018a0129028c01ab00800500800100018008000920200028009300800200028009200800200028009100800200028003540028b0189012801aa008005008001000180080009102000280092008002000280091008002000280090008002000280035400018c000640009102240205009e0226018006018a01ab028c00880129008006008001000180080009202000280093008002000280092008002000280091008002000280035400019c001f40028a018801a90127008005008001000180090008002000280080009102000280080009002000280080008f02000280035400018c000540003e8000a400114008801a4011c00920080009d07019d00800195009e0089022506010f0080041b0124052b052306008001000180198028e01a0010001ad0087060006803040b000bac0b9f0e1702a400860700078008b00800200028008a0080020002800890080020002800364000268000540002fc000a40008001000180080008d02000280080008e02000280080008d02000280080008c0200028003540004d400124000c580016400080010001800850080020002800800086020002800800085020002800800084020002800344002524000340025d80033400267c0022400354c003240019e010000820083009c009600a007041f020c01810200049d0294049b0621020a030d0a000a80010400107008005061231050e051a0d120700800100018009300800200028008700800200028008200800200028008100800200028009b00a700800300038003140008001000180080008c02000280086018801a700a30090008006000680080009002000280080008f02000280080008e0200028003040010d0119043000800127031106008001000180080009202000280080008c008b00a900a0050005800800089020002800800088020002800800087020002800154000800100018008b00800200028008b0080020002800800082020002800800081020002800930080009f0300038002d4000388002b4001070080123405060d150512051d0700800100018009600800200028008700800200028008000820200028008000810200028009e008000aa0300038003140008001000180080008f0200028018b00840080008601aa009300a607000780080009900a503000380080009800a403000380080009700a303000380030400d140080010712330511051c050607008001000180095008002000280087008002000280080008202000280080008102000280080009d00a90300038003140008001000180080008e02000280d8a0184008b030001a30f29019e0126049204a50a000a80080009800a403000380080009700a303000380080009600a2030003800304000418002f40010601a500950080008e00a106030504a40086038102000121019e008901990504010d01200c000c80008400015c002e40010d0118042f00800126031006008001000180080009102000280100008c01a8019f020b00a100a6070007800890080020002800880080020002800870080020002800154000800100018008a00800200028008a0080020002800820080020002800810080020002800800092009e0300038002d40003a8002b4000d8800224001510000f4000800100018008300810080009e010c019c018401940800810088008901000083019f0600068000f40019500810080009f010d019d018507008901a0008a0101008400800600068000f4000810080009e010c0194019c0184070088008901800083019f0500058000f40000fc001740002340008400037c0619019d00860180041104820192019b08008000990200028001840000dc00800096008a030003800800095008903000380080009400880300038002c40018200840096008b020002120600068001140021102000092021a0096008a0602000095021d00990202008d060208008e0096021e0200009a0600800087009b0300880080009c030513041800800126010e052e06008001000180080009902000280080009800970300038008a0080020002800890080020002800880080020002800194003000081010b01260088010706000680010400080010001800800090020002800800082020002800800081020002800900080009c0300038002640003c0000a4000424000540004880012400051c0025400080008400980300850099008003008800800123011a010705008001000180080008e0200028008c0080008d03000380080008202000280080008102000280080008d00990300038001540001e8000a400024c000540002b0002b400088c002a40008000820114019d00990107008d070080008302000280008400201008a0092060002030696021a020f02040900098001140008a008300800301a10085021d0200018b01940604800082020406a001170095020a021c021a0900098008000840200028018c01a200860200021e019506008b008501a1009d0091010000980700078008000850200028050f06a5008003880215069c0209022108008001000180087020001a301960208018d0600068009e008000920300038009d008000910300038009c0080009003000380029400022c00284000388002740005040010400800008b0093021b08970201021002050800088001140080402000093060204030207021b00970210008b0a008c009402000098021c020606020001840105008900920219008207008301800106008a00870093019a0700820425080d0411030f0300041a100e0c0c090f1204150a130517052b052000800123010d14140a00800100018008000960200028008000950094030003800800089020002800800088020002800800087020002800194000228000640008001000180080008e0200028008000820200028008000810200028008e0080009a030003800264000430000a40004d4000540005780012400060c002540006e000244000d2800234000ee4002240008900830080030487020901850200030a041a081c02150293018104a00b00860084008f00960101009b019f00800800088000a40019b0201008001920206019906009a008301800108019e008e0600068000f40000fc0008400029400104001840203009202010600008a020f0896021a0900098001140008c0080008303049d01850400019f01a10083009b0107080080009d0200028001840000dc001040009b01800081008201990500058001140009700930200008b021b01810600068000f4000830080008b0302930200030a04a0049e061c01830205041a01860a009b019f0082010901800085008f0700078000f400014c001040008500810100008a00910218009c07000780011400080008502008e008000840300038018001a2008200a4008305000580084008e008d008004008400940085018000a601a406008300a501010093020401a60180018e018d01820a000a80010400013c000840001b0002140030100830400018b020d04230600068000f400295018207800a28029801aa02a10084011602ac0a010a0192021101130083028006000680010400082008300b200a0018001b00600990080008200b2009a008a06000680010400100011801970199008101310600068000f40008001000180080009b020002800990080009a0300038008a0080020002800890080020002800880080020002800134000310000b40008001000180080009302000280091008000920300038008000820200028008000810200028009e00800092030003800204000608000640008001000180080008b02000280080008d009903000380080008c009803000380080008b00970300038001d4000ae8000a4000d68001f4000fec000c40008400a600850082010001a4060080008f02000280018400082008f008000850400048000a40008301a30100009f009300810600068000f400a2503110127050a0429029e0a08018900800900800100018009400800200028009600a200800300038009500a100800300038009400a000800300038001d4003000084030a020d04220402028c0700078001440002a00011400085040202000423030b050086022204030300042405009200a1008600800095009106010a0295012b02090080030706008001000180096008002000280095009400800300038009700a300800300038009600a200800300038009500a100800300038000e4000218000a40002ac001e4000330000c40011c01190080020f019b023106008001000180080009c0200028009a0080009b0300038008200800200028008100800200028009b00a7008003000380019400200010c0097008b008a00a002270701950301012a01080180021400820700078000a400011c001640008001000180080009302000280095008000a103000380094008000a0030003800930080009f0300038001d40010600820180009101a10085060092008301a2008601800506000127020401910623008902030302010509008e00800200028001840000ec00104000170000a40011c020f01190080023105008001000180080009c0200028009a0080009b0300038008200800200028008100800200028009b00a700800300038001940010c0097008b00a0022702000601950301011401800108012a00820700078000a400010c001640008001000180080009302000280095008000a103000380094008000a003000380093009f00800300038001d4000484000f40006b400174000b8400124000f6400084000800100018008900800200028008b009700800300038008a0096008003000380089009500800300038001c400400082402040103021404020228021d00a0008600900b008500800200028001040008302050225009d0100008f008d0700078000a40009e008400850100008201ae00b007008f00800200028001040008200800099008f0400048000a400188018a02ad00810280018b0600068000f400080010001800800097020002800800095009603000380080009002000280080008f02000280080008e0200028001340008601020080009200aa00a201280701020097009900a00100022700ab07008000880200028001040000cc00820080008b01a400aa0183060086008100a900800400048000f40000dc008200960095008000a505008600800200028001040000ac0222010702000092009400a6009b07000780080009400a60093008400820091008308018600870081012600830100009e011001020900098000a400014c001b400050c001a400088c000c400400082504020106021500810229021e00a1020400910b009f0080010700850126012c0084009501a800820a00940100008300930081012b0600068000f4006000c25008b020406020181031e00a1032900910a000a800114000210001040008300800200028000a4000840085010000b301b1008206008e008002000280018400092009c008200800400048000a40010c0200010a023000810500058000f4000800100018009a008002000280099008000980300038008000930200028008000920200028008000910200028001940008500970080030085008601aa0100008300ac06008000870200028001840000bc00174000930083008200a9009400800600068000a40008a010201040101020002280600068000f40002480016400130008d0084008200a5012c01ae0132008000910a008301ad0084010000af008106000680011400199010b0200010e0083010a0600068000a40010901080400042d0081012501150700078000f400080010001800970080020002800960080009503000380080009002000280080008f02000280080008e0200028001540003f4000b40009c8000c4000840301010d010b0200018c060006800144000dd0000940008e00800096009d040080020101b001a9020a01b20601a001810135011f008201000600068000f40000fc000a40008001000180080009e020002800890080020002800800097020002800800096020002800800095020002800134000860095008e00800401ac008200830180009c00ae060080008e020002800104000830302030101000297012d0600068000f4000150000a40001c4000c400080010001800800095020002800800093009403000380080008e02000280080008d02000280080008c0200028000e4001820180008401a6009e008e060200010802230082009c00930601a2008001ab020101a9020b0601990118012e0100018800810600068000f400080010001800800098020002800800096009703000380080009102000280080009002000280080008f02000280013400027c000a40003100012400092008600800091008d05018000840082009900ad01a9060080008b020002800104000810087008000aa0400048000f40009200850080009600a80500058009700800083030089008002000280010400095008100a40080040004800114000100009300920080008e0400048009c01ac0082008300ae018006008e008002000280010400309030a029701000081012d0600068000f400080010001800970080020002800950096008003000380080009002000280080008f02000280080008e0200028000e40002d0000d4000608000a400068c000c4000a5c000b4000800083008e008f008a05008302000301010c010a018b0600068000a40000ec000940011f0000840008001000180080008902000280087008000880300038008000820200028008000810200028008800800094030003800074002c10000640041c0000540055c000044006e1c00034008b0c000240008000850200028000140008000860200028000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma star49_ok : star49.done star49Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma star49_done {G : Board} {F : Frame G} (H : Star F 4 9 8) : False := by
  refine F.finish star49 star49Proof ?_ H.basis ?_ star49_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    have hn := H.narrow i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    change j = 1 → r + 4 ≤ 4 at hn
    have h : ∀ a : Fin 5, ∀ c : Fin 2, ∀ v : Bool, (c.val = 1 → a.val + 4 ≤ 4) →
        (⟨v,a,c,0⟩ : Cell) ∈ star49.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b hn
  · simp only [star49,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨false,0,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 6),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.degree ⟨true,2,0,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 1,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨false,4,0,0⟩ 2,
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,1,0,0⟩, 6),(⟨false,2,0,0⟩, 6),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.shiftedRule true false,
      H.degree ⟨false,3,0,0⟩,
      H.shiftedRule false false,
      F.split_accepted ⟨false,0,1,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,2,0,0⟩ 0,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨false,4,0,0⟩,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 1,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,1,0⟩,⟨false,2,0,0⟩,⟨true,2,0,0⟩],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,4,0,0⟩ 4,
      F.split_accepted ⟨false,1,0,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 5),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.low [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨true,4,0,0⟩],
      F.split_accepted ⟨true,4,0,0⟩ 3,
      F.split_accepted ⟨true,2,0,0⟩ 0,
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨false,0,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 2),(⟨false,0,1,0⟩, 0)],
      H.low [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
      H.capJ [⟨false,4,0,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 4,
      F.split_accepted ⟨false,0,1,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 3),(⟨false,1,0,0⟩, 3),(⟨false,2,0,0⟩, 3),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 0,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,1,0,0⟩, 4),(⟨false,2,0,0⟩, 4),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 1),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,3,0,0⟩, 2),(⟨false,4,0,0⟩, 4),(⟨false,0,1,0⟩, 0)],
      F.split_accepted ⟨true,0,1,0⟩ 1,
      F.split_accepted ⟨true,0,0,0⟩ 3,
      H.price false [(⟨false,0,0,0⟩, 2),(⟨false,1,0,0⟩, 2),(⟨false,2,0,0⟩, 2),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,3,0,0⟩, 4),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 3),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 1),(⟨false,1,0,0⟩, 1),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 4),(⟨false,4,0,0⟩, 3),(⟨false,0,1,0⟩, 0)],
      H.price true [(⟨true,0,0,0⟩, 2),(⟨true,1,0,0⟩, 2),(⟨true,2,0,0⟩, 2),(⟨true,4,0,0⟩, 2),(⟨true,0,1,0⟩, 0)]⟩
end Exterior

namespace Exterior
def triple8 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,0,2,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,1,1,0⟩,
  ⟨false,1,2,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,2,1,0⟩,
  ⟨false,3,0,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,0,2,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,1,1,0⟩,
  ⟨true,1,2,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,2,1,0⟩,
  ⟨true,3,0,0⟩], basisTriple 8 9,
  [localDegree 3 2 0 ⟨true,3,0,0⟩,
  localDegree 3 2 0 ⟨false,3,0,0⟩,
  splitCell ⟨true,0,0,0⟩ 1,
  localDegree 3 2 0 ⟨true,1,2,0⟩,
  localDegree 3 2 0 ⟨true,2,1,0⟩,
  localDegree 3 2 0 ⟨true,0,1,0⟩,
  splitCell ⟨false,0,0,0⟩ 3,
  localDegree 3 2 0 ⟨false,1,2,0⟩,
  splitCell ⟨false,0,2,0⟩ 0,
  splitCell ⟨false,0,0,0⟩ 2,
  localDegree 3 2 0 ⟨false,0,1,0⟩,
  localDegree 3 2 0 ⟨true,1,0,0⟩,
  localDegree 3 2 0 ⟨true,1,1,0⟩,
  splitCell ⟨false,0,1,0⟩ 2,
  localDegree 3 2 0 ⟨false,1,0,0⟩,
  localDegree 3 2 0 ⟨false,1,1,0⟩,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
  localDegree 3 2 0 ⟨false,2,1,0⟩,
  splitCell ⟨false,3,0,0⟩ 3,
  localDegree 3 2 0 ⟨false,2,0,0⟩,
  localDegree 3 2 0 ⟨true,0,2,0⟩,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,2,0⟩],
  splitCell ⟨false,0,2,0⟩ 1,
  priceCheck 3 2 0 true false 9 [(⟨false,0,0,0⟩, 4),(⟨false,0,2,0⟩, 4),(⟨false,3,0,0⟩, 0)],
  localDegree 3 2 0 ⟨true,2,0,0⟩,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨true,0,2,0⟩,⟨false,2,0,0⟩,⟨false,3,0,0⟩],
  splitCell ⟨true,0,2,0⟩ 3,
  splitCell ⟨false,0,1,0⟩ 0,
  splitCell ⟨false,0,2,0⟩ 2,
  priceCheck 3 2 0 true false 9 [(⟨false,0,0,0⟩, 7),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
  splitCell ⟨false,0,0,0⟩ 1,
  localDegree 3 2 0 ⟨false,0,2,0⟩,
  priceCheck 3 2 0 true false 9 [(⟨false,0,0,0⟩, 6),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
  splitCell ⟨false,2,0,0⟩ 0,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩],
  splitCell ⟨false,3,0,0⟩ 2,
  capRows 3 2 0 [⟨true,0,2,0⟩,⟨true,3,0,0⟩,⟨false,0,2,0⟩],
  splitCell ⟨true,0,1,0⟩ 2,
  splitCell ⟨true,0,2,0⟩ 1,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨true,0,1,0⟩],
  priceCheck 3 2 0 true false 9 [(⟨false,0,0,0⟩, 6),(⟨false,0,1,0⟩, 2),(⟨false,3,0,0⟩, 0)],
  priceCheck 3 2 0 true false 9 [(⟨false,0,0,0⟩, 4),(⟨false,0,1,0⟩, 7),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
  splitCell ⟨false,0,1,0⟩ 1,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨true,3,0,0⟩,⟨true,2,1,0⟩,⟨true,0,2,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨true,0,2,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,3,0,0⟩,⟨false,0,2,0⟩],
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨true,1,2,0⟩],
  splitCell ⟨true,3,0,0⟩ 4,
  splitCell ⟨true,0,0,0⟩ 2,
  priceCheck 3 2 0 true false 9 [(⟨false,0,1,0⟩, 3),(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 0),(⟨false,3,0,0⟩, 0)],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨true,3,0,0⟩,⟨true,0,2,0⟩],
  splitCell ⟨true,3,0,0⟩ 3,
  capRows 3 2 0 [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,1,2,0⟩,⟨true,0,2,0⟩],
  priceCheck 3 2 0 true false 9 [(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 0)],
  priceCheck 3 2 0 true false 9 [(⟨false,0,2,0⟩, 2),(⟨false,3,0,0⟩, 0)]]⟩
def triple8Proof : ℕ := 0x89010e019201860102010006008c0093008701950089008b01910080010209008d0094019600880192008a008c0080010309018c02130080010104950289010b0311030209000980004400015c00034000800096008203008000820099030085009c008003009d0086008000890400a1008a0080008d040081008005a0058901140086009c0092038c0900098000340008001000180080008b02000280037400018c00044000200001840009b00800084030085009c00800088040086009d008000890400800087009e008a04011b0102011d00810080010301840106009300850a000a8000c400011c000340001900004400020400184000268003440004f8000b4000930198021c008e009000920084010c010000880a00940199019d008f009100930084010d0080009b0a00930082008100900080010301980092019c010c011a0b000b80003400018c000440009a011f011701a30113008f00800106080199008101000107031e01890312038a08220305070e0b000b800034000800100018009b0091008000820400048008c008002000280036400095019a031e0090008301800094010e008100850186008a0c0096019b029f0091010f00950086010700840180018b0b0091008000a50300a1008000a400900400048009a0182029f01a3028001210187008308000880099009401120222010000820098019e008a09000980098011d009301a10115009700830080009100810a000a8003540009e008d008000a1040097011c0182010301010080011e00850108011601100204009402a00e000e8000c400015c000340004380004400051c0018400061000344000930198019c008e00920083010c0102018000880a01140219049d0082020d0093010401850095030003890b01930318008001010404041c0112030c03020183048602080c000c8000440001ac0003400028000214000b30000e4000800090020002800144000e1000124001398000540008e008901970087010b008d00840193008000820a010d0102008e008300800106028a008c03160212009401010c000c8000340008f00800085019401080082008e008c0084008a019800830c009000800195008b0109008f008d0199009700840a018f010500800308010103140202010e0104018c0498011601030d000d8000440001ac0003400092008a029b010b008f0111029701040100018d0a00910101020a010202800116029a008408000880119029501830180008f0101008200970109090009801930390020300870398009a008e010200920085049c02000c0092010f008201970091008d019b00800099010b0a000a8001f4001120087039b0082018b00830191008f0184009904170100028d0d0093008002000280014400012c000f40002f40033400091008e00840102008c0081019a008000900196008a0b00920103008d008b008f0091019b019700800900930084019c010c0090009201980080008e090094008301990081008000930091010d019d0085008f0b0093020b0186010701010080010c00890112008201080118019c01840e000e8000c40001cc0003400029000114000354000f400100009b0086008d0091008200850087008801970a00930080008e010c01010092008301100089021c01980b0080018a010b0182018f03940096058705a004860809010c0c0080010001800970114011000810080009600870092019c02200a00980111009301150097019d01a10080008e09008100800085008204000480003400010c000c40001e00080008b02000280093009a019800950089019c01100092008c01000a000a8003240003f8000b40004dc000e4000910080020002800144000604001e4000a6800044000fa40018400127000074001438001c400286000314002aac0030400087009200860080008805008100850080030003800810080009803010001960106008c0090011a0600068008000890095008a008b0500058008500800200028008e0083008900810193010b008d0197008000860a000a8002f400081008000910089009500830600068001f40002c4008a010d010103130200010f010200900800088008b008e0081009100800108008a01900214010300860b008c008f0080009201910109008b02150087010400810b008d01100192008a008c008001960085008809008e010b00820089010100940080008d01930217010600910c01110080031a008c0316020e009000940101010901820b01120115031b0297010a0200009101080103008501020081008d0d0093009600870198011c00920088008a00890090008b0080008e0d0112011500860081018503080209011b01910287010303970102010a0080018d1000108000a400020c00184000310000e40019301070094008d008000840097008601890900098001f40004b8000f40005ac000440006700011400075400074000838002e40008d008a0080010800940082008c0196008402120a008e018b0102020901000083010d01040313029700910b008f008002000280014400010c001f40009301080118019c00850190008007009200970107008b019b0095018000840082090009801850396008201800110018c021a0088009409000980080008200950088008a0500058010f02980088008a0214018c008e008001010106008400920c000c8002d40008f01940104008a0080010c008e01980082009600920b010b0195008f0080008200830099008408009100800200028001440000dc000740001c0001f40008d00900080008a008c019201960084009400880a00900080008b008d008f019500930199008700820a010f021204940087018e008001030105031801860181028a0c000c80011400093008900820080019c0088018a0184011809008000830200028001f40008300860080008500870500058000a4000900097008b008d008f019501990087008000930a0080008c008600930088009d0199018f08008100800089008804000480094011701990080008f018200930086021d09008000950200028001440000ec00910183019a0109008703800190010202050198049601140c000c8009000930097008400800115008f0081008d011900820089008b0d000d8002c40003c40011400049800084000634000940007fc000740008d0000e4000e18000f4001940089009600850087011a00900080010100930a00800095008400920400048008200920080009800940500058018e008601070104031303800182010d0597011503110b000b8008d008f0085008601100112010a008c01960080009401010c000c8002b40009700800092008200840096019c0114009a02200a00800089020002800144000940117009b019d0082008100930199008f00910080008b0c000c8001140009801110090011b0086011501a10080010a008f0a051e05960b17058c0f2701800a100b9b0a210082030805150c009f009c00970111008d01220096011801a801000a0084008000ad008e0400950080020002800a20125011b009a01140180009001ab0099090009800a1008001190083010f019a0113012a008a011e00a400a50c000c8001540051f0a2205970b18058d018203000a110e9c0f28008305160c000c8002a4000318001840003ec001e4000800100018008000940200028008b008c00800300038008a00800200028002940005e8000b400719061e05910b120387080b0080121602180e1c0584152207100d0080010001800890080008a0300038008800800200028002840001a400084005130082058b0b0c05810a050d100a160f1c0280050a0b000b8001b4000970000c400080010001800800089020002800920084019b008000910197008f01020095090093009003180100008a02050112008201090103029c0b0114010c0102008101800087049901930083031d0206030401170d009301890498008a03850192010200810080031c018301160c000c8000f40001cc000740002b00011400091010e021a0098008800830090008101960087008000940c0080011d008a00820199009301060700a100840080009d009b0500a00094008800800400048009b008800800090040004800800086009e0083040004801190082018600930080009d0084008e080008800274000220000e40008400800200028001440003180007400040c001e40007ac001740010e011100950193008903170080008d01070102020b00860c008d0085010600800101018a019600820800088000c400017c00264001574002540008b010e01900088008a01940100008608018e02110086069701070102048b010d0303031302000b008700840080008804000480014400093021c0085018002020112021a00880099031801960b01990183019700930106011d010007008200800200028001440000cc00114000940111011701990083008f0093008000820106021d0b008d0080008a008e0400048001440009100820089008000880101010e010a019a0900098000c40001f0001a4000940180019d0082009300840199019708009a0083008003009a0082009201a30093010000990097019f011d01030b008d00a400800300870083008000a70400048009a00a6008400800400048012100810080008500a5009b011f00a30091018a0a000a8002440008c00a3008003009d012600860100012200830107070007800a500990083008004000480122018b00a60082009c008000920120080080008a0200028001440000dc0024400022800234000418001e4000a8009100800301a5012b00a10190010001a70600068010b00a10180008401aa01260600068012300950081009f0080012500a9018e08000880022400080008c020002800144000a30080008800980090008c0600a4008000a0008d04009e01830223010c01a70c87078b0d020f9302170e000e810c0a02080e000e8000f400015c001140001f000214000800100018009300800200028008000820092009d040004800204000530000e40008500800200028001f4000aac000a4000b1000094001150085008d010e00800212039e010200940084019a01980c0080008f008b008e040004800144000940091019d010d0082008b0100008c01030900950185008d010e00830180008c019e010409008c00a50086008004008a008000920095040004800a30080008203000380091008b00920090008600810087009d008000930a000a80015400094008d008900800092008a009507009a008a009201130088008400910109008100800097012301030d000d8001340009300800092008f0400048001440001f00012400080008f00840090008500890086008e009109009a009201a300880113010900910180018209008b008f0094008000960097008c0700a9008000880300800096008e0099040004800a70085008000830400048009600a1008a0084008b008f00940080008700950097008100820d000d8001540001f4001340009500800091009404000480014400030c001e4000910086008b0080008700900093070088008c0093008000910089009407008d008000960099009105008100960593008c0087038a0500048505060488048901170c000c80011400080010001800800095020002800800091008900940400048001d4000228001340002cc000f4000370001c400076c000e4000830001b4000c3c00094000d0000184000dc4000c4000f2c001a400081008600800300a001800083009a0096009e021c0088008c0900098008b0191009f0095019b008701040080080008801950218008d039a051e01820094008103000108009c01840c000c801100100010d019b009c00950087009f009d008b01910b01950298010d0180008101820114029a018e041e0192011c00880d000d8001140001bc00194000940103008c0082008b0187019d0184011901800a0093009e00940090008005009d0087008f008000920500058008000a00082030003800a100800083030091008f008000850089008e00810086008700820a000a80018400010c00104000960082008e011f00930080011b0084008d01050a009100890086009c0080008e00850700860080008f008a00920500970103008f0085009401060081011c008e008000a00b000b80011400013c001340001e0001840002b400124000528000940005fc000c4000920080018f008b019b01970091011501030101008a00820c00930190008b00810104008e00800092019c0198008300960c00940199008d019100800093019d01050081008401170b019e008e00a201100194010a0098009f00960100008901130c098801010090011101930509040e00970a8009050a860907019d0c0d0e000e8001140008001000180080008f0200028009f0107008b0093009c010d01820095019b0100008601100c019a0106018100940080010a0083008508000880011400017c001740003ec001340004d0000f40005c4000e40006b8000a400115000164002c98000b40011000960182039901070200020d018f049500850184028b0c008f011201010314010e00800104008c01030198020a0b000b8001140011100800089008a00980101031a00900082019400850216020e0d019900800093010300890088009d018f08008d0080008a008e0400048001440008000a2008603009d008f008000920089050005800a0008000820300038011b0101008b009d01910080008d0095008a009f00900b000b800154000870086009b008000850090008d070097008f0080011c00820108012000940086008e010300840c00910080008d009004000480014400013c001340001e0001240009400800117008d019101990093008c0108019d010100820c0095008d019a0081008300900080009400980109019e01920c0092009d008f0080009305009c008e008000880091050005800890080008a008404000480091008e0086008700800500960119008e008f0081011300950080011b008b011f010a0c000c80011400014c00104000298000f400038c000e4000480000d400088c000c40009b4000b400081008b008000820400048000a4000b2c00094000d0400084003dc000074003f1800064003fcc000540058c800044006918000340075c0000240008a00800200028000140008300800200028000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma triple8_ok : triple8.done triple8Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma triple8_done {G : Board} {F : Frame G} (H : Triple F 8 9) : False := by
  refine F.finish triple8 triple8Proof ?_ H.basis ?_ triple8_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    have h : ∀ a : Fin 4, ∀ c : Fin 3, ∀ v : Bool, a.val+c.val ≤ 3 →
        (⟨v,a,c,0⟩ : Cell) ∈ triple8.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b (by change r+j ≤ 3; omega)
  · simp only [triple8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨true,3,0,0⟩,
      H.degree ⟨false,3,0,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      H.degree ⟨true,1,2,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.degree ⟨true,0,1,0⟩,
      F.split_accepted ⟨false,0,0,0⟩ 3,
      H.degree ⟨false,1,2,0⟩,
      F.split_accepted ⟨false,0,2,0⟩ 0,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.degree ⟨false,0,1,0⟩,
      H.degree ⟨true,1,0,0⟩,
      H.degree ⟨true,1,1,0⟩,
      F.split_accepted ⟨false,0,1,0⟩ 2,
      H.degree ⟨false,1,0,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,0,1,0⟩],
      H.degree ⟨false,2,1,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 3,
      H.degree ⟨false,2,0,0⟩,
      H.degree ⟨true,0,2,0⟩,
      H.low [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨true,0,2,0⟩],
      F.split_accepted ⟨false,0,2,0⟩ 1,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,0,2,0⟩, 4),(⟨false,3,0,0⟩, 0)],
      H.degree ⟨true,2,0,0⟩,
      H.low [⟨true,3,0,0⟩,⟨true,0,2,0⟩,⟨false,2,0,0⟩,⟨false,3,0,0⟩],
      F.split_accepted ⟨true,0,2,0⟩ 3,
      F.split_accepted ⟨false,0,1,0⟩ 0,
      F.split_accepted ⟨false,0,2,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 7),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.degree ⟨false,0,2,0⟩,
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
      F.split_accepted ⟨false,2,0,0⟩ 0,
      H.low [⟨true,3,0,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩],
      F.split_accepted ⟨false,3,0,0⟩ 2,
      H.low [⟨true,0,2,0⟩,⟨true,3,0,0⟩,⟨false,0,2,0⟩],
      F.split_accepted ⟨true,0,1,0⟩ 2,
      F.split_accepted ⟨true,0,2,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨true,0,1,0⟩],
      H.price false [(⟨false,0,0,0⟩, 6),(⟨false,0,1,0⟩, 2),(⟨false,3,0,0⟩, 0)],
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,0,1,0⟩, 7),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)],
      F.split_accepted ⟨false,0,1,0⟩ 1,
      H.low [⟨true,3,0,0⟩,⟨true,0,1,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
      H.low [⟨false,3,0,0⟩,⟨true,3,0,0⟩,⟨true,2,1,0⟩,⟨true,0,2,0⟩],
      H.low [⟨false,3,0,0⟩,⟨true,0,2,0⟩,⟨true,3,0,0⟩,⟨false,0,1,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,2,0,0⟩,⟨false,3,0,0⟩,⟨false,0,2,0⟩],
      H.low [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨true,1,2,0⟩],
      F.split_accepted ⟨true,3,0,0⟩ 4,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      H.price false [(⟨false,0,1,0⟩, 3),(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 0),(⟨false,3,0,0⟩, 0)],
      H.low [⟨false,3,0,0⟩,⟨true,3,0,0⟩,⟨true,0,2,0⟩],
      F.split_accepted ⟨true,3,0,0⟩ 3,
      H.low [⟨true,3,0,0⟩,⟨false,0,2,0⟩,⟨true,1,2,0⟩,⟨true,0,2,0⟩],
      H.price false [(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 1),(⟨false,3,0,0⟩, 0)],
      H.price false [(⟨false,0,2,0⟩, 2),(⟨false,3,0,0⟩, 0)]⟩
end Exterior

namespace Exterior
def triple9 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,0,1,0⟩,
  ⟨false,0,2,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,1,1,0⟩,
  ⟨false,1,2,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,2,1,0⟩,
  ⟨false,3,0,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,0,1,0⟩,
  ⟨true,0,2,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,1,1,0⟩,
  ⟨true,1,2,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,2,1,0⟩,
  ⟨true,3,0,0⟩], basisTriple 9 8,
  [localDegree 3 2 0 ⟨false,3,0,0⟩,
  splitCell ⟨false,0,0,0⟩ 1,
  localDegree 3 2 0 ⟨false,1,2,0⟩,
  priceCheck 3 2 0 true false 8 [(⟨false,0,0,0⟩, 7),(⟨false,0,1,0⟩, 3),(⟨false,0,2,0⟩, 3),(⟨false,3,0,0⟩, 0)],
  localDegree 3 2 0 ⟨true,0,1,0⟩,
  localDegree 3 2 0 ⟨true,3,0,0⟩,
  localDegree 3 2 0 ⟨true,0,2,0⟩,
  localDegree 3 2 0 ⟨false,2,1,0⟩,
  localDegree 3 2 0 ⟨false,1,1,0⟩,
  localDegree 3 2 0 ⟨false,2,0,0⟩,
  localDegree 3 2 0 ⟨false,1,0,0⟩,
  localDegree 3 2 0 ⟨true,1,2,0⟩,
  splitCell ⟨true,0,0,0⟩ 2,
  splitCell ⟨false,0,2,0⟩ 1,
  localDegree 3 2 0 ⟨false,0,1,0⟩,
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩],
  localDegree 3 2 0 ⟨true,1,0,0⟩,
  splitCell ⟨false,0,1,0⟩ 1,
  splitCell ⟨false,0,2,0⟩ 2,
  splitCell ⟨true,3,0,0⟩ 3,
  localDegree 3 2 0 ⟨true,2,0,0⟩,
  localDegree 3 2 0 ⟨true,2,1,0⟩,
  priceCheck 3 2 0 true false 8 [(⟨false,0,2,0⟩, 2),(⟨false,3,0,0⟩, 0)],
  localDegree 3 2 0 ⟨true,1,1,0⟩,
  localDegree 3 2 0 ⟨false,0,2,0⟩,
  splitCell ⟨true,0,0,0⟩ 1,
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨false,0,1,0⟩],
  splitCell ⟨true,0,2,0⟩ 2,
  splitCell ⟨false,0,1,0⟩ 0,
  splitCell ⟨false,3,0,0⟩ 4,
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
  splitCell ⟨false,0,2,0⟩ 3,
  priceCheck 3 2 0 true false 8 [(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 0),(⟨false,3,0,0⟩, 0)],
  splitCell ⟨true,3,0,0⟩ 2,
  capRows 3 2 0 [⟨false,0,2,0⟩,⟨false,3,0,0⟩,⟨true,0,2,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,2,0,0⟩,⟨true,0,1,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨true,2,0,0⟩,⟨true,0,2,0⟩,⟨true,3,0,0⟩],
  capRows 3 2 0 [⟨false,3,0,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩,⟨false,1,2,0⟩],
  splitCell ⟨false,0,0,0⟩ 2,
  priceCheck 3 2 0 true false 8 [(⟨false,0,0,0⟩, 4),(⟨false,0,1,0⟩, 6),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)]]⟩
def triple9Proof : ℕ := 0x110018c010000860102018406008c019500820084008b019100800107008909008c00800200028000540008d0108008a00800082008c01920196008509010c0204049103150101018b008302070100010202890b000b8000240008e0086008b00820197008d00800193010909008e00800200028000540010d03160103008a04920205018c008403080102010102000c010e031700850081028b018d049301030309018600800b010f0207049403180180018e0086010401020081018a028c0c018e02170080010403130288010d0205010201830081030602090d000d8001540001cc000840002b0000940003a4000240004bc000b4000664000740008f0081008003008a0086008000920400048018900830191008b0115010000850700078008c00800082009000840500058008c01950080019101870083008b008908008d00800116008300840192008c00820088010a0a008d00800200028000540000fc000740001b000274000850080008300910089050091019000800081008a00940102008301880900098001840008f00820204010c0218018a0191010e0087039400800b0080009002000280006400095010100890191010e008b00840080008700920a000a8001840010c03150103008901010491020f018b00820307010402000c010d0083049201050210018c03160300028a090113031c031005180081010b0192009401000089030e01160c0114010c030f0201031d008a019300800499021702110b0595018405800f8b109e0794130d05980a031c1a01020a901112068a0e009401830219020b0d0a0e0c019d02150b8907800c820b010488011101170f000f8000e400020c000a40002f000084000800100018008800800200028008000810200028008000940088008204009700800193008d00860094008901810800088001840000fc002940005b0002840006740009400076800074000974000b4000abc00024000e50001940015f8001d40008800820080030080009500840088008705000580093008100800300910116019a01000089010606000680099008c00880080008b0500058008000850200028008e0083010b0088008d019300860080019700810a000a80027400081008300890080009100950600068000640002c4011301110101008b00890104030f02000800088008b00920108021001050083008a0081008c008001940b008c009302110109008d01060084008b0081008001950b010d010a031601080207008c018e020501810312009400800c00900080020d0315010a0097010f01010088031901820b00910118010700850102010b00890110031600810103029a02000d0092008d021b0087008c0117010a00910084008f0088008900800d0191009803070185008c0102010b00800209011001830081011602860208041a10001080004400020c00094000310001040008f00800200028000640004480017400053c00154000620000b400070400264000880080020002800054001920080009401080085011e019a07009d0089009000800084050005800930180011a009501020110010601850298029c0a000a80102009101050180011b008701970700078009104160084010c02050080029a0190020e0113011801810c000c800254000800091020002800064000910496038e008c009401180190020300820180031a00850c008000920200028000640008100820087008004000480017400019000104000930110019c008200840092008602180080009a0a0092020f019b010000810095010d011100870085031701190c000c800184000910080020002800054001980080009a008600920088009500810110009c0a00920084008d019700950085008001190091019b008f0b000b801110596009303180184010c019000860100030e031a00850c000c8011001830102008404950089010b018f008501130280031903170d000d8020c010f018101040092018a0080018e020204940298029600910d000d80024400044000154001120219031b018f010201910087030406970200010d0b00800097008e0081009001030196009a008c0900098001840009302180090008e011a0096008200920088008300850080019c00810e008000a3008403008500800089009e040004800980187021d011f02a1010102000700078009701200181009a008800830087009c0080011e0a000a80023400100011000940092008a0089019a008301070900098002040011e0088018002220098009c0083008b0086090118018503000113020303210197008d0188031f051d010b0c000c80097018602a00101011e021c020007000780116021f018b008802930211021d0195018301060100008a0101041b0e000e80023400081009101190093008901000088010f008200860a000a8001840003e8002240006cc000e4000920317010f0119011501000111008d00810104008601070098021b0e07170c04091e0182291c152009160f8c1b09088b13120e00070a0d00960183019d049b0180019f0195010b0388008a0211011900890d000d8001840008001000180082008400830080040004800810183010d01050497031b0191020000870284031901120c000c8002140003580017400046c00104000c78000b400093019c0198009000820092011600870100009a0a00940119019b0183019d0100010607008200800200028001840000cc00154000920080019b01990095020d019101040183008601070517028f01820e0091019a01980496020c019001030102008501060180028e01140d000d8001840001ec002040008c008300820080040113031c019a008104980192008801800107010e020202900c0114049902910201019b01930087010f018001080203031d02090d0095008b01060100019e011a0388041003890307040a021101040d0194008a0489031902850081049d019301800287020203080106050f011b030310001080013400020c001740003100015400096011b019f010b01090182008a0088010000910a0080008302000280018400089008000a7008c04009d0086008001a6018b0188012201a4080008800a5008000a1008200a3050005800a0008200800300038009a009d009f0185012101230080008b018800810a000a8001f40009a008301a3009d011701000099008800a1008e021f0b008900a70080008c04009d0086012201a60080018b01a40188080008800a100a50080008200a30500058011b01160520018603220324019a00900104011e030000830c000c8009a011f0081008b009500970105012100820099008f0123009d008800800f000f8001f400035000154000434001340008100800200028000e4000aa00a60080008400a805008a0086008000a90400048009f00830080018901a6018501a80124080008800a3008000860300038009d008e0124012600a20080018300a0018700850a000a8001a40008000810200028000e40039700910083008c0098039601a401820490040e00a0048f040d01800e0425009200a10084009000990091008d00a30117028604000c009d00930094008600800500a500800083030003800a40087008003000380080009a008500a60093009100920090008100990a000a8001e40009c010000a100990082008e0111010f008d00900097008401810d000d8001b40002c8001d40003bc000440004d0001c40008d008000950093009d050120022500800081009100880127009f011b009400820183020703290e000e800154000a90080009c0082009400920087070186012c010200a201a80180008b0700980099009700800096008600a007009900a10080009700870500a401020080008501150081009f00980096018b01ad0b000b80015400013c001740001e0001b4000a200800200028000640002d80004400037c000e4000aa00a6008000a8008405009c00a900800092008705000580080009c008300a40400048008300a3008000820400048009d00800118008e012600990111010f0082018400a20b000b8001a400026000194000840080020002800184000860080008e008c00960500990092009100900080008f008907012501030104008d00800089009b009100900088010101850c000c800174000900093009200910080008a009a070084008a0081008000850083008d00860800088001740009600970095008000940087009e0704130088041c01120080010103960414039503060083041d012a0d000d8001740008000a10200028000640008001000180080008c020002800164000250000e40003a800044000540001540005c400144000de40013400391008b0280020101920094050a0408019a0509040706100c000c8001240016c400114001e140010400098011d0080019f010d0093008c0181008509019c0080009600a00086009201940700078009f009b0080009d008205000580095019e010a019c0098019400820210008901840400051a0c000c80094028f04110499011d01930097008001080183011b01890c000c8000f4000860101018f00910087010d019700800800088000e4000414000d400237c000c40027ac000b4002820000a4002c0400094003a50000840040d8000740008001000180080008102000280114018401900080008a018d0082070080008c0200028000640008a011101830082019300890080008c018f09008a00800200028000540000ec000440001e400800087008b0300038000340048f8000240054c0000140008800800200028000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma triple9_ok : triple9.done triple9Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma triple9_done {G : Board} {F : Frame G} (H : Triple F 9 8) : False := by
  refine F.finish triple9 triple9Proof ?_ H.basis ?_ triple9_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.tz] at hcoord
    have hsz := H.rank i hi
    generalize F.cell i = x at *
    rcases x with ⟨b,r,j,k⟩
    simp only [Cell.rank] at hcoord hsz
    have h : ∀ a : Fin 4, ∀ c : Fin 3, ∀ v : Bool, a.val+c.val ≤ 3 →
        (⟨v,a,c,0⟩ : Cell) ∈ triple9.rows := by decide +kernel
    have hk : k = 0 := by omega
    subst k
    exact h ⟨r,by omega⟩ ⟨j,by omega⟩ b (by change r+j ≤ 3; omega)
  · simp only [triple9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.degree ⟨false,3,0,0⟩,
      F.split_accepted ⟨false,0,0,0⟩ 1,
      H.degree ⟨false,1,2,0⟩,
      H.price false [(⟨false,0,0,0⟩, 7),(⟨false,0,1,0⟩, 3),(⟨false,0,2,0⟩, 3),(⟨false,3,0,0⟩, 0)],
      H.degree ⟨true,0,1,0⟩,
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨true,0,2,0⟩,
      H.degree ⟨false,2,1,0⟩,
      H.degree ⟨false,1,1,0⟩,
      H.degree ⟨false,2,0,0⟩,
      H.degree ⟨false,1,0,0⟩,
      H.degree ⟨true,1,2,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      F.split_accepted ⟨false,0,2,0⟩ 1,
      H.degree ⟨false,0,1,0⟩,
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩],
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨false,0,1,0⟩ 1,
      F.split_accepted ⟨false,0,2,0⟩ 2,
      F.split_accepted ⟨true,3,0,0⟩ 3,
      H.degree ⟨true,2,0,0⟩,
      H.degree ⟨true,2,1,0⟩,
      H.price false [(⟨false,0,2,0⟩, 2),(⟨false,3,0,0⟩, 0)],
      H.degree ⟨true,1,1,0⟩,
      H.degree ⟨false,0,2,0⟩,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      H.low [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩,⟨false,0,1,0⟩],
      F.split_accepted ⟨true,0,2,0⟩ 2,
      F.split_accepted ⟨false,0,1,0⟩ 0,
      F.split_accepted ⟨false,3,0,0⟩ 4,
      H.low [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
      H.low [⟨false,3,0,0⟩,⟨false,0,1,0⟩,⟨false,0,2,0⟩,⟨true,0,2,0⟩],
      F.split_accepted ⟨false,0,2,0⟩ 3,
      H.price false [(⟨false,0,2,0⟩, 2),(⟨false,2,0,0⟩, 0),(⟨false,3,0,0⟩, 0)],
      F.split_accepted ⟨true,3,0,0⟩ 2,
      H.low [⟨false,0,2,0⟩,⟨false,3,0,0⟩,⟨true,0,2,0⟩],
      H.low [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,2,0,0⟩,⟨true,0,1,0⟩],
      H.low [⟨false,3,0,0⟩,⟨false,0,2,0⟩,⟨true,3,0,0⟩,⟨true,0,1,0⟩],
      H.low [⟨false,3,0,0⟩,⟨true,2,0,0⟩,⟨true,0,2,0⟩,⟨true,3,0,0⟩],
      H.low [⟨false,3,0,0⟩,⟨true,0,2,0⟩,⟨false,0,2,0⟩,⟨false,1,2,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.price false [(⟨false,0,0,0⟩, 4),(⟨false,0,1,0⟩, 6),(⟨false,0,2,0⟩, 1),(⟨false,3,0,0⟩, 0)]⟩
end Exterior

/-
Classify by the maximum row size. At maximum three, the incidence total
forces a row of size three with an opposite complementary pair. The two
sets are independent and a second copy of the triple is forced.
-/

namespace Exterior.Board
open Finset
variable (G : Board)

def mass (b : Bool) := ∑ i ∈ G.L b, (G.t i).card
def top (b : Bool) (r : ℕ) := ∃ i ∈ G.L b, (G.t i).card = r
def bounded (b : Bool) (r : ℕ) := ∀ i ∈ G.L b, (G.t i).card ≤ r

lemma both (b : Bool)
    (hf : ∃ f : Point → Bool, ∀ x ∈ G.X, ∀ y ∈ G.X, y ∈ G.t x → f x ≠ f y) :
    34 ≤ G.mass b + G.mass (!b) := by
  obtain ⟨f,hf⟩ := hf
  let Z := G.X.filter fun x => f x = true
  have hp : G.cost Z = 0 := by
    apply G.proper
    intro i hi j hj he
    have hj' := G.sub i hj
    apply hf i hi j hj' hj
    simp only [Z,mem_filter,hi,hj',true_and] at he
    exact Bool.eq_iff_iff.mpr he
  have he (a : Bool) : G.tally a Z + G.tally a (G.X \ Z) = G.mass a := by
    unfold tally mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hs : G.t i ∩ (G.X \ Z) = G.t i \ Z := by
      ext x; simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,G.sub i h.1,h.2⟩⟩
    rw [hs,add_comm,card_sdiff_add_card_inter]
  have h1 := G.basic b Z 0 hp.le
  have h2 := G.basic (!b) Z 0 hp.le
  rw [Bool.not_not] at h2
  rw [← he,← he (!b)]
  omega

lemma levels (b : Bool) (r s k : ℕ) (h : G.bounded b r) (hs : s ≤ r)
    (hk : k ≤ ((G.L b).filter fun i => (G.t i).card ≤ s).card) :
    G.mass b + (r-s)*k + s ≤ r*(G.L b).card := by
  have hj : 1 ≤ ((G.L b).filter fun i => (G.t i).card = 0).card := by
    obtain ⟨i,hi,ht⟩ := G.empty b
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [ht,card_empty]⟩⟩
  have he : G.mass b + (r-s)*((G.L b).filter fun i => (G.t i).card ≤ s).card +
      s*((G.L b).filter fun i => (G.t i).card = 0).card ≤ r*(G.L b).card := by
    rw [mass,card_filter,card_filter,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    calc
      _ ≤ ∑ _ ∈ G.L b, r := by
        refine sum_le_sum fun i hi => ?_
        have := h i hi
        split_ifs <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
      _ = _ := by simp [Nat.mul_comm]
  have hm := Nat.mul_le_mul_left (r-s) hk
  have hn := Nat.mul_le_mul_left s hj
  omega

lemma light {b : Bool} {i : Point} (hi : i ∈ G.L b) (s : ℕ)
    (hs : (G.t i).card + s = 5)
    (no : ∀ j ∈ G.L (!b), Disjoint (G.t i) (G.t j) → (G.t j).card ≠ s) :
    7 - (G.t i).card ≤ ((G.L (!b)).filter fun j => (G.t j).card ≤ s-1).card := by
  have h : 7 ≤ G.deg i := G.minD i
  rw [G.deg_row hi] at h
  refine le_trans (Nat.sub_le_iff_le_add.mpr h) (card_le_card ?_)
  intro j hj
  obtain ⟨hj,hij⟩ := mem_filter.mp hj
  have hd := (G.cross _ i hi j hj).mp hij
  have hu := card_le_card (union_subset (G.sub i) (G.sub j))
  rw [card_union_of_disjoint hd,G.sizeX] at hu
  have hn := no j hj hd
  exact mem_filter.mpr ⟨hj,by omega⟩

lemma lower_type {b : Bool} {r : ℕ} (h : G.bounded b (r+1)) (hn : ¬ G.top b (r+1)) :
    G.bounded b r := by
  intro i hi
  have hi' := h i hi
  have ht : (G.t i).card ≠ r+1 := fun e => hn ⟨i,hi,e⟩
  omega

lemma pair (hf : ∀ b, 34 ≤ G.mass b + G.mass (!b))
    (h : ∀ b, G.bounded b 3) (a : Bool) (ha : G.top a 3) :
    ∃ b, ∃ i ∈ G.L b, ∃ j ∈ G.L (!b), (G.t i).card = 3 ∧ (G.t j).card = 2 ∧
      Disjoint (G.t i) (G.t j) := by
  by_contra hn
  have he (b : Bool) (hb : G.top b 3) :
      G.mass (!b) + 9 ≤ 3*(G.L (!b)).card := by
    obtain ⟨i,hi,hr⟩ := hb
    have hk := G.light hi 2 (by omega) (fun j hj hd hh => hn ⟨b,i,hi,j,hj,hr,hh,hd⟩)
    rw [hr] at hk
    exact G.levels (!b) 3 1 4 (h _) (by decide) hk
  have hp := G.sides a
  have hh := hf a
  by_cases ht : G.top (!a) 3
  · have h1 := he a ha
    have h2 := he (!a) ht
    rw [Bool.not_not] at h2
    omega
  have hb : G.bounded (!a) 2 := G.lower_type (h _) ht
  have hc := G.size (!a)
  by_cases ht2 : G.top (!a) 2
  · obtain ⟨i,hi,hr⟩ := ha
    have hk := G.light hi 2 (by omega) (fun j hj hd hh => hn ⟨a,i,hi,j,hj,hr,hh,hd⟩)
    rw [hr] at hk
    have hx := G.levels (!a) 2 1 4 hb (by decide) hk
    obtain ⟨j,hj,h2⟩ := ht2
    have hl := G.light hj 3 (by omega) (by
      rw [Bool.not_not]
      exact fun u hu hd hh => hn ⟨a,u,hu,j,hj,hh,h2,hd.symm⟩)
    rw [h2,Bool.not_not] at hl
    have hy := G.levels a 3 2 5 (h _) (by decide) hl
    omega
  have hy := G.levels a 3 3 0 (h _) (by decide) (Nat.zero_le _)
  have hz := G.levels (!a) 1 1 0 (G.lower_type hb ht2) (by decide) (Nat.zero_le _)
  omega

end Exterior.Board

namespace Exterior
open Finset

namespace Board
variable (G : Board)

lemma row_cost {A B : Bag} (hp : A ∪ B = G.X) (_hd : Disjoint A B)
    (ha : ∀ i ∈ A, ∀ j ∈ A, j ∉ G.t i) (hb : ∀ i ∈ B, ∀ j ∈ B, j ∉ G.t i) :
    G.cost A = 0 := by
  apply G.proper
  intro i hi j hj he
  have hj' := G.sub i hj
  rw [← hp,mem_union] at hi hj'
  by_cases h : i ∈ A
  · exact ha i h j (he.mp h) hj
  exact hb i (hi.resolve_left h) j (hj'.resolve_left (fun hm => h (he.mpr hm))) hj

lemma meet_mass {b : Bool} {i : Point} (hi : i ∈ G.L b)
    (hs : ∀ j ∈ G.L (!b), (G.t j ∩ G.t i).card ≤ 2) :
    G.tally (!b) (G.t i) + 2 * (7-(G.t i).card) ≤ 2 * (G.L (!b)).card := by
  have hd : 7 ≤ G.deg i := G.minD i
  rw [G.deg_row hi] at hd
  apply le_trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 (Nat.sub_le_iff_le_add.mpr hd)) _)
  rw [tally,hits,card_filter,mul_sum,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ G.L (!b), 2 := by
      refine sum_le_sum fun j hj => ?_
      by_cases h : G.e i j = true
      · have he := (G.cross _ i hi j hj).mp h
        simp [h,disjoint_iff_inter_eq_empty.mp he.symm]
      simpa [h] using hs j hj
    _ = _ := by simp [Nat.mul_comm]

lemma pair_next {b : Bool} {i j : Point} (hi : i ∈ G.L b) (hj : j ∈ G.L (!b))
    (h3 : (G.t i).card = 3) (h2 : (G.t j).card = 2)
    (hd : Disjoint (G.t i) (G.t j)) (hp : G.t i ∪ G.t j = G.X) (hc : G.cost (G.t i) = 0)
    (h : G.bounded (!b) 3) : ∃ u ∈ G.L (!b), G.t u = G.t i := by
  by_contra hn
  have hb := G.meet_mass hj (fun v _ => (card_le_card inter_subset_right).trans h2.le)
  rw [Bool.not_not,h2] at hb
  have ha := G.meet_mass hi (by
    intro u hu
    by_contra! he
    have hw := h u hu
    have h1 : G.t u ∩ G.t i = G.t u := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2' : G.t u ∩ G.t i = G.t i := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hn ⟨u,hu,h1.symm.trans h2'⟩)
  rw [h3] at ha
  have hs : G.X \ G.t i = G.t j := by
    rw [← hp]
    ext u
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun hm => disjoint_left.mp hd hm h⟩⟩
  have hu := G.basic (!b) (G.t i) 0 hc.le
  rw [Bool.not_not,hs] at hu
  have := G.sides b
  omega

lemma third (hf : ∀ b, 34 ≤ G.mass b + G.mass (!b))
    (h : ∀ b, G.bounded b 3) (a : Bool) (ha : G.top a 3) : False := by
  obtain ⟨b,i,hi,j,hj,h3,h2,hd⟩ := G.pair hf h a ha
  have hp : G.t i ∪ G.t j = G.X := by
    refine eq_of_subset_of_card_le (union_subset (G.sub i) (G.sub j)) ?_
    rw [card_union_of_disjoint hd,G.sizeX,h3,h2]
  have hc := G.row_cost hp hd (fun _ hx _ hy => G.indep hx hy)
    (fun _ hx _ hy => G.indep hx hy)
  obtain ⟨u,hu,he⟩ := G.pair_next hi hj h3 h2 hd hp hc (h _)
  let F : Frame G := ⟨b,G.t i,G.t j,∅,hd,(disjoint_empty_right _),by simpa using hp⟩
  have hy : F.L false = G.L b := rfl
  have H : Triple F (F.L false).card (F.L true).card := by
    refine ⟨rfl,rfl,h3,h2,rfl,hc,?_,?_,?_,?_⟩
    · intro v hv
      rw [F.rank]
      have hl := F.locate hv
      exact h _ v hl
    · rw [F.count_iff]
      refine ⟨i,F.parent false hi,?_⟩
      have ht := F.tag (b := false) hi
      change (decide (i ∈ F.L true)) = false at ht
      simp [Frame.cell,ht,show F.R = G.t i from rfl,show F.S = G.t j from rfl,
        show F.T = ∅ from rfl,h3,disjoint_iff_inter_eq_empty.mp hd]
    · rw [F.count_iff]
      refine ⟨j,F.parent true hj,?_⟩
      simp [Frame.cell,show j ∈ F.L true from hj,show F.R = G.t i from rfl,
        show F.S = G.t j from rfl,show F.T = ∅ from rfl,h2,disjoint_iff_inter_eq_empty.mp hd.symm]
    · rw [F.count_iff]
      refine ⟨u,F.parent true hu,?_⟩
      simp [Frame.cell,show u ∈ F.L true from hu,show F.R = G.t i from rfl,
        show F.S = G.t j from rfl,show F.T = ∅ from rfl,he,h3,disjoint_iff_inter_eq_empty.mp hd]
  have hn : (F.L false).card + (F.L true).card = 17 := F.lengths false
  have hv := G.bounds b
  rw [← hy] at hv
  rcases hv with h8|h9
  · rw [h8,show (F.L true).card = 9 by omega] at H
    exact triple8_done H
  · rw [h9,show (F.L true).card = 8 by omega] at H
    exact triple9_done H

end Board
end Exterior

/-
A row of size four leaves only one possible center of exterior edges.
A single edge is treated separately to exploit both endpoints.
-/

namespace Exterior.Board
open Finset

variable (G : Board)

def Flat : Prop := ∀ x ∈ G.X, G.t x = ∅

lemma star_layout {i x : Point} (hx : x ∈ G.X) (ho : x ∉ G.t i)
    (hu : G.t i ∪ {x} = G.X) :
    G.t x ⊆ G.t i ∧ (∀ y ∈ G.t i, G.t y ⊆ {x}) ∧
      (∑ y ∈ G.t i, (G.t y).card) = (G.t x).card ∧
      (∑ y ∈ G.X, (G.t y).card) = 2*(G.t x).card := by
  have hn : x ∉ G.t x := by rw [← G.ext x x hx,G.loopless]; decide
  have hs : G.t x ⊆ G.t i := by
    intro y hy
    have h := G.sub x hy
    rw [← hu,mem_union,mem_singleton] at h
    exact h.resolve_right (fun e => hn (e ▸ hy))
  have ht (y : Point) (hy : y ∈ G.t i) : G.t y ⊆ {x} := by
    intro z hz
    have h := G.sub y hz
    rw [← hu,mem_union] at h
    exact h.resolve_left (fun h => G.indep hy h hz)
  have he : ∀ y ∈ G.t i, (G.t y).card = if y ∈ G.t x then 1 else 0 := by
    intro y hy
    have hc : x ∈ G.t y ↔ y ∈ G.t x := by
      rw [← G.ext y x hx,← G.ext x y (G.sub i hy),G.symmetric]
    split
    next h =>
      rw [Subset.antisymm (ht y hy) (singleton_subset_iff.mpr (hc.mpr h)),card_singleton]
    next h =>
      rw [card_eq_zero]
      exact eq_empty_of_forall_notMem (fun z hz =>
        h (hc.mp (mem_singleton.mp (ht y hy hz) ▸ hz)))
  have hd : (∑ y ∈ G.t i, (G.t y).card) = (G.t x).card := by
    rw [sum_congr rfl he,← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  refine ⟨hs,ht,hd,?_⟩
  rw [← hu,sum_union (disjoint_singleton_right.mpr ho),hd,sum_singleton]
  omega

lemma single_edge {i x y : Point} {b : Bool} (hi : i ∈ G.L b)
    (hx : x ∈ G.X) (ho : x ∉ G.t i) (hu : G.t i ∪ {x} = G.X)
    (h4 : (G.t i).card = 4) (hy : G.t x = {y}) : False := by
  obtain ⟨hs,ht,_,hc⟩ := G.star_layout hx ho hu
  have hyR : y ∈ G.t i := hs (by simp [hy])
  have hyX := G.sub i hyR
  have hyt : G.t y = {x} := by
    apply Subset.antisymm (ht y hyR)
    rw [singleton_subset_iff,← G.ext y x hx,G.symmetric,G.ext x y hyX,hy]
    exact mem_singleton_self _
  let R := (G.t i).erase y
  have hr : R.card = 3 := by rw [show R = _ from rfl, card_erase_of_mem hyR,h4]
  have hU : R ∪ {y} = G.t i := by rw [union_singleton,insert_erase hyR]
  have hR : ∀ z ∈ R, G.t z = ∅ := by
    intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    refine eq_empty_of_forall_notMem fun w hw => ?_
    have hxz : x ∈ G.t z := mem_singleton.mp (ht z hz hw) ▸ hw
    rw [← G.ext z x hx,G.symmetric,G.ext x z (G.sub i hz),hy,mem_singleton] at hxz
    exact hne hxz
  let F : Frame G := ⟨b,R,{y},{x},disjoint_singleton_right.mpr (notMem_erase _ _),
    disjoint_singleton_right.mpr (by rw [hU]; exact ho),by rw [hU,hu]⟩
  have hz : G.cost (G.t i) = 0 := G.row_cost hu (disjoint_singleton_right.mpr ho)
    (fun _ ha _ hc => G.indep ha hc) (by
      simp only [mem_singleton]
      intro z h1 v h2; subst z; subst v
      rw [← G.ext x x hx,G.loopless]; decide)
  have hz' : G.cost (R ∪ {x}) = 0 := by
    have hU' : R ∪ {x} ∪ {y} = G.X := by rw [union_right_comm,hU,hu]
    have hxy : y ≠ x := fun e => ho (e ▸ hyR)
    apply G.row_cost hU' (disjoint_singleton_right.mpr (by simp [R,hxy]))
    · intro z hz w hw
      rcases mem_union.mp hz with h|h
      · simp [hR z h]
      have he : z = x := mem_singleton.mp h
      rw [he,hy,mem_singleton]
      intro e
      subst w
      simp [R,hxy] at hw
    · simp only [mem_singleton]
      intro z h1 v h2; subst z; subst v
      rw [← G.ext y y hyX,G.loopless]; decide
  have HH : Single F (F.L false).card (F.L true).card := by
    refine ⟨rfl,rfl,hr,hR,⟨y,hyX,rfl,by rw [hyt,card_singleton]⟩,
      ⟨x,hx,rfl,by rw [hy,card_singleton]⟩,?_,?_,?_,hz',?_⟩
    · intro u _
      have hne : y ∈ G.t u → x ∈ G.t u → False := fun h k =>
        G.indep k h (by simp [hy])
      change (G.t u ∩ {y}).card + (G.t u ∩ {x}).card ≤ 1
      by_cases h1 : y ∈ G.t u <;> by_cases h2 : x ∈ G.t u
      · exact (hne h1 h2).elim
      all_goals simp [inter_comm (G.t u),singleton_inter_of_mem,singleton_inter_of_notMem,h1,h2]
    · rw [F.count_iff]
      refine ⟨i,F.parent false hi,?_⟩
      have ht' := F.tag (b := false) hi
      change (decide (i ∈ F.L true)) = false at ht'
      have hs' : G.t i ∩ R = R := inter_eq_right.mpr (erase_subset _ _)
      have hj : G.t i ∩ {y} = {y} := inter_eq_right.mpr (singleton_subset_iff.mpr hyR)
      have hk : G.t i ∩ {x} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr ho)
      simp [Frame.cell,ht',show F.R = R from rfl,show F.S = {y} from rfl,show F.T = {x} from rfl,
        hs',hj,hk,hr]
    · change G.cost (R ∪ {y}) = 0; rwa [hU]
    · rw [hy,card_singleton] at hc; exact hc.le
  have hn : (F.L false).card + (F.L true).card = 17 := F.lengths false
  have hv : (F.L false).card = 8 ∨ (F.L false).card = 9 := G.bounds b
  rcases hv with h8|h9
  · rw [h8,show (F.L true).card = 9 by omega] at HH
    exact one8_done HH
  · rw [h9,show (F.L true).card = 8 by omega] at HH
    exact one9_done HH

end Exterior.Board

namespace Exterior.Board
open Finset
variable (G : Board)

lemma four_case {b : Bool} {i : Point} (hi : i ∈ G.L b) (h4 : (G.t i).card = 4)
    (h : ∀ i ∈ G.Xᶜ, (G.t i).card ≤ 4) : G.Flat := by
  have h1 : (G.X \ G.t i).card = 1 := by
    rw [card_sdiff_of_subset (G.sub i),G.sizeX,h4]
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  obtain ⟨hxX,ho⟩ := mem_sdiff.mp (show x ∈ G.X \ G.t i by rw [hx]; exact mem_singleton_self _)
  have hu : G.t i ∪ {x} = G.X := by rw [← hx,union_sdiff_of_subset (G.sub i)]
  obtain ⟨hs,ht,he,hc⟩ := G.star_layout hxX ho hu
  by_cases hz : (G.t x).card = 0
  · intro y hy
    have hh : (G.t y).card ≤ ∑ v ∈ G.X, (G.t v).card :=
      single_le_sum (f := fun v => (G.t v).card) (fun _ _ => Nat.zero_le _) hy
    rw [hc,hz] at hh
    exact card_eq_zero.mp (by omega)
  by_cases ho' : (G.t x).card = 1
  · obtain ⟨y,hy⟩ := card_eq_one.mp ho'
    exact (G.single_edge hi hxX ho hu h4 hy).elim
  let F : Frame G := ⟨b,G.t i,{x},∅,disjoint_singleton_right.mpr ho,
    disjoint_empty_right _,by rw [union_empty,hu]⟩
  have cost : G.cost (G.t i) = 0 :=
    G.row_cost hu (disjoint_singleton_right.mpr ho) (fun _ hi _ hj => G.indep hi hj)
      (by
        simp only [mem_singleton]
        intro z h1 v h2; subst z; subst v
        rw [← G.ext x x hxX,G.loopless]; decide)
  have H : Star F (G.t x).card (F.L false).card (F.L true).card := by
    refine ⟨rfl,rfl,h4,⟨x,hxX,rfl,rfl⟩,rfl,cost,hc.le,he,?_,?_,?_⟩
    · intro u hu; rw [F.rank]; exact h u hu
    · intro u _ hu'
      have hx' : x ∈ G.t u := by
        change (G.t u ∩ {x}).card = 1 at hu'
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.t u ∩ {x}).card by omega)
        obtain ⟨hh,hh'⟩ := mem_inter.mp ha
        exact mem_singleton.mp hh' ▸ hh
      have hd : Disjoint (G.t u ∩ G.t i) (G.t x) := by
        exact disjoint_left.mpr fun v hv => G.indep hx' (mem_inter.mp hv).1
      change (G.t u ∩ G.t i).card + (G.t x).card ≤ _
      rw [← card_union_of_disjoint hd,← h4]
      exact card_le_card (union_subset inter_subset_right hs)
    · rw [F.count_iff]
      refine ⟨i,F.parent false hi,?_⟩
      have ht' := F.tag (b := false) hi
      change decide (i ∈ F.L true) = false at ht'
      have hk : G.t i ∩ {x} = ∅ := disjoint_iff_inter_eq_empty.mp (disjoint_singleton_right.mpr ho)
      simp [Frame.cell,ht',show F.R = G.t i from rfl,show F.S = {x} from rfl,
        show F.T = ∅ from rfl,h4,hk]
  have hn : (F.L false).card + (F.L true).card = 17 := F.lengths false
  have hv : (F.L false).card = 8 ∨ (F.L false).card = 9 := G.bounds b
  have hx4 := (card_le_card hs).trans h4.le
  have HA : (G.t x).card = 2 ∨ (G.t x).card = 3 ∨ (G.t x).card = 4 := by omega
  exfalso
  rcases hv with h8|h9
  · rw [h8,show (F.L true).card = 9 by omega] at H
    rcases HA with ht|ht|ht <;> rw [ht] at H
    · exact star28_done H
    · exact star38_done H
    · exact star48_done H
  · rw [h9,show (F.L true).card = 8 by omega] at H
    rcases HA with ht|ht|ht <;> rw [ht] at H
    · exact star29_done H
    · exact star39_done H
    · exact star49_done H

lemma to_flat (hf : ∃ f : Point → Bool, ∀ x ∈ G.X, ∀ y ∈ G.X, y ∈ G.t x → f x ≠ f y)
    (h : ∃ i ∈ G.Xᶜ, 3 ≤ (G.t i).card) : G.Flat ∧ ∃ i ∈ G.Xᶜ, 4 ≤ (G.t i).card := by
  have hh : ∃ i ∈ G.Xᶜ, 4 ≤ (G.t i).card := by
    by_contra hn
    have hm (i : Point) (hi : i ∈ G.Xᶜ) : (G.t i).card ≤ 3 :=
      Nat.le_of_lt_succ (Nat.lt_of_not_ge fun h => hn ⟨i,hi,h⟩)
    have hb : ∀ b, G.bounded b 3 := fun _ u hu => hm u (mem_compl.mpr (G.out hu))
    obtain ⟨i,hi,ht⟩ := h
    have hx := (hm i hi).antisymm ht
    rw [← G.part false,mem_union] at hi
    rcases hi with h|h
    · exact G.third (fun b => G.both b hf) hb false ⟨i,h,hx⟩
    · exact G.third (fun b => G.both b hf) hb true ⟨i,h,hx⟩
  refine ⟨?_,hh⟩
  by_cases hm : ∀ i ∈ G.Xᶜ, (G.t i).card ≤ 4
  · obtain ⟨i,hi,h4⟩ := hh
    have he := (hm i hi).antisymm h4
    rw [← G.part false,mem_union] at hi
    rcases hi with h|h <;> exact G.four_case h he hm
  push Not at hm
  obtain ⟨i,hi,ht⟩ := hm
  have he : G.t i = G.X := eq_of_subset_of_card_le (G.sub i) (by rw [G.sizeX]; omega)
  intro x hx
  exact eq_empty_of_forall_notMem fun y hy => G.indep
    (show x ∈ G.t i by rwa [he]) (show y ∈ G.t i by rw [he]; exact G.sub x hy) hy

end Exterior.Board

/-
It remains to consider an independent exterior. Each column meets
both sides by maximality. Moving one or two columns in a constant cut
gives lower bounds on their incidence counts.
-/

namespace Exterior.Board
open Finset
variable (G : Board)

def bucket (b : Bool) (n : ℕ) := (G.L b).filter fun i => (G.t i).card = n
def mult (b : Bool) (n : ℕ) := (G.bucket b n).card
def short (b : Bool) (n : ℕ) := (G.L b).filter fun i => (G.t i).card ≤ n

lemma short_zero (b : Bool) : G.short b 0 = G.bucket b 0 := by
  ext i; simp [short,bucket]

lemma short_add (b : Bool) (n : ℕ) :
    (G.short b (n+1)).card = (G.short b n).card + G.mult b (n+1) := by
  have hd : Disjoint (G.short b n) (G.bucket b (n+1)) := by
    rw [disjoint_left]
    intro x hx hy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  rw [mult,← card_union_of_disjoint hd]
  congr 1
  ext u
  simp only [short,bucket,mem_union,mem_filter]
  by_cases h : u ∈ G.L b <;> simp [h]; omega

lemma short_one (b : Bool) : (G.short b 1).card = G.mult b 0 + G.mult b 1 := by
  rw [G.short_add b 0,G.short_zero]; rfl

lemma short_two (b : Bool) : (G.short b 2).card = G.mult b 0 + G.mult b 1 + G.mult b 2 := by
  rw [G.short_add b 1,G.short_one]

lemma flat_cost (h : G.Flat) (Z : Bag) : G.cost Z = 0 := by
  apply G.proper
  intro x hx y hy
  simp [h x hx] at hy

lemma flat_zero (h : G.Flat) : (∑ x ∈ G.X, (G.t x).card) = 0 :=
  sum_eq_zero fun x hx => by simp [h x hx]

lemma flat_sum (h : G.Flat) (b : Bool) (Z : Bag) (hs : Z ⊆ G.X) :
    17 + 7*Z.card ≤ G.mass b + 2*G.tally (!b) Z := by
  have hc := G.basic b (G.X \ Z) 0 (G.flat_cost h _).le
  have he : G.X \ (G.X \ Z) = Z := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h' => by by_contra hn; exact h'.2 ⟨h'.1,hn⟩,
      fun h' => ⟨hs h',fun hn => hn.2 h'⟩⟩
  rw [he] at hc
  have hm : G.tally b (G.X \ Z) + G.tally b Z = G.mass b := by
    unfold tally mass
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hz : G.t i ∩ (G.X \ Z) = G.t i \ Z := by
      ext x; simp only [mem_sdiff,mem_inter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,G.sub i h.1,h.2⟩⟩
    rw [hz,card_sdiff_add_card_inter]
  have hn : 7*Z.card ≤ G.tally b Z + G.tally (!b) Z := by
    rw [G.tally_eq,G.tally_eq,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ Z, 7 := by simp [Nat.mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => ?_
        have hd : 7 ≤ G.deg i := G.minD _
        rw [G.deg_x b (hs hi),h i (hs hi),card_empty,add_zero] at hd
        exact hd
  omega

lemma flat_column (h : G.Flat) (b : Bool) {x : Point} (hx : x ∈ G.X) :
    24 ≤ G.mass b + 2*G.nt (!b) x := by
  have hr := G.flat_sum h b {x} (singleton_subset_iff.mpr hx)
  rw [G.tally_eq,sum_singleton,card_singleton] at hr
  exact hr

lemma flat_row (h : G.Flat) {b : Bool} {i : Point} (hi : i ∈ G.L b)
    (hp : 0 < (G.t i).card) :
    24 + 2*G.deg i ≤ G.mass b + 2*((G.L (!b)).card+(G.t i).card) := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have ha := G.flat_column h b (G.sub i hx)
  have hd := G.degree_touch hi hx
  omega

def crew (b : Bool) (i : Point) := (G.L (!b)).filter fun j => G.e i j = true

lemma crew_size {b : Bool} {i : Point} (hi : i ∈ G.L b) :
    7 ≤ (G.crew b i).card + (G.t i).card := by
  have hd : 7 ≤ G.deg i := G.minD i
  rw [G.deg_row hi] at hd
  exact hd

lemma crew_subset {b : Bool} {i : Point} (hi : i ∈ G.L b) (n : ℕ)
    (h : 5 ≤ (G.t i).card + n) : G.crew b i ⊆ G.short (!b) n := by
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have hd := (G.cross _ i hi j hj).mp he
  have hu := card_le_card (union_subset (G.sub i) (G.sub j))
  rw [card_union_of_disjoint hd,G.sizeX] at hu
  exact mem_filter.mpr ⟨hj,by omega⟩

lemma crew_both {b : Bool} {i j : Point} (hi : i ∈ G.L b) (hj : j ∈ G.L b)
    (n : ℕ) (h : 5 ≤ (G.t i ∪ G.t j).card + n) :
    G.crew b i ∩ G.crew b j ⊆ G.short (!b) n := by
  intro x hx
  obtain ⟨hu,hv⟩ := mem_inter.mp hx
  obtain ⟨hx,he⟩ := mem_filter.mp hu
  have hd := disjoint_union_left.mpr
    ⟨(G.cross b i hi x hx).mp he,(G.cross b j hj x hx).mp (mem_filter.mp hv).2⟩
  have hc := card_le_card (union_subset (union_subset (G.sub i) (G.sub j)) (G.sub x))
  rw [card_union_of_disjoint hd,G.sizeX] at hc
  exact mem_filter.mpr ⟨hx,by omega⟩

lemma crew_pair {b : Bool} {i j : Point} (hi : i ∈ G.L b) (hj : j ∈ G.L b)
    (n m : ℕ) (ha : 5 ≤ (G.t i).card + n) (hb : 5 ≤ (G.t j).card + n)
    (hu : 5 ≤ (G.t i ∪ G.t j).card + m) :
    14 ≤ (G.short (!b) n).card + (G.short (!b) m).card + (G.t i).card + (G.t j).card := by
  have he := Nat.add_le_add (card_le_card
    (union_subset (G.crew_subset hi n ha) (G.crew_subset hj n hb)))
    (card_le_card (G.crew_both hi hj m hu))
  rw [card_union_add_card_inter] at he
  have hi' := G.crew_size hi
  have hj' := G.crew_size hj
  omega

lemma threes (b : Bool) (hb : ∀ i ∈ G.L (!b), (G.t i).card = 0 ∨ (G.t i).card = 3) :
    8 ≤ 2*G.mult b 0 + 2*G.mult b 1 + G.mult b 2 := by
  have he (x : Point) (hx : x ∈ G.X) :
      ∃ i ∈ G.L (!b), (G.t i).card = 3 ∧ x ∈ G.t i := by
    obtain ⟨i,hi⟩ := card_pos.mp (G.pos (!b) hx)
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    exact ⟨i,hi,(hb i hi).resolve_left (Nat.ne_of_gt (card_pos.mpr ⟨x,hx⟩)),hx⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < G.X.card by rw [G.sizeX]; decide)
  obtain ⟨i,hi,h3,_⟩ := he x hx
  have hp : 0 < (G.X \ G.t i).card := by
    rw [card_sdiff_of_subset (G.sub i),G.sizeX,h3]; decide
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨hy,hno⟩ := mem_sdiff.mp hy
  obtain ⟨j,hj,hj3,hyj⟩ := he y hy
  have hu : (G.t i).card < (G.t i ∪ G.t j).card :=
    card_lt_card ⟨subset_union_left,fun h => hno (h (mem_union_right _ hyj))⟩
  have hh := G.crew_pair hi hj 2 1 (by omega) (by omega) (by omega)
  rw [Bool.not_not,G.short_one,G.short_two] at hh
  omega

end Exterior.Board

/-
The column omitted by a row of size four has a singleton witness on
the opposite side. A second row hitting that column either uses all five,
forces two distinct singleton witnesses, or has size three. In the last
case the union and intersection of two neighbourhoods constrain the
number of opposite rows of size at most two.
-/

namespace Exterior.Board
open Finset
variable (G : Board)

lemma missing_four (h : G.Flat) {b : Bool} {i : Point} (hi : i ∈ G.L b)
    (h4 : (G.t i).card = 4) :
    ∃ x ∈ G.X, x ∉ G.t i ∧ G.nt b x + 6 ≤ (G.L b).card ∧ 1 ≤ G.mult (!b) 1 := by
  have h1 : (G.X \ G.t i).card = 1 := by
    rw [card_sdiff_of_subset (G.sub i),G.sizeX,h4]
  obtain ⟨x,hx⟩ := card_eq_one.mp h1
  obtain ⟨hxX,ho⟩ := mem_sdiff.mp (show x ∈ G.X \ G.t i by rw [hx]; exact mem_singleton_self _)
  obtain ⟨j,hj,hxj,hd⟩ := G.missing hi hxX ho (by simp [h x hxX])
  have he : (G.t j).card = 1 := by
    have hu := card_le_card (union_subset (G.sub i) (G.sub j))
    rw [card_union_of_disjoint hd,G.sizeX] at hu
    have hp : 0 < (G.t j).card := card_pos.mpr ⟨x,hxj⟩
    omega
  have hc := G.degree_touch hj hxj
  rw [Bool.not_not,he] at hc
  have hm : 7 ≤ G.deg j := G.minD j
  exact ⟨x,hxX,ho,by omega,card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩⟩⟩

lemma two_columns (h : G.Flat) (b : Bool) {x y : Point} (hx : x ∈ G.X)
    (hy : y ∈ G.X) (hne : x ≠ y)
    (ha : G.nt b x + 6 ≤ (G.L b).card) (hb : G.nt b y + 6 ≤ (G.L b).card) :
    55 ≤ G.mass (!b) + 4*(G.L b).card := by
  have hs : ({x,y} : Bag) ⊆ G.X := by
    rw [insert_subset_iff,singleton_subset_iff]; exact ⟨hx,hy⟩
  have he := G.flat_sum h (!b) {x,y} hs
  rw [Bool.not_not,G.tally_eq,sum_insert (by simpa using hne),sum_singleton,
    card_insert_of_notMem (by simpa using hne),card_singleton] at he
  omega

lemma omission (h : G.Flat) {b : Bool} {i : Point} (hi : i ∈ G.L b)
    (h4 : (G.t i).card = 4) :
    7 ≤ 2*G.mult (!b) 0 + G.mult (!b) 1 + G.mult (!b) 2 ∨
    (6 ≤ 2*G.mult (!b) 0 + G.mult (!b) 1 ∧ 55 ≤ G.mass (!b) + 4*(G.L b).card) ∨
    (1 ≤ G.mult b 5 ∧ 24 ≤ G.mass (!b) + 2*G.mult b 5) := by
  obtain ⟨x,hx,hno,hm,_⟩ := G.missing_four h hi h4
  by_cases hall : ∀ j ∈ G.L b, x ∈ G.t j → (G.t j).card = 5
  · have ht : G.nt b x ≤ G.mult b 5 := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,hxj⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj,hall j hj hxj⟩
    have he := G.flat_column h (!b) hx
    rw [Bool.not_not] at he
    exact Or.inr (Or.inr ⟨(G.pos b hx).trans ht,by omega⟩)
  push Not at hall
  obtain ⟨j,hj,hxj,hj5⟩ := hall
  have hj3 : 3 ≤ (G.t j).card := by
    have hc := G.degree_touch hj hxj
    have hn : 7 ≤ G.deg j := G.minD j
    have he : 7 ≤ G.deg x := G.minD x
    rw [G.deg_x b hx,h x hx,card_empty] at he
    have := G.sides b
    omega
  have hj4 := card_le_card (G.sub j)
  rw [G.sizeX] at hj4
  have hu : 5 ≤ (G.t i ∪ G.t j).card := by
    have hp := card_lt_card (show G.t i ⊂ G.t i ∪ G.t j from
      ⟨subset_union_left, fun h' => hno (h' (mem_union_right _ hxj))⟩)
    omega
  by_cases hje : (G.t j).card = 4
  · obtain ⟨y,hy,hyo,ht,_⟩ := G.missing_four h hj hje
    have hxy : x ≠ y := fun e => hyo (e ▸ hxj)
    have he := G.crew_pair hi hj 1 0 (by omega) (by omega) (by omega)
    rw [G.short_one,G.short_zero] at he
    unfold mult at he ⊢
    exact Or.inr (Or.inl ⟨by omega,G.two_columns h b hx hy hxy hm ht⟩)
  have he := G.crew_pair hi hj 2 0 (by omega) (by omega) (by omega)
  rw [G.short_two,G.short_zero] at he
  unfold mult at he ⊢
  exact Or.inl (by omega)

end Exterior.Board

namespace Exterior
open Finset

def Frame.a {G : Board} (F : Frame G) (b : Bool) := if b then !F.side else F.side

def units (b : Bool) (n : ℕ) := Frame.pick b (fun c => if c.rank = n then 1 else 0)
def volume (b : Bool) := Frame.pick b Cell.rank
def globalTop := Frame.pick false (fun c => if 4 ≤ c.rank then 1 else 0)

def FlatBasis (p q : ℕ) :=
  [ceilSide false p,floorSide false p,pop ⟨false,0,0,0⟩,
   ceilSide true q,floorSide true q,pop ⟨true,0,0,0⟩,
   lower (volume false) 17,lower (volume true) 17,lower Cell.rank 35,lower globalTop 1]

structure Bare {G : Board} (F : Frame G) (p q : ℕ) : Prop where
  pc : (F.L false).card = p
  qc : (F.L true).card = q
  r : F.R = G.X
  s : F.S = ∅
  t : F.T = ∅
  flat : G.Flat
  top : ∃ i ∈ F.L false, 4 ≤ (G.t i).card

namespace Frame
variable {G : Board} (F : Frame G)

lemma sum_units (b : Bool) (n : ℕ) : F.sum (units b n) = G.mult (F.a b) n := by
  rw [units,F.sum_side,Board.mult,Board.bucket,card_filter]
  exact sum_congr rfl fun i _ => by rw [← F.rank]

lemma sum_volume (b : Bool) : F.sum (volume b) = G.mass (F.a b) := by
  rw [volume,F.sum_side]
  exact sum_congr rfl fun i _ => F.rank i

lemma sum_plus (u v : Cell → ℕ) :
    F.sum (fun c => u c + v c) = F.sum u + F.sum v := sum_add_distrib

lemma sum_scale (n : ℕ) (u : Cell → ℕ) :
    F.sum (fun c => n * u c) = n * F.sum u := (mul_sum _ _ _).symm

lemma a_flip (b : Bool) : F.a (!b) = !F.a b := by cases b <;> simp [a]

lemma terms (b : Bool) (n : ℕ) :
    F.sum (units b n) > 0 ↔ ∃ i ∈ F.L b, (G.t i).card = n := by
  rw [F.sum_units,Board.mult,Board.bucket,gt_iff_lt,card_pos]
  simp only [Finset.Nonempty,mem_filter]
  rfl

end Frame

namespace Bare
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma basis (H : Bare F p q) : ∀ a ∈ FlatBasis p q, F.Real a := by
  have ht : F.Real (lower globalTop 1) := by
    rw [F.down,globalTop,F.sum_side,← card_filter]
    obtain ⟨i,hi,h4⟩ := H.top
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by rw [F.rank]; exact h4⟩⟩
  rw [← H.pc,← H.qc]
  have hz := (G.flat_zero H.flat).le
  simp only [FlatBasis,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨F.size_up false,F.size_low false,F.empty false,F.size_up true,F.size_low true,F.empty true,
    F.total_valid false 0 hz,F.total_valid true 0 hz,F.lower_rank 0 hz,ht⟩

lemma degree (H : Bare F p q) (x : Cell) : F.Accept (localDegree 5 0 0 x) := by
  have he := F.local_degree x
  rwa [H.r,H.s,H.t,G.sizeX,card_empty] at he

lemma allCap (H : Bare F p q) (cs : List Cell) : F.Accept (capAll 5 0 0 0 cs) := by
  have he := F.cap cs 0 (G.flat_zero H.flat).le
  rwa [H.r,H.s,H.t,G.sizeX,card_empty] at he

lemma size (H : Bare F p q) (b : Bool) :
    (G.L (F.a b)).card = (if b then q else p) := by
  change (F.L b).card = _
  cases b <;> simp [H.pc,H.qc]

lemma opp (H : Bare F p q) (b : Bool) :
    (G.L (!F.a b)).card = (if b then p else q) := by
  rw [← F.a_flip,H.size]
  cases b <;> rfl

lemma atRank (H : Bare F p q) (b : Bool) (n : ℕ) (hn : 0 < n) :
    F.Accept [upper (units b n) 0,lower (volume b) (24-2*((if b then p else q)+n-7))] :=
    by
  by_cases hz : F.sum (units b n) = 0
  · exact ⟨_,List.mem_cons_self,(F.up _ _).mpr hz.le⟩
  obtain ⟨i,hi,he⟩ := (F.terms b n).mp (Nat.pos_of_ne_zero hz)
  have hh := G.flat_row H.flat (b := F.a b) hi (he.symm ▸ hn)
  rw [H.opp b,he] at hh
  have hm : 7 ≤ G.deg i := G.minD i
  refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(F.down _ _).mpr ?_⟩
  rw [F.sum_volume]
  omega

lemma hasOne (H : Bare F p q) (b : Bool) :
    F.Accept [upper (units b 4) 0,lower (units (!b) 1) 1] := by
  by_cases hz : F.sum (units b 4) = 0
  · exact ⟨_,List.mem_cons_self,(F.up _ _).mpr hz.le⟩
  obtain ⟨i,hi,he⟩ := (F.terms b 4).mp (Nat.pos_of_ne_zero hz)
  obtain ⟨_,_,_,_,hc⟩ := G.missing_four H.flat (b := F.a b) hi he
  refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,(F.down _ _).mpr ?_⟩
  rwa [F.sum_units,F.a_flip]

end Bare
end Exterior

namespace Exterior
open Finset

def threeOr (b : Bool) :=
  [lower (fun x => units (!b) 1 x + units (!b) 2 x + units (!b) 4 x + units (!b) 5 x) 1,
   lower (fun x => 2*units b 0 x + 2*units b 1 x + units b 2 x) 8]

def absent (b : Bool) (p : ℕ) (k m : Bool) :=
  [upper (units b 4) 0,
   lower (fun x => 2*units (!b) 0 x + units (!b) 1 x + units (!b) 2 x) 7,
   if k then lower (volume (!b)) (55-4*p)
   else lower (fun x => 2*units (!b) 0 x + units (!b) 1 x) 6,
   if m then lower (fun x => volume (!b) x + 2*units b 5 x) 24
   else lower (units b 5) 1]

lemma fires_or {G : Board} {F : Frame G} {a : Term Cell} {L : List (Term Cell)} :
    F.Accept (a::L) ↔ F.Real a ∨ F.Accept L := by
  simp [Frame.Accept,Frame.Real,Fires]

lemma fires_one {G : Board} {F : Frame G} {a : Term Cell} :
    F.Accept [a] ↔ F.Real a := by simp [Frame.Accept,Frame.Real,Fires]

namespace Bare
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma only_three (_H : Bare F p q) (b : Bool) : F.Accept (threeOr b) := by
  rw [threeOr,fires_or,fires_one,F.down,F.down]
  simp only [F.sum_plus,F.sum_scale]
  by_cases hc : F.sum (units (!b) 1) + F.sum (units (!b) 2) + F.sum (units (!b) 4) +
      F.sum (units (!b) 5) ≥ 1
  · exact Or.inl hc
  right
  simp only [F.sum_units]
  apply G.threes (F.a b)
  rw [← F.a_flip]
  intro i hi
  have he : (G.t i).card ≤ 5 := (card_le_card (G.sub i)).trans G.sizeX.le
  have hn (n : ℕ) (e : (G.t i).card = n) : 0 < F.sum (units (!b) n) :=
    (F.terms _ _).mpr ⟨i,hi,e⟩
  by_contra! h
  rcases (show (G.t i).card = 1 ∨ (G.t i).card = 2 ∨ (G.t i).card = 4 ∨
    (G.t i).card = 5 by omega) with e|e|e|e <;> have := hn _ e <;> omega

lemma omitted (H : Bare F p q) (b k m : Bool) : F.Accept (absent b (if b then q else p) k m) := by
  rw [absent,fires_or,fires_or,fires_or,fires_one,F.up,F.down]
  by_cases hz : F.sum (units b 4) = 0
  · exact Or.inl hz.le
  obtain ⟨i,hi,he⟩ := (F.terms b 4).mp (Nat.pos_of_ne_zero hz)
  have hh := G.omission H.flat (b := F.a b) hi he
  rw [H.size b] at hh
  right
  rcases hh with h1|h2|h3
  · left
    simpa only [F.sum_plus,F.sum_scale,F.sum_units,F.a_flip] using h1
  · right; left
    cases k
    · simpa only [Bool.false_eq_true,if_false,F.down,F.sum_plus,F.sum_scale,F.sum_units,
        F.a_flip] using h2.1
    · simp only [if_true,F.down,F.sum_volume,F.a_flip]
      omega
  · right; right
    cases m
    · simpa only [Bool.false_eq_true,if_false,F.down,F.sum_units] using h3.1
    · simpa only [if_true,F.down,F.sum_plus,F.sum_scale,F.sum_units,F.sum_volume,
        F.a_flip] using h3.2

end Bare
end Exterior

namespace Exterior
open Finset

def move (b f g : Bool) (z : ℕ) : Paint :=
  ⟨b,true,fun x => decide (x.b = b ∧ ¬(f = true ∧ x.rank = 5) ∧ ¬(g = true ∧ x.rank = 4)),
    fun x => if f = true ∧ x.rank = 5 then z else if g = true ∧ x.rank = 4 then 3 else 0⟩

def moveRule (b f g : Bool) (z : ℕ) : List (Term Cell) :=
  (if f then [lower (units (!b) 0) (z+1)] else []) ++
  (if g then [lower (fun c => units (!b) 0 c + units (!b) 1 c) 4] else []) ++
  [lower (move b f g z).fee 17]

namespace Bare
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma move_bound (H : Bare F p q) (b f g : Bool) (z : ℕ)
    (hf : f = true → G.mult (!F.a b) 0 ≤ z)
    (hg : g = true → (G.short (!F.a b) 1).card ≤ 3) :
    F.Real (lower (move b f g z).fee 17) := by
  apply F.charge_bound _ 0 (G.flat_cost H.flat _).le
  intro i hi
  have he (n : ℕ) (hn : 5 ≤ (F.cell i).rank + n) :
      F.mates (move b f g z) i ≤ (G.short (!F.a b) n).card := by
    apply card_le_card
    intro j hj
    obtain ⟨hj,hij,_⟩ := mem_filter.mp hj
    change j ∈ F.L (!b) at hj
    rw [F.opp] at hj
    rw [F.rank] at hn
    exact G.crew_subset (b := F.a b) (i := i) hi n hn (mem_filter.mpr ⟨hj,hij⟩)
  by_cases h5 : f = true ∧ (F.cell i).rank = 5
  · have hh := he 0 (by omega)
    rw [G.short_zero] at hh
    exact (hh.trans (hf h5.1)).trans (by simp [move,h5])
  by_cases h4 : g = true ∧ (F.cell i).rank = 4
  · have hh := he 1 (by omega)
    exact (hh.trans (hg h4.1)).trans (by simp [move,h4])
  have hn : F.mates (move b f g z) i = 0 := by
    rw [Frame.mates,card_eq_zero,filter_eq_empty_iff]
    intro j hj
    change j ∈ F.L (!b) at hj
    change i ∈ F.L b at hi
    simp only [move,F.tag hi,F.tag hj,h5,h4]
    cases b <;> simp
  rw [hn]
  exact Nat.zero_le _

lemma move_valid (H : Bare F p q) (b f g : Bool) (z : ℕ) :
    F.Accept (moveRule b f g z) := by
  by_cases hf : f = true ∧ z+1 ≤ F.sum (units (!b) 0)
  · rw [moveRule,hf.1,if_pos rfl,List.singleton_append,List.cons_append,fires_or]
    exact Or.inl ((F.down _ _).mpr hf.2)
  by_cases hg : g = true ∧ 4 ≤ F.sum (fun x => units (!b) 0 x + units (!b) 1 x)
  · refine ⟨_,?_,(F.down _ _).mpr hg.2⟩
    rw [moveRule,hg.1]
    simp
  have ha := H.move_bound b f g z (by
    intro he
    rw [F.sum_units,F.a_flip] at hf
    exact Nat.le_of_not_lt (fun h => hf ⟨he,h⟩)) (by
    intro he
    rw [F.sum_plus,F.sum_units,F.sum_units,F.a_flip] at hg
    rw [G.short_one]
    exact Nat.le_of_not_lt (fun h => hg ⟨he,h⟩))
  exact ⟨_,List.mem_append_right _ List.mem_cons_self,ha⟩

end Bare
end Exterior

namespace Exterior
open Finset

def lastCap : List (Term Cell) :=
  [shortfall 0 [⟨true,3,0,0⟩,⟨true,2,0,0⟩,⟨false,5,0,0⟩],
   many 5 0 0 ⟨true,3,0,0⟩,lower (volume true) 20,many 5 0 0 ⟨false,5,0,0⟩]

namespace Bare
variable {G : Board} {F : Frame G}

lemma last_cap (H : Bare F 8 9) : F.Accept lastCap := by
  rw [lastCap,fires_or]
  by_cases h : F.Accept [many 5 0 0 ⟨true,3,0,0⟩,
      lower (volume true) 20,many 5 0 0 ⟨false,5,0,0⟩]
  · exact Or.inr h
  left
  have hx : ¬ F.Accept ([⟨true,3,0,0⟩,⟨false,5,0,0⟩].map
      (many F.R.card F.S.card F.T.card)) := by
    rw [H.r,G.sizeX,H.s,H.t,card_empty]
    simp only [List.map_cons,List.map_nil,fires_or] at h ⊢
    exact fun t => h (t.imp_right Or.inr)
  have hy := F.high _ hx
  have hn : ¬ F.Real (lower (volume true) 20) := by
    intro hg
    exact h ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,hg⟩
  rw [F.down,F.sum_volume] at hn
  apply F.budget _ 0 (G.flat_zero H.flat).le
  intro i hi hmem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with he|he|he
  · exact hy i hi (by simp [he])
  · have hi' : i ∈ G.L (F.a true) := by
      have hh := F.locate hi; rw [he] at hh; exact hh
    have hr : (G.t i).card = 2 := by rw [← F.rank,he]; rfl
    have hb := G.flat_row H.flat hi' (by omega)
    rw [H.opp true,hr] at hb
    simp only [if_true] at hb
    omega
  exact hy i hi (by simp [he])

end Bare
end Exterior

/-
Color the empty rows with the exterior. For a positive row, lower
bounds on the number of contacts with any one of its columns can now
reduce its allowance for neighbours of the same color.
-/

namespace Exterior
open Finset

structure Limit where
  key : Cell
  bound : ℕ
  how : ℕ

def priceAt (q : ℕ) (xs : List Limit) (x : Cell) : ℕ :=
  match xs.find? (fun v => decide (v.key = x)) with
  | some z => z.bound
  | none => q

def voidPrice (b : Bool) (q : ℕ) (xs : List Limit) : Paint :=
  ⟨b,true,fun x => decide (x.rank = 0),priceAt q xs⟩

def bill (b : Bool) (q : ℕ) (xs : List Limit) (z : Limit) : Term Cell :=
  let p := voidPrice b q xs
  if z.how = 1 ∧ 0 < z.key.rank then upper (units (!b) 0) (q-z.bound-2)
  else if z.how = 2 ∧ 0 < z.key.rank then
    ⟨fun x => (2:ℤ)*units (!b) 0 x - volume b x,(2:ℤ)*q-26-2*z.bound⟩
  else lower (one (p.contacts 5 0 0 z.key)) (z.bound+1)

def voidRule (b : Bool) (q : ℕ) (xs : List Limit) :=
  xs.map (bill b q xs) ++ [lower (voidPrice b q xs).fee 17]

namespace Bare
variable {G : Board} {F : Frame G} {p q : ℕ}

lemma missing_cost (H : Bare F p q) {b : Bool} {u : Point} (hu : u ∈ F.L b)
    (n : ℕ) (xs : List Limit) (hp : 0 < (F.cell u).rank) :
    F.mates (voidPrice b n xs) u + G.mult (!F.a b) 0 + 1 ≤ (G.L (!F.a b)).card ∧
    2*(F.mates (voidPrice b n xs) u + G.mult (!F.a b) 0) + 24 ≤
      2*(G.L (!F.a b)).card + G.mass (F.a b) := by
  let A := (F.L (!b)).filter fun v =>
    G.e u v = true ∧ (voidPrice b n xs).red (F.cell u) = (voidPrice b n xs).red (F.cell v)
  let B := G.bucket (!F.a b) 0
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro v hv hb
    have he := (mem_filter.mp hv).2.2
    have hr := (mem_filter.mp hb).2
    change decide ((F.cell u).rank = 0) = decide ((F.cell v).rank = 0) at he
    apply Nat.ne_of_gt hp
    apply of_decide_eq_true
    rw [he,F.rank,hr]
    rfl
  have hsub : A ∪ B ⊆ G.crew (F.a b) u := by
    apply union_subset
    · intro v hv
      obtain ⟨hv,hij,_⟩ := mem_filter.mp hv
      rw [F.opp] at hv
      exact mem_filter.mpr ⟨hv,hij⟩
    intro v hv
    obtain ⟨hv,h0⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,(G.cross (F.a b) u hu v hv).mpr
      (by rw [card_eq_zero.mp h0]; exact disjoint_empty_right _)⟩
  have hm := card_le_card hsub
  rw [card_union_of_disjoint hd] at hm
  change F.mates (voidPrice b n xs) u + G.mult (!F.a b) 0 ≤
    hits (G.L (!F.a b)) (G.e u) at hm
  rw [F.rank] at hp
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have ht := G.degree_touch (b := F.a b) hu hx
  have hl := G.pos (!F.a b) (G.sub u hx)
  have hc := G.flat_column H.flat (F.a b) (G.sub u hx)
  rw [G.deg_row (b := F.a b) hu] at ht
  omega

lemma void_rule (H : Bare F p q) (b : Bool) (xs : List Limit) :
    F.Accept (voidRule b (if b then p else q) xs) := by
  let n := if b then p else q
  let P := voidPrice b n xs
  by_cases hq : ∀ i ∈ F.L b, F.mates P i ≤ P.quota (F.cell i)
  · have hz := F.charge_bound P 0 (G.flat_cost H.flat _).le hq
    exact ⟨_,List.mem_append_right _ List.mem_cons_self,hz⟩
  push Not at hq
  obtain ⟨i,hi,hn⟩ := hq
  change priceAt n xs (F.cell i) < F.mates P i at hn
  unfold priceAt at hn
  cases e : xs.find? (fun v => decide (v.key = F.cell i)) with
  | none =>
    rw [e] at hn
    have hm : F.mates P i ≤ (F.L (!b)).card := card_filter_le _ _
    have hx : (F.L (!b)).card = n := by rw [F.opp]; exact H.opp b
    change n < F.mates P i at hn
    exact (not_lt.mpr (hm.trans hx.le) hn).elim
  | some z =>
    rw [e] at hn
    change z.bound < F.mates P i at hn
    have hv := List.find?_some e
    have he : z.key = F.cell i := of_decide_eq_true hv
    have hz : z ∈ xs := List.mem_of_find?_eq_some e
    refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem (f := bill b n xs) hz),?_⟩
    change F.Real (bill b n xs z)
    simp only [bill,he]
    split
    next h =>
      rw [F.up,F.sum_units,F.a_flip]
      have hd := (H.missing_cost hi n xs h.2).1
      rw [H.opp b] at hd
      change F.mates P i + G.mult (!F.a b) 0 + 1 ≤ n at hd
      omega
    split
    next h =>
      have hd := (H.missing_cost hi n xs h.2).2
      rw [H.opp b] at hd
      change 2*(F.mates P i + G.mult (!F.a b) 0) + 24 ≤ 2*n + G.mass (F.a b) at hd
      change (∑ i ∈ G.Xᶜ, ((2:ℤ)*units (!b) 0 (F.cell i) - volume b (F.cell i))) ≤
        (2:ℤ)*n - 26 - 2*z.bound
      rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,← Nat.cast_sum]
      change (2:ℤ)*F.sum (units (!b) 0) - F.sum (volume b) ≤ _
      rw [F.sum_units,F.a_flip,F.sum_volume]
      omega
    rw [F.down,F.one_sum]
    have hc := F.mates_compatible P hi
    rw [H.r,H.s,H.t,G.sizeX,card_empty] at hc
    exact hn.trans_le hc

end Bare
end Exterior

namespace Exterior
def bare8 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,5,0,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,5,0,0⟩], FlatBasis 8 9,
  [moveRule true true false 4,
  [upper (units false 1) 0,lower (volume false) (24-2*(9+1-7))],
  [upper (units true 4) 0,lower (units (!true) 1) 1],
  localDegree 5 0 0 ⟨false,2,0,0⟩,
  moveRule false true false 4,
  moveRule true true false 3,
  localDegree 5 0 0 ⟨true,3,0,0⟩,
  moveRule false false true 0,
  localDegree 5 0 0 ⟨true,2,0,0⟩,
  voidRule false 9 [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩],
  splitCell ⟨true,5,0,0⟩ 4,
  absent false 8 false false,
  moveRule false true false 2,
  localDegree 5 0 0 ⟨false,5,0,0⟩,
  splitCell ⟨false,4,0,0⟩ 4,
  voidRule false 9 [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,2,0⟩],
  moveRule false true false 3,
  splitCell ⟨false,5,0,0⟩ 0,
  voidRule false 9 [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,3,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩],
  splitCell ⟨false,3,0,0⟩ 0,
  voidRule false 9 [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,3,0,0⟩,4,0⟩,⟨⟨false,4,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  moveRule true true false 2,
  [upper (units false 4) 0,lower (units (!false) 1) 1],
  localDegree 5 0 0 ⟨false,3,0,0⟩,
  moveRule false true true 2,
  [upper (units true 1) 0,lower (volume true) (24-2*(8+1-7))],
  [upper (units true 2) 0,lower (volume true) (24-2*(8+2-7))],
  threeOr false,
  localDegree 5 0 0 ⟨true,5,0,0⟩,
  lastCap,
  capAll 5 0 0 0 [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,5,0,0⟩],
  splitCell ⟨true,3,0,0⟩ 3,
  splitCell ⟨false,4,0,0⟩ 3,
  absent false 8 true false,
  voidRule true 8 [⟨⟨true,0,0,0⟩,3,0⟩,⟨⟨true,1,0,0⟩,4,1⟩,⟨⟨true,3,0,0⟩,1,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
  splitCell ⟨true,1,0,0⟩ 2,
  splitCell ⟨true,0,0,0⟩ 1,
  splitCell ⟨true,1,0,0⟩ 3,
  splitCell ⟨true,3,0,0⟩ 2,
  splitCell ⟨true,3,0,0⟩ 1,
  splitCell ⟨true,5,0,0⟩ 2,
  splitCell ⟨true,5,0,0⟩ 1,
  localDegree 5 0 0 ⟨false,4,0,0⟩,
  splitCell ⟨true,5,0,0⟩ 0,
  splitCell ⟨false,2,0,0⟩ 2,
  splitCell ⟨false,2,0,0⟩ 1,
  splitCell ⟨false,0,0,0⟩ 2,
  splitCell ⟨false,4,0,0⟩ 2,
  voidRule false 9 [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,2⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  moveRule true false true 0,
  splitCell ⟨true,4,0,0⟩ 3,
  moveRule true true true 2,
  localDegree 5 0 0 ⟨true,4,0,0⟩,
  absent true 9 false false,
  splitCell ⟨false,1,0,0⟩ 2,
  splitCell ⟨false,5,0,0⟩ 3,
  voidRule false 9 [⟨⟨false,0,0,0⟩,5,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,3,0,0⟩,0,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  voidRule false 9 [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,3,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  splitCell ⟨false,0,0,0⟩ 1,
  splitCell ⟨false,1,0,0⟩ 3,
  splitCell ⟨false,2,0,0⟩ 0,
  splitCell ⟨true,3,0,0⟩ 0,
  absent true 9 true true,
  splitCell ⟨false,1,0,0⟩ 1,
  localDegree 5 0 0 ⟨false,1,0,0⟩,
  splitCell ⟨true,1,0,0⟩ 1,
  splitCell ⟨true,0,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 1,
  absent true 9 true false,
  splitCell ⟨true,4,0,0⟩ 4,
  voidRule false 9 [⟨⟨false,0,0,0⟩,3,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,4,0,0⟩,1,0⟩,⟨⟨false,5,0,0⟩,1,0⟩],
  splitCell ⟨false,5,0,0⟩ 1,
  localDegree 5 0 0 ⟨true,1,0,0⟩,
  absent false 8 true true,
  splitCell ⟨true,4,0,0⟩ 5]⟩
def bare8Proof : ℕ := 0x8000a10089008704018200840229020000940090060080008b0200028001c40031001000326010c018a0194021907008200800092030003800800091020002800334000118003f400182012205a40a010b00010f010b0700078001340002a40003400080010001801000107008b01050081011d01030700078010c008401820225020005008000870200028001c4000a10080008900870400830085008003008000ab008500910401af009601800083012305008000910200028001c40000ac001740008000a80082008e04000480080008a02000280018400180009401ad008b00820500800091020002800344000820085008601290084008006009200800200028000d40000bc008000890200028001840001d0004640003cc00064000800083008f0300038008e00800200028003340004d000034000544003f4001170080018701a4008a0500a60082008400800400048008f0080020002800334002000094018202290087008406008b00800200028001c4000a50080008d008b04018a01a70080011a008d050080009300830300038009200800200028003340000f80003400016c003f40008900a30080008b0401a900800094010201050084018607008b00800200028001c40008000960200028004940001200003400019400134000414002f4001860080011601a300890500a5008c0080008204000480080008e02000280033400089008702000182022801080084070080008a0200028001c4000a40080008a008c04008001a601890119008c050080008300920300038008000910200028003340000f80003400016c003f4000a4008a008c00800400870205018400a601060103008000810800088000340008700800200028001c4000150001340003e00020400051400484000a88000c40010d0008a00800200028004740008a0080020084008f008003000380084009802240100010b05000580088008002000280035400182008900940222020005008b00800200028000d400084010b00a200800103022406008f0080020080008a022a0109011105000580100008800890229009301100600068008d00800200028003540018a008202000225008c05008e00800200028000d40000ac008000820106008304000480103008b008401a400a200800600068004a4000314000840003a8002340004800031400181008e021c008302000500058000c40008f01a80103008000a605008a008500800300038008400800200028001840008900800200028003440008101120084019f010601800600068000c40008001090102008300a0022206021e010300850090020001910600068000c40000fc0031400187030e0217020b010001920324070102008d018000a4009102260600068003140010001860323020a0191030d021607040e0084030204a7040005008e00800201a90080008400940083050005801000092008201a80093008406000680080008c020002800354000164002f40001e80031400028c000340008001000180080008402000280129009201ab00800082009f06008c008600820080040004800064000800083008b030003800800082020002800184001090180011501a200830500058000c4001090107018001a2008800830601ab01000082009200a905008000840200028003440008200a50080030003800970080008100a40400048001840008400800086030181028a00890180010800840600068000640000cc004b4000264001740002f800034000a4008d01a6010500800500800088008303000380080008202000280018400080008c020227009200800106008305000580085009100820226010000900600068008a008002000280035400080008b020086022601040083008001050600068008504250104009002000103010f07000780089008002000280035400018400484000314000c4000438003140009880080008b020002800474000e1c00084001150004140017e0002b400482008f01150623018a060006008c00800200028000d40008901100082008400870080022907010c00860102009901a70090018007009000800200028000d40000cc001c4001820111030a0097048004a5018407008e00800200028000d40000cc0034400095018000850304ad02300102009000ae010e048000880096008603120b008000960200028000d400116008f0082022f010d00800601ad0096009000830102010e01800088023000ae01120b008000960200028000d400010c001c40001a00080009602000280033400031400294001020116008d030f00a1010b04aa0085022d048001840b008000930200028000d400180010e009b010201a9008306009200800200028000d40000bc001c40001f400344000920102030e0085048004a906009200800200028000d40008b008201090112022b00800601a90102008501800092010e06009200800200028000d40000bc001c4000150008000920200028003340002740080008201070083040004800830085008c009901a5012300800700078004a400092000084000bb400234000800085020002800064004810088010e061c018306000600068000c40008200840086010e00880080022707009001a900a7008800800084060080008b0086030003800850080020002800184000108001c4000830100010d00870085009a0226070083010200890096018001a4011707008d00800200028000d40000cc001c4000170003440008b0304018601110600061f04920700078000c400084008002000280006400082020e0091008700a601800113070100032601890310019402190600a600820083009301a80100060006800910080020002800334000138002f40040f008504000b0210a80413070407010d0200030e032401160187019202170800088001c4000890080020002800064000180003c4000800100018008000840200028009f009201ab01030089008006008000870200028008000840200028001840012801aa009100880080009e06008000860200028008000830200028001840000f8001c400082009500800300038000c4000860080008d01a7018705022900940084010700820080060006800800092020002800334001860085008001a6008c0500880228010b01060105008000830082080008800910080020002800334000148004840008a00870181009301a101000600068001c4000330000740008000850200028000640006300080008b020002800474000a8800084000ef40041400182008401080221020005008901000093012100940184010a070080008a0200028000d400106008002010090009e009c0187070007800084000170001c40012200820084008b0080008a06008b00800200028000d40008200870086008b018001a406008000820120011e009300880600068003440000fc002a400080008a0082030003800890080020002800334000284003f400102008d00890180008402220601070180011e00900105009100860700078001c400121008001080089008a009406008d008400800300038008c00800200028003340010000890085011d0090010406000680034400019c003f40008000890090008400870501820084022902000094009006020e018d009700880280010b0600068001c400080010d008f01260099008e06008200800092030003800800091020002800334000108003f4001820a01012205a40b00010f010b0700078001340002d400034000800100018008000890104011d008501060600068008c0080008b010a009601230600a50082008400800400048008e0080020002800334000930200018202280087008406008b018d010c008a009600a402000700078001c40010c0090008b008a00800124010d070126010d0080008e008f009906008300800092030003800910080020002800334000108000340001ac003f40010a008e0089008800800122010b070082009301a80100010500840186070080009702000280049400089018b010a008800a2009402000700078001c40001700003400021400134000524002f40009500800122008a008b010906008b00a40080008204000480080008d020002800334000880200008701820227010b008407018c010b0089009500a30200008a0700078001c40008f010c010b008900800123008a07009800800125008d008e010c06008000830091030003800800090020002800334000108000340001ac003f40008f010c010b00890080008a01230700860205018400a501030080010900810800088000340010800860189009200a0008702000700078001c40001d0001340004f00020400063400484000cc8008a008002000280047400113000084001430000c4001900003d40035d0003240012101000085010a008405018001840105020100970221028b0700078001740010000820107011e00810500058000740008700a80080030088008000a9030102011401ac0086008005008f00800200028001c400080008f020002800344000100000640001640008400091008002008000840083008c01a5050005801a400830082008b00800500058008000850200028000b4000154000740008200a3008003000380080008c02000280033400102010c0084018001a4008506008700800200028001c400080008700a000890401ad008401210180011505008000900200028001c400083008000820300038000840009400800200840086008f008001a805000580085008e008201a7008005000580080009100a00300038000b40001640007400086008e008200a500800084060006800174000800083008e03000380080008d0200028003340003d400034000448003f4000530000e4000944021e00910092010000860500058008000830200028003e400080008b020080009402008e008001080300038008000890200028008900800200028000b40008800800200028003440008201a9011100a700850080060089008002000280034400094008002008e008001080300038008d0080008501070400048008900800200028000b4000880080020002800344000178000640002600008400080008f020080022301030084008b0500058008400800200028008400800200028000b400012400074000534008400800102011e0400048009700880080030003800214001030180019d008f0082010506008d00800201ac00aa00860082008001140600910080020002800344000880080020002800064001ab0113008000a900850082060090008002000280034400080008702000280006400011000084000a000870100008101a2010a0600068000740002e000800082008900a0008405000580099008a008003000380021400080008c02012000860083011e010500800188070007800800223008c00890104008b060080008e02009000830080009b022800840600068008302270082008f0080009a06000680080008c020002800354000174003140010101a0008000840092010800850700078000840002ac0089009800800300038002140003d8003d40007f00042400088400464000a40100008501a6010e008206008b008002000280034400083008701a0008601800108060006800074000800086008403008f00800201a9009300860100011105000580087009200850110010001a80600068008d00800200028003540008b00800200028003440001b80006400082019f00850086018001070600068000740002b0000340010201a1009f0109008005021d01030085008f020000840600068000740000ec003140008000860201aa00a8008001120088008406008f00800200028003440008400800085030003800034000810089010a01a201800500058000740008c008002008e022600800086010305000580086008002000280080008a020002800354000124003140008201a2018000890108010a0184070083018001a30109010b008a06008000950200800106009c0300038008e01050080009b04000480088008a01060200029200a801850700078000b40008e0080020002800344000830180010b008a01a305000580007400024c001740002e0000340008b008002008d0080008501030225050005800850080020002800800089020002800354000124003140004d4000640007f40087009201000093021f0500058008000840200028004540008f000084000e6000414001d6c002b40048200880600010e061c0184060080008e02008400ab01ad00860080011506008c0080020002800344000a001140100008501ac008306008900800200028001c40000bc0008400080008d020002800064000920080020183008000890084010e02a60600068008000840200028008400800200028000b40001340007400035800800084008600a1008900820600068008b009a00800300038002140008d008002011200a801aa008400800082060089008002000280034400080008c020002800064001a2010001040081008c00a00600068000740001a40220008200860092010000880600068008a009900800300038002140002c0002b40020402a40280010600960082060080009402008000860085008a008300a8060006800a7008200800089008400850600068009100a000800300038000b40009300800201a7008b0100008400990103060006800860226010000820088009806000680090009f00800300038000b4000184002b40003340024400303010f04800182009504a30601820092062401180626048006048700930183011906270625030107008000950200840107008003000380094062804800184011a03060182070007800a1009200800300038000b4000164000840002080025400080009602008100800086030003801890095018b0300011b06290600068009300a200800300038000b40008800800200028000640008000930200800093012701060084050005800920626018201880480011803040700078009f009000800300038000b40001840008400035800264000620002440006b40044400084010001aa009e011200820601ab0080008500a9011300830600800087010d0101009901a701a507000780034400010c001c40018500900186011606000624030407000780007400080008402000280006400080008f0200a0011401ac0100008400820601a8008c0100010e008501a60600068001c400088008002000280006400090062401860101060001850600068000740001e400830107008200800400048009b008c00800300038002140002e0000840005a4002340008c00800200840100011501ad00a10082060086010000850300038001c400080008f020002800064000910225008201800081008d00a30700078000740008400890082008b02310080009907009301110090008d012b0180012d0700078001c400080008a0200028003440008400900083008004008700800085030003800034000a80082008e012a0080008d06000680007400014000084000820104022c008600940080060128010c008b012601800088008e0700078001c400010c008000930200028003340008c00800200028000640004a40225008d0100009900980500058008d011f00870084012101000600068003e400077c008e010c008003a6009800a4018707022a009200800086009d0084008207008c0087010000a4009801a6008a0700078001c400011c008000910200028003340008a008002000280006400081008c01200080010400830600068000840002e4009800890080030003800214000b1400274001bb8004340023440042400080008401a400a2010c008206010001a500850099010d0083060083008a01a3010200890095018007009c0080008d0300038002a40000dc001c4000170003440008a0304018601100600061e0185070007800074000800084020002800064000850080008a0301860180009a028e0203010702240700078001740008000890200028000640008b008202000087021f008100860700078000740008700a700800082011101a906008a008002000280034400180008101a3008a0400048000740010400820080008e0226008606008500a501a7010f0083008006008d018001a301010095008a0600068000740000fc001c40001900080008d02000280033400080008602000280006400037c0087009201000093021f050005801a400820100010c0098008406008701020180009401a2008906009b0080008c0300038002a40000cc001c4000800086020002800064001810108049c0480008e0183060006800074000248003e400084400084000b6c004140018001a200820116010a050084010000830300038001c400080008b020080008b0085021f010300840600068008a00840102021e0083008006000680097008000880300038000b40001840007400104018000820223008b0086060088008002032901050180008a02110500058008c0080020002801000124008100a200960185008d07000780035400080008d009c0300038002a40010a00890181008000920120009e07000780007400027c001c4001830200008a022200850501880200010700810090009e009c0700078001c40000fc000840008300860180008b01a90111060080008d02000280034400180008e008901ac011405008000900200028003440008000a000910300038002a40008000870082008104000480017400018400034001800085011001a8008a05010d010000860081008300a2012407000780034400080009902000280040400015000084000880081011f0080009d0089060006800074000800082008a03000380089008002000280033400051c003f4000980021c0090008f01000084050005801000084011600810118008b0600068003e4000d00003d4003c9c003240065f8001140030a00810416040000890500058001540008104110400008303040500058001040018602000212008304000480005400086008002010200800084019f008a050080008402008c01a100890086010005000580083008b0085008001a0050005800800083020002800354000154001c40009600840087010001a2008d060123009c01a500870080009901100700880081010301a1008401000600068000c400090012000800096008701a2008d0700078001740001b0001c400080008e0200028001a40010100840080011a011805000580006400031c0034400081008303970380018905000580010400080008c00820300038001540029100820300068d048e0e23039407008302920395048f0e2409a206800701910082010000a502270098060080008a02008100800200028001c4001070080008603000380082008301800106022800990600068008b0080020002800354000198003c400102020a042504000184040c0213009201a6041702990b0105008000840300038022601000084009000970500058008900800200028003540001c40013400041c003b40004c0003a40008001000180081009d008a019f011c010001090103011009000980080010a009e01a0008b05009d029f0109010d008101000600068001040000ec0080008f02000280039400080009b019d010700880501020499018100840480018b0600068001040000ec0032400080010300870219008a0500058001540008000860200028001a400098000314000fb40016400107021300810180008405000580005400083008002008300920093008004008e01020116021002200100018102220800088001740010100840480049d0400048001040008000830200028009100820080030003800334000850080008803008300800200028001c400082008000850300038001540008500800081030003801020084021d0080008e050005801030080008c019e0085009c06019a0085018000810400048001040000dc003540002b0003140019e01000086008b011100830105070080008a010903008b008a0080030480008a04a201950104031406008600a3008b0080008a00920600068001740000fc00064000160001b4000860080020002800830080020002800334000254003740009000800082030003800154004800b820086048a121c048d06022100920200018404048004a2008c02880400870080020083022601000097008905000580225010000820096008805000580115009601a30180008e008206008200800200028001740000bc0035400181019000a000930089010000a207000780013400028c00374000300001c400200008f021e01810400048001540049e0480008802840401850a900087078904a20100019307008001000180080008f00900300038018701a100850080008f05008101a00084008e0186010001030700078001040000fc00800090020002800384000254003740002c8003640006dc002e400077000314000af8000340018b02170088020004000480005400080010001801a00182008e0080011400850602810184029f008b01000213060006800104000910080009000830400a0008701a20090008301000600a10091008001a3008405008100850092009100800500058001b40000dc0034400017000174000880180019b0101040004800104000258001c400080008d0087030480008d0312010304a001930600880106008001ac009a05008000810200028001c40009700850100009001a9050005800960100008d01a8008f008406000680080008a020002800354000800088020002800344004a0008d048001030400048001040002b000174000344000640008a00800200028008500800200028003340008300890080030091008000900083040180009001a200830116050091008b01100280018501840600068001c40000ec001740008400810100011b01020500058001040001e400064000248003240006ac00034000840080008d03000380015400080008b008203000380005400095019701020085008005009402010100008202960500058001040000dc00314000c2800850080020002800304001d4000164001d9400084002e4c0019400083020b02000300038000440008000820203a500880182008c03800501ad0100008e0082008505008b00800200028001c400080009202000280080008d0200028001840008a0100009001a9010205008700800200028001c40000ac001140010001ae0085008f008205008c00800200028001c400080009302000280080008e0200028001840008b010001aa0091010205008800800200028001c40000ac0011400100008b01280082010305008600800200028001c40000ac001740002ec002f400052c002e4003a2008500890200011603830600068002d40009501800102008b019f010d060080008a0200920080008e03000380080010901a600860092009c0600068008100800200028000b4000800085010801a500a30091009b070080008a0200920080008e0300038008001a6010900860092009c0600068009400800200028000b4000144001740001e8002040010301a4008b0100009801850600068002c400080008e0200028002a4000440000d40004d4002b40011900800088012300820084060088009700850102022501800600068001540011800800122008700a00083060096010101a40180008b0500058001540000ec000d400080008d0200028002a4000810080009000870400048000840002dc0006400080008400870300038000c4000820080008503000380010400080008600a20082040080008702000280006400187008000880105029c0500058051b02800107020401890500058008100800200028000b40008b0080008303008000810200028000d400188029d0089008001060500058029c0087008801800103010506000680080008a0200028000b40020402990085010200800500058000c400024c002040008500800084011a01100098060096008002240089018801020600800082008b0300038000c400080008100870300038008d00930088019d00800500058008b00800200028000b40019a00830100010500900086009807000780029400027c001540019f0200019d00830495030901880700930081008500a100800500058001540008a008201000300af00a100930080008e05010502ab008f020001870500058008f00800200028008000900200028000b40009d00a501a7008b01000112060006800284001a5009d010001a70097050085041c040f0200018200810600068002540000ec0027400030000244002010f180087038001060c8b052207000780023400080010001800a200860080008104000480100019e030b008404a0019606008100800200028001540000bc008e00800200028002240005b4008b009100860080019b050005800810080020002800214001a00200008501a2018b030c04980701000087008101a40089008306000680015400300028f0182021d0108010304150700078000640008a008201000301a5009d01a7010000970502a800a60100008b02130501ae009100a000800093018c060084008001050300038008d00800200028008000970200028000b4000144002640001c80025400024c00244002010f190087010603800c8c052307000780023400080010001801a300860080018100880500058010004a1030c0084019f019706008000810200028001540000bc008f0080020002800224000510008c0085019c0092008301000600068008a0080020002800214000890104008f008001990500058000c400082800204000fd800084001314001f4001780000740008000810200028001940009700820088010001a0010c060082008a01a000890100009601040700990080008e0300038000d40011e008200800120010c050005800174000160001c4004800101049a0083019003040600068000c4000850083019b010000870500058001540010000870089019d008505008500800200a0009e008300820080011a010f070007801200082010e008001a200990600068008000860200a40082009b0083008b00800085008c0800088008a0081009a00840082008000a3008508000880104021001000424008203220121010c018801170a0080008f009a0300038000d400010c001e4000298001d40019c008101030084010000920600068000c40011f0080010b011d00820501800083019b0084010200910600068000c40000ec001740005a0001c400082008300870080040080019d00890087009b05008a010000860088019e05008300800084008100900500058001c40000dc001b4000160001740001d4001a40008240019400116008001180084010e05019a00810106008c00910180060006800154001950089008500810100008b0600068000c40001800006400192008201800088040004800104000d7c00164002120104020000810400048000540008100850180020d04000480004400080008300860088040088008001180116010e05030000810085039a00830500058001540008200860080030080011a0105008a011005008301800081019c04000480015400080008602000280010400012000164000184000c40008700800089030080011900860111011b008b0601800082019d0300038001540000cc0017400086008002000280081008000850300038001840008000870085030119008001170089010f05019b0084008201800400048001540000cc00174000840080020002800104000184001640003800008400080008a008503008000830200028000d400087008000820300038000c4000840081008003000380080008400860195008b050005800800118008700960088010e06019a0081010301800091050005800154001040080008600830195008b0600068000c4000180000b4001190080008900850108010f0603810083049b038004000480015400118008000950129011f009906019d0081030a009f04000106052b0700078001540008001000180091008002000280090009200800300038009000800200028001440008e00800200028000c4000850396012203800394050005800134003840398012400800396050081008002000280080008b008d0300038008b008002000280012400013400114000800088020002800104000800100018008400800200028008400800200028000f400055c000e4000880083010003008100800200028000d40008500800103011904000480084010200800118040004800870085009b0080040094008000830300038000d40018402180200008200890500058000c4000130000b40009500930083008601050100018b0700078000a400034400800102008401930089050005800094000a4000084000dc000074001424000640020002110081030003800054002000084020c03000380004400156000034004b3000024004b8400014002800084028a0300038000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma bare8_ok : bare8.done bare8Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma bare8_done {G : Board} {F : Frame G} (H : Bare F 8 9) : False := by
  refine F.finish bare8 bare8Proof ?_ H.basis ?_ bare8_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.t,G.sizeX,Finset.card_empty] at hcoord
    generalize F.cell i = x at hcoord ⊢
    rcases x with ⟨b,r,j,k⟩
    change r ≤ 5 ∧ j ≤ 0 ∧ k ≤ 0 at hcoord
    have h : ∀ a : Fin 6, ∀ v : Bool, (⟨v,a,0,0⟩ : Cell) ∈ bare8.rows := by decide +kernel
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j; subst k
    exact h ⟨r,by omega⟩ b
  · simp only [bare8,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.move_valid true true false 4,
      H.atRank false 1 (by decide),
      H.hasOne true,
      H.degree ⟨false,2,0,0⟩,
      H.move_valid false true false 4,
      H.move_valid true true false 3,
      H.degree ⟨true,3,0,0⟩,
      H.move_valid false false true 0,
      H.degree ⟨true,2,0,0⟩,
      H.void_rule false [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩],
      F.split_accepted ⟨true,5,0,0⟩ 4,
      H.omitted false false false,
      H.move_valid false true false 2,
      H.degree ⟨false,5,0,0⟩,
      F.split_accepted ⟨false,4,0,0⟩ 4,
      H.void_rule false [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,2,0⟩],
      H.move_valid false true false 3,
      F.split_accepted ⟨false,5,0,0⟩ 0,
      H.void_rule false [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,3,0,0⟩,2,0⟩,⟨⟨false,4,0,0⟩,2,0⟩],
      F.split_accepted ⟨false,3,0,0⟩ 0,
      H.void_rule false [⟨⟨false,0,0,0⟩,2,0⟩,⟨⟨false,3,0,0⟩,4,0⟩,⟨⟨false,4,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      H.move_valid true true false 2,
      H.hasOne false,
      H.degree ⟨false,3,0,0⟩,
      H.move_valid false true true 2,
      H.atRank true 1 (by decide),
      H.atRank true 2 (by decide),
      H.only_three false,
      H.degree ⟨true,5,0,0⟩,
      H.last_cap,
      H.allCap [⟨true,3,0,0⟩,⟨false,3,0,0⟩,⟨false,5,0,0⟩],
      F.split_accepted ⟨true,3,0,0⟩ 3,
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.omitted false true false,
      H.void_rule true [⟨⟨true,0,0,0⟩,3,0⟩,⟨⟨true,1,0,0⟩,4,1⟩,⟨⟨true,3,0,0⟩,1,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨true,1,0,0⟩ 2,
      F.split_accepted ⟨true,0,0,0⟩ 1,
      F.split_accepted ⟨true,1,0,0⟩ 3,
      F.split_accepted ⟨true,3,0,0⟩ 2,
      F.split_accepted ⟨true,3,0,0⟩ 1,
      F.split_accepted ⟨true,5,0,0⟩ 2,
      F.split_accepted ⟨true,5,0,0⟩ 1,
      H.degree ⟨false,4,0,0⟩,
      F.split_accepted ⟨true,5,0,0⟩ 0,
      F.split_accepted ⟨false,2,0,0⟩ 2,
      F.split_accepted ⟨false,2,0,0⟩ 1,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      F.split_accepted ⟨false,4,0,0⟩ 2,
      H.void_rule false [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,2⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      H.move_valid true false true 0,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      H.move_valid true true true 2,
      H.degree ⟨true,4,0,0⟩,
      H.omitted true false false,
      F.split_accepted ⟨false,1,0,0⟩ 2,
      F.split_accepted ⟨false,5,0,0⟩ 3,
      H.void_rule false [⟨⟨false,0,0,0⟩,5,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,3,0,0⟩,0,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      H.void_rule false [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,3,0,0⟩,2,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      F.split_accepted ⟨false,1,0,0⟩ 3,
      F.split_accepted ⟨false,2,0,0⟩ 0,
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.omitted true true true,
      F.split_accepted ⟨false,1,0,0⟩ 1,
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨true,1,0,0⟩ 1,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 1,
      H.omitted true true false,
      F.split_accepted ⟨true,4,0,0⟩ 4,
      H.void_rule false [⟨⟨false,0,0,0⟩,3,0⟩,⟨⟨false,1,0,0⟩,3,2⟩,⟨⟨false,4,0,0⟩,1,0⟩,⟨⟨false,5,0,0⟩,1,0⟩],
      F.split_accepted ⟨false,5,0,0⟩ 1,
      H.degree ⟨true,1,0,0⟩,
      H.omitted false true true,
      F.split_accepted ⟨true,4,0,0⟩ 5⟩
end Exterior

namespace Exterior
def bare9 : Deck :=
  ⟨[⟨false,0,0,0⟩,
  ⟨false,1,0,0⟩,
  ⟨false,2,0,0⟩,
  ⟨false,3,0,0⟩,
  ⟨false,4,0,0⟩,
  ⟨false,5,0,0⟩,
  ⟨true,0,0,0⟩,
  ⟨true,1,0,0⟩,
  ⟨true,2,0,0⟩,
  ⟨true,3,0,0⟩,
  ⟨true,4,0,0⟩,
  ⟨true,5,0,0⟩], FlatBasis 9 8,
  [moveRule false true false 4,
  [upper (units true 1) 0,lower (volume true) (24-2*(9+1-7))],
  [upper (units false 4) 0,lower (units (!false) 1) 1],
  localDegree 5 0 0 ⟨true,2,0,0⟩,
  moveRule true true false 4,
  moveRule false true false 3,
  localDegree 5 0 0 ⟨false,3,0,0⟩,
  moveRule true true false 3,
  localDegree 5 0 0 ⟨true,4,0,0⟩,
  moveRule false true false 2,
  moveRule true true false 2,
  [upper (units true 4) 0,lower (units (!true) 1) 1],
  localDegree 5 0 0 ⟨false,2,0,0⟩,
  splitCell ⟨true,4,0,0⟩ 3,
  voidRule false 8 [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,1⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  splitCell ⟨false,0,0,0⟩ 1,
  splitCell ⟨false,1,0,0⟩ 3,
  voidRule false 8 [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  localDegree 5 0 0 ⟨true,5,0,0⟩,
  moveRule true false true 0,
  absent true 8 false false,
  [upper (units false 1) 0,lower (volume false) (24-2*(8+1-7))],
  localDegree 5 0 0 ⟨true,3,0,0⟩,
  localDegree 5 0 0 ⟨false,5,0,0⟩,
  splitCell ⟨false,5,0,0⟩ 1,
  absent true 8 true false,
  voidRule false 8 [⟨⟨false,0,0,0⟩,3,0⟩,⟨⟨false,1,0,0⟩,4,1⟩,⟨⟨false,3,0,0⟩,1,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
  splitCell ⟨false,2,0,0⟩ 0,
  splitCell ⟨false,3,0,0⟩ 1,
  splitCell ⟨false,5,0,0⟩ 2,
  splitCell ⟨true,0,0,0⟩ 2,
  splitCell ⟨true,4,0,0⟩ 2,
  splitCell ⟨true,2,0,0⟩ 2,
  splitCell ⟨true,5,0,0⟩ 0,
  moveRule true true true 2,
  splitCell ⟨true,3,0,0⟩ 0,
  [upper (units false 2) 0,lower (volume false) (24-2*(8+2-7))],
  voidRule true 9 [⟨⟨true,0,0,0⟩,4,0⟩,⟨⟨true,1,0,0⟩,4,2⟩,⟨⟨true,5,0,0⟩,0,0⟩],
  moveRule false false true 0,
  splitCell ⟨false,4,0,0⟩ 3,
  localDegree 5 0 0 ⟨false,4,0,0⟩,
  moveRule false true true 2,
  absent false 9 false false,
  splitCell ⟨true,1,0,0⟩ 1,
  splitCell ⟨true,1,0,0⟩ 2,
  voidRule true 9 [⟨⟨true,0,0,0⟩,5,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,3,0,0⟩,0,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
  splitCell ⟨true,0,0,0⟩ 1,
  splitCell ⟨true,1,0,0⟩ 3,
  splitCell ⟨true,5,0,0⟩ 3,
  voidRule true 9 [⟨⟨true,0,0,0⟩,4,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,3,0,0⟩,2,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
  splitCell ⟨true,5,0,0⟩ 2,
  splitCell ⟨false,1,0,0⟩ 1,
  absent false 9 true true,
  splitCell ⟨false,0,0,0⟩ 2,
  localDegree 5 0 0 ⟨true,1,0,0⟩,
  splitCell ⟨false,3,0,0⟩ 0,
  splitCell ⟨false,4,0,0⟩ 2,
  splitCell ⟨false,5,0,0⟩ 0,
  splitCell ⟨false,1,0,0⟩ 2,
  splitCell ⟨false,4,0,0⟩ 1,
  splitCell ⟨false,3,0,0⟩ 2,
  absent false 9 true false,
  absent false 9 false true,
  splitCell ⟨true,4,0,0⟩ 4,
  voidRule true 9 [⟨⟨true,0,0,0⟩,3,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,4,0,0⟩,1,0⟩,⟨⟨true,5,0,0⟩,1,0⟩],
  splitCell ⟨true,5,0,0⟩ 1,
  splitCell ⟨false,4,0,0⟩ 5,
  localDegree 5 0 0 ⟨false,1,0,0⟩,
  splitCell ⟨true,2,0,0⟩ 0]⟩
def bare9Proof : ℕ := 0xa100850080008b040180010e008201a9008705008f00800200028001240008500800090030003800a20086008f0080008c05000580080012400820089012200810600068002a40001f80006400088009e008200800400048008a0080020002800294000890085018000840102019f06008c0080020080010a008c030003800a80092008900800082008b0600068008900a100800300038002a40008b00800200800109008b0300038008d011101000227008a0500058008800a000800300038002a4000144001f40008900800201070080008903000380106008200800088040004800860080009e0300038002a40001340003400080008902000280043400182008500950226020005008c00800200028001240008800a001030222010c0080060087008002008a008e0085008901a4008006000680089010d008601000223050005800800084009c0300038002a4000174000c4000208003a40002e000264000784001740010d01840080008601a80500860091008003000380089010d0223009a01000500058030a0080048104a5010300940600068002a40008a00800200028001240008b008200800300038008a0080020002800294000298002b4000adc000d4004810085010b0600061c0500058000a400102008b021d008701800084060080008802008801060080030003802220082010c0100008705000580080009b00850300038002a400081011201030087018001a20600068000a40009d00800109021f01020086060221020001060191009000820600068000a40000fc00264000300001740010700820089010d00800223008a0701910089048e062a019002130202062d020b010404000b018d0088008f009301a900800600068000840008e008b008d008000830500058001640008700920080030003800830224009b0100010e0500058008000880200028003e40002dc0006400180011301a3008100880500058000a40008b008000840300038008a0080020002800294000840080022100980102010b0088070105008c012100930080012306000680006400083009800800300038001740018101080480030f008e049f01840700078000a4000214002840006e4002b4001820091008d02000223010406031002190194020401000329018c07008f01060093018000a30225060006800264000840080020002800034000160001740010001110088018c0082010f0121070327030e019202170100018a060083008000900300038008f0080020002800294000108001f40001ac002b40040c00850410070404000b0210a20701820088088f018b01a5070003140700800087020084032701150103018005000580083032600880114010201800600068009f008000840300038002a4000174001f40040c008504000f0204100b0410a20700078002c40002bc00174001120090020d00890180010200a207010200940084018001a6050100021a0195018d0202032a031107008000850200850117010703290180050005801a8009500960086008a010006000680200009301880090010f01020600068002a40001a4002640002480017400310018c019402190329010006008200800092030003800910080020002800294000108002b4000400001f400183010e010a0b000a02011e05a0070007800234000548000640008d400444000800100018008000840200028010900820080022500a3010706010a00830226009d01080100060081009f00800300038001740000cc002840018001a5011500810400048000a400222009000820080010600840600800084020224009200800108008605000580091022300900083010000850600068009c008100800300038002a400017400174000208008c00800200028002940008000a00127009301a9008d06008000910087030003800860080020002800224000860092008003000380082010e0224009b01000500058008001240090009d01a6008a060080008e0084030003800830080020002800224000108002a4001a40114008101800400048000a40008002230082010d008401070600880222008100830100010600850700078000a400080008402008000820109010f022505008a022400870081010801000600068000a40000ec00900222008f008c010000830600068009b008000810300038002a400020800174000340008b008002000280029400071000414001a701800117008204008300800090030083010001a9008c00a7050080008d012b01290086009b0600068002840000ec0016400082008e00800300038008100800200028002240001f000354000a10080008400820400048008d00800200028002940009200870084022402000182060090018c018000820104010f01aa0701ab0091018001050083011006008700800200028001640000bc0003400224009201800087008400a20600068002640001f4001740008b008c0088009200800500900180010f01aa00820500860080020002800164000910083008003000380090008002000280029400014c000340001d0002b4000860089008a009000800500920084008001a40186010201050700840080020094009301a6008801000500058009302250112008501800088060006800900101008d0189010c02000600068002a40001a40017400094008002000280043400029c00034000320002340007d0001f400080008200ac009c008605009200800200028001240008600930080030003800a5008f0087009200800500058008000810200028002a4001a901190180008200850500830080009203008300a901ab01000095050080008f012d012b0089009d0600068002840000ec0016400082008000900300038008000810200028002240001f000354001000181008c0082010b0188060006800394000308004240008a008200a0008004000480080008c020002800294002000091008d0084018202230601a900820180010e008f018b01040701aa008301050090010f018006008000870200028001640000bc000340022500800182010f008600a306008a0224008801000181008500a20700078000a400010c002640002980017400087008a008b0080009105009100830090008004008800800200028001640018001a8008101180400048000a400083009000800300038008f00800200028002940001b000034000234002b4000800087008f008e008b050107008500a5008000890081018807000780003400080008a0086008e008d050085008002008900870080010a01270500058022600860082011301800110060006800910102008e018a010d02000600068002a40001a400034000228001740009800800200028003640008a009000860080008905008801850103008200800104020600a2080080008402008a0100009101a4010800870105070007800890091042302100104030001030700078008e0101008b0187010a02000600068002a40001d4001740002880003400030c000a40006dc00234000c94000d400125c00414001d9800064002944008800800200028004040036e0000c40041b000334001220120008100800106010806008d02000084018202220500800086020002800174000800086008800a4040085008000830301ac008d011701800084050080009202000280028400080008200830300038000c40022d008801070098020001300082008e0114090093008002000280028400080008800970300038008c008002000280080008f0200028003e40001c80013400180008a01a900820114050080008f02000280028400106012f0097022c01130082008d0200080092008002000280028400096008000870300038008b008002000280080008e0200028003e40001b800134000290001640005c0000640008f008300800300038008e00800200028002940006c400034000738002b40008100088009400930100021d0500058008000830200028003440018502000082008e021f050182020000850091022205008000880201000084010d01aa01a8050094008002009a0080008b03000380080008c0200028009200800200028002a4000900080020002800284000910080020080008a00860300038008900800200028008f00800200028002a4000104000c400028800104001000083010c01a701a905008f0080020080008600950300038008700800200028008d00800200028002a400010400104000188000340008c008002022500800084010300900500058008400800200028008a00800200028002a400012400264000610008b02200097009601000500058008600800200028003d400070c000f40008e00800200940085010001a70112050005801a6008400820080011105000580080008c0200028002a400080008a02000280028400081018001070085008401a40600068001340008000890200800083008d009802220084060006800830221008200970080008c0600068008000870200028002a40001740026400080008702008c008002009200a500800083040004800a400910080008204000480080008a0200028002a40008f00800200850080009500a8008305000580088008002000280080008d0200028002a40008e008002010001120087009401a7008306000680087008002000280080008c0200028002a4000134000d40008e00800200800088008403000380087008002000280080008c0200028002a40008d0080020085009301110086010001a606000680086008002000280080008b0200028002a40001340003400026400234000514003f4000674008a021f0095010000960500058008000850200028003d4000770000c4000b78003a4001334003540013b80039400207028002a1010400900082060128010b0081008001090126010607012f0112012d01100104010d022c008000a3010600970b0080008701050096022b05000580080008702000280080008d0200028003e40008600800200028001740008b008002000280006400025c022300990100008e009a05000580086008002000280034400103008a0180009401a501020601a401a60100008b01030095060080008a020229009f008000830094008506000680228009f009e010000930500058008b00800200028002a400080008b020002800064000800087020080008c020080008501030096022b05000580085008002000280080008d0200028002a40008d008002000280006400017800900225009c009b01000500058008800800200028003d4000274000c4000458001040004ec000f400058000394000800111009d008401a601020600890082008b008000a80086060006800134000820085011200a501a70080060080008a02000280028400086008c018000960085010101a70700078001340001600017400080008702000280006400128010d012a00850080010b01100700840080020002800840080020002800800088020002800344000a6008b0105008001af011a06018001b100860090008105000580013400082008000850300038010000a200840300038002940008100800200028001740022700920085008001030500058008500800200028008000890200028002a4000800089020002800064000340008c02210097010000980500058008000840200028003d4000558000c4000860003a40011e0003540030604800109008f04a00182060206028002a7009600820104060105008302a6020002a80097060208008402a70181009802a90106070130012e00850080010b010d010f07008400800200028008400800200028008800800200028003440013501100114009d01300232013300800108011200a90b008000840200028008900800200028008d00800200028003e4000800085022d010300980500058008500800200028008900800200028002a40008000890200028000640002d400920227009d0100009e0500058008400800200028003d40004ec000c400059000104000624000f4003050480010f009504a60182060182062700920480062901180604890093062803010119062a01830700800095020084010700800300038018200940306011a0480062b0184070007800a001140082009f0080012701a907008000840200028000640000cc001440001f8000c400029c001040008e012d008b012f0080008906022b0084008000a10096008200860700078008000970200028002940008a0085012b0129009a0107018007000780017400080008602000280006400129012b0103008100800108010a070090012f01310080008b008d06008000820086022d01040098060006800800099020002800294000ab02000107009c00ad018900860700078001740008800800200028000640002300091009c0100009d022605000580126012800910087008201000600068003440003bc000c4000628003c4000984000f4000a18003b40048906000093062a03070119018d0700940629018e0480062b0308011a07008e0091012f012d0080008d060096022b0088008000a10086008a0700078008000970200028002940008a00940129012b008901000600068003b40001dc00104000280000f400086008501090125009601270180070007800174000800088020002800064002250090008a022700810080018607008c012b012d0080008b008f06008200800086022901040094060006800800095020002800294000a702000107009800a9018b00860700078001740008a00800200028000640002300222009801000099008d05000580083008d01240082012201000600068003440003bc000c4000804001c40009f0080011301a80087010506018001aa00850089008a00810600068001340022500840080009b0090008200860700078008000910200028002940008200a4011101a600800085060080009f008303000380028400086018001a600880095008501010700078001340001700017400086008002000280006400085008a008003009e0203018001070186022502920700078001640008b008002000280006400226008f008900860082008102000700078001340008700a1008001aa011501050601800085008c008101ac05000580013400080008200860092010402270600068008000930200028002940008501a8008000a6008201130600800088020002800284000880101018001a80097008a0600068001340001500017400088008002000280006400038c022000960100008b00970500058009c00840100008201a501100600850080009e0300038001740008800800200028000640018104a3010c0480009201830600068001340001b4003440007c0000c4000bb8003a4002510003540025a4003840021f010201800095008a008406008000860203230103020e01800086050005801a200a00082010d00800085060006801000088009301220124008a01830700078002a4000860107008000a0009101220181070007800134000258001740048b0600008e03080114062506008001a80113008c018a0500a8012a0080008f0081008e0600068001340008000890092030003800800091020002800294001a400800088010f018605008a010b008000950126018100a40700078001340000fc003940002b400354000850080010c01a101830500a40126008400800083008a0600800086008f03000380080008e0200028002940001080013400018c003840010001200089011e00860084060006800284000594002b4000850080008a0301860203009a018001070221028e07000780016400098008002000280036400080008e0201000225008e008b00850084060006801000224008d008a008400830600068010d01a20100009800a0008206008d00820100012400a200880600068002840000fc001440002480013400221008c0084020001820500a102000188009200a30107008607000780017400087018001a500820110050089008002000280028400089008a008000a30081012506000680013400082008d00800300038008c00800200028002940001e0002b4000308021c00920100009300870500058010000840087011e011c00820600068003440007c0000c4001098003740049080027400102021c00920087018000840600800088020106008000880300038009f008201a1010c008000870600068009a008000850300038002a40008101a100880103008701800600068001340009c019e008001020109050220020001060087008f00820600068001340000ec00264000300001740018501a00080010b008705018001a20089008100880500058001340008a008000840300038008900800200028002940008400820097010b010001a006008500990080030003800174001030090011e00890120008006000680006400181049e01070480008d01850184070007800134000204002840003ac002b4000850080008a03009702030180021e01860107028b07000780016400086008b008003018702040098021f028c01080180070007800164000960080020002800364000130000640021f008800860082008102000600068001340008701a3010e00a100820080060080008a0200028002840018001a3008a008104000480013400104008b02200086008200800600800084020222008d0088010600800500058008800800200028008000880200028002a4000124001740001b80080008a02000280029400182021f00850200008a05008201a5018701040180008c010b07008301a6008d01800105010c06008401170106018001a70500800089020080008901070300038010600840080008804000480090018902000106010d008e0600068002a4000164003540001e80016400027c00034000800085020103022200880080008d05000580088008002000280200008c018501020109008a0600068002a4000164002640004b00017400080008300880087008d05010b01a5008c0082018005008901a5008201800110050080008c0200028002840008c01a50082018004000480013400012000164000800083008c0300038008b0080020002800294000244000340002c8002b400082800064000ba400900084008f010002190500058010000950084019e008201090600850080009703000380017400103008e011c0087011e008006000680006400181049c01050183008b04800600068001340001f400344001110000c40018a800334007f38002140030a00810400008904130500058000940030400830081041404000500058000740018600830200020f040004800054000800084020084019e008e0102008005008000860200920088010001a2008b0500058008701a10085008000910500058008000850200028002a400100019e009c008e009401020600068002140001e80017400085019f008f00960100008206008300800098030003800174001010084011d011f0080050005800064000150002840018b0081039c038000830500058000740008e00820080030003800094000840080019b008b010605021d0104010c0081020005000580007400080008c0084010302180500058000940008604a1028c04800382008406008e0080020086032301030117011301800600068008500960222010000830500058008b009b00800300038002a4000174003240008c00800202210095010d008300800500058008300940220010004000480099008900800300038002a4000154002340028800810300048c039009870e1c0700078002c4000800100018019b00800099008b010605020001010084021d008b0500058000740000dc019a00800098008a0105050097008101000105029901040600068000740000ec0080008c02000280031400069c00174000828002640008500800200028000c400188008502000211040004800054000dec000b400080008302008000830090009104008c020e021b01000181021d010201140800088001640019e018000810300038000740008000830200028008f0080008203000380029400086008300800300810080020002800174000810085008003000380102008c0084021800800500058021b008f0080018501070500940080008303000380017400080008c018201040218050005800094000140002a40002b000264000800086008503019a008a0087008401060110010007018001a2008201110092050084008a0080008f0089009d06000680016400087008002000280084008002000280029400017c00304000220000640008e0080008203000380009400182008d0200021904020000900182021c04021b01800091021d04008000890200800081020002800174001060080008503000380220010500940082008c01800600068010e009400a1008001a305009c018001a500810103050005800074000850080020002800094000130002a400202008a048e048004890201060006800234000334002f40003a8002e40022000800094038c00850088049107008001000180091008000900300038018a00860080019f0090050081010002890103029e00850600068000740000ec009100800200028002d4002010087048b0480048602020600068002340002d8002c4000720001e400480008304871216048a10010600068002b400082800264000b3c000340008001000180084008000920102019b008c0600890183029a0101009101000600068000740008500820080009a019c008d060080008300950300038002840019c008601800101040004800074000140001740020a0380008500830302039b010b070093008000830092040083011801a100920180050080008602008701a50100009600910500058008601a4008d01000095009006000680080008a0200028002a40008000880200028002840001b80017400023c00164001a0008101800300038000740008000890200028008600800200028002940008f00800083008e040085019f010200800090050091008b0186018802800110060006800174001000087011f011d00860500058002840001700016400101011c00840083010005000580007400026800274000638000340006dc000640008b0080008203000380009400092008001940102008505020102930091008201000500058000740000dc00264000adc00800085020002800254001bb4000b4001c0800244002a74001540020e02000083030003800044000820080020086008c03a201800082038406009b0188008001a6008305009000800200028008000890200028002240008e01a4010201060080050119012400900089008001260600068000640000ec002140002000020400083008901000201039f0187060006800234000930097008003000380017400088008600800300038000a400083018e01070599048001010600068000940008400870182039d0200050182008c0280010402a205009b00970080030003800174001a40105009b008300800189060080008e02000280080008a0200028002240008a0097018501a00100010106000680021400018c002040008a008000880300870082010001030120050095009900800300038001740000bc00164000120001f40003c0001e40008500800083008e04000480006400080008500830300038000a400051c000c40008000860082009f040300031f028e01820414020301090700078000640008000a3008a03079a0103048202a70088020903800702aa010202a8008b0200050080008e00ac00a100930501080080008503000380080008f020002800800090020002800144000a801aa0100009d008b01120600068001d40001c8001040009c01a701a900960100050182020000840403041b00810600068001040000ec001c4000364000f4000408000c4000800100018008100800086009f0400048019601a1010004a3030b008406008000810200028000940000bc0080008e0200028001a4000618019e008000910086008b050005800810080020002800194000800087018b03010000830085008101a1008906000680009400300028f0184032004150205010a07000780006400080008300880300038000a40009d0080018b008201a80090060080008200920300038000a400083008b00800300038008a008002000280080008a020002800144001030209048202a60799008803800702a9010202a7008b020005008b00800200810080020002800124001080080008503000380080008f02000280080008f020002800144000a701a90100009c008b01110600068001d40001ec00104001a601a80095009b0100050182008402000403041a00810600068001040000ec001c4000388000f400042c001b40008001000180181008c00800086019e0500058019701a20100030c008604a406008000830200028000940011600a10080008b0123008206008000820200028000940000bc000640001a40080008d0200028001a40008a4019d008000900085008a0500058010801a000800093009e00860601000083008a0081019c0500058000940008200800112009d011f008706019b00820089009001800500058000940000ec0006400020400194000d28000d40008600800082009e040180019e008d018702130103008807000780006400086019e0105008000870091060006800860080009001040085019d060006800810080020002800144000800085008a030080008302000280012400080008200870300038000a400085019d01040080008600900600068008501030080008f0084019c060006801000084008a0082019c0500800095009103000380017400080009a00850183010f0084011c07000780006400016000144000374000d40005d800184001b300013400086008002019e0084008c00860100050093008000970300038001740008100890083019b01000500058000940011c008000820111011e05019a018000880082008f0500058000940000dc00064000248000b4000800085020080008300850300800102019c008a008505008000850087008f04000480006400093008f008003000380017400013000164000194000b40001e8000c4000800083008103000380013400051400154001800087008101940400048000740008102000104020f040004800054000810210018000850400048000440008600800088008304008c011f008801120080009d06008500810300039b00830500058000940008300800086030080008102000280012400085008000810300038009100800082019e008c050005800870080020002800144000198001340040f0082011001000322051503080700800083009d0090040004800124000800100018051700820100011203240411030a070100009301a3009801a50502010417008202000411040a0600068001040000ec000f4000800100018008b0080011500a0008f012206008000810200028000940000bc008e00800200028000e40002e0008c00800200028001140040e008201000514010f032103070701000090009501a001a205020100820414040e020004070600068001040000ec000f40008001000180080011f0112009d008c008806008000810200028000940000bc008b00800200028000e40002e0000d400076c000c400088008d0100019a018205008300800200028000b40000ac000a4001160080010b011800850500810082018001940400048000940000cc0008400194008700820180040004800074000c8c00064002000081020e03000380005400200020f0084030003800044000dc8000340039b800024003a0c0001400287008302800300038000040
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2200000 in
lemma bare9_ok : bare9.done bare9Proof = true := by decide +kernel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2300000 in
lemma bare9_done {G : Board} {F : Frame G} (H : Bare F 9 8) : False := by
  refine F.finish bare9 bare9Proof ?_ H.basis ?_ bare9_ok
  · intro i hi
    have hcoord := F.coord i
    rw [H.r,H.s,H.t,G.sizeX,Finset.card_empty] at hcoord
    generalize F.cell i = x at hcoord ⊢
    rcases x with ⟨b,r,j,k⟩
    change r ≤ 5 ∧ j ≤ 0 ∧ k ≤ 0 at hcoord
    have h : ∀ a : Fin 6, ∀ v : Bool, (⟨v,a,0,0⟩ : Cell) ∈ bare9.rows := by decide +kernel
    have hj : j = 0 := by omega
    have hk : k = 0 := by omega
    subst j; subst k
    exact h ⟨r,by omega⟩ b
  · simp only [bare9,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    exact ⟨H.move_valid false true false 4,
      H.atRank true 1 (by decide),
      H.hasOne false,
      H.degree ⟨true,2,0,0⟩,
      H.move_valid true true false 4,
      H.move_valid false true false 3,
      H.degree ⟨false,3,0,0⟩,
      H.move_valid true true false 3,
      H.degree ⟨true,4,0,0⟩,
      H.move_valid false true false 2,
      H.move_valid true true false 2,
      H.hasOne true,
      H.degree ⟨false,2,0,0⟩,
      F.split_accepted ⟨true,4,0,0⟩ 3,
      H.void_rule false [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,1⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨false,0,0,0⟩ 1,
      F.split_accepted ⟨false,1,0,0⟩ 3,
      H.void_rule false [⟨⟨false,0,0,0⟩,4,0⟩,⟨⟨false,1,0,0⟩,4,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      H.degree ⟨true,5,0,0⟩,
      H.move_valid true false true 0,
      H.omitted true false false,
      H.atRank false 1 (by decide),
      H.degree ⟨true,3,0,0⟩,
      H.degree ⟨false,5,0,0⟩,
      F.split_accepted ⟨false,5,0,0⟩ 1,
      H.omitted true true false,
      H.void_rule false [⟨⟨false,0,0,0⟩,3,0⟩,⟨⟨false,1,0,0⟩,4,1⟩,⟨⟨false,3,0,0⟩,1,0⟩,⟨⟨false,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨false,2,0,0⟩ 0,
      F.split_accepted ⟨false,3,0,0⟩ 1,
      F.split_accepted ⟨false,5,0,0⟩ 2,
      F.split_accepted ⟨true,0,0,0⟩ 2,
      F.split_accepted ⟨true,4,0,0⟩ 2,
      F.split_accepted ⟨true,2,0,0⟩ 2,
      F.split_accepted ⟨true,5,0,0⟩ 0,
      H.move_valid true true true 2,
      F.split_accepted ⟨true,3,0,0⟩ 0,
      H.atRank false 2 (by decide),
      H.void_rule true [⟨⟨true,0,0,0⟩,4,0⟩,⟨⟨true,1,0,0⟩,4,2⟩,⟨⟨true,5,0,0⟩,0,0⟩],
      H.move_valid false false true 0,
      F.split_accepted ⟨false,4,0,0⟩ 3,
      H.degree ⟨false,4,0,0⟩,
      H.move_valid false true true 2,
      H.omitted false false false,
      F.split_accepted ⟨true,1,0,0⟩ 1,
      F.split_accepted ⟨true,1,0,0⟩ 2,
      H.void_rule true [⟨⟨true,0,0,0⟩,5,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,3,0,0⟩,0,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨true,0,0,0⟩ 1,
      F.split_accepted ⟨true,1,0,0⟩ 3,
      F.split_accepted ⟨true,5,0,0⟩ 3,
      H.void_rule true [⟨⟨true,0,0,0⟩,4,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,3,0,0⟩,2,0⟩,⟨⟨true,5,0,0⟩,0,0⟩],
      F.split_accepted ⟨true,5,0,0⟩ 2,
      F.split_accepted ⟨false,1,0,0⟩ 1,
      H.omitted false true true,
      F.split_accepted ⟨false,0,0,0⟩ 2,
      H.degree ⟨true,1,0,0⟩,
      F.split_accepted ⟨false,3,0,0⟩ 0,
      F.split_accepted ⟨false,4,0,0⟩ 2,
      F.split_accepted ⟨false,5,0,0⟩ 0,
      F.split_accepted ⟨false,1,0,0⟩ 2,
      F.split_accepted ⟨false,4,0,0⟩ 1,
      F.split_accepted ⟨false,3,0,0⟩ 2,
      H.omitted false true false,
      H.omitted false false true,
      F.split_accepted ⟨true,4,0,0⟩ 4,
      H.void_rule true [⟨⟨true,0,0,0⟩,3,0⟩,⟨⟨true,1,0,0⟩,3,2⟩,⟨⟨true,4,0,0⟩,1,0⟩,⟨⟨true,5,0,0⟩,1,0⟩],
      F.split_accepted ⟨true,5,0,0⟩ 1,
      F.split_accepted ⟨false,4,0,0⟩ 5,
      H.degree ⟨false,1,0,0⟩,
      F.split_accepted ⟨true,2,0,0⟩ 0⟩
end Exterior

/-
Combine the cases and instantiate the graph interface.
-/

namespace Exterior.Board
open Finset
variable (G : Board)

theorem impossible (hf : ∃ f : Point → Bool, ∀ x ∈ G.X, ∀ y ∈ G.X, y ∈ G.t x → f x ≠ f y)
    (h : ∃ i ∈ G.Xᶜ, 3 ≤ (G.t i).card) : False := by
  obtain ⟨flat,i,hi,h4⟩ := G.to_flat hf h
  have hb : ∃ b, i ∈ G.L b := by
    rw [← G.part false,mem_union] at hi
    rcases hi with hp|hq
    · exact ⟨false,hp⟩
    · exact ⟨true,hq⟩
  obtain ⟨b,hb⟩ := hb
  let F : Frame G := ⟨b,G.X,∅,∅,disjoint_empty_right _,disjoint_empty_right _,by simp⟩
  have H : Bare F (F.L false).card (F.L true).card :=
    ⟨rfl,rfl,rfl,rfl,rfl,flat,⟨i,hb,h4⟩⟩
  have hn : (F.L false).card + (F.L true).card = 17 := F.lengths false
  have hv : (F.L false).card = 8 ∨ (F.L false).card = 9 := G.bounds b
  rcases hv with h8|h9
  · rw [h8,show (F.L true).card = 9 by omega] at H
    exact bare8_done H
  · rw [h9,show (F.L true).card = 8 by omega] at H
    exact bare9_done H

end Exterior.Board

open Finset Exterior

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro P Q t X A N hd hp hq h5 ht hl hpe hqe hsym htri hmax hm hc _hf hf hh
  by_contra hn
  let L : Bool → Bag := fun b => if b then Q else P
  let e : Point → Point → Bool := fun i j => decide (A i j)
  have part (b : Bool) : L b ∪ L (!b) = Xᶜ := by
    cases b <;> simp [X,L,union_comm]
  have apart (b : Bool) : Disjoint (L b) (L (!b)) := by
    cases b
    · exact hd
    · exact hd.symm
  have out {b : Bool} {i : Point} (hi : i ∈ L b) : i ∉ X := by
    rw [← mem_compl, ← part b]
    exact mem_union_left _ hi
  have he (i j : Point) : e i j = true ↔ A i j := decide_eq_true_iff
  have hs (i j : Point) : e i j = e j i := by
    rw [Bool.eq_iff_iff,he,he]
    unfold A
    rw [disjoint_comm (a := t i)]
    tauto
  have hnbr (i : Point) : hits univ (e i) = (N i).card := by
    unfold hits
    simp only [N,he]
  have hlow : (univ.filter fun i => hits univ (e i) ≤ 7).card ≤ 9 := by
    simp_rw [hnbr]; exact hc
  have bad (c : Point → Bool) :
      34 ≤ ∑ i, ∑ j, if e i j = true ∧ c i = c j then (1:ℕ) else 0 := by
    simp only [he]
    exact Nat.le_of_not_lt (fun h => hn ⟨c,h⟩)
  let G : Board := {
    L := L
    X := X
    t := t
    e := e
    part := part
    apart := apart
    size := by intro b; cases b; exact hp; exact hq
    sizeX := h5
    sub := ht
    empty := by intro b; cases b; exact hpe; exact hqe
    independent := by
      intro b i hi j hj
      have hi' : i ∉ t j := fun h => out hi (ht j h)
      have hj' : j ∉ t i := fun h => out hj (ht i h)
      have hin : i ∉ L (!b) := disjoint_left.mp (apart b) hi
      have hjn : j ∉ L (!b) := disjoint_left.mp (apart b) hj
      rw [Bool.eq_false_iff,ne_eq, he]
      cases b <;> simp [L] at hin hjn <;> simp [A,hi',hj',hin,hjn]
    cross := by
      intro b i hi j hj
      have hi' : i ∉ t j := fun h => out hi (ht j h)
      have hj' : j ∉ t i := fun h => out hj (ht i h)
      rw [he]
      cases b <;> simp [L] at hi hj <;> simp [A,hi',hj',hi,hj]
    ext := by
      intro i x hx
      have hx' : x ∉ P ∧ x ∉ Q := by simpa [X] using hx
      rw [he]
      by_cases hi : i ∈ X
      · simp [A,hx'.1,hx'.2,hsym i hi x hx]
      · have ho : i ∉ t x := fun h => hi (ht x h)
        simp [A,hx'.1,hx'.2,ho]
    symmetric := hs
    loopless := by
      intro i
      have hpq : i ∈ P → i ∉ Q := fun h => disjoint_left.mp hd h
      rw [Bool.eq_false_iff,ne_eq,he]
      simp only [A,hl]
      tauto
    tri := by
      intro i j k hij hik
      rw [Bool.eq_false_iff,ne_eq,he]
      intro hjk
      exact disjoint_left.mp (htri i j ((he _ _).mp hij))
        (mem_filter.mpr ⟨mem_univ k,(he _ _).mp hik⟩) (mem_filter.mpr ⟨mem_univ k,hjk⟩)
    sat := by
      intro i j hij heij
      rw [Bool.eq_false_iff,ne_eq,he] at heij
      obtain ⟨k,hki,hkj⟩ := not_disjoint_iff.mp (hmax i j hij heij)
      exact ⟨k,(he _ _).mpr (mem_filter.mp hki).2,(he _ _).mpr (mem_filter.mp hkj).2⟩
    minD := by intro i; rw [hnbr]; exact hm _
    low := hlow
    bad := bad }
  apply G.impossible hf
  change ∃ i ∈ Xᶜ, 3 ≤ (t i).card
  rw [show Xᶜ = P ∪ Q by simp [X]]
  exact hh
