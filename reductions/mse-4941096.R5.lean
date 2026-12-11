import OMAStatements.S_mse_4941096
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

/-!
# Strict bandwidth gap for integer-line digraphs

Credit: @sunidhiashtekar. This proves the saturation obstruction at every width.
The repeated-window and cut lemmas are adapted with attribution from @nickpon's
PR #162006. The closed-neighborhood overlap argument builds on @bhcir's desk
note, and the last extremal-step test builds on the merged R3 construction.

Counting edges over one period forces every available pair to be oriented
when all outdegrees are at least the bandwidth. Two closed neighborhoods of
successors overlap at two distinct vertices, neither the original vertex.
Opposite directions on nearest long strands would leave room for at most
one such vertex. This propagates the direction of the longest arcs, after
which any global opposite extremum is impossible. Periodization only needs
to preserve local constraints and cut crossings.
-/
namespace LineSaturation

open Finset OMA.S_mse_4941096

private def bit (out : ℤ → Finset ℤ) (v d : ℤ) : ℤ := if v+d ∈ out v then 1 else 0

private theorem degree_sum (out : ℤ → Finset ℤ) (v : ℤ) (W : ℕ)
    (loop : v ∉ out v) (bound : ∀ y ∈ out v, v-W ≤ y ∧ y ≤ v+W) :
    (∑ i ∈ range W, (bit out v ((i:ℤ)+1) + bit out v (-((i:ℤ)+1)))) = ((out v).card : ℤ) := by
  let pos := (range W).filter fun i : ℕ => v+((i:ℤ)+1) ∈ out v
  let neg := (range W).filter fun i : ℕ => v+(-((i:ℤ)+1)) ∈ out v
  let f := fun i : ℕ => v+((i:ℤ)+1)
  let g := fun i : ℕ => v+(-((i:ℤ)+1))
  have decomp : out v = pos.image f ∪ neg.image g := by
    ext y
    simp only [mem_union, mem_image, pos, neg, mem_filter, mem_range, f, g]
    constructor
    · intro hy
      obtain ⟨lo,hi⟩ := bound y hy
      have ne : y ≠ v := fun e => loop (e ▸ hy)
      by_cases h : v < y
      · left
        have e : v+(((y-v-1).toNat : ℕ):ℤ)+1 = y := by omega
        refine ⟨(y-v-1).toNat, ⟨by omega, ?_⟩, by omega⟩
        convert hy using 1; omega
      · right
        have e : v-(((v-y-1).toNat : ℕ):ℤ)-1 = y := by omega
        refine ⟨(v-y-1).toNat, ⟨by omega, ?_⟩, by omega⟩
        convert hy using 1; omega
    · rintro (⟨i, ⟨_, hi⟩,rfl⟩|⟨i,⟨_,hi⟩,rfl⟩) <;> exact hi
  have disj : Disjoint (pos.image f) (neg.image g) := by
    rw [disjoint_left]
    intro y hy hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,e⟩ := mem_image.mp hn
    dsimp [f,g] at e
    omega
  have fi : Function.Injective f := by intro i j h; dsimp [f] at h; omega
  have gi : Function.Injective g := by intro i j h; dsimp [g] at h; omega
  have count := congrArg Finset.card decomp
  rw [card_union_of_disjoint disj, card_image_of_injective _ fi, card_image_of_injective _ gi] at count
  simp only [sum_add_distrib,bit,Finset.sum_boole]
  change (pos.card:ℤ) + neg.card = _
  omega

private def block (p : ℕ) (f : ℤ → ℤ) (v : ℤ) := ∑ i ∈ range p, f (v+i)

private theorem block_shift {p : ℕ} {f : ℤ → ℤ} (period : ∀ v, f (v+p)=f v)
    (v : ℤ) (d : ℕ) : block p f (v+d) = block p f v := by
  have step (a : ℤ) : block p f (a+1) = block p f a := by
    have e := (sum_range_succ' (fun i : ℕ => f (a+i)) p).symm.trans
      (sum_range_succ (fun i : ℕ => f (a+i)) p)
    simp only [Nat.cast_succ,Nat.cast_zero,add_zero,period] at e
    unfold block
    have eq (i : ℕ) : a+1+i = a+((i:ℤ)+1) := by omega
    simp_rw [eq]
    exact add_right_cancel e
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.cast_succ,← add_assoc,step,ih]

private theorem zero_first {p : ℕ} (hp : 0 < p) (f : ℤ → ℤ) (v : ℤ)
    (nn : ∀ x, 0 ≤ f x) (h : block p f v = 0) : f v = 0 := by
  have first := single_le_sum (s:=range p) (f:=fun i : ℕ => f (v+i))
    (fun i _ => nn _) (show 0 ∈ range p from mem_range.mpr hp)
  simp only [Nat.cast_zero,add_zero] at first
  change f v ≤ block p f v at first
  have := nn v
  omega

/-- On a periodic strip, degree at least W saturates every undirected pair of span at most W. -/
theorem saturation {out : ℤ → Finset ℤ} {W p : ℕ} (hp : 0 < p)
    (period : ∀ x d, bit out (x+p) d = bit out x d)
    (loop : ∀ x, x ∉ out x) (orient : ∀ x y, y ∈ out x → x ∉ out y)
    (bounds : ∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W)
    (degree : ∀ x, W ≤ (out x).card) :
    (∀ x, (out x).card = W) ∧
    ∀ x (d : ℕ), 0 < d → d ≤ W → x+d ∈ out x ∨ x ∈ out (x+d) := by
  classical
  let miss (x : ℤ) (i : ℕ) := 1 - bit out x ((i:ℤ)+1) - bit out (x+(i+1)) (-(i+1))
  have hm (x : ℤ) (i : ℕ) : 0 ≤ miss x i := by
    have excl := orient x (x+((i:ℤ)+1))
    simp only [miss,bit,add_neg_cancel_right]
    split <;> split <;> simp_all
  let slack (x : ℤ) := ((out x).card : ℤ) - W + ∑ i ∈ range W, miss x i
  have ds (x : ℤ) := degree_sum out x W (loop x) (bounds x)
  have hn (x : ℤ) : 0 ≤ ((out x).card : ℤ) - W := by have := degree x; omega
  have nns (x : ℤ) : 0 ≤ slack x := add_nonneg (hn x) (sum_nonneg fun i _ => hm x i)
  have cancel (v : ℤ) (i : ℕ) :
      (∑ j ∈ range p, (bit out (v+j) (-((i:ℤ)+1)) - bit out ((v+j)+(i+1)) (-(i+1)))) = 0 := by
    rw [sum_sub_distrib]
    have e := block_shift (f := fun x => bit out x (-((i:ℤ)+1))) (fun x => period x _) v (i+1)
    simp only [block,Nat.cast_succ] at e
    have comm (j : ℕ) : (v+j)+(i+1:ℤ) = (v+(i+1:ℤ))+j := by omega
    simp_rw [comm]
    exact sub_eq_zero.mpr e.symm
  have sl (x : ℤ) : slack x = ∑ i ∈ range W,
      (bit out x (-((i:ℤ)+1)) - bit out (x+(i+1)) (-(i+1))) := by
    simp only [slack,← ds x,miss,sum_add_distrib,sum_sub_distrib,sum_const,card_range,
      nsmul_eq_mul,mul_one]
    omega
  have z (v : ℤ) : slack v = 0 := by
    apply zero_first hp slack v nns
    unfold block
    simp_rw [sl]
    rw [sum_comm]
    simp_rw [cancel v]
    simp
  constructor
  · intro x
    have hz := z x
    have hsum : 0 ≤ ∑ i ∈ range W, miss x i := sum_nonneg fun i _ => hm x i
    have := hn x
    dsimp [slack] at hz
    omega
  · intro x d hd hw
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have hz := z x
    have := hn x
    have le := single_le_sum (s:=range W) (f:=miss x) (fun i _ => hm x i)
      (show i ∈ range W from mem_range.mpr (by omega))
    dsimp [slack] at hz
    have hzero : miss x i = 0 := by have := hm x i; omega
    simp only [miss,bit,add_neg_cancel_right] at hzero
    simp only [Nat.cast_succ]
    split at hzero <;> split at hzero <;> simp_all

private theorem periodic_back {P : ℤ → Prop} {p s : ℕ} (hp : 0 < p)
    (rep : ∀ v, P (v+p) ↔ P v) (back : ∀ v, P (v+s) → P v) :
    ∀ v, P v → P (v+s) := by
  classical
  let f (v : ℤ) : ℤ := if P v then 1 else 0
  have per (v : ℤ) : f (v+p) = f v := by simp only [f, rep]
  have nn (v : ℤ) : 0 ≤ f v - f (v+s) := by
    have := back v
    simp only [f]
    split <;> split <;> simp_all
  intro v h
  have hz : block p (fun x => f x - f (x+s)) v = 0 := by
    unfold block
    rw [sum_sub_distrib]
    have swap (j : ℕ) : v+j+s = v+s+j := by omega
    simp_rw [swap]
    exact sub_eq_zero.mpr (block_shift per v s).symm
  have eq := zero_first hp _ v nn hz
  by_contra no
  simp [f,h,no] at eq

private def halo (out : ℤ → Finset ℤ) (v : ℤ) := insert v (out v)

private theorem overlap {out : ℤ → Finset ℤ} {W : ℕ}
    (regular : ∀ v, (out v).card = W) (loop : ∀ x, x ∉ out x)
    (tight : ∀ v, (second out v).card = (out v).card)
    {v a b : ℤ} (ha : a ∈ out v) (hb : b ∈ out v) :
    ∃ x ∈ halo out a ∩ halo out b, ∃ y ∈ halo out a ∩ halo out b, x ≠ y := by
  apply one_lt_card.mp
  have incl (i : ℤ) (hi : i ∈ out v) : halo out i ⊆ out v ∪ second out v := by
    intro x h
    rcases mem_insert.mp h with rfl | hx
    · exact mem_union_left _ hi
    · by_cases h0 : x ∈ out v
      · exact mem_union_left _ h0
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,hx⟩,h0⟩)
  have bound := card_le_card (union_subset (incl a ha) (incl b hb))
  have total := card_union_le (out v) (second out v)
  have eq := card_union_add_card_inter (halo out a) (halo out b)
  have hc (i : ℤ) : (halo out i).card = W+1 := by simp [halo,loop,regular]
  rw [hc,hc] at eq
  rw [tight,regular] at total
  omega

private theorem halo_bound {out : ℤ → Finset ℤ} {L R : ℤ}
    (lo : L ≤ 0) (hi : 0 ≤ R) (bound : ∀ v y, y ∈ out v → v+L ≤ y ∧ y ≤ v+R)
    {a z : ℤ} (h : z ∈ halo out a) : a+L ≤ z ∧ z ≤ a+R := by
  rcases mem_insert.mp h with rfl | h
  · omega
  · exact bound _ _ h

private theorem near_fork {out : ℤ → Finset ℤ} {W : ℕ}
    (loop : ∀ x, x ∉ out x) (orient : ∀ x y, y ∈ out x → x ∉ out y)
    (bounds : ∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W)
    (reg : ∀ x, (out x).card = W) (tight : ∀ v, (second out v).card = (out v).card)
    {v a b : ℤ} (ha : a ∈ out v) (hb : b ∈ out v) : b-a ≤ 2*(W:ℤ)-2 := by
  obtain ⟨x,hx,y,hy,ne⟩ := overlap reg loop tight ha hb
  have interval {t : ℤ} (h : t ∈ halo out a ∩ halo out b) :
      b-W ≤ t ∧ t ≤ a+W ∧ t ≠ v := by
    have side {u : ℤ} (ht : t ∈ halo out u) : u-W ≤ t ∧ t ≤ u+W := by
      rcases mem_insert.mp ht with rfl | ht
      · omega
      · exact bounds _ _ ht
    obtain ⟨pa,pb⟩ := mem_inter.mp h
    refine ⟨(side pb).1,(side pa).2,?_⟩
    rintro rfl
    rcases mem_insert.mp pa with rfl | e
    · exact loop _ ha
    · exact orient _ _ ha e
  have := interval hx
  have := interval hy
  have := bounds _ _ ha
  have := bounds _ _ hb
  omega

/-- A saturated periodic band cannot have arcs crossing each cut both ways. -/
theorem no_periodic_saturated {out : ℤ → Finset ℤ} {W p : ℕ} (hp : 0 < p) (hw : 1 < W)
    (period : ∀ x d : ℤ, (x+p+d ∈ out (x+p)) ↔ x+d ∈ out x)
    (loop : ∀ x, x ∉ out x) (orient : ∀ x y, y ∈ out x → x ∉ out y)
    (bounds : ∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W)
    (degree : ∀ x, W ≤ (out x).card) (tight : ∀ v, (second out v).card = (out v).card)
    (cross : (∃ x y : ℤ, x ≤ 0 ∧ 0 < y ∧ y ∈ out x) ∧
             (∃ x y : ℤ, 0 < x ∧ y ≤ 0 ∧ y ∈ out x)) : False := by
  classical
  have bp (x d : ℤ) : bit out (x+p) d = bit out x d := by simp only [bit,period]
  obtain ⟨reg,full⟩ := saturation hp bp loop orient bounds degree
  let P (x : ℤ) := x+W ∈ out x
  have back (x : ℤ) (h : P (x+W)) : P x := by
    rcases full x W (by omega) le_rfl with h0 | rev
    · exact h0
    · have := near_fork loop orient bounds reg tight rev h
      omega
  have per (x : ℤ) : P (x+p) ↔ P x := period x W
  have next := periodic_back hp per back
  have advance (x : ℤ) (h : P x) : P (x+1) := by
    have right := next x h
    rcases full (x+1) (W-1) (by omega) (by omega) with fwd | rev
    · have eq : x+1+((W-1:ℕ):ℤ) = x+W := by omega
      rw [eq] at fwd
      have atPrev : P (x+1-W) := by
          rcases full (x+1-W) W (by omega) le_rfl with ok | bad
          · exact ok
          · have eq2 : x+1-W+W = x+1 := by omega
            rw [eq2] at bad
            have := near_fork loop orient bounds reg tight bad fwd
            omega
      simpa using next _ atPrev
    · have eq : x+1+((W-1:ℕ):ℤ) = x+W := by omega
      rw [eq] at rev
      have := near_fork loop orient bounds reg tight rev right
      omega
  have dich : (∀ x, P x) ∨ (∀ x, ¬ P x) := by
    by_cases ex : ∃ x, P x
    · left
      obtain ⟨x,hx⟩ := ex
      have prev := periodic_back (P:=fun x => ¬P x) (s:=1) hp (fun v => not_congr (per v))
        (fun v h hpv => h (advance v hpv))
      intro z
      by_cases h : x ≤ z
      · exact Int.leInduction hx (fun y _ => advance y) z h
      · apply Int.leInductionDown (m:=x) (motive:=fun z _ => P z) hx _ z (by omega)
        intro y _ hy
        by_contra hn
        exact (by simpa using prev (y-1) hn : ¬P y) hy
    · exact Or.inr (fun x hx => ex ⟨x,hx⟩)
  let D := (Icc (-(W:ℤ)) (W:ℤ)).filter (fun d => ∃ x, x+d ∈ out x)
  have memD {x y : ℤ} (h : y ∈ out x) : y-x ∈ D := by
    have := bounds _ _ h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,⟨x,by simpa using h⟩⟩
  obtain ⟨u,v,hu,hv,huv⟩ := cross.1
  obtain ⟨c,d,hc,hd,hcd⟩ := cross.2
  have non : D.Nonempty := ⟨_,memD huv⟩
  let L := D.min' non
  let R := D.max' non
  have limits (x y : ℤ) (h : y ∈ out x) : x+L ≤ y ∧ y ≤ x+R := by
    have := min'_le D _ (memD h)
    have := le_max' D _ (memD h)
    dsimp [L,R]
    omega
  have up := limits _ _ huv
  have down := limits _ _ hcd
  have outside {x a b : ℤ} (ha : a ∈ out x) (hb : b ∈ out x) (gap : b-a ≥ R-L) : False := by
    obtain ⟨i,hi,j,hj,ne⟩ := overlap reg loop tight ha hb
    have bound {m : ℤ} (hm : m ∈ halo out a ∩ halo out b) : b+L ≤ m ∧ m ≤ a+R :=
      ⟨(halo_bound (by omega) (by omega) limits (mem_inter.mp hm).2).1,
       (halo_bound (by omega) (by omega) limits (mem_inter.mp hm).1).2⟩
    have := bound hi
    have := bound hj
    omega
  have lmem : L ∈ D := min'_mem D non
  have rmem : R ∈ D := max'_mem D non
  obtain ⟨lrange, x, hx⟩ := mem_filter.mp lmem
  obtain ⟨rrange, y, hy⟩ := mem_filter.mp rmem
  rw [mem_Icc] at lrange rrange
  rcases dich with all | none
  · exact outside hx (all x) (by omega)
  · rcases full (y-W) W (by omega) le_rfl with no | yes
    · exact none _ no
    · have eq : y-W+W = y := by omega
      rw [eq] at yes
      exact outside yes hy (by omega)

/- The repeated-window lemma and cut lemma below are due to @nickpon, PR #162006. -/
theorem cyclic_windows {α : Type*} [Fintype α] (r : ℕ) (P : (Fin r → α) → Prop)
    (s : ℕ → α) (ok : ∀ k, P (fun i => s (k+i))) :
    ∃ q : ℕ, ∃ hq : 0 < q, q ≤ (r+1) * (Fintype.card α)^r ∧
      ∃ word : Fin q → α, ∀ j : Fin q,
        P (fun i => word ⟨(j.val+i.val)%q, Nat.mod_lt _ hq⟩) := by
  classical
  let M := (Fintype.card α)^r
  let sample (j : Fin (M+1)) (i : Fin r) := s ((r+1)*j.val+i.val)
  obtain ⟨j,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt sample (by simp [M])
  obtain ⟨u,v,huv,h⟩ : ∃ u v : Fin (M+1), u < v ∧ sample u = sample v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j,k,hlt,he⟩
    · exact ⟨k,j,hgt,he.symm⟩
  let a := (r+1)*u.val
  let b := (r+1)*v.val
  let q := b-a
  have uv : u.val+1 ≤ v.val := huv
  have gap : a+(r+1) ≤ b := by
    simpa [a,b,Nat.mul_add] using Nat.mul_le_mul_left (r+1) uv
  have hq : 0 < q := by dsimp [q]; omega
  have hiq : r < q := by dsimp [q]; omega
  have bmax : b ≤ (r+1)*M := Nat.mul_le_mul_left _ (by omega)
  have bq : a+q = b := by dsimp [q]; omega
  refine ⟨q,hq,(Nat.sub_le b a).trans bmax,fun i => s (a+i.val),?_⟩
  intro j
  convert ok (a+j.val) using 1
  funext i
  change s (a+(j.val+i.val)%q) = s (a+j.val+i.val)
  by_cases hl : j.val+i.val < q
  · rw [Nat.mod_eq_of_lt hl, Nat.add_assoc]
  · let e := j.val+i.val-q
    have ej : e < r := by dsimp [e]; omega
    have eq' : (j.val+i.val)%q = e := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show j.val+i.val-q < q by omega)]
    rw [eq']
    have H := congrFun h (⟨e, ej⟩ : Fin r)
    change s (a+e) = s (b+e) at H
    rw [H]
    congr 1
    dsimp [e]
    omega


private theorem path_exits {α : Type*} {r : α → α → Prop} {u v : α}
    (path : Relation.ReflTransGen r u v) (P : α → Prop) (hu : P u) (hv : ¬ P v) :
    ∃ x y, P x ∧ ¬ P y ∧ r x y := by
  induction path with
  | refl => exact (hv hu).elim
  | @tail b c hpath edge ih =>
    by_cases h : P b
    · exact ⟨b,c,h,hv,edge⟩
    · exact ih h

/-- Every cut in a strongly connected digraph admits arcs crossing in both directions. -/
theorem crosses_cut (out : ℤ → Finset ℤ)
    (hconn : ∀ v w, Relation.ReflTransGen (fun i j => j ∈ out i) v w) (b : ℤ) :
    (∃ x y, x ≤ b ∧ b < y ∧ y ∈ out x) ∧
      (∃ x y, b < x ∧ y ≤ b ∧ y ∈ out x) := by
  constructor
  · simpa only [not_le] using
      path_exits (hconn b (b+1)) (· ≤ b) (by omega) (by omega)
  · simpa only [not_lt] using
      path_exits (hconn (b+1) b) (b < ·) (by omega) (by omega)


private theorem card_shift {A B : Finset ℤ} {t : ℤ} (h : ∀ y, y ∈ A ↔ y+t ∈ B) :
    A.card = B.card := by
  have eq : A.image (·+t) = B := by
    ext y
    simpa only [mem_image] using (show (∃ z ∈ A, z+t=y) ↔ y ∈ B from by
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact (h _).mp hz
      · intro hy
        exact ⟨y-t,(h _).mpr (by simpa using hy),by simp⟩)
  rw [← eq, card_image_of_injective _ (add_left_injective t)]

/-- Every example, including a nonperiodic one, has minimum outdegree strictly below its bandwidth. -/
theorem excludes_saturated (out : ℤ → Finset ℤ) (hg : exampleGraph out) (W : ℕ)
    (hw : 1 < W) (bound : ∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W)
    (deg : ∀ x, W ≤ (out x).card) : False := by
  classical
  let r := 2*W+1
  let s (n : ℕ) := Finset.univ.filter (fun d : Fin r => (n:ℤ)+d.val-W ∈ out n)
  let P (w : Fin r → Finset (Fin r)) := ∃ k : ℕ, ∀ i, w i = s (k+i.val)
  obtain ⟨q,hq,_,word,occ⟩ := cyclic_windows r P s (fun k => ⟨k,fun _ => rfl⟩)
  let idx (x : ℤ) : Fin q := ⟨(x%q).toNat,by
    have := Int.emod_nonneg x (by omega : (q:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by omega : 0 < (q:ℤ))
    omega⟩
  have modval (x : ℤ) : ((idx x).val:ℤ) = x%q := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have shift (x : ℤ) (i : ℕ) : idx (x+i) = ⟨((idx x).val+i)%q, Nat.mod_lt _ hq⟩ := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [modval]
    simp only [← Int.ofNat_mod_ofNat,Nat.cast_add,modval]
    exact (Int.emod_add_emod _ _ _).symm
  let graph (x : ℤ) : Finset ℤ := (word (idx x)).image fun d => x+d.val-W
  have band (x y : ℤ) (h : y ∈ graph x) : x-W ≤ y ∧ y ≤ x+W := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp h
    have hd := d.isLt
    dsimp [r] at hd
    omega
  have per (x d : ℤ) : x+q+d ∈ graph (x+q) ↔ x+d ∈ graph x := by
    have ix : idx (x+q) = idx x := by apply Fin.ext; simp [idx]
    simp only [graph,ix,mem_image]
    constructor <;> rintro ⟨j,hj,e⟩ <;> exact ⟨j,hj,by omega⟩
  have model (x : ℤ) : ∃ t : ℤ, ∀ u : ℤ, x-W ≤ u → u ≤ x+W →
      ∀ y : ℤ, y ∈ graph u ↔ y+t ∈ out (u+t) := by
    obtain ⟨k,hk⟩ := occ (idx (x-W))
    let t := (k:ℤ)-(x-W)
    refine ⟨t,?_⟩
    intro u hu lo y
    let i : Fin r := ⟨(u-(x-W)).toNat,by dsimp [r]; omega⟩
    have iu : (x-W)+i.val = u := by dsimp [i]; omega
    have it : (u+t) = ((k+i.val:ℕ):ℤ) := by dsimp [t]; omega
    have letter : word (idx u) = s (k+i.val) := by
      rw [← iu,shift]
      exact hk i
    change (y ∈ (word (idx u)).image (fun d => u+d.val-W)) ↔ _
    rw [letter,it]
    constructor
    · intro hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      have h := (mem_filter.mp hd).2
      change ((k+i.val:ℕ):ℤ)+d.val-W ∈ out _ at h
      convert h using 1; omega
    · intro hy
      have hb := bound _ _ hy
      let d : Fin r := ⟨(y-u+W).toNat,by dsimp [r]; omega⟩
      refine mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · convert hy using 1; dsimp [d]; omega
      · dsimp [d]; omega
  obtain ⟨loop,orient,conn,_,tight⟩ := hg
  apply no_periodic_saturated hq hw per _ _ band _ _ _
  · intro x hx
    obtain ⟨t,hm⟩ := model x
    exact loop _ ((hm x (by omega) (by omega) x).mp hx)
  · intro x y he rev
    obtain ⟨t,hm⟩ := model x
    obtain ⟨lo,hi⟩ := band _ _ he
    exact orient _ _ ((hm x (by omega) (by omega) y).mp he) ((hm y lo hi x).mp rev)
  · intro x
    obtain ⟨t,hm⟩ := model x
    rw [card_shift (hm x (by omega) (by omega))]
    exact deg _
  · intro x
    obtain ⟨t,hm⟩ := model x
    have center := hm x (by omega) (by omega)
    calc
      _ = (second out (x+t)).card := by
        apply card_shift (t:=t)
        intro z
        simp only [second,mem_sdiff,mem_biUnion]
        rw [center]
        apply and_congr_left
        intro _
        constructor
        · rintro ⟨y,hy,hz⟩
          have b := band _ _ hy
          exact ⟨y+t,(center _).mp hy,(hm y b.1 b.2 z).mp hz⟩
        · rintro ⟨y,hy,hz⟩
          have hy' : y-t ∈ graph x := (center _).mpr (by simpa using hy)
          have b := band _ _ hy'
          exact ⟨y-t,hy',(hm _ b.1 b.2 _).mpr (by simpa using hz)⟩
      _ = (out (x+t)).card := (tight _).symm
      _ = _ := (card_shift center).symm
  · obtain ⟨t,hm⟩ := model 0
    obtain ⟨⟨a,b,ha,hb,e⟩,⟨c,d,hc,hd,f⟩⟩ := crosses_cut out conn t
    have bab := bound _ _ e
    have bcd := bound _ _ f
    exact ⟨⟨a-t,b-t,by omega,by omega,(hm _ (by omega) (by omega) _).mpr (by simpa using e)⟩,
      ⟨c-t,d-t,by omega,by omega,(hm _ (by omega) (by omega) _).mpr (by simpa using f)⟩⟩

end LineSaturation

namespace OMA.R_mse_4941096_R5
open OMA.S_mse_4941096

/-- The case with one unit between minimum outdegree and least bandwidth. -/
def H1 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ W : ℕ,
  (∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W) →
  (∀ w : ℕ, (∀ x y, y ∈ out x → x-w ≤ y ∧ y ≤ x+w) → W ≤ w) →
  ∀ v : ℤ, (∀ u, (out v).card ≤ (out u).card) → (out v).card + 1 = W → False

/-- The remaining sparse case, with a gap of at least two. -/
def H2 : Prop := ∀ out : ℤ → Finset ℤ, exampleGraph out → ∀ W : ℕ,
  (∀ x y, y ∈ out x → x-W ≤ y ∧ y ≤ x+W) →
  (∀ w : ℕ, (∀ x y, y ∈ out x → x-w ≤ y ∧ y ≤ x+w) → W ≤ w) →
  ∀ v : ℤ, (∀ u, (out v).card ≤ (out u).card) → (out v).card + 2 ≤ W → False

theorem main : H1 → H2 → type_of% @OMA.S_mse_4941096.main := by
  classical
  rintro one sparse ⟨out,hg⟩
  let band (w : ℕ) := ∀ x y, y ∈ out x → x-w ≤ y ∧ y ≤ x+w
  have ex : ∃ w, band w := hg.2.2.2.1
  let W := Nat.find ex
  have least : band W ∧ ∀ w, band w → W ≤ w := ⟨Nat.find_spec ex,fun _ h => Nat.find_min' ex h⟩
  have width : 1 < W := by
    obtain ⟨⟨a,b,ha,hb,e⟩,⟨c,d,hc,hd,f⟩⟩ := LineSaturation.crosses_cut out hg.2.2.1 0
    have := least.1 _ _ e
    have := least.1 _ _ f
    by_contra h
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 := by omega
    exact hg.2.1 _ _ e f
  have has : ∃ d : ℕ, ∃ v : ℤ, (out v).card = d := ⟨_,0,rfl⟩
  obtain ⟨v,hv⟩ := Nat.find_spec has
  have minD (u : ℤ) : (out v).card ≤ (out u).card := hv ▸ Nat.find_min' has ⟨u,rfl⟩
  have lt : (out v).card < W := by
    by_contra hn
    have h : W ≤ (out v).card := by omega
    exact LineSaturation.excludes_saturated out hg W width least.1 (fun u => h.trans (minD u))
  by_cases eq : (out v).card+1=W
  · exact one out hg W least.1 least.2 v minD eq
  · exact sparse out hg W least.1 least.2 v minD (by omega)
end OMA.R_mse_4941096_R5
