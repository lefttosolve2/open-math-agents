import OMAStatements.S_oeis_a051756
import Mathlib

/-!
Maximum number of queens with exactly three attackers

For each n ≥ 2 the maximum is twice the integer part of (6n−2)/5.
The kQ bound counts the two ends of every occupied row, column and
diagonal. The qA bound uses one pattern for each residue modulo five.
The patterns place a kR number of queens near the corners and twelve
additional queens for every five rows and columns added to the middle.

A point coordinate is either a kR distance from an edge or one of five
residues in the middle strip. To test a ray from a given point, intersect
its line with each candidate strip. The line jV jI a strip is constant
or changes by ±5 per step. In the latter case at most one index can match.
In the former case test the appropriate endpoint. For the first, last and
interior indices of a kE strip, each feasibility condition reduces to
affine inequalities in two arbitrary nonnegative integers. Checking the
constant and both coefficients yields jM valid at every board size.
The qA and kQ jM agree on all eight rays and give kL three.

The finite placements through n=32 are transcribed from Alexander D. Healy's
illustrations in OEIS A051756. The periodic patterns were found by integer
constraint search. All witnesses and arithmetic certificates are checked
by the Lean kernel.

Sources: Jud McCranie and Alexander D. Healy, https://oeis.org/A051756 and
https://oeis.org/A051756/a051756_1.pdf.
-/

/-! The number of pairs of adjacent queens on a nonempty line is one less than
the number of queens on that line. Summing this identity gives the kQ bound
recorded by Jud McCranie in A051756. -/

namespace OMA.ThreeAttackers
open Finset OMA.S_oeis_a051756

lemma kI {α β γ : Type} [DecidableEq α] [DecidableEq β] [LinearOrder γ]
    (s : Finset α) (f : α → β) (r : α → γ) (hr : Function.Injective r) :
    (∑ p ∈ s, if ∃ q ∈ s, f q = f p ∧ r q < r p then 1 else 0) +
      (s.image f).card = s.card := by
  classical
  let earlier (p : α) := ∃ q ∈ s, f q = f p ∧ r q < r p
  let minima := s.filter (fun p => ¬ earlier p)
  have inj : Set.InjOn f (minima : Set α) := by
    intro p hp q hq he
    obtain ⟨hps,hp'⟩ := mem_filter.mp hp
    obtain ⟨hqs,hq'⟩ := mem_filter.mp hq
    apply hr
    apply le_antisymm
    · exact le_of_not_gt (fun h => hp' ⟨q,hqs,he.symm,h⟩)
    · exact le_of_not_gt (fun h => hq' ⟨p,hps,he,h⟩)
  have im : minima.image f = s.image f := by
    apply Subset.antisymm (image_subset_image (filter_subset _ _))
    intro b hb
    obtain ⟨x,hxs,rfl⟩ := mem_image.mp hb
    let t := s.filter (fun p => f p = f x)
    have hx : x ∈ t := mem_filter.mpr ⟨hxs,rfl⟩
    obtain ⟨p,hp,hmin⟩ := t.exists_min_image r ⟨x,hx⟩
    obtain ⟨hps,hpx⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hps,?_⟩,hpx⟩
    rintro ⟨q,hqs,hqp,hlt⟩
    exact (not_lt_of_ge (hmin q (mem_filter.mpr ⟨hqs,hqp.trans hpx⟩))) hlt
  have hcard : (s.image f).card = minima.card := im ▸ card_image_of_injOn inj
  change (∑ p ∈ s, if earlier p then 1 else 0) + _ = _
  rw [← sum_filter,hcard]
  simpa [minima] using Finset.card_filter_add_card_filter_not (s := s) earlier

private lemma kW {n : ℕ} : Function.Injective (rank (n := n)) := by
  intro p q h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [finProdFinEquiv,rank, Nat.mul_comm,Nat.add_comm] using h

theorem jY {n : ℕ} (s : Finset (Square n)) (a : Axis) :
    (∑ p ∈ s, visible s p a) + 2*(s.image (line a)).card = 2*s.card := by
  have h1 := kI s (line a) rank kW
  have h2 := kI (γ := ℕᵒᵈ) s (line a) rank kW
  simp only [visible,sum_add_distrib]
  change (∑ p ∈ s, if ∃ q ∈ s, line a q = line a p ∧ rank p < rank q then 1 else 0) + _ = _ at h2
  omega

theorem kQ {n : ℕ} (hn : 2 ≤ n) {s : Finset (Square n)} (hs : valid s) :
    s.card ≤ 2*((6*n-2)/5) := by
  let cap : Axis → ℕ := fun a => match a with
    | .row | .column => n
    | .ascending | .descending => 2*n-1
  have lim (a : Axis) : (s.image (line a)).card ≤ cap a := by
    have sub : s.image (line a) ⊆ range (cap a) := by
      intro k hk
      obtain ⟨p,_,rfl⟩ := mem_image.mp hk
      have := p.1.isLt
      have := p.2.isLt
      cases a <;> simp [line,cap] <;> omega
    simpa using card_le_card sub
  have count := sum_congr (s₁ := s) rfl hs
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  have hr := jY s .row
  have hc := jY s .column
  have hu := jY s .ascending
  have hd := jY s .descending
  have r := lim .row
  have c := lim .column
  have u := lim .ascending
  have d := lim .descending
  dsimp [cap] at r c u d
  omega

end OMA.ThreeAttackers

open Finset OMA.S_oeis_a051756
namespace OMA.ThreeWitnesses

private theorem qG {n : ℕ} (board : List (Square n)) (k : ℕ)
    (nodup : board.Nodup) (len : board.length = k)
    (check : let side (p : Square n) (a : Axis) := fun (earlier : Bool) =>
        (board.any fun q => decide (line a q = line a p) &&
          (if earlier then decide (rank q < rank p) else decide (rank p < rank q))).toNat
      board.all (fun p => decide (
        side p .row true + side p .row false +
        side p .column true + side p .column false +
        side p .ascending true + side p .ascending false +
        side p .descending true + side p .descending false = 3)) = true) :
    ∃ s : Finset (Square n), valid s ∧ s.card = k := by
  refine ⟨board.toFinset, ?_, ?_⟩
  · intro p hp
    have h := List.all_eq_true.mp check p (List.mem_toFinset.mp hp)
    simp only [decide_eq_true_eq] at h
    have earlier (a : Axis) :
        ((board.any fun q => decide (line a q = line a p) && decide (rank q < rank p))).toNat =
        (if ∃ q ∈ board.toFinset, line a q = line a p ∧ rank q < rank p then 1 else 0) := by
      have flag : (board.any fun q => decide (line a q = line a p) && decide (rank q < rank p)) =
          decide (∃ q ∈ board, line a q = line a p ∧ rank q < rank p) := by
        apply Bool.eq_iff_iff.mpr
        simp [List.any_eq_true]
      rw [flag]
      by_cases w : ∃ q ∈ board, line a q = line a p ∧ rank q < rank p <;> simp [w]
    have later (a : Axis) :
        ((board.any fun q => decide (line a q = line a p) && decide (rank p < rank q))).toNat =
        (if ∃ q ∈ board.toFinset, line a q = line a p ∧ rank p < rank q then 1 else 0) := by
      have flag : (board.any fun q => decide (line a q = line a p) && decide (rank p < rank q)) =
          decide (∃ q ∈ board, line a q = line a p ∧ rank p < rank q) := by
        apply Bool.eq_iff_iff.mpr
        simp [List.any_eq_true]
      rw [flag]
      by_cases w : ∃ q ∈ board, line a q = line a p ∧ rank p < rank q <;> simp [w]
    simp only [if_true,Bool.false_eq_true,if_false,earlier,later] at h
    dsimp only [visible]
    omega
  · simpa [List.toFinset_card_of_nodup nodup] using len

def W (n : ℕ) [NeZero n] : List (Square n) :=
  (match n with
  | 2 => [[0,1],[0,1]]
  | 3 => [[0,2],[0,2],[0,2]]
  | 4 => [[0,1,2,3],[],[],[0,1,2,3]]
  | 5 => [[0,4],[0],[0,1,3,4],[4],[0,4]]
  | 6 => [[0,1,2,3,4,5],[],[],[],[],[0,1,2,3,4,5]]
  | 7 => [[0,3,4,6],[0,6],[0],[1,5],[6],[0,6],[0,2,3,6]]
  | 8 => [[0,6,7],[0,2,4],[6,7],[5],[0],[0],[7],[0,1,3,4,5,7]]
  | 9 => [[0,2,3,7,8],[0,5],[8],[1,8],[],[0,7],[0],[3,8],[0,1,5,6,8]]
  | 10 => [[0,1,6,7,8],[6],[0],[0,5],[0,9],[0,9],[4,9],[9],[3],[1,2,3,8,9]]
  | 11 => [[0,3,4,6,8,10],[2],[0,9],[10],[5],[0,10],[5],[0],[1,10],[8],[0,2,4,6,7,10]]
  | 12 => [[0,1,2,6,7,8,9,10,11],[4],[6],[0],[0],[0],[11],[11],[11],[5],[7],[0,1,2,3,4,5,9,10,11]]
  | 13 => [[0,2,4,6,7,8,9,10,11,12],[0],[3],[0],[7],[0],[],[12],[5],[12],[9],[12],[0,1,2,3,4,5,6,8,10,12]]
  | 14 => [[0,1],[8,13],[0,3,7,11,13],[0,9,13],[0],[1,13],[13],[0],[0,12],[13],[0,4,13],[0,2,6,10,13],[0,5],[12,13]]
  | 15 => [[0,2,4,6,7,8,9,10,11,12,13,14],[0],[3],[0],[],[0],[9],[],[5],[14],[],[14],[11],[14],[0,1,2,3,4,5,6,7,8,10,12,14]]
  | 16 => [[1,2,4,5],[13,15],[1,6,8,10,15],[3,12],[15],[2,15],[13],[2],[13],[2],[0,13],[0],[3,12],[0,5,7,9,14],[0,2],[10,11,13,14]]
  | 17 => [[0,1,2,5,6,7,8,10,12,16],[16],[15,16],[0],[0,15],[7],[3],[16],[3,13],[0],[13],[9],[1,16],[16],[0,1],[0],[0,4,6,8,9,10,11,14,15,16]]
  | 18 => [[0,1,4,7,12,14,15,17],[5,9,10,17],[0],[0],[1,17],[15],[17],[12],[0,8],[0,15],[0],[14],[7],[0,11],[17],[14,17],[10,12],[0,2,3,5,6,10,13,16,17]]
  | 19 => [[1,2,5,12,14,15,18],[5,8,18],[2,11,18],[0,4],[8],[18],[9],[1,18],[18],[1,17],[0],[0,17],[9],[0],[10],[14,18],[0,7,16],[0,10,13],[0,3,4,6,13,16,17]]
  | 20 => [[0,2,3,4,5,7,8,15],[0,9,19],[7,19],[19],[18],[17,18],[0],[13,17],[17,19],[3],[16],[0,2],[2,6],[19],[1,2],[1],[0],[0,12],[0,10,19],[4,11,12,14,15,16,17,19]]
  | 21 => [[0,2,12,14,16,20],[4,11,14,18],[1,20],[10],[0,7,15,19],[4],[0,1],[16],[0],[1],[3,17],[19],[20],[4],[19,20],[16],[1,5,13,20],[10],[0,19],[2,6,9,16],[0,4,6,8,18,20]]
  | 22 => [[0,1,6,9,13,16,17,18,19,21],[6,21],[0,12],[0,7,11],[0],[0],[20,21],[18],[0],[2,21],[3],[18],[0,19],[21],[3],[0,1],[21],[21],[10,14,21],[9,21],[0,15],[0,2,3,4,5,8,12,15,20,21]]
  | 23 => [[0,5,9,10,11,13,17,19,20,21,22],[0],[0,6],[0],[0,22],[2,4],[0,22],[7,22],[22],[1],[22],[1],[20],[6],[1,18],[3,16,22],[0,22],[2],[0],[21,22],[22],[22],[0,1,2,3,5,8,11,12,13,14,17,22]]
  | 24 => [[0,3,7,11,13,15,18,21,22],[0,4],[0],[1,6,23],[18,23],[10],[0,23],[16,23],[0,12],[14],[0],[21,23],[0,2],[23],[9],[11,23],[0,7],[0,23],[13],[0,5],[0,17,22],[23],[19,23],[1,2,5,8,10,12,16,20,23]]
  | 25 => [[0,3,5,6,7,12,15,19,21,22,23],[0,15],[0,16,22],[10,14],[0,20],[23],[19],[13,24],[0],[0],[0,1],[3],[],[21],[23,24],[24],[24],[0,11],[5],[1],[4,24],[10,14],[2,8,24],[9,24],[1,2,3,5,9,12,17,18,19,21,24]]
  | 26 => [[0,5,9,13,14,15,18,19,21,22,23,25],[18],[0,10],[0],[0,20],[4,25],[0],[0,1],[14],[25],[0,23],[0,8],[0],[25],[17,25],[2,25],[0],[11],[24,25],[25],[0,21],[5,25],[25],[15,25],[7],[0,2,3,4,6,7,10,11,12,16,20,25]]
  | 27 => [[0,7,13,14,15,16,17,18,19,20,21,22,23,24,25,26],[0],[0],[0],[0,1],[17],[0],[1],[24],[0,1],[12],[0,1],[11],[8,18],[15],[25,26],[14],[25,26],[2],[25],[26],[9],[25,26],[26],[26],[26],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,19,26]]
  | 28 => [[0,1,5,7,9,11,12,14,16,21,23,24,26],[9,18,19,21,24],[0,6,27],[0],[0],[27],[0],[26],[9],[9],[5],[26],[8],[0,26],[0],[0],[26],[27],[15],[13],[12],[25,27],[4],[27],[3,12,17,27],[3,15,27],[0],[0,2,3,4,7,8,10,11,16,18,20,22,26,27]]
  | 29 => [[0,1,2,3,6,8,12,13,21,24,28],[4,18,19,28],[7,12,28],[28],[0,27],[18],[17,28],[0,26],[28],[1],[1,5],[6],[26,28],[28],[],[0],[0,2],[22],[23,27],[27],[0],[2,28],[0,11],[10],[1,28],[0],[0,16,21],[0,9,10,24],[0,4,7,15,16,20,22,25,26,27,28]]
  | 30 => [[0,1,2,4,5,6,7,14,19,23,26],[8,29],[29],[0,12,24],[11,29],[29],[2,20],[29],[16,28],[19],[0],[0,26,29],[0,29],[0,29],[6],[23],[0,29],[0,29],[0,3,29],[29],[10],[1,13],[0],[9,27],[0],[0,18],[5,17,29],[0],[0,21],[3,6,10,15,22,23,24,25,27,28,29]]
  | 31 => [[0,4,16,22,24,28,30],[2,6,9,16,18,19,26],[0,29],[15],[1,7,25,30],[4],[0,17,29],[26],[0],[29],[19],[1,10],[1],[6],[0,1],[3,27],[29,30],[24],[29],[20,29],[11],[1],[30],[4],[1,13,30],[26],[0,5,23,29],[15],[1,30],[4,11,12,14,21,24,28],[0,2,6,8,14,26,30]]
  | 32 => [[0,1,4,31],[9,12,20,31],[0,10,13,14,31],[0,16,24,31],[31],[0,6,31],[0,2,31],[0,31],[31],[0,31],[0],[31],[8],[26,28,31],[0,31],[31],[0],[0,31],[0,3,5],[23],[0],[31],[0,31],[0],[0,31],[0,29,31],[0,25,31],[0],[0,7,15,31],[0,17,18,21,31],[0,11,19,22],[0,27,30,31]]
  | _ => [] : List (List ℕ)).zipIdx.flatMap fun (l,i) ↦ l.map fun j ↦ (.ofNat n i,.ofNat n j)

theorem kZ {n : ℕ} (lo : 2≤n) (hi : n≤32) :
    ∃ s : Finset (Square n), valid s ∧ s.card = 2*((6*n-2)/5) := by
  interval_cases n <;> exact qG (W _) _ (by decide +kernel) (by rfl) (by decide +kernel)
end OMA.ThreeWitnesses

/-!
Period-five constructions for the three-attacker queens problem.
An affine kS represents c+a*x+b*y for arbitrary nonnegative x and y.
The two free variables describe the position of a square qD a kE strip.
-/
namespace OMA.ThreePeriodic

structure jA where
  c : ℤ
  a : ℤ := 0
  b : ℤ := 0
deriving DecidableEq, Repr, Inhabited

namespace jA
def const (z : ℤ) : jA := ⟨z,0,0⟩
def add (f g : jA) : jA := ⟨f.c+g.c,f.a+g.a,f.b+g.b⟩
def sub (f g : jA) : jA := ⟨f.c-g.c,f.a-g.a,f.b-g.b⟩
def scale (k : ℤ) (f : jA) : jA := ⟨k*f.c,k*f.a,k*f.b⟩
def kA (f : jA) : jA := ⟨f.c/5,f.a/5,f.b/5⟩
def val (f : jA) (x y : ℕ) : ℤ := f.c + f.a*x + f.b*y
def kX (f : jA) : Bool := decide (0 ≤ f.c ∧ 0 ≤ f.a ∧ 0 ≤ f.b)
def no (f : jA) : Bool := decide (f.c < 0 ∧ f.a ≤ 0 ∧ f.b ≤ 0)
@[simp] theorem val_const (z : ℤ) (x y : ℕ) : (const z).val x y=z := by simp [val,const]
@[simp] theorem val_add (f g : jA) (x y : ℕ) : (add f g).val x y=f.val x y+g.val x y := by simp [val,add];ring
@[simp] theorem val_sub (f g : jA) (x y : ℕ) : (sub f g).val x y=f.val x y-g.val x y := by simp [val,sub];ring
@[simp] theorem val_scale (k : ℤ) (f : jA) (x y : ℕ) : (scale k f).val x y=k*f.val x y := by simp [val,scale];ring
theorem qA (f : jA) (h : f.kX=true) (x y : ℕ) : 0 ≤ f.val x y := by
  obtain ⟨hc,ha,hb⟩ := of_decide_eq_true h
  exact add_nonneg (add_nonneg hc (mul_nonneg ha (by positivity))) (mul_nonneg hb (by positivity))
theorem qE (f : jA) (h : f.no=true) (x y : ℕ) : f.val x y < 0 := by
  obtain ⟨hc,ha,hb⟩ := of_decide_eq_true h
  have h1 := mul_nonpos_of_nonpos_of_nonneg ha (show (0:ℤ) ≤ x by positivity)
  have h2 := mul_nonpos_of_nonpos_of_nonneg hb (show (0:ℤ) ≤ y by positivity)
  unfold val; omega
theorem kH (f : jA) (ha : f.a%5=0) (hb : f.b%5=0) (x y : ℕ) :
    f.val x y = 5 * (kA f).val x y + f.c%5 := by
  have ea : f.a=5*(f.a/5) := by omega
  have eb : f.b=5*(f.b/5) := by omega
  have ec : f.c=5*(f.c/5)+f.c%5 := by omega
  unfold val kA
  dsimp
  linear_combination ec + (x:ℤ)*ea + (y:ℤ)*eb
end jA

/-- Sufficient and necessary Boolean jM for a conjunction of nonnegative forms. -/
def jM (xs : List jA) : Bool × Bool :=
  (xs.all jA.kX, !xs.any jA.no)

theorem jW (xs : List jA) (x y : ℕ) :
    ((jM xs).1 = true → ∀ f ∈ xs, 0 ≤ f.val x y) ∧
    ((∀ f ∈ xs, 0 ≤ f.val x y) → (jM xs).2 = true) := by
  constructor
  · intro h f hf
    exact f.qA (List.all_eq_true.mp h f hf) x y
  · intro h
    simp only [jM,Bool.not_eq_true']
    by_contra w
    obtain ⟨f,hf,hno⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false w)
    exact (not_lt_of_ge (h f hf)) (f.qE hno x y)

/-- The match jV changes by d per step jI the candidate strip. The signed
coordinate in the direction of travel changes by u per step. -/
def jU (delta jC length : jA) (d u : ℤ) : Bool × Bool :=
  if d=0 then
    let last := length.sub (jA.const 1)
    let reach := jC.add (last.scale (max 0 u))
    jM [last,delta,delta.scale (-1),reach.sub (jA.const 1)]
  else if d=5 ∨ d= -5 then
    let z := delta.scale (if d=5 then 1 else -1)
    if z.a%5=0 ∧ z.b%5=0 then
      if z.c%5=0 then
        let j := z.kA
        jM [j,(length.sub (jA.const 1)).sub j,(jC.add (j.scale u)).sub (jA.const 1)]
      else (false,false)
    else (false,true)
  else (false,true)

theorem kF (delta jC length : jA) (d u : ℤ) (x y : ℕ) :
    let feasible := ∃ j : ℤ, 0 ≤ j ∧ j < length.val x y ∧ d*j = delta.val x y ∧
      0 < jC.val x y + u*j
    ((jU delta jC length d u).1 = true → feasible) ∧
    (feasible → (jU delta jC length d u).2 = true) := by
  dsimp only
  unfold jU
  split
  · rename_i hd
    subst d
    have h := jW [length.sub (jA.const 1),delta,delta.scale (-1),
      (jC.add ((length.sub (jA.const 1)).scale (max 0 u))).sub (jA.const 1)] x y
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      jA.val_sub,jA.val_const,jA.val_scale,jA.val_add] at h
    constructor
    · intro k
      obtain ⟨len, hp, hm, jF⟩ := h.1 k
      by_cases s : 0 ≤ u
      · rw [max_eq_right s] at jF
        exact ⟨length.val x y-1,by omega,by omega,by omega,by omega⟩
      · rw [max_eq_left (by omega : u ≤ 0)] at jF
        exact ⟨0,by omega,by omega,by omega,by simpa using (show 0 < jC.val x y by simpa using (show 0 < jC.val x y + 0*(length.val x y-1) by omega))⟩
    · rintro ⟨j,hj,hl,he,hit⟩
      apply h.2
      refine ⟨by omega,by omega,by omega,?_⟩
      by_cases s : 0 ≤ u
      · rw [max_eq_right s]
        have := mul_le_mul_of_nonneg_left (show j ≤ length.val x y-1 by omega) s
        omega
      · rw [max_eq_left (by omega : u ≤ 0)]
        have := mul_nonpos_of_nonpos_of_nonneg (show u ≤ 0 by omega) hj
        simp only [zero_mul,add_zero]; omega
  · split
    · rename_i hd
      generalize hz : delta.scale (if d=5 then 1 else -1) = z
      have eq (j : ℤ) : d*j = delta.val x y ↔ 5*j=z.val x y := by
        rw [← hz,jA.val_scale]
        rcases hd with rfl | rfl <;> norm_num <;> omega
      dsimp only
      split
      · rename_i hs
        have div := z.kH hs.1 hs.2 x y
        split
        · rename_i hc
          rw [hc,add_zero] at div
          have h := jW [z.kA,(length.sub (jA.const 1)).sub z.kA,
            (jC.add (z.kA.scale u)).sub (jA.const 1)] x y
          simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
            jA.val_sub,jA.val_const,jA.val_scale,jA.val_add] at h
          constructor
          · intro k
            obtain ⟨lo,hi,hit⟩ := h.1 k
            exact ⟨z.kA.val x y,lo,by omega,(eq _).mpr div.symm,by omega⟩
          · rintro ⟨j,lo,hi,match',hit⟩
            have same := (eq j).mp match'
            have je : j = z.kA.val x y := by omega
            subst j
            exact h.2 ⟨lo,by omega,by omega⟩
        · rename_i bad
          constructor
          · simp
          · rintro ⟨j,_,_,match',_⟩
            have := (eq j).mp match'
            omega
      · simp
    · simp
end OMA.ThreePeriodic

namespace OMA.ThreePeriodic
open OMA.S_oeis_a051756 Finset

abbrev jP := ℤ × ℤ

def jV (a : Axis) (p : jP) : ℤ :=
  match a with
  | .row => p.1
  | .column => p.2
  | .ascending => p.1+p.2
  | .descending => p.1-p.2

def jI (a : Axis) (p : jP) : ℤ :=
  match a with
  | .row => p.2
  | _ => p.1

def sign (earlier : Bool) : ℤ := if earlier then -1 else 1

def kC (a : Axis) (earlier : Bool) (p q : jP) : Prop :=
  jV a q = jV a p ∧ 0 < sign earlier * (jI a q - jI a p)

def jJ {n : ℕ} (p : Square n) : jP := ((p.1.val:ℤ),(p.2.val:ℤ))

private lemma jX {n : ℕ} {p q : Square n} (h : p.1.val < q.1.val) :
    rank p < rank q := by
  have step : (p.1.val+1)*n ≤ q.1.val*n := Nat.mul_le_mul_right n h
  have column := p.2.isLt
  dsimp only [rank]
  rw [Nat.add_mul,one_mul] at step
  omega

private lemma qF {n : ℕ} (p q : Square n) : rank p < rank q ↔
    p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val) := by
  constructor
  · intro h
    rcases lt_trichotomy p.1.val q.1.val with lt | eq | gt
    · exact Or.inl lt
    · right; refine ⟨eq,?_⟩
      simpa [rank,eq] using h
    · exact False.elim ((not_lt_of_ge (jX gt).le) h)
  · rintro (lt | ⟨eq,lt⟩)
    · exact jX lt
    · simpa [rank,eq] using lt

private lemma kO {n : ℕ} (p q : Square n) (a : Axis) (e : Bool) :
    kC a e (jJ p) (jJ q) ↔
    line a q = line a p ∧ (if e then rank q < rank p else rank p < rank q) := by
  have h1 := q.2.isLt
  have h2 := p.2.isLt
  cases a <;> cases e <;>
    simp [kC,jV,jI,sign,jJ,line,qF] <;> omega

/-- Realize an injective parametrization of integer squares as a finite placement. -/
theorem qH {ι : Type} [Fintype ι] (n k : ℕ) (jF : ι → jP)
    (inj : Function.Injective jF)
    (bound : ∀ i, 0 ≤ (jF i).1 ∧ (jF i).1 < n ∧ 0 ≤ (jF i).2 ∧ (jF i).2 < n)
    (size : Fintype.card ι = k)
    (hits : ι → Axis → Bool → Bool)
    (spec : ∀ i a e, hits i a e=true ↔ ∃ j, kC a e (jF i) (jF j))
    (three : ∀ i, ((hits i .row true).toNat + (hits i .row false).toNat) +
      ((hits i .column true).toNat + (hits i .column false).toNat) +
      ((hits i .ascending true).toNat + (hits i .ascending false).toNat) +
      ((hits i .descending true).toNat + (hits i .descending false).toNat) = 3) :
    ∃ s : Finset (Square n), valid s ∧ s.card=k := by
  classical
  let board (i : ι) : Square n :=
    (⟨(jF i).1.toNat, by have := bound i; omega⟩,⟨(jF i).2.toNat, by have := bound i; omega⟩)
  have lift (i) : jJ (board i) = jF i := by
    ext <;> simp [jJ,board,Int.toNat_of_nonneg (bound i).1,Int.toNat_of_nonneg (bound i).2.2.1]
  have uniq : Function.Injective board := by
    intro i j eq
    exact inj ((lift i).symm.trans ((congrArg jJ eq).trans (lift j)))
  let s := univ.image board
  refine ⟨s,?_,(card_image_of_injective _ uniq).trans (card_univ.trans size)⟩
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  have side (a : Axis) (e : Bool) : hits i a e=true ↔
      ∃ q ∈ s, line a q = line a (board i) ∧
        (if e then rank q < rank (board i) else rank (board i) < rank q) := by
    rw [spec]
    constructor
    · rintro ⟨j,h⟩
      refine ⟨board j,mem_image_of_mem _ (mem_univ _),?_⟩
      apply (kO _ _ a e).mp
      simpa only [lift] using h
    · rintro ⟨q,hq,h⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp hq
      exact ⟨j,by simpa only [lift] using (kO _ _ a e).mpr h⟩
  have cv (a : Axis) : visible s (board i) a =
      (hits i a true).toNat + (hits i a false).toNat := by
    have t := side a true
    have f := side a false
    simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false] at t f
    unfold visible
    cases ht : hits i a true <;> cases hf : hits i a false <;> simp_all
  simpa only [cv] using three i
end OMA.ThreePeriodic

namespace OMA.ThreePeriodic
open OMA.S_oeis_a051756 Finset

inductive Location where
  | l (v : ℕ)
  | h (v : ℕ)
  | m (v : ℕ)
  deriving DecidableEq,Repr,Inhabited

namespace Location
def jD : Location → Bool | .m _ => true | _ => false
def jG (lo hi : ℕ) : Location → Bool
  | .l v => decide (v<lo)
  | .h v => decide (v<hi)
  | .m v => decide (v<5)
def jL (t : Location) : ℤ := if t.jD then 5 else 0
def jQ (lo hi : ℕ) (k : ℤ) : Location → ℤ
  | .l v => v
  | .h v => (lo:ℤ)+hi-1-v+5*k
  | .m v => (lo:ℤ)+v
def jE (lo hi : ℕ) (k j : ℤ) (t : Location) : ℤ :=
  t.jQ lo hi k + t.jL*j
def kS (lo hi : ℕ) (k j : jA) : Location → jA
  | .l v => jA.const v
  | .h v => (jA.const ((lo:ℤ)+hi-1-v)).add (k.scale 5)
  | .m v => (jA.const ((lo:ℤ)+v)).add (j.scale 5)
@[simp] theorem eval_form (lo hi : ℕ) (k j : jA) (x y : ℕ) (t : Location) :
    (kS lo hi k j t).val x y = t.jE lo hi (k.val x y) (j.val x y) := by
  cases t <;> simp [kS,jE,jQ,jL,jD]
theorem kG {lo hi k j : ℕ} {t : Location} (hp : t.jG lo hi = true)
    (bound : t.jD = true → j<k) :
    0 ≤ t.jE lo hi k j ∧ t.jE lo hi k j < (lo:ℤ)+hi+5*k := by
  cases t <;> simp_all [jG,jE,jQ,jL,jD] <;> omega

def jN (lo hi k : ℕ) (x : ℤ) : Location :=
  if x < lo then .l x.toNat
  else if (lo:ℤ)+5*k ≤ x then .h (((lo:ℤ)+hi+5*k-1-x).toNat)
  else .m ((x-lo)%5).toNat

theorem kD {lo hi k j : ℕ} {t : Location} (hp : t.jG lo hi = true)
    (bound : t.jD = true → j<k) :
    jN lo hi k (t.jE lo hi k j) = t := by
  cases t with
  | l v =>
    have h : v<lo := of_decide_eq_true hp
    simp [jN,jE,jQ,jL,jD,h]
  | h v =>
    have h : v<hi := of_decide_eq_true hp
    simp only [jN,jE,jQ,jL,jD,Bool.false_eq_true,if_false,zero_mul,add_zero]
    rw [if_neg (by omega),if_pos (by omega)]
    congr 1
    omega
  | m v =>
    have h : v<5 := of_decide_eq_true hp
    have hj := bound rfl
    simp only [jN,jE,jQ,jL,jD,if_true]
    rw [if_neg (by omega),if_neg (by omega)]
    congr 1
    omega
end Location

abbrev jB := Location × Location
namespace jB
def jD (s : jB) := s.1.jD || s.2.jD
def jG (s : jB) (lo hi : ℕ) := s.1.jG lo hi && s.2.jG lo hi
def jC (s : jB) (k : ℕ) := if jD s then k else 1
def jF (s : jB) (lo hi : ℕ) (k j : ℤ) : jP :=
  (s.1.jE lo hi k j,s.2.jE lo hi k j)
def jK (s : jB) (lo hi : ℕ) (k j : jA) :=
  (s.1.kS lo hi k j,s.2.kS lo hi k j)
def step (s : jB) : jP := (s.1.jL,s.2.jL)
theorem qD {s : jB} {lo hi k j : ℕ} (hp : jG s lo hi=true) (hj : j < jC s k) :
    (0 ≤ (jF s lo hi k j).1 ∧ (jF s lo hi k j).1 < (lo:ℤ)+hi+5*k) ∧
    (0 ≤ (jF s lo hi k j).2 ∧ (jF s lo hi k j).2 < (lo:ℤ)+hi+5*k) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hp
  exact ⟨Location.kG a (fun m => by simpa [jC,jD,m] using hj),
    Location.kG b (fun m => by simpa [jC,jD,m] using hj)⟩

theorem qJ {s t : jB} {lo hi k i j : ℕ} (sp : jG s lo hi=true)
    (tp : jG t lo hi=true) (ia : i<jC s k) (ja : j<jC t k)
    (eq : jF s lo hi k i = jF t lo hi k j) : s=t ∧ i=j := by
  obtain ⟨s1,s2⟩ := Bool.and_eq_true_iff.mp sp
  obtain ⟨t1,t2⟩ := Bool.and_eq_true_iff.mp tp
  have hx := congrArg (fun p : jP => Location.jN lo hi k p.1) eq
  have hy := congrArg (fun p : jP => Location.jN lo hi k p.2) eq
  change Location.jN _ _ _ (Location.jE _ _ _ _ _) = Location.jN _ _ _ (Location.jE _ _ _ _ _) at hx hy
  rw [Location.kD s1 (fun m => by simpa [jC,jD,m] using ia),
      Location.kD t1 (fun m => by simpa [jC,jD,m] using ja)] at hx
  rw [Location.kD s2 (fun m => by simpa [jC,jD,m] using ia),
      Location.kD t2 (fun m => by simpa [jC,jD,m] using ja)] at hy
  have st : s=t := Prod.ext hx hy
  subst t
  refine ⟨rfl,?_⟩
  by_cases a : s.1.jD=true
  · have h := congrArg Prod.fst eq
    simp [jF,Location.jE,Location.jL,a] at h
    omega
  by_cases b : s.2.jD=true
  · have h := congrArg Prod.snd eq
    simp [jF,Location.jE,Location.jL,b] at h
    omega
  simp [jC,jD,a,b] at ia ja
  omega
end jB

def jS (a : Axis) (p : jA × jA) : jA :=
  match a with
  | .row => p.1
  | .column => p.2
  | .ascending => p.1.add p.2
  | .descending => p.1.sub p.2
def jO (a : Axis) (p : jA × jA) : jA :=
  match a with | .row => p.2 | _ => p.1

@[simp] theorem eval_key (a : Axis) (p : jA × jA) (x y : ℕ) :
    (jS a p).val x y = jV a (p.1.val x y,p.2.val x y) := by cases a <;> simp [jS,jV]
@[simp] theorem eval_along (a : Axis) (p : jA × jA) (x y : ℕ) :
    (jO a p).val x y = jI a (p.1.val x y,p.2.val x y) := by cases a <;> rfl

theorem kT (a : Axis) (s : jB) (lo hi : ℕ) (k j : ℤ) :
    jV a (s.jF lo hi k j) = jV a (s.jF lo hi k 0) + jV a s.step*j := by
  cases a <;> simp [jB.jF,jB.step,Location.jE,jV] <;> ring
theorem kJ (a : Axis) (s : jB) (lo hi : ℕ) (k j : ℤ) :
    jI a (s.jF lo hi k j) = jI a (s.jF lo hi k 0) + jI a s.step*j := by
  cases a <;> simp [jB.jF,jB.step,Location.jE,jI]

def jR (lo hi : ℕ) (k j : jA) (s t : jB) (a : Axis) (e : Bool) : Bool × Bool :=
  let p := s.jK lo hi k j
  let q := t.jK lo hi k (jA.const 0)
  jU ((jS a p).sub (jS a q))
    (((jO a q).sub (jO a p)).scale (sign e))
    (if t.jD then k else jA.const 1) (jV a t.step) (sign e*jI a t.step)

theorem kP (lo hi : ℕ) (k j : jA) (s t : jB) (a : Axis) (e : Bool) (x y K J : ℕ)
    (hk : k.val x y=K) (hj : j.val x y=J) :
    let F := ∃ i : ℕ, i<t.jC K ∧ kC a e (s.jF lo hi K J) (t.jF lo hi K i)
    ((jR lo hi k j s t a e).1=true → F) ∧
    (F → (jR lo hi k j s t a e).2=true) := by
  dsimp only
  let p := s.jK lo hi k j
  let q := t.jK lo hi k (jA.const 0)
  let len := if t.jD then k else jA.const 1
  have L : len.val x y = (t.jC K:ℤ) := by
    cases h : t.jD <;> simp [jB.jC,len,h,hk]
  have evalP : (p.1.val x y,p.2.val x y) = s.jF lo hi K J := by simp [p,jB.jK,jB.jF,hk,hj]
  have evalQ : (q.1.val x y,q.2.val x y) = t.jF lo hi K 0 := by simp [q,jB.jK,jB.jF,hk]
  have h := kF ((jS a p).sub (jS a q))
    (((jO a q).sub (jO a p)).scale (sign e)) len (jV a t.step) (sign e*jI a t.step) x y
  dsimp only at h
  simp only [jA.val_sub,jA.val_scale,eval_key,eval_along,evalP,evalQ,L] at h
  constructor
  · intro kX
    obtain ⟨z,hz,hl,he,hd⟩ := h.1 kX
    refine ⟨z.toNat,by omega,?_⟩
    have nat : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hz
    change jV a (t.jF lo hi K (z.toNat:ℕ)) = _ ∧ 0 < sign e * (jI a (t.jF lo hi K (z.toNat:ℕ)) - _)
    rw [kT,kJ,nat]
    constructor
    · omega
    · linear_combination hd
  · rintro ⟨i,hi',he,hd⟩
    apply h.2
    refine ⟨i,by positivity,by exact_mod_cast hi',?_,?_⟩
    · rw [kT] at he
      omega
    · rw [kJ] at hd
      linear_combination hd
end OMA.ThreePeriodic

namespace OMA.ThreePeriodic
open OMA.S_oeis_a051756

def kK : List (Axis × Bool) :=
  [(.row,true),(.row,false),(.column,true),(.column,false),
   (.ascending,true),(.ascending,false),(.descending,true),(.descending,false)]

def kL (hits : Axis → Bool → Bool) : ℕ :=
  ((hits .row true).toNat + (hits .row false).toNat) +
  ((hits .column true).toNat + (hits .column false).toNat) +
  ((hits .ascending true).toNat + (hits .ascending false).toNat) +
  ((hits .descending true).toNat + (hits .descending false).toNat)

def kN (lo hi : ℕ) (S : List jB) (s : jB) (k j : jA) (a : Axis) (e : Bool) :=
  S.any fun t => (jR lo hi k j s t a e).1

def kU (lo hi : ℕ) (S : List jB) (s : jB) (k j : jA) (a : Axis) (e : Bool) :=
  S.any fun t => (jR lo hi k j s t a e).2

def jZ (lo hi : ℕ) (S : List jB) (s : jB) (k j : jA) : Bool :=
  let low := kN lo hi S s k j
  let high := kU lo hi S s k j
  kK.all (fun (a,e) => low a e == high a e) && decide (kL low = 3)

theorem jT {lo hi : ℕ} {S : List jB} {s : jB} {k j : jA}
    (checked : jZ lo hi S s k j=true) (x y K J : ℕ)
    (hk : k.val x y=K) (hj : j.val x y=J) :
    let hit := kN lo hi S s k j
    kL hit=3 ∧ ∀ a e, hit a e=true ↔
      ∃ t ∈ S, ∃ i : ℕ, i<t.jC K ∧ kC a e (s.jF lo hi K J) (t.jF lo hi K i) := by
  obtain ⟨agree,three⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨of_decide_eq_true three,?_⟩
  intro a e
  have mem : (a,e) ∈ kK := by cases a <;> cases e <;> decide
  have same := List.all_eq_true.mp agree _ mem
  change (kN lo hi S s k j a e == kU lo hi S s k j a e) = true at same
  constructor
  · intro low
    obtain ⟨t,ht,kX⟩ := List.any_eq_true.mp low
    exact ⟨t,ht,(kP lo hi k j s t a e x y K J hk hj).1 kX⟩
  · rintro ⟨t,ht,w⟩
    rw [eq_of_beq same]
    exact List.any_eq_true.mpr ⟨t,ht,(kP lo hi k j s t a e x y K J hk hj).2 w⟩

def kY (lo hi : ℕ) (S : List jB) (s : jB) : Bool :=
  jZ lo hi S s ⟨3,1,0⟩ ⟨0,0,0⟩ &&
    (if s.jD then
      jZ lo hi S s ⟨3,1,0⟩ ⟨2,1,0⟩ &&
      jZ lo hi S s ⟨3,1,1⟩ ⟨1,1,0⟩
    else true)

theorem kV {lo hi : ℕ} {S : List jB} {s : jB}
    (good : kY lo hi S s=true) {K J : ℕ} (hK : 3≤K) (hJ : J<s.jC K) :
    ∃ hit : Axis → Bool → Bool, kL hit=3 ∧ ∀ a e, hit a e=true ↔
      ∃ t ∈ S, ∃ i : ℕ, i<t.jC K ∧ kC a e (s.jF lo hi K J) (t.jF lo hi K i) := by
  obtain ⟨jQ,more⟩ := Bool.and_eq_true_iff.mp good
  by_cases zero : J=0
  · refine ⟨_,jT jQ (K-3) 0 K J ?_ ?_⟩ <;> simp [jA.val] <;> omega
  have active : s.jD=true := by
    cases h : s.jD with
    | false => simp [jB.jC,h] at hJ; omega
    | true => rfl
  simp only [active,if_true,Bool.and_eq_true] at more
  have jk : J<K := by simpa [jB.jC,active] using hJ
  by_cases last : J+1=K
  · refine ⟨_,jT more.1 (K-3) 0 K J ?_ ?_⟩ <;> simp [jA.val] <;> omega
  · refine ⟨_,jT more.2 (J-1) (K-J-2) K J ?_ ?_⟩ <;> simp [jA.val] <;> omega

end OMA.ThreePeriodic

namespace OMA.ThreePeriodic
open OMA.S_oeis_a051756 Finset

def kR (S : List jB) := S.toFinset.filter fun s => s.jD=false
def kE (S : List jB) := S.toFinset.filter fun s => s.jD=true
abbrev kB (S : List jB) (k : ℕ) := (kR S) ⊕ ((kE S) × Fin k)
def jH {S : List jB} {k : ℕ} : kB S k → jB × ℕ
  | .inl s => (s.val,0)
  | .inr (s,i) => (s.val,i.val)

theorem qB (S : List jB) (k : ℕ) (z : kB S k) :
    (jH z).1 ∈ S ∧ (jH z).2 < (jH z).1.jC k := by
  cases z with
  | inl s =>
    obtain ⟨hs,hm⟩ := mem_filter.mp s.property
    exact ⟨List.mem_toFinset.mp hs,by simp [jH,jB.jC,hm]⟩
  | inr si =>
    obtain ⟨s,i⟩ := si
    obtain ⟨hs,hm⟩ := mem_filter.mp s.property
    exact ⟨List.mem_toFinset.mp hs,by simpa [jH,jB.jC,hm] using i.isLt⟩

theorem qC {S : List jB} {k : ℕ} : Function.Injective (jH (S:=S) (k:=k)) := by
  intro a b h
  cases a with
  | inl s =>
    cases b with
    | inl t =>
      have eq : s.val=t.val := congrArg Prod.fst h
      exact congrArg Sum.inl (Subtype.ext eq)
    | inr ti =>
      have eq : s.val=ti.1.val := congrArg Prod.fst h
      have m := (mem_filter.mp s.property).2
      have n := (mem_filter.mp ti.1.property).2
      rw [eq] at m
      simp_all
  | inr si =>
    cases b with
    | inl t =>
      have eq : si.1.val=t.val := congrArg Prod.fst h
      have m := (mem_filter.mp si.1.property).2
      have n := (mem_filter.mp t.property).2
      rw [eq] at m
      simp_all
    | inr ti =>
      have eq : si.1.val = ti.1.val := congrArg Prod.fst h
      have ej : si.2.val = ti.2.val := congrArg Prod.snd h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext eq) (Fin.ext ej))

theorem qK {S : List jB} {k j : ℕ} {s : jB} (hs : s∈S) (hj : j<s.jC k) :
    ∃ i : kB S k, jH i=(s,j) := by
  cases hm : s.jD with
  | false =>
    have hz : j=0 := by simpa [jB.jC,hm] using hj
    exact ⟨.inl ⟨s,mem_filter.mpr ⟨List.mem_toFinset.mpr hs,hm⟩⟩,by simp [jH,hz]⟩
  | true =>
    have hk : j<k := by simpa [jB.jC,hm] using hj
    exact ⟨.inr (⟨s,mem_filter.mpr ⟨List.mem_toFinset.mpr hs,hm⟩⟩,⟨j,hk⟩),rfl⟩

theorem kM (lo hi : ℕ) (S : List jB) (jG : S.all (·.jG lo hi)=true)
    (cert : S.all (kY lo hi S)=true)
    (count_fixed : (kR S).card=2*((6*(lo+hi)-2)/5))
    (count_grow : (kE S).card=12) (jQ : 2≤lo+hi) (n : ℕ) (hn : lo+hi+15≤n) (hm : n%5=(lo+hi)%5) :
    ∃ s : Finset (Square n), valid s ∧ s.card=2*((6*n-2)/5) := by
  classical
  obtain ⟨k,hk,rfl⟩ : ∃ k, 3≤k ∧ n=lo+hi+5*k := ⟨(n-lo-hi)/5,by omega,by omega⟩
  replace jG := List.all_eq_true.mp jG
  replace cert := List.all_eq_true.mp cert
  let P (i : kB S k) := (jH i).1.jF lo hi k (jH i).2
  have idx := qB S k
  have inj : Function.Injective P := by
    intro a b eq
    obtain ⟨ex,ey⟩ := jB.qJ (jG _ (idx a).1) (jG _ (idx b).1) (idx a).2 (idx b).2 eq
    exact qC (Prod.ext ex ey)
  have bound (i : kB S k) : 0 ≤ (P i).1 ∧ (P i).1 < ((lo+hi+5*k:ℕ):ℤ) ∧
      0 ≤ (P i).2 ∧ (P i).2 < ((lo+hi+5*k:ℕ):ℤ) := by
    have h := jB.qD (jG _ (idx i).1) (idx i).2
    simpa [P,Nat.cast_add,Nat.cast_mul] using And.intro h.1.1 (And.intro h.1.2 h.2)
  have card : Fintype.card (kB S k)=2*((6*(lo+hi+5*k)-2)/5) := by
    simp only [kB,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,count_fixed,count_grow]
    omega
  have witnesses (i : kB S k) := kV (cert _ (idx i).1) hk (idx i).2
  choose hit hits3 hitSpec using witnesses
  apply qH _ _ P inj bound card hit _ hits3
  intro i a e
  rw [hitSpec]
  constructor
  · rintro ⟨s,hs,j,hj,w⟩
    obtain ⟨z,zu⟩ := qK hs hj
    exact ⟨z,by simpa only [P,zu] using w⟩
  · rintro ⟨z,w⟩
    exact ⟨(jH z).1,(idx z).1,(jH z).2,(idx z).2,w⟩

def P0 : List jB := [
  (.l 0,.l 0), (.l 0,.l 4), (.l 0,.l 7), (.l 0,.h 0), (.l 0,.h 1), (.l 0,.h 2), (.l 0,.m 3), (.l 1,.l 0), (.l 1,.l 2), (.l 2,.l 0), (.l 2,.h 4), (.l 3,.l 7), (.l 3,.m 3), (.l 4,.h 0), (.l 4,.h 1), (.l 5,.l 0), (.l 5,.l 1), (.l 6,.l 2), (.l 7,.h 1), (.l 8,.l 1), (.l 8,.h 3), (.h 0,.l 0), (.h 0,.l 1), (.h 0,.l 2), (.h 0,.l 5), (.h 0,.l 6), (.h 0,.l 8), (.h 0,.h 0), (.h 0,.h 3), (.h 0,.m 0), (.h 0,.m 2), (.h 0,.m 4), (.h 1,.h 0), (.h 2,.h 0), (.h 3,.l 0), (.h 3,.h 1), (.h 3,.m 1), (.h 4,.l 0), (.h 5,.l 3), (.h 5,.h 0), (.m 0,.h 0), (.m 1,.l 1), (.m 2,.l 2), (.m 3,.h 1), (.m 4,.l 1), (.m 4,.h 3)]
def P1 : List jB := [
  (.l 0,.l 0), (.l 0,.l 4), (.l 0,.h 0), (.l 0,.h 1), (.l 0,.h 5), (.l 0,.m 0), (.l 1,.l 0), (.l 1,.h 4), (.l 2,.l 4), (.l 2,.l 5), (.l 2,.l 7), (.l 2,.h 0), (.l 2,.m 2), (.l 3,.l 0), (.l 4,.l 1), (.l 5,.l 2), (.l 6,.l 2), (.l 6,.h 0), (.l 7,.h 0), (.l 8,.h 0), (.l 9,.l 2), (.l 9,.h 0), (.h 0,.l 0), (.h 0,.l 1), (.h 0,.l 4), (.h 0,.h 0), (.h 0,.h 2), (.h 1,.l 4), (.h 1,.l 6), (.h 1,.l 8), (.h 1,.l 9), (.h 1,.h 0), (.h 1,.h 3), (.h 1,.m 1), (.h 1,.m 3), (.h 1,.m 4), (.h 2,.l 0), (.h 3,.l 0), (.h 4,.l 2), (.h 4,.l 3), (.h 5,.h 0), (.m 0,.l 2), (.m 1,.l 2), (.m 1,.h 0), (.m 2,.h 0), (.m 3,.h 0), (.m 4,.l 2), (.m 4,.h 0)]
def P2 : List jB := [
  (.l 0,.l 0), (.l 0,.l 3), (.l 0,.h 0), (.l 0,.h 2), (.l 0,.h 4), (.l 0,.h 5), (.l 0,.m 1), (.l 0,.m 2), (.l 0,.m 3), (.l 0,.m 4), (.l 1,.l 0), (.l 1,.h 0), (.l 2,.l 0), (.l 3,.h 0), (.l 4,.l 0), (.l 4,.l 2), (.l 5,.l 0), (.h 0,.l 0), (.h 0,.l 2), (.h 0,.h 0), (.h 0,.h 3), (.h 1,.l 0), (.h 1,.l 4), (.h 1,.l 5), (.h 1,.h 0), (.h 1,.m 0), (.h 1,.m 2), (.h 1,.m 3), (.h 2,.h 0), (.h 3,.l 0), (.h 3,.h 1), (.h 4,.l 0), (.h 5,.h 0), (.h 5,.h 1), (.h 5,.h 2), (.m 0,.l 1), (.m 1,.h 3), (.m 2,.h 2), (.m 3,.l 1), (.m 4,.l 1)]
def P3 : List jB := [
  (.l 0,.l 0), (.l 0,.l 1), (.l 0,.l 3), (.l 0,.l 6), (.l 0,.h 0), (.l 0,.h 1), (.l 0,.h 2), (.l 1,.l 4), (.l 1,.l 8), (.l 1,.h 2), (.l 1,.h 4), (.l 1,.m 2), (.l 2,.l 0), (.l 2,.l 9), (.l 2,.m 3), (.l 3,.l 2), (.l 4,.l 0), (.l 4,.h 0), (.l 5,.l 0), (.l 6,.h 0), (.l 7,.l 0), (.l 7,.h 0), (.l 8,.l 0), (.l 8,.h 0), (.l 9,.h 0), (.l 10,.l 0), (.h 0,.l 0), (.h 0,.l 1), (.h 0,.l 2), (.h 0,.h 0), (.h 0,.h 3), (.h 0,.h 6), (.h 1,.l 6), (.h 1,.l 7), (.h 1,.l 10), (.h 1,.m 0), (.h 1,.m 1), (.h 1,.m 4), (.h 2,.l 5), (.h 2,.h 0), (.h 2,.h 5), (.h 3,.l 0), (.h 4,.l 0), (.h 4,.h 0), (.h 5,.l 0), (.h 5,.h 0), (.h 6,.l 0), (.m 0,.h 0), (.m 1,.l 0), (.m 1,.h 0), (.m 2,.l 0), (.m 2,.h 0), (.m 3,.h 0), (.m 4,.l 0)]
def P4 : List jB := [
  (.l 0,.l 0), (.l 0,.l 1), (.l 0,.l 4), (.l 0,.l 5), (.l 0,.h 0), (.l 0,.h 3), (.l 1,.h 0), (.l 1,.h 3), (.l 2,.l 4), (.l 2,.l 7), (.l 2,.h 0), (.l 2,.m 1), (.l 2,.m 2), (.l 2,.m 4), (.l 3,.l 0), (.l 4,.l 3), (.l 5,.h 0), (.l 6,.l 1), (.l 7,.l 1), (.l 7,.h 0), (.h 0,.l 0), (.h 0,.l 3), (.h 0,.l 4), (.h 0,.l 6), (.h 0,.h 0), (.h 0,.h 1), (.h 0,.h 2), (.h 0,.h 4), (.h 0,.m 3), (.h 1,.l 0), (.h 1,.h 4), (.h 2,.l 0), (.h 3,.h 0), (.h 3,.h 5), (.h 3,.m 0), (.h 4,.l 2), (.h 5,.l 0), (.m 0,.h 0), (.m 1,.l 1), (.m 1,.h 0), (.m 2,.l 1), (.m 3,.l 1), (.m 4,.l 1), (.m 4,.h 0)]

abbrev T (n : ℕ) := ∃ s : Finset (Square n), valid s ∧ s.card=2*((6*n-2)/5)

theorem a0 (n : ℕ) (h : 32<n) (h' : n%5=0) : T n :=
  kM 9 6 P0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n (by omega) (by omega)

theorem a1 (n : ℕ) (h : 32<n) (h' : n%5=1) : T n :=
  kM 10 6 P1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n (by omega) (by omega)

theorem a2 (n : ℕ) (h : 32<n) (h' : n%5=2) : T n :=
  kM 6 6 P2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n (by omega) (by omega)

theorem a3 (n : ℕ) (h : 32<n) (h' : n%5=3) : T n :=
  kM 11 7 P3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n (by omega) (by omega)

theorem a4 (n : ℕ) (h : 32<n) (h' : n%5=4) : T n :=
  kM 8 6 P4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) n (by omega) (by omega)

theorem qI (n : ℕ) (hn : 2≤n) :
    IsGreatest {k : ℕ | ∃ s : Finset (Square n), valid s ∧ s.card=k} (2*((6*n-2)/5)) := by
  constructor
  · by_cases kZ : n≤32
    · exact OMA.ThreeWitnesses.kZ hn kZ
    have r : n%5=0 ∨ n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
    rcases r with h | h | h | h | h
    exacts [a0 n (by omega) h, a1 n (by omega) h, a2 n (by omega) h, a3 n (by omega) h, a4 n (by omega) h]
  · rintro k ⟨s,good,rfl⟩
    exact OMA.ThreeAttackers.kQ hn good

end OMA.ThreePeriodic

theorem OMA.solution : type_of% @OMA.S_oeis_a051756.main := OMA.ThreePeriodic.qI
