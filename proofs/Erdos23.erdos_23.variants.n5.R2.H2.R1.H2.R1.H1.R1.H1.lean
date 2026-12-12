import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Bitwise

-- Step Erdos23.erdos_23.variants.n5.R2.H2.R1.H2.R1.H1.R1.H1 of the structural reduction by @bmbernie
/-
Let u have degree eleven. Index its independent neighborhood Y and the
remaining eleven vertices X separately. Every y in Y induces on X an
independent row of weight at least five. Saturation at u covers X by the
rows. For a coloring of X, optimize each y independently, paying also
for the edge to u. All global costs are doubled.

The order-23 statement is due to the reduction by @bmbernie. We use
only triangle-freeness, saturation, the minimum degree and the vertex u.

If X has at most nineteen edges we are done. Otherwise some x in X has
four neighbors. They are independent and disjoint from the row through
x. Select five vertices of that row. Only two points of X remain. Order
each block by its incidences with these two points. Triangle-freeness
bounds X by one of 56 times 35 explicitly constructed layouts.

For each layout, either count at most nineteen possible edges, or map it
into one of 146 upper graphs. A node tries two cuts. If both fail, one
of the eleven rows is expensive for their combined cost. Delete every
possible edge of that row. Either this leaves at most nineteen edges or
the smaller graph is covered by an earlier node after a relabeling. A
byte per subset checks the row inequalities in parallel. Twin exchanges
reduce the transition list to 675 relabelings. All tables, inequalities and permutations
are verified below by the kernel.
-/

open Finset
namespace Exterior23

abbrev V := Fin 11
abbrev Row := V → Bool
abbrev Matrix := V → Row

def bit (p : Bool) : ℕ := if p then 1 else 0

def row (m : ℕ) (i : V) : Bool := m.testBit i.val

def graph (g : ℕ) (i j : V) : Bool := g.testBit (11*i.val+j.val)

def total (f : V → ℕ) := ∑ i, f i

def weight (z : Row) : ℕ := total fun i => bit (z i)

def overlap (s z : Row) : ℕ := total fun i => bit (s i && z i)

def expense (s z : Row) : ℕ := min (overlap s z) (1 + overlap (fun i => !s i) z)

def internal (H : Matrix) (s : Row) : ℕ :=
  total fun i => total fun j => bit (H i j && s i && s j)

def mono (H : Matrix) (c : Row) : ℕ :=
  total fun i => total fun j => bit (H i j && c i == c j)

def score (H Z : Matrix) (c : Row) : ℕ := mono H c + 2 * total (fun r => expense c (Z r))

def Within (H K : Matrix) := ∀ i j, H i j → K i j

def Works (g : ℕ) : Prop := ∀ H Z : Matrix, Within H (graph g) →
    (∀ i, 5 ≤ weight (Z i)) →
    (∀ i j k, H j k → Z i j → Z i k → False) →
    ∃ c : Row, score H Z c < 40

private lemma pack {n : ℕ} (f : Fin n → Bool) :
    ∃ m : ℕ, m < 2^n ∧ ∀ i,m.testBit i.val = f i := by
  induction n with
  | zero => exact ⟨0, by decide, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨m,hm,h⟩ := ih (fun i => f i.succ)
    refine ⟨Nat.bit (f 0) m, ?_, Fin.cases ?_ (fun i => ?_)⟩
    · cases he : f 0 <;> simp [Nat.bit,pow_succ] <;> omega
    · exact Nat.testBit_bit_zero _ _
    · exact (Nat.testBit_bit_succ _ _ _).trans (h i)

/- A Lane bounds one base-256 digit and the contribution below that digit. -/
private def unitMask := ((2 : ℕ)^16384 - 1)/255

private def Lane (j k x y : ℕ) : Prop :=
  let b := 2^(8*j)
  y ≤ k ∧ b*y ≤ x % (b*256) ∧ 255 * (x % (b*256) - b*y) ≤ k * (b-1)

private lemma Lane.zero (j k : ℕ) : Lane j k 0 0 := by simp [Lane]

private lemma Lane.plus {j k l x y a b : ℕ}
    (hx : Lane j k x a) (hy : Lane j l y b) (hk : k+l < 256) :
    Lane j (k+l) (x+y) (a+b) := by
  let t := 2^(8*j)
  change a ≤ k ∧ t*a ≤ x%(t*256) ∧ 255 * (x%(t*256)-t*a) ≤ k*(t-1) at hx
  change b ≤ l ∧ t*b ≤ y%(t*256) ∧ 255 * (y%(t*256)-t*b) ≤ l*(t-1) at hy
  obtain ⟨ak,ax,hx⟩ := hx
  obtain ⟨bl,by',hy⟩ := hy
  have h₁ := Nat.mul_le_mul_left t (show a+b ≤ 255 by omega)
  have h₂ := Nat.mul_le_mul_right (t-1) (show k+l ≤ 255 by omega)
  have ht : t > 0 := by unfold t; positivity
  rw [mul_add] at h₁
  rw [add_mul] at h₂
  have small : x%(t*256) + y%(t*256) < t*256 := by omega
  unfold Lane
  dsimp only
  rw [show 2^(8*j) = t from rfl]
  rw [Nat.add_mod,Nat.mod_eq_of_lt small,mul_add,add_mul]
  exact ⟨by omega,by omega,by omega⟩

private lemma Lane.ones (j : ℕ) (hj : j < 2048) : Lane j 1 unitMask 1 := by
  have he (i : ℕ) : 255 ∣ (256:ℕ)^i-1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      have ht : 0 < (256:ℕ)^i := by positivity
      refine ⟨256*k+1,?_⟩
      rw [pow_succ]; omega
  let t := 2^(8*j)
  have htp : t ≠ 0 := by unfold t; positivity
  have ht : 255 ∣ t-1 := by simpa only [t,pow_mul,show (2:ℕ)^8=256 by decide] using he j
  obtain ⟨k,hk⟩ := ht
  let r := 2048 - (j+1)
  obtain ⟨p,hp⟩ := he r
  have hr : (256:ℕ)^r = 255*p + 1 := by
    have : 0 < (256:ℕ)^r := by positivity
    omega
  have eq : unitMask = k + t + t*256*p := by
    unfold unitMask
    have h : (2:ℕ)^16384 = t*256*(256:ℕ)^r := by
      rw [show 16384 = 8*j+8+8*r by unfold r; omega, pow_add,pow_add,pow_mul 2 8 r]
      rfl
    rw [h,hr,show t*256*(255*p+1)-1 = (k+t+t*256*p)*255 by
      have h₁ : t*256*(255*p+1) = 255*(t*256*p)+t*256 := by ring
      rw [h₁]
      omega,Nat.mul_div_cancel _ (by decide : 0 < 255)]
  unfold Lane
  dsimp only
  change _ ∧ t*1 ≤ unitMask%(t*256) ∧ _
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show k+t<t*256 by omega)]
  simp only [mul_one,one_mul]
  omega

private lemma Lane.scale {j x y : ℕ} (h : Lane j 1 x y) {k : ℕ} (hk : k < 256) :
    Lane j k (k*x) (k*y) := by
  induction k with
  | zero => simpa using Lane.zero j 0
  | succ k ih => simpa only [Nat.succ_mul] using (ih (by omega)).plus h hk

private lemma Lane.read {j k x y : ℕ} (h : Lane j k x y) (hk : k < 256) :
    x % 2^(8*j+8) / 2^(8*j) = y := by
  rw [pow_add]
  let t := 2^(8*j)
  change y ≤ k ∧ t*y ≤ x%(t*256) ∧ 255*(x%(t*256)-t*y) ≤ k*(t-1) at h
  change x%(t*256)/t = y
  have h₁ := Nat.mul_le_mul_right (t-1) (show k ≤ 255 by omega)
  have ht : 0 < t := by unfold t; positivity
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]; exact h.2.1
  · rw [add_mul,one_mul,mul_comm y]; omega

private lemma Lane.test {j k x y : ℕ} (h : Lane j k x y) (hk : k < 256)
    (i : ℕ) (hi : i < 8) : x.testBit (8*j+i) = y.testBit i := by
  have e := congrArg (fun a => Nat.testBit a i) (h.read hk)
  simpa [hi,Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,show i+8*j<8*j+8 by omega,
    add_comm i (8*j)] using e

private lemma mod_and (a b t : ℕ) :
    (a &&& b) % 2^t = a % 2^t &&& b % 2^t := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_and]
  cases decide (i < t) <;> simp

private lemma Lane.mask {j x : ℕ} (hj : j < 2048) :
    Lane j 1 (unitMask &&& x) (bit (x.testBit (8*j))) := by
  have small (t : ℕ) : (unitMask &&& x) % 2^t ≤ unitMask % 2^t := by
    rw [mod_and]; exact Nat.and_le_left
  let t := 2^(8*j)
  have ht : 0 < t := by unfold t; positivity
  have o := Lane.ones j hj
  have hl := o.read (by decide)
  have hr : unitMask % t * 255 ≤ t-1 := by
    have d := Nat.mod_add_div (unitMask % 2^(8*j+8)) t
    rw [hl, Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : 8*j≤8*j+8)),pow_add] at d
    unfold Lane at o
    dsimp only at o
    rw [show 2^(8*j) = t from rfl] at o
    change unitMask%t + t*1 = unitMask%(t*256) at d
    omega
  have hy := small (8*j+8)
  have hld := Nat.div_le_div_right (c := t) hy
  change unitMask % 2^(8*j+8) / t = 1 at hl
  rw [hl] at hld
  have hb : (unitMask &&& x)%2^(8*j+8)/t = bit (x.testBit (8*j)) := by
    have h := congrArg (fun a => Nat.testBit a 0) (show (unitMask &&& x)%2^(8*j+8)/t =
      (unitMask &&& x)%2^(8*j+8)/2^(8*j) from rfl)
    have hu := o.test (by decide) 0 (by decide)
    rw [add_zero] at hu
    conv_rhs at h => simp only [Nat.testBit_div_two_pow,Nat.testBit_mod_two_pow,
      zero_add,decide_eq_true (by omega : 8*j<8*j+8),Bool.true_and,Nat.testBit_and,hu]
    have h₀ : Nat.testBit 1 0 = true := by decide
    rw [h₀, Bool.true_and] at h
    rw [← h]
    generalize ((unitMask &&& x)%2^(8*j+8)/t) = z at hld ⊢
    interval_cases z <;> decide
  have d := Nat.mod_add_div ((unitMask &&& x)%2^(8*j+8)) t
  rw [hb,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : 8*j≤8*j+8)),pow_add] at d
  have lo := small (8*j)
  change (unitMask &&& x)%t + t * _ = (unitMask &&& x)%(t*256) at d
  unfold Lane
  dsimp only
  rw [show 2^(8*j) = t from rfl] at lo ⊢
  refine ⟨by unfold bit; split <;> decide,by omega,?_⟩
  omega

private def sum11 (f : V → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

private lemma sum11_ok (f : V → ℕ) : sum11 f = total f := by
  simp only [total,Fin.sum_univ_castSucc,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  rfl

private lemma Lane.sum {j k : ℕ} (hk : 11*k < 256) {x y : V → ℕ}
    (h : ∀ i, Lane j k (x i) (y i)) :
    Lane j (11*k) (sum11 x) (total y) := by
  rw [sum11_ok]
  suffices hl : ∀ S : Finset V, Lane j (S.card*k) (∑ i ∈ S,x i) (∑ i ∈ S,y i) by
    simpa [total] using hl univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [Lane]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul,sum_insert hi,sum_insert hi,
      add_comm (x i),add_comm (y i)]
    apply ih.plus (h i)
    have sz : S.card+1 ≤ 11 := by simpa [hi] using card_le_univ (insert i S)
    rw [← Nat.succ_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right k sz) hk

private def atLeast (x n : ℕ) := (x + (128 - n) * unitMask) >>> 7

private lemma Lane.ge {j k x y n : ℕ} (h : Lane j k x y) (hj : j < 2048)
    (hk : k < 128) (hn : n ≤ 128) :
    (atLeast x n).testBit (8*j) = true ↔ n ≤ y := by
  have add := (Lane.ones j hj).scale (show 128-n<256 by omega)
  rw [mul_one] at add
  have le : y ≤ k := h.1
  have lhs := (h.plus add (by omega)).test (by omega) 7 (by omega)
  rw [atLeast,Nat.testBit_shiftRight,add_comm 7,lhs, Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  norm_num
  omega

/- Column i records the ith bit in every one of the 2048 positions. -/
private def repeatWord : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, w, x => repeatWord n (w+w) (x + 2^w*x)

private lemma repeatWord_test {x w d r : ℕ} (hw : w = 8*2^(d+1) * 2^r)
    (hx : x < 2^w) (period : ∀ j, 8*j < w → x.testBit (8*j) = j.testBit d)
    (n j : ℕ) (hj : 8*j < w*2^n) : (repeatWord n w x).testBit (8*j) = j.testBit d := by
  induction n generalizing x w r j with
  | zero => exact period j (by simpa using hj)
  | succ n ih =>
    rw [repeatWord]
    have hsize : x + 2^w*x < 2^(w+w) := by
      rw [pow_add]
      nlinarith
    have pr (j) (h : 8*j < w+w) : (x + 2^w*x).testBit (8*j) = j.testBit d := by
      have low : (x + 2^w*x) % 2^w = x := by simp [Nat.mod_eq_of_lt hx]
      by_cases hh : 8*j < w
      · have hv := congrArg (fun a => Nat.testBit a (8*j)) low
        simpa only [Nat.testBit_mod_two_pow,decide_eq_true hh,Bool.true_and,period j hh] using hv
      · let l := 2^(d+1)*2^r
        have hl : w = 8*l := by rw [hw,mul_assoc]
        have hi : 8*j = 8*(j-l)+w := by omega
        have hq : (x+2^w*x) / 2^w = x := by
          rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hx,zero_add]
        have hm : (j-l).testBit d = j.testBit d := by
          have hr : j = (j-l)+2^(d+1)*2^r := by change j = j-l+l; omega
          have modEq : j % 2^(d+1) = (j-l) % 2^(d+1) := by
            conv_lhs => rw [hr,Nat.add_mul_mod_self_left]
          have hv := congrArg (fun a => Nat.testBit a d) modEq
          simpa [Nat.testBit_mod_two_pow] using hv.symm
        rw [hi,← Nat.testBit_div_two_pow,hq,period (j-l) (by omega),hm]
    apply ih (r := r+1) ?_ hsize pr j
    · rw [pow_succ] at hj
      nlinarith
    · rw [hw,pow_succ _ r]; ring

private def stripe (i : V) :=
  let h := 8*2^i.val
  repeatWord (10-i.val) (h+h) (2^h*(2^h-1))

private lemma stripes (i : V) (j : Fin 2048) :
    (stripe i).testBit (8*j.val) = row j.val i := by
  let h := 8*2^i.val
  have hx : 2^h*(2^h-1) < 2^(h+h) := by
    rw [pow_add]
    have : 0 < 2^h := by positivity
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  refine repeatWord_test (d := i.val) (r := 0) ?_ hx ?_ (10-i.val) j.val ?_
  · unfold h; rw [pow_succ]; ring
  · intro u hu
    rw [Nat.testBit_two_pow_mul,Nat.testBit_eq_decide_div_mod_eq (x := u)]
    by_cases hl : 8*u < h
    · simp [show ¬8*u ≥ h by omega,Nat.div_eq_of_lt (show u < 2^i.val by unfold h at hl;omega)]
    · have hy : u / 2^i.val = 1 := Nat.div_eq_of_lt_le (by unfold h at hl;omega) (by unfold h at hu;omega)
      have hz : 8*u-h < h := by omega
      rw [Nat.testBit_two_pow_sub_one]
      simp [hy,hz,show 8*u ≥ h by omega]
  · have hj := j.isLt
    have hi := i.isLt
    have hs : (h+h)*2^(10-i.val) = 16384 := by
      rw [show h+h = 16*2^i.val by unfold h;ring,mul_assoc,← pow_add,show i.val+(10-i.val) = 10 by omega]
      rfl
    rw [hs];omega

private def tallies (s : Row) := sum11 (fun i => if s i then unitMask &&& stripe i else 0)

private lemma tallies_ok (s : Row) {j : ℕ} (hj : j < 2048) :
    Lane j 11 (tallies s) (overlap s (row j)) := by
  refine Lane.sum (k := 1) (by decide) ?_
  intro i
  cases h : s i
  · exact Lane.zero j 1
  · have e := Lane.mask (x := stripe i) hj
    rw [show (stripe i).testBit (8*j) = row j i from stripes i ⟨j,hj⟩] at e
    exact e

private def deletions (g : ℕ) := sum11 fun i => sum11 fun k =>
  if graph g i k then unitMask &&& (stripe i &&& stripe k) else 0

private lemma deletions_ok (g : ℕ) {j : ℕ} (hj : j < 2048) :
    Lane j 121 (deletions g) (internal (graph g) (row j)) := by
  refine Lane.sum (k := 11) (by decide) fun i => Lane.sum (k := 1) (by decide) ?_
  intro k
  cases h : graph g i k
  · exact Lane.zero j 1
  · have e := Lane.mask (x := stripe i &&& stripe k) hj
    rw [Nat.testBit_and,show (stripe i).testBit (8*j) = row j i from stripes i ⟨j,hj⟩,
      show (stripe k).testBit (8*j) = row j k from stripes k ⟨j,hj⟩] at e
    exact e

private def same (g m : ℕ) :=
  sum11 fun i => sum11 fun j => bit (graph g i j && row m i == row m j)

private lemma same_ok (g m : ℕ) : same g m = mono (graph g) (row m) := by
  simp only [same,sum11_ok,mono]

private def blocked (g a b t : ℕ) :=
  let p := tallies (row a)
  let q := tallies (fun i => !row a i) + unitMask
  let r := tallies (row b)
  let s := tallies (fun i => !row b i) + unitMask
  let large := atLeast (tallies (fun _ => true)) 5
  let tooMany := atLeast (deletions g) (same g 0 - 39)
  (unitMask &&& large &&& (tooMany ^^^ unitMask)) &&& atLeast (p+r) t &&&
    atLeast (p+s) t &&& atLeast (q+r) t &&& atLeast (q+s) t

private lemma blocked_ok {g a b t j : ℕ} (hj : j < 2048) (ht : t ≤ 128)
    (he : same g 0 ≤ 121) (hw : 5 ≤ weight (row j))
    (hd : internal (graph g) (row j) + 40 ≤ same g 0)
    (hc : t ≤ expense (row a) (row j) + expense (row b) (row j)) :
    (blocked g a b t).testBit (8*j) = true := by
  have one := Lane.ones j hj
  have u : unitMask.testBit (8*j) = true := by simpa using one.test (by decide) 0 (by decide)
  have p := tallies_ok (row a) hj
  have q := (tallies_ok (fun i => !row a i) hj).plus one (by decide)
  have r := tallies_ok (row b) hj
  have s := (tallies_ok (fun i => !row b i) hj).plus one (by decide)
  have hl := tallies_ok (fun _ => true) hj
  have big := (hl.ge hj (by decide) (by decide : 5 ≤ 128)).mpr hw
  have lim : (atLeast (deletions g) (same g 0 - 39)).testBit (8*j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hz
    have := ((deletions_ok g hj).ge hj (by decide) (show same g 0 - 39 ≤ 128 by omega)).mp hz
    omega
  simp only [blocked,Nat.testBit_and,Nat.testBit_xor,u,big,lim,Bool.false_xor,
    Bool.true_and,Bool.and_eq_true,(p.plus r (by decide)).ge hj (by decide) ht,
    (p.plus s (by decide)).ge hj (by decide) ht,(q.plus r (by decide)).ge hj (by decide) ht,
    (q.plus s (by decide)).ge hj (by decide) ht]
  unfold expense at hc
  omega

/- The two cuts certify every row except those marked by blocked. -/
private lemma mono_le {H K : Matrix} (h : Within H K) (a : Row) : mono H a ≤ mono K a := by
  unfold mono total
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  have := h i j
  unfold bit
  split <;> split <;> simp_all

private lemma zero_score (H Z : Matrix) :
    score H Z (row 0) = total fun i => total fun j => bit (H i j) := by
  simp [score,mono,row,expense,overlap,total,bit]

private lemma cost_obstruction {g : ℕ} {H Z : Matrix}
    (h : Within H (graph g)) (free : ∀ i j k, H j k → Z i j → Z i k → False)
    (bad : ∀ c, 40 ≤ score H Z c) (i : V) :
    internal (graph g) (Z i) + 40 ≤ same g 0 := by
  have z := bad (row 0)
  rw [zero_score] at z
  rw [same_ok, show mono (graph g) (row 0) = total (fun i => total fun j => bit (graph g i j)) by
    simp [mono,row]]
  refine (Nat.add_le_add_left z _).trans ?_
  unfold internal total
  rw [← sum_add_distrib]
  apply sum_le_sum; intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum; intro k _
  have hp := h j k
  have hf := free i j k
  unfold bit
  split <;> split <;> split <;> simp_all

private lemma obstruction {g a b t : ℕ} {H Z : Matrix}
    (h : Within H (graph g)) (hw : ∀ i, 5 ≤ weight (Z i))
    (free : ∀ i j k, H j k → Z i j → Z i k → False)
    (bad : ∀ c, 40 ≤ score H Z c) (ht : t ≤ 128) (he : same g 0 ≤ 121)
    (budget : same g a + same g b + 22 * (t-1) < 80) :
    ∃ j < 2048, (blocked g a b t).testBit (8*j) = true ∧ ∃ i, Z i = row j := by
  have high : ∃ i, t ≤ expense (row a) (Z i) + expense (row b) (Z i) := by
    by_contra! small
    have w (c : Row) := bad c
    have ua := mono_le h (row a)
    have ub := mono_le h (row b)
    have va := w (row a)
    have vb := w (row b)
    have lim : total (fun i => expense (row a) (Z i)) + total (fun i => expense (row b) (Z i)) ≤
        11 * (t-1) := by
      unfold total
      rw [← sum_add_distrib]
      simpa using sum_le_sum (s := univ) (g := fun _ : V => t-1)
        (f := fun i => expense (row a) (Z i) + expense (row b) (Z i))
        (fun i _ => Nat.le_sub_one_of_lt (small i))
    unfold score at va vb
    rw [same_ok,same_ok] at budget
    omega
  obtain ⟨i,hi⟩ := high
  obtain ⟨j,hj,e⟩ := pack (Z i)
  have eq : Z i = row j := funext fun i => (e i).symm
  refine ⟨j,hj,blocked_ok hj ht he ?_ ?_ ?_,i,eq⟩
  · rw [← eq]; exact hw i
  · rw [← eq]; exact cost_obstruction h free bad i
  · rwa [← eq]

private lemma useMap {H Z : Matrix} {g : ℕ} (good : Works g)
    (hw : ∀ i, 5 ≤ weight (Z i)) (free : ∀ i j k, H j k → Z i j → Z i k → False)
    (e : Equiv.Perm V) (sub : ∀ i j, H i j → graph g (e i) (e j)) :
    ∃ c, score H Z c < 40 := by
  let H' : Matrix := fun i j => H (e.symm i) (e.symm j)
  let Z' : Matrix := fun r i => Z r (e.symm i)
  have h : Within H' (graph g) := fun i j hi => by
    simpa using sub (e.symm i) (e.symm j) hi
  have w (i) : 5 ≤ weight (Z' i) := by
    unfold weight total
    rw [← Equiv.sum_comp e]
    simpa [Z',weight,total] using hw i
  obtain ⟨c,hc⟩ := good H' Z' h w (fun i j k => free i (e.symm j) (e.symm k))
  refine ⟨fun i => c (e i),?_⟩
  have m : mono H (fun i => c (e i)) = mono H' c := by
    unfold mono total
    conv_rhs => rw [← Equiv.sum_comp e]
    apply sum_congr rfl; intro i _
    conv_rhs => rw [← Equiv.sum_comp e]
    simp [H']
  have exp (i) : expense (fun j => c (e j)) (Z i) = expense c (Z' i) := by
    unfold expense overlap total
    conv_rhs =>
      lhs; rw [← Equiv.sum_comp e]
    conv_rhs =>
      rhs; rhs; rw [← Equiv.sum_comp e]
    simp [Z']
  simpa only [score,m,exp] using hc

private def all11 (f : V → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10

private lemma all11_iff {f : V → Bool} : all11 f = true ↔ ∀ i, f i = true := by
  simp only [all11,Bool.and_eq_true]
  constructor
  · intro h i
    fin_cases i <;> simp_all
  · intro h; simp [h]

private def perm (e : ℕ) (i : V) : V := ⟨((e >>> (4*i.val)) &&& 15)%11,Nat.mod_lt _ (by decide)⟩

private def valid (M : Matrix) (h e : ℕ) := all11 fun i =>
  (perm (e >>> 44) (perm e i) == i) &&
  all11 (fun j => !M i j || graph h (perm e i) (perm e j))

private lemma valid_ok {M : Matrix} {h e : ℕ} (v : valid M h e) :
    ∃ p : Equiv.Perm V, ∀ i j, M i j → graph h (p i) (p j) := by
  simp only [valid,all11_iff,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at v
  have inv : Function.LeftInverse (perm (e >>> 44)) (perm e) := fun i => (v i).1
  refine ⟨Equiv.ofBijective (perm e) ((Finite.injective_iff_bijective).mp inv.injective),?_⟩
  intro i j hij
  exact ((v i).2 j).resolve_left (by simp [hij])

/- Each transition contains an eleven-bit row, a nine-bit index into the
   table of smaller bounds, a permutation, and its inverse. -/
private def library : ℕ := 0xf99041e83c0f81fcc1782f05e0bc007c8820f03e07c0fee0bc1782f05e003e66103a0703e07f30660bc1782f001f31081d0381f03f183305e0bc17800f81f03e07c0f81ffc1f83f07e0fc007c0f81f03e07c087e0f81f03e07c003e60107a0f03e07e305e0bc1782f011823181c0f81f03fb83701e03c0780cc198c0f81c0f81fcc1980f01e03c007c8020f03e07c0fce0bc1782f05e003e4210380703e07e30660bc1782f01e01a107f07e0f83ec80f01e03c07808e18cc0684c0f81f9c1983301e03c007cc820f41007c0fe60bc1582b056062122207a1703e07e703603c0780f031091903d0981f03f381b03603c0780e81d0c1f83f0781fc40780f01e03c0740e860fc1f83c07e003c0780f01e03c02720fe0383f07db03606c0780f01e003907e01c1f83ed81b03603c0780f009083f83e0fc1f6c0780f01e03c0460c460742e07c0fce0cc0780f01e032064307e0f03e07f301e03c0780f01e03c187f0fe1fc3e780f01e03c07800f81f03e07c0c018fc1f83c0780f0007c8820f03e07c0c6e0bc1702e05c00304610381f03e07f706e03c0780f001f03e07c0f81f001f03e07c0f81f000f98040e81c0f81f8c1182f05e0bc04408860f03e07c0fee03c0780f01e03306630360603e07f306603c0780301e03c187b0f61ec3c780f01e03c00008618cc0684c0f81f1c1983301e03c007c8820803e07c0fee0bc1382704e023025203a0b03e07f304e06c0780f011c39980d09a1303f383106203c07800f99041e83c0f818cc1782e05c0b807800841f81f07e0fb603c0780f01e062133207a1342607e70320640780f001f03e07c0e01c039f83f07e0e01c000f9dc40680d0181fc41883105e0bc0c420640f02607c0fce06c0d80f01e032052303c0f42e07e302a03c0780f001f20083c0781f03f182f05e0bc1780cc198c0f81c0f807c81900f01e03c04608c60703e0780f6e0dc0780f018003e66103a0403e07f30660bc1582b001f32083d0001f03f982b0560ac15808c01880e07c0f01edc1b80f01e0300660aa60380e82c0fe208c0a80f01e003e07c0d01c030063f07e0d01c030001f22083c0f818031b82f0580b016000f91041e0380700ec01782f05e0a0007c8820f03e0500c6e0b41702c058002e4410781702e06370120b81702e001e32083d0401e03d982f0560ac04000f19041e8380f018cc1782e05c020007cc820f41e0700e660bc1782c058003864107a0f038073305e0bc0600c001f33081d0201f029983205e0a815000f99840e8180f806c81902f05e0a8007ccc20640c07c03640c81782f04402304630381f00e01f406803c0780f011822181c0f81f029b82601e0380700cc198c0d8180f816cc1900f01e0080660cc606c0c0780f660cc0780f000023022203a1701e03e406603c0780f011831181d0b01e03d383301e03c0400f00dc83f80f01c1f640c81901e03c07006e41fc0780c0e320640c80e01c022023207a1303c07a703606c0780c011c31980d0180f01f003306603c07808e08c80684c0780f901983301e03c0460c660342007c0fce0cc0980b016023025201a0303e07f304604c0780f01181290110581f03f982703601c03808c08480c82c0f81f8c1381b01e01c04606a40741682c0fe209c0c80f01e023035201a0b41607f104e0440780f01982a980e03a0b01f802302a03c0780c814ec0303d0881f8c0a81502a03c0660a360180e8640fc608c0a81501e023035a03a0941207f104e0640c80f01982ad80603a0903f882302a0540780ce15ac0300d0281fc41882302a03c07c0cfe00c0103e07e004c09813026003e07c0f81c038003e07c0f81c038001f03e07c0c018031f83f0700e01c000f90041e07c0700e901782f05e0b0003cc820f41e03c0c220bc1702e05c03c06f301e0383f80d20240480780f019029980e07a1303f181502a03c0781884ce81e8450881f9c0c81903203c0760cf601c0301c0fe20c40981301e033c76b00e0140a07f106208c1880f01e027f8020fc1fc00b01602c0580b00f01e0c3f8730e61c3c0780f0100200780af60183f8060faa0540a81501e03bc77b00e01c0207f10620c41880f01c033f8831041f33e981302604c0980ef19fc418820099fc41883106204c07f8ff601c0380700e01c03807009fe03e4410780c03e073305e0bc1502a001f32083d0601f019902f05e0a815000f98840e81c0f807881902f05e0bc007ccc20740e07c0c660cc1702e05c003e07c0f81f030043f07c0f01e03c01d03a183b0760e03f880f01e03c0080f01e0c3f87f0c6183c0780c01803007804841fc1f0720e3603c0780c018003e0780f01e030063f07e0f01e020019032183f0780f01f800f01e03c07800f91041e07c0f808d81782e05c0b8007cc020f41e07c06440bc1782e05c003e4010781f038072705e0bc1602c01e002107e0741e83cd80f01e03c0400e81d0c1d83b0701ec40780f01e000007ccc20740e0700e660cc1782c05803c00720fc0383f00da0340680780f011001903c0981f03f381b03603c07800e1cc40684d0981f9c1883101e03c07804840fc1f03e07a003c0780f01e003e64107a0f03e043305c0b81702e001f33081d0381f021983205c0b817000f98840e81c0b8178c1802f05e0bc0c420440f02e07c0fce06c0780f01e03a074307e0cc1807f101e03c04809011823181c0b81702fb83001e03c078088110c1e07c0f01edc0780f01e030007c8820f01e07c0c660bc1702e05c03c02720fe0382704db0300600780f011823181c0f01e03db83701e03c04018848c81e84c0d81b9c0d81801e03c0470c660342606c0dce0cc1800f01e003e07c0f81c030043f07c0f01c038001f32083d0400f01f802f0560ac15800f99040e81c0f814cc1102f05c0b80030c620342607c0f8e0cc1980f01e003e07c0e01c038073f07e0fc18030001f3208310601f03f982f05e08c11800f18041e83c0f01e8c1782f05e030007c0780f01e03c08420f81f03e07c003e4010781f03e032605e0bc1702e001f22083c0f81f021b82e05c0b817008c108c0e05c0f81f9c1980f01e03c007c8020f03c0780f4e0bc1782f0500

private def bound (i : ℕ) := (library >>> (121*i)) &&& (2^121-1)
private def mask (a : ℕ) := a &&& 2047
private def destination (a : ℕ) := (a >>> 11) &&& 511

private def eraseRow (g z : ℕ) : Matrix := fun i j =>
  graph g i j && !(row z i && row z j)

private def verifyArcs (i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a =>
    let z := mask a
    let d := destination a
    let ok := decide (d < i) && valid (eraseRow (bound i) z) (bound d) ((a >>> 20) &&& (2^88-1))
    let rest := verifyArcs i n (a >>> 108)
    if ok then rest ||| (1 <<< (8*z)) else rest

private lemma arc_ok {i j n a : ℕ} (h : (verifyArcs i n a).testBit (8*j)) :
    ∃ d < i, ∃ p : Equiv.Perm V,
      ∀ u v, eraseRow (bound i) j u v → graph (bound d) (p u) (p v) := by
  induction n generalizing a with
  | zero => simp [verifyArcs] at h
  | succ n ih =>
    rw [verifyArcs] at h
    split at h
    · rename_i hk
      rw [Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
        have he : j = mask a := by omega
        subst j
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hk
        exact ⟨_,hk.1,valid_ok hk.2⟩
    · exact ih h

private def Covered (i a : ℕ) : Prop :=
  ∀ j < 2048, a.testBit (8*j) → ∃ d < i, ∃ p : Equiv.Perm V,
    ∀ u v, eraseRow (bound i) j u v → graph (bound d) (p u) (p v)

private def targets : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => (targets n (a >>> 108)) ||| (1 <<< (8*mask a))

private lemma chunk (i n a : ℕ) (ok : verifyArcs i n a = targets n a) :
    Covered i (targets n a) := by
  rw [← ok]; exact fun _ _ h => arc_ok h

private lemma blank (i : ℕ) : Covered i 0 := fun _ _ h => by simp at h

private lemma join {i x y : ℕ} (a : Covered i x) (b : Covered i y) : Covered i (x ||| y) := by
  intro j hj h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (a j hj) (b j hj)

private lemma setBit {n u : ℕ} (h : n.testBit u = false) (k : ℕ) :
    (n + 2^u).testBit k = if k = u then true else n.testBit k := by
  induction u generalizing n k with
  | zero =>
    simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,decide_eq_false_iff_not] at h
    cases k with
    | zero =>
      simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,ite_true,decide_eq_true_eq]; omega
    | succ k =>
      simp only [Nat.testBit_add_one,pow_zero,Nat.succ_ne_zero,ite_false]
      rw [show (n+1)/2 = n/2 by omega]
  | succ u ih =>
    rw [Nat.testBit_add_one] at h
    cases k with
    | zero =>
      simp only [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one,Nat.zero_ne_add_one,ite_false,pow_succ]
      rw [show (n + 2^u*2)%2 = n%2 by omega]
    | succ k =>
      rw [Nat.testBit_add_one,Nat.testBit_add_one,pow_succ,
        show (n + 2^u*2)/2 = n/2 + 2^u by omega,ih h]
      simp

private lemma swapWord {n : ℕ} {u v : V} (lt : u < v)
    (hu : row n u) (hv : row n v = false) (k : V) :
    row (n + (2^v.val-2^u.val)) (Equiv.swap u v k) = row n k := by
  let x := n ^^^ 2^u.val
  have f (j) : x.testBit j = (n.testBit j ^^ decide (u.val = j)) := by
    unfold x; rw [Nat.testBit_xor,Nat.testBit_two_pow]
  have h : u.val < v.val := lt
  unfold row at hu hv
  have hx : x.testBit u.val = false := by simp [f,hu]
  have hy : x.testBit v.val = false := by simp [f,h.ne,hv]
  have orig : x + 2^u.val = n := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [setBit hx,f]
    by_cases e : j = u.val
    · simp [e,hu]
    · simp [e,Ne.symm e]
  have le : (2:ℕ)^u.val ≤ 2^v.val := Nat.pow_le_pow_right (by decide) h.le
  rw [show n+(2^v.val-2^u.val) = x+2^v.val by omega]
  by_cases e : k = u
  · subst k; rw [Equiv.swap_apply_left,show row n u = true from hu]
    unfold row;rw [setBit hy,if_pos rfl]
  by_cases e' : k = v
  · subst k; rw [Equiv.swap_apply_right,show row n v = false from hv]
    unfold row;rw [setBit hy,if_neg h.ne,hx]
  rw [Equiv.swap_apply_def,if_neg e,if_neg e']
  have uk : u.val ≠ k.val := fun q => e (Fin.ext q.symm)
  have kv : k.val ≠ v.val := fun q => e' (Fin.ext q)
  unfold row
  simp [setBit hy,f,uk,kv]

private def twin (i : ℕ) (u v : V) := all11 (fun j =>
  (graph (bound i) u j == graph (bound i) v j) &&
  (graph (bound i) j u == graph (bound i) j v))

private lemma twin_ok {i : ℕ} {u v : V} (h : twin i u v) (r s : V) :
    graph (bound i) (Equiv.swap u v r) (Equiv.swap u v s) = graph (bound i) r s := by
  simp only [twin,all11_iff,Bool.and_eq_true,beq_iff_eq] at h
  have first (x y : V) : graph (bound i) (Equiv.swap u v x) y = graph (bound i) x y := by
    rw [Equiv.swap_apply_def]
    split
    · subst x; exact (h _).1.symm
    · split
      · subst x; exact (h _).1
      · rfl
  rw [first,Equiv.swap_apply_def]
  split
  · subst s; exact (h _).2.symm
  · split
    · subst s; exact (h _).2
    · rfl

private def grow (x : ℕ) (u v : V) :=
  x ||| ((x &&& stripe u &&& (unitMask ^^^ stripe v)) <<< (8*(2^v.val - 2^u.val)))

private lemma grow_ok {i x : ℕ} {u v : V} (h : Covered i x) (lt : u < v)
    (ht : twin i u v) : Covered i (grow x u v) := by
  intro j hj flag
  rw [grow,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft] at flag
  rcases flag with flag | flag
  · exact h j hj flag
  let d := 2^v.val - 2^u.val
  simp only [Bool.and_eq_true,decide_eq_true_eq] at flag
  have le : d ≤ j := by unfold d; omega
  let z := j-d
  have hz : z < 2048 := by unfold z; omega
  have flag' := flag.2
  rw [show 8*j-8*(2^v.val-2^u.val) = 8*z by unfold z d; omega] at flag'
  have one : unitMask.testBit (8*z) = true := by
    simpa using (Lane.ones z hz).test (by decide) 0 (by decide)
  simp only [Nat.testBit_and,Nat.testBit_xor,one,Bool.and_eq_true,Bool.true_xor,
    Bool.not_eq_true'] at flag'
  obtain ⟨k,hk,p,hp⟩ := h z hz flag'.1.1
  have pu : row z u = true := (stripes u ⟨z,hz⟩).symm.trans flag'.1.2
  have pv : row z v = false := (stripes v ⟨z,hz⟩).symm.trans flag'.2
  have eq (r : V) : row j r = row z (Equiv.swap u v r) := by
    have e := swapWord lt pu pv (Equiv.swap u v r)
    rw [Equiv.swap_apply_self,show z+(2^v.val-2^u.val) = j by change z+d = j;unfold z;omega] at e
    exact e
  refine ⟨k,hk,(Equiv.swap u v).trans p,fun a b edge => hp _ _ ?_⟩
  simp only [eraseRow,twin_ok ht,← eq] at edge ⊢
  exact edge

private def growAll (i : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | n+1, s, x =>
    let u := perm s 0
    let v := perm s 1
    let y := if decide (u < v) && twin i u v then grow x u v else x
    growAll i n (s >>> 8) y

private lemma useTwins (n s : ℕ) {i x : ℕ} (hx : Covered i x) :
    Covered i (growAll i n s x) := by
  induction n generalizing s x with
  | zero => exact hx
  | succ n ih =>
    rw [growAll]
    apply ih
    split
    · rename_i p
      simp only [Bool.and_eq_true,decide_eq_true_eq] at p
      exact grow_ok hx p.1 p.2
    · exact hx

private def verifyNode (i a b t arcs : ℕ) :=
  let g := bound i
  let bad := blocked g a b t
  decide (t ≤ 128) && decide (same g 0 ≤ 121) &&
    decide (same g a + same g b + 22*(t-1) < 80) &&
      ((bad &&& arcs) == bad)

private lemma node_ok (i a b t : ℕ) {arcs : ℕ} (cov : Covered i arcs) (h : verifyNode i a b t arcs)
    (ind : ∀ d < i, Works (bound d)) : Works (bound i) := by
  simp only [verifyNode,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro H Z sub hw free
  by_contra! none
  obtain ⟨j,jlt,hj,u,hu⟩ := obstruction sub hw free none h.1.1.1 h.1.1.2 h.1.2
  have flag := congrArg (fun x => Nat.testBit x (8*j)) h.2
  simp only [Nat.testBit_and,hj,Bool.true_and] at flag
  obtain ⟨d,hd,p,hp⟩ := cov j jlt flag
  obtain ⟨c,hc⟩ := useMap (ind d hd) hw free p (by
    intro v w edge
    apply hp
    simp only [eraseRow,sub v w edge,Bool.true_and,Bool.not_eq_true',← hu]
    rw [Bool.and_eq_false_iff]
    by_cases hv : Z u v = true
    · exact Or.inr (Bool.eq_false_iff.mpr (free u v w edge hv))
    · exact Or.inl (Bool.eq_false_iff.mpr hv))
  exact (none c).not_gt hc

/- Induction over the table of upper graphs. -/
private def Prefix (n : ℕ) := ∀ d < n, Works (bound d)
private lemma base : Prefix 0 := fun d h => by omega
private lemma nextNode {i : ℕ} (prev : Prefix i) (step : Prefix i → Works (bound i)) :
    Prefix (i+1) := by
  intro k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|h
  · exact prev k h
  · exact h.symm ▸ step prev

set_option maxHeartbeats 1200000 in
private lemma n0 : Prefix 0 → Works (bound 0) :=
  node_ok 0 30 1504 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n1 : Prefix 1 → Works (bound 1) :=
  node_ok 1 31 480 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n2 : Prefix 2 → Works (bound 2) :=
  node_ok 2 31 1472 4 (blank _) (by decide +kernel)
private def m3 : ℕ := 0xa9876543210a98765432100123f
set_option maxHeartbeats 1500000 in
private lemma arcs3 : Covered 3 (targets 1 m3) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n3 : Prefix 3 → Works (bound 3) :=
  node_ok 3 15 1472 4 arcs3 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n4 : Prefix 4 → Works (bound 4) :=
  node_ok 4 1 2016 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n5 : Prefix 5 → Works (bound 5) :=
  node_ok 5 30 1504 4 (blank _) (by decide +kernel)
private def m6 : ℕ := 0x4832109a657349021a876502fe04832109a657349021a876502be04832109a657349021a876502b83
set_option maxHeartbeats 1500000 in
private lemma arcs6 : Covered 6 (targets 3 m6) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n6 : Prefix 6 → Works (bound 6) :=
  node_ok 6 543 1632 4 (useTwins 2 0x65a6 arcs6) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n7 : Prefix 7 → Works (bound 7) :=
  node_ok 7 28 2016 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n8 : Prefix 8 → Works (bound 8) :=
  node_ok 8 1555 2016 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n9 : Prefix 9 → Works (bound 9) :=
  node_ok 9 64 543 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n10 : Prefix 10 → Works (bound 10) :=
  node_ok 10 8 1504 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n11 : Prefix 11 → Works (bound 11) :=
  node_ok 11 29 1920 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n12 : Prefix 12 → Works (bound 12) :=
  node_ok 12 1555 1760 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n13 : Prefix 13 → Works (bound 13) :=
  node_ok 13 539 992 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n14 : Prefix 14 → Works (bound 14) :=
  node_ok 14 286 480 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n15 : Prefix 15 → Works (bound 15) :=
  node_ok 15 480 1555 4 (blank _) (by decide +kernel)
private def m16 : ℕ := 0xa9857643210a9865743210051f0
set_option maxHeartbeats 1500000 in
private lemma arcs16 : Covered 16 (targets 1 m16) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n16 : Prefix 16 → Works (bound 16) :=
  node_ok 16 31 1472 4 (useTwins 1 0xa6 arcs16) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n17 : Prefix 17 → Works (bound 17) :=
  node_ok 17 30 480 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n18 : Prefix 18 → Works (bound 18) :=
  node_ok 18 31 488 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n19 : Prefix 19 → Works (bound 19) :=
  node_ok 19 480 1580 4 (blank _) (by decide +kernel)
private def m20 : ℕ := 0xa3876549210a3876549210094e86a8957423109785a64231003313
set_option maxHeartbeats 1500000 in
private lemma arcs20 : Covered 20 (targets 2 m20) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n20 : Prefix 20 → Works (bound 20) :=
  node_ok 20 992 1055 4 (useTwins 2 0x1021 arcs20) (by decide +kernel)
private def m21 : ℕ := 0xa9876542103a987654032102e68a9865742103a9857640321002e8
set_option maxHeartbeats 1500000 in
private lemma arcs21 : Covered 21 (targets 2 m21) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n21 : Prefix 21 → Works (bound 21) :=
  node_ok 21 519 1504 4 (useTwins 1 0x87 arcs21) (by decide +kernel)
private def m22 : ℕ := 0x439210a6875482130a9765071b8
set_option maxHeartbeats 1500000 in
private lemma arcs22 : Covered 22 (targets 1 m22) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n22 : Prefix 22 → Works (bound 22) :=
  node_ok 22 543 575 4 arcs22 (by decide +kernel)
private def m23 : ℕ := 0x84a7659321084a76593210011f0
set_option maxHeartbeats 1500000 in
private lemma arcs23 : Covered 23 (targets 1 m23) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n23 : Prefix 23 → Works (bound 23) :=
  node_ok 23 31 1472 4 (useTwins 1 0xa6 arcs23) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n24 : Prefix 24 → Works (bound 24) :=
  node_ok 24 32 1551 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n25 : Prefix 25 → Works (bound 25) :=
  node_ok 25 531 1504 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n26 : Prefix 26 → Works (bound 26) :=
  node_ok 26 32 1055 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n27 : Prefix 27 → Works (bound 27) :=
  node_ok 27 1 992 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n28 : Prefix 28 → Works (bound 28) :=
  node_ok 28 31 1432 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n29 : Prefix 29 → Works (bound 29) :=
  node_ok 29 64 497 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n30 : Prefix 30 → Works (bound 30) :=
  node_ok 30 2 992 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n31 : Prefix 31 → Works (bound 31) :=
  node_ok 31 284 1504 4 (blank _) (by decide +kernel)
private def m32 : ℕ := 0xa9876543210a98765432100ba3f
set_option maxHeartbeats 1500000 in
private lemma arcs32 : Covered 32 (targets 1 m32) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n32 : Prefix 32 → Works (bound 32) :=
  node_ok 32 15 1472 4 arcs32 (by decide +kernel)
private def m33 : ℕ := 0xa9876543210a9876543210081f0a9857643210a986574321003133
set_option maxHeartbeats 1500000 in
private lemma arcs33 : Covered 33 (targets 2 m33) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n33 : Prefix 33 → Works (bound 33) :=
  node_ok 33 31 1472 4 (useTwins 4 0x102176a7 arcs33) (by decide +kernel)
private def m34 : ℕ := 0x348675a21094086759a3210f2f0
set_option maxHeartbeats 1500000 in
private lemma arcs34 : Covered 34 (targets 1 m34) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n34 : Prefix 34 → Works (bound 34) :=
  node_ok 34 31 480 4 (useTwins 2 0x87a9 arcs34) (by decide +kernel)
private def m35 : ℕ := 0x6543210a9873210a987654117e1
set_option maxHeartbeats 1500000 in
private lemma arcs35 : Covered 35 (targets 1 m35) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n35 : Prefix 35 → Works (bound 35) :=
  node_ok 35 30 1920 4 arcs35 (by decide +kernel)
private def m36 : ℕ := 0x4a321087659904321a876511be0
set_option maxHeartbeats 1500000 in
private lemma arcs36 : Covered 36 (targets 1 m36) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n36 : Prefix 36 → Works (bound 36) :=
  node_ok 36 140 416 3 arcs36 (by decide +kernel)
private def m37 : ℕ := 0xa9432187650a9432187650119e1
set_option maxHeartbeats 1500000 in
private lemma arcs37 : Covered 37 (targets 1 m37) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n37 : Prefix 37 → Works (bound 37) :=
  node_ok 37 384 384 3 (useTwins 2 0x2110 arcs37) (by decide +kernel)
private def m38 : ℕ := 0xa9876543210a98765432100ee23
set_option maxHeartbeats 1500000 in
private lemma arcs38 : Covered 38 (targets 1 m38) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n38 : Prefix 38 → Works (bound 38) :=
  node_ok 38 480 1550 4 (useTwins 2 0x3221 arcs38) (by decide +kernel)
private def m39 : ℕ := 0xa9876542130a9876541320058e9a9876543210a9876543210058e7a9876543210a9876543210058e34321065a987321054a98760207f4321065a987321054a98760207b4321065a987321054a9876020793421056a9873210459a876020773421056a9873210459a87602073
set_option maxHeartbeats 1500000 in
private lemma arcs39 : Covered 39 (targets 8 m39) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n39 : Prefix 39 → Works (bound 39) :=
  node_ok 39 16 2016 3 (useTwins 6 0x102110a99887 arcs39) (by decide +kernel)
private def m40 : ℕ := 0xa9876543210a98765432100b1e8439210a5876482103a9765091d8439210a6875482130a9765071b85987a60432169875a3210404199
set_option maxHeartbeats 1500000 in
private lemma arcs40 : Covered 40 (targets 4 m40) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n40 : Prefix 40 → Works (bound 40) :=
  node_ok 40 31 1472 4 (useTwins 4 0x211043a6 arcs40) (by decide +kernel)
private def m41 : ℕ := 0x8721039a65434a92105876136702931048a67539412058a7601bb02931048a67539412058a7610af0a9876534210a987653421004a33
set_option maxHeartbeats 1500000 in
private lemma arcs41 : Covered 41 (targets 4 m41) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n41 : Prefix 41 → Works (bound 41) :=
  node_ok 41 519 1504 4 (useTwins 4 0x1021a687 arcs41) (by decide +kernel)
private def m42 : ℕ := 0xa9876504321a9876532104149b1
set_option maxHeartbeats 1500000 in
private lemma arcs42 : Covered 42 (targets 1 m42) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n42 : Prefix 42 → Works (bound 42) :=
  node_ok 42 4 1504 3 (useTwins 1 0x10 arcs42) (by decide +kernel)
private def m43 : ℕ := 0xa9876543210a987654321008227a9876543210a9876543210150b3
set_option maxHeartbeats 1500000 in
private lemma arcs43 : Covered 43 (targets 2 m43) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n43 : Prefix 43 → Works (bound 43) :=
  node_ok 43 31 1376 4 (useTwins 1 0x32 arcs43) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n44 : Prefix 44 → Works (bound 44) :=
  node_ok 44 1 1537 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n45 : Prefix 45 → Works (bound 45) :=
  node_ok 45 3 1568 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n46 : Prefix 46 → Works (bound 46) :=
  node_ok 46 32 415 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n47 : Prefix 47 → Works (bound 47) :=
  node_ok 47 33 1569 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n48 : Prefix 48 → Works (bound 48) :=
  node_ok 48 672 1055 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n49 : Prefix 49 → Works (bound 49) :=
  node_ok 49 480 1564 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n50 : Prefix 50 → Works (bound 50) :=
  node_ok 50 3 704 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n51 : Prefix 51 → Works (bound 51) :=
  node_ok 51 5 1632 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n52 : Prefix 52 → Works (bound 52) :=
  node_ok 52 513 608 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n53 : Prefix 53 → Works (bound 53) :=
  node_ok 53 513 784 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n54 : Prefix 54 → Works (bound 54) :=
  node_ok 54 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n55 : Prefix 55 → Works (bound 55) :=
  node_ok 55 480 1539 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n56 : Prefix 56 → Works (bound 56) :=
  node_ok 56 8 1504 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n57 : Prefix 57 → Works (bound 57) :=
  node_ok 57 14 1504 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n58 : Prefix 58 → Works (bound 58) :=
  node_ok 58 31 1792 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n59 : Prefix 59 → Works (bound 59) :=
  node_ok 59 28 1984 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n60 : Prefix 60 → Works (bound 60) :=
  node_ok 60 3 608 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n61 : Prefix 61 → Works (bound 61) :=
  node_ok 61 3 1632 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n62 : Prefix 62 → Works (bound 62) :=
  node_ok 62 3 1696 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n63 : Prefix 63 → Works (bound 63) :=
  node_ok 63 9 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n64 : Prefix 64 → Works (bound 64) :=
  node_ok 64 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n65 : Prefix 65 → Works (bound 65) :=
  node_ok 65 3 736 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n66 : Prefix 66 → Works (bound 66) :=
  node_ok 66 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n67 : Prefix 67 → Works (bound 67) :=
  node_ok 67 3 1248 3 (blank _) (by decide +kernel)
private def m68 : ℕ := 0xa9876543210a9876543210219d4
set_option maxHeartbeats 1500000 in
private lemma arcs68 : Covered 68 (targets 1 m68) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n68 : Prefix 68 → Works (bound 68) :=
  node_ok 68 264 1520 3 arcs68 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n69 : Prefix 69 → Works (bound 69) :=
  node_ok 69 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n70 : Prefix 70 → Works (bound 70) :=
  node_ok 70 3 1248 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n71 : Prefix 71 → Works (bound 71) :=
  node_ok 71 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n72 : Prefix 72 → Works (bound 72) :=
  node_ok 72 9 864 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n73 : Prefix 73 → Works (bound 73) :=
  node_ok 73 3 992 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n74 : Prefix 74 → Works (bound 74) :=
  node_ok 74 3 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n75 : Prefix 75 → Works (bound 75) :=
  node_ok 75 6 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n76 : Prefix 76 → Works (bound 76) :=
  node_ok 76 192 803 3 (blank _) (by decide +kernel)
private def m77 : ℕ := 0xa9876543210a987654321026623a9875643210a98756432100dbe0439a1085762784213a9065071e4
set_option maxHeartbeats 1500000 in
private lemma arcs77 : Covered 77 (targets 3 m77) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n77 : Prefix 77 → Works (bound 77) :=
  node_ok 77 288 800 3 (useTwins 3 0x433285 arcs77) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n78 : Prefix 78 → Works (bound 78) :=
  node_ok 78 24 1760 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n79 : Prefix 79 → Works (bound 79) :=
  node_ok 79 9 992 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n80 : Prefix 80 → Works (bound 80) :=
  node_ok 80 6 480 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n81 : Prefix 81 → Works (bound 81) :=
  node_ok 81 24 1632 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n82 : Prefix 82 → Works (bound 82) :=
  node_ok 82 12 1504 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n83 : Prefix 83 → Works (bound 83) :=
  node_ok 83 31 376 4 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n84 : Prefix 84 → Works (bound 84) :=
  node_ok 84 6 1248 3 (blank _) (by decide +kernel)
private def m85 : ℕ := 0xa9876543210a98765432102a1b9a9876543210a98765432102a1a9
set_option maxHeartbeats 1500000 in
private lemma arcs85 : Covered 85 (targets 2 m85) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n85 : Prefix 85 → Works (bound 85) :=
  node_ok 85 519 1504 4 (useTwins 1 0x43 arcs85) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n86 : Prefix 86 → Works (bound 86) :=
  node_ok 86 4 159 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n87 : Prefix 87 → Works (bound 87) :=
  node_ok 87 12 480 3 (blank _) (by decide +kernel)
private def m88 : ℕ := 0x3942108a7653942108a7650ffe03942108a7653942108a7650ffa0a9876543210a98765432102be63a9876543210a98765432102be2384a6759321084a67593210151f084a6759321084a6759321015073
set_option maxHeartbeats 1500000 in
private lemma arcs88 : Covered 88 (targets 6 m88) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n88 : Prefix 88 → Works (bound 88) :=
  node_ok 88 543 1424 4 (useTwins 1 0x65 arcs88) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n89 : Prefix 89 → Works (bound 89) :=
  node_ok 89 8 543 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n90 : Prefix 90 → Works (bound 90) :=
  node_ok 90 8 543 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n91 : Prefix 91 → Works (bound 91) :=
  node_ok 91 16 543 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n92 : Prefix 92 → Works (bound 92) :=
  node_ok 92 4 1504 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n93 : Prefix 93 → Works (bound 93) :=
  node_ok 93 2 543 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n94 : Prefix 94 → Works (bound 94) :=
  node_ok 94 8 1504 3 (blank _) (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n95 : Prefix 95 → Works (bound 95) :=
  node_ok 95 27 768 3 (blank _) (by decide +kernel)
private def m96 : ℕ := 0xa9876543210a9876543210211f0
set_option maxHeartbeats 1500000 in
private lemma arcs96 : Covered 96 (targets 1 m96) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n96 : Prefix 96 → Works (bound 96) :=
  node_ok 96 224 1568 3 arcs96 (by decide +kernel)
private def m97 : ℕ := 0x2a43108765990432187a652ca0f
set_option maxHeartbeats 1500000 in
private lemma arcs97 : Covered 97 (targets 1 m97) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n97 : Prefix 97 → Works (bound 97) :=
  node_ok 97 30 992 4 (useTwins 1 0x43 arcs97) (by decide +kernel)
private def m98 : ℕ := 0x84a6579321084a57693210011f0
set_option maxHeartbeats 1500000 in
private lemma arcs98 : Covered 98 (targets 1 m98) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n98 : Prefix 98 → Works (bound 98) :=
  node_ok 98 159 1888 4 (useTwins 2 0x65a6 arcs98) (by decide +kernel)
private def m99 : ℕ := 0x29431087a6529431087a650afe019430287a65294310875a61466429431087a6529431087a6514661a9241087365a943107286507de8a9241087365a943107286507d68a9241087365a943107286507ce829431087a6529431087a65144e129431087a6529431087a650abe029431087a6529431087a6504ae12943108a65739402187a652c2a3a9876543210a987654321014227a9876543210a98765432102a8b9a9876543210a98765432102b0ab
set_option maxHeartbeats 1500000 in
private lemma arcs99 : Covered 99 (targets 13 m99) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n99 : Prefix 99 → Works (bound 99) :=
  node_ok 99 543 1632 4 (useTwins 5 0x104365a665 arcs99) (by decide +kernel)
private def m100 : ℕ := 0xa9876543210a987654321030fe0a9876543210a987654321030fa0a9876543210a987654321030f60a9876543210a987654321030be0a9876543210a987654321030b61482130a9765439210a6875141e178a96504321879a65321040311e78a96524310879a65324100311b
set_option maxHeartbeats 1500000 in
private lemma arcs100 : Covered 100 (targets 8 m100) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n100 : Prefix 100 → Works (bound 100) :=
  node_ok 100 280 352 3 (useTwins 3 0x2165a9 arcs100) (by decide +kernel)
private def m101 : ℕ := 0xa9867543210a986754321029ee086437521a9021a6958743014661
set_option maxHeartbeats 1500000 in
private lemma arcs101 : Covered 101 (targets 2 m101) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n101 : Prefix 101 → Works (bound 101) :=
  node_ok 101 480 1543 4 (useTwins 3 0x211087 arcs101) (by decide +kernel)
private def m102 : ℕ := 0xa8765943210a5987643210027f0a8765943210a5987643210027708a76549321094a87653210026f03942108a6573940218a765016e18a76549321094a8765321002670a0876543219a087654321902e61a8765943210a5987643210023f0321049a68754521306a98713bb0a6587932140a57698143201dba1a6587932140a57698143201db91a8765943210a5987643210023703942108a7653942108a76501b61a6785932104a57896043211db31321094a87654632105a98713af03214098a6573540217a98613ae1a9867543210a98675432101cab1a9876543210a987654321015aa3a9876543210a98765432101ca71a9876543210a98765432102c263a9867543210a98675432101c9b1a9865743210a985764321001993
set_option maxHeartbeats 1500000 in
private lemma arcs102 : Covered 102 (targets 21 m102) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n102 : Prefix 102 → Works (bound 102) :=
  node_ok 102 543 1504 4 (useTwins 8 0x211032211065a665 arcs102) (by decide +kernel)
private def m103 : ℕ := 0xa9865743210a985764321000ee0a3756849210a358674921000d689465783a2103a56879421000bb0435786a9210436758a9210009d8
set_option maxHeartbeats 1500000 in
private lemma arcs103 : Covered 103 (targets 4 m103) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n103 : Prefix 103 → Works (bound 103) :=
  node_ok 103 480 1567 4 arcs103 (by decide +kernel)
private def m104 : ℕ := 0xa9876543210a987654321006ce46a8975410329786a5410322c4ac6a9857432109875a64321003313
set_option maxHeartbeats 1500000 in
private lemma arcs104 : Covered 104 (targets 3 m104) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n104 : Prefix 104 → Works (bound 104) :=
  node_ok 104 992 1055 4 (useTwins 2 0x3265 arcs104) (by decide +kernel)
private def m105 : ℕ := 0x4810329a576349102a65872c6e084a5769103284a657910322c20f
set_option maxHeartbeats 1500000 in
private lemma arcs105 : Covered 105 (targets 2 m105) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n105 : Prefix 105 → Works (bound 105) :=
  node_ok 105 513 1568 3 (useTwins 4 0x32437687 arcs105) (by decide +kernel)
private def m106 : ℕ := 0xa9876543210a98765432102f9654813207a965329410a76850191da9876543210a98765432101d0e7a9876543210a98765432101d0e5a9876543210a98765432101386fa9876543210a98765432101386da9876543210a98765432101d83fa9876543210a98765432101d83d
set_option maxHeartbeats 1500000 in
private lemma arcs106 : Covered 106 (targets 8 m106) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n106 : Prefix 106 → Works (bound 106) :=
  node_ok 106 28 2016 4 (useTwins 9 0x10324332657665a998 arcs106) (by decide +kernel)
private def m107 : ℕ := 0x3294105876a0832147a965325e05a89764103297865a410322c3e0851409a327645a109732860cb133a9410587629832147a065271e4
set_option maxHeartbeats 1500000 in
private lemma arcs107 : Covered 107 (targets 4 m107) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n107 : Prefix 107 → Works (bound 107) :=
  node_ok 107 288 816 3 (useTwins 1 0x32 arcs107) (by decide +kernel)
private def m108 : ℕ := 0xa3210948765a5321049876023f04a321098657943021a8765023e1a3210948765a5321049876023708076594a32135a8764210901361a3876521049a087651943218af0a9876543210a98765432100f2e1a3214086759a042316987511ab14a321086579904132a876511aa34a321087659904321a876511a63
set_option maxHeartbeats 1500000 in
private lemma arcs108 : Covered 108 (targets 9 m108) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n108 : Prefix 108 → Works (bound 108) :=
  node_ok 108 480 1567 4 (useTwins 10 0x322110a3322110658665 arcs108) (by decide +kernel)
private def m109 : ℕ := 0xa9876543210a9876543210087e0a9876543210a9876543210086e093421087a652a43108976532668a9876543210a98765432101c5f0a9876543210a98765432101c5d0a9876543210a98765432101c4f090432187a652a431087659324e1a9876543210a9876543210083e084a7659321084a76593210109f039402187a652943108a657319e1409321a6875482130a7659321b19785a6423106a8957423100a09b
set_option maxHeartbeats 1500000 in
private lemma arcs109 : Covered 109 (targets 12 m109) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n109 : Prefix 109 → Works (bound 109) :=
  node_ok 109 24 1472 3 (useTwins 5 0x102110a687 arcs109) (by decide +kernel)
private def m110 : ℕ := 0x58a9761043287965a210430e6e094a510768328a2437910650e623a5410983276a54109832760ce133a5876942109476583a21006e07a9876543210a98765432100cde03a9410582769831047a26506ce4
set_option maxHeartbeats 1500000 in
private lemma arcs110 : Covered 110 (targets 6 m110) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n110 : Prefix 110 → Works (bound 110) :=
  node_ok 110 1568 1568 3 (useTwins 1 0x32 arcs110) (by decide +kernel)
private def m111 : ℕ := 0x98410327a652a931085476224e49a7865423109a78654231022c959a7865423109a78654231023487a7410238965a239108457622368a9876543210a987654321022b19a9876543210a98765432102330ba9876543210a98765432102399c
set_option maxHeartbeats 1500000 in
private lemma arcs111 : Covered 111 (targets 7 m111) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n111 : Prefix 111 → Works (bound 111) :=
  node_ok 111 31 480 4 (useTwins 1 0x10 arcs111) (by decide +kernel)
private def m112 : ℕ := 0xa7658943210a569874321013fe0a7658943210a569874321013be073a65984210854a763921036ae84832109a765349210a876510ae174a65893210845a7693210369f04832109a765349210a8765109e1
set_option maxHeartbeats 1500000 in
private lemma arcs112 : Covered 112 (targets 6 m112) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n112 : Prefix 112 → Works (bound 112) :=
  node_ok 112 24 1248 3 (useTwins 5 0x21106576a7 arcs112) (by decide +kernel)
private def m113 : ℕ := 0x69785a321045978a60432114760326587a91044365870a92132ee0789a6541032789a654103225670789a6541032789a65410320666169785a321045978a604321145e06a7859321049578a604321143e0a9876543210a9876543210061e49a7865321049a786504321329ac
set_option maxHeartbeats 1500000 in
private lemma arcs113 : Covered 113 (targets 8 m113) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n113 : Prefix 113 → Works (bound 113) :=
  node_ok 113 96 480 3 (useTwins 3 0x103265 arcs113) (by decide +kernel)
private def m114 : ℕ := 0xa9432108765a9321087654021e3a9876543210a9876543210188e3a9432187650a943218765011867
set_option maxHeartbeats 1500000 in
private lemma arcs114 : Covered 114 (targets 3 m114) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n114 : Prefix 114 → Works (bound 114) :=
  node_ok 114 480 1567 4 (useTwins 14 0x94433221a9944332216576658776 arcs114) (by decide +kernel)
private def m115 : ℕ := 0x68a957214308795a621430146e0a2659187430a643872195014662a9876543210a9876543210286616a8759432109587a643210143e0846573a921043a68795210141e8a9876543210a9876543210281e1436587a9210436587a9210321b8a9876543210a9876543210289a9
set_option maxHeartbeats 1500000 in
private lemma arcs115 : Covered 115 (targets 8 m115) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n115 : Prefix 115 → Works (bound 115) :=
  node_ok 115 96 480 3 (useTwins 5 0x21436587a9 arcs115) (by decide +kernel)
private def m116 : ℕ := 0x7658a943210657a984321013fe07658a943210657a984321013f60783241a9065439a10687521bee1a9876543210a987654321008e617a865943210958a7643210013e0783241a9065439a10687521bae1a9876543210a9876543210111f078a96534210879a653421003117
set_option maxHeartbeats 1500000 in
private lemma arcs116 : Covered 116 (targets 8 m116) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n116 : Prefix 116 → Works (bound 116) :=
  node_ok 116 273 352 3 (useTwins 6 0x1021326576a9 arcs116) (by decide +kernel)
private def m117 : ℕ := 0xa9876542103a987654032102e6829431087a6529431087a6514661a6587921043a57698104321dba8a6587921043a57698104321db982941038a65739402185a7610ae8a9867542103a98675403211cab884a6759210384a67590321029b8a9876542130a987654132003199
set_option maxHeartbeats 1500000 in
private lemma arcs117 : Covered 117 (targets 8 m117) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n117 : Prefix 117 → Works (bound 117) :=
  node_ok 117 543 1504 4 (useTwins 7 0x21104365a66587 arcs117) (by decide +kernel)
private def m118 : ℕ := 0xa9876543210a98765432101d8e34321065a987321054a98760207f4321056a987321045a98760206fa9876543210a987654321013867
set_option maxHeartbeats 1500000 in
private lemma arcs118 : Covered 118 (targets 4 m118) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n118 : Prefix 118 → Works (bound 118) :=
  node_ok 118 31 2016 4 (useTwins 16 0x102110322110433221988776a9988776 arcs118) (by decide +kernel)
private def m119 : ℕ := 0x9a8765432109a876543210326e1294310876a519432087a652c6272943108765a09432187a652d5689a8765432109a876543210325614376589210a045876a93211351978965a24310589a763241010d0b78965a24310589a763241001d079a8765432109a876543210324e1294310876a519432087a652c4279a8765432109a876543210322e1294310876a519432087a652c227
set_option maxHeartbeats 1500000 in
private lemma arcs119 : Covered 119 (targets 11 m119) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n119 : Prefix 119 → Works (bound 119) :=
  node_ok 119 31 480 4 (useTwins 7 0x10211043657665 arcs119) (by decide +kernel)
private def m120 : ℕ := 0x9043218a7653a4210876593a6e1a9876543210a98765432102dec89043218a7653a4210876593a6c19043218a7653a4210876593a4e1a9876543210a98765432102f267a9876543210a98765432102e24ba9876543210a98765432102f247a9876543210a9876543210109f03942108a7653942108a765109e1a9876543210a9876543210109334832109a765349210a87652e927a9876543210a98765432102f067
set_option maxHeartbeats 1500000 in
private lemma arcs120 : Covered 120 (targets 12 m120) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n120 : Prefix 120 → Works (bound 120) :=
  node_ok 120 31 1472 4 (useTwins 6 0x10211076a776 arcs120) (by decide +kernel)
private def m121 : ℕ := 0xa9876543210a987654321011fe1a9876543210a987654321011fa1a9876543210a987654321011be1a9876543210a987654321013ba8a9876543210a987654321011ba1a9876543210a9876543210039e3a9876543210a9876543210039a3a9876543210a98765432101d0e7a9876543210a9876543210138aba9876543210a98765432101d0a7
set_option maxHeartbeats 1500000 in
private lemma arcs121 : Covered 121 (targets 10 m121) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n121 : Prefix 121 → Works (bound 121) :=
  node_ok 121 31 1920 4 (useTwins 11 0x1021104365879887a99887 arcs121) (by decide +kernel)
private def m122 : ℕ := 0xa9432108765a9321087654021e3a9876543210a9876543210391e1a9876543210a9876543210188e3a9876543210a98765432101286fa9876543210a987654321012867
set_option maxHeartbeats 1500000 in
private lemma arcs122 : Covered 122 (targets 5 m122) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n122 : Prefix 122 → Works (bound 122) :=
  node_ok 122 224 224 3 (useTwins 21 0x322110433221109443322110a99443322110657687 arcs122) (by decide +kernel)
private def m123 : ℕ := 0x6587a9432106587a94321013fe06587a9432106587a94321013fa0a9865743210a98576432103a6e0a9865743210a98576432103a6a16a8759432109587a64321036be0846759a321045a7869321010bb0348675a21094086759a321362f0348657a90214385769a10226ae1a9876543210a9876543210111f0846570a932143a68792105141e1a9875643210a9875643210131b187a9653241087a9652431039993
set_option maxHeartbeats 1500000 in
private lemma arcs123 : Covered 123 (targets 12 m123) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n123 : Prefix 123 → Works (bound 123) :=
  node_ok 123 416 416 3 (useTwins 8 0x21103221106587a9 arcs123) (by decide +kernel)
private def m124 : ℕ := 0x6578a9342106578a93421013fe06578a9342106578a93421013fa069758a342105968a7342103c760a9876543210a987654321000ee02376589a41034587629a1026e70a3865749021a385764910235e6169785a342105978a63421036de073658a94210546a873921010da87a865349210938a764521010ce89832147a0653a94105876235ce1a9876543210a987654321000be0a9876543210a987654321027b70836574a921043a68759210141f0a3867549210a38675492100a1e8a9876534210a9876534210329b8
set_option maxHeartbeats 1500000 in
private lemma arcs124 : Covered 124 (targets 15 m124) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n124 : Prefix 124 → Works (bound 124) :=
  node_ok 124 352 352 3 (useTwins 3 0x211065 arcs124) (by decide +kernel)
private def m125 : ℕ := 0xa3210948765a5321049876023f04a321098657943021a8765023e1a9876543210a9876543210363e0a9876543210a98765432100c3709078654a3213a7865421093a361a4786593210a47865932100c2f0a9876543210a9876543210362e1a3876521094a187650943212a71a9876543210a987654321012263a9876543210a98765432100c1f08976504a32139a87642105109e14087659a321348765a21093a0f1
set_option maxHeartbeats 1500000 in
private lemma arcs125 : Covered 125 (targets 12 m125) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n125 : Prefix 125 → Works (bound 125) :=
  node_ok 125 352 352 3 (useTwins 9 0x322110a33221106586 arcs125) (by decide +kernel)
private def m126 : ℕ := 0x478956a1032478956a103226e234386579a102348576a9021133e4a1865974320a5847632190133e14386579a102348576a902113364879065a143248a9652103731b61478965a1032478965a103207a6343a10286759804231a95763522789726543a1029a86543710319e4a1865974320a5847632190131e1a9876543210a9876543210078eca9875643210a9875643210268bca1432086957a2403187695350ad
set_option maxHeartbeats 1500000 in
private lemma arcs126 : Covered 126 (targets 12 m126) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n126 : Prefix 126 → Works (bound 126) :=
  node_ok 126 352 1055 4 (useTwins 9 0x10a110324332658665 arcs126) (by decide +kernel)
private def m127 : ℕ := 0x4386579a102348576a9021133e4a1865974320a5847632190133e1a9876543210a98765432103f3e04386579a102348576a902113364879065a143248a9652103731b61478965a1032478965a10323f2e4a9876543210a98765432103f2e14386579a102348576a902109a65478965a1032478965a103207a6389726543a1029a86543710319e4a1865974320a5847632190131e1a9876543210a9876543210078eca1865974320a5847632190098e5
set_option maxHeartbeats 1500000 in
private lemma arcs127 : Covered 127 (targets 13 m127) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n127 : Prefix 127 → Works (bound 127) :=
  node_ok 127 352 352 3 (useTwins 8 0x10a1103243326586 arcs127) (by decide +kernel)
private def m128 : ℕ := 0xa9876543210a98765432103a6e0348657a90214385769a10226e61a3210948765a5321049876023f0a3210948765a5321049876023e0a3210948765a5321049876023d0a3210987564a543120987635253a9876543210a9876543210131f1a9876543210a9876543210131e1a9876543210a9876543210131d1a9876543210a9876543210098d3a9321087564a94312087650385fa9321087564a943120876535057
set_option maxHeartbeats 1500000 in
private lemma arcs128 : Covered 128 (targets 12 m128) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n128 : Prefix 128 → Works (bound 128) :=
  node_ok 128 448 1551 4 (useTwins 10 0x102110322110768776a9 arcs128) (by decide +kernel)
private def m129 : ℕ := 0xa9857643210a98657432103a6e0a3210948765a5321049876023f0845976a321047a65893210313e0845769a321045a7689321010bd0348576a21094086579a321362f0348576a90214386579a10207ae1348576a21094086579a321122d1a9876543210a9876543210131f1a9876543210a9876543210401f0a9876543210a9876543210131e1a9876543210a9876543210131d1a9876543210a9876543210400f1a9876543210a9876543210098d3
set_option maxHeartbeats 1500000 in
private lemma arcs129 : Covered 129 (targets 13 m129) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n129 : Prefix 129 → Works (bound 129) :=
  node_ok 129 448 448 3 (useTwins 8 0x21103221107687a9 arcs129) (by decide +kernel)
private def m130 : ℕ := 0xa9876543210a98765432100d7e0a9876543210a98765432100d7a0697a58324107958a62431031f60a9876543210a98765432100d6e0a9876543210a987654321025e61697a58324107958a62431031de01932047a658390421587a631da49831047a2653a941058276374e47496581a032385a769104235ce1a9876543210a9876543210343e0476985a1032476985a10320d3b087946510a3228a9657104331b707a986514032987a65310420636176132a94085541a90376823733187946510a3228a96571043319f09476583a2103a587694210371e4
set_option maxHeartbeats 1500000 in
private lemma arcs130 : Covered 130 (targets 16 m130) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n130 : Prefix 130 → Works (bound 130) :=
  node_ok 130 352 352 3 (useTwins 3 0x103265 arcs130) (by decide +kernel)
private def m131 : ℕ := 0x6a8579432109586a74321010fe06a8579432109586a74321010fa069758a342105968a73421010f606a8579432109586a74321010ee09a7865342109a7865342100a5e073658a94210546a87392103c5a8a3867549210a38675492103e4e89832147a0653a941058762374e1a9875643021a987564310235ca9a9876543210a98765432100a3e0846579a321045a687932103c3b09476853a2103a6875942103e370a7421389065a3491085762373619a7856340219a78563410235b314978653a210397865a42103b9f03a8765492109387654a2103b9e8
set_option maxHeartbeats 1500000 in
private lemma arcs131 : Covered 131 (targets 16 m131) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n131 : Prefix 131 → Works (bound 131) :=
  node_ok 131 416 416 3 (useTwins 3 0x211065 arcs131) (by decide +kernel)
private def m132 : ℕ := 0xa9865743210a985764321010fe0a9865743210a985764321010ee0938a65472107a8365492100966809432187a652943108765a3be618a65749321094a6875321013df08a65749321094a6875321013cf009432187a652943108765a3bce1a9865743210a985764321010be0a9865743210a985764321010ae1a9876542310a987654231036a2b84a6579321084a576932103c1f0a9876540321a9876542103319e1409321a6857482031a7659321b1a9876542130a987654132031199a9876543210a98765432100311b
set_option maxHeartbeats 1500000 in
private lemma arcs132 : Covered 132 (targets 15 m132) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n132 : Prefix 132 → Works (bound 132) :=
  node_ok 132 9 1376 3 (useTwins 5 0x211065a665 arcs132) (by decide +kernel)
private def m133 : ℕ := 0x10843265a97218043765a932683a9876543210a987654321038e31764328910a5145a908763237623a9876543102a98765430213e617a9876543102a98765430213e615a9876543210a987654321038e13a9876543102a98765430213e6074932107865a093421a876531da43294106578a0812437a9653258c789a6541032789a65410322448da9876543210a987654321024487a9876543210a987654321024b70467328a1095415890a763235a336510a9328746521a904387399f0a9876543210a9876543210061e4789a6541032789a6541032389b4a6410983275a5419083276371ac
set_option maxHeartbeats 1500000 in
private lemma arcs133 : Covered 133 (targets 17 m133) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n133 : Prefix 133 → Works (bound 133) :=
  node_ok 133 287 1760 4 (useTwins 3 0x103265 arcs133) (by decide +kernel)
private def m134 : ℕ := 0xa3210948765a5321049876023f0a9875643210a9875643210363e0a9876543210a98765432100c3709078564a3213a7856421093a361a4786593210a47865932100c2f04085769a321348657a21093dae1a3857621409a086572943112ad1a3876521094a187650943212a71a9875643210a987564321012263a4786593210a4786593210361f08976504a32139a87642105369e19076854a3213a6875421093d9714087659a321348765a21093a0f1a9876541032a9876541032268d3a4786593210a478659321012073
set_option maxHeartbeats 1500000 in
private lemma arcs134 : Covered 134 (targets 15 m134) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n134 : Prefix 134 → Works (bound 134) :=
  node_ok 134 224 224 3 (useTwins 9 0x322110a33221108576 arcs134) (by decide +kernel)
private def m135 : ℕ := 0x29341087a6529431078a6514661a6587921043a57698104321dba82941038a65739402185a7610ae82931408a65739402168a753c2e1a9865742103a985764032110a9ba9865732104a985760432110a97a9865742103a985764032110a8ba9865732104a985760432110a87a9876534210a9876534210142272934108a67539412078a65031b8a9876532140a9876514320031993210489a6573450216a9870211fa8965723104a89576034213811b3210489a6573450216a98702117a9865732104a98576043211089fa9865732104a98576043211089ba9865732104a985760432110897
set_option maxHeartbeats 1500000 in
private lemma arcs135 : Covered 135 (targets 17 m135) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n135 : Prefix 135 → Works (bound 135) :=
  node_ok 135 15 1504 4 (useTwins 6 0x10211065a665 arcs135) (by decide +kernel)
private def m136 : ℕ := 0xa8765943210a5987643210027f08a76549321094a87653210026f03214908a7653642107a98513ee1a8765943210a5987643210023f0a7658903214a5698703214023e1321049a78654523106a98713b703942108a7653942108a76501b61a7685932140a57986143201db31324109a76584503218a9761db23321094a87654632105a98713af03214098a7653542107a98613ae1a9876543210a98765432101ca713241098a7653542108a97635263a9876543210a98765432101c971a9876543210a987654321001933
set_option maxHeartbeats 1500000 in
private lemma arcs136 : Covered 136 (targets 15 m136) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n136 : Prefix 136 → Works (bound 136) :=
  node_ok 136 543 1504 4 (useTwins 11 0x2110322110657665a77665 arcs136) (by decide +kernel)
private def m137 : ℕ := 0x2a43108765990432187a653afe02a43108765990432187a653afa0436587a9210436587a921032ee0a9865743210a9857643210326a1846573a921043a6879521014668436587a9210436587a921039e63436587a9210436587a921039e616a8759432109587a643210143e06a8759432109587a643210143a86a8759432109587a64321014398846573a921043a68795210142e865438721a902165a98743039ae1436587a9210436587a921039a6324a9106587387214390a653a9f8846573a921043a68795210141e8a9876543210a9876543210399e1a9876543210a9876543210329b887a9652143087a96521430399a9a9876543210a98765432103999ba9876543210a987654321039999a9876543210a98765432103998b24a9106587387214390a653a8f8436875a9210437685a9210320b9
set_option maxHeartbeats 1500000 in
private lemma arcs137 : Covered 137 (targets 23 m137) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n137 : Prefix 137 → Works (bound 137) :=
  node_ok 137 224 480 3 (useTwins 7 0x102110436587a9 arcs137) (by decide +kernel)
private def m138 : ℕ := 0x7658a943210657a98432103cfe07658a943210657a98432103cf602a43108765990432187a6510721482310a7659409321a78651cf03a9876543210a9876543210326e1a9876542103a98765403213a668a9876543210a987654321032663a9876543210a987654321032661a9876542103a98765403213a6299a8765432109a8765432103bbe0a9876543210a9876543210322e12a43108765990432187a65423682a43108765990432187a6536b617a896543210978a654321031b1978a65924310859a763241010b0b78a65924310859a763241001b07a9876543210a9876543210092e8a9876543210a987654321032263a9876543210a98765432102922ba9876543210a9876543210091e8a9876543210a9876543210321e1a9867543210a986754321044978a9857604321a98657321044293978a96524310879a65324100311f78a96524310879a65324100311b78a96524310879a65324100310f
set_option maxHeartbeats 1500000 in
private lemma arcs138 : Covered 138 (targets 26 m138) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n138 : Prefix 138 → Works (bound 138) :=
  node_ok 138 264 992 3 (useTwins 8 0x10211043657665a9 arcs138) (by decide +kernel)
private def m139 : ℕ := 0xa8765943210a5987643210027f0a9876543210a9876543210337e08a76549321094a87653210026f03214908a6573640217a98513ee1a9876543210a9876543210336e032109487a652643105a98713e7032149087a652643107a9853ce6132109487a652643105a98713df032149087a652643107a98513de132109487a652643105a98713cf032149087a652643107a98513ce1a8765943210a5987643210023f0a9876543210a9876543210333e0321049a68754521306a98713bb0a6587932140a57698143201dba1321094a87654632105a98713af03214098a6573540217a98613ae1a9867543210a98675432101cab1a9876543210a987654321015aa384a7659321084a765932101ca71a9876543210a98765432102c26384a6759321084a67593210331f039402187a652943108a657319e1a9876540321a98765421033a9b184a7659321084a765932101c8f1a9876543210a9876543210150b3
set_option maxHeartbeats 1500000 in
private lemma arcs139 : Covered 139 (targets 26 m139) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n139 : Prefix 139 → Works (bound 139) :=
  node_ok 139 1248 1504 4 (useTwins 9 0x211032211065a66587 arcs139) (by decide +kernel)
private def m140 : ℕ := 0xa9876543210a9876543210027f0a9876543210a9876543210027d0a9876543210a9876543210023f0a9876543210a9876543210023d0321045a98764321056a987139f0a9876543210a9876543210039e33542108a9763241098a765019d1a9876543210a9876543210039c3a9876532140a98765143201d8f1a9876543210a98765432101d0e7a9876543210a9876543210350e33542107a9863214098a7651c8d3a9876543210a98765432101d0c74321065a987321054a98760207f3421056a9873210459a87602077a9876532410a987652431013873a9876543210a98765432101386fa9876543210a9876543210138674321065a987321054a98760205fa9876543210a987654321013857a9876543210a98765432101384fa9876543210a98765432103b03fa9876543210a98765432103b037
set_option maxHeartbeats 1500000 in
private lemma arcs140 : Covered 140 (targets 23 m140) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n140 : Prefix 140 → Works (bound 140) :=
  node_ok 140 31 80 3 (useTwins 15 0x1021103221108776988776a9988776 arcs140) (by decide +kernel)
private def m141 : ℕ := 0xa9876543210a987654321003be3a9876543210a9876543210039e3a9876543210a98765432101d0e7a9876543210a9876543210350e34321065a987321054a98760207fa9876543210a98765432101386fa9876543210a98765432103c867a9876543210a98765432103b03fa9876543210a98765432104602f
set_option maxHeartbeats 1500000 in
private lemma arcs141 : Covered 141 (targets 9 m141) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n141 : Prefix 141 → Works (bound 141) :=
  node_ok 141 15 31 4 (useTwins 22 0x1021103221433265766587766598877665a998877665 arcs141) (by decide +kernel)
private def m142 : ℕ := 0x29341087a6529431078a653afe02931048a65739402158a7610ef0a9876543210a987654321043ee029341087a6529431078a6531e7021049387a6526431075a9813e6890321487a652a4310587694566129341087a6529431078a6531df029431087a6529431087a6531de829341087a6529431078a6531cf029431087a6529431087a6531ce890342178a652a3410786593e4e12931048a65739402158a7610bf029341087a6529431078a653abe02931048a65739402158a7601bb0a6587921043a57698104321dba82931048a65739402158a7610af02941038a65739402185a7610ae82931408a65739402168a753c2e1a9867542103a98675403211cab8a9876532104a987650432115ab1a9876532104a98765043212c271a9876534210a98765342100e263239104a876548321059a763c1f829341087a6529431078a65319f029431087a6529431087a65319e829301487a6529431058a67319e1349210a68754821309a765451b8879a652134078a96512430451b153a6879214084657a193202c1a9239104a876548321059a763c0f8a9876532104a9876504321150b9
set_option maxHeartbeats 1500000 in
private lemma arcs142 : Covered 142 (targets 31 m142) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n142 : Prefix 142 → Works (bound 142) :=
  node_ok 142 1248 1504 4 (useTwins 7 0x10211065a66587 arcs142) (by decide +kernel)
private def m143 : ℕ := 0xa6587921043a57698104321db982941308a65739402186a751cb89a9867542103a98675403211cab8a9876542103a987654032115aa92943108a65739402187a652c2a3a9865742103a985764032110a9ba9865742103a985764032101a99a9865742103a985764032110a8fa9865742103a985764032110a8ba9876543210a987654321031a87a9876542103a98765403212c269a9876543210a98765432100e26384a6759210384a6759032110239a9876542103a987654032136a2fa9876542103a987654032136a2b43a68795210846573a921044a27a9876543210a98765432103aa1fa9876543210a98765432103aa1ba9876534210a98765342104720fa9875643021a9875643102349b9879a652143078a96521430451a9a9876543210a98765432103199b879a652143078a9652143045199a9876543210a98765432103198b29431087a6529431087a65318e9439210a6875482130a9765450b9a9876543210a9876543210318aba9876543210a98765432103189fa9876543210a98765432103189ba9876543210a98765432103188f29a8764351089765243a102683f439210a6875482130a97654503b43a68795210846573a92104482f
set_option maxHeartbeats 1500000 in
private lemma arcs143 : Covered 143 (targets 33 m143) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n143 : Prefix 143 → Works (bound 143) :=
  node_ok 143 31 527 4 (useTwins 8 0x1021104365a66587 arcs143) (by decide +kernel)
private def m144 : ℕ := 0xa8765943210a5987643210027f08a76549321094a87653210025f0a8765943210a5987643210023f0321049a78654523106a98713b70a7685932140a57986143201db313942108a7653942108a7651cb234321098a765354210a98760231f3421098a7653542109a87602317a7658932410a569872431013b134321089a765345210a98760230fa7658943210a569874321013b07a9876543210a98765432101ca71a9876543210a98765432102f267a9876543210a987654321010a3fa9876543210a987654321010a37a9876543210a987654321001a33958a76432107a8659432103a22fa9876543210a98765432103c227a9876543210a98765432104421fa9876543210a987654321044217349210a87654832109a765381f0409321a7865482310a7659451713941208a7653942108a67515163859a763241078a65924310451334832109a765349210a87652e9274321089a765345210a98760211fa9876543210a9876543210381174321089a765345210a98760210fa9876543210a98765432102e8f1a9867543210a986754321015073a9876543210a98765432102f067a9876543210a98765432101083fa9876543210a987654321010837
set_option maxHeartbeats 1500000 in
private lemma arcs144 : Covered 144 (targets 33 m144) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n144 : Prefix 144 → Works (bound 144) :=
  node_ok 144 31 272 3 (useTwins 12 0x102110322110657665a77665 arcs144) (by decide +kernel)
private def m145 : ℕ := 0xa9876543210a98765432102c663a9876543210a98765432102c463a6587932140a57698143201db91879a653241078a9652431045383a9867543210a98675432101cab1a9876543210a987654321015aa3a9865743210a985764321010a9fa9865743210a985764321010a97a9865743210a985764321001a93a9865743210a985764321010a8fa9865743210a985764321010a8784a7659321084a765932101ca71a9876543210a987654321036a67a9876543210a98765432102c263a9876543210a98765432101023fa9876543210a987654321010237a9876543210a9876543210102339587a6432106a8759432103da2fa9876543210a987654321036a27a9876543210a987654321045a1fa9876543210a987654321045a17879a653241078a96524310451a3879a653421078a965342103a197879a653241078a9652431045193879a653421078a965342103a187a9876543210a98765432102c0e3a9876543210a9876543210150b3a9876543210a9876543210368a7a9876543210a98765432103109fa9876543210a987654321042097a9876543210a98765432103108f84a6759321084a6759321015073a9876543210a987654321036867a9876543210a98765432103683fa9876543210a9876543210368379587a6432106a8759432103d82f
set_option maxHeartbeats 1500000 in
private lemma arcs145 : Covered 145 (targets 36 m145) :=
  chunk _ _ _ (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma n145 : Prefix 145 → Works (bound 145) :=
  node_ok 145 31 527 4 (useTwins 10 0x10211032211065a66587 arcs145) (by decide +kernel)
private lemma done20 : Prefix 20 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode base n0) n1) n2) n3) n4) n5) n6) n7) n8) n9) n10) n11) n12) n13) n14) n15) n16) n17) n18) n19)
private lemma done40 : Prefix 40 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done20 n20) n21) n22) n23) n24) n25) n26) n27) n28) n29) n30) n31) n32) n33) n34) n35) n36) n37) n38) n39)
private lemma done60 : Prefix 60 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done40 n40) n41) n42) n43) n44) n45) n46) n47) n48) n49) n50) n51) n52) n53) n54) n55) n56) n57) n58) n59)
private lemma done80 : Prefix 80 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done60 n60) n61) n62) n63) n64) n65) n66) n67) n68) n69) n70) n71) n72) n73) n74) n75) n76) n77) n78) n79)
private lemma done100 : Prefix 100 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done80 n80) n81) n82) n83) n84) n85) n86) n87) n88) n89) n90) n91) n92) n93) n94) n95) n96) n97) n98) n99)
private lemma done120 : Prefix 120 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done100 n100) n101) n102) n103) n104) n105) n106) n107) n108) n109) n110) n111) n112) n113) n114) n115) n116) n117) n118) n119)
private lemma done140 : Prefix 140 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done120 n120) n121) n122) n123) n124) n125) n126) n127) n128) n129) n130) n131) n132) n133) n134) n135) n136) n137) n138) n139)
private lemma done146 : Prefix 146 :=
  (nextNode (nextNode (nextNode (nextNode (nextNode (nextNode done140 n140) n141) n142) n143) n144) n145)
/- The sorted attachment words of length five and four, by rank. -/
private def get5 (r : ℕ) (k : Fin 5) : Fin 4 :=
  ⟨(0xffffeff7fcfebf9fe3f5fd3f0fabe9fa3e5f93e0f57d4f43c0eaba9ea3a5e93a0e5794e4380d5754d4340c02aaaa6a8a96a4a8295a5290a02559525090200555545414040000 >>> (2*(5*r+k.val))) % 4,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1000000 in
private lemma seq5 : ∀ x0 x1 x2 x3 x4 : Fin 4, x0 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 → x3 ≤ x4 →
    let r := ((x0.val+0)/1) + ((x1.val+0)*(x1.val+1)/2) + ((x2.val+0)*(x2.val+1)*(x2.val+2)/6) + ((x3.val+0)*(x3.val+1)*(x3.val+2)*(x3.val+3)/24) + ((x4.val+0)*(x4.val+1)*(x4.val+2)*(x4.val+3)*(x4.val+4)/120)
    r < 56 ∧ get5 r 0 = x0 ∧
      get5 r 1 = x1 ∧
      get5 r 2 = x2 ∧
      get5 r 3 = x3 ∧
      get5 r 4 = x4 := by decide +kernel

private lemma index5 {f : Fin 5 → Fin 4} (h : Monotone f) :
    ∃ r < 56, f = get5 r := by
  obtain ⟨hr, h0, h1, h2, h3, h4⟩ := seq5 (f 0) (f 1) (f 2) (f 3) (f 4) (h (by decide : (0 : Fin 5) ≤ 1)) (h (by decide : (1 : Fin 5) ≤ 2)) (h (by decide : (2 : Fin 5) ≤ 3)) (h (by decide : (3 : Fin 5) ≤ 4))
  refine ⟨_,hr,?_⟩
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm
  · exact h4.symm

private def get4 (r : ℕ) (k : Fin 4) : Fin 4 :=
  ⟨(0xfffefdfcfaf9f8f5f4f0eae9e8e5e4e0d5d4d0c0aaa9a8a5a4a0959490805554504000 >>> (2*(4*r+k.val))) % 4,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1000000 in
private lemma seq4 : ∀ x0 x1 x2 x3 : Fin 4, x0 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 →
    let r := ((x0.val+0)/1) + ((x1.val+0)*(x1.val+1)/2) + ((x2.val+0)*(x2.val+1)*(x2.val+2)/6) + ((x3.val+0)*(x3.val+1)*(x3.val+2)*(x3.val+3)/24)
    r < 35 ∧ get4 r 0 = x0 ∧
      get4 r 1 = x1 ∧
      get4 r 2 = x2 ∧
      get4 r 3 = x3 := by decide +kernel

private lemma index4 {f : Fin 4 → Fin 4} (h : Monotone f) :
    ∃ r < 35, f = get4 r := by
  obtain ⟨hr, h0, h1, h2, h3⟩ := seq4 (f 0) (f 1) (f 2) (f 3) (h (by decide : (0 : Fin 4) ≤ 1)) (h (by decide : (1 : Fin 4) ≤ 2)) (h (by decide : (2 : Fin 4) ≤ 3))
  refine ⟨_,hr,?_⟩
  funext i
  fin_cases i
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

private def code (a : Fin 5 → Fin 4) (b : Fin 4 → Fin 4) (i : V) : Fin 4 :=
  if h : i.val < 5 then a ⟨i.val,h⟩
  else if k : i.val < 9 then b ⟨i.val-5,by omega⟩ else 0

private def layout (a : Fin 5 → Fin 4) (b : Fin 4 → Fin 4) : Matrix := fun i j =>
  let s := code a b
  if i.val < 9 then
    if j.val < 9 then
      (decide (i.val < 5) != decide (j.val < 5)) && ((s i).val &&& (s j).val == 0)
    else (s i).val.testBit (j.val - 9)
  else if j.val < 9 then (s j).val.testBit (i.val - 9)
  else (i != j) && all11 fun k => s k != 3

private def pairs : List (V × V) :=
  [(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,9),(5,10),(6,9),(6,10),(7,9),(7,10),(8,9),(8,10),(9,10)]

private lemma pair_cover {a : Fin 5 → Fin 4} {b : Fin 4 → Fin 4} {i j : V}
    (edge : layout a b i j) : (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by
  have present : ∀ i j : V,
      ((i.val < 5 ∧ 5 ≤ j.val) ∨ (j.val < 5 ∧ 5 ≤ i.val) ∨
       ((9 ≤ i.val ∨ 9 ≤ j.val) ∧ i ≠ j)) →
      (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by decide +kernel
  apply present
  by_cases e : i = j
  · subst j; by_cases k : i.val < 9 <;> simp [layout,k] at edge
  unfold layout at edge
  split at edge
  · rename_i hi
    split at edge
    · by_cases k : i.val < 5 <;> by_cases l : j.val < 5 <;> first | omega | simp [k,l] at edge
    · exact Or.inr (Or.inr ⟨Or.inr (by omega),e⟩)
  · exact Or.inr (Or.inr ⟨Or.inl (by omega),e⟩)

private def validPair (M : Matrix) (h e : ℕ) :=
  all11 (fun i => perm (e >>> 44) (perm e i) == i) &&
  pairs.all fun x => !M x.1 x.2 ||
    (graph h (perm e x.1) (perm e x.2) && graph h (perm e x.2) (perm e x.1))

private lemma validPair_ok {M : Matrix} {h e : ℕ}
    (v : validPair M h e) : ∃ p : Equiv.Perm V,
    ∀ i j, (i,j) ∈ pairs → M i j → graph h (p i) (p j) ∧ graph h (p j) (p i) := by
  simp only [validPair,all11_iff,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true'] at v
  have inv : Function.LeftInverse (perm (e >>> 44)) (perm e) := v.1
  refine ⟨Equiv.ofBijective (perm e) ((Finite.injective_iff_bijective).mp inv.injective),?_⟩
  intro i j ij hij
  exact (v.2 (i,j) ij).resolve_left (by simp [hij])

private def pairMass (M : Matrix) := (pairs.map fun x => bit (M x.1 x.2)).sum

private lemma pairMass_bound {M : Matrix} {a : Fin 5 → Fin 4} {b : Fin 4 → Fin 4}
    (cover : Within M (layout a b)) (sym : ∀ i j, M i j → M j i) :
    (total fun i => total fun j => bit (M i j)) ≤ 2 * pairMass (layout a b) := by
  let w (x : V × V) := bit (layout a b x.1 x.2)
  let val (x : V × V) := if x ∈ pairs.toFinset then w x else 0
  have sumval : ∑ x, val x = pairMass (layout a b) := by
    rw [show (∑ x, val x) = ∑ x ∈ pairs.toFinset, w x by
      unfold val; rw [← sum_filter,filter_mem_eq_inter,univ_inter]]
    exact List.sum_toFinset w (by decide : pairs.Nodup)
  have high : ∀ x : V × V, bit (M x.1 x.2) ≤ val x + val x.swap := by
    rintro ⟨i,j⟩
    by_cases h : M i j = true
    · have h1 := cover i j h
      have h2 := cover j i (sym i j h)
      rcases pair_cover h1 with q|q <;> simp [val,w,q,h,h1,h2,bit]
    · simp [bit,h]
  unfold total
  simp only
  rw [← Fintype.sum_prod_type' (fun x y => bit (M x y))]
  refine (sum_le_sum (s := univ) (fun i _ => high i)).trans ?_
  have eq := Equiv.sum_comp (Equiv.prodComm V V) val
  change (∑ x : V × V, val x.swap) = ∑ x, val x at eq
  rw [sum_add_distrib,eq,sumval,two_mul]


private def entrance (a b v : ℕ) :=
  let M := layout (get5 a) (get4 b)
  let d := v &&& 511
  if v == 0 then decide (pairMass M < 20)
  else decide (d < 146) && validPair M (bound d) (v >>> 9)

private def batches (a n v : ℕ) :=
  (List.range n).all (fun i => entrance a i ((v >>> (97*i)) &&& (2^97-1)))

private def Door (a : ℕ) : Prop := ∀ b < 35, ∃ v, entrance a b v

private lemma door (a v : ℕ) (ok : batches a 35 v) : Door a := by
  intro b hb
  simp only [batches,List.all_eq_true,List.mem_range] at ok
  exact ⟨_,ok b hb⟩

/- The low nine bits of each nonzero entry give the destination. -/
set_option maxHeartbeats 1200000 in
private lemma door0 : Door 0 := door _ 0x54c3b2a190854c3b2a19081eaa61d950c842a61d950c840f5530eca86421530eca864207aa9876543210a98765432103d54c3b2a190854c3b2a19081eaa61d950c842a61d950c840f5530eca86421530eca864207aa9876543210a98765432103d54c3b2a190854c3b2a19081eaa61d950c842a61d950c840f5530eca86421530eca864207aa9876543210a98765432103d54c3b2a190854c3b2a19081eaa61d950c842a61d950c840f5530eca86421530eca864207aa9876543210a98765432103d54c3b2a190854c3b2a19081eaa61d950c842a61d950c840f5530eca86421530eca864207aa9876543210a98765432103d5219084c3b2d219084c3b2a352615da8c84126195e8c840fb48642130ecb48642130eca8d4a687593210947685a32104325343ac99084a3b42d190821a90c84261d9690c84261d951a94f0cb2642128f0cb464207d4a786593210947865a32103ea53c32c99084a3c32d19081f690c84261d9690c84261d951b28642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951b48642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door1 : Door 1 := door _ 0x54990843b2a54a190843b2a369215da4c84292195e4c840fb5264210eca952864210eca8da9876543210a987654321040d4b43aa190854bb42a190821a9219d64c8429219d64c840fb52d0ea8642152ed0a8642086a9321087654a943210876546d4c3b2a190854c3b2a1908206a61d950c842a61d950c840f752f0ca8642152f0ca864207da4876593210a48765932104354bc32a190854bc32a19081f6921d964c842921d964c840fb52f0ca8642152f0ca8642086a9786543210a97865432103ed4990843b2a54a190843b2a36a61d950c842a61d950c84103530eca86421530eca864207ba9876543210a98765432103a5219084c3b2d219084c3b2a36921d964c842921d964c8410348642130ecb48642130eca8da4876593210a48765932103dd243ab499085243ab4990820690c84261d9690c84261d951b490ecb26421490ecb2642074a4857693210a48657932103dd2432bc99085242bb4990820690c84261d9690c84261d951b50eca9264214930eca64208da4587693210a4765893210485232c3c99085232c3c9908245e6a1950c84225e9950c8412348642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door2 : Door 2 := door _ 0x43b2a1d490821d4c3b29082350d61da68840d1d962a4840e90eca875242087530eca4208d435876a9210437658a92104521b2c3cd1081a32c3d49081ed0da1d668840d1da16a4840e886cb0f3442068cb0f524207b876543a921043a9876521046a1ac3b5490821bb2c5490822aa61d950c842a61d950c8411286ecb13442068b0ed52420814376859a210346875a92103da1bb2c4d1081a2c3b549082050de19668840d1e196a4840e886eb0d3442068d0af524207b4376589a210345876a92104080000000000000000000000010d61daa48410dd962a484115530eca86421530eca8642089a9876543210a9876543210455219084c3b2d219084c3b2a34a615da90c4126195cca840ff48642130ecb48642130eca8d298657a431049857632a102694c33ad218824c33a995081fe90c84261d9690c84261d951a52ed0b4862092d0ea6542037298765a431049876532a102694c3b2d218824c3b2995081fe90c84261d9690c84261d951a0000000000000000000000004392105a876382104a97653a21c90832d43940821d4bb2a29e6a1950c84225e9950c8411f48642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door3 : Door 3 := door _ 0x2a61d590c842a61d590c8406e00000000000000000000000085a1094327685a1094327626d4b43aa190854bb42a1908136a61d950c842a61d950c8406f52d0ea8642152ed0a864204d00000000000000000000000000000000000000000000000021ea594410ca1ea5948410d1352f0ca8642152f0ca864207fa9785643210a978564321026d4bc32a190854bc32a19081fc00000000000000000000000152f0ca8642152f0ca864204da9786543210a97865432103f80000000000000000000000000000000000000000000000010f52ca208650f52ca420868978a96510432879a652104347d219084c3b2d219084c3b2a34421da5690c8d61d90842a50348642130ecb48642130eca8d196857a4320497586321a0180843acb52191ac3a310854a0690c84261d9690c84261d951a000000000000000000000000197865a4320497865321a01808432cbd2191ac23b10854a0690c84261d9690c84261d951a00000000000000000000000000000000000000000000000034d43aa190844bb52a19081a6a25d94410caa25d948410d1548642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door4 : Door 4 := door _ 0x54c33aa190854c33aa19080c0000000000000000000000001530cea86421530cea864203000000000000000000000000000000000000000000000000021ea59410c861ea594c8410f740ecb3086434a90ec6421281a9875643210a987564321018503b2cc2190d2a43b19084a04000000000000000000000001530eca86421530eca8642030a0765984321a548763210940800000000000000000000000000000000000000000000000000000000000000000000000078a96504321879a653210448d219084c3b2d219084c3b2a369625d810c869e1964c8410fb48642130ecb48642130eca8d096875a43214976853210a195344ba82190d3c34a990821f690c84261d9690c84261d951a000000000000000000000000097856a43214978563210a1953c4b282190d3c4b2990821f690c84261d9690c84261d951a0000000000000000000000000000000000000000000000000000000000000000000000002a25d9410c86a25d94c8410e948642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door5 : Door 5 := door _ 0x54c32ba190854c2bb219080c8000000000000000000000001530eca86421530eca864202e000000000000000000000000000000000000000000000000000000000000000000000000090f2cb464208f30cb464207da9876543210a987654321019254bb2c19084c23b2d19082180000000000000000000000000000000000000000000000004a976583210984765a32103e8000000000000000000000000000000000000000000000000000000000000000000000000843210a976543a2109876546d219084c3b2d219084c3b2a369661d90c842a1d9650c840f548642130ecb48642130eca8d98a654321078a90765432116534c3aa1908543b4aa19081ea90c84261d9690c84261d951a00000000000000000000000000000000000000000000000053cc32a1908543cb2a19081ea90c84261d9690c84261d951a0000000000000000000000000000000000000000000000000000000000000000000000002a25d950c842a25d950c840f548642130ecb48642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door6 : Door 6 := door _ 0x54990843b2a54a190843b2a36a4c8421d952a50c8421d951b290aed46420950caf264207da9876543210a987654321040d4990843b2a54a190843b2a365215da8c8412a195e4c840fb530eca86421530eca86420819a6875432109a768543210434d343aa19084d3b42a190821aa61d950c842a61d950c840f75264210eca952864210eca8d948576a32104a8657932103ed4c3b2a190854c3b2a190820669a1d50c84269da150c8410d34d0ea8642134ed0a8642086a9876543210a98765432103dcd3c32a19084d3c32a19081f669e1950c84269e1950c840fb34f0ca8642134f0ca864207da9876543210a98765432103a4c3b2a51908254c3b299082365161da8c84129d9624c840e928b0ed4642094ecb12642090946587a32104a6587932103dca32c3d19082532c3c99081ee51961e8c84129961e4c8412328ecb14642094b0ed2642081947658a32104a58769321040ca3b2c51908252c3b49908205ea61950c84261e9950c8412328642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951b152eca86421314eca8642090 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door7 : Door 7 := door _ 0x43b2a1d490821d4c3b29082360d51da68840d29961e48412308a6ed52420874cb12e42091435876a9210437658a92104534c3aa1d1081cc3d32a1082450d5a1ea48410d95e2a48410686ad0f5242086caf1524207c6a8753492109387a645210489a2b43cd1081a32bc4d1081f2a61d950c842a61d950c84112f30ca8744207314eca842090495876a3210497658a32103e24ac3b5190824bb2c5190820ce9e1965084251e194e8840f9530eca86421530eca86420679a8765342109a8765342103e3d4329a490849c53b22908240e961da5084251d960e884107530eca86421530eca864207ca9876543210a9876543210454c3b2a51908254c3b299082365161da8c84129d9624c8411528b0ed4642094ecb12642090a3876594210a487653921044ca32c39d1081d32c3ca1081f251961e8c84129961e4c84123470ecb28421490eca724208aa3857649210a38657492103e54c3b2a190854c3b2a190820dea61950c84261e9950c8412350eca7284214930ec6a4208da3587694210a47658392104851b2c3ca1085232c39c908245e6a194d084225e994d084123152eca86421314eca8642090 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door8 : Door 8 := door _ 0xca6841521d9e08410ea5951400000000000000000000000085a1094327685a1094327626b4c3aa1950814c3d32a18823d2561da8c84125d9628c840dc92b0ed4642092ecb1464206b00000000000000000000000022d084b1943c28824d193b1ae1ea594410ca1ea5948410d135264210eca952864210eca91495876a3210497658a321042a4ac3b5190824bb2c5190820a9d04260c9969524420c9d8d7530eca86421530eca8642036a8796541032a7986541032410000000000000000000000002a61d950c842a61d950c840dd530eca86421530eca864208578a96510432879a652104347cc3b2a51908254c3b299082361651d8428c8a29965c410d1f28b0ed4642094ecb1264209010879465a32268743510a944a32cc3d081923b2cc5081920a51961e8c84129961e4c84122f12209464ca913420a64ec4da9876543210a987654321035d4c3b2a190854c3b2a1908209ea61950c84261e9950c84123512820eca65512864e20ca7a3294105a8763821047a9653a194a0832d43940821bd4b2a29e6a194c904225e99490c411f152eca86421314eca8642090 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door9 : Door 9 := door _ 0x43cb2a50190a454bb29081a2800000000000000000000000092b0ed4642092ecb1464203500000000000000000000000000000000000000000000000021ea59410c861ea594c8410f67140432eca909264214cae91859476a032148a659721033e424abb051909c532bc90821f0000000000000000000000001530eca86421530eca8642041a8796540321a7986542103418000000000000000000000000000000000000000000000000f134ca80642f134ca842067c78a96504321879a653210448cc3b2a51908254c3b299082361651d828c84e29965c84112328b0ed4642094ecb126420906594870a3213865a9721043da32cc3d0190a3b2cc51081a0e51961e8c84129961e4c84122000000000000000000000000a9876543210a98765432101abd4c3282190cc3d32990821f1ea61950c84261e9950c8412200000000000000000000000000000000000000000000000034d43a990a044bb528a1901a6a25d9500c86a25d950840d15152eca86421314eca8642090 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door10 : Door 10 := door _ 0xf12ca9464209134eca642090000000000000000000000000424abb5190824532bc99081ec000000000000000000000000000000000000000000000000849657a321048a57693210408000000000000000000000000000000000000000000000000000000000000000000000000843210a976543a2109876546cc3b2a51908254c3b2990823694c84261d9290c86421d951b28b0ed4642094ecb12642090a6987453210a87694532103d534c3aa1908543b4aa190820651961e8c84129961e4c8412200000000000000000000000098a765321048a97650432117d3cc32a1908543cb2a19081edea61950c84261e9950c8412200000000000000000000000000000000000000000000000024d432b990844ba32d19080f2a25d950c842a25d950c840e9152eca86421314eca8642090 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door11 : Door 11 := door _ 0x43b2a1d490821d4c3b29082361d950ea48410ea61d948411a86b0ed5242086ecb15242074435876a9210437658a92104543b2a1d490821d4c3b29082350d61daa48410dd962a4840e886b0ed5242086ecb1524208a436587a9210436587a92103da1b2c3d490821b2c3d49081eea61d950c842a61d950c84112000000000000000000000000435876a9210437658a92103a21ac3b5490821bb2c549082290d961ea48410d961ea4840f686cb0f5242086cb0f524207ba9876543210a987654321044a1bb2c5490821ac3b549082050dd962a48410d61daa48410286ecb15242086b0ed5242081a9876543210a9876543210450000000000000000000000000aa1d5a50c42521d58ca8406e874420b30ed06420952eca742a68759431094768532a102695343aca1884a3b42995081350e88419661e08410ea5d951454f0cb2862128f0ca654207f2a78659431094786532a103f953c32ca1884a3c32995081fdea61950c84261e9950c8411f28642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951a54862130ecb2864210f4ca91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door12 : Door 12 := door _ 0x875220a50ed0e4209526ca8a85a1094327685a10943276268000000000000000000000000a9a1d650c4251da14ca840dc4b2214c870eb02092654ec6b6a8752439109287a64351047952c3b4a1884a3b2c195081ae1ea594410ca1ea5948410d1200000000000000000000000095210a843765a41093287635cd43b2921884d43b2992081b8a9e19650c4251e194ca8410b350cea48621350cea64820369a8765243109a87653241042cd218843b294d2190c3832a44a961da50c4251d960ca8410530f4ca42086f530ca208648278a96510432879a652104347cc51083b2a1c54a19083b29ea16840a50dda128424c95d89a874420b30ed06420952eca741065a287943624387105a944cd343a921884d3b42992081ad0e88419661e08410ea5d9514f144ca212870534ca20e868f285a769104374965810a32414d3c32921884d3c3299208209ea61950c84261e9950c8411f50eca5286214930ec64a208da2587694310a4765832910485132c3ca1885232c399488245e6a19490c4225e994c90412254862130ecb2864210f4ca91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door13 : Door 13 := door _ 0x21ea59410c861ea594c8410f6000000000000000000000000000000000000000000000000454bb282190cc53b2990821ac000000000000000000000001530eca86421530eca86420408a97650432198a76532104410000000000000000000000002269d940850e269d9440c90d7134eca04287134eca206488278a96504321879a653210448cc51083b2a1c54a19083b29ea4294861d90e290c9c41964fe874420b30ed06420952eca7490874365a212a87436510947b54c3a82190cc3b52990821b90e88419661e08410ea5d9515413086eca4350e864ca2127f89a7650214389a76510324373d4c3282190cc3d3299082215ea61950c84261e9950c8411f512860eca43512864ec20a7a2194305a87638210476a953a10ca1832d43940821bb54aa29e6a194850c225e994850c11e54862130ecb2864210f4ca91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door14 : Door 14 := door _ 0x154bb2c21884c23b2995081340000000000000000000000000000000000000000000000002a97658431098476532a103f8000000000000000000000000000000000000000000000000874cb2f04210a68ed5242081843210a976543a2109876546cc51083b2a1c54a19083b29ea61d90e948412a61cd948411a874420b30ed06420952eca74a6521098743a432981076546a1acc3d310823b29c549082290e88419661e08410ea5d9514000000000000000000000000a5943821076a851097643226d3cc32a1908543cb2a1908225ea61950c84261e9950c8411e0000000000000000000000005921430a87639210a658741e34d43a90821c4bb52882191a6a25d950c842a25d950c8411454862130ecb2864210f4ca91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door15 : Door 15 := door _ 0x1350eac86421350eac864203785a1094327685a109432762680000000000000000000000026a1d590c8426a1d590c8406e0000000000000000000000009a6875432109a76854321026cd343aa19084d3b42a19081361ea594410ca1ea5948410d12000000000000000000000000000000000000000000000000000000000000000000000000269a1d50c84269da150c8409b34d0ea8642134ed0a864204d87a9651043287a9652104344cd3c32a19084d3c32a19081fe69e1950c84269e1950c840ff34f0ca8642134f0ca864207f78a96510432879a65210434780000000000000000000000000000000000000000000000000000000000000000000000001a867594320948675321a0180d433aca1904a433a990d00c1aa61d50c84261da950c840d220ecb512864a690ec421528110765a89432534876210a940883b2d44a1929a43b10854a06629d94410ca2a5d948410d1528642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951a92206550eca9264214cb0e91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door16 : Door 16 := door _ 0x87a6519043284a97621053450d2c3b4a1904a3b2c190d00d61ea59410c861ea594c8410f600000000000000000000000000000000000000000000000000000000000000000000000021e8596410ca12a594841ccf9350cea28641350cea642804178a96510432879a65210433e24481953b28a44990d3283a460695d8250ca0e995c84250f930f4ca20864f530ca420868378a96504321879a653210448800000000000000000000000000000000000000000000000000000000000000000000000087a1650943283a965210743dcd343a8a1904d3b42990a00d5aa61d50c84261da950c840d2f142ca128650734ca420e891185a7690432749658210a341c4d3b280a1944d3b29081a1f2629d94410ca2a5d948410d1550eca3286414930ec642a08da1587694320a47658321904850b2c3ca1905232c3990c8245e6a19450c8225e994c85012292206550eca9264214cb0e91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door17 : Door 17 := door _ 0x10965a78432583476210a9408000000000000000000000001269d96040ca251d96840c89b0f52ca864210f52ca864207f843210a976543a21098765468000000000000000000000000000000000000000000000000b48620530ed2642150e8ca3c987432a65104a98327651046cad08321943c5082ca193b135aa61d50c84261da950c840d34eca213086548730e420ca8d105a7698432743658210a9454c53b288219454bb290821a26629d94410ca2a5d948410d15512864eca21512864eca207a1094325a876382104765a93a084a1932d43940821bb2d4a29e6a194410ca25e9948410d1e92206550eca9264214cb0e91 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door18 : Door 18 := door _ 0x9a8675432109a867543210184d433aa19084d433aa19080c21ea59410c861ea594c8410f600000000000000000000000000000000000000000000000000000000000000000000000026a19d50c8426a19d50c84061350cea86421350cea8642030000000000000000000000000483b2d42190ad243b19084a0641d96a10c856921d8c84250320ecb508642b490ec642128178a96504321879a65321044880000000000000000000000000000000000000000000000000000000000000000000000000a8657943219485763210a1905432bca190ca42bb190850c800000000000000000000000130f4ca08642f530ca642087d987a65043217a9865321043ecc3d3282190bd4c32990821f6629d9410c862a5d94c8410e928642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951b134eca08643134eca6420890 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door19 : Door 19 := door _ 0x244990d3b28244990d3b282420295da50c8612995cc8424f7014caf28643094aec6421281843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000098a650743218a9476321053d534c3aa1908543b4aa19080bc2a6195d0c8661d194c8428793086434eca09526430eca08d98a765043218a97653210440cc53b282190c54bb2990821ee629d9410c862a5d94c8410e950eca1286434930ec6420a8da0587694321a4765832109485032c3ca190d232c399084a45e6a19410c8625e994c841123134eca08643134eca6420890 (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door20 : Door 20 := door _ 0x9a8657432109a857643210194d43b2a19084d43b2a19080b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000299d214c842681a255d0c845a000000000000000000000000000000000000000000000000243d32c99083a4c32d19081f5269d960c842251d968c8410c934ecb06421128ecb464207d843210a976543a21098765468000000000000000000000000000000000000000000000000000000000000000000000000a6987432105a8769054321160000000000000000000000000000000000000000000000001314eca86421152eca864207a98a765432108a9765432103d4c53b2a1908454bb2a19081ea629d950c8422a5d950c840f528642150eca94642130eca8d943210a87654a32109876546ca1908543b2a519084c3b2a3650c842a1d9528c84261d951b28642150eca94642130eca8d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door21 : Door 21 := door _ 0x54990843b2a54a190843b2a36a4c8421d952a50c8421d951b5264210eca952864210eca8da9876543210a987654321040d4990843b2a54a190843b2a36a4c8421d952a50c8421d951b530eca86421530eca8642081a9321087654a943210876546d4c3b2a190854c3b2a1908206a61d950c842a61d950c840f75264210eca952864210eca8da9321087654a943210876546d4c3b2a190854c3b2a1908206a4c8421d952a50c8421d951b530eca86421530eca8642081a9876543210a98765432103dd4990843b2a54a190843b2a36a61d950c842a61d950c84103530eca86421530eca864207ba9876543210a98765432103a549908243b2d49908243b2a46a4c8421d952a50c8421d951b092aed46420914caf2642091a9321087654a943210876546d4c3b2a190854c3b2a19082066a1d950c8426a1d950c841235264210eca952864210eca8da9876543210a987654321040d4c3b2a190854c3b2a19081ee6a1d950c8426a1d950c8412134642090ecb34642090eca9184a5769321084a6579321048d4c3b2a190854c3b2a1908246a61d950c842a61d950c84121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door22 : Door 22 := door _ 0x43b2a1d490821d4c3b29082360d5d9268840d29da164841210eca875242087530eca4208d435876a9210437658a92104541b2ba4d1081a5343ac9082460d9d5268840d29e19648412086ad0f5242086caf1524207c876543a921043a9876521046a1ac3b5490821bb2c5490822aa61d950c842a61d950c84112f308ca744207314cae8420918376549a21034a8765921048a4ac3b5190824bb2c5190820e0dd95268840d2a1d9648412086af0d5242086ceb1524207c9a8765342109a8765342103e43b2a1d490821d4c3b29082350d61daa48410dd962a484115530eca86421530eca8642089a9876543210a987654321045549908243b2d49908243b2a462551d8e8840e69961d084123092aed46420914caf26420916387549a2103487a65921048a4ab43d190824b2bc5190820e6a1d950c8426a1d950c84122e70ca9344206914ecb242090435876a9210437658a92103e4d3c329a1084d3c329a1081f26a1d950c8426a1d950c84120000000000000000000000000439210a5876482103a97654554c3b2a190854c3b2a190823ca50c4229d94e508421e99523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door23 : Door 23 := door _ 0x43d48832a1943d4a1908329e8ca684161d91e0c8502a594e800000000000000000000000085a1094327685a1094327626994d0832c3a3c10a1854b2a28ca6841a1d51e0c9042a594e892b0ed4642092ecb1464206b00000000000000000000000042d084a193b42d084a193b1361ea594410ca1ea5948410d12f308ca654205314cae86208f329a10768547824310a9654524ac3b5190824bb2c5190820800000000000000000000000092b0cf4642092ead1464206ba8796541032a79865410324100000000000000000000000000000000000000000000000010f52ca208650f52ca420868978a96510432879a652104347d49908243b2d49908243b2a462551d8ca840a69961d0c411f092aed46420914caf2642091329a10876547843210a9654524ab43d190824b2bc5190820a6a1d950c8426a1d950c84122000000000000000000000000495768a3210495768a321035d3c4b2a081953c4b2a081920a6a1d950c8426a1d950c8412000000000000000000000000000000000000000000000000043cd32882193c54b290821a292040ca69d94d248429961d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door24 : Door 24 := door _ 0x34c3a2990d00cc3d2b21901a400000000000000000000000092b0ed4642092ecb1464203500000000000000000000000000000000000000000000000021ea59410c861ea594c8410f7092ecb40642914ecb242068a798546321a0198a576432034c24abb051909c532bc90821f000000000000000000000000092b0cf4642092ead14642035a8796540321a79865421034180000000000000000000000000000000000000000000000010f52ca086430f52ca642087b78a96504321879a6532104489a5010cc3b2c219084d32ba455261da80c8521d96a4840d15092aed46420914caf2642091000000000000000000000000324ac3851909c32d3c90821f26a1d950c8426a1d950c8412200000000000000000000000000000000000000000000000053c4b2a0190d3c4b2a1081a0e6a1d950c8426a1d950c841200000000000000000000000000000000000000000000000000000000000000000000000002a25d9410c86a25d94c841121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door25 : Door 25 := door _ 0x54c3b2a190854c3b2a19080f00000000000000000000000012b0e8c64214150eb2c86422f00000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f5092ecb46420914ecb2642074000000000000000000000000424abb5190824532bc99081ec000000000000000000000000000000000000000000000000849657a321048a57693210408000000000000000000000000000000000000000000000000000000000000000000000000843210a976543a2109876546c24bb2d19082453b2c99082415225da8c8411e196a4c840fb092aed46420914caf2642091000000000000000000000000354c3aa19084c3b52a190821a6a1d950c8426a1d950c841220000000000000000000000000000000000000000000000003d4c32a19084c3d32a19081f66a1d950c8426a1d950c84120000000000000000000000000000000000000000000000000000000000000000000000000210c842a5d950e884261d951b530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door26 : Door 26 := door _ 0x43b2a1d490821d4c3b29082361d950ea48410ea61d948411b06aec952420874ed0b242090435876a9210437658a92104543b2a1d490821d4c3b29082360d5d92a48410e9da1648412086b0ed5242086ecb1524208a836574a921043a6875921048a1ab43cd1081a32bc549081f2a61d950c842a61d950c841130eca875242087530eca4208d835764a921043a768592104821ac3b5490821bb2c5490822a0d95d2a48410e9a1d648412286ad0f3442068caf1524207ca9876543210a987654321044bd42329c90849c532ba1082452961da4c84251d9628c84107530eca68421530eca684207ca9876543210a98765432104500000000000000000000000020d5d92a48410e9da164841208744212b0ed08420752eca8a836574a921043a6875921048a1ab43cd1081a32bc549081f26a1d950c8426a1d950c8411ef508ca724212714cae8420914a587693210947658a321041d4c3b29a10854c3b29a1081f0a90c4225d964d08421e9952334642090ecb34642090eca9184a5769321084a6579321048d4c3b2a190854c3b2a1908246a61d950c842a61d950c84121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door27 : Door 27 := door _ 0x43d48832a1943d4a1908329e94e8424a1d9214c868251d902a5221470ec8b06434092ec8185a1094327685a1094327626b4d10843a29c4a1d0903b29fc8e6841961d1e0850c26995064b2214c870eb02092654ec6b6a9310874529843a1270653f9ad084b2143c288249d13b1ae1ea594410ca1ea5948410d130942052eca709464320aec8132a910576848713240a965414d43b2921884d43b2992081b88e6841d9611e050c82699505530eca86421530eca86420609a8765243109a87653241042c24881d3b29245190ca83b206a61d94d0842a61d94d0840dd530eca68421530eca684208578a96510432879a652104347c4d10823b29c4d190a03b29f64ca841161d9e8840d26194f88744212b0ed08420752eca8aa2391048765a732104896542cd343aa11884d3b42a11881126a1d950c8426a1d950c8411f44722090ecb4e6420912ca7ca9876543210a98765432102254c3b2a190854c3b2a19081bca90c4225d964d08421e995231526208eca53146428e0ca7d429310a5876482103a79654554c3b2a118854c3b2a118823ce5084229d94e5084229d9523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door28 : Door 28 := door _ 0x1530eca86421530eca864203400000000000000000000000000000000000000000000000021ea59410c861ea594c8410f70940432eca709464320cae7b000000000000000000000000454bb282190cc53b2990821ac000000000000000000000001530eca86421530eca864203e8a97650432198a76532104410000000000000000000000000000000000000000000000000f134ca60842f134ca482067c78a96504321879a653210448c4d10823b29c4d190a03b2a19502884e61d9cc842a51960f88744212b0ed08420752eca8a000000000000000000000000354c3a98210cc3b52920819126a1d950c8426a1d950c8411e000000000000000000000000a9876543210a98765432101fd3c4b29a010d3c4b29a0811bca90c4225d964d08421e9952200000000000000000000000000000000000000000000000043cd3298210bc54b292081a2920c08669d94d24842a195d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door29 : Door 29 := door _ 0x21ea5950c8421ea5950c840f50944212eca709464320eca74000000000000000000000000154bb2c21884c23b2995081340000000000000000000000000000000000000000000000002a97658431098476532a103f80000000000000000000000000000000000000000000000010f52ca684210f52ca684207d843210a976543a2109876546c215084bb29ba5190c84329f6125d8e94841229d8e54841208744212b0ed08420752eca8a0000000000000000000000001a2cc3b51081bb2a44d1081f26a1d950c8426a1d950c8411e00000000000000000000000000000000000000000000000053c4b2a190853c4b2a19081f0a90c4225d964d08421e9952200000000000000000000000000000000000000000000000043cd329a1083c54b29a1081d2a25d94d0842a25d94d084121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door30 : Door 30 := door _ 0x43d48832a1943d4a1908329e8000000000000000000000000655220b0ec90e6428152ca7485a1094327685a10943276268000000000000000000000000caa44161d921cc8502a594e90b4212864ed0b4212864ec4d32a910658748721430a96545252c3b499084a3b2c519081ae1ea594410ca1ea5948410d120000000000000000000000000000000000000000000000000000000000000000000000000caa441961d21c850c2a5951494b0ed2642128ecb1464206b87a9651043287a9652104344bd423299488494532ba18823d2961da4c84251d9628c8410530f4ca82064f530ca820648278a96510432879a652104347800000000000000000000000000000000000000000000000000000000000000000000000032a910658748721430a96545252c3b499084a3b2c519081ae1ea594410ca1ea5948410d14f508ca652212514cae86208f4a587693210947658a3210414c3d32a08193d4c32a08192092040caa5d950e48429961d2334642090ecb34642090eca9184a5769321084a6579321048d4c3b2a190854c3b2a1908246a61d950c842a61d950c84121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door31 : Door 31 := door _ 0x4d43b2a09904d43b2a10980d21ea59410c861ea594c8410f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001350cea82641350cea842603e78a96510432879a65210433e42481953b28a45190cb2839ee269d94104ca269d94c4090d7134eca08265134eca620488278a96504321879a65321044880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d343aa09904d3b42a10980fe1ea594410ca1ea5948410d1508126434eca6f44212ca907c89a7651043289a76521043224c3d328a0193d4c32988211bd2040caa5d950e48429961d231526408eca33146428ec0a86419320a5876482103a76954554c3b2a099054c3b2a109823ce5048229d94e50842299d523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door32 : Door 32 := door _ 0x21ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010965a78432583476210a9408000000000000000000000000000000000000000000000000654cb2f08210a68ec5522081843210a976543a21098765468000000000000000000000000000000000000000000000001350eca86421350eca864206900000000000000000000000022d08349943c2082cd193b1ae1ea594410ca1ea5948410d14000000000000000000000000459328a1076485109a763235d3c4b2a190853c4b2a19082152040caa5d950e48429961d22000000000000000000000000a9876541032a987654103234c3cd32992083c54b29218822920c84269d94d24842a1d9523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door33 : Door 33 := door _ 0x6a8745321909187a56432034a52c3b499084a3b2c519080d61ea59410c861ea594c8410f60000000000000000000000000000000000000000000000000000000000000000000000001aa1d14c8642461e9590c80d294b0ed2642128ecb1464203587a9650432187a965321043dc253b2c8190c253b2c9081a2a1295d824c860e995e48410f930f4ca80642f530ca842068378a96504321879a65321044880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001094ecb20643094ecb242068a84a5760932183a657921043e4c3d32a0190bd4c32a1081a0e629d9410c862a5d94c84112069204350eca90642134cae9184a5769321084a6579321048d4c3b2a190854c3b2a1908246a61d950c842a61d950c84121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door34 : Door 34 := door _ 0x21ea5950c8421ea5950c840f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000879a650432178a965321043ec24990d3b28245190cbb281d0e69d9610086251d94e84089b0f52ca642810f52ca286407f843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e90926434eca09146432eca090045a76893217346589210a3e4c3d32a0190bd4c32a10819f2629d9410c862a5d94c8411210872434eca08f464330ca07d409321a5876482103a76594554c3b2a0190d4c3b2a1081a3ce5008629d94e508422995d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door35 : Door 35 := door _ 0x9a8765432109a8765432101e52c3a319084d043acb21908be1ea5950c8421ea5950c840f400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004253b2c99084253b2c99081d21295da4c84212995e4c840f7094caf26421094aed2642081843210a976543a21098765468000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108f4cb26420e950cb264207d89a7654321089a765432104344d3b2a190844d3b2a19081f610c842a5d950e884261d951b094ecb26421094ecb264209084a5769321084a6579321048d4c3b2a190854c3b2a1908246a61d950c842a61d950c84121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door36 : Door 36 := door _ 0x43b2a1d490821d4c3b29082361d950ea48410ea61d948411b0eca875242087530eca4208d435876a9210437658a92104543b2a1d490821d4c3b29082361d950ea48410ea61d948411a86b0ed5242086ecb1524208a876543a921043a9876521046a1ac3b5490821bb2c5490822aa61d950c842a61d950c841130eca875242087530eca4208d876543a921043a9876521046a1ac3b5490821bb2c5490822a1d950ea48410ea61d948411a86b0ed5242086ecb1524208aa9876543210a987654321044c3b2a1d490821d4c3b29082350d61daa48410dd962a484115530eca86421530eca8642089a9876543210a98765432104521d0814c3b2c2190854abb2061d950ea48410ea61d948411a8744212b0ed08420752eca8a876543a921043a9876521046a1ac3b5490821bb2c5490822a6a1d950c8426a1d950c8411f0eca875242087530eca4208d435876a9210437658a92104554c3b2a190854c3b2a1908224a90c4225d964d08421e9952287220550eca90642152aec81439210a5876482103a97654554c3b2a190854c3b2a190823ca50c4229d94e508421e99523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door37 : Door 37 := door _ 0x43d48832a1943d4a1908329ea0aa4415d90e1e8c9042594fb0f5220ca8650f5286420ca7a85a1094327685a1094327626b2d084943a1c299548823b2060aa4419d50e1e8d0842594fa4b2214c870eb02092654ec6b00000000000000000000000042d084a193b42d084a193b1361ea594410ca1ea5948410d13055220eca870f4864212ca7f76a10928543853a921047640cd43b2921884d43b2992081b80000000000000000000000004b2214e870cb02812654ec6b9a8765243109a8765324104280000000000000000000000021684250c9da1684250c9d89b0f52ca208650f52ca420868978a96510432879a652104347a1d0814c3b2c2190854abb2054aa4421d90e1d0ca842594fe8744212b0ed08420752eca8a0000000000000000000000004d343a921884d3b42992081ba6a1d950c8426a1d950c8411e00000000000000000000000025910a8437658410932a7635cd3c32921884d3c3299208214a90c4225d964d08421e9952200000000000000000000000000000000000000000000000043cd32882193c54b290821a292040ca69d94d248429961d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door38 : Door 38 := door _ 0xa9876543210a987654321017b4950843a1abca1d010c328c0000000000000000000000001530eca86421530eca864203400000000000000000000000000000000000000000000000021ea59410c861ea594c8410f6f34421086cb12942064eca4d000000000000000000000000454bb282190cc53b2990821ac000000000000000000000001530cea86421530cea86420348a97650432198a765321044100000000000000000000000000000000000000000000000010f52ca086430f52ca642087b78a96504321879a653210448a1d010cc3b2c2190854b2b9ee26884150dda268410c9d949a8744212b0ed08420752eca8a000000000000000000000000354c3a82190cc3b52990821ae6a1d950c8426a1d950c8411e0000000000000000000000000000000000000000000000003d4c3282190cc3d3299082208a90c4225d964d08421e9952200000000000000000000000000000000000000000000000043cd3282190bc54b2990821d2a25d9410c86a25d94c841121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door39 : Door 39 := door _ 0x12a42150e86cb48612430ec2f00000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f454ed2b086212c90ea6542037000000000000000000000000154bb2c21884c23b2995081340000000000000000000000000000000000000000000000002a97658431098476532a103f80000000000000000000000000000000000000000000000010f52ca864210f52ca864207a843210a976543a2109876546a1d1084c3b2c2190854bb29d10e61da9484121d94ea4840e88744212b0ed08420752eca8a00000000000000000000000021cac3d310824329bd49081ee6a1d950c8426a1d950c8411e00000000000000000000000000000000000000000000000021cb2c539082429bb54908204a90c4225d964d08421e99522000000000000000000000000000000000000000000000000000000000000000000000000210c842a5d950e884261d951b530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door40 : Door 40 := door _ 0x43d48832a1943d4a1908329ea1ea441950ca1ea50c84194f5053420aec86f14648212ca7d85a1094327685a109432762680000000000000000000000020a68415d90de28c9042594fb0b4212864ed0b4212864ec4d65910a287435832a9104764092d084b21c3c288249953b1ae1ea594410ca1ea5948410d1200000000000000000000000000000000000000000000000042d084a193b42d084a193b135964428a1d0d60caa4411d9024b4212c870f0a2092654ec6b87a9651043287a9652104344c14d083b2a1bc5219084b29fea61d9490c42a61d94c9040dd530eca48621530eca648208578a96510432879a652104347800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012d084b21c3c288249953b1ae1ea594410ca1ea5948410d15053420eca86f14864212ca7fa9876524310a98765324103754c3b29218854c3b2992082152040caa5d950e48429961d2287220550eca90642152aec81439210a5876482103a97654554c3b2a190854c3b2a190823ca50c4229d94e508421e99523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door41 : Door 41 := door _ 0xa9876543210a9876543210178000000000000000000000000000000000000000000000001350eca86241350eca862403300000000000000000000000054c3b2a190854c3b2a19080ce1ea59410c861ea594c8410f6000000000000000000000000000000000000000000000000454bb282190cc53b2990820d4000000000000000000000001530eca86421530eca864203d78a96510432879a65210433e0000000000000000000000002269d9410c4a269d94c80506af134ca40862f134ca428067c78a96504321879a6532104488000000000000000000000000000000000000000000000001350eca86421350eca8642069000000000000000000000000354c3a90218cc3b5290a018fe1ea594410ca1ea5948410d1400000000000000000000000089a7651043289a765210431fbc4d32810a1bc4d32881921bd2040caa5d950e48429961d22000000000000000000000000a9876543120a987654312034c3cd3290218bc54b290a01a292080c669d94d248429a15d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door42 : Door 42 := door _ 0x21ea5950c8421ea5950c840f40000000000000000000000000000000000000000000000000d3cb2c21904ba432990d00c000000000000000000000000000000000000000000000000010965a78432583476210a94080000000000000000000000000000000000000000000000010f52ca486210f52ca648207d843210a976543a21098765468000000000000000000000000000000000000000000000001350eca86421350eca8642069000000000000000000000000152c3cb21884abb24195081ae1ea594410ca1ea5948410d140000000000000000000000000000000000000000000000003c4d3290821bc4d32882192092040caa5d950e48429961d2200000000000000000000000000000000000000000000000043cd32921883c54b2992081d2a25d9490c42a25d94c904121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door43 : Door 43 := door _ 0xa9876543210a98765432101780000000000000000000000000000000000000000000000000000000000000000000000006a2910874359743a021865184d43b2a19084d43b2a19080d21ea59410c861ea594c8410f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001350eca86421350eca864203487a9650432187a965321043dbd4908421b2cc2508193b2936269d9410c86269d94c8410d7134eca08643134eca642088278a96504321879a653210448800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e8f52421086cb30942064eca4d89a7650432189a7653210435c4d3b282190c4d3b29908220a629d9410c862a5d94c84112087204350eca90642152cae7b439210a5876482103a97654554c3b2a190854c3b2a190823ca50c4229d94e508421e99523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door44 : Door 44 := door _ 0x21ea5950c8421ea5950c840f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000879a650432178a965321043e8000000000000000000000000a5e99610c05e52194ca80460434cb2f08610a68ec4352081843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e800000000000000000000000009576a843215947683210a35c3d4b2810a1c3d4b28819220a629d9410c862a5d94c841120000000000000000000000000a9876543021a987654310234c3cd3290a183c54b290a182292084c269d94d248429a1d523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door45 : Door 45 := door _ 0x529084c3a1b52a18490c3b0be1ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087a9654321087a965432103d14bb52c218834a43a995080dca69d9610c42251d94ca8409a534ecb08621128eca654207f843210a976543a210987654680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000874ecb30421086ecb524207443a57698210843657a92103da1d32bcc108421abb5490820610c842a5d950e884261d951a87242150eca90642152eca74439210a5876482103a97654554c3b2a190854c3b2a190823ca50c4229d94e508421e99523530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door46 : Door 46 := door _ 0x43d48832a1943d4a1908329ea1ea441950ca1ea50c84194f50f5220ca8650f5286420ca7a85a1094327685a1094327626c3d48832a1943d4a1908329ea1ea441950ca1ea50c84194f50b4212864ed0b4212864ec4d87a9106543287a943210653d42d084a193b42d084a193b1361ea594410ca1ea5948410d1200000000000000000000000000000000000000000000000042d084a193b42d084a193b1340000000000000000000000010b4212864ed0b4212864ec4d87a9651043287a965210434480000000000000000000000021684250c9da1684250c9d89b0f52ca208650f52ca420868978a96510432879a6521043478000000000000000000000000000000000000000000000001350eca86421350eca864206900000000000000000000000042d084a193b42d084a193b1361ea594410ca1ea5948410d1400000000000000000000000085a1094327685a1094327626c3d4b28821943d4b290821a252040caa5d950e48429961d22000000000000000000000000a9876543210a987654321034c3cd32882193c54b290821a292040ca69d94d248429961d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door47 : Door 47 := door _ 0xa9876543210a9876543210178000000000000000000000000000000000000000000000001350eca86241350eca862403300000000000000000000000054c3b2a190854c3b2a19080be1ea59410c861ea594c8410f6000000000000000000000000000000000000000000000000454bb282190cc53b2990820d4000000000000000000000001350cea86241350cea862403378a96510432879a65210433e00000000000000000000000000000000000000000000000010f52ca086430f52ca642087b78a96504321879a6532104488000000000000000000000000000000000000000000000001350eca86421350eca8642069000000000000000000000000354c3a82190cc3b52990820d61ea594410ca1ea5948410d1400000000000000000000000000000000000000000000000043d4b28821943d4b2908219f12040caa5d950e48429961d2200000000000000000000000000000000000000000000000043cd3282190bc54b2990821d2a25d9410c86a25d94c841121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door48 : Door 48 := door _ 0xd2214b0e864d2874a4210e2e00000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f40000000000000000000000000000000000000000000000000d3cb2c21904ba432990d00c000000000000000000000000000000000000000000000000010965a78432583476210a94080000000000000000000000000000000000000000000000010f52ca864210f52ca864207a843210a976543a2109876546cd2188143b2cd190843a328f0000000000000000000000001350eca86421350eca8642069000000000000000000000000354c3aa19084c3b52a19081361ea594410ca1ea5948410d140000000000000000000000000000000000000000000000003d4c32a19084c3d32a19081fd2040caa5d950e48429961d2200000000000000000000000000000000000000000000000043d4b2a190843d4b2a19081ea10c842a5d950e884261d951b530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door49 : Door 49 := door _ 0xa9876543210a9876543210178000000000000000000000000000000000000000000000001530eca86421530eca864202f00000000000000000000000054c3b2a189054c3b2a18900ce1ea59410c861ea594c8410f60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001530eca86241530eca862403387a9650432187a965321043d8000000000000000000000002269d9410c86269d94c84106af134ca20864f134ca420867c78a96504321879a653210448800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e800000000000000000000000089a7650432189a765321041abc4d32882193c4d32908219f2629d9410c862a5d94c841120000000000000000000000000a9876543210a987654321034c3cd32882193c54b290821a292040ca69d94d248429961d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door50 : Door 50 := door _ 0x21ea5950c8421ea5950c840f40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000879a650432178a965321043e80000000000000000000000000000000000000000000000010f52ca286410f52ca642807d843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e80000000000000000000000000000000000000000000000003c4d32882193c4d3290821a0e629d9410c862a5d94c84112000000000000000000000000000000000000000000000000043cd328a1903c54b2990a01d2a25d9450c82a25d94c850121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door51 : Door 51 := door _ 0x35084ac3a194b21d2908438ba1ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087a9654321087a965432103d000000000000000000000000065e99610c81e52194c868060214cb2f08650a68ec4215281843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f400000000000000000000000089a7654321089a7654321026c4d3b2a190844d3b2a19081fe10c842a5d950e884261d951b52862050ecb5264210e8ca3ca9876543210a987654321034c3cd32882193c54b290821a292040ca69d94d248429961d23530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door52 : Door 52 := door _ 0x54c3b2a190854c3b2a19080b0000000000000000000000000000000000000000000000000a9876543210a9876543210178000000000000000000000000000000000000000000000001530eca86421530eca864202f00000000000000000000000054c3b2a190854c3b2a19080be1ea59410c861ea594c8410f600000000000000000000000000000000000000000000000054c3b2a190854c3b2a19080bc000000000000000000000001530eca86421530eca864202f87a9650432187a965321043d8000000000000000000000002a61d950c842a61d950c8405f0f52ca086430f52ca642087b78a96504321879a653210448800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea59410c861ea594c8410e800000000000000000000000000000000000000000000000043d4b282190c3d4b2990821ee629d9410c862a5d94c84112000000000000000000000000000000000000000000000000043cd3282190bc54b2990821d2a25d9410c86a25d94c841121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door53 : Door 53 := door _ 0xa9876432105a9876054321160000000000000000000000000000000000000000000000001530eca86421530eca864202d00000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000053cab42190cba42b190850c8000000000000000000000000000000000000000000000000879a650432178a965321043e80000000000000000000000000000000000000000000000010f52ca864210f52ca864207a843210a976543a21098765468000000000000000000000000000000000000000000000000150f2ac86432d0e8a642143c00000000000000000000000000000000000000000000000021ea59410c861ea594c8410e8000000000000000000000000000000000000000000000000384b2d42190ac253b19084a06629d9410c862a5d94c84112000000000000000000000000000000000000000000000000043d4b2a190843d4b2a19081ea10c842a5d950e884261d951b530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door54 : Door 54 := door _ 0xa9876432105a98760543211600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d43b2a19084d43b2a19080b61ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087a9654321087a965432103d000000000000000000000000025e95a10c85e52158c8428650f52ca086430f52ca642087d843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f400000000000000000000000000000000000000000000000040532cba190c2d23b19084a0610c842a5d950e884261d951a0000000000000000000000000987a5643216987453210a1e43cd3282190bc54b2990821d2a25d9410c86a25d94c841121530eca86421530eca864208d (by decide +kernel)
set_option maxHeartbeats 1200000 in
private lemma door55 : Door 55 := door _ 0xa9876432105a9876054321160000000000000000000000000000000000000000000000001530ec86420b530ec0a86422c00000000000000000000000054c3b219082d4c3b02a1908b21ea5950c8421ea5950c840f4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000087a9654321087a965432103d00000000000000000000000000000000000000000000000010f52ca864210f52ca864207a843210a976543a2109876546800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021ea5950c8421ea5950c840f400000000000000000000000000000000000000000000000043d4b2a190843d4b2a19081ea10c842a5d950e884261d951a00000000000000000000000000000000000000000000000043d4b2a190843d4b2a19081ea10c842a5d950e884261d951b530eca86421530eca864208d (by decide +kernel)
private lemma door_all (a : ℕ) (ha : a < 56) : Door a := by
  interval_cases a
  · exact door0
  · exact door1
  · exact door2
  · exact door3
  · exact door4
  · exact door5
  · exact door6
  · exact door7
  · exact door8
  · exact door9
  · exact door10
  · exact door11
  · exact door12
  · exact door13
  · exact door14
  · exact door15
  · exact door16
  · exact door17
  · exact door18
  · exact door19
  · exact door20
  · exact door21
  · exact door22
  · exact door23
  · exact door24
  · exact door25
  · exact door26
  · exact door27
  · exact door28
  · exact door29
  · exact door30
  · exact door31
  · exact door32
  · exact door33
  · exact door34
  · exact door35
  · exact door36
  · exact door37
  · exact door38
  · exact door39
  · exact door40
  · exact door41
  · exact door42
  · exact door43
  · exact door44
  · exact door45
  · exact door46
  · exact door47
  · exact door48
  · exact door49
  · exact door50
  · exact door51
  · exact door52
  · exact door53
  · exact door54
  · exact door55

private lemma bounded_layout (allDoors : ∀ a < 56, Door a)
    (allNodes : ∀ i < 146, Works (bound i))
    {H Z : Matrix} {a : Fin 5 → Fin 4} {b : Fin 4 → Fin 4}
    (ha : Monotone a) (hb : Monotone b) (cover : Within H (layout a b))
    (sym : ∀ i j, H i j → H j i)
    (hw : ∀ i, 5 ≤ weight (Z i)) (free : ∀ i j k, H j k → Z i j → Z i k → False) :
    ∃ c, score H Z c < 40 := by
  obtain ⟨s,hs,rfl⟩ := index5 ha
  obtain ⟨t,ht,rfl⟩ := index4 hb
  obtain ⟨v,vok⟩ := allDoors s hs t ht
  simp only [entrance] at vok
  split at vok
  · refine ⟨row 0,?_⟩
    simp only [decide_eq_true_eq] at vok
    rw [zero_score]
    exact (pairMass_bound cover sym).trans_lt (by omega)
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at vok
    obtain ⟨p,hp⟩ := validPair_ok vok.2
    refine useMap (allNodes _ vok.1) hw free p ?_
    intro i j edge
    rcases pair_cover (cover i j edge) with e|e
    · exact (hp i j e (cover i j edge)).1
    · exact (hp j i e (cover j i (sym i j edge))).2

/- From a triangle-free exterior to a sorted layout. -/
private def contacts (H : Matrix) (i j : V) (x : V) : Fin 4 :=
  ⟨bit (H x i) + 2*bit (H x j), by unfold bit; split <;> split <;> decide⟩

private lemma contact_and {a b c d : Bool} (h : ¬(a ∧ c)) (k : ¬(b ∧ d)) :
    (bit a + 2*bit b) &&& (bit c + 2*bit d) = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | simp_all

private lemma first_contact (a b : Bool) : (bit a + 2*bit b).testBit 0 = a := by
  cases a <;> cases b <;> rfl
private lemma second_contact (a b : Bool) : (bit a + 2*bit b).testBit 1 = b := by
  cases a <;> cases b <;> rfl

private lemma make_layout {H : Matrix} {a : Fin 5 → Fin 4} {b : Fin 4 → Fin 4}
    (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (tri : ∀ i j k, H i j → H i k → H j k → False)
    (left : ∀ i j : V, i.val < 5 → j.val < 5 → ¬ H i j)
    (right : ∀ i j : V, 5 ≤ i.val → i.val < 9 → 5 ≤ j.val → j.val < 9 → ¬ H i j)
    (att : ∀ i : V, i.val < 9 → code a b i = contacts H 9 10 i) :
    Within H (layout a b) := by
  have outer (i j : V) (hi : i.val < 9) (hj : ¬ j.val < 9) (edge : H i j) :
      (code a b i).val.testBit (j.val-9) = true := by
    rw [att i hi]
    have cases : j = 9 ∨ j = 10 := by simp only [Fin.ext_iff]; change j.val = 9 ∨ j.val = 10; omega
    rcases cases with rfl|rfl
    · exact (first_contact _ _).trans edge
    · exact (second_contact _ _).trans edge
  intro i j edge
  unfold layout
  split
  · rename_i hi
    split
    · rename_i hj
      rw [Bool.and_eq_true]
      refine ⟨?_,?_⟩
      · have h := left i j
        have k := right i j
        by_cases u : i.val < 5 <;> by_cases w : j.val < 5 <;> simp [u,w]
        · exact h u w edge
        · exact k (by omega) hi (by omega) hj edge
      · rw [beq_iff_eq,att i hi,att j hj]
        exact contact_and (fun h => tri i j 9 edge h.1 h.2) (fun h => tri i j 10 edge h.1 h.2)
    · exact outer i j hi (by assumption) edge
  · rename_i hi
    split
    · rename_i hj; exact outer j i hj hi (sym i j edge)
    · rename_i hj
      have ne : i ≠ j := fun h => loop i (h.symm ▸ edge)
      have e : H 9 10 := by
        have : i = 9 ∧ j = 10 ∨ i = 10 ∧ j = 9 := by
          have neVal : i.val ≠ j.val := fun h => ne (Fin.ext h)
          change i = 9 ∧ j = 10 ∨ i = 10 ∧ j = 9
          simp only [Fin.ext_iff]
          change i.val = 9 ∧ j.val = 10 ∨ i.val = 10 ∧ j.val = 9
          omega
        rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact edge
        · exact sym 10 9 edge
      simp only [Bool.and_eq_true,bne_iff_ne,all11_iff]
      refine ⟨ne,?_⟩
      intro k
      by_cases h : k.val < 9
      · rw [att k h]
        have hf := tri k 9 10
        simp only [contacts,ne_eq,Fin.ext_iff]
        change bit (H k 9) + 2*bit (H k 10) ≠ 3
        unfold bit; split <;> split <;> first | decide | exact False.elim (hf (by assumption) (by assumption) e)
      · simp [code,h,show ¬ k.val < 5 by omega]

private lemma orderGroup {S : Finset V} {n : ℕ} (h : S.card = n) (f : V → Fin 4) :
    ∃ e : Fin n ≃ ↥S, Monotone (fun i => f (e i)) := by
  let g := (equivFinOfCardEq h).symm
  let a (i) := f (g i)
  exact ⟨(Tuple.sort a).trans g,Tuple.monotone_sort a⟩

private lemma sorted {H : Matrix} {A B : Finset V} (hA : A.card = 5) (hB : B.card = 4)
    (disj : Disjoint A B) (indA : ∀ i ∈ A, ∀ j ∈ A, ¬ H i j)
    (indB : ∀ i ∈ B, ∀ j ∈ B, ¬ H i j)
    (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬H i i)
    (tri : ∀ i j k, H i j → H i k → H j k → False) :
    ∃ (e : Equiv.Perm V) (a : Fin 5 → Fin 4) (b : Fin 4 → Fin 4),
      Monotone a ∧ Monotone b ∧ Within (fun i j => H (e i) (e j)) (layout a b) := by
  let C := (A ∪ B)ᶜ
  have hC : C.card = 2 := by
    unfold C; rw [card_compl,card_union_of_disjoint disj,hA,hB]; rfl
  let r := (equivFinOfCardEq hC).symm
  let f := contacts H (r 0) (r 1)
  obtain ⟨l,hl⟩ := orderGroup hA f
  obtain ⟨m,hm⟩ := orderGroup hB f
  let t (i : V) : V := if h : i.val < 5 then l ⟨i.val,h⟩
    else if k : i.val < 9 then m ⟨i.val-5,by omega⟩ else r ⟨i.val-9,by omega⟩
  have surv : Function.Surjective t := by
    intro i
    by_cases ia : i ∈ A
    · obtain ⟨j,hj⟩ := l.surjective ⟨i,ia⟩
      refine ⟨⟨j.val,by omega⟩,?_⟩
      simpa [t,j.isLt] using congrArg Subtype.val hj
    by_cases ib : i ∈ B
    · obtain ⟨j,hj⟩ := m.surjective ⟨i,ib⟩
      refine ⟨⟨j.val+5,by omega⟩,?_⟩
      simpa [t,show j.val+5 < 9 by omega] using congrArg Subtype.val hj
    obtain ⟨j,hj⟩ := r.surjective ⟨i,by simp [C,ia,ib]⟩
    refine ⟨⟨j.val+9,by omega⟩,?_⟩
    simpa [t,show ¬ j.val+9 < 5 by omega] using congrArg Subtype.val hj
  let e := Equiv.ofBijective t (Finite.surjective_iff_bijective.mp surv)
  have left (i : V) (h : i.val < 5) : e i ∈ A := by
    change t i ∈ A; simp [t,h]
  have right (i : V) (h : 5 ≤ i.val) (k : i.val < 9) : e i ∈ B := by
    change t i ∈ B; simp [t,k,not_lt_of_ge h]
  refine ⟨e,_,_,hl,hm,make_layout (fun i j => sym (e i) (e j)) (fun i => loop (e i))
    (fun i j k => tri (e i) (e j) (e k))
    (fun i j u v => indA _ (left i u) _ (left j v))
    (fun i j u v w z => indB _ (right i u v) _ (right j w z)) ?_⟩
  intro i hi
  have h9 : e 9 = (r 0).val := rfl
  have h10 : e 10 = (r 1).val := rfl
  by_cases hi5 : i.val < 5 <;> simp [code,hi,hi5,f,contacts,h9,h10]
  · have he : e i = (l ⟨i.val,hi5⟩).val := by change t i = _;simp [t,hi5]
    rw [he]
  · have he : e i = (m ⟨i.val-5,by omega⟩).val := by change t i = _;simp [t,hi5,hi]
    rw [he]

private lemma degree4 {H Z : Matrix} (bad : ∀ c, 40 ≤ score H Z c) :
    ∃ i : V, 4 ≤ weight (H i) := by
  have h := bad (row 0)
  rw [zero_score] at h
  by_contra! low
  have s : ∑ i, weight (H i) ≤ ∑ _i : V, (3:ℕ) :=
    sum_le_sum fun i _ => Nat.le_of_lt_succ (low i)
  simp at s
  change 40 ≤ ∑ i, weight (H i) at h
  omega

private lemma weight_card (s : Row) : #{i | s i} = weight s := by
  simp [weight,total,bit,sum_boole]

private lemma exterior (doors : ∀ a < 56, Door a) (nodes : ∀ i < 146, Works (bound i))
    (H Z : Matrix) (sym : ∀ i j, H i j → H j i) (loop : ∀ i, ¬ H i i)
    (tri : ∀ i j k, H i j → H i k → H j k → False)
    (hw : ∀ i, 5 ≤ weight (Z i)) (free : ∀ i j k, H j k → Z i j → Z i k → False)
    (covered : ∀ j, ∃ i, Z i j) : ∃ c, score H Z c < 40 := by
  by_contra! bad
  obtain ⟨i,hi⟩ := degree4 bad
  obtain ⟨j,hj⟩ := covered i
  obtain ⟨A,ha,na⟩ := exists_subset_card_eq ((hw j).trans (weight_card (Z j)).ge)
  obtain ⟨B,hb,nb⟩ := exists_subset_card_eq (hi.trans (weight_card (H i)).ge)
  have a {x} (h : x ∈ A) := (mem_filter.mp (ha h)).2
  have b {x} (h : x ∈ B) := (mem_filter.mp (hb h)).2
  have disj : Disjoint A B := disjoint_left.mpr fun x ax bx => free j i x (b bx) hj (a ax)
  obtain ⟨p,l,r,hl,hr,hp⟩ := sorted na nb disj
    (fun x hx y hy e => free j x y e (a hx) (a hy))
    (fun x hx y hy e => tri i x y (b hx) (b hy) e) sym loop tri
  let H' : Matrix := fun x y => H (p x) (p y)
  let Z' : Matrix := fun i x => Z i (p x)
  have w (i) : 5 ≤ weight (Z' i) := by
    unfold weight total
    change 5 ≤ ∑ x, bit (Z i (p x))
    rw [Equiv.sum_comp p (fun x => bit (Z i x))]
    exact hw i
  obtain ⟨c,hc⟩ := bounded_layout doors nodes hl hr hp (fun i j => sym (p i) (p j)) w (fun i x y => free i (p x) (p y))
  have m : mono H (fun i => c (p.symm i)) = mono H' c := by
    unfold mono total
    conv_lhs => rw [← Equiv.sum_comp p]
    apply sum_congr rfl; intro i _
    conv_lhs => rw [← Equiv.sum_comp p]
    simp [H']
  have exp (i) : expense (fun j => c (p.symm j)) (Z i) = expense c (Z' i) := by
    unfold expense overlap total
    conv_lhs =>
      lhs; rw [← Equiv.sum_comp p]
    conv_lhs =>
      rhs; rhs; rw [← Equiv.sum_comp p]
    simp [Z']
  have h := bad (fun i => c (p.symm i))
  simp only [score,m,exp] at h
  exact h.not_gt hc

/- Return to the original graph and account for both orientations. -/
abbrev U := Fin 23

private lemma split_sum {Y : Finset U} {u : U} (hu : u ∉ Y)
    (x : V ≃ ↥((Yᶜ).erase u)) (y : V ≃ ↥Y) (f : U → ℕ) :
    ∑ z, f z = (∑ i, f (x i)) + f u + ∑ j, f (y j) := by
  have cv {S : Finset U} (p : V ≃ ↥S) : (∑ z ∈ S, f z) = ∑ i, f (p i) := by
    rw [sum_subtype S (fun z => Iff.rfl) f]
    exact (Equiv.sum_comp p (fun z => f z.val)).symm
  rw [← sum_compl_add_sum Y,← sum_erase_add (Yᶜ) f (mem_compl.mpr hu),cv x,cv y]

private lemma doubled_even (w : U → U → ℕ) (sym : ∀ i j, w i j = w j i)
    (zero : ∀ i, w i i = 0) (S : Finset U) : 2 ∣ ∑ i ∈ S, ∑ j ∈ S, w i j := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    simp only [sum_insert h,zero,zero_add,sum_add_distrib]
    have e : (∑ i ∈ S, w i a) = ∑ i ∈ S, w a i := sum_congr rfl fun i _ => sym _ _
    rw [e,← add_assoc,← two_mul]
    exact dvd_add (dvd_mul_right _ _) ih

private lemma partition_cost {Y : Finset U} {u : U} (hu : u ∉ Y)
    (x : V ≃ ↥((Yᶜ).erase u)) (y : V ≃ ↥Y) (w : U → U → ℕ)
    (sym : ∀ i j, w i j = w j i) (zero : ∀ i, w i i = 0)
    (xx : ∀ i, w u (x i) = 0) (yy : ∀ i j, w (y i) (y j) = 0) :
    ∑ i, ∑ j, w i j = (∑ i, ∑ j, w (x i) (x j)) +
      2 * ∑ i, ((∑ j, w (y i) (x j)) + w (y i) u) := by
  have x0 (i) : w (x i) u = 0 := (sym _ _).trans (xx i)
  have zy (i) : w u (y i) = w (y i) u := sym _ _
  have xy : (∑ i, ∑ j, w (x i) (y j)) = (∑ i, ∑ j, w (y i) (x j)) := by
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sym _ _
  rw [split_sum hu x y]
  simp only [split_sum hu x y (w _),x0,zy,xx,yy,zero,sum_const_zero,
    add_zero,zero_add,sum_add_distrib,xy]
  ring

private def pick (c z : Row) := decide (overlap c z ≤ 1 + overlap (fun i => !c i) z)

private lemma pick_ok (c z : Row) :
    (∑ j, if z j ∧ pick c z = c j then 1 else 0) +
      (if pick c z = false then 1 else 0) = expense c z := by
  unfold expense pick
  by_cases h : overlap c z ≤ 1 + overlap (fun i => !c i) z
  · rw [min_eq_left h]
    rw [decide_eq_true h]
    simp only [Bool.true_eq_false,ite_false,add_zero]
    unfold overlap total bit
    apply sum_congr rfl; intro i _
    simp [and_comm,Bool.true_eq]
  · rw [min_eq_right (by omega)]
    rw [decide_eq_false h]
    simp only [ite_true]
    rw [add_comm]
    congr 1
    unfold overlap total bit
    apply sum_congr rfl; intro i _
    simp [and_comm,Bool.false_eq]

private lemma to_coloring (G : SimpleGraph U) [DecidableRel G.Adj] {Y : Finset U} {u : U}
    (hu : u ∉ Y) (x : V ≃ ↥((Yᶜ).erase u)) (y : V ≃ ↥Y)
    (xx : ∀ i, ¬ G.Adj u (x i)) (yy : ∀ i j, ¬ G.Adj (y i) (y j))
    (uy : ∀ i, G.Adj u (y i)) (c : Row)
    (cut : score (fun i j => decide (G.Adj (x i) (x j)))
      (fun i j => decide (G.Adj (y i) (x j))) c < 40) :
    ∃ d : U → Bool, (∑ i, ∑ j, if G.Adj i j ∧ d i = d j then 1 else 0) ≤ (38:ℕ) := by
  let Z : Matrix := fun i j => decide (G.Adj (y i) (x j))
  let d (z : U) := if hy : z ∈ Y then pick c (Z (y.symm ⟨z,hy⟩))
    else if hx : z ∈ (Yᶜ).erase u then c (x.symm ⟨z,hx⟩) else false
  have dx (i) : d (x i) = c i := by
    have h := (x i).property
    have h' := mem_compl.mp (mem_erase.mp h).2
    simp [d,(mem_erase.mp h).1,h']
  have dy (i) : d (y i) = pick c (Z i) := by simp [d,(y i).property]
  have du : d u = false := by simp [d,hu]
  let w (i j : U) : ℕ := if G.Adj i j ∧ d i = d j then 1 else 0
  have sym (i j) : w i j = w j i := by simp only [w,show G.Adj i j ↔ G.Adj j i from G.adj_comm i j,show d i = d j ↔ d j = d i from eq_comm]
  have zero (i) : w i i = 0 := by simp [w]
  have hw (i) : (∑ j, w (y i) (x j)) + w (y i) u = expense c (Z i) := by
    rw [← pick_ok]
    simp only [w,dx,dy,du,(uy i).symm,true_and]
    simp [Z]
  have cost := partition_cost hu x y w sym zero (by intro i; simp [w,xx])
    (by intro i j; simp [w,yy])
  simp only [hw] at cost
  have hmain : ∑ i, ∑ j, w i j < 40 := by
    rw [cost]
    simpa [score,mono,total,bit,w,dx,Z] using cut
  have even := doubled_even w sym zero univ
  exact ⟨d,show ∑ i, ∑ j, w i j ≤ 38 by omega⟩

private lemma degree_eleven (doors : ∀ a < 56, Door a) (nodes : ∀ i < 146, Works (bound i))
    (G : SimpleGraph U) [DecidableRel G.Adj] (tf : G.CliqueFree 3)
    (sat : ∀ v w, v ≠ w → ¬ G.Adj v w → ∃ z, G.Adj v z ∧ G.Adj w z)
    (md : ∀ i, 6 ≤ G.degree i) (u : U) (deg : G.degree u = 11) :
    ∃ d : U → Bool, (∑ i, ∑ j, if G.Adj i j ∧ d i = d j then 1 else 0) ≤ (38:ℕ) := by
  let Y := G.neighborFinset u
  have nY : Y.card = 11 := (G.card_neighborFinset_eq_degree u).trans deg
  have hu : u ∉ Y := by simp [Y]
  have nX : ((Yᶜ).erase u).card = 11 := by
    rw [card_erase_of_mem (mem_compl.mpr hu),card_compl,nY]; rfl
  let x := (equivFinOfCardEq nX).symm
  let y := (equivFinOfCardEq nY).symm
  have xx (i) : ¬ G.Adj u (x i) := by
    have h := mem_compl.mp (mem_erase.mp (x i).property).2
    simpa [Y] using h
  have uy (i) : G.Adj u (y i) := (G.mem_neighborFinset u _).mp (y i).property
  have tri (i j k : U) (a : G.Adj i j) (b : G.Adj i k) (c : G.Adj j k) : False :=
    tf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,c⟩)
  have yy (i j) : ¬ G.Adj (y i) (y j) := tri _ _ _ (uy i) (uy j)
  let H : Matrix := fun i j => decide (G.Adj (x i) (x j))
  let Z : Matrix := fun i j => decide (G.Adj (y i) (x j))
  have hw (i) : 5 ≤ weight (Z i) := by
    have degree : G.degree (y i) = (∑ j, if G.Adj (y i) j then 1 else 0) := by
      rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, sum_boole, Nat.cast_id]
    rw [split_sum hu x y] at degree
    simp only [yy,(uy i).symm,ite_true,ite_false,sum_const_zero,add_zero] at degree
    have dw : G.degree (y i) = weight (Z i) + 1 := by
      simpa only [weight,total,bit,Z,decide_eq_true_eq] using degree
    have lo := md (y i)
    omega
  have cov (j) : ∃ i, Z i j := by
    obtain ⟨z,uz,xz⟩ := sat u (x j) (mem_erase.mp (x j).property).1.symm (xx j)
    obtain ⟨i,e⟩ := y.surjective ⟨z,(G.mem_neighborFinset u z).mpr uz⟩
    exact ⟨i,decide_eq_true (show G.Adj (y i) (x j) by rw [e]; exact xz.symm)⟩
  obtain ⟨c,hc⟩ := exterior doors nodes H Z
    (fun i j h => decide_eq_true (of_decide_eq_true h).symm)
    (by intro i; simp [H])
    (fun _ _ _ h k l => tri _ _ _ (of_decide_eq_true h) (of_decide_eq_true k) (of_decide_eq_true l))
    hw (fun _ _ _ h k l => tri _ _ _ (of_decide_eq_true k) (of_decide_eq_true l) (of_decide_eq_true h)) cov
  exact to_coloring G hu x y xx yy uy c hc

end Exterior23

open Exterior23

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro G tf sat md _ _ _ eleven _ _ _ _ _ _
  obtain ⟨u,hu⟩ := eleven
  exact degree_eleven door_all done146 G tf sat md u hu

