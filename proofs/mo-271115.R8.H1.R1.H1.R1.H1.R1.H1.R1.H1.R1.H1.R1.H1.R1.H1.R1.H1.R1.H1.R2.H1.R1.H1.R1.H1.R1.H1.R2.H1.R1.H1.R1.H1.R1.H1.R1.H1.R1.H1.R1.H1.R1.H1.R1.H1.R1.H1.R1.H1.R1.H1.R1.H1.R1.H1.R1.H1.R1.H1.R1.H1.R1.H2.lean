import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Vertical translations for boards with many five-mark columns.

Place smaller columns first and bound the number of pairs in each row.
Track the total excess above one and a penalty for rows of size at least
three. Changing the price of a hit near either bound controls both the
weighted sum for pair placement and the sum of squares for larger rows.
Credit: @Katsurado
-/

namespace ToroidalR8Five

section
namespace ToroidalTradeConstants

def K (n : ℕ) := (n+1)/3
def J (n : ℕ) := (n+8)/9
def R (n : ℕ) := n/25
def A (n : ℕ) := 9*n/25
def D (n : ℕ) := A n + R n - K n
def C (n : ℕ) := A n + D n
def B (n : ℕ) := (2*n-5*K n)/35

/-- Write the signed quantity X as 2D - J and clear subtractions.
    In particular X need not be nonnegative for this definition. -/
def Y (n : ℕ) := (8*C n + 42*D n - 42*J n)/112

structure Bounds (n : ℕ) : Prop where
  split : R n < D n
  reserve : 25*D n ≤ 2*n
  middle : B n ≤ R n
  heavy : D n ≤ J n
  cost : 2*n ≤ 5*C n
  first : 2*n ≤ 5*(J n + K n)
  alarm : 6*n + 75 < 75*J n
  avoid : 6*n < 55*J n + 45
  avoidCost : 10*n + 105 ≤ 125*J n
  early : 5*(4*n + 5*R n + C n) < 12*n + 25*K n + 70*(R n+1)
  late : 3*n < 10*K n
  finish : 5*(C n + 4*D n + B n) < 2*n + 15*J n
  finishLate : 36*(C n + B n) + 43*B n ≤ 12*(n+1) + 43*J n
  finishEarly : 24*C n + 58*D n + 24*Y n ≤ 8*(n+1) + 58*J n
  defD : D n + K n = A n + R n
  defC : C n = A n + D n
  defB : 35*B n + 5*K n ≤ 2*n ∧ 2*n < 35*(B n+1) + 5*K n
  defY : 112*Y n + 42*J n ≤ 8*C n + 42*D n ∧
    8*C n + 42*D n < 112*(Y n+1) + 42*J n

/-- Crude rounding bounds suffice for the cost from 121 on. -/
private theorem cost_bound (n : ℕ) (hn : 97 ≤ n) : 2*n ≤ 5*C n := by
  by_cases small : n < 121
  · have table : ∀ i : Fin 121, 97 ≤ i.val → 2*i.val ≤ 5*C i.val := by
      decide +kernel
    exact table ⟨n,small⟩ hn
  unfold C D A R K
  omega

set_option maxHeartbeats 0 in
/-- The rational upper bound on Y suffices unless n is 25 modulo 225
    and below 1263. On that progression Y is at most 3 times the quotient. -/
private theorem close_bound (n k j r a d c y : ℕ)
    (hn : 97 ≤ n) (hk : n ≤ 3*k+1) (hj : n ≤ 9*j)
    (hr : 25*r ≤ n) (ha : 25*a ≤ 9*n)
    (hd : d+k = a+r) (hc : c = a+d)
    (hy : 112*y+42*j ≤ 8*c+42*d) :
    24*c+58*d+24*y ≤ 8*(n+1)+58*j := by
  by_cases room : 180*c+469*d ≤ 56*(n+1)+469*j
  · omega
  have kEq : n = 3*k+1 := by omega
  have jLo : k+1 ≤ 3*j := by omega
  have jHi : 9*j < n+5 := by omega
  have jEq : 9*j = n+2 := by omega
  have small : n < 1263 := by omega
  have rHi : n < 25*r+3 := by omega
  have aHi : a ≤ 9*r := by omega
  have rEq : n = 25*r := by omega
  let z := 14*r+1-5*j
  have progression : r = 9*z+1 := by
    dsimp [z]
    omega
  have zHi : z ≤ 5 := by omega
  have yHi : y ≤ 3*z := by omega
  omega

set_option maxHeartbeats 0 in
theorem constants (n : ℕ) (hn : 97 ≤ n) : Bounds n := by
  have hk : n ≤ 3*K n+1 ∧ 3*K n ≤ n+1 := by unfold K; omega
  have hj : n ≤ 9*J n ∧ 9*J n ≤ n+8 := by unfold J; omega
  have hr : 25*R n ≤ n ∧ n ≤ 25*R n+24 := by unfold R; omega
  have ha : 25*A n ≤ 9*n ∧ 9*n ≤ 25*A n+24 := by unfold A; omega
  have hd : D n + K n = A n + R n := by unfold D; omega
  have hc : C n = A n + D n := rfl
  have cost := cost_bound n hn
  have hb : 35*B n + 5*K n ≤ 2*n ∧ 2*n < 35*(B n+1) + 5*K n := by
    unfold B
    omega
  have pos : 42*J n ≤ 8*C n + 42*D n := by omega
  have hy : 112*Y n + 42*J n ≤ 8*C n + 42*D n ∧
      8*C n + 42*D n < 112*(Y n+1) + 42*J n := by
    unfold Y
    omega
  have last := close_bound n (K n) (J n) (R n) (A n) (D n) (C n) (Y n)
    hn hk.1 hj.1 hr.1 ha.1 hd hc hy.1
  refine ⟨?_, ?_, ?_, ?_, cost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, last, hd, hc, hb, hy⟩
  all_goals omega

end ToroidalTradeConstants
end

section
namespace ToroidalVFive
open Finset
variable {n : ℕ} [NeZero n]

def pairs : ℕ → ℕ
  | 0 => 0
  | s+1 => pairs s + s
def u (s : ℕ) := (s-2)+(s-6)
def w (s : ℕ) := if s ≤ 1 then 0 else if s ≤ 4 then 2*s-1 else 2*s
def H (l : Fin n → ℕ) := ∑ y, pairs (l y)
def E (l : Fin n → ℕ) := ∑ y, (l y-1)
def W (l : Fin n → ℕ) := ∑ y, w (l y)
def U (l : Fin n → ℕ) := ∑ y, u (l y)
def T (l : Fin n → ℕ) := ∑ y, if 2 ≤ l y then 1 else 0
def Cap (l : Fin n → ℕ) (a : ℕ) := ∀ y, l y ≤ a
def G (n m : ℕ) := (5*m-n)+(5*m-2*n)+(5*m-3*n)+(5*m-4*n)

def load (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n)
    (y : Fin n) := (s.filter fun i => y-v i ∈ A i).card

def Reach (A : Fin n → Finset (Fin n)) (r : ℕ) (l : Fin n → ℕ) : Prop :=
  ∃ (s : Finset (Fin n)) (v : Fin n → Fin n), l = load A s v ∧
    sᶜ.card = r ∧ ∀ i ∉ s, (A i).card = 5

def Hit (l l' d : Fin n → ℕ) : Prop :=
  (∀ y, d y = 0 ∨ d y = 1) ∧ (∑ y, d y) = 5 ∧ (∀ y, l' y = l y + d y)

def price (l : Fin n → ℕ) (p : ℕ → ℕ) := ∑ y, p (l y)
def pay (l d : Fin n → ℕ) (p : ℕ → ℕ) := ∑ y, p (l y) * d y
def early (s : ℕ) := if s=0 then 0 else if s<6 then 1 else if s<8 then 2 else 3
def mid (s : ℕ) := if s=0 then 0 else s+1
def late (s : ℕ) := if s=0 then 0 else s+2
def single (s : ℕ) := if s<2 then 0 else if s<6 then 1 else 2
def both (s : ℕ) := if s=0 then 0 else if s=1 then 2 else if s<6 then 5 else 10
def avoid (s : ℕ) := if 2 ≤ s then 1 else 0


theorem load_sum (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n) :
    (∑ y, load A s v y) = ∑ i ∈ s, (A i).card := by
  classical
  simp only [load,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : Fin n, (fun z => if z∈A i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈A i then (1:ℕ) else 0)]
  simp

section
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
private def mark (A : Finset K) (x : K) : ℕ := if x ∈ A then 1 else 0

omit [AddCommGroup K] in
private theorem mark_sum (A : Finset K) : (∑ y : K, mark A y) = A.card := by
  simp [mark]

/-- Some shift puts at most the average total row weight under the column. -/
private theorem choose_shift (f : K → ℕ) (A : Finset K) :
    ∃ z : K, Fintype.card K * (∑ y : K, f y * mark A (y-z)) ≤
      (∑ y : K, f y) * A.card := by
  classical
  let cost (z : K) := ∑ y : K, f y * mark A (y-z)
  have visit (y : K) : (∑ z : K, mark A (y-z)) = A.card :=
    ((Equiv.subLeft y).sum_comp (mark A)).trans (mark_sum A)
  have total : (∑ z : K, cost z) = (∑ y : K, f y) * A.card := by
    dsimp only [cost]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, visit]
    exact (Finset.sum_mul ..).symm
  obtain ⟨z, _, hmin⟩ := univ.exists_min_image cost (univ_nonempty (α := K))
  refine ⟨z, ?_⟩
  calc
    _ = ∑ _ : K, cost z := by simp [cost]
    _ ≤ ∑ w : K, cost w := Finset.sum_le_sum fun w hw => hmin _ hw
    _ = _ := total


end

private theorem move (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n)
    (i : Fin n) (fresh : i ∉ s) (p : ℕ → ℕ) :
    ∃ w d, (∀ y, d y = 0 ∨ d y = 1) ∧ (∑ y, d y) = (A i).card ∧
      (∀ y, load A (insert i s) w y = load A s v y + d y) ∧
      n * pay (load A s v) d p ≤ price (load A s v) p * (A i).card := by
  classical
  obtain ⟨z,hz⟩ := choose_shift (fun y => p (load A s v y)) (A i)
  rw [Fintype.card_fin] at hz
  let d (y : Fin n) := mark (A i) (y-z)
  let w := Function.update v i z
  refine ⟨w,d,?_,?_,?_,hz⟩
  · intro y
    by_cases hit : y-z ∈ A i <;> simp [d,mark,hit]
  · exact ((Equiv.subRight z).sum_comp (mark (A i))).trans (mark_sum (A i))
  · intro y
    have old : s.filter (fun j => y-w j ∈ A j) = s.filter (fun j => y-v j ∈ A j) := by
      apply filter_congr
      intro j hj
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      simp [w, Function.update_of_ne ne]
    have prior : i ∉ s.filter (fun j => y-v j ∈ A j) := fun h => fresh (mem_filter.mp h).1
    unfold load
    rw [filter_insert, old]
    by_cases hit : y-z ∈ A i <;> simp [w,d,mark,hit,prior,Nat.add_comm]

omit [NeZero n] in
theorem ordinary_change {l l' d : Fin n → ℕ} (a : ℕ)
    (hd : ∀ y, d y = 0 ∨ d y = 1) (eq : ∀ y, l' y = l y + d y)
    (c : Cap l a) (cheap : pay l d id < a) :
    Cap l' a ∧ H l' = H l + pay l d id := by
  constructor
  · intro y
    have cy := c y
    have le := single_le_sum (f := fun z => l z * d z)
      (fun j _ => Nat.zero_le _) (mem_univ y)
    change l y * d y ≤ pay l d id at le
    rcases hd y with h|h <;> simp only [h, mul_one, mul_zero] at le <;> rw [eq y,h] <;> omega
  · unfold H pay
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases hd y with h|h <;> simp [eq y, h, pairs]

theorem small_step (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (v : Fin n → Fin n) (i : Fin n) (fresh : i ∉ s) (size : (A i).card ≤ 4)
    (room : (∑ j ∈ s, (A j).card) < n) (cap : Cap (load A s v) 4) :
    ∃ w, Cap (load A (insert i s) w) 4 ∧ H (load A (insert i s) w) ≤
      H (load A s v) + (A i).card*(∑ j ∈ s, (A j).card)/n := by
  obtain ⟨v',d,hd,_,eq,le⟩ := move A s v i fresh id
  change n * pay (load A s v) d id ≤ (∑ y, load A s v y) * (A i).card at le
  rw [load_sum, Nat.mul_comm n, Nat.mul_comm _ (A i).card] at le
  have cheap := (Nat.le_div_iff_mul_le (NeZero.pos n)).mpr le
  have lt : (A i).card*(∑ j ∈ s, (A j).card)/n < 4 := by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ size) (Nat.mul_lt_mul_of_pos_left room (by decide))
  obtain ⟨c,h⟩ := ordinary_change 4 hd eq cap (lt_of_le_of_lt cheap lt)
  exact ⟨v', c, h.trans_le (Nat.add_le_add_left cheap _)⟩

variable {A : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

theorem Reach.mass (h : Reach A r l) (total : (∑ i, (A i).card) = n) :
    (∑ y, l y) + 5*r = n := by
  obtain ⟨s,v,rfl,rfl,fives⟩ := h
  rw [load_sum]
  apply Eq.trans _ total
  have count : (∑ i ∈ sᶜ, (A i).card) = 5*sᶜ.card := by
    rw [sum_congr rfl (g := fun _ => 5) (fun i hi => fives i (mem_compl.mp hi))]
    simp [Nat.mul_comm]
  rw [← count, sum_add_sum_compl]

theorem Reach.next (h : Reach A (r+1) l) (p : ℕ → ℕ) :
    ∃ l' d, Reach A r l' ∧ Hit l l' d ∧ n*pay l d p ≤ price l p * 5 := by
  obtain ⟨s,v,rfl,card,fives⟩ := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < sᶜ.card by omega)
  have fresh := mem_compl.mp hi
  obtain ⟨w,d,hd,ct,eq,cost⟩ := move A s v i fresh p
  rw [fives i fresh] at ct cost
  refine ⟨_,d,⟨insert i s,w,rfl,?_,?_⟩,⟨hd,ct,eq⟩,cost⟩
  · have setEq : (insert i s)ᶜ = sᶜ.erase i := by ext j; simp
    rw [setEq,card_erase_of_mem hi,card]
    omega
  · exact fun j hj => fives j fun h => hj (mem_insert_of_mem h)

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset
variable {n : ℕ} [NeZero n]

/-- The smaller columns have less than three fifths of the mass, so the
higher thresholds in the three- and four-mark estimates are never reached. -/
private def pThree (n m : ℕ) := 3*m-n
private def pFour (n m : ℕ) := (4*m-n)+(4*m-2*n)

private theorem costThree (n m : ℕ) (room : 5*m < 3*n) :
    9*(3*m/n) + pThree n m ≤ pThree n (m+3) := by
  have pos : 0<n := by omega
  have one : 3*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  unfold pThree
  by_cases low : 3*m<n
  · rw [Nat.div_eq_of_lt low]
    omega
  omega

private theorem costOther (n m a : ℕ) (room : 5*m < 3*n) (size : a ≤ 4) (other : a≠3) :
    16*(a*m/n) + pFour n m ≤ pFour n (m+a) := by
  have pos : 0<n := by omega
  have poss : a=0 ∨ a=1 ∨ a=2 ∨ a=4 := by omega
  unfold pFour
  rcases poss with rfl|rfl|rfl|rfl
  · simp
  · rw [Nat.one_mul,Nat.div_eq_of_lt (by omega : m<n)]
    omega
  · have one : 2*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    by_cases low : 2*m<n
    · rw [Nat.div_eq_of_lt low]
      omega
    omega
  · have two : 4*m/n < 3 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    by_cases last : 2*n ≤ 4*m
    · omega
    have one : 4*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
    by_cases low : 4*m<n
    · rw [Nat.div_eq_of_lt low]
      omega
    omega

private theorem threeToFour (n m h : ℕ) (paid : 9*h ≤ pThree n m) :
    16*h ≤ pFour n m := by
  unfold pThree at paid
  unfold pFour
  omega

private theorem fourToFive (n m h : ℕ) (paid : 16*h ≤ pFour n m) :
    25*h ≤ G n m := by
  unfold pFour at paid
  unfold G
  omega

private theorem placeGroup (A : Fin n → Finset (Fin n)) (s t : Finset (Fin n))
    (v : Fin n → Fin n) (a : ℕ) (P : ℕ → ℕ) (cap : Cap (load A s v) 4)
    (initial : a * H (load A s v) ≤ P (∑ j∈s, (A j).card))
    (dis : Disjoint s t) (sizes : ∀ i∈t, (A i).card ≤ 4)
    (cost : ∀ i∈t, ∀ m, 5*m < 3*n →
      a*((A i).card*m/n) + P m ≤ P (m+(A i).card))
    (room : 5*(∑ j∈s∪t, (A j).card) < 3*n) :
    ∃ w, Cap (load A (s∪t) w) 4 ∧ a * H (load A (s∪t) w) ≤ P (∑ j∈s∪t, (A j).card) := by
  revert dis sizes cost room
  induction t using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    rw [union_empty]
    exact ⟨v,cap,initial⟩
  | @insert i t fresh ih =>
    intro dis sizes cost room
    have sub : Disjoint s t :=
      disjoint_left.mpr fun _ hs ht => disjoint_left.mp dis hs (mem_insert_of_mem ht)
    have out : i∉s∪t := by
      simp only [mem_union,not_or]
      exact ⟨fun hi => disjoint_left.mp dis hi (mem_insert_self _ _),fresh⟩
    have key : s∪insert i t = insert i (s∪t) := by ext; simp
    have mass : (∑ j∈s∪insert i t, (A j).card) = (∑ j∈s∪t, (A j).card) + (A i).card := by
      rw [key,sum_insert out,Nat.add_comm]
    rw [mass] at room
    obtain ⟨z,ok,paid⟩ := ih sub (fun j hj => sizes j (mem_insert_of_mem hj))
      (fun j hj => cost j (mem_insert_of_mem hj)) (by omega)
    obtain ⟨w,next,inc⟩ := small_step A (s∪t) z i out (sizes i (mem_insert_self _ _)) (by omega) ok
    have charge := cost i (mem_insert_self _ _) (∑ j∈s∪t, (A j).card) (by omega)
    have scaled := Nat.mul_le_mul_left a inc
    rw [Nat.mul_add] at scaled
    refine ⟨w,?_,?_⟩
    · rw [key]
      exact next
    · rw [mass,key]
      omega

theorem small (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (bound : ∀ i, (A i).card ≤ 5)
    (many : 2*n < 5*(∑ i, if (A i).card=5 then 5 else 0)) :
    ∃ r l, Reach A r l ∧ 2*n < 25*r ∧ 25*H l ≤ G n (∑ y, l y) ∧ Cap l 4 := by
  classical
  let s := univ.filter (fun i => (A i).card≠5)
  let t := s.filter (fun i => (A i).card=3)
  have large (i) (hi : i ∉ s) : (A i).card=5 := by
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
  have rest : 2*n < 25*sᶜ.card := by
    have eq : univ.filter (fun i => (A i).card=5) = sᶜ := by ext; simp [s]
    rw [←sum_filter,eq,sum_const,smul_eq_mul] at many
    omega
  have room : 5*(∑ j∈s, (A j).card) < 3*n := by
    have outside : (∑ i∈sᶜ, (A i).card) = sᶜ.card*5 :=
      sum_const_nat (fun i hi => large i (mem_compl.mp hi))
    have all : (∑ i∈s, (A i).card) + (∑ i∈sᶜ, (A i).card) = n := by
      rw [sum_add_sum_compl,total]
    omega
  have sub : t ⊆ s := filter_subset _ _
  have budget := sum_le_sum_of_subset (f:=fun i => (A i).card) sub
  have triple (i) (hi : i∈t) : (A i).card=3 := (mem_filter.mp hi).2
  have cap : Cap (load A ∅ 0) 4 := by simp [Cap,load]
  have free : 9 * H (load A ∅ 0) ≤ pThree n (∑ j∈(∅ : Finset (Fin n)), (A j).card) := by
    simp [H,load,pairs,pThree]
  obtain ⟨v,ok,paid⟩ := placeGroup A ∅ t 0 9 (pThree n) cap free (by simp)
    (fun i hi => by rw [triple i hi]; decide)
    (fun i hi m hm => by rw [triple i hi]; exact costThree n m hm)
    (by rw [empty_union]; omega)
  rw [empty_union] at ok paid
  have dis : Disjoint t (s \ t) :=
    disjoint_left.mpr fun _ ht hs => (mem_sdiff.mp hs).2 ht
  have cover : t ∪ (s \ t) = s := union_sdiff_of_subset sub
  have tiny (i) (hi : i∈s \ t) : (A i).card ≤ 4 := by
    have ne : (A i).card ≠ 5 := (mem_filter.mp (mem_sdiff.mp hi).1).2
    have := bound i
    omega
  obtain ⟨w,next,fee⟩ := placeGroup A t (s \ t) v 16 (pFour n) ok (threeToFour _ _ _ paid)
    dis tiny (fun i hi m hm => costOther n m _ hm (tiny i hi) (fun eq =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,eq⟩)))
    (by rwa [cover])
  rw [cover] at next fee
  refine ⟨sᶜ.card,load A s w,⟨s,w,rfl,rfl,large⟩,rest,?_,next⟩
  rw [load_sum]
  exact fourToFive _ _ _ fee

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset

variable {n : ℕ} [NeZero n] {l : Fin n → ℕ}

structure Estimates (l : Fin n → ℕ) : Prop where
  ev : E l + U l ≤ H l
  hu : 3*U l ≤ H l
  tu : T l + 2*U l ≤ H l
  wh : W l + 4*U l ≤ 3*H l
  we : 12*W l + 7*U l ≤ 36*E l
  square : (∑ y, if 3 ≤ l y then (l y)^2 else 0) ≤ 9*U l
  pe : 4*price l early + 4*E l ≤ 4*(∑ y, l y)+U l
  pm : price l mid + E l ≤ 2*(∑ y, l y)
  pl : price l late + 2*E l ≤ 3*(∑ y, l y)
  ps : price l single ≤ E l

private theorem rowTen : ∀ i : Fin 11,
    let s := i.val
    (s-1)+u s ≤ pairs s ∧
    3*u s ≤ pairs s ∧
    (if 2 ≤ s then 1 else 0) + 2*u s ≤ pairs s ∧
    w s + 4*u s ≤ 3*pairs s ∧
    12*w s + 7*u s ≤ 36*(s-1) ∧
    (if 3 ≤ s then s^2 else 0) ≤ 9*u s ∧
    4*early s + 4*(s-1) ≤ 4*s+u s ∧
    mid s + (s-1) ≤ 2*s ∧
    late s + 2*(s-1) ≤ 3*s ∧
    single s ≤ s-1 := by
  decide +kernel

omit [NeZero n] in
theorem estimates (c : Cap l 10) : Estimates l := by
  constructor
  all_goals
    simp only [E,U,H,T,W,price,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    obtain ⟨ev,hu,tu,wh,we,square,pe,pm,pl,ps⟩ :=
      rowTen ⟨l y,Nat.lt_succ_of_le (c y)⟩
    assumption

private theorem rowEight : ∀ i : Fin 9,
    let s := i.val
    8*w s + 5*u s ≤ 24*(s-1) ∧
    8*both s + 13*u s ≤ 16*s + 8*(s-1) := by
  decide +kernel

omit [NeZero n] in
theorem stronger (c : Cap l 8) :
    8*W l + 5*U l ≤ 24*E l ∧ 8*price l both + 13*U l ≤ 16*(∑ y, l y)+8*E l := by
  constructor
  all_goals
    simp only [E,U,W,price,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    obtain ⟨we,pb⟩ := rowEight ⟨l y,Nat.lt_succ_of_le (c y)⟩
    assumption

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset
variable {n : ℕ} {l l' d : Fin n → ℕ}

/-- At the maximum row size, even one hit would cost too much. -/
private theorem keep_cap {m b : ℕ} {P : ℕ → ℕ}
    (h : Hit l l' d) (c : Cap l m) (p : pay l d P ≤ b) (expensive : b < P m) :
    Cap l' m := by
  intro y
  rw [h.2.2 y]
  have bound := c y
  rcases h.1 y with e | e
  · rwa [e, Nat.add_zero]
  · rw [e]
    have cost : P (l y) * d y ≤ pay l d P :=
      single_le_sum (f := fun i => P (l i) * d i) (fun i _ => Nat.zero_le _) (mem_univ y)
    rw [e, Nat.mul_one] at cost
    have ne : l y ≠ m := by
      intro eq
      rw [eq] at cost
      exact (not_lt_of_ge (cost.trans p)) expensive
    omega

/-- Charge a linear combination of the increases to the price and the five hits. -/
private theorem charge {m : ℕ} (h : Hit l l' d) (c : Cap l m)
    (P : ℕ → ℕ) (a b v t : ℕ)
    (step : ∀ r ≤ m, a * (r+1-1) + b * u (r+1) ≤
      a * (r-1) + b * u r + v * P r + t) :
    a * E l' + b * U l' ≤ a * E l + b * U l + v * pay l d P + t * 5 := by
  rw [← h.2.1]
  simp only [E, U, pay, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [h.2.2 y]
  rcases h.1 y with e | e
  · simp [e]
  · rw [e, Nat.mul_one, Nat.mul_one]
    exact step _ (c y)

theorem hit_early (h : Hit l l' d) (c : Cap l 8) (p : pay l d early ≤ 2) :
    Cap l' 8 ∧ E l' ≤ E l + 2 ∧ U l' ≤ U l + 2 ∧ E l' + U l' ≤ E l + U l + 4 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c early 1 0 1 0 (by intro r hr; interval_cases r <;> decide)
  have hu := charge h c early 0 1 1 0 (by intro r hr; interval_cases r <;> decide)
  omega

theorem hit_mid (h : Hit l l' d) (c : Cap l 8) (p : pay l d mid ≤ 7) :
    Cap l' 8 ∧ E l' ≤ E l + 3 ∧ U l' ≤ U l + 2 ∧ E l' + U l' ≤ E l + U l + 4 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c mid 2 0 1 0 (by intro r hr; interval_cases r <;> decide)
  have hu := charge h c mid 0 3 1 0 (by intro r hr; interval_cases r <;> decide)
  have hv := charge h c mid 3 3 2 0 (by intro r hr; interval_cases r <;> decide)
  omega

theorem hit_late (h : Hit l l' d) (c : Cap l 10) (p : pay l d late ≤ 11) :
    Cap l' 10 ∧ E l' ≤ E l + 3 ∧ U l' ≤ U l + 2 ∧ E l' + U l' ≤ E l + U l + 5 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c late 3 0 1 0 (by intro r hr; interval_cases r <;> decide)
  have hu := charge h c late 0 4 1 0 (by intro r hr; interval_cases r <;> decide)
  omega

theorem hit_both (h : Hit l l' d) (c : Cap l 8) (p : pay l d both ≤ 9) :
    Cap l' 8 ∧ E l' ≤ E l + 4 ∧ U l' ≤ U l + 1 ∧ E l' + U l' ≤ E l + U l + 5 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c both 2 0 1 0 (by intro r hr; interval_cases r <;> decide)
  have hu := charge h c both 0 5 1 0 (by intro r hr; interval_cases r <;> decide)
  omega

theorem hit_single (h : Hit l l' d) (c : Cap l 10) (p : pay l d single ≤ 1) :
    Cap l' 10 ∧ E l' ≤ E l + 5 ∧ U l' ≤ U l + 1 ∧ E l' + U l' ≤ E l + U l + 6 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c single 1 0 0 1 (by intro r hr; omega)
  have hu := charge h c single 0 1 1 0 (by intro r hr; interval_cases r <;> decide)
  omega

theorem hit_avoid (h : Hit l l' d) (c : Cap l 5) (p : pay l d avoid ≤ 0) :
    Cap l' 5 ∧ E l' ≤ E l + 5 ∧ U l' ≤ U l + 0 ∧ E l' + U l' ≤ E l + U l + 5 := by
  refine ⟨keep_cap h c p (by decide), ?_⟩
  have he := charge h c avoid 1 0 0 1 (by intro r hr; omega)
  have hu := charge h c avoid 0 1 1 0 (by intro r hr; interval_cases r <;> decide)
  omega

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset ToroidalTradeConstants
variable {n : ℕ} [NeZero n] {M : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

def Win (M : Fin n → Finset (Fin n)) : Prop :=
  ∃ l, Reach M 0 l ∧ Cap l 10 ∧ W l ≤ n+1 ∧ U l ≤ J n

theorem Reach.cheap (h : Reach M (r+1) l) (p : ℕ → ℕ) (k : ℕ)
    (room : 5 * price l p < n*(k+1)) :
    ∃ l' d, Reach M r l' ∧ Hit l l' d ∧ pay l d p ≤ k := by
  obtain ⟨l',d,reach,hit,cost⟩ := h.next p
  rw [Nat.mul_comm (price l p)] at cost
  exact ⟨l',d,reach,hit,Nat.le_of_lt_succ
    (Nat.lt_of_mul_lt_mul_left (cost.trans_lt room))⟩

omit [NeZero n] in
theorem Cap.mono {a b : ℕ} (c : Cap l a) (ab : a ≤ b) : Cap l b :=
  fun y => le_trans (c y) ab

omit [NeZero n] in
theorem Hit.delta {l' d : Fin n → ℕ} (h : Hit l l' d) :
    U l ≤ U l' ∧ W l' + 3*E l ≤ W l + 3*E l' ∧ T l' ≤ T l + 5 := by
  refine ⟨?_,?_,?_⟩
  · apply sum_le_sum
    intro y _
    rw [h.2.2 y]
    unfold u
    omega
  · simp only [W,E,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rw [h.2.2 y]
    rcases h.1 y with e|e
    · simp [e]
    · rw [e]
      unfold w
      split_ifs <;> omega
  · rw [← h.2.1]
    unfold T
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rw [h.2.2 y]
    split_ifs <;> omega

/-- Each threshold already passed contributes 25 when the column is added. -/
private theorem raiseG (n m q : ℕ) (pos : 0 < n) (below : m < n) (cost : n*q ≤ m*5) :
    G n m + 25*q ≤ G n (m+5) := by
  have low : q < 5 := Nat.lt_of_mul_lt_mul_left
    (cost.trans_lt (Nat.mul_lt_mul_of_pos_right below (by decide)))
  unfold G
  interval_cases q <;> omega

omit [NeZero n] in
private theorem rise {l' d : Fin n → ℕ} (h : Hit l l' d) :
    2 * U l' ≤ 2 * U l + pay l d id ∧
    E l' + U l' ≤ E l + U l + pay l d id := by
  constructor
  all_goals
    simp only [U,E,pay,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro y _
    rw [h.2.2 y]
    rcases h.1 y with e|e
    · simp [e]
    · simp only [e, id_eq, mul_one, u]
      omega

/-- An ordinary move pays the old size of every row it hits. -/
theorem normalStep (total : (∑ i,(M i).card) = n) (h : Reach M (r+1) l)
    {a : ℕ} (c : Cap l a) (ha : 5 ≤ a) :
    ∃ l' q, Reach M r l' ∧ Cap l' a ∧ q ≤ 4 ∧ (R n < r+1 → q ≤ 3) ∧
      E l' ≤ E l + q ∧ U l' ≤ U l + 2 ∧ E l' + U l' ≤ E l + U l + q ∧
      (25*H l ≤ G n (∑ y,l y) → 25*H l' ≤ G n (∑ y,l' y)) := by
  obtain ⟨l',d,h',dlt,paid⟩ := h.next id
  let q := pay l d id
  change n*q ≤ (∑ y,l y)*5 at paid
  have mass := h.mass total
  have mass' := h'.mass total
  have bound : q < 5 :=
    Nat.lt_of_mul_lt_mul_left (paid.trans_lt (by omega))
  have first (hr : R n < r+1) : q < 4 := by
    unfold R at hr
    exact Nat.lt_of_mul_lt_mul_left (paid.trans_lt (by omega))
  obtain ⟨c',hp⟩ := ordinary_change a dlt.1 dlt.2.2 c (bound.trans_le ha)
  obtain ⟨up,comb⟩ := rise dlt
  have um := dlt.delta.1
  refine ⟨l',q,h',c',by omega,fun hr => Nat.le_of_lt_succ (first hr),
    by dsimp only [q] at *; omega, by dsimp only [q] at *; omega,comb,?_⟩
  intro hg
  have inc := raiseG _ _ q (NeZero.pos n) (by omega) paid
  rw [show (∑ y,l' y) = (∑ y,l y)+5 by omega, hp]
  change 25*(H l + q) ≤ _
  omega

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset ToroidalTradeConstants
variable {n : ℕ} [NeZero n] {M : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

/-- Reserve five units of E and fifteen units of W for each remaining move. -/
private theorem lastSingle (h : Reach M r l) (ct : Cap l 10)
    (cost : 5*(E l + 5*r) < 2*n) (wok : W l + 15*r ≤ n+1)
    (uok : U l + r ≤ J n) : Win M := by
  induction r generalizing l with
  | zero => exact ⟨l,h,ct,by omega,by omega⟩
  | succ r ih =>
    have room : 5 * price l single < n*(1+1) := by
      have ps := (estimates ct).ps
      omega
    obtain ⟨l',d,h',hit,p⟩ := h.cheap single 1 room
    obtain ⟨ct',he,hu,_⟩ := hit_single hit ct p
    have hw := hit.delta.2.1
    exact ih h' ct' (by omega) (by omega) (by omega)

/-- Until at most Y moves remain, pay for both the occupied hits and the gain in U. -/
private theorem lastBoth (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M r l) (ce : Cap l 8)
    (ec : E l + 4*r + 2*J n ≤ C n + 2*D n)
    (floorU : 2*J n ≤ U l + 2*D n)
    (wok : W l + 12*r + 3*Y n ≤ n+1)
    (uok : U l + r ≤ J n) : Win M := by
  induction r generalizing l with
  | zero => exact ⟨l,h,ce.mono (by decide),by omega,by omega⟩
  | succ r ih =>
    by_cases switch : r+1 ≤ Y n
    · have fin := b.finish
      exact lastSingle h (ce.mono (by decide)) (by omega) (by omega) uok
    have room : 5 * price l both < n*(9+1) := by
      have mass := h.mass total
      have pb := (stronger ce).2
      have y := b.defY.2
      omega
    obtain ⟨l',d,h',hit,p⟩ := h.cheap both 9 room
    obtain ⟨ce',he,hu,_⟩ := hit_both hit ce p
    obtain ⟨mon,hw,_⟩ := hit.delta
    exact ih h' ce' (by omega) (by omega) (by omega) (by omega)

theorem lastStage (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M r l) (ct : Cap l 10) (ce : B n < r → Cap l 8)
    (v : E l + U l + 4*r ≤ C n + (B n - r))
    (u2 : U l + 2*r ≤ 2*D n) (eq : U l + r = J n) : Win M := by
  by_cases ahead : B n < r
  · have bound := (stronger (ce ahead)).1
    have fin := b.finishEarly
    rw [Nat.sub_eq_zero_of_le ahead.le] at v
    exact lastBoth b total h (ce ahead) (by omega) (by omega) (by omega) eq.le
  · have bound := (estimates ct).we
    have fin := b.finishLate
    have cost := b.finish
    exact lastSingle h ct (by omega) (by omega) eq.le

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset ToroidalTradeConstants

variable {n : ℕ} [NeZero n] {M : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

theorem gLimits (h : Reach M r l) (total : (∑ i, (M i).card) = n)
    (hg : 25*H l ≤ G n (∑ y, l y)) :
    (r ≤ R n → 5*H l + 20*r ≤ 2*n) ∧
    (R n < r → 25*H l ≤ 6*n) ∧
    (R n < r → 25*r ≤ 2*n → H l + 3*r ≤ A n) := by
  have mass := h.mass total
  unfold G at hg
  unfold R A
  refine ⟨fun hr => ?_,fun hr => ?_,fun hr more => ?_⟩ <;> omega

/-- Reserve five new occupied pairs and fifteen units of W for every
remaining column. The price condition then survives each insertion. -/
private theorem avoidRest (h : Reach M r l) (ct : Cap l 5) (safe : U l ≤ J n)
    (room : 5*T l + 25*r < n+25) (cost : W l + 15*r ≤ n+1) : Win M := by
  induction r generalizing l with
  | zero => exact ⟨l,h,ct.mono (by decide),by omega,safe⟩
  | succ r ih =>
    have fit : 5 * price l avoid < n*(0+1) := by
      change 5*T l < n*(0+1)
      omega
    obtain ⟨l',d,next,hit,paid⟩ := h.cheap avoid 0 fit
    obtain ⟨cap,excess,heavy,_⟩ := hit_avoid hit ct paid
    obtain ⟨_,delta,count⟩ := hit.delta
    exact ih (l:=l') next cap (by omega) (by omega) (by omega)

/-- Once U is within one unit of its limit, every remaining five-mark
column can avoid all rows that already contain two or more marks. -/
theorem alarmStage (b : Bounds n) (total : (∑ i,(M i).card) = n)
    (h : Reach M r l) (ct : Cap l 5) (hg : 25*H l ≤ G n (∑ y,l y))
    (u1 : J n ≤ U l + 1) (u2 : U l ≤ J n) : Win M := by
  have stats := estimates (ct.mono (by decide : 5 ≤ 10))
  have hu := stats.hu
  have limits := gLimits h total hg
  have tail : r ≤ R n := by
    by_contra! late
    have low := limits.2.1 late
    have strict := b.alarm
    omega
  have energy := limits.1 tail
  have rows := stats.tu
  have weight := stats.wh
  have places := b.avoid
  have budget := b.avoidCost
  exact avoidRest h ct u2 (by omega) (by omega)

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset ToroidalTradeConstants
variable {n : ℕ} [NeZero n] {M : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

private theorem stop (h : Reach M 0 l) (c : Cap l 10)
    (he : E l ≤ K n) (hu : U l ≤ J n) : Win M := by
  have w := (estimates c).we
  unfold K at he
  exact ⟨l,h,c,by omega,hu⟩

/-- When the excess reaches its allowance, the number of columns left
determines which of the three prices keeps both bounds valid. -/
private theorem pricedStep (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M (r+1) l) (ct : Cap l 10) (ce : B n < r+1 → Cap l 8)
    (tight : E l + 2*(r+1) + min (r+1) (R n) = K n)
    (v : E l + U l + 4*(r+1) ≤ C n + (B n - (r+1))) :
    ∃ l', Reach M r l' ∧ Cap l' 10 ∧ (B n < r → Cap l' 8) ∧
      E l' + 2*r + min r (R n) ≤ K n ∧
      E l' + U l' + 4*r ≤ C n + (B n - r) ∧ U l' ≤ U l + 2 := by
  have mass := h.mass total
  have stats := estimates ct
  have br := b.middle
  by_cases first : R n < r+1
  · have room : 5 * price l early < n*(2+1) := by
      have pe := stats.pe
      have margin := b.early
      omega
    obtain ⟨l',d,h',hit,p⟩ := h.cheap early 2 room
    obtain ⟨c',he,hu,hv⟩ := hit_early hit (ce (by omega)) p
    exact ⟨l',h',c'.mono (by decide),fun _ => c',by omega,by omega,hu⟩
  by_cases middle : B n < r+1
  · have room : 5 * price l mid < n*(7+1) := by
      have pm := stats.pm
      have margin := b.defB.2
      omega
    obtain ⟨l',d,h',hit,p⟩ := h.cheap mid 7 room
    obtain ⟨c',he,hu,hv⟩ := hit_mid hit (ce middle) p
    exact ⟨l',h',c'.mono (by decide),fun _ => c',by omega,by omega,hu⟩
  have room : 5 * price l late < n*(11+1) := by
    have pl := stats.pl
    have margin := b.late
    omega
  obtain ⟨l',d,h',hit,p⟩ := h.cheap late 11 room
  obtain ⟨c',he,hu,hv⟩ := hit_late hit ct p
  exact ⟨l',h',c',fun hr => False.elim (by omega),by omega,by omega,hu⟩

omit [NeZero n] in
private theorem slack (r q e e' : ℕ)
    (hq : q ≤ 4) (hq' : R n < r+1 → q ≤ 3) (he : e' ≤ e + q)
    (room : e + 2*(r+1) + min (r+1) (R n) < K n) :
    e' + 2*r + min r (R n) ≤ K n := by
  by_cases first : R n < r+1
  · have small := hq' first
    omega
  omega

/-- If there is any slack, we may still use the ordinary shift.
An extra unit of the joint allowance becomes available at each late step. -/
theorem control (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M r l) (ct : Cap l 10) (ce : B n < r → Cap l 8)
    (allow : E l + 2*r + min r (R n) ≤ K n)
    (v : E l + U l + 4*r ≤ C n + (B n - r))
    (u2 : U l + 2*r ≤ 2*D n) (u1 : U l + r ≤ J n) : Win M := by
  induction r generalizing l with
  | zero => exact stop h ct (by omega) (by omega)
  | succ r ih =>
    by_cases alarm : U l + (r+1) = J n
    · exact lastStage b total h ct ce v u2 alarm
    rcases allow.eq_or_lt with tight|room
    · obtain ⟨l',h',ct',ce',a',v',inc⟩ := pricedStep b total h ct ce tight v
      exact ih h' ct' ce' a' v' (by omega) (by omega)
    by_cases ahead : B n < r
    · obtain ⟨l',q,h',c',hq,hq',he,hu,hv,_⟩ :=
        normalStep total h (ce (by omega)) (by decide)
      exact ih h' (c'.mono (by decide)) (fun _ => c')
        (slack r q _ _ hq hq' he room) (by omega) (by omega) (by omega)
    obtain ⟨l',q,h',c',hq,hq',he,hu,hv,_⟩ := normalStep total h ct (by decide)
    exact ih h' c' (fun hr => False.elim (ahead hr))
      (slack r q _ _ hq hq' he room) (by omega) (by omega) (by omega)

end ToroidalVFive
end

section
namespace ToroidalVFive
open Finset ToroidalTradeConstants
variable {n : ℕ} [NeZero n] {M : Fin n → Finset (Fin n)} {r : ℕ} {l : Fin n → ℕ}

/-- At the first tight excess bound, the pair count supplies all the
reserves needed to control the remaining insertions. -/
private theorem atLimit (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M r l) (c : Cap l 5) (hg : 25*H l ≤ G n (∑ y, l y))
    (hr : r ≤ D n) (eq : E l + 2*r + min r (R n) = K n) : Win M := by
  have ct := c.mono (by decide : 5 ≤ 10)
  have ev := (estimates ct).ev
  have limits := gLimits h total hg
  have hd := b.defD
  have hc := b.defC
  have hj := b.heavy
  have reserves : E l + U l + 4*r ≤ C n ∧ U l + 2*r ≤ 2*D n ∧ U l + r ≤ J n := by
    by_cases late : r ≤ R n
    · have pair := limits.1 late
      have cost := b.cost
      have first := b.first
      omega
    · have enough := b.reserve
      have pair := limits.2.2 (by omega) (by omega)
      omega
  exact control b total h ct (fun _ => c.mono (by decide)) eq.le
    (le_trans reserves.1 (Nat.le_add_right _ _)) reserves.2.1 reserves.2.2

/-- The excess allowance applies from D remaining columns on. Check U
before every ordinary insertion since a single move can increase it by two. -/
private theorem start (b : Bounds n) (total : (∑ i, (M i).card) = n)
    (h : Reach M r l) (c : Cap l 5) (hg : 25*H l ≤ G n (∑ y, l y))
    (u0 : U l ≤ J n) (prior : r < D n → E l + 2*r + min r (R n) ≤ K n) : Win M := by
  induction r generalizing l with
  | zero =>
    have split := b.split
    have good := prior (by omega)
    have ct := c.mono (by decide : 5 ≤ 10)
    have w := (estimates ct).we
    unfold K at good
    exact ⟨l,h,ct,by omega,u0⟩
  | succ r ih =>
    by_cases alarm : J n ≤ U l + 1
    · exact alarmStage b total h c hg alarm u0
    by_cases tight : r+1 ≤ D n ∧ E l + 2*(r+1) + min (r+1) (R n) = K n
    · exact atLimit b total h c hg tight.1 tight.2
    obtain ⟨l',q,h',c',hq,hq',he,hu,_,g⟩ := normalStep total h c (by decide)
    refine ih h' c' (g hg) (by omega) (fun hr => ?_)
    apply slack r q (E l) (E l') hq hq' he
    by_cases past : r+1 < D n
    · have a := prior past
      omega
    have split := b.split
    have reserve := b.reserve
    have hd := b.defD
    have pair := (gLimits h total hg).2.2 (by omega) (by omega)
    have ev := (estimates (c.mono (by decide : 5 ≤ 10))).ev
    omega

/-- If more than two fifths of all marks lie in columns of size five,
choose the vertical shifts with both final row budgets satisfied. -/
theorem vertical (n : ℕ) [NeZero n] (large : 97 ≤ n)
    (M : Fin n → Finset (Fin n)) (total : (∑ i, (M i).card) = n)
    (bound : ∀ i, (M i).card ≤ 5) (many : 2*n < 5*(∑ i, if (M i).card=5 then 5 else 0)) :
    ∃ v : Fin n → Fin n,
      let l := fun y : Fin n => (univ.filter fun i => y-v i∈M i).card
      (∑ y, if l y ≤ 1 then 0 else if l y≤4 then 2*l y-1 else 2*l y) ≤ n+1 ∧
      (∑ y, if 3≤l y then (l y)^2 else 0) ≤ n+8 := by
  have b := constants n large
  obtain ⟨r,l,h,reserve,hg,c⟩ := small M total bound many
  have hr : D n < r := by have := b.reserve; omega
  have init : U l ≤ J n := by
    have split := b.split
    have smallH := (gLimits h total hg).2.1 (by omega)
    have hu := (estimates (c.mono (by decide : 4 ≤ 10))).hu
    have margin := b.alarm
    omega
  obtain ⟨f,done,cap,cost,heavy⟩ :=
    start b total h (c.mono (by decide)) hg init (fun he => False.elim (by omega))
  have square := (estimates cap).square
  have fit : (∑ y, if 3 ≤ f y then (f y)^2 else 0) ≤ n+8 := by
    unfold J at heavy
    omega
  obtain ⟨s,v,rfl,empty,_⟩ := done
  have full : s = univ := by
    ext i
    simp only [mem_univ, iff_true]
    by_contra missing
    have inside : i ∈ sᶜ := mem_compl.mpr missing
    rw [card_eq_zero.mp empty] at inside
    exact notMem_empty _ inside
  subst s
  exact ⟨v,cost,fit⟩

end ToroidalVFive
end

end ToroidalR8Five

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ToroidalR8Five.ToroidalVFive.vertical
