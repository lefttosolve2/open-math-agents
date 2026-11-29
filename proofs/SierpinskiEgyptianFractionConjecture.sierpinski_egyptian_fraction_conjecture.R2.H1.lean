import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2
import Mathlib.Data.Nat.Bitwise

/-! Proof for every denominator from 2 through 10^15. -/

namespace SierpinskiTrial.ResidueCover
open SierpinskiEgyptianFractionConjecture

def allowed11 : List ℕ := [1,3,9,4,10,5]
def allowed19 : List ℕ := [1,12,8,11,7,10,2]
def allowed23 : List ℕ := [1,12,6,4]
def allowed29 : List ℕ := [1,5,11,15,21,2,6,8,18,22]
def allowed31 : List ℕ := [1,19,29,16,3,21,18,5,10,28,15,2,20,7,25,30,9,14]
def allowed37 : List ℕ := [1,30,26,16,14,10,8,6,2,33,31,27,25,21,19,15,11,9,7,5,3]
def allowed41 : List ℕ := [1,30,18,6,40,16,4,33,21,14,2,31,19,7,36,17,5,10,39,3,20,8,37,13]
def allowed43 : List ℕ := [1,28,20,4,7,26,10,2,13,5,11,22]
def allowed47 : List ℕ := [1,3,20,5,37,22,7,24,9,15,32,17,19,21,6,8,40,25,12,44,14,31,16]
def allowed53 : List ℕ := [1,50,46,40,38,36,32,30,28,22,20,18,14,12,10,8,2,45,41,35,31,29,27,25,23,21,19,17,15,13,11,7,5,3]
def allowed59 : List ℕ := [1,40,20,37,15,34,33,12,51,31,30,10,9,8,46,26,6,25,5,4,3,22,2]
def allowed61 : List ℕ := [1,57,42,37,17,7,2,58,48,43,33,28,23,18,8,3,59,44,34,29,24,19,14,9,4,60,55,50,45,40,35,30,25,20,15,10,5,56,51,46,41,31,16,11,6]
def allowed67 : List ℕ := [1,9,17,41,49,57,46,54,3,11,19,35,51,16,24,40,48,13,21,29,37,45,61,2,10,18,26,34,7,15,23,31,55,4,12,20,36,44,60]
def allowed71 : List ℕ := [1,70,66,64,60,58,54,50,48,46,44,40,38,36,34,32,30,28,24,20,18,16,14,12,10,8,6,4,2,69,65,61,59,57,55,49,45,43,37,35,33,31,29,27,25,23,21,17,13,11,9,7,5,3]
def allowed73 : List ℕ := [1,39,4,42,7,45,48,13,19,57,60,28,69,34,37,2,40,5,43,8,46,11,49,52,17,55,20,58,61,64,67,35,3,41,6,44,9,12,50,15,18,56,21,62,27,65,30]
def allowed79 : List ℕ := [1,50,20,5,24,9,73,58,43,28,13,47,32,17,2,66,51,36,21,6,55,40,44,29,14,48,33,18,3,67,52,37,22,7,56,41,26,11,45,30,15,64,49,34,4,68,53,38,23,72,57,42,27,12,76,61,46,31,16]
def allowed83 : List ℕ := [1,64,54,49,44,34,29,9,4,67,57,52,47,42,37,32,27,22,17,12,7,2,80,75,70,65,55,50,45,40,30,25,10,5,73,58,53,38,33,28,23,13,8,3,61,51,36,31,26,21,16]
def allowed89 : List ℕ := [1,27,6,53,32,11,37,63,42,21,68,47,5,73,52,10,78,36,15,62,67,4,72,51,30,9,77,56,35,82,61,45,3,50,8,81,18,65,2,28,7,54,33,12,38,17,85,64,22]
def allowed97 : List ℕ := [1,44,17,87,60,33,6,76,49,65,11,81,54,27,16,86,59,5,21,91,64,37,80,53,69,42,15,85,31,4,74,47,36,9,25,14,57,30,3,73,46,19,89,62,35,8,78,51,24,67,40,13,29,2,72,45,18,61,7,50,93,66,39,12,55]
def allowed101 : List ℕ := [1,4,7,10,13,16,19,25,28,31,34,37,40,46,49,52,55,58,61,70,73,76,79,88,91,97,100,2,5,11,14,17,20,26,29,32,35,41,44,50,53,62,65,68,71,74,77,80,83,95,3,6,9,15,18,21,24,27,33,39,45,48,51,54,57,60,69,78,81,84,90,96,99]
def allowed103 : List ℕ := [1,52,49,47,46,97,95,42,93,41,92,40,91,39,90,38,37,36,87,35,85,33,84,31,82,30,81,28,79,27,78,26,25,76,24,75,23,73,21,72,20,19,70,18,69,16,67,15,66,14,65,13,64,12,63,11,62,10,61,9,8,59,7,6,57,5,56,4,55,3,54,2,53]
def allowed107 : List ℕ := [1,47,32,63,2,48,94,79,18,64,3,49,34,19,65,4,50,96,35,81,20,5,51,97,36,21,6,52,37,83,22,7,23,69,8,54,100,39,85,24,70,9,55,86,25,10,56,41,26,72,11,57,42,88,73,12,58,43,28,74,44,90,29,75,14,45,91,30,76,15,61,46,92,16,62]
def allowed109 : List ℕ := [1,75,40,5,9,83,13,87,52,17,91,56,21,64,29,68,33,37,2,76,41,6,80,45,10,14,88,92,22,96,26,100,65,30,34,73,38,3,77,42,7,81,46,11,85,50,15,93,58,97,62,27,101,66,105,35,74,4,43,8,82,47,12,51,16,55,94,59,24,98,63,28,102,67,32,106,71,36]
def allowed113 : List ℕ := [1,29,57,85,28,27,55,83,82,110,53,81,109,52,80,51,79,22,50,78,106,21,49,77,105,20,48,76,19,47,75,103,18,46,102,17,73,101,16,44,72,43,71,14,42,70,41,69,12,40,68,11,39,67,95,10,38,66,9,37,65,36,64,92,35,63,91,6,34,62,5,61,89,4,32,60,88,3,31,59,2,30,58,86]
def allowed127 : List ℕ := [1,77,26,102,51,25,50,75,24,100,49,74,23,99,48,22,47,72,21,97,46,71,96,45,121,70,44,120,69,18,94,68,17,93,118,67,16,41,117,66,15,91,116,14,90,115,64,89,38,12,113,62,11,36,61,10,86,111,60,9,85,34,59,8,84,33,109,58,7,32,57,6,31,56,5,81,30,106,55,4,80,105,3,28,104,53,2,78,27,52]

def Survives (p : ℕ) : Prop :=
  p%11 ∈ allowed11 ∧
  p%19 ∈ allowed19 ∧
  p%23 ∈ allowed23 ∧
  p%29 ∈ allowed29 ∧
  p%31 ∈ allowed31 ∧
  p%37 ∈ allowed37 ∧
  p%41 ∈ allowed41 ∧
  p%43 ∈ allowed43 ∧
  p%47 ∈ allowed47 ∧
  p%53 ∈ allowed53 ∧
  p%59 ∈ allowed59 ∧
  p%61 ∈ allowed61 ∧
  p%67 ∈ allowed67 ∧
  p%71 ∈ allowed71 ∧
  p%73 ∈ allowed73 ∧
  p%79 ∈ allowed79 ∧
  p%83 ∈ allowed83 ∧
  p%89 ∈ allowed89 ∧
  p%97 ∈ allowed97 ∧
  p%101 ∈ allowed101 ∧
  p%103 ∈ allowed103 ∧
  p%107 ∈ allowed107 ∧
  p%109 ∈ allowed109 ∧
  p%113 ∈ allowed113 ∧
  p%127 ∈ allowed127

theorem necessary {p : ℕ} (hp : p.Prime) (hbase : p%278460=1)
    (h : ¬ HasSierpinskiDecomposition p) : Survives p := by
  exact ⟨(NestedFiveTrial.class_11 hp hbase).resolve_left h,
    (NestedFiveTrial.class_19 hp hbase).resolve_left h,
    (NestedFiveTrial.class_23 hp hbase).resolve_left h,
    (NestedFiveTrial.class_29 hp hbase).resolve_left h,
    (NestedFiveTrial.class_31 hp hbase).resolve_left h,
    (NestedFiveTrial.class_37 hp hbase).resolve_left h,
    (NestedFiveTrial.class_41 hp hbase).resolve_left h,
    (NestedFiveTrial.class_43 hp hbase).resolve_left h,
    (NestedFiveTrial.class_47 hp hbase).resolve_left h,
    (NestedFiveTrial.class_53 hp hbase).resolve_left h,
    (NestedFiveTrial.class_59 hp hbase).resolve_left h,
    (NestedFiveTrial.class_61 hp hbase).resolve_left h,
    (NestedFiveTrial.class_67 hp hbase).resolve_left h,
    (NestedFiveTrial.class_71 hp hbase).resolve_left h,
    (NestedFiveTrial.class_73 hp hbase).resolve_left h,
    (NestedFiveTrial.class_79 hp hbase).resolve_left h,
    (NestedFiveTrial.class_83 hp hbase).resolve_left h,
    (NestedFiveTrial.class_89 hp hbase).resolve_left h,
    (NestedFiveTrial.class_97 hp hbase).resolve_left h,
    (NestedFiveTrial.class_101 hp hbase).resolve_left h,
    (NestedFiveTrial.class_103 hp hbase).resolve_left h,
    (NestedFiveTrial.class_107 hp hbase).resolve_left h,
    (NestedFiveTrial.class_109 hp hbase).resolve_left h,
    (NestedFiveTrial.class_113 hp hbase).resolve_left h,
    (NestedFiveTrial.class_127 hp hbase).resolve_left h⟩

end SierpinskiTrial.ResidueCover

/- Generic soundness of the bounded periodic bit masks used by both
common-multiple certificate tables. The masks may extend beyond a requested
block. The final check clips them to the block length. -/

namespace SierpinskiTrial.PeriodicSieve

def pattern (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => let x := pattern s j; x ||| (x <<< (s*2^j))

theorem pattern_sound {s i j : ℕ} (h : (pattern s j).testBit i = true) : s ∣ i := by
  induction j generalizing i with
  | zero =>
    have hi := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [hi]
  | succ j ih =>
    simp only [pattern,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hl,h⟩
    · exact ih h
    · have hd := Nat.dvd_add (ih h) (dvd_mul_right s (2^j))
      simpa only [Nat.sub_add_cancel hl] using hd

def stripe (base len s r : ℕ) (accepts : Bool) : ℕ :=
  let off := (r+s-base%s)%s
  if accepts && decide ((base+off)%s=r) then
    (pattern s ((len/s+1).log2+1)) <<< off
  else 0

theorem stripe_sound {base len s r i : ℕ} {ok : Bool}
    (h : (stripe base len s r ok).testBit i = true) : ok=true ∧ (base+i)%s=r := by
  simp only [stripe] at h
  split at h
  next hv =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    rcases hv with ⟨hv,hoff⟩
    simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hle,h⟩ := h
    obtain ⟨d,hd⟩ := pattern_sound h
    let off := (r+s-base%s)%s
    change i-off=s*d at hd
    change off ≤ i at hle
    have hi : i=off+s*d := by omega
    rw [hi,← Nat.add_assoc,Nat.add_mul_mod_self_left]
    exact ⟨hv,hoff⟩
  next => simp at h

def markList {α : Type} (mask : α → ℕ) : List α → ℕ
  | [] => 0
  | v::vs => mask v ||| markList mask vs

theorem markList_sound {α : Type} {mask : α → ℕ} {P : Prop} {i : ℕ}
    {vs : List α} (single : ∀ v, (mask v).testBit i=true → P)
    (h : (markList mask vs).testBit i = true) : P := by
  induction vs with
  | nil => simp [markList] at h
  | cons v vs ih =>
    simp only [markList,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (single v) ih

def dot (pos : ℕ) (accepts : Bool) : ℕ := if accepts then 2^pos else 0

theorem dot_sound {pos i : ℕ} {ok : Bool} (h : (dot pos ok).testBit i=true) :
    ok=true ∧ pos=i := by
  unfold dot at h
  split at h
  next hv =>
    simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨hv,h⟩
  next => simp at h

def Covers (P : ℕ → Prop) (lo hi : ℕ) : Prop := ∀ k, lo ≤ k → k < hi → P k

theorem block {P : ℕ → Prop} {base len periodic individual : ℕ}
    (per : ∀ i, periodic.testBit i=true → P (base+i))
    (ind : ∀ i, individual.testBit i=true → P (base+i))
    (h : (periodic ||| individual) % 2^len = 2^len-1) : Covers P base (base+len) := by
  intro k hlo hhi
  let i := k-base
  have hi : i<len := by dsimp [i]; omega
  have key := congrArg (fun n : ℕ => n.testBit i) h
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    hi,decide_true,Bool.true_and,Bool.or_eq_true] at key
  have out : P (base+i) := key.elim (per i) (ind i)
  simpa only [i,Nat.add_sub_of_le hlo] using out

theorem join {P : ℕ → Prop} {lo mid hi : ℕ} (l : Covers P lo mid) (r : Covers P mid hi) :
    Covers P lo hi := by
  intro k hlo hhi
  by_cases h : k < mid
  · exact l k hlo h
  · exact r k (by omega) hhi

end SierpinskiTrial.PeriodicSieve

/- Residue and fraction certificates for an interval of an arithmetic progression.

Each filter records the acceptable prime residues in a bit mask. Only inputs
satisfying every filter need an individual witness. Each bit that strikes out
an index has a proof explaining the strike.
-/

namespace SierpinskiTrial.IntervalWheel

open SierpinskiEgyptianFractionConjecture

abbrev Filter := ℕ × ℕ
def Obeys (fs : List Filter) (p : ℕ) : Prop :=
  ∀ f ∈ fs, f.2.testBit (p%f.1)=true

def seed (m r : ℕ) (f : Filter) : ℕ → ℕ
  | 0 => 0
  | j+1 => let prev := seed m r f j
           if f.2.testBit ((m*j+r)%f.1) then prev else prev ||| (2^j)

private theorem seed_sound {m r i n : ℕ} {f : Filter} (h : (seed m r f n).testBit i=true) :
    f.2.testBit ((m*i+r)%f.1)=false := by
  induction n with
  | zero => simp [seed] at h
  | succ n ih =>
    simp only [seed] at h
    split at h
    next => exact ih h
    next h0 =>
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with h | h
      · exact ih h
      · subst i; simpa using h0

def repeatBits (s pattern : ℕ) : ℕ → ℕ
  | 0 => pattern
  | j+1 => let x := repeatBits s pattern j
           x ||| (x <<< (s*2^j))

private theorem repeat_sound {s pat d i : ℕ} (h : (repeatBits s pat d).testBit i=true) :
    ∃ j, pat.testBit j=true ∧ i ≡ j [MOD s] := by
  induction d generalizing i with
  | zero => exact ⟨i,h,Nat.ModEq.refl _⟩
  | succ d ih =>
    simp only [repeatBits,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h | ⟨hle,h⟩
    · exact ih h
    · obtain ⟨j,hj,heq⟩ := ih h
      refine ⟨j,hj,?_⟩
      have plus : i=i-s*2^d+s*2^d := (Nat.sub_add_cancel hle).symm
      change i%s=j%s
      calc
        i%s=(i-s*2^d+s*2^d)%s := congrArg (·%s) plus
        _=(i-s*2^d)%s := Nat.add_mul_mod_self_left ..
        _=j%s := heq

def filterMask (m r len : ℕ) (f : Filter) : ℕ :=
  repeatBits f.1 (seed m r f f.1) ((len/f.1+1).log2+1)

private theorem filter_sound {m r len i : ℕ} {f : Filter}
    (h : (filterMask m r len f).testBit i=true) : f.2.testBit ((m*i+r)%f.1)=false := by
  obtain ⟨j,hj,heq⟩ := repeat_sound h
  have hh : (m*i+r)%f.1=(m*j+r)%f.1 := (heq.mul_left m).add_right r
  rw [hh]
  exact seed_sound hj

def excluded (m r len : ℕ) : List Filter → ℕ
  | [] => 0
  | f::fs => filterMask m r len f ||| excluded m r len fs

private theorem excluded_sound {m r len i : ℕ} {fs : List Filter}
    (h : (excluded m r len fs).testBit i=true) : ¬ Obeys fs (m*i+r) := by
  intro good
  induction fs with
  | nil => simp [excluded] at h
  | cons f fs ih =>
    simp only [excluded,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · have := good f (by simp)
      rw [filter_sound h] at this
      contradiction
    · exact ih h (fun g hg => good g (List.mem_cons_of_mem _ hg))

structure Individual where
  pos : ℕ
  x : ℕ
  y : ℕ
  z : ℕ

def valid (p : ℕ) (v : Individual) : Bool :=
  if v.x=0 then decide (p=1 ∨ (1<v.y ∧ v.y<p ∧ v.y ∣ p))
  else decide (0<v.y ∧ 0<v.z ∧ 5*v.x*v.y*v.z=p*(v.x*v.y+v.x*v.z+v.y*v.z))

theorem valid_sound {p : ℕ} {v : Individual} (h : valid p v=true) (hp : p.Prime) :
    HasSierpinskiDecomposition p := by
  unfold valid at h
  split at h
  next =>
    rcases of_decide_eq_true h with h1 | ⟨hy,hyp,hd⟩
    · exact (hp.ne_one h1).elim
    · rcases (Nat.dvd_prime hp).mp hd with H | H <;> omega
  next h0 =>
    obtain ⟨hy,hz,heq⟩ := of_decide_eq_true h
    have hx : 0 < v.x := Nat.pos_of_ne_zero h0
    refine ⟨v.x,v.y,v.z,hx,hy,hz,?_⟩
    have hQ : 5*(v.x:ℚ)*v.y*v.z=(p:ℚ)*(v.x*v.y+v.x*v.z+v.y*v.z) := by exact_mod_cast heq
    have hp0 := hp.pos
    field_simp
    linarith only [hQ]

def extras (m r : ℕ) : List Individual → ℕ
  | [] => 0
  | v::vs => PeriodicSieve.dot v.pos (valid (m*v.pos+r) v) ||| extras m r vs

private theorem extras_sound {m r i : ℕ} {vs : List Individual} (hp : (m*i+r).Prime)
    (h : (extras m r vs).testBit i=true) : HasSierpinskiDecomposition (m*i+r) := by
  induction vs with
  | nil => simp [extras] at h
  | cons v vs ih =>
    simp only [extras,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [PeriodicSieve.dot] at h
      split at h
      next hv =>
        simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst i
        exact valid_sound hv hp
      next => simp at h
    · exact ih h

/-- Prove a finite interval using the residue masks and the finite exceptions. -/
theorem block {m r len : ℕ} (fs : List Filter) (vs : List Individual)
    (h : (excluded m r len fs ||| extras m r vs)%2^len=2^len-1)
    {j : ℕ} (hj : j<len) (hg : Obeys fs (m*j+r)) (hp : (m*j+r).Prime) :
    HasSierpinskiDecomposition (m*j+r) := by
  have key := congrArg (fun n : ℕ => n.testBit j) h
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    hj,decide_true,Bool.true_and,Bool.or_eq_true] at key
  exact key.elim (fun he => (excluded_sound he hg).elim) (extras_sound hp)

end SierpinskiTrial.IntervalWheel

/- Generated interval certificate through 1000000000000000. -/

namespace SierpinskiTrial.SievedRange
open SierpinskiEgyptianFractionConjecture ResidueCover IntervalWheel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private def filters : List Filter := [(11,1594),(31,1916651182),(37,12048781294),(41,1867241186814),(43,340798646),(47,18835637523434),(53,1235138021096878),(59,2323434605418366),(61,2273613226524528638),(67,3660145826484698782),(71,1904538357533391683582),(73,801827491959699061758),(79,90262783041439694060286),(83,1257535800131598351022014),(89,46407209737292398989844478),(97,13273208295288282532824480766),(101,2182831581441917915888233737982),(103,216860567636961622674791858174),(107,1534246092520493449164376367102),(109,131160268505048864256579317530622),(113,2086600993532990144149029168045694),(127,4624538610445492180189527913733283838)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_11 {p : ℕ} (h : p%11 ∈ allowed11) :
    Nat.testBit 1594 (p%11)=true := by
  have checked : ∀ i : Fin 11, i.val ∈ allowed11 → Nat.testBit 1594 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_31 {p : ℕ} (h : p%31 ∈ allowed31) :
    Nat.testBit 1916651182 (p%31)=true := by
  have checked : ∀ i : Fin 31, i.val ∈ allowed31 → Nat.testBit 1916651182 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_37 {p : ℕ} (h : p%37 ∈ allowed37) :
    Nat.testBit 12048781294 (p%37)=true := by
  have checked : ∀ i : Fin 37, i.val ∈ allowed37 → Nat.testBit 12048781294 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_41 {p : ℕ} (h : p%41 ∈ allowed41) :
    Nat.testBit 1867241186814 (p%41)=true := by
  have checked : ∀ i : Fin 41, i.val ∈ allowed41 → Nat.testBit 1867241186814 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_43 {p : ℕ} (h : p%43 ∈ allowed43) :
    Nat.testBit 340798646 (p%43)=true := by
  have checked : ∀ i : Fin 43, i.val ∈ allowed43 → Nat.testBit 340798646 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_47 {p : ℕ} (h : p%47 ∈ allowed47) :
    Nat.testBit 18835637523434 (p%47)=true := by
  have checked : ∀ i : Fin 47, i.val ∈ allowed47 → Nat.testBit 18835637523434 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_53 {p : ℕ} (h : p%53 ∈ allowed53) :
    Nat.testBit 1235138021096878 (p%53)=true := by
  have checked : ∀ i : Fin 53, i.val ∈ allowed53 → Nat.testBit 1235138021096878 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_59 {p : ℕ} (h : p%59 ∈ allowed59) :
    Nat.testBit 2323434605418366 (p%59)=true := by
  have checked : ∀ i : Fin 59, i.val ∈ allowed59 → Nat.testBit 2323434605418366 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_61 {p : ℕ} (h : p%61 ∈ allowed61) :
    Nat.testBit 2273613226524528638 (p%61)=true := by
  have checked : ∀ i : Fin 61, i.val ∈ allowed61 → Nat.testBit 2273613226524528638 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_67 {p : ℕ} (h : p%67 ∈ allowed67) :
    Nat.testBit 3660145826484698782 (p%67)=true := by
  have checked : ∀ i : Fin 67, i.val ∈ allowed67 → Nat.testBit 3660145826484698782 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_71 {p : ℕ} (h : p%71 ∈ allowed71) :
    Nat.testBit 1904538357533391683582 (p%71)=true := by
  have checked : ∀ i : Fin 71, i.val ∈ allowed71 → Nat.testBit 1904538357533391683582 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_73 {p : ℕ} (h : p%73 ∈ allowed73) :
    Nat.testBit 801827491959699061758 (p%73)=true := by
  have checked : ∀ i : Fin 73, i.val ∈ allowed73 → Nat.testBit 801827491959699061758 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_79 {p : ℕ} (h : p%79 ∈ allowed79) :
    Nat.testBit 90262783041439694060286 (p%79)=true := by
  have checked : ∀ i : Fin 79, i.val ∈ allowed79 → Nat.testBit 90262783041439694060286 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_83 {p : ℕ} (h : p%83 ∈ allowed83) :
    Nat.testBit 1257535800131598351022014 (p%83)=true := by
  have checked : ∀ i : Fin 83, i.val ∈ allowed83 → Nat.testBit 1257535800131598351022014 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_89 {p : ℕ} (h : p%89 ∈ allowed89) :
    Nat.testBit 46407209737292398989844478 (p%89)=true := by
  have checked : ∀ i : Fin 89, i.val ∈ allowed89 → Nat.testBit 46407209737292398989844478 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_97 {p : ℕ} (h : p%97 ∈ allowed97) :
    Nat.testBit 13273208295288282532824480766 (p%97)=true := by
  have checked : ∀ i : Fin 97, i.val ∈ allowed97 → Nat.testBit 13273208295288282532824480766 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_101 {p : ℕ} (h : p%101 ∈ allowed101) :
    Nat.testBit 2182831581441917915888233737982 (p%101)=true := by
  have checked : ∀ i : Fin 101, i.val ∈ allowed101 → Nat.testBit 2182831581441917915888233737982 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_103 {p : ℕ} (h : p%103 ∈ allowed103) :
    Nat.testBit 216860567636961622674791858174 (p%103)=true := by
  have checked : ∀ i : Fin 103, i.val ∈ allowed103 → Nat.testBit 216860567636961622674791858174 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_107 {p : ℕ} (h : p%107 ∈ allowed107) :
    Nat.testBit 1534246092520493449164376367102 (p%107)=true := by
  have checked : ∀ i : Fin 107, i.val ∈ allowed107 → Nat.testBit 1534246092520493449164376367102 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_109 {p : ℕ} (h : p%109 ∈ allowed109) :
    Nat.testBit 131160268505048864256579317530622 (p%109)=true := by
  have checked : ∀ i : Fin 109, i.val ∈ allowed109 → Nat.testBit 131160268505048864256579317530622 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_113 {p : ℕ} (h : p%113 ∈ allowed113) :
    Nat.testBit 2086600993532990144149029168045694 (p%113)=true := by
  have checked : ∀ i : Fin 113, i.val ∈ allowed113 → Nat.testBit 2086600993532990144149029168045694 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem mask_127 {p : ℕ} (h : p%127 ∈ allowed127) :
    Nat.testBit 4624538610445492180189527913733283838 (p%127)=true := by
  have checked : ∀ i : Fin 127, i.val ∈ allowed127 → Nat.testBit 4624538610445492180189527913733283838 i.val=true := by decide +kernel
  exact checked ⟨_,Nat.mod_lt p (by decide)⟩ h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem remap {p : ℕ} (H : Survives p) : Obeys filters p := by
  obtain ⟨h11,_,_,_,h31,h37,h41,h43,h47,h53,h59,h61,h67,h71,h73,h79,h83,h89,h97,h101,h103,h107,h109,h113,h127⟩ := H
  intro f hf
  simp only [filters,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mask_11 h11
  · exact mask_31 h31
  · exact mask_37 h37
  · exact mask_41 h41
  · exact mask_43 h43
  · exact mask_47 h47
  · exact mask_53 h53
  · exact mask_59 h59
  · exact mask_61 h61
  · exact mask_67 h67
  · exact mask_71 h71
  · exact mask_73 h73
  · exact mask_79 h79
  · exact mask_83 h83
  · exact mask_89 h89
  · exact mask_97 h97
  · exact mask_101 h101
  · exact mask_103 h103
  · exact mask_107 h107
  · exact mask_109 h109
  · exact mask_113 h113
  · exact mask_127 h127

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private def Bucket (r : ℕ) : Prop := ∀ j : ℕ, j < 283373 →
  Obeys filters (3528923580*j+(278460*r+1)) → Nat.Prime (3528923580*j+(278460*r+1)) → HasSierpinskiDecomposition (3528923580*j+(278460*r+1))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_0 : Bucket 0 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*0+1) filters [⟨0,0,0,0⟩,⟨67732,0,8609,0⟩,⟨102845,0,72613,0⟩,⟨137330,0,1249,0⟩,⟨183926,0,2176331,0⟩,⟨247134,0,548291,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_46 : Bucket 46 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*46+1) filters [⟨47569,0,751,0⟩,⟨160752,0,1847,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_133 : Bucket 133 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*133+1) filters [⟨95971,0,15226153,0⟩,⟨165388,0,7182221,0⟩,⟨170998,0,709,0⟩,⟨176872,0,2269,0⟩,⟨225536,0,5147687,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_179 : Bucket 179 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*179+1) filters [⟨17462,0,3469,0⟩,⟨47433,33477496402900,294932306685804006490300550,15692993532419228334634726885507667700770624900⟩,⟨66123,0,227,0⟩,⟨78926,55704774463885,3878777372590312303345307570,694653536235470585908813440042492936350811710⟩,⟨87397,0,1277,0⟩,⟨120455,0,1160491,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_242 : Bucket 242 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*242+1) filters [⟨25887,0,8369,0⟩,⟨218288,0,3217,0⟩,⟨274439,0,17713,0⟩,⟨283157,0,131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_250 : Bucket 250 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*250+1) filters [⟨8667,0,128399,0⟩,⟨102461,0,929,0⟩,⟨185347,130815093679454,9506993741313383551632457177,30650866104246666930172337390249095688222301473762⟩,⟨215465,0,612817,0⟩,⟨257121,0,18131,0⟩,⟨263919,0,587,0⟩,⟨264407,186614433326413,43531183407172617065960621870,13570344852167412166615212252657779675981477012930⟩,⟨271444,0,2731277,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_342 : Bucket 342 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*342+1) filters [⟨13260,0,82619,0⟩,⟨188360,132941628152425,22091845619771916207905120625,658150415293853916627889098870318898598665066875⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_363 : Bucket 363 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*363+1) filters [⟨15548,0,1525709,0⟩,⟨53486,0,3673,0⟩,⟨78265,0,131,0⟩,⟨79329,0,1933,0⟩,⟨108213,76375101688708,1535041094200051938933955194,12140152268028129880129313668753647317437233935844⟩,⟨150806,0,7247,0⟩,⟨157065,0,1531,0⟩,⟨245707,0,2290493,0⟩,⟨273651,0,29723,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_411 : Bucket 411 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*411+1) filters [⟨61277,43248392931748,492216708204922637573150621,10859646879472810786258124454767200533843622748⟩,⟨90157,0,15305977,0⟩,⟨217583,153566778750846,4065992333777654459453269391,57812192944871705516752956840207441380339183412485802⟩,⟨262068,0,402581,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_437 : Bucket 437 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*437+1) filters [⟨21579,0,4810397,0⟩,⟨72160,0,1213,0⟩,⟨106586,0,15637577,0⟩,⟨133250,0,2549,0⟩,⟨199911,0,2663,0⟩,⟨251863,0,84127,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_616 : Bucket 616 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*616+1) filters [⟨35966,0,11411,0⟩,⟨121656,85862979715975,1084184012603728010212832825,173615218330994746096805978825703275934147725⟩,⟨171571,121092223815109,18329158335610443108212543325,2652324659504363572349278179960483494065004175⟩,⟨207564,0,296279,0⟩,⟨210185,0,999953,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_667 : Bucket 667 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*667+1) filters [⟨15102,10658797927597,142012466576671984726099737,1263924624007613734892000379648495794936499⟩,⟨29620,0,1565897,0⟩,⟨62297,0,120823,0⟩,⟨73700,52016370715766,1503168234688836145632854685,9130171116903976210904043934440658996272595290⟩,⟨87773,0,607,0⟩,⟨218292,0,1733,0⟩,⟨252494,0,38113,0⟩,⟨254386,0,11719703,0⟩,⟨277398,0,463,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_725 : Bucket 725 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*725+1) filters [⟨57121,40315169139340,427713911245641873340238450,347584460758785146151181946718575622547850342090726300⟩,⟨146228,0,56929,0⟩,⟨152531,0,248627,0⟩,⟨239950,169353082980905,5975097232320100402409270468,2605645428815436691041684054267094369281881020⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_748 : Bucket 748 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*748+1) filters [⟨30763,0,643,0⟩,⟨46523,0,2453419,0⟩,⟨148473,0,47939,0⟩,⟨158340,111753993589057,15611193853878629566274469696,8024095710622461040450726069171981863752539029696⟩,⟨162928,0,167,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_779 : Bucket 779 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*779+1) filters [⟨81736,57688062931050,573778035299388101343725148,4137517926100250150658706869233835179942700⟩,⟨88339,0,2131,0⟩,⟨124958,0,2102687,0⟩,⟨148971,0,131,0⟩,⟨176139,124316257475596,4066982071773212092830828470,267688688475613152553702916516508981400234154277083180⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_800 : Bucket 800 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*800+1) filters [⟨31779,0,17827,0⟩,⟨71719,0,1175767,0⟩,⟨109824,0,26161,0⟩,⟨144617,0,13217,0⟩,⟨162634,0,251,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_817 : Bucket 817 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*817+1) filters [⟨684,0,119311,0⟩,⟨22606,0,692273,0⟩,⟨59074,0,51473,0⟩,⟨173376,0,139,0⟩,⟨247351,0,6571,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_848 : Bucket 848 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*848+1) filters [⟨239376,0,179,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_938 : Bucket 938 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*938+1) filters [⟨68620,48430999451019,837700609937309672167374627,207113310066847830101019264755676137560612527⟩,⟨186773,0,3583,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_943 : Bucket 943 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*943+1) filters [⟨19217,0,109001,0⟩,⟨29304,0,14591,0⟩,⟨75375,0,1861,0⟩,⟨110385,0,541,0⟩,⟨186304,0,7841,0⟩,⟨273536,0,9563471,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1009 : Bucket 1009 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1009+1) filters [⟨217940,0,421,0⟩,⟨250092,0,40939,0⟩,⟨251980,0,443,0⟩,⟨272479,0,307,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1078 : Bucket 1078 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1078+1) filters [⟨4901,0,1103,0⟩,⟨7205,5085238914758,14366474900088872458495460,164012868980901279735466273142063366882740⟩,⟨47381,0,523,0⟩,⟨48593,0,87121,0⟩,⟨48800,0,232409,0⟩,⟨98348,0,124231,0⟩,⟨178218,0,587,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1104 : Bucket 1104 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1104+1) filters [⟨44997,0,3826661,0⟩,⟨89301,63027342407486,2206914383861316489888453156,16035676426930014299675040324294324979685936532⟩,⟨149010,0,515401,0⟩,⟨188893,133317853843360,4677276356157629505279225600,18516746213137516683432578111606317874269190400⟩,⟨236151,0,1877,0⟩,⟨274232,193548815722083,13378980024078679124289299129,2499652866603308520767003797176762158055987862434609⟩,⟨279558,0,15858889,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1162 : Bucket 1162 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1162+1) filters [⟨52436,0,6709,0⟩,⟨125849,0,179,0⟩,⟨209768,0,863,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1185 : Bucket 1185 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1185+1) filters [⟨37498,0,241,0⟩,⟨112804,79615405098686,3521451516126518598257421500,377086606193955445274099668935527609292953500⟩,⟨114796,0,6449,0⟩,⟨207078,0,353,0⟩,⟨267959,189121432709668,9412346397409674474956415408,952340893173203741925049908521831024791506576⟩,⟨280179,0,930763,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1254 : Bucket 1254 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1254+1) filters [⟨97399,0,640421,0⟩,⟨173228,0,257,0⟩,⟨247131,174421352487569,6338085042414991361063522372,60802355090357292582612808353368390816745532⟩,⟨263923,0,193,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1262 : Bucket 1262 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1262+1) filters [⟨167111,117944459958784,3660762009202304482800635328,17270663928519398204503322843909490076276224⟩,⟨178428,0,5281,0⟩,⟨258004,0,914533,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1323 : Bucket 1323 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1323+1) filters [⟨35201,0,4060871,0⟩,⟨222498,0,457,0⟩,⟨264301,0,9050663,0⟩,⟨283351,0,12917,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1352 : Bucket 1352 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1352+1) filters [⟨102408,0,31393,0⟩,⟨282188,0,5507,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1357 : Bucket 1357 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1357+1) filters [⟨12554,0,2221,0⟩,⟨92203,65075543743394,2352681329721260471816407425,1480496502325822590045081485002883385037711950⟩,⟨124260,0,167,0⟩,⟨174528,123179270488096,3992929652099750835876740172,19673846466236763739351546772062059175194336⟩,⟨177816,0,1201,0⟩,⟨198024,0,257,0⟩,⟨199866,0,31271,0⟩,⟨255059,0,805471,0⟩,⟨273482,0,557,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1380 : Bucket 1380 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1380+1) filters [⟨10736,7577381565937,71770889244744761810179602,454102569966871327547720327936340273282654⟩,⟨38983,0,79301,0⟩,⟨89762,63352724532553,5016959632121865167609956484,239967736481386965533505443302169680011140924⟩,⟨263361,0,1052899,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1444 : Bucket 1444 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1444+1) filters [⟨20718,0,449,0⟩,⟨82976,0,1553,0⟩,⟨92127,0,1109,0⟩,⟨129373,0,3019,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1446 : Bucket 1446 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1446+1) filters [⟨108877,0,5651,0⟩,⟨109780,0,347,0⟩,⟨139458,98427405454561,12109942680645582202379281640,13343882917313830163589312469873185952418279960⟩,⟨157609,0,479,0⟩,⟨178717,0,6607,0⟩,⟨233882,0,4706749,0⟩,⟨252834,0,402371,0⟩,⟨264255,0,257,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1484 : Bucket 1484 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1484+1) filters [⟨96665,0,12457,0⟩,⟨117443,0,461,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1513 : Bucket 1513 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1513+1) filters [⟨55715,39322879713937,1932861086245908225876463574,56496150134818994665388836048250936748894141722⟩,⟨217591,0,60167,0⟩,⟨226110,0,197273,0⟩,⟨249009,0,547,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1515 : Bucket 1515 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1515+1) filters [⟨25452,0,397,0⟩,⟨88878,0,6221,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1584 : Bucket 1584 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1584+1) filters [⟨1969,1389778321935,689815637184490452053787,9323268211749090024505464077623726422615⟩,⟨13145,0,257,0⟩,⟨202548,0,32059,0⟩,⟨231066,0,853,0⟩,⟨250313,0,167,0⟩,⟨271935,0,659,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1610 : Bucket 1610 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1610+1) filters [⟨206837,0,823,0⟩,⟨221827,156562195860254,13617622873657918290637665163,98138298049922346673846589733367725996306909625514⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1653 : Bucket 1653 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1653+1) filters [⟨25325,0,131,0⟩,⟨85044,0,457,0⟩,⟨193275,0,269,0⟩,⟨269119,0,119047,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1699 : Bucket 1699 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1699+1) filters [⟨1287,0,50503,0⟩,⟨39965,28206780795649,994528103567213357765129442,43621538310331912153965282618705926222643342⟩,⟨66100,46652464348311,777304439203677954040996771,5906726060671860274077706161225544002206044047⟩,⟨113493,0,443,0⟩,⟨116625,82312237124209,8469130475489930570881710674,48129268851928366889149852068114547978001253774878⟩,⟨162722,0,215521,0⟩,⟨177036,0,211,0⟩,⟨193239,0,1493,0⟩,⟨249637,0,439,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1794 : Bucket 1794 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1794+1) filters [⟨54867,0,337,0⟩,⟨73710,0,367,0⟩,⟨132170,93283665825175,1279682692615042337960201975,831436376377965975499029161630816625568213175⟩,⟨217997,0,618857,0⟩,⟨258253,0,36637,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1881 : Bucket 1881 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1881+1) filters [⟨57865,0,27773,0⟩,⟨101622,0,881,0⟩,⟨157608,0,347,0⟩,⟨208963,147482996366162,12084019009522826792991750679,3765649394849803320974621615518485799217084887545993302⟩,⟨282871,0,52457,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1921 : Bucket 1921 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1921+1) filters [⟨3455,0,523,0⟩,⟨14916,10527591808190,61572327377694580049281305,2365370532410948781718003793550786812838393090⟩,⟨110591,78053544511489,7615444763508665276983788339,674658138494449283936547088971550712960073273⟩,⟨121341,0,257,0⟩,⟨180189,0,3301,0⟩,⟨283162,0,193,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1950 : Bucket 1950 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1950+1) filters [⟨51944,0,811,0⟩,⟨59954,0,233,0⟩,⟨83095,0,1097,0⟩,⟨114897,0,137,0⟩,⟨122519,0,7207,0⟩,⟨195134,0,8998433,0⟩,⟨247449,0,419,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_1990 : Bucket 1990 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*1990+1) filters [⟨20469,0,199,0⟩,⟨59064,0,157,0⟩,⟨144094,0,509,0⟩,⟨146400,0,22349,0⟩,⟨157628,0,457,0⟩,⟨180034,127065356387425,20182005992329031993054242125,10728295913313971770641876955174110923684432565375⟩,⟨203146,143377452743618,11420607752915641486795335540,34462007353758264580283607930746027078861015496660⟩,⟨221937,0,541,0⟩,⟨236215,0,709,0⟩,⟨240126,0,2293,0⟩,⟨245617,0,22573,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2047 : Bucket 2047 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2047+1) filters [⟨100830,71164386915808,1332728938184882753401853040,319620363422658505068527520203365679915768160⟩,⟨121170,0,76421,0⟩,⟨246811,0,583139,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2059 : Bucket 2059 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2059+1) filters [⟨13358,0,526943,0⟩,⟨76004,0,81401,0⟩,⟨91797,0,151,0⟩,⟨134077,0,151,0⟩,⟨148613,0,223,0⟩,⟨169552,119667324837061,17900335792073225945426447366,134220783446980435874491155024532951979843255105642⟩,⟨179419,0,7331,0⟩,⟨206420,0,9043,0⟩,⟨266326,0,887,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2090 : Bucket 2090 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2090+1) filters [⟨29199,20608324318765,530878789034230557668450970,7166042079232496003821296016590806742784470⟩,⟨57259,0,13399,0⟩,⟨78434,0,1820387,0⟩,⟨84869,0,167,0⟩,⟨179251,0,6862547,0⟩,⟨205997,0,151,0⟩,⟨229467,0,827,0⟩,⟨266075,0,7873,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2093 : Bucket 2093 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2093+1) filters [⟨194147,0,157,0⟩,⟨200644,0,421,0⟩,⟨251286,0,109279,0⟩,⟨261412,0,3517247,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2111 : Bucket 2111 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2111+1) filters [⟨51586,0,6928973,0⟩,⟨80913,57107276291521,4076551256795088531685029881,1055751351085376588802381370155678231754961267⟩,⟨86842,0,16948933,0⟩,⟨107303,0,1409,0⟩,⟨153781,0,139,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2180 : Bucket 2180 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2180+1) filters [⟨43510,0,7079053,0⟩,⟨80133,0,3089,0⟩,⟨92733,0,104123,0⟩,⟨155751,0,131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2185 : Bucket 2185 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2185+1) filters [⟨35190,0,9473,0⟩,⟨162302,114550392663255,4686354449751994354020908215,115849247723942590759350735837129101695492387515⟩,⟨222545,0,307823,0⟩,⟨283184,199867060702768,10512326829990312906119727398,9817785875254506052268075482145246804350528974416⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2320 : Bucket 2320 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2320+1) filters [⟨30851,0,25153,0⟩,⟨101801,0,4271,0⟩,⟨229916,0,389,0⟩,⟨244592,0,6840983,0⟩,⟨269574,0,277,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2364 : Bucket 2364 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2364+1) filters [⟨43470,0,26141,0⟩,⟨104023,73417975168357,6737748847276782910704641687,80747763933504552755672345409186704057059685909⟩,⟨108300,76436616398689,7303195408100338765206230508,4418402685748055450568747626575993858325178324⟩,⟨131085,92517921152749,10699457168032758630046280828,1400696521528704756113219912734296770157686084⟩,⟨141975,0,21977,0⟩,⟨188053,0,19456693,0⟩,⟨200504,0,15573659,0⟩,⟨267180,0,1847,0⟩,⟨268825,0,1918979,0⟩,⟨269881,0,156229,0⟩,⟨274260,0,2531,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2496 : Bucket 2496 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2496+1) filters [⟨272691,0,983,0⟩,⟨277711,0,10889693,0⟩,⟨281128,198415984646882,21871612757439642440815029257,121359560919510316119502953020439977942884673942254⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2530 : Bucket 2530 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2530+1) filters [⟨42256,0,181,0⟩,⟨62994,0,193,0⟩,⟨65433,46181752222789,2665942797958799746331938838,32234115537389458162325775532188394058803038554⟩,⟨110952,0,457241,0⟩,⟨117660,0,2473,0⟩,⟨262906,185555177445458,19128179931563928560669259820,4773852644796394849782835677299154772529193980⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2548 : Bucket 2548 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2548+1) filters [⟨197693,0,83311,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2596 : Bucket 2596 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2596+1) filters [⟨264093,0,7027,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2617 : Bucket 2617 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2617+1) filters [⟨66463,0,419,0⟩,⟨86681,0,167,0⟩,⟨165027,0,163,0⟩,⟨182497,128803739061817,20738003995380674305786829994,21142013383572180746618596003914915420667438662⟩,⟨235274,0,631,0⟩,⟨244348,0,30677,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2668 : Bucket 2668 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2668+1) filters [⟨70416,49698685148113,3087449131814034907683926135,21926117783692997835569263567182830121058924565⟩,⟨255463,180302029489768,8554953115296970757435623671,61699016355112981346809537208023229509135128⟩,⟨274845,193981548855277,47036051620365078004818921350,509389880535786940853653834942928486970262090908650⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2686 : Bucket 2686 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2686+1) filters [⟨34214,0,3533,0⟩,⟨85868,60604471582202,2040501097643233735810551796,322143393496403791906463701658110519396761716⟩,⟨128309,0,12821491,0⟩,⟨203636,0,775267,0⟩,⟨209642,0,8431,0⟩,⟨226848,0,151,0⟩,⟨257853,0,5849,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2691 : Bucket 2691 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2691+1) filters [⟨87869,0,211,0⟩,⟨166310,0,467,0⟩,⟨198922,0,223,0⟩,⟨203548,0,48497,0⟩,⟨231969,163720324652977,33505430880595071838235820300,78964060708180819105983632493174356855409899700⟩,⟨247567,0,743,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2755 : Bucket 2755 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2755+1) filters [⟨16919,11941325041466,79219579858845262456613765,60230976547127830411549734146463157054976710⟩,⟨40119,28315530452665,1002211581019720409248112945,46581460381446826916891178741942666822471150395⟩,⟨144018,0,2834639,0⟩,⟨261443,0,509,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2757 : Bucket 2757 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2757+1) filters [⟨63700,0,117053,0⟩,⟨75934,0,3789593,0⟩,⟨131791,0,10993,0⟩,⟨240288,0,7177,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2801 : Bucket 2801 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2801+1) filters [⟨14408,0,1097,0⟩,⟨69069,0,26573,0⟩,⟨111849,0,11593,0⟩,⟨223051,157426142681811,8851067999883383670713575317,30130326968179224109037465840964292032834498498741⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2852 : Bucket 2852 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2852+1) filters [⟨16519,0,373,0⟩,⟨56136,0,11443,0⟩,⟨218619,0,1543,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_2910 : Bucket 2910 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*2910+1) filters [⟨35341,0,4871,0⟩,⟨37577,0,2711,0⟩,⟨95819,0,523,0⟩,⟨130073,0,9767,0⟩,⟨173679,0,1360159,0⟩,⟨212398,149907424172690,12484575456716962387665240056,1280454413092511549728304580985531547201632557160⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3002 : Bucket 3002 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3002+1) filters [⟨3328,2349018722235,1970674627644276773109245,81311047779601256443048318794510047742285⟩,⟨11755,8296666523965,86043344262343548637817375,18271577744483852192171294137015874228970125⟩,⟨15418,0,408283,0⟩,⟨37318,0,577,0⟩,⟨72189,0,269,0⟩,⟨268430,0,21467227,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3010 : Bucket 3010 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3010+1) filters [⟨229535,162002462419981,32805997287671533228605339923,39089267980896682402983094468207316072321653433⟩,⟨260237,0,313,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3033 : Bucket 3033 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3033+1) filters [⟨72108,0,157,0⟩,⟨137745,97218484619258,5250796528702627399974746159,20789139623397689672114584906068747811074550756654⟩,⟨146993,103745581672827,3843980613083188265817033432,332994663877217915233618169999992375810976424⟩,⟨153292,0,1489,0⟩,⟨169706,119776069927333,17932883659046586033909264381,3104865506842537511871760700306572144471086448623⟩,⟨190501,0,1481,0⟩,⟨195325,0,51929,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3105 : Bucket 3105 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3105+1) filters [⟨28999,20467223902950,72225388671270544540206855,813039260776635047047910044959311337370050⟩,⟨62715,44263461387602,1088474452228696387249340561,7369032272557737306573338178141552854481285428087326⟩,⟨103713,0,67589,0⟩,⟨175344,0,17659,0⟩,⟨198442,140057503536133,24520130370967244838045870765,4103902754135110099021395848311297546040383935⟩,⟨231663,163504377586369,33417101862382243439220352500,6529291716695143809596272953887156298554647500⟩,⟨256778,181230160728711,11730132556340684047924807791,3861156384670727819544759817095075687437171331267⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3128 : Bucket 3128 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3128+1) filters [⟨90048,63554676310948,1062946547628719310682494774,718112028679127579233175463090159454824642804⟩,⟨103963,0,743,0⟩,⟨115831,81751923643574,3712987233013670284149950032,380947530197429451390367739145224610020309552⟩,⟨121015,85410711611317,9118737072439365432461911686,977441467053688184382180714951073759489497066⟩,⟨144635,102081346603239,3721643330117974534641222165,26192919957412919272114425935414750007586366485⟩,⟨144994,102334723316283,3740141284364253240922930488,319593180121842621165500508512452031881165896⟩,⟨164868,116361488762065,16924995083655107748795666230,112089404139665260647481352180610690324754344890⟩,⟨179964,0,352381,0⟩,⟨208430,0,211,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3192 : Bucket 3192 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3192+1) filters [⟨95980,0,397,0⟩,⟨101059,0,255413,0⟩,⟨148135,0,193,0⟩,⟨248317,0,137,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3263 : Bucket 3263 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3263+1) filters [⟨82677,0,16127,0⟩,⟨103618,0,4027,0⟩,⟨142361,0,427591,0⟩,⟨154737,109211191322690,6626157950067223873091365025,44225374662915687803032470296463562306155587564498350⟩,⟨183908,0,1831,0⟩,⟨281874,0,163,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3358 : Bucket 3358 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3358+1) filters [⟨21157,0,2731,0⟩,⟨37162,0,71081,0⟩,⟨105575,74513408405440,1461117903209371919489237570,5103960382359682751858774074147354802314233920⟩,⟨137274,0,538297,0⟩,⟨159887,112845987900832,3351109732977445610443170122,74633517155055819500804050710330835907749173344⟩,⟨243366,0,167,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3422 : Bucket 3422 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3422+1) filters [⟨19342,13651478554897,232953583418502206035397594,16902554908841559720063284590382595554632982⟩,⟨31742,0,2879,0⟩,⟨63073,0,32189,0⟩,⟨72992,0,14870083,0⟩,⟨216067,0,6577,0⟩,⟨255397,0,12619,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3427 : Bucket 3427 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3427+1) filters [⟨82995,58576793360905,4289050900557646620026370485,204759661377837747742579163065447796390917655⟩,⟨159753,112751416591634,7062712190788886613877081003,9142586369966214100597745534369106169086079923974⟩,⟨179255,0,6991,0⟩,⟨195085,137688202177347,6770728935296284865954950669,3585468069349816120497736592870615274894017492163092157⟩,⟨202973,0,761,0⟩,⟨236623,0,79987,0⟩,⟨279427,0,12041,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3439 : Bucket 3439 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3439+1) filters [⟨32557,22978424523606,91035860963262826653719488,1160982666347339647312473324732770496687168⟩,⟨133209,94017067758436,2326107639445786517166659682,46557727244250984460615486132740232358669603556⟩,⟨195097,0,26459,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3447 : Bucket 3447 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3447+1) filters [⟨61328,0,1303,0⟩,⟨112004,0,587,0⟩,⟨124927,88171759186057,9717823897454945678149556756,646912409516669175592771116988986441107793836⟩,⟨277167,0,42379,0⟩,⟨279334,0,8923,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3485 : Bucket 3485 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3485+1) filters [⟨31226,0,30089,0⟩,⟨93058,0,137,0⟩,⟨148425,0,13577,0⟩,⟨153082,0,1901,0⟩,⟨272637,0,1601,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3669 : Bucket 3669 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3669+1) filters [⟨63084,0,7091069,0⟩,⟨85900,60627111438350,2042025911865555709726892000,16378403121557136215653005088488940864800148000⟩,⟨134642,0,20858689,0⟩,⟨226015,0,211,0⟩,⟨229571,0,227,0⟩,⟨233253,0,2953,0⟩,⟨237060,0,1031,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3698 : Bucket 3698 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3698+1) filters [⟨17207,0,49369,0⟩,⟨55896,0,199,0⟩,⟨201052,0,4261,0⟩,⟨218686,0,359,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3700 : Bucket 3700 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3700+1) filters [⟨66693,47071106124590,1230938350995738600340228695,3552136526880626778690311953966487216480151006570⟩,⟨80399,0,4198321,0⟩,⟨186343,0,69499,0⟩,⟨271315,0,23143903,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3746 : Bucket 3746 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3746+1) filters [⟨73397,0,467,0⟩,⟨104654,0,2003,0⟩,⟨114520,80826674298553,8166189097705379291901758799,188545413410008566297852114708786139307128802109⟩,⟨148952,0,20639,0⟩,⟨157459,0,599,0⟩,⟨180416,0,116443,0⟩,⟨190466,134428200339890,10039411692567422197296813120,12625321333165215302238413901406905244206736320⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3795 : Bucket 3795 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3795+1) filters [⟨49747,0,24683,0⟩,⟨69693,0,421,0⟩,⟨110356,0,1189579,0⟩,⟨152390,0,2437,0⟩,⟨198158,0,181,0⟩,⟨246056,0,179,0⟩,⟨278612,196640302645335,13809788794445854431269368195,332832739849094406735769799671243232165341737135⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3838 : Bucket 3838 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3838+1) filters [⟨93848,0,349,0⟩,⟨130945,0,2927,0⟩,⟨132028,0,523,0⟩,⟨133017,0,151,0⟩,⟨138948,0,11779,0⟩,⟨188358,0,2529607,0⟩,⟨279295,0,21481,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3859 : Bucket 3859 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3859+1) filters [⟨16673,0,1229,0⟩,⟨40808,0,18679,0⟩,⟨55655,0,571,0⟩,⟨86865,0,163,0⟩,⟨149156,0,547,0⟩,⟨168285,0,1301,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3864 : Bucket 3864 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3864+1) filters [⟨63232,44628394356005,414936163082267653172782211,64349823147138656686101360111797318961736645⟩,⟨81292,0,173,0⟩,⟨94304,0,311,0⟩,⟨157932,0,683,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3922 : Bucket 3922 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3922+1) filters [⟨55254,38997647121891,543148743229794364647894030,44375290733546561719507963159325864690099370⟩,⟨87418,0,2029,0⟩,⟨148289,0,131,0⟩,⟨169621,119716127736662,7962195133478087305438510209,333545320198266959913488692962013805162427530807082⟩,⟨277869,0,9643,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_3933 : Bucket 3933 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*3933+1) filters [⟨278250,0,179,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4002 : Bucket 4002 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4002+1) filters [⟨104557,0,313,0⟩,⟨221296,0,277,0⟩,⟨253724,0,229,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4106 : Bucket 4106 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4106+1) filters [⟨33906,0,233,0⟩,⟨65278,0,547,0⟩,⟨130116,0,1493,0⟩,⟨232394,0,1181,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4112 : Bucket 4112 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4112+1) filters [⟨44691,0,1951,0⟩,⟨129157,0,14787061,0⟩,⟨237760,167807603081667,10056925590004937919208167950,7336707422386250577250195283088592666554235987194427050⟩,⟨266301,0,2273,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4135 : Bucket 4135 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4135+1) filters [⟨10258,0,491,0⟩,⟨33052,0,7457,0⟩,⟨37911,26757234654698,397749781314735242897265020,301666884569999031532783326012709733884360780⟩,⟨129064,91091628872245,10372106063248432635972022475,940087975956295152448739908440059029757953025⟩,⟨214641,0,179,0⟩,⟨252044,0,1181,0⟩,⟨257361,0,823,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4183 : Bucket 4183 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4183+1) filters [⟨45889,0,70879,0⟩,⟨133488,94214023129048,2335863724779061443068249874,241501644560132123272038787211847675734210951304⟩,⟨167654,118327863735902,7778601853501099236813197504,7395631414701484515940358396161016069189332424512⟩,⟨175407,123799812639049,19157992011829421860768526903,117200313924604379920064831999991223318228201109⟩,⟨215131,151836404697436,6066919418800786323257287770,13232988388080133979919346856970968132266122142380⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4244 : Bucket 4244 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4244+1) filters [⟨86811,0,149,0⟩,⟨189712,133896066398641,22410195746286465418353966278,41655908860470767595301327290090864740694776266538⟩,⟨238658,168441405107977,35465633693436856794070800759,744435202294549568447610012873054494002355109717⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4278 : Bucket 4278 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4278+1) filters [⟨83661,0,120427,0⟩,⟨125449,0,619,0⟩,⟨164389,116023481928903,4807660128180770049927646469,2342091172842135277135852949787726006359716993079589⟩,⟨214846,0,197,0⟩,⟨245419,0,181,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4321 : Bucket 4321 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4321+1) filters [⟨73665,0,21059,0⟩,⟨165941,0,1237,0⟩,⟨171467,121019028543506,8136447372007612341922425900,1324374366836428570010302977527911164878159100⟩,⟨186205,0,467,0⟩,⟨210649,0,15881,0⟩,⟨251357,0,337,0⟩,⟨276176,0,131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4344 : Bucket 4344 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4344+1) filters [⟨129609,0,4049039,0⟩,⟨136973,0,2099,0⟩,⟨144886,0,122327,0⟩,⟨209349,147755566435933,27289634266004115519231571515,4818473465719421224829364805837171205139583185⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4365 : Bucket 4365 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4365+1) filters [⟨1394,984106989685,1210583208932606764613660,1327079107499628109629081862923755279206820⟩,⟨51962,0,3109411,0⟩,⟨71112,50190005819775,899655958638895656927956655,1387348593901279530403619294503555726310873475⟩,⟨111586,0,122743,0⟩,⟨113560,0,149,0⟩,⟨151894,107204706747685,14366061436071315012399573935,48105317214363159924578580594609924818434998845⟩,⟨206115,0,1824349,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4439 : Bucket 4439 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4439+1) filters [⟨18161,12818003444070,28327795222778631121318983,199708177200577036978786081719011371889730⟩,⟨101871,71899242020426,2871945001728701342220224443,481728275843763537663670267731630143066340349358⟩,⟨146767,0,463,0⟩,⟨154385,0,163,0⟩,⟨209837,148099994668081,27417010525856877746519824445,12567120953788246663794977052226527207713613455⟩,⟨223342,0,1613,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4505 : Bucket 4505 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4505+1) filters [⟨74288,0,178799,0⟩,⟨141377,0,733,0⟩,⟨209727,0,233,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4549 : Bucket 4549 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4549+1) filters [⟨98813,0,10651,0⟩,⟨121027,0,281,0⟩,⟨149788,105718334383117,13970457780925566882886759352,3693123977359776982066784294306807435346826195784⟩,⟨167355,118116854489090,7750884063553693263661639305,35914037455985088874105433239912258628824234777370190⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4600 : Bucket 4600 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4600+1) filters [⟨7981,0,54419,0⟩,⟨12897,9102761665453,103575337422541741208551191,9725204917219396098620416806998809592726613⟩,⟨70658,0,2461339,0⟩,⟨196992,0,1668361,0⟩,⟨209092,147574194021075,7777908121774812525707573325,77690096677873248283707848274759680104461414525⟩,⟨247319,0,34739,0⟩,⟨257208,181533731416129,41193119552328894801033665028,26764409732077269714997120449222840462484009206204⟩,⟨272013,0,367,0⟩,⟨281804,0,409,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4658 : Bucket 4658 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4658+1) filters [⟨31913,0,1293917,0⟩,⟨97119,0,6863,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4669 : Bucket 4669 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4669+1) filters [⟨67242,47458635899223,804400757648173306454274129,34549065220224780613970115660077967261456249⟩,⟨128922,0,1673953,0⟩,⟨145674,0,307,0⟩,⟨191678,0,2659,0⟩,⟨196913,138978445807657,24143760498889677970378474644,23797324581309540016995725878849318270477402217772⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4715 : Bucket 4715 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4715+1) filters [⟨2495,0,2339,0⟩,⟨30205,0,347,0⟩,⟨174483,0,211,0⟩,⟨235663,166327606114489,34581090694720582016946118659,9979355705660323457488855375543640243802986793⟩,⟨279082,196972072698494,21554443012855806057192906408,18319864608987642743542881161573914054427245944⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4750 : Bucket 4750 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4750+1) filters [⟨16744,0,121367,0⟩,⟨56318,0,1280023,0⟩,⟨130939,92415009465325,10675667468095044348215927975,1336832038202650452278485937384206472189190725⟩,⟨165941,117118886094760,3609693021072874271565557636,2943467821276751231662247976859702830521416112840⟩,⟨172017,0,181,0⟩,⟨266537,0,131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4758 : Bucket 4758 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4758+1) filters [⟨17227,0,1667,0⟩,⟨102320,0,283,0⟩,⟨153537,108364332923032,3090218065750870517336654889,13394776771271343234687547528453620168594792⟩,⟨251547,0,57241,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4781 : Bucket 4781 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4781+1) filters [⟨138697,0,1171,0⟩,⟨176703,0,9337,0⟩,⟨195610,0,1303787,0⟩,⟨199077,0,989119,0⟩,⟨232035,163767022840513,33524547212556219525321602078,316428558185925461366473318724211714971124304466⟩,⟨275719,194598522374258,21038102727913467308933767543,170311509577671583747248558981492778850835697300412726⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4802 : Bucket 4802 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4802+1) filters [⟨15235,0,587,0⟩,⟨92268,65121611608875,1514580106620350332021728339,61644935908659187874879442418021444105797375⟩,⟨164727,0,2083,0⟩,⟨177949,0,4013,0⟩,⟨197254,0,1259,0⟩,⟨256596,181101802419725,6832888091598383879345754385,5042602022666891364173776709381361503714038775⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4819 : Bucket 4819 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4819+1) filters [⟨13247,0,1063,0⟩,⟨58824,0,696719,0⟩,⟨62428,0,19441,0⟩,⟨101991,0,613,0⟩,⟨108101,0,181,0⟩,⟨201215,142014740009690,11204547988899772309257190580,1853760779548672484527847304862584341550386740⟩,⟨268847,189748371922202,20002469248403308206120647745,412450027328094178405730992705639537613014219830⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4848 : Bucket 4848 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4848+1) filters [⟨164824,0,1321,0⟩,⟨199045,140483188791039,7048402261749397285822258302,6094570367644981378973498300827674029883236922⟩,⟨222824,0,1487,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4853 : Bucket 4853 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4853+1) filters [⟨41396,0,80803,0⟩,⟨108267,0,261013,0⟩,⟨132966,0,2593,0⟩,⟨175794,124072988637783,5497895181968243578195316798,15849529555527557295434103006381151485776963706⟩,⟨196606,0,1709,0⟩,⟨198498,0,397,0⟩,⟨278778,196757521830325,48391902996013327209637365075,7950428209974434444121007745450812695041108025⟩,⟨279227,197074419167809,48547908362911407156231851760,4500528078526150533880836990389395188001115450640⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_4940 : Bucket 4940 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*4940+1) filters [⟨6728,0,1399,0⟩,⟨41928,29592416690947,46580379021812885950955694,975860194845359440403981845624178467897183538977482⟩,⟨164025,0,26423,0⟩,⟨229569,162026566585885,32815760349512620026732809370,14967425316832881146254151818996452154958295510⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5011 : Bucket 5011 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5011+1) filters [⟨37937,0,239,0⟩,⟨80257,56644443024625,4010741156962428160468853625,503217430678843040556121728919665740258485875⟩,⟨120342,84935823365487,2576462175276060603117522261,198044712285524302218647986414906743952117461⟩,⟨156861,0,72229,0⟩,⟨193104,0,75169,0⟩,⟨251801,0,11717,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5080 : Bucket 5080 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5080+1) filters [⟨63256,0,9781,0⟩,⟨272846,0,681773,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5106 : Bucket 5106 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5106+1) filters [⟨47317,0,157,0⟩,⟨163905,0,306209,0⟩,⟨243257,0,191,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5187 : Bucket 5187 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5187+1) filters [⟨211565,0,257,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5256 : Bucket 5256 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5256+1) filters [⟨100758,0,223,0⟩,⟨271413,191559439840861,45868773740180364181457425613,143704787456066655864145966570707004387215309023⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5285 : Bucket 5285 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5285+1) filters [⟨15611,0,3851,0⟩,⟨100486,0,229,0⟩,⟨273065,192725397806763,13265385342776610336195571579,277912666613040374800206195741647938744920217239⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5417 : Bucket 5417 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5417+1) filters [⟨61676,0,4099,0⟩,⟨71440,50421561794605,3177917367258912813783467040,116916675278181118681773508322929297065276419040⟩,⟨76299,0,193,0⟩,⟨119488,84333105828975,2540025978128878924733296250,3612969902958958145909294172872984380206269373814578750⟩,⟨173702,0,13399,0⟩,⟨192457,0,283,0⟩,⟨217855,0,15013,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5423 : Bucket 5423 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5423+1) filters [⟨7869,0,191,0⟩,⟨194872,0,6421,0⟩,⟨226242,159678447734989,31871508338819357454185758025,469198146654227981283785770529483993878216969475⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5446 : Bucket 5446 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5446+1) filters [⟨46041,0,4957,0⟩,⟨92703,0,349,0⟩,⟨113732,0,1171,0⟩,⟨148319,0,2711,0⟩,⟨199379,0,227,0⟩,⟨214911,0,8521,0⟩,⟨224174,0,353,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5448 : Bucket 5448 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5448+1) filters [⟨3176,2241875668034,2792225839399365782079753,966454099061944514425644401530367554274574⟩,⟨82393,0,15931259,0⟩,⟨93986,66334185727993,5500280245244771432181362450,14154612237093318041137702205664500969653267550⟩,⟨162485,0,4673,0⟩,⟨211787,149476331057509,27928966933017387621040575975,17512948333433537670911443193415617813517651525⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5486 : Bucket 5486 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5486+1) filters [⟨111059,0,93287,0⟩,⟨125862,0,461,0⟩,⟨126639,0,227081,0⟩,⟨254440,0,907,0⟩,⟨254693,0,571,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5517 : Bucket 5517 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5517+1) filters [⟨6083,0,310547,0⟩,⟨24740,17461421126607,108893295628810136216019477,127367401944784383499506143725144079839177749⟩,⟨57068,0,13221379,0⟩,⟨128226,0,1027487,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5586 : Bucket 5586 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5586+1) filters [⟨35911,0,3304331,0⟩,⟨162821,0,1273159,0⟩,⟨163986,0,15017,0⟩,⟨261708,0,283,0⟩,⟨270356,0,509,0⟩,⟨276399,195078500813197,47569526849405433295209425985,16657226608004297838421098806548527617753946315⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5607 : Bucket 5607 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5607+1) filters [⟨69266,0,2307611,0⟩,⟨150604,106294313633509,14123101388523365318144595503,7978906533415593088106080542275184989055714749⟩,⟨154965,0,463,0⟩,⟨276977,0,4819813,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5612 : Bucket 5612 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5612+1) filters [⟨92842,0,19259,0⟩,⟨109038,0,487,0⟩,⟨123759,0,4057,0⟩,⟨182716,128958472712161,20787859605316337620482014006,53259500001012812097718147807704955466462812964282⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5655 : Bucket 5655 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5655+1) filters [⟨26055,0,911,0⟩,⟨73308,0,14737,0⟩,⟨151634,107021274564206,6363085116303874176774101307,57332167502886481226547722752155086387391338586⟩,⟨182121,128538533200899,5900769470513662362456120340,1288040579608217534970557879930635076357000682060⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5670 : Bucket 5670 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5670+1) filters [⟨103428,0,6911,0⟩,⟨113554,80144993414306,3568455538543893250573000303,35042825905759189936916616150180074993270168678⟩,⟨166255,0,32191,0⟩,⟨263790,0,157,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5854 : Bucket 5854 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5854+1) filters [] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5860 : Bucket 5860 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5860+1) filters [⟨63734,44982809444676,171479080130127250037417328,3932823026908447007136476727121327730599293648⟩,⟨108073,76276597967389,7272649246848288385961336235,11313778367583581363524285024252773176292253665⟩,⟨125785,0,1609,0⟩,⟨231096,163104351083858,14779460745825620457078233711,5520261071386418228041611727014868584820460278⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5883 : Bucket 5883 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5883+1) filters [⟨97000,0,1637,0⟩,⟨119908,0,480989,0⟩,⟨149883,0,643,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5923 : Bucket 5923 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5923+1) filters [⟨130580,0,1327,0⟩,⟨204205,0,892597,0⟩,⟨231904,0,2029,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5931 : Bucket 5931 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5931+1) filters [⟨7650,0,640777,0⟩,⟨124845,88114023178275,2772886100236191861845384450,4305782501934522706352729808192710237610702888403624950⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_5992 : Bucket 5992 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*5992+1) filters [⟨58562,0,211,0⟩,⟨123962,87490818671258,4252579639870438880667608055,163249651294849874415644276542062250151756220471717870⟩,⟨204071,0,21149,0⟩,⟨228908,0,11833,0⟩,⟨274021,0,1493,0⟩,⟨282643,0,537403,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6026 : Bucket 6026 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6026+1) filters [⟨1583,0,84713,0⟩,⟨123026,0,613,0⟩,⟨129422,91344405114146,4635444636476143055200057945,86371649307958453929238092294366441328827022594590830⟩,⟨163074,0,37783,0⟩,⟨226366,0,1009,0⟩,⟨256087,180742626166285,40834871141856633218855863620,104915255288382034728837450888614057181283828860⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6049 : Bucket 6049 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6049+1) filters [⟨5061,0,211,0⟩,⟨9258,0,269,0⟩,⟨46373,0,1464901,0⟩,⟨58099,0,179,0⟩,⟨65522,0,20749,0⟩,⟨89369,0,1125401,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6061 : Bucket 6061 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6061+1) filters [] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6092 : Bucket 6092 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6092+1) filters [⟨58775,41482835958565,2151032098956475263322477970,254754252910972958618691597682500080829074270⟩,⟨205621,145124498364307,3097223533160405628224438196,2779717561729256824078945778781207620870037074796⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6107 : Bucket 6107 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6107+1) filters [⟨34719,0,19157,0⟩,⟨54800,0,131,0⟩,⟨75023,0,1009,0⟩,⟨177718,0,563,0⟩,⟨282967,0,757,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6113 : Bucket 6113 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6113+1) filters [⟨46726,0,3137,0⟩,⟨52765,37241070984941,288936951688590763898765526,66469034754051464380232080348793024316177611082⟩,⟨100968,0,139,0⟩,⟨162071,0,307,0⟩,⟨215827,0,17991569,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6182 : Bucket 6182 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6182+1) filters [⟨271675,0,281,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6187 : Bucket 6187 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6187+1) filters [⟨45073,0,2011,0⟩,⟨65782,0,16661,0⟩,⟨95207,0,769,0⟩,⟨124223,87675039342073,9608640654542472769088813825,11200212510827193247730133804767127732681053675⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6253 : Bucket 6253 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6253+1) filters [⟨7798,5504057457446,16830360274920567582923753,178786071066512890614656472837052944519418⟩,⟨34595,0,743,0⟩,⟨104368,73661687481565,6782555253289613647314978105,2455605097412792988723891729686755540056298515⟩,⟨120768,85236556823965,9081588274006182773464561325,3512012129598571944185889125008232768163208882175⟩,⟨138042,0,2591,0⟩,⟨243134,171600609382022,16359316189044993315365141424,27791440063725349360019567300739421160066243938512⟩,⟨257516,0,50423,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6322 : Bucket 6322 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6322+1) filters [⟨28411,0,2777,0⟩,⟨35156,24812919560522,342044987287161455036908627,300529441697052757802104881673103349606772814⟩,⟨119481,0,8237,0⟩,⟨176239,0,401,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6368 : Bucket 6368 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6368+1) filters [⟨33324,0,1783,0⟩,⟨91565,64625532167197,5220574259866703097089918340,8601564026988617666902711623033814649913062460⟩,⟨253151,0,263,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6463 : Bucket 6463 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6463+1) filters [⟨254465,0,305533,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6498 : Bucket 6498 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6498+1) filters [⟨212949,0,444569,0⟩,⟨238599,168399889339504,7462769139356987660636456808,2500891699495568198894237614228166015958649584⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6506 : Bucket 6506 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6506+1) filters [⟨170183,0,5081,0⟩,⟨200793,0,24499,0⟩,⟨236030,0,54469,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6550 : Bucket 6550 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6550+1) filters [⟨86463,61024628682110,2068891836549607017583415520,14066517670871384217615181023384326857250998560⟩,⟨149217,0,29201,0⟩,⟨201609,0,2273,0⟩,⟨214975,151726434104701,28776138507660066760413114810,14386302409716345478085416211988313588942724790⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6601 : Bucket 6601 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6601+1) filters [⟨1588,0,1153,0⟩,⟨20074,14168290011877,250925552325802789984566527,8656877902067233759975594276848017435676269⟩,⟨33392,0,811,0⟩,⟨54247,38287071111745,1832374767894734900889036960,66999231204872671245419885859620784091678560⟩,⟨105538,74487474980101,6935479911138891101484782741,46822619827371139363664285299561970817544099607⟩,⟨115187,0,5519,0⟩,⟨246602,0,629963,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6619 : Bucket 6619 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6619+1) filters [⟨84270,59476846642670,1965275159197543662411546775,574510504292709284775578894111070444202384322311850⟩,⟨100532,0,1163,0⟩,⟨130314,0,461,0⟩,⟨132866,0,5119,0⟩,⟨152072,0,199,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6688 : Bucket 6688 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6688+1) filters [⟨17838,12590160232105,198140168337585207350305350,2981066679004624955670707542633127905876650⟩,⟨200207,0,2909,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6728 : Bucket 6728 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6728+1) filters [⟨68358,48246406312105,2909644652540858329003896165,91948833275364511907320699459822673646557415⟩,⟨119442,0,457,0⟩,⟨146345,0,1489,0⟩,⟨151243,0,139,0⟩,⟨191827,135388939411910,10183424952823107331449415216,3730238761951885766815679373536281374212426319440⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6757 : Bucket 6757 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6757+1) filters [⟨12413,0,37783,0⟩,⟨79237,0,683,0⟩,⟨262784,0,239,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6759 : Bucket 6759 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6759+1) filters [⟨39822,28106135382784,207882854251388401275540617,7478763066045807194370328700565743978730752⟩,⟨101848,0,223,0⟩,⟨228560,0,24007813,0⟩,⟨228997,0,908861,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_6854 : Bucket 6854 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*6854+1) filters [⟨50445,0,317,0⟩,⟨104100,73472570648569,6747773297136130225897407800,1088228869396112097998203093340926949518752200⟩,⟨139725,98616151156069,12156431586045712841528151399,124719290177338410286897094837868534083669756613⟩,⟨154040,0,4597,0⟩,⟨175171,0,27793,0⟩,⟨198666,140215808101826,10922484912026578529303518480,13108144051899731217187574346036219627117765687920⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7004 : Bucket 7004 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7004+1) filters [⟨191682,0,353,0⟩,⟨264029,0,271,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7033 : Bucket 7033 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7033+1) filters [⟨16291,0,11369,0⟩,⟨89047,0,13309,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7165 : Bucket 7165 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7165+1) filters [⟨59853,0,227,0⟩,⟨70349,0,2027,0⟩,⟨163936,0,229,0⟩,⟨258458,0,467,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7194 : Bucket 7194 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7194+1) filters [⟨110843,0,9157,0⟩,⟨139167,0,25219,0⟩,⟨147395,0,48337,0⟩,⟨187401,0,353,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7265 : Bucket 7265 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7265+1) filters [⟨44650,0,3319,0⟩,⟨69268,0,123887,0⟩,⟨119840,0,263,0⟩,⟨128031,0,619,0⟩,⟨144717,102139451347762,1064537502206208130055445375,3824078991496158864707926535246074748705757750⟩,⟨147039,103778283458307,3846404327697294905990273482,3406943591579177498004346161413952528136630254⟩,⟨157039,0,527591,0⟩,⟨178943,0,1373419,0⟩,⟨193625,136657970237887,2746382474932099970760677574,140212666896053400014229680710929549547516421625293922⟩,⟨209512,0,63781,0⟩,⟨255356,0,571,0⟩,⟨273631,0,1229,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7337 : Bucket 7337 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7337+1) filters [⟨17441,0,14011,0⟩,⟨39453,0,55933,0⟩,⟨78546,0,149,0⟩,⟨222108,156760840313534,13652200586558346860613522393,105059003107058399261963658742053422838807565314⟩,⟨250684,176929344357950,17391107163852075031469201920,17154259323987337369180036709463301994555532800⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7355 : Bucket 7355 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7355+1) filters [⟨185534,130947471113006,9526244550495169513658731292,101373019253170986757841330334865388789748406396⟩,⟨188518,0,8573,0⟩,⟨206303,0,653,0⟩,⟨279543,0,313,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7360 : Bucket 7360 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7360+1) filters [⟨89272,0,3564643,0⟩,⟨153754,108517633116988,3098967551924420617233775691,1008112695412863509911520889074466292570405800370357028⟩,⟨181704,0,139,0⟩,⟨183044,129190067448625,20862591909225216841284060375,43164263089333425501587691192781027191029491125⟩,⟨244534,172588769635468,7838653527443154022178674805,17424556617054373533358587046896608047904720097416757620⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7418 : Bucket 7418 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7418+1) filters [⟨69149,0,540713,0⟩,⟨69469,0,167,0⟩,⟨93831,66224898810255,1566334722295831673134475225,200167035588297105272098184055842408666357752823025⟩,⟨130824,0,367,0⟩,⟨140873,0,163,0⟩,⟨167796,0,26993,0⟩,⟨177236,125090873048233,19559658149961306356100795500,704158017160572216607404637862609300910762204500⟩,⟨208652,0,307,0⟩,⟨225360,0,277,0⟩,⟨243002,0,421,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7424 : Bucket 7424 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7424+1) filters [⟨10085,0,34519,0⟩,⟨13009,0,23773,0⟩,⟨82432,0,24527,0⟩,⟨102914,0,8933,0⟩,⟨138418,0,12043,0⟩,⟨183246,0,5581,0⟩,⟨243497,171856874449262,16408214053038384840799125195,5422025844425706067441218940087945748137320429839130⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7429 : Bucket 7429 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7429+1) filters [⟨30793,0,787,0⟩,⟨99353,0,211,0⟩,⟨202451,0,193,0⟩,⟨235269,0,21563,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7441 : Bucket 7441 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7441+1) filters [⟨21637,0,1193,0⟩,⟨21735,0,1213,0⟩,⟨42312,0,239,0⟩,⟨56264,39710685665198,876076975555605802511775073,196986119509035631536054449380134651196845568946⟩,⟨65749,46405053696464,276080642124531434820510272,769396855876688078818109132390097383400578752⟩,⟨80072,56514008183730,550660882929374764170559917,6962466216681075856814831128770079879974591314257470⟩,⟨94402,0,674837,0⟩,⟨118790,0,6816151,0⟩,⟨147025,0,37871,0⟩,⟨153166,0,18648863,0⟩,⟨185620,131008173388093,21453926868105667663079613015,20222553152289146426404004573171923186082177685⟩,⟨185725,0,21839,0⟩,⟨231716,0,307,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7470 : Bucket 7470 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7470+1) filters [⟨91768,0,102593,0⟩,⟨132538,0,5590303,0⟩,⟨159286,0,51473,0⟩,⟨232316,0,149,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7608 : Bucket 7608 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7608+1) filters [⟨77163,54460889745448,780523292596220403257350431,1700319719273353705283569671465845806258008⟩,⟨84785,0,7393,0⟩,⟨143966,101609426128400,1323650702325895392277623928,5046233343584748160368897173482926374700109091600⟩,⟨158003,111516526186885,15544919515987648433106548505,109826869705110126748977436779492075997493555955⟩,⟨159589,0,116731,0⟩,⟨186231,0,9239,0⟩,⟨232904,0,811,0⟩,⟨245059,0,757,0⟩,⟨278828,0,15683,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7671 : Bucket 7671 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7671+1) filters [⟨14270,10071975110656,26695969113062020475805368,344167854670720713182926174022029748492288⟩,⟨116206,82016845920830,3737090563778344989058462035,97815262985938004332365201999246182645649273475255530⟩,⟨148777,0,139,0⟩,⟨192568,135911978404021,23090082342118702479924027368,18374270913743294142961187958838882319375400728⟩,⟨256114,180761773966959,11669578188457667970948785929,940555881278429831085632547769378579628726978230768833⟩,⟨257195,181524727244954,18306237000752565705894136293,24999915603470575425579282625391534635371701875598694⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7679 : Bucket 7679 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7679+1) filters [⟨54817,0,521,0⟩,⟨108475,0,181,0⟩,⟨217816,0,8447,0⟩,⟨239605,169109974536049,35747729359478757661009528502,4564199689285761480825229186665114397681076282⟩,⟨280505,0,21983981,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7702 : Bucket 7702 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7702+1) filters [⟨4778,0,359,0⟩,⟨24994,17640812131489,388997815823094224371001087,7239660444861647996155691873629303129695437⟩,⟨127895,0,1978807,0⟩,⟨133225,94028597728885,11051721488575502750897400105,2239428318601306796468626530188907168830672355⟩,⟨272848,0,9861353,0⟩,⟨280692,198108552443257,49058748188953188244144449342,107248696987902771644678477210410029132466584114⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7774 : Bucket 7774 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7774+1) filters [⟨72179,0,227,0⟩,⟨94438,0,131,0⟩,⟨165956,0,383,0⟩,⟨244199,0,3199127,0⟩,⟨268631,0,12641,0⟩,⟨271785,0,61121,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7797 : Bucket 7797 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7797+1) filters [⟨34051,0,157,0⟩,⟨72793,0,9883,0⟩,⟨77794,54906250427029,3768370419944472917258411264,814179399068453631425510172215908648402412288⟩,⟨161988,0,3217,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7840 : Bucket 7840 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7840+1) filters [⟨90196,63659394869618,2251399197314351120520848828,141172869853306665969827411234435218421116396⟩,⟨160290,113130668752921,15998185265603806923137743100,1800835970941218585621203617434416737588616900⟩,⟨174942,0,149,0⟩,⟨219963,155246960110789,30127023279550983635091476888,3811859956789849829708659886055804162406944104⟩,⟨268873,189766890570350,20006373753743805653881514088,79252925698205406018872650857452397399003593400⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7855 : Bucket 7855 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7855+1) filters [⟨25314,0,79801,0⟩,⟨103823,73277124029931,1917691752177745007840828837,87456557297337406056526003981178095593674933541⟩,⟨139365,0,397,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7861 : Bucket 7861 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7861+1) filters [⟨16185,0,116177,0⟩,⟨67143,0,25253,0⟩,⟨157177,0,2591,0⟩,⟨210540,148596351901453,27601094748025419664978734579,1381994645980998537037202782833046138968464717529⟩,⟨223268,0,389,0⟩,⟨259884,0,6121,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7866 : Bucket 7866 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7866+1) filters [⟨1478,1043587883523,388955596654676084195488,907207392547984645834097629222336976736⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_7935 : Bucket 7935 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*7935+1) filters [⟨1705,0,157,0⟩,⟨22861,0,7559,0⟩,⟨26567,0,367,0⟩,⟨33926,0,3171059,0⟩,⟨117976,0,74363,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8096 : Bucket 8096 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8096+1) filters [⟨28179,0,509,0⟩,⟨32498,22937042583002,292282179141336540768157311,274887325774928533115656664434400402651511362691726⟩,⟨176052,0,641,0⟩,⟨210822,0,479,0⟩,⟨211714,0,157,0⟩,⟨240126,0,1283,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8108 : Bucket 8108 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8108+1) filters [⟨21827,15405614546870,131851644203724909113215815,2823445295083018556153515686225741155210370⟩,⟨71285,0,29209,0⟩,⟨117556,0,449,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8116 : Bucket 8116 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8116+1) filters [⟨43370,0,32993,0⟩,⟨66527,0,3041,0⟩,⟨97181,0,1987,0⟩,⟨105239,0,7550563,0⟩,⟨116646,82327415978810,3765446345415484424264970255,598298972516064127828149196546524278865675630⟩,⟨127355,89885664502453,10099290853809334264415820251,3841472460774360951323184056667006846612116252273⟩,⟨187211,0,307,0⟩,⟨217125,0,1023413,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8154 : Bucket 8154 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8154+1) filters [⟨44015,0,521,0⟩,⟨120377,0,157,0⟩,⟨223594,0,750163,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8246 : Bucket 8246 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8246+1) filters [⟨7173,0,337,0⟩,⟨46703,0,206383,0⟩,⟨106116,0,16973249,0⟩,⟨119098,0,887,0⟩,⟨183488,129503485205643,5989697385859940281531927543,4177072808396322987926327938462629864551434011⟩,⟨225149,0,1439,0⟩,⟨264767,0,245171,0⟩,⟨280642,0,751,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8254 : Bucket 8254 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8254+1) filters [⟨124851,88118387259086,4313805651745606273054352160,3761342782126455181803755695938307456800073440⟩,⟨133170,0,5297,0⟩,⟨173224,122259311326155,5338335430694767837980234639,10458895944490465106073393568299257278742544195⟩,⟨246561,0,2027,0⟩,⟨253837,0,10163,0⟩,⟨263277,0,5591,0⟩,⟨282377,0,40483,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8367 : Bucket 8367 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8367+1) filters [⟨70650,0,5003,0⟩,⟨73121,51608150193602,1479667314669605142087709580,11373871099676818875516023192430147112684838620⟩,⟨197249,0,1429,0⟩,⟨246566,0,7577,0⟩,⟨264298,186537954844333,43495510746882835360889458454,8559809618713022059552210652421864973384511834⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8507 : Bucket 8507 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8507+1) filters [⟨100503,0,2953,0⟩,⟨160006,112930263040141,15941555387894182540454407283,255199264547197462333692822405491566717478713433⟩,⟨166745,0,163,0⟩,⟨170995,0,349,0⟩,⟨190494,0,4876133,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8533 : Bucket 8533 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8533+1) filters [⟨24973,17626036932507,110956134980732652615031579,5603129013212072264904273796657739086127607⟩,⟨73469,51853772519642,1493785402510381428012471560,69325275567164579909297557577882526319777240⟩,⟨124472,87850910389790,4287656920174863580209496055,5269677148631356396938926049687566211195858490⟩,⟨167858,118472086078168,3693588205187473118178733278,1096699369422562602714273658579735089414320818113096⟩,⟨277856,0,349,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8591 : Bucket 8591 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8591+1) filters [⟨1051,0,3019,0⟩,⟨44085,31114997654833,1210178848825297748450081574,1233380092972614106537117337354642111908071114⟩,⟨75127,53023966808906,1561967253417705385501696525,13621684966404622539472560181717034497269435350⟩,⟨104914,74047176144397,6853730368699121172941118885,3955957665987352126614211918186587580035737415⟩,⟨183277,0,4679,0⟩,⟨237409,0,10313,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8602 : Bucket 8602 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8602+1) filters [⟨176446,0,157291,0⟩,⟨201977,142552758646118,11289604998676729783111685056,1091816906405229220212876635771566746989477377088⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8671 : Bucket 8671 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8671+1) filters [⟨166097,0,163,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8729 : Bucket 8729 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8729+1) filters [⟨12451,0,826283,0⟩,⟨27853,19658707830217,483080991942274326867260657,516005806868346261819668263438711145389798139⟩,⟨46441,0,331,0⟩,⟨46510,0,139,0⟩,⟨172031,0,137,0⟩,⟨194305,0,761,0⟩,⟨237711,0,1657,0⟩,⟨256717,181187421072841,41036101943783552402549311241,2456115209621676778647281278613776110600262096547⟩,⟨269512,0,307,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8752 : Bucket 8752 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8752+1) filters [⟨16312,0,211,0⟩,⟨22056,0,859,0⟩,⟨77857,54950768049997,3774483636605658922226657664,22610885617397338714566656975887026470804084352⟩,⟨105378,0,766049,0⟩,⟨173743,122625641328373,18796309888993352992399790519,1740206713832198961099910638852495129303694709⟩,⟨226621,0,98893,0⟩,⟨261347,0,151,0⟩,⟨280411,0,2039,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8781 : Bucket 8781 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8781+1) filters [⟨39645,0,2153,0⟩,⟨43507,30707064670466,523846567042292178126816141,2871474446369061894823697713004554947358644222⟩,⟨51789,0,10047593,0⟩,⟨134208,0,2642863,0⟩,⟨148931,105113712570049,13811115712823491322427423779,847139728022693545015549069050524033507197206473⟩,⟨262329,185148287795020,9021023282480749560537678792,3612612991117138766683211901848678580835034245406164680⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8804 : Bucket 8804 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8804+1) filters [⟨25732,0,1955873,0⟩,⟨41955,0,43573,0⟩,⟨94085,0,5224811,0⟩,⟨189574,133798922063355,6393625551898346704914662000,1050329764756205874975541908446995963123218138000⟩,⟨242722,0,859,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8913 : Bucket 8913 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8913+1) filters [⟨14492,0,227,0⟩,⟨62636,0,71809,0⟩,⟨119318,0,807487,0⟩,⟨205419,0,2927,0⟩,⟨217229,0,2207,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8942 : Bucket 8942 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8942+1) filters [⟨1590,0,331,0⟩,⟨40752,28762636744297,1034111590605451159070225340,89082609220784561010285420687511678648595460⟩,⟨157583,0,7243,0⟩,⟨191948,0,13093,0⟩,⟨229978,0,37021,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_8990 : Bucket 8990 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*8990+1) filters [⟨48625,0,7433,0⟩,⟨135187,0,4861,0⟩,⟨142333,100456956653509,12614500175106132281665559277,2730846810673544449604326274476777600062506367⟩,⟨179649,0,421,0⟩,⟨228907,161559562656494,14500829047642955452793105799,4141064305515735933892621496998487524020717943136143338⟩,⟨252557,0,3301,0⟩,⟨274167,0,1993,0⟩,⟨275071,0,6524197,0⟩,⟨280527,0,977,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9013 : Bucket 9013 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9013+1) filters [⟨7527,0,1889,0⟩,⟨40817,0,853,0⟩,⟨161022,113647368491749,16144655456374115632321919364,4284252414266383529419502743752354112214658108⟩,⟨206000,0,50377,0⟩,⟨249993,0,253247,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9082 : Bucket 9082 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9082+1) filters [⟨3419,2413583738750,3236325813307826479203740,4881964597681758094905536140325223917500⟩,⟨9494,6701225888450,24948015782233572020446775,1237929596295067070907954466798952616838595126950⟩,⟨72477,51153664656277,3270871759708502264091241536,1515056133410454468539359914465711312143242176⟩,⟨155431,0,17255089,0⟩,⟨260368,0,401,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9108 : Bucket 9108 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9108+1) filters [⟨67573,47692497857005,2843217939800485454516928405,35098068837433358666580654062070661895368549335⟩,⟨69789,0,673,0⟩,⟨110588,0,587,0⟩,⟨149540,0,770167,0⟩,⟨155680,0,373,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9166 : Bucket 9166 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9166+1) filters [⟨298,0,1171,0⟩,⟨63926,0,349,0⟩,⟨66146,0,863,0⟩,⟨122872,0,765313,0⟩,⟨172932,0,691349,0⟩,⟨230220,162486267790394,14667659566917410109762332683,39777164513546636842037117113263634096711669694⟩,⟨245132,0,3119,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9189 : Bucket 9189 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9189+1) filters [⟨8526,0,894277,0⟩,⟨117410,0,977,0⟩,⟨159727,0,599,0⟩,⟨161416,0,1783,0⟩,⟨172220,0,643,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9218 : Bucket 9218 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9218+1) filters [⟨55513,39180740308166,852850228386596341842168445,602129397249103464360043338655774144342414352330⟩,⟨90189,0,1277,0⟩,⟨147570,0,16366741,0⟩,⟨168371,0,113591,0⟩,⟨169055,0,257,0⟩,⟨203464,0,5701,0⟩,⟨255173,0,1483,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9356 : Bucket 9356 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9356+1) filters [⟨136663,0,227473,0⟩,⟨246453,0,463,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9419 : Bucket 9419 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9419+1) filters [⟨928,655492779397,537088479801349666763966,11566853118461028406675620737807969250866⟩,⟨14104,0,149,0⟩,⟨21477,0,131,0⟩,⟨52152,36808609071782,752707612110669942863313701,203085861355790212962072896162249789753413066⟩,⟨74504,0,3119,0⟩,⟨88795,0,919,0⟩,⟨131389,92732872613473,10749232078933170698988920573,405237002477205190590136668785659462327205473871⟩,⟨260132,0,3373,0⟩,⟨260186,0,761,0⟩,⟨282461,0,1686569,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9427 : Bucket 9427 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9427+1) filters [⟨23831,16820080575482,157175061425375902588962540,3555772730813523506724793992103439019247260⟩,⟨35240,0,23719,0⟩,⟨101372,0,421,0⟩,⟨196851,0,669247,0⟩,⟨202207,142715135076698,11315338766644388395548837308,1590647049012427408897834600915445076202702156⟩,⟨215993,0,2671,0⟩,⟨252324,0,1129,0⟩,⟨271979,0,4513,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9450 : Bucket 9450 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9450+1) filters [⟨18913,0,353,0⟩,⟨154934,0,211,0⟩,⟨169009,0,3889,0⟩,⟨169447,0,1213,0⟩,⟨195342,137869924282273,23760145026999474925105978575,10793791959188097964854472534596570857682188925⟩,⟨246679,174102794247566,16839879424894437375391371896,801089516572595326254621730036533744145821328552⟩,⟨258767,0,6469,0⟩,⟨259166,182915927996257,41822795893414661479164169020,9141816349079137073451673993040764614107394180⟩,⟨275912,0,827,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9488 : Bucket 9488 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9488+1) filters [⟨12146,0,293,0⟩,⟨23860,0,5897,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9519 : Bucket 9519 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9519+1) filters [⟨22894,0,359,0⟩,⟨40623,0,1952479,0⟩,⟨65519,0,32749,0⟩,⟨71566,0,167,0⟩,⟨108343,76467363617737,7309072123308933811955232971,6290481129693695338815753540599322487770916001⟩,⟨135395,0,19603,0⟩,⟨166694,0,109279,0⟩,⟨228361,0,40697,0⟩,⟨230560,0,389,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9522 : Bucket 9522 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9522+1) filters [⟨69564,0,2129,0⟩,⟨72337,0,3417899,0⟩,⟨101006,71289021323521,6352655701581718506642388652,5396000951591957172225556319987044055313559316⟩,⟨113562,80150854217619,2294342654219210373175256097,552600038428765546296885758743985201587194057⟩,⟨172764,0,2801,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9588 : Bucket 9588 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9588+1) filters [⟨58759,41471738102343,614251807581861448049872038,1590474814951711461173465148329625985165658706⟩,⟨74072,0,607,0⟩,⟨90540,0,36779,0⟩,⟨133923,94521340495766,4963491005064646333472797461,42129239334261614503060968495252938444931535838650842⟩,⟨134693,0,137,0⟩,⟨261661,184676868548173,42631932220948777620398111316,111916567722803810440169889399825208521558985068⟩,⟨269409,190145288527741,45194038436622151308918736478,101875153884835126653256233090854771781450369938⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9609 : Bucket 9609 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9609+1) filters [⟨98063,0,569897,0⟩,⟨108107,76300803437042,3234340336187768299458416509,1381832953456332821973542846811753215737742316302⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9614 : Bucket 9614 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9614+1) filters [⟨282389,0,953,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9749 : Bucket 9749 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9749+1) filters [⟨27483,0,6037,0⟩,⟨51416,36289169899167,470322804275180944049133975,9384547801742837531881556919297889309652077275⟩,⟨62573,0,941,0⟩,⟨215679,0,211,0⟩,⟨217485,0,149,0⟩,⟨244615,172646071245649,37258332395696965429519163858,111378819041209876805527989046904134635132013214⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9856 : Bucket 9856 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9856+1) filters [⟨183166,0,181,0⟩,⟨190128,0,228887,0⟩,⟨236310,0,43103,0⟩,⟨277332,0,1301,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9925 : Bucket 9925 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9925+1) filters [⟨77730,0,23071,0⟩,⟨140309,0,215317,0⟩,⟨177145,0,80849,0⟩,⟨242368,171060182790589,36576982670436980307605914037,72298079021415279732615744515403492085668140087⟩,⟨283222,0,3253,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_9994 : Bucket 9994 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*9994+1) filters [⟨14409,10170208558694,57462856737396881615955053,1338297153640452505884600412174382545262314⟩,⟨21481,0,311,0⟩,⟨72767,51358393015021,3297105666356645949602185982,2373216691476497543509293027730286443614012146⟩,⟨149965,0,199,0⟩,⟨185274,0,271,0⟩,⟨198991,0,3089,0⟩,⟨258423,182391560248718,18481489583311888828730886069,6505774701183856872973050981800338680229212354⟩,⟨259939,183461529878173,42072666181549522019003724234,6905587597912254237923394277166198690808615888294⟩,⟨274781,0,7165493,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10051 : Bucket 10051 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10051+1) filters [⟨48235,0,131,0⟩,⟨82844,0,23063,0⟩,⟨98178,69293091607745,1000319280116459987938446715,17378295982129947082076047834766178213803737253645⟩,⟨134552,0,3083,0⟩,⟨145209,0,72823,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10063 : Bucket 10063 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10063+1) filters [⟨816,576480756854,184627812789957226220528,13391041677361397608786001803198351298704⟩,⟨93386,0,1759,0⟩,⟨129160,0,1447,0⟩,⟨192587,0,419,0⟩,⟨202673,0,5903,0⟩,⟨235912,0,41659,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10092 : Bucket 10092 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10092+1) filters [⟨85965,0,30949,0⟩,⟨97419,0,131,0⟩,⟨165695,116945560561287,4884380048211899263897687444,858612746465775463460477253694924398398240849407231692⟩,⟨218109,0,16843,0⟩,⟨244056,172251556691762,16483665990408326771709233075,7812783387699990795702364859250971401919941020118452550⟩,⟨270976,191251281246482,20320584765789229608557094517,10375395080617255698550318587551324275880358249614⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10097 : Bucket 10097 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10097+1) filters [⟨76446,0,163,0⟩,⟨185703,131066901437475,6135190233007292586936676965,11197376201958196689030196601499343556132631525⟩,⟨241129,170185725106489,36203976287526630409260178802,8348696940692766954559859733820741556220749822⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10115 : Bucket 10115 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10115+1) filters [⟨94314,0,48571,0⟩,⟨102521,0,3343,0⟩,⟨158280,0,5665351,0⟩,⟨164428,0,1108691,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10184 : Bucket 10184 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10184+1) filters [⟨9143,0,167,0⟩,⟨113816,80330160403592,827299316726435058666857511,10146668014824139777301104323637671284082612216⟩,⟨123628,0,8231,0⟩,⟨173191,0,199,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10186 : Bucket 10186 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10186+1) filters [⟨8928,0,6661,0⟩,⟨50505,35646224360293,1588316638930397043146592744,37084456779556287952485577306507558247066904⟩,⟨72303,0,281,0⟩,⟨188801,0,523,0⟩,⟨259318,0,149,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10255 : Bucket 10255 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10255+1) filters [⟨89291,0,281,0⟩,⟨119875,0,55399,0⟩,⟨133409,0,199411,0⟩,⟨159063,0,4483,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10281 : Bucket 10281 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10281+1) filters [⟨84176,0,439,0⟩,⟨86021,0,7841,0⟩,⟨214763,0,2002877,0⟩,⟨253510,178924055922615,11433506352785199596968523455,33982934644295111668209072550703303808124016523267315⟩,⟨258773,182638600882921,41696073165588456712337337135,1283304241915450590218927616259385991153330732511965⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10324 : Bucket 10324 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10324+1) filters [⟨3211,0,480461,0⟩,⟨112045,0,257,0⟩,⟨168441,0,1230529,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10339 : Bucket 10339 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10339+1) filters [⟨80010,0,2297,0⟩,⟨111713,0,151,0⟩,⟨118048,0,359,0⟩,⟨211823,149502011696857,27938564376758809553966059346,1960435559608386103059415876878253115925397154846⟩,⟨248594,0,167,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10500 : Bucket 10500 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10500+1) filters [⟨101913,71929222527709,6467266316800777949875297479,6115437087145314255837031139846533578961725351333⟩,⟨105292,0,10103,0⟩,⟨119132,0,443,0⟩,⟨121134,85495110553946,4060785515906274902115551248,963123661041585468685708481131791291522834094448⟩,⟨157778,0,877,0⟩,⟨168618,0,1049,0⟩,⟨170061,120027039353677,18008112720011289068873921261,37944438272256221873389298222466432630702476351⟩,⟨203835,0,137,0⟩,⟨204352,144229103050033,26002542708271153898272284128,6881843460715580151529155376647498415836271136⟩,⟨229107,161700803694614,14526194397491000872948849549,2087253637482545537958048590759044792412526184058⟩,⟨232043,0,70481,0⟩,⟨251726,177664948185817,39456042267336121489774969764,295224284517913149780528268113791112304773883932⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10529 : Bucket 10529 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10529+1) filters [⟨37446,0,65287,0⟩,⟨238445,0,787,0⟩,⟨248187,0,8081,0⟩,⟨252971,178543651772305,39847294485237459416347067705,2926435235725990070407130731243856789316579584435⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10534 : Bucket 10534 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10534+1) filters [⟨61128,43143794779177,2326733784934632567223998524,654002573873316854567964189904922532404576132⟩,⟨68649,0,211,0⟩,⟨76506,0,2243,0⟩,⟨103393,0,269,0⟩,⟨152288,107483129489738,6418123958281996128896424903,52986614124455609211455740019434327274315010366⟩,⟨205940,0,653,0⟩,⟨209416,0,1093,0⟩,⟨229985,0,87221,0⟩,⟨252835,0,941,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10552 : Bucket 10552 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10552+1) filters [⟨73180,0,1327,0⟩,⟨103280,0,2777219,0⟩,⟨185198,0,647,0⟩,⟨258204,0,593,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10621 : Bucket 10621 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10621+1) filters [⟨24971,17624741647970,172573065643142530679507045,6417682521425895351843322345891586873894590⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10661 : Bucket 10661 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10661+1) filters [⟨17411,0,3109,0⟩,⟨107430,75823045772295,2053262239352617988744421525,513781743564473789042106439915874962473225592725⟩,⟨159231,0,1531,0⟩,⟨168447,0,26881,0⟩,⟨197489,0,11961671,0⟩,⟨202354,0,3359,0⟩,⟨225273,0,359,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10690 : Bucket 10690 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10690+1) filters [⟨117842,83171677850353,8646909995553541613048850449,83176533041605512821107478878119368311640527259⟩,⟨127245,89808171534902,4480837596912344587276691005,631792855491948131093773127902241486392940570⟩,⟨232718,0,23795599,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10718 : Bucket 10718 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10718+1) filters [⟨28149,19867730877544,103875455321694774783580992,113507327511236052124615092159972923973312⟩,⟨54875,0,8737,0⟩,⟨80621,56901666495498,558241318959405106094594536,11292884684776320793990628000686580547306384888⟩,⟨140694,0,277,0⟩,⟨212971,0,289349,0⟩,⟨228692,161407915178333,5427607308794826184433542160,1741425262827103801768010734510605725029052589040⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10730 : Bucket 10730 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10730+1) filters [⟨49215,0,7811311,0⟩,⟨71173,50233413167030,1401886554671918085853193165,8275836626667902045898328989956195024635277248090⟩,⟨111773,0,1433,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10761 : Bucket 10761 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10761+1) filters [⟨45422,0,751,0⟩,⟨158727,0,149,0⟩,⟨206341,145632923385771,7574624419244799304964232683,2389548421086578900740003635394128409393022588068263⟩,⟨248472,175368339255566,17085585785141652917817247377,26638914877515535852964449965580607961573191747346⟩,⟨266461,0,12269,0⟩,⟨270883,191185680525841,45689955547660982098514703138,45030292335783880834175160076169263736491852878⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10776 : Bucket 10776 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10776+1) filters [⟨171764,0,1274701,0⟩,⟨183313,0,151,0⟩,⟨190707,0,307,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10851 : Bucket 10851 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10851+1) filters [⟨39370,0,4637,0⟩,⟨84288,59489786456101,4423793365740562982457316235,15736281402085098866376220740571248076874236865⟩,⟨100499,0,661,0⟩,⟨164416,0,449,0⟩,⟨201123,0,19402573,0⟩,⟨238712,0,877,0⟩,⟨278057,196248985090708,10135174776087418077107358384,109395976993823354385548756310244082298370704⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10856 : Bucket 10856 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10856+1) filters [⟨69818,0,149,0⟩,⟨83737,59100899356047,1247470108819082591164101372,113170339213769813341577367149029358508906084⟩,⟨144019,0,18885991,0⟩,⟨273571,0,9662927,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_10914 : Bucket 10914 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*10914+1) filters [⟨2093,0,463,0⟩,⟨8297,0,197,0⟩,⟨18940,0,443,0⟩,⟨26376,0,2551,0⟩,⟨118396,0,191,0⟩,⟨122249,0,941,0⟩,⟨144973,0,6397,0⟩,⟨166322,0,11329,0⟩,⟨274037,0,91033,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11167 : Bucket 11167 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11167+1) filters [⟨82241,0,509,0⟩,⟨95387,0,3049,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11175 : Bucket 11175 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11175+1) filters [⟨154336,0,293081,0⟩,⟨167582,118277436634815,4996268577465123676732810970,16016496700337751296918084867138873611349578626270⟩,⟨176727,0,27241,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11267 : Bucket 11267 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11267+1) filters [⟨70698,49898195333536,655218394090401116698300092,158240002605919196651633204670837576773618016⟩,⟨71695,0,10411543,0⟩,⟨119958,0,367,0⟩,⟨128572,0,1069291,0⟩,⟨134850,0,2347,0⟩,⟨153529,0,137,0⟩,⟨205155,144795890892750,3614801727486952182040192125,947369270123108205519334874974406405027759250⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11270 : Bucket 11270 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11270+1) filters [⟨4313,0,14197,0⟩,⟨11511,0,6211,0⟩,⟨69819,0,8243,0⟩,⟨80310,56682198190805,669348248279463657697220021,131841951985054205622173564437834289141544595⟩,⟨125159,88335936918685,9754047189127281133468462020,23621665876754899723592281934299863314071012860⟩,⟨130117,0,2337737,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11288 : Bucket 11288 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11288+1) filters [⟨24558,0,2843,0⟩,⟨119022,0,170641,0⟩,⟨127922,0,27329,0⟩,⟨170777,0,7573,0⟩,⟨243428,0,13171,0⟩,⟨245965,0,2857,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11357 : Bucket 11357 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11357+1) filters [⟨15648,0,236407,0⟩,⟨65302,0,250147,0⟩,⟨72603,51242720229797,547045078447708488226128115,25716488112391910956618484590611825640829593685⟩,⟨175401,0,2269,0⟩,⟨211811,0,1568153,0⟩,⟨269451,0,74093,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11362 : Bucket 11362 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11362+1) filters [⟨899,0,8737,0⟩,⟨125900,0,8216693,0⟩,⟨134297,94785402777158,4991262544237722714269017751,111362733740137522658496779044266610989319842418⟩,⟨216540,0,709,0⟩,⟨271585,0,56359,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11426 : Bucket 11426 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11426+1) filters [⟨156958,0,307,0⟩,⟨234278,0,8732371,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11431 : Bucket 11431 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11431+1) filters [⟨3628,0,1373,0⟩,⟨8068,0,905189,0⟩,⟨74385,0,1759,0⟩,⟨94001,0,593,0⟩,⟨136414,0,2437,0⟩,⟨174936,0,23227,0⟩,⟨181151,0,271,0⟩,⟨223713,157893852785762,13850260415295332377188762375,70960398670706484867898121344886092297274515815750⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11673 : Bucket 11673 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11673+1) filters [⟨95640,0,13339,0⟩,⟨109939,0,827,0⟩,⟨233478,0,1031,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11704 : Bucket 11704 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11704+1) filters [⟨46163,0,229,0⟩,⟨76590,0,2285389,0⟩,⟨79776,56305333322785,3962863200737347356110327045,81178162256876130476982995131029470020750438535⟩,⟨87578,0,408461,0⟩,⟨95484,0,6301201,0⟩,⟨168395,0,5639,0⟩,⟨258132,182186272129681,41489797190637542682852294848,74933776396265934753715750524772915151763787366208⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11750 : Bucket 11750 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11750+1) filters [⟨16784,11846545054345,175425787155770644943518320,1735288225180918569489791171485196818596240⟩,⟨35786,0,191,0⟩,⟨98950,0,263,0⟩,⟨127657,0,191,0⟩,⟨247592,0,881,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11799 : Bucket 11799 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11799+1) filters [⟨2815,1987441085449,4937402585161388936402018,10941268379759908016691160246116479631374⟩,⟨69838,0,8273,0⟩,⟨83808,59151062588437,4373560256676430022139382332,293625335901354825639801785737436423950762884⟩,⟨156850,0,863,0⟩,⟨267282,0,24306169,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11863 : Bucket 11863 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11863+1) filters [⟨39243,0,14173,0⟩,⟨61897,0,661,0⟩,⟨68250,0,3181,0⟩,⟨81402,0,2288249,0⟩,⟨89425,63115458902499,1422700411597451271357752125,596683717288849652647442874334305807390154125⟩,⟨143616,0,50131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11868 : Bucket 11868 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11868+1) filters [⟨73844,0,241,0⟩,⟨88724,0,7727,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_11934 : Bucket 11934 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*11934+1) filters [⟨2470,0,509,0⟩,⟨81310,0,647,0⟩,⟨105882,0,58153,0⟩,⟨176886,0,3943,0⟩,⟨249279,0,809,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12029 : Bucket 12029 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12029+1) filters [⟨126444,0,977,0⟩,⟨197340,0,11119,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12087 : Bucket 12087 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12087+1) filters [⟨97390,0,69109,0⟩,⟨267704,188942064761269,44623879795314272189983516857,18169511810229357628636525735562838837882792147⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12098 : Bucket 12098 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12098+1) filters [⟨52843,37296455509405,1738781991956245927968492080,1617044853750502738249661235606317787809182160⟩,⟨91009,0,93607,0⟩,⟨163697,0,1597,0⟩,⟨170374,0,691,0⟩,⟨176293,124425578699608,4074138061771545057665987324,2070964023870656436589134751239674095421437531064⟩,⟨261139,0,1474637,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12110 : Bucket 12110 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12110+1) filters [⟨15431,0,13723,0⟩,⟨21423,0,41203,0⟩,⟨79043,0,397,0⟩,⟨152664,0,6131,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12187 : Bucket 12187 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12187+1) filters [⟨7334,0,2229833,0⟩,⟨201474,0,18697457,0⟩,⟨235584,166272265252550,15359147884563359347335582175,84925232546359361944118122696926531182297626797288400850⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12248 : Bucket 12248 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12248+1) filters [⟨3544,0,1607,0⟩,⟨106162,0,337,0⟩,⟨140184,0,8363,0⟩,⟨209671,0,139,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12277 : Bucket 12277 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12277+1) filters [⟨4043,0,3407,0⟩,⟨64368,0,1609,0⟩,⟨80901,0,6779,0⟩,⟨129693,0,179,0⟩,⟨129729,91561429152650,4657497393597544714683088025,3644060433827555784587712384624819683124208892256550⟩,⟨250480,0,11057,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12282 : Bucket 12282 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12282+1) filters [⟨34875,0,84457,0⟩,⟨37576,0,139,0⟩,⟨91685,0,52733,0⟩,⟨99229,0,401,0⟩,⟨123243,0,8017,0⟩,⟨137304,0,233,0⟩,⟨154672,0,971833,0⟩,⟨193041,0,384017,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12369 : Bucket 12369 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12369+1) filters [⟨65621,46314987702985,2681347607409518393326808460,78043194322704613198357897651761809775032250420⟩,⟨83810,0,465419,0⟩,⟨91269,0,7451,0⟩,⟨100815,71154374997889,6328681351675192919988361388,1042475442612337465368993073527767096544202004⟩,⟨242582,0,7193,0⟩,⟨262848,0,727,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12371 : Bucket 12371 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12371+1) filters [⟨84379,0,1087,0⟩,⟨95132,0,20981,0⟩,⟨132976,93853117360550,4893559799051668257269474475,79090769747541810762889258553112762734526190357714050⟩,⟨191641,0,149,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12466 : Bucket 12466 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12466+1) filters [⟨233290,0,653,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12509 : Bucket 12509 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12509+1) filters [⟨53194,0,19993,0⟩,⟨78040,0,6761,0⟩,⟨186690,0,467,0⟩,⟨210953,0,332561,0⟩,⟨249126,175830019809445,38645244832737100583722179440,70769864223069464035406097148667783087085387920⟩,⟨276302,0,139987,0⟩,⟨282852,0,3265991,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12524 : Bucket 12524 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12524+1) filters [⟨3178,0,257,0⟩,⟨68595,0,8543,0⟩,⟨225894,0,229,0⟩,⟨225940,0,277703,0⟩,⟨252099,177928318605493,39573108202222105314074104286,9963264895246646841122307971574212710950790418⟩,⟨270965,0,4567,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12535 : Bucket 12535 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12535+1) filters [⟨10067,0,2962873,0⟩,⟨38131,0,9165173,0⟩,⟨121958,0,1791457,0⟩,⟨151057,0,3889,0⟩,⟨172755,0,1327,0⟩,⟨250061,0,193,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12604 : Bucket 12604 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12604+1) filters [⟨28247,0,1777,0⟩,⟨32547,0,139,0⟩,⟨117160,0,631,0⟩,⟨194192,137058447511441,23481272542807897499596582742,723845464995181717695090707591855631630106162586⟩,⟨197327,139271082596101,24245543059362344319550783236,32196863391123962901889739620473777267014117052⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem bucket_12662 : Bucket 12662 := by
  intro j hj hgood hp
  exact block (m := 3528923580) (r := 278460*12662+1) filters [⟨4239,0,6781,0⟩,⟨49329,0,114193,0⟩,⟨71439,0,431801,0⟩,⟨107345,75763165511125,7175071560332575139933648750,1030133624270412221914820459501675398704901250⟩,⟨197152,0,2143,0⟩] (by decide +kernel) hj hgood hp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private def buckets : List ℕ := [0,46,133,179,242,250,342,363,411,437,616,667,725,748,779,800,817,848,938,943,1009,1078,1104,1162,1185,1254,1262,1323,1352,1357,1380,1444,1446,1484,1513,1515,1584,1610,1653,1699,1794,1881,1921,1950,1990,2047,2059,2090,2093,2111,2180,2185,2320,2364,2496,2530,2548,2596,2617,2668,2686,2691,2755,2757,2801,2852,2910,3002,3010,3033,3105,3128,3192,3263,3358,3422,3427,3439,3447,3485,3669,3698,3700,3746,3795,3838,3859,3864,3922,3933,4002,4106,4112,4135,4183,4244,4278,4321,4344,4365,4439,4505,4549,4600,4658,4669,4715,4750,4758,4781,4802,4819,4848,4853,4940,5011,5080,5106,5187,5256,5285,5417,5423,5446,5448,5486,5517,5586,5607,5612,5655,5670,5854,5860,5883,5923,5931,5992,6026,6049,6061,6092,6107,6113,6182,6187,6253,6322,6368,6463,6498,6506,6550,6601,6619,6688,6728,6757,6759,6854,7004,7033,7165,7194,7265,7337,7355,7360,7418,7424,7429,7441,7470,7608,7671,7679,7702,7774,7797,7840,7855,7861,7866,7935,8096,8108,8116,8154,8246,8254,8367,8507,8533,8591,8602,8671,8729,8752,8781,8804,8913,8942,8990,9013,9082,9108,9166,9189,9218,9356,9419,9427,9450,9488,9519,9522,9588,9609,9614,9749,9856,9925,9994,10051,10063,10092,10097,10115,10184,10186,10255,10281,10324,10339,10500,10529,10534,10552,10621,10661,10690,10718,10730,10761,10776,10851,10856,10914,11167,11175,11267,11270,11288,11357,11362,11426,11431,11673,11704,11750,11799,11863,11868,11934,12029,12087,12098,12110,12187,12248,12277,12282,12369,12371,12466,12509,12524,12535,12604,12662]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
private theorem known {r : ℕ} (hr : r ∈ buckets) : Bucket r := by
  simp only [buckets,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bucket_0
  · exact bucket_46
  · exact bucket_133
  · exact bucket_179
  · exact bucket_242
  · exact bucket_250
  · exact bucket_342
  · exact bucket_363
  · exact bucket_411
  · exact bucket_437
  · exact bucket_616
  · exact bucket_667
  · exact bucket_725
  · exact bucket_748
  · exact bucket_779
  · exact bucket_800
  · exact bucket_817
  · exact bucket_848
  · exact bucket_938
  · exact bucket_943
  · exact bucket_1009
  · exact bucket_1078
  · exact bucket_1104
  · exact bucket_1162
  · exact bucket_1185
  · exact bucket_1254
  · exact bucket_1262
  · exact bucket_1323
  · exact bucket_1352
  · exact bucket_1357
  · exact bucket_1380
  · exact bucket_1444
  · exact bucket_1446
  · exact bucket_1484
  · exact bucket_1513
  · exact bucket_1515
  · exact bucket_1584
  · exact bucket_1610
  · exact bucket_1653
  · exact bucket_1699
  · exact bucket_1794
  · exact bucket_1881
  · exact bucket_1921
  · exact bucket_1950
  · exact bucket_1990
  · exact bucket_2047
  · exact bucket_2059
  · exact bucket_2090
  · exact bucket_2093
  · exact bucket_2111
  · exact bucket_2180
  · exact bucket_2185
  · exact bucket_2320
  · exact bucket_2364
  · exact bucket_2496
  · exact bucket_2530
  · exact bucket_2548
  · exact bucket_2596
  · exact bucket_2617
  · exact bucket_2668
  · exact bucket_2686
  · exact bucket_2691
  · exact bucket_2755
  · exact bucket_2757
  · exact bucket_2801
  · exact bucket_2852
  · exact bucket_2910
  · exact bucket_3002
  · exact bucket_3010
  · exact bucket_3033
  · exact bucket_3105
  · exact bucket_3128
  · exact bucket_3192
  · exact bucket_3263
  · exact bucket_3358
  · exact bucket_3422
  · exact bucket_3427
  · exact bucket_3439
  · exact bucket_3447
  · exact bucket_3485
  · exact bucket_3669
  · exact bucket_3698
  · exact bucket_3700
  · exact bucket_3746
  · exact bucket_3795
  · exact bucket_3838
  · exact bucket_3859
  · exact bucket_3864
  · exact bucket_3922
  · exact bucket_3933
  · exact bucket_4002
  · exact bucket_4106
  · exact bucket_4112
  · exact bucket_4135
  · exact bucket_4183
  · exact bucket_4244
  · exact bucket_4278
  · exact bucket_4321
  · exact bucket_4344
  · exact bucket_4365
  · exact bucket_4439
  · exact bucket_4505
  · exact bucket_4549
  · exact bucket_4600
  · exact bucket_4658
  · exact bucket_4669
  · exact bucket_4715
  · exact bucket_4750
  · exact bucket_4758
  · exact bucket_4781
  · exact bucket_4802
  · exact bucket_4819
  · exact bucket_4848
  · exact bucket_4853
  · exact bucket_4940
  · exact bucket_5011
  · exact bucket_5080
  · exact bucket_5106
  · exact bucket_5187
  · exact bucket_5256
  · exact bucket_5285
  · exact bucket_5417
  · exact bucket_5423
  · exact bucket_5446
  · exact bucket_5448
  · exact bucket_5486
  · exact bucket_5517
  · exact bucket_5586
  · exact bucket_5607
  · exact bucket_5612
  · exact bucket_5655
  · exact bucket_5670
  · exact bucket_5854
  · exact bucket_5860
  · exact bucket_5883
  · exact bucket_5923
  · exact bucket_5931
  · exact bucket_5992
  · exact bucket_6026
  · exact bucket_6049
  · exact bucket_6061
  · exact bucket_6092
  · exact bucket_6107
  · exact bucket_6113
  · exact bucket_6182
  · exact bucket_6187
  · exact bucket_6253
  · exact bucket_6322
  · exact bucket_6368
  · exact bucket_6463
  · exact bucket_6498
  · exact bucket_6506
  · exact bucket_6550
  · exact bucket_6601
  · exact bucket_6619
  · exact bucket_6688
  · exact bucket_6728
  · exact bucket_6757
  · exact bucket_6759
  · exact bucket_6854
  · exact bucket_7004
  · exact bucket_7033
  · exact bucket_7165
  · exact bucket_7194
  · exact bucket_7265
  · exact bucket_7337
  · exact bucket_7355
  · exact bucket_7360
  · exact bucket_7418
  · exact bucket_7424
  · exact bucket_7429
  · exact bucket_7441
  · exact bucket_7470
  · exact bucket_7608
  · exact bucket_7671
  · exact bucket_7679
  · exact bucket_7702
  · exact bucket_7774
  · exact bucket_7797
  · exact bucket_7840
  · exact bucket_7855
  · exact bucket_7861
  · exact bucket_7866
  · exact bucket_7935
  · exact bucket_8096
  · exact bucket_8108
  · exact bucket_8116
  · exact bucket_8154
  · exact bucket_8246
  · exact bucket_8254
  · exact bucket_8367
  · exact bucket_8507
  · exact bucket_8533
  · exact bucket_8591
  · exact bucket_8602
  · exact bucket_8671
  · exact bucket_8729
  · exact bucket_8752
  · exact bucket_8781
  · exact bucket_8804
  · exact bucket_8913
  · exact bucket_8942
  · exact bucket_8990
  · exact bucket_9013
  · exact bucket_9082
  · exact bucket_9108
  · exact bucket_9166
  · exact bucket_9189
  · exact bucket_9218
  · exact bucket_9356
  · exact bucket_9419
  · exact bucket_9427
  · exact bucket_9450
  · exact bucket_9488
  · exact bucket_9519
  · exact bucket_9522
  · exact bucket_9588
  · exact bucket_9609
  · exact bucket_9614
  · exact bucket_9749
  · exact bucket_9856
  · exact bucket_9925
  · exact bucket_9994
  · exact bucket_10051
  · exact bucket_10063
  · exact bucket_10092
  · exact bucket_10097
  · exact bucket_10115
  · exact bucket_10184
  · exact bucket_10186
  · exact bucket_10255
  · exact bucket_10281
  · exact bucket_10324
  · exact bucket_10339
  · exact bucket_10500
  · exact bucket_10529
  · exact bucket_10534
  · exact bucket_10552
  · exact bucket_10621
  · exact bucket_10661
  · exact bucket_10690
  · exact bucket_10718
  · exact bucket_10730
  · exact bucket_10761
  · exact bucket_10776
  · exact bucket_10851
  · exact bucket_10856
  · exact bucket_10914
  · exact bucket_11167
  · exact bucket_11175
  · exact bucket_11267
  · exact bucket_11270
  · exact bucket_11288
  · exact bucket_11357
  · exact bucket_11362
  · exact bucket_11426
  · exact bucket_11431
  · exact bucket_11673
  · exact bucket_11704
  · exact bucket_11750
  · exact bucket_11799
  · exact bucket_11863
  · exact bucket_11868
  · exact bucket_11934
  · exact bucket_12029
  · exact bucket_12087
  · exact bucket_12098
  · exact bucket_12110
  · exact bucket_12187
  · exact bucket_12248
  · exact bucket_12277
  · exact bucket_12282
  · exact bucket_12369
  · exact bucket_12371
  · exact bucket_12466
  · exact bucket_12509
  · exact bucket_12524
  · exact bucket_12535
  · exact bucket_12604
  · exact bucket_12662

set_option maxRecDepth 100000 in
set_option maxHeartbeats 60000000 in
theorem hard_through_1000000000000000 {p : ℕ} (hp : p.Prime) (hbase : p%278460=1)
    (hbound : p ≤ 1000000000000000) : HasSierpinskiDecomposition p := by
  by_contra hno
  have survived := necessary hp hbase hno
  have hmasks := remap survived
  obtain ⟨_,h19,h23,h29,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := survived
  let k := p/278460
  let r := k%12673
  let j := k/12673
  have hpk : p=278460*k+1 := by dsimp [k]; omega
  have lift : p=3528923580*j+(278460*r+1) := by dsimp [j,r]; omega
  have small : r < 12673 := Nat.mod_lt _ (by decide)
  have table : ∀ b : Fin 12673,
      (278460*b.val+1)%23 ∈ allowed23 → (278460*b.val+1)%19 ∈ allowed19 → (278460*b.val+1)%29 ∈ allowed29 → b.val ∈ buckets := by decide +kernel
  have hr : r ∈ buckets := by
    apply table ⟨r,small⟩
    · have eq : p%23=(278460*r+1)%23 := by rw [lift]; omega
      rw [←eq]; exact h23
    · have eq : p%19=(278460*r+1)%19 := by rw [lift]; omega
      rw [←eq]; exact h19
    · have eq : p%29=(278460*r+1)%29 := by rw [lift]; omega
      rw [←eq]; exact h29
  have hj : j < 283373 := by dsimp [j,k]; omega
  exact hno (lift.symm ▸ known hr j hj (lift ▸ hmasks) (lift ▸ hp))

end SierpinskiTrial.SievedRange

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R2.H1 := by
  intro n hn hbound
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  apply FiveTrial.of_divisor (by omega) hd
  by_cases hbase : p % 278460 = 1
  · have hpn := Nat.le_of_dvd (show 0 < n by omega) hd
    exact SierpinskiTrial.SievedRange.hard_through_1000000000000000 hp hbase (by omega)
  · exact FiveTrial.prime_outside_stewart hp hbase
