import OMAReductions.R_oeis_a084824_R2

/-!
# Twelve points on the volume-fourteen grid

The public R2 reduction by @mdunn416 supplies the grid threshold, the lower packing
from Eckard Specht's Packomania data, and the implication from this exclusion to
the table entry at volume fourteen. The selection, ternary encoding, rotation
and pair-ordering arguments below adapt the symmetry treatment in that reduction.

Three points in one octant have a close pair. Hence the eight octant occupancies
are at most two, leaving fifteen cases up to cube symmetries. Order each doubled
pair by its first coordinate. Its first-coordinate gap is at least twenty-seven.
The interval proof splits a coordinate, or propagates a lower bound on the
separation in one coordinate obtained from upper bounds in the other two.
Every excluded box ends at a pair with an insufficient upper bound, or at a
previously excluded box with exactly the same integer endpoints.
-/


/-! Integer interval refutations for the cell separation predicate. -/

namespace TwelveBox
abbrev State := Array (ℕ × ℕ)
def rd (s : State) (q : ℕ) : ℕ × ℕ := s[q]?.getD (0,511)
def fits (p : ℕ → ℕ) (s : State) : Prop :=
  ∀ q, (rd s q).1 ≤ p q ∧ p q ≤ (rd s q).2
def distTerm (p : ℕ → ℕ) (i j t : ℕ) := (Nat.dist (p (3*i+t)) (p (3*j+t)) + 1)^2
def law (pat : Array ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i j, i<j → j<12 → 131829 ≤ distTerm p i j 0 + distTerm p i j 1 + distTerm p i j 2) ∧
  (∀ i j, i<j → j<12 → pat[i]?=pat[j]? → p (3*i)+27 ≤ p (3*j))

def initial (pat : Array ℕ) : State :=
  ((List.range 36).map fun q =>
    let a := 256 * ((pat[q/3]?.getD 0 / (2^(q%3))) % 2)
    (a,a+255)).toArray

end TwelveBox

namespace CubeTwelve

def score (a b : Fin 3 → Fin 512) : ℕ :=
  ∑ t, (Nat.dist (a t).val (b t).val + 1)^2

def octant (a : Fin 3 → Fin 512) (t : Fin 3) : Fin 2 :=
  ⟨(a t).val / 256, by have := (a t).isLt; omega⟩

theorem half_distance (a b : Fin 512) (h : a.val/256 = b.val/256) :
    Nat.dist a.val b.val ≤ 255 := by
  simp only [Nat.dist]
  omega

private theorem ordered (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hac : c-a ≤ 255) :
    (Nat.dist a b+1)^2 + (Nat.dist b c+1)^2 + (Nat.dist a c+1)^2 ≤ 131073 := by
  have an : Nat.dist a b = b-a := by simp [Nat.dist, Nat.sub_eq_zero_of_le hab]
  have bn : Nat.dist b c = c-b := by simp [Nat.dist, Nat.sub_eq_zero_of_le hbc]
  have cn : Nat.dist a c = c-a := by simp [Nat.dist, Nat.sub_eq_zero_of_le (hab.trans hbc)]
  rw [an,bn,cn]
  have h : b-a+(c-b)=c-a := by omega
  have bound := Nat.pow_le_pow_left (show (c-a)+1 ≤ 256 by omega) 2
  have cross := Nat.zero_le ((b-a)*(c-b))
  nlinarith only [h,congrArg (fun t : ℕ => (t+1)^2) h,bound,cross]

theorem triple_axis (a b c : Fin 512) (hab : a.val/256=b.val/256)
    (hbc : b.val/256=c.val/256) :
    (Nat.dist a.val b.val+1)^2 + (Nat.dist b.val c.val+1)^2 +
      (Nat.dist a.val c.val+1)^2 ≤ 131073 := by
  have tiny (x y : Fin 512) (he : x.val/256=y.val/256) : y.val-x.val ≤ 255 := by omega
  rcases le_total a.val b.val with ab|ba
  · rcases le_total b.val c.val with bc|cb
    · exact ordered _ _ _ ab bc (tiny _ _ (hab.trans hbc))
    · rcases le_total a.val c.val with ac|ca
      · grw [Nat.dist_comm b.val c.val]; linarith only [ordered _ _ _ ac cb (tiny _ _ hab)]
      · rw [Nat.dist_comm b.val c.val,Nat.dist_comm a.val c.val]
        linarith only [ordered _ _ _ ca ab (tiny _ _ hbc.symm)]
  · rcases le_total a.val c.val with ac|ca
    · rw [Nat.dist_comm a.val b.val]; linarith only [ordered _ _ _ ba ac (tiny _ _ hbc)]
    · rcases le_total b.val c.val with bc|cb
      · rw [Nat.dist_comm a.val b.val,Nat.dist_comm a.val c.val]
        linarith only [ordered _ _ _ bc ca (tiny _ _ hab.symm)]
      · rw [Nat.dist_comm a.val b.val,Nat.dist_comm a.val c.val,Nat.dist_comm b.val c.val]
        linarith only [ordered _ _ _ cb ba (tiny _ _ (hab.trans hbc).symm)]

theorem three_in_octant (a b c : Fin 3 → Fin 512) (hab : octant a=octant b) (hbc : octant b=octant c) :
    score a b < 131829 ∨ score b c < 131829 ∨ score a c < 131829 := by
  by_contra! large
  have axis (t : Fin 3) := triple_axis (a t) (b t) (c t)
    (congrArg Fin.val (congrFun hab t)) (congrArg Fin.val (congrFun hbc t))
  simp only [score,Fin.sum_univ_three] at large
  have a0 := axis 0; have a1 := axis 1; have a2 := axis 2
  omega

theorem double_gaps (a b : Fin 3 → Fin 512) (ho : octant a = octant b)
    (far : 131829 ≤ score a b) :
    (∀ t, 27 ≤ Nat.dist (a t).val (b t).val) ∧
    (∀ i j, i ≠ j → 182 ≤ Nat.dist (a i).val (b i).val ∨ 182 ≤ Nat.dist (a j).val (b j).val) := by
  let h := fun t => Nat.dist (a t).val (b t).val
  have bound (t : Fin 3) : (h t+1)^2 ≤ 65536 :=
    Nat.pow_le_pow_left (show h t+1 ≤ 256 from by have := half_distance (a t) (b t) (congrArg Fin.val (congrFun ho t)); dsimp [h]; omega) 2
  change 131829 ≤ ∑ t, (h t+1)^2 at far
  rw [Fin.sum_univ_three] at far
  have b0 := bound 0; have b1 := bound 1; have b2 := bound 2
  have cases3 (t : Fin 3) : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  change (∀ t, 27 ≤ h t) ∧ _
  constructor
  · intro t
    by_contra! bad
    have small : (h t+1)^2 ≤ 729 := Nat.pow_le_pow_left (by omega : h t+1 ≤ 27) 2
    rcases cases3 t with rfl | rfl | rfl <;> omega
  · intro i j ne
    change 182 ≤ h i ∨ 182 ≤ h j
    by_contra! bad
    have si : (h i+1)^2 ≤ 33124 := Nat.pow_le_pow_left (by omega : h i+1 ≤ 182) 2
    have sj : (h j+1)^2 ≤ 33124 := Nat.pow_le_pow_left (by omega : h j+1 ≤ 182) 2
    rcases cases3 i with rfl | rfl | rfl <;> rcases cases3 j with rfl | rfl | rfl <;> first | exact ne rfl | omega

end CubeTwelve

namespace TwelveBox
open Finset
def patterns : Array (Array ℕ) := #[#[0,0,1,1,2,2,3,3,4,4,5,5],#[0,0,1,1,2,2,3,3,4,4,7,7],#[0,0,1,1,2,2,3,3,4,4,6,7],#[0,0,1,1,2,2,3,3,4,4,5,6],#[0,0,1,1,2,2,3,3,4,5,6,7],#[0,0,1,1,2,2,4,4,5,6,7,7],#[0,0,1,1,2,2,5,5,6,6,7,7],#[0,0,1,1,2,2,4,5,5,6,6,7],#[0,0,1,1,2,2,4,5,5,6,7,7],#[0,0,1,1,2,2,3,4,4,5,6,7],#[0,0,1,1,2,2,3,4,5,5,6,6],#[0,0,1,1,2,2,3,4,5,5,6,7],#[0,0,1,1,2,2,3,4,5,6,7,7],#[0,0,1,1,2,3,4,5,6,6,7,7],#[0,0,1,2,3,3,4,5,5,6,6,7]]
def pat (k : Fin 15) := (patterns[k.val]?.getD #[])
def label (k : Fin 15) (i : Fin 12) : Fin 8 := ⟨((pat k)[i.val]?.getD 0)%8,Nat.mod_lt _ (by decide)⟩
def cnums : Array ℕ := #[728,4616,3158,1214,3320,5534,6344,4238,5696,3374,2078,3536,5480,6200,4280]
def srcBits : Array ℕ := #[16434824,14570689,11788826,9924691,6852524,4988389,2206526,342391,16362248,14498113,7070252,5206117,11571098,9706963,2279102,414967,16205392,12477122,13882393,10154123,6623092,2894822,4300093,571823,16096528,12368258,6804532,3076262,13700953,9972683,4408957,680687,15673952,8217412,13350953,5894413,10882802,3426262,8559803,1103263,15637664,8181124,10991666,3535126,13242089,5785549,8596091,1139551]
def src (r : Fin 48) (o : Fin 8) : Fin 8 := ⟨((srcBits[r.val]?.getD 0) >>> (3*o.val))%8,Nat.mod_lt _ (by decide)⟩
def coverData : Array ℕ := #[0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x8700000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf300000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x1100000000000000000000000000000000000000000,0x0,0x0,0x1e30000000000000000000000000,0x29b0026200000000000020000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x177,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2000000,0x0,0x25b0000000000000000000000000000000000000000,0x1ea00000000000000000000000000000000000,0x22300278,0x0,0x0,0x0,0x10f0000000000,0x0,0xfa000000000000000000000000000000000000000000000,0x2990000000000000000000000000000000000000000,0x1ac0022100000,0x267000000000000000000000000000000,0x133001880000000000000980000000000000000000000000,0x29c001310000000000001ff00000000000000000000,0x29a0022400277,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0xf2000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11100000000000000000000000000000000000,0x0,0x0,0x1e200000000000000000000,0x29e0025f000000000000201000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2000000000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x121,0x0,0x26100000000000000000000000000000000000,0x173000000000000083000000000000000000000000000000,0x129,0x0,0x0,0x0,0x1100000,0x0,0x920000000000000000000000000000000000000000,0x29d00000000000000000000000000000000000,0x1af0010b,0x7a0000000000000000000000000,0x2190026300000000000021100000000000000000000,0x1f7000000029f001fb000000000000089000000000000000,0x215000d0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x102000000000000000,0x0,0x0,0x1e700000000000000000000000000000000000000000025a,0x226002790000000000,0x0,0x0,0x0,0x10100000000000000000000,0x0,0x0,0x18200000,0xbf0027f00000000000011a,0x16a0000000000000000000000000000000000000000,0x27200000000000000000000000000000000000,0x27300000000000026f000000000000000000000029100289,0x28d002900017900000001c0,0x0,0x0,0x17f0000000000,0x1270027b00000000000020300000,0xf7000000000000000000000000000000000000000000000,0x20a0000000000000000000000000000000000000000,0x11300000000000000000000002b00028200000,0x124002280010400000002a0002c0,0x1360026a0000000000001f20000000000000000000000000,0xb0002700000000000001f100000000000000000000,0x1f400000002170026c0000000000000000019d001a000269,0x28c0028f000000021400138,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11e0000000000000000000000000000000000000000,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x2f000000000000000000000000000000000000000000000,0x0,0x0,0x25d000000000000000000000000000000,0x23f001700000000000001180000000000000000000000000,0x0,0x0,0x0,0x0,0x1b3,0x0,0x20800000000000000000000000000000000000,0x241000000000000297000000000000000000000000000000,0x2b4,0x20e00000000000000000000,0x14f002600000000000000a7000000000000000,0x242002c700000001c4001510000000000002a30000000000,0x2b3,0x0,0x0,0x0,0x0,0x0,0x0,0x0,0x11f0000000000,0x0,0x1e5000000000000000000000000000000000000000000000,0x1bb0000000000000000000000000000000000000000,0x2b70010900000,0x0,0x0,0x0,0x120000000000000000,0x0,0x0,0x1be0000000000000000000000000000000000000000000fc,0x2bb000ce0000000000,0xf500000000000000000000000000000000000,0x2640000000000001ec000000000000000000000000000000,0x2be002ce00000000000011500000000000000000000002cf,0x122002460010600000,0x0,0x0,0x20500000,0x2b500244000000000000296,0x2ab0000000000000000000000000000000000000000,0x2ae00000000000000000000000000000000000,0x2cd0000000000001a600000000000000000000002af001de,0x1b5002cc002c900000002c5,0x2a8001f900000000000020f00000000000000000000,0x1f600000002ac000a1000000000000210000000000000000,0x1dc001d900000002a6001540000000000000000021200156,0x2cb002c800000002a5,0x0,0x0,0x0,0xc3000000000000000000000000000000,0x0,0x0,0x280000000000000000,0x23c0021f0000000000002b90000000000,0x0,0x1e8000000000000000000000000000000000000000000286,0x2b80000000000000000000000140001970000000000,0x23b000d40028500000002ba0014200000,0x0,0x0,0x27d00000000000000000000,0x23d0021e0000000000002bc000000000000000,0x0,0x23300000,0x2510000000000000000000000237002810000000000000ee,0xc50024d000b600000002bd002550000000000,0x27100000000000000000000000000000000000,0x19100000000000026e000000000000000000000023000287,0x2500018e0000000000000000028a0028e002880000000147,0x22d0022e0000000253000ec0014500000,0x0,0x2a90000000000,0x1600027e00000000000020600000,0x2c1000e30024a00000001d30015e0000000000002c2,0x2aa0000000000000000000000000000000000000000,0x2ad00000000000000000000001ca0023200000,0x24e00000000000000000163000dd0023500000001cd00165,0x24c0024b00000002c4002ca002c600000002c3,0x14c0012f0000000000000a500000000000000000000,0x3e000000014d0012e0000000000000000014b0005c00195,0x6b0015a0000000000000000013d0013e000000004d0015d,0xe100000000000015c0015b00000001d1,0x0]
def idxWord (x : Fin 6561) := ((coverData[x.val/20]?.getD 0) >>> (10*(x.val%20)))%1024
def kind (x : Fin 6561) : Fin 15 := ⟨idxWord x %15,Nat.mod_lt _ (by decide)⟩
def rotId (x : Fin 6561) : Fin 48 := ⟨idxWord x /15%48,Nat.mod_lt _ (by decide)⟩
def digits (x o : ℕ) := x / 3^o %3
def mateBits : Array ℕ := #[188606631453441,188606631453441,205099305870081,205099305870081,205163730379521,188671055962881,188606631453441,204129163354881,188667281089281,205159955505921,188606883111681,205099557528321,188671307621121,188606884094721,204129163358721]
def mate (k : Fin 15) (i : Fin 12) : Fin 12 := ⟨(((mateBits[k.val]?.getD 0) >>> (4*i.val))%16)%12,Nat.mod_lt _ (by decide)⟩
def axisTable : Fin 6 → Fin 3 → Fin 3 := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
def axis (r : Fin 48) := axisTable ⟨r.val/8,by omega⟩
def bit (r : Fin 48) (t : Fin 3) := decide (r.val/2^t.val%2=1)
def octBit (o : Fin 8) (t : Fin 3) := o.val/2^t.val%2
end TwelveBox

namespace TwelveBox
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem lookup_valid : ∀ x : Fin 6561, (∑ o : Fin 8, digits x.val o.val)=12 →
    ∀ o : Fin 8, digits (cnums[(kind x).val]?.getD 0) o.val =
    digits x.val (src (rotId x) o).val := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem demand : ∀ (k : Fin 15) (o : Fin 8),
    Fintype.card {i : Fin 12 // label k i = o} = digits (cnums[k.val]?.getD 0) o.val := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem src_inj : ∀ (r : Fin 48) (i j : Fin 8), src r i = src r j → i=j := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem mate_info : ∀ (k : Fin 15) (i : Fin 12),
    mate k (mate k i) = i ∧ label k (mate k i)=label k i ∧
    ∀ j : Fin 12, i≠j → label k i=label k j → mate k i=j := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem src_axis : ∀ r o t, (if bit r t then 1-octBit (src r o) (axis r t)
    else octBit (src r o) (axis r t))=octBit o t := by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 400000000 in
theorem label_bound : ∀ (k : Fin 15) (i : Fin 12), ((pat k)[i.val]?.getD 0)<8 := by decide +kernel
end TwelveBox

open Finset
namespace TwelveBox

-- The finite selection and ordering lemmas below are from the public R2 reduction.
private theorem select_centers {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (a : α → γ) (b : β → γ) (shift : γ ↪ γ)
    (h : ∀ o, Fintype.card {i // a i = o} ≤ Fintype.card {i // b i = shift o}) :
    ∃ f : α ↪ β, ∀ i, b (f i) = shift (a i) := by
  classical
  let em (o : γ) : {i // a i = o} ↪ {i // b i = shift o} :=
    (Function.Embedding.nonempty_of_card_le (h o)).some
  let mid : (Σ o, {i // a i = o}) ↪ (Σ o, {i // b i = o}) :=
    Function.Embedding.sigmaMap shift em
  refine ⟨(Equiv.sigmaFiberEquiv a).symm.toEmbedding.trans (mid.trans (Equiv.sigmaFiberEquiv b).toEmbedding), ?_⟩
  intro i
  exact (em (a i) ⟨i,rfl⟩).property

private theorem count_sum {α : Type*} [Fintype α] (oct : α → Fin 8) :
    ∑ o, Fintype.card {i // oct i = o} = Fintype.card α := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv oct)



private theorem order_pairs {n : ℕ} (m : Fin n → Fin n) (hm : Function.Involutive m)
    (x : Fin n → ℕ) : ∃ e : Fin n → Fin n, Function.Injective e ∧
    (∀ i, e i = i ∨ e i = m i) ∧ (∀ i, i < m i → x (e i) ≤ x (e (m i))) := by
  let unsorted (i : Fin n) := (i < m i ∧ x (m i) < x i) ∨ (m i < i ∧ x i < x (m i))
  have symm (i : Fin n) : unsorted (m i) ↔ unsorted i := by simp only [unsorted,hm i,or_comm]
  let e (i : Fin n) := if unsorted i then m i else i
  have inv : Function.Involutive e := by
    intro i
    by_cases h : unsorted i
    · simp [e,h,(symm i).2 h,hm i]
    · simp [e,h]
  refine ⟨e,inv.injective,?_,?_⟩
  · intro i
    by_cases h : unsorted i <;> simp [e,h]
  · intro i h
    by_cases h' : x (m i) < x i
    · have s : unsorted i := Or.inl ⟨h,h'⟩
      simpa [e,s,(symm i).2 s,hm i] using h'.le
    · have s : ¬ unsorted i := by simp [unsorted,h',not_lt_of_ge h.le]
      simpa [e,s,show ¬ unsorted (m i) from fun a => s ((symm i).1 a)] using Nat.le_of_not_gt h'



def oct (a : Fin 3 → Fin 512) : Fin 8 :=
  ⟨(a 0).val/256+2*((a 1).val/256)+4*((a 2).val/256),by
    have := (a 0).isLt; have := (a 1).isLt; have := (a 2).isLt; omega⟩
theorem oct_axis (a : Fin 3 → Fin 512) (t : Fin 3) :
    octBit (oct a) t = (a t).val/256 := by
  have := (a 0).isLt; have := (a 1).isLt; have := (a 2).isLt
  fin_cases t
  · change ((a 0).val/256+2*((a 1).val/256)+4*((a 2).val/256))/1%2=(a 0).val/256
    omega
  · change ((a 0).val/256+2*((a 1).val/256)+4*((a 2).val/256))/2%2=(a 1).val/256
    omega
  · change ((a 0).val/256+2*((a 1).val/256)+4*((a 2).val/256))/4%2=(a 2).val/256
    omega
theorem oct_same {a b : Fin 3 → Fin 512} (h : oct a=oct b) :
    CubeTwelve.octant a=CubeTwelve.octant b := by
  funext t
  apply Fin.ext
  exact (oct_axis a t).symm.trans ((congrArg (fun o => octBit o t) h).trans (oct_axis b t))

theorem max_count {b : Fin 12 → Fin 3 → Fin 512}
    (far : ∀ i j, i≠j → 131829 ≤ CubeTwelve.score (b i) (b j)) (o : Fin 8) :
    Fintype.card {i // oct (b i)=o} ≤ 2 := by
  classical
  by_contra! h
  have enough : Fintype.card (Fin 3) ≤ Fintype.card {i // oct (b i)=o} := by rw [Fintype.card_fin]; omega
  let f := (Function.Embedding.nonempty_of_card_le enough).some
  let s (i : Fin 3) : Fin 12 := (f i).val
  have inj : Function.Injective s := fun _ _ h => f.injective (Subtype.ext h)
  have eqv (i j : Fin 3) : CubeTwelve.octant (b (s i)) = CubeTwelve.octant (b (s j)) :=
    oct_same ((f i).property.trans (f j).property.symm)
  have h0 := far _ _ (inj.ne (show (0:Fin 3) ≠ 1 by decide))
  have h1 := far _ _ (inj.ne (show (1:Fin 3) ≠ 2 by decide))
  have h2 := far _ _ (inj.ne (show (0:Fin 3) ≠ 2 by decide))
  rcases CubeTwelve.three_in_octant _ _ _ (eqv 0 1) (eqv 1 2) with h|h|h <;> omega

def flip (f : Bool) (a : Fin 512) : Fin 512 :=
  if f then ⟨511-a.val,by omega⟩ else a

theorem flipdist (f : Bool) (a b : Fin 512) :
    Nat.dist (flip f a).val (flip f b).val=Nat.dist a.val b.val := by
  cases f <;> simp [flip,Nat.dist] <;> omega
theorem flipbit (f : Bool) (a : Fin 512) :
    (flip f a).val/256=(if f then 1-a.val/256 else a.val/256) := by
  cases f <;> simp [flip] <;> omega

set_option maxHeartbeats 4000000 in
theorem geometric (deny : ∀ k : Fin 15, ∀ p, law (pat k) p → fits p (initial (pat k)) → False)
    (b : Fin 12 → Fin 3 → Fin 512) :
    ∃ i j, i≠j ∧ (∑ t, (Nat.dist (b i t).val (b j t).val+1)^2)<131829 := by
  by_contra! far
  let cnt (o : Fin 8) : Fin 3 := ⟨Fintype.card {i // oct (b i)=o}, Nat.lt_succ_of_le (max_count far o)⟩
  have total : ∑ o, (cnt o).val = 12 := by simpa [cnt] using count_sum (fun i => oct (b i))
  let num := (cnt 0).val+3*((cnt 1).val+3*((cnt 2).val+3*((cnt 3).val+
    3*((cnt 4).val+3*((cnt 5).val+3*((cnt 6).val+3*(cnt 7).val))))))
  have bounds := fun i => (cnt i).isLt
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ : (cnt 0).val<3 ∧ (cnt 1).val<3 ∧ (cnt 2).val<3 ∧ (cnt 3).val<3 ∧
      (cnt 4).val<3 ∧ (cnt 5).val<3 ∧ (cnt 6).val<3 ∧ (cnt 7).val<3 :=
    ⟨bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _,bounds _⟩
  let idx : Fin 6561 := ⟨num, by dsimp [num]; omega⟩
  have digit (o : Fin 8) : idx.val/3^o.val%3 = (cnt o).val := by
    fin_cases o
    · change num / 1 % 3 = (cnt 0).val
      dsimp only [num]; omega
    · change num / 3 % 3 = (cnt 1).val
      dsimp only [num]; omega
    · change num / 9 % 3 = (cnt 2).val
      dsimp only [num]; omega
    · change num / 27 % 3 = (cnt 3).val
      dsimp only [num]; omega
    · change num / 81 % 3 = (cnt 4).val
      dsimp only [num]; omega
    · change num / 243 % 3 = (cnt 5).val
      dsimp only [num]; omega
    · change num / 729 % 3 = (cnt 6).val
      dsimp only [num]; omega
    · change num / 2187 % 3 = (cnt 7).val
      dsimp only [num]; omega

  let k := kind idx
  let r := rotId idx
  have dig (o : Fin 8) : digits idx.val o.val=(cnt o).val := digit o
  have cover := lookup_valid idx (by simpa only [dig] using total)
  have need (o : Fin 8) : Fintype.card {i // label k i=o} ≤ Fintype.card {j // oct (b j)=src r o} := by
    rw [demand]
    exact ((cover o).trans (dig (src r o))).le
  obtain ⟨sel,hsel⟩ := select_centers (label k) (fun j => oct (b j)) ⟨src r,src_inj r⟩ need
  let cell (i : Fin 12) (t : Fin 3) := flip (bit r t) (b (sel i) (axis r t))
  have cellbit (i : Fin 12) (t : Fin 3) : (cell i t).val/256=octBit (label k i) t := by
    have h := src_axis r (label k i) t
    have hsel' := hsel i
    change oct (b (sel i))=src r (label k i) at hsel'
    rw [← hsel',oct_axis] at h
    exact (flipbit _ _).trans h
  have reorder (v : Fin 6) (f : Fin 3 → ℕ) : ∑ t, f (axisTable v t) = ∑ t, f t := by
    fin_cases v <;> simp [axisTable,Fin.sum_univ_three] <;> omega
  have cellfar (i j : Fin 12) (ne : i≠j) : 131829≤CubeTwelve.score (cell i) (cell j) := by
    simp only [CubeTwelve.score,cell,flipdist]
    exact (far _ _ (sel.injective.ne ne)).trans_eq (reorder _ (fun t =>
      (Nat.dist (b (sel i) t).val (b (sel j) t).val + 1)^2)).symm
  obtain ⟨ord,oinj,hpair,hsort⟩ := order_pairs (mate k) (fun i => (mate_info k i).1) (fun i => (cell i 0).val)
  let ordered (i : Fin 12) := cell (ord i)
  have tagEq (i : Fin 12) : label k (ord i)=label k i := by
    rcases hpair i with e|e
    · rw [e]
    · rw [e]; exact (mate_info k i).2.1
  have half (i : Fin 12) (t : Fin 3) :
      (ordered i t).val/256=octBit (label k i) t := by
    simpa only [ordered,tagEq] using cellbit (ord i) t
  have ofar (i j : Fin 12) (ne : i≠j) : 131829 ≤ CubeTwelve.score (ordered i) (ordered j) :=
    cellfar _ _ (oinj.ne ne)
  let p (q : ℕ) := if h : q/3 < 12 then (ordered ⟨q/3,h⟩ ⟨q%3,Nat.mod_lt _ (by decide)⟩).val else 0
  have atcell (i : Fin 12) (t : Fin 3) : p (3*i.val+t.val) = (ordered i t).val := by
    have d : (3*i.val+t.val)/3 = i.val := by omega
    have m : (3*i.val+t.val)%3 = t.val := by omega
    simp [p,d,m]
  have xcoord (i : Fin 12) : p (3*i.val)=(ordered i 0).val := by simpa using atcell i 0
  apply deny k p
  · constructor
    · intro i j hij hj
      let a : Fin 12 := ⟨i,by omega⟩
      let d : Fin 12 := ⟨j,hj⟩
      have hf := ofar a d (Fin.ne_of_val_ne hij.ne)
      rw [CubeTwelve.score,Fin.sum_univ_three] at hf
      change 131829 ≤ distTerm p a.val d.val 0 + distTerm p a.val d.val 1 + distTerm p a.val d.val 2
      have e1 (v : Fin 12) : p (3*v.val+1)=(ordered v 1).val := atcell v 1
      have e2 (v : Fin 12) : p (3*v.val+2)=(ordered v 2).val := atcell v 2
      simpa only [distTerm,Nat.add_zero,xcoord,e1,e2] using hf
    · intro i j hij hj same
      let a : Fin 12 := ⟨i,by omega⟩
      let d : Fin 12 := ⟨j,hj⟩
      have sl : label k a=label k d := Fin.ext (congrArg (fun v : Option ℕ => v.getD 0 %8) same)
      have mateEq := (mate_info k a).2.2 d (Fin.ne_of_val_ne hij.ne) sl
      have hs : a < mate k a := mateEq.symm ▸ (show a < d from hij)
      have sort : (ordered a 0).val ≤ (ordered d 0).val := by simpa only [← mateEq] using hsort a hs
      have eqv : CubeTwelve.octant (ordered a)=CubeTwelve.octant (ordered d) := by
        funext t; apply Fin.ext
        exact (half a t).trans ((congrArg (fun o => octBit o t) sl).trans (half d t).symm)
      have gap := (CubeTwelve.double_gaps _ _ eqv (ofar _ _ (Fin.ne_of_val_ne hij.ne))).1 0
      change p (3*a.val)+27 ≤ p (3*d.val)
      rw [xcoord,xcoord]; simp only [Nat.dist] at gap; omega
  · intro q
    by_cases hq : q < 36
    · let a : Fin 12 := ⟨q/3,by omega⟩
      let t : Fin 3 := ⟨q%3,Nat.mod_lt _ (by decide)⟩
      have u := half a t
      have eh : (label k a).val = (pat k)[a.val]?.getD 0 := Nat.mod_eq_of_lt (label_bound k a)
      simp only [octBit,eh] at u
      have ep : p q = (ordered a t).val := by simp [p,a,t,show q/3<12 by omega]
      simp [rd,initial,hq]
      change 256 * (((pat k)[a.val]?.getD 0 / 2^t.val)%2) ≤ p q ∧ p q ≤ 256 * (((pat k)[a.val]?.getD 0 / 2^t.val)%2)+255
      omega
    · simp [rd,initial,hq,p,show ¬q/3<12 by omega]

end TwelveBox

namespace TwelveBox.Fast
-- Two nine-bit endpoints per coordinate.
def field (s slot : Nat) := (s >>> (9*slot)) % 512
def putField (s slot v : Nat) :=
  s ^^^ ((field s slot ^^^ (v%512)) <<< (9*slot))
def low (s q : Nat) := field s (q*2)
def high (s q : Nat) := field s (q*2+1)
def sep (s a b : Nat) (ord : Bool) :=
  let ab := high s b-low s a
  let d := if ord then ab else max ab (high s a-low s b)
  (d+1)*(d+1)
def deny (s a b : Nat) (ord : Bool) :=
  (ord && high s b < low s a+27) ||
  decide (sep s a b ord+sep s (a+1) (b+1) false+sep s (a+2) (b+2) false<131829)
def coarseSeed : Nat := 0xb65b2d76bb5daad569b4da6d168b459ecf67b359acd65b2d92c964b1d8ec762b158ac361b0582c15fafd7ebd5eaf576bb5cae572b75badd6ab55aacd66b158ac55eaf57ab55aab55aad52a954a9d4ea552a9546a350a85429f4fa7d3a9d4da6d36994ca652e974aa552a9349a45229147a3d1a8d46a2d168944a250e8742a150a8341a0502813f9fcfa7d3e9ecf6793c9e4ee773a9d4ea73399c4e271379bcda6d369acd6693499cce6732994c66330984c25f2f974ba5d2d96cb2592b95cae552a94ca651289449e4f26934964b249249247239148a432190482411f8fc7a3d1d8ec72391c8dc6e351a8cc6631188bc5e2f168b4562b148a44e2712894462310884421f0f8743a1b0d86432170b8542a1309844220f078341a0b058241207038140a030180401feff7f3f9fafd7e3f1f6fb7d3e9f2f97c3e1eef77b3d9eaf57a3d1e6f3793c9e2f0783bddeee773b5daec763add6ea74ba5d0e873b9dcce672b91c8e371b89c4e170381bedf6f379badc6e36db6da6d365b0d86bb5dacd56ab51a8d369349a2d06833d9ece66b3598cc65b2994c9643218ec66331588c461b0984c1603017ebe5f2f578bc5dae974b95c2e16eb65b2d568b359ac962b0582bd5cae56ab156ab552a550a853a994aa45228d44a1502813e9e4ea71389b4d26530974ba592a9449a4922904823d1c8d4622d14894421d0c854220d0481401fcfc7d3e1ecf4793c1dcec753a1cce470379b8da6c359a4d06733190c6623017cbc5c2d968b0572a950a45027934984a241188842200f8783a1c0d86630170ac5024100702e10
def fineSeed : Nat := 0xfffffffffffffffffffffffffffffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeedddddddddddddddddddddddddddcccccccccccccccccccccccccbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaaaaaa9999999999999999999888888888888888887777777777777776666666666666555555555554444444443333333222221110
def rootHint (x : Nat) :=
  if x<256 then (fineSeed >>> (4*x)) % 16 else
  let seed := (coarseSeed >>> (9*(x/256))) % 512
  let mid := (seed+x/seed)/2
  let v := (mid+x/mid)/2
  if x<v*v then v-1 else v
def root (x : Nat) :=
  let v := rootHint x
  if v*v ≤ x then v else 0
def contract (s a b g : Nat) :=
  let hi := high s b-g
  let lo := low s a+g
  let s := if hi < high s a then putField s (2*a+1) hi else s
  if low s b < lo then putField s (2*b) lo else s
def improve (s a b g : Nat) (ord : Bool) :=
  if ord || high s a < low s b+g then contract s a b g
  else if high s b < low s a+g then contract s b a g else s
def improveIf (doIt : Bool) (s a b g : Nat) (ord : Bool) :=
  if doIt then improve s a b g ord else s
def update (mode s a b : Nat) (ord : Bool) :=
  let gx := root (131828-sep s (a+1) (b+1) false-sep s (a+2) (b+2) false)
  let s := improveIf (mode%2==1) s a b (if ord then max 27 gx else gx) ord
  let s := improveIf (mode/2%2==1) s (a+1) (b+1) (root (131828-sep s a b ord-sep s (a+2) (b+2) false)) false
  improveIf (mode/4%2==1) s (a+2) (b+2) (root (131828-sep s a b ord-sep s (a+1) (b+1) false)) false
def cutL (s q v : Nat) :=
  if s=0 || v<low s q then 0 else
    if v<high s q then putField s (2*q+1) v else s
def cutR (s q v : Nat) :=
  if s=0 || high s q≤v then 0 else
    if low s q≤v then putField s (2*q) (v+1) else s

def next : List Nat → Nat × List Nat
  | [] => (4095,[])
  | w::ws => (w%4096, if w<8192 then ws else (w/4096)::ws)
def pairOrder (mask i j : Nat) := i+1==j && ((mask >>> i)%2 == 1)
def run (mask : Nat) (exits : List Nat) : Nat → List Nat → List Nat → List Nat
  | 0,_,st => st
  | n+1,code,s::st =>
    let op := next code
    let z := op.1
    if z<2048 then
      let i := z%16
      let j := z/16%16
      if i<j && j<12 then
        let ord := pairOrder mask i j
        if z<256 then
          if s=0 || deny s (3*i) (3*j) ord then run mask exits n op.2 st else s::st
        else
          let v := update (z/256) s (3*i) (3*j) ord
          run mask exits n op.2 (v::st)
      else s::st
    else if z<2084 then
      let q := z-2048
      let op2 := next op.2
      run mask exits n op2.2 (cutL s q op2.1 :: cutR s q op2.1 :: st)
    else if exits[z-2084]? == some s then run mask exits n op.2 st else s::st
  | _+1,_,[] => []
def maskOf (k : Fin 15) := (#[1365,1365,341,341,85,1109,1365,661,1173,149,1301,277,1045,1285,657] : Array Nat)[k.val]?.getD 0
end TwelveBox.Fast

namespace TwelveBox.Fast
def fitsN (p : Nat → Nat) (s : Nat) : Prop :=
  ∀ q, q<36 → low s q ≤ p q ∧ p q ≤ high s q

theorem fieldBit (s slot z : Nat) :
    (field s slot).testBit z = (decide (z<9) && s.testBit (9*slot+z)) := by
  simp only [field,show (512:Nat)=2^9 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem field_put (s dst v slot : Nat) :
    field (putField s dst v) slot = if slot=dst then v%512 else field s slot := by
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases small : z<9
  · by_cases same : slot=dst
    · subst dst
      simp [fieldBit,putField,small,show (512:Nat)=2^9 by decide]
    · by_cases lt : slot<dst
      · have h : ¬9*slot+z≥9*dst := by omega
        simp [fieldBit,putField,small,same,h]
      · have h : 9*dst ≤ 9*slot+z := by omega
        have big : ¬9*slot+z-9*dst<9 := by omega
        have vb : (v%512).testBit (9*slot+z-9*dst) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show v%512<2^9 from Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [fieldBit,putField,small,same,h,big,vb]
  · have vb : (v%512).testBit z = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show v%512<2^9 from Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide) (by omega)))
    split <;> simp [fieldBit,small,vb]

theorem high_small (s q : Nat) : high s q<512 := Nat.mod_lt _ (by decide)
theorem fit_putLo {p s} (fit : fitsN p s) (q v : Nat) (vmax : v < 512) (hv : v≤p q) :
    fitsN p (putField s (2*q) v) := by
  intro k hk
  have g := fit k hk
  have ne : k*2+1≠2*q := by omega
  by_cases eq : k=q
  · subst k
    simp only [low,high,field_put,if_neg ne,show q*2=2*q by omega,if_pos rfl,Nat.mod_eq_of_lt vmax]
    exact ⟨hv,by simpa [high,Nat.mul_comm] using g.2⟩
  · have ne2 : k*2 ≠ 2*q := by omega
    simpa only [low,high,field_put,if_neg ne,if_neg ne2] using g

theorem fit_putHi {p s} (fit : fitsN p s) (q v : Nat) (vmax : v < 512) (hv : p q≤v) :
    fitsN p (putField s (2*q+1) v) := by
  intro k hk
  have g := fit k hk
  have ne : k*2≠2*q+1 := by omega
  by_cases eq : k=q
  · subst k
    simp only [low,high,field_put,if_neg ne,show q*2+1=2*q+1 by omega,if_pos rfl,Nat.mod_eq_of_lt vmax]
    exact ⟨g.1,hv⟩
  · have ne2 : k*2+1≠2*q+1 := by omega
    simpa only [low,high,field_put,if_neg ne,if_neg ne2] using g

theorem root_le (x) : root x * root x ≤ x := by
  unfold root; dsimp only; split
  · assumption
  · simp

def term (p : Nat → Nat) (a b : Nat) := (Nat.dist (p a) (p b)+1)^2

theorem term_le {p s} (fit : fitsN p s) (a b : Nat) (ha : a<36) (hb : b<36) (ord : Bool)
    (order : ord=true → p a≤p b) : term p a b ≤ sep s a b ord := by
  have A := fit a ha; have B := fit b hb
  simp only [term,sep,←sq]
  apply Nat.pow_le_pow_left
  cases ord with
  | true => have := order rfl; simp only [if_true,Nat.dist]; omega
  | false => simp only [Bool.false_eq_true,if_false,Nat.dist]; omega

def pairLaw (p : Nat → Nat) (a b : Nat) (ord : Bool) : Prop :=
  (131829 ≤ term p a b + term p (a+1) (b+1) + term p (a+2) (b+2)) ∧
  (ord=true → p a+27≤p b)

theorem no_deny {p s a b ord} (l : pairLaw p a b ord) (ha : a+2<36) (hb : b+2<36)
    (fit : fitsN p s) : deny s a b ord=false := by
  have X := fit a (by omega); have Y := fit b (by omega)
  have one := term_le fit a b (by omega) (by omega) ord (fun o => by have := l.2 o; omega)
  have two := term_le fit (a+1) (b+1) (by omega) (by omega) false (by simp)
  have three := term_le fit (a+2) (b+2) ha hb false (by simp)
  have large := l.1
  unfold deny
  cases ord
  · simp; omega
  · have := l.2 rfl; simp; omega

theorem required_gap (x y u v : Nat) (far : 131829 ≤ (Nat.dist x y+1)^2+u+v) :
    root (131828-u-v) ≤ Nat.dist x y := by
  have h := root_le (131828-u-v)
  by_contra! small
  have sqle := Nat.pow_le_pow_left (show Nat.dist x y+1≤root (131828-u-v) by omega) 2
  simp only [sq] at sqle far
  by_cases h1 : u+v ≤ 131828
  · omega
  · have hz : 131828-u-v=0 := by omega
    rw [hz] at h small
    have := Nat.mul_pos (show 0<root 0 by omega) (show 0<root 0 by omega)
    omega

theorem fit_contract {p s a b g} (fit : fitsN p s) (ha : a<36) (hb : b<36)
    (gap : p a+g≤p b) : fitsN p (contract s a b g) := by
  have A := fit a ha; have B := fit b hb
  have L := high_small s a; have R := high_small s b
  have hi : p a ≤ high s b-g := by omega
  have lo : low s a+g ≤ p b := by omega
  let s' := if high s b-g<high s a then putField s (2*a+1) (high s b-g) else s
  have fit' : fitsN p s' := by
    dsimp only [s']; split
    · exact fit_putHi fit _ _ (by omega) hi
    · exact fit
  change fitsN p (if low s' b < low s a+g then putField s' (2*b) (low s a+g) else s')
  split
  · exact fit_putLo fit' _ _ (by omega) lo
  · exact fit'

theorem fit_improve {p s a b g} (fit : fitsN p s) (ha : a<36) (hb : b<36) (ord : Bool)
    (order : ord=true → p a ≤ p b) (gap : g≤Nat.dist (p a) (p b)) :
    fitsN p (improve s a b g ord) := by
  have A := fit a ha; have B := fit b hb
  unfold improve; simp only [Nat.dist] at gap
  split
  · rename_i test
    rcases Bool.or_eq_true_iff.mp test with bo|lt
    · have := order bo; apply fit_contract fit ha hb; omega
    · have := of_decide_eq_true lt; apply fit_contract fit ha hb; omega
  · split
    · apply fit_contract fit hb ha; omega
    · exact fit

end TwelveBox.Fast

namespace TwelveBox.Fast
theorem bounded_improve {p s a b g} (fit : fitsN p s) (ha : a<36) (hb : b<36) (flag ord : Bool)
    (order : ord=true → p a ≤ p b) (gap : g≤Nat.dist (p a) (p b)) :
    fitsN p (improveIf flag s a b g ord) := by
  cases flag
  · exact fit
  · exact fit_improve fit ha hb ord order gap

set_option maxHeartbeats 6000000 in
theorem fit_update {p s a b ord} (l : pairLaw p a b ord) (ha : a+2<36) (hb : b+2<36)
    (fit : fitsN p s) (mode : Nat) : fitsN p (update mode s a b ord) := by
  have ordG : ord=true → p a≤p b := fun h => by have := l.2 h; omega
  have far := l.1
  let gx (z) := root (131828-sep z (a+1) (b+1) false-sep z (a+2) (b+2) false)
  let gy (z) := root (131828-sep z a b ord-sep z (a+2) (b+2) false)
  let gz (z) := root (131828-sep z a b ord-sep z (a+1) (b+1) false)
  have x (z) (f : fitsN p z) : gx z ≤ Nat.dist (p a) (p b) := by
    apply required_gap
    have h1 := term_le f (a+1) (b+1) (by omega) (by omega) false (by simp)
    have h2 := term_le f (a+2) (b+2) ha hb false (by simp)
    change 131829 ≤ term p a b + _ + _
    omega
  have y (z) (f : fitsN p z) : gy z ≤ Nat.dist (p (a+1)) (p (b+1)) := by
    apply required_gap
    have h0 := term_le f a b (by omega) (by omega) ord ordG
    have h2 := term_le f (a+2) (b+2) ha hb false (by simp)
    change 131829 ≤ term p (a+1) (b+1) + _ + _
    omega
  have zed (z) (f : fitsN p z) : gz z ≤ Nat.dist (p (a+2)) (p (b+2)) := by
    apply required_gap
    have h0 := term_le f a b (by omega) (by omega) ord ordG
    have h1 := term_le f (a+1) (b+1) (by omega) (by omega) false (by simp)
    change 131829 ≤ term p (a+2) (b+2) + _ + _
    omega
  let gap := if ord then max 27 (gx s) else gx s
  have gd : gap≤Nat.dist (p a) (p b) := by
    have lower := x s fit
    dsimp only [gap]
    split
    · apply max_le _ lower
      have := l.2 (by assumption)
      simp only [Nat.dist]; omega
    · exact lower
  let s1 := improveIf (mode%2==1) s a b gap ord
  have h1 : fitsN p s1 := bounded_improve fit (by omega) (by omega) _ ord ordG gd
  let s2 := improveIf (mode/2%2==1) s1 (a+1) (b+1) (gy s1) false
  have h2 : fitsN p s2 := bounded_improve h1 (by omega) (by omega) _ false (by simp) (y s1 h1)
  unfold update
  exact bounded_improve h2 ha hb _ false (by simp) (zed s2 h2)

theorem split_good {p s} (fit : fitsN p s) (nonzero : s≠0) (q v : Nat) (hq : q<36) :
    fitsN p (cutL s q v) ∨ fitsN p (cutR s q v) := by
  have bound := fit q hq
  have top := high_small s q
  by_cases left : p q ≤ v
  · left; unfold cutL
    rw [if_neg (by simp [nonzero,show ¬v<low s q by omega])]
    split
    · exact fit_putHi fit _ _ (by omega) left
    · exact fit
  · right; unfold cutR
    rw [if_neg (by simp [nonzero,show ¬high s q≤v by omega])]
    split
    · exact fit_putLo fit _ _ (by omega) (by omega)
    · exact fit

theorem law_pair {pat p} (l : law pat p) (i j) (ij : i<j) (jj : j<12) :
    pairLaw p (3*i) (3*j) (pat[i]?==pat[j]?) := by
  constructor
  · simpa only [term,distTerm,Nat.add_zero] using l.1 i j ij jj
  · intro e; exact l.2 i j ij jj (beq_iff_eq.mp e)

theorem nz_of_law {pat p} (l : law pat p) (fit : fitsN p 0) : False := by
  have zero (q : Nat) (hq : q<36) : p q=0 := by
    have h := (fit q hq).2
    simpa [high,field] using h
  have h := l.1 0 1 (by decide) (by decide)
  norm_num [distTerm,zero] at h

theorem mask_valid : ∀ (k : Fin 15) (i j : Fin 12), i<j →
    pairOrder (maskOf k) i.val j.val = ((pat k)[i.val]? == (pat k)[j.val]?) := by decide +kernel

theorem at_pair {k : Fin 15} {p} (l : law (pat k) p) {i j : Nat} (hij : i<j) (hj : j<12) :
    pairLaw p (3*i) (3*j) (pairOrder (maskOf k) i j) := by
  have h := mask_valid k ⟨i,by omega⟩ ⟨j,hj⟩ hij
  rw [show pairOrder (maskOf k) i j = _ from h]
  exact law_pair l _ _ hij hj

def NoFit (k : Fin 15) (s : Nat) := ∀ p, law (pat k) p → fitsN p s → False
def AllGone (k : Fin 15) : List Nat → Prop
  | [] => True
  | s::ss => NoFit k s ∧ AllGone k ss
theorem already_gone {k s ss} (h : AllGone k ss) (mem : s∈ss) : NoFit k s := by
  induction ss with
  | nil => simp at mem
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact h.1
    · exact ih h.2 m

theorem run_live {k : Fin 15} {p} {xs : List Nat} (l : law (pat k) p) (gone : AllGone k xs) :
    ∀ (n : Nat) (code st : List Nat), (∃ s ∈ st, fitsN p s) →
      ∃ s ∈ run (maskOf k) xs n code st, fitsN p s := by
  intro n; induction n with
  | zero => intro code st h; exact h
  | succ n ih =>
    intro code st h
    rcases st with _|⟨s,st⟩
    · simp at h
    simp only [run]
    split
    · split
      · rename_i v
        obtain ⟨ij,jj⟩ := Bool.and_eq_true_iff.mp v
        have hij := of_decide_eq_true ij
        have hj := of_decide_eq_true jj
        have pair := at_pair l hij hj
        have ha : 3*((next code).1%16)+2<36 := by omega
        have hb : 3*((next code).1/16%16)+2<36 := by omega
        split
        · split
          · rename_i bad
            apply ih
            obtain ⟨u,hu,f⟩ := h
            rcases List.mem_cons.mp hu with rfl|hu
            · rcases Bool.or_eq_true_iff.mp bad with z|b
              · have h0 := of_decide_eq_true z; subst u
                exact (nz_of_law l f).elim
              · exact Bool.noConfusion (b.symm.trans (no_deny pair ha hb f))
            · exact ⟨u,hu,f⟩
          · exact h
        · apply ih
          obtain ⟨u,hu,f⟩ := h
          rcases List.mem_cons.mp hu with rfl|hu
          · exact ⟨_,List.mem_cons_self,fit_update pair ha hb f _⟩
          · exact ⟨u,.tail _ hu,f⟩
      · exact h
    · split
      · rename_i upper
        apply ih
        obtain ⟨u,hu,f⟩ := h
        rcases List.mem_cons.mp hu with rfl|hu
        · have ne : u ≠ 0 := fun e => nz_of_law l (e ▸ f)
          rcases split_good f ne ((next code).1-2048) _ (by omega) with lo|hi
          · exact ⟨_,List.mem_cons_self,lo⟩
          · exact ⟨_,.tail _ List.mem_cons_self,hi⟩
        · exact ⟨u,.tail _ (.tail _ hu),f⟩
      · split
        · rename_i saved
          apply ih
          obtain ⟨u,hu,f⟩ := h
          rcases List.mem_cons.mp hu with rfl|hu
          · have mem := List.mem_of_getElem? (beq_iff_eq.mp saved)
            exact (already_gone gone mem p l f).elim
          · exact ⟨u,hu,f⟩
        · exact h

theorem closeBox {k : Fin 15} {s : Nat} (xs code : List Nat) (n : Nat) (gone : AllGone k xs)
    (checked : run (maskOf k) xs n code [s] = []) : NoFit k s := by
  intro p l f
  obtain ⟨u,hu,_⟩ := run_live l gone n code [s] ⟨_,List.mem_singleton_self _,f⟩
  simp [checked] at hu

def roots : Array Nat := #[0xffc01fe00ffc03ff007f803ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff007f803ff007f803ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe007f803ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f803ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00,0xffc03ff00ffc03ff00ffc01fe00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe007f803ff007f801fe007f801fe007f801fe00]
theorem rootData : ∀ (k : Fin 15) (q : Fin 36),
    (low (roots[k.val]?.getD 0) q.val,high (roots[k.val]?.getD 0) q.val) =
      rd (initial (pat k)) q.val := by decide +kernel
theorem rootFits {k : Fin 15} {p} (f : fits p (initial (pat k))) :
    fitsN p (roots[k.val]?.getD 0) := by
  intro q hq
  have e := rootData k ⟨q,hq⟩
  have h := f q
  rw [←e] at h
  exact h
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b0x0 : Nat := 0xffc01fe00ffc6fff807f803c900bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x0 : NoFit 0 b0x0 :=
  closeBox [] [
0x125035416517617f81617f8230542501101657542514802507761657544802504963761654964952980985b95a84986ba6a91ba0a93ba2b74b67761657544b63764851654b61654b63b917f82348529807f81c19817f81a17f813,
0x17766635324b32631324b626237626309141029545445005435141045449119045007f8111102501102513542501651728120211101324915984b34b24901b95985ba1b918d8210321212734b2272491131121310261250110251,
0x14504104801102501102513542501651728120a87987ba4b96a95982955654a617617f8162ba2a80763625326631324762624b63762630543514104911904501104542501104852513542501651728122ba2a807f81f1a81ba062,
0x13a808439817f81a2ba0766b72942ba5a907f81f1ba0915102514902401107984911b97982b71b92b72944901b92b72941b92b717f82357517f81629445407f81115417f80d0627766635324b32631324a6262376263095791351,
0x14902504b71757544b71754b74851754b74851754b717f8163b917f82348529807f81c19817f81a09879566517607656529504051049169024079849008d81b57517f8162954540543753642546766651760b97987ba4b96a9598,
0x11b95985ba1b918d82117f82317f8160547956ba6a91ba0ba3a949501025158065075448025008d80f3b917f8234952980985b95a84986ba6a91ba075754676665464354484164176051310754491251480250110175754491251,
0x11728064b32730314211105981924914905981b21924320315211105b35324914905985b319343207f80813218d8090547955753543731924725321753544b327213217535427337617527218d8150211101324915984b34b2490,
0x117535437617518d8152ba2a807f81f1a81ba0726320325920527325b20727211104a24914903ba1b94b307f82207f81c03131062111049011049159849008d81b0b92b739575457255233207f8080ba7a23ba4b73b253207f807,
0x155071008d80307f8040955980107912511105a97984905a907f81c08575408d80f0107507100767755657503104800728000ba5b97a959839051007f80105031007f80217525107f81107f8054b7021110132251354273272250,
0x12504a51753544a51753542514a50ba5b97a959839575408d80f0a95900a87987ba4b96a959807f81c08051007f80105031007f80225107f81107f8052ba2a80985910517915a907f81c08171008d8030915982913104a1095791,
0x12b70211101324915984b34b24901b95985ba1b918d82117f82347646407f8141641760547513104a109879175171008d8030503105957914905a909859107f81c08171008d80307f8040917984912511102a91984a5295175354,
0x104171008d80305135445119051026105475171008d80307f80509535401045179065011077636575425036507f81109479829408d81b01075071008071079859024007280007637576535455031007f8021b949107f81c07f804,
0x135407f81104031007f80209051007f80149107f81c07f80417f8234764640947985a90a87987ba4b96a959807f81c2ba3a809879566535405476557636507f8116b72ba07f81f1ba09859105435109175136507f8111b907f81c,
0x171008d80309879568575475129536505435107f81104171008d80307f8050542513503104651544914901b95982964951101b95982964901101b95982964914901b959829609859535459579808d81b065350064754776275665,
0x10547955a97984955a90a87987ba4b96a959807f81c2ba2a808575436506475477627566535407f8112a807f81f1a81ba098591261054751] 784 trivial (by decide +kernel)
private def b0x1 : Nat := 0xffc01fe00ffc6fff007f803c900bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00bfc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x1 : NoFit 0 b0x1 :=
  closeBox [] [
0x149008d81b07280c0a84a12911102a92982944914905981a91ba17f8230427322734a22621327ba1a95984a34a27ba1a92a62964765640ba7b77ba1a95982945ba1a92a72941a92a747629456407f81417617f81617f80d17f820,
0x13654a62942ba1a92b71ba17f8235750ba7a666517617f81645407f8111540211102621322412403761643542632623761640622324a66a30ba5a22322ba6a307f81f1324a34a25ba1a9098591141690310294490240110491598,
0x149011049159849008d81b0957984903a92a51ba17f82357507577636425467666517617f8164540966656735633322a34a22522ba2a74a31324a34a25ba1a909859131069011029829449159849008d81b0a63a95a87984a6776,
0x10a93ba4b63760ba7a93ba4b60625327761644932634922627761640728141728120865764b717f81648407280c4b63b917f82348429807f81c19817f81a17f80d0657622322734a31324a34a25ba1a9098591690210240110295,
0x108d81b2b70a76ba1b91a87982946b22627ba1b94b218d8212b747629446407f81416417617f81617f82309141049011004131049104161008d8032404802400728001644964942980985b95a84986ba6a91ba0a93ba4b6376164,
0x14915984b34b24901b95985ba1b918d82107280c0626320b25322621728062734b32730322634b226213218d8091b92b62964764640547655542940917982b75765912611101b97982b74914901b907281c054465684154798294,
0x108d8030b353212104071008d80349107f80407f80807f81c01076169031029449024011049159849008d81b0b26320986943925324914905982633b21925322621728062634b306323226213218d80907f814172812021110132,
0x13761643542632623761640627766635324b32631324b62623762630b25320767965762621728060b353212104171008d8034910603403100b373232141049111024007280007f80407f8080b27321922620b3532121491041310,
0x10a949107f81c07f80404171016106074071008064007280009849657626139051007f80104031007f8020b757617f81607f80407f80548416448416448416407f8144841641728122ba2a807f81f1a81ba021110262132241240,
0x12624b63762630761647546621324b66761756654841643542632624b67764841640417101610965980a949107f81c07f8040965980403104905a907f81c24107f80507e80e0615910417915a907f81c04171008d8030966a9598,
0x109859107f81c04071008d80307f8040617417101614807101610a071009064007280008051007f80104031007f80207f80407f8054a61641728120ba5b97a95986a91982945644764a617617f8162ba2a8076362532663132476,
0x107577636425467666517617f81645409879677647566537603266366277636507f81457507577636425467666517617f81645407f8111540627766635324b32631324a62623762630613413104a146104171008d8030947915a9,
0x11728060727320b677636507636207f81417280607f8080737322736b21927326b21920636b305373218d80907333207f80b0b353207f80a07f80807f8071b929509859169021024011029549011049159849008d81b17f823575,
0x10a677636506475477647566526437607f8143ba0b677636506475477647566526437607f8143ba07f81f0b2732032792252] 716 trivial (by decide +kernel)
private def b0x2 : Nat := 0xffc01fe00ffc6eff007f803c900ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x2 : NoFit 0 b0x2 :=
  closeBox [] [
0x108065011028647646545425125048535416517617f8160527323544b32634a22621327764a51653544b32632627761654a64a52ba0767b77761653543764851654b64851654b64852ba2a807f81f1a81ba17f82317f81a17f813,
0x14b717617f8163b90767a66a91ba17f82329807f81c1980211104a21324814805ba1a85984a34a25ba1a80a24322a647666307636243247666307f81413226326237616505435165051048025011048525135425008d80f072818,
0x125135425008d80f0957545ba2a747656549617617f8163b90b97ba5a84986ba6a91ba17f8232980763624325ba6a91a36631324762632624b637616505435151049165011045425148535425008d80f0326a36a27ba5a92a6476,
0x11757544a12512501750728110a939848535408d80f4b70986841647542a919877648517518d8154853a817f81a4b72ba07f81f1ba17f82317f8160a97a24324b3263132263262376165054351450410480250110480250110495,
0x118d80907f81f17281e07281802111013225135427327225017535437617518d81517f81a0726320723324a21728062734b32730a34324a213218d8091754a74a52ba0a86987ba4b96a91980987a93984850981b96a91984b7485,
0x10727321524a20733321212a125108151008d80307333212108071008d80325107f80507f80707f81105435165051048025011048525135425008d80f0726320857545523323544a35721523324a21728064a32730a34324a2132,
0x11980211104a21324814805ba1a85984a34a25ba1a80a27ba6a76a33322a74a32731324a25ba4a30727320547a53ba4a21728064a207333212108171008d8032510a078025051007373252121025111048007280007f80507f807,
0x14a207f81f07f8070326721520a367305377373218d8090ba4a55543a325253207f80a07333207f80b07f80707f8081754b71754b71754b717507f8114b717505435151049165011045425148535425008d80f2b929807f81c1b9,
0x12732721324912512501104b73764851757542732722512504b74851750326721520a55ba0a94a207f81f07f8070a55ba0326a37a27ba5a907f81f27207f80807d8170727320525a20527a27ba5a907f81f1728060327a25ba0a9,
0x15a207f81f17280607f8070527324b32736721527326721520a367309373218d8090b353207f80a07333207f80b07f80707f80849517505435145041048025011048025011049525135425008d80f2b9298054350510485175754,
0x16800728000a535455064031007f80208051007f80107f80507f8042841a82841a82841a807f81f2841a817281e17f81a56406465477627566515417f80d47607f8141760727320327523324924521728060737320a77ba5a90ba,
0x16a91a85982a72844a34a27ba1a80417101a10a535406525107f81107f8050a535408051025036507f81148107f80407e81905435108175136507f81104171008d8030a566535406525107f81107f8050817101a1010750710040,
0x15a87ba2b96a95ba07f81f3b90a92ba2b71ba17f8232980986955856653540b77763657542b757636507f8112b73b90985a83a76a91ba17f82329807f81c1980ba5a23326a31322ba2a74a25ba4a30ba6a21a86982a71326ba1b9,
0x107f8050a17817101a12407101a106071005068007280004031007f80208051007f80107f80507f8041a82a617281e0763757653546651544853a82ba2a61ba17f82317f81a56406465477627566515417f80d4760a77ba5a9098,
0x109575436506475477627566535407f81129808575436506475477627566535407f81129807f81c1980763656542726621522322731324a31324a25ba4a30107a158126108171008d80308575136505435107f81104171008d803] 791 trivial (by decide +kernel)
private def b0x3 : Nat := 0xffc01fe00ffc6eff007f803c900ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x3 : NoFit 0 b0x3 :=
  closeBox [] [
0x12b73a77762756651540985a87ba3b96a95ba3b90b73ba17f8232980546845a929807f81c1980a35322734a22621327ba1a82844a27ba1a82a72844a35ba1a82a72841a828417f81a56417f80d2a747607f81417617f81617f813,
0x17764841644a32634a22627764841644b63764841644b648416448417f80d3a817f81a4b62ba07f81f1ba17f8230ba7a67762756651540735326a32734a27ba4a30545652a617281e0b63ba17f82356417f80d2a64760a26625ba,
0x180007280c07281817f80d17f81a0a86987ba4b96a91980325b36632627764b32630983a94a61728123a817f81a4a62ba0a86987ba4b96a91980327627765756654a22623764b71751540637324a22621327761644b34a2262132,
0x116034021007f8041100205321a162113226313226237626301036108166134101078156125177616455424007f80e07f8141728120843a83a677628456154131007f80509879139848438151007f80404161008d803480240072,
0x180a1a84a207f81f07f80728407281847545407f8111751540211104a21324814805ba1a85984a34a25ba1a8021110262132241240376164354263262376164032120263262132376262161376263161141210032121263262376,
0x173207636208276277636507f8141728060647627320623761a346253225217280607f8080a77ba2a70a637603266346277636507f81417281e0737327a327303276373218d8090ba7a677657566567356333207f80b0a353207f,
0x10a67763650ba4a67762a54756657ba4a637607f8142a517281e06536303276277647566536237607f81407333207f80b0a353207f80a4a207f81f07f8074754540214a22521322511105ba1a82a74a34a24814805ba1a8598072,
0x10985a87ba3b96a96b33a353207f80a06333207f80b16426207f81407f80848407280c17f80d2b929807f81c1b91980647627320ba5a22521728060727320b63ba7a677636507636207f81417280607f8080326a31324a27ba4a3,
0x11324912411103761642632622403761643542410b27320ba5a20427a27ba5a907f81f1728060a87a27320a25ba2a233249217280607f8070b67760a65ba0326a32a27ba5a907f81f1728120847647633324b303276373218d809,
0x16a95a25ba07f81f0b353207f80a06333207f80b26207f81407f80807280c17f80d2b92980b677636506475477647566526437607f8145754540a66656ba5a92a637606555477636507f81457568445407f811154021510492262,
0x13542632623761640a87a27627320767623324921728060b27320403207a27ba5a90ba5a207f81f17280607f8070623325a36635ba3a67760a67ba5a90637a35327ba2b96a95a25ba07f81f2624961728120a95a30327a27ba2b9,
0x13540a939848407280c17f80d3a817f81a4b72ba07f81f1ba17f82317f8160a87a659677636506475477647566526437607f8146955754540a77ba5a90985a87ba2b96a95ba07f81f57507f811154021110262132241240376164,
0x17765657544a737616548425416537618d81507280c07281817f81a17f80d0765653542734a74a63761654a61762734b32730a34324a213218d8090a677618d8154a72ba0a86987ba4b96a91980b67761651540657b6776165484,
0x15a108152107f80404132107f8053a35323a83a353207f8074a21728062730a34324a213218d8090726320815210207101a107f80404071032107f8053324a35723324a21728064a32730a34324a213218d80907f81f17281e0a7,
0x11980211104a21324814805ba1a85984a34a25ba1a80416405103542414801101652403761653542410a27ba6a76a33322a74a32731324a25ba4a30722320767623327a75764b34a27723323ba4b34a25723324a74b33ba4a2010,
0x181f1728060a87a27320a25ba2a233249217280607f8070767733324b30327a377373218d8090985a87ba2b96a95ba0a95a307f81f07f80a05275457274223207677323207f80713207f80b07f80848407280c2b929807f81c1b9,
0x118d8090623325764b32735723324b30327a357273218d80907f80a0216a15ba3b96a92a75ba2a757223207677323207f80713207f80b07f8082b92980545654843547761654b73761651743540b27320ba5a20427a27ba5a907f,
0x13a74766730727326733724324763a367307f8171322722733761651540327727320ba7a23723324921728060b27320a77ba5a90ba5a207f81f17280607f8070763730a95a30327a27ba2b96a95a25ba07f81f27207f817093732,
0x10985946843986844540217a27215105a93982a777656536434168041019847646545448044007f80e2401102412403541651760a24325ba2b7] 983 trivial (by decide +kernel)
private def b0x4 : Nat := 0xffc01fe00ffc6fff007f803c900ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x4 : NoFit 0 b0x4 :=
  closeBox [b0x2,b0x3] [
0x166307636243247666307f81413226326237616505178141068545445008079848178045007f81111025011025135425008d80f08065011028647646545425125048535416517617f81617f82317f81317f81a82417f82017f810,
0x13753642546766651760947981a91ba0655762b70526b21321b82b74b34b25ba18d82117f82357517f81628445407f81115417f80d08165121058568008171058168055021068007f8191104814805981a91ba0527b24322b6476,
0x127225017535437617518d81517f81617f8230753855986762953856651760547b57ba3a95a87982ba3a92a51ba0765652850102514802501100857983a95982955ba1a919848024007280007281817f82357517f816285454054,
0x173215207f80807373252107f80751038125051025108161008d80325048007280007f81105435165051048025011048525135425008d80f0728180b26b33325ba1a95982734b21321a94b35ba4b218d821021110132251354273,
0x15984a74b34814807ba1a92b74ba1a95980512102501100757765655542515102404b727616555425103235207212007f8080b252107f80757555031057555031007f80525108141008d803480072800051210250110072321031,
0x107280005456477627566535406535007f81107f8020917982b76847b138141009878041007f80511007f80107f8042b70ba3b76b22621325ba1a95984b21321a94b35ba4b218d82147646407f8141641760736b31311107ba3a9,
0x151038124051024007280007f80207637576535466535448538141008678041007f80511007f80107f80447646405435108175136507f81104171008d80305135445158051026105475171008d80307f805010750710098580240,
0x121068007f8191104814805981a91ba05475151058126105475171008d80308575475136505435107f81104171008d80307f80506071009858006535005078075066535407f81148107f819072800010750710091398381480240,
0x159806555428407281817f81a56417f80d2b747607f81417617f81617f82317f81382517f8200547523325b22322b30ba3a95b23325b92a95b22322ba2b307f8224b31324b24b35ba1a9198081651210585680081710581680550,
0x11324805ba1a94984b34b21a95ba18d82107281807280c17f80d17f81a0ba3a95982b62a65ba1a92a61ba4b32730322634b226213218d8090a67ba18d8212b64760b26627ba3b77762756651540a77ba1a91980a97a72847ba1a9,
0x108152107f80456456333256333207f8082621728064b306323226213218d8090b263204132102071016107f80504071052107f8045322633b25322621728062634b306323226213218d80907f8141728120b67ba3a97982b6284,
0x10211102621322412403761643542632623761640816803105984812401101a94805ba1a95984810627766635324b32631324b62623762630b24320ba7b26a22625325ba3b65762732b226253227357626201036104132107f805,
0x17320623765b346253225217280607f8080ba5b327303276373218d8090a95982a629638677647566537606536307f81407f80b0927986b72843b27824320ba7b343207f80813207f80a07f80728407281847545407f811175154,
0x15323ba4b32733b253227303276373218d80907f80b0216613765756654b63764b63b24320b57b343207f80813207f80a07f8074754540847983a95987ba1a92b75ba1a959807273207636208276277636507f814172806064762,
0x14805981a91ba0b26622325b66b30b27326b35635b22326b307f8221324b24b35ba1a91980647627320767625325b22521728060727320b677636507636207f81417280607f8080653630ba7b356337607f81405373218d8090a2,
0x11a93984843b138151007f80404161008d80348024007280007281807280c17f82317f81617f80d17f81a0767616513413106841545812102982842800507546403107ba3a95a81545812402102ba2a929828007f819480110481,
0x15805105ba1a919858041007f8051100417104845810a92ba2b74915ba1a939848007f81904178157127337627218d8150216b21323b11a94b34b25ba18d8210ba3a93982b767616555448028457154131007f8050107912406ba,
0x12721212401103542722403761653542732411103761652403761653542410816803105984812401101a94805ba1a959848105475139855448024038154121008438145074021007f8044100205325215105ba1a91984b34b2490,
0x15ba1a91980ba6b75a73ba6b747607656537253237546537243247647307f81727313227227337616515409878445409878064007f80e11024124035416517605478468005474068007f8191104814805981a91ba072332121110,
0x10761653726624523326b71765b22322ba2b72b30ba3a95b23325b92a95b22322ba2b307f8224b31324b24b3] 1038 ⟨e0x2,e0x3,trivial⟩ (by decide +kernel)
private def b0x5 : Nat := 0xffc01fe00ffc03ff007f803ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e0x5 : NoFit 0 b0x5 :=
  closeBox [b0x0,b0x1,b0x4] [
0x15a22322ba6a307f81f1324a34a25ba1a905131049529009859131029829007f81c49011049159849008d81b0321214b34b21311215104a14901104914905981a91ba17f82317f81317f82017f81017f81d1ba198176154132110,
0x12401101a97984914902407ba1a97982a54905ba1a92a52954540543753642546766651760523925327984a32734a22521327ba1a97982a72944a34a25ba1a92a71a92a757517f81629445407f81115417f80d0622324a66a30ba,
0x11324a25ba4a305131049529009859131029829007f81c4901104915984901a917281e02111013225135427327225017535437617518d8150321214b34b22722511311215104a14901104914905981a91ba17f82317f816098490,
0x14901104915984901a917281e0953545a87984953a92a61ba17f8234764640ba5a23326a31322ba2a74a25ba4a30a53545503104912611102944901104915984901a917281e47646407f8141641760a27ba6a76a33322a74a3273,
0x174131049429005474031029007f81c49011049159849008d81b0a84a12911102a92982944914905981a91ba17f82317f81617f82017f80d82517f8138240763656542726621522322731324a31324a25ba4a3054751210240110,
0x137618d81517f8163b917f82348429807f81c19817f81a0914105983946844546400b77765653647906407ba3a947646545439064007f80e1102412403541651760927722324a76a30767732326a307f81f1324a34a25ba1a9091,
0x11ba07679777656536475447656549617609575409141049011005456549435437649516515424048024007280007280c17f8163b917f8234942980985b95a84986ba6a91ba0857541651760a93ba4b70725321742734922724b7,
0x124007280007f81c09859114169031029449024011049159849008d81b07280c0726735323761653544b327213216527337627218d8150211101324915984b34b24901b95985ba1b918d82117f82317f8160985b95a84986ba6a9,
0x11544915413104944804ba1a93984910325920b252107f80707232107f8083b93905103b939051007f80449104121008d8032400728000914104901100b252103173219207f80707373232107f80854131049104161008d803490,
0x17987ba4b96a95980a959007f81c07f8010a979829468454121005474021007f80411007f80207f8052ba2a807f81f1a81ba0b36731311102b67765653542732412407761654b72761653540914104901100ba3a93982b7276165,
0x107280007f8010ba5b97a95986a959829454121005474021007f80411007f80207f8052ba2a80985910417915a907f81c08171008d8030403542914803403104a105474071008d80307f8040907407100547403104800728000a8,
0x147646545439064007f80e1102412403541651760987913413104a101074171008d8030547947915a909859107f81c08171008d80307f8040a95900a87987ba4b96a959807f81c0107907100906a9198294541310541480310480,
0x182607656537253237546537243247647307656537253237546537243247647307f817273132272273376165154091410598394284454640080798797776565364790280640] 689 ⟨e0x0,e0x1,e0x4,trivial⟩ (by decide +kernel)
theorem shape0 : NoFit 0 (roots[0]?.getD 0) := e0x5
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b1x0 : Nat := 0xffc03ff00ffc6eff00ffc03c900bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x0 : NoFit 1 b1x0 :=
  closeBox [] [
0x13764b71764b71761644a40b77763654544a515417f80d4a60a74764b63760321211104b34b233212125011035425016517281217f8132ba0107916901101a95a87984903a94912ba2a917f81f1ba17f82307f80417f81007f807,
0x14a62733a757517f81629445407f81115417f80d0ba6b67a64766630ba7a546507f81437616535031012113226313226337616505045141049121025035416536333212111016333212125011035425008d80f17f8130b74764a6,
0x137333218d80906577657556575031012113207f80a07f81107333212125011035425008d80f07333212111037625017518d81517f8160a66657ba1763a57ba4a74a63a54540ba7a6665176021792372652132776575365273132,
0x151049135111035435135408d80f0ba7a64765640503104a53654901107984a54914903a93a747607f8141760a777627305337333218d80904055475031012113207f80a4a60ba4a71a517f81f0a67762a36733324a7376273053,
0x11654a60a77760915104902401102942407541651728124b617f8132ba4a50107916986901101a95a87984903a94912ba2a917f81f1ba17f82307f8040a55546510a575131008d80309165104155475131008d80307f811050451,
0x13a56651540603403100546401106651544902400728000737763a367376333212111007f80116417f80d07f81417281203236333218d80909242179041005445064041007f80235424015424031012113207f80a17f8130b7776,
0x116535424007280007280c0734634764a637627317627333212111007f80117f80d0762630ba7a66651540607a65632321213100ba7a666515424007280007377667376333212111007f80116417f80d0ba5a617f81f0a37ba4a6,
0x10106901101a95a87984903a94a12ba17f81f1ba17f82309242179071007347243242171007f802121310332121273132273376165154032121110376165354273340376165354076165154273332121340310073332121310376,
0x180a0615a617f81f01036107f81417281217f81307f80504131008d80307280c17f80d0a45540b77761654a60a77760417541651728124b617f8130b77761654a60a77761614b617f8130a939071008d80307f80517f80d2ba4a5,
0x13541651760a67762a36731324a71762730107714a737618d81517f81613109439243254162113207f80a0947925325416211322631323762630a65763630617a677616464113107f80b4a70617a657617f81606154162113207f,
0x12730735714a737618d81517f81613109879162149213207f80a07636256154162149213226313237626301036109164113109166134156436307f80b06154162113207f80a07f81417281217f81307f81c0ba7a6476465454741,
0x117281203276336507f81409279439243205171064132149102071069152149011079819349149079819307f81c43207f80813207f80a17f81345407f8111540413542410985910417917413541651760a67762a36731324a7176,
0x11764b71761644a40a565215417f80d17280617f8104a60b75762624b617f8134b22ba0106916901105a86986911a95a87984903a92ba17f81f1ba17f8230326a34a27ba3a57ba3a54540ba6b67a67765650637766630ba7a6665,
0x175435139045051007f80525035411025008d80f17f81007f8040727767624a61763322723623320927623760321926621728120ba6b67a67767623760a666217281207f80817280617f8130b77761654a50b37320727762724b7,
0x10a74761a566517607233203235205071012107f80817280617517f81649107f81c0ba7a647666517607233206557637205175435172111075225075417507f81703235207f80817280617517f81607f811095791351450510051,
0x117f80d49107f81c07373247377237616515404234037616535403173262112071049024007280c17f80d07f8081728060728000987914100a76726323217ba3a949253139041007f80511007f80107f80a05469509579808d81b,
0x17ba4a74a63a239243207377636232149139052006376223162111007f8014a62a343207f8081320761651542723322401203100403541651762723320984901920a64762a277237616515404234037616535409071024007280c,
0x107347243242109242179071007f8051321213723761651542412733103761651542411211728060a55546510a575131008d80309165104155475131008d80307f81105045151049135111035435135408d80f17f8100a7576273,
0x10216617765654912614a6276272332121491341354165354176165272176272332] 968 trivial (by decide +kernel)
private def b1x1 : Nat := 0xffc03ff00ffc6fff80ffc03c900bfc01fe007f86fff807f801c8007f803ff00ffc6dfe00ffc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x1 : NoFit 1 b1x1 :=
  closeBox [] [
0x10603403100546401106651544902400728000ba7b367376333212111007f80116417f80d07f81417281203236333218d80909242179041005445064041007f80235424015424031012113207f80a17f81307f80407f80717f823,
0x116515424031012113207f80a0762630767757542734b76766652644545633b666515406034031006476333212164011066515449024007280007377667376333212111007f80116417f80d0653635b617f8220b35633b5665154,
0x180143207f80813207f80a0404414104913102401102403541651760b67762b36733324b737627307616535437337616537337618d81505424031017616537326333212117637333218d80917f8160ba7b77761653542404b6376,
0x101036107f81417281217f81307f80505171055435144155405171055435144155407f81124115424131008d80307616515427326333224113118d80901079169079839243209879162111009373232179071032149139052007f,
0x181607f81417281217f81307f81c0405107413541651760b67762b36733324b737627307137337618d81517f8160762630637616651540b65763630617b677616464113107f80b4b70b666157617f81616417f80d0615b617f822,
0x14b63760b666217281207f80817280617f8130315910417917413541651760b67762b36733324b737627307137337618d81517f8160762630103610613765756651540916411310b17b757636307f80b16417f80d0737b757617f,
0x11651540ba7b767616557227616535407262112011037616515449024012009879162111007f80107280c17f80d07f80817280607237627218d81517f81607f8040b27624b63323623320927624b63760ba5b7576662172812062,
0x13761651542411211728060404414104913102401102403541651760723320724764b63761651540761655724b627616535401062164011037616515449024012009079839257262111007f80107280c17f80d0ba7b7476772376,
0x18111540547945a97985a90907106911211106926914901105984914902a85986a959807f81c17f80d3a82ba17f81f1ba0217324913212764b22723321214913413541653541761652721762723320ba7b77761651542413104b6,
0x181b01034004031007f80209051007f80149107f81c04031012126213226326277616407f80e07f80407f81416417281217f81317f80d2ba0a87986a95982a93a83ba4b56a54540b65650757b75750a666517617f81617f81307f,
0x164016001034007f80206555426124041009639041007f80511007f80107f80e07f80409166134104179176177616407f80e04171008d80304171016107f80506555464016044049006555426124041049111007f80105469408d,
0x111007f80107280c07f8044b70b77764b74a637618d81517f8160763625326631324762624b63762630417101610617417104b67761641614b677616406555466134107f80e07f8050766621324b67761642632624b6776164090,
0x112017280607f80107f80707280c01074139071008d80307f8050765a66761653540907407100906400728000947917407100a677656575464007280007f8020987914100ba5b96a93903ba4b94a93903ba4b94a939041007f805,
0x10733320413210315b367373212007f80817280649007f80107f80707280c07f81c01074171008d8030546410723321210906405100733320927984911b92a939849104131049449008d81b09079819249007f81c04132107f808,
0x10a67765650987967764756653760ba6b75a777636507f8145750ba5b66a666517617f81617f8134544a51540765653647546b74765654a6176098591054641072332121041791640510] 772 trivial (by decide +kernel)
private def b1x2 : Nat := 0xffc03ff00ffc6fff80ffc03c900bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x2 : NoFit 1 b1x2 :=
  closeBox [b1x1] [
0x17ba3a949505031075448025008d80f48107f8043b917f82349529808455425148108265213201075031049125148011048011013149307f80a08475408d80f08071012149207f80749107f80448529807f81c19817f81a17f810,
0x13101211322631322634b637616505045141049121025035416536333212111016333212125011035425008d80f07f80717f81317f82307f8040546501106a95957542514802503ba4b95954912ba6a91ba0b65655542514910a9,
0x166537657517f8164b63b54540543753642546766651760ba7b757517f81645407f81115417f80d07f8070b27624b63323623320927624b63760ba5b75766621728120624b63760b666217281207f8081728060ba7b7776165350,
0x10657763b557556575031012113207f80a0b67762b36733324b737627305337333218d80906577657556575031012113207f80a07f81107333212125011035425008d80f07333212111037625017518d81517f8160b7576098795,
0x179162111007f80107f80817280605479536506475477627566535407f8111b901075036506475477627566535407f81109051007f80149107f81c3b64765640ba7b747607f8141760657766733324b737627305337333218d809,
0x11762723320323520b67651762b227275273212007657556535007f80207f81105425008d80f12009041059819262111007f8010757765653500655762724b71761b527275273212007f80203235207f81105425008d80f120098,
0x18130403106907983954916a52954540a66651760757b757517f8160b656517f81307f81115417f80d2ba0903105a97984914905a90907917106a95985916a959807f81c3a82ba17f81f1ba0b24723b65760ba7b757607f814272,
0x16a93903ba4b94a93903ba4b94a939041007f80511007f80117507f8114b70b77764b74a637618d81517f8160763625326631324762624b637626309579135145051005175435139045051007f80525035411025016517281217f,
0x107f80749107f81c09151065011039575425008d80f0107507100a93985900757542516761655544912517906502407101755902404b717555425105465008180f49107f81c07280007677556575435007f8020987914100ba5b9,
0x107557656555465105051075475135408d80f09575139071008d80307f8050b77766653540ba6b75a757636507f8116b74765644a617605469509579808d81b07233203235205071012107f808172806073332050710121172806,
0x149307f80a49107f8040805100ba7b373212131049007f80173212173249112108071008d80348108071012149107f80449207f80717f82329807f81c19817f81a09859109165109175135408d80f07f81c04155475171008d803,
0x180808071012149207f80749107f8042ba0327213104926916801104a94a83984914804a94a82ba17f81f1ba0b64763b219267243217649327226233212108071008d803481080710321492132031710480310480110480110131,
0x180a4910737b717515467373252148024031049008051007f80149308252113207f80a48107f80407f8073b917f8232980a545448415408051024148417f80d4810b273207637236233269217280609373208071012117280607f,
0x177619677619677659617f8134914a93ba4b92ba6a91ba08071012149109353207616515467226273232124031049008051007f80107f80a48107f8044920104914803105ba2a949148011048011013149308071032149213207f,
0x18240974764a637616515409044002171048011007f80124159417f80d0ba4b75a7] 753 ⟨e1x1,trivial⟩ (by decide +kernel)
private def b1x3 : Nat := 0xffc03ff00ffc6eff00ffc03c900ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe003f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x3 : NoFit 1 b1x3 :=
  closeBox [] [
0x13654544a515417f80d4a60a74764b63760321211104b34b233212125011035425016517281217f8132ba0a777616505031075448025008d80f4b60b77761654a617f8134813a82ba4a517f81f1ba17f82307f80417f81017f81a,
0x14634764a637627317627333212111007f8010827807105217101324811212631322633761650637654544853544a616536327333212111016333212125011035425008d80f17f8130b74764a63764b71764b71761644a40b7776,
0x127317517f81606566355317627333218d80905071048112113207f80a0ba7a64766651760a67762a36731324a717627317517f81606566355317627333218d80909878071048112113207f80a07f81105425008d80f072800073,
0x12a94b74a61764b71761644a417f80d2ba2a84a617f81f1ba17f82317f8130a55546510a575131008d80308165101078175131008d80307f81108575148135435135408d80f0103503100a74761a56651760657766731324a7176,
0x13a56653544802400728000737763a367376333212111007f80107f80407f81417281207280c17f80d0a77760987847543655643764a70b757617f8167541657544a61651728124b62ba4a50b77763654544a51540a95984a6376,
0x124007280007377667376333212111007f80107f8040645a617f81f0615810816613410617817612a777616407f80e08166157617f81613106154162113207f80a07f81901036107f80504131008d8030603403100a61607107ba,
0x107f8111540211322411102632403761643542410763627a647646353207636247646353207f8082631323762630103610617a67761640a666134107f80e4a70617a657617f81607f80504131008d8030603403100ba7a6665354,
0x180117f80d07f8040b77761652ba4a64a50b75760765657546731323765652734a74a63764a717f8164b62ba17f81f1ba17f8230647a67ba1763a57ba4a74a63a54540b77ba2b77a77763654a63a75750ba7a666517617f816454,
0x180c17f80d08278071052171033248112127313227337616515403212111037616535427334037616535407616515427333212134031007333212131037616535424007280007280c0734634764a637627317627333212111007f,
0x118d81517f8161310761653544516214a74a63a154162148213207f80a07f8190987844547413541651760a67762a36731324a71762730107714a737618d81517f81613108438243254162113207f80a07f80504131008d803072,
0x14a94a83984a94a82ba17f81f1ba17f82329807f81c1980724326730b67ba7a647607f8173322731322733761651540413542410413104845810a74764654543a17817413541651760a67762a36731324a71762730735714a7376,
0x180f0b77761650a475408d80f07f81117f8104a60b75762634b30b343249213207f80a4b617f8132ba0515546417106a51541a12512417105a10b75766a61760a747317f8162635a309171028152149213207f80a07f8043984a6,
0x109239873242149068041049112111007f80107f80409869158162111009869158162131005465164132171025124132107f80552007f80109171068152107f80443249213207f80a0b77761654a50757761653546a508575408d,
0x10ba5a617f81f1728120637766630ba4a71a50763634a74a30ba6a95a87a57ba2a94a617281e17f81f06336507f81117504035408d80f0a767357617f81605475048516517f81006333218d80917281207f81417f813480072800,
0x16730767736a718d8150a67762a36730ba7a677618d81507f81717f8160737a74766a366343217627349233218d8090637766630633650637a667616475417507f81104035408d80f4a70ba7a657617f81605475048516517f810,
0x171026515425124113107f80b17281207666316107f81417f81307f80513101035139845464159048041015448125124131008d8030807104914803100ba7a64760986a95a83983a74a94a83983a74a94a83a747607f8141760a7,
0x107f81417f8130a757607637307667317107f81717f8164a60326a30327a32615104a83a74762614a61760a65763a36731714a717f81617281e17f81f07677337616515425124113107f80b0766630a65653630a6765154761241,
0x16a91ba17f8232980757731716512411317103761651544812512411310ba7a64760a13a747607f8141760a767317107637307f81717f81607f80b07666316106555466316165124171015448125124113109158166136307f80b,
0x16a55ba2b96a95ba0327a37ba5a917f81f0ba2b96a95ba3b96a93984821ba2a939869248243209162111001078052007f80108152107f80407f80813207f80a3b90763655a53656b75b66a61764a53ba4b94a94b73ba4b94a62ba,
0x10a76762737636a61761654a76a6] 1007 trivial (by decide +kernel)
private def b1x4 : Nat := 0xffc03ff00ffc6fff80ffc03c900ffe01fe007f86eff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x4 : NoFit 1 b1x4 :=
  closeBox [] [
0x13635b617f8220b35633b56651540603403100637325211605106651544802400728000ba7b367376333212111007f80116417f80d07f81417281203236333218d80909878071048112113207f80a17f81307f80407f80717f823,
0x107667346343207f80b35437616527317627333212111007f80117f80d0762630767757542734b76766652644545633b66651540603403100b636152151066515448024007280007377667376333212111007f80116417f80d065,
0x182201036107f81417281217f81307f80504131008d80307280c17f80d0ba7b74764b63761651540b57b77765653543404b637616535407616515427333212134031007333212131037616535424007280007280c0ba7b3463432,
0x11324b717627307137337618d81517f81613108438243254162113207f80a0843825325416211322631323762630806405100b657636308071028464113107f80b07f8014b70b666157617f81606154162113207f80a0615b617f,
0x113207f80a07f8190763625615416211322631324b63762630103610615810107816411310b17b757636307f80b0ba7b757617f81606154162113207f80a07f81907f81417281217f8130987844547413541651760b67762b3673,
0x136425467666517617f81617f81345407f8111540413542410413104845810b74764654543b17817413541651760b67762b36731324b717627307137337618d81517f816131091798354732291781451231621432381541621482,
0x18040b27624b63323623320b77762b27624b63760ba5b75766621728120624b63760b666217281207f80817280617f8130b77765650617765756654811613765750b757617f8164b617f8133b54540767b65650ba7b7575075776,
0x124012008041018262111007f80107280c17f80d0ba7b74767723761651540ba7b76761655722761653540721205103761651544802401200ba7b757262111007f80107280c17f80d07f80817280607237627218d81517f81607f,
0x13321213413541653541761652721762723320ba7b77761651542413104b637616515424112117280609878445409878064007f80e3102401102403541651760723320724764b63761651540761655724b6276165354021510480,
0x101034004031007f80208051007f80148107f81904031012126213226326277616407f80e07f80407f81416417281217f81317f80d2ba0543856845546845546846981a95a87983a92ba2a917f81f1ba0764724624324b2276272,
0x10766621324b67761642632624b677616408064016001034007f80206555426124041008678041007f80511007f80107f80e07f80408166134106178176177616407f80e04171008d80304171016107f805084798054684072818,
0x107f80209139848438141009878041007f80511007f80107280c07f8044b70b77764b74a637618d81517f8160763625326631324762624b63762630416811610617417104b67761641614b677616406555466134107f80e07f805,
0x105468407281806177677162131048007f81902134107f80e04132107f80817280607f80107f80707280c09878071008d80307f8050765a66761653540505547807407100806400728000843817407100a6776565754640072800,
0x10765653647546b74765654a617605464104131048458107233212104138164051007333204132103177373212007f80817280648007f80107f80707f81907280c01074171008d803054641072332121080640510073332098481,
0x10a67765650ba5b66a66653760ba6b75a777636507f8145750ba5b66a666517617f81617f8134544a5154] 749 trivial (by decide +kernel)
private def b1x5 : Nat := 0xffc03ff00ffc6fff80ffc03c900ffe0040007fb7fff807fb7c40007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x5 : NoFit 1 b1x5 :=
  closeBox [] [
0x181207f81417f81348007280009239873242149068041049112111007f80107f80409869158162111009869158162131005465164132171025124132107f80552007f80109171068152107f80443249213207f80a07f80717f823,
0x148516517f8100653635b617f8221728120637762b36630ba2a91a84b73763ba4b71b50326b30ba4b618d82117f82206536307f80b06336507f81117504035408d80f0737b757617f81605475048516517f81006333218d809172,
0x107f8141760b76730a73ba7b777618d8150b67762b36730b37733b677618d81507f81717f8160b74763b366343217627349233218d80906377666306336504016475417507f81104035408d80f4b70634733b657617f816054750,
0x180b0766630b65653630617b676515476124171026515425124113107f80b17281207666316107f81417f81307f80513101035139845464159048041015448125124131008d8030807104914803100a63ba4b33b64760b87b7476,
0x107f81717f81607f80b0766631610655546631616512417101544812512411310ba5b757636307f80b07f81417f8130b757607637307667317107f81717f8164b60326b30b37ba18d82117f82207677337616515425124113107f,
0x180607f8081728120ba7b26727623320b97b777609266217281217280607f81417f81307f80407f80a0757731716512411317104b63761651544812512411310737321215104764912610b17b747607f8141760b7673171076373,
0x14b618d8210b85b717f82207277667218d81508072037207f81717f81612007f8084800728000727761653b227246265273243162133207667246273232107f80853141049111007f8010627b67760323620b67627320b6662172,
0x164007280c17f80d0326b218d82117f82203235207527357253272111037616565235007f81105465008d80f17f8101728060ba7b62a677656525056505036506535007f81117f8103b64760b87b747607f8141760726b70a87ba,
0x14320ba7b747667243207f80817627226233212101035139845464159048041015448125124131008d8030807104914803100b65766b267273207277616504035408d80f4b60764b74b63761651540427403ba4b7376165354084,
0x116517281203212111026325077616507f81417f81307f81117f81007f80407f8072ba2a81ba0b737206277627307f8174b62626923984823b269243208152101078052009162111007f80107f80407f8081320617b64762b2672,
0x10763625326631324762634b637616517f81308575425008d80f01075071007656527333212175031048007280007657556535007f8020923984324906804104b333249112111007f8010b6776263054351510491650110754250,
0x10737633325764b32737633324b303276373218d80909253236307f80b09171068152149213207f80a07f81417f8130b77766656b74765856654a617606557667315303237307f80b09171068152149213207f80a4b717517f816,
0x18020923984324906804104b333249112111007f80107280c07f80e17f80d0b67762630ba5b66a66655b666515404048016044001034048415424007f8020923984324906804104b333249112111007f80148416417f80d172812,
0x180d0a56510a575171008d80308575408d80f07657556555425107f81117f81007f8050b74764a63761651540765654b74a637616575407333212111037616535424048407280c0a575401058074071008064007280001034007f,
0x158162158162149213207f80a08171008d8030a67765650757762630b67655543ba5b64a666517281206555477636507f81417f8136844544a51540417546410405104847547414a548435434148407280c0a555434107f80e17f,
0x18080a57546855650543510ba6b74a757636507f81117f8103ba4a76b74764a61760b767317107313257627307f81717f8160766631610616213633324b33634923324b33634921324b33634b336307f81417f8134b3131098691,
0x16521324b74a61763724b717517f81608575425008d80f0763656721527324a617627215205435151049165011075425008d80f07f81117f81007f8040b67760a67627320a666217280617281203256257626207f81417f81307f,
0x17651542627322511217104a617627273224112107f8050765653647546b74766855654a61760767724b77763724b707277667218d8150a657637207f81717f8160b77766656b74765856654a61760767725324b7376465273372,
0x109276277609266217281207f81417f8130857541520526213503104914803501104803504801200807106216804105b262111007f80107f81117f81007f8041728060323626b75766722624a617627273212108171008d803051,
0x10b27320103515546414101544812513102411210724764a637616515408475414264048414205434007f80e17f80d4801200807106216804105b262111007f801076362] 1022 trivial (by decide +kernel)
private def b1x6 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x6 : NoFit 1 b1x6 :=
  closeBox [b1x3,b1x4,b1x5] [
0x10a565215417f80d17280617f8104a60b75762624b617f8134b22ba0b75765a26722627324a65a26a91980b75766727320a97983a94a21728064b60b75762624a617f8133a817f81a4a22ba17f81f1ba17f82382407f80717f820,
0x181007f80417f81a0b63ba7a67760a67623320a66621728060ba5a617f81f1728120a27623a77760727763a26727623320a72725762a266217280617281207f81417f8130b77761654a50b37320727762724b71764b71761644a4,
0x157637207f81707f80817280617517f8160ba7a647666517607233206557637205175435172111075225075417507f81703235207f80817280617517f81607f81108538135145051009878051007f80525035411025008d80f17f,
0x132106262177657236233207f80817f8164a60a273232107277616527246245273243162133207f8081a817f81f38153141009878041007f80511007f80107f80a0a74761a5665176072332032352081510480250285754175065,
0x13100403541651762723320a64762a277237616515404234037616535402171048024007280c17f80d07373247377237616515404234037616535403173262112071048024007280c17f80d07f8081728060728000a7576072732,
0x178175131008d80307f81108575148135435135408d80f17f81007616515427345273223162124031052008051007f8014814a62a238243209878052006376223162111007f8014a62a343207f808132076165154272332240120,
0x141049111007f80107f80407f80a29807f81c1980724624764a62762723321213413541653541761652721762723320987807101213723761651542413103761651544812411211728060a55546510a575131008d803081651010,
0x12735321203ba7a757627326253248012026248012017d8064a60a77a85a717f81f07277667218d8150ba7a677637207f81717f81612007f8084800728000ba7a22724626527324316214a62a233207667246273232107f808531,
0x107277616504035408d80f03235207277636565235007f81105465008d80f17f8104a60a27ba0326a217281e17f81f1728060ba7a64760a27325a83983a75a24a94a83983a74a94a83a747607f8141760727320767724b77a7776,
0x13a269243208152101078052009162111007f80107f80407f8081320ba7a65760103214a24a14a83a757607f81427217627233212101035139845464159048041015448125124131008d8030807104914803100a65763a2672732,
0x145051009878051007f80525035411025008d80f17f81317f82307f80417f81017f81a0767a62625ba2b96a94a62a35ba2a34324921320a67765ba2b96a95a65ba0a35327a27ba5a917f81f07f80a3b92980a75762737ba4a74a6,
0x117627333218d80909878071048112113207f80a07f81105425008d80f07280007667346343207667346343207f80b35416537627317627333212111007f80107f8070ba7b77761651503101211322632624b6376165085381351,
0x107f80525035411025008d80f0103503100b74761b56651760657766731324b717627317517f81606566355317627333218d80905071048112113207f80a0987805506651760b67762b36731324b717627317517f816065663553,
0x125028575417506557637207f81707f80817280617517f8160323527324b21523b647666517607233206557637205175435172111075225075417507f81703235207f80817280617517f81607f811085381351450510098780510,
0x117f8160a777656577656517f8136a53ba4b56a54540a66651760757b757517f8160b656517f81307f81115417f80d2ba0103816805104816806981a95a87983a92ba2a917f81f1ba0b74761b5665176072332032352081510480,
0x107f8114b70b77764b74a637618d81517f8160763625326631324762624b637626308538135145051009878051007f80525035411025016517281217f8130766b76764a56654a617607255207333204031012117280607f807575,
0x112117280648107f81907f80708151065011068575425008d80f01075071009858008079848105068007281807f81907280007677556575435007f80207232102137207f80807373252107f80709878041007f80511007f801175,
0x108d80307f8050b77766653540ba6b75a757636507f8116b74765644a61760723320323520657761645543726524b74a617637207f8081728060546850b367305377333218d80905071048112113207f80a072818073332050710,
0x10b74765b63765b62766b71764b66ba1a95b96b77ba3a929882629807f81c19882508165108175135408d80f01078175171008d80307557656555465108575475135408d80f098780710] 978 ⟨e1x3,e1x4,e1x5,trivial⟩ (by decide +kernel)
private def b1x7 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e1x7 : NoFit 1 b1x7 :=
  closeBox [b1x0,b1x2,b1x6] [
0x182682582417f82017f81d1ba198176154132110] 11 ⟨e1x0,e1x2,e1x6,trivial⟩ (by decide +kernel)
theorem shape1 : NoFit 1 (roots[1]?.getD 0) := e1x7
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b2x0 : Nat := 0xffc03ff00ffc03ff00ffc01fe00bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x0 : NoFit 2 b2x0 :=
  closeBox [] [
0x133218d80909252113207f80a09252113226313226337616517f81307f80705465008d80f07f81107280002065213202073252175031053107f80a02131073252107f80755031007f80209051007f80149107f81c07f80417f810,
0x180511007f80101075071007557656535009075076555057666527217627226233203171079024079855419275273212003235207f80817280601075166535155066517603252127349213217627317517f816065663553176273,
0x175475165039575408d80f07657556555425107f81107f80505071005469509849008d81b07280005075465008d80f07657556535051016555425007f81149009879141002151073232149202151033173252107f80739041007f,
0x148031048008051007f80149107f80429807f81c19817f81a09859105435109165109175175408d80f07f81107f81c04155475171008d80307557656555465109539071008d80307557656555465109071008d80307f81c050710,
0x180149107659676555425064031056555448125064031049515448148024031049008051007f80148107f80429808051007667266273252105465164132153173232149207f80731048148031048148031049007f801481010491,
0x107f80a57507577636425467666517617f81607f80717f81345407f81115409074071005434004075424109064007280c07f80e07280005474031007f80209051007f80117f80d49107f81c07f80408051001049148031048007f,
0x117281209252113207f80a57507577636425467666517617f81607f80717f81345407273275477367213277656567327237577656507577603276266517281209276236507f814076465263091798796376665172812092521132,
0x149009879141002151073232149202151033173252107f80739041007f80511007f8010727326403105987547736721312a87766a556567337577656502176277636507577603276266517281207f814063776263010761376665,
0x157536237603276219666517281202146271077636513212147657526313237626309479819666517281207f80717f81345407f81115409475409479174071009171059879464007280007280c44001054075424007f80e17f80d,
0x179819737577656502076249079819677657536237603276216066517281204071012179819647657513237626307555424077616066517281207f80717f813454093773132598565394754672776565673375776565092762776,
0x171064108d80304174039044051007667266273252107656526427125154147656536466117601037167317117f81606356117f81353109242013207f80a07f80754131049007f80107f80517f80d07f81c054240110565491490,
0x125154165416517627226233212107656536456575417616527317627333202179125155424012017280602049213224012026313237626301036104179176177616407f81417281217f81307f80707f80e07280c49007f801041,
0x177367213277656527237567377656509276277657536237603276266517281203246277636546347657526313237626304171016149031016166517281207f80717f81345407f811154041791440510054641010791341098791,
0x180d4910727325987547736721322a87766a556567327237577656505172136576277657536237603276216166517281206343249213247657526313237626301035171016149031016166517281207f80717f813454072732754,
0x156503266277636566313247657526326237609479819666517281217f81345407f81115404175464109474135405171055448024051025107f81115459439849105469408d81b04171008d80307280c03253152134107f80e17f,
0x109179819777629556549079819737577656506243277636566313247657526326237603266366216166517281217f813454090598394754171251710776565171375776] 826 trivial (by decide +kernel)
private def b2x1 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffe01fe007f86eff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x1 : NoFit 2 b2x1 :=
  closeBox [] [
0x152107f80755031048107f81905075465008d80f07657556535007f81107f80206232147667243253117627226233205075415262117280609869178152173252107f80748538141009878041007f80511007f80107f80417f810,
0x107f80825217280607337605076535058526517281206337648516517f81308575333218d80908152149213207f80a07f807585398480072818072800032762632531121576665672552176272262332052621172806021310732,
0x113217627317517f81606566355317627333218d80908252113207f80a08071019848152113226337616517f81307f80705465008d80f07f81148107f819072800050710054685085765176272262332032752052754752732120,
0x108575475175408d80f07657556555425107f81107f80501075071009858007557656535008079848125178055066517627226233209878024055418275273212003235207f808172806098780550665176082521780550665273,
0x178041007f80511007f80117f80d07f80405131058105435108165135051008165105075425008d80f48007f80107f81107f81901078175171008d80307557656555465108578071008d80305078051005131048007f80107f819,
0x171009858005434008074075408064007280c07f80e07f81907280001048174038475408178474071009878464007280004031048107f81907280c01054075424007f80e07f80205434075409139848424007280c484381410098,
0x166517617f81607f80707577603276266517281206278276236507f81407646526303212176346237666517281208252113207f80a57507577636425467666517617f81607f80748107f81917f81345407f811154050554780740,
0x107577636425467666517617f81607f80748107f81917f81345407273248128475477367213277656567327237577656507577603276218666517281208276236507f814032462776365663132676263086376665172812575086,
0x153277636566313267626306373212177647576526346246137666517281257507577636425467666517617f81607f80702176277636507577603276266517281207f81406377626301076137666517281208252113207f80a575,
0x113207f80a07f80754131048007f81907280c03253152134107f80e09878071008d80307f80107f80517f80d07273275477367213277656527237567377656508172118677636576277636507577603276266517281207f814062,
0x116407f81417281217f81307f80707280c07f80e48007f80107f81901074171008d80309878051005464109848105468407281807667266273252108465435154179856538436466117607357117f81606356117f813531021482,
0x107f811154041310581041381440510081510341054641021710251541340654165176272262332121076565364565754176165273176273332021581251554240120172806021520482132263132376263010361061781761776,
0x116118666517281217f81348107273275477367213277656527237567377656508276277657536237603276266517281203246277636546347657526313237626304171016148031048116166517281207f80717f81307f819454,
0x137603276248116166517281206343248213247657526313237626305171048031048116166517281207f80707f81917f813454084754680710198565481171375776565032662776365663132476575263262376080710598284,
0x1072732754773672132776565272375673776565062432776365663132476575263262376041710263662161665172812481080420310762121776575362] 761 trivial (by decide +kernel)
private def b2x2 : Nat := 0xffc03ff00ffc03ff80ffef9feb2ffe0040007fb7fff807fb7c40007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x2 : NoFit 2 b2x2 :=
  closeBox [] [
0x174048416417f80d05475048516517f81017281207f81417f81307280007f8020737b74762b366343217627326349233218d80909239873242149068041049112111007f80109171068152149213207f80a17f82307f80707f804,
0x11760766734b61762734b717f8160546501b507676535007f81117f8104b64b36ba17f8210766630847543984966656844543b666515405474048416417f80d05475048516517f8100636b617f8211728120766630a5665154054,
0x12403104800728000917100764b74a61760b76730725327b77737b777618d8150a67766730a677618d81507f81717f8160764b74a61760655762b36734b717517f81605465008d80f0b656535007f81117f8100407546855654a6,
0x107657556535007f81117f81007280007373212171047666343212117627326349233218d80907f80209239873242149068041049112111007f80109171068152149213207f80a1ba0105807100542506403104a5154491480250,
0x168445456366515405474048416417f80d1728120766630a566515405474048416417f80d17281207f81417f8130b77766651ba6b74764a55856654a61760766731324b74a617627317517f81606337616517f81305465008d80f,
0x167266273232107f80853141049111007f80107f80a17f8230105807100542506403104a515449148025024031048007280009171007337616515407337616575408464007280c05434007f80e17f80d076663084754398496665,
0x173212044004234007f80e17f80d0655762624b71760655763724b717517f8160b56ba17f82105465008d80f05235007f81117f81026212048012048012007f8081728064800728000727761653b2272662652732431621332076,
0x117f80d0763620b777609266217281207f81417f8130b27ba2b217f8210507541520627b65765655542b226265225172135011016565248035007f81117f8100ba5b65764654544a51651540407542624a61652624a6176272262,
0x169248243201078052003162111007f8012b31ba2b31ba2b31ba2b343207f8081320807104914803100627762b26724320323626ba3b757667226243207f8084a61762722623320654b64a516515405474048414205434007f80e,
0x173212007f80812017280607f80207277616527266265273243162133207667266273232107f8083ba3a839853149068041049111007f80107f80a1ba0762734b74b61765ba3a83984b74b62b24a26924822625ba3a83983b24a2,
0x10655545a637577656507636209276236507f81417f8132a85a46844544a515408475414264048414205434007f80e17f80d05075415207657556535007f81117f8100766627321204a61762722627321204a62624a6176272262,
0x148243208052009162111007f8012a81ba2b31ba6b33ba2a82b31ba2b343207f8081320105807100542506403104a51544914802502403104800728000627764724320323626b757659347226243207f8084a6272176272262332,
0x16516413217104a515443225124132149213207f80a17f82307f80707f8050733764a516515404244017f80d05055217f81052006377616527366265273223162111007f8012626923ba3a83984b24a26924823ba3a83984a2692,
0x10766630b65652b33630617b676515476124171026515425124113107f80b0616b617f82117281207666316107f81417f81301035139845464159048015425164171008d8030737b74762b366343217627326349233218d809054,
0x181117f81007373212171047666343213171017627326349233213118d8090546516413217104a515443225124132149213207f80a1ba0107b16ba3b74764a61760b76730717b777618d8150a67b65762b367317107f81717f816,
0x18160766630617a65765653630103517107651547612512417104a515424113107f80b17281207666316107f81417f81301035124139855464159048071008d8030a56510a575171008d80308575408d80f07657556555425107f,
0x124152113206277647243203236225171057659347226243224112107f8084a627217627226233201035155464115425171024112117280607f80a0417546855654a61760b767307177377618d8150767a657667317107f81717f,
0x117107637307f81717f81607f80b07666316107666307676171048113109158166136307f80b17281207f81417f81317f82313109869158162158162149213207f80a07f80708171008d803052154732651521710398692482432,
0x10737b757667317107637307f81717f81605435109165109175175408d80f07f81117f81007666316109158166136307f81417f81307f80b1ba0757731716512411317103764a51651544812512411310b13b74764a61760b7673,
0x106515466273225124112103236257667226243207f8084a61762722623321210417105544816512411317104a51544812512411310a57546855654a6176] 1036 trivial (by decide +kernel)
private def b2x3 : Nat := 0xffc03ff00ffc03ff80ffef89a00ffe01fedf7fb7fff801000040007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x3 : NoFit 2 b2x3 :=
  closeBox [] [
0x135435049505075465008d80f07656535007f81117f8104b66b917f82107f80207373252131047666343212117649327326333218d80909859068071048112113207f80a17f82308152169142141033212148011007f80107f807,
0x117f8130537542632321217501104b649516535435049505465008d80f0b656535007f81117f8100728000737760737b77761657b94b64a51651728124b60762630b566515406555464016417f80d1604b617281217f8130507b5,
0x15214b32321217100b66b35b93b64764b71760b67762b36733324b737627307077377677349737618d81517f8160762630637651542401542401544b73761650b37631605b93b56651540547a464016417f80d06f814496172812,
0x116517f81305465008d80f07f81117f8100733760403541651728120762630b566515401078064016417f80d4b617281217f8130b53500737761654b606337616517f81305465008d80f07f81117f8104b66b917f821072800032,
0x177377677349737618d81517f8160762630637651542401542401544b73761650b35635b93b566515401078064016417f80d06f81449617281217f8130955543500b66b35b93b64764b71760b65762b36734b717517f816063376,
0x134007f80e17f80d05375426315333212175011049516535435049505465008d80f07657556535007f81117f81007280008171012113207f80a07f8023b90907100b66b35b93b64764b71760b67762b36733324b73762730b62b3,
0x107373212161047666343212117649327326333218d80909859068071048112113207f80a0728000217104545815216501543321216502407100637765757655542733321212405106954542404a41540947540a464007280c054,
0x16954544a415405434008074075408064007280c07f80e17f80d0955543500213107325215503100516106653515506651760657501756656731324b717627317517f81607f80506337616517f81305465008d80f07f81117f810,
0x103276249657626117281209273232106233207f80807f81417f81353107f80a3b939848169141048011007f80117f82309071007377656506336506475477647566526456337657507567357617f81607f81417f8135b53b95b5,
0x117f80d2624b62624b66b917f82103275273235012049545205465008d80f05235007f81117f81007f80a26212007f80249212017280609869158162149213209273232107277616527246265273243162133207f8080767b6776,
0x164015464014207f80e17f80d0956523500a47541526504a475415207f81117f8100205320765654542722624b74b61761654a41540947540a464007280c04234007f80e17f80d0b55651540947540a464007280c04234007f80e,
0x148011007f8013b90b64763b25926724320b93b747667243207f8081762722623320655760625b617f8135752b75756b75754b22724b96b73b51754b22725b94b73b54b25b93b55b93b56954544a4154054340080640510554480,
0x164007280c04234007f80e17f80d03275273235012049545205465008d80f05235007f81117f81007f80a26212049217280607f80209869158162149213209273232109869158162133207f80853107f80a398481398691481410,
0x107f80e17f80d0956523500a47541526504a475415207f81117f81049217280607280006273247659247243206077677243207f8084b72721762722623320205320767655542624212405106954654542401654a41540947540a4,
0x109071006273247659247243206277677243207f8084b72721762722623320545a53755657765650545a536577636507636207f81417f8132a95a56954544a4154054340054740710554480640154640142] 776 trivial (by decide +kernel)
private def b2x4 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffe01fedf7fb7fff801000040007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x4 : NoFit 2 b2x4 :=
  closeBox [b2x3] [
0x107657556535007f81117f81007f80209859068071048112113207f80a07f80709869158162149213209273232109869158162133207f80853107f80a08152173252107f80739848139869148141048011007f80107f80417f820,
0x181117f8100728000a97983a54544915815216501543321212407100a94a03a54540a93a445407f8111540947540a464007280c05434007f80e17f80d07280005375426315333212175011049516535435049505075465008d80f,
0x107f80e17f80d4a56a90a455405434004035407f80e17f80d4a52a007f81e0955543500807503983544906807504a43544a404055417f80d4a56a90506807503546805504a43544a404055417f80d2a007f81e05465008d80f07f,
0x12724b71651ba4a50542404a54a46a05a917f81f0327527323501202b549545205465008d80f05235007f81117f81026212007f8024b62624b62624b62624921201728064b61ba6b917f82117f8230907100a4554054340040354,
0x117f80d03275273235012049545205465008d80f05235007f81117f81007f80a26212007f8024921201728060b74764b61762722623320b77763727b94b74b67762722627b94b74b61762621ba4b74b61761ba4b72a01ba2a0076,
0x13a54540a93a445407f81115405434008064051055448064015464014207f80e17f80d0956523500a07a94a52a475415265075415207f81117f8100205320761652722624b74b61761651540947540a464007280c04234007f80e,
0x10a94a03a54540a93a445407f8111540947540a464007280c04234007f80e17f80d03275273235012049545205465008d80f05235007f81117f81012007f8024921201728063b90b62965766b26722964764b71762722623320a0,
0x107f80106273247659247243206277677243207f8084b72721762722623320a03a54540a93a445407f81115405434008064051055448064015464014207f80e17f80d0956523500a07a94a52a475415265075415207f81117f810,
0x176112171049617636149617281217f81308071008d80307616515427326333224113118d80903173252071063262148031048012013207f80a01075149509575475175408d80f07657556555425107f81117f81007f80507f807,
0x171049148031012117280617f82309153131033249112131049101059171008d8030733761651540546410a93985a53a44846546a95a53a46a94a53a46a90416a407f81e07280c08051034107f80e17f80d076263061776273232,
0x107f8043a90507515506a57a93983a049068041049111006273247659247243206277677243207f8084b72721762722623320917104914803101211728063b90b64763b25926724320b93b747667243207f808176272262332091,
0x10762630807101614b617281217f81301075149509575475175408d80f07656555425107f81117f8104b66b917f82108071049333213118d80903173252071063262148031048012013207f80a07f80107f80717f82307f805824,
0x13b93984906805100b66b35b93b64764b71760b767309777618d8150b65762b367317107f81717f81607666306149677676149617281207666316107f81417f81308071008d8030737760737b77761657b94b64a51651728124b6,
0x162148031048012013207f80a07f80107f8073b90b64763b25926724320b93b747667243207f8081762722623320807104921211728060b33b52955542516404a415425105465008d80f2b353108071049849262113207f80a240,
0x10b767309777618d81502153267317107f81717f81609565109575475175408d80f05435107f81117f81007666306149677676149617281207666316107f81417f81308071008d80308071049333213118d809031732520710632,
0x108d80306273247659247243206177677243207f8084b72721762722623320807104921211728060a95a569555435064055435004055425107f8112403a93984a04906805100b65653642b96965657545b66964764a51654b7176,
0x1091651310154491251241310491010591710] 842 ⟨e2x3,trivial⟩ (by decide +kernel)
private def b2x5 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e2x5 : NoFit 2 b2x5 :=
  closeBox [b2x0,b2x1,b2x2,b2x4] [
0x107f80a07f8070986a83a249262113202149248273243162133207667266273232107f80853107f80a09273252107f8073a839849068041049111007f80107f80417f82029807f81c19882517f81a82417f81d198176154132110,
0x18000506a50a83984955855a46546a83a55a45502406a83a54a42406a83a54a46a807f81e05075465008d80f07657556535007f81117f81007f80207373252131047666343212117627326349233218d809091710681521492132,
0x148012007f8084801201728060105807100105212506403101751542733324911214802502403104800728000917100a83a54540a87987a44a95a83a468445407f81115408475474075408464007280c05434007f80e17f80d072,
0x148035007f81117f8100805205320a83a54540a25a83a445407f81115404075416526217627226273212044004234007f80e17f80d0506a50527a56524506a83a56a807f81e05465008d80f05235007f81117f81007f80a480120,
0x157556555425107f81117f81007f80507f8070323626a81a647667243203236247667243207f8081762722623320a83a54540a23a445407f8111540a464048414205434007f80e17f80d050754152052621350310491480350110,
0x14a54a46a807f81e01036107f81417281217f8130a84a13983a455424159048055464171008d80307616515427326333224113118d80905445164132171043224132149213207f80a0a56510a575171008d80308575408d80f076,
0x116525108475408d80f4a50a47413542414a54a46a15a817f81f0733761653544a54a46a807f81e0762630a45540a67613411215106654841647542513414a548415414148416417f80d4a50635a617f81f0543414a54a4354241,
0x181417281217f8134a50543510916510a475408d80f07f81117f8102a10917413983546917414a53544a43544a505435109165135407f81117f8104a46a807f81e13109869158162158162149213207f80a08171008d803073376,
0x143207f8081762722623320a47a27a83983a45546415904804101544812513102411211728060a45546512411317104a41544812411310a65651760215326730717734a637618d81517f81607f80b07626301036104175416507f,
0x18272988263a80323626a81a6476672432032362476672] 482 ⟨e2x0,e2x1,e2x2,e2x4,trivial⟩ (by decide +kernel)
theorem shape2 : NoFit 2 (roots[2]?.getD 0) := e2x5
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b3x0 : Nat := 0xffc03ff007f803ff007f803ff00bfc01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x0 : NoFit 3 b3x0 :=
  closeBox [] [
0x117f81608556579839537577656517f81345405437536425467666517609165134145107233209237265217280607333204031012117280607f80707f80457517f81603266366277656517f81329445407f81115417f80d17f810,
0x126313226237626309141029545445005435141045449119045007f81111025011025135425016517281217f81309879566517606557637165134145107233206577637265217280607333212104031008d80307f80707f804575,
0x115031013212107f80717280627305031035415213135417215223205031035437315323212107f80713218d80907f80402111013225135427327225017535437617518d81517f81607636253247646307636253247646307f814,
0x181149107f81c05469509579808d81b05071012149107f81c09151065011039575425008d80f01062179065011075415225075415207f81107f80809242179041005475064041007f802310121132273276165175154350310121,
0x139071008d80305071075475165039575408d80f07657556575425107f81107f80507223202151069079819279819201049025075415202159237201059025051017575425149025017507f81709051065011075425008d80f07f,
0x171008d80309879566535406525107f81107f80509879566535409051025036507f81149107f80407f81c47656407f81417605435109859109165109175175408d80f07f81c07f81104155475171008d803075776565754651095,
0x119817f81a17f80d05479536506475477627566535407f81109879568536575436506475477627566535407f81107f81c47656409566535409079777636579065011077636575425125036507f81105435109175136507f811041,
0x136044009456426179024051007f80149129456457617f81607f80407f81416417281217f81308051015424149104031049008051007f80148107f80449429808051024148104031048008051007f80149107f80448429807f81c,
0x177616407f80e07f81c04171008d80304171016107f80506555464016044049006555426124041049111007f80105469408d81b01034004031007f80209051007f80149107f81c04031012126213226326277616407f80e054565,
0x111007f80109869479808d81b07f80e09273252149226213226326277616409064016004031007f80209051007f80107f80e49107f81c09064036044009051007f80156449129657617f81607f804061591091661341041791761,
0x118d81517f81607636253247646307636253247646307f81426313226237626304171016106277616436243201074132107f80826213226326277616406555466134107f80e07f805094798196776164010340490096390410491,
0x107676279857627339247243207676257627347243207f80817233202134132135437333216537314333217637333207f80718d809041321110241121132241354273376165354376165354240376165354272132165273376272,
0x112057627377263212004274031007f80212009051007f80149107f81c02131049469102179124079849449008d81b05474071008d80302131049107f81c04274071012107f80507f80805434031012107f80717280607f804273,
0x167616515424148024051017147607f81727616515459439849105469408d81b07223212109262113207f80707f81c07280c03253152134107f80e01074139071008d80307f805072232021510240798594192490798192062732,
0x139064007f80e11024124035416517609859101079134105464107223209152109879162149213207f80717280607280c07f80e07f81c01074171008d80305464104159435405424051016525107f811476041710171480240710,
0x181206237646253225207f80817280603246277636566313267626309679879637666517281207f80707f81c57507577636425467666517617f81617f81345407f8111540914105983942844546400987806402b84766b5465454,
0x177647576549166137666517281207f80707f81c57507577636425467666517617f81617f813454072732754773672132776565272375673776565032762776365663262676096376665172812065362332092762676065662172,
0x137567377656509579819677629536579819667606575436437666517281206536233206237619246225253249112149079819225206273277636566376267606566217281207f808172806062532776365663132676263061110,
0x1072732754773672132776565272] 945 trivial (by decide +kernel)
private def b3x1 : Nat := 0xffc03ff007f803ff007f803ff00ffe01fe007fb7fff807f80040007f803ff00ffc6dfe00ffc03c9007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x1 : NoFit 3 b3x1 :=
  closeBox [] [
0x181e17f8160b47544b83983b54952b46b83b548545448415417f80d17f82306273247646307636253247646326207f81449213226313226237626305435151049165011045425148535425016517281217f81317f82029807f81c,
0x13546b50b83984955855b46546b83b55b46b83b56b807f82108575408d80f0766652a71765a92a75a92a757535407f8114b40b85b53b47545b55b84b517f8220b87b47541754a50b87b475448535408d80f4b42b84a71ba6a917f,
0x10507103a103252151027327213225112107f8052501102517542501752724a74a26a917f81e0a31325a92a74762732724b637618d81507f81117f8163b80b83b64764640b85b53653b45b84b53b446407f814164176076775365,
0x181705435151049165011025175425008d80f17280607273201065165011075415225125075415217280607f8080a367305377373218d80909253267315307f80b0a343249213207f80a07333212111025165075408d80f07f807,
0x148517506557637207f81717280607f8080733321211104a34a22512505a92a74851750a367315303237307f80b0a343249213207f80a07f8170a56a917f81e07f80717508575408d80f0727320215a23720527a275275417507f,
0x107f8073a93b839849068041049111007f80107f80417f82307f8113a909869558566535456409869558566555417f80d01065165011036575425125036507f8114764b6176032672152072732076375165754672752485175754,
0x116507f81417f8133b80916510b13b475408d80f08171008d80307657556555425107f80501075071007657556575031048007280007657556535007f8020317320b47543b25a215262117280602151073232107f808092732521,
0x180807f80705435151065011075425008d80f07f8054a703212125011075427327225037617518d81517f81607f8040a6776054351510491650110251754250165172812076362532776165754663262132776165754263262776,
0x107657556555425107f8050a77763657542a74763654b617604071055449125148055031049105071008d80305249237205175425151017575425125017507581703277215207f80807373207373212149217280607373212107f,
0x17984955855b46545b40986955857543b52b455417f80d6b83b56b83b56b83b56b83b56b807f8210763624326634761324a626326237616517f8130b85b517f82217f82308575408d80f09165109175175408d80f08171008d803,
0x14921728060103510737321210b575171008d80307f80507373212101059171008d80307373212107f80507f80407f80807f80707d8174a717517f8160763624326634761324a626326237616517f8133b80763753653546b50b8,
0x125049616517281217f81317f8202980757765852756653984764955856654b61760543505104851757542732721324912512501104a73764851757542732722512504a748517503267215206557637207f808073732032773332,
0x148011007f8011104a21a16a917f81e07f8040657547763653b46b94b63b445449515417f80d17f8230a26a93a65964764630a93a346307f814132263132262376263054351650410495354480250110165480250110495251354,
0x111027213225011035427325037617527218d81517f81607575435037649516535435049505075465008d80f0507100a37321523321520a85a27326a95a207f80705465008d80f0658001a007657556535007f80207f8110107a1,
0x11641760546511104955753542512501102764951751653542504950b97b575408d80f07255207373212104071008d80307315333212107f8054a207f8072a75753544b40762a75755653544b56b43544b45b917f82207f811021,
0x117f8161a93984842406b43b93984944846b445449515417f80d3b902175131049101059175171008d80301075149509575475175408d80f07657556575425107f81107f8050763757653545b55b93b64764640b93b446407f814,
0x180f07f81107233205475249505459575408d80f0b47542a215207f8116a21728060737325a207f8076a917f81e0545957541754b435437617518d81517f8160b47546651760a73a124151025164011025104131008d8032a7575,
0x157535425125011027649517516535425125049505459575408d80f07273203275233249217280607273215207f8080a367309373218d8090a25322a767315307f80b0a93984a73a26924824324a313207f80a07f8070b475408d,
0x14a31322631322623762630b93b475416517281217f8130b57544b93982b53b44846b93b449455417f80d07f80417f82307f8113a909575436506475477627566535407f8114764640547b456407f8144b4164176054651110495,
0x155064071035107f80507f8073544b40b05b917f82207280007657556535007f80202165213209273232105233207f80853107f80a08152173252107f8071544b43b939848169141048011007f801076362532596476463692432,
0x13625325964764636924324a31322631322623762630b475449616517281217f8133b902175131049101059175164171008d80307657556555425107f8050907100b6576665672552732176272552054252521550640310054351,
0x15217507106924325214a313207f80a07f8070b475408d80f07f80507f8040b475449737617518d81517f8160b475466517603235272151034164051034104051025107f80557517f8162406b43b93984944846b455417f80d076,
0x131049101059175171008d8030b475425107f8050727321210727320b475415217280607f80807333212107f80705071008d80307273203275233249217280607273215207f8080a367309373218d80906557667315307f80b0a2,
0x109576575425111049535425125011049535425125049505459575408d80f0543755647546766654b43544b4164176021751] 1236 trivial (by decide +kernel)
private def b3x2 : Nat := 0xffc03ff007f803ff007f803ff00ffe0040007fb7fff807fb7c40007f803ff00ffc6dfe00ffc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x2 : NoFit 3 b3x2 :=
  closeBox [] [
0x14a35a92a66654843544a22625a92a66654843541a92a66654843544843544843544841544b50b65b817f8220547653544b50b85b65b817f82248416448416448416448416407f81448416417281217f80d17f82317f81317f820,
0x15a92a74a35a92a71a92a747607f81417617f8163b80b83b54540b67763657b45b84b63b445407f81115406273247646307636253247646326207f8144921322631322623762630627327655633324a34a22621325a92a6665354,
0x180426216448416448416448416407f8141728120633325a30a85a65763a32625326a213207f80a1642624a64a26a917f81e48407280c17f80d0736a31325a93982a64a34a25a92a64862621a96b62a64760627325a32634a3263,
0x180507f80707f8040635322a77763634a31310217925324a349226213207f80a04131008d80304031049104071008d8030321214a349226213226326277616444004031007f8020323214a34a213226152151007f80107f80507f,
0x14544b53540627766635324a32631324a62623762630417101610765757653546613414b548415434107f8050323620a37320767b666217280607f80804031049104071008d8030a273204071012117280606373212107f80807f,
0x134007f80203232149112111007f80107f80448407280c2724a74a26a917f81e0b87b556575437616548435416537617418d81517f81617f80d17f82309869658677647566537606555477636507f8145756844544b5154054584,
0x14a737616548435424124048407280c0733327765653544a36732722a677656535407f80e4b50b83b67761653544b74b55b84b417f8220a47a93a66761653540417101a10a95a73a66761651545a134107f8051a10806401a0010,
0x14a74a26a917f81e0a97a77761653541654b637618d81517f80d17f8163b80a93a74760a67a36736a94763a367307f8171322732723761651540b87b54544843541651760545847540a36731311102a6776565754273241240110,
0x14921728060a367306357677373218d80907333207f80b0a353207f80a07f80807f80707280c07f80e0b54545a43540417101a10a95a73a66761651545a134107f8051a10735a30403101216a213207f80a07f80448407280c272,
0x10407101210723214a75a20317a32733a25721315a94a32733a25725a94a33a25a93a25a907f81f07f80507f80417280607273201064112104031049104071008d80304071012107f80507f80417280607f808073732076373332,
0x180417f8233a90b57546855654b61760655545b66763752b85b67764655b46844544b51651540545842761657540a36731311102a67765657542732412401104a73764b516548435424124048407280c0b5754072732010641121,
0x149124011048435424048407280c0105807407100547403104800728000b83b575424007f8020317320a27215103a95a262117280602151073232107f80809273252107f8073a939849068041049111007f80107f80e17f80d07f,
0x17987b44b95b83b468445407f8111540417546410405104847547414b51b448435434148407280c0b83b555434107f80e17f80d07f8050b83b54540b87987b44b95b83b468445407f8111540545847540546405104b51b4484354,
0x113226377616407f80e17f80d07f80707f81417f8133b80b455408455434106535477656506177649136106535457577636507f81417f8133a939849148154135407f80e17f80d4b50b15b817f82208171008d8030b83b54540b8,
0x177609266217281217280603256257626207f8080655547763656844544b51540545847761647540633321211107763657542412401104b548435424124048407280c0627763625327761646a326243206373207f80b492132263,
0x13546613414b548415434148414107f80501074031049104071008d80304048016044004031007f8020323620b676232107f80809273252107f8073b839849068051007f80107f80507f80448416417f80d1728120a2732092762,
0x180807373204071012117280607373212107f80807f80707f80507f80407280c4a70545b575416537618d81517f81607f80e17f80d0a67760657a64967655543a93985a64966656844545a66651540417101610a6761341665484,
0x14a32731310817213985324915816216a353207f80a07f80807f80704171008d8030b555434107f80504031049104071008d8030727320806401200a27215103a93984a257262149068051007f80117280601074071012117207f,
0x10655545b66763752b85b64765b46844544a73764b51651540545843761657540542401105654847542412401103764b516548435424124048407280c0b57546855654b61760b57540723321210737321210737324a7176] 1000 trivial (by decide +kernel)
private def b3x3 : Nat := 0xffc03ff007f803ff007f803ff00ffe01fedf7fb7fff801000040007f803ff00ffc6dfe00ffc03c9007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x3 : NoFit 3 b3x3 :=
  closeBox [] [
0x180316107f8050a17100b464006f8004400a152111007f8011101a107f8044a22624a26a917f81e4b51654b50b95b417f8220967653544b50b45b917f82206457617f81616407f80e49616417281217f80d17f82317f81317f820,
0x104171008680316107f8050103400607407100b464007280007f8020317a37a93982a14815a93983a169148141048011007f8010b77b47546b93653b45642a757617f81607f8040a13410403a05107a93a3532361121041710086,
0x104031044008051007f80107f80507f80446447616449617617f81617f80d3b90986b87b55b93b54540b93b445407f8111540a26a93a65964764630a93a346307f814132263132262376263091661341076765754240510165361,
0x107f8040917417101a102134107f8050407101a10327a26321211a06407106a93a353212107f80507f80416407f80e4a22624961641728124a26a917f81e09166134101036107f80502137246207333212107f80704071008d803,
0x107f8041652620327a22a77761642633a24324a313226326277616406f81407f80e4961641728120a37322636a22621323764a32630a13410403a05107a93a353236112104171008680316107f8050407101a104071012107f805,
0x166134104171016107f8050103400547b464016007f8020317a37a93982a14815a93983a169148141048011007f80107f80406f81404171016107676134107f80506575464016001034007f8020324a34a233212148011007f801,
0x127327249716537618d81517f81617f80d17f8230a87a659677636506475477647566526437607f8145750756765b566549617617f8162b95b56954544b41540627766635324a32631324a6262376263096776164496776164091,
0x15b45b917f82207233204131015424112105434005464014207f80e0a373212007f8021200a162111007f80107f8046a21728060737325a207f8074b50657763b55657545b45b917f8226a917f81e0326733a2672132776165354,
0x11322732723761651540b64657b44544404802401102412403541651760947540b93985b53b44846546b95b53b46b93b46b90413103406b407f8210733327765653544a36732722a677656535407f80e07280c4b50a7776565754,
0x13320413101542411210817104a31a104274071012107f80507f8046a21728060737325a207f8076a917f81e0326733a267213277616535427327249716537618d81517f81617f80d3b90a24326a93a74766730a93a367307f817,
0x177656555434107f8050723320321203104923723321212401200a35320627761655547723423324a313107f80a04071008d80304071012107f80506780849217280607333212104031008d80307f80707f80407280c07f80e072,
0x131008d8030678084921728060a76733a27323764a327307677366373217649337333218d8090a93984a73a26924824324a313207f80a07f80707f80407280c0765654a727616575407656555437174131049104171008d8030a7,
0x15543410723321210655546411311764a32731310a93984a73a24924824326214a313207f80a07f80704171008d80307f8050723320321203104a34923723321210a35320107207103321a16212a74a35723324a313107f80a040,
0x109273232104233207f80853107f80a08152173252107f80739848139869148141048011007f80107f80e07f80417f80d17f8233a90b52955653b96a93a74765b56954654543761654b41540985946847544b51651760947540b4,
0x15b417f82207280c04068051034107f80e07f8050947540b93985b53b44846546b95b53b46b93b46b90103406b407f8214b50b95b417f82207280c0907100403544b50b05b917f82207280001054075424007f802042621492132,
0x126277616406f81449616417281207f80e17f80d17f8133b90986b87b55b93b54540b93b445407f81115402171049174131049101074171008d8030417546410b93985b53b44846546b95b53b46b93b46b90416b407f8214b50b9,
0x104171016107676134107f8050407104811210637321213320a353207f80a07f80812104071008d80306575464016004031007f80208051007f80107f80507f8041652620986925825323982636924825324a32634a3262132263,
0x136044002137246207373252107f80739848169151007f80156457617f81604071008d80301034004031007f80208051007f80107f80507f80406f81449617281207280c0763625325964764636924324a3132263132262376263,
0x166549617617f8162b95b56954544b41540947540763625325964764636924324a313226313226237626309677616449677616409166134104171016107f80507257676273212146207677357626243256333212107f807054565,
0x107333212107f80704071008d80309071004075424108064007280c07280008051007f80107f80507f8040b575416537618d81517f81607f80e17f80d0963b97985967765b536506475477647566526437607f8145750756765b5,
0x116527337627218d81517f81607280c0b575416517607656555437174131049101074171008d80304068051034107f80507273212107273201064012007616555477246214262124051007f80102137207f81714217280607f808,
0x108d80307f8050727321210727320407b464012009869158162157262151007f80117280607f80807333212107f80704071008d80301034004031007f80208051007f80107f80507f8040326736721327765656544a3272132497,
0x10b57543755653b94974765b56954654543761654b41540947540844985947544b51651760b45543410723321210217411316217766731321764a32731310517542736325714517416216b454162113207f80a07f807041710] 1191 trivial (by decide +kernel)
private def b3x4 : Nat := 0xffc03ff007f803ff007f803ff00ffe01fe007f86fff007f801c8007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x4 : NoFit 3 b3x4 :=
  closeBox [b3x1,b3x2,b3x3] [
0x151007f80148107f80457517f81603266366277656517f81328545405437536425467666517608165134145101035044008051007f80148107f80457517f81603266366277656517f81328445407f81115417f80d17f81a17f810,
0x181607636253247646307636253247646307f81426313226237626305178151028545445005435151045445007f81125011025135425016517281217f813075385598676295385665176065576371651341451076565350440080,
0x181107f80809878071012131013248112107f80717280607f80427303122111035415225125035417215223203132111037333225125035437315323207f80713218d80902111013225135427327225017535437617518d81517f,
0x118277263212007657556535007f80212005475233253162111007f80107f81105468505475268517501078052037207f81707281805071012148107f81908151065011068575425008d80f09878065011075415225075415207f,
0x147646407f81416417605435108165108175175408d80f07f81101078175171008d80307577656575465108578071008d80308575475175408d80f07657556575425107f81107f805072232054785754152754152080650175273,
0x107f81147646408566535408065011019848536575425125036507f81105435108175136507f81104171008d80301075159829538566535406525107f81107f80505456477627566535408051025036507f81148107f80407f819,
0x179139848438141009878041007f80511007f80107f80408166134101036107f80504071036044008051007f80148107f80428456457617f81607f81416417281217f81317f80d17f81a824198085754365064754776275665354,
0x180401036106555466134107f80504058036044006555424048011007f80107f80456428657617f81608166134106178176177616407f80e04171008d80304171016107f80506074071008064007280006555464016007f802098,
0x177616436243201074132107f80826213226326277616406555466134107f80e07f80508064016004071012126213226326277616401034007f80e07f80206575426124057616548438126141008678041007f80511007f80107f,
0x114333217637323207f80713218d80904132111024112113224135427337616535437616535424037616535427213216527337627218d81517f81607636253247646307636253247646307f814263132262376263041681161062,
0x164014207f80e06273212057627377263212007f80212008454233238153162111007f80107f80805434031012107f80717280607f80427307676257627357243207676257627357243207f808232021341321354373332165373,
0x123212108273272148213207f80707f81907280c03253152134107f80e09878071008d80307f80507223206273212057627377263212002151064014205434007f80e07f80212008041038277233253162111007f801054340080,
0x178064007f80e11024124035416517604131058108151034105464107223208152105175445174162153254123162143254162148213207f80717280607280c07f80e07f81901074171008d803054641098481054684072818072,
0x148011059828448148059828407281809239878276267603276237666517281203246277636566313267626306575436437666517281207f80707f81957507577636425467666517617f81617f81345407f811154098784454098,
0x167213277656527237567377656503276277636566326267606575436437666517281257507577636425467666517617f81617f813454072732754773672132776565272375673776565098384798021710251680110598284481,
0x182629882529807f81c198072732754773] 791 ⟨e3x1,e3x2,e3x3,trivial⟩ (by decide +kernel)
private def b3x5 : Nat := 0xffc03ff007f803ff007f803ff00ffc01fe007f803ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e3x5 : NoFit 3 b3x5 :=
  closeBox [b3x0,b3x4] [
0x182582417f81d198176154132110] 8 ⟨e3x0,e3x4,trivial⟩ (by decide +kernel)
theorem shape3 : NoFit 3 (roots[3]?.getD 0) := e3x5
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b4x0 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e4x0 : NoFit 4 b4x0 :=
  closeBox [] [
0x127333212111007f80103246346203246346207f81423226337616535031012113226313226337616505141045001045145007f81121025035416536333212111016333212125011035425008d80f17f81317f81007f80707f804,
0x166567333255057666527313217627317517f81606566355317627333218d80904075425175064071012113207f80a07657556535007f80207f81105425008d80f07280007667346343207667346343207f80b354165376273176,
0x14517507762756655504766651760501756656733325505b757666527313217627317517f81606566355317627333218d80904075425175064071012113207f80a07f802050710375765451750776275665550476665176075550,
0x117f80d07280007377667376373212111007f80105456556436307f80b07f81417281203236333218d80905045464041005445064041007f80235424015424031012113207f80a17f813010350310075776565350050710375765,
0x145456366515406556336273212124011066515424016417f80d07280007377667376373212111007f80107f80b060665154563632121240310076775754273676665264454563665154065563362732121240110665154240164,
0x115427333212134031007333212131037616535424007280007667346343207667346343207f80b37627317627333212111007f80107280c17f80d076263054565564363060665154563632121240310076775754273676665264,
0x167276273206052031077656427266253212157666217280617281203256257626207f81407f80817f81307267343242171007347243242171007f802121332273132273376165154032121110376165273240376165354076165,
0x157677255262111025011035425008d80f17f81007f80817280607237627218d81517f81607277667276273207636206353277676277626302071059266253252157659266217281207f814172806063532776762776263072776,
0x162111057224067616535402157236262124011077616515424012003273171027363262122041057262111007f80107280c17f80d01052152037207f81705175435172111075225075417506557637207f81703235207f811062,
0x112003273171027363262122041057262111007f80107280c17f80d07f81703235206557637205175435172111075225075417507f81707f81106257677255262111025011035425008d80f17f810073732673772776165154042,
0x105476475455233215233215266506475408d80f01055175465036575425036507f81117f81047607f814176072332010521520372073732673772776165154042621110572240676165354021572362621240110776165154240,
0x107657556555425107f81107f80517f81004171074051075464056536475456505151075465036575425036506475477627566535456406475477627566526455417f80d07f81117f810476041710740510754640565364754565,
0x101036107f81417281217f81307f80504131008d80307280c17f80d07f80705435107657556555465105051075475175408d80f07f81104155475171008d80307557656555465104155475171008d80305051075475175408d80f,
0x117627313105175427363257145174162154162113207f80a07656565457116537618d81517f81603253152134107f80e07636256154162113226313237626302072117526555413224051026376177616406555466134107f80e,
0x137618d81517f81607f80e07636256154162113226313237626301036106555466134102072117526555413224051026376177616407f80e07f81417281217f813040710251741640754165176076673532661541621376273132,
0x103256277636566377636507f81417f81345407f81115404135424103173252134104071025174164075416517607667353266154162137627313217627313105175427363257145174162154162113207f80a065476654571165,
0x177656567353237567377656503256277636566377636505171077647566556137657506475477627566526457617f81607f81417f813454072732776565673532375673776565075776076775776561310161310161665172812,
0x133212117616526117626134127625427233212117616525426134117616525426114116525417616526233212114135416517627226233212105171055435144155405171055435144155407f81124115424131008d803072732,
0x105456546254152106545446254152107f808176254261141165254] 984 trivial (by decide +kernel)
private def b4x1 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e4x1 : NoFit 4 b4x1 :=
  closeBox [b4x0] [
0x1824176154132110] 5 ⟨e4x0,trivial⟩ (by decide +kernel)
theorem shape4 : NoFit 4 (roots[4]?.getD 0) := e4x1
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b5x0 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f86fff007f801c8007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e5x0 : NoFit 5 b5x0 :=
  closeBox [] [
0x17541531722322a25320325722a21728060707502407767541731522322a353204055425255061012117280607f80817281e17f82017f81f05067008d81507280007051007f80105031007f80207f81625107f80517f81707f811,
0x177215273212003257207f80717280604075425112155064061015473225112155061012123207075024077675417315223207f80a53204055425255061012117280607f8080723a20523326a313207f8086a37ba070650240776,
0x173225112155061012123207075024077675417315223207f80a53204055425255061012117280607f8080325a27323ba6b25a27321ba6b25a223203278217207f8074821872a84821872a8482532040710754152251131460376,
0x151073232107f80837051007f80105031007f8020107507100323a25ba6b21ba6b223207065024077675415317223207f80753204071075415225113146037677215273212003257207f807172806040754251121550640610154,
0x117f80d25107f80507657105167105177177608d81507f81604155475171008d80307055031007151025007f80207031077677177608d81507131037647107f81607f8040ba3b73a737657003257202151033173252107f807021,
0x180607273252112007f80702151073232107f80837647066051007f80127607f81617601075071007656006077646105066007281207f81307280007676051007f80105031007f80217f81401025124051024004031007f802554,
0x12b35b717f82205232155061067312153218d80905232113207f80b0326a32a27ba5a77ba5a717f81f07f80807280006051007f80105031007f802276010750710040710554460750310460072800031732076570660510621172,
0x10ba6b24a27321ba6b257223268238748253207273212047273212005474061055425112155061012107f8071728060217a27ba5a717f81f0a54545a43545ba2b75a44ba6a71ba0523324833870875832b817f81a05465008d80f,
0x10326a36a27ba5a77ba5a717f81f27606055031007151025007f80227607f81617606177666106031006021077627136157607171036166067657107f81636151025007f80207281206055031056107f81317f81407f804070710,
0x180807281225007f80207f81317f81404155475171008d80307273232102131073252125207f8083764704605503100727324613210ba3b76a75ba0b35b74b317f82233105222013207f80b07f8084a737646167151025007f802,
0x131007165105075425008d80f07f80207f81617605131056106176031005166101065112105175475175415325075415323207f80753212106165113105075475125075415223207f80a53205172131047137646012017280607f,
0x173232107f80855021007f80411007f80207f81617f81705435064071052133173252125207657056025024071032145232107f80851024124051024124051025004031007f80224155417f80d07f805021751310276471054751,
0x180f07281201036077646025005475121002131073252125202131053173232107f80855021007f80411007f80207f81317f81405467507575408d80f07577608d815054751310470250054751210021310732521252021310531,
0x107f80805075425008d80f25005475121002131073252125202131053173232107f80855021007f80411007f80227607f81617607666505171005171076566007280026025007666077636546055021025111007f80206575408d,
0x147325318d80909659546575132125213207f80b0a838708768315303278313007f80a0b575132125213207f80b17f81a2a87ba1a67ba1871a67ba2a81871a67ba2a81a67ba1a60321215106a32517ba1a57ba1a517f82017f81f,
0x12a81a60874822a81a517f82017f81f18748218748273212007f8070967764755655947546965941a92a66965a909649517f81c4ba4a51ba0b838748308568717f8181b60877b838748308568717f8181b517f82317f822052732,
0x121007f80411007f8020326a36a27ba5a77ba5a717f81f2760823874821527321520967764755655947546965941a92a66965a909649517f81c4ba4a51ba0b83874822b81b60877b83874822b81b517f82317f8220a83874827ba,
0x117636555425106171008d80306575408d80f07281203233132156107f81317f81405467507575408d80f07577608d81501037137647107f81617f81725101066025051047535425147505075425008d80f250054751210075550,
0x105475151047647575425125011047535425047505457565011075425008d80f27605031004031055447125101057171008d80307f80206575408d80f27607f81617607666566106576157607171024037646031047107f816] 984 trivial (by decide +kernel)
private def b5x1 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f86fff007f801c8007f803ff807f86cfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e5x1 : NoFit 5 b5x1 :=
  closeBox [] [
0x13a20323423326a313207f8086a37ba04075424107064007280c17281e17f82017f81f04067008d81507f81607280003173257202151033173252107f80702151073232107f80837051007f80104031007f80224107f80517f817,
0x12411311ba6b25a223203278217207f8074821872a84821872a848253204071013146037677273212003257207f80717280605474061015424112123204077064077617314223207f80a53204061015424112117280607f808072,
0x104077064077614317223207f80753204071013146037677273212003257207f80717280605474061015424112123204077064077617314223207f80a53204061015424112117280607f8080407704606406103ba1546b25a2732,
0x167107077647008d81524007f80207f81601074171008d80305474031007151024007f80207477677124077647008d81507131037647107f81607f8040107707100ba3b73a73765700323a26406105ba1546b22411311ba6b2232,
0x176166077657107f81636151024007f80207281205474031056107f81307f80405055476074071007656004076077604066007281207f81307280007676051007f80104031007f80224107f80517f814076571071541570310041,
0x16a15a86835a86830107a13616761875832a817f8182322a35320a73767a555446024012017280607f80807280c17281e17f82017f81f07281224007f80207f81301074171008d803061776661060310060210776271361576010,
0x15320a73764717ba1a737646012017280607f8080417617417107ba1a17ba0546410ba7a13616761876761870a13615a838757607f8162b86820a13617763876765822a818717f8182322a24825321210a55546a12401105a8683,
0x112017280607f8080106411210a97a87820823877765827322a818718217f8184822a848223207f8072a84825321210107616411310a86830ba2a81a73877765837ba2a81a73876765832a818708138317f81a17f81823207f80a,
0x16764713613a76761876761870ba6b83a838757648317336138757607f8165ba2a80a53542a14ba4a517f8201ba2b81ba2b81ba2b868302171047136156067618708138317f81a17f81814223207f80a532041721310471376460,
0x117236138757607f8162b35ba2b35ba2b35ba2b34ba0a53542a14ba4a517f8201ba2b81ba2b81ba2b81ba2b868201076077668218748108273238758207f81967618717f81814323207f807482532121061710641131010760110,
0x103257273252112007f80702151073232107f80837647066051007f80124107f80527607f8161760413105610617603100416610106411210107602401103a76764713615ba3a76762b35ba2a71876761870ba6b83a8387576482,
0x10875832a817f81a07280c17281e17f82017f81f07f80a13102132024213207f80b24007f80207f80806171008d80305474031007151024007f80207f804010560740710054740310460072800031732076470660510621172806,
0x13542a14ba4a517f8201ba0b83870b868308168717f81817f81a1b60b83870875832b817f81a0b17ba18d82117f82317f82207280c0837a83871a64837ba2a81871a67ba2a81a67ba1a60a31a17ba0546410b85ba7a12b85a8387,
0x16b839677668257273238768257223238768238748253212109669575435107667146154135407f8112963764714615413100417105544616411310546410a93960417407103543404954943545a949509159617f81c17f81d0a5,
0x152107f80738748138708338117f81a33102124213207f80b07f8086a73764616a737667146151024007f80207f80407071004075424106064007280c07280006051007f80124107f8052760a87ba1a96b82a8396776682572732,
0x102171047174131047101074171008d8030547403100727323210203425320a37a73876b33a3683573732] 809 trivial (by decide +kernel)
private def b5x2 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f86fff007f801c80010003ff807fb7dfedfffe0040007f801fe00ffc6dfe007f803c9007fa01fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e5x2 : NoFit 5 b5x2 :=
  closeBox [] [
0x119677618717f8182970747717977761a707138737647107f81617f8170a939417f81d4ba17f8202a83ba1a909737606171059769477159707647107f81617f81746129646129646129646129669407f81b17f81f17f81c07f804,
0x137606171059769477159707647107f81617f81746129646129646129646129669407f81b0a75764714617ba1a92972966947ba1a90945a939417f81d4ba0617762644717612971877762641871967761876a80873a8587776264,
0x152125213207f80b07f8081b917f82229707169707177627408d81506459637647107f81617f8170b97946ba6a94a41ba0963764957947544613507105b92963943915b92973945b93945b93945b917f82247129739417f81d097,
0x12967762644715616ba1a92972965766944612972961b90963760766610ba5a929779677626446007281226117f8143104711312b317f82309637666171008d80309637646113171017653246113118d8090617963764b3232461,
0x10747761a70a87a92a738737647107f81617f8176a917281e17f8200945543b96a52a46ba6a91ba17f82217f81f5940a94a41ba0105213101b94b36827324711212b25321212b253212109637666171008d8030967764603101b9,
0x117626429718617626418617f81429707177627467118717f81718117f8183a96a84947ba3a94943a97ba3a90947b97ba0963767a96a75a63ba5b95946642962762971760a67ba5b91a65765942641a609737656107f81317f814,
0x108d8150b838737647107f81617f8172b81a57ba1a57ba1a57ba1a57ba1a57ba5a90945542406103a95945541813502406101813507101817101817101816a80977871760647617102a8587576264181461297587176264297187,
0x11761814617101761814617101816b80763973875763b81870817105b82a83815b809768717618146171018107881917f81a17f8180613767717103717101817101817101816b80107716873b807438717f81a17f818071776274,
0x111057676129757629657629707657105167129657607f81617f81729669407f81b17f81c04171008d8030717103766645545712406103765a51814613507107ba6b82971761a51814612507107ba1a5181250710181710181710,
0x181617f81717f82307f80a13102179134162125213207f80b1b917f82207f8080617761a72972965766944717ba1a92972961766941a92972964947ba1a90107a17107ba1a17ba1a14ba17f8203ba1a917f81f491060710761660,
0x15764913611b95762616ba1a929757626417f8146944712971764712961761b92964941b92974941b94941b90837326214832525322521324832b80617761870835875832b817f81a17f81829707657105167109677608d81507f,
0x10a94a41ba0b86820b97ba7a939637646118737629818748229817f8184821b92b84b31b94b31b94b31b94b31b917f82207f81623207f8074825321210a94a41ba076671461241131710297296176471461241131096776060310,
0x126429758717626429718717626429718617626418617f81429707177677118729657627418717f81717f8184943a96a84947ba3a94943a97ba3a90947b97ba0107a16a917281e17f82017f81f5940ba6b24a2732121076397471,
0x13b85873b80966765a91873967762812b818717f81a17f81807f81617f8172b87ba1a57ba1a57ba1a57ba1a57ba5a908212109455425134162133207f8086831310217326316a858307f80a6a80977871760a7776361297587576,
0x15a52533326216832521324836b80977763875867763b81870105810207103327817b81864b34822326216b81864822521324836b818607881917f81a17f81807f81317f81407f8080765710703107767711877761876b8071787,
0x10325822323b82a24825321210765873966641a96b81872962762b7176064376561021341721] 837 trivial (by decide +kernel)
private def b5x3 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f86fff007f801c8007f803ff807fb7dfe00ffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e5x3 : NoFit 5 b5x3 :=
  closeBox [b5x2] [
0x167669459739669459707657007f81617f81746029646029646029669407f81b17f81f07f80103173205435064031062117280602131073252107f80705273232107f80855425064021025111007f80217f81c07f80545407f811,
0x12966941a90945a939417f81d4ba0107607762642516601101871967764701876a806477626466011019677647018717f8182970977766701a70a838757007f81617f8170a939417f81d4ba17f8202a83ba1a90973760ba7a7597,
0x11ba0ba7a96953947545b92953945b93945b93945b93945b917f82239417f81d09737607171059767669427177059739667669459739669459707657007f81617f81746029646029646029669407f81b0707766944704601a9297,
0x10407607101762514704602405101764704602400728000a94a41ba0963760967760107601a929757626407281207646007f81317f81429707069707077667008d81506059637657007f81617f8171b917f8220b97946ba6a94a4,
0x10747761a70a77702405103ba5b91765944702401a00a57a95a82a738757007f8010b95ba7a959455425064021025111007f80207f81617f8170b95945547ba2b96a92a52a45ba17f8226a917281e17f82017f81f594010340710,
0x11728062a20a95a04602405103ba5b91765944602401a00963767a96a75a63ba5b95946642962762971760a67ba5b91a65765942641a609777646007f81317f81407f8010525542322506402102a353225112111007f80207f808,
0x18142970743872746a818757627418729657627418717f81717f8183a96a84947ba3a96a84947ba3a97ba3a90947b97ba0a43a27327a95a83a26a95a86820827323875765822a818717f8184827320a27ba5b97a92a25ba7a92a2,
0x105373218d80907273258307f80a07177627408d81507657131018777668325113147011018729677647018707f81617f8174836a809778717609778757626429758757626429758717626429718717626429718617626418617f,
0x12971760763647760536831812513311106a87544607ba3a95765942640728120607766601103a75764602a757629717607f81317f81425368305373218d8090a27323316a858307f80a29707253201072133232158207f807683,
0x13101a93966764944714701a91873967762511101a91872967764701876b80767873b85873b80107717762516701101877764702b818717f81a17f81807f81617f8172b87ba1a57ba1a57ba1a57ba1a57ba5a90766643a7587276,
0x18140873743b87873743b86873b801035171025113171013107238202133207f80807f80448305373218d8090b818768313101035171008d80307071013107f80448307f80a4836b818717f81a07177627408d815094554250640,
0x103212158207f80707f80468305373218d8090837321316b858307f80a4836b80977763875867763b81870b85876766821325b82a81873864834825b80605101214822521324834826b818607881918617f81a17f81807f81317f,
0x15950546945a96a53955a917f81c5ba1a92b52a55ba2b54ba6a51ba17f82217f81f4548240765873966641a96b81872962762b71760763647760603107762642514601102975762644602975762640728120607101310a2382532,
0x10b37326b33b25323b20b37326b35b233207f8086b36ba1a53b57ba5a50a67766a75763a60a77765a63766a717617f8146a76a53ba4b56a53ba0527326a36a27ba3a517f8205b50957543b52ba3a9] 744 ⟨e5x2,trivial⟩ (by decide +kernel)
private def b5x4 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe007f803ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e5x4 : NoFit 5 b5x4 :=
  closeBox [b5x0,b5x1,b5x3] [
0x15703103765702400ba6b26a273252173252103173207647027417262117280607f80705465174132173232107f80854121005474021007f80411007f80207f81617f81707f80582507f80e17f80d82417f8101ba176154132110,
0x137666475435107f81154121005474021007f80411007f80207475407051007477057606071037647125131046007f81317637455424007280007667177637447154121024011007f80207280c07667408d815054741310664541,
0x107280c27605456464111075424105474051047646475424124011046435424146407280c27607f81617606477606475405466407280c07281201036077646007f81317f814240040710754451541440354076574664654351741,
0x107676466104175424105466407280c07281205474031046107f81317f8140417542410ba3b73a777467104071008d80307280c07667408d81501037137647107f81617f817241074754241010560710051310554460240072800,
0x10a53544527324316215103ba4a737623247156162124012013207f80b5b717f82204071024108d80307f80807f8020326a36a27ba5a77ba5a717f81f07280c27604175424101067124151046435424046407280c27607f816176,
0x18261540417542410403100ba6b24a273257223268238748253212104071024108d8030a57545ba2b75a54ba6a71ba0407104612411312b3131] 292 ⟨e5x0,e5x1,e5x3,trivial⟩ (by decide +kernel)
theorem shape5 : NoFit 5 (roots[5]?.getD 0) := e5x4
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b6x0 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff807f803c9003f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x0 : NoFit 6 b6x0 :=
  closeBox [] [
0x14a54843544840767a67ba1a817f8191a817f81a02111025075415333267313247357607f8130a77a91982a74a51a448455417f80d2a717f8170957985952943544941545984941a917f81d17281e17f82017f81f07f80807f804,
0x17984941a917f81c17f81d17281e0767a777618d81503252131067347233212167325213247357607f81617f8172a60a77766a72a67ba0a57a93986b75a71a54841b96a91984847541a52b75a72762a61760767a66a91980767a6,
0x10737323543525853546843544845981a90a959424007373235235407f80e09424055435007f8020a95985a72a66761613a87a777637156141007373232107f80511007f8010a66766a95a73a66a939817f81a098595354694154,
0x12b96a95954ba6a91ba0b73760a95ba6b719702111025075415333267313247357607f81617f8172b60ba3b91a97984953541b97984954941b917f8231b917f82209859535469415479849408d81b17f81c17f81d0a73760ba6a7,
0x18010763b76721324ba6a74731ba2b777618d81503252131067333212167325213247357607f81617f81707f8130b67ba1a92b64a63764734636321523766735531764737323523544940a93947ba5a939455417f80d0957547ba,
0x159719677659739629817f81c19808475479848408079848501068007281817f81917f81a24007373235235407f80e07280007373252151025235007f8020a77ba6b76763711611ba6b777637156141007373232107f80511007f,
0x181817f81917f81a24007373217647235235407f80e07280007373257152151025235007f80207373232141047111007f80107f81617f8170a97985ba3a92a75ba6b71ba2b73760735321217100b77ba5a90ba6a96b76761ba6b7,
0x155031012117280603256237667273205474055425141055031012117280607f81307f8070545856843546806981965866847983963760326732521324735760107507100b67ba5a9298296198096798484080798485010680072,
0x10a65765ba2a60a27ba0326a217281e17f82017f81f0ba7b73a77764b24a24724627321202b737647246237647273212002151065235007f80205175435141075415262111007f80107f813172806076672732054740554251410,
0x10827984850943987847540b67ba5a97982b618668407280c07281817f81917f81a0a95940926a94a41ba0a95ba3b60927984951b917f8231b917f82209279869408d81b17f81c17f81d07657256265255417f80d05235407f80e,
0x17a17516211324735762a717f81707f8130546514941545984941a917f81d17281e17f82017f81f07f80804155475171008d80301055155425107f8050325621ba2b62a63766b24723766727320b67ba5a9298296198096798484,
0x107f81607f81307f80a13105475162125213207f80b0517105546511310a73760a767317107657307f81617f81707f80a13105475162125213207f80b2a60a77766a72a67ba0107a16510a175119848475408d80f0a15a7376010,
0x14a41ba0735764615ba3b60735760a67ba7b64a63764734615b637647307f8160b17ba6b618d82117f82317f82224105135407f80e0916a93987a94a85ba7a92a75ba6b72a75ba6b71ba2b73760ba3b737667317117f817076473,
0x10217513104610325622322722b727607f8131764721764725321210517105546511310847983a90a949401069109179869408d81b17f81c17f81d4ba0a45ba18a820] 721 trivial (by decide +kernel)
private def b6x1 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff007f803c9007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x1 : NoFit 6 b6x1 :=
  closeBox [b6x0] [
0x10107905a917f81f1a939849505465008d80f01069008d81b17f81c17f81d24007377667376373267315273235255035407f80e07280006151035007f80206373232116041046111007f80107f80807f80407f81317f81407f811,
0x12980a94a41ba0327b35b917f82213009656307f80a01052125213207f80b0767a67ba5a96a77ba5a917f81f29817f81c19808475479848408079848501068007281817f81917f81a0b93ba3a95940982965764957901b92b73ba,
0x113105475162125213207f80b07f80804155475171008d80301055155425107f80507277667276273207676273212006265235007f80207676262111007f80117280603212146207f807010750710010740310554480750310480,
0x13ba3a959424006373235216055035407f80e09424055435007f80209475415232141046111007f80109535479819649479819617f81c17f81d07f80807f80417281201065112176253212107666316165113102133256307f80a,
0x180607f80704055448075024031015448075031048015011048029829619809679848401068018617f81917f81a24006373235216055035407f80e16006151035007f80205435132119848475415273232141046111007f8010b9,
0x180f07f8080ba3a65766a71762a67ba2a70986956857541981a54954857541a517281e17f82017f81f82405435233266313246277646304155475171016101055155425107f805032562072776672762732098396386376662172,
0x18120985a95a83a74730a73a919849548526555415319849548526536357607f81605233256307f80a01035109859558575132107f8050a777616152107f80423225213207f80b07f81317f8140957a929868519849568575408d,
0x18161530a73760a767305475273218d80907577618d81517f81707647307f81607f80a01035109859558575132107f80505373252175071052107f80423225213207f80b2a60b67ba6b67a67760657a67ba0547656a617281e172,
0x109859517f81c17f81d17281e07277667218d81517f81707647207f8162a60b67ba6b67a67760657627320a666217280617281203236237646207f81317f81407f8070957a929868519849568575408d80f0a737647307357607f,
0x171023252125213207f80b07f80407f81317f81405459565011029868525119849568575425008d80f07f8080766627322a71764724621527321520a73760726a70ba3a92984a53855981a90a93986950727a77ba1a879808d81b,
0x180417281201035109859558565104155475171008d80307f8050733767635323762b37635322b35635322b34ba4a51ba0a57ba2b70326b31b517f82317f82247305071056157607f81615305233256307f80a053732251521750,
0x107f80207337676547336353111007f80107281805466558517f81917f81a47307f81607f80a06575071052125213207f80b0ba6b618d8210546653b61b517f82317f8220a939869506579579808d81b09859517f81c17f81d07f,
0x10a55ba6b677606555465106575131008d8030657857ba3a97984ba3a94a51ba0653765630655760b77767657ba5a95b63b91980986850655543500655b63ba0507653635b666536373212006536353207f8074b66ba1a817f820,
0x112167347225213247357607f81617f8170a57ba2b618d8210b73760ba3a95986b36731325ba1a92b75764735ba2b75762b717f8171b517f82317f8220a939869509435479879579808d81b09859517f81c17f81d07f80407f813,
0x117f8171b517f82317f8220a939869509435479879579808d81b09859517f81c17f81d01035109859558565104155475171008d80307f8050b57857ba3a97984ba3a94a51ba0b73760a57ba6b707577618d815032521310673332,
0x159565011029868525119849568575425008d80f07f8070b57857ba3a97984ba3a94a51ba0a55ba3b60857985b63963760326b315305273247307f80a0b75764b37ba2b77b61764b33ba3b64b33ba3b64b323225213207f80b2b7,
0x181217f8140b57857ba3a97983a90943542a87987955a909859517f81c17f81d4ba4a51ba0b73760726b70a57ba2b618d82107277667218d81507657207f81617f8170b73760765722b717f8171b517f82317f82246207f813054,
0x13542a87987955a909859517f81c17f81d4ba4a51ba0a55ba3b60215727322511211104653542512501b54655b63760a65ba2b75b63765722b717f8171b517f82317f822063332776762776463065762732054765662172806172,
0x10325621521982764954857546721521766724627320986956857541521984954857541521728060b57857ba3a97983a9094] 956 ⟨e6x0,trivial⟩ (by decide +kernel)
private def b6x2 : Nat := 0xffc03ff00ffc6fff00ffe03c900ffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff007f803c9003f803ff807f86dfe00ffc01c8007f801fe00ffc6cfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x2 : NoFit 6 b6x2 :=
  closeBox [] [
0x132151077646346116064011024035407f80e17f80d0a93963944635ba6a92b74a52521321ba2b777646319639455406373232116051064011024035449417f80d05469415479849408d81b17f81c17f81d07f80407f81317f814,
0x12b737656307f80a06162111064075435223204071052107f80713207f80b07280c02173232151077646346116064011024035407f80e17f80d0945540547947540407105615766b75762b73ba1a909869408d81b07280c021732,
0x17540ba3a94942b34ba3a90a57ba2b96a91981a53a46847545a54ba17f8201ba0b77767ba2b70326b30b37ba2b618d82117f82317f82247304071056157607f81603276373218d8090a95ba1986b77764846544735631523321ba,
0x124113102133266156307f80a13106277656216177623216162113207f80b05464171008d80307677337646223236347353212101035155464171008d80307f8050a93987ba5a93986841984845540545847ba5a9298694198484,
0x13984843542403ba1a939848435448417f80d18617f81917f81a0985a92964ba2b75b63ba1a909859535469415479849408d81b05469479819649479819617f81c17f81d07f804172812010761131710776554663161241710554,
0x171016107337623246147336353212101035155464171008d80307f8050767b77b67ba5a97ba5a929829619808579848506475409679868407280c02151073232151046164011024035407f80e0728180845540986806401105a9,
0x133252147233267313247357607f81617f8170403104914901b97984943541b97984954943547984941b917f8231b917f82205469415479849408d81b17f81c17f81d07f80407f8130763a66631325ba6b6776463041554161241,
0x117f80d0547947540986941a94ba6b75762b73ba1a909869408d81b07280c02151073232151064011024035407f80e0ba3b97a93945540a95943547ba2b96a94955943546a959417f80d4ba6a91ba0b73760a95ba6b7197010721,
0x11984845540545847ba5a92986941984847540a93984847ba5a92980ba6b76766a96b71961ba6b759777639629817f81c19808479848501034068407281809858417f81917f81a07280c02151073232151064011024035407f80e,
0x137647353212104171008d80307280c17f80d05424107f80e0a87983a71973765632326915ba6a96b71ba2b737667337647353212101035155464171008d80305424149415459849408d81b17f81d07f8050a93987ba5a9398684,
0x181648455424104051035465133175445154133154133154133154133105175474162124213207f80b54135407f80e05464171008d8030a93987ba5a93986841984845540417546410ba6b73a73765632325ba6b71ba2b7376673,
0x181b17f81c17f81d0917945547a96845ba3a82a74845ba1a86b72a74a51ba2b73760737321210326731310b73765713416211ba2b737647333207f80b07f80717117f81702134172155467325333224162167325213247357607f,
0x135407f80e07f8040767b75762a64ba5b62b73ba1a909859535469415479849408d81b0a67763a61967761964ba6a91ba0a95ba3b60967764943541b97986b61964954943547984941b917f8231b917f82205469415479849408d,
0x13b60847983963760326b30b373218d80903077377647307f80a09829668465415254219868475435223204071052107f80713207f80b2b717f8170b67ba6b618d82117f82317f82207280c17f80d021510732321510640110240,
0x137667337647353212104171008d80307280c17f80d05424107f80e07f8050a97ba5a93982b62961866841984845540b67ba5a92986941984847540847983a90966a91981a53a46847545a54ba17f8201ba0843a85981a55ba1b9,
0x10b67ba5a93981866841984845542410ba3a95982b63a66732521323714ba1a94a54731ba2b677616154135407f80e0a97ba5a93982b6296186684198484554041754641084798396] 847 trivial (by decide +kernel)
private def b6x3 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff007f803c9003f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x3 : NoFit 6 b6x3 :=
  closeBox [b6x2] [
0x10627764621601ba2b75a72a67764621601a777616064052077616064052023264052024213207f80b0a737617f81724035407f80e17f80d07f8080957985952943544941545984941a917f81d2a617f81417281e17f82017f81f,
0x18070767a67a93985946846a91984845540767a61a46a91980a93986841a817f81a1a401074113101052107f8046401205a33324730a777618d8150ba2a65764a57a33635ba1a92a657607f8160a373218d80904233256307f80a,
0x16841a817f81a0847984941a917f81c1a40a237202174172133267347233257667313207f80835407f80e17f80d4735762a717f81707f8130957985952943544941545984941a917f81d0a27320326a217280603276237646207f,
0x124035407f80e17f80d07f8040767a67ba1a817f8191a817f81a0a86987a76a91980b75ba6a67764ba3a85a74a63a85a73a85a73a85a73a817f81a2b75a73760a93a75767a93982a75946846a91984845540a93a71a46a9398098,
0x180713207f80b07f80807f81317f8140ba3a65766a71762a67ba2a70767a66a91980845542410a154135407f80e0845540416841a417f80d05424107f80e07f8050845540a93986841a40216a2332431721510241640510640110,
0x180107f80504055416164071056107f80436357607f81603276373218d8090a747337656307f80a0613416211102416541525426407543522320a777616162102071008d80305171055424132107f8050a777616152107f80407f,
0x169479819649479819617f81c17f81d1728120727766727627320625762a747206257607f81617280603236237646207f8070985a95a83a747305464115436124113107377656273232126051007377656273266132131056007f,
0x18082a60b67ba6b67a67760a75767ba7a67ba2a70ba1a96a617281e0647540a75767ba7a67ba2a70947a96a617281e09869408d81b07280c0b93984956ba1b91a939849509859579808d81b0ba7b66a65ba17f82235407f80e054,
0x107f80713207f80b07280c17f80d1a80847544a85a75956a939817f81a0546941547984941a917f81c17f81d17281e0767a777618d81501062164032051002171052007f80172133267347233267313247357607f81617f81707f,
0x180417280617281e07277667218d81517f81707647207f81607f8070a73760ba6a70ba6a71a92983546843544845981a90945540547947540325730a767303276373218d80907f80a0984957946847543522320a87a7376473232,
0x13a67766a93a83a63ba0947a92a67764955721b92b717f82308439817f81a1b90b75ba17f82204169408d81b07280c02134107f80e17f80d0546941547984941a917f81c17f81d07f80502173212141055464055424031012107f,
0x181707647207f81646207f81307f80782407f8080766727320a73764720ba3a67ba0733324a217281e47337257607f8161728060a73760726a70727320546417101542411210416843544845981a90945540417546410a85985a7,
0x11a901074169415479849408d81b0a96914ba6a91ba0726b71b917f8220ba3b777273212071008d80305469415479849408d81b17f81c17f81d07f80502173212141055464055424031012107f80417280607277667218d81517f,
0x10546417101542411210b77ba5a93986841984845540417546410ba3a92b74944ba3a90a57ba2b96a91981a53a46847545a54ba17f8201ba0726b70b67ba2b618d8210ba3b717f82317f82207280c17f80d05424107f80e0b73ba,
0x10a65ba2b75b63765722b717f8170b27ba6b618d82117f82317f82206333277676277646307277667276273209839638637666217280617281217f8140a97983a80964985a839817f81a7a95ba6b72a75ba6b71ba2b7376072732,
0x10a879808d81b17f81c17f81d4ba0965946a91984946846541a53a47545a54ba17f8201ba0b73725763b60843547981966847983960a95986967ba5a95983860a93984867ba5a939817f81a05469479859617f81c17f81d5b6376,
0x109455424079849408d81b09239455405434049417f80d09455424079849408d81b17f81c17f81d07f80212007676262111007f80117f81407f81307f8041728060727767ba3a97981963a90953543a87984945a90727761966a9,
0x10b73760b737657209237257607f81617f8170327927981b917f82317f82205469415479849408d81b17f81c17f81d0767627321200a93987ba5a939868419848455409858455464014217f80d05424007f80e0625762b73ba1a9,
0x13a96b73765ba6b71ba2b737647207333257666223252077637226252037252037252037252007677266273233162111007f80147337257607f8160a97984957ba1a94ba4b23ba1a909859535469415479849408d81b0926a91ba,
0x10a939809239417f81d6841a85ba2b707667218d81517f8170326b218d82117f82317f82207f81648455409859458455464012002176214262111007f80114217f80d02176272151034162164011024035407f80e4620a97985ba,
0x10325621ba2766b26721766724627320517105543514415542413101542411210764720a67762a61867762a61867761867766843a81866843a86844ba3a84a41ba0a45ba3b60867845b6386376] 1083 ⟨e6x2,trivial⟩ (by decide +kernel)
private def b6x4 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff007f803c9007fa03ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x4 : NoFit 6 b6x4 :=
  closeBox [] [
0x107f80817f81417281e17f82017f81f0b93ba3a93984950ba3b93a939869508539879575408d80f0ba3a64ba4a74760953a95984a729647617f8141762a71762a73ba1a917f81f09435479879579808d81b17f81c17f81d07f813,
0x12516411310416615a737656307f80a1310a162124213207f80b07280c01074171008d80302134107f8050a07100a67a57540a575464007280c0728000a575424007f80206373232116041046111007f80107f80407f80e17f80d,
0x15957542981a56a91980a93986a55850a36731327ba1a82a75762a32a27ba1a82a72a65762a77ba1a817f8191a817f81a0a27320326a217280603236237646207f8070a55540a77763a66a53540546410547a55545a36637a1161,
0x158508279868508052006162111007f80107281817f81917f81a07f8042320a77761a116135162102071008d80304155424132107f8050a777616152107f80407f80713207f80b17f81407f8080ba3a65766a71767ba2a7095754,
0x13855981a917281e46207f8070ba3a65766a71767ba2a70547843544952983855981a917281e0736a71762b37ba2a70547843544952983855981a917281e03276353218d8090515546415217101542415210766a77ba3a9198052,
0x180a04071023252124213207f80b07f80e17f80d17f81407f80407f8080727766724627320ba3a65764626a71767ba2a70547843544724625324951822522983855981a917281e1728060207726a71767ba2a7054784354495298,
0x15766ba6b73b65761a56b73b57ba5a55540615106401102403540857982b34ba3a94a51ba0a57ba2b70326b30b37ba2b618d82117f82317f82247305474071056157607f81603276373218d8090325633423321ba2b737656307f,
0x124007f8020ba6b77764a51611ba6b777637156141007373232107f80511007f80148417f80d07281817f81917f81a0763b76721324ba6a74731ba2b777618d81517f81701072133252147233267313247357607f8160b72763b6,
0x16b71763b52b77ba5a555424107f80e07f8050ba3a95986b75ba1a96b74a51ba2b73760b77ba5a90a94a51ba6b777639629817f81c1980b77ba3a93984a55850857986850b77ba5a55540807100106800728000953985a5484754,
0x13a91b55ba6b71ba2b73760ba3b737667317117f81707647307f81646307f80a13105175462135162113207f80b01035155464171008d8030217324515413217ba1a91984845414a53540637321214632625762b72b66ba5761a5,
0x10817986850b77ba5a555402134148417f80d07281817f81917f81a07f8050b77ba5a555464055424031012107f80417280607277667218d81517f81707647207f81646207f807051710554241131710554251241131098485754,
0x139829648524019848575415237247646217607f81607f8041728060ba3a95986b72a75ba1a96b74a51ba2b73760727320b77ba5a55546417101542411210b77ba5a90a94a51ba2b777639629817f81c1980b77ba3a93984a5585,
0x14627320b27ba5a55542413101542411210327211104722521422403540984857543a91b55ba6b71ba2b737607676273212007676225255424007f80207676262111007f80117f81407f80e4720a93984857541526211107ba5a9,
0x128059858528018528041046111007f80148417f80d18617f81917f81a07f8040a75767ba7a67ba2a70ba1a96a617281e0ba3a617f82017f81f0b93ba3a939849509435479879579819617f81c17f81d17281217f814072776672,
0x13852655540ba2b61863765a538548455446134148417f80d18617f81917f81a07f8050545957547ba5a91a57ba5a92982961980963985850b67ba2a71865765a538526555401068016001074075424007f8020a97982964a5785,
0x11966951b917f82317f8220966951a97a63ba1a917f81f09435479879579808d81b17f81c17f81d0545a54ba6b61ba6b62a67760517105541612417101610417547ba5a91a57ba5a92982961980963985850b67ba2a71865765a5,
0x107f8082b717f8170b67ba6b618d82117f82317f8220ba1a92a60a75767ba7a67ba2a70767a66a91980a66a55850767a67ba1a817f8191a817f81a17281e17f82017f81f0b93ba3a93984950547956a94a51ba0a55ba3b60766b6,
0x137657207f8070326b30b373218d80903077377647307f80a0717737325217105210ba5a929829619805258508578052007162111007f8011b817f81917f81a07f8042320b75764b37ba7b64b33ba3b64b323207f80713207f80b,
0x10857981b54ba3a94a51ba0a55ba3b60847546981965864957856847981967985b63963760b27320b67760b273252131004075447377215273224012031007f8041211ba4735b23324621728121728060a65ba7982b75b6396] 997 trivial (by decide +kernel)
private def b6x5 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f803ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e6x5 : NoFit 6 b6x5 :=
  closeBox [b6x1,b6x3,b6x4] [
0x182682507f81182417f8101ba198176154132110] 11 ⟨e6x1,e6x3,e6x4,trivial⟩ (by decide +kernel)
theorem shape6 : NoFit 6 (roots[6]?.getD 0) := e6x5
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b7x0 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007fa02ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e7x0 : NoFit 7 b7x0 :=
  closeBox [] [
0x175132125213207f80b05075425008d80f0a949517f81c25002175122175415323207373232138757353122128728323207f80a48318747348353212111007f80207f8080947546a95a57957a95a555417f80d07f8054a517f81f,
0x105475162111007f80207f8071728060517100544a54943a94943540a53a959565101074161008d80307657373232156071038768347373232118768347373232151007f80407f80e07280005475223225353218d8090a53a9595,
0x16501103a949575425008d80f07f8020a949517f81c2510a93a728768223203257228768223207f8071874824725320a57541523a94957541520547947a91a77a91a702151032047273212047207f816472187482472732120250,
0x13a97a575408d80f4a417f8200942547a92a53955a90767757763964653960a96964a536569636517f8143963a94956a53a96a53a959517f81c4a555417f80d0503100546a53a949555425105474055425155071008d8030545a5,
0x13876837323215102500a97a575434031007f80205232113247313258747307577373232173232151025007575434031007f80207373232117051025007373232134031007f80207f81617281517f81707f80407f80807f805095,
0x104075425155034071008d8032510527a575415223203257228768223207f8071874824725320517a525273275112061013102151007f80473212025005162111007f8022521728060a56510a575171008d803073787683732321,
0x108d80f0728000a575132171012153218d80905475164171012113207f80b25005122149575415323207373232138757353122128728323207f80a48318747348353212111007f80207f8083a949517f81c07f8050517a5554251,
0x181a08747305467557305275475233248307568718d8182b807538717f81a07f80a3ba0546753b717f8230707875702b85872b808338717f81a4b31ba4b309637657307f80a07f81617281517f8170ba4b517f82117f822054250,
0x108578718d81808758307f81917f81a0876730753540a565112101074161008d80307577373232151007f80407f80e17281509637657307f81617f81707f80a5ba0b82872971870872b82975874830872855832a758718d81817f,
0x16b82b34835ba6b82872971870875830977876830877a778718d81807f81917f81a0546755730876730767735ba7a969657639609666017617f81417281507f81617f81709637606567609666007f81217f8142872971870b8683,
0x17324722a71874827321204722a71874827321204722a71874827321204722a74722a747218748247273212007f8071201728062500547512100217107325215506a525255021007f80411007f8020511542507100b3732483732,
0x122007f80712013207f80b07f80207f8083a949517f81c2510a96a55947543955945a907278759575428215223203257238728247223207f8072a748218748247253205075415208748368258701032047273212112047206d816,
0x105477555425109575425008d80f01057107f81617281517f8170517542511311b52b36ba17f82117f8220547406a555425155071008d80305223255061025313155071053213118d809095552232053732521750710232521550,
0x115223203257238728247223207f8072a74821874824725320325212525507101211728060503100b57542515ba3a94a549555425109575425008d80f5ba0b82872971870872b82975874830815832a758718d81817f81a087473,
0x10a96a55947543955945a9072787595754282] 744 trivial (by decide +kernel)
private def b7x1 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff807f86dfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e7x1 : NoFit 7 b7x1 :=
  closeBox [] [
0x173232151073232151007f80104031007f8020a07100407542410a57547a064007280c0106a008d81e07280007348768332171038778367373232151073232151007f80104031007f80217f82017f81f07f80824107f80507f80e,
0x11712412a86a75871712a86a75872a86a75872a86a75873a80834a84a738717f81a2a717281517f8170737a718748347353218d80904232113207f80b3a94950905a917f81c04035407f811072800073487683321710387783673,
0x131007f8023a90947a969509071001069007280002151073232129051007f80104031007f80207281b17f81d17f81c4a502151073232164051034124035407f8110505547407100837873a7087473040610154171241640610587,
0x161015424113173212002071073243162122033202171032053233107f80b62151062151007f80104031007f80204071015424112107f8071728060a949501075074071005474031049007280002151073232169051007f801040,
0x107337117f81733102124213207f80b07f80851024007f8020547403100546404a53542a15a94a52a10a17a94a408d81e51024007f80217f82017f81f07f80403257228768223203257228768223207f807187482472532054740,
0x10876826727323210a75973874817a93a728767118708338117f81a07337117f81733102124213207f80b07f80851024007f80217f81d17f81c4a504051024035407f8110547403100876826727323210a767118708338117f81a,
0x10a17a94a408d81e17f82017f81f07f80801074171008d8030a94950547403100876826727323210217326b35ba0837875713ba2b74b31ba4b317f82207337117f81733102124213207f80b07f80851024007f8023a9054740310,
0x13315943915a917f81c02132024213207f80b24007f80208757237154162124213247313258747301057107154131001077164113102133246138737657307f80a02132024213207f80b24007f80207f81617281517f8170106a1,
0x11105913a949407280c07f80207281b17f81d17f81c4a501064075445154144031002174132071034007f80235407f8110547415a17a95955a17a95a15413100831311a87873413a74a13a949502174132071034035407f811041,
0x14830815832a758718d81817f81a08747301057101077125164113109637657307f80a07f81617281517f8170b16ba17f82117f82213102132024213207f80b24007f8023a90106910915413100546410405107542514a5554240,
0x15542b34914612516411310a57541b55a57541b54a57541b57545ba6b81b55ba6b82872971870b868318108758307f81917f81a08767317109637657307f81617f81707d80a1541b52b35ba3a95ba0b82872971870872b8297187,
0x181107f80807280c0a949417f81c2400a95a46945416945413a94a46943a949454121005474021007f80411007f80207f8054a417f81f01064112103257228768223207f8071874824725321210a94950a57543513100541b54a5,
0x12512401103a94a44947542412404947542403a94943a94a44945542401201728060947413217103403a94953540515547413215321217100547407103a66947542412407a94a46947542403a94943a94a449455424007280007f,
0x180b04071008d80307f81107f80807280c07f8020a949417f81c2410547a44947540a93a72876822320325722401203a91a82874a449455468223224012007f8071874824725320407542405106947542512405103a94a4494754,
0x12a73875a44947546833523324716212a758748313218748308158358718d81817f81a0874730a73875730107407101a949424113107f80a27101057107f81617281517f81713105273243162151075435223262124012013207f,
0x180207f80549417f81c07f8110403100417542410a93a72876822320107407103a949424112107f8071874824725320407101211728060a76715103a94a44943416405102403a94953540106715104712401102874712a71870a9,
0x168223203257228768223207f8071874824725320547947542403a94a54943a94a45542401201728060515547413215321217100546943a94a455424007280007f80807280c2400a979475435154121005474021007f80411007f,
0x108158358718d81817f81a0874730a75a979738757301074071013107f80a27101057107f81617281517f8171310a979475435223262113207f80b04071008d80307f80807280c2410545946411103a94a4754241032572197287,
0x18201a904175424103257219728768223201074071028768223212107f8071874824725320407101211728060715104712412401104944712401101982874712971870a9297387594754683352332471621297587483132187483,
0x10943a94943416405103410546517417103400a969445154131007f80207f8052404a53540547944a90a97a46947545a53a44a917f] 1027 trivial (by decide +kernel)
private def b7x2 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e7x2 : NoFit 7 b7x2 :=
  closeBox [b7x1] [
0x177353218d80907f81617f81717882201035144132125213207f80b07f80507f8083963ba3a94a46943a95a46943a95a40943a90546a55947a95940947542a92a53a45a917f81c3a417f82017f81f49445407f81115482417f80d,
0x11874b31ba2b74b30733875b378373218d8091ba4b31ba4b309778748307f80a07f81917f81a0877b87b74833733ba2b85b73ba0765733b717f8230b85873ba2b80963765732b30b77ba2b718c82117f8230837b838717f81a032,
0x16b83876961762b82971870b87876831322b81874832b817f81a0737876730763b767639605435273212111046069617617f81417281509637657307f81617f81707f80a5ba0b47b82872971870837b83ba1b94b80837876832b7,
0x117f81707178738677648353212131018739637646139646139646107f8041310a95a469455435021024151008d8031788220a94a469455425323225213207f80b0835322b81872b34834735325ba2b30323b373218d809087576,
0x181739646139646139646107f8045ba0b17b82872971870b86831810835873ba2b70875832b30b16ba18c82117f82307f81917f81a0876731710715873ba2b80b83875732b30b17ba2b718c82117f8230837b838717f81a07f816,
0x15766b83876961762b82971870327835874832b81874832b817f81a0876731710875764835736711876961762b357307f81617f8172b313104171008d8030a77873760737876730763b739667617281503277339657607f81617f,
0x108278768277273207678739657656171039646124112107377265233207277639657639601076017666256029617617f81424012008777253233162111007f80207f80b07f80517280607238717647207f80707f81617f817087,
0x108238748277273212107f8040a76723320763967727324602401205100763b767639606037616017f8145ba0327725b73ba0327723b717f82317882224007280009455425064021025111007f80207f80b07f80507f807172815,
0x12b70b73763960617211106961867b22624605ba2b86961862620b262131025166011069646008781217f8140326b218c82117f82317280609738758207f80707f81917f81a07f80b17882207f8050ba6b7787032572041710171,
0x12b85874822b818709738758207a8192b817f81a07f8075ba0a95a46945546522320837874823ba2b83b74b33ba4b323207f8071320b47b82872971870827b83ba1b94b80327827320a45546527ba6b85873823ba6b82975873ba,
0x11106961862624602b86961864612512b86961864612511104612514601106961864602b86961862b81862b818617f81a26209455425064031025166011069646008781217f8141728060875766b83876961762b8297187087782,
0x15546522322212411211320b47b83874822a71874825321210a95a469455435021024151008d80307f80b1788220b27320a7787376396097676187086483382762332321310687796186176762461221460110796186461221460,
0x14956a76a53a96a53a95950546947a92a53955a917f81c17f81f4a54540b27320767873963765617103964612411211728060a94a469455435373212104171008d8030762a718739648273246112107f80407f8075ba0a95a4694,
0x10546946a95a57957a95a50a86876a71872a87a73a9] 700 ⟨e7x1,trivial⟩ (by decide +kernel)
private def b7x3 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e7x3 : NoFit 7 b7x3 :=
  closeBox [b7x0,b7x2] [
0x180a5320a071012117280617f82017f81f07f80825107f8050947542a92a53a45a90546a55947a47a959417f81c0a86876a71872a87a73a96a74a46943a95a46943a95a417f81f49455417f80d07f81117f8101a9187154132110,
0x118748347353218d80905232113207f80b3a94940905a917f81c05475064071035135407f80e0728000543513213a949475415273232151007f80105031007f8020107a07101211a323205435132151075415225075415223207f,
0x101069007280009475415232129051007f80105031007f80207281b17f81d17f81c4a404075435175071035135407f80e0107507100837873a70874730707717105875712a86a75873a808338717f81a2736a717281517f8170a7,
0x105031007f80205474055425155071012171012107f8071728060a94940107507100907103a94a45542514901502403103a94a455425149035031049007280002151073232169051007f80105031007f8023a90947a9495090710,
0x18080a95a53546a41547a94a408d81e17f82017f81f07f80403257228768223203257228768223207f80718748247253204061075455263225113155012061015425113115273212005175435162151075415262151007f801120,
0x18072a71874824725320507101211728060a05503100a94a53546a15107a94a54943542a12505a94a54941542a15a95a42a151025007f8020a33a94a51527323a94a53523a94a535407f80e0a11107a47542505a55a917f81c07f,
0x12525503100837873a73a949402151035265125035407f80e0874836325711215101872521712502a75955a917f81c07337117f81733105222013207f80b51025007f80207f8080727874a51a268223205071075415323212107f,
0x171065212117280608748357338757328768318768347363218747315268355373235207f80835407f80e07281b17f81d17f81c0a93a728768223205071075415323212107f807187482472532050710121172806021310732521,
0x107f80b07f80851025007f8020917a94950903100876826727323217323210547947a93a728767118701058167138768318117f81a07337117f81733105222013207f80b07f80851025007f8024a4087682672552232353532040,
0x11212504a43546526a54a43546a54a43544a94a417f8201a90547505907a95a45907a959055031008768267273232173232109767118709738768318117f81a3a94a402151035265125035407f80e07337117f817331052220132,
0x180207281b17f81d17f81c4a405135407f80e0547513104a13a949405135407f80e0513315953915a917f81c05475162125213207f80b0106a10a17a908d81e17f82017f81f07f80804155475171008d8030545944a9050710354,
0x12b829718748308158358718d81817f81a0107b16ba17f82117f82208747301057107165113109637657307f80a07f81617281517f81713105475162125213207f80b3a901069105475131009475479165105075425008d80f07f,
0x101065112103257228768223207f8071874824725321210a94940963760516610a96965765ba3a969607f81217f8143a96b85ba6b82872971870876831322b829718748308158358718d81817f81a1ba0b8287297187087683132,
0x1825824] 682 ⟨e7x0,e7x2,trivial⟩ (by decide +kernel)
theorem shape7 : NoFit 7 (roots[7]?.getD 0) := e7x3
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b8x0 : Nat := 0xffc03ff00ffc6fff00ffe03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe003f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x0 : NoFit 8 b8x0 :=
  closeBox [] [
0x181c4ba0215107326516401102a52a45543522512402a52a44ba17f8201ba0876832b718707137317f8172b84837321214b363225113112104071008d80324104071012125107f80505333207f80b17f82225255417f80d07f808,
0x15715872b80326b30ba2b718d82117f8230ba7b838757307f80a25107f8050837b838717f81a17281503277353218d80907f81602071065132125011075415325125075415323225213207f80b17f81717f8220945a90a959417f,
0x155071008d80325107f80507f80a2b80736835b738717f81a0875733b717f82307353218d8091728150876730716511310b17b838757307f80a04155475171008d80305071017107f804040754171251370750440710171710373,
0x17835b778718d8180733875b378353218d80907f81917f81a02071065132125011075415325125075415323225213207f80b0737876730b738757304155475171017105071013107f804072787583632121052732121673252170,
0x10523547324a43526a53546a54a43544ba4a417f8201ba0a77ba5b74a73872b34830325834b215273218d8092b35b72870ba7b828707f8161870b86830b878353218d8090ba3b817f8230a85ba7b878718d8180b77874b36830b3,
0x109475408d80f07f81b17f81d17f81c17281504155475171008d80302151025107f8050875723326731327874730507101710732b353203272147225255071012117280607f80517281507f8040b838717f81a07f81617f8174ba,
0x112117280607f8050837323215106716501107542505756a738717f81a07f8041728150547516213326731327874730513544945a90107716515761541964947a929617629605475177178717629617617f8143a9010691071651,
0x15503104610107713b75967ba7a929607f8122960717a767156129617617f8143a909031009455435007f80207151007f80119717f81d17f81c05071008d8030736a73734722506a77543731522322b3532032521170252550710,
0x101052125213207f80b05465008d80f07280008373252151025235007f80208373232141048111007f8010a778718d81807f80407f81917f81a0b778747304155475171017102151025107f8050a97943544945a9050310461490,
0x12a82872a71870b87874831322b85874832b80873b878718d8180a738768313105475162125213207f80b0a778718d81804155475171008d80302151025107f8050835321217100876833325ba2a73872b368313003158307f80a,
0x17b26827725320b27b87870ba3b838767217281508757207f80717280607f81617f81717f8220943545a92964945a92963760ba6b82a83876760545945a92965a929607f8120ba6b82a838757607f81317f8145a95ba2a85ba6b8,
0x12b858707f81608272151035165011075425008d80f25107f8054324831323b25ba2b80326b218d82117f82308768218d8180a75ba2b85b738758207f80717280607f81917f81a0727b77870b77725320b76721728061728150ba,
0x12b25b72870ba7b828707f8161870826b80b77ba2b718d8210ba3b817f82308278768218d8180327825320107517541526216501107545522512507541523825872b70b27825321212b21210b76870527324721728150527825ba,
0x15102526516401102a52a45542512402a52a455417f80d4ba17f8201ba08273204155475121025051012107253212005474061055425112155071012106580737606236067605066007f81217f81412071012125107f805172806,
0x17320a767217280607f8071728150b273205277278747303215267217281517280603237238747207f80707f81617f8170945a90a959417f81c55417f80d4ba0407101212526512501104a43542512506a54a43546a53545a4021,
0x13b26212205ba2b22a238262151007f80107f80508768218d81807f81917f81a07f80417280603257238768273204155475171012102151025107f80505474055425141055031012107f80417280607f8070b77870325720a7772,
0x10b27320415547513101210943545a92964945a92963760545945a92965a92961620ba6b82a838757607f81317f8145a95ba2a85ba6b82a82872a71870b83875820507101210727a73873b278273212005031007f802020710] 877 trivial (by decide +kernel)
private def b8x1 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe007fa02ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x1 : NoFit 8 b8x1 :=
  closeBox [] [
0x17106b23217b273212107f8051102517541b57541b57542501101b57542511b57542501b52b34ba4a51ba17f8220106516507545522320537325217507105212510ba5b55a575132107f80523207f80713207f80b07f80817f81f,
0x125005167111007f8022511533735872a808338717f81a0a37ba1a517f82002171025165075408d80f0a84a57544835735523321a838757307f80a07f80517281503277353218d80907f81617f8170543511315102b3251131021,
0x125175425008d80f0876832731532320ba7a728727323207f80a47318748353218d8090737876730a77ba2a80736a717281e0757a738717f81a0ba3a717f820172815087673073771750710787171550710171251010770787570,
0x12b225152125012051025112117280607f8051102517542501b57541b57541101b57542511b57542501b52b24ba4a51ba17f8220a83870a868308578718d81808358707f81917f81a2a70a31a57ba1a517f820054351510650110,
0x105435151065011025175425008d80f0b75ba7a77870a77725320a76721728060ba3a717f8201728150827875a268277253205273238775467215275415208757207f80717280607f81617f8170b37322511210b37320545a5754,
0x10217321217102511210a83870826a80a84837827321207a848368247273212025005162111007f80217281e08768218d81808758207f81917f81a07f80517280607f80707f80b2a70a25327ba1a56a37ba1a52a27ba1a517f820,
0x123207f80a47318748347353218d8090106516507545522320537325217507105212510ba5b55a575132107f80523207f80713207f80b17f82207f8080211102512507541532322521320876821527321874821520a8387682732,
0x12510ba5a52755544b31ba2b81b52755542755542755541532753735872b808338717f81a0326b31b517f82302171025165075408d80f0ba3b838757307f80a07f80517281507f81617f8170876832731532320325835b7287273,
0x15b778718d81807f81917f81a08767307538757305275475233248307568718d8180736b718d8212b807538717f81a07f80a0546753b71b517f8230757737b778717575408d80f172815087673073771750710787171550710171,
0x13955a90957543b52ba3a959517f81c5ba1a92b52a55ba2b52a555417f80d4ba0516107546501103a57542512503a54ba17f8201ba0a75ba2b35b72870b57b828707f8161870b86830a85ba7b878718d8180b77874b36830b3783,
0x13542504953547a92964957a92964957a92964957a929617649529617629605071012113247378717629617617f8143a949517f81c07f80517281507f8040b838717f81a0a96951a949575408d80f07f81617f8170947545a96a5,
0x11728150103510a56510a575171008d80307f8050875723326731327874730405541712517507101717101710b535007373232134031007f80215007373232117051007f8013954945a90327734321211102b3173532121250110,
0x173218d80907f80a05232113207f80b18607f8190757875957753547a92965957a92964957a929607f81229601056025007555031007f80229617617f81407f8053a949517f81c07538717f81a07f8040a96951a949575408d80f,
0x16b323252125213207f80b0a778718d81807f80407f81917f81a0a96951a949575408d80f0b77874730a565107575131008d8030757873957753955a905477555425105077555071008d803075587076573052754752332483073,
0x17545a93955945a90ba6b82a83875762961762963a949517f81c5a95ba2a85ba6b82a82872a71870b87874831322b85874832b808578718d8180103510a56510a575171008d80307f8050a738768315303158307f80a032521710,
0x12b817f81a1728061b517f82307f80705435151065011025175425008d80f07f80b0727b77870b77725320b76721728061728150ba7b268277253205273238775467215275415208757207f80717280607f81617f81717f822094,
0x10b73875b26821527322b81874b24821520b83876827320b83870826b80a57ba2b718d82108768218d81808758207f81917f81a1728062b70b83876827320107211104753542512501b54755b72872b81870a75ba2b85b7387582,
0x15822b808768218d81808758207f81917f81a07f8160b77870a767217281508757207f81617f81717280607f8074ba0516107546501103a57542512503a54ba17f8201ba020710651321250110754153251250754153232252132,
0x10b27320a96957541521a94957541521728060325722876821876824727320a73870822b82a75870a738758207f81917f81a0ba6b83a83874726b83870877822b8787] 975 trivial (by decide +kernel)
private def b8x2 : Nat := 0xffc03ff00ffc6fff00bfc03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff807f86dfe00ffc01c8007f801fe00ffc6cfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x2 : NoFit 8 b8x2 :=
  closeBox [] [
0x11320b838757307880a2a35ba2a717281503277353218d8090a162102071008d80304071052107f80404132107f80523224213207f80b0872b82a75872b85ba17f8220a838717f81a07f80e17281e17f82017f80d07f81617f817,
0x11a42a35ba2a71a45ba2a717281503277353218d8090427a47ba2a82a71874a23ba2a84a254223204071052124104132107f80507f80713207f80b1a40876730a555464113104071017107f8040546407104a515424112107f805,
0x104071032107f8055422320a87871a117154162102071008d8030a878717152107f80401074132107f80507f80713207f80b0ba3a75876a81877ba2a80876730875732b87a83875a42a34835737ba2b82a73871a42a35735ba2a7,
0x18023735872a808338717f81a07f8050a848338757307f80a07280c01074171037105474061015417124117051017124107f8053735872a80a868338717f81a07f80e17281503277353218d80908747317162102071008d803241,
0x171008d80307277373217152171078717152107f80405171064132107f80517281e17f82023225213207f80b45407f81115408767305434051064111027424075424104071017124101077078757024008378777373212111007f,
0x10876730a37ba2a74a51a45ba2a717281517281e17f8200a43a34ba4b31ba17f82203277373218d80905233257307f80a0a87871a137134162102071008d8030a878717152107f80405171064132107f8050a37ba4a30a1621020,
0x16a71872a83ba4b56a53ba0877a73a57ba2a83a517f8205b50ba2b82a82876723325874736b83a83b76a75872b52a52b35ba2b82b54ba6a51ba17f82245405227253208378757263257207f8073735872a808338717f81a0326a3,
0x180507f80713207f80b07280c0a77ba2a80736a717281e0ba7a738717f81a0736a75ba17f82202071017104071052107f80404132107f80523224213207f80b07f80e17f80d1728150875a75ba2a717f8200a82876a75873a8487,
0x157373252171052107f80405171064132107f80523225213207f80b0ba7b76a75ba17f82245407f8111540747540a73875730737a74837ba2a80736a717281e07f80a0736a75ba17f8220727a738747204071052124104132107f,
0x10103a17213326834823325876831322a75874832a82a75872a817f81a2b75ba17f82207f80e17f80d17f8200b77ba6b77a77870a73ba5b50a56a75ba17f8224540a77ba2a80736a717281e0ba7a738717f81a0207101710a7387,
0x14b87a838757607c81317f81424107f8051a45a828707f8161870a87ba2a80a77877a36830a378353218d8090a162102071008d80304071052107f80404132107f80523224213207f80b0a778718d81817281e2a817f81a0b8387,
0x124104132107f80507f80713207f80b0a45ba17f82217281e07280c0ba7a72870417103a104031007151024007f80207f8040107606401a002151073232166051007f80104031007f8023760b87ba7a83a63ba4b81ba3a60b87ba,
0x10106401a46417ba1a47540a87876a82a77ba0a47a85a45a82872a71870a77877a36830a778718d8182a817f81a0877732322a71872a348353218d8090a47ba2a75874834a23ba2a82a71874a23ba2a82a74a2542232040710521,
0x181c17281e07f80a0217a134162102071008d80305435064071052107f80405171064132107f80523225213207f80b0a95947ba2b96a95940ba1a92b73a76a52546945a917f81c5542a52a45542a52a45ba17f82245407f811154,
0x18182a817f81a17281e0a373218d8090a73876a81874837ba2a80546a53a47ba6a96b85a82872971870977874832a817f81a2a71b96a95940546a55a82a46945545a95a82a52a45a82872971870977874832a817f81a6941a917f,
0x181905175473245174143162154162102071008d80304071052107f80404132107f80514323224213207f80b17f81a07f80e17f80d2a70a85877ba2a82a73a54540326a30a86a53a43a35a82872a71870a77877a36830a778718d,
0x181a0837a838748353218d80904031002071073243162151032007f80224104071032107f80554223204071052124104132107f80507f80713207f80b07280c0a83870a86830a878353218d8090877836a818d81803278358707f,
0x117f81a07f80a05465134162155434162102071008d80305435064071052107f80405171064132107f80525323225213207f80b45407f8111540543405106411102407542410a83870a86830877836a818d81808358707f81917f,
0x10a77873ba3a74b56a53ba5b50b87873a72b52a55ba17f8224540a838708758308358707f81917f81a0837a838748373218d8090a83870a868305273218d8090877836a818d81808748307f819] 967 trivial (by decide +kernel)
private def b8x3 : Nat := 0xffc03ff00ffc6fff00ffe03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff807f86cfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x3 : NoFit 8 b8x3 :=
  closeBox [] [
0x12b718d82117f8230ba7b838757307f80a24107f8050837b838717f81a17281503277353218d80907f8160b17b87871b137154162102071008d80304071052107f80404132107f80514323224213207f80b17f81717f82207f808,
0x171008d80324107f80507f80a2b80736835b738717f81a0875733b717f82307353218d8091728150876730107716411310b17b838757307f80a01074171008d80304071017107f8040401541712417103735715872b80326b30ba,
0x15b378353218d80907f81917f81a05175473245174143162154162102071008d80304071052107f80404132107f80514323224213207f80b0737876730b738757301074171017104071013107f804072787583632121040154241,
0x117f8174ba0a53544ba4a517f8201ba0a77ba5b74a73872b348303258373218d8092b35b72870ba7b828707f8161870b86830b878353218d8090ba3b817f8230a85ba7b878718d8180b77874b36830b37835b778718d818073387,
0x112017280607f80207280c17281501074171008d80302134107f8050875723326731327874730407101710707407100407542410a575464007280c07280007373232117051007f80107f80517281507f8040b838717f81a07f816,
0x180c1700a575424007f80208738377373232173232141047111007f80104057008373232167111007f8011746a738717f81a07f8041728150875721715416213326731327874730546410715413100732b35320b57544a5554240,
0x171008d80302134107f8050835321217100a57540a575464007280c0728000a575424007f80208373232141048111007f8010a778718d81807f80407f81917f81a0b778747301074171017102134107f8050a57540a5554640072,
0x15a929607f8120ba6b82a838757607f81317f8145a95ba2a85ba6b82a82872a71870b87874831322b85874832b80873b878718d8180a73876831310ba6b37322a16215ba6b32322a154162124213207f80b0a778718d818010741,
0x18061728150ba7b26827725320b27b87870ba3b838767217281508757207f80717280607f81617f81717f8220957546943545a92965956941545a92964955a92963760ba6b82a83876760107406943544614605a92965955a9296,
0x17825321212b21210417542410b272151024012004031007f80207280c24107f8054324831323b25ba2b80326b218d82117f82308768218d81801032174032058207f80717280607f81917f81a0727b77870b77725320b7672172,
0x112124107f8051728062b25b72870ba7b828707f8161870826b80b77ba2b718d8210ba3b817f82308278768218d81803278253204071032107262151078738227262122051024012004031007f80224107f8051423825872b70b2,
0x167217280607f8071728150b273207333278777278747305255474233267217281517280603237238747207f80707f81617f8174ba0a53544ba4a517f8201ba082732021710240510241121054740710376554460640710154241,
0x107f8021200207103b26212204105ba2b22a238262111007f80108768218d81807f81917f81a07f80417280603257238768273202171064112102134107f80505474031012107f80417280607f8070b77870325720a77727320a7,
0x17546943545a92965956941545a92964955a92963760107406943544614602405a92965954605a92965a92961620ba6b82a838757607f81317f8145a95ba2a85ba6b82a82872a71870b83875820727a73873b2782732120054340,
0x10b2732021710641121095] 720 trivial (by decide +kernel)
private def b8x4 : Nat := 0xffc03ff00ffc6fff00ffe03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe0010003ff807fb7dfedfffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x4 : NoFit 8 b8x4 :=
  closeBox [] [
0x11728150326b30b37ba2b718d82117f82303277373218d8090ba3b838757307f80a07f81617f81705465134162155434162102071008d80305435064071052107f80405171064132107f80525323225213207f80b07f80817f822,
0x173232125064031007f80229607f81269407f81b17f81c07f80407f8050736b718d8212b808338717f81a05273218d8090875733b717f82307f80a17281508767305227253208378757273257207f8073735872b808338717f81a,
0x169455458337335273212124051024017008778373232146051007f80105255473232125064031007f8022961b909739417f81d0ba4a51a44835ba2b82961860b737617f8140707100837323215102b8186460240072800052554,
0x11864a56945544834611312502407101ba1b92b82961864944612964944611b929609739417f81d09679455446129669407f81b17f81c46107f81225071013107f80402151063225112101035171008d8030877b87ba5a9594097,
0x17b828707f8161870b868305273218d8090b43b817f8230a85ba7b878718d81805273248307f81917f81a07f80a0737876730b73875730417101710735760ba4a51a44835ba2b818646107f8130877b87ba5a95940ba5a92b8396,
0x10327723b717f8231728150ba3b838747207f81617f81707f80707f80b0b838708758308358707f81917f81a2b70326b30b37ba18d82117f8230b82872b71875b348373218d8090a47ba4a73872b348305273218d8095b72870b4,
0x151025101035171008d80304071012107f80407f8051728065b72870b47b828707f8161870826b80a47ba2b718d8210b43b817f82308278768218d8180a75ba2b85b738758207f81917f81a0727b77870b77727320b7672172806,
0x14725b73870b27825320727321207102a738748313107f80a1323b25ba2b808768218d81817f81a07f81907f80407f8050b87870526721728152722b717f8170326b218d82117f823172806082732021732121710241121051721,
0x12b70875720b878705267217281507f81617f8170617762a77875ba2b82b75871760ba5a95940ba7a939609239418b81d17f81c09669407f81b66107f8124945542404613502102415101210103517101210b83874820a75ba3b2,
0x14722b86b26827320b83874820b82873b75876ba3b71a57ba5a95940524927826521325874923822975874941b929749208265278755478265239758769438239758769455425229769455469407f81b17f81c25238258707f819,
0x180807f81617f8173a96943a96943a90a97947ba2b96a939417f81d17f81c4ba4a41ba0b858207278748307f8192b75b247265255424265223204132104051032005131007f80204071052107f80407f80507f8071320727b7387,
0x17727874730526721728150b838717f81a17280603237238747207f8070837735323872b37735325ba2b303277373218d80909637657307f80a0327b37ba3a96945546b32535ba5546b325323225213207f80b0b838717f81a07f,
0x13875730ba2b72a77872866765ba2b75873963866763966763960b737617f81405255473232125064031025146011046069607f8120307836a738717f81a07f80a01035144132125213207f80b07f80507f8081728150b2732052,
0x107f8050327726a738717f81a07f80704171049117107177669455437343267112125044031039646139646106169607f8121312b31312b31312b31312b313105262113207f80b01056139669455446135071008d80307f804097,
0x13a96945546b32535ba5546b325323225213207f80b07f80807f81917f81a0b778703257204171049117108238777273212107f8040727325873867723966763960b737617f81409777252125064031025146011046069607f812,
0x103256201076024018656007f81317f81406079646007f81224012007278769455478227225253233162111007f80207f80b07f80517280609738758207f8070877835322b307338778373218d80909778748307f80a0327b37ba,
0x10a95940767873967a96b87ba3a95ba6b82872971870b87874831327ba3a92b85874834825ba2b80873b878718d8180b27320877763966945545613502103964612415101210827836523320873a7787176] 873 trivial (by decide +kernel)
private def b8x5 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x5 : NoFit 8 b8x5 :=
  closeBox [b8x2,b8x3,b8x4] [
0x11ba17f8220b77ba6b77a77870a77725320a76721728060ba3a717f8201728150827875a26827727320a87870a84823876721728150a27ba0326a217281e17f82017280603237238747207f80707f81617f81782407f80817f81f,
0x10326a217281e17f8200ba7a738758207f80717280607f81917f81a07f80e17f80d0a83870874822b817f81a2b24ba2a70b83872a45546827322a44543a26a51540b83874825320a57545a52a21728065a417f80d2b74ba17f820,
0x107f8071728060875823a817f82008278768218d81803278253204071032108333258737678258737607666206051032004031007f80256201046024011046057607f81307f81217f81424107f8051424833825872a70a27ba2a8,
0x165174172153254133162111007f80207f80507f80717280607f80b07280c0ba7a72870325727320b87ba4b85a83872a24721728062a25a828707f8161870825320a838758202171024051024112104071015424112124107f805,
0x103214233162151007f8044945542404942404941a94941a94941a917281e49455424012003214233162111007f80207f8052a70a27ba0326a217281e17f8200407102411210ba7a7387482672732120187482732120240120054,
0x180b45407f81115405434051064111024075424104132104032007377243162111007f80207f8052a74a32322421320ba7a73870a47a85a42a25a838707f8164821874825320407102411210ba3a75876a81877ba2a8041710121,
0x10977875822a817f81a2a71b96a95940822a85871760875766821627322a71874821622a617f8140875767a83872965762a46941a95a82875762a71870a73874822a817f81a29607f8126941a917f81c17281e17f82007f80707f,
0x180617f8200a83870827320217321217102411210517215102510a878273212071008d80304071012107f80407f80517280608278768218d81808758207f81917f81a2a70827873a26a82a77ba0327a27ba6a96b85a8287297187,
0x18205b54540a83874837ba2a82a75a265223204132104051032005131007f80204071052107f80407f80507f8071320a83870a83875820ba2a72875a238265238265238258707f81917f81a2a70a27320a27ba0326a217281e172,
0x180c04031002071073243162151032007f80224104071032107f80554223204071015424152124101074132107f80507f80713207f80b17f82207f80882507f80e17f80d0a77873ba3a74b56a53ba0876a83a57ba2a82a73a517f,
0x10736b718d82107f80a0875733b717f82307353218d8091728150876730723324b30ba3b87ba18d8213735872b808338717f81a0326b30ba2b718d82117f8230ba3b838757307f80a17281503277353218d80907f81617f817072,
0x15b778718d8180733875b378353218d80907f81917f81a0737876730b738757304071013164071024113124107178758363212104171008d80308778373232151007f80424008778373212111007f8022b808338717f81a07f805,
0x16546401a53a47545a53a44ba4a517f8201ba0543405106411102407542410a77ba5b74a73872b348303258373218d8092b35b72870ba7b828707f8161870b86830b878353218d8090a85ba7b878718d8180b77874b36830b3783,
0x17b87870ba3b838767217281508757207f80717280607f81617f81717f8220543405106411102407542410945a90107404947542412401104a54943542412403a94943a949417f81c07280c4ba041210240510341410640110241,
0x12411210ba7a77874b34827321205b738748267273212018748273212024012005465174172153254133162111007f80207f80507f80717280607f80b07280c0727b77870b77725320b76721728061728150ba7b26827725320b2,
0x124104132104032007377243162111007f80207f8052b74b32322421320b22825b73870ba7b838707f81648218748253204071024112104171012103214233162151007f80455424012003214233162111007f80207f805040710,
0x14941542411210545947540546405104a549435424124049407280c07f8053a94943a949417f81c17280607f8074ba0327215105323411214106401102416546401a53a47545a53a44ba4a517f8201ba054340510641110240754,
0x10b82873b75873b74876b81872b76ba1a56b83b57ba5a545482645407f8111540b27320106411210a95945546401200213b214262111007f80107f8041421728060325722876821876824727320547945a9040710] 927 ⟨e8x2,e8x3,e8x4,trivial⟩ (by decide +kernel)
private def b8x6 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e8x6 : NoFit 8 b8x6 :=
  closeBox [b8x0,b8x1,b8x5] [
0x12a35ba2a717281503277353218d80902071065132125011075415325125075415323225213207f80b0a75873a47542b85a55ba17f8220a838717f81a17281e2a717f82017f81707f80817f81f07f81117f8101ba187154132110,
0x125125075415323225213207f80b07f8160ba3a75876a81877ba2a80876730417101a45541a165171013105071017107f8040a06107ba2a75a53a31736322511217ba2a74a52525501a071025112107f8051320b838757307880a,
0x15ba17f82201057165132111075415325125075415323225213207f80b17281504155475171037105474055425155061017117071017125107f8053735872a80a868338717f81a03277353218d809020710651321250110754153,
0x11870a87ba2a80a77877a36830a778718d8180a378353218d80902071065132125011075415325125075415323225213207f80b17281e2a817f81a17f8200b77ba6b77a77870a77ba2a80736a717281e0ba7a738717f81a0736a7,
0x17836a818d81803278358707f81902071065132125011075415325125075415323225213207f80b17f81a2a70ba7a72870543515101a53a46542a14712516501105a81a53a46542501105a81a53a42517542501a55a828707f816,
0x17ba6b77a77870a77725320a76721728060ba3a717f8201728150827875a26827727320a87870321526721728150a27ba0326a217281e17f82017280603237238747207f80707f81617f8170a83870a86830a878353218d809087,
0x17825320527825527541523825872a70a27ba2a80326a217281e17f8200ba7a738758207f80717280607f81917f81a0a83870874822b817f81a2b24ba2a70106516501103a46546511a53a47542505a54ba17f8201ba17f8220b7,
0x12516501105a81a53a46542501105a81a53a42517542501a55a828707f8161870825320a838758204155475121025051012105474055425155071012171012125107f80507f8071728060875823a817f82008278768218d818032,
0x18268258240ba7a72870543515101a53a46542a1471] 432 ⟨e8x0,e8x1,e8x5,trivial⟩ (by decide +kernel)
theorem shape8 : NoFit 8 (roots[8]?.getD 0) := e8x6
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b9x0 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc02ff007f801fe1bffc01fe0072001fe00ffc03ff007f803ff807fb7dfe00ffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x0 : NoFit 9 b9x0 :=
  closeBox [] [
0x10a43a85a77873a83a417f82017f81f07f80407f80507438717f81704171016101058107f80416108678071016106436273266536206273216071066536353212107f80807f80407f80526266517f81217f81307f81945407f811,
0x138178748107f80401078024051025108071008d80302158236208256262131078736518256248078736518256236556236507f81406273204071025212117280607f80806333204071012117280607f8075a40407105815872a7,
0x180307f80501034071001077024071038758024007280003173206272131056536262117280605273232112007f80802131073252107f80756555425064031007f80248107f80456505168105178178708d81804171008d803010,
0x107051025107071008d80307071012148216248206333212104071008d80307f80707f80407f80548638717f81708666517f81217f81308178728408d81805168105178178708d81804171008d80301078024051025108071008d,
0x180708256208273226328253207f8070213103874810a878152107f80452153226353236207f80826336507f8145a40105815806a80542856a45a83a76876a45a83a76a45a86a407f81e0a43a817f82017f81f087771681571281,
0x156506218206273202071025253224152125253225253226325253225217280607f8080105810633321210a878171008d80307f8040106702405102a838748125101035171008d80306333204071012117280607f80407f80507f,
0x107f8081ba4b61ba4b61ba0b83b617f82317f82207f80707f80507f8045a40105815806a80546856a43845a83a76873a70a45546a77872852845a84a738717f8176a45a86a45a86a45a86a45a86a407f81e0a43a817f82017f81f,
0x108d8034810a86810a878171008d80306273218208438335273258738475435273275435273235273204071012117280607f8080655b65a41ba4b60325923b96b64921ba2b96b6565663353492732040710121172806063732121,
0x138748107f80404171016105071006373218253218206276536253212107f80804068008d81806580004031007f80207f80416107f80526266517f81217f81307f8194540517107874812514702405102a8387481251010351710,
0x181f07f80407f80505168157128106233212106373212148207f80704171008d80306273205268217280606273207071012117280607f80807071012148207f80707f80407f80538717f817081710387681161251710161021310,
0x107f80803212166353266313006566308273218d80907f80b08252113207f80a07f80704068008d81807280008051007f80104031007f8025a50707875813807105815872a70107816a75873a52a86a75873a82a73a517f82017f,
0x181756508778125101035171008d80308131078748107f80406233212106373201068078718248078718217280606373212107f80807f80704171008d8030507100327827627321200627320877702a7387481380610121172806,
0x148107f8040a77a54747543527322a74a547475435273235243248333212107051002134153132131073265112147031048007f80173212173212148207f80748104171008d80347104031047007051007f80148107f80438717f,
0x138061073212107f80808253226308273218d80907f80b08252113207f80a07f80704068008d81807280004031007f80208051007f8015a50707875813807105815872a70107816a75873a52a86a75873a82a73a517f82017f81f,
0x180704171008d80307f8050507100525547322406105543527321312406105543526321312401206101317321200627320877706102a738748112138061012117280607f8080321820707874811213806706102a7187732481121,
0x13a73876a57543527325802405106a57546b23527322415b57546b235273235243266233212102151073232148238051003173208078718262117280601074132125435373265132173232107f80855424165131048007f80107f,
0x108131048024011058728548148011058728548148058728508738578708d81808778125101035171008d8030a5] 851 trivial (by decide +kernel)
private def b9x1 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff807f801fedfffe01fe0010001fe00ffc03ff007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x1 : NoFit 9 b9x1 :=
  closeBox [] [
0x15a55a717f81f17f82007f80507f80407455417f80d07171019101035107f80519105475071019102169213247049349219005031007f80202151073232167051007f80107f80507f80449269817f81b17f81d07f81128707f819,
0x131048105071008d80305233259209215262151059838747475439215225059875439215259839259839259807f81c09273207071048212117280607f80709353207071012117280607f8083a70707103513544a40a75a53a4754,
0x147007280003173209272151039859262117280608273252112007f80702151073232107f80839838748067051007f80125107f80539808165108175175408d80f07171008d80301055175425107f805040710554481251470550,
0x104071008d80307f80807f80507f80429547555417f80d09569817f81b17f81d07575408d80f08165108175175408d80f07171008d80304071055448125147055031048105071008d80307f804010750710040710554470750310,
0x180532133249333259207f80749359807f81c3a70103513506a50a73874855755a46546a73a55a46a73a56a707f81e0a75a517f81f17f8200a75a54756513414510a75a548125104071008d803010740710121192252093532121,
0x148217280607f8070103510a56511210a575171008d80307f8050506403104a555448125101058171008d80309353205071012117280607f80507f80407f80809215205273249345233207f8080215105541912510a575132107f,
0x107f80407f8053a70103513506a50a77874855755a46545a40876855757543a52a455417f80d6a73a56a73a56a73a56a73a56a707f81e0a75a517f81f17f820398092152092732020710482332471321482332482332493482332,
0x178757558273278758273278758273258273205071012117280607f8070983b93a71ba2b90627326653624b62626b93984b669358326273205071012117280605071012107f8071ba2b91ba2b91ba0b91b517f82217f82307f808,
0x159233212107f80705465008d80f06580019005031007f80207051007f80107f80519107f80449269817f81b17f81d07f8112870506403104a555448125101058171008d8032510a56510a575171008d803092732152054775153,
0x112117280607f80704071012125207f80803272159226206373212125207f80829656517f81307f80507f80455417f80d05174171055419148165171019102151055419125107f805050710191050710093732152332152092798,
0x107051007f8013a80407543515507103513544a40107515a86a43545a84a56a43545a54a45a817f81f17f82007f80507f80408165134145109253212109373212125207f80804071008d803092732082652172806053732040710,
0x180707f80805071008d8030807100527321207927321200927320547404a455425155061012117280607f80703212169333269313009869305273218d80907f80a05232113207f80b07f80805465008d80f07280005031007f802,
0x173212125207f80825107124151008d80307051024004031007f80225107f80548455417f80d39802175131048101058175171008d80305151075425107f80509253212109373201065075415225075415217280609373212107f,
0x15507103513544a40107515a86a43545a84a56a43545a54a45a817f81f17f82025107f80507165178736558266273247178736558266273258226223225353212104031002157133152151073268112124051025007f802732121,
0x161012117280607f8070321520407542511215506406104a415473225112155061073212107f80705233249305273218d80907f80a05232113207f80b07f80805465008d80f07280007051007f80105031007f8023a8040754351,
0x162117280601077152148758373268152173252107f80738747168151025007f80207f80805071008d80307f8040807100827323875827324705506103875826321314701206101317321200927320547406104a4554251121550,
0x175425147025011048535425125011048535425125048505458575408d80f02175131048101058175171008d803031710571131470310787582732471787582732582232692532121021310732521252550310031732050754152,
0x1051510485] 880 trivial (by decide +kernel)
private def b9x2 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff807f801fe1bbfc01fe0072001fe00ffc03ff007f803ff807fb7dfe00ffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x2 : NoFit 9 b9x2 :=
  closeBox [] [
0x11106a82a75873a44706a85872a83a73a417f82017f81f07f80407f80504171016102157107f80416101077024016001037078747007f80102131073252164021025111007f80207f80526266517f81217f81307f81645407f811,
0x156236556236556236507f81406273204071018747112117280607f80807178747106333212171004067007280006373252131007f80207281507f8075a40543506403104716703104705872a80a27215a03106a85873a4571670,
0x107f81e5542512413715872a80a13a417f82017f81f07281504171008d80306232157107f80404077051025107071008d80307236253272146557236204067012006555466376273253162164031007f802263562365562365172,
0x182007f80407f80517f81f5650516710623321210ba5b616566313104177116162147213207f80a04172155453234162126347213226313226336507f81407f8075a40107703102a84a10707105877716703a85876a45543a86a4,
0x117f82004171008d80303233132157107f8040703104705872a80a11106a85873a44706a85872a83a417f8200543506403104716703104705872a80a27215a03106a85873a45716701106a82a75873a44706a85872a83a73a417f,
0x107280003173205425064031062117280603235273232112007f80802131073252107f80755425064031007f80247107f8045a40107703102a84a10707105877716703a85876a45543a86a407f81e5542512413715872a80a13a4,
0x13985922b96b64921ba2b96b60b67b16ba17f82117f82256566335349273212103212007f80807f80b02152047213207f80a47007f80107281507f80704171008d80304077051025107071008d80307f805010340710087570240,
0x12316215323310515813713b93985976913b90637326216935923323916b949239117f81d07f80b4b63ba2b96b65655a43ba6b65a43ba4b61ba4b65655a42a12615655a45542612512412a13715100717102411310ba5b6092732,
0x107f80207f80416107f80566517f81217f81307f8164540873747870217102516701105872744714701105872744714705872740728150107713411315102a81877543527325712417543527323524326623321210516710b3732,
0x180217217280606373212107f80807f80704171008d80305071007078747104067007281507280004031007f80207f80407f80505171067116107064031057107f804041710161050710070787471040670072815065800040310,
0x107f80505071007078747104067007281507280004031007f80247107f80456503173272171057125101035171008d80307064031057107f80406233212106373201067012006256162131036555417256165124162147031007f,
0x173272171057125101035171008d8030107702405102a86a575435273224175435273235243266233212108777051003173203173217262117280604132173232107f80855424155465124131047007f80107f80704171008d803,
0x17100877817715102a73874702400728004700702106a75a53753716a75a52753716a737141047011007f8015a50a55542743a85a76876a53a85a76a55a76a50407105706a707f81e2a80a53a717f82017f81f07f804072815031,
0x180107f80756506233212104172155453234162126313226313226336507051006333276134112061001076165112031067007280007f80101036165131007f80207f81407f80706166517f81217f81304171008d803471010340,
0x11107543527322417543527323524326623321210705100807872807706100a53a767007280006373262166333205465134162153233107f80b05465134132173212007f80856555426165124131056555465124131007f80207f,
0x1070787275010721310341470] 796 trivial (by decide +kernel)
private def b9x3 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff8010001fedfffe01fedf10001fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x3 : NoFit 9 b9x3 :=
  closeBox [] [
0x173269859207064071012107f80707280c07f80507f8043a704171019102134107f8051910403104701900957a575424007f80202151073232167041048111007f80107f8042a71a917f82049269817f81b17f81d07f80e17f80d,
0x180009373232151007f80107280c07f8083a70875806705102416405102403544a50a77876a53544a85a76a54a43545a76a53544a55a717f81f17f82007f80507f80404171019102134107f805191040710191041754241097592,
0x131048104071008d80305255474233259207064012009838769379273233162167051007f80114249339259839259839259839259839259807f81c09273204071015424112117280607f807041754241093532121710070640072,
0x172138733248157162149324213249313249359807f81c07f8083a70107405104a52a10416817416a75a53546a73875a56a707f81e3874814715413544a50a15a717f81f17f82007280c07171008d80309252134107f805054740,
0x12405a76a53544a55a717f81f0875806705102416405102403544a50a77876a53544a85a76a54a43545a76a53544a55a717f81f07f80507f80417f8203980546410925321210ba3b919869313102071019162124213207f80b071,
0x132107f80838748067051007f80124107f8053a70107405104a52a10416817416a75a53546a73875a56a707f81e3874814715413544a50a15a717f81f07171008d8030a73a555434107f8050405102403544a50a11105a76a5354,
0x107f80707f80a02132024213207f80b24007f80207280c07f80807171008d80305474031048104071008d80307f80401057074071005474031047007280003173208748067051062117280603258273252112007f807021510732,
0x180a4b65ba6b93983a75ba6b93a75ba2b91ba2b93983a74a14913983a73874a14914814715413100417104711310ba3b90627325653624b62626b94b62621ba6b94b62b30b97b16ba17f82117f823398693583262732121032120,
0x124011047435424124011047435424124047407280c0317105717411313107875827324717875827325822326925321210546410b37324316213325310516815414a52755653645b60637326216b63625326b626256117f81307f,
0x106333207f80b09353207f80a07f80807f80706369313259838739676555449349226259829666517f81206555466313259636549379838749649269817f81b17f81d17f81367445407f811154054574754040510474754481241,
0x159236208276238736555439268256236567455456236507f81405233255449326325213259838729649359829606536207f81407f80806353238749326348213236555426349636549609859207f81c06566306576373218d809,
0x148326353226313207f80707f80826349609639848676555459676567455466517f8120837631327873656742546632626b63655ba6b65ba2b95ba2b95a41ba2a75a45543a73655a46745542a73654a467455436507f814398021,
0x181f5650327822625323872634821322620627320a77a46745542525321ba2b93a74b65655a46745542632525322a74a46745542521728060a77a46741ba3b93983a73874b64a46746934832635322b93982a73874b6496165493,
0x17983872ba5b96985b90987876747546b97876743ba6b93a77876743ba5983a73872b959807f81c17f81d3ba4b63ba4b63ba0ba3a73877b64655546ba4b84b73b62b56ba3b617f82317f8224a43a75a40a47547a72a53a45a717f,
0x10a75a50a55a717f81f4540ba4b60b9398096] 762 trivial (by decide +kernel)
private def b9x4 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff807fb7dfedfffe00400010001fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x4 : NoFit 9 b9x4 :=
  closeBox [] [
0x107280c07280007051007f80107f80507f80401058164171019104067051034107f80504071019108071004075424107064007280c06580019004031007f80207051007f80107f80519107f80469817f81b17f81d07f80e17f80d,
0x171049248174112131048101074171008d80304067051034107f80509253212109373201064012009179838749214239168147162124051007f80114217280609373212107f80707f80804071008d803080710040754241070640,
0x158273258223269253212105474031003173203173214262117280607152173252112007f80738747168151024007f80207f80804071008d80307f80408071004075424107064007280c07280007051007f80124107f805398021,
0x13a86a448454121024011007f8023a80a83875a53a44746546a85a53a46a83a46a80407104703406a407f81e4a50a85a417f81f17f82007f80507280c02171048174131048101074171008d803040670440310787582732471787,
0x14935980403100935327915711206100a85a458464007280007f80201059168151007f80107f81c07f80809169817f81b17f81d04071024108d8032410105707100513104a45544702400728002400404106a45413a86a4484541,
0x14507406100a85a458464007280009373262169353233108768157162133207f80b08768157152173212007f80739849168151039838768147151007f80107f80207f808398092532121071721387332481571621493132493132,
0x173266559226217f81226249226249226249269829517f81b17f81d07f81417f8136854540a43a80a83a417f82045407f811154084754010721510571240110787582732471787582732582232692532121040310050754481571,
0x153269339253259869326339253259849326339259849339259809356333259207f81c09366305373218d80906333207f80b09353207f80a09373266536266517f81207f80807f80706339306333207f80b09353207f80a065362,
0x125101035171008d80306373212104071008d80307f80406373212104171008d80303276373212107f80407f80506436273266536266517f81226207f80839809273203248225273248225217280609353226207f808087682572,
0x125217280606373205171025124051012106333208768257253238726368247253226313107f80b04171008d80304171066516117f81204025467048768555424038748047035071012107f80407f80517280607f807051710481,
0x15323872636824725322635323620657a57546935633a86a576526301073172138769647336356239826549356273218d80926306575466356224273226555446356224233207f80b07f808263365064762732021732252732482,
0x180609759273269859207f80749219169817f81b01034071007171059124071019124051024007280007f80209141047011007f80107f80407f81c17f81d4a53a85a50546a47a83a55a817f81f565032572232798787492682472,
0x107f80505279273212009353205465234233255449365224233249307f80a07f80806369326333269313006333207f80b09353207f80a49207f80706273209131003279353212179838769212148047035071012107f805692172,
0x12423324933325920b969339247273249838729339247253207f80707f80a3b85b53b85b53b80b93b517f82349359805171048125101035171008d80309779243249333212109269839373212173212149207f80704171008d803,
0x108273232109373262169353207162148768555424233253107f80a07f80807152173252107f80738747139849168141047011007f80107f8043980327937925322b9493263532263493065754262652242332565554493362652,
0x167015061048768555473212124061038768555473212147035024061073212107f80807f80707f8050728000103407100a52542a87876855544715103876855544712405103876855544712405105a568555424007280007f802,
0x17322406105543527321312406105541526321312401206101317321200627320407546704875a56855542403a838748047035061012117280607f8080637320407546704875a56855542403a8387480470350610121172806040,
0x10105706100a87875a568555424143147031038728555458373224112147031038747007280004132173265132131007f80273212107f80807f80707f80104171008d80307f8050507100a56853a8387554480470250640310052,
0x15a56855542502403874806705100a57543527323a87875a57545823527323a8482352432493332121063732054651341721310592621420398592621310398592621470310398685554492241621470310470310470120172806,
0x105171048125101035171008d8030a8] 1012 trivial (by decide +kernel)
private def b9x5 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe1bffc01fe0072001fe00ffc03ff007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x5 : NoFit 9 b9x5 :=
  closeBox [b9x0,b9x1,b9x2,b9x3,b9x4] [
0x181807280005031007f80208051007f80148107f80407f81907f81105151055425148105031048007051007f80147107f80448528707455425147105031047007051007f80148107f80447528707f81918717f81717f81017f81a,
0x180507f80408165135051005168108078748008d81807f80104155475171008d80305151055425107f80501075071004071055425118047024038755448125105474038755448125138055061008d80305465008d80f05068008d,
0x111075425008d80f48107f80407f81901055155425148108055031068105071008d80308031078778178708d81805031048003258202151033173252107f80702151073232107f80838051007f80101068011078748008d81807f,
0x180507f81917f80d05468508578708d81808575408d80f01068125105038051065108071008d80305071075475165075408d80f07f80508051025003235202131053173232107f80802131073252107f80755031007f802010650,
0x132107f80808748008d81854131048007f80107280c04038051034107f80e05468448024038768475401034004031007f80208051007f80107280c01078071004075424108064007280c07280008051007f80107f80e07f80407f,
0x178748008d81824107f80507f80e01078134104174051004168108078748008d81807f80107f80e04171064108d80301038138748107f80404175464104051005155466273274152173252103173218207f807051554741321732,
0x107f80107f80407f80505468408d81807280c04131048105474031068104071008d80308478778124078748008d81807f80404031048003173258202151033173252107f80702151073232107f80838051007f801080510240110,
0x180005031007f80207f81607f80507f80407f81117f81717f81082415408475404031078468104071008d80324108474135405171055447024051025107f81115458438748104171008d803040310480070387784554380240510,
0x177132173232103173215207f80808138777152173252107f80705425008d80f37151025007f80207055031057107f81607075031047078701057007051007f80105031007f802072815050710250070787471050670072815072,
0x107f80802131073252107f80755031007f80205031075447025008d80f47107f80407f81605131057107177031007165105075425008d80f07f80207f81601077175171008d80301055155425107f805070550310081387692732,
0x107171008d80307051027025008767078737547055031007f80207f80507f80407575408d80f07281507151025105077051065107071008d80305175475131075447025008d80f07f805070510250031732352021310531732321,
0x105055477074071007078747104067007281507280004031007f80207f80e07f81607f80507f80417f80d17f81782518708767507051058777565107071008d80347107577158708171024038747031048107f819187375554251,
0x152173252107f80737151007f80107f80e07281503233132157107f81607475407478705467407281507280c04031047078704031047007051007f80107281507f80e01047024075401034004031007f80207051007f80107280c,
0x173232107f80807f80754131047007f80107f81607280c03253152134107f80e07f80507178767104175424105467407280c01054075424047008138769273277132173232103173208138747414262117280607f808087681771,
0x117280604132104133143207f80813218d80907280c07281547007f80107f81607f80e01074171008d803041754641071787471054674072815040510051554662732741521732521031732031732172621172806054651741321,
0x116517f81243207f80826223207171064113105175466373245174112161006566325116555424007280066302171025154134065416506156317f81317f81243207f80b23207f80707152102157125138755447024012007f807,
0x10417405100416710546410106411210517546627324517411216100815983874a516555447024007280069302171048137157068719809139317f81d17f81b6620217712617416a516575466216526106273256536207f814654,
0x182828782728707f819187826154071510341041310571] 861 ⟨e9x0,e9x1,e9x2,e9x3,e9x4,trivial⟩ (by decide +kernel)
private def b9x6 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f801fe00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e9x6 : NoFit 9 b9x6 :=
  closeBox [b9x5] [
0x1824187154132110] 5 ⟨e9x5,trivial⟩ (by decide +kernel)
theorem shape9 : NoFit 9 (roots[9]?.getD 0) := e9x6
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b10x0 : Nat := 0xffc03ff007f86fff00ffc01c800ffc01fe00ffc6eff007f803c900ffc01fe007f801fe00ffc03ff003f802ff007f86dfe00ffe01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x0 : NoFit 10 b10x0 :=
  closeBox [] [
0x117f82217f8230873985b76a72874714704ba5b94b85b73ba0b57545b45ba2a76b53545ba2a74b45ba3b717f8230547511107a71874a44812514703ba2a74a43541ba4a43542a74a417f8202a738717f81729807f81919817f81d,
0x14a40807100106a01505101ba4a46a007280005031007f80208051007f8011a917f81f17f82048107f8040407543515507103514812514812514812513544b40ba2b85b53547ba1b94b54b43547ba1b94b41547ba1b94b47ba1b9,
0x14a43544a43a817f8200547b47ba3b817f82329805168104155475171008d80306579656575425107f8050873a72ba0526821325507105874934825814b94b83983b75872ba4b92b717f8221ba0407543513a0550710481351354,
0x12b74b57b475415225147025075415205172111033247147038748348279818748207f8074821324834827981872b718717f81707f81917281817f82217f8230ba4a46541855b47544a81857543ba4a85852ba6b81ba0b83ba485,
0x14b57542407ba2b84b54a45542511107ba2b85b03ba4b505465008d80f0106b008d82107280005031007f80208373232118079848218051007f8010a47545ba2b82a71875b55ba2a717f81f0b83ba17f82007f80507f804050510,
0x180304075435155071035107f8052513544b405435223228309858223229828307f8191324831324825984830b53547ba1b84b47ba1b80106b10b17ba08d8210b171008d80301055175425107f8050507101810b07100b87ba3b8,
0x179848218051007f80107f80507f8040813a16515986a43542b95985a56a43542b94a45ba17f82207f81917281817f81f17f82001072148325213248259848305373278253212108373235207f80848568117281865104071008d,
0x107f80107f8040323525a56a43545834826b85a54a45ba17f8221a80106a10816510a475408d80f07281e0a171008d8030a87a475425107f8050507101810a07100a07ba4a50106a007281e07280005031007f802083732321180,
0x117280607f80709339848215238355373235207f8083544a405435223228309858223229828307f8191324831324825984830106a11810a475425107f8050106a01800a455435007f8020542514a43542a01ba4a42a0410481110,
0x171008d80307f8040326832825b86980107815985812b96b85986b817281825107f80507f8083b70326836825b86980a73874ba5985b73872b96b85986b817281817f8173b92ba17f8221ba092398782552053732082798782652,
0x107f81517f8172ba0b85825320527547524a43544a41544a41541524b20833325b87984837825b809858207f81907f8071728060547513104b104155475171008d8030107715217987b72821327ba5b86984830816b8172818050,
0x107f81903258353218d80905232113207f80b25107f80507f8083a705275448358215223268329808279858223268329807f8191324824835981870511542507100517104712707a74700728002504702504702504702504706a7,
0x128279858707f8190a171008d8030407105544712514a055031047105071008d80307f8040986830983977875983a72976873ba4b84a8598297687383598397687383687383687383687383687383687383687172818087783587,
0x108778273209858205278279858707f8191728060a779779803278268717281808748207f81907f807071797798181032121683] 717 trivial (by decide +kernel)
private def b10x1 : Nat := 0xffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff003f802ff007f86dfe00ffe01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x1 : NoFit 10 b10x1 :=
  closeBox [] [
0x125213207f8081728064930327b279255273205175415323252107d8072b21925320322b359325253259353207f80818d80907f8040932321b929829205273269207f81c25213249213249359849218d81b17f82217f82317f81d,
0x13544b40106b10b17ba08d8210b171008d80301055175425107f8050924320216b25920b279263212009265235007f8020b262111007f80107f81c0523541b26b41547ba4b408d8210107b055031012107f807050710153232521,
0x104075435155071035147125147107f8160705500323527215105ba3b72a737125051037165111007f80107f81517f81709253212109373235207f80819165104071008d8030a071035107f8054a43544a43544a43ba17f820251,
0x117f81f17f8200507103546511212501104b43546526512506b54b43546b54b45ba09253212109373212135207f80805479579829118d81b65104071008d80304075435155071035107f8052a717f81f07055007165111007f801,
0x180705071015323252125213207f8081728064930a47541a255223205175415323252107f8071925320322a359325253259353207f80818d80907f8040985932321a929829205273269207f81c25213249213249359849218d81b,
0x112117280607f80709879373235207f8082513544a40106a10ba7a11916510a475408d80f07281e0a171008d8030ba7a475425107f8050924320a27ba4a50a45543504a01200a253233162111007f80107281e0a055031012107f,
0x180507f8161970511542507100517104712707a74700728002504702504702504702504706a707f81517f8172ba0523325922326931324926981b86935b97983b82ba17f8221ba032792552053732093553332121550310392652,
0x10987876b75a73977ba4b75a73975a73975a73975a73975a70516710a171008d80301057107f8040925320523325920727526213503104a035031047019707f81c03257207f8071728060935321210a071008d80307f80825107f,
0x12513544b40ba2b77b137158737158737105435111007f80507075031047011047107f8044705872b717f82217f82317f81729807f8191980934325923326935923327986934921321b87984921b87981b87981b86937983873a7,
0x15871a137105131007f80507151007f8042504702504702504702504702504705872a75872a717f81f17f82007178747507055031048165104071008d8030ba2a717f82007f81507165111078747107f81608737071035107f805,
0x17407105542514a07503104a00728000ba6b77a768737051007f80105031007f80225107f8052ba2b81ba07178747508137165104071008d80307f81505111047107f81608777071035107f8052513544a40517a13716515ba2a7,
0x107f80507f8044b55b717f82217f8232a70a45ba2a74a45ba3b70b74b53ba17f8233544a417f8202a73870516710517543717516a75873716a707f8150a171008d8030107717ba4b75a76870716a707f81507f804010750710010,
0x15b86b47ba5b817f82217f8232980ba3b70877a76b53545ba4b40106b11106b14510705503100b74b53b455435007f80208151007f8010b74b57b45542513b07503104701b005031007f8020ba7b73a74b515425167051007f801,
0x10545a56a43546ba1b85a84a47ba3b80b57544b43545ba6b54b45ba3a80a74a47547716511103a74a43542513503ba4b84a84a54a43544a03ba4b84a84a43ba17f8203544b40547b57ba] 723 trivial (by decide +kernel)
private def b10x2 : Nat := 0xffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff007f803c900ffc01fe007f801fe00ffc03ff007fa02ff007f86dfe00ffe01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x2 : NoFit 10 b10x2 :=
  closeBox [] [
0x117f81f0ba7a56b55a53ba17f82007f8040b56510b575131008d8030b55543500507b559568565455034031007f80208051007f80148107f80429828519817f81d17f81a0a53ba7b575408d80f4b40543b53ba4b517f82217f823,
0x107f80147107f81618717f8170547407101817101810b555435008565455034031007f80207051007f8012a71872a707575434031047007051007f80103232148225213248348279818707f81618717f81707f80507f819172818,
0x18030b55ba0ba7b555031012125213248348259805478555425104075425155034071008d80308555435008575434031007f80205478568757068757051007f80107f8052a705478579818707035008565434031007f802070510,
0x177555437125141047011007f8010703500ba7b565434031007f80207051007f80147107f81607f81517f81717f81f05273269225213229829549349259818d81b0ba7a56b55a53ba17f82007f80417f81d0b56510b575131008d,
0x18120626320ba7b525253225205233207f80817280649326306323249639225243205273279325343207f80813218d80916517f8132a70b555435005077565434031007f80207051007f8014712750503100ba7a74700728000a7,
0x10537b555323207f80713218d8090653500507100b576555425105474031007f80511024007280007f8020b57655542510217321217983874923315707983874931315705982a718749359818757041007f80511007f80116417f,
0x18050517b555425104075425155034071008d8030b55543500ba7b575434031007f8020217321217983874925707983873315702a738769319179818733157051007f8010b575435071013107f80a07f80507f81c493054752232,
0x131057107f80447058707f81617f81707f8191980b56510b575131008d8030b55ba0517b555425104075425155034071008d8030827321212632924822525324962637981874967982a71873984930b575435071013107f80a07f,
0x18203544853544853544853544852980ba2a76b55ba2a73870546750b565107071008d8034710503100b55ba2a747007280008141047011007f80107f8040ba2a717f82007f8150513710b565131007f805040754750340310470,
0x107f8050a555435008575434031007f80207051007f80148107f8044a40ba5a517f81f17f8205872b70757547b73874b57755b738717f81729828519817f81d0545b53ba6a575408d80f17f82217f81a0b55ba3a80a85a53ba17f,
0x180507f80405273268279818748225213248379818748225213248348279818707f81618717f81707f8191728184a40ba5a517f81f17f8200506705104b51953545812514802504b94b83b74b53ba0103510a565107071008d803,
0x118717f8170103510a56510b777071008d80307f8050817106717101810a555435008575455034031007f8020b777051007f80107f80507f8041872b70a565107071008d80347107171018107575434031047007051007f80107f,
0x108d80308555435008575434031007f8020547851ba1b868757068757051007f80107f80507f8042b70547851ba1b87981870103510a565107071008d80307f80507035008575434031007f80207051007f80147107f80407f816,
0x15ba0511105a53542512503ba5a517f81f17f8200511104b57542512501104b53542512504b53ba05273228309858233229828348207f8192521324831324825984830a565108575131008d803054785554251054251550340710,
0x133229828348207f81925213248313248259848305137108555031025147011007f80505273268225213279818748348279818707f81917281808538719817f81d07575408d80f4706a707f81517f8173ba0ba6b55a47543a55a4,
0x18190a779779805478568717281802173279858768328279858707f8190a575408d80f07f80808568719817f81d3a70523324a518575448358215223268329808279858223268329807f819132482483598187052732283098582,
0x180147107f81607f81517f81707f8044a40ba5a517f81f17f8200545b53ba6a575408d80f0985932322981956920b87ba1b829869207f81c13249349259818d81b17f81d17f8220a779779803278268717281805278279858707f,
0x113218d8092b70a555435007575434031007f80207051007f8014712750503100517104b57544713503b72a74b54705ba3b74700728000b777555437125141047011007f8010703500a47ba5b565455034031007f80207051007f,
0x17ba5b57a555425105425155034071008d8030a55543500ba7b575434031007f8020877b73875707ba1b87982b73876935705982b718733157051007f8010a575435071013107f80a07f8054930547522320537a555323207f807,
0x131007f80207051007f80147107f8040a575408d80f17f8172b72a57ba1b97ba1b91877ba1b92b71874a47ba1b92b77ba1b92982b81980957542511107984b53542512503b84b53ba0103510a56510a575171008d80307f8050b7,
0x147011007f80507575408d80f4706a707f81517f8173ba0ba6b55a47543a55a45ba0511105a53542512503ba5a517f81f17f8200b73870107511104b53a56514b53a54510703500505b52757543403107ba4b53a54a4481550240,
0x17755a70a868719803269215209273217207f8070105712510987874931322b819849307325353218d8090b575132125213207f80b07f80507f8080a575408d80f19717f81d07f8160513710506b55a57503106b5471550310251,
0x10934325923326935923327986934921321b87984921b87981b87981b86937983873a7054] 1161 trivial (by decide +kernel)
private def b10x3 : Nat := 0xffc03ff007f86fff00ffc01c800ffe01fe00ffc6eff007f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86cfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x3 : NoFit 10 b10x3 :=
  closeBox [] [
0x17ba4b408d8210b171008d8030ba7b555434107f8050407101810b07100407542410b57547b064007280c0106b008d82107280004031007f80208373232118079848218051007f80107f80507f80407f81917281817f82217f823,
0x148359818704178154179838137154107064011007f80407f81517f8170ba5b57ba1b64b56653547ba1b666517f81217f8132403544b509858233229828309858233229828307f8194831324825984830ba5b47ba1b80106b10b1,
0x104171006254233248326313248259848308131003258272157051034107f8050702a75875706402a718718007f81917281864007280008174179838171034007f8022a717f81f0544b54a43ba17f820082542332263252132482,
0x148348214223208279818748223207f8074821324834827981872a718717f81707f81917281817f81f17f82004171005464051056535434164051056535424164056535464007280005474171034007f8022405653545650b55ba,
0x10a171008d8030a46ba5b53a555434107f8050407101810a07100a07ba0106a007281e07280004031007f80203272113218079848348218051007f80107f80507f8040b76b55a45987a77a57542b91875a45ba2b717f822042732,
0x107f8040b57542b96b85a45ba17f8221a80106a10546410515547812513413104b55545a16812403105a16814702403107ba4a45a14703107ba2a74a45a17ba2a71874a47ba2a71872401102a71875a13ba2a74a407280c07281e,
0x18132403544a509858233229828309858233229828307f8194831324825984830106a11810b53ba4a455434107f8050106a01800b53ba4a475424007f8020ba4a43542a07ba4a54a41542a05ba4a52a01ba2a041048111007f801,
0x12b717f82208273225214233226325248313248348259818706368313256154179848348238137154159818137154107064011007f80407f81517f81709858266213279848308676568617281866535448226228666517f81217f,
0x114233228648326313248259848304171008131008233253172151068726313224152157064051034107f80564007280008171034007f80208154131054131064018047024018024018008154171034007f80218707f819172818,
0x11b718747408171034047024047007f8160b767018027007171034007f80202013248034048348247024079818747007f81607f81917281807f81517f81717f8220417102417401103542416404a56a43545a56a45ba032762252,
0x175434054171034007f8022b703258214233228329809858233228348225213229848207f8192524831324834825981870707401204701204701202521324834825980706401202a76822521324707ba6b87b74744834825b8798,
0x11103542416405656a43545a56a45ba04171008273228309858233229828348207f81925213248313248259848308131002178272151068724152157064051034107f80508174131054131047018707f819172818640072800051,
0x14830816b817281804071008d80307f8040326832825b86980107815985812b96b85986b817281824107f80507f8083b70326836825b86980a73874ba5985b73872b96b85986b817281817f8173b92ba17f8221ba041710241740,
0x12404702404702404706a707f81517f8172ba0b858253209858208259807f8190833325b87984837825b809858207f81907f8071728060817984835321817411213104b101074171008d8030107715217987b72821327ba5b8698,
0x138368717281808778358707f81903258353218d80904232113207f80b24107f80507f8083a704233248358223268329808279858223268329807f8191324824835981870813717984a73813717100106713704107a7470072800,
0x178279858707f81907179779818103212168328279858707f8190a171008d80305474031047104071008d80307f8040986830983977875983a72976873ba4b84a8598297687383598397687383687383687383687383687383687,
0x10a7797798032782687172818042] 859 trivial (by decide +kernel)
private def b10x4 : Nat := 0xffc03ff007f86fff00ffc01c800ffc01fe00ffc6eff007f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x4 : NoFit 10 b10x4 :=
  closeBox [b10x3] [
0x15b43547ba1b92b82b74b54b47ba1b94b47ba1b917f82217f8230873985b76a72874714704ba5b94b85b73ba0b53545ba2a74b55ba3b717f8230877a75ba2b74743544a52a717f8202a738717f81729807f81919817f81d07f80e,
0x107f8042403544a50416810a171008d8030a73873a54a455448134107f8050807100106a05101ba6a007280004031007f80208051007f80148107f8041a917f81f17f8200815413103404802404802404802404802403544b50b8,
0x15ba6b85a56a45ba0a54546a47ba5b817f8223544a53544a53a817f8200847547ba5a87b57ba3b817f8232980873a72ba0423326931926821324b93985874934824b94b83983b75872ba4b92b717f8221ba081541010580640110,
0x107f80148107f81919817f81d07f8040a43ba17f82007280c4b50ba7b81985b43543ba2b92b85b417f82217f8238240986b85a83984973a70107406a71871806706a738717f8171843ba4b84a83ba4a82ba6b81ba0ba6b86a4354,
0x151007f80107f80504071018101034004031007f80207051007f80107f8052a71872a704071012113248348213247179818727448348279818727418717f81707f81917281817f81f0ba6b43b829801034004031007f802080510,
0x180129807f81919817f81d04171008d80307f8050ba7b46a47545b55ba09858233229828309858233229828307f8194831324825984830107507100b464007280008151007f80101034004031007f8020a47542403ba7b4554240,
0x12a74b57b44a45544702401800ba7a475435131007f8021872a71872a707475435131047018727418717f81707f81917281817f81f07f8010b85ba3a829848104051004071065435154131065435148031048031048031048007f,
0x180c4a50543a47ba4a417f81f17f8200547b47540b45543410405100ba7b46a47545b55ba0825321214834825980406544813515413806100a47542403ba7b45542400728000ba7a418475448135131007f8020a47542403103ba,
0x104071018101034004031007f80208748157051007f80107f80507f8042b70427746543525423324832320743876a46827ba1b979818748223207f80748213248379818727448279818727418717f81707f81917281817f822072,
0x15100ba7a467465448135131047007f8010a47ba5b839817f81d07f80501034004031007f80207051007f80147107f80427418717f8170813410405100ba7a45542401800ba7a475435131007f80207f80104171008d80307f805,
0x13515413807100407a45542400728000ba7a418475448135131007f80207f8050a47407100a464007280008151007f80101034004031007f8020407a455457024051007f80107f80507f8040a47ba5b839817f81d2b7081341040,
0x107280c07f81517f8173b90213325813213986935926821324814b94b83984934b92984826b819817f81d2ba17f8221ba0b43ba7a47540a45ba09858233229828309858233229828307f819483132482598483081341040654481,
0x17825b809858207f81907f8071728060326832825b86980402705105812411216821326815982b75874832b96b85986b817281807f80807280c3b70823327986834825b86981870b47540326836825b86980981876b8172818274,
0x180c3a708279858223268329808279858223268329807f8191324834825981870545a47540717702405104a43544712414702404a427407280c6a707f81517f8172ba0b47540b858253209858208259807f8190833325b8798483,
0x10545a47540405104a47544712412401104b54a43542412404a4072] 749 ⟨e10x3,trivial⟩ (by decide +kernel)
private def b10x5 : Nat := 0xffc03ff007f86fff00ffc01c800bfc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86cfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x5 : NoFit 10 b10x5 :=
  closeBox [] [
0x164031012124213207f8081728064930327b279273204071014323252107d8072b21925320322b359324253259353207f80818d80907f8040933321b929829209859333229829207f81c49213249359849218d81b17f82217f823,
0x16653547ba1b666517f81217f8132403544b50106b10b17ba4b408d8210b171008d8030ba7b555434107f8050924320b07ba4b41b279263212005434007f8021200b253233162111007f80105474031012107f8070323217107b0,
0x171034007f80217f81f0544b54a43ba17f8200715410ba5b52413706405107ba3b747137064011007f8040ba2a717f82007171034047007f8160ba4b54543b177154137154107064011007f80407f81517f8170ba5b57ba1b64b5,
0x174171034007f8022405653545650b55ba0417100656967986960935327986932630b27ba4b53b239253218d80948629807c81c2964934981870ba3a767007f8150107707403101874702a718759818d81b640072800051754741,
0x167007280004031007f80247107f8042a707f8152a717f8170985933321a929829209859333229829207f81c49213249359849218d81b17f81f17f820041710054640510565354341640510565354241640565354640072800054,
0x12b717f8220416710a171008d80304037051034107f8050707100ba2a70106a007281e07280004031007f80207051007f80147107f8040106a10a47ba2a74a43544a55ba2a707281e07171008d80307051034107f8050a0710040,
0x107f8083914100217a239253209252107f80733107f80511007f80107f8044930827323984931a239223208239849314339223207f8074320a373259324253259343207f80813218d8090ba6b55a42b84981877a57542b85a45ba,
0x12403544a50106a10546410a17413100405107542514b555424007f8021105a13ba4a407280c07281e0a171008d8030a46ba5b53a555434107f8050a07100a07ba0106a007281e07280001054075424007f802092321021242132,
0x111007f80407171034047024047007f81601074035445154147024037154147037154107064011007f80407f81517f81704171003212151049326349226224176535464007280006171034007f80229666535466517f81217f813,
0x131003179376233253172151059818749326313224152157064051034107f80564007280005175434054171034007f80203234233226349213249359849218d81b2b717f822071541032572721770510397241370640510471640,
0x10ba7b737051047164011007f80407171034047024047007f8160b17717417ba3545b137145154137154137154107064011007f80407f81517f81717f8220417102417401103542416404a56a43545a56a45ba0417100ba7b1541,
0x11324926981b86935b97983b82ba17f8221ba0417102417401103542416405656a43545a56a45ba0417100ba7b15413100703875705105982b718724157064051034107f80564007280005175434054171034007f8022b7071541,
0x147019707f81c03257207f80717280609353204071015424112117280607f80824107f80507f8161970ba4b13715706a73715707100106713704107a74700728002404702404702404706a707f81517f8172ba042332592232693,
0x10934325923326935923327986934921321b87984921b87981b87981b86937983873a70987876b75a73977ba4b75a73975a73975a73975a73975a70416710a171008d80301057107f804092532087398592040710470240] 732 trivial (by decide +kernel)
private def b10x6 : Nat := 0xffc03ff007f86fff00ffc01c800ffc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x6 : NoFit 10 b10x6 :=
  closeBox [b10x5] [
0x107f81501034047007f8160ba7b174171034007f8022403544b50ba2b77b137158737158737104131007f80507151007f8042404702404702404702404702404705872b717f82217f82317f81729807f81919882417f81d07f80e,
0x147137064011007f8042403544a50707102a75874a45a13711415705ba2a75871a137104131007f80507151007f8042404702404702404702405874702a75872a717f81f17f8200ba7b76874b53703b76870ba2a74b55ba2a7474,
0x14706a707f8150a171008d8030107717ba4b75a76870716a707f81507f8040877707407100547403104a00728000ba6b77a768737051007f80124107f8052ba2b91ba051754741340371541470587371541098597787370510687,
0x117f82217f8232a70a57546a43545ba2b95a56a41545ba2a74b55ba3b70873985b76a72876b53544ba5b94b85b74a53ba17f8231544a517f8202a73870416710985916817716103984913715415702406a75873714702406a7587,
0x17a46ba1b85a87ba3b80b55ba3a80a84a43ba17f8203544b50ba5b45b817f82217f8232980ba3b70b53545ba4b50b13100b27213b05107ba3a738734148067064051034107f8050b171034007f8022403544b53544b51544b55b7,
0x15320436835322a859859353259353207f80818d80907f80409859333229829209859333229829207f81c49213249359849218d81b17f81d17f81f0a43ba17f82007280c4b50ba7b81985b43543ba2b92b85b417f82217f823054,
0x113218d80904171008d80307f8050103400b47407100b464007280007f8020923210ba7a475435273262122049313207f8083914100a47542403ba7b455424041007f80511007f8014930b41b279234223204071052107f807192,
0x127458707f8161544a41a92982a81980b45543410405100924320925210217417217b45547926322401200ba7a475479228253235133162131007f80207f80703232107f80817280607f80149303233162119243204132107f808,
0x107f81c49213249359849218d81b17f81d07280c4a50ba4a417f81f17f82017f8220547b47540ba7b46a47545b55ba0b47ba3b76870a738747407f8150705105874a42743544712414702403ba5874b54a42741541ba5874b51b4,
0x180107f80501034004031007f80207051007f80147107f80407f8160a455434104051004177465435131047007f80107f80501034004031007f80207051007f80147107f80427407f81517f8170985933322982920a47ba1b8298,
0x171052107f8071925320437936835322b819859353207f80818d80907f8042b70ba7b747104171008d8034710717100a46400728004404700a477455437024041047111007f80107f8040713410405100ba7a465435131047007f,
0x133162119243204132107f80813218d80904171008d80307f8050103400a47407100a464007280007f8020923210ba7a475435273262122049313207f8083914100407a455457024041007f80511007f8014930a4554342232040,
0x16935b97983b83ba0547b47a47540a47ba1b96a47ba1b92982b81980a45543410405100924320925210407a45544937926322401200827985b475479228253235133162131007f80207f80703232107f80817280607f801493032,
0x16401104b54a43544712414702404a407280c07f8160545a47540717702405104a43544712414702404a427407280c6a707f81517f8173ba0547a45ba4a50543a47ba4a417f81f17f8200934325923325922326931324926981b8,
0x10934325923326935923327986934921321b87984921b87981b87981b86937983873a70747544a43745a70545a47540a4754] 764 ⟨e10x5,trivial⟩ (by decide +kernel)
private def b10x7 : Nat := 0xffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e10x7 : NoFit 10 b10x7 :=
  closeBox [b10x0,b10x1,b10x2,b10x4,b10x6] [
0x18220546b55a47b47ba5a417f81f4a455417f80d8240a47542ba2b53b45ba0b96986b81982b93b83ba2b84b46a43ba5b46a43ba5b417f8220546b55a47b47ba5a417f81f4a455417f80d17f81a07f81117f8101ba198154132110,
0x13ba6b53ba5a517f81f0a42547ba2b53a55ba0327826521327981854834827986b53853ba6b53ba5a517f81f17f81a0a47546ba5b57a57ba5b517f8224b555417f80d8250a47542ba2b53b45ba0b87983ba3b85b46a43ba5b417f,
0x181d17f81317f81a3a73ba4b46a43ba5b46a43ba5b40a47542ba2b53b45ba17f82217f81f4a445407f81115482882717f81a17f80d8260a42547ba2b53a55ba0877983a73874753a70ba6a74b53756a737517f8173a73ba4a56b5,
0x107f8193973a70656861652632622984860876a71876834824722521327982a718748207f8192524831324834825981870a75713104712516701104714706a708781517f8170ba4b46a45542854a82980876a718707f81919817f,
0x12976875983970981a87a74976874a839817f81d0837873a758707f8193a70823324714707986a71876834827982a71872865981870a75713104712516701104714706a708781517f8175650981a87a72976875980837873a7587,
0x117f81217280609273217207f80706369306576373218d80903275233249669317307f80a06376555456325323225213207f80b07f8080728161970a75713104712516701104714706a708781517f81d17f81317f8170981a87a7,
0x13104712516701104714706a70878155650106716706a75872986a71872a81980877711103b86985a73971874714705a70927320726523320107712411210523325920727626211107724706a719707f81c07f80507f80b065662,
0x15a71970627320523325920627923724716211107724714706a719707f81c17280609273217207f80706369303236373218d80903275233269317307f80a0ba4b46a455425323225213207f80b07f80807281619717f81d0a7571,
0x10546a46ba5b57a57ba5b50b96986b81982b97b83ba4a56b86b53ba6b53ba5a50546a47ba2b53a55ba17f81f17f8224b54540546b55a47b47ba5a40b87983873a70747872a81980877711103b86985a7397187296471470] 479 ⟨e10x0,e10x1,e10x2,e10x4,e10x6,trivial⟩ (by decide +kernel)
theorem shape10 : NoFit 10 (roots[10]?.getD 0) := e10x7
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b11x0 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x0 : NoFit 11 b11x0 :=
  closeBox [] [
0x180f07f80509869218d81b07f81c17280603279273205474055425141055031012117280607f80709879373215209879373204055425255031012117280607f80705435151065011075425008d80f07f80807f80407f81117f81d,
0x108d80f01075171055419157165105051075475175408d80f04155475171008d80301055155425107f80503279273205233259205071012105279275273212005031007f80209275262151007f80105435151065011075425008d,
0x175171008d80307f80506556475436315325152175469336315333239869315303159307f80a05373225152175071023252125213207f80b03275223269213249379818d81b07f80407f80807f81c054351510650110251754250,
0x155475171008d80307f80509315305273269305475273218d80907f80a03252171049323252125213207f80b07f80407f80809579818d81b05273269215205178559233275132139859207f807010351021510532651121041554,
0x107280005031007f80207051007f80107f81507f80507f80417f81707f81129807f81919809215209273205171012102151065104155475171008d80307f80504055425255031012107f80417280607f807010351093532121041,
0x131057105175437175158737158707f81608777175171008d80301055155425107f80501077168705031048147031048105071008d80308757107f81607f81505031057008757515425137051007f801475687010750710050670,
0x155155425107f80501075031048147031048105071008d80301075071004071055447075031047007280003173209272151039859262117280608273252107f80702151073232107f80848067051007f80107f80507f804387051,
0x131037555031047007051007f80107f80507f80405137101065147031007f80505455064035464015475031047031057107f80447058707f81607f81507558727575408d80f17f81708165108175175408d80f07171008d803010,
0x115203258273205071012117280607f80702151073232167051025009869358373232131007f80207f80807f80507f80407575408d80f3870756870b95b555465107071008d80347105064031055448125107171008d803040554,
0x171068757168708071005067007280005031007f80207051007f80107f81507f80507f80417f81707f8112980103510b95b555465104155475171008d80307f80505064031055448125104071055458125155071008d803092732,
0x107f80225107f80555417f80d38705475131048108777175171008d80301055155425107f80507168709859168177151058737167051058737167025051058737147025058737147058707055031057107f81607f815087571370,
0x14a40107a05a817f81f17f82007280007051007f80105031007f80225107f80508273215223225353212104031009849358373212151025007f80239849358373212173212125207f80825107124151008d803070510240040310,
0x17321204827321200927320547406104a455425112155061012117280607f8070937321520407542511215506406103a83984a415449358373225112155061073212107f80707f80805465008d80f3a8054351550640710351354,
0x175131048104155475171008d80303258223269253212102131073252125255031002035253209869358373252107f80751025007f80205071047113107f80a05262113207f80b07f80805071008d80307f804080710052732582,
0x151058575465011058525175425008d80f38705425151048575425125048575425107051078767168704075475031047007f81507f80525111025035448535448535448535448535425148508777575458575408d80f17f817054,
0x105425151048575425125048575425107051047025005475064031007f80207f805110250354251485354110485354250485354485354251485010751] 806 trivial (by decide +kernel)
private def b11x1 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc6eff007f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x1 : NoFit 11 b11x1 :=
  closeBox [] [
0x180804171008d80307280c07f80505477475438778475401034004031007f80208051007f80107280c08071001074174075408064007280c07280004031007f80208051007f80107f80e48107f80429807f81919817f81d17f80d,
0x147024051025107f81115408555434107580e38748104171008d80348109878464011015424048002059228209373232107f80841048111007f80107f80448429804168101074171008d80304175464102159228209353212107f,
0x180309879339848223238353212101074171008d80307f80509858233268313279848305474071018109339823248138353212105474071008d80307f80517281807f80407f80807f819084741354082532121510493492132121,
0x179848305215434233268217281817280603238279848207f80701058134105464108373212109858233268313279848301078164113108353207f80a08154162139848233207f80b17281807f80707280c07f80e01074171008d,
0x131068212117280607f80705434041064111024075408373232118057064051079855418064018001034007f80209839378373232173232141048111007f80107280c07f80807f80407f80e172818092398782732083332798782,
0x103258209239878273204031012117280607f80701034001078174071008171064007280007f80202151073232124041048111007f80107f80807f80407280c01074171018103253152134107f805032582092398782732032121,
0x136548326349636549616549639817f81d17f81307f81945407f81115409858233268313248279848308475408134108273212109239878273203272168217280607f80709339823248138353212107f80804171008d80307f805,
0x179848207f80706273208778326353225217280606536207f81403276266517f81206566306576373218d80908353207f80a06333207f80b08353236309878676556333207f80b28666517f81207f80707f808082732363483263,
0x104172155433234162102071008d80305171064132107f80501072133252107f80466316525366333207f80b08353207f80a09639817f81d07f80707f80856506576273202078236208279836578256236507f814172806032382,
0x136248206333248309353207f80a49207f80716548639817f81d17f81306273205278279848305268217281817280603238239848207f80708373205273258326325253225217280603278326373239858326303236373218d809,
0x109353226325253239848225217280609339858638326353226306333207f80b07f80707f80808256206373268253207f80709869338359829319878326353226353236207f80826336507f81408666517f812172818093532765,
0x139848225217280604171018106373212101035171008d80307f80502171066333252166333248303252132071052138353207f80a07f80407f80707f808172818565086365486798063732063332786682172806282262062732,
0x15b52956b95b53b949609373266536248226248226266517f81249639817f81d17f81307f8194540867982860325820927986927827320a43a839868217280607f807093798693482352732383352493732052732493283252532,
0x138279848207f80705465234273246356233236548326356213236548326356236506338353236207f81406266517f81208366305373218d80908353207f80a06333207f80b06436273266536266517f81207f80707f808096798,
0x180706273201035141048031012109353204071025465273232152048333248307f80a55424035071012171012148107f80448217280649206333249308353207f80a48207f80739817f81d565064762732098782252172806032,
0x104171008d80307f8050407101810987936321217102b939838348263212171038363212107f80507f8041728185b50937985826323835825982b90327b33b517f82317f82205373218d80906333207f80b08353207f80a48207f,
0x164131012101072153232148138353208162131005435064071032107f80533248307f80a08373212007f80208162111007f80107f80417280607f8080636830517101813517102517101310987932b9398482632121383632121,
0x128526326259858636509869378353226253226318306233226348213207f80b26207f81408266213259828548348259828559848666517f81248259828517281817f813092398782732098782252172806062732051710554351,
0x178233279838568313248279848306273208579828548279848217280648208579858308578353207f80a06333248233207f80b07f807482598285172818565021762332486683132482798483082332598486285483263132598,
0x1032] 974 trivial (by decide +kernel)
private def b11x2 : Nat := 0xffc03ff00ffc03ff00ffc01fe00bfc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00bfc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x2 : NoFit 11 b11x2 :=
  closeBox [] [
0x107280007437174071001047174037475407171027464007280c05434007f80e07280007f80209232103173203151049373224047414262117280609373212007f80707f80847439137141047011007f80107f80407f81517f817,
0x154161003173272171057125155424007280047007f80107f81607f80e07280c05464104051005175445154147031027454147031047007f80127407051034107f80e07280c07f80501034147031008d803050554740710040670,
0x147424035407071007051024007280007280c47107f80405475155474131054131047021005474031044005474007f80e47121007f80447111047147019707f81c07f816197054641071510341041310571040510054751554240,
0x124075401034047003257209252107f80709373232107f80839737041047111007f80107280c07f80e07f80407f81c04167101074171008d80309212109273217207f80709353212107f80807071008d80307f805040754641510,
0x180411024124011047447147019704171013169314113147469347079818769818747101074171008d80347107475407171007439758777464007280044047009878777455437024041047111007f80107280c071641110197275,
0x107f80826213226326216407f80e07f81416417f81217f81309252109333201074113107253207f80a07f80b07f80719209353212107f80803252171049349213225112171035425107f81169818715447134121005434031007d,
0x104031012107f80417280607f80706555466134104171016107f80509373204031016526212117280607f80409379869669233249359818d81b26207f80809878239879253239253226343209879353229309879307f81c262432,
0x107f80b07f80409869618d81b04171016102134107f80503159326304071056456323252126213207f80b07f80403279226213249379818d81b07f81c07f80807f80e03279273209266217280606373202134104171016107f805,
0x143209879326353207d80813249326349226229616403279273209273212064012053264075449326319229616565416526217280626204171016102134107f80506273279669306273218d809263040710564563232521262132,
0x109679356273218d80907f80a04152101072071019162102071008d80304071032107f80507f80429656254223226313207f80b07f80804132104051009273212006131007f80207f80107f80514104031012107f804654165262,
0x107f80e07f81407f81c06269218d81b06333208253239849626339253226307f80b49606333259207f81c09869218d81b07f80717280609366308339879376373218d80906273249669309233279879379818d81b09859307f81c,
0x159209252136204233203268276214233224112124012039849348239849326309276214263218d80926307f80b14209333202111048276233224112124012039849348239849326309878239849339263218d80926307f80b164,
0x180b09859323269213249379818d81b07152138773279869308339879373218d80903159307f80a04071023252124213207f80b09859323269213249379818d81b07f81c07f80e07280c07f80807f804032792262532062321496,
0x145254233249354233239849354223204071052107f80713207f80b07f81c09859323229869209859323229869207f81c13249359818d81b0325930323427323b979869304031073213118d80907f80a04071023252124213207f,
0x111024035403259304052031073213169308339879373218d80907f80a04052002061073243162111007f80154223204071052107f80713207f80b07152138773279869308339879373218d80903159307f80a054652542332354,
0x164111024075405279262112051055464012003273171049363262122041039262111007f80107280c07f80e09869218d81b07f81c17280603279273205434031012117280607f80705434041045464105434041045464107f80e,
0x107f80a07f80b09869218d81b02159207f81c17280607f80709859353212107f80807280c03253152134107f80e01074171008d80307f80503279273209234233239859202151064012008279879228214262111007f801142021,
0x123254162124213207f80b02169213239149379818d81b07f81c07f80807280c07f80e01074171008d803054641032792732121032792732093332010741131621120710398554493641131051754732451741231621541621532,
0x109134151055434105464103259253212102133269313102071019162124213207f80b191021332481641131398693131051754163732451741431621] 958 trivial (by decide +kernel)
private def b11x3 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff0010003ff807fb7dfedfffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x3 : NoFit 11 b11x3 :=
  closeBox [] [
0x132139859207f80706273206379353225217280606536207f81403276266517f81206566306576373218d80909353207f80a06333207f80b03279336306243276556333207f80b66517f81207f80707f80807f81c17f81d17f813,
0x136549636549606479666517f81206333236569213249649379849218d81b06576273209252136208256263239836549336339256236549326339256236549326356236507f81406566217f812172806062765554163332251641,
0x181919809366305273218d80909273236307f80b365496398496365398496365398496365398496365398496365398496365398496365398496365398496398496265398496365398496398496365496365496365263496365496,
0x125213225207f80826313226326249606475459666526439859648666559666517f81209859268256233209858369353226353236207f80809859268256263236536356236556208253207f80726307f80b26336507f81429807f,
0x10a47ba2a83984b55a47544835323b94b53652632525323b93984964b53654832632525323b93984b64963654832632525323b93984b64963654832632525323b93984b64963654832632525322b94b6496165263252532252132,
0x117280626206273209353226325253225217280609353226306333207f80b07f80707f80808666517f81208256233209353226353236207f80806233236548256206576353207f80726307f80b26336507f814298082532482262,
0x171008d80303232152071032107f80502171066333252107f80466356525366333207f80b09353207f80a49207f80707f81c17f81d56506373202173212171024112105172151025101035171008d80304071012107f80407f805,
0x12626523925982b84b60327933322b84b217f8215652622524933925982b80b23b617f82317f82207f80409869218d81b17280609373203279326353225217280607f80809879326303236373218d809021732663332341621020,
0x10105713a76a44711ba2a76a41ba5b65654a45542405b656555447135024071012103131007f80507f80202153111007f80149307f80a0b27b65655545b27923626522423b87986b65653922822626525983926522b86b6565392,
0x149319829609333279839669213249379849218d81b0627320517105543516413101210823987922526a47543ba5b65656a45543ba5b66a42b21ba5b65654a42b22622521ba5b65654a4554262252242392532020792262732120,
0x180407f80507f80707f80829807f81919805233259209679259809656525333279869656549325348233279829649348239849333248207f81907f80719209679849366333279829616549366325333249325213249313207f808,
0x117280609869358353262169353269353262126353226313104172155433225134162166333207f80b04171008d80306373212101058139869656555458135024071008d80307f80406373212101035171008d80306373212107f,
0x136262125064031007f80209859268262159262151007f80107f80407f80517280603258273201032132048233266348233248217280607f807098693583632583352732020710252532241521252532263252532263252532252,
0x10a85a40a45a817f81f298062732054350240610554581350240710241121010351710121031510492262732240120062721310565554592] 732 trivial (by decide +kernel)
private def b11x4 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc6fff807f803c900ffc01fe007f801fe00ffc03ff007fb7fff807fb7c4000ffe0040007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x4 : NoFit 11 b11x4 :=
  closeBox [] [
0x106539655476224233279839636566356233236549326356236506379353236207f81406266517f81209366305373218d80909353207f80a06333207f80b09373219866549236266517f81207f80707f80807f81c17f81d17f813,
0x106333207f80b26207f80849606373209333208253239836379253266536307f80b66217280609373266536207f80826266517f81209579829518d81b06476273203272126379216225253259225217280601032132059207f807,
0x133207f80b26207f80809356333208253226253266536307f80b09373266536207f80826266517f81207f81429807f81919805233259206373206333208253239849626339253226307f80b17280607f80703259309353207f80a,
0x176526348213226326249636506273205273212126348225253248225217280606373206333248217280607f80709366305373218d80905162102071008d80304071052107f80401074132107f80518739848369353207f80a063,
0x153207f80a06333207f80b26207f80806373205171025112124051012104171026316103276333212124071076555466212124071012107f80407f80566217280606436273266536207f80826266517f81207f814685298063632,
0x106273205273248225217280606373205171025124051012106333209859268253226368253226313107f80b04171008d80306333203252126368253226307f80b71012107f80407f80517280607f80709366305373218d809093,
0x169309279849218d81b05373218d80906333207f80b09353207f80a49207f80707f81c17f81d56503276356233249326333249326309859268253226353236206575466356224273226555446356224233207f80807f80b263365,
0x107f80709579829518d81b03279273203272126379225253259225217280606273205171055435164131012109879353202071019162102071008d80309879373232171032107f80565233249307f80a07f80417280607f808063,
0x15542404105b555435064031012107f8045b50926b90933320b57b939849326303236339258263218d80909373258279839258253207f80a07f80b2b86b517f8210b93b517f82317f82217280606333249309353207f80a07f808,
0x124113139849313105425134162155425134162153207f80a04171008d80307f80502179258252139269818707237017f8170707874934825322b939849326303236363218d8094930925213206b939253207f80a67007f815565,
0x11210935320b53b969308379879328363218d80902165234273243162131052002165234273243162151007f80106232171032107f80555424265233265233207f80b07f80a07f804172806492063732010351710121041721482,
0x149358373212107f80807f80704171008d80307f80508757137071068757168705071004067007280004031007f80207f81547107f80407f81617f8176852980b95b50b55b917f82229807f819198062732051710554351641310,
0x167021039849148137151007f80407f80147058705171048157125101035171008d80305273212149348233212106373207051002159217262131047012007f80117217280604132151009869358373212131047007f801187398,
0x16855655542406703507101211728060636932406107b87985b56855544935836321213502407102b839849358373212171073212107f80707f80807f80507f804387087670510251240510240470054341651310470310571087,
0x15a017f81f68556555424056555467035024071012117280607f8070627320323216935320327933323b879868549333239849303259363218d80906232156526265233207f80b07f80a5b52b85b53b80b83873b55b83b517f823,
0x12521728060637320325216633320a87987a568555449228273212124061039868526349228253212139826349253226303236363218d80907f80b0857b839849268253207f80a5b53b85b50877b83b55b817f8225a52a85a50a8,
0x133207f80b0715213100103406100327936321215103b84984b568555424007280009869358373252151007f80107f8023b84b53b80b53b317f82338768539849358373212107f80707f80804071008d803032582732052732482,
0x149358363212131047031047007280007f80168539849358323226253212107f80804171008d80307f80508273235223226353212109869358353262169353204071047113107f80a031732571431621387485554242571621652,
0x180303258273212109869358366333262116566333203272175459253234162149868555426353234162139868556555426349248253224162139826349253262126353226313107f80b07f807041321510085754341121610098,
0x108171048125101035171008d] 997 trivial (by decide +kernel)
private def b11x5 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc6fff007f803c900ffc01fe007f801fe00ffc03ff007f803ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x5 : NoFit 11 b11x5 :=
  closeBox [b11x0,b11x1,b11x2,b11x3,b11x4] [
0x171012107f80507f80417281805373218d80908353207f80a05333207f80b25207f80807f81908439805259228208134145109338353212148107f80425207f80829807581928419817f81d45407f81115417f80d17f81a17f810,
0x103268325213248279848303258205373208345333218468217280607f80704118145108373212104031008d80307f80425207f80817281809239878273208265217280603238279848207f807098683031341451040710181040,
0x107f81919817f81d0321821984822520837320b97985b57545832536522425325b565217280609339878348273239828558325353219848325304132145104071052107f80433207f80b07f80707f80805479539817f81d285454,
0x180408141065011025165075408d80f05168104155475171008d80306579656575425107f80508071002059228208373215209373212107f80707f80805465008d80f07280005031007f80208051007f80148107f80407f811298,
0x158075031048515448035031048002059228209373232107f80851007f80107f80507f8044852980103510b93985b559575448165108071008d80307f80505259228208373205071012117280609373212107f80707f80848107f,
0x115209879339848238373204055425255031012117280607f80708373232118051065011075425008d80f07f80807f80407f81907f8110107514851542514810503104854a41546812514801503103a868105071008d803040554,
0x107f80705435151065011075425008d80f07f80807f80417281801078157165108175175408d80f04155475171008d80301055175425107f80509239878273205278279848303215268217281817280603212148207f807083732,
0x135151065011025175425008d80f05435233268313248279848304155475171018101055175425107f80503258209239878273203212131068212117280607f807052754152732152732152083732040554252550310121172806,
0x115203238279848207f80701035102151053265112104155475171008d80307f80509858233268313279848304055418125175071018171018109339823248138353212105071008d80307f80517281807f80407f80807f819054,
0x108538353207f80755071013105478538373212105071008d80307f80507f80a08575071023252125213207f80b05478575416506373205478555031012117280626207f81416517f81307f80407f808172818092398782152732,
0x180107f81507f80507f80407f80e17f81729807f81919882617f81d17f80d82517f81a82403275233279818568313248279848308578253205478568217280608575465108575131008d803085398583050785383732120632120,
0x137147024058737147058707f81607f81501074171008d80303253152134107f80507074031048104071008d80308747107f81604031057009859778737051007f80168705055474071004067007280004031007f80207051007f,
0x180e38701064157024058727475405477468707171001077064007280044004171057007f80158727458727458727458727447058727458727407f81507280c041671041310571098587491481371570610587371541570240587,
0x180304075447074031048104071008d80307f80401057074071005474031047007280003173201072148067051039859248262117280603258273252112007f80702151073232107f80867038748067051007f80124107f80507f,
0x132024213207f80b24007f8022a70107405104a52a10416817413987544916814515413983544916815414a56815412a73876814715413544a52a707f81e3874814715413544a50a15a717f81f17f82007f80807280c07171008d,
0x11210317323313213104814986b93985ba6b91ba2b93a74a11ba3a73874a14814712b93983a73874914814715413100417104711310323625b62626b94b61ba6b91ba3a73872b939849358326273212103212007f80707f80a021,
0x148134107474135408079878767475425148024051018767475425124047455424051025107f81107f80514104075427024051018747475448067024051048124011024011007f80415424047407280c054641032582232692532,
0x151058757437167051058737124058737147058705474031057107f81607f81505474071068757168708071004067007280004031007f80207051007f80107f81507f80507f80417f81707f80e298054774754287484574754010,
0x152107f80768151024007f80207f80804071008d80307f80408071004075424107064007280c07280007051007f80124107f80538702174131055448174131048101074171008d80303253152134107f805071687074754771240,
0x108d80307f80501034004031007f80207051007f80147107f80427407f81507280c17f81702174131055448174131048101074171008d803032582232692532121054740310031732031732142621172806098693583732521732,
0x107051024004031007f80207f80407f80507280c38708475404051005175445174157031068757007f80167104171008d80304071057107f80447168707151034104051005175445154147031027454147031047007f801041710,
0x14a516506156317f81317f8123873a839849358323269353212107f8083a80105706100a87a45542400728000a87983877a47416a84a57a467475435154131007f8024a56a80416a407f81e0a85a417f81f17f82004171008d803,
0x171024108d80324103258273212109273205131062147031055447024012009859268262159262131007f80217280607f8070a47411216100541654a455447024007280009869358373232131007f802663010740510251541654,
0x182745407f8111540847540325822326925321210507544814507406100a85a464007280009373262169353233109849168157162133207f80b07152173252107f80738768147139838749168157151068151007f80107f808040,
0x1828454] 1237 ⟨e11x0,e11x1,e11x2,e11x3,e11x4,trivial⟩ (by decide +kernel)
private def b11x6 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc01fe00ffc03ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e11x6 : NoFit 11 b11x6 :=
  closeBox [b11x5] [
0x1824198154132110] 5 ⟨e11x5,trivial⟩ (by decide +kernel)
theorem shape11 : NoFit 11 (roots[11]?.getD 0) := e11x6
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b12x0 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff003f802ff007fa39fe00ffc01c8007f801fe00ffc6dfe007f803c9007f800fe007f86dfe807fa00e400
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x0 : NoFit 12 b12x0 :=
  closeBox [] [
0x131005435363212175415373225112105474055425155061008d80307f80507f80b0ba4a52a24322514211a075071012113207f80a0827325213a87a27324a34823321211103a84a55a03ba17f82307f80717281e17f81f17f820,
0x10ba3a25326a313207f8076a37ba0327a273212005275415273215273215207f8080a37323315211a05503100327a33a465403252151024007280c0a35535a07507103ba4a53513ba4a535407f80e07f8050a55ba17f822032521,
0x10a656517f81317f81207f80b05061075455312133218d80904075425175044071012113207f80a0b373252155031005435155044061035107f8053544a43544a43544a43544a43544a43ba17f82304055417f80d07f8070525a2,
0x13324b37ba4a60217322511215102401a405435273252155044031005475064071035107f80535407f80e17281e4a62630503654a606356517f81317f8120547406105542511215506105321212631324a62634a62630503654a6,
0x182307f80704055417f80d0324b22a27ba4a60407105542511315102401a40ba6b27a273255235407f80e04055417f80d17281e2620503654a63654a617f8120ba2b217f82326273212005275415273215273215207f8080a6263,
0x15321212635322634b60655542515106b616424005335407f80e05036507f8141640b656517f81317f81215307f80b04075425175044071012113207f80a0ba7b57b33327ba5b30b53b353207f80a4b25b57ba18d82117f82217f,
0x17ba18d8210406105543531215507105321212635324b62634b62630503654b60b656517f81317f81207f80b05061075455312133218d80904075425175044071012113207f80a0b37327ba6b3130054740610554251121550610,
0x117f8172ba17f81f1ba0b37325213100326b363212105474036555425155061008d80307f8054b62630503654b606356517f81317f8120b47542525327ba7b66b51656637ba7b64b57ba5b67ba5b62635b62631654b62631654b6,
0x181a3a70406945542510547406a758749455447125137055061008d8033a90547506406103515503544940905a917f81c17f81d3a805373258307253207f80a4835a805071012177018748207f81917f81a4716a705067007f815,
0x17544a06705504401a74a067055067055035407f80e3a90954545943546a94955946a901075151049429007f81b5503544940905a917f81c17f81d0ba4b33835826a83835827320323216104824711211728064826a817f81817f,
0x173212105425155034061008d80305475064071035135407f80e07f80b07f8053a905425252155064031005435155064071035107f8053544940905a917f81c17f81d3a805459465408252171047024007280c0407705506401a7,
0x17b85805b80327b33837324811211104903a90943542905a94940a949501069007f81b17f81c17f81d48207f81917f81817f81a2ba02131073252155031005459465403252171047024007280c05475064071035135407f80e082,
0x18212b217f82326273212005275415273215273215207f8080871973a92973a90943542905a94940a949501069007f81b17f81c17f81d18708757005067018707f81617f8173b80216107541532523321214833324834826b8080,
0x17320527321204a218f8062ba17f81f1ba0627b65ba0b27320213100547527325501206103ba4b62b26a226263213112061013107f80518f80617f81f1ba4b62620645b626205036507f81417f8122b20325a27321202b27ba18d,
0x10527327544b27527321204b22ba0325a2] 747 trivial (by decide +kernel)
private def b12x1 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f802ff007f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x1 : NoFit 12 b12x1 :=
  closeBox [b12x0] [
0x180607f80806356555476352135071073252133173252107f80741003173205175435175415262117280605435132175415273232107f80805175415373225152175415333173252107f80741007f80511007f80107f80407f811,
0x180f04155475171008d80301055155425107f80501075071082405465008d80f07280006232155206373252107f80735071056555435071056555435051056555435007f8020ba6b26a2732321732321031732050754152621172,
0x13507104a67637325213314104324210a53a315343225142107f80833212111007f80107f8070a57547ba1a57ba1a57ba1a517f81f17f82007f80405435151065011025175425008d80f03153252151065105051075475175408d,
0x166535402151063212124011016424007f80e3ba4a61642634a62652634a617f81217281e07f80b0a61a516566355333218d8090ba7a525175071012113207f80a0506a53ba17f82304055417f80d07f802072800050765554363,
0x17504407104b33321214b33324b32a37ba0533540507a56540a57543a315373225152151024007280c07f80e17281e0a62630a67ba5a66657ba5a617f8122634a62634a67ba0217321215506105321212631324a62634a62630a5,
0x11527321520a57a676206273266536273266536217f8124a62624a62627320a56523500ba4a61a51642622407ba4a61a555426275273212007f80205175466275262111007f80117280607f8080503100a5554350054753732521,
0x10a57542515ba5b55a55542515ba5b51a555425155425155425141003173215206555466232135071016566273232173232107f80806356555476352135071073252133173252107f80741007f80511007f8010ba6b27a2152732,
0x13631214b61b555373219c8092634b60503650507b566535402151073225112124051016424007f80e07f81416406356517f81317f81207f80b0b575071012113207f80a07f8071b517f82217f82304055417f80d07280007f802,
0x10627527326b65b51652b366215263225113155012061008d8034b60503650507b566535404071055425113124051016424007f80e16426207f81417f81226273212007f8080326b3153021732121550610121532263032121610,
0x11212405104b616424007f80e4b616406356517f81317f8120a57506b63b57ba18d82107f80b0b61b516566355333218d80904075425175044071012113207f80a07f8070326b215203171024061055425113106232131007f805,
0x131007f8053ba4b62630533540327b315363225112151024007f80e4b616405465056517f81317f8120a57503b57ba18d8210105215322634b626305475064071035105435273252155044031007f805354065564554363632251,
0x13ba4b62624b626205036506273255266535404071055425113124051016424007f80e16426207f81417f8120b63b52624b62627ba4b618d82126273212007f8080327b31536322511210547405a555425155061008d803032521,
0x15503102b818747129718717f81707f81917f81817f81a3a90ba5a94b53955946545a93955945a93955a905435059517f81c17f81d2ba0a57547504a53543502ba4a517f81f1ba0b27321527321520547527321204a5362732120,
0x11874a549547155031029718747129707f81517f8173b805238201072133252132025213248313207f8084836b80855b80a96a54952854815503102b82971874815503104811104711973ba1a9297187297032321310483482481,
0x10103510ba5b55a555465104155475171008d80307f8050ba5b55a55543500507100871973a92971870707872750506a57503103ba4b56a54715503106971876a54715503a96976a54955503103a9] 794 ⟨e12x0,trivial⟩ (by decide +kernel)
private def b12x2 : Nat := 0xffc03ff00ffc6fff80ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff807fb7dfe00ffe0040007f801fe00ffc6dfe007f803c9007f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x2 : NoFit 12 b12x2 :=
  closeBox [] [
0x11ba0b65650327631324b62634b60a67ba7b62a66652643b666517f81217f8131b40b65650b67652634b617f8130b57655b32637ba1655b34b67ba18d82117f82217f82307f80b05435064031012113207f80a07f80745407f811,
0x13a96b84a44823ba6b80715216971876823324813a97b84a44823ba5b80105715212b829718769455425348233248207f81917f81817f81a6941a94a46943a90a97947ba4b96a939417f81d2ba0943a90a939417f81d2ba17f81f,
0x181217f8130326b30b37ba18d82117f82217f82303276325373252164031012156526373218d8090ba5b74a77976873ba3b84b759768702131058273212167011069718747147069707f8153b80ba6b84a46945542535823323ba,
0x10b65650b67652624b617f8130b67652622525324b66b27ba18d82117f82217f82307f80a07f8080321213104b32633321213ba5654a44b32633323ba4b32ba4a40943a90a939417f81d2ba17f81f1ba0b656506566306366517f,
0x13ba3a97b84a45823ba5b805233248307f81917f81817f81a6941a94a46943a90a97947ba4b96a939417f81d2ba0943a90a939417f81d2ba17f81f1ba0b65650b67623ba6b61ba6b606536207781403276266517f81217f8131b4,
0x123162155425224253205465234233253107f80a41062111007f8011728060105215202525320ba5b74a77976873ba3b84b759768705273232131055435273247112167011069718747147069707f8153b80523324836b8083732,
0x156265224233202171076263213136307f80b5623655623655623655623650778144b606566217f81217f8131b40b65650217b25623ba4b63653ba4b63654b617f8130326b218d82117f82217f82307f80a07f802021652342732,
0x147169707f8153b80827326b85833ba6b84a44833823ba6b805268217f81817f81a6941a94a46943a909239417f81d2ba0327527321206104b65654a22622523321211204a22ba17f81f1ba0b65650b6465362062732365554463,
0x16654b316317f8124b617f8134b305075464031012113207f80a3b517f82307f80745406256526273203151073224012005435064071055425224232105465234273223162131007f805520532072687054652342332531621310,
0x117f8130827326a85826a817f81817f81a1a92a86a53ba4b52ba6a51ba0326b31320b56b37321213502403207105ba6a55542635325213506403101ba4b326353212126353256526313226313226307280b5650a53ba4b6263063,
0x10217825322a84832630a878273218d80907f80b0a878243248313207f80a56508366305373218d80928308353207f80a0633324822863650a878253226307f81407f80b08356306253207f80a0a878253236307f80b66517f812,
0x12631322633650836630b55957657634ba4a559566556366517f81205373218d80908353207f80a0507545216407105212a253226307f80b07f81417f8133a95953a90547956944ba5a939517f81d3a806368305373218d809283,
0x180807f8050628000103407100ba4b56a555424007280007f8020b34ba5a373212111007f80108353207f80a0637321213100637320ba4b56a555464021012117280607280007f80b5650325213103a82632a2482262532121483,
0x10542423326a54b35b27ba6b62a51655ba6b62b52a55ba17f81f07f80a5650a53ba4b65652624b617f8133b517f82307f8080507100a55545a37325212506403100ba6b35a36633325215656633320ba4b56a555424061012107f,
0x124071012107f80517280608373212007f80202178111007f8011816a817f81817f81a3a95953a90547956944ba5a939517f81d1a92a86a53ba4b52ba6a51ba0b35320a53b55542423326ba1a54b35b21326ba3b51a54b37ba5a5,
0x156232107f8054a55623ba4b636556236556236556236556236506368336253256526207f81417f8133a80835320b57547ba5b56a57542427ba4b56a555445224233248345233248313248307f80a0837320813100ba4b56a5554,
0x18060627320a55542506403100ba4b56a555424071012107f8050ba5b56a555424012007f80206232071046536262122041056536262111007f8011728065650a96a54955542426213ba6b656262102071008d803062321710365,
0x10ba6b22a23527321ba6b2352732020610252532121640120310252532121252532252172] 925 trivial (by decide +kernel)
private def b12x3 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x3 : NoFit 12 b12x3 :=
  closeBox [b12x2] [
0x10a26211728060a86831877a555464071078314273232157071032173232107f8080547a555468264071018715468252157064071014373252168233173252107f80741007f80511007f80107f80e17f80d17281e17f81f17f820,
0x16325313214a23321214a202151033173252107f8071a455424055424055424055424055424055424041007f80511007f8011a40a07403100ba7a57540a575464007280c0728000a57540547a555424007280c5ba2a1410031732,
0x164031012113207f80a07f8074544a51540103400505547407100b96a95946405107ba1a459455464007280007f8020a27323210317320a17ba5a42a17ba4a22a17ba4a262117280607f8080a373252107f8075ba2a1410021510,
0x15715a92973a656569455447135071008d8030a97a656579455466373252125064031007f8056941a969407f81b07f8020827a86b67a616566325368273212111007f8013a65650653634a617f81305373218d80907f80b054350,
0x17633654a617f8130a373218d8090a07100b67ba6b67a65655546633537325212405102400728000a97a65651945547a93a62a52a46a93a65946a95942a90947543537321215a93a65656945546633536321210a97a6565694554,
0x10326a21728060ba7a32632525320a97a61a45947546623527325656623527320ba7b65653ba3a65654a22525323a656525217280607f80a4b63a65650943a95a67652624a617f81307f8080ba7b67ba7a35322634b63a6565032,
0x133253107f80a6211728060657627323214a666273232107f8080ba6b868218768273257071052168233173252107f80741007f80511007f80117f80d0ba5a23327ba6a35a21327ba5a20ba3a25326a313207f8076a37ba0a2732,
0x18000a575424007f80207f80e0ba6b27a27323217323210a53543a34525427322316215320525a535445273243162154233253107f80a07f8080ba6b37a37325215ba6b333173252107f8074100317320a26217ba3a25320ba7a2,
0x14a51540415107547407540103400505547407100627217102631406a61657947ba5a94a65947546407106ba3b91a45947546407107ba1a459475464007280007f80207280c0505547407100a57ba1a57540a575464007280c072,
0x180b07f80205465234233253162111007f80107f80a1728060627a676536207f80803276336546303236307f80b05435064031012113207f80a07f80717f8134a67ba1651a47ba4a61651a47ba4a61651a47ba4a61a47ba1a4454,
0x152107f80741007f80511007f80107f80e17f80d0a65650627320635320657627321200a55545622427ba3655543a25626522423320107217652637624a67652634a62631310ba5a55542407ba4a51a455435024071008d80307f,
0x180741003173202071073223162122053205245454273243172135445233253107f80a62117280605416566264071016555432164071066214273232173232107f808065663165554640710154763521640710143732521331732,
0x157064071075464071075457064007280c07280001054075424007f8020ba6b22a273232173232104234075404222053204233253107f80a55424055424055424055424007280c07f8080ba6b37a37325213ba6b333173252107f,
0x155424055424041007f80511007f80107280c0505547407100415107547407540b35316ba1a56b36ba3b51a57ba2a75a52a777003173212006566273232107f8080a85a56827325212a838768273252107f80727007f816710754,
0x15213ba6b333173252107f8074100317320a21426211728060b656526232107f8080a878273252107f8072a82ba0b23214b20b252107f8072ba17f8225ba1a94941a94945ba1a95945542401a95945542405ba1a9594554240494,
0x12627217105b61651407105ba1a94b65947546407105ba1a95947546407105ba1a959475464007280007f8020ba6b22a273232173232102071073223162122053202071073243162122054233253107f80a07f8080ba6b37a3732,
0x1824154054340410641110240754010340050554740710065] 877 ⟨e12x2,trivial⟩ (by decide +kernel)
private def b12x4 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9003f801fe807f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x4 : NoFit 12 b12x4 :=
  closeBox [] [
0x107f80b0517542a27324517412316215ba1a42a24324a154162113207f80a0103405a47547414702405103a74a55a43543415a44a13ba17f82307f80707f80104171008d8031a40a555434107f80e17f80d17281e17f81f17f820,
0x180601035112171073212107f8080325315215104a333225112151025101035171008d80307f8074544a51540405100103217326411214a23321210217411316215a45a33320a373212107f808051710554741131710554641131,
0x117f82307f80107f80704171008d80307280c0a555434107f80e17f80d0326a36a27ba3a54540656a616545407f8111540417546410a21210ba3a25326a313207f80704171008d80307280c17f80d4a66a37ba0a27320326a2172,
0x151049475434149407f81b17f81c0ba7b81874a52745544b32723322517417212b81875722a70547513104a525162147031027447007f81517f8171201728060b373212107f8080b37321214823b817f81a0943a917f81d4a53ba,
0x154162113207f80a0823b87b27320407106542515416216401a56545415a91a52946541a51a46541655a60326633321617214823b84b61614b61614b617f8135a55a90b91946547ba4b96a91a51946546a93975a56a9054640120,
0x105132116555466363213112124051016525101074051025154165408d80f4a62630405107542617414a61657542614a61652614a617f81207f81117281e05171055474113171055464113107f80b131020710732231621520432,
0x16b27a27325ba2b23a273212154165416565416507f8110ba2b217f8236620627321211656546b22613ba4a616517f81217281e2a243201064112107f8084a62623321210405100a35a63637326214b33324a64b32a37ba0a5354,
0x182307f80707f80104171008d80307280c03253152134107f80e17f80d0a656506333226213112151025101035171008d80317f8137ba1a47ba1651a47ba4a61651a47ba4a61a47ba1a44544a51540417546410326a20a53540ba,
0x113102071073223162152043254162113207f80a0325315217102511317105546411312407104b36411314b313102071073223162152043254162113207f80a0207b27327ba5b302153207f80a1214b21b47ba18d82117f82217f,
0x15107542615414b61656544b616506436301036107f81417f81317f8120b53540ba5b63b36633320ba5b63b326373212107f8085b62630616b616526117f81207f8114b61b57ba18d82105171055474113171055464113107f80b,
0x11a94a46945413103a96945414703104706a709474131069427454147031047027407f81517f8173a90956546a95953946a904169407f81b0a959417f81c17f81d2ba17f81f1ba0327b36633320326b373212107f8084b6263040,
0x118d82117f82343204171012107f8083321210547405104947543414943a90945a90a959417f81c17f81d0707102a74a05706100106513104945544702400728000946404106945413a94a469454131007f8023a7040410694541,
0x117f82307f80745406256526273201035171012117280601035112171073212107f80803253152151033225112151025101035171008d80307f80745407f8111540417546410405100325a22ba2b21ba0107217b20ba7b27323b2,
0x104171026366216166517f81217f81317f81a5953a90547956944ba5a939517f81d1a92a86a53ba4b52ba6a51ba0a57ba6a55544b32417101ba3b55544b32411314b313105465134162155434162113207f80a04171008d8033b5,
0x14821726a71872750a76707103ba4b56a55542411314831310a878243234162148313207f80a04171008d8030827324ba6a85826a817f81807f81517f81756508366313102153207f80a0a878253226313107f80b04171008d803,
0x124113107f80b07262113207f80a04171008d80307f81617f8173a80631316830327826a83835826a817f81807071024113107f80b1310a878243234162113207f80a04171008d8033a7063732483263572332483472132483132,
0x15323416212632a253226313107f80b04171008d80307f81404171026366216166517f81217f8133a70543413106a55545712416703105714705a70407706a74723705100b57542414ba6a555445124153131047007f801070710,
0x107f80802153207f80a0b57543416217ba4b56a555453224162126353226353226313107f80b04171008d8035650b66633656632324ba6a25322632a253248326313226336503278366313102153207f80a0a93a86a5595554582,
0x104171012117280602171056526273224112107f8080a93a86a55955545a36836633323416215656633320413215100a57543411216100ba4b56a55545a36322414311213103ba4b35a373212147031047007280007f801732121,
0x10ba6b22a23527321ba6b2352732] 1020 trivial (by decide +kernel)
private def b12x5 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff807f86dfe00ffc01c8007f801fe00ffc6dfe007f803c9007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x5 : NoFit 12 b12x5 :=
  closeBox [] [
0x154162133248313108353207f80a0107a15ba2a817f8184822a817f81a0416710106a15710a16100a17ba7a555424007280047007f81607f81517f8170a13ba17f82307f80707f80107280c07f80e17f80d17281e17f81f17f820,
0x14b62b84b62b84b66630107a15416541652634a617f8122b86820107a16a817f8182b808278778273218758207f8197321210a162133207f8080107a15413544950107a17ba1a917f81c17f81d07f80b0a162113207f80a0107a1,
0x10106a13410546410405100ba7a15416541656541650a15413a656535407f8110a13ba1808234b66620a15417545656543624a616517f8124324a22623321210a17ba7a55547a16411310637326822b84b60a16ba18d8214822b8,
0x13ba17f82307f80107280c07f80e17f80d07f8070a17107ba1a17107ba1a17ba0217107a13a65656625652623321210107a17102411310b63ba7a14b63a65650653634a617f81307f80b1310a162113207f80a07f8074544a5154,
0x17411317107ba1a55546411310413215322634a62634a62630107405107ba1a52515417ba1a565416501036106436307f81417f81317f81207f80b13102071073223162152043254162113207f80a0405103542a15414a53544a5,
0x117f8122624a626243207f8084a62623321210a65650656631310a13416217ba4a55541a125134162113207f80a17f8137ba1a47ba1651a47ba4a61651a47ba4a61a47ba1a44544a51540317325213410546410405100a5554251,
0x14b32b27321210b17417213ba4b33325416214b333207f8084b31310105201b162113207f80a0b17ba18d82117f82217f82307f80107280c07f80e17f80d07f8070ba6b27a27322411210a97a67620625653543627324a6165162,
0x17b617f8122634b62634b67ba18d82107f80b13102071073223162152043254162113207f80a0a57547413215104a52510405106542515411a565408d80f04132154135407f8117ba4b37ba4b37ba4b37ba4b37ba4b37ba4b37ba,
0x14a17411311213103324a13411213104a13413104a13104a13104a13104a12ba17f81f1ba0517105b55547411317105546411310215322634b626301074051025154165416501036106436307f81417f81317f8120ba5b6263064,
0x12404104a55542512401204a55544702401202971874824701201728064941a92971874941a92971872971872971872971872971874941a92971874941a929749407f81b17f81c17f81d48207f81917f81817f81a2ba031710232,
0x13324833324834826b80105810b85874821327ba3a96b82975874834821203ba1a92b82971874824701201874701973ba1a92971872970326b378373212018747029718717f8173a90417815413545a94950106910b37320a5754,
0x13545413404953545a94950106910916105a92975874943544703405a92b82975874a54943544702402975874a54943544702404a53544952971874945a929749407f81b17f81c17f81d47018707f81617f8173b8020710721520,
0x132105175474162153254133105175474162133207f80b07f80854135407f8111870413105710827324b34823320977a92b86975874a555448247024012017280605175474171054134035407f8112971872973a9010741340610,
0x182117f82217f82307f80b13105425134162155425134162113207f80a45407f8111540317325213410546410405100871973a92973a90a94950106910a96972873ba3b81874941a929749407f81b17f81c17f81d021732451541,
0x117f81817f81a6941a94a46943a909139417f81d2ba0a87827321213102a84826324a12511213104a12511313104a12511313104a12ba17f81f1ba0b65650b666306166517f81217f8131b40b65650653634b617f8130b17ba18d,
0x11317102411310873970516710716516976947543712511a96974a469455437125169718737169718769707f81517f8173b80ba6b84a45542535823323ba6b84a44834823ba6b801058102178114162169455425333248207f819,
0x14b666203134102171075426174164016575466216526106273256536207f81445407f80e35416517f81243207f808262332121031732521510332251121510454251020732531120710565754632251241131121710554251241,
0x11a96b64a65656623523ba4a65655540313410ba6b65a656535426215254156535407f80e17f80d3b84b35833b808138317f81a07f8113ba4b33ba4b33ba4b32ba0217627321213ba4b64a12ba17f81f1ba4b61ba4b61ba4b61ba,
0x10ba6b22a27321210407107542515416401105a56542515413ba5a57544b33ba4a51657541650a95947543526323ba] 998 trivial (by decide +kernel)
private def b12x6 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff007f803ff00ffc01fe007f801fe00ffc03ff007f803ff007f801fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e12x6 : NoFit 12 b12x6 :=
  closeBox [b12x1,b12x3,b12x4,b12x5] [
0x182701035155464171008d80382607f80582507f80482417f8101ba154132110] 17 ⟨e12x1,e12x3,e12x4,e12x5,trivial⟩ (by decide +kernel)
theorem shape12 : NoFit 12 (roots[12]?.getD 0) := e12x6
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b13x0 : Nat := 0xffc03ff00ffc6fff00ffe03c900bfc02ff007fa3bff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x0 : NoFit 13 b13x0 :=
  closeBox [] [
0x10ba7a547225215112171012107f8050327736532527321711211507102b74722b74a547225273252131012107f8044a52524a52524a52524a547225217280647207f80729717f81517f81749517f80f17f8104a57ba1a917f820,
0x115045205273212007f8080534b347233212107f80715031007f80246107f80417629617f8143b707265217203235207f80805333247313247207f8074736b70a273207265217280603235207f8080a373201069109171008d803,
0x17107ba3a95964a52532521516607101517101510b355373212107f80425207f80807f80517601069106171008d80306071015107f8050907100ba3a93b729717659066007280017646126006051007f801032772652532121652,
0x11210a57ba5a54b32a32527321211504a52532521504a525207f8082521324a52531504a51504a51504a525215071008d80307f8040a27320726521728060537320327533324b34723323b747217280607f8070a5252532151660,
0x117280603277213207f80705373247325313225313225207f80829717f81517f8172536a501069109171008d8030a273212103235207f8080534b347233212107f8074713b74713b74713b74713b74710217321211504a5253532,
0x108d80303252132071052107f8040217102b353232107f8052b33b75732b35322b353225325253225313225313225207f8083b70ba6b74a547325309273218d8094732532b74732534732534732534732534736b7052732052672,
0x12914611764615101210927527321200923320327923a93b77a57ba1a94a525309263218d80925307f80b07656029617f81407f80112009262111007f80207f8051728060537323b725347213225347213207f807091621020710,
0x11987a54955547ba7a57ba5a505273209233209669409269806171064028648407281817646128648428648464007f80c0327923a97a52537ba1a94a515425309263218d80934007f80e25307f80b28609239817f81a661210176,
0x14b37ba1b94b318f8222a74722a71ba2b21b917f82335307f81149717f8150b27ba1b91a959869777273277273257207f81647273209071012117280601079071073212107f80807f80707f80507f8040843987a54953945547ba,
0x15ba2b35ba2b35ba6a92b75ba2b71ba2b76720ba2b74b51ba4b56530ba4b50957976b53957ba7a97b76974b37ba3b74b33ba3b74a54b31ba1b74b31b917f82209555317f81017f80f0ba2b70a87985975ba7a92b35ba0ba3a8798,
0x10ba4b50a87983953ba7a94b33ba0ba5a87982b37ba1b92b318f8234a52524a51ba4b21b917f82257307f81629517f80f0b27ba1b91a939869575273275273235207f81125273209071012117280607f8080987a87985ba7a92b3,
0x11a87981b917f8231b917f8221728060987a87983ba7a94b33ba4b33ba4b33ba6a94b53ba4b51ba4b56520ba4b52b71ba2b76730ba2b70977956a97b52b37ba5b52b35ba2a75b52b31ba1b52b31b917f82309737317f81717f815,
0x10ba5b95a95986960a93916a93ba0a93916a95ba0987907987961b917f82217f82366107f8120b95982b76965767617107ba1a959869657676171056107f81371008d8030907107981921317320926a95ba0926a93ba0327926ba,
0x107f81348464107f80c0946964b56943547415607107ba1a939829669435474171034107f80e24171008d80307f8050a96916a93ba0a96916a95ba0917986916ba1b91a87982916ba1b91a87982916ba1a87981b917f82217f823,
0x16916ba1b91a87984916ba1b91a87984916ba1a87981b917f82317f8220ba3b93a93986940946960967942901b95966607ba1a859628648466059628666007f8120a95916a95ba0a95916a93ba0986967941b917f82317f822560,
0x101069109171008d8030a96916a95ba0a96916a93ba091798] 813 trivial (by decide +kernel)
private def b13x1 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffe02ff007f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x1 : NoFit 13 b13x1 :=
  closeBox [] [
0x173206071012117280606071012107f80707f8045840403101427324602404841422322a353224112106071008d8032414a402171024011024146024068407f80c17f80d69607f81217f8147981a917281e17f82017f81f07f808,
0x180707f8045840407101427324602404841631427321427321420327a373212107f8072414a406051024011024124068407f80c17f80d2a606051024106071008d8030a071008066007280002131053148031007f802652154252,
0x17982a67967983960a373232151053224112106071008d8030987961636324611217107983961634611214603102961634611214601102961634614602961634612961634612961637320807102421211728060327a373212107f,
0x17981a63960735321211104734606a71766a71760b56527323213102b353212166011046069607f81217f8142967982a77ba1a97987ba1a97987ba1a97987ba1a90ba5a23326a31326a37ba0b75a73765ba1a82b72a67963761ba,
0x179679839679819609646007f81229646029646029679808d81b07280007f8010a53a96524903ba3a96b55a56527101543213407106527323215312106522322210ba6b33a35ba6b323207f80753212111007f8020767961767ba,
0x17ba2b31b92b34b27320217321216101211728060ba3a92b35323215ba2b353207f80707f80a0323215204b323222171012113207f80b17f8231b917f822032673263532121560310796376473532121560110798796176460798,
0x17100ba3b97a93985a80a828059817f8194ba6a91ba0a87ba7b91a87986966ba1b91a87982966ba1b91a97982960b37323214603101b979829646007f8127982961b92964602964602964607982961b90326b30b373218d8090a9,
0x17321215906a93a359071073212171073212161073212107f80417281e07f80717f82001032159028046071012128051053212128051029649028079808d81b0728000a35a9598396760710296121660710296732321460532121,
0x14805903980807103986801a828017f81a4906101211728060b37322a37321211104902801b91a87981b97981b97ba0a35a46413217105ba6b37323217323215100a85ba3986b36803b91a86984b31a36ba6a93a35906106a93a3,
0x17527323217107ba4b53b37323213b31b273218d8092b30323215207104b35b22321212b313207f80b7ba1a90a87a57520ba5a57527323527324a535217f80f4a52524a52527320ba3b96a95ba3b90b94ba6a93ba17f8231a9398,
0x171052148031007f80207f80473206051024158408464101074168407f80c17f80d06071008d80306071012107f80417280669607f81217f8142967981a917281e17f82017f81f07f8070907105983216905321217100ba6b30b5,
0x11a97987ba1a90ba3a25327ba6a33a21327ba6a33a27ba0627327965627987967983960987961627324613106961627324612314601106961627324606961627322961627321627322a61620607101310a0710080660072800080,
0x181609839646209646007f81229646029646029679808d81b47273212007f80112002071073243162142033202171052053233107f80b21062111007f8021728060767a76961764727ba3a72964727982a74727ba1a97982a77ba,
0x11a92b74a51ba1a94a525208455435324161039848455415164115435307f81173224161077273213112061077273213112061077273213112061047273213112061013102151007f80447273212047273212047273212047207f,
0x181a2b27ba1a90b97ba7a93986a95a83ba17f82008059817f81907f80b17f8231b917f82209679056071062128051029649028079808d81b0b77ba1a90987a87982b71976a95ba0b74725ba2b71b917f82217f8201970b74b33ba,
0x166016217f8142967981b90b33320b37327b25327ba3a92b33b26ba5b93a93980b31437325211406104842411211106842412807986843b21207ba1a97983b27ba1a969802053233162128051001068071012107f80407281817f,
0x179819779819717f81509779839777273257207f8164727320ba3b97a93985a808059817f8194ba6a91ba0965626211605102212801205102962801205107982962801201b97982962801201b97982962801b9798296032721310,
0x148031048079808d81b21062111007f8021728060a97ba3a97982b34ba3a90723b76725ba2b74ba17f8201ba2b71ba2b71ba2b76720b37ba3a92b73a71976725ba4a87982b71976721ba7982b71976721ba7982b7197472798197,
0x18220a97987ba1a94a23ba1a917f81f02131046256079679879679839679839609646007f81246029646029679808d81b07f8011200207a26216ba1a93b25ba1a90927217ba3a25ba0216a217281e17f820492032731310732721,
0x15321206102a25321211202a24ba6a91ba0a87ba7b91a87986966ba1b91a87982966ba1b91a979829602131046007f8127981b92964602964602964607982961b90b27ba1a90a87986a23321b96a95b23ba17f82017f8231b917f,
0x10a27ba1a95a217f81f6b27320b27ba1a90207b23a27321202a27ba0a27321207ba7a96b26a27321203ba6a27321202a27321202a217281e2a217f8200a97987ba1a94a217f81f02133151049028079808d81b7321200a8798592,
0x10323a25ba6b21ba] 1157 trivial (by decide +kernel)
private def b13x2 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc02ff007f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x2 : NoFit 13 b13x2 :=
  closeBox [b13x0,b13x1] [
0x12a74722a74722a74722a747225217280625207f80849517f80f17f81029717f81517f8174ba0a97987ba1a917f8202a73ba1a917f81f09859131079859169011079859109839151069011069011007f80469079808d81b17f81d,
0x125313225207f8082536b50a273207265217280603257207f8070a373201069109171008d8030ba7a74b567347225273217112171012107f8040327736532527321511211707104b54722527322a74b547225232151012107f805,
0x18040907100ba5a95b549515439064007280015424144004031007f80203259267233212167217027207273212007f8070732b325253212107f80817051007f80124107f80515449417f80d5b505267215203257207f807073532,
0x10a27320526721728060737320324a33735322a75b547225217280607f8080a74723321716407107ba5a92a73944734721716407101717101710b337373212107f80547207f80707f80415401069104171008d80304071017107f,
0x103257207f8070732b325253212107f8082515b52515b52515b52515b52510217321214733321210a77ba3a72b34a34727321211702a74734721702a747207f8074721322a74731702a71702a71702a747217071008d80307f805,
0x147207f8075b50ba6a76b547325309273218d8092a74732534732534732534732534732534732536b507275233207265217280607375333247313247313247207f80749517f80f17f8104736a701069109171008d8030a2732121,
0x180d07f80212009262111007f80107f8041728060527325b547325213247325213207f80809162102071008d80303232152071032107f8050217104b333252107f8044b35b53534b33325b54b3253332473472332473132473132,
0x10327925a97a74737ba1a92a717647309263218d80956007f81347307f80a48409259817f8196414101544912411542413101210927727321200925320327925a97a75b57ba1a92a747309263218d80947307f80a05434049417f,
0x107f8124612964612967981a917281e17f82017f81f07f80482507f8058240865987a72975963767ba1987a72973767ba7a77ba3a707273209253209469609269804171066028648407281815446028648428648428666007f812,
0x129646129646171008d80307f8080766a71a67961764617982a73964617ba1a92964617982967ba1a97987ba1a97987ba1a90a27321217ba3a20ba5a23326a313207f8086a37ba0617107965617987967983964610a57a9798796,
0x113112063212003212107f80709839679808d81b71046113146129646129646171029646113107f80a13101052073243162142031003173272151032007f80223262113207f80b09839676171056171029656109879676107f812,
0x14616ba1b91a86982966ba1b91a86ba1a817f8207981b94b31b917f82209839646101076179607f81246129646129679808d81b0b97ba5a93964b36327611311207103ba1a9598396632661131120710632661131120710632461,
0x156112129646171029673246112171073212171073212107f8070ba3b97a93985a80a87987ba2b96a92a859817f8194ba6a91ba0ba1a90327217961325611b97986964b32a31326ba1b91a87982964b32a34616ba1b91a8698296,
0x107f81217f81429679808d81b07f80801059171039859168171019859168171008d8030323a25ba6b21ba6b273209839676171056171029656109879676107f812296461296461710121172806076672162761710296176472732,
0x171076113102159136162133207f80b02159136162153207f80a07f80758406164108434071079868459118136154114036154124036154146024029668436154146024068454146024068454146024068407f80c17f80d460696,
0x10a52a30a15100615217524b50a16ba18d8211544b52b74b52b74b52b76730a56a717f8150a16100107a17ba5a979839617646007280057307f81607f8014b50a15ba17f82217281e17f82017f81f4b5154652154252732121041,
0x180717f8200a97987ba1a90a17107ba1a17107ba1a14ba17f8203ba1a917f81f0617413107965846612413107987964846617987967983960317323213106610b37ba3a95a84b33ba1a95a84b53ba4b51ba4b51ba4a50b57ba1a9,
0x11b17ba1a90ba5a53527ba4a50a87a57520323527327ba7a94a515217f80f17281e2524a52524a52527321210a37a91a879869148113171063249113112071063249112071013102169162133207f80b02169162153207f80a07f,
0x181b2b76720b37ba3a92b71976725ba2a94a87982b72a71976721ba7982b71976727982a71974721ba7982b72a719779819779819747117f81509779839777273257207f81623207f8075321210327b31310326216b313207f80b,
0x13964610537326722b74b50a16ba18d8214722b74b52b74b52b74b56530542534a517f80f2b70a13ba17f8232415842415842415842410417a13615411216842a154168454168407f80c69607f81217281e17f81f17f82079808d,
0x10217107321210b27ba1a92a70a87981974725ba6a92b75ba2b71ba2b71ba0a27ba1a917f81f17f8200327b37ba3a92b75ba2b71ba2b71ba2a70b77ba1a80a74a3062796562798396461798] 1123 ⟨e13x0,e13x1,trivial⟩ (by decide +kernel)
private def b13x3 : Nat := 0xffc03ff00ffc6fff00ffc03c900bfc03ff807f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x3 : NoFit 13 b13x3 :=
  closeBox [] [
0x147273204071012117280604071012107f80807f8053860317102401101627324602861624324a333246112104031008d8032a606051024011046146068607f81217f81469407f80c17f80d7981a917281e17f81f17f82007f807,
0x107f8053860607403101431627324602864941431627321627321620327a373212107f8084612a604031046011046146068607f81217f8144a404031046104071008d8030a071008064007280002151033128051007f801672176,
0x11ba7984a47947985940a373252131033246112104071008d8030987941432417107985941432411212405104941432411212401104941432412404941432414941432414941437320807104621211728060327a373212107f808,
0x17ba7981a45940533321211102532406a51546a51540b76727325215104b333212164011024069407f80c17f80d4947984a57ba1a97987ba1a97987ba1a97987ba1a90ba3a25326a31326a37ba0b53a55543ba1a84b54a4794554,
0x179879479859479819409424007f80c49424049424049479808d81b07280007f8020a75a96722905ba5a96b73a76727101765215607106727325213314106724324210ba6b35a33ba6b343207f80833212111007f801054794154,
0x10a97ba4b31b94b32b27320217321216101211728060ba5a94b33325213ba4b333207f80807f80b0325213202b343242171012113207f80a17f8221b917f823032653443332121340510794554253332121340110798794154240,
0x11217100ba5b97a95983a80a848039817f81a2ba6a91ba0a87ba7b91a87986946ba1b91a87984946ba1b91a97984940b37325212405101b979849424007f80c7984941b94942404942404942407984941b90326b30b373218d809,
0x15a37321213906a95a339071073212171073212161073212107f80517281e07f80817f81f01052139048024071012148031033212148031049429048079808d81b0728000a33a9398594740710494121640710494732521240332,
0x18221a95982803905980807105986801a848017f8192906101211728060b37324a37321211102904801b91a87981b97981b97ba0943407107a97a37325217325213100a83ba5986b36805b91a86982b31a36ba6a95a33906106a9,
0x10b55956533b27325213907105b36537325215b31b273218d8094b30325213207102b33b24321214b313207f80a7ba1a90a87a77720ba3a77727325727322a757217f8152a74722a74727320ba5b96a93ba5b90b92ba6a95ba17f,
0x108071032128051007f80107f80573204031046138608666101076168607f81217f81404071008d80304071012107f80517280669407f80c17f80d4947981a917281e17f81f17f82007f8080907103985216903321217100ba6b3,
0x14a57ba1a97987ba1a90ba5a23327ba6a35a21327ba6a35a27ba0427327943427987947985940987941422415106941427322414312401106941427322406941427324941427321427324a41420407101310a0710080640072800,
0x125207f81109859424209424007f80c49424049424049479808d81b25273212007f80212002071073223162122053202171032033253107f80a41062111007f8011728060547a56941542527ba5a54942527984a52527ba1a9798,
0x12b35ba1a92a74b51ba1a92a747208637657346161059828637617166117657307f81673246161075273213112061075273213112061075273213112061025273213112061013102131007f805732252120252732120252732120,
0x107281817f8194b27ba1a90b97ba7a95986a93a85ba17f81f08039817f81a07f80a17f8221b917f82309479034071062131049429048079808d81b0b57ba1a90987a87984b51956a93ba0b52523ba4b51b917f82317f81f1950b5,
0x149403272151064014217f80d4947981b90b35320b37327b23327ba5a94b36ba3b95a95980b31637323211606102864611211106864614807986865b21207ba1a97985b27ba1a969803212053162148031001068071012107f805,
0x119525279819579819579819517f80f09579859575273235207f8112527320ba5b97a95983a808039817f81a2ba6a91ba0943426211403104214801203104944801203107984944801201b97984944801201b97984944801b9798,
0x103273151073272128051028079808d81b41062111007f8011728060a97983ba4b32ba5a90525b56523ba4b52ba17f81f1ba4b51ba4b51ba4b56520b37ba5a94b55a51956523ba2a87984b51956521ba7984b51956521ba7984b5,
0x181f17f8221b917f8230a97987ba1a92a25ba1a917f82002151024234079479879479859479859409424007f80c24049424049479808d81b07f8021200207a26216ba1a95b23ba1a90927217ba5a23ba0216a217281e17f81f292,
0x11200a87983923321206104a23321211204a22ba6a91ba0a87ba7b91a87986946ba1b91a87984946ba1b91a979849402151024007f80c7981b94942404942404942407984941b90b27ba1a90a87986a25325201b96a93b25ba17f,
0x15a23ba6b21ba0a27ba1a93a217f8206b27320b27ba1a90207b25a27321204a27ba0a27321207ba7a96b26a27321205ba6a27321204a27321204a217281e4a217f81f0a97987ba1a92a217f82002153131029048079808d81b732,
0x1032] 1153 trivial (by decide +kernel)
private def b13x4 : Nat := 0xffc03ff00ffc6fff80bfc03c900ffe03ff807f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x4 : NoFit 13 b13x4 :=
  closeBox [] [
0x106138617f81407f8023810a65866607107ba3a979838071038071009868007280028003253162133203173233162153233107f80b01072173232107f80832131048058132131048058121028011007f80207f8057981a917281e,
0x122051023262128012013207f80b0717815107986a72803a97987ba3a95ba17f82204253201072173252107f80733104222013207f80b51038128051038128051038128051038124051024058417f80d07f80868607f81207f813,
0x173252107f80733112151028038133151028038151007f80168407f80c0325213b34a37323811217ba1a97982b32523817ba1a97986b57ba1a96ba18d82117f8230807104611311a180908071046113107f80a020710732431621,
0x181117f8101541b44943840207323313215103812805101a87982801103ba1a97984b52403ba1a94b51543ba4b51540ba1a92a74b51545736530527547533544a517f80f17f81007f80e0107807986801102404800317b35320b3,
0x117f82223202171079878112107f8075321210717815107986a72807ba3a97987ba3a95a83ba0847545b43845543ba6984b53841541a96984b43ba1a94b51b43ba4b51540543530547537321215b47542b355325263212125207f,
0x155373212107f80407f80525207f80807f81117f80f17f81017f81517f8172a77ba0803100a65860803104610325a27327ba3a95a85a23ba0b27320807107983814613211948060a27321217ba1a92b26ba18d82117f8230ba4b2,
0x12a72b35734725322a72b34722521322b313105333207f80b2710b37324a355373212071008d8030533321507104b54732532521711507102a717171017171017107f8040217321517104b54732532521511707101517101510b3,
0x107f80c17f80d47207f80707f8045b505267255203257207f80707353225313225207f8082536b50735323536524323b52756521324732534a54722523b50a273207265217280603257207f8070207105326711312b3773472532,
0x17984721a96a77ba7b515407f80e1540547406101b575417124154071017104071012107f8056545b56545b56545b56545b56545b56545b56545b56540845980a93984845b939848417f8190a373204031012117280615407f80e,
0x17320324a33735322a75b547225217280607f8080984840984845543a95b56ba5b93a93980847987841a979807638668415439838668407281817f81a17f8190322535722526a77b53544722527ba7b56841547984841a97981a9,
0x11517ba1a96987b54841547ba1a96987b54841541a96984841a96987ba1a92a75b51547ba5b54841544841540b51542513415106ba1a93985b548415424148417f80d07281817f81917f81a07f8050a2732052672172806272073,
0x168177172133206f80b4721324a313107353207f80a47207f80727109868119868171008d8030763867982a77ba3a95b93980545847987b57ba3a95980107811a97987ba1a97980517107981512416801707101a96986a77b5154,
0x118d8092a74732534732532a74732534732534732536b50735322534722521324a54722523b507265217203235207f80805333247313247207f80707f81117f80f17f8104736a70734324a23321210321207102b31310ba7a7472,
0x113207f80802151033262132051001072152031015435333252007f80102152071032107f8054b33215b53533324b33325b547325347233247313247207f8075b50ba7a76b54732530526b54733531b25a23725522b5372552732,
0x15b93a93980545847987b57ba3a95980327827ba1a97980727323215106a74a22401107ba5b548415424048415405434048417f80d07281817f81917f81a07f80212002153111007f80147307f80a07f8041720527325b5473252,
0x10984845543a95b56ba5b93a93980985840827841a979801078056038668428007281817f81917f81a0b555425134107f80e41007f8051542411542413101210322734a75a23725320527727321200731324a23727ba3a96a76ba,
0x10983966863761a95987a72863767ba7a73767ba7a77ba3a7072732121] 884 trivial (by decide +kernel)
private def b13x5 : Nat := 0xffc03ff00ffc6eff00ffe03c900ffe03ff807f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x5 : NoFit 13 b13x5 :=
  closeBox [] [
0x104158417f80d07f8015810a43846407107ba5a979858071058071009868007280048003233162153203173253162133253107f80a01072173252107f80752151028038152151028038141048011007f80107f8047981a917281e,
0x162131043262148012013207f80a0517813107986a54805a97987ba5a93ba17f82306233201072173232107f80853106242013207f80a31058148031058148031058148031058146031046038617f81407f80768407f80c07f80e,
0x10b373232107f80853112131048058153131048058131007f80268607f8120323215b32a37325811217ba1a97984b34725817ba1a97986b77ba1a96ba18d82117f8220807102411311a180908071024113107f80b020410732231,
0x11761b62965860207325315213105814803101a87984801105ba1a97982b74605ba1a92b71765ba2b71760ba1a92b74a56733533325ba2b71766730727767735762a717f81517f81707f8130107807986801104602800317b3332,
0x102171079878112107f8083321210517813107986a54807ba5a97987ba5a93a85ba0867763b65863765ba6982b75861761a96982b65ba1a92b71b65ba2b71760765730767737321213b67764b337347263212147207f81617f817,
0x107f80507f80447207f80707f81617f81517f81717f80f17f8104a57ba0805100a43840805102410323a27327ba5a93a83a25ba0b27320807107985812415211948060a27321217ba1a94b26ba18d82117f8220ba2b217f823432,
0x14a54b34722521324b313107353207f80a4510b37322a355373212071008d8030217321517106a54732532521511707104a515171015171015107f8050507533321711507102b74a54734721711507101717101710b3553732121,
0x107f8053b70726526b737203235207f8080533324a547325213247207f8074736b70533324754736723322532521324734722a75b74750a273207265217280645203235207f8080107717516214b37533324a54b3353472252332,
0x11760607657606106ba1a677646115136071015106071012107f8046763b76763b76763b76763b76763b76763b76763b76760863980a95982863b959828617f81a0a373206051012117280617607f81307f81217f81425207f808,
0x13323b747217280607f8070982863765a93b76ba3b95a95980857987861a97980ba5a93b71763b959868607281817f8190527326a54733527ba7b75766a54727ba7b76861767982861a97981a97982521a96a57ba7b717607f813,
0x17ba1a96987b72861761a96982861a96987ba1a93b71764a57ba3b72861762861760b71764715613106ba1a959828617646128617f81407281817f81a17f81907f8040a27320726521728064520537320327533324a54b3472252,
0x11322a313105333207f80b25207f80845109868119868171008d8030545847984a57ba5a93b95980763867987b77ba5a93980107811a97987ba1a97980717107981714616801507101a96987b71766a51717ba1a96987b7286176,
0x12534732534736b70536326721324732522a74725b705267215203257207f80707353225313225207f80807f81617f81517f8172536a50532322a25321210321207104b31310617765326615517212b357353206f80a2524a5252,
0x162152031001072132051017657353232007f80202132071052107f8042b35213b75735322b353225325253225313225207f8083b70ba6b77a54732530ba6a55732531b23a23725524b737273218d8092b74732534a5473253473,
0x16a57ba5a93980327827ba1a97980527325213106a52a24601107ba3b728617646028617607656028617f81407281817f81a17f81907f80112002133111007f80225307f80b07f8051520537323b725347213207f807021310532,
0x13860827861a979807618679868648007281817f81a17f8190b737647156107f81321007f8041764611764615101210537327ba3b72a53a26725523320727527321200531322a25527ba5a96a56ba3b95a95980526727527987b7,
0x10985946845541a93987a54845547ba7a55547ba7a57ba5a50527321210982863765a93b76ba3b95a9598098] 895 trivial (by decide +kernel)
private def b13x6 : Nat := 0xffc03ff00ffc6fff00ffc03c900ffc03ff807f86fff00ffc01c800ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc6dfe007f803c9007f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x6 : NoFit 13 b13x6 :=
  closeBox [b13x3,b13x4,b13x5] [
0x14942417984947ba1a97987ba1a97987ba1a90a27321217ba5a20ba3a25326a313207f8076a37ba0417107943417987947985942410a77a979879407f80c2414942414947981a917281e17f81f17f82007f80582407f80417f81d,
0x171049424113107f80b13102071073223162122051003173272131052007f80143262113207f80a09859474171034171049434109879474107f80c49424149424171008d80307f8070546a51a47941542417984a55942417ba1a9,
0x124101074179407f80c24149424149479808d81b0b97ba3a95942b36327411311207105ba1a939859463264113112071063264113112071063224113112063212003212107f80809859479808d81b710241131241494241494241,
0x13a80a87987ba4b96a94a839817f81a2ba6a91ba0ba1a90327217941323411b97986942b34a31326ba1b91a87984942b34a32416ba1b91a86984942416ba1b91a86984946ba1b91a86ba1a817f81f7981b92b31b917f823098594,
0x108d8030325a23ba6b21ba6b273209859474171034171049434109879474107f80c49424149424171012117280605465214274171049415425273234112149424171049473224112171073212171073212107f8080ba5b97a9598,
0x109869439136154134061079869419136154156036154124049436154146024068636146024068636146024068636146068607f81217f81424069407f80c17f80d49479808d81b07f807010391710598391681710198391681710,
0x117f80f0a16100107a17ba3a979859415424007280035307f81107f8022b70a13ba17f82317281e17f81f17f8202b717667217647273212106171074113102139154162153207f80a02139154162133207f80b07f808386041661,
0x18200416616415107983867944616417982867947985940865616410b37ba5a93a82b35ba1a93a82b75ba2b71ba2b71ba2a70b77ba1a90a74a30a13100413217722b74b50a16ba18d8211762b74b54722b74b52b74b56530a76a5,
0x117281e4722a74722a74727321210a37a91a879869128113171063229113112071063229112071013102169162153207f80a02169162133207f80b07f80817f81f0a97987ba1a90a17107ba1a17107ba1a12ba17f81f5ba1a917f,
0x17984b51956527984a51952521ba7984b54a519579819579819525117f80f09579859575273235207f81143207f8083321210327b31310214326b313207f80a1b17ba1a90ba3a77ba0a87a77720325727327ba7a92a717217f815,
0x13864613864613864610a97986867a56527327a13615411214602401106864a136146024068636146068607f81224069407f80c17281e17f82017f81f79808d81b4b56520b37ba5a94b51956523ba4a92a87984b54a51956521ba,
0x11ba0a27ba1a917f82017f81f0327b37ba5a94b53ba4b51ba4b51ba4a50b57ba1a80a52a30427943427985942417985942410737322522b74b50a16ba18d8212b74b54732b74b52b76730764732a717f8154b50a15ba17f822461,
0x10807a87982b66a67617105ba1a96a676171076171056107f81346171008d8030a373212171073212107f80507f80407f80807f80717281e17f82017f81f0217107321210b27ba1a94a50a87981952523ba6a94b53ba4b51ba4b5,
0x112134071015425363212134071015425334015425315407f8110a373218d80907657373246152132053213107f80a05435373252133207f80b34007f80e4a60ba7b97ba7a95982805982806a959828659828619828666107f812,
0x14803982963864944801981864801a817f8190a454017f80d09828648419848464007f80c0a67a55543a32535323405542533406101541213406105321212535321542531542530a67a36326611217407107a61547a3253632661,
0x180a56007f8132a40ba7b97ba7a93984803984806a93984846a939848419848464107f80c0807a87984b46a47417103ba1a96a474171074171034107f80e24171008d80307f8050a37321210984840b97983864807ba1a8798386,
0x16101761215606103321214733321764731764730a47a36326411217107a47a363264112156071017647363212156071017647356017647317607f8160a373218d80905435373224132152033213107f80b0a43a373232153207f,
0x133207f80b0a37321a112073212071008d8030a37321210982860b97985842807ba1a87985842805982964945842801981842801a817f81a0a636017f81409848428619828666007f8120a47a33325a7376473332560376473560,
0x10a37ba1a87982b76a77727325ba1a96a777273257207f8167320a96a26a93980a96a26a95980a27ba1a86982a36a27ba1b91a86982a27ba1b91a82a27ba1a817f81917f81a1728060107a11207101310a162153207f80a0a1621,
0x15980a96a26a93980a27ba1a86984a36a27ba1b91a86984a27ba1b91a84a27ba1a817f81a17f81917280607f8080a27a93a26a93980a27a93a26a95980a87a74a37ba1a817f81917f81a2b76720985a86a71725ba1a96a717f815,
0x12b75a74b56732b75a76730a56a717f8150a27a95a26a95980a27a95a26a93980a77a52a37ba1a817f81a17f81957307f8164b56520733a76a517f80f0a56a74b56a55737527323ba1a92a76a575273235207f8117320a96a26a9,
0x124108161008d80368007280058417f80d7987ba1a97987ba1a97987ba1a97987ba1a982617f8208250ba5a23327ba6a35a21327ba5a20ba3a25326a313207f8076a37ba0a27320326a21728060a27ba1a87983b74b53a56731b9,
0x16843b25811416213b25816213b20b353212107f80807f80508161068011008d80368407f80c0b26320207101517215322b33b25322521728066b305323225213218d8095b517f8100412102401100217b2142721510381280510,
0x180e6b51540b21210b31310617212965863321816616216b313207f80b07f8080326b36b21320327312b36325616212861b25616216865b23811616215b238162117280668607f8123810327313413316214844b31b2632341621,
0x10845546b51b44943845544943840326b36b213202158102058005234262111007f80107f8045b208051024158108071068112107f80407f8071728064841544841544841546b548415407f] 1351 ⟨e13x3,e13x4,e13x5,trivial⟩ (by decide +kernel)
private def b13x7 : Nat := 0xffc03ff00ffc03ff00ffc03ff00ffc03ff007f803ff00ffc01fe00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc01fe007f801fe00ffc01fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e13x7 : NoFit 13 b13x7 :=
  closeBox [b13x2,b13x6] [
0x182582417f81c1ba198132110] 7 ⟨e13x2,e13x6,trivial⟩ (by decide +kernel)
theorem shape13 : NoFit 13 (roots[13]?.getD 0) := e13x7
end TwelveBox.Fast

namespace TwelveBox.Fast
private def b14x0 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072002ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6cfe00bfc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x0 : NoFit 14 b14x0 :=
  closeBox [] [
0x14b51ba3a94b54a45542411ba4b54a45542411ba4a45542415542411a94a455424155424151007f8010873a74a47a92a71871a54a47a92b76b51a54a43ba7a95b51a52854a455417f8100a97a778718d81807f80417280c07f819,
0x13764a44605a63760107605762a617f81458707f8160873a75a03a917f81d07280004232114075448224212114075424214031007f8020a97a77872ba2b75875b52b75b52b74b52b71a70a47a669637666017658707f8164602a6,
0x17871763a04605ba1b94a92b76a75872961762a04605ba1b94a92b76a75871764b54601b92b75871764b51b92b74b51b92b74b52b717f8210a07a76b53a565418d80f0a97a74a435407f8110a45a917f81c1728150967a97a6396,
0x14a43541ba4b517f8232b76870107a06107a73874b54a44822421212b76a73874822424822520a07a97a74a475424212148224217f8063544b52b74b52b74b50ba5a47a04605105ba7a92b76a77871763a04605ba1b94a92b76a7,
0x124155424155424155424151007f80108555417f81007f80417280c1a808274202074271075474232175434275434217f8064822424822427540417541417101417101410a07100107a06ba3b70876b71a74b54a43541ba6b74b5,
0x12a05403a94a435407f81107f8160a83a917f81d07280004232114075448212114028575424224114031007f8020877a75870765605872a61760a97a669666007f81207f8161872854601a82a63a94a45542413a94a4554241554,
0x12854822427872854827871762857872857872851a86871760876851a878717603066007f81217f81407f81314307f80b4b51b90a45a917f81c0a05ba17f8220a03ba2b817f82317f8210107a03a565418d80f0a07103a94a4341,
0x14931532301532300a45a96a60417541432416307102ba4a47541432415a046023071055414324146023071014324146023031029646007f8120ba7a0460610782121610787285682121787285482242121787285482242121787,
0x17871766856822411214602305107871762854822421214602305107871762854824602307871762854931534602307872854931537872851a868717646007f81207f8131102304b54931531b94b54931532301b94b54931531b9,
0x11212424a43544b54822b81a868717607f81346007f8121212424820107a061012124217f80607f80b07f8091b90a45a917f81c2544b52b80a36a604324133071075449324146023071029646007f812085787176461082121510,
0x17104a43542414602303102964600a07107a91a81217a06107a91a86871764a43544822421213a04606101a87871764b52854a44821213a04606102b81a86871764a42421213a04606103542421214b54822b81a8687176460610,
0x14931432417a04602305103a92b81a82a64a47544931432411a02303a94a47544931432411a94a47544932411a94a43542412a05102300a47a91a87872a65764a43547872a64b52852b81a86871762a6042321754143482241321,
0x12855872855872855872854847540417541417101417101410a07100a77a45a96a75870107a06103a92b81a85876a34434826421412b86b54847543434a30a97a87871764a47543432417a04602305103a93a82a61764b54a4754,
0x108274208778475434278728548475448234278728548475434217f806482587285587285587] 754 trivial (by decide +kernel)
private def b14x1 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bbfc00fe00b9403ff007f801fe007fa02ff00ffdb5fe00ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x1 : NoFit 14 b14x1 :=
  closeBox [] [
0x10b86b57541434713304101ba5a96b82a77877761a54a34711ba5a92b82a778717607f81307f80e1544852301761a54a34715a92a73874715a92a73874711ba2a738747138747138747138747131007f80208538717f81a07f804,
0x117f82217f8210107a05a868718d8180a07105a92a75714a03705a92a758707f81907f80e0a55a917f81c07280005232148547225212117078747247117051007f8010547a43540433303544a31430307a369363007f809296460,
0x17546521216104857546521214857544722521214857544722524857541434857544857544851a56541430ba7a92a75876857544a314306063007f80917f80a07f80b17607f8132b81b90a73a917f81d0a03ba17f8230ba3b84b5,
0x107f80b1104602b82961861b92b82961864601b92b82961861b92961864601864600a03a73a66a308757647166023071078717647146023071078717647146023071018717647146023071049346023007f8090ba7a0230610485,
0x15ba6a63a056023071029649346023007f8092300857541432310857541436521212303104857541434722521214602304857541434722524857541432303104857541434602302961864854602961861a548565414323007f809,
0x11217a02306104721212a75874722522b84b51a56541432306101214722a75872522b84b51a565414307f80b23007f8091214722520107a061012147217f80607f81307f8121b90a73a917f81d4872b84b50a66a31430a37a0710,
0x16857541435874857544a32b84b51a54856541434a30717871764b51a52524715211a06607102a77871764714602307104934602300a07107a92a71a51217a07a92a75871a57541434722525a02306102b82a74b51a5485654143,
0x10a07100a07a93a76a43540107a06106a62762751717875762a60a97a57a03105a92a77875a54717a04603105a92b82a77872961764b51a54711a04605a92a77872961764711a92a77872964711a92a75874714a0310460054752,
0x158707f81907f80e08538717f81a05277275212117078775447265212105275465238748535477217078748527557212117078747207f80748547278717078717078717078717078717078717078717078717078717071008d803,
0x112147207f8070a73a917f81d4a131046031046007f81346007f8120a55a917f81c17007f80108575434131007f8020b51a57a17a97b85a86b56a11ba7a96b85a868718d8180a17a92a75a56a15a92a71a55a92a74a16715a92a7,
0x11211b97a92b85b51a568555465212108575407657272117071078717647272117046071078717647224172171024171024171024171024171024171024117280c2b81b92b81b92b80527b54727524a11511ba2b86b51ba17f823,
0x17ba7a94a30a17a61a56a113f81f4602964a66a96a61a56a96a61a56a96a61a54a113f82025265414323107f80b12107f8082b81b92b81b92b81b92b82964601b92b82961b92b80a63ba2b717f82317f8210a73a917f81d0b5652,
0x129606181b4602964602964602964602964602964602964601701a92a75872b84b51a565414323107f80b25212107f8084601704872b84b50765722527875722520ba5a30ba3a77a64a113f81f0ba3a60a17a95a56541436a1231,
0x106d81b17280c0a95a33a65a319980a07f8090a96a17a90a65a57a93a60a17a97a56541436a12317a94a30a17a61a56a114681f2521214602966a14606a92961a54606a92a75872961a56a92b82a74b51a54a113f820460296460,
0x17764b51a57726521211ba5a96a62764856726875762a60963767722525a92a77875722520a66a31432310857540a96a16a90a97a32a75a57a95a30a37a93a77a64a113f81f5872b84b50527a57756541b680f143493143296493,
0x10a77a93a76a43540517a53a05a93a05100a17a93b87876a6] 852 trivial (by decide +kernel)
private def b14x2 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bbfc00fe00f2403ff007f801fe007f803ff00ffc6dfe00ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x2 : NoFit 14 b14x2 :=
  closeBox [b14x1] [
0x12302b84a31ba5a92b82a73874711ba2b82a73874711ba2a738747138747138747138747131007f80217281507f8040545a41547a91a82a74b45ba7a93b81a82a74851ba7a91a82a738717f81a0a97a475418d80f07f81117f810,
0x10a93a77a35935432302a73a35430107303434a317f80a35407f80e0545a43a05a917f81c07280005272147225212117078747217051007f8010547a47544b41a43544ba3b84b43b84b42b84b41a40a77a354363014335407f80e,
0x14b46a47544931435a02303ba1b92a94b46a43544931434a02303ba1b92a94b46a43541432302b84b43541431b92b84b41b92b84b42ba1b92b84b417f8210107a05a868718d8180547a45a92a758707f8190a73a917f81d17280c,
0x15876b41ba2b817f8224b46540107a06107a45544722521212a72a44544722524722520107a06105a92a778747225212147217f8065872b84b42b84b42b80a07a93a76a47545437a02303ba7a94b46a47541435a02303ba1b92a9,
0x125212117078747225212147225212178747225217078747225217078747225217078747217078717078717078717078717078717071008d8030217722521214722524727870a07100107a06ba5b40b43b82a75876b41ba2b82a7,
0x117005131007f80217281507f8010b47a46a11ba6b85a878718d8180547a45a92a758707f8190a87873a76a43a917f81d17280c05212147225224112117071015124135407f80e054752772252121170787472252121170787472,
0x12a75872b80a97a77a47545433a94b46a47541434b419c82123107f80b07f80925212131046017607f8130a666017617f8142b81b92b81b92b80a73a67a43a95b46a47542b85b42b81ba17f82325212147207f8070a45a917f81c,
0x17544b41a18211b92b82961861b92b82961861b92961860b45432310a47541432521217a95b47a45542a31434722521212302a74b43a45544931434724a12301a92a76a46541432300547a47542521217a92a77876a44721702b8,
0x14b42b807058707f8194b41ba4a11707101517101517101517101517101517101517101517101517101514b46540a43a05100526721214726870726521210547a47542521215a92a75876a44721702b82a75872b80a42a77a66a4,
0x138717f81a0a07105a92a71a54a45715a92a758707f81907f8044544a415405277202177278757225212151078757212117f8062523544853544853544722524853544853544853544852757878241728151a50b46547ba5b42b8,
0x13215107874723211706607875a647217066007f8120a07107ba3b87875b55542522425713212b87874b56721712b878717656007f81307252107f80778712117078747212117078747212117078747217078717051007f801085,
0x182217f8211728150a36430875717107874716303101a77873a34716303101a73a31434712406303107874711a77873a34301a73a314324063054324063007f80904333007f80b24031007f8020a46a6087571321510787472171,
0x10a42a75a917f81c1728156ba5b50b85ba17f82217f82108538717f81a0a92a73a56a45a92a71a54a45a92a758707f8190b86b50a06ba3b85b52857a06ba3b80ba3b517f82317f8217870b86b50ba5b52a57a06ba5b50a05ba17f,
0x10b86b50a77a97ba2b95a93b90a77a96ba4b93a917f81d4b52853b85b52853b87870a57a97546b97b51b90a73a917f81d] 748 ⟨e14x1,trivial⟩ (by decide +kernel)
private def b14x3 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x3 : NoFit 14 b14x3 :=
  closeBox [] [
0x107f80b31007f8021b90877a85a917f81c4ba4b417f8210a83a917f81d4852b81a83874853874853874853874853874853874853874851a80826520a255202158212107f80717f80658707f81917f81a35407f81117f81007f816,
0x14a33437a91a82a65764a33437a91a82a61764a37a91a82a61437a91a87874854547b87874855b87872b80a07100307436a349354323003034307f80b07280008265208262117f80651007f8010936305430a353017f80a043330,
0x15a97a63766603873764826521214603871764825726522515213874826520a262117f80625147051007f8010a36430874a84a73a34a73873a36304a84a73a35436304a73a354363007f80931007f802387030710343460230576,
0x117f81d2ba2b717f8210a55a917f81c4b51a528555428555428555428555428555428555428555428558707f81917f81a1a50a07100a87a04602305104a73763a354346023054323003034307f80b0728000a9796376470660510,
0x12a61a57544822527a91761a52857542877b52857544b50a071007646058729637646006057607f81307280005268205262117f80608252107f80731007f8020966603760a636017f81407656007f81351007f8011b90547a53a9,
0x14857542520a071012171047212117f8062524853544853544853544853544853544853544853544853870546851a80107311212a65761a54a33435822521217a92a65761a54a33434822521217a92a65761a54a34822521217a9,
0x14811215546822522424813216820a262117f80608252107f80748131007f8020a66760542a52a45545a62a52a45545a62a52a46605a63762a46605a637666007f81251007f80158707f8195540a0710752121176485754752487,
0x12853827874820a071012171024212117f8062854825872855872855872855872855872855872855872851a817f81a0a07100a57a02303105a637646037646006057607f8130728000a36a77a3693543630543230554143252242,
0x181917f81a35407f8110b86b50a07ba5b56855545a02403106ba5b56855545a02403104a00a07ba3b83876855543a04706ba3b83872a43a047051007f8016ba2b85b53b80ba3b517f82317f8216853870a07101a8787782121787,
0x10765602a60965a97a77875a617666007f81251007f8010a73870855870877a738748225205232107f80807f81917f81a31007f8021728151a517f8100a73870855870826520a255202158207f80702135212107f80817f80607f,
0x15a92b76a77871764601b94a92b71761a52852a04605ba1b94a96a75872961761a52854602b71761a54604ba6a75871761b92b70a03ba17f8232b717f8210a73a917f81d0a07a768718d81817f81a0a55a917f81c07f819072800,
0x17a03307104602300107a07a97a73874822521a565414307f80b23007f8096101216101216101216101216101214822520877a73875822520107a061012107f80817f80607f81307f8124b50107a07107ba7a96a77872857a05ba,
0x17542857542857542857542857542857542854752b77870a07100855870a73870b73760a77764617a06601107a71862761a54616605a92a618617f8142a60a77a03107a76871764600877a73874822526a01a52856541434a30a3,
0x107f8020a77877a66606ba3a91a77875a66961766606ba5a60877b778737656007f8131b90b55543b92a92a56a43a06ba5a917f81c6ba5b50b76b51ba17f82251007f80107f8195540b74b50b77876ba3b77876ba3b717f8214b5,
0x10a45a96a75870b76b50a07ba2a57a06ba5b50a05ba17f82217f8210a36430a05a77875b53a34302b75a77873a34931432406301a73a354324063007f80904333007f80b240310] 797 trivial (by decide +kernel)
private def b14x4 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6dfe80ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x4 : NoFit 14 b14x4 :=
  closeBox [] [
0x181051007f80107f80417280c1a817f81a0a45540853540a23820a455425207f8080a47543a31432526313215a63767543a314348263166071017614363132146071048232171032158207f80707f81117f81058707f81907f816,
0x14b40a05ba17f8224b417f8210a45a917f81c0a07a465418d80f17f8100a83a917f81d07f8110728000433304a30933a91a87a47543a314363007f80931007f8020a455408535402158208252107f80705232107f80807f81117f,
0x17a45543524820107a061012107f80717f80607f80b07f8092b80107a02307a91a83874854b46a47541435a02301b92a91a84854b43541434a02302ba1b92a91a84856a43544931432301a84854b41432302ba1a86a43541431b9,
0x16303a94a315317f80a4a30a47a05107a46541432300107a07a91a87874854826a01a86871762a60a47a07307104600a07a91a87a45542521214821a868717607f81346007f812610121610121610121610121610121252482054,
0x12b85b41ba2b817f82315107f81117f8100a47547a31437313a07a97a47544931436313a97a475414363114323171008d80307f8010a83a917f81d0a07100853540a45540b45430a47432317a06301107a91a87a41534432315a0,
0x11b97a91a81872a64856a43546a91a84854b44a11512ba1b96a91a84856a43544a11511a84854b44a11512ba1b92a91a84856a43541a84854b42ba1b93a91a86a43544b40a36a15ba17f82217f8210a77a43a95874855b46a4354,
0x12521517311217107a45542523313214822521213513314a317f80a07280005131007f80207f8090a93a87871764857a43544605107a91a87872a61764854b44a43541514605102ba1b97a91a81872a61764854b44a44a11512ba,
0x10a87a92a77877824a13217a96b81a87877824a12313216b81a87877824a13212b81a87877822b86822b86822b86822b83876822b86822b838768212007f8070547a47547a97a45547a455425212107f80807e80b0a97a4554143,
0x17107a97a44a11512a06100a13107a91a87871764853a46541434a11514607a91a83872a61764854b47a46541434a11514602b81872a61764854b47a46541434a11512b81a81874854b44a11514602b81a82a67a4654143082121,
0x15a06ba3a917f81d6ba3b80b46b81ba17f82331007f80207f80407f8113870b42b80b47546ba5b47546ba5b417f8212b87874857874857874857874857874857874854b42847540a43a05100a45540853540a97a45432310a42a0,
0x10a03ba17f82317f8210a66760a03a47545a63a47542605a61761a44706605a637647066007f81207656007f81347051007f8010a47a36306ba5a93b84a81a47543a36931436306ba3a30547b475454333007f80b1b90b47543a4,
0x151007f80117280c07f81907f80407f8110a97a76a43540b46b80a93a43546b97b84b41b90a17106ba1b84a87a16ba5a917f81c0a17106ba1b84a87a16ba3a917f81d6ba3b80b43ba17f82317f8210b46b80a07ba4a87a06ba3b8,
0x180817f8060a07a768718d81817f81a0a07a465418d80f17f8101728150936303a97a475414363014304333007f80b31007f8020a45540a455465205175425118d80f04262117f8060a738748252107f80705232107f80817f810,
0x15870767b77b40b47546ba5b47546ba2b75b417f8212b74b42b74b47540a07a77877b70873b74b417f8214b42b74b42b77870a45540a73870547a45544822526a73874822520a07106a73875822421215822420107a071012107f,
0x11430a45540a738708265212108212007f8070a73877a455448225212107f8080a47a768718d81817f81a15117f81003161008d80314323107f80b07280007f8190a455435164131007f80207f80117281517280c0547a45a96a7,
0x13a05100a46a75870a07a97a74a17100a37a77a46a77871764601764601760a45540a73870826521210a73877a475448225212148212007f8070a37a768718d81817f81a15117f81014323031046017646017646007f813143230,
0x13540873b77870603764602a60a17ba7a77871765b42b76a778717666007f8121728157101517101517101517101517101517101517101517104b41517102b74b41512b74b47540437b46b70873b74b417f8212b74b42b77870a4,
0x10a77a47a91a76a4] 921 trivial (by decide +kernel)
private def b14x5 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x5 : NoFit 14 b14x5 :=
  closeBox [b14x0,b14x2,b14x3,b14x4] [
0x13874b54a47544712411402a73874a475447124114031007f8020b84b55544712413706601ba5a92b82a77871762854a45544712411702a77874a455447124117051007f80117281507f80417280c07f81617f81707f80e17f80d,
0x14a43412a05403a94a435407f81107f81307f8120607305a06602a617617f81407f80b07f8090107a07a91a82a738717f81a0107a07a91a54a455417f8100a45a917f81c0a73a917f81d0728000b86b54857542415401ba7a92a7,
0x112147207f8070727871765b57541434722422b878717647224217f8062b84b51b94b51b94b50ba3b84b417f82217f8210107a05a868718d8180a07105a92a74a45714a03705a92a758707f8190107a03a565418d80f0a07103a9,
0x14600a92a74a47a92a74a43547a92a75874b54a43547a92b82a75874b54a43542b82a75874b54a43542b85874b52b84b50ba7b57543437722527421b92a94b54a47541433424b57541434823424820a07ba3a90ba7a013f820610,
0x16106a62766721717875762a60b57541432416307101ba2b82a73874b54a47541434712415a04606307101ba2a73872967541434712415a04606307101a92a73872965541434712415a04602307101a91544712414a0460230310,
0x13a92b82a73872961764b54a45544934712413a07101ba1a93872964a45544934712413a04602307101a93874a45544712413a046023071046023071029646007f8124931a91874712412a05102300a93a54a47541437723427a0,
0x17101417101410437427723427876722421214722424727870a07100107a06107a92a76a34435726421417543434a30607107765717875762a60546b55544712416602301ba7a92b82a73872961764b54a45544931434712411ba,
0x175414021024111007f80208555417f8100a07107a91a82a74a43413a92a74a435407f8112872a718782417f81a0a77a91a77871a77871a707677274202074271075434232175447214217f806242472242472242754041754141,
0x182317f82107f8010a76a30543415213107542421415213107542425211406307543a324214063007f80908768257264234152175464214175414333007f80b04232107f808754121140754242121140754242121140754242140,
0x16b80a47a97ba4b93a95b90a47a96ba2b95a917f81c5b53b85b54852b85b54856540417107543417101410607a63764854a45542414605107ba3a92a64a45542412a047051007f8044a417280c0b575418e80f6ba3b80b53ba17f,
0x171008d80307f81682607f80407f80e0a77a91a77871a77871a782507f81617f8170a47a91a47541a47541a40b86b50107a06ba3b85b50ba5b817f82217f8214857540b56b80ba4a47a06ba3b80a03ba17f82317f82117280c0b5,
0x14a31430a31a87876a61767607872a61765602a60936317107a93964935a16a95a63963a35a63a35a63a34932316605a62964932316605a62964936605a629666007f8124930937a95a14317103a31a15a917f81c63107f809231,
0x11a80215106822411215104822411215102415540217822522411215105544822411212855542412855542855542855542855542855542851a508265212151024168535407f81117f81058707f81917f81a0437546a3543331754,
0x171015124171015124135407f8113870215106822411215105872855544822411215105872855544822415872855540546851a50217826524a11217101a838748548225215124112171038748515124138748535407f81117f810,
0x12960a65a53a917f81d5a63760765602a617f81407f8015101512414853544853544853541104853542414853544853544853544851a517f8100a97a66963766603764a14704607101761512414607101512417101a94a1151241,
0x18080a46a75a917f81c17281571014315123171015171014315123171014315123171015135407f8110ba5b55544a12415106ba3b85b56855542415102b84b56855542416855540417103a05100b84b50b86ba1b93b84ba17f821,
0x117f8100a77a35435823525a74853543a35434822524853543a35434822522317104853545431512317101514857870a77874824a73874826520725520a738748238748225212007f80717f8060a37a73a359354323112135207f,
0x181807f81917f81a0937a95a75a55547a33416317101a52857543417102857541431416312857541432857542854757870a76a30603765602a60a67a37a778717666007f81263107f80904333107f80b17281523171008d8031a5,
0x16521210877a738748212148212007f8072a74a131046007f81346007f81207280007f80108575434131007f8021b92b70877a73874824a13216854823521516b51ba17f8230a55a917f81c0a73a917f81d1728150a97a778718d,
0x11761a57541432314607a93b77a77872961762854a34601b95a92b77a77872961761a52854601b91a92b77a76872961761a52854601a92b76a76872961761a54601b92b76a76871760b56521211b97a92b76a73875b51a5554482,
0x15b52ba17f8213a35430873a75a317f80a04323107f80b07f8195540a73870855870526821214822522411217542412857542857542854756870a53a06a73a05100a07a97a74a16100764603b77a76873764602a60a17a96a7787,
0x18270a45a96a75870b76b50877a77871b53a53a35a16ba5a75b52a53a36ba] 1181 ⟨e14x0,e14x2,e14x3,e14x4,trivial⟩ (by decide +kernel)
private def b14x6 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bbfc00fe00b9403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x6 : NoFit 14 b14x6 :=
  closeBox [] [
0x12301432b84a41ba5a93a64603a61764603a61761544602b83a62964a44601ba5a93a64600a87a67764717a91a878717607f81317648447138748447138748447138748447138748447138747138747121018747124111007f802,
0x117078717078717078717078717071008d8030765607872a64714607a91a878717647117051007f8040a83874846747545a92a73874a41946747544a41942905a917f81c17007f8010417545537433304b5354743330493230493,
0x11b90415b417f82217f82307f8111a807058707f8190606a61764602a66a908d81e04158457038717f81a07281b17f81d0a43a959427455417f8100763a64760a666007f81207656007f8131a8787170787170787170787170787,
0x11762a609666017617f8141705872b81ba0b45436415103b46412315101b94931532314931534432314b54931532310a64610607a64607a93a646007f8120417b474131046017607f8131b93a94b549315323149323149307f809,
0x11216104821214820545437413217104a45544726412313211707102310547417104a46414603a92a64a44933a949306280947207f80701072147224217f8064931534931534930547413314a455449364133149314317f80a460,
0x117f81d0606a61764712907102a64a02907a908d81e07f8040905a917f81c1400547414a43a90107414a43947a90413540213317104932524427413311214603102a61764a45544931532524425412314602102a64a4274154741,
0x149323007f8090a455417f81017f8232b80906607104a91a87877a61762743542906601401b94a61766b42904ba6a92b82a64a03ba2b84b417f82107f8111a805474078758447435458438717f81a09071057158707f81907281b,
0x16747540b980e2b84b52b84b54a46541403a92b84b56544931402302b84b54a465414013f80d2b84b52b84b505467475419c80f2b84b52b84b51544a43a92b81a84932303a949314023061012147207f80717607f8132b81a82a9,
0x14600407b45543420427406100425a44603407b45a42740547423404a47543420bf80e3a94932300498001212521214b525205467465419180f09071008d8030658080b464217f8060543407b45540407b46741400747871764a4,
0x10407b46741400747871764b53b46747543430bf80e2b84b56b46541406b46541406b465414013f80d61012147207f80707f8134931534b54931532b84b54931532b84b54931530b454317f80a0606303107a66932904607a93a6,
0x112147224217f80649315349315349306073014317066063049314317f80a1762a607131078717666029617617f8140a455417f8101542745872b85872b80ba3a64b54601ba7a93a64600a47433403b42740433420bf80e0b4743,
0x12a677647178757647178747178747178747112178717647109071008d80325206280807657137071078717627447169017066071058717647129066071017629066071029066071029071012129014061012147207f807090710,
0x16415100407543405a83874a46743541404a43544a42743546a74a43a90547747543946747544a43946a90403540947543427a92a65a45543420a67ba7a96b87872a67764601401ba7a92b81a87872a67764a44714601ba7a9787,
0x10417942516417a91a4554] 726 trivial (by decide +kernel)
private def b14x7 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bbfc00fe00f2403ff007f801fe007f802ff00ffc6dfe00ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x7 : NoFit 14 b14x7 :=
  closeBox [] [
0x15a93b93b84854b43543b84b417f8233b848538717f81a0a87871766a47544825727525a06607103871766a47544825727521515a071018775457275235151075435215175435207275217f80647225247225275418d80f07f811,
0x138747121025111007f8021728150845b46540a63ba7a96b82a65761ba7a92a60a97a639637617f8142a67a91ba7a91764b41ba7a92b82a61761ba7a92a61ba7a91ba4b417280c0a65762a67a91ba3b848535407f80e7a91ba0ba,
0x112117078747217051007f8040707875705875702a85871702a85872901702a85872a85a917f81c17007f8010767a61766904605a93a64600a87a67764717a91a878717607f8131764711a8387471387471387471387471387471,
0x107058707f8190606a61764602a67a908d81e0767607872a61767722521211704607a91a87872a61764722521211707a91a878747225212117078747225217078747225217078747217078717078717071008d803052721472252,
0x11211704603102b85871764b41947544602b85871764b41945542b85874b41945542b84b41945542521213104601765872b81ba0b42412b85b42b84b51b417f82355425212131046017607f81319417f81d55425212107f8081a8,
0x107f80417f81d0905a917f81c0728000726521210a66963761945545722527a91a82a738757207f8070a83a90b87b41945ba5a93a609666017617f8140707875721702b87875b41947542521703102b85875b4194754472252151,
0x12a646063015307f80b17f80a5872b85872b84b42b84b42b80ba6a94b43ba2b84b417f82117280c09354304333003034307f80b17f80a35407f80e1a809071057158707f8190606a61764712907102a64a02906a908d81e07281b,
0x145447225212166061078717647225212147217f8062a646007f8121a83a94931430433300727762a64760107717307871764712314607303107871764714607307107874714606305105874714606305104606302a646007f812,
0x129019475469319409435407f80e7a90b86b41ba2b84b46540767872a65762a60106907101945542521212907105544722521212907105874721212906102b85874b45542521212b84b44544722524722520b47b82a77875764b4,
0x175418d80f05277202177225212151078717212117f8064722524722524727870106a06903707100515106715102715872a86a75873a86a73a9051721510554472252351521290194554351510031793231730510194754693153,
0x118768575434107f80e5512100767a61764b54601ba5a93a64600a87a67764717a91a878717607f8131764854711a838747138747138747138748547138748547138747121007f80411007f802172815085754387485675387675,
0x107f8090a93a878779117071008d8030a878747117051007f8044932905a917f81c17007f80107235208578765247164112158768537545465232107f808375354451441485354451441354085287375654141587685654551141,
0x117f8064722526b51b90ba5b517f82217f82307281b17f81d1a807058707f81908538717f81a07f80e0a92a608d81e3104603104602a64602a646007f8120705876853757546931432905106541432310b55ba7a97932905a9693,
0x165449314365449314349309363109343147133149323007f80917f80a09363132147217f8065872b81ba0217106522411217107b54b45542522411217107b57542522413106b53542522416b53542526b5472252010721472221,
0x158728527517058728527565212107f8081873a808538717f81a3104603102a64603a92a64943a94943103a94944603a92a64943a94943540a83a90a93a61a86a90875703105876852757541436524602a64857544931432a9485,
0x12853757542713412705102712705100a95a06903a96906101a91715a049037071057107f80458707f81907f80e0605106a61762905102a62907a908d81e0905a917f81c0728000727762a65762a60a637617f814072352075770,
0x161017647212117f80607f8047ba1764854b43544722522a66b54601b96a91767ba2a64b43544601766b51b96a91a82a64857ba1a84b43543ba6b54b41b917f81d17f8230ba4b517f82217f8211a808538717f81a041671510787,
0x107f80407281b17f81d5872b85872b84b50763603106a64a03ba0a83a90603a64b42415a06906605100ba3a67b57546524607107ba3a66b52521212904606107ba6a94b54b43542521217ba4b54b43544722520101215a0690460,
0x12a65762a60525725876852757541436525874857544931432b85874b54856544931432b84b565449314349305374333005468565414306280b6541434a306063007f80917f80a05232171069061012147217f8062a646007f812,
0x112107f8072a73a94905a03a94905a03a94905a03a94a049061012117f80607f8083a94943a94943a94943a94943a94943540a83a90606a61766932907a91a86a66937a91a86a90107605101766607875762a6560290510072776,
0x13544857870106a06903707100723520525726a75876853a93a84850545516413215106713705105722715872852755726525872852755726525872852755726522755722a758707f8196520523215520907107a96a7387472652,
0x105277202177278757225212151078757212117f806252354485354485354472252485354485] 1189 trivial (by decide +kernel)
private def b14x8 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bbfc00fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x8 : NoFit 14 b14x8 :=
  closeBox [b14x6,b14x7] [
0x17ba5a93874b53542902b93b84b51b93b817f82317f82105478555424238747224217f8060905a917f81c17f81d5762a606037617f81407280007051007f80108575424114031007f80207f80417280c38717f81a07f80e17f80d,
0x124117051007f80104031007f80217281524155417f8100857540707101410707100765717103875714a84a73a63a90877765716606106b83875765713706103875761213875766826b83876826b80ba7a92a61ba087776471510,
0x14930853875722520a95a04903a95a06906103a914149014071034314163061034314143061034314114063061034314114043061014114061012134207f80834134307f80b03054317f80a0905a917f81c072800054785787471,
0x175414324154075447124114038775447124114031007f80217281507f80417280c0857872750407100a96a35936433306106431713306101716101712105871712a86a75872a86a75872a86a75872a86a75872a86a75873a83a9,
0x135407f8111a809071057158707f8193a94931434931434930765606305102a614346063049314317f80a07281b0905a917f81c17f81d0728000107607872a61764712411704607a91a878717655447124117051007f801040730,
0x17a92b81a85874b53544931431ba3a92b81a85874b53544931431ba3a92b85874b53544931432b85874b53542b85874b52b84b50ba7a94b53ba4b52ba17f8210545b51953a92b85b54931431ba2b84b519565418d80f090710341,
0x16a06903705407100717105875712a86a75873a86a73a90957547931437a96947937a95937a95932305932301434932301434937a90607106a61766931431414a02907a91a85872a63544931437a92b81a85874b53544931431ba,
0x11a87a91a87a91a87a91a87a91a87a91a84727a91a878782417281517280c07677274202074271075434232175447214217f806242472242472242754041754141710141710141043742772342787672242121472242472787010,
0x117f80a0607a67934606305107a92a649346063014003031007f8020a93a61765605107a92a61763214605102a623146051007f80123169307f80925267202151078777224212151078757224212117f8062a67a91a87a91a87a9,
0x147124031007f80217281507f80445407f80e15482517f8100543747545876843747541876843747540433746435421ba4b45936435937a91ba3b80b51532526b84b53b41532526b84b53b46b80426b417f82117f823593084543,
0x12907a91ba17f82217f8210905a917f81c0728000765607872a64714607a91a878717647117051007f8010a96935436305545432402306855541432401a91a8387685554471240387685554471787685471387485471387471387,
0x13b80b55ba3b517f82317f8217a91a87a91a87a91a87a91a87a91a87a91a87a91a87a91a87870106a06903707100b87877b52b85872b86b50107902307107a94934a02903ba7a93ba1b95b50b77b55ba7a96a61764606a61762a6,
0x18082411211705102415102415102415103a94932412305103a949314324123051024103171008d80307f80904323107f80b17f80a0b86b50607106a61766931431717a97876a65544931ba7a93b85b52853ba7a93b85b52851ba,
0x15ba2b53b45ba17f8223a96a44943a96a43a95940541436a42a96935430a42a939475425364359317f80a5a92a42945a92a42945a917f81c4540437937a94933a94935430107315a36430a75722520877a757262117071012107f,
0x10a87876a75873a80875a86a738717f81a3ba4b43ba5b40b4754] 789 ⟨e14x6,e14x7,trivial⟩ (by decide +kernel)
private def b14x9 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bbfc01fe80b9403ff007f801fe007f803ff00ffc6dfe00ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe807f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x9 : NoFit 14 b14x9 :=
  closeBox [] [
0x11431512316101510a77726525217a737265207262117f80625151007f80417f81d35407f8110a67a93a66767a93a60a646007f8124602a64602a67a908d81e07f80e0877702a87a75871705a96a72905a917f81c07280007f801,
0x12a60a73a90a73a66a90547756541432310756541437a77756541432313a949323149323007f80907281b17f81d3104602a64602a646007f8120a738717f81a07f81907575418d80f17f8100a73a9043231610493143151231610,
0x15870767757547ba7a96a72a65767753ba7a92b86a72a61865764b53751ba7a92b86a74872a61865764b52751ba7a92b86a74872a65764b52751ba5a92b86a72a64b54601ba5a92a61864b54601ba5a92a61864602a6186476460,
0x10a77727a737252107f80705232107f80817f81051007f80407f81107f8190a67a93a66767a93a60a646007f8124602a64602a67a908d81e0877b87a75876b51ba7a95b76a76b51ba2b85b76b50ba5b52b717f8215540877706a7,
0x14607a72a64606a92a61ba17f8220a74712413a93b77b44935432314931431512315943544931435b41b92b717f8230a738717f81a15117f81001073149314323161008d80319417f81d17280c0a97a75876a45942745540a7572,
0x17873a97a73a97a73a94931430306931430877a738747133107f80b17f80a0717a77872746542524711213107a97a73a61942746544724601ba7a97a73a61944601ba7a92a61862744601ba2a61861942744602b85872a6194274,
0x12905102905102905102904605102905102905102a64a02907a908d81e1700a66607a91a72a64713704607100877706a75870a75753540b87877b42b86b77a75877a97a71ba7a96b41ba6b41ba4b47540a73a90945540a77a97a7,
0x10a738717f81a07f80407281b17f81d07f8190905a917f81c07575418d80f17f8100a73a909354304333003034307f80b17f80a01069019717f81c17f81d35407f81107f80e0767a66767a93a64767a93a66760a646007f812510,
0x17a76a90a778747117051008777565414323005477565414307f80b0a77877757542520a97a777565414323061012107f80825205477565414317023061012147217f8066541436541436541436541436541432a949323007f809,
0x127465418d80f17f8100877a73a64b43ba2b74b417f82146007f81207f81319401069019717f81c17f81d07f80417280c07f81107f8190b87876b55701ba7a95b76a76b51ba2b85b76b50ba5b52b717f8215540705870a73a9075,
0x14602b85871942744722901707a71946a91ba1808222b80707876723521706307a92b77a75877b47544933434721701ba3a92b77a77b41947541433a95b44935432305944931435b42b717f8231860a738717f81a0a97a7787475,
0x146073071054346073046073071046063046063046063046051017063015307f80b17f80a0707872747542521211707106a95a75871942744544722521212901701101ba6a92a61942521212904601101ba6a92a6194274252290,
0x16a71942901705a95872a64762901706a75a92a60747a737617f8140945540a77a97a77873a97a73a97a73a94931430433300707872747431707307107875b42745431706607305105874b4274543170460730510274543231170,
0x14722522901705a92a77872a65761942743544721212901705a92a77872a65761942741544721706a71942901105a92a65762742901706a75a92a65762901706a72905a92a65761942741706a71942901705a92a6576274290170,
0x17b42b86b77a75877a97a71ba7a96b41ba6b41ba4b47540a77874711705100a73a90713107a75873a64606a73a61764600707872747542521707105a96a77872a65761942743544722521212901705a96a77872a6576194274354,
0x10705870a75753540b8787] 833 trivial (by decide +kernel)
private def b14x10 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f801fe007f86dfe807f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x10 : NoFit 14 b14x10 :=
  closeBox [] [
0x12a75a92a758707f8190415104a47542411104a41947542314a41947544931434a41945932905a917f81c07280007f8160a65867a97877a63762847a95873a61767a95873a61760a646007f8124602a64602a67a908d81e07f801,
0x154232107f8080a455417f81051007f80407f81105468418d81817f81a0417544937433417102311105932315932314932314932311410a474232148212151007f8044822422a73544931435a92a74a45a92a75a92a75a92a75a9,
0x11764606872a61764602a646007f8123a949323149323149307f80907281b17f81d0a455417f8100315931431416313a94a44936313a949314304178455435364333107f80b23161008d8030217825212420521547423214a4482,
0x13540547414a43a90107414a43946a90847545436417107874a47847545436412311217101534822522311212844545434822526411215104822311215104931532314931534432314932310847871764602a6041784741310687,
0x17102907102907102907102907102412905102a64a02907a908d81e1400a77a91a77871a77871a70547417100a63764607a91a82a72a61767a91a82a72a67a91a82a73870ba7a93b82a77874b55844933435a92b82a73874a4584,
0x12a73541ba5a92a74a41432905a92a74a45a92a75a92a75a92a75a92a758707f8190905a917f81c07f8160907107a97a65a02904607107a93a64a02904607107a93a64a02904607107a93a62907a93a60a646007f812460710290,
0x107f81105468418d81817f81a0547415100a63764605107ba2a72a61762906ba7a92a61ba0ba2a74b52541533437ba7a94b559315334359306037669314346063035469314317f80a2b81ba4b52b81ba4b52b817f82307f804140,
0x12b82a75874b54a41843541ba7a92b82a74b54a41541ba7a92a74b54a41547a92a74a42843a92a75872b817f8232b80877843541406876b44a04ba7a91a73ba4b417f8210a455417f8102a949323007f80907281b17f81d07f804,
0x14602306103a96872a61764931214601402306104821216871764826872a61764a43a92a64932303a949346014023061012107f80748202178224252171024229014061012124217f80607f8120847541435874a43843546937a9,
0x17874823ba7a92b82a77874a44821ba3a92b82a73874820847871767847544601407106872a61764a47841212904601407103a96872a61764a43844934821212904601402306106872a61764a43844821213a96872a6176493482,
0x12907101b929014061012148202171069014071047212117f80607f8071872b84b54931531b94b54931531b94b54931531b94b51b92b81b92b817f8234931530a455417f81008454317f80a07f80b0547846871762a60ba6b82a7,
0x129014061012107f80807f8072b81ba0a77ba7a93b82a77874b54822520b464217f8064820607101761212906607102a75872a61764821212904607102b85872a61764821212904607101b92b85874b54821212907101b92b84b5,
0x17a96b82a77874821ba7a92b82a77874821ba2b82a738748205474364217f8060b868204378475474324217f8060437846871766607106872a61762904607102a61762904607102a61762904607102a6290460710290710290710,
0x10a77a91a77871a77871a70a63764605107a91a82a61762901107a91a82a72a62907a91a82a73870403540417a43845542516415100847872843545a83a74a43a90847543946a90843430ba7a96b82a77874821ba] 783 trivial (by decide +kernel)
private def b14x11 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6dfe00bfc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x11 : NoFit 14 b14x11 :=
  closeBox [b14x10] [
0x13b95b82b517f8237a91a81767a91a82a61767a91a82a61767a91a82a67a91a82872a718708778252128208758207f81917f81a04232107f80824275414075412114075424212114075424214075414021024111007f80207f80e,
0x175414175414123103179161008d80304151075434175414359329051007f8045932905a917f81c07280007f8010417541433413303103a75767545934614901402307a91a76a65764934901ba7a92a64b51ba1b93b80b85b45ba,
0x138204232107f80808252107f80751007f8042a71ba5a92a75a92a75a92a75a92a75a92a75a92a758707f81917f81a07f8160a65867a97877a63767a93a67a95873a61760a646007f8124602a64602a67a908d81e0417101ba4b5,
0x155424155424155424155424155424155424151007f80417280c0103416102b81411ba4b575418d80f08555417f81001034135407f8110876845a878718d8180ba6b575404373171075449358224214123161014117280c0a2621,
0x17541417100a77a91a77871a77871a70a63764607a91a82a72a61767a91a82a72a67a91a82a73870ba7b82a77876b52851ba5a92b82a77874b52851ba2a778728548465405474171065414161014104262118204232107f808285,
0x169054071034135407f81107f8160907107a97a65a02904607107a93a64a02904607107a93a64a02904607107a93a62907a93a60a646007f8124607102907102907102907102907102412905102a64a02907a908d81e072800041,
0x16845a878718d81817f81a0545b51956ba7a91ba0545b52b817f8232a71ba5a92a75a92a75a92a75a92a75a92a72905a92a758707f8190853874850ba5b52851ba5a92a758707f81955417f8100a95a06903a96906101a91415a0,
0x10ba6a94b53ba0b87b51b92b817f82317f82107281b0905a917f81c17f81d0907a92a75871415a07101ba6b87b54a57541415b57545b56102b85b51416102b81416101ba4b51416102b81411ba4b565418d80f07f80417280c087,
0x16607101ba3a92a77872a61764b54936821212904602306102b878728568212178728568213f81a1210907100828031762a646017617d8152a646007f81224248208252171069061012124217f8063a949323007f8093544b52b8,
0x17540415100857873a73a90876851a77871952851a77872851a76871a76a90826426b86b548475434349315303054317f80a0547853547874b56852b86871762a60857870ba2a77a97b81a82a77870827871762853546824a0690,
0x149019417f81c17f81d21024111007f80217280c0106a05a96a07100a77a91a77871a77871a70ba3b81a82a74b51ba7a92b81a82a74b51951ba7a91a82a73870ba7b82a77876b52851ba5a92b82a77874b52851ba2a7787285484,
0x13215874a42847434822425a92a75874a42845a92a758707f8164a40545a44536436a91a43545530a47542536436a91a439455417f8106435933304905936a908d81e07181b19464333007f80b09363007f80907f81917f81a0a9,
0x11a81767a91a82a61767a91a82a67a91a82872a71870843430434a478464333007f80b09363007f80904378464333059304353017f80a09363007f8094907a908d81e05468418d8180933430a94930a77877a93a77871a7042782,
0x18240847874a43542413a74a43a90a93a77874846433303107a93a75765934614602307a91a76a65764937a92a61ba3b80a93a73875767a91a73872a65767a96b81a82a63b47a96b81a83b46b80416b417f82117f8237a91a87a9,
0x10a7387684187684754] 773 ⟨e14x10,trivial⟩ (by decide +kernel)
private def b14x12 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe807f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x12 : NoFit 14 b14x12 :=
  closeBox [] [
0x16541431511ba4b47541432317544931431ba4b47541431ba4b475414323103179161008d8030b43ba4b475414359329051007f80407f81135414305375459354323129051059323117f80a5932900728002a75a917f81c07f801,
0x17a61764602a61764602a67a908d81e07280007f81607f80e0607102966933317607102a65602a61764602a64932904607100857876857547931432905a97546931434540b47545433ba5b47541433ba4b40437b45ba4b517f822,
0x108265208262117f80651007f8045a91a84855a91a82a73874853874853874853874853874853874850855a878718d8180107215823521215876855822522a75876854825a92a75876855a92a758707f81917f81a35407f811060,
0x107f81908768567575414363161049314323112161065212117f80607f8082521ba5a94b55a575418d80f17f8100a63764607a91a82a72a61767a91a82a72a67a91a82a7387043331610493143151231610493143151231610151,
0x15a92a74b51ba5a92a758707f8195540b81ba2a74b51ba5a96b82a74b54851ba5a92a738705468508578718d81817f81a0a77ba7a92a75874b52855541ba5a92a75874b52851ba5a92a758707f8190527543520b8387585082587,
0x17a91a71728150857871767541415602a61767541414602a67541414607100b86b56851ba5a92a73870b52b81ba2b82a75874b52851ba2a75874b52851ba2a75872855872855872850855a878718d81817f81a0ba7a92a76b51ba,
0x117f8102a71941ba5a92a75a92a75a92a75a92a75a92a75a92a758707f8190607a61764602a61764602a67a908d81e07f8160a65867a93a65867a93a64607a91a77872a64607a91a72a67a91a77a91a77870a77877a91a77a91a7,
0x180c07265215112071038748578265215112071065215105151007f80415175418d80f17f81007f8110728000876845a878718d81817f81a0945540853540947547a92a75b41946ba7a91ba0ba7b47542b85b42b817f82307f811,
0x117648546068717646068717646007f8134b42b80ba7a94b43ba4b417f82155425212107f8083a94931a949323149323149307f80901073149314323161008d80302158208252107f80705232107f80851007f80419417f81d172,
0x12b82a77876821ba7a92b82a73876823a92b82a73876822b84b46822b80ba7a94b43ba2b74b417f8214b42b838768212007f8070a64610b41947ba7a93a646007f8120b87871766855542521214603107b8787176485482460787,
0x17607107871707607106871705607106871705602a61764602a64607100853540a93a77873a93a76a44943a96a45945540b86b41ba2b82a77874854b42846540857873a73a90432316545432310821210ba6b82a77877821ba7a9,
0x108d81e0728000a77a91a77871a77871a70873b77874b47542b71a77874b41947542b71a77871947541a71947a908d81e0ba7b81a82a74b41947541ba7a92b81a82a74b41941ba7a91a82a73870841946417105a97873a6384170,
0x117f81c35407f81107f80e07f8160a67a05607100907107a97a65a02904607107a93a64a02904607107a93a64a02904607107a93a62907a93a60a646007f81207f8044605102905102905102905102905102905102a64a02907a9,
0x17a91a82a72a62907a91a82a738709354323003034307f80b5a91a84852a73874853874853874853874853874853874850855a878718d8180215822521105876854822905a92a75876855a92a758707f81917f81a07f8040905a9,
0x11ba5a92a738705468508578718d81817f81a0a77ba5a92a75874b52855541ba5a92a75874b52851ba5a92a758707f8190b83875850543855a92a758707f8191ba4b55a575418d80f17f8100515100764605102a6176290460510,
0x10b86b56851ba5a92a73870b52b81ba2b82a75874b52851ba2a75874b52851ba2a75872855872855872850855a878718d81817f81a0ba5a92a76b51ba5a92a74b51ba5a92a758707f8195540b81ba2a74b51ba5a96b82a74b5485,
0x10905a917f81c17f81d07f80417280c07f8110876845a878718d81817f81a0947547a92a75b41946ba7a91ba0ba7b41947542b85b44542b84b517f8231542a71941ba5a92a72905a92a75a92a75a92a75a92a75a92a758707f819,
0x16872a61764932521212904602306103a92a649325212146023061025212125207f8081762a646007f8124b42b80ba7a94b43ba4b417f8210826526b84856b41947541ba4b419465418d80f17f8103a94931a949323007f809194,
0x11ba4b46547432315102a646063015317f81017f80a07f80b0945540547855547876856871762a60b86820217821200106906101210628071762a63a949346023061012124217f8060871764857607106871761212906607103a9,
0x16b42847545430945540876853846871760435b42846547436606302b87871764855b46547432314602305102b86871764602302a646007f8126547432315102a64606301ba4b41532b86547432315101ba2a64b44606302b8153,
0x10947546905b459429017f81d2b85b46b80ba6b417f82128455428568717668717668717666007f81207f8135542515542515542515542515100546853845546872851541a76872855a81a77875a83a73a90432300b83b7787485,
0x17a92b81a82a74b41941ba7a91a82a73870853540b86b41ba2b82a77874854b42847540a65600942906605a97872a617606057636017f8145542853845542853845542853845542856871760a75a83a97874906603a73a64a03a9,
0x10106a05a96a07100a77a91a77871a77871a70ba7b81a82a74b41947541ba] 1235 trivial (by decide +kernel)
private def b14x13 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x13 : NoFit 14 b14x13 :=
  closeBox [b14x8,b14x9,b14x11,b14x12] [
0x15a77543721415214903107542721415214903107542425211407542421404907a908d81e04232107f80875412114075424212114075424212114075424214075414021024111007f80207f80e17f80d17281582407f81617f817,
0x14602a67a908d81e07280007f8010a76715870a73a94932303a949315307353017f80a0a77a94a74935213a949324214063007f8090a747475458237264214175414333007f80b07f81908238717f81a0417543723415213107a9,
0x124155424151007f80417280c07f8190747a738727547475418d80f0ba6a75b537555417f8100877a738747435407f8110541434b51545931432901705ba5a96a75932905a917f81c0a67a93a66767a93a60a646007f8124602a6,
0x11ba7a92b85b76b54821ba2b86b51ba17f82248224212024212002074275434207f8082426540547417106541416101410717a73a94932300877a73a947475449374324175414307f80b143241554241554241554241554241554,
0x10a738717f81a0307931432412307105546931432412902307104931432412907102907104a02906a908d81e07281b01069019717f81c17f81d07f80417280c1700417541417100877706a75870ba5b50877726423b87a7482172,
0x16a92b86a72a61861ba6a92a64b51ba17f8224b50ba7a73a64b53ba4b52b717f8210747a778727547465418d80f0ba6a75b537555417f8100877a738747435407f81106073034349314324133031069066029617617f81407f819,
0x16607106b77a77873a64744722901704605101ba7a92b87a75873a64b52901705101ba7a92b87a75872a64b52901701ba7a92b87a71872a61864b52901701ba7a92b87a71872a64b52901701ba7a92b87a72a61864b52901701ba,
0x17101ba7a95b54a02901ba7a92b75b51ba7a92b75b51ba2b75b52b717f8212427540415100a73a90877a77a90705870877a74b54931431ba3a94931434931530a778747475414317063049314317f80a2a74743544b5072321170,
0x180207475405467417280c0415100707b71a74743721705b737264212164212107f8041102904a07a91ba7a95b76b51701ba7a95b76b51ba5b76b50417543417103ba2b75b54747543721415214a02901707107a96421214a0290,
0x10a77874717a91a73874717a91a73874712100a73a904359314307353017f80a0747726525215b76b46521215b76b47545432522301ba6b475454375454333007f80b09363007f8090a949019717f81c17f81d21007f80411007f,
0x11212b71876b47545432522301ba2b76b475454375454333007f80b09363007f80907f81917f81a0905a917f81c17f81d21007f80411007f80282617f80d08737455467515408757435478767557415478757417f80d675787825,
0x17a91a82a67a91a82872a71870435931430877835306a95a339353017f80a08578748528475454375454333007f80b09363007f80908778232178758232148248178718d8180435931430937a35306a95a339353017f80a082652,
0x10b96a97b81a73875764b43541b96a96b81a83872a65764854b43541b96a96b81a82a64854b43541b96a96b81a84b54b43541b96b84b54b41b94b40a97b97b85ba3b95b817f82217f82117f8237a91a87a91a81767a91a82a6176,
0x181c55425164155435107f8110a738768565414118768555175434107f80e2100823216821216874821a75a87873a73a90614106606a67a91a76a65767a92a61ba3b80a93a73875767a96b81a73872a65767a91a82a67a91a86b8,
0x18270a73876853544514411874853544514413540a96a45943a95940a42a93945a917f] 790 ⟨e14x8,e14x9,e14x11,e14x12,trivial⟩ (by decide +kernel)
private def b14x14 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bbfc01fe80b9403ff007f801fe007f803ff00ffc6cfe00bfc03c9007f803ff007f801fe007f803ff003f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x14 : NoFit 14 b14x14 :=
  closeBox [] [
0x14601764b51ba3a92a75a32305a31432305a31432301874b55a34932301ba3a92a75a32300a57a37432417a91a575414307f80b14324127555424127555424127555424127555424127555424155424151007f80117280c17f820,
0x157058737555417f81009071034135407f81107281b17f81c0306a31432414907104a32a04907a908d81e0903a917f81d1700433307544a32412307a91a575414324114031007f8020717873867765602b8587776560296460296,
0x14b52b84b52b81872a75a92964b51a54605a929617046061012124207f80814307f80b4b51a54a929646007f8120a738717f81a17f8224b50874747541431706306b72a31434902ba6a94b54a35ba2b717f82107f8191a5087775,
0x109071008d8030658070b767217f8060875707b73870707b76741700541436307106741215707874720b98164b52b84b52b82a76874b51705a92b86872964b51704602b82a768747417013f8174b52b84b52b80873a778719c818,
0x113f81761012124207f8084b52b81860b737617f8140a97967a34602307a95a32300707b73875720307706100723a76745707b73a74740877725702a77875720bf8165a92964600498001214821212b84820727b73a7687191818,
0x11434a304151029617647475414369017046063049314317f80a0a738717f81a4743544b53544b50a77764745707b74740765720bf8160b77760707b76741700747876741215707875764720bf8166b71706b76871706b7687170,
0x10747876745977872a75976a90705870a37ba7a96b57544a37431ba7a94b51a57544a37432411ba7a97544a374324175434324175424175424175424175424109071008d80329618629618629604324173031066029617617f814,
0x147475437224214152131007f80269607f81248264202171049017071047212117f8067a91a57a91a57a91a57a91a57a91a57a91a57a91a57a91a52427a91a57540707876741717702a75874745702a75872a75874742a76a45a9,
0x119717f81c17f81d17280c0765746763723966763967a91ba5b50b81866b54822b85b71866b54822b85b76b50726b717f82117f82239607537617f8140437307966a36603107a929666017006051007f801087782642341521387,
0x155469314324155449314324151007f8015a90106901700936305432417307544931432411a975449314324149014031007f8020432415107544931432412905107a92755544931432412905101a955449314324129051007f801,
0x12411401ba4b575424114075424112114075424224114075424114031007f8023a904359324163051069314324129051049314324129051029051029051029051029011029017004333055449314324131007f802054343241275,
0x15b537555417f81055414024149031055424149014031015424149031049031049031049031049011049017007477656051039624169056051029655424169046051055424169051007f8010876b87b76b52423ba1874b5474754,
0x13722422b85b76b54822b85b76b50726b77b51ba7a92b75b51ba2b717f82148207f81948264201072167274212147217f8062427540965866762b839618647609646007f8120705b738717f81a2b85b73ba0b55ba2b717f8230ba,
0x10824427875743725870546b51755743723b85b76873b85b76b5482] 739 trivial (by decide +kernel)
private def b14x15 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bbfc01fe00f2403ff007f801fe007f803ff00ffc6cfe00bfc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x15 : NoFit 14 b14x15 :=
  closeBox [b14x14] [
0x147224247224247224247224247224247225208538747264217f80617f82034134307f80b03054317f80a0106901a969019517f81d17f81c07280005478538747124117051007f80104031007f80217281524155417f81007f816,
0x13a94a34902303101432414903104903a94a30907407104903a90307107435713413705406105876855543433411876b52852755546b50a37a94a31ba0877b85872b51a57544b92b85b51b95b517f82217f821610121242472242,
0x178747224232117078747212117078747217078724117051007f80117280c07f80417f8200857872750407100935432415102904a90a96a47543412905407102a52a45543412a52a44a92a517f8201a9030710543241490230710,
0x107f81907281b1a50907a914179054071034135407f8110a94a308d81e1434a307656063051029614346063014317f80a17f81c0903a917f81d1728150728000433307544a32412307a91a575414324114031007f802072742321,
0x13542b85874b53542b85874b53542b85874b53542b84874b52b84b50a35ba4b50b87ba1b93b84b417f82217f8210873b84b51ba2b819868718d8180877b83876853545a35ba7b84b56853541ba2b868538717f81a090710571587,
0x17103543414a56a43545a56a45a90606306961767a34907a92961a55a36a90a97a32961761a53547a95872961764b51a53541ba7a92b85874b51a53541ba7a92b82964b51a51ba5a929617629618608777666029617617f814587,
0x11417541417541410317105533317107544a31433311a57544a31412311a57544a314123171008d8030877726421217a91a54722427a91a54722427a91a57540106a0690540710043742772342787672242121472242472787041,
0x10707101410707100963764713104903a90607103764712412901704605103764712412901705102905a90106901a969019817f81c17f81d07280008575424114031007f80207051007f80107f80417280c38717f81a041710754,
0x11762964933977a908777264212147224247224275409071001069007280005424114031075447124149014031007f80208747124117051078755447124129017051007f80117280c07281b17f81d17f81c17281507f804085754,
0x129617647149031049031049031049007656038729617647151007f80107280008757647178769617647138729617647131007f8023a904212175414347224212175469314347224275469314306051039003031007f80207f809,
0x151029007280007252124234152131075424247112169014031038775447169014031007f80204272155447234232117078747224217078747217078717051007f8015a9010590710076760387696176471310296176471490310,
0x175447224214117078775414117071008d8030437427722427876722421214722424727870103907100765602a6276071787576471290760710387176660078812387170460290510387176471290510290510290510290510290,
0x14931536311a94931536311536314a315323115303171055333107f80b11014123171075414171075414171075414175414175414171008d80382407f804172815041710754141754141754141042754342121754472242141787,
0x10875743547876755741547876755747870417107541417541417541410717707b76765603ba3a95b73966b54904603ba3a92964b55a54901ba3a95a54903a94903a94a36314903a9] 762 ⟨e14x14,trivial⟩ (by decide +kernel)
private def b14x16 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072002ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6cfe00bfc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x16 : NoFit 14 b14x16 :=
  closeBox [] [
0x15b528558707f8164a90b57855547b52855541ba7a96b51ba4a917f81d3a91ba0b97a92b75875b52855ba2b75872b75b517f8225b52850527827876b57822423b77875822424822422b74b528548278718d81855417f81007f819,
0x155424155424155424155424151007f80117280c07f80417f8200b77876750a35ba7a96b54a33431ba7a94a30a97a359354317f80a4a37a91ba7a91431ba7a92b74b54a31431ba7a94a31ba7a91ba2b71728150a33434a37a91ba,
0x161078778218161078758218178758224212148224248278718d81807280008274232114075448224212114075424214031007f8020437a31436902303a95a32300a57a37432417a91a575414307f80b1432411a5554241554241,
0x117f82117281509637607656006057607f81317f81458707f8161a509071034135407f8110306a31432414907104a32a04906a908d81e07281b17f81c0903a917f81d0a53a07106a77875547823421813a07106a77877821813a0,
0x18095a92961760765600427434a32430432416303107541434612417602307107541432416602303103542416602303106602304a366023007f8094a323066018607f81317f8143544b53544b52b74b52b74b50ba6a92b75ba2b7,
0x10b74b51ba2b76870b77b57543434a30307101216907101973871434822421214907101973873544a34822421214902306105a92961764b53541216102b73874b54822421212b738748224248225209071012148224217f80607f,
0x11a54a31412317107a91a51417a91a575404175414171014171014117280c0547421214822421214822427540106a06905407100417103543414a56a43545a56a45a90b53546b77874b51ba6b719778719709758707f8161a57a9,
0x14931432412905105a955449314324129051007f80107281b17f81c17f81d17280c0907107a91a77875821817a91a77875822421217a91a74822427a91a74827a91a778718d81807f8040103317107a91a57544a31412317107a9,
0x16961764b51ba2b768769617603031059006051007f80107f8120a959439617f8141435544932965947a90907100106900728000423211407544822421214901403a975424224149014031007f8020a96931432412905107a9554,
0x131007f8023a901039071004373055469314324151049314324129051049314324129051029051029051029007280004333055449314324131007f80205434324175469314324155449314324151007f8015a90545b51ba6b7687,
0x166007f81217f81458707f8165541404903105542414901403104903104903104903104903104900728000b55ba2b778717655424156051029655424169046051055424169051007f801042321140754482242121140754242140,
0x114175414175414104212152075434252075434275448224214171075448224214175414175414171008d8030547421214822421214822427540105907100ba3b76874b51ba2b71976874b51ba2b7197687197096376060676076,
0x131007f8020437a31436902303a95a32300a57a37432417a91a575414307f80b1432411a555424155424155424155424128555424128555424151007f80117f82007f80417280c08555478728568455468478718d818041710754,
0x10ba2b817f82317f8211a508555417f8100a93a06905a96906101a91413a029054071034135407f81107f8160306a31432414907104a32a04907a908d81e0903a917f81d072800042321140754482121140587285754242241140,
0x17ba6a96b82b75875a34821217ba2b82b75874822422b84820ba7a95a33a069023061014324212117f8062422307ba2b75871434826b84a32301b96a91437ba2b75874a32306b81431b96a94a37ba2b75876b81b917f81c17f822,
0x10876856871760628136871762a603066007f81217f81412124248208252171069061012124217f8064a323007f80907281b17f81c3544b53544b52b80435305106a32a05ba0a55a90a32307107ba7b87875a3682121490230610,
0x129061012117f80607f8075a92975a92975a92975a92975a92975870a55a90107301434907a91a56a37a91a56a90427434a33434a30877821766857872961762853547872961764b52852b8687296176687296176296086776560,
0x10436a30a57a37a95a52850a93a06906306105a934334129054048435407f8112305a32305a363007f8092a05a92906101216101216101216820825213820a528555468224212107f8085a92903a05a92903a05a92903a05a92a0,
0x17100106900728000423211407544821214901403a958728575424224149014031007f8020a96931432412905107a95544931432412905105a928555449314324129051007f80107281b17f81c17f81d0106a0690540710042582,
0x155469314324151049314324129051049314324129051029051029051029007280004333055449314324131007f80205434324175469314324128555449314324151007f8015a903031059009479051007f8011434935947a9090,
0x149031049031049031049007280007656051018729628555424169046051055424169051007f80104232114075448212114058728575424224114031007f80207f81608555417f81009071034135407f8113a9010390710043730,
0x134278728548475434217f8064825872855872855872855872855872854847540417541417101417101410871970105907100433304a3443041754343241490730710554143630078809554140230490310143241490310490310,
0x1082742087784754342787285484754482] 1228 trivial (by decide +kernel)
private def b14x17 : Nat := 0xffc03ff00ffc02ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f800fe007f86dfe007fa01c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x17 : NoFit 14 b14x17 :=
  closeBox [] [
0x148132168204262117f80608252107f80748158707f81917f81a07f8160747870546741728150305433420a37a93a44a36435423307a91a46433304430a363007f8091a454232107f80807252107f80707f81617f81731007f802,
0x15544a36437a96b53b46431ba6b83b417f82315307f81148464333007f80b38708434308478778464333007f80b0a363007f80905468418d8180217423303103a44a32825421214a02307a93a44a36825424811217a91a4682542,
0x14907104907104a32a04907a908d81e1400a33430a95a36437a93a435405465314073015308777464378757455417f81007f81164333007f80b0a363007f8090a36301430a95a36437a93a43540437a35ba7a93b85ba3b80a47a9,
0x105468418d81817f81a0a45a909637607656006057607f81317f81401069019417f81d17f81c0547a427457148717f81718707f81907f8160437a36437a95a32437a95a36430a323007f809710490710490710490710490230710,
0x10547847547a95877a42841ba7a92b85871ba2b817f8230427a45ba0a47841407ba7b82b71874b44843541407ba1b93a92b71876a44843544b417f8224b417f8210a455417f8100903a917f81d0ba3b86a458438717f81707f811,
0x178468717607f8130437845ba7b87874820a47845a968729617646014061012107f80748202178224252114071068717668424249046014061012124217f80668717668717668717668717668717629646007f81207281b17f81c,
0x16a41546a96a41ba6a92b81ba17f8232b80747547a45ba2b84b417f8210a455417f81007281b01069019417f81d17f81c17281517f81707f8110407547a427478718d8180403540a45a90547a46a90547845a9687396176460043,
0x15872b80547747541407106a95876b47a47541214901ba6a92b84b57a47544722421ba6a92b84b57a43541ba6a92b84b57a43541ba6a92b84b57a43541ba6a92b84b57a41541401ba6a92b84b56a41ba6a92b84b51541ba2b84b5,
0x11ba6b80ba3b84b417f8213870547425b57a42527a96b84b51ba6b80a07ba3b84b417f8212526720a464217f80602177212107f8074726870a45a90547a46a90547a45a929617629618607131078717666029617617f8144a4274,
0x155417f8100a42847547877a428447419768718d81817f81a0a37ba2b74b417f82123007f80907f80b19717f81c0903a917f81d17281507f81907f81107478705467417281517f8170403540b57543407a96b87b47a41ba7a96b8,
0x11403106a91974a34821214902301ba6a91974744a34821214902301101974b54743544822424901401977a46a91ba1808234b50767b77764b47a44601405a97b77871764b47a45a93b72961764603971763b74b417f8221530a4,
0x12427601406307106873764747601406303102b737647476014023031037646176023031046176023071066023031066023066023066023031066018607f81317f8140747877544822421211407101973876a4474482242121490,
0x14901401976a44903a94744a33431401976a44901403a94744a33434901401976a44901403a93544a32434901406a43a94a305467454317f80a0973870a47a97a47545a97a45a97a45a9296176076560042721140710474754482,
0x17a46747544822424901407103a91975876a44747544a33434822421214901403a91975874a44747544a33434822421214901403a91975874a44747544a33432424901401101976a44903a94744a33431401976a43a94744a3343,
0x10403540a43845870426821211106b47a44822424907a91977a41ba7a96b71ba6b71ba2b77870a45a90417106a47545a34901402303a96a45a31432300a9397787] 804 trivial (by decide +kernel)
private def b14x18 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bffc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x18 : NoFit 14 b14x18 :=
  closeBox [] [
0x128417f81a64323059333007f80b09363007f8096905a90847872961764610847877961761214904107a97964907a929607f8122964903a94903a94903a94903a94903a94903a94901a949019417f81c17f81d31007f80207f816,
0x168232131048246112146031069657646029769607f81248158707f81917f81a3a90933430847433875844745936436905a92a85845936905a92a83870433847436903303105a95872a4384274643481690330310587384481587,
0x181c51007f8010ba3b80b83877b44744403103b44414403103b44414406b83b45ba6b85ba6b80416b417f82117f8233870b83ba0407844405ba2b85873b45ba2b85ba2b817f82305468418d818064676054752321554252742321,
0x17542425214603ba2961764b41947542424603ba2961764b41947544601ba7a92964b41941212902101ba7a97932907a949307f80909455417f8101944932905a92905a92905a92905a92905a92905a92901a929019417f81d17f,
0x109666007f8126903a904179435406467609666007f81247038702125264232148208252107f80704368418d81817f81a04238205268232107f80858707f81915307f8112432310b71764b47544822425215603ba2961764b4194,
0x107656007f81347038709478454232138748232148208252107f80705468418d81817f81a0423820a92a42945425a92a42945423215a92a429468254232168232107f80808252107f80758707f8195a907639617606436017f814,
0x171029646023007f80907f8114901402303104903104903104903104903104903104901104903a901069019417f81d17f81c1400646760b46412a92a83876b57b45ba6b85ba5a92b82a62966601ba5a92a629637647066007f812,
0x181458707f81917f81a1530406a455417f8104434a30763965725214603a92b72961764b44a47542425214601403ba2961764b47542425214601403ba2961764b47542421402967544601407103544901407307101ba4a9490530,
0x117629036071046007f8122904605102905102905102905102905102905102901102905a90403540ba3b80b84b55ba0405b417f82217f8233870b83ba0ba4b56b45ba2b817f82304368418d81809637606067607666007f81217f,
0x107444035403055364325233015344309363007f80907f81125254232107f80807f8192a71975874903a92a74903a94903a94903a94903a94903a94901a949019417f81c17f81d31007f8021728150847871767872a6176084787,
0x13214741544824811212b77874744822a71977872a71977872a71977871ba2b72a71977871ba2b72a71973a90435932304745936436903305a92a75875936902305a92a75874936905a92a76905a9096576490397587021582242,
0x12846602a75871764602a75871762a75a90765602a77872961762a71973a91970767602a72961764605a92a71762905a92a72905a92905a92905a92905a92901a929019417f81d17f81c51007f8010546527423214b5354682252,
0x14b41ba3b74b417f8217870873762844605102a75871762904605105a92a75871762901105a92a72905a90a77875ba2b72a71977874903101ba2b72a71977874901101ba2b72a71974903a901069019417f81d17f81c140087376,
0x10747427b77874b53b45746543525424b53b46822525422b74b56822525426820b46426b778778224212158224217f8064b50b57545744b77873b417455417f8104b56b70b7787] 760 trivial (by decide +kernel)
private def b14x19 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bbfc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f801fe807f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x19 : NoFit 14 b14x19 :=
  closeBox [] [
0x149314317f80a17004131007f80207f80117281504158438717f81a09455417f81007f81617f81701073171064333171044333109373107f8094937a92907a92907a92907a92907a92907a92907a949129071008d80319417f81c,
0x131074131046017607f81307e80725207f80815307f8110b45942747547411701ba6a96b81a87874b44842741702b868718d81807058707f81901072147224217f80649307f8090ba7a92b83875b47a41945544934716413313a9,
0x16101210b41942747547937ba7a92b86877965764b41942746934727a97965761942746935a97965761944935a92a67964935a92a67964937a96964935a96964936964936964935a969618607639617f814041754741310754741,
0x15724601765703872961765722420b42747541706105ba7a92b84874b41942744937412311212901706101ba7a92b84b41942744932311212901706101ba2b82311ba1a92b81942744932522901701ba2b84b4194274554741170,
0x12901705101ba1a92744542312901704b419427415344364129017051019427445423129017019427445444364129017051019415323129019455444364151023107f80b0413540ba5a93b87876967764b4194572242741310176,
0x15101ba7a92b83874b41942747546412312901705101ba2b82874b41942747541534436412312901ba1874b41947541534436412901705101a92746542312901701942741534436411705104542312901ba4b4194274153443641,
0x109455417f81004175474147478718d81807f81917f81a0747870546741728150527547722526427412901707101ba2b84b41945547411217106721216721214727870905100747543430ba7a92b87874b4194754543641290170,
0x15a969617604167475448274112131046017646007f81324147438748207f80748204175474132148224217f80607f81107280007f80104131007f80217281505275468274274112171068212168202158224217f80658707f816,
0x14822526427416103876747544822527411216107544822527411216105544822527411216105544822527411216105544822527411216101544822526411216104822521211544822526416101546411216104821210a7787176,
0x174163132107f80824217f80607f81107f80107f81609455417f81005468418d8180ba3b70417543527417104b568225212168201072158224217f8064b56b70416b417f82117f8232b7687090510054741610041354074387754,
0x13b87874822b817f8232b80107413106844602961942906a91ba4b417f82168717668717668717668717668717646029607f81207280004131007f802041784554782242721120510194284554472242641187194284554242054,
0x11944745917a93a728709051009637609677646029617f81407f80104131007f80228707f81618708459464138458709051004135405474161004178468717606077656029617f8140847413106871764602961946a91ba041784,
0x15932536435a92a429455417f81064359303169314317f80a58707f81908777464378737435405465319479315307f8110537545932536435a92a429455417f81064359303154317f80a03169307f80917f81707f8165a9054741,
0x13b41411ba6b82a83b45ba6b80ba6b417f82117f8232a838704359329478464359303154317f80a03169307f80905468418d81817f81a0435935425a92a429435464368265254264368254201073171032158207f807153053754,
0x10ba2b70107417105ba5a93b42a42946435413b459364359324303169307f8093b45ba0103415b417f82217f82307478705467417281517f8170ba3b80317105932915412317103b44935412317106b8] 816 trivial (by decide +kernel)
private def b14x20 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x20 : NoFit 14 b14x20 :=
  closeBox [b14x17,b14x18,b14x19] [
0x11ba6b778737678737607478705467417281517f8170427a42745425717a93b87874b41a42746725425713212b878767217132167278757607f81656007f81309666007f8120a929019417f81d17f81c51007f80107f80417f820,
0x11707871707871707871707871707872311707874a323117071008d80307f81617f8170416a47544911416a43a917f81d07f8018240a45a90a45a939606436017f8140525b56822523216b74b53b46821211ba6b7787376482460,
0x158707f81904158438717f81a0a455417f8100a95a32310417a47a307f8092314a32314a37a908d81e0877b87876b43a41744a36433311ba7a94a31ba6b80a35ba2b84b417f8210107317106433314a308d81e787170787170787,
0x15a90417a46a90413107a44605a929617629618609666017617f81407281b17f81c17004131007f8025872b81ba2b81ba2b80417b47a47416a47a91ba2b81ba2b81ba17f8230547417a427478718d81807f8110547a4274671570,
0x10a45a90963760646760967a92970a45a969607281b07f81204131046007f81317f81417f81c58707f8190a95a32310417a47a307f80901033171008d8034a32314a32314a37a908d81e07f8160747870546741728150413540a4,
0x15a90417a46a90417847871760847871765602a617f8140107413106a44605a929646007f81207281b17f81c07280004131007f80207f8110a455417f8100103317104a333108474173107f8094a32314a323171008d80317f81a,
0x103132148224217f80601033171008d8037871977871977871977871977871977871977871977874a32311977874a32311974a37a908d81e0ba3b80107416b84b57b47a41ba7a96b81ba6b81ba17f8233870413540547416100a4,
0x117f81c1ba2b838748212148212148207f8071ba2b81ba17f82304175474147478718d8180a455417f81017f81a07f81907f8110103317103a94a33310a474173107f8094a32314a323171008d8030a32317107a95a3231121682,
0x129617606069617607656007f81317f81407280004131007f80219717f81c1728151ba2b70b47417a46417101214821214821210a45a90547416100606961760107413107a44606a929617646007f81307280004131007f802197,
0x16603764717607872961764711a978729617647129017051007f80119417f81d17f81c17281507f81617f81707f8040a97a45546415100413540a43845a92975870a45a96a73973870b76870a45a90547416100413107a44605a9,
0x131049011049014007656038729617647151007f80108757648447138769617647138729617647131007f8023a90106901400764713107872961764844714903107a93872961764714903101a938729617647149031007f802096,
0x18020546b57b45544722525ba6b84b52741545ba2b82a87872744711701ba2b878747117078747247112117078747247117078747117051007f8015a9076396471660310696176471490310296176471490310490310490310490,
0x155417f8104b53b45ba0ba3b84b417f82208758457038717f81a38717047129051038747129051029051029051018747129051029051029011029014007474333031059347169033031038749347169023031038747169031007f,
0x17871b57b43746545b53b42525426b84b53b44722526b84b53b46b80426727876b45ba7a97b84b41ba3b84b417f82125207f81125267207232171078757224212117f8064727870933536434b559315324309323007f809094274,
0x15ba6b87875766721ba2b878729657678757607f81617f81739606459608738637656007f81317f81406069607f81207f80104131007f8023a982617f81d825074787054674172815054452374272542787174354074772252542,
0x10905100745417106b73a77873b44741416b73a77873b45ba6b71a75ba6b77873760747870546741728150427b46725421216b83b4672121] 833 ⟨e14x17,e14x18,e14x19,trivial⟩ (by decide +kernel)
private def b14x21 : Nat := 0xffc03ff00ffc02ff00ffe01fe8effc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f800fe007f86dfe807fa00e400
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x21 : NoFit 14 b14x21 :=
  closeBox [] [
0x128555428555428555428555428505438575418d80f0217521211103544822524903a96854a43543a96854a435407f81117f8100903a917f81d4870a93a06905a96906101a91713a069037071057148717f81718707f81907f816,
0x14541806101ba4a41541212b868548218061012107f8070b87873b817f8234821ba2b83a878718d81817f81a0432303104a31434902303107a91a54a44a34907a91a54a455409637646006057607f8133a91a52854a4554285554,
0x14a43a94a43a94a43a94a44903a94a435407f8110ba7b86b54a41ba3a92b86b54a41ba3a92854a455405468508575418d80f17f8100b83874853545ba3a92b83874854a43541ba3a92b83874854a435407f811082787582054785,
0x17b82a87871716103b87871716103b84b51716103b84b51716101ba2b84b51711ba2b878718d8180853874757541877a558547575418d80f17f8100873b81984a44a31434906ba7a94a31ba0873b84b517f8224a41ba3a94a43a9,
0x18101210907100828031434a323014317d80c4a323007f80947225205232171069061012147217f8065a929646007f8125872b84b50ba6a92b85ba0ba3b84b517f82217f82107281b0903a917f81d17f81c0907107a91717101ba,
0x16851a47541984851a47544851a46541a46a907277629657629618606037617f8140547857545876856541434a30857540ba4a47a97b51a54a47540857541436526307107544a314365212149023061048575465212148565213f,
0x11ba05278277265217205212107d8082b84b51ba2b84b517f8222524725874a41ba3a92a74a43a94a41103a94a44903a94a43a94a43a94a435407f81117281517f8170b51ba2b81984b54a41ba7a91a54a45540857545a45a9054,
0x14754a43544b517f8224b50707b77876967756544602ba7a91a42a05ba2b717f8210a738717f81a5a929646007f81207281b01069019717f81d17f81c07f81907575418d80f17f8100a35432303107ba4a44a31434906ba7a94a3,
0x14901702307105a92966544a314312149017046023061012107b80805477565414317063061012117f80607f8071434a323007f8090ba7a92b85875754a43541ba7a92b82a75874b54a41ba7a92b82a71874a47a92a74a47a92a7,
0x107537617f81407f8130547756541434a30b56520547756541432421211702306102a738747212117f8064720967a92965766b51a57754a47542521ba5a92a75876b53754a47542520757541431706307102a77877756544a3143,
0x11214902307101b92b84b53542521214907101b92b84b54907101b949061012125202171069061024212117f80607f8081542b82961864b51b92b82961861b92b82961861b92b81b92b84b51b94b517f8222961860a738717f81a,
0x11434902307104a349023071049071049071049017061012107f80707f8084b51ba0547b57542521ba7a92b84b54a47544822520b767217f8060437541432521706307104b54a43544a31432521214902307104b53544a3143252,
0x14a47542521ba7a92961864766b53754a47542521ba7a94b54a47542521ba4b54a455448225207577667217f8060b56520906107a93a778777647212117f8060767756541436307106544a31434902307104a31434902307104a3,
0x117f8221871974a41ba3a94a44903a94a43a94a43a94a43a94a43a94a435407f8110546751546757870432303104a31434902303107a91a54a44a34907a91a54a45540705870757545a45a90756545971a46a90755760ba7a96b5,
0x12b719768718d81817f81a5a92961a929646007f8121970903a917f81d17f81c17281507f8190546755873a567575418d80f17f8100a35432303107ba7a93b71974a44a31434906ba7a94a31ba0ba7b71977874b51ba2b83b74b5,
0x147217f8060541437307102856541431214906307105a92966544a31434821214904602306105a92964a348212146023061048212148207f8071434a323007f8092b74b50ba7a92b75ba2b717f8210527b52857b71977874b51ba,
0x12303101ba2b74b56601ba2b71864b51ba2b71976877764a346149023031019737646166018617f81a17f81407f8130973870547857543876856541434a30b56520217521200106906101210628081434a35a9296460230610121,
0x15a90764600b51ba5a96b77872963760973870546855756541430857541436303104877764b52857541437602303b76871867764b52856541434614602303104a346023007f8096877764a34614902303106601866877764a3461,
0x10b51ba2b71974b54a41ba7a91a54a45540855870b52855546b72851ba2b77870a43a55a92973874855756541873a54851a47543a55a4] 1033 trivial (by decide +kernel)
private def b14x22 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bffc03ff0072003ff007f803ff1bbfc01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x22 : NoFit 14 b14x22 :=
  closeBox [] [
0x13a938729617647149031007f80207281b17f81d17f81c17281508575438748567538767575418d80f07265208777255202157207f80702135212107f80817f8060b85ba7a94b41ba3b848538717f81a35407f81117f81007f816,
0x117648547138729617647131007f8023a90907106901956541430a939759317f80a4933977a909071001069007280005232148547225212117078747247129017051007f8010a96961764714903107a9387296176485471490310,
0x117078747247117051007f80108538717f81a09071057158707f8195a901059071007676038769617647131029617647149031029617647149031049031049031049007280007656038729617647151007f801087576471787696,
0x17100765602a627607178757647129076071038717666007881238717046029051017647129051029051029051029051029051029007280008575414333031038749347169023031038747169031007f802052321485472252121,
0x107f80119717f81c17f81d1728150b86b50ba5b50ba3b80b87b76873b55b83b73b517f82317f82217f82108538717f81a0a969061017137071057158707f819554021772252121485354472252121485354472252485787010390,
0x17a929607f81209738717f81a1972964903a94903a94903a94903a94903a94903a94901a949031007f8020757544931432310757541437a97932907a949307f8094932905a92905a92905a92905a92905a92905a92901a9290510,
0x118d80f17f81007255208265252107f80735407f81118607f8194764610b41432523213305ba2b71977874931434723212305ba2b71977874931434722305ba2b71977874931432301ba7a92b71974931214904101ba7a9796490,
0x108278768277265252135465252151025223112123051069334323049469307f80925135407f81117f81051007f8015a901069017007179758707364309363007f80924055405477555467225252127225205232107f808075754,
0x109363007f80969031007f8020ba5b50ba5a97b72972705102ba5a95b72972712705105b72712703ba5b76b53ba6b53ba0b53b717f82317f8225540b55ba0753707b74b55753542523ba4b53ba4b517f82207575418d80f073643,
0x11702307874931434723211702307874931434721707874931702307105872901707607102a949329036023071046007f81207f81929017046051029051029051029051029051029051029011029017004359314307353017f80a,
0x10b52b83ba0703b717f82317f8225540b55ba0ba6b84b53ba4b74b517f82207575418d80f09354303064304363007f80917f80a49435407f81117f8101860706a738717f81a2762a60435933423212305a92a7787493143472321,
0x163007f80904333007f80b5540b55542525213ba4b555425252125205232107f80807575418d80f17f8100a94a74973723a94a74973726525213a94a749737265252165207262117f80635407f81131007f8023a90705870ba5b5,
0x14a77765756905605103a94a76765753542516903a94a767657535447517f81067656039607636017f81409666007f81269051007f8010736430936303104a94a55544715b76b53ba3a94b54a34932406301ba3a94a3493543240,
0x10546751546757870757541437544a314307575414349053071023007f8094902303104903104903104903104903104903104901104901700757766b53753ba3a93966764b54a53756901ba3a96764a53755540a9] 756 trivial (by decide +kernel)
private def b14x23 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bffc03ff0072003ff007f803ff1bffe01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f800fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x23 : NoFit 14 b14x23 :=
  closeBox [] [
0x166007f8126903a90a93907a90876857544931432317544931432310876857541431ba7a97547931432907a97932907a949307f8094932905a92905a92905a92905a92905a92905a929007281b17f81d17f81c51007f80107f816,
0x16317a92a33936430a979475457265252166038717649435468257265252149435465252146051029314325223112123051049469334323049469307f80925135407f81117f8105a90763961760967607a94a659636017f814096,
0x158707f81917f8225540b86b54705ba2b83873544701ba2b838748505458575418d80f47038705468508578718d81808575418d80f17f81a0546b55543ba4b52855541ba4b528502175275418d80f08252107f80758707f819093,
0x131007f8020ba5b50817b86b53ba0b97a97b83877b56ba2b95b83b517f8230935430ba7a96b55b32a33936430a93a669637666051058737668232166023051017669334348223112146023051069334323123069307f80917f80a,
0x163007f8096905a90a95907a90ba6b87875764614901ba7a92b87872961764617872961764610216827877961761214904107a97964907a929607f8122964903a94903a94903a94903a94903a94903a949007281b17f81c17f81d,
0x178278718d81805232107f80835407f8110966617a94a659667605465234232155468225232158768232131048246112146031069657646029769607f81248158707f81917f81a3a90435931430937307a92a339353017f80a093,
0x157646146069607f81217f81435407f81117f8233870823217872855544823212405872855544825872850b51ba2b878718d81824055405468508578718d81808575418d80f17f8100b87874855ba2b83874851ba2b8387485021,
0x10907a901069007281b17f81d17f81c0728000ba3b80517b55ba6b80876b77b55547ba5b83b56ba17f8210963760ba7a96b83b64a6596676087682572652521310354543652521460630310696576143252461121460230310696,
0x107f8122904605102905102905102905102905102905102905a90876857541432301876857541437544a31430ba6b57541437307101ba4a975414349053071023007f8094902303104903104903104903104903104903104903a9,
0x10307432405b55540907a96901506541432301a969015065414323015017f81001073034335407f81114307f80b2307100a97ba6b87872a61764601ba2b87871767872a61760ba6b87871767607101ba2a9787176290360710460,
0x133163051069334323049469307f8095a90437937a94945933434937a908265207278255268738257255202158212107f80709071012107f80817f80607281b17f81c17f81d07f81917f81a35407f8110907a9493690730710330,
0x13103544822525611214603107876966b54b44603105ba3a92b71977874614605ba2b719769607f81217f81417f8231ba2b77871977871977871ba2b71977871ba2b71977871973a90937437a92a3393643052721482252121510,
0x15ba6b71a77871763960ba7a96b73a76875963861765ba2b71a77875961760964613103a97961864614903105ba3a92b71a76871864903105ba3a92b71976876961864614903105ba2b719769618646146029618607f813052321,
0x11764903a92a74903a94903a94903a94903a94903a949007281b17f81c17f81d07f81917f81a31007f80217281508575458728567558767575418d80f17f8100106906a91a75977a93a73870855870ba2b70b54545b46b73a7787,
0x181b17f81d17f81c51007f8010907a93a73870855870b52855ba2b71977874b51ba2b72a71973a90433305932305a92a75874936905a92a76905a90975907a90967764610767964907a92a75871764907a9696078812587197296,
0x117f81d17f81c0728000873766602a77871762854602a75871762a75a90b55ba2b71977874b51ba2b72a71976903a90973907a90767602a75872961764605a92a71762904605a92a71762905a92a72905a92905a92905a9290072,
0x14b52852b77870307103300907a969015065414307f80b2305707100767607107a92a77871762852904605105a92a75871762904605105a92a72905a90b55ba2b71977874b54903101ba2b72a71974903a90907a901069007281b,
0x10823217102421215822855870b76b50ba5b50873b70877b73b517f82317f82217f82107f8195540877b74b52855541ba2b74b52855541ba2b7] 967 trivial (by decide +kernel)
private def b14x24 : Nat := 0xffc03ff00ffc02ff00ffe01fe1bffe03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f801fe807f86dfe003f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x24 : NoFit 14 b14x24 :=
  closeBox [] [
0x158707f81908538717f81a0107316a31432314a32314a37a908d81e05467555138767575418d80f05212147225224112117071015124135415107f81117f8100a37313a95a31436314a31432314a323171008d80307f81617f817,
0x134131007f8025872b81ba2b81ba2b80523216b53544723521511ba6b51ba17f8230987a97b83987876b55701ba7b82a87873b87873b84b53b84b51ba2b84b51ba2b878718d818041771310787685375754671341470310671570,
0x11703101ba5a97872961764722521211704603105a92b87872961764721704603101ba5a92b87872961761704603101ba5a92b85872964603101ba5a92b82964603101ba5a92964605a929646007f81207281b17f81c170085754,
0x15a31436314a31432314a323171008d8031728150a37432317a91a54a31432317a91a54a31437a91a54a37a91a55540857545a45a90a97964601985873961764602b81982961ba6a9072776296576296186476070787772252121,
0x17754a47541ba7a96b51ba2b717f82307f8190a738717f81a07575418d80f0547525511217102a74a42524711512411217103a92a74a41512413a94a435407f81117f8100107317546a31432314a32314a37a908d81e0a37312a7,
0x13a92a74b55754a47542522413a92b81874b55754a47542524b575425205477575425234163132147217f8061102522412b81874754a43544b517f8220a37ba6b77756547a32312ba7a91a44a35ba2b717f8210753a77973876b5,
0x167225214142171065414132147217f80607f8070763967757546521214605107a92961764b51754a47546524712411214605101ba3a92b82a71872961764b54a44822414605101ba3a92b82a71872961765754a4754252241510,
0x107f80946029618629618629606037617f8140717874712a77874713102a77874714603105a92a73872964714603105a92a72964603105a92964605a929646007f81207281b17f81c07280007575434131007f80207f808075754,
0x13754a47542522411a94b54a45542520756541413706100757545a45a90756545971a46a907677565414323107578777607677513f8176541434a30217317217107a92964a349373132146071033112146071049333149317f80a,
0x15101ba7a92a74b51a54a42411ba7a91a54a45540715870527b53754a45546521210964605107a92961763754a47542524712414605101ba7a92961766b53754a47542524712411ba3a96b53754a47542524712411101ba3a94b5,
0x128555428555428555428555428505438575418d80f0a35432317103541431512317106854a43541513a96854a435407f81117f81058707f8190107316a31432314a32314a37a908d81e07f8160546751546757870b77b53a5471,
0x138508758535407f8111ba2b83a878718d81817f81a0a37432317a91a54a32317a91a54a37a91a57a91a55540526820417317105a35433416311432317101210314a354363132171058232158207f80717f8061a5285554285554,
0x12b84a41ba3a94a435407f8113870a57a94a45542417a91a52854a455405468508575418d80f0b87874853545ba3a92b83874854a43541ba3a92b83874854a435407f81117f8100547857541434a32314a323171008d8030b5554,
0x13a94a41513a94a435407f8110107316a31432314a32314a37a908d81e0b86b51ba3a96854a45540b84b51ba2b84b54a43541ba2b84854a43541ba4854a435448535448535448517f8100853a575418d80f0ba7a96b84a41ba3a9,
0x17825a939778758278758225258225212148225212148278718d81807f81917f81a0a37313a95a36311432314a323171008d8030546755873a567575418d80f17f8100317a35431512317104a35431512317104a4143151231710,
0x112148212007f8071413105a92964603105a92964603105a92964603105a92964601a929646007f81207280008575434131007f80219717f81c1728151ba2b70521216b53544822521ba6b51ba17f8230a56527a96a72977875a4,
0x15a96a72975a45a96a73973870855870b76870857545a45a90607102965602961761804606100b73760607765602a617f8140a43a57546521210877977874821213105a93b71977872961764605a9197787296176482197387482,
0x10b51ba2b71974b54a41ba7a91a54a45540a95a4754] 961 trivial (by decide +kernel)
private def b14x25 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bbfc02ff0039003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f801fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x25 : NoFit 14 b14x25 :=
  closeBox [] [
0x111046029607f81217007f80108528737565414158728565455114118728575455134131007f80217281508538717f81a05467555138767575418d80f05212147225224112117071015124135415107f81117f81007f81617f817,
0x12964931ba6a92b81ba2b80526b50a96901ba6a91ba0907b92b75b519c8226a91ba2b717f82117f82307f80901072147232147217f8060547521707874857722521212901706a91a878747217068718d81807058707f819310460,
0x16877762a65a969618607058707f81905212131048567246078757607f81309637617f8140547857545876856541432310a96903101ba7a92b84b56546931432312904603101ba7a92b84872966544931432312904601ba6a92b8,
0x16721214854727870905100757541432310767967766935722527961867764857544931435722522a66961864856544931432315a929649307f8096877762a64935a96961861216877764722521212a64722521215a9696186472,
0x180f04323149314323129071015124135407f81117f81017281502177225212117078729617648257225209374323129071049314323112107f808187241121170510241290510241510241510241510241510241554021752354,
0x18210526b50a96901ba6a91ba2b717f8212b717f82314323149307f80907577225214142171039778777565449114132147217f80618607f81931046029607f81207280007f80107575434131007f80209738717f81a07575418d,
0x107f80846018607f81907f81306037617f8140715870547756541432310877756541432313101976544931432312904607a91972964932901ba6a91ba0547757546527b73977874b57757542524b51838222b80907a91ba2b717f,
0x14931432312907a94932907a92907a92907a91972906a91ba0526b50547755712b77877762b717f82117f8230757767757546521217104b52522411215104b57542522414b57542522b84b50755716b717f8214b517f822252121,
0x17a91ba4b417f8210767757546723524b57544822522b84b50726b717f8214b517f8221544822524601201864824601201864824601201864822524601201864822521202520751977767756546931432907a96931432312907a9,
0x12415102415102415102415102415540905100756541413706100755760715870107907a97546931432522312901ba7a94b55544931432522312901ba7a94b55544932522901201ba7a94b54822522901207a92906a91ba4b5090,
0x105212148225224112118071015124135415107f81117f81007f81917f81a0546751546757870ba5b50877b87b76b51b718182248225212148225209374323129071049314323112107f8084b52411215102b7387471241290510,
0x132107f80817f80607280007f80108575434131007f8020823217a91a77877825917a91a77875827a91a77875822526a91a75822521216a91a74822521216a91a74826a91a778718d81808778527575475118738527575418d80f,
0x16a93876b52857544822521ba6b52850937437542520bf8111ba2b74b51ba2a70907a908281e14323149314317d80c23149307f8092b74b50b55ba7a96906a91ba2b717f82131046029607f812387482252021582252010421482,
0x151024151024151024151024155409051005414168575414118028575414128565414161007646107646078737646007f8130547857543876856541432310857540437546931432316901ba7a93876b52857544934822522901ba,
0x124138748535407f81117f8100827875821210547852544822411981546a96851ba2b81986a91ba0875813b817f82307f8072b848258178718d81808758225209374323129071049314323112107f808241121510241290510241,
0x158575418d80f17f81004323149314323129071015124135407f81107f80128707f81618708232151058728555448224112151058728555448224158728555405468508575418d80f043231710493143151241231290710485151,
0x10917106903106901106a91a75975916907a93a72870905100ba3b85b55542415102b84b568555424168555409637607656029617f814510151241485354485354485354485354110485354241485354485051] 933 trivial (by decide +kernel)
private def b14x26 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff003f801fe807f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x26 : NoFit 14 b14x26 :=
  closeBox [b14x24,b14x25] [
0x13a979617669031029669017008528737565414158728565455114118728575455134131007f80217281508538717f81a0a575418d80f09071015124135407f81117f81007f81617f81709071008d8033a917f81d07f80117f820,
0x117f81a0a575418d80f09071015124135407f81117f8100a55540873a77874754a435415147517f8100ba2b717f8237871977871977871ba2b71977871ba2b71977871970a55540217523546721214854727870a9796576690310,
0x149307f8095ba0217822521213ba5874b52854a47544822522b74b52855541ba2854a45542855872b717f8220b53ba17f8230817213107877824901803a94977875824a778758225258225212148225212148278718d81807f819,
0x10b83ba4854a435448528707f8161870546851876851980ba3a96b51a56856546a31432310b76870857545a45ba3a969617601076079618667646039617f8141728156541434a32314a32314a32314a32314a32314a32314a3231,
0x181a08252124155428548704167151078728537575427134127051027127048717f81718707f81905465118d80f17f81005425107f81107f8160907a908d81e5108240a55540a77874855755a47543a94a74975a43a94a7497287,
0x132151048565414132107f80807f8070b87876b56541431516307b87874b56541432716606305103b81764b54a32712a06605103b81764b52711ba2b878718d8186541436541434a363007f80966007f81205468518768518017f,
0x11ba2b71ba2b77871701ba2b778717078717078717078717017f8170907a91a54a45540867766853872964865605a929618656002177225212147278717607f8130867857541432316544a3143231052521072787176472054341,
0x12b77870a47a96a72973876855757541874851a47542a05a95a42a02905a90a969039759017f81c17281566007f81207f81905465118d80f17f81005425107f8110716b77877b52754a45544b527505425107f8111ba2b71ba2b7,
0x17312905a94931432312905a94932905a929071008d80307281b17f81c17f81d0907a91a54a45540855870765600767b74b51ba6b74b52851ba2b778717607676078748667636038758636017f81407f8130b52855546b72851ba,
0x180871015171014315123171014315123171014315123171015135407f81107f8010b53ba6b56541411ba4b555175434131007f8023a904359314301073139301033107f80b17f80a03169307f8095a90a96915106917a9825010,
0x14726521202a71874824722521202a71874824722521202a71874822521204722522a71874824721202a71874824722521202a718748247225212007f80717f8060a95a36314907103a94a349354314163171054323112135207f,
0x11210727521207103873545434824726523411206102971873546935434824726521412311206102a71873545434824726521512316102a71873545434824726521512311206102a7187354543482652151231120610652151120,
0x161059656136059608738637656007f81317f81406069607f8120857876856757543ba5b54a53ba4b575418d80f17f8100a95a3693543231710354543652141231710354543151231710151652020752521320710354543552231,
0x107f81317f81406069607f8122b86b51ba4a56b53ba6b50546b47ba3b56ba17f82117f8224a55540b52855ba6b77873760546750757767756761728150ba7b87875764b52751ba2b878729657678757607f81617f817396061760,
0x10905100ba5b50b73760967763a95b74a749738717f8176b81863960606107965613603a95960b7376560] 790 ⟨e14x24,e14x25,trivial⟩ (by decide +kernel)
private def b14x27 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007fa03ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6dfe80ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x27 : NoFit 14 b14x27 :=
  closeBox [] [
0x11944931432905a94a42905a92905a92905a92905a92905a929007281b17f81d17f81c08717017f81707f81117f81051007f80107f8040a47547a91a47a91a47a91a417f82017280c08535478748568435468478718d81817f81a,
0x117f81c17f81d31007f8020907a95a45540853540b45ba2b83874854b41947541ba4b44a41945a90761873964853544603a92964a43546903a94a46903a90943907a90937432310437932907a94a43541432907a9693078809354,
0x181b17f81c17f81d0728000545436304a47541432304854a43541434a43a90433304a47544931434a41945a91940945907a90437304a43544931432303a94a41434902303a94a41434903a94a44903a94903a94903a949007281b,
0x181c17f81d0107903a90a949339017f81d1432301433402307100437307107a94a47541434902303103a94854a43541434902303103a94a44903a90b45ba2b83874854b41947542905101ba4b44a41942905a90907a9010690072,
0x148515117f8104913104906a91ba6a91ba6a91ba6b80ba7a96b84853541ba4b40b83ba5b817f8226a91ba17f8210b43b817f82331047031047031047038717f8170437936312905a949314323129071008d80307f80107281b17f,
0x14b44722b83876821206107214b44722b83876821206107214b44722b838768247212005131007f80204339363132107f80807f80717f80615107f81117f8100907106a91a42845916906a96b85b45a43942845540853517b8387,
0x17a96906a91ba4b417f82107f80907280005131007f8025542525542524820825210907a97b87876824917212906101ba7a96b83874824727212901ba6a92b83874824721ba2b83874b44822b80907a91ba2b74b417f821610721,
0x115161004323175454323108768568717607679618619c8141ba4b45542524822b868717646109369607f8120857871766854603107b878717648555425246078717648548246068717646068717646007f8131ba4b42b80b83ba,
0x180a1431514a43544a43544a43544a43544854a43544854a43544a43a90435932314a43544931434a45a90a97915103946917a90905100a45542516413106901106a91a43945914907a95a4554085354096693143631290660710,
0x107f80407f8110b42b80847b47542b87874855b42847542b87874855b42847545b417f8212b83874853874853874853874853874854b42847540b87b47547435ba2b83874854b44a47541430437315104a475449314333149317f,
0x117f81d17f81c51007f80117280c0907a91a87871717103b84b41717101ba2b84b41712b878718d8180a47a91a47541a47541a40b47541ba3b95b47543b95b47542b84b41a47547a92b84b41a47541a47541a47a908d81e17f820,
0x14a43546904603a92964a43546903a94a46903a90943907a909667609666007f81247038702157225212117068747225212117068747217068717017f8173541943542905a94a42905a92905a92905a92905a92905a929007281b,
0x14a41945a91940945907a90437304a43544931432303a94a41434902303a94a41434903a94a44903a94903a94903a949007281b17f81c17f81d31007f8020b45ba2b84b41947541ba4b41945a90ba5b46b87875765601ba3a9396,
0x17541434902303103a94a43541434902303103a94a44903a90b45ba2b84b41947542905101ba4b44a41942905a90907a901069007281b17f81c17f81d0728000545436304a47541432304a43541434a43a90433304a4754493143,
0x11a47a91a47a91a417280c17f8200547b41ba2b84b41ba2b84b47540407105600543521217871766722521216606871764726871766600963a90a949339017f81d07f81207f8131432303541434603402307100437307107a94a4,
0x16905703107a97b81a87875916907a97b81a81987876a97b81a87876a93b81a87873b84b41ba2b84b42b878718d81807281b17f81c17f81d17280c0a95a31432317107a91a44a31512317107a91a44a31517a91a47540a47547a9,
0x117607f81355425255425247225247225201072147232147217f80617281517f81715117f8100437936312905a949314323129061008d8030728000a45542516417a95a455435164131007f80207f8010907106a91a8787591671,
0x139617f8140b86b47545432310907a96931432316901703101ba7a92b85874b45542522904601ba7a92b81764b45544934722522901ba6a95874721ba6a92b85874b41ba2b84b42b84b50907a91ba2b84b417f82107f809310460,
0x17100907a95a455409637607639617f81407646007f8133870526721214726870a67a47545432310a45437546931435a92a67964a47544931437a96964a45544935a96964a44935a969649323169649307f8094935a9696186076,
0x17541430437315104a475449314333149317f80a1431514a43544a43544a43544a43544a43544a43544a43a90435932314a43544931434a45a90a97915103946917a909051007038706079618666029618617066078717017f817,
0x123112117071014323112171012147217281517f81721007f80151012107f8083524850b56527b87875727b87874b43b84b42521ba2b84854b42b878718d8184a43540547b41ba2b84b41ba2b84b47540107317107547431514a4,
0x10874854723523874854723874723520217523547521217104853546521212100315432317101213524853870727876750a43a97544933432300907a95a454323107f80b610143231121610121610143472252] 1214 trivial (by decide +kernel)
private def b14x28 : Nat := 0xffc03ff00ffc03ff80ffe01fe1bffc03ff0072003ff007f803ff1bbfc01fe80b9403ff007f801fe007f803ff00ffc6dfe80ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x28 : NoFit 14 b14x28 :=
  closeBox [] [
0x159435405232147207427058708656067648256018627609666007f81207f81948237252107f80707f8113544a41943542905a94a42905a92905a92905a92905a92905a92901a929019717f81d17f81c51007f80117280c07f804,
0x14901a949019717f81c17f81d31007f8020876827726525212521211872747542524a41947544a41947544a41947544a41947544a41945a90763962745606765603a93964a43546904603a92964a43546903a94a46903a9054575,
0x14a43541434901103a94a44903a901069019717f81d17f81c1700545436304754a43541432304a43541434a43a90433304a47544931434a41945a91940437304a44931432303a94a41434903a94a44903a94903a94903a94903a9,
0x135212147217f8062b80b87872b43745b738717f81a2b86b40ba7a96b77b41ba2b717f8214b47540a47543ba4b44a41947542905101ba4b44a41947542901101ba4b44a41942905a90545432303104754a43541434902303103a9,
0x13874b44712b738727447164131007f8020437936312907a949314349123129071008d80307f80119717f81c17f81d17280c0546b43745823722b85b76875823726522b85b74b44823726522b84823726520b7672752121710472,
0x181314323107f80b07f81918727455425255425207f8082520723977874b427475469314367243142129061014325223132147217f80609738717f81a15107f81117f8100728000ba7a93b73a77973874b42744711ba1a92b7397,
0x12521512311217101a97544937432314a47547434a47544a47545434a47544a47544a47541431ba4a40907a908d81e2b80b43947ba5a97b73977877b44713b719c8234b517f8220907a91ba2b74b417f82146018646018646007f,
0x115121046029607f81207f8190715870a47541433a96931430547437935a96961760437936903107a94a47546901ba7a94b44a41946931432907a96932907a92907a92907a92906a91971ba6a91ba4b40a47a97a4194754493743,
0x107781e6a91ba4b40907a93970977874717b719738707477225257167448237257113f81715131046029604981b1ba2b81ba2b84820717b71976871918180907a908d81e0717875723b71998234b50726b74b417f82117f822252,
0x113f8170763b719b8234b52522b84b54822b84b50726b74b417f82117f82225248225248225248218646007f8130a97977876741ba5a97b72a73977870723976747721458177871977871977871970723977875720bf8160907a9,
0x16961764b46743706601ba1a92b71977874712903706100907a95a45540877753973875753540715870725760747876747a939778777607277477213f8171976871976871970765720bf8166a91ba4b40b7776076772571274372,
0x177639646029625212146051029617647133149314325233112123051018749314347133149317f80a1434754a43544754a43544754a43544754a43544754a43544a43544a43a90435932314a43544931434a45a9090510074787,
0x16964934605a969619717f81d17f81c66007f8122b86b40907a96b77b41ba2b717f8212317101517101517101517101517101517101517101517101517101514b47540107317107547431514a4754143071787586776482387396,
0x10755760826522b81864823726522b81864823726520b767217f8060763746765605b767656071012135207f80856007f8130317917107a95a47545931433313ba4b41a45933ba5a90a93960317936312907105a9] 773 trivial (by decide +kernel)
private def b14x29 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe80f2403ff007f801fe007f803ff00ffc6dfe80ffe03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x29 : NoFit 14 b14x29 :=
  closeBox [b14x28] [
0x15212905605102962523511212904605103512905102905102312905106a31532301106a31532306a31536a31532314a315317f80a1a91a47544a37a91a47547a91a47547a91a47541a47541a47a908d81e17f82017281517f817,
0x17545ba3b95b47541ba2b77874b41a47542b71977874b41a47541971a47a908d81e17f82007f81907f80407f8110873745547876753741547876753747878240a47a91a47541a47541a40a33537a95a3076772521560510396652,
0x11974a46903a90943907a90937432310437932907a94a43541432907a96930788093541943544931432905a94a42905a92905a92905a92905a92905a929007281b17f81d17f81c51007f80117280c0a47a91a47541a47541a40b4,
0x14902303a94a41434903a94a44903a94903a94903a949017f81c07281b17f81d31007f8020b77b41947547ba2b74b41947542b74b41947541ba4b41945a90ba5b43a92b73a77874a43546905ba3a92b71977874a43546901ba3a9,
0x10a47541947542905105a92a74a41942905a90907a901069007281b17f81c17f81d1728150728000545436304a47541432304a43541434a43a90945907a90433304a47544931434a41945a90437304a43544931432303a94a4143,
0x11ba2b77871764b42b77871766600963a90a949339017f81d07f8121432301434603402307100b43547b75b41ba6b74b41ba2b74b42b77870b41432303105ba3a92b71977874a43541434902303101ba3a92b72a71974a44903a9,
0x15a90a96970106901106901800a96907a92a72965764a44903a92a74a44903a949031007f8020605762a75a929051007f80107281b17f81c17f81d0977a91a417f82017280c5870877b76b41ba2b74b41ba2b74b47540b74b4660,
0x12516417a95a455435164131007f80207f80117281507281b17f81c17f81d17280c0a95a31432317107a91a44a31512317107a91a44a31517a91a47540a47547a91a47a91a47a91a417280c17f8200857540a92970857544a4194,
0x138755448225238755414348225238755448225228748225208272112028758224203132107f80817f8060875822521211804822901806a91a768718d81807f81917f81a07280015117f81003171008d80314323107f80b0a4554,
0x138708578215132158768555478225212168555448268558709369617603171054315124146071017655425215133112146071038717655448225215112131038755448225215112146031017646017646007f813387554482252,
0x17871974a43a90435932314a43544931434a45a90a97915103946917a90b43547b75b41ba6b74b41ba2b74b42b77870905100763966931434603a92966931430907106a91a43947907a95a45540547517317101516100907a93a7,
0x16855753943544514417a93874855a43544514412100303434a44903a949021007f80411007f80207281b17f81d17f81c1728154a43540877b76b41ba2b74b41ba2b74b47540b77b45ba2b71977874b45ba2b71977871ba2b7197,
0x12b74b42b74b42b74b42b74b42b74b42b74b42b74b50437b41ba2b76b417f8210a47a949329051007f8045a45430767605102a72961764932312904607a92964931432905a94a42905a929051023117f80a07f80b07f8010a7387,
0x14750a94940547855872a71974a43a90a96940106901105a96901500933430436937a93a75973876855a43943545436526a91874854755a43546520907a95a47543521203520217106a95a454323112107f80817f8066a91ba4b4,
0x1085787] 776 ⟨e14x28,trivial⟩ (by decide +kernel)
private def b14x30 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff003f801fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x30 : NoFit 14 b14x30 :=
  closeBox [b14x15,b14x16,b14x20,b14x21,b14x22,b14x23,b14x26,b14x27,b14x29] [
0x175414333007f80b04232107f80875412114075424212114075424212114075424214075414021024111007f80208555417f81007666017646061014154071034135407f81128707f81618782517f81a82417f81707f80e17f80d,
0x11532421406303a94a34931530ba3b83875b57544a35436825726421415215302b84b575435354324214053017f80a05434152131075424214152163031075424252114075424214063007f809087682572642341521754642141,
0x16961762317a92966a35ba7a92b85ba7a95ba3b80ba5b50b57b46545b83b55b45b817f82217f82317f82107f8010303104a31535217303103a96544a31532425214901406303103a96544a31532425214901406303a96544a3493,
0x15a93970413106901103a94a74974903a94a74973a917f81d17f8202870607103764705603764607100b56b80907107a92a04905ba7a92b85ba7a95ba3b80ba5b50107b05b83b55b45b817f82217f82317f8210728000b56b8060,
0x107f80e05457438768418705437475458768437475418737417f81768475482617280c0413106903106906a91a75977a93a70a57546a43545a50543a56a455417f8105ba2b75ba3b70b77873ba4b85b73ba17f8236a75a92976a7,
0x10967605107a93a636017f8140a97a778728237258707657207f81668218656007f81309666007f81248265212125165252165204272145455262117f80625135407f81117f8100903a917f81d17f81c51007f80117f82007f804,
0x10547653606a93a659636017f8140b74b52854601ba6b778737678737605467507577677519767617281517f81705232148567278757607f81656007f81309666007f81208278768567575435225152125275418d80f0a45a9396,
0x14711b92b81874b51b92b84b51b92b74b54712b71874712b82b71874711b92b82b71874b51b92b82b74b51b90a97b97b53ba5b93b517f82317f82117f8227a91a57a91a51437a91a54a31437a91a54a37a91a5554086587576396,
0x13434702301b96a92b82b71876b51a45544a33434711b96a92b82b71876b51a45544a33434711b96a92b82b71876b51a55544a33434716a92b81876b51a55544a33431b96a92b86b51a54a31b96a96b51a51b92b76b54712b7187,
0x117f80a04333007f80b0a363007f80931007f8020525216521216542521a43a57545a45a90317102305106a32317a91a46a33432907a94a31ba1b95b50a95a45543437a96b51a45544a33437a91a54a37a91a56b50b75876b5554,
0x167131057007f8010a45a96905a969061017137071057107f80448717f81718707f81907f81682a82982817f8170106a03a96a07108270437303106a31434902303104a34902303104a34907a908d81e0728000435a30a97a3530,
0x129071048232171032158207f80717f80607281b17f81d17f81c07f81117f8104870a07a94a46905101a927129027051027127051007252178728237252105455164135405435164155435107f81132147232157207f807310470,
0x17541944a94a41a905268204275265438255234238202135207f80809666071029617632146071048232171032158207f80717f8060767967a93965762972967a905268205279238255238202135207f8080907a94a3491631321,
0x119469315323123049315323107f80b0826521215105877544823311212305102b82b74b41a47546932305103ba5a94b41947542312303ba4b419469307f80917f80a17f8221ba4b47541947541947541ba4b41947541ba4b4194,
0x14b40b82873b75876b45a47543ba3b72856b41a47541531435930ba7a96b45a46543935531433ba4b41a47543931430932315105a97931532312905103ba5a94b41a46541532905103ba5a94b41946546931532312905103ba4b4,
0x182c82b0a45542516413106903106906a91a43947a95a45540853540ba] 841 ⟨e14x15,e14x16,e14x20,e14x21,e14x22,e14x23,e14x26,e14x27,e14x29,trivial⟩ (by decide +kernel)
private def b14x31 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bffe00fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x31 : NoFit 14 b14x31 :=
  closeBox [] [
0x16301b92963a349363007f8090ba3a13306ba5a65b54a36ba5b575414333007f80b4b50a05ba17f82217f82129666107f81224275414075414075414075414075414075414075414075414075446114071008d80307f80e17f80d,
0x112114071018147158718107f81917f81a0873762854845611a87872a61760b83870826421406b87b54847546b85874b56b81a817f81a05434212175458234214071058217158707f8196b50a66a30307a35936301b92963a3493,
0x178757151007f8010b57b81a86b53a54a46a11ba7a96b53a565418d80f0a17a97a86871764a46a14613a91a82a64a43a94a42a16413a94a435407f81117280c08555417f8101a8021782242181471121140710754482242181471,
0x11432424717217104717104717104717104717104717104711728154b51b94b51b94b50827b87822a11811ba6b84b51ba17f82212124207f8080a45a917f81c2a151023051023007f80b23007f8090a83a917f81d14007f802085,
0x168717646107f81312107f8074b51b94b51b94b51b94b54932301b94b54931b94b50a35ba4b417f82217f8210a45a917f81c0b81b94b56821217a93b81a8387685682121085787043342721140710754143242721140230710754,
0x117646107f81312107f8072301402544b52b84b50433427544823424820ba3a60ba5a47a32a113f8200ba5a30a17a93a86871766a14617ba7a92a60a17a36a113f8202304932a96a36a91a86a36a91a86a36a91a82a113f81f482,
0x17a86871766a14617a92a60a87a36a11468202304932306a91a84a43544932306a91a84b54936a92b81a84a42a113f81f23049323049306181b2304932304932304932304932304932304932301401a94a43544b54822b81a8687,
0x13424820a36a61764610857870a96a16a90a47a93a87a64a47a93a60a37a65a47a32a113f8203544b52b80827a86871b681817629617629649306d81b1728150a47a35a93a619981407f8120a96a17a90a33a85a47a95a30a17a9,
0x14711213104713104713104713104713104713104713870826421217872852424717872854847540817a85a03a95a03100a17a91a82a77876856a36821213a91a86a31534436422302854846543434a30826b83876b5285754482,
0x13a917f81d66107f81246171008d80307f80e0876847541a47541a40b97a91b84a46a17ba3b84b53b84b52522b84b55543421ba2b84a44823421211ba4a448234212148225234255448234248204075434262114071012107f807,
0x107f81117f8100767876a63765617872a61760a37a67546a31437307544a31433304a30936307107a93a15a63a35935a63a35a63a36305a62963a34936302963a34934616302963a349363007f8092960967a93a12617105a61a1,
0x131028547158707f81917f81a1a50213106524711213102524711213104713870521213106826524711213103874852524711213874854713874853874853874853874853874851a808265212131068547158707f81917f81a354,
0x12a118147123071018147146171017618147146171017618147146171018147158707f8195540857542521213874857542524711213103874853542524711213103874854713870546851a8021782252471121310482252471121,
0x16ba1b95b52ba17f8214930a32a15a917f81c3a35430433304a317f80a07f8023101812854715872855872855872851105872854715872855872855872851a817f81a0963766935434616305a92964935432a12402307101a9143,
0x112158207f8070a66a43a917f81d17280c07646107f81371017618146171018171017618146171017618146171018158707f8190a17ba3b83875b56854713103b83874b56854713102b83876854713870717105a03100b52b80b5,
0x108d8031a817f81a0717107873762855717105875a63762851717105875a63762851814617105873761814617101812857540a47542522a45542526820423820a455425255448225212007f80817f8060a43a17106a9396376461,
0x10966617105a93a83875a64855716617107875a64855716617107871764851716617871764857874852847540a46a60305433304a30a37a67a475449314363007f8092960a83a917f81d66107f81207656107f81317280c461710,
0x125212125212007f8084a42a151023007f80b23007f80907280007f8020a97a42a151007f8011b94b40527213102524715876855821816b84b51ba17f8220a83a917f81d0a45a917f81c17280c0a97a475418d80f07f81117f810,
0x17a91a87871764857a47541434612307a91a83872a64854b47a47544931432301b93a91a84854b47a46544931432301a91a84854b46a46544931432301b91a84b46a46541430b86822521211b97a93b81a83876821210547a4554,
0x117f8215a63760545a43a617f81407646107f81307f8113870a45540853540217826524711213107874854822524711217874854717874857874852846540a03a86a45a03100a07a97a42a16100432305b47a46545432304a30a1,
0x10a97a76a43540b46b80a17107ba1b85a85a63a47543a16ba3b84a85a61a46ba3b84ba] 1130 trivial (by decide +kernel)
private def b14x32 : Nat := 0xffc03ff00ffc02ff00bfc01fe8effc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x32 : NoFit 14 b14x32 :=
  closeBox [b14x31] [
0x18074a33304a30a97a35933a15a62963a34936615a629618606171038656107f8133a34936303a36303a363007f80947246171078717171078717171078717171017171017178707178717171017171017117281517f81707f816,
0x181a0a73a917f81d2540a97a74a417f80d15407f81117281507f80e0a77a91a77871a77871a717f8178240527541430546421a444217f80d05414324207f80e25267212067212067212067212067212047212002077278757207f,
0x180307f8020a55a917f81c1a517f8100a73870855870826520827521216871762a23824616a77872961761a96a77871766611766611764617101210a47a77875a639617666171017666152171052135207f80817f80607f81917f,
0x14ba1b95a96a75872b70a66a13ba17f82317f8210a63615761a52853543b76a75874b53b74b517f82218107f81917f81a0a97a71a54a455417f80d0a77877a61767615a07a97a77872961766615a97a778717666117646171008d,
0x13107a92b76a75871a52855544a31431812303104ba1b97a92b76a71a52851544a31432a11814ba1b97a96a75871a52851544a32a12b71a52851815ba1b94a96a75871a52852b71a52852a15ba1b94a96a75871a52852b71a5181,
0x155465212007f8080877a77871a57a97a73877a738748212107f80707e8130a97a73871764821817611217107a73874825611214822521215815612a617f81407280008151007f80107f8120a57a96a75871a52857541432a1230,
0x11a52851544a31812b77a76871764b51a52852a11812b74b51a52a17a76871760521210a57a94a47547522a15217a96b51a57547522a14615216b51a57547522a15214b51a57547524b56524b56524b56524b55546524b56524b5,
0x17a76b53a575418d80f0a75a03100a73870855870a97a73764610a77a32a11406307107a97a72a11814a06100817a16107a96876a61761a52857541432a11812302b74a76871764b51a52854a31432a11812302b77a76871764b5,
0x14a448234207f8080a77875a47a97a73877a738748212107f80717280c18117f81a0a77877a61767615a07a92b77a77872961764b56546611405a92b77a778717665466114017665446114071008d80317f80d07f80207f8190b7,
0x17101817101817101812b77870a55a97a75872a65761a52851a45a96a75870a75a03100a73a37a73a35430a75a317f80a04323007f80b0a73874a42a158167151007f8015540a73870826421214822426540426821210877a7387,
0x10873b74b525417f80d2b74b52855541432304a30a77a35435a77873543a35431a74853543a35434853542404b51544b51544b56b70b77876ba3b70a13ba17f82317f82163007f809710181710181710181710181710181710181,
0x10a73877a455448225212125212007f8080a77a465418d80f17f81018117f81a51023014323014323007f80b07280007f81107f8020a97a42a158167151007f80117280c07f8191728150876847747541a47541a417f80d054143,
0x11817102b74b41817102b74b41812b77870547a45a96a75870767b77b40545b47542b75b417f8212b74b42b74b47540a75a03100a76a43540a97a77a42a17100877a77a47a76a47541432301432301430a73870a4554052682121,
0x10545b47540305432304a30a43a17ba3b74b46a475414363007f80917280c710181710181710181710181710181710181710] 746 ⟨e14x31,trivial⟩ (by decide +kernel)
private def b14x33 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff8072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00bfc03c9007f803ff007f801fe007f803ff007fa00fe007f86cfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x33 : NoFit 14 b14x33 :=
  closeBox [] [
0x17541407541407544611402a675446114071008d8031728150105611213207107872a65722421714611407107a91a82a64722421714611407107a91a84721717a91a878707178717171017171017117281507f81617f81707f80e,
0x107137555417f8100a738717f81a0a93a64610717a77a607f8124612a64612a67a908d81e0a67a96b75a72a66765611ba7a92a61ba6b50a63ba4b52b717f8210107617106765612a608d81e754140754140754140754140754140,
0x117f8221212521210542420a73a90717a76a904359303069314317f80a0a77715103a949323014307f80b07281b17f81d14007151007f80117280c12124207f8080717a778727547475418d80f07f8190717a738747435407f811,
0x181e0875743547876755741547876755747870715870a73a90717a76a90717107a72303a949314349315309363014317f80a07281b17f81d14007151007f8011212523544b51ba4b51ba4b50727a77716a77a91ba4b51ba4b51ba,
0x17823811217107544822421814711211407102a71814715a92a758718107f81917f81a0a67615a93a66612a61764612a646171008d80307f8160873867a63767a95873a61764610107617a91a77a607f8124612a64612a67a908d,
0x12a75871ba6b84b51ba17f8220957a96b82a75877b56a55957541ba6b87b54a57545b57545b52b85b52b81ba4b52b81ba4b575418d80f01057151078757164124051064134035407f81108555417f8100876845a878718d818042,
0x17544931431402305101ba3a94b57544931431402305101ba3a94b53544932305101ba3a94b54932305101ba3a94932303a949323007f80907281b17f81d14008578757151007f8013544b51ba4b51ba4b50a92a75871ba7a96b8,
0x11ba7a92b81a82a74711ba7a91a82a73870857872853545a83a74b53ba3a90a97932301953545931432304b51954931ba6a90427434933434931532430857872857546826421211405103a91a77544931432421402305103a94b5,
0x11717871710105617102a65611a86872a61714611a87872a617146171008d80317f81707f8160873863767a67a93a64610107617a607f8124612a64612a67a908d81e17280c0a77a91a77871a77871a70a87a97b85a82a7471310,
0x12a77874a47841ba7a96b81ba4b417f82207f8110a455417f81005468418d8180427823811217104821814711217102a71814715a92a758718107f81917f81a0a67615a93a66612a61764612a646171008d803071710787171787,
0x14b54a43841544824713105a92b82a77874a43844824715a92b82a77874822b87874820106717873a617648257166152124217f8064b51542844824712a75872b817f8230877841a76876b44ba7a91a73ba4b417f8210ba7a96b8,
0x149323007f80907281b17f81d0728000847874a448455438157124151007f8010ba5a97b82a77874b51b44a42847546822411213105a92b82a77874b54a43546824712411213101ba5a92a74b54a43841542524713105a92a7787,
0x17a93a64934601ba7a93a64600437840847547430bf80e68717646107f81307f81223049315349315349303054317f80a0417542414a47542415104a47542412305103a94a45544932412305103a94a44932305103a94932303a9,
0x11a77871a707478705467417281517f8170b47b85a82a74713101ba7a92b81a82a74711ba7a91a82a73870413540407845406100847872843545a83a74a43a90847543946a90437844616872a61764610617a67ba7a97a64933ba,
0x10a73876845747547a91a718757407158768418707f8166847540a77a91a7787] 791 trivial (by decide +kernel)
private def b14x34 : Nat := 0xffc03ff00ffc03ff80bfc01fe1bffc03ff8072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffe03c9007f803ff007f801fe007f803ff007fa00fe007f86cfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x34 : NoFit 14 b14x34 :=
  closeBox [] [
0x15610a777176107f8120107617106765612a608d81e2a64612a646171008d8031728150105617107a91a87872a61714617107a91a82a61714617107a91a81717a91a878707178717171017171017117281507f81617f81707f80e,
0x13a949323007f80907281b17f81d07280007151007f80107f8190a738717f81a0a93a64610717a77a607f8124612a64612a67a908d81e0a77717107a91a737265212165212102135207f80835407f81117f8100105617105a92a6,
0x107f8160546751546757870a73a94935430432310406100a959363007280007f80917f80a04323007f80b07151007f8015540715870757716100a73a90717a76a90547757541430757541433304a317f80a0a7787775754143230,
0x180817f8061a84853874853874853874853874853874853874850855a878718d8180a63764617105a92a75871766851814617105a92a75876851815a92a758707f81917f81a35407f8110107616a61764612a64612a67a908d81e,
0x11764611217102a665246112171065212117f8062521ba4b55a575418d80f17f8100a67764617a91a82a64617a91a82a67a91a87a91a83870826520717617103a63765716611764617101210612a637666152171035252135207f,
0x158707f8195540a87a92a73874854717a91a82a738705468508578718d8180817104717102a75872851814715a92a758707f81917f81a0a67615a93a66612a61764612a646171008d8030b838758508258707f8190107617102a6,
0x11817a91a77870a77877a91a77a91a77a91a71728150b86b56851ba5a92a73870b52b81ba2b82a75874b52851ba2a75874b52851ba2a758728558728558728517f81a0855a878718d8180ba7a92a76b51ba5a92a74b51ba5a92a7,
0x10107616a61764612a64612a67a908d81e07171078717178717178717117f8170867617107875765617103872a61765610a97a676107f8122a64612a646171008d80307f8160a93a61764617107a91a72a61814617107a91a72a6,
0x15871ba6b84b51ba17f8220873a76a47546827523a959475435275435248235248212125248212125275418d80f07f81117f8100876845a878718d81817f81a0877823811217104821814711217102a71814715a92a758707f819,
0x11432303a919475449314325219455425212125212007f8081715103a94932305103a94932305103a94932305103a94932301a949323007f80907280008578757151007f80119417f81d17280c1ba4b40a92a75871ba7a96b82a7,
0x14b41944711ba7a91a82a73870a93a77873a93a76a44943a96a45945540853540b46540857873a73a90307104933304931431502306100b45430307433304a317f80a0a75a87876821210547947542521215103a95b4194754493,
0x12a646171008d8030a64617107a93a646112165205252125247217f80601056171008d8037541947541947541947541947541947541947542a61947544612a61947544612a61947a908d81e17281517f8170b84b47541ba2b82a7,
0x10717a76715103a949314323014323007f80b07280007151007f80119417f81d55425212125212125207f8080717a778747527475418d80f0a738717f81a17f81007f81107f8190105617105a92a65610a777176107f8122a6461,
0x17542b71a77874b41947542b71a77871947541a71947a908d81e0873745547876753741547876753747870715870a75753540717a75876a45942745540a77727717a76717101212521212521210a73a9087771121610030693143,
0x10a77a91a77871a77871a70873b77874b4] 768 trivial (by decide +kernel)
private def b14x35 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc02ff0072003ff007f803ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6cfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x35 : NoFit 14 b14x35 :=
  closeBox [] [
0x178717117f8170907a97915614907107a92962915614907107a92962915614907107a929629156149071056109676107f8120613967917a917f8202963a94903a94903a94903a94903a94903a929149071008d80307281b17f81d,
0x164217f80648435448568717668717668717669607f81206139617f8143544a53a917f82017280c08555417f81008768438178718d81807646171029617618146149071018147158707f81917f81a17f80d071710787171787171,
0x117168748538117178738157151007f80109637659609044031069617646107f81335448558435448558435448558435448548468717604075434234049014008545468758435417168748538157124151007f801482342682021,
0x16a91ba0907b93b819c8236a91ba4b417f82117f82207f81201072124252124217f8060b86826421211401ba6a96b51a528575424214065418d80f04035407f81151023011023049307f80914007f802085454584354687485154,
0x157264278728548475434307f80b09354317f80a0963767876856871764610a96905101ba7a92b86876961764b54614902305101ba7a96872961764b54934614902301ba6a92964b54931ba6a94b51ba4b50826b84b50a96901ba,
0x13427871762856546937434823427872961762856544a34937434823a96872961764a34934613a929607f8127431214a32423a92966931534821216547432424a34821213a96931532426547434a33a969315304035407f811082,
0x148225209677646149071029617646112107f8070763964903a917f8201544711211403104714903104713104713101a9471490310471310471387082642121787285482242471787285484754090310084787176461042743682,
0x131025247112131047138708265212148225247112138748525247112138748547138748538748538748508538178718d81808265212131068547158707f81917f81a35407f81117f8100217424711402b8387485754482342254,
0x135425247112131038748547138705468508578718d81807646171029617618147146149071028518147158707f81917f81a0515851ba3b838708748238517f81a0543515b517f8221214b525235175418d80f021310652471121,
0x117f80a31018128547158728558728558728558728511058728547158728508538178718d81817f81a07646171029617618146149071018147158707f8190a53a917f82007f802554052721310787485754252471121310387485,
0x178717178717178717108757224278775447224217114078775447217114078775417114071008d80317f81717f80d07f8020a96913106917a90903100b87b56851ba3b83874b56854713102b8387685471387093543043330493,
0x16b51a517f8201a575418d80f01057151078757164124051064134035407f81108555417f81007281b08768438178718d81809677646171029617618146171018158707f81917f81a01076129617646129646171008d803071710,
0x14822426b848201072124242117f8062424826b81b90ba3b817f82317f8225102301102304a32304a323007f8090306a31432304a36a908d81e17f82014008578757151007f80117280c0a53a90b86b52851b97b86b51a51b97a9,
0x15a92b878729617628568729617668729617629609666106171029656129646007f81217f81424248209666152124217f8063544b51ba0217106824711217107b82b73874824711217107b87874824715106b85874824716b8587,
0x17877967a91976877967a91976873967a91976873961764612961764612967a90826421217872854822424717872854846540ba4b50b83ba0ba3b817f82317f8223a90427434a33434a30877821766853547872961764b52851ba,
0x117171017171017117281517f8170217427544823424820a939637646171029617646112107f80708555417f81004035407f8114711211403104713104713104713104713104713104711983870841403107876a45845617a9197,
0x138748538748508538178718d81808265212131068547158707f81917f81a35407f81117f81001076129617646129646171008d80307281b061710386561710386561710296171461710787296171461710171710171787071787,
0x108748238517f81a0107306a31432306a94a31ba6a91ba6b517f8210543515b517f8221213104b525235175418d80f021710652471121310252471121310471387082652121482252471121387485252471121387485471387485,
0x181a07646171029617618146171018158707f81955405272171078748575425247112131038748535425247112131038748547138705468508578718d81807646171029617618147146171028518147158707f81917f81a0b8387,
0x11ba3b83874b56854713102b83876854713870ba5b50b56b80b86ba17f82117f8224a53a90a35432306a91a54a31436a91a54a36a91a517f82031018128547158728558728558728558728558728558728508538178718d81817f,
0x14a31432421212307541432427541434a30a37a96a008d81e17f82008578768575414363075414325417f81055414307f80b33049007281b4713100857871761a47544612961a47544612961a47a90ba7a93b83875b5685471310,
0x10964606307a97965a34617a93964612964a34612302964907a90537543433304a34903a94a33300425212427541433304903a90437423210427544a33433425214903a91a575414324207f8087544a3143230754143121754] 1211 trivial (by decide +kernel)
private def b14x36 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc02ff0072003ff007f803ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x36 : NoFit 14 b14x36 :=
  closeBox [] [
0x178717178717178717117f8170907a97915614907107a92962915614907107a92962915614907107a929629156149071056109676107f8122967a94907a94907a94907a94907a94907a94a44903a929149071008d80319417f81d,
0x152124217f80615307f81141023049307f80907280008478748455438157124151007f8010417543414a56a43a917f82009455417f81005468418d81807646171029617618146149071018147158707f81917f81a07f802071710,
0x11944936a91ba0217106824711217102b87874824712b87874b54822b817f8232b80b87844612415103ba7a96871764b44614902301ba7a92964b41944934906a91ba4b417f82107f81207f807482087784642171221710687171,
0x16872961761944934612414902301ba7a92b86872961761947844934614905101ba6a92b86871761941844612305101ba2b86872961764934612306a92961944931ba6a92b86871764615101ba2b8687176461230510493230296,
0x180b03054317f80a0413540847541432416307103875845544824712411217103871845544822524712411217101542524712417101544712415104844713874820547846871764610847542415107871761947844612305107a9,
0x14901946a91ba0826b80437847547434b417f82117f8220437847545432415217107873846824711217102b87874824711213102b87874824712b87874b54822b84b50543416b417f8212b817f82312107f80723015307f81107f,
0x17874b54822522b84b50426b417f8212b817f8231874822522301201534822522301201532522301201532521204821204820847436871767846876961764907a96961764614907a92961764614907a92964907a94907a94907a9,
0x16100843430413540767876961764824614901ba7a92b83872961764824614901ba7a92b83872964901ba7a92b83874824901201ba7a92b84822524901201944906a91ba2b80907a91ba2b717f8210427217107875822524712b8,
0x13301ba2b84b419415344333007f80b25248212125248209677646149071029617646112107f8070417a44903a91a417f8201a94711214903102b84b4194554143471241490310471310471310471310471310471387040784540,
0x117618146171018158707f81917f81a07f80207281b07171078717178717178717117f81706138676171078757656171038717656109676107f81229646129646171008d8030903100764612966931430b45ba1a93b84b4543490,
0x15102304a32304a323007f8090728000547a455424151007f80107f8110a36437a95a30a45547a32412305107a94a31432412305106a314323017f80a4a36a908d81e17f8200a95a438455417f81005468418d818076461710296,
0x12b84b56a44844a31533431ba7a92b84b56a44842544a33431ba3a92b84b56a44a32301ba3a92b84a31532301ba3a94a31532304a31532432304a30437846871764610417a47845a96872961766a44615a929646129646007f812,
0x12304a31a417f8202303102b84b45541434712413104713104713104713104713104713870413540b51547b42415ba2b83b45ba0817b83ba4b417f82207f8113a90413540407845406100437847543433876a47847543435ba7a9,
0x10547a47a90a95a47542411401a97544a35432411403307541432414901403100417b45ba2b81ba3a90877b84b47a44a31ba7a92b84b41a44a34433301a94a33304a32304a3] 773 trivial (by decide +kernel)
private def b14x37 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6dfe80ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x37 : NoFit 14 b14x37 :=
  closeBox [b14x36] [
0x17105a92a62963761716617105a92a669637646112158207f80771017618146171018171017618146171017618146171018148747118707f81907f8020847874a419455457124151007f8014a94a41a982417f81c17280c17f80d,
0x154317f80a03069307f80908434304078464333078459364329033007f80b09363007f80971008d80305468418d81817f81a0762876825876963764617105873766825421814617106825421816820a464217f8060a93a6661290,
0x17432413101ba2b838748447138707171078757178717117f8172410417544536435a92a43540417542536435a92a429455435307f81164333059329033071008d80364359303054317f80a03069307f809043241784643593030,
0x12962915614907107a92962915614907107a929629156149071056109676107f8122967a94907a94907a94907a94907a94a44903a929149071008d80307281b17f81d17f81c0715876841876847540903100ba3b82a83874b4484,
0x11a44821216a91a42526a91a465418d80f0a43a917f82017280c08768438178718d81807646171029617618146149071018147158707f81917f81a07f81117f81007171078717178717178717117f8170907a97915614907107a9,
0x13ba7a96906a91ba4b417f82151023049307f80955425248202175212048201022125252107f80717f80607280007f80208578757151007f8010715213876827523917a91a47543527a91a47543524823524821216a91a42526a9,
0x13764906a97876851ba6b86871764610857870a96966901ba7a96b87874855542524901ba6a96b87874854821ba6b87874850967767874820bf8194b42b81ba4a40907a908281e17646129617617d81546129607f8124b42b80b8,
0x147131047149031047138702178265247112131078748548225247112178748547178748528475409031008768517115033078748549317133078748549314317123068749314317123061004323104323075454323007f80b096,
0x108d80307f80207281b0a96913106917a90917106905106901106a91a43943916907a95a455402135247112131038748547138708558728517f81a35405435248205435262115071012107f807471121310471310471310471310,
0x15a46a91a475418d80f07f81117f81008768438178718d81817f81a07646171029617618146171018158707f81907171078717178717178717117f81706138676171078757656171038717656109676107f812296461296461710,
0x13104713870a95a45540853540217826524711213107874854822524711217874854717874852846540ba4b40ba4b41b817f8224853544a43544a43544a43544a43544a43544a43a90547a46547a91a46a91a417f82017280c0a9,
0x10a47547a91a47541a44a30a37a96a008d81e17f82007f80b3304903100ba3b80ba4b40b16ba5b817f82217f8233a90216523b84b47540437a32307a91a44a36a91a417280c17f820471121310471310471310471310471310471,
0x107f80771017618146171018171017618146171017618146171018148747118707f81917f8224b47541947541947541ba4b41947541ba4b41947541944a94a41a90a47547a91a47a90433300a47544903a95a47541433304903a9,
0x10ba4b40873b80877b83ba4b817f81a0823423215203824520b87875717103ba5a92a62963764b41941716611217105a92a6696376252461121582] 746 ⟨e14x36,trivial⟩ (by decide +kernel)
private def b14x38 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc02ff0072003ff007f803ff1bbfc01fe80b9403ff007f801fe007f803ff00ffc6cfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x38 : NoFit 14 b14x38 :=
  closeBox [] [
0x107f80207151007f8010877712a71973a917f82017280c07137555417f81009738717f81a17f80d01076171067656171027656109676107f8122963a94903a94903a94903a94903a94903a94903a929149071008d80319717f81d,
0x117f80a07178777151078777151077151023014307f80b07e80848207f80718607f81901077114078727547465418d80f04035407f81108777152147224217f80629607f8120903107a97a73872966715615a929617617f814140,
0x14824901402b71973874747716101210ba2b71977874b54746547933432421ba7a92b71973876964747933433a91972964747933433a91972964a37933437a92967932967937a92966932966932966932963a9197693153043593,
0x15870966937437421973874935434727427715107541433422301433404931433424720b57ba7a92b71973872964b54742547714611214901406101ba7a92b71972964b54744611214901406101ba4b54611ba1a91972964b5474,
0x14903106874611971862766713102874614901ba2b71971862766714901403101ba1a92874744614902b719718627667149014031019728747446149019728727667149031019718646149019738727667114031046107f813071,
0x17717103877711217106421216421212427540903100107715760977876714903107a91977873766714614903101ba2b71977871862764b55546714614901403102b71977871862764746714614901ba1a92b7197787186276671,
0x14b57756522211203102b719738747267119738747207577152107f80747217f80609738717f81a07f80207575418d80f08778265212171038737265267112148237265202135247217f80635407f81117f810082742787482672,
0x16544931432301974936a91ba0717757542524b517f8224b50547756541431974934906a91ba2b717f82165414365414365414365414365414323049307f80907f8190877712a71974903a917f82007280007151007f801071787,
0x167656171067656109676107f81229646129646171008d80317f80d07f80207281b09031009354309374323049317f80a07f80207151007f80155409031007577161007158705477565414303074333049317f80a010771510775,
0x151023014307f80b1b95a92b829618646129646129607f8121b90713b717f82317f82207f8191a504035407f8110306a31432304a36a908d81e14007151007f80117280c17f82007137555417f81001077159738717f81a061710,
0x12961862961862960877715612a738729667156129617617f8142301434a309363014317f80a3544b51ba0b73766713105b76714613101b92961864612961862764612b82961864610a32310877712a75a323007f8090717b7771,
0x14103874743544a34822723714611405102a71874747711217102521212520212427715211407102a73874743542426714615211407104610877717102a76712305a92a72964a35a929606281224207f80806152147224217f806,
0x10717b77715b73ba0713b717f82317f8220a77874747716412a738747435407f8113a90965617106a92961a54611217106a92961a56424611216a91a56421216a91a52426a91a57540715870717103a7387474354271121140230,
0x129646129607f81207f81901077159738717f81a07575418d80f08778265212171038737265267112148237265202135247217f80635407f81117f81006171067656171067656109676107f81229646129646171008d8030ba4b5,
0x14822524611212873764754822526711213102524611213102961864612961862764612964610715616100757541432304a30715102a77877756541432712304106544a31432304a323007f80907280007151007f8015a9296461,
0x16a91a73876714903100ba5b50717b76b57713ba5b76b50716b717f82117f8224a53a90307a35432306a91a54a31436a91a54a36a91a517f82007151007f801554071587075754252787376775671710376575671461121710186,
0x10617106961714612a75972967a9087797481771310] 892 trivial (by decide +kernel)
private def b14x39 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffe01fe80f2403ff007f801fe007fa03ff00ffc6cfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x39 : NoFit 14 b14x39 :=
  closeBox [] [
0x12903915102912906a91ba17f8210b75b517f82251024051024051024051024051024055417f80d0767966614903a929617646149071008d80307f80207281b17f81d17f81c17281508575458728567558767575418d80f17f810,
0x117f80618107f81917f81a0977a95ba3a96a75973a94a73874853b73876b54854753b73876b54854753b76b54753b75973870b568555458128518117f81a6b50852815876b51ba2b70b55ba3b517f823510290391510290391510,
0x14b55542521ba2b74b50907a91ba2b717f8210617964a44903a917f8206107212422b74b55546521206107212422b71764b55546524611206102961764617212422b74b555465212008151007f80107659666152107f80707f808,
0x12b74b50b55ba7a96906a91ba2b717f82107f8120767964903a97876963764613964903a917f82007280008151007f8013874823874822520523210b57546521201ba7a96b55546522424901201ba7a94b55542522424901ba6a9,
0x16961764a319329118166149063071018161007646178737646105468565414304379315319c80a65414323109669307f8090547b56854757541432303876b528575414348225223038728565414348225223065414323007f80b,
0x180d06171008d8035a92965a929646129646129607f81207f8021970a97913105976917a90903100a73874816715106901106a91a75973912907a93a70a77874855755a47543a94a74975a43a94a74973a917f820387085587093,
0x117f82138748212107f80707280008151007f80118117f81a07f8190874850717973874854751973874854756b51ba0b75b517f82218758107f8195a92964615105a92964612405102405102405105a929646124051024055417f,
0x14b54a45546524b56522b74b50ba7a92b75ba2b717f8212b74b565212007f8080a32310a32307ba7a92a75a323007f8090547b56854757541432306b528575414323028565414323065414323007f80b2b74b50ba7a92b75ba2b7,
0x179073031063007f8090a33307a96a008d81e4a317f8202304903100615760b51ba5a96b778729637646107f8130855870973870617102965815616100521210ba6b54a47547521ba7a94b54a47546521ba7a94b54a45546525a9,
0x12a70a43a55a92973876855756541873a56851a47545a40ba7a96a42546b55ba0b75b517f8225755544b52a52a45542a52a455417f80d3a54a917f8201a90817872a71973a90973876b56855757541434901ba3a96544a31430a9,
0x17871ba3b717f8214b55542855542855542b74b52855542855542854752b77870ba2b77877764b52851ba2b72a77871760767613102a778729617656129617f8141761812a75872a75872a75872a75872852a75872852a75874a9,
0x107f80207281b17f81d17f81c17281507f8190713916417a93b75877b51a57543917a92b83b71877b51a57547a93b77b55a57543a95b51a57545b50b52b717f8212b74b52b74b575418d80f0b74b50ba7b77874b52851ba3a93b7,
0x172124252148224217f80617280c17f80d18117f81a0767966614903a929617646149061008d8030728000ba3a93b75a53544901407ba2b74b55a53543ba5a53a917f8200a53a96a75973a94a738748167138758167151007f801,
0x11ba7a96964b53544902301ba7a92b73874b54931434822424901ba7a92b73873544822424901ba6a94b52541ba2b74b52b74b50a96901ba6a92b74b51ba2b717f82107f81251023014307f80b387482387482242482242482010,
0x16421214822426540a37a77873764610a77871764a37933a92a77872961764a37935a92a77872967937a92a73872966933a92a72966933a929669346129607f8123a929669315304359317f80a0b56b77873764610a9796690510,
0x12b71977871977871977a908d81e17f82007f8021970a97913105976917a909031004055404278264246112163029675449315364249014063075414017f80d1817100907a93a738709354304359317f80a04323007f80b554082,
0x18013544b51ba0765613b75872965764b53b70b76b51ba17f82317f82218117f81a01076129617646171008d8030547b54617107b71977872961764b51811ba2b71977874b51ba2b71977874b51ba2b71977874b52b71977874b5,
0x15a92b71973872961764b51a57544822421401ba5a93872961763544822421403873544822421403544b51ba5a929617638748212107f8073544b51ba5a929617606069617608274232114031056107f81317f81414008151007f,
0x12b73973874814903301973874814901973874813100b57ba2b71977874b51ba2b71973a90973870427544823424822521420977874823421407a93b71977872961761a57544823421405a91973872961764b51a5754482242140,
0x17871ba1b717f8212b74b52b74b52b77870107617107877761812a77871760767613102a778729617656129617f8141761812a75872a75872a75872a75872a75872a75872a74a94a51a90ba7a93b73973874b54a34813301ba5a9,
0x128555408434265401076156078757646006152171037668246112171037646107f81361017646112114071024212171017648246112171017646112171012124217280c17f80d71012107f8075822855870b74b50b75ba3a93b7,
0x1054242285554582242285554582242061376461710121582] 1180 trivial (by decide +kernel)
private def b14x40 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffe01fe80f2403ff007f801fe007f803ff00ffc6dfe80bfc02e5007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x40 : NoFit 14 b14x40 :=
  closeBox [] [
0x181a0728000947542417a95946745542411ba2b74b41945542412b74b447455467124151007f8010767966614907a929617629146149071008d8030ba7a93b74b46a44943543ba6a43a917f82007f80219417f81d17f81c172815,
0x18230907a91ba2b74b417f82123015323015323007f80b17646107f81307f81115447438748238748207f8074820966901206107a969619455464276122149061029617629146152148224217f80609455417f81018107f81917f,
0x17a94906a91941ba6a91ba2b70a77a97a71977872967764821814611217101a97872967764612a77877762a77872a77873762a77872a77872a77871761ba2a70907a908d81e4b50a92961765947542411ba7b75b419c8222b817f,
0x10966937616307105a929656129617f81448218141023049307f80907f8110413540a77871765a96961760967931431976966931430767964746905107a92a71977876901ba7a92b72a71976961764907a96964907a94907a9490,
0x12301944936a91ba2b70907a95940947542417b419455407474234138767448225254234113f80d18151023049304981b1ba4b51ba4b525205467465419180f0907a908d81e0417543425b41998222b80426b417f82117f823176,
0x159467475408717667448225254214580d4822526544822521812415101946544822522301946544931942410425947543420bf80e0907a907781e48225248225205467475419c80f482252482252154241510482181230510493,
0x104374234147454213f80d0435b419b8222b84b54822522b84b52b80426b417f82117f8230215612414907105a929656129617f81423015323015348225223015348225223015348225223015323007f80b0747872961767b44a4,
0x182007f8021970903100407747546931432415406301946747542415406100907a93a738705479438455438458704135404234307478717659467475454304277474213f80d1946541946541940433420bf80e6a91ba2b70b4543,
0x14613975872961763b74b417f8220a455417f81018117f81a01076129617646161008d80307f8190728000547a455424151007f80107f81107639606118627606169607f81217f8147871977871977871977871977a908d81e17f,
0x12411212305101ba7a91976874b52b47a44743545a32422301ba7a91977a45a32301ba7a94744a31532301ba1974744a31532301974b54743544a32301977a44a32306a94a31ba17f8230417b47a45a97b7296376461296176181,
0x13964612a75872961762a73a90415103406a43540407a42415407100a43845a93975870973870a47a97a47545a97a45a97a45a92961760606961760547a455424156107f81317f8140ba7a92b71977874b56b47a47545a3482242,
0x149314348224112131056129617615448256124112146031029617656129617f8141762842a75872842a75872842a75872842a75872842a75872a75872a71874a92a74a41a9087581284674754241140587674754241140310076,
0x117f81d4a363007f8094b56b70b75ba3a93b77874b41ba3b74b417f8214617101817101817101817101817101817101817101817101817101817870107617107877761812a7787176041754353743252554593743593230493230,
0x11536822525424b51536822525426820b464217f8060435746435822423303b464333071012158207f80733007f80b0105617103961764613a92961764615ba3a92964a33a90a95930967617307102966932303a969319417f81c,
0x10843430b5652] 778 trivial (by decide +kernel)
private def b14x41 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffc01fe80f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x41 : NoFit 14 b14x41 :=
  closeBox [b14x38,b14x39,b14x40] [
0x16b57543436421ba4b575449334375434359307339304333007f80b17f80a03069307f80907f80207151007f8014a90617102961761716617102a75871761717102a75871714a92a717f8201a982417f81c07f80e17281517f817,
0x17304a43544931432307a94a44931434907a94a44907a94907a929149061008d80307280007f80207151007f8010a43a917f82017280c19717f81d17f81c07475405467417280c17f80d0903100826427b86b54823726421213ba,
0x10a47541433a969314307178727455425277112123051014323014323007f80b47127455425207f80825205272177156152125247217f80601077178747527465418d80f07f81117f81018646107f81309738717f81a07f819043,
0x14907101ba3a92b71973871864b44822527714611214907101ba2b71973874b44822527714611214907101a92b7197187186482252771461121490710197187482252771461121490610197186482671461121610186252461121,
0x147235212147235247217f8064b47540903100877717100715870967935432304a45936905a96961760907a95a45540717757713973875753540ba7a96b72a71977874b44542527714907107a92b7197787296482252771561121,
0x15b71973725b76b41ba6b41ba0a43a917f8201a94902917101217103726521217101973726521213726520907a95a47542911714907a95b71971a42914907103ba7a96b42911214907101ba7a9352291121490710472352121710,
0x14a43544a43544a43a90547a46547a91a46a91a417f82017280c01077159738717f81a01077158747527475418d80f07f81117f81007f80206171067656171067656109676107f81229646129646171008d80307281b071797772,
0x10717876b45827711217102b81b74823726521212b848265212102135207f8081b92b84b41b94b41b917f8224b46540107714615102302962747547434a94a475414301077151023049317f80a1434a43544a43544a43544a4354,
0x13ba4b419429071008d80317f8221ba4b47541947541947541ba4b41947541ba4b41947541944a94a41a90a47547a91a47a90527541432527713213303103876714903100a95a45540975756713a93875754a43540b97b47545b4,
0x10107715b76b41a475414359309323107151023051015323049315307f80b0a97932305103ba4b419475423019469307f80917f80a0b73717105b75a47543713ba5a95b71a47542903ba5a94b74b41947542903ba5a94b4194754,
0x131004232175445254232108738167158708758167138758107f81952124252134207f80864151024064151034007f80225417f80d15407f81107f80e08737455478767537415478737408757435467515407f80e6757870ba4b4,
0x11974a41ba3a94a43a94a45103a94a42305103a94a44931432303a94a44933a94a40a96a308d81e07f80917f80a01013034323051023034307f80b17f8202540a07a364333005414364141063034307f80b310441440310441440,
0x11213874826520217107a96967617a929617666129617646149071012106129617666152149071052112035207f80817f80607f80207281b17f81d17f81c1728150a35430a97a36430877713b71976ba7a91ba0713b74b517f822,
0x13432305a93546933431106854943544931431815876854943542a75876854943542a77876852a75872852a75872a75872a74945a90763964612a75872961762a73a90a97913105974936917a90903100907106a93a7597787482,
0x157475418768457475482617280c17f80d8250523215520b77b47545823521217101ba7a96b71a778748558235252171048558235212148558207f807710181710181710181710181710181710181710181710181787010630693,
0x118d80f17f81018117f81a51023014323014323007f80b07280007f8020a73874816717a93a738758167151007f80107281b17f81d17f81c1728150a47547a91a47a91a47a91a417f82017280c07f81107f819054574754387684,
0x138755414348225218112123051038755414348225218112123051038755414348225223038755414348225238755448225238748225201072125252125242117f8060547521503874823521214906a91a44822521506a91a4654,
0x11436713506407307103307103304933304931432304931432307100763966931434613a92966931430907a93a73870907a95a45540767617103872961764821814611212307106a93871761a4554143482252181461121230710,
0x11b417f8214b42b74b42b74b47540b43547b75b41ba6b74b41ba2b74b42b77870947547931434a43947542a75874a41947542a74a41945a90763964612a77872961764a43542a71974a43a90a97913103946917a9090310050754,
0x14812906a91a71975932916a91a76a91a73874816714a91a738748167138748167138748167138748167138758151023017f80a07f80b07f80207281b17f81d17f81c1728154a43540767b77b40b97a97b47545ba5b47545ba2b7,
0x13100933430a73875816715103916905107a91a45432907a91a46935436a91a42935436a91a41946935436a91a41942936a91a41946a91ba5b40855873b74b517f8225a45430435a43947544536434816715106a93871a4593643,
0x11200217106a93a737646112107f80717f80607f8020a73764617a93a758737628127156151007f80137646107f81307281b17f81d17f81c0977a91a417f82017280c5870857874750a94940547857872a71974a43a90a9694090,
0x10857540857544a41945a90a93970a96970965760903100545a43945545907a93a75873766851546826a93a75873762852846825873765876820a95a43945542524904202a7587554582252120582] 1264 ⟨e14x38,e14x39,e14x40,trivial⟩ (by decide +kernel)
private def b14x42 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc01fe00f2403ff007f801fe007f803ff00ffc6dfe00ffc03c9007f803ff007f801fe007f803ff007fa00fe007f86dfe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x42 : NoFit 14 b14x42 :=
  closeBox [b14x32,b14x33,b14x34,b14x35,b14x37,b14x41] [
0x151007f80117280c08555417f8100a878718d81809071018147158707f81917f81a07f80e17f80d0a878717117f81709071008d80307f8165a917f81c07f8028240a93a15107a93a16a01107a93a16a07a908d81e17f82017f81f,
0x12a758728417f81a0ba4b417f8227541947541947541ba4b41947541ba4b41947541940a83870b55ba2a77872854847540a97933436905105a9793143690510493690140085454584354687485154171687485381171787381571,
0x14b42b83874851ba2a73874853544b417f8230b85ba17f8220827525a86872a47543523a72a475435248235248212125248212125275418d80f07f81117f8100a878718d81809071018147158707f81917f81a0a83870b42847ba,
0x14540b55ba2a758728545407f80e1540546851546851950106617ba5a96a64610b46540857873ba5a93a76871766934613ba5a929669314301073079315364323059317f80a17280c07f8123ba0b87874853545ba2b82a7787485,
0x17547876756741717871717870a97a738767117281508757107f81617f81731082682517f80d0873a70747547876756741a77871a77870716a77872911716a717281517f8170a83870ba5b47a92b83a77872a41ba5a93a72a4294,
0x16871766871762a666007f81263007f80905468515468515017f81005232147138748525404232141048257112131078757144144025417f80d15407f81108768118d81817f81a08748107f81907f80e0907a908d81e07f816040,
0x10107905a92a646108232104275414324208768538157152131068717152107f80707f8080714413107871763857544416606303106871765b51434416606303102b86871765b51434416606303102b81434411ba4b575418d80f,
0x108768118d81817f81a08748107f8190907a91a82a738748408748107f81975414075414075414075414075414017f80d0907a91a82a73870857876855544932533303a949315333002164247112118728548424275414307f80b,
0x128475414304373075425364353055435353017f80a07f80b0b86b41ba2b82a77874854b42847540546853845546876851541a76872853845a81a77874a03a95a83a74a04903a90a969059439017f81d17280c63007f80907f811,
0x134051034007f8026a43544a56a43545a50715876855541872a52852a45542a52a455417f81017f80d4a917f8201a982717f81c07f80e07f8160817871a70907a908d81e0907a91a82a7387085354043330021652321471187485,
0x169637646112158207f80771017618146171018171017618146171017618146171018148747118707f81907f8020b85ba6b86871711ba2b838178757151007f8014a90715876856541876851a43a57545a4010641540310041210,
0x158737638246112107678778224246112061058737655468224218146112061058737628555468224218146161028555468225224218112055468225224212007f80817f8060a93a66612907105a92a62963761716617105a92a6,
0x159303173061039333153039304333007f80b17f80a03069307f8090ba7b82a87873b85ba2b878718d81817f81a0935432307105a92a6696376493143171461710587376554252181461710554252242181682020782321520710,
0x18298280903100b86b57543434726421ba4b575449334375434359303173061039333153039304333007f80b17f80a03069307f8090b55ba2b83874b5484754493343754343] 742 ⟨e14x32,e14x33,e14x34,e14x35,e14x37,e14x41,trivial⟩ (by decide +kernel)
private def b14x43 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bbfc00fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x43 : NoFit 14 b14x43 :=
  closeBox [] [
0x181e0713915a917f81c0106a10a17a908d81e17f82017f81f17281515107265207232108747237162131008747237162151002071062075475212007f80107f80262135207f80817f80604131067138717f81a35407f81117f810,
0x11544a16711511a83874854724a11513211a84854a16711511a838748547215132167138747207f80717f80607f8081a807158707f81908538717f81a0107717617107a97a67714603107871767717876a61766a61762a67a908d,
0x181d07f8120877715210517104857541436711512313213103874857544931434726711512313213105a91a83874851544931434724a16711512313213105a91a84851544a16711511a83874851434724a11512313211a91a8485,
0x117f82217f8230541432524857544931431512316a91a86871764851544931434722524a17711512311a86871764851544722524a17711511a86871764854934722524a11512311a84a17711a868717618081407f81307281b17f,
0x13a64610107717107877715877715872b81ba0937432313107a93a67544931436524a11512313103ba6a92a67b57542524a11513ba7b57542524a11513ba7b57542527b52527b57542526b52526b52526b52521516b51b90ba5b5,
0x15913a917f82007281b17f81d17f81c0a66963765722527a91a82a73873765545722521210717762a64610a83a90877713104a12916a90107715612b81a85877a61767715ba7a92b81a85877a61ba7a92b83a61ba2b84b51ba3a8,
0x11511ba2b84b56541430107915ba7a929649317f80a49307f8096a91ba6a91ba6a91ba6a91ba6a91ba2b84b50107916a91ba0ba5b93b84b517f82217f82107f81201077168718d81807158707f81908538717f81a076771351396,
0x169607f8122306a307f80917f80a4a36a908d81e17f82007f80207281b0106910917713513106961867767916714611513102a669618646101077157607f8130917716a95871ba2b84b54856541432310107917711ba6a95874b5,
0x146068729617646011029667146011068717667168729617617f81429607f81207f8010107711ba2b819868718d81805468518117f81a07158707f8190437a3143071631096576396461031710296771361560230787696176460,
0x14857544a31437712314607104a96872961764853544a31437712314603104a96872961764854a31437712314603106872961761544a37712314603106872961764854a3771231460110687296176771151460110687296176671,
0x117677136178769617667136169607f8123a90715100967767712965762964610717871762a17712b85871ba2b81ba2b80a94a43542a11511ba6b51ba17f8234712a15a92960517104857541436a16711512317105a9687296176,
0x162178757222117f8062527544857544857544857544857544857544852757870b55ba0b57ba2b84b517f82205468518117f81a07158707f8194a90107715105a42a14a917f8201a90107715102a14917a9051310076396461087,
0x15ba0607306a66933433614606a61766931437a96a64933ba7a94b53ba7a93ba0106a10a17a908d81e17f82017f81f5b50a95ba5b93b80b13b517f82317f82217f82108538718117f81a07158707f819554052772021772787572,
0x10b86b50313715311ba3b87875a46a33432a11715317a91a46a33436a31437a94a3] 736 trivial (by decide +kernel)
private def b14x44 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072002ff007f803ff1bffe00fe00f2403ff007f801fe007f803ff00ffc6cfe00bfc03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x44 : NoFit 14 b14x44 :=
  closeBox [] [
0x17a92963765b52855544a35434616411ba2b75b528555417f8100a63760413105610426820a92a75875a138127136162158228136162158222117f80614136157607f81317f8140106a10a17a908d81e17f82017f81f58707f819,
0x16a31436a31434a37a908d81e0415913a917f81d0106a10a17a908d81e17f81f17f82017280c18104268204252105424254162151005424254162131001054162078775478224212007f80207f80114162158207f80717f806091,
0x12421815211762852a11814616411871a52855542422a11815211a52852a11816411a528555424218152128518164155424207f80817f80607f8071a504135407f81108555417f810076396461741187296285754143461741754,
0x11814617411a565414318080a07f80b07281b17f81c07f8090547413210817107872855542421816415215107871762855542421814612415215102962855542421814612415215103a91761a52852a11814616411871a5285554,
0x16b81b90ba3b817f82317f8220871762857541436822421814617416317107871762856541434822422a11814617414a95872961761a52856541434822424617411872961761a52856541434822422a11811872961a52854822a1,
0x17a94b51a53547a31ba7a94b55a35ba2b84b51ba5a55a32310107417102961767544617412963544617413544b51ba0a37ba7b87875a34827ba7b84a34825ba7b84822a15ba7b84827b84827b87874826b84826b84826b8482181,
0x101074165418d80f04135407f81108555417f8100813916413915a917f81f07281b17f81c17f81d0a35433422311a55545434823423874821210417434a32310a55a90547415102a14916a90107413313963547a31434617413ba,
0x11ba2b86871764610107416a93547911ba6a92b84b51811ba2b86871760917a94b57937911ba7a929617f81429607f8126a91ba6a91ba6a91ba6a91ba6a91ba4b52b80107916a91ba0ba3b96a95b51ba2b817f82317f82107f809,
0x109334359323103176174153175469314323069307f8094606a607f81217f8142a66a908d81e17f81f07f80107281b0106910917416931537437911816415104a369315323101074134307f80b0107911814616a9787285691181,
0x11872a628565449314346174123011065449314318164123065449314323011049364123011065414364165449314317f80a49307f80907f8020107411ba4b519565418d80f08555415117f81004135407f8110767a6176041661,
0x10876857541431817416317107871762856541431814617417107872a61762856544931434617412305102a95872a61762856544931434617412305102a61766544931434617412305101872a6176285654493143461741230110,
0x11a90107413104a12917a908151004359323105414374153175469314364153169307f8095a90413100937437414933434932310417541434a17414b53541ba4b51ba4b50a92a75874a11811ba6b84b51ba17f8222414a13a9493,
0x108274208778475434262178728548475434242117f8064827872857872857872857872857872857872854847540ba4b50b83ba0ba3b817f82317f82208555415117f81004135407f8110107413104a12a917f81f] 712 trivial (by decide +kernel)
private def b14x45 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffe00fe00f2403ff007f801fe007f803ff00ffc6cfe00ffe03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x45 : NoFit 14 b14x45 :=
  closeBox [] [
0x12a33a15313100316617a97877961764617873961764610a96a33a13615313306107a96a31a13615315603615313615312306963614602306964a336146023069636146069607f81223007f8026a307f8094a37a908d81e17f820,
0x18130a95a55913a917f81d3a91a52854a45542855542855542855542855542855542855542851510527212a16213545823526854a43544822523a96854a43543a96854a435407f81117f81058707f8190a37a97a3143231010430,
0x12b83874854a435407f81117f81018117f81a0615106606965762961762a17a92961a54a41107a91a54a42a17a91a54a47a91a54a47a91a54a455409637646105136151005268207676012058222117f80646007f80136157607f,
0x135448535448535448515117f8100ba3a96b84a41ba3a92b84a41ba3a94a435407f8113870ba7b86b54a41ba3a92b85874b52854a41ba3a95872854a45540546851510ba3a96b83874854a43541ba3a92b83874854a43541ba3a9,
0x14416213a95876853544a15914416213a92975913a949117f81c62148235262158207f80717f80668558707f81917f81a35407f8110b86b51ba3a96854a45540ba7b84b54a43541ba3a92b84854a43541ba4854a4354485354485,
0x15b87872b80917a92b81ba4b417f8214852b83874853874853874853874853874853874853874851810826520215520717217876853543523912714416215a95876853542a13912716214943915a90877977876853544a1591271,
0x13876933434715315a96933433544931432a84b54b43541ba6b82a84b54b45ba6b80b16ba17f82117f8232a85a90106910963760417913615a92965764935a929657629617f81407281b17f81c17f81d3870917a97b87874851ba,
0x10917a92b74b51ba2b717f8214b528555428555428555428555428555428555428555428558707f81915117f81009637604166105145444135436145144135436145144169657636169657669607f81217f8143a90ba3b80a92a8,
0x169109637607666038729657626129617f81407281b17f81c17f81d12007f80142147217f80607f80225215148535448535448535448535448535448535448535448538705468518117f81a0917a97b52857541ba7b52857544b5,
0x13b82963764b54611517101ba2b83764b54611517101ba2b84b57541511ba2b81764b54857547522b84874b548575425205162151009637602156109646057607f81317f8143a90ba3b80b86b50b16ba17f82117f8232a85a9010,
0x15876965762b85872961766b51ba2b83b75876b54a53ba2b86b50b16ba17f82117f8222974a53a90106910935430915317a92965764933433a929649334349317f80a07281b17f81d17f81c58707f8195540513100b84b51ba1a9,
0x180607f80128548218158728558728558728558728558728558728558728518117f81a09354304363108128727153158728127153158769334328127153169334369307f80917f80a5a90ba5b50607105767616602976965763a9,
0x178728578748208164131009354302133109323034307f80b17f80a5a90ba5b50b56b80b16ba17f82117f8224a53a90106910935430107916313a958728555449334343149317f80a07281b17f81d17f81c12007f80222124217f,
0x10b86b50ba3b80b13b517f82317f8216853870815100937a9296376493543181461231710376543181461231710176181461710176143181787285254782] 751 trivial (by decide +kernel)
private def b14x46 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6cfe00ffc03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x46 : NoFit 14 b14x46 :=
  closeBox [b14x43,b14x44,b14x45] [
0x13a949314349314349303177174177164175414349314349314317f80a07281b17f81d0713915a917f81c17280c1728150106a10a17a908d81e17f82017f81f05474131067138717f81a08578717164155417f81017f80d17f817,
0x17a91a878707177274205434275447234217f8064722424722427540107413106a74a13a90107413104a12917a90417716412b85873541ba2b84b51ba4b50b84b51ba17f82201074165418d80f04135407f8111a807158707f819,
0x117f80a07281b17f81c0415913a917f81d17281517280c17f82002177262178757224204234349323107278775414357224264175414369307f80917280c7a91a87a91a87a91a87a91a87a91a87a91a87a91a84722427a91a8472,
0x108d81e1434a30107717412b85876541ba2b84b51ba2b80b86b51ba17f8230107711ba2b819868718d81807158707f8191a504135407f8111434935a929617629617629603177174167178717629617629617617f814143493143,
0x104174277208757224217f8062424722424727870717415106a42a15a90547415102a14917a90717415873542b84b51ba0b93b80b86b51ba17f82317f8220107711ba2b819868718d81807158707f8191a504135407f8110a94a3,
0x107f81117280c07281b17f81d17f81c17281508757234278747207257629646108717657234278717647267178717669607f8121728157a91a57a91a57a91a57a91a57a91a57a91a52427a91a54722427a91a54722427a91a5754,
0x117f8143a901069107177274205434275447234217f8064722424722427540413545916716a95874b51ba2b84b50917a91ba2b80917a91ba2b75b52b717f82317f82101077168718d81807158707f81901074165418d80f041354,
0x181a17f80d82404174277202177262178757224217f8062424722424727870ba2b80413545ba4b50715875b46b80a868718d8180ba2b717f82117f82217f82307158707f8195a9076396060310696176771361787696176696176,
0x16a61767a92a63ba0317615316965766a35316961766a31437a92966a35ba7a92b85ba7a95ba0106a10a17a908d81e17f81f17f8203b80a93ba3b95b50b15b817f82217f82317f82108555415117f81004135407f81138782517f,
0x11913615313303615313615316933615314602306935314602302a669353146023069307f80946007f8016a607f8122a67a908d81e0106a10a17a908d81e17f82017f81f0b56b80107603107a93a76a65764a13617a91a76a6576,
0x13874853874853874851810a17215823525876855822522a75876854825a92a75876855a92a758707f81917f81a35407f8110a67a97a61764610102604a65a13615100876857547931432317545931432310933307107a96935a1,
0x14a17a91a82a74937a91a82a71767a91a82a72a67a91a82a77a91a82a738709354323108153131008265204373012035242117f80623007f80253134307f80b0a93a83915a917f81c5a91a84852a7387485387485387485387485,
0x15540ba7b82a74b54853541ba5a92b82a74b54851ba5a92a73870546851810ba2a75874b52857543ba5a92a75874b52855541ba5a92a75874b52851ba5a92a758707f81917f81a15117f8100107314606306933431102a6493143,
0x18260b86b56851ba5a92a73870b51ba5a96b82a75876b52851ba5a92a75874b52851ba2a758728558728558728558728558728518117f81a0ba5a92a76b51ba5a92a74b51ba5a92a758707f819] 742 ⟨e14x43,e14x44,e14x45,trivial⟩ (by decide +kernel)
private def b14x47 : Nat := 0xffc03ff00ffc03ff00ffe01fe1bffc03ff0072003ff007f803ff1bffe01fe80b9403ff007f801fe007fa02ff00ffdb4fe00ffc03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x47 : NoFit 14 b14x47 :=
  closeBox [] [
0x164155417f80d07f8190857545876b52855547b71977872854753b71977871ba2b70b57b71975877b52857541ba2b76b51ba17f8232857872b71977871977871977871977871977871977871977871977871977a908d81e17f820,
0x129648246012029648246012029648246012007f80717f80607f80117f81429607f81207f8021970107914613513103965913a917f81d17f81c0a73a97877826526a13811217106826a138168718d81817f81a071710176571461,
0x17611510517107541436a13517317217100bf8056611516101516101510617215100bf8046541434a30616310213310217617213872a15713610317213100bf80506480b49329646023049307f80917f80a482120482120482120,
0x17611517876a15713610437541433517313100bf8053874822520857543511b680f14323014346023006d80017280c06580b49307f80917f80a4b51ba0b52521513107b77874b54713b74b517f8222961972874822520615210a1,
0x11ba6a11516101516104822524711510517105717615100bf80429646006180018780c2964602964602964602964602964602964601102964711973874822521516541434a30616310317105a35613310857540a1761151610051,
0x14a47a94a47a94a417280c48212048212048207f8071ba2b70a94a43542a11511ba6b51ba17f82307f8012a15a92965a92960715100857540107611517100107a15717611510ba7a96b52857541436a13512413317100b9805610,
0x13870857545a45a90513100b77766b52853546611511864766b52851ba6b76873764610715100ba7b51a54a45546521210857540763b71977872961764a47ba7a92b71977872961767ba7a92b74a47ba7a94a47a94a47a94a47a9,
0x146012018646029618629617f81448212007f80107f80707f80817f8060913816a91a768718d81817f81a01079157164155417f80d07f80207281b17f81d17f81c07f8190855870107511413102a14713513104713102a14716a7,
0x11431ba2b74b52857541432857544931435a929618628549315129618628565414349307f8090616310617317213964937914607a929649346023007f80949317f80a4824601201a9296186482460120296186482460120186482,
0x107f80b0213916310871764822212a77871765917a92a77872961764937a92a71872961764937a92a72964937a929649307f80949317f80a1760541436857544a31430ba7a92966b52857544931431ba5a92b72964b5285754493,
0x11ba2b717f82107f81228748225208232109152107151001079172151038768575414323109669307f8090217911ba6a96b52857541ba6a96b52857541ba2b74b52857541ba2b74b52857542b74b5285754285754285151654143,
0x11ba2b74b52856544931437911516a94937914711ba6a92b73874b54822521511ba2b74b56541434936a91ba2b73874b54822521516541430ba3b77874b53ba7a92a72964937a929649317f80a49307f8091ba2b74b50107916a9,
0x11973a90106910513100917a93a73870617104764756827916a91a77873764610917a91a73876857541437914712316a93872857544822521511ba2b74b52856541432310517106b52857547911516a9387285754143482252151,
0x117609354323107666063069307f80929617646029617646029617f81404175414117f80d1542854931512313101764934712313102a75874712a75872a75872a75872a75872a75872a75a90b52855ba2b71977874b51ba2b72a7,
0x10855870ba2b77877764b52851ba2b72a7787] 788 trivial (by decide +kernel)
private def b14x48 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffe01fe80f2403ff007f801fe007f803ff00ffc6cfe00ffc03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x48 : NoFit 14 b14x48 :=
  closeBox [b14x47] [
0x155164172131052007f80158235248558268707162131007151002071062075475212007f80107f80217281508748238118e81818162135207f80817f80607f81917f81a0106a10a17a908d81e17f81f17f82025424115407f811,
0x180678708265208232107172179162135207f80817f80617281507281b17f81c17f81d07f81917f81a0a35432313104a3143471151231310471387087485181082652082321087685754181571451641621510087685754381571,
0x13524855826870317432317214931434715a92a75874932915a92a72915a90a77877a93a77a91a717f81f47117281508748238118e81818162135207f80817f80601069108265205252109162158235279162148558207f80717f,
0x12b71977876963615ba2b719769607f81217f81417f8231ba2b77871977871977871ba2b71977871ba2b71977871972a92a71a908265208232108768575418157145164162151008768575438157155164172131052007f801582,
0x17878240a77877a91a77a91a77a91a70106a10a17a908d81e17f82017f81f17281515117f8100917a93a73870874851810ba2b70b54545b46b73a77875ba6b71a77871763960416610a95ba6966b55ba3a92b71a77873615ba3a9,
0x17a91a77a91a70106a10a17a908d81e17f82017f81f17281501074175418d80f07f8190b74b50757547b77874b52854757543b77874b52854757543b77874753b717f8214b55542855542855542855542855542855542854752b7,
0x118d81817f81a07f80219717f81c0415913a917f81d07f80117280c17f80d0547b57b71977874b51ba2b71977874b51ba2b71977874b51ba2b71977874b52b71977874b52b71977871977871977a908d81e17f8200a77877a91a7,
0x17413107544716413874b54824711ba2b73874820414717616417542421a180648212048246012018648246012018646018617f81407f81348212048212048207f8074b51ba2b70b76b51ba17f8230b71977874b51ba2b7197687,
0x16417a91a575414324219c8064a30107417104b57541434822422a15414311205101ba5a92b74b51a52544931432422a14715412301101ba5a92b71a53541432422a147164165449314349317f80a07f8094b51ba5a9296176010,
0x17a91a57a91a57a91a52427a91a56540715100a55a90413100973870b77b57543424716414b57544823424821210763964610417434a32310417107544716413b71973874b54824711ba2b71973874820a37a91a57543432422a1,
0x18060913816a91a768718d81817f81a07f80117280c17f80d07f80207281b17f81d17f81c0b51ba2b71974b54a41ba7a91a54a455409738702174265434248224248217f81a2421211972a17a91a57a91a57a91a57a91a57a91a5,
0x117f8213874822424822424820217107915716415215a975414324239164152175449314324239164152175449314324229164152155449314324229164155449314348224212055449314348224212048224242112048224217f,
0x13513100437935432310305103437915313a949334307f80b5540917a93a738748264212102174275434207f8086540715100917a93a73870107417a93547914411ba6a94b52541ba2b74b52b74b50107911ba6a92b74b51ba2b7,
0x101074175424214122155458224258224248224214117f80d4934822311213104934824712311213102a75874824711212a75874712a75872a75872a75872a75872a75a90b57ba2b71977874b51ba2b71973a9010691054341591,
0x10542425411217102541814711417102851814711517102854821814711517102851814711511217101814715870b74b50b93a97b77873ba7b77873b77873b717f8214b52b74b52b77870a96933435a9693143554] 818 ⟨e14x47,trivial⟩ (by decide +kernel)
private def b14x49 : Nat := 0xffc03ff00ffc03ff80ffc01fe1bffc03ff0072002ff007fa03ff6dffc00fe00f2403ff007f801fe007f803ff00ffc6dfe80ffe02e5007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x49 : NoFit 14 b14x49 :=
  closeBox [] [
0x167131067138717f81707f8110b83874857b41947542b83874855b41947541ba4b40547853547b87874854b41811ba6b81ba17f8224854b47541947541947541947541947541947541947541947541947541947a908d81e17f81f,
0x125223012049325223012049325223012007f80817f80607f80217f80a49307f80907f8011940107915812315105933915a917f81c17f81d0b43b87871766826526a16615512411217102a66526a146155165418d80f17f810041,
0x11816104a11810317213100bf8051816871762a60316610215610217317215546a11813613415310617215100bf80406481329649323046029607f81217f8142b81ba0435b47542b85b41b92b817f823252120252120252120493,
0x117646017646023006d80017281506581329607f81217f8142b81ba0b87874857b47541812412b85b41b92b817f8234931944542524820313210107a15813417310817107871766a15817617217100bf8042b81ba6a1610181610,
0x11878154932304932304932304932304932304932301104932411945542524821816871762a60316610417313105610857870107415316100417317546a11813415310767871765817615100bf8045542524820857875811b6818,
0x18021104a13a94933a94930413100857870107415317100106a12915814613417310ba7a96b87871766a15814715617100b98041ba2b86a16101ba6a11816105542521816104821810105817313100bf805493230493230061800,
0x11812417ba7a92b84b41947544931437ba7a92a74b47ba7a92a77a92a77a92a77a92a77a92a71761ba7a92a717281546006281329617f81407f81225212025212025207f8081ba4b40a92a75874a11811ba6b84b51ba17f82207f,
0x16821210871764851816872a61764610ba7a96b81a82a77874857a96b82a77874851ba3a96b82a77874856b87874857871764851816871762a60b87871767b41947542525815613411213107a97a65610857870435b4194754143,
0x137659167138717f81707f80107281b17f81c17f81d07f8110853540107811712415104a15812415102415104a12416a45540857873a73a90815100b87874851816316b81532431ba4856b46545432310413100ba7b81a82a7387,
0x129607f8120316610616315932307a929646007f81229617f81425223012049315325223012015325223012015325223012015323049315349317f80a25212007f80207f80807f80717f8060915516a91a465418d80f17f810096,
0x11437a92964a44935a929607f81229617f8141430876851817871760b87871766851ba3a96b87872961764854b44a44931ba3a92b87872961764854b44931ba3a92b8787296176485493153787296485493153787485181687176,
0x17874851ba6a96b87874854b41ba2b87874854b41ba2b87874854b41ba2b87874854b42b87874854b42b878748578748518168717607f8130215916610917617217a92966931433914217a92964a43544931433917a92964a4493,
0x14931434825911812412305103a94a47544931432412301104a47542414a47544a45544a44913a949317f80a07f80907f80245425248205252109132104131005468518134172131078717646109369607f8120217911ba6a97b8,
0x16a92b84b44821811ba2b86871762966a91ba4b45542522b84821816871760b45ba7a92b82964a45544935ba7a92964a44935a929617f81429607f8121ba4b42b80107916a91ba4b417f8210a97a47547432522305103a94a4754,
0x10767963766855542524611ba6b87874854b44821812b86871764610107911817101ba7a96b87871764855542527911811ba6a92b87872961764854b44827911811ba6a92b87872961764857911811ba6a92964b45542527911ba,
0x12415102964a43544612414a43544a43544a43544a43544a43544a43a90b41947545ba2b84854b41947541ba4b44a41945a90106910815100917a95a45540413100ba7a93b83874932434826527911ba6a96b41a4284754543231,
0x10853540ba6b83874854b47547431ba2b83874854b44a47541430963764610966603a969607f81223049314323049314323049317f80a07178717117f817187296485181461510296143461] 940 trivial (by decide +kernel)
private def b14x50 : Nat := 0xffc03ff00ffc03ff00ffc01fe1bffc03ff0072003ff007f803ff1bffc00fe00f2403ff007f801fe007f803ff00ffc6dfe80ffe03c9007f803ff007f801fe007f803ff007fa01fe807fa39fe007f801c800
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x50 : NoFit 14 b14x50 :=
  closeBox [b14x49] [
0x166134172151032007f80235258228535265404162151004131002071062078778212007f80207f80117280c05425255118e80f15162158207f80717f80607f81117f8100106a10a17a908d81e17f82017f81f48747118707f819,
0x158235207f80817f80628575405268205252104172179162158207f80717f80617280c07281b17f81d17f81c07f81117f8100416717101814712415104712415540542851510526820525210a97a16714613416213100a97a1671,
0x18023525822853526540217612417215876961762854a43544612413a92964a43544913a92974a44913a90a47547a95a47a91a417f82024117280c05425255118e80f15162158207f80717f806010691082652082321021791621,
0x17545313ba5a94b41947546935313ba4b419469307f80917f80a17f8221ba4b47541947541947541ba4b41947541ba4b41947541944a94a41a905268205252109637659167146134162131009677679167166134172151032007f,
0x17548240a47547a91a47a91a47a91a40106a10a17a908d81e17f81f17f82017280c18117f81a0917a95a45540542851510ba4b40b82873b75876b45a47543ba3b72856b41a47541531435930716310545a47546933ba5a94b41a4,
0x17a91a47a91a47a91a40106a10a17a908d81e17f81f17f82017280c01077178718d81807f8110b42b80847b47542b87874855b42847542b87874855b42847545b417f8212b83874853874853874853874853874853874854b4284,
0x155165418d80f17f81007f80119417f81d0713915a917f81c07f80217281517f8170877b87b41947541ba2b84b41947541ba2b84b41947541ba2b84b41947542b84b41947542b84b41947541947541947a908d81e17f81f0a4754,
0x12411102b87875b41945542526712411ba2b84b41945542520107717317874726717874721a180625212025223012015325223012015323015317f80a07f80b25212025212025207f8082b81ba4b40b84b51ba17f822072652771,
0x178717647219c8062a60107712411203102b87871764b44722524a13712612414601203101ba3a92b81a84872961764b44724a13712414601103a91a85871764724a167168729617629617f81407f8122b81ba3a9493143010771,
0x17a91a87a91a84727a91a86870413100a83a90715100945540615a63765722527875722521210435932310717762a64610107712413102b87875b41945542526712411ba2b84b41945542520a92a61a87875764724a16717a91a8,
0x107f80217281517f81707f80107281b17f81c17f81d0ba7b81a82a74b41947541ba7a92b81a82a74b41941ba7a91a82a738709455402177268757225247225217f8104721211944a17a91a87a91a87a91a87a91a87a91a87a91a8,
0x12520217916713213a978717647279167132178729617647259167132178729617647249167132138729617647225249167112038729617647225212038729617647225212047225247217f8060915516a91a465418d80f17f810,
0x157607f8133870917a97945542527911712416a91a455467225212102177278757207f8074726870413100917a95a45540917717a95875916711ba6a92b85874b41ba2b84b42b84b50917a91ba2b84b417f821554252472252472,
0x12962524611215102962524612411215102964a43542524612411214a43542414a43544a43544a43544a43544a43a90b45ba2b84b41947541ba4b41945a90106910717873915712415100767963764610603105767913615a9296,
0x12417104851811512417104851811512417101512413540b42b80b95a97b47545ba7b47545b47545b417f8212b84b42b84b47540a96964a47613a969617638701077146142178729617647235238747235247225247217117f817,
0x1087675171241710487171151] 830 ⟨e14x49,trivial⟩ (by decide +kernel)
private def b14x51 : Nat := 0xffc03ff00ffc03ff00ffc01fe00ffc03ff007f803ff007f803ff00ffc01fe00ffc03ff007f801fe007f803ff00ffc01fe00ffc03ff007f803ff007f801fe007f803ff007f801fe007f801fe007f801fe00
set_option maxRecDepth 16000 in
set_option maxHeartbeats 400000000 in
private theorem e14x51 : NoFit 14 b14x51 :=
  closeBox [b14x5,b14x13,b14x30,b14x42,b14x46,b14x48,b14x50] [
0x178717178717117f81782807f81607f80e0103a15a96911a96911a90105a17103a95a16917101a95a117f81f69171008d80382707f8048268258240a95a13106a01106a01106a07a908d81e17f82017f81f07f8051a9187154110,
0x11a77a91a717281517f81f0a47547a91a47a91a47a91a40106a10a17a908d81e17f81f17f82017280c07f81907f81107171078717178717178717117f81782a07f81608767475414168475414175414117f80d829071710787171,
0x12a72964a44935917a92964937a929607f8121871542a74a43a949317f80a07f80907f80b07f80207f80107281b17f81d17f81c1728150b77874b41ba5b96a93b71a74b41946a92b71a74b41947a92b71a77870a77877a91a77a9,
0x14935a929617f81407f81207f8130a77a93a77872963764610871765822521215102a77871764a43544822524712411213a92a75876961764a43542414602301102a75874a43545912417a92a75872964a43544935914712417a9,
0x13816a91a768718d81817f81a0915516a91a465418d80f17f8100217521215877541434822523914711217a92a75872964a47546931433914717a92a75872964a43546931433914717a92a71872964a41544933917a92a72964a4,
0x13875544822523875544822523874822520525210217910917213100bf8056a91ba4b40217821203107873764717b77871764823b77871764b53b74b517f8220917a91ba2b74b417f82148225212048212048207f80717f806091,
0x15877b41a44932434716a93b76b41a47545432310936961764610764612417b75b47916a96b71a77873764610917a95a45540917a93a73870a77a9387482791181241121710471241710554252471241710387554482252471241,
0x11ba6b74b41ba2b74b42b77870317931434a43947542a75874a41947542a74a41945a90617961763a92a75977876961764a43542a71977874a43542a71974a43a90106910715100413100764613966931432310107916317a93b7,
0x10877851811712417107871711512417101512413540547851511417107541814711417101814715870717b77b40873b77b47545b47542b75b417f8212b74b42b74b47540b42417b75b4] 485 ⟨e14x5,e14x13,e14x30,e14x42,e14x46,e14x48,e14x50,trivial⟩ (by decide +kernel)
theorem shape14 : NoFit 14 (roots[14]?.getD 0) := e14x51
end TwelveBox.Fast

namespace TwelveBox.Fast
theorem allShapes (k : Fin 15) : NoFit k (roots[k.val]?.getD 0) := by
  fin_cases k
  · exact shape0
  · exact shape1
  · exact shape2
  · exact shape3
  · exact shape4
  · exact shape5
  · exact shape6
  · exact shape7
  · exact shape8
  · exact shape9
  · exact shape10
  · exact shape11
  · exact shape12
  · exact shape13
  · exact shape14
end TwelveBox.Fast

theorem OMA.solution : OMA.R_oeis_a084824_R2.H3 :=
  TwelveBox.geometric fun k p laws inside =>
    TwelveBox.Fast.allShapes k p laws (TwelveBox.Fast.rootFits inside)
