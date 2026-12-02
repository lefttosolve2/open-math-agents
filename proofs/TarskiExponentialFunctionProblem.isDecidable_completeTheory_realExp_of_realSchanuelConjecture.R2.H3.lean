import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds
/-!
A certificate specifies the q14, sample, radius and a mesh size. Two copies of the
closed unit cube parametrize points in the box and directions for the derivative.
The checker evaluates a strict lower bound on every pair of mesh cells. If a q148
box failed at every mesh size, compactness would give a limiting q68 and direction
where the required strict inequality fails.
-/

namespace HThreeCode

open Encodable

/-- The pair in the numerator represents a difference. Adding one to the last
component makes the denominator positive for every code. -/
abbrev Raw := (ℕ × ℕ) × ℕ
def den (v : Raw) := v.2 + 1
def q121 (v : Raw) : ℚ := ((v.1.1 : ℚ) - v.1.2) / den v

def q123 (n : ℕ) : Raw := (decode (α := Raw) n).getD default
lemma q110 : Primrec q123 := by
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def q122 (n : ℕ) : ℚ := q121 (q123 n)

lemma q124 (v : Raw) : q122 (encode v) = q121 v := by
  simp only [q122, q123, encodek, Option.getD_some]

lemma q134 : Function.Surjective q122 := by
  intro q
  refine ⟨encode (((q.num.toNat, (-q.num).toNat), q.den - 1) : Raw), ?_⟩
  rw [q124, q121, den]
  simp only [Nat.sub_add_cancel (show 1 ≤ q.den from q.den_pos)]
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  exact_mod_cast (show (q.num.toNat : ℤ) - (-q.num).toNat = q.num by omega)

/-- Selecting the least code makes equal fractions share a representation.
Normalization of an input code only needs to search up to that code. -/
def q127 (q : ℚ) : ℕ := Nat.find (q134 q)
lemma q125 (q : ℚ) : q122 (q127 q) = q := Nat.find_spec (q134 q)

def lhs (u v : Raw) := u.1.1 * den v + v.1.2 * den u
lemma q146 (u v : Raw) : q121 u ≤ q121 v ↔ lhs u v ≤ lhs v u := by
  rw [q121, q121, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos u.2) (by exact_mod_cast Nat.succ_pos v.2)]
  dsimp [lhs]
  constructor <;> intro h
  · exact_mod_cast (show (u.1.1 : ℚ) * den v + v.1.2 * den u ≤ v.1.1 * den u + u.1.2 * den v by linarith)
  · have hh : (u.1.1 : ℚ) * den v + v.1.2 * den u ≤ v.1.1 * den u + u.1.2 * den v := by exact_mod_cast h
    linarith

lemma q76 : Primrec den := Primrec.succ.comp Primrec.snd
lemma q86 : Primrec₂ lhs := by
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (q76.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (q76.comp Primrec.fst))

lemma q108 : PrimrecRel (fun u v => q121 u ≤ q121 v) :=
  (Primrec.nat_le.comp₂ q86 q86.swap).of_eq fun u v => (q146 u v).symm

lemma q78 : PrimrecRel (fun u v => q122 u = q122 v) := by
  have h := q108.comp (q110.comp Primrec.fst) (q110.comp Primrec.snd)
  have hh := q108.comp (q110.comp Primrec.snd) (q110.comp Primrec.fst)
  exact (h.and hh).of_eq fun x => le_antisymm_iff.symm

lemma q93 : Primrec fun n => q127 (q122 n) := by
  apply Primrec.of_graph (f := fun n => q127 (q122 n))
    ⟨id, Primrec.id, fun n => Nat.find_min' (q134 (q122 n)) rfl⟩
  have hall : PrimrecPred fun p : ℕ × ℕ => ∀ x < p.2, q122 x ≠ q122 p.1 :=
    (PrimrecRel.forall_lt q78.not).comp Primrec.snd Primrec.fst
  apply (PrimrecPred.and q78.swap hall).of_eq
  intro p
  exact (Nat.find_eq_iff _).symm

instance q120 : Primcodable ℚ :=
  Primcodable.ofLeftInverse q127 q122 q125 q93

lemma q112 : Primrec q127 := Primrec.encode
lemma q109 : Primrec q122 := Primrec.encode_iff.mp q93
lemma q118 : Primrec q121 := (q109.comp Primrec.encode).of_eq q124
lemma q111 : Primrec fun q : ℚ => q123 (q127 q) := q110.comp q112
lemma q147 (q : ℚ) : q121 (q123 (q127 q)) = q := q125 q

def q69 (q : ℚ) := (q123 (q127 q)).1.1
def q60 (q : ℚ) := (q123 (q127 q)).1.2
def q25 (q : ℚ) := den (q123 (q127 q))

lemma q98 : Primrec q69 := Primrec.fst.comp (Primrec.fst.comp q111)
lemma q92 : Primrec q60 := Primrec.snd.comp (Primrec.fst.comp q111)
lemma q77 : Primrec q25 := q76.comp q111
lemma q26 (q : ℚ) : 0 < q25 q := Nat.succ_pos _
lemma q45 (q : ℚ) : ((q69 q : ℚ) - q60 q) / q25 q = q := q147 q
lemma q82 {A : Type} [Primcodable A] {a b d : A → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hd : Primrec d) :
    Primrec fun i => ((a i : ℚ) - b i) / d i := by
  let g := fun i => q121 ((a i, b i), d i - 1)
  have hg : Primrec g := q118.comp ((ha.pair hb).pair (Primrec.pred.comp hd))
  refine (Primrec.ite (Primrec.eq.comp hd (Primrec.const 0)) (Primrec.const (0 : ℚ)) hg).of_eq ?_
  intro i
  by_cases h : d i = 0
  · simp [h]
  · simp only [if_neg h, g, q121, den, Nat.sub_add_cancel (show 1 ≤ d i from Nat.pos_of_ne_zero h)]

lemma q91 : Primrec ((↑) : ℕ → ℚ) := by
  simpa using q82 Primrec.id (Primrec.const 0) (Primrec.const 1)

lemma q84 : Primrec ((↑) : ℤ → ℚ) := by
  let f := fun z : ℤ => encode z / 2
  have hf : Primrec f := Primrec.nat_div.comp Primrec.encode (Primrec.const 2)
  have hnat := q91.comp hf
  have hsign : PrimrecPred fun z : ℤ => encode z % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0)
  have hneg := q82 (Primrec.const 0) (Primrec.succ.comp hf) (Primrec.const 1)
  apply (Primrec.ite hsign hnat hneg).of_eq
  intro z
  cases z with
  | ofNat n =>
    change (if (2*n) % 2 = 0 then (((2*n)/2 : ℕ) : ℚ) else _) = _
    simp
  | negSucc n =>
    change (if (2*n+1) % 2 = 0 then _ else ((0 : ℚ) - ((2*n+1)/2 + 1 : ℕ))/1) = _
    simp [Int.negSucc_eq]
    omega

lemma q102 : PrimrecRel ((· ≤ ·) : ℚ → ℚ → Prop) :=
  (q108.comp₂ (q111.comp₂ Primrec₂.left) (q111.comp₂ Primrec₂.right)).of_eq
    fun u v => by simp only [q147]

lemma q105 : Primrec (fun q : ℚ => -q) := by
  apply (q82 q92 q98 q77).of_eq
  intro q
  simpa only [← neg_div, neg_sub] using congrArg Neg.neg (q45 q)


lemma q99 : Primrec₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  refine (q82
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (q98.comp Primrec.fst) (q77.comp Primrec.snd)) (Primrec.nat_mul.comp (q98.comp Primrec.snd) (q77.comp Primrec.fst)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (q92.comp Primrec.fst) (q77.comp Primrec.snd)) (Primrec.nat_mul.comp (q92.comp Primrec.snd) (q77.comp Primrec.fst)))
    (Primrec.nat_mul.comp (q77.comp Primrec.fst) (q77.comp Primrec.snd))).of_eq ?_
  rintro ⟨u, v⟩
  dsimp only [Function.comp_apply]
  calc
    _ = (((q69 u : ℚ) - q60 u) / q25 u) + (((q69 v : ℚ) - q60 v) / q25 v) := by
      have hu : (q25 u : ℚ) ≠ 0 := by exact_mod_cast (q26 u).ne'
      have hv : (q25 v : ℚ) ≠ 0 := by exact_mod_cast (q26 v).ne'
      push_cast
      field_simp
      ring
    _ = _ := by rw [q45, q45]

lemma q104 : Primrec₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  refine (q82
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (q98.comp Primrec.fst) (q98.comp Primrec.snd)) (Primrec.nat_mul.comp (q92.comp Primrec.fst) (q92.comp Primrec.snd)))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (q98.comp Primrec.fst) (q92.comp Primrec.snd)) (Primrec.nat_mul.comp (q92.comp Primrec.fst) (q98.comp Primrec.snd)))
    (Primrec.nat_mul.comp (q77.comp Primrec.fst) (q77.comp Primrec.snd))).of_eq ?_
  rintro ⟨u, v⟩
  dsimp only [Function.comp_apply]
  calc
    _ = (((q69 u : ℚ) - q60 u) / q25 u) * (((q69 v : ℚ) - q60 v) / q25 v) := by
      have hu : (q25 u : ℚ) ≠ 0 := by exact_mod_cast (q26 u).ne'
      have hv : (q25 v : ℚ) ≠ 0 := by exact_mod_cast (q26 v).ne'
      push_cast
      field_simp
      ring
    _ = _ := by rw [q45, q45]

lemma q101 : Primrec (fun q : ℚ => q⁻¹) := by
  have htest := Primrec.nat_le.comp q98 q92
  apply (Primrec.ite htest
    (q82 (Primrec.const 0) q77 (Primrec.nat_sub.comp q92 q98))
    (q82 q77 (Primrec.const 0) (Primrec.nat_sub.comp q98 q92))).of_eq
  intro q
  conv_rhs => rw [← q45 q, inv_div]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp only [Nat.cast_zero, zero_sub, neg_div, ← div_neg, neg_sub]
  · simp [Nat.cast_sub (le_of_not_ge h)]

lemma q100 : Primrec₂ ((· / ·) : ℚ → ℚ → ℚ) :=
  (q104.comp₂ Primrec₂.left (q101.comp₂ Primrec₂.right)).of_eq fun _ _ => (div_eq_mul_inv ..).symm
lemma q107 : Primrec₂ ((· - ·) : ℚ → ℚ → ℚ) :=
  (q99.comp₂ Primrec₂.left (q105.comp₂ Primrec₂.right)).of_eq fun _ _ => (sub_eq_add_neg ..).symm
lemma q103 : Primrec₂ (max : ℚ → ℚ → ℚ) :=
  (Primrec.ite q102 Primrec.snd Primrec.fst).of_eq fun _ => (max_def ..).symm
lemma q106 : Primrec₂ (fun (x : ℚ) (n : ℕ) => x ^ n) := by
  refine (Primrec.nat_rec (Primrec.const (1 : ℚ)) (q104.comp₂ (Primrec.snd.comp₂ Primrec₂.right) Primrec₂.left)).of_eq ?_
  intro q n
  induction n with
  | zero => simp
  | succ n ih => simpa [pow_succ] using congrArg (· * q) ih

end HThreeCode

namespace HThreeIntervals

open Filter Set
open scoped Topology

/-- The inequality between one q67 a real number and its exponential gives a
rational lower bound with the Euler limit as precision increases. -/
def q53 (x : ℚ) (n : ℕ) : ℚ :=
  max 0 (1 + x / n) ^ n

lemma q54 (x : ℚ) {n : ℕ} (hn : 0 < n) :
    (q53 x n : ℝ) ≤ Real.exp x := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h : max 0 (1 + (x : ℝ) / n) ≤ Real.exp (x / n) := by
    apply max_le (Real.exp_pos _).le
    simpa [add_comm] using Real.add_one_le_exp ((x : ℝ) / n)
  have hh := pow_le_pow_left₀ (le_max_left _ _) h n
  rw [← Real.exp_nat_mul] at hh
  simpa [q53, mul_div_cancel₀ _ hn'] using hh

lemma q55 (x : ℕ → ℚ) {a : ℝ}
    (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a)) :
    Tendsto (fun i => (q53 (x i) i : ℝ)) atTop (𝓝 (Real.exp a)) := by
  have hdiv : Tendsto (fun i => (x i : ℝ) / i) atTop (𝓝 0) :=
    hx.div_atTop tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ i : ℕ in atTop, 0 < 1 + (x i : ℝ) / i := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    exact hh.eventually_const_lt (by norm_num)
  have hmul : Tendsto (fun i : ℕ => (i : ℝ) * ((x i : ℝ) / i)) atTop (𝓝 a) := by
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with i hi
    field_simp
  apply (Real.tendsto_one_add_pow_exp_of_tendsto hmul).congr'
  filter_upwards [hpos] with i hi
  simp [q53, max_eq_right hi.le]

end HThreeIntervals

namespace HThreeIntervals
open HThreeCode Filter Set
open scoped Topology

/-- Invert a positive lower bound at the negated argument. For coarse
approximations, the positive numerator bounds the argument from above. -/
def q144 (q : ℚ) (n : ℕ) : ℚ :=
  if 0 < q53 (-q) n then (q53 (-q) n)⁻¹ else 3 ^ q69 q

lemma q29 (q : ℚ) {n : ℕ} (hn : 0 < n) : Real.exp q ≤ (q144 q n : ℝ) := by
  unfold q144
  split_ifs with h
  · have h' : 0 < (q53 (-q) n : ℝ) := by exact_mod_cast h
    rw [Rat.cast_inv, ← inv_inv (Real.exp q), ← Real.exp_neg]
    apply inv_anti₀ h'
    simpa using q54 (-q) hn
  · have hq : q ≤ (q69 q : ℚ) := by
      conv_lhs => rw [← q45 q]
      rw [div_le_iff₀ (by exact_mod_cast q26 q)]
      have h1 : (1 : ℚ) ≤ q25 q := by exact_mod_cast q26 q
      nlinarith [show (0 : ℚ) ≤ q60 q by positivity,
        mul_nonneg (show (0 : ℚ) ≤ q69 q by positivity) (sub_nonneg.mpr h1)]
    calc
      Real.exp q ≤ Real.exp (q69 q) := Real.exp_le_exp.mpr (by exact_mod_cast hq)
      _ = Real.exp 1 ^ q69 q := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

lemma q57 {x y : ℚ} (h : x ≤ y) (n : ℕ) : q53 x n ≤ q53 y n := by
  unfold q53
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl (by gcongr)) _

lemma q56 {x : ℕ → ℚ} {a : ℝ} (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (q53 (x i) (m i) : ℝ)) atTop (𝓝 (Real.exp a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨w, hw, hwa⟩ := exists_between ((show max b 0 < Real.exp a from max_lt hb (Real.exp_pos a)))
    have hwpos := (le_max_right b 0).trans_lt hw
    obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ((Real.log_lt_iff_lt_exp hwpos).mpr hwa)
    have he : b < Real.exp q := (le_max_left b 0).trans_lt (hw.trans ((Real.log_lt_iff_lt_exp hwpos).mp hq))
    have hh := (q55 (fun _ => q) tendsto_const_nhds).comp hm
    filter_upwards [hh.eventually_const_lt he, hx.eventually_const_lt hqa] with i hi hz
    change b < (q53 q (m i) : ℝ) at hi
    exact hi.trans_le (by exact_mod_cast q57 (by exact_mod_cast hz.le : q ≤ x i) (m i))
  · intro b hb
    filter_upwards [(Real.continuous_exp.continuousAt.tendsto.comp hx).eventually_lt_const hb,
      hm.eventually_gt_atTop 0] with i hi hn
    exact (q54 (x i) hn).trans_lt hi

lemma q145 {x : ℕ → ℚ} {a : ℝ} (hx : Tendsto (fun i => (x i : ℝ)) atTop (𝓝 a))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (q144 (x i) (m i) : ℝ)) atTop (𝓝 (Real.exp a)) := by
  have hneg : Tendsto (fun i => ((-x i : ℚ) : ℝ)) atTop (𝓝 (-a)) := by simpa using hx.neg
  have hh := q56 hneg hm
  have ha := hh.inv₀ (Real.exp_ne_zero _)
  rw [Real.exp_neg, inv_inv] at ha
  apply ha.congr'
  filter_upwards [hh.eventually_const_lt (Real.exp_pos _)] with i hi
  simp [q144, show (0 : ℚ) < q53 (-x i) (m i) by exact_mod_cast hi]

/-- A scalar interval is stored as its q14 and error radius. -/
abbrev Box := ℚ × ℚ

def q51 (l u : ℚ) : Box := ((l + u) / 2, (u - l) / 2)
def q43 (i : Box) (x : ℝ) := |x - (i.1 : ℝ)| ≤ i.2
def q24 (i : ℕ → Box) (x : ℝ) :=
  Tendsto (fun j => ((i j).1 : ℝ)) atTop (𝓝 x) ∧ Tendsto (fun j => ((i j).2 : ℝ)) atTop (𝓝 0)

lemma q44 {l u : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    q43 (q51 l u) x := by
  simp only [q43, q51, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_ofNat, abs_le]
  constructor <;> linarith

def q68 (q : ℚ) : Box := (q, 0)
def q67 (a b : Box) : Box := (a.1 + b.1, a.2 + b.2)
def q59 (a : Box) : Box := (-a.1, a.2)
def q136 (a b : Box) : Box := (a.1 * b.1, |a.1| * b.2 + |b.1| * a.2 + a.2 * b.2)
def q50 (a b : Box) : Box := (max a.1 b.1, max a.2 b.2)
def q28 (n : ℕ) (a : Box) : Box := q51 (q53 (a.1 - a.2) n) (q144 (a.1 + a.2) n)

lemma q41 (q : ℚ) : q43 (q68 q) q := by simp [q43, q68]
lemma q40 {a b x y} (ha : q43 a x) (hb : q43 b y) : q43 (q67 a b) (x+y) := by
  unfold q43 at *
  simpa [q67, add_sub_add_comm] using (abs_add_le (x - (a.1 : ℝ)) (y - b.1)).trans (add_le_add ha hb)
lemma q39 {a x} (ha : q43 a x) : q43 (q59 a) (-x) := by
  simpa only [q43, q59, Rat.cast_neg, neg_sub_neg, abs_sub_comm (a.1 : ℝ) x] using ha
lemma q42 {a b x y} (ha : q43 a x) (hb : q43 b y) : q43 (q136 a b) (x*y) := by
  unfold q43 at *
  simp only [q136, Rat.cast_add, Rat.cast_mul, Rat.cast_abs]
  have he : x*y - (a.1 : ℝ)*b.1 =
      (a.1 : ℝ)*(y-b.1) + (b.1 : ℝ)*(x-a.1) + (x-a.1)*(y-b.1) := by ring
  rw [he]
  apply (abs_add_le ..).trans
  apply add_le_add ((abs_add_le ..).trans _) _
  · simp only [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
lemma q38 {a b x y} (ha : q43 a x) (hb : q43 b y) : q43 (q50 a b) (max x y) := by
  simp only [q43, q50, Rat.cast_max, abs_le] at *
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  have h₁ := le_max_left (a.2 : ℝ) b.2
  have h₂ := le_max_right (a.2 : ℝ) b.2
  constructor <;> rcases max_cases x y with ⟨hxy, hxy'⟩ | ⟨hxy, hxy'⟩ <;>
    rcases max_cases (a.1 : ℝ) (b.1 : ℝ) with ⟨hcd, hcd'⟩ | ⟨hcd, hcd'⟩ <;>
    rw [hxy, hcd] <;> linarith

lemma q37 {a x} (ha : q43 a x) {n : ℕ} (hn : 0 < n) : q43 (q28 n a) (Real.exp x) := by
  obtain ⟨hl, hu⟩ := abs_le.mp ha
  exact q44 ((q54 _ hn).trans (Real.exp_le_exp.mpr (by push_cast; linarith)))
    ((Real.exp_le_exp.mpr (by push_cast; linarith)).trans (q29 _ hn))

lemma q21 (q : ℚ) : q24 (fun _ => q68 q) q := ⟨tendsto_const_nhds, by simp [q68]⟩
lemma q20 {a b x y} (ha : q24 a x) (hb : q24 b y) :
    q24 (fun i => q67 (a i) (b i)) (x+y) := by
  simpa [q24, q67] using And.intro (ha.1.add hb.1) (ha.2.add hb.2)
lemma q19 {a x} (ha : q24 a x) : q24 (fun i => q59 (a i)) (-x) := by
  simpa [q24, q59] using And.intro ha.1.neg ha.2
lemma q23 {a b x y} (ha : q24 a x) (hb : q24 b y) :
    q24 (fun i => q136 (a i) (b i)) (x*y) := by
  simpa [q24, q136] using And.intro (ha.1.mul hb.1)
    (((ha.1.abs.mul hb.2).add (hb.1.abs.mul ha.2)).add (ha.2.mul hb.2))
lemma q18 {a b x y} (ha : q24 a x) (hb : q24 b y) :
    q24 (fun i => q50 (a i) (b i)) (max x y) := by
  simpa [q24, q50] using And.intro (ha.1.max hb.1) (ha.2.max hb.2)
lemma q17 {a x} (ha : q24 a x) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    q24 (fun i => q28 (m i) (a i)) (Real.exp x) := by
  have hL := q56 (x := fun i => (a i).1 - (a i).2) (a := x) (by simpa using ha.1.sub ha.2) hm
  have hU := q145 (x := fun i => (a i).1 + (a i).2) (a := x) (by simpa using ha.1.add ha.2) hm
  simpa [q24, q28, q51, ← two_mul] using
    And.intro ((hL.add hU).div_const 2) ((hU.sub hL).div_const 2)

end HThreeIntervals

namespace HThreeEval

open HThreeCode HThreeIntervals Filter
open scoped Topology

structure Ops (A : Type) where
  lit : ℚ → A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  sup : A → A → A
  ex : A → A

abbrev q126 (ex : ℝ → ℝ := Real.exp) (sup : ℝ → ℝ → ℝ := max) : Ops ℝ :=
  ⟨(↑), (· + ·), Neg.neg, (· * ·), sup, ex⟩

def q12 (n : ℕ) : Ops Box := ⟨q68, q67, q59, q136, q50, q28 n⟩
def q130 {A : Type} (f : ℕ → Ops A) : Ops (ℕ → A) :=
  ⟨fun q i => (f i).lit q, fun x y i => (f i).add (x i) (y i), fun x i => (f i).neg (x i),
   fun x y i => (f i).mul (x i) (y i), fun x y i => (f i).sup (x i) (y i), fun x i => (f i).ex (x i)⟩

structure q1 {A B : Type} (o : Ops A) (u : Ops B) (R : A → B → Prop) : Prop where
  lit : ∀ q, R (o.lit q) (u.lit q)
  add : ∀ {a b x y}, R a x → R b y → R (o.add a b) (u.add x y)
  neg : ∀ {a x}, R a x → R (o.neg a) (u.neg x)
  mul : ∀ {a b x y}, R a x → R b y → R (o.mul a b) (u.mul x y)
  sup : ∀ {a b x y}, R a x → R b y → R (o.sup a b) (u.sup x y)
  ex : ∀ {a x}, R a x → R (o.ex a) (u.ex x)

lemma q36 {n : ℕ} (hn : 0 < n) : q1 (q12 n) q126 q43 :=
  ⟨q41, fun h k => q40 h k, fun h => q39 h, fun h k => q42 h k,
   fun h k => q38 h k, fun h => q37 h hn⟩

lemma q16 {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    q1 (q130 fun i => q12 (m i)) q126 q24 :=
  ⟨q21, fun h k => q20 h k, fun h => q19 h, fun h k => q23 h k,
   fun h k => q18 h k, fun h => q17 h hm⟩

abbrev P := List (ℤ × List (Bool × ℕ))
variable {A B T : Type}

def dLit (o : Ops A) (q : ℚ) : A × A := (o.lit q, o.lit 0)
def dAdd (o : Ops A) (a b : A × A) : A × A := (o.add a.1 b.1, o.add a.2 b.2)
def dMul (o : Ops A) (a b : A × A) : A × A :=
  (o.mul a.1 b.1, o.add (o.mul a.1 b.2) (o.mul a.2 b.1))
def q34 (o : Ops A) (x v : ℕ → A) (bi : Bool × ℕ) : A × A :=
  if bi.1 then (o.ex (x bi.2), o.mul (o.ex (x bi.2)) (v bi.2)) else (x bi.2, v bi.2)
def q35 (o : Ops A) (x v : ℕ → A) (l : List (Bool × ℕ)) : A × A :=
  l.foldr (fun b u => dMul o (q34 o x v b) u) (dLit o 1)
/-- The two outputs are the value and the directional derivative, accumulated by
the sum and product rules. -/
def poly (o : Ops A) (x v : ℕ → A) (p : P) : A × A :=
  p.foldr (fun t u => dAdd o (dMul o (dLit o t.1) (q35 o x v t.2)) u) (dLit o 0)

def mag (o : Ops A) (a : A) := o.sup a (o.neg a)
def q133 (o : Ops A) (a b : A) := o.add a (o.neg b)
def q49 (o : Ops A) (a b : A) := o.neg (o.sup (o.neg a) (o.neg b))
def q61 (o : Ops A) (l : List T) (f : T → A) :=
  l.foldr (fun t y => o.sup (mag o (f t)) y) (o.lit 0)

/-- Strict positivity encodes the sample, residual, regularity and boundary tests.
The maximum expresses a disjunction. On the unit sphere its first term vanishes,
so the derivative or boundary term must be strictly positive there. -/
def score (o : Ops A) (p : P) (s : List P) (k : ℕ) (a b : List ℚ) (r : ℚ)
    (w v : ℕ → A) : A :=
  let rad := o.lit r
  let ctr := fun i => o.lit (a.getD i 0)
  let sample := fun i => o.lit (b.getD i 0)
  let z := fun i => o.add (ctr i) (o.mul rad (w i))
  let idx := List.range s.length
  let diff := q61 o idx fun i => q133 o (sample i) (ctr i)
  let value := q133 o (o.lit (1/((k : ℚ)+1))) (mag o (poly o z v p).1)
  let inv := o.sup (q133 o (o.lit 1) (q61 o idx v)) (q61 o s fun t => (poly o z v t).2)
  let gap := o.sup (q133 o (o.lit 1) (q61 o idx w))
    (q133 o (q61 o s fun t => (poly o z v t).1) (q61 o s fun t => (poly o sample v t).1))
  q49 o (q133 o rad diff) (q49 o value (q49 o inv gap))

variable {o : Ops A} {u : Ops B} {R : A → B → Prop}
abbrev q0 (R : A → B → Prop) (a : A × A) (b : B × B) := R a.1 b.1 ∧ R a.2 b.2
lemma q1.dLit (h : q1 o u R) (q : ℚ) : q0 R (dLit o q) (dLit u q) := ⟨h.lit q, h.lit 0⟩
lemma q1.dAdd (h : q1 o u R) {a b x y} (ha : q0 R a x) (hb : q0 R b y) :
    q0 R (dAdd o a b) (dAdd u x y) := ⟨h.add ha.1 hb.1, h.add ha.2 hb.2⟩
lemma q1.dMul (h : q1 o u R) {a b x y} (ha : q0 R a x) (hb : q0 R b y) :
    q0 R (dMul o a b) (dMul u x y) :=
  ⟨h.mul ha.1 hb.1, h.add (h.mul ha.1 hb.2) (h.mul ha.2 hb.1)⟩
lemma q1.poly (h : q1 o u R) {x v x' v'} (hx : ∀ i, R (x i) (x' i))
    (hv : ∀ i, R (v i) (v' i)) (p : P) : q0 R (poly o x v p) (poly u x' v' p) := by
  have hf (bi : Bool × ℕ) : q0 R (q34 o x v bi) (q34 u x' v' bi) := by
    rcases bi with ⟨b, i⟩
    cases b
    · exact ⟨hx i, hv i⟩
    · exact ⟨h.ex (hx i), h.mul (h.ex (hx i)) (hv i)⟩
  have hprod (l : List (Bool × ℕ)) : q0 R (q35 o x v l) (q35 u x' v' l) := by
    induction l with
    | nil => exact h.dLit _
    | cons a l ih => exact h.dMul (hf a) ih
  induction p with
  | nil => exact h.dLit _
  | cons t p ih => exact h.dAdd (h.dMul (h.dLit _) (hprod _)) ih

lemma q1.mag (h : q1 o u R) {a b} (ha : R a b) : R (mag o a) (mag u b) := h.sup ha (h.neg ha)
lemma q1.sub (h : q1 o u R) {a b x y} (ha : R a x) (hb : R b y) :
    R (q133 o a b) (q133 u x y) := h.add ha (h.neg hb)
lemma q1.inf (h : q1 o u R) {a b x y} (ha : R a x) (hb : R b y) :
    R (q49 o a b) (q49 u x y) := h.neg (h.sup (h.neg ha) (h.neg hb))
lemma q1.norm (h : q1 o u R) (l : List T) {f g} (hf : ∀ t, R (f t) (g t)) :
    R (q61 o l f) (q61 u l g) := by
  induction l with
  | nil => exact h.lit _
  | cons t l ih => exact h.sup (h.mag (hf t)) ih

lemma q1.score (h : q1 o u R) {w v w' v'} (hw : ∀ i, R (w i) (w' i))
    (hv : ∀ i, R (v i) (v' i)) (p s k a b r) :
    R (score o p s k a b r w v) (score u p s k a b r w' v') := by
  unfold HThreeEval.score
  have hz i := h.add (h.lit (a.getD i 0)) (h.mul (h.lit r) (hw i))
  exact h.inf (h.sub (h.lit _) (h.norm _ fun _ => h.sub (h.lit _) (h.lit _)))
    (h.inf (h.sub (h.lit _) (h.mag (h.poly hz hv p).1))
      (h.inf (h.sup (h.sub (h.lit _) (h.norm _ hv)) (h.norm _ fun t => (h.poly hz hv t).2))
        (h.sup (h.sub (h.lit _) (h.norm _ hw))
          (h.sub (h.norm _ fun t => (h.poly hz hv t).1)
            (h.norm _ fun t => (h.poly (fun i => h.lit (b.getD i 0)) hv t).1)))))

lemma q27 {A} (f : ℕ → Ops A) (j : ℕ) :
    q1 (q130 f) (f j) (fun x y => x j = y) := by
  constructor <;> intros <;> subst_vars <;> rfl

end HThreeEval

namespace HThreeEval
open HThreeCode HThreeIntervals Filter Metric Set
open scoped Topology

def q9 (m j : ℕ) : Box := ((j : ℚ)/m-1, 1/(m : ℚ))
def q8 (m : ℕ) := ((List.range (2*m+1)).map (q9 m))
def q142 {A : Type} (l : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => (q142 l n).flatMap fun v => l.map fun a => a :: v

lemma q58 {A : Type} {l : List A} {n : ℕ} {v : List A} :
    v ∈ q142 l n ↔ v.length = n ∧ ∀ x ∈ v, x ∈ l := by
  induction n generalizing v with
  | zero => cases v <;> simp [q142]
  | succ n ih =>
    cases v with
    | nil => simp [q142]
    | cons a v => simp [q142, ih, and_assoc, and_left_comm, and_comm]

def q30 {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j,h⟩ else 0
def q131 (l : List Box) (j : ℕ) := l.getD j (q68 0)
def q4 (p : P) (s : List P) (k : ℕ) (a b : List ℚ) (r : ℚ) (m : ℕ) :=
  ∀ u ∈ q142 (q8 m) s.length, ∀ v ∈ q142 (q8 m) s.length,
    let y := score (q12 m) p s k a b r (q131 u) (q131 v)
    y.2 < y.1

lemma q11 {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i ∈ q8 m, q43 i x := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  let j := ⌊(x+1)*m⌋₊
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hx' : 0 ≤ (x+1)*m := mul_nonneg (by linarith) hmp.le
  have hlow : (j : ℝ) ≤ (x+1)*m := Nat.floor_le hx'
  have hhigh : (x+1)*m < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < 2*m+1 := by
    have h2 : (j : ℝ) ≤ 2*(m : ℝ) := le_trans hlow (mul_le_mul_of_nonneg_right (by linarith) hmp.le)
    exact Nat.lt_succ_of_le (by exact_mod_cast h2)
  refine ⟨q9 m j, List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
  simp only [q43, q9, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, abs_le]
  constructor <;> field_simp <;> linarith

lemma q48 {n m : ℕ} (hm : 0 < m) (x : Fin n → ℝ) (hx : ‖x‖ ≤ 1) :
    ∃ u ∈ q142 (q8 m) n, ∀ j, q43 (q131 u j) (q30 x j) := by
  have h i := q11 hm (show |x i| ≤ 1 from (norm_le_pi_norm x i).trans hx)
  choose g hg hg' using h
  refine ⟨List.ofFn g, q58.mpr ⟨List.length_ofFn, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact hg i
  · intro j
    by_cases hj : j < n
    · simpa [q131, List.getD_eq_getElem _ _ (by simpa using hj : j < (List.ofFn g).length), q30, hj] using hg' ⟨j,hj⟩
    · simp [q131, q30, hj, q43, q68]

lemma q6 {p s k a b r m} (hm : 0 < m) (h : q4 p s k a b r m)
    (u v : Fin s.length → ℝ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    0 < score q126 p s k a b r (q30 u) (q30 v) := by
  obtain ⟨U, hU, hUf⟩ := q48 hm u hu
  obtain ⟨V, hV, hVf⟩ := q48 hm v hv
  have hf := (q36 hm).score hUf hVf p s k a b r
  have hpos := h U hU V hV
  have hlo := (abs_le.mp hf).1
  exact lt_of_lt_of_le (by exact_mod_cast sub_pos.mpr hpos :
    0 < ((score (q12 m) p s k a b r (q131 U) (q131 V)).1 : ℝ) -
      ((score (q12 m) p s k a b r (q131 U) (q131 V)).2 : ℝ)) (by linarith)

lemma q10 {m : ℕ} (hm : 0 < m) {q : Box} (hq : q ∈ q8 m) :
    |(q.1 : ℝ)| ≤ 1 ∧ (q.2 : ℝ) = 1/(m : ℝ) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' := Nat.le_of_lt_succ (List.mem_range.mp hj)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj'' : (j : ℝ) ≤ 2*m := by exact_mod_cast hj'
  simp only [q9, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, abs_le, and_true]
  constructor <;> field_simp <;> linarith [show (0 : ℝ) ≤ j by positivity]

def q14 {n : ℕ} (U : List Box) : Fin n → ℝ := fun j => (q131 U j).1
lemma q132 {n m : ℕ} {U : List Box} (hU : U ∈ q142 (q8 m) n) (j : Fin n) :
    q131 U j ∈ q8 m := by
  obtain ⟨hl, ha⟩ := q58.mp hU
  have hj : j.val < U.length := hl.symm ▸ j.isLt
  rw [q131, List.getD_eq_getElem _ _ hj]
  exact ha _ (List.getElem_mem _)

lemma q64 {n m : ℕ} (hm : 0 < m) {U : List Box} (hU : U ∈ q142 (q8 m) n) :
    ‖q14 (n := n) U‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (q10 hm (q132 hU j)).1

lemma q22 {n : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hpos : ∀ j, 0 < m j)
    {U : ℕ → List Box} (hU : ∀ j, U j ∈ q142 (q8 (m j)) n) {x : Fin n → ℝ}
    (hx : Tendsto (fun j => q14 (n := n) (U j)) atTop (𝓝 x)) (i : ℕ) :
    q24 (fun j => q131 (U j) i) (q30 x i) := by
  by_cases hi : i < n
  · let f : Fin n := ⟨i,hi⟩
    refine ⟨?_, ?_⟩
    · simpa [q30, hi, f, q14] using (tendsto_pi_nhds.mp hx f)
    · have he (j : ℕ) := (q10 (hpos j) (q132 (hU j) f)).2
      simpa only [Function.comp_apply, show (fun j => ((q131 (U j) i).2 : ℝ)) = fun j => 1 / (m j : ℝ) from funext he]
        using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hm))
  · have he (j : ℕ) : q131 (U j) i = q68 0 :=
      List.getD_eq_default _ _ (by rw [(q58.mp (hU j)).1]; omega)
    simpa [he, q30, hi] using q21 0

/-- From a rejected cell at every precision, extract a convergent subsequence of
cell centers. Interval radii tend to zero along that subsequence, so the limiting
score contradicts strict positivity on the closed unit cubes. -/
lemma q5 {p s k a b r}
    (h : ∀ u v : Fin s.length → ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      0 < score q126 p s k a b r (q30 u) (q30 v)) :
    ∃ d : ℕ, q4 p s k a b r (d+1) := by
  classical
  by_contra! hn
  have bad (j : ℕ) := hn j
  simp only [q4, not_forall, not_lt] at bad
  choose U hU V hV hUV using bad
  let pairC (j : ℕ) : (Fin s.length → ℝ) × (Fin s.length → ℝ) := (q14 (U j), q14 (V j))
  have hb (j : ℕ) : pairC j ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff]
    exact max_le (q64 (Nat.succ_pos _) (hU j)) (q64 (Nat.succ_pos _) (hV j))
  obtain ⟨⟨x,y⟩, hxy, f, hf, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  rw [mem_closedBall_zero_iff] at hxy
  have hreal := h x y (le_trans (le_max_left _ _) hxy) (le_trans (le_max_right _ _) hxy)
  let m := fun j => f j + 1
  have hm : Tendsto m atTop atTop := (tendsto_add_atTop_nat 1).comp hf.tendsto_atTop
  have htx : Tendsto (fun j => q14 (n := s.length) (U (f j))) atTop (𝓝 x) := (continuous_fst.tendsto (x,y)).comp ht
  have hty : Tendsto (fun j => q14 (n := s.length) (V (f j))) atTop (𝓝 y) := (continuous_snd.tendsto (x,y)).comp ht
  have hX := q22 hm (fun i => Nat.succ_pos _) (fun i => hU (f i)) htx
  have hY := q22 hm (fun i => Nat.succ_pos _) (fun i => hV (f i)) hty
  have hh := (q16 hm).score hX hY p s k a b r
  have He (j : ℕ) := (q27 (fun i => q12 (m i)) j).score
    (w := fun i t => q131 (U (f t)) i) (v := fun i t => q131 (V (f t)) i)
    (fun _ => rfl) (fun _ => rfl) p s k a b r
  obtain ⟨h₁, h₂⟩ := hh
  have he := h₂.eventually_lt h₁ hreal
  obtain ⟨j,hj⟩ := he.exists
  simp only [He] at hj
  exact (not_lt_of_ge (hUV (f j))) (by exact_mod_cast hj)

end HThreeEval

namespace HThreeEval
open Metric Set

def q33 (ex : ℝ → ℝ) {n : ℕ} (x : Fin n → ℝ) (b : Bool × ℕ) :=
  if b.1 then ex (q30 x b.2) else q30 x b.2
def q66 (ex : ℝ → ℝ) (p : P) {n : ℕ} (x : Fin n → ℝ) :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map (q33 ex x)).prod).sum
def q128 (ex : ℝ → ℝ) (s : List P) (x : Fin s.length → ℝ) (j : Fin s.length) :=
  q66 ex (s.get j) x

def q137 {n : ℕ} (x v : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) (y : ℝ × ℝ) :=
  y.1 = f x ∧ ∃ D : (Fin n → ℝ) →L[ℝ] ℝ, HasFDerivAt f D x ∧ y.2 = D v

variable {n : ℕ} {x v : Fin n → ℝ} {f g : (Fin n → ℝ) → ℝ} {a b : ℝ × ℝ}

lemma q139 (q : ℚ) : q137 x v (fun _ => (q : ℝ)) (dLit q126 q) :=
  ⟨rfl, 0, hasFDerivAt_const .., by simp [dLit]⟩

lemma q138 (h : q137 x v f a) (hh : q137 x v g b) :
    q137 x v (fun z => f z + g z) (dAdd q126 a b) := by
  obtain ⟨ha, A, hA, hAv⟩ := h
  obtain ⟨hb, B, hB, hBv⟩ := hh
  exact ⟨by simp [dAdd, ha, hb], _, hA.add hB, by simp [dAdd, hAv, hBv]⟩

lemma q140 (h : q137 x v f a) (hh : q137 x v g b) :
    q137 x v (fun z => f z * g z) (dMul q126 a b) := by
  obtain ⟨ha, A, hA, hAv⟩ := h
  obtain ⟨hb, B, hB, hBv⟩ := hh
  exact ⟨by simp [dMul, ha, hb], _, hA.mul hB,
    by simp [dMul, ha, hb, hAv, hBv, mul_comm]⟩

lemma q141 (p : P) (x v : Fin n → ℝ) :
    q137 x v (fun z => q66 Real.exp p z) (poly q126 (q30 x) (q30 v) p) := by
  have hvar (i : ℕ) : q137 x v (fun u => q30 u i) (q30 x i, q30 v i) := by
    by_cases hi : i < n
    · exact ⟨rfl, _, by simpa [q30, hi] using (hasFDerivAt_apply (𝕜 := ℝ) (⟨i,hi⟩ : Fin n) x),
        by simp [q30, hi]⟩
    · simpa [q30, hi, dLit, q126] using (q139 (x := x) (v := v) 0)
  have hfac (t : Bool × ℕ) : q137 x v (fun z => q33 Real.exp z t)
      (q34 q126 (q30 x) (q30 v) t) := by
    rcases t with ⟨b,i⟩
    cases b
    · exact hvar i
    · obtain ⟨_, D, hD, hv⟩ := hvar i
      change q30 v i = D v at hv
      exact ⟨rfl, _, hD.exp, by simp [q34, hv]⟩
  have hprod (l : List (Bool × ℕ)) : q137 x v (fun z => (l.map (q33 Real.exp z)).prod)
      (q35 q126 (q30 x) (q30 v) l) := by
    induction l with
    | nil => simpa [q35] using (q139 (x := x) (v := v) 1)
    | cons t l ih => simpa [q35] using q140 (hfac t) ih
  induction p with
  | nil => simpa [q66, poly] using (q139 (x := x) (v := v) 0)
  | cons t p ih =>
    simpa [q66, poly] using q138 (q140 (q139 (x := x) (v := v) (t.1 : ℚ)) (hprod t.2)) ih

lemma q135 (s : List P) (x v : Fin s.length → ℝ) (i : Fin s.length) :
    (poly q126 (q30 x) (q30 v) (s.get i)).2 = (fderiv ℝ (q128 Real.exp s) x v) i := by
  choose D hD hv using fun j : Fin s.length => (q141 (s.get j) x v).2
  have hsys : HasFDerivAt (q128 Real.exp s) (ContinuousLinearMap.pi D) x := hasFDerivAt_pi.mpr hD
  rw [hsys.fderiv]
  exact hv i

lemma q63 {T : Type} (l : List T) (f : T → ℝ) (c : ℝ) :
    q61 q126 l f ≤ c ↔ 0 ≤ c ∧ ∀ t ∈ l, |f t| ≤ c := by
  induction l with
  | nil => simp [q61, q126]
  | cons t l ih =>
    change max (max (f t) (-(f t))) (q61 q126 l f) ≤ c ↔ _
    rw [← abs_eq_max_neg, max_le_iff, ih]
    simp [and_left_comm]

lemma q62 {T : Type} (l : List T) (f : T → ℝ) :
    q61 q126 l f = ‖fun i : Fin l.length => f (l.get i)‖ := by
  apply le_antisymm
  · apply (q63 ..).mpr
    refine ⟨norm_nonneg _, fun t ht => ?_⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ht
    rw [← hi]
    exact norm_le_pi_norm (fun i : Fin l.length => f (l.get i)) i
  · obtain ⟨hz, ht⟩ := (q63 l f _).mp le_rfl
    exact (pi_norm_le_iff_of_nonneg hz).mpr fun i => ht _ (l.get_mem i)

lemma q65 (n : ℕ) (f : ℕ → ℝ) : q61 q126 (List.range n) f = ‖fun i : Fin n => f i‖ := by
  apply le_antisymm
  · exact (q63 ..).mpr ⟨norm_nonneg _, fun j hj => norm_le_pi_norm (fun i : Fin n => f i) ⟨j,List.mem_range.mp hj⟩⟩
  · obtain ⟨hz, ht⟩ := (q63 (List.range n) f _).mp le_rfl
    exact (pi_norm_le_iff_of_nonneg hz).mpr fun i => ht _ (List.mem_range.mpr i.isLt)

lemma q32 (x : Fin n → ℝ) (i : Fin n) : q30 x i = x i := by simp [q30]
lemma q46 (x : Fin n → ℚ) (i : ℕ) :
    (((List.ofFn x).getD i 0 : ℚ) : ℝ) = q30 (fun j => (x j : ℝ)) i := by
  by_cases h : i < n <;> simp [q30, h, List.getD_eq_getElem?_getD]

lemma q31 (a w : Fin n → ℝ) (r : ℝ) (i : ℕ) :
    q30 a i + r * q30 w i = q30 (a + r • w) i := by
  by_cases hi : i < n <;> simp [q30, hi]

lemma q129 (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ)
    (w v : Fin s.length → ℝ) :
    let c := fun j => (a j : ℝ)
    let d := fun j => (b j : ℝ)
    let z := c + (r : ℝ) • w
    let F := q128 Real.exp s
    0 < score q126 p s k (List.ofFn a) (List.ofFn b) r (q30 w) (q30 v) ↔
      dist d c < r ∧ |q66 Real.exp p z| < 1/((k:ℝ)+1) ∧
      (‖v‖ < 1 ∨ 0 < ‖fderiv ℝ F z v‖) ∧ (‖w‖ < 1 ∨ ‖F d‖ < ‖F z‖) := by
  dsimp only
  let c := fun j => (a j : ℝ)
  let d := fun j => (b j : ℝ)
  let z := c + (r : ℝ) • w
  have vals (u : Fin s.length → ℝ) (q : P) := (q141 q u v).1
  have normVal (u : Fin s.length → ℝ) :
      q61 q126 s (fun t => (poly q126 (q30 u) (q30 v) t).1) = ‖q128 Real.exp s u‖ := by
    rw [q62]
    simp only [vals]
    rfl
  have normDeriv : q61 q126 s (fun t => (poly q126 (q30 z) (q30 v) t).2) =
      ‖fderiv ℝ (q128 Real.exp s) z v‖ := by
    rw [q62]
    simp only [q135]
  have hInf (x y : ℝ) : 0 < q49 q126 x y ↔ 0 < x ∧ 0 < y := by
    change 0 < -(max (-x) (-y)) ↔ _
    simp
  have hSub (x y : ℝ) : 0 < q133 q126 x y ↔ y < x := sub_pos
  have hSup (x y : ℝ) : 0 < q126.sup x y ↔ 0 < x ∨ 0 < y := lt_max_iff
  have hMag (x : ℝ) : mag q126 x = |x| := abs_eq_max_neg.symm
  have hZ : (fun i => q126.add (q126.lit ((List.ofFn a).getD i 0)) (q126.mul (q126.lit r) (q30 w i))) = q30 z := by
    funext i
    simp only [q46, q31]
    rfl
  have hB : (fun i => q126.lit ((List.ofFn b).getD i 0)) = q30 d := funext (q46 b)
  have hdist : q61 q126 (List.range s.length) (fun i =>
      q133 q126 (q126.lit ((List.ofFn b).getD i 0)) (q126.lit ((List.ofFn a).getD i 0))) = dist d c := by
    rw [q65, dist_eq_norm]
    simp only [q133, q46, q32, ← sub_eq_add_neg]
    rfl
  have hNorm (u : Fin s.length → ℝ) : q61 q126 (List.range s.length) (q30 u) = ‖u‖ := by
    rw [q65]
    simp only [q32]
  simp only [score, hZ, hB, hInf, hSub, hSup, hMag, hNorm, hdist, normDeriv, normVal]
  rw [vals]
  simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  rfl

lemma q143 {D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} :
    IsUnit D ↔ ∀ v, ‖v‖ = 1 → 0 < ‖D v‖ := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · rintro ⟨hi,_⟩ v hv
    apply norm_pos_iff.mpr
    intro hz
    have := hi (hz.trans (map_zero D).symm)
    simp [this] at hv
  · intro h
    have hker (v) (hz : D v = 0) : v = 0 := by
      by_contra hn
      have hv := norm_pos_iff.mpr hn
      have h1 : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_mul_cancel₀ hv.ne']
      simpa [hz] using h _ h1
    have hinj : Function.Injective D := fun v w h => sub_eq_zero.mp (hker (v-w) (by simp [h]))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp hinj⟩

end HThreeEval

namespace HThreeEval
open HThreeCode HThreeIntervals
variable {X Y : Type} [Primcodable X] [Primcodable Y]

lemma q88 : Primrec₂ q53 := by
  exact q106.comp (q103.comp (Primrec.const 0)
    (q99.comp (Primrec.const 1) (q100.comp Primrec.fst (q91.comp Primrec.snd)))) Primrec.snd
lemma q117 : Primrec₂ q144 := by
  have hl : Primrec fun w : ℚ × ℕ => q53 (-w.1) w.2 := q88.comp (q105.comp Primrec.fst) Primrec.snd
  refine Primrec.ite ?_ (q101.comp hl) (q106.comp (Primrec.const 3) (q98.comp Primrec.fst))
  exact ((q102.comp hl (Primrec.const 0)).not).of_eq fun p => not_le
lemma q96 : Primrec q68 := Primrec.id.pair (Primrec.const 0)
lemma q95 : Primrec₂ q67 :=
  (q99.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (q99.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
lemma q90 : Primrec q59 := (q105.comp Primrec.fst).pair Primrec.snd
lemma q70 : Primrec (abs : ℚ → ℚ) :=
  (q103.comp Primrec.id q105).of_eq fun _ => (abs_eq_max_neg ..).symm
lemma q115 : Primrec₂ q136 := by
  let a : (Box × Box) → ℚ := fun w => w.1.1
  let b : (Box × Box) → ℚ := fun w => w.2.1
  let c : (Box × Box) → ℚ := fun w => w.1.2
  let d : (Box × Box) → ℚ := fun w => w.2.2
  have ha : Primrec a := Primrec.fst.comp Primrec.fst
  have hb : Primrec b := Primrec.fst.comp Primrec.snd
  have hc : Primrec c := Primrec.snd.comp Primrec.fst
  have hd : Primrec d := Primrec.snd.comp Primrec.snd
  exact (q104.comp ha hb).pair (q99.comp
    (q99.comp (q104.comp (q70.comp ha) hd) (q104.comp (q70.comp hb) hc)) (q104.comp hc hd))
lemma q85 : Primrec₂ q50 :=
  (q103.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (q103.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
lemma q87 : Primrec₂ q51 :=
  (q100.comp q99 (Primrec.const 2)).pair (q100.comp (q107.comp Primrec.snd Primrec.fst) (Primrec.const 2))
lemma q79 : Primrec₂ q28 := by
  exact q87.comp (q88.comp (q107.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)) Primrec.fst) (q117.comp
    (q99.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) Primrec.fst)

lemma q74 (m : X → ℕ) {q : X → ℚ} (hq : Primrec q) :
    Primrec fun i => dLit (q12 (m i)) (q i) := (q96.comp hq).pair (Primrec.const (q68 0))
lemma q73 (m : X → ℕ) {a b : X → Box × Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => dAdd (q12 (m i)) (a i) (b i) :=
  (q95.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (q95.comp (Primrec.snd.comp ha) (Primrec.snd.comp hb))
lemma q75 (m : X → ℕ) {a b : X → Box × Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => dMul (q12 (m i)) (a i) (b i) :=
  (q115.comp (Primrec.fst.comp ha) (Primrec.fst.comp hb)).pair
    (q95.comp (q115.comp (Primrec.fst.comp ha) (Primrec.snd.comp hb))
      (q115.comp (Primrec.snd.comp ha) (Primrec.fst.comp hb)))

lemma q80 {m : X → ℕ} {x v : X → ℕ → Box} {bi : X → Bool × ℕ}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hb : Primrec bi) :
    Primrec fun i => q34 (q12 (m i)) (x i) (v i) (bi i) := by
  have hX := hx.comp Primrec.id (Primrec.snd.comp hb)
  have hV := hv.comp Primrec.id (Primrec.snd.comp hb)
  have hE := q79.comp hm hX
  apply ((Primrec.fst.comp hb).cond (hE.pair (q115.comp hE hV)) (hX.pair hV)).of_eq
  intro i
  cases hh : (bi i).1 <;> simp [q34, hh, q12]

lemma q81 {m : X → ℕ} {x v : X → ℕ → Box} {l : X → List (Bool × ℕ)}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hl : Primrec l) :
    Primrec fun i => q35 (q12 (m i)) (x i) (v i) (l i) := by
  apply Primrec.list_foldr (h := fun i t => dMul (q12 (m i)) (q34 (q12 (m i)) (x i) (v i) t.1) t.2) hl (Primrec.const (q68 1, q68 0))
  unfold Primrec₂
  let B := (Bool × ℕ) × (Box × Box)
  have hfac := q80 (m := fun t : X × B => m t.1)
    (x := fun t => x t.1) (v := fun t => v t.1) (bi := fun t => t.2.1)
    (hm.comp Primrec.fst) (hx.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) (Primrec.fst.comp Primrec.snd)
  exact q75 (fun w : X × B => m w.1) hfac (b := fun w => w.2.2) (Primrec.snd.comp Primrec.snd)

lemma q97 {m : X → ℕ} {x v : X → ℕ → Box} {p : X → P}
    (hm : Primrec m) (hx : Primrec₂ x) (hv : Primrec₂ v) (hp : Primrec p) :
    Primrec fun i => poly (q12 (m i)) (x i) (v i) (p i) := by
  apply Primrec.list_foldr (h := fun i t => dAdd (q12 (m i)) (dMul (q12 (m i))
    (dLit (q12 (m i)) t.1.1) (q35 (q12 (m i)) (x i) (v i) t.1.2)) t.2) hp (Primrec.const (q68 0, q68 0))
  unfold Primrec₂
  let B := (ℤ × List (Bool × ℕ)) × (Box × Box)
  have hprod := q81 (m := fun t : X × B => m t.1)
    (x := fun t => x t.1) (v := fun t => v t.1) (l := fun t => t.2.1.2)
    (hm.comp Primrec.fst) (hx.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hconst := q74 (fun w : X × B => m w.1) (q := fun w => (w.2.1.1 : ℚ))
    (q84.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  exact q73 (fun w : X × B => m w.1) (q75 (fun w : X × B => m w.1) hconst hprod)
    (b := fun w => w.2.2) (Primrec.snd.comp Primrec.snd)

lemma q89 {m : X → ℕ} {f : X → Box} (hf : Primrec f) :
    Primrec fun i => mag (q12 (m i)) (f i) := q85.comp hf (q90.comp hf)
lemma q114 {m : X → ℕ} {a b : X → Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => q133 (q12 (m i)) (a i) (b i) := q95.comp ha (q90.comp hb)
lemma q83 {m : X → ℕ} {a b : X → Box} (ha : Primrec a) (hb : Primrec b) :
    Primrec fun i => q49 (q12 (m i)) (a i) (b i) :=
  q90.comp (q85.comp (q90.comp ha) (q90.comp hb))
lemma q94 {m : X → ℕ} {f : X → Y → Box} {l : X → List Y} (hf : Primrec₂ f) (hl : Primrec l) :
    Primrec fun i => q61 (q12 (m i)) (l i) (f i) := by
  apply Primrec.list_foldr (h := fun i t => q50 (mag (q12 (m i)) (f i t.1)) t.2) hl (Primrec.const (q68 0))
  unfold Primrec₂
  have hval : Primrec (fun w : X × (Y × Box) => f w.1 w.2.1) := hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  exact q85.comp (q85.comp hval (q90.comp hval)) (Primrec.snd.comp Primrec.snd)

lemma q113 {m : X → ℕ} {Pp : X → P} {S : X → List P} {K : X → ℕ}
    {A B : X → List ℚ} {rad : X → ℚ} {w v : X → ℕ → Box}
    (hm : Primrec m) (hp : Primrec Pp) (hs : Primrec S) (hk : Primrec K) (ha : Primrec A)
    (hb : Primrec B) (hr : Primrec rad) (hw : Primrec₂ w) (hv : Primrec₂ v) :
    Primrec fun i => score (q12 (m i)) (Pp i) (S i) (K i) (A i) (B i) (rad i) (w i) (v i) := by
  let ctr := fun (i : X) j => q68 ((A i).getD j 0)
  let sample := fun (i : X) j => q68 ((B i).getD j 0)
  let z := fun (i : X) j => q67 (ctr i j) (q136 (q68 (rad i)) (w i j))
  have hC : Primrec₂ ctr := q96.comp ((Primrec.list_getD 0).comp (ha.comp Primrec.fst) Primrec.snd)
  have hB : Primrec₂ sample := q96.comp ((Primrec.list_getD 0).comp (hb.comp Primrec.fst) Primrec.snd)
  have hZ : Primrec₂ z := q95.comp hC (q115.comp (q96.comp (hr.comp Primrec.fst)) hw)
  have hIdx : Primrec (fun i => List.range (S i).length) := Primrec.list_range.comp (Primrec.list_length.comp hs)
  have hD := q94 (m := m) (f := fun i j => q133 (q12 (m i)) (sample i j) (ctr i j))
    (q95.comp₂ hB (q90.comp₂ hC)) hIdx
  have hzP : Primrec₂ fun i t => poly (q12 (m i)) (z i) (v i) t := by
    unfold Primrec₂
    exact q97 (m := fun t : X × P => m t.1) (x := fun t => z t.1) (v := fun t => v t.1) (p := Prod.snd) (hm.comp Primrec.fst) (hZ.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) Primrec.snd
  have hbP : Primrec₂ fun i t => poly (q12 (m i)) (sample i) (v i) t := by
    unfold Primrec₂
    exact q97 (m := fun t : X × P => m t.1) (x := fun t => sample t.1) (v := fun t => v t.1) (p := Prod.snd) (hm.comp Primrec.fst) (hB.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
      (hv.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right) Primrec.snd
  exact q83 (m := m) (q114 (m := m) (q96.comp hr) hD)
    (q83 (m := m)
      (q114 (m := m) (q96.comp (q100.comp (Primrec.const 1)
        (q99.comp (q91.comp hk) (Primrec.const 1))))
        (q89 (m := m) (Primrec.fst.comp (hzP.comp Primrec.id hp))))
      (q83 (m := m)
        (q85.comp (q114 (m := m) (Primrec.const (q68 1)) (q94 (m := m) hv hIdx))
          (q94 (m := m) (Primrec.snd.comp₂ hzP) hs))
        (q85.comp (q114 (m := m) (Primrec.const (q68 1)) (q94 (m := m) hw hIdx))
          (q114 (m := m) (q94 (m := m) (Primrec.fst.comp₂ hzP) hs)
            (q94 (m := m) (Primrec.fst.comp₂ hbP) hs)))))

end HThreeEval

namespace HThreeEval
open HThreeIntervals HThreeCode Encodable
variable {X : Type} [Primcodable X]

lemma q72 : Primrec q8 := by
  have hbox : Primrec₂ q9 :=
    (q107.comp (q100.comp (q91.comp Primrec.snd) (q91.comp Primrec.fst)) (Primrec.const 1)).pair
      (q100.comp (Primrec.const 1) (q91.comp Primrec.fst))
  exact Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp (Primrec.nat_mul.comp
    (Primrec.const 2) Primrec.id))) hbox

lemma q116 {A : Type} [Primcodable A] : Primrec₂ (@q142 A) := by
  let f := fun (l : List A) (t : ℕ × List (List A)) =>
    t.2.flatMap fun v => l.map fun a => a :: v
  have hf : Primrec₂ f := by
    unfold Primrec₂
    apply Primrec.list_flatMap (g := fun (w : List A × (ℕ × List (List A))) v => w.1.map fun a => a :: v) (Primrec.snd.comp Primrec.snd)
    unfold Primrec₂
    exact Primrec.list_map (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp₂ Primrec₂.right (Primrec.snd.comp₂ Primrec₂.left))
  refine (Primrec.nat_rec (Primrec.const ([[]] : List (List A))) hf).of_eq ?_
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih, f, q142]

lemma q7 {A : Type} [Primcodable A] {f : X → List A} {R : X → A → Prop}
    [DecidableRel R] (hf : Primrec f) (hR : PrimrecRel R) :
    PrimrecPred fun i => ∀ t ∈ f i, R i t :=
  hR.swap.forall_mem_list.comp hf Primrec.id

/-- Each universal test ranges over an explicitly constructed finite list. -/
lemma q71 {m : X → ℕ} {Pp : X → P} {S : X → List P} {K : X → ℕ}
    {A B : X → List ℚ} {rad : X → ℚ}
    (hm : Primrec m) (hp : Primrec Pp) (hs : Primrec S) (hk : Primrec K) (ha : Primrec A)
    (hb : Primrec B) (hr : Primrec rad) :
    PrimrecPred fun i => q4 (Pp i) (S i) (K i) (A i) (B i) (rad i) (m i) := by
  classical
  let cells := fun i => q142 (q8 (m i)) (S i).length
  have hc : Primrec cells := q116.comp (q72.comp hm) (Primrec.list_length.comp hs)
  let W := (X × List Box) × List Box
  let root := fun w : W => w.1.1
  have hroot : Primrec root := Primrec.fst.comp Primrec.fst
  let y := fun w : W => score (q12 (m (root w))) (Pp (root w)) (S (root w)) (K (root w))
    (A (root w)) (B (root w)) (rad (root w)) (q131 w.1.2) (q131 w.2)
  have hy : Primrec y :=
    q113 (m := fun w => m (root w)) (w := fun w => q131 w.1.2) (v := fun w => q131 w.2)
      (hm.comp hroot) (hp.comp hroot) (hs.comp hroot) (hk.comp hroot) (ha.comp hroot)
      (hb.comp hroot) (hr.comp hroot)
      ((Primrec.list_getD (q68 0)).comp₂ (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)) Primrec₂.right)
      ((Primrec.list_getD (q68 0)).comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)
  have ht : PrimrecRel fun (w : X × List Box) (v : List Box) => (y (w,v)).2 < (y (w,v)).1 :=
    ((q102.comp (Primrec.fst.comp hy) (Primrec.snd.comp hy)).not).of_eq fun _ => not_le
  have hall := q7 (f := fun w : X × List Box => cells w.1) (hc.comp Primrec.fst) ht
  exact q7 (R := fun i u => ∀ v ∈ cells i, (y ((i,u),v)).2 < (y ((i,u),v)).1) hc hall

abbrev q2 := (P × List P) × ℕ
abbrev q3 := ((List ℚ × List ℚ) × ℚ) × ℕ
def q148 (i : q2) (w : q3) :=
  w.1.1.1.length = i.1.2.length ∧ w.1.1.2.length = i.1.2.length ∧
  q4 i.1.1 i.1.2 i.2 w.1.1.1 w.1.1.2 w.1.2 (w.2+1)

lemma q119 : PrimrecRel q148 := by
  have hp : Primrec fun w : q2 × q3 => w.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec fun w : q2 × q3 => w.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec fun w : q2 × q3 => w.1.2 := Primrec.snd.comp Primrec.fst
  have hW : Primrec fun w : q2 × q3 => w.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have ha := Primrec.fst.comp hW
  have hb := Primrec.snd.comp hW
  have hr : Primrec fun w : q2 × q3 => w.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hm : Primrec fun w : q2 × q3 => w.2.2+1 := Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  have hlen := Primrec.list_length.comp hs
  exact (Primrec.eq.comp (Primrec.list_length.comp ha) hlen).and
    ((Primrec.eq.comp (Primrec.list_length.comp hb) hlen).and (q71 hm hp hs hk ha hb hr))

lemma q15 : ∃ c : q2 × ℕ → Bool, Computable c ∧
    ∀ i, (∃ t, c (i,t) = true) ↔ ∃ w, q148 i w := by
  let _ : Encodable q3 := (inferInstance : Primcodable q3).toEncodable
  let read := fun t => (decode (α := q3) t).getD default
  have hread : Primrec read := Primrec.option_getD.comp Primrec.decode (Primrec.const _)
  obtain ⟨di, hd⟩ := q119.comp Primrec.fst (hread.comp Primrec.snd)
  refine ⟨_, hd.to_comp, fun i => ⟨?_, ?_⟩⟩
  · rintro ⟨t,ht⟩
    exact ⟨read t, @of_decide_eq_true _ (di (i,t)) ht⟩
  · rintro ⟨w,hw⟩
    refine ⟨encode w, @decide_eq_true _ (di (i, encode w)) ?_⟩
    simpa only [read, encodek, Option.getD_some] using hw

end HThreeEval

namespace HThreeEval
open Metric Set

def q47 (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ) :=
  let c := fun i => (a i : ℝ)
  let d := fun i => (b i : ℝ)
  let F := q128 Real.exp s
  0 < r ∧ d ∈ ball c (r : ℝ) ∧
    (∀ z ∈ closedBall c (r : ℝ), |q66 Real.exp p z| < 1 / ((k : ℝ) + 1) ∧
      IsUnit (fderiv ℝ F z)) ∧ ∀ z ∈ sphere c (r : ℝ), ‖F d‖ < ‖F z‖

lemma q13 (p : P) (s : List P) (k : ℕ) (a b : Fin s.length → ℚ) (r : ℚ) :
    q47 p s k a b r ↔
    ∀ u v : Fin s.length → ℝ, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      0 < score q126 p s k (List.ofFn a) (List.ofFn b) r (q30 u) (q30 v) := by
  simp only [q129]
  let c := fun j => (a j : ℝ)
  let d := fun j => (b j : ℝ)
  let F := q128 Real.exp s
  have dist_aff (w : Fin s.length → ℝ) : dist (c + (r : ℝ) • w) c = |(r : ℝ)| * ‖w‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  constructor
  · rintro ⟨hr, hb, hball, hgap⟩ u v hu hv
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hd := dist_aff u
    rw [abs_of_pos hr'] at hd
    have hmem : c + (r : ℝ) • u ∈ closedBall c (r : ℝ) := mem_closedBall.mpr (hd.le.trans (by nlinarith))
    obtain ⟨hval, hinv⟩ := hball _ hmem
    refine ⟨mem_ball.mp hb, hval, ?_, ?_⟩
    · rcases hv.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ((q143.mp hinv) v h)
    · rcases hu.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr (hgap _ (mem_sphere.mpr (by simpa [h] using hd)))
  · intro h
    have hb : dist d c < (r : ℝ) := (h 0 0 (by simp) (by simp)).1
    have hr := (dist_nonneg (x := d) (y := c)).trans_lt hb
    let back := fun z : Fin s.length → ℝ => (r : ℝ)⁻¹ • (z - c)
    have hback z : c + (r : ℝ) • back z = z := by simp [back, smul_smul, hr.ne']
    have hnorm z : ‖back z‖ = dist z c / (r : ℝ) := by
      change ‖(r : ℝ)⁻¹ • (z - c)‖ = dist z c / (r : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm, div_eq_inv_mul]
    refine ⟨by exact_mod_cast hr, mem_ball.mpr hb, ?_, ?_⟩
    · intro z hz
      have hle : ‖back z‖ ≤ 1 := by
        rw [hnorm, div_le_one hr]
        exact mem_closedBall.mp hz
      have hdata (v : Fin s.length → ℝ) (hv : ‖v‖ ≤ 1) := h (back z) v hle hv
      change ∀ v : Fin s.length → ℝ, ‖v‖ ≤ 1 →
        dist d c < (r : ℝ) ∧ |q66 Real.exp p (c + (r : ℝ) • back z)| < 1 / ((k:ℝ)+1) ∧
        (‖v‖ < 1 ∨ 0 < ‖fderiv ℝ F (c + (r : ℝ) • back z) v‖) ∧ _ at hdata
      rw [hback] at hdata
      refine ⟨(hdata 0 (by simp)).2.1, q143.mpr fun v hv => ?_⟩
      exact ((hdata v hv.le).2.2.1).resolve_left hv.not_lt
    · intro z hz
      have hone : ‖back z‖ = 1 := by rw [hnorm, mem_sphere.mp hz, div_self hr.ne']
      have hgap := ((h (back z) 0 hone.le (by simp)).2.2.2).resolve_left hone.not_lt
      change ‖F d‖ < ‖F (c + (r : ℝ) • back z)‖ at hgap
      rwa [hback] at hgap

lemma q52 {n : ℕ} (l : List ℚ) (hl : l.length = n) :
    ∃ f : Fin n → ℚ, List.ofFn f = l := by
  subst n
  exact ⟨l.get, List.ofFn_get l⟩

lemma q149 (p : P) (s : List P) (k : ℕ) :
    (∃ w, q148 ((p,s),k) w) ↔ ∃ a b r, q47 p s k a b r := by
  constructor
  · rintro ⟨⟨⟨⟨A,B⟩,r⟩,m⟩, ha, hb, ht⟩
    obtain ⟨a, rfl⟩ := q52 A ha
    obtain ⟨b, rfl⟩ := q52 B hb
    exact ⟨a, b, r, (q13 ..).mpr (q6 (Nat.succ_pos m) ht)⟩
  · rintro ⟨a,b,r,h⟩
    obtain ⟨m,hm⟩ := q5 ((q13 ..).mp h)
    exact ⟨(((List.ofFn a,List.ofFn b),r),m), List.length_ofFn, List.length_ofFn, hm⟩

end HThreeEval

open HThreeEval

theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2.H3 := by
  obtain ⟨c,hc,h⟩ := q15
  exact ⟨c,hc, fun p s k => (h ((p,s),k)).trans (q149 p s k)⟩
