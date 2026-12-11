import OMAReductions.R_oeis_a309791_R1_H2_R1

/-! Ternary residue counts for the A309791 partial maps. Starting at 8x−3,
each division consumes one ternary digit. The two states distinguish the start
of a map from its interior. The resulting counts give an exact finite sieve,
a uniform power saving for infinite chains, and an arithmetic
test for whether an individual finite map word closes. The reverse binary
word count bounds each orbit range, and the finite cycle certificate excludes
periods through 1,000. The A309791 table
interpretation is from the catalog statement. PR #221008 also clears the
denominators of a word to characterize admissible starts. -/

namespace OMA.TernaryChain

open OMA.S_oeis_a309791

/-- A division may be followed by either of the two exits from a map. At a map
boundary only the exit with multiplier 8 is available. -/
inductive Move : Bool → ℕ → Bool → ℕ → Prop
  | divide (s : Bool) {u v : ℕ} : 2*u = 3*v → Move s u true v
  | eight (s : Bool) {u v : ℕ} : 8*u = 3*v+1 → Move s u false v
  | four {u v : ℕ} : 4*u = 3*v+1 → Move true u false v

def Survives : ℕ → Bool → ℕ → Prop
  | 0, _, _ => True
  | k+1, s, u => ∃ t v, Move s u t v ∧ Survives k t v

private theorem weaken {k s u} (h : Survives (k+1) s u) : Survives k s u := by
  induction k generalizing s u with
  | zero => trivial
  | succ k ih =>
    obtain ⟨t,v,m,tail⟩ := h
    exact ⟨t,v,m,ih tail⟩

private theorem divisions (j k z : ℕ) (s : Bool) (h : Survives k (s || decide (0 < j)) (2^j*z)) :
    Survives k s (3^j*z) := by
  induction j generalizing z s with
  | zero => simpa using h
  | succ j ih =>
    have tail : Survives k true (3^j*(2*z)) := ih (s := true) (z := 2*z) (by
      simpa [pow_succ, mul_assoc] using h)
    apply weaken
    exact ⟨true,3^j*(2*z), Move.divide s (by rw [pow_succ]; ring), tail⟩

private theorem step_survives {i x y k : ℕ} (h : MapsTo i x y) (tail : Survives k false (8*y-3)) :
    Survives (k+1) false (8*x-3) := by
  obtain ⟨hx,hy,eq⟩ := h
  let a := i/2
  let b := (i+1)/2
  have ha : (i+2)/2 = a+1 := by dsimp [a]; omega
  have hb : (i+3)/2 = b+1 := by dsimp [b]; omega
  rw [ha,hb,pow_succ,pow_succ] at eq
  have factor : 24*x-9 = 3*(8*x-3) := by omega
  rw [factor] at eq
  have clean : (3*y-1)*3^b = 2^a*(8*x-3) := by
    have e : 6*y-2 = 2*(3*y-1) := by omega
    rw [e] at eq
    nlinarith only [eq]
  have cop : (3^b).Coprime (2^a) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have divides := cop.dvd_of_dvd_mul_left (clean ▸ dvd_mul_left _ _)
  obtain ⟨z,hz⟩ := divides
  have root : 3*y-1 = 2^a*z := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^b by positivity)
    rw [clean,hz]; ring
  rw [hz]
  apply divisions
  have next : 3*(8*y-3)+1 = 8*(3*y-1) := by omega
  rw [root] at next
  have split : b = a ∨ b = a+1 := by dsimp [a,b]; omega
  rcases split with he | he
  · exact ⟨false,8*y-3,Move.eight _ (by rw [he,next]),tail⟩
  · have deep : (false || decide (0 < b)) = true := by simp [he]
    rw [deep]
    exact ⟨false,8*y-3,Move.four (by rw [next,he,pow_succ]; ring),tail⟩

/-- Every initial state of an infinite chain passes every level of the
ternary test. The labels may vary without any bound. -/
theorem infinite_survives (chain : ℕ → ℕ)
    (h : ∀ n, ∃ i, MapsTo i (chain n) (chain (n+1))) (k n : ℕ) :
    Survives k false (8*chain n-3) := by
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    obtain ⟨i,hi⟩ := h n
    exact step_survives hi (ih (n+1))

/-- The two counts record the options at the beginning and inside a map. -/
def counts : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 => ((counts k).2 + (counts k).1, (counts k).2 + 2*(counts k).1)

/-- Pell recurrence for the upper bound on length-k surviving residues. -/
theorem count_recurrence (k : ℕ) :
    (counts (k+2)).1 = 2*(counts (k+1)).1 + (counts k).1 := by
  simp [counts]
  omega

private theorem survives_divisible (k x : ℕ) (s : Bool) :
    Survives (k+1) s (3*x) ↔ Survives k true (2*x) := by
  constructor
  · rintro ⟨t,v,m,h⟩
    cases m with
    | divide _ e => convert h using 1; omega
    | eight _ e => omega
    | four e => omega
  · intro h
    exact ⟨true,2*x,Move.divide _ (by omega),h⟩

private theorem survives_one_mod (k x : ℕ) (s : Bool) :
    Survives (k+1) s (3*x+1) ↔ s = true ∧ Survives k false (4*x+1) := by
  constructor
  · rintro ⟨t,v,m,h⟩
    cases m with
    | divide _ e => omega
    | eight _ e => omega
    | four e => exact ⟨rfl, by convert h using 1; omega⟩
  · rintro ⟨rfl,h⟩
    exact ⟨false,4*x+1,Move.four (by omega),h⟩

private theorem survives_two_mod (k x : ℕ) (s : Bool) :
    Survives (k+1) s (3*x+2) ↔ Survives k false (8*x+5) := by
  constructor
  · rintro ⟨t,v,m,h⟩
    cases m with
    | divide _ e => omega
    | eight _ e => convert h using 1; omega
    | four e => omega
  · intro h
    exact ⟨false,8*x+5,Move.eight _ (by omega),h⟩

private theorem ternary_sum (f : ℕ → ℕ) (m : ℕ) :
    ∑ n ∈ Finset.range (m*3), f n =
      ∑ r ∈ Finset.range 3, ∑ q ∈ Finset.range m, f (3*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := m)]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]

open Classical in
/-- A complete period on every ternary-unit arithmetic progression contains exactly the
prescribed number of finite survivors, in either automaton state. -/
theorem survivors_on_progression (k : ℕ) (s : Bool) (c b : ℕ) (hc : c % 3 ≠ 0) :
    ((Finset.range (3^k)).filter (fun q => Survives k s (c*q+b))).card =
      if s then (counts k).2 else (counts k).1 := by
  classical
  simp only [Finset.card_filter]
  induction k generalizing s c b with
  | zero => cases s <;> simp [counts,Survives]
  | succ k ih =>
    rw [pow_succ, ternary_sum]
    have step (r : ℕ) :
        (∑ q ∈ Finset.range (3^k), if Survives (k+1) s (c*(3*q+r)+b) then 1 else 0) =
        if (c*r+b)%3 = 0 then (counts k).2 else
          if (c*r+b)%3 = 1 then (if s then (counts k).1 else 0) else (counts k).1 := by
      let d := c*r+b
      have hd : d = 3*(d/3)+d%3 := by omega
      have decomp (q : ℕ) : c*(3*q+r)+b = 3*(c*q+d/3) + d%3 := by
        calc
          _ = 3*(c*q)+d := by dsimp [d]; ring
          _ = _ := by omega
      change _ = if d%3=0 then _ else if d%3=1 then _ else _
      simp_rw [decomp]
      have h2 : (2*c)%3 ≠ 0 := by omega
      have h4 : (4*c)%3 ≠ 0 := by omega
      have h8 : (8*c)%3 ≠ 0 := by omega
      rcases (show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega) with h|h|h
      · simp only [h, add_zero, ite_true, survives_divisible]
        simp only [Nat.mul_add, ← Nat.mul_assoc]
        exact ih true (2*c) _ h2
      · simp only [h, show (1:ℕ)≠0 by decide, if_false, survives_one_mod]
        cases s with
        | false => simp
        | true =>
          simp only [true_and, if_true, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
          exact ih false (4*c) _ h4
      · simp only [h, show (2:ℕ)≠0 by decide, show (2:ℕ)≠1 by decide, if_false,
          survives_two_mod]
        simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
        exact ih false (8*c) _ h8
    simp_rw [step]
    let a := c%3
    let z := b%3
    have ha : a=1 ∨ a=2 := by dsimp [a]; omega
    have hz : z ≤ 2 := by dsimp [z]; omega
    have residue (r : ℕ) : (c*r+b)%3 = (a*r+z)%3 := by
      dsimp [a,z]; simp [Nat.add_mod,Nat.mul_mod]
    simp_rw [residue]
    rcases ha with h|h <;> rw [h] <;> interval_cases z <;> cases s <;>
      simp [Finset.sum_range_succ,counts] <;> omega

open Classical in
/-- Exact number of level-k finite survivors in any interval of 3^k positive starts. -/
theorem survivors_on_interval_eq (start k : ℕ) :
    ((Finset.Ioc start (start+3^k)).filter (fun x => Survives k false (8*x-3))).card
       = (counts k).1 := by
  classical
  have bound := survivors_on_progression k false 8 (8*start+5) (by decide)
  simp only [Bool.false_eq_true,if_false] at bound
  rw [← bound]
  apply Finset.card_bij' (fun x _ => x-(start+1)) (fun q _ => q+(start+1))
  · intro x hx
    obtain ⟨hx,h⟩ := Finset.mem_filter.mp hx
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by convert h using 1; omega⟩
  · intro q hq
    obtain ⟨hq,h⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr (by omega),by convert h using 1; omega⟩
  · intro x hx
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1
    omega
  · intros; omega

open Filter
open scoped Topology

/-- Positive integers surviving every finite ternary test. -/
def Exceptional (x : ℕ) : Prop := 0 < x ∧ ∀ k, Survives k false (8*x-3)

noncomputable def exceptionalCount (start width : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc start (start+width)).filter Exceptional).card

theorem infinite_exceptional (chain : ℕ → ℕ)
    (h : ∀ n, ∃ i, OMA.S_oeis_a309791.MapsTo i (chain n) (chain (n+1))) (n : ℕ) :
    Exceptional (chain n) :=
  ⟨(h n).choose_spec.1, fun k => infinite_survives chain h k n⟩

theorem sieve_count (start k : ℕ) : exceptionalCount start (3^k) ≤ (counts k).1 := by
  classical
  apply le_trans _ ((survivors_on_interval_eq start k).le)
  exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.2 k⟩)

private theorem count_growth (k : ℕ) :
    ((counts k).1 : ℝ) ≤ (1+Real.sqrt 2)^k ∧
    ((counts k).2 : ℝ) ≤ Real.sqrt 2*(1+Real.sqrt 2)^k := by
  induction k with
  | zero =>
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have := Real.sqrt_nonneg (2:ℝ)
    simp only [counts,Nat.cast_one,pow_zero,mul_one,le_refl,true_and]
    nlinarith
  | succ k ih =>
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hi : Real.sqrt 2 * (Real.sqrt 2 * (1+Real.sqrt 2)^k) = 2*(1+Real.sqrt 2)^k := by
      rw [← mul_assoc, ← sq, hs]
    simp only [counts,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- A power saving uniform in the initial point of the interval. -/
theorem interval_bound (start width : ℕ) (hw : 1 ≤ width) :
    (exceptionalCount start width : ℝ) ≤ (1+Real.sqrt 2) *
      (width : ℝ)^(Real.log (1+Real.sqrt 2) / Real.log 3) := by
  classical
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_near (by exact_mod_cast hw : (1:ℝ) ≤ width)
    (by norm_num : 1 < (3:ℝ))
  have wle : width ≤ 3^(k+1) := by exact_mod_cast hhi.le
  have hsub : exceptionalCount start width ≤ exceptionalCount start (3^(k+1)) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc
      (by rfl) (Nat.add_le_add_left wle _)))
  let r := 1 + Real.sqrt 2
  let a := Real.log r / Real.log 3
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : 0 ≤ a := div_nonneg (Real.log_nonneg (by dsimp [r]; linarith [Real.sqrt_nonneg (2:ℝ)]))
    (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^a = r := Real.rpow_logb (by norm_num) (by norm_num) hr
  have flip : r^k = ((3:ℝ)^k)^a := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),root]
  calc
    (exceptionalCount start width : ℝ) ≤ ((counts (k+1)).1 : ℝ) :=
      by exact_mod_cast hsub.trans (sieve_count start (k+1))
    _ ≤ r^(k+1) := (count_growth _).1
    _ = r*((3:ℝ)^k)^a := by rw [pow_succ',flip]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hlo ha) hr.le

/-- Exceptional starting values have zero upper Banach density. -/
theorem uniform_zero_density {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ width : ℕ in atTop, ∀ start, (exceptionalCount start width : ℝ) / width < ε := by
  let r := 1+Real.sqrt 2
  let a := Real.log r / Real.log 3
  have hr : 0 < r := by dsimp [r]; positivity
  have ha : a < 1 := by
    apply (div_lt_one (Real.log_pos (by norm_num))).mpr
    apply Real.log_lt_log hr
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    dsimp [r]; nlinarith
  have lim : Tendsto (fun w : ℕ => (w:ℝ)^(-(1-a))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp tendsto_natCast_atTop_atTop
  have lim' : Tendsto (fun w : ℕ => r*(w:ℝ)^(-(1-a))) atTop (𝓝 0) := by
    simpa using lim.const_mul r
  filter_upwards [lim'.eventually (gt_mem_nhds he),eventually_ge_atTop 1] with w small hw start
  have pos : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  calc
    (exceptionalCount start w : ℝ)/w ≤ (r*(w:ℝ)^a)/w :=
      div_le_div_of_nonneg_right (interval_bound _ _ hw) pos.le
    _ = r*(w:ℝ)^(-(1-a)) := by rw [neg_sub, Real.rpow_sub_one pos.ne', mul_div_assoc]
    _ < ε := small

open OMA.S_oeis_a309791

def gain (i : ℕ) := 2^(i/2+3)
def scale (i : ℕ) := 3^((i+1)/2+1)
def loss (i : ℕ) := 3^((i+1)/2)

def totalGain (w : List ℕ) := (w.map gain).prod
def totalScale (w : List ℕ) := (w.map scale).prod
def totalLoss : List ℕ → ℕ
  | [] => 0
  | i::w => totalGain w * loss i + scale i * totalLoss w

private theorem row_identity {i x y} (h : MapsTo i x y) :
    gain i * (8*x-3) = scale i * (8*y-3) + loss i := by
  obtain ⟨hx,hy,e⟩ := h
  have ha : (i+2)/2 = i/2+1 := by omega
  have hb : (i+3)/2 = (i+1)/2+1 := by omega
  have e1 : 24*x-9 = 3*(8*x-3) := by omega
  have e2 : 4*(6*y-2) = 3*(8*y-3)+1 := by omega
  rw [ha,hb,e1,pow_succ,pow_succ] at e
  unfold gain scale loss
  rw [pow_add, pow_succ 3]
  have e3 := congrArg (fun t => t*3^((i+1)/2)) e2
  nlinarith only [e,e3]

/-- The constant loss is strictly positive along any nonempty word. -/
theorem totalLoss_pos {w : List ℕ} (hw : w ≠ []) : 0 < totalLoss w := by
  have positive (l : List ℕ) : 0 < totalGain l := List.prod_pos (fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact pow_pos (by decide) _)
  cases w with
  | nil => contradiction
  | cons i w =>
    exact Nat.add_pos_left (Nat.mul_pos (positive _) (pow_pos (by decide) _)) _

def Follows : List ℕ → ℕ → ℕ → Prop
  | [], x, y => x=y
  | i::w, x, y => ∃ z, MapsTo i x z ∧ Follows w z y

theorem word_identity {w : List ℕ} {x y} (h : Follows w x y) :
    totalGain w * (8*x-3) = totalScale w * (8*y-3) + totalLoss w := by
  induction w generalizing x y with
  | nil => subst y; simp [totalGain,totalScale,totalLoss]
  | cons i w ih =>
    obtain ⟨z,hz,tail⟩ := h
    simp only [totalGain,totalScale,List.map_cons,List.prod_cons,totalLoss]
    have h1 := row_identity hz
    have h2 := ih tail
    unfold totalGain totalScale at *
    linear_combination (w.map gain).prod*h1 + scale i*h2

private theorem segment {c : ℕ → ℕ} (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))
    (n k : ℕ) : ∃ w : List ℕ, w.length=k ∧ Follows w (c n) (c (n+k)) := by
  induction k generalizing n with
  | zero => exact ⟨[],rfl,by simp [Follows]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := h n
    obtain ⟨w,hw,tail⟩ := ih (n+1)
    exact ⟨i::w,by simp [hw],c (n+1),hi,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail⟩

/-- A repeated state forces a nonempty word with a positive gain excess.
The quotient of its loss by that excess is the exact state in 8x−3 coordinates. -/
theorem cycle_obstruction {c : ℕ → ℕ} (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))
    {n m : ℕ} (lt : n < m) (eq : c n = c m) :
    ∃ w : List ℕ, w ≠ [] ∧ totalScale w < totalGain w ∧
      totalLoss w = (totalGain w-totalScale w)*(8*c n-3) := by
  obtain ⟨w,hw,seg⟩ := segment h n (m-n)
  rw [Nat.add_sub_of_le lt.le, ← eq] at seg
  have hn : w ≠ [] := by rintro rfl; simp at hw; omega
  have pos := totalLoss_pos hn
  have ar := word_identity seg
  have gainLt : totalScale w < totalGain w := by
    by_contra! hb
    have := Nat.mul_le_mul_right (8*c n-3) hb
    omega
  refine ⟨w,hn,gainLt,?_⟩
  rw [Nat.sub_mul]; omega

open OMA.S_oeis_a309791

private theorem row_converse {i x y : ℕ} (hx : 0<x) (hy : 0<y)
    (h : gain i*(8*x-3) = scale i*(8*y-3)+loss i) : MapsTo i x y := by
  refine ⟨hx,hy,?_⟩
  have ha : (i+2)/2 = i/2+1 := by omega
  have hb : (i+3)/2 = (i+1)/2+1 := by omega
  have e1 : 24*x-9 = 3*(8*x-3) := by omega
  have e2 : 4*(6*y-2) = 3*(8*y-3)+1 := by omega
  unfold gain scale loss at h
  rw [pow_add,pow_succ 3] at h
  rw [ha,hb,e1,pow_succ,pow_succ]
  have e3 := congrArg (fun t => t*3^((i+1)/2)) e2
  nlinarith only [h,e3]

private theorem product_coprime (w : List ℕ) : (totalGain w).Coprime 3 := by
  induction w with
  | nil => simp [totalGain]
  | cons i w ih =>
    change (gain i * totalGain w).Coprime 3
    exact (Nat.coprime_mul_iff_left).mpr ⟨(by decide : Nat.Coprime 2 3).pow_left _,ih⟩

/-- Clearing all denominators loses no admissibility information for a finite
word with prescribed positive endpoints. -/
theorem word_iff {w : List ℕ} {x y : ℕ} (hx : 0<x) (hy : 0<y) :
    Follows w x y ↔ totalGain w * (8*x-3) = totalScale w * (8*y-3) + totalLoss w := by
  refine ⟨word_identity, ?_⟩
  induction w generalizing x with
  | nil => simp only [totalGain,totalScale,totalLoss,List.map_nil,List.prod_nil,one_mul,add_zero,Follows]; omega
  | cons i w ih =>
    intro eq
    change gain i*totalGain w*(8*x-3) = scale i*totalScale w*(8*y-3) +
      (totalGain w*loss i+scale i*totalLoss w) at eq
    let u := gain i*(8*x-3)
    let v := totalScale w*(8*y-3)+totalLoss w
    have reorder : totalGain w*u = totalGain w*loss i + scale i*v := by
      dsimp [u,v]; linear_combination eq
    have pos : 0 < totalGain w := by
      by_contra! hz
      have hc := product_coprime w
      simp [Nat.eq_zero_of_le_zero hz] at hc
    have le : loss i ≤ u := Nat.le_of_mul_le_mul_left (by omega : totalGain w*loss i ≤ totalGain w*u) pos
    have diff : totalGain w*(u-loss i) = scale i*v := by rw [Nat.mul_sub]; omega
    have cop : (scale i).Coprime (totalGain w) := (product_coprime w).symm.pow_left _
    have divides : scale i ∣ u-loss i := cop.dvd_of_dvd_mul_left (diff ▸ dvd_mul_right _ _)
    obtain ⟨q,hq⟩ := divides
    have qeq : gain i*(8*x-3) = scale i*q+loss i := by change u = _; omega
    have qtail : totalGain w*q = v := by
      apply Nat.eq_of_mul_eq_mul_left (by exact pow_pos (by decide) _ : 0 < scale i)
      rw [hq] at diff
      calc scale i * (totalGain w * q) = totalGain w * (scale i*q) := by ring
           _ = _ := diff
    have shape : scale i*q+loss i = loss i*(3*q+1) := by unfold scale loss; rw [pow_succ]; ring
    have h8 : 8 ∣ gain i*(8*x-3) := by
      unfold gain; rw [pow_add]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    rw [qeq,shape] at h8
    have hcop : Nat.Coprime 8 (loss i) := (by decide : Nat.Coprime 8 3).pow_right _
    have hmod : 8 ∣ 3*q+1 := hcop.dvd_of_dvd_mul_left h8
    let z := (q+3)/8
    have hz : 0<z := by dsimp [z]; omega
    have vq : 8*z-3=q := by dsimp [z]; omega
    refine ⟨z,row_converse hx hz (by rwa [vq]),ih hz ?_⟩
    rwa [vq]

/-- A word closes at x precisely when its positive excess divides its loss
with quotient 8x−3. -/
theorem closed_word_iff {w : List ℕ} (hw : w ≠ []) {x : ℕ} (hx : 0<x) :
    Follows w x x ↔ totalScale w < totalGain w ∧
      totalLoss w = (totalGain w-totalScale w)*(8*x-3) := by
  rw [word_iff hx hx, Nat.sub_mul]
  have pos := totalLoss_pos hw
  constructor
  · intro he
    constructor
    · by_contra! h
      have := Nat.mul_le_mul_right (8*x-3) h
      omega
    · omega
  · rintro ⟨h,he⟩
    have := Nat.mul_le_mul_right (8*x-3) h.le
    omega

/-- Once the excess is positive, divisibility and a single residue check
decide whether the word is a positive cycle, without a search over starts. -/
theorem cycle_test_iff (w : List ℕ) (hw : w ≠ []) :
    (∃ x : ℕ, 0 < x ∧ Follows w x x) ↔
      totalScale w < totalGain w ∧
      (totalGain w - totalScale w) ∣ totalLoss w ∧
      totalLoss w / (totalGain w - totalScale w) % 8 = 5 := by
  let d := totalGain w - totalScale w
  constructor
  · rintro ⟨x,hx,loop⟩
    obtain ⟨inc,id⟩ := (closed_word_iff hw hx).mp loop
    have pd : 0 < totalGain w - totalScale w := Nat.sub_pos_of_lt inc
    refine ⟨inc,⟨8*x-3,id⟩,?_⟩
    rw [id,Nat.mul_div_cancel_left _ pd]
    omega
  · rintro ⟨inc,divides,mod8⟩
    let q := totalLoss w / d
    let x := (q+3)/8
    have modq : q%8=5 := mod8
    have decode (v : ℕ) (h : v%8=5) : 0 < (v+3)/8 ∧ 8*((v+3)/8)-3=v := by omega
    have hx : 0<x := (decode q modq).1
    have qx : 8*x-3=q := (decode q modq).2
    refine ⟨x,hx,(closed_word_iff hw hx).mpr ⟨inc,?_⟩⟩
    rw [qx, Nat.mul_comm]
    exact (Nat.div_mul_cancel divides).symm

open OMA.S_oeis_a309791

private theorem move_functional {s u t v t' v'} (m : Move s u t v) (m' : Move s u t' v') :
    t=t' ∧ v=v' := by
  cases m <;> cases m' <;> constructor <;> first | rfl | omega

private theorem all_levels_next {s u} (h : ∀ k, Survives k s u) :
    ∃ t v, Move s u t v ∧ ∀ k, Survives k t v := by
  obtain ⟨t,v,m,_⟩ := h 1
  refine ⟨t,v,m,?_⟩
  intro k
  obtain ⟨t',v',m',tail⟩ := h (k+1)
  obtain ⟨rfl,rfl⟩ := move_functional m m'
  exact tail

private theorem finish_exit {x j u v i c : ℕ} (hx : 0<x)
    (acc : 3^j*u = 2^j*(8*x-3)) (edge : c*u=3*v+1) (mult : 8 ∣ c*u)
    (hi : gain i = c*2^j) (hs : scale i = 3*3^j) (hl : loss i = 3^j)
    (tail : ∀ k, Survives k false v) :
    ∃ i y, MapsTo i x y ∧ Exceptional y := by
  let y := (v+3)/8
  rw [edge] at mult
  have hy : 0<y := by dsimp [y]; omega
  have yval : 8*y-3=v := by dsimp [y]; omega
  have eq : gain i*(8*x-3)=scale i*(8*y-3)+loss i := by
    rw [hi,hs,hl,yval,mul_assoc,← acc]
    calc c*(3^j*u) = (c*u)*3^j := by ring
         _ = (3*3^j)*v+3^j := by rw [edge]; ring
  have hword : Follows [i] x y := (word_iff hx hy).2 (by
    simpa [totalGain,totalScale,totalLoss] using eq)
  obtain ⟨z,hz,rfl⟩ := hword
  exact ⟨i,y,hz,hy,by simpa only [yval] using tail⟩

private theorem find_exit {x : ℕ} (hx : 0<x) (u j : ℕ) (s : Bool)
    (hu : 0<u) (acc : 3^j*u=2^j*(8*x-3))
    (internal : s=true → 0<j ∧ 2∣u) (h : ∀ k, Survives k s u) :
    ∃ i y, MapsTo i x y ∧ Exceptional y := by
  induction u using Nat.strong_induction_on generalizing j s with
  | h u ih =>
    obtain ⟨t,v,m,tail⟩ := all_levels_next h
    cases m with
    | divide s edge =>
      have dec : v < u := by omega
      apply ih v dec (j+1) true (by omega) _ (by intro; constructor <;> omega) tail
      rw [pow_succ,pow_succ]
      calc 3^j * 3 * v = 3^j * (3*v) := by ring
           _ = 2*(3^j*u) := by rw [← edge]; ring
           _ = _ := by rw [acc]; ring
    | eight s edge =>
      apply finish_exit hx acc edge (dvd_mul_right 8 u) (i := 2*j) _ _ _ tail
      · unfold gain
        rw [show 2*j/2=j by omega,pow_add]
        ring
      · unfold scale
        rw [show (2*j+1)/2=j by omega,pow_succ]; ring
      · unfold loss
        rw [show (2*j+1)/2=j by omega]
    | four edge =>
      obtain ⟨hj,heven⟩ := internal rfl
      apply finish_exit hx acc edge (by omega) (i := 2*j-1) _ _ _ tail
      · unfold gain
        rw [show (2*j-1)/2+3=j+2 by omega,pow_add]
        ring
      · unfold scale
        rw [show (2*j-1+1)/2=j by omega,pow_succ]; ring
      · unfold loss
        rw [show (2*j-1+1)/2=j by omega]

/-- Passing every finite sieve level guarantees a whole original map leading to another such start. -/
theorem exceptional_next {x : ℕ} (h : Exceptional x) : ∃ i y, MapsTo i x y ∧ Exceptional y := by
  obtain ⟨hx,tail⟩ := h
  exact find_exit hx (8*x-3) 0 false (by omega) (by simp) (by simp) tail

/-- Passing every finite level is equivalent to the existence of an infinite original chain
with this prescribed positive start. The indices of its maps may be unbounded. -/
theorem exceptional_iff_infinite (x : ℕ) : Exceptional x ↔
    ∃ chain : ℕ → ℕ, chain 0=x ∧ ∀ n, ∃ i, MapsTo i (chain n) (chain (n+1)) := by
  constructor
  · intro h
    let X := {x : ℕ // Exceptional x}
    have succExists (a : X) : ∃ b : X, ∃ i, MapsTo i a.val b.val := by
      obtain ⟨i,y,hy,h⟩ := exceptional_next a.property
      exact ⟨⟨y,h⟩,i,hy⟩
    let f (a : X) := (succExists a).choose
    let a : X := ⟨x,h⟩
    refine ⟨fun n => (f^[n] a).val,rfl,?_⟩
    intro n
    change ∃ i, MapsTo i (f^[n] a).val (f^[n.succ] a).val
    rw [Function.iterate_succ_apply']
    exact (succExists _).choose_spec
  · rintro ⟨chain,rfl,h⟩
    exact infinite_exceptional chain h 0

open Classical in
/-- The reciprocals of all possible infinite starting values form a summable
series. In particular an injective infinite path must have summable reciprocal
states, even if its labels have no common bound. -/
theorem reciprocal_summable :
    Summable (fun n : ℕ => if Exceptional n then (1:ℝ)/n else 0) := by
  classical
  let f := fun n : ℕ => if Exceptional n then (1:ℝ)/n else 0
  have nonneg (n) : 0 ≤ f n := by dsimp [f]; split_ifs <;> positivity
  have growth (k : ℕ) : ((counts k).1 : ℝ) ≤ (5/2 : ℝ)^k ∧
      ((counts k).2 : ℝ) ≤ (3/2 : ℝ)*(5/2 : ℝ)^k := by
    induction k with
    | zero => norm_num [counts]
    | succ k ih =>
      have hp : 0 ≤ (5/2:ℝ)^k := by positivity
      simp only [counts,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      constructor <;> linarith [ih.1,ih.2]
  have shell (k a : ℕ) (ha : 3^k ≤ a) :
      ∑ x ∈ Finset.Ioc a (a+3^k), f x ≤ (5/6 : ℝ)^k := by
    let A := (Finset.Ioc a (a+3^k)).filter Exceptional
    calc
      _ = ∑ x ∈ A, (1:ℝ)/x := (Finset.sum_filter ..).symm
      _ ≤ ∑ _x ∈ A, (1:ℝ)/(3:ℝ)^k := by
        apply Finset.sum_le_sum
        intro x hx
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast ha.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1.le
      _ = (exceptionalCount a (3^k) : ℝ)/(3:ℝ)^k := by simp [A,exceptionalCount,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (5/2 : ℝ)^k/(3:ℝ)^k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (Nat.cast_le.mpr (sieve_count a k)).trans (growth k).1
      _ = _ := by rw [← div_pow]; norm_num
  have part (k : ℕ) : ∑ x ∈ Finset.Ioc 0 (3^k), f x ≤
      1 + 2*∑ j ∈ Finset.range k, (5/6 : ℝ)^j := by
    induction k with
    | zero =>
      rw [pow_zero,show Finset.Ioc 0 1 = ({1}:Finset ℕ) by decide, Finset.sum_singleton]
      simp [f]; split_ifs <;> norm_num
    | succ k ih =>
      have hn := Nat.zero_le (3^k)
      rw [pow_succ,← Finset.sum_Ioc_consecutive f (Nat.zero_le (3^k)) (by omega : (3:ℕ)^k ≤ 3^k*3),
        ← Finset.sum_Ioc_consecutive f (by omega : (3:ℕ)^k ≤ 3^k+3^k) (by omega : (3:ℕ)^k+3^k ≤ 3^k*3),
        Finset.sum_range_succ]
      have last := shell k (3^k+3^k) (Nat.le_add_right _ _)
      rw [show 3^k+3^k+3^k=3^k*3 by omega] at last
      linarith [shell k (3^k) le_rfl]
  have series := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/6) (by norm_num : (5/6 : ℝ)<1)
  apply summable_of_sum_range_le nonneg (c := 1+2*∑' k : ℕ, (5/6:ℝ)^k)
  intro n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (n : ℕ) (by decide : 1 < (3:ℕ))
  have sub : Finset.range n ⊆ Finset.Icc 0 (3^k) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hx).le.trans hk.le⟩
  have fzero : f 0 = 0 := by simp [f]
  calc
    _ ≤ ∑ x ∈ Finset.Icc 0 (3^k), f x := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => nonneg x)
    _ = ∑ x ∈ Finset.Ioc 0 (3^k), f x := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _), fzero,add_zero]
    _ ≤ _ := (part k).trans (by
      gcongr
      exact series.sum_le_tsum _ (fun _ _ => by positivity))

theorem injective_chain_reciprocals {c : ℕ → ℕ} (hinj : Function.Injective c)
    (h : ∀ n, ∃ i, OMA.S_oeis_a309791.MapsTo i (c n) (c (n+1))) :
    Summable (fun n => (1:ℝ)/c n) := by
  classical
  have hf := reciprocal_summable.comp_injective hinj
  simpa only [Function.comp_def,if_pos (infinite_exceptional c h _)] using hf

open Filter OMA.S_oeis_a309791
open scoped Topology

/-- On an injective infinite trajectory the product of the nominal
multipliers differs from the actual growth by a convergent factor. -/
theorem normalized_gain_limit {c labels : ℕ → ℕ} (inj : Function.Injective c)
    (h : ∀ n, MapsTo (labels n) (c n) (c (n+1))) :
    ∃ C : ℝ, 1 ≤ C ∧ Tendsto (fun n =>
      ((∏ j ∈ Finset.range n, (gain (labels j) : ℝ) / scale (labels j)) *
        ((8*c 0-3 : ℕ) : ℝ)) / ((8*c n-3 : ℕ) : ℝ)) atTop (𝓝 C) := by
  let q (j : ℕ) : ℝ := ((8*c j-3 : ℕ) : ℝ)
  let drift (j : ℕ) := 1/(3*q (j+1))
  have cq (j) : (c j : ℝ) ≤ q j := by
    have := (h j).1
    dsimp only [q]
    exact_mod_cast (show c j ≤ 8*c j-3 by omega)
  have pc (j) : 0 < (c j : ℝ) := by exact_mod_cast (h j).1
  have pq (j) := lt_of_lt_of_le (pc j) (cq j)
  have hd (j) : 0 ≤ drift j := by dsimp [drift]; positivity [pq (j+1)]
  have shifted := inj.comp (show Function.Injective (fun j : ℕ => j+1) from fun a b he => by change a+1=b+1 at he; omega)
  have sum := injective_chain_reciprocals (c := fun n => c (n+1)) shifted
    (fun j => ⟨labels (j+1),h (j+1)⟩)
  have small : Summable drift := sum.of_nonneg_of_le hd (fun j => by
    apply one_div_le_one_div_of_le (pc _)
    linarith [cq (j+1),pq (j+1)])
  have prod := (Real.multipliable_one_add_of_summable small).tendsto_prod_tprod_nat
  refine ⟨∏' j, (1+drift j),ge_of_tendsto' prod (fun n => Finset.one_le_prod (fun j _ => by linarith [hd j])),?_⟩
  have step (j) : (gain (labels j):ℝ)*q j = (scale (labels j):ℝ)*q (j+1)+(loss (labels j):ℝ) := by
    have e := word_identity (w := [labels j]) (x := c j) (y := c (j+1))
      (show Follows [labels j] (c j) (c (j+1)) from ⟨_,h j,rfl⟩)
    simp only [totalGain,totalScale,totalLoss,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,one_mul,mul_zero,add_zero] at e
    dsimp only [q]
    exact_mod_cast e
  have scal (j) : (scale (labels j):ℝ) = 3*(loss (labels j):ℝ) := by
    unfold scale loss; push_cast; ring
  have spos (j) : 0 < (scale (labels j):ℝ) := by unfold scale; positivity
  have algebra {a b u v z : ℝ} (hb : 0 < b) (hv : 0 < v)
      (hs : a*u=b*v+z) (scaleRel : b=3*z) : (a/b)*u=(1+1/(3*v))*v := by
    calc (a/b)*u = (a*u)/b := by ring
         _ = (b*v+z)/b := by rw [hs]
         _ = v+1/3 := by field_simp; linarith
         _ = (1+1/(3*v))*v := by field_simp
  have elem (j) : ((gain (labels j):ℝ)/(scale (labels j):ℝ))*q j =
      (1+drift j)*q (j+1) := algebra (spos _) (pq _) (step j) (scal j)
  have tel (n) : (∏ j ∈ Finset.range n, (gain (labels j):ℝ)/scale (labels j))*q 0 =
      (∏ j ∈ Finset.range n, (1+drift j))*q n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ]
      linear_combination ((gain (labels n):ℝ)/scale (labels n))*ih +
        (∏ j ∈ Finset.range n, (1+drift j))*(elem n)
  apply prod.congr (fun n => ?_)
  exact ((div_eq_iff (pq n).ne').mpr (tel n)).symm

open OMA.S_oeis_a309791

private def accepts : ℕ → Bool → ℕ → Bool
  | 0, _, _ => true
  | k+1, s, u =>
      let q := u/3
      if u%3 = 0 then accepts k true (2*q)
      else if u%3 = 1 then s && accepts k false (4*q+1)
      else accepts k false (8*q+5)

private theorem accepts_of_survives {k u : ℕ} {s : Bool} (h : Survives k s u) :
    accepts k s u = true := by
  induction k generalizing s u with
  | zero => rfl
  | succ k ih =>
    obtain ⟨t,v,m,tail⟩ := h
    cases m with
    | divide s eq =>
      have mod : u%3 = 0 := by omega
      have next : 2*(u/3) = v := by omega
      simpa [accepts,mod,next] using ih tail
    | eight s eq =>
      have mod : u%3 = 2 := by omega
      have next : 8*(u/3)+5 = v := by omega
      simpa [accepts,mod,next] using ih tail
    | four eq =>
      have mod : u%3 = 1 := by omega
      have next : 4*(u/3)+1 = v := by omega
      simpa [accepts,mod,next] using ih tail

private def rejectBlock (tail : ℕ) : ℕ → Bool → ℕ → ℕ → Bool
  | 0,s,_,B => !accepts tail s B
  | k+1,s,A,B =>
      [0,1,2].all fun r =>
        let d := A*r+B
        if d%3=0 then rejectBlock tail k true (2*A) (2*(d/3))
        else if d%3=1 then !s || rejectBlock tail k false (4*A) (4*(d/3)+1)
        else rejectBlock tail k false (8*A) (8*(d/3)+5)

private theorem rejectBlock_sound (tail k : ℕ) {s : Bool} {A B q : ℕ}
    (hc : rejectBlock tail k s A B = true) (hq : q < 3^k) :
    accepts (k+tail) s (A*q+B)=false := by
  induction k generalizing s A B q with
  | zero =>
    have eq : q=0 := by simpa using hq
    simpa [rejectBlock,eq] using hc
  | succ k ih =>
    let r := q%3
    let j := q/3
    let d := A*r+B
    let v := A*j+d/3
    have hr : r ∈ [0,1,2] := by dsimp [r]; simp; omega
    have hj : j < 3^k := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
      simpa [pow_succ] using hq
    have hde : A*q+B=3*v+d%3 := by
      dsimp [v,d]
      have hq' : q=3*j+r := by dsimp [j,r]; omega
      have hres := Nat.mod_add_div (A*r+B) 3
      calc A*q+B = A*(3*j+r)+B := congrArg (fun n => A*n+B) hq'
           _ = 3*(A*j)+(A*r+B) := by ring
           _ = _ := by omega
    change [0,1,2].all _ = true at hc
    have branch := List.all_eq_true.mp hc r hr
    change (if d%3=0 then _ else if d%3=1 then _ else _) = true at branch
    have step : k+1+tail=(k+tail)+1 := by omega
    have remainder : (3*v+d%3)%3=d%3 := by omega
    have quotient : (3*v+d%3)/3=v := by omega
    rw [step,hde,accepts,remainder,quotient]
    have mul (m : ℕ) : m*v = (m*A)*j + m*(d/3) := by dsimp [v]; ring
    rcases (show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega) with eq|eq|eq
    · simp only [eq,if_true] at branch
      have done := ih branch hj
      simpa [eq,mul] using done
    · simp only [eq,show ¬(1:ℕ)=0 by decide,if_false,if_true] at branch
      cases s with
      | false => simp [eq]
      | true =>
        have done := ih (by simpa using branch) hj
        simpa [eq,mul,Nat.add_assoc] using done
    · simp only [eq,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false] at branch
      have done := ih branch hj
      simpa [eq,mul,Nat.add_assoc] using done

set_option maxHeartbeats 0 in
private theorem first_block : rejectBlock 40 10 false 8 5 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem last_block : rejectBlock 43 7 false 8 (8*59049+5) = true := by decide +kernel

private theorem low_states : ∀ i : Fin 60000, accepts 50 false (8*(i.val+1)-3)=false := by
  intro i
  by_cases low : i.val<59049
  · have tested := rejectBlock_sound 40 10 first_block (q := i.val) low
    simpa [Nat.mul_add,Nat.add_assoc] using tested
  · have hi : i.val-59049 < 3^7 := by have := i.isLt; omega
    have tested := rejectBlock_sound 43 7 last_block (q := i.val-59049) hi
    have eq : 8*(i.val+1)-3=8*(i.val-59049)+(8*59049+5) := by omega
    rwa [eq]

theorem infinite_chain_state_gt_60000 {c : ℕ → ℕ}
    (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1))) (n : ℕ) : 60000 < c n := by
  have pos := (h n).choose_spec.1
  by_contra! le
  have no := low_states ⟨c n-1, by omega⟩
  have yes := accepts_of_survives (infinite_survives c h 50 n)
  simp [Nat.sub_add_cancel (by omega : 1 ≤ c n),yes] at no


private def halfSum (w : List ℕ) := (w.map (· / 2)).sum
private def upperSum (w : List ℕ) := (w.map (fun i => (i+1)/2)).sum

private theorem total_powers (w : List ℕ) :
    totalGain w = 2^(halfSum w+3*w.length) ∧
    totalScale w = 3^(upperSum w+w.length) ∧ halfSum w ≤ upperSum w := by
  induction w with
  | nil => decide
  | cons i w ih =>
    obtain ⟨hg,hs,hu⟩ := ih
    change 2^(i/2+3)*totalGain w = _ ∧ 3^((i+1)/2+1)*totalScale w = _ ∧ _
    rw [hg,hs,← pow_add,← pow_add]
    simp only [halfSum,upperSum,List.map_cons,List.sum_cons,List.length_cons] at *
    exact ⟨congrArg (fun a : ℕ => 2^a) (by omega),
      congrArg (fun a : ℕ => 3^a) (by omega),by omega⟩

private theorem sum_bound {w : List ℕ} (h : totalScale w < totalGain w) :
    halfSum w < 3*w.length := by
  obtain ⟨hg,hs,hu⟩ := total_powers w
  rw [hs,hg] at h
  by_contra! le
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
  have H : 2^(halfSum w+3*w.length) ≤ 3^(halfSum w+w.length) := by
    have small : (64:ℕ)^w.length ≤ 81^w.length := Nat.pow_le_pow_left (by decide) _
    have extra : (2:ℕ)^d ≤ 3^d := Nat.pow_le_pow_left (by decide) _
    convert Nat.mul_le_mul small extra using 1
    · rw [hd,show 3*w.length+d+3*w.length=6*w.length+d by omega,
        pow_add,pow_mul]
      rfl
    · rw [hd,show 3*w.length+d+w.length=4*w.length+d by omega,
        pow_add,pow_mul]
      rfl
  exact (not_lt_of_ge (H.trans (Nat.pow_le_pow_right (by decide) (by omega)))) h

/-- Consecutive rational approximants to log(2)/log(3) give an exact gap
for every upper power of two through exponent 6808. -/
theorem farey_power_gap {a b : ℕ} (cap : a < 6809) (grows : 3^b < 2^a) :
    10007 * 3^b ≤ 10000 * 2^a := by
  have upper : (2:ℕ)^1054 < 3^665 := by decide +kernel
  have lower : 10007*(3:ℕ)^3631 < 10000*2^5755 := by decide +kernel
  have log3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have hlog := Real.log_lt_log (by positivity : (0:ℝ)<3^b) (by exact_mod_cast grows : (3:ℝ)^b < 2^a)
  have up := Real.log_lt_log (by positivity : (0:ℝ)<2^1054) (by exact_mod_cast upper : (2:ℝ)^1054 < 3^665)
  have low := Real.log_lt_log (by positivity : (0:ℝ)<10007*3^3631)
    (by exact_mod_cast lower : (10007:ℝ)*3^3631 < 10000*2^5755)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlog up
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity)] at low
  simp only [Real.log_pow,Nat.cast_ofNat] at low
  have u_pos : 1054*b < 665*a := by
    by_contra! e
    have er : 665*(a:ℝ) ≤ 1054*b := by exact_mod_cast e
    nlinarith only [hlog,mul_nonneg (sub_nonneg.mpr up.le) (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_right er log3.le]
  have v_pos : 5755*b ≤ 3631*a := by omega
  let u := 665*a-1054*b
  let v := 3631*a-5755*b
  have pos : 1 ≤ u := by dsimp [u]; omega
  have eqA : a+1054*v = 5755*u := by dsimp [v,u]; omega
  have eqB : b+665*v = 3631*u := by dsimp [v,u]; omega
  have eqA' : (a:ℝ)+1054*v = 5755*u := by exact_mod_cast eqA
  have eqB' : (b:ℝ)+665*v = 3631*u := by exact_mod_cast eqB
  have p : 0 ≤ (u:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast pos)
  have inc := Real.log_lt_log (by norm_num : (0:ℝ)<10000) (by norm_num : (10000:ℝ)<10007)
  have base : 0 ≤ 5755*Real.log 2 - 3631*Real.log 3 := by linarith
  have logres : Real.log ((10007:ℝ)*3^b) ≤ Real.log ((10000:ℝ)*2^a) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    simp only [Real.log_pow]
    nlinarith only [low, mul_nonneg p base, mul_nonneg (Nat.cast_nonneg v) (sub_nonneg.mpr up.le),
      congrArg (fun t : ℝ => t*Real.log 2) eqA', congrArg (fun t : ℝ => t*Real.log 3) eqB']
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp logres

private theorem word_gap {w : List ℕ} (len : w.length ≤ 1000)
    (hg : totalScale w < totalGain w) : 10007*totalScale w ≤ 10000*totalGain w := by
  obtain ⟨g,s,_⟩ := total_powers w
  have cap := sum_bound hg
  rw [g,s] at hg ⊢
  exact farey_power_gap (by omega) hg

private theorem edge_bound {i x y} (h : MapsTo i x y) (hy : 60000 < y) :
    1440000 * (gain i * (8*x-3)) ≤ 1440001 * (scale i * (8*y-3)) := by
  have row := word_identity (w := [i]) (x := x) (y := y) ⟨y,h,rfl⟩
  simp only [totalGain,totalScale,totalLoss,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,one_mul,mul_zero,add_zero] at row
  have shape : scale i = 3 * loss i := by simp [scale, loss, pow_succ, Nat.mul_comm]
  have small : 1440000 ≤ 3*(8*y-3) := by omega
  rw [row,shape]
  nlinarith only [Nat.mul_le_mul_left (loss i) small]

private theorem segment_bounds {c : ℕ → ℕ}
    (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1))) (n k : ℕ) :
    ∃ w, w.length = k ∧ Follows w (c n) (c (n+k)) ∧
      1440000^k*totalGain w*(8*c n-3) ≤ 1440001^k*totalScale w*(8*c (n+k)-3) := by
  induction k generalizing n with
  | zero => exact ⟨[],rfl,rfl,by simp [totalGain,totalScale]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := h n
    obtain ⟨w,hlen,walk,bound⟩ := ih (n+1)
    have edge := edge_bound hi (infinite_chain_state_gt_60000 h (n+1))
    have off : n+1+k = n+(k+1) := by omega
    rw [off] at walk bound
    refine ⟨i::w,by simp [hlen],⟨c (n+1),hi,walk⟩,?_⟩
    change 1440000^(k+1)*(gain i*totalGain w)*(8*c n-3) ≤
      1440001^(k+1)*(scale i*totalScale w)*(8*c (n+(k+1))-3)
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (1440000^k*totalGain w) edge,
      Nat.mul_le_mul_left (1440001*scale i) bound]

set_option maxRecDepth 60000 in
/-- No infinite trajectory can revisit a state within the next thousand maps,
with no bound on the map indices. -/
theorem no_return_within_thousand {c : ℕ → ℕ} (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))
    (n L : ℕ) (positive : 0 < L) (len : L ≤ 1000) : c n ≠ c (n+L) := by
  intro same
  obtain ⟨w,hw,walk,rate⟩ := segment_bounds h n L
  rw [← same] at walk rate
  have nonempty : w ≠ [] := by intro e; simp [e] at hw; omega
  have loss := totalLoss_pos nonempty
  have ident := word_identity walk
  have hg : totalScale w < totalGain w := by
    by_contra! wrong
    have := Nat.mul_le_mul_right (8*c n-3) wrong
    omega
  have gap := word_gap (hw ▸ len) hg
  have pos := infinite_chain_state_gt_60000 h n
  have upper := Nat.le_of_mul_le_mul_right rate (by omega : 0 < 8*c n-3)
  have full : 10000*1440001^1000 < 10007*1440000^1000 := by decide +kernel
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le len
  rw [hd,pow_add,pow_add] at full
  have small : (1440000:ℕ)^d ≤ 1440001^d := Nat.pow_le_pow_left (by decide) _
  have cut : 10000*1440001^L < 10007*1440000^L := by
    have together : (10000*1440001^L)*1440000^d < (10007*1440000^L)*1440000^d := by
      nlinarith only [full,Nat.mul_le_mul_left (10000*1440001^L) small]
    exact Nat.lt_of_mul_lt_mul_right together
  have ps : 0 < totalScale w := by rw [(total_powers w).2.1]; positivity
  nlinarith only [Nat.mul_le_mul_left (1440000^L) gap,
    Nat.mul_le_mul_left 10000 upper,Nat.mul_lt_mul_of_pos_right cut ps]

private theorem finite_path {w : List ℕ} {x y : ℕ} (h : Follows w x y) :
    ∃ v : ℕ → ℕ, v 0 = x ∧ v w.length = y ∧
      ∀ j < w.length, ∃ i, MapsTo i (v j) (v (j+1)) := by
  induction w generalizing x with
  | nil => exact ⟨fun _ => x,rfl,h,by simp⟩
  | cons i w ih =>
    obtain ⟨z,hz,rest⟩ := h
    obtain ⟨v,v0,ve,vs⟩ := ih rest
    let u : ℕ → ℕ := fun n => match n with | 0 => x | n+1 => v n
    refine ⟨u,rfl,ve,?_⟩
    intro j hj
    cases j with
    | zero => exact ⟨i,by simpa [u,v0] using hz⟩
    | succ j => exact vs j (by simpa using hj)

/-- No positive state lies on a closed finite word of length one through one
thousand, regardless of the magnitude of any map index. -/
theorem no_closed_word_within_thousand {w : List ℕ} {x : ℕ} (hw : 0 < w.length)
    (len : w.length ≤ 1000) : ¬ Follows w x x := by
  intro walk
  obtain ⟨v,v0,ve,vs⟩ := finite_path walk
  let c : ℕ → ℕ := fun n => v (n%w.length)
  have h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)) := by
    intro n
    have hr := Nat.mod_lt n hw
    obtain ⟨i,hi⟩ := vs _ hr
    refine ⟨i,?_⟩
    have reduce : (n+1)%w.length=(n%w.length+1)%w.length :=
      (Nat.mod_add_mod n w.length 1).symm
    change MapsTo i (v (n%w.length)) (v ((n+1)%w.length))
    rw [reduce]
    by_cases last : n%w.length+1=w.length
    · simpa [last,ve,v0] using hi
    · rwa [Nat.mod_eq_of_lt (by omega : n%w.length+1 < w.length)]
  exact no_return_within_thousand h 0 w.length hw len (by simp [c])

theorem infinite_chain_state_gt_5000 {c : ℕ → ℕ}
    (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1))) (n : ℕ) : 5000 < c n := by
  exact lt_trans (by decide : 5000<60000) (infinite_chain_state_gt_60000 h n)

theorem no_return_within_hundred {c : ℕ → ℕ} (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))
    (n L : ℕ) (positive : 0 < L) (len : L ≤ 100) : c n ≠ c (n+L) := by
  exact no_return_within_thousand h n L positive (by omega)

theorem no_closed_word_within_hundred {w : List ℕ} {x : ℕ} (hw : 0 < w.length)
    (len : w.length ≤ 100) : ¬ Follows w x x := by
  exact no_closed_word_within_thousand hw (by omega)

open OMA.S_oeis_a309791
open Filter
open scoped Topology

/-- A finite run that completes the requested number of whole maps. -/
inductive Completes : ℕ → Bool → ℕ → Prop
  | done (s u) : Completes 0 s u
  | divide {t s u v} : 2*u=3*v → Completes (t+1) true v → Completes (t+1) s u
  | eight {t s u v} : 8*u=3*v+1 → Completes t false v → Completes (t+1) s u
  | four {t u v} : 4*u=3*v+1 → Completes t false v → Completes (t+1) true u

private theorem comp_zero (t u : ℕ) (s : Bool) :
    Completes (t+1) s (3*u) ↔ Completes (t+1) true (2*u) := by
  constructor
  · intro h
    cases h with
    | divide e q => convert q using 1; omega
    | eight e _ => omega
    | four e _ => omega
  · exact Completes.divide (by omega)

private theorem comp_one (t u : ℕ) (s : Bool) :
    Completes (t+1) s (3*u+1) ↔ s=true ∧ Completes t false (4*u+1) := by
  constructor
  · intro h
    cases h with
    | divide e _ => omega
    | eight e _ => omega
    | four e q => exact ⟨rfl,by convert q using 1; omega⟩
  · rintro ⟨rfl,h⟩
    exact .four (by omega) h

private theorem comp_two (t u : ℕ) (s : Bool) :
    Completes (t+1) s (3*u+2) ↔ Completes t false (8*u+5) := by
  constructor
  · intro h
    cases h with
    | divide e _ => omega
    | eight e q => convert q using 1; omega
    | four e _ => omega
  · exact Completes.eight (by omega)

private theorem comp_prefix {t : ℕ} (j z : ℕ) (s : Bool)
    (tail : Completes (t+1) (s || decide (0<j)) (2^j*z)) :
    Completes (t+1) s (3^j*z) := by
  induction j generalizing z s with
  | zero => simpa using tail
  | succ j ih =>
    apply Completes.divide (v := 3^j*(2*z)) (by rw [pow_succ]; ring)
    apply ih (s := true)
    simpa [pow_succ,mul_assoc] using tail

private theorem comp_lift {i x y t : ℕ} (h : MapsTo i x y)
    (tail : Completes t false (8*y-3)) : Completes (t+1) false (8*x-3) := by
  obtain ⟨hx,hy,eq⟩ := h
  let a := i/2
  let b := (i+1)/2
  have ha : (i+2)/2 = a+1 := by dsimp [a]; omega
  have hb : (i+3)/2 = b+1 := by dsimp [b]; omega
  rw [ha,hb,pow_succ,pow_succ] at eq
  have factor : 24*x-9 = 3*(8*x-3) := by omega
  rw [factor] at eq
  have clean : (3*y-1)*3^b = 2^a*(8*x-3) := by
    have e : 6*y-2 = 2*(3*y-1) := by omega
    rw [e] at eq
    nlinarith only [eq]
  have cop : (3^b).Coprime (2^a) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_left (clean ▸ dvd_mul_left _ _)
  have root : 3*y-1 = 2^a*z := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 3^b by positivity)
    rw [clean,hz]; ring
  rw [hz]
  apply comp_prefix
  have next : 3*(8*y-3)+1 = 8*(3*y-1) := by omega
  rw [root] at next
  have split : b = a ∨ b = a+1 := by dsimp [a,b]; omega
  rcases split with he | he
  · exact .eight (by rw [he,next]) tail
  · have deep : (false || decide (0 < b)) = true := by simp [he]
    rw [deep]
    exact .four (by rw [next,he,pow_succ]; ring) tail

private theorem comp_exit {x j u v i c : ℕ} (hx : 0<x)
    (acc : 3^j*u = 2^j*(8*x-3)) (edge : c*u=3*v+1) (mult : 8 ∣ c*u)
    (hi : gain i = c*2^j) (hs : scale i = 3*3^j) (hl : loss i = 3^j) :
    ∃ y, MapsTo i x y ∧ 8*y-3=v := by
  let y := (v+3)/8
  rw [edge] at mult
  have hy : 0<y := by dsimp [y]; omega
  have yval : 8*y-3=v := by dsimp [y]; omega
  have eq : gain i*(8*x-3)=scale i*(8*y-3)+loss i := by
    rw [hi,hs,hl,yval,mul_assoc,← acc]
    calc c*(3^j*u) = (c*u)*3^j := by ring
         _ = (3*3^j)*v+3^j := by rw [edge]; ring
  have hword : Follows [i] x y := (word_iff hx hy).2 (by
    simpa [totalGain,totalScale,totalLoss] using eq)
  obtain ⟨z,hz,rfl⟩ := hword
  exact ⟨y,hz,yval⟩

private theorem comp_first {x t : ℕ} (hx : 0<x) (u j : ℕ) (s : Bool)
    (hu : 0<u) (acc : 3^j*u=2^j*(8*x-3))
    (internal : s=true → 0<j ∧ 2∣u) (h : Completes (t+1) s u) :
    ∃ i y, MapsTo i x y ∧ Completes t false (8*y-3) := by
  induction u using Nat.strong_induction_on generalizing j s with
  | h u ih =>
    cases h with
    | @divide _ _ _ v edge tail =>
      apply ih v (by omega) (j+1) true (by omega) _ (by intro; constructor <;> omega) tail
      rw [pow_succ,pow_succ]
      calc 3^j * 3 * v = 3^j * (3*v) := by ring
           _ = 2*(3^j*u) := by rw [← edge]; ring
           _ = _ := by rw [acc]; ring
    | eight edge tail =>
      have he := comp_exit hx acc edge (dvd_mul_right 8 u) (i := 2*j) (by
        unfold gain; rw [show 2*j/2=j by omega,pow_add]; ring) (by
        unfold scale; rw [show (2*j+1)/2=j by omega,pow_succ]; ring) (by
        unfold loss; rw [show (2*j+1)/2=j by omega])
      obtain ⟨y,hm,eq⟩ := he
      exact ⟨_,y,hm,eq ▸ tail⟩
    | four edge tail =>
      obtain ⟨hj,heven⟩ := internal rfl
      have he := comp_exit hx acc edge (by omega) (i := 2*j-1) (by
        unfold gain; rw [show (2*j-1)/2+3=j+2 by omega,pow_add]; ring) (by
        unfold scale; rw [show (2*j-1+1)/2=j by omega,pow_succ]; ring) (by
        unfold loss; rw [show (2*j-1+1)/2=j by omega])
      obtain ⟨y,hm,eq⟩ := he
      exact ⟨_,y,hm,eq ▸ tail⟩

/-- Internal microstep survival counts whole maps precisely. -/
theorem completes_iff_word {x : ℕ} (hx : 0<x) (t : ℕ) :
    Completes t false (8*x-3) ↔ ∃ w y, w.length=t ∧ Follows w x y := by
  induction t generalizing x with
  | zero => exact ⟨fun _ => ⟨[],x,rfl,rfl⟩,fun _ => .done _ _⟩
  | succ t ih =>
    constructor
    · intro h
      obtain ⟨i,y,hm,tail⟩ := comp_first hx (8*x-3) 0 false (by omega) (by simp) (by simp) h
      obtain ⟨w,z,hw,hf⟩ := (ih hm.2.1).mp tail
      exact ⟨i::w,z,by simp [hw],y,hm,hf⟩
    · rintro ⟨w,z,hw,hf⟩
      cases w with
      | nil => simp at hw
      | cons i w =>
        obtain ⟨y,hm,ht⟩ := hf
        exact comp_lift hm ((ih hm.2.1).mpr ⟨w,z,by simpa using hw,ht⟩)

private noncomputable def chance : ℕ → Bool → ℝ
  | 0, _ => 1
  | t+1, s => if s then (2/3)^t else (2/3)^(t+1)

private theorem chance_false (t : ℕ) : chance t false = (2/3:ℝ)^t := by
  cases t <;> simp [chance]

private noncomputable def observed (t : ℕ) (s : Bool) (u : ℕ) : ℝ := by
  classical
  exact if Completes t s u then 1 else 0

private theorem split_three (f : ℕ → ℝ) (m : ℕ) :
    ∑ n ∈ Finset.range (m*3), f n =
      ∑ r ∈ Finset.range 3, ∑ q ∈ Finset.range m, f (3*q+r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ (n := m)]
    rw [Finset.sum_add_distrib]
    simp [Nat.mul_comm]

private theorem sum_three_units (f : ℕ → ℝ) (c b : ℕ) (hc : c%3≠0) :
    ∑ r ∈ Finset.range 3, f ((c*r+b)%3) = f 0 + f 1 + f 2 := by
  let a := c%3
  let z := b%3
  have ha : a=1 ∨ a=2 := by dsimp [a]; omega
  have hz : z ≤ 2 := by dsimp [z]; omega
  have residue (r : ℕ) : (c*r+b)%3 = (a*r+z)%3 := by
    dsimp [a,z]; simp [Nat.add_mod,Nat.mul_mod]
  simp_rw [residue]
  rcases ha with h|h <;> rw [h] <;> interval_cases z <;> norm_num [Finset.sum_range_succ] <;> ring

private theorem life_block (k t : ℕ) (s : Bool) (c b : ℕ) (hc : c%3 ≠ 0) :
    |(∑ q ∈ Finset.range (3^k), observed t s (c*q+b)) - (3:ℝ)^k*chance t s| ≤
      (if s then (counts k).2 else (counts k).1 : ℕ) := by
  classical
  induction k generalizing t s c b with
  | zero =>
    have target : 0 ≤ chance t s ∧ chance t s ≤ 1 := by
      cases t with
      | zero => simp [chance]
      | succ t => cases s <;> simp only [chance,Bool.false_eq_true,if_false,if_true] <;>
          exact ⟨by positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩
    simp only [pow_zero, Finset.sum_range_one,Nat.mul_zero,Nat.zero_add,one_mul,counts]
    cases s <;> simp only [if_true,Bool.false_eq_true,if_false,Nat.cast_one] <;>
      rw [abs_le] <;> unfold observed <;> split <;> constructor <;> linarith
  | succ k ih =>
    cases t with
    | zero =>
      have all (u : ℕ) : observed 0 s u=1 := by simp [observed,Completes.done]
      cases s <;> simp [all,chance]
    | succ t =>
      let val (e : ℕ) := if e=0 then chance (t+1) true else
        if e=1 ∧ s=false then (0:ℝ) else chance t false
      let err (e : ℕ) := if e=0 then ((counts k).2:ℝ) else
        if e=1 ∧ s=false then 0 else ((counts k).1:ℝ)
      let obs (r : ℕ) := ∑ q ∈ Finset.range (3^k), observed (t+1) s (c*(3*q+r)+b)
      have deviation (r : ℕ) :
          |obs r - (3:ℝ)^k*val ((c*r+b)%3)| ≤ err ((c*r+b)%3) := by
        let d := c*r+b
        have hd : d = 3*(d/3)+d%3 := by omega
        have decomp (q : ℕ) : c*(3*q+r)+b = 3*(c*q+d/3) + d%3 := by
          calc
            _ = 3*(c*q)+d := by dsimp [d]; ring
            _ = _ := by omega
        dsimp only [obs]
        change |_ - (3:ℝ)^k*val (d%3)| ≤ err (d%3)
        simp_rw [decomp]
        rcases (show d%3=0 ∨ d%3=1 ∨ d%3=2 by omega) with h|h|h
        · simp only [h,add_zero,val,err,ite_true]
          simp only [observed,comp_zero]
          simpa only [observed,Nat.mul_add,← Nat.mul_assoc,if_true] using
            ih (t+1) true (2*c) (2*(d/3)) (by omega)
        · simp only [h,val,err,show (1:ℕ)≠0 by decide,if_false,true_and]
          cases s with
          | false => simp [observed,comp_one]
          | true =>
            simp only [Bool.true_eq_false,if_false]
            simp only [observed,comp_one,true_and]
            simpa only [observed,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,
              Bool.false_eq_true,if_false] using ih t false (4*c) (4*(d/3)+1) (by omega)
        · simp only [h,val,err,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,false_and,if_false]
          simp only [observed,comp_two]
          simpa only [observed,Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,
            Bool.false_eq_true,if_false] using ih t false (8*c) (8*(d/3)+5) (by omega)
      have mean : ∑ r ∈ Finset.range 3, val ((c*r+b)%3) = 3*chance (t+1) s := by
        rw [sum_three_units val c b hc]
        cases s <;> simp only [val,chance_false] <;> norm_num [chance,pow_succ] <;> ring
      have budget : ∑ r ∈ Finset.range 3, err ((c*r+b)%3) =
          (if s then (counts (k+1)).2 else (counts (k+1)).1 : ℕ) := by
        rw [sum_three_units err c b hc]
        cases s <;> norm_num [err,counts]
        ring
      rw [pow_succ,split_three]
      change |(∑ r ∈ Finset.range 3, obs r) - _| ≤ _
      calc
        _ = |∑ r ∈ Finset.range 3, (obs r - (3:ℝ)^k*val ((c*r+b)%3))| := by
          rw [Finset.sum_sub_distrib,← Finset.mul_sum,mean,pow_succ]; ring_nf
        _ ≤ ∑ r ∈ Finset.range 3, |obs r - (3:ℝ)^k*val ((c*r+b)%3)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := (Finset.sum_le_sum (fun r _ => deviation r)).trans_eq budget

/-- Number of positive starts in the next `N` places from which `t` whole maps can be applied. -/
noncomputable def mappedCount (start N t : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun q => ∃ w y, w.length=t ∧ Follows w (start+q+1) y)).card

private theorem mapped_sum (start N t : ℕ) :
    (mappedCount start N t : ℝ) = ∑ q ∈ Finset.range N, observed t false (8*q+(8*start+5)) := by
  classical
  unfold mappedCount observed
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  have word := completes_iff_word (x := start+q+1) (by omega) t
  rw [show 8*(start+q+1)-3=8*q+(8*start+5) by omega] at word
  rw [word]
  split <;> norm_num

/-- Uniform finite-block approximation for the true, unrestricted whole-map lifetime.
The same error works for every number of maps. -/
theorem whole_map_block_bound (start k t : ℕ) :
    |(mappedCount start (3^k) t : ℝ) - (3:ℝ)^k*(2/3:ℝ)^t| ≤ (counts k).1 := by
  rw [mapped_sum]
  simpa only [chance_false,Bool.false_eq_true,if_false] using
    life_block k t false 8 (8*start+5) (by decide)

private theorem mapped_add (start a b t : ℕ) :
    (mappedCount start (a+b) t:ℝ) = mappedCount start a t + mappedCount (start+a) b t := by
  simp only [mapped_sum,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  ring

private theorem mapped_le (start N t : ℕ) : mappedCount start N t ≤ N := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

private theorem even_count (j : ℕ) : (counts (2*j)).1 ≤ 7^j ∧ (counts (2*j)).2 ≤ 7^j := by
  induction j with
  | zero => simp [counts]
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ]
    simp only [counts]
    constructor <;> omega

private theorem combined_blocks (start k t m : ℕ) :
    |(mappedCount start (m*3^k) t:ℝ) - (m:ℝ)*(3:ℝ)^k*(2/3:ℝ)^t| ≤
      (m:ℝ)*(counts k).1 := by
  induction m with
  | zero => simp [mapped_sum]
  | succ m ih =>
    rw [Nat.succ_mul,mapped_add,Nat.cast_succ]
    have one := whole_map_block_bound (start+m*3^k) k t
    calc
      _ = |((mappedCount start (m*3^k) t:ℝ)-m*(3:ℝ)^k*(2/3:ℝ)^t) +
        ((mappedCount (start+m*3^k) (3^k) t:ℝ)-(3:ℝ)^k*(2/3:ℝ)^t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- Finite discrepancy on any interval and at any chosen ternary level. -/
theorem whole_map_discrepancy (start N k t : ℕ) :
    |(mappedCount start N t:ℝ) -(N:ℝ)*(2/3:ℝ)^t| ≤ (N:ℝ)*
      ((counts k).1/(3:ℝ)^k) + (3:ℝ)^k := by
  let B := 3^k
  let m := N/B
  let r := N%B
  have hB : 0<B := by dsimp [B]; positivity
  have parts : N=m*B+r := by simpa [m,r,Nat.mul_comm,Nat.add_comm] using (Nat.div_add_mod N B).symm
  have hp : (N:ℝ)=(m:ℝ)*(3:ℝ)^k+r := by exact_mod_cast parts
  have rlt : r<B := Nat.mod_lt _ hB
  have rs : |(mappedCount (start+m*B) r t:ℝ)-(r:ℝ)*(2/3:ℝ)^t| ≤ (3:ℝ)^k := by
    have h₁ : (mappedCount (start+m*B) r t:ℝ) ≤ r := by exact_mod_cast mapped_le _ _ _
    have h₂ : (r:ℝ) ≤ (3:ℝ)^k := by exact_mod_cast rlt.le
    have h₃ : (r:ℝ)*(2/3:ℝ)^t ≤ r := by
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ (r:ℝ)*(2/3:ℝ)^t by positivity,
      show 0 ≤ (mappedCount (start+m*B) r t:ℝ) by positivity]
  have hc : (m:ℝ)*(counts k).1 ≤ (N:ℝ)*((counts k).1/(3:ℝ)^k) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc
      _ = ((m:ℝ)*(3:ℝ)^k)*(counts k).1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ r by positivity]) (by positivity)
  have ma := mapped_add start (m*B) r t
  rw [← parts] at ma
  rw [ma]
  calc
    _ = |((mappedCount start (m*B) t:ℝ)-m*(3:ℝ)^k*(2/3:ℝ)^t) +
      ((mappedCount (start+m*B) r t:ℝ)-(r:ℝ)*(2/3:ℝ)^t)| := by rw [hp]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [combined_blocks start k t m])

/-- Whole-map lifetimes obey the geometric tail law (2/3)^t in every sufficiently long
interval, uniformly in both its starting point and the requested number of maps. -/
theorem whole_map_lifetime_law {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ start t : ℕ,
      |(mappedCount start N t:ℝ)/N - (2/3:ℝ)^t| < ε := by
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 7/9) (by norm_num : (7/9:ℝ)<1)
  obtain ⟨j,hj⟩ := (geom.eventually (gt_mem_nhds (show 0 < ε/2 by linarith))).exists
  have err : ((counts (2*j)).1:ℝ)/(3:ℝ)^(2*j) < ε/2 := by
    calc
      _ ≤ (7:ℝ)^j/(3:ℝ)^(2*j) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (even_count j).1
      _ = (7/9:ℝ)^j := by rw [div_pow,pow_mul]; norm_num
      _ < _ := hj
  obtain ⟨M,hM⟩ := exists_nat_gt ((3:ℝ)^(2*j)/(ε/2))
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with N hN hpos
  intro start t
  have pos : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn : (3:ℝ)^(2*j) < (N:ℝ)*(ε/2) := by
    apply (div_lt_iff₀ (by linarith : 0< ε/2)).mp
    exact hM.trans_le (by exact_mod_cast hN)
  have d := whole_map_discrepancy start N (2*j) t
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos,div_lt_iff₀ pos]
  nlinarith only [d,hn,mul_lt_mul_of_pos_left err pos]

/-- In particular, the natural density of starts admitting at least t whole maps is (2/3)^t. -/
theorem whole_map_lifetime_density (t : ℕ) :
    Tendsto (fun N : ℕ => (mappedCount 0 N t:ℝ)/N) atTop (𝓝 ((2/3:ℝ)^t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [whole_map_lifetime_law he] with N h
  simpa [Real.dist_eq] using h 0 t

private theorem rate_counts (k : ℕ) :
    ((counts k).1 : ℝ) ≤ (1+Real.sqrt 2)^k ∧
    ((counts k).2 : ℝ) ≤ Real.sqrt 2*(1+Real.sqrt 2)^k := by
  induction k with
  | zero =>
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have := Real.sqrt_nonneg (2:ℝ)
    simp only [counts,Nat.cast_one,pow_zero,mul_one,le_refl,true_and]
    nlinarith
  | succ k ih =>
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hi : Real.sqrt 2 * (Real.sqrt 2 * (1+Real.sqrt 2)^k) = 2*(1+Real.sqrt 2)^k := by
      rw [← mul_assoc, ← sq, hs]
    simp only [counts,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    constructor <;> nlinarith [ih.1,ih.2]

private theorem rate_add (a n m t : ℕ) :
    mappedCount a (n+m) t = mappedCount a n t + mappedCount (a+n) m t := by
  classical
  simp only [mappedCount,Finset.card_filter,Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc a n i]

private noncomputable def discrepancy (a n t : ℕ) : ℝ :=
  |(mappedCount a n t:ℝ)-(n:ℝ)*(2/3:ℝ)^t|

private theorem discrepancy_add (a n m t : ℕ) :
    discrepancy a (n+m) t ≤ discrepancy a n t + discrepancy (a+n) m t := by
  unfold discrepancy
  rw [rate_add,Nat.cast_add,Nat.cast_add]
  calc
    _ = |((mappedCount a n t:ℝ)-n*(2/3:ℝ)^t) + ((mappedCount (a+n) m t:ℝ)-m*(2/3:ℝ)^t)| := by
      ring_nf
    _ ≤ _ := abs_add_le _ _

private theorem discrepancy_blocks (a k m t : ℕ) :
    discrepancy a (m*3^k) t ≤ (m:ℝ)*(1+Real.sqrt 2)^k := by
  induction m with
  | zero => simp [discrepancy,mappedCount]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    apply (discrepancy_add ..).trans (add_le_add ih ?_)
    exact (by simpa only [discrepancy,Nat.cast_pow,Nat.cast_ofNat] using
      (whole_map_block_bound (a+m*3^k) k t).trans (rate_counts k).1)

private theorem discrepancy_below (k : ℕ) :
    ∀ a N t, N < 3^k → discrepancy a N t * Real.sqrt 2 ≤ 2*((1+Real.sqrt 2)^k-1) := by
  induction k with
  | zero =>
    intro a N t h
    have : N=0 := by simpa using h
    simp [this,discrepancy,mappedCount]
  | succ k ih =>
    intro a N t hn
    let B := 3^k
    let m := N/B
    let u := N%B
    have hB : 0<B := by dsimp [B]; positivity
    have nu : N=m*B+u := by simpa [m,u,Nat.mul_comm,Nat.add_comm] using (Nat.div_add_mod N B).symm
    have hm : m < 3 := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [B,pow_succ,Nat.mul_comm] using hn)
    have hu := ih (a+m*B) u t (Nat.mod_lt _ hB)
    have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast (show m≤2 by omega)
    have ulo := (discrepancy_blocks a k m t).trans (mul_le_mul_of_nonneg_right hm' (by positivity))
    have both := add_le_add (mul_le_mul_of_nonneg_right ulo (Real.sqrt_nonneg 2)) hu
    have split := mul_le_mul_of_nonneg_right (discrepancy_add a (m*B) u t) (Real.sqrt_nonneg 2)
    rw [← nu] at split
    rw [pow_succ]
    change discrepancy a (m*B) t * Real.sqrt 2 + discrepancy (a+m*B) u t * Real.sqrt 2 ≤ _ at both
    linarith only [split,both]

/-- The error in the entire whole-map lifetime distribution, measured in an interval of
width N, is at most a constant times N raised to the ternary Pell exponent. -/
theorem whole_map_lifetime_rate (start N t : ℕ) (hN : 1≤N) :
    |(mappedCount start N t:ℝ)-(N:ℝ)*(2/3:ℝ)^t| ≤
      (2*(1+Real.sqrt 2)/Real.sqrt 2) *
        (N:ℝ)^(Real.log (1+Real.sqrt 2)/Real.log 3) := by
  let r := 1+Real.sqrt 2
  let α := Real.log r / Real.log 3
  have hs : 0 < Real.sqrt 2 := by positivity
  have hr : 0<r := by dsimp [r]; positivity
  have ha : 0 ≤ α := div_nonneg (Real.log_nonneg (by dsimp [r]; linarith)) (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^α=r := Real.rpow_logb (by norm_num) (by norm_num) hr
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ) ≤ N) (by norm_num : 1 < (3:ℝ))
  have p : r^k ≤ (N:ℝ)^α := by
    calc
      _ = ((3:ℝ)^k)^α := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 3),mul_comm,
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo ha
  have hk := discrepancy_below (k+1) start N t (by exact_mod_cast hi)
  change discrepancy start N t ≤ (2*r/Real.sqrt 2)*(N:ℝ)^α
  rw [div_mul_eq_mul_div,le_div_iff₀ hs]
  change discrepancy start N t * Real.sqrt 2 ≤ 2*(r^(k+1)-1) at hk
  rw [pow_succ] at hk
  nlinarith only [hk,mul_le_mul_of_nonneg_left p hr.le]

theorem whole_map_lifetime_rate_four (start N t : ℕ) (hN : 1≤N) :
    |(mappedCount start N t:ℝ)-(N:ℝ)*(2/3:ℝ)^t| <
      4*(N:ℝ)^(Real.log (1+Real.sqrt 2)/Real.log 3) := by
  apply (whole_map_lifetime_rate start N t hN).trans_lt
  have h : 1 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  apply mul_lt_mul_of_pos_right _ (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _)
  rw [div_lt_iff₀ (by positivity)]
  linarith

namespace Bounded

open OMA.S_oeis_a309791 OMA.TernaryChain

/-- Ternary digits consumed by a complete map. -/
def cost (i : ℕ) := (i+1)/2+1

/-- Label words stopped when their cumulative cost first reaches the threshold. -/
def cut (A : Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => A.biUnion (fun i =>
      (cut A (k+1-cost i)).image (List.cons i))
termination_by k => k
decreasing_by unfold cost; omega

private def length₃ (w : List ℕ) := (w.map cost).sum

private theorem cut_length (A : Finset ℕ) (k : ℕ) {w : List ℕ} (h : w∈cut A k) : k≤length₃ w := by
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cut] at h
      obtain ⟨i,_,hx⟩ := Finset.mem_biUnion.mp h
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
      have := ih (k+1-cost i) (by unfold cost; omega) hv
      change k+1 ≤ cost i + length₃ v
      omega

private theorem chain_cut (A : Finset ℕ) (k : ℕ) {c : ℕ → ℕ}
    (h : ∀ n, ∃ i ∈ A, MapsTo i (c n) (c (n+1))) (n : ℕ) :
    ∃ w ∈ cut A k, ∃ y, Follows w (c n) y := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => exact ⟨[],by simp [cut],c n,rfl⟩
    | succ k =>
      obtain ⟨i,hi,hm⟩ := h n
      obtain ⟨w,hw,y,hy⟩ := ih (k+1-cost i) (by unfold cost; omega) (n+1)
      exact ⟨i::w,by rw [cut]; exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩,y,c (n+1),hm,hy⟩

private theorem word_residue {w : List ℕ} {x x' y y' : ℕ} (hx : Follows w x y)
    (hx' : Follows w x' y') (p : 0<x) (p' : 0<x') : x ≡ x' [MOD 3^(length₃ w)] := by
  have scale_eq (v : List ℕ) : totalScale v=3^(length₃ v) := by
    induction v with
    | nil => simp [length₃,totalScale]
    | cons i v ih =>
      change scale i * totalScale v = 3^(cost i+length₃ v)
      rw [ih,pow_add]; rfl
  have co (v : List ℕ) : (3:ℕ).Coprime (totalGain v) := by
    induction v with
    | nil => simp [totalGain]
    | cons i v ih =>
      change (3:ℕ).Coprime (gain i * totalGain v)
      exact Nat.coprime_mul_iff_right.mpr ⟨(by decide : (3:ℕ).Coprime 2).pow_right _,ih⟩
  have e0 := word_identity hx
  have e1 := word_identity hx'
  rw [scale_eq] at e0 e1
  have he : totalGain w*(8*x-3) ≡ totalGain w*(8*x'-3) [MOD 3^(length₃ w)] := by
    rw [e0,e1]; simp [Nat.ModEq,Nat.add_mod]
  have he' := (Nat.ModEq.cancel_left_of_coprime ((co w).pow_left _) he).add_right 3
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at he'
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : (3:ℕ).Coprime 8).pow_left _) he'

/-- Positive starts admitting an infinite chain whose map indices do not exceed L. -/
def HasChain (L x : ℕ) := ∃ c : ℕ → ℕ, c 0=x ∧ ∀ n, ∃ i ≤ L, MapsTo i (c n) (c (n+1))

noncomputable def count (L a n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc a (a+n)).filter (HasChain L)).card

/-- Starts with an infinite chain using labels from a prescribed finite set. -/
def HasRestricted (A : Finset ℕ) (x : ℕ) := ∃ c : ℕ → ℕ, c 0=x ∧
  ∀ n, ∃ i ∈ A, MapsTo i (c n) (c (n+1))

noncomputable def countSet (A : Finset ℕ) (a n : ℕ) : ℕ := by
  classical exact ((Finset.Ioc a (a+n)).filter (HasRestricted A)).card

/-- Each infinite start in an interval of length three to the k gives a distinct stopped word. -/
theorem count_cut (A : Finset ℕ) (a k : ℕ) : countSet A a (3^k) ≤ (cut A k).card := by
  classical
  let E := ((Finset.Ioc a (a+3^k)).filter (HasRestricted A))
  have chooseWord (x : ℕ) (hx : x∈E) : ∃ w∈cut A k, ∃ y, Follows w x y := by
    obtain ⟨c,rfl,hc⟩ := (Finset.mem_filter.mp hx).2
    exact chain_cut A k hc 0
  let f (x : ℕ) := if h : x∈E then (chooseWord x h).choose else []
  have hf (x : ℕ) (hx : x∈E) : f x∈cut A k ∧ ∃ y, Follows (f x) x y := by
    simpa only [f,dif_pos hx] using (chooseWord x hx).choose_spec
  apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
  intro x hx y hy e
  obtain ⟨wmem,z,hz⟩ := hf x hx
  obtain ⟨_,z',hz'⟩ := hf y hy
  rw [← e] at hz'
  obtain ⟨xlo,xhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
  obtain ⟨ylo,yhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
  have hxy := (word_residue hz hz' (by omega) (by omega)).of_dvd
    (pow_dvd_pow 3 (cut_length _ _ wmem))
  have hsub : x-(a+1) ≡ y-(a+1) [MOD 3^k] := by
    apply Nat.ModEq.add_right_cancel' (a+1)
    simpa [Nat.sub_add_cancel (by omega : a+1≤x),Nat.sub_add_cancel (by omega : a+1≤y)] using hxy
  have eqx := Nat.mod_eq_of_lt (by omega : x-(a+1)<3^k)
  have eqy := Nat.mod_eq_of_lt (by omega : y-(a+1)<3^k)
  change _ % _ = _ % _ at hsub
  omega

/-- Kraft sum for the retained whole-map labels. -/
noncomputable def mass (L : ℕ) (z : ℝ) : ℝ := ∑ i ∈ Finset.range (L+1), 1/z^(cost i)

private theorem cut_bound (A : Finset ℕ) (D k : ℕ) (cap : ∀ i ∈ A, cost i ≤ D) {z : ℝ} (hz : 1<z) (hm : ∑ i ∈ A, 1/z^(cost i) ≤ 1) :
    ((cut A k).card:ℝ) ≤ z^(k+D) := by
  have pos := hz.trans' zero_lt_one
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa [cut] using one_le_pow₀ hz.le (n := D)
    | succ k =>
      have child (i : ℕ) (hi : i∈A) :
          ((cut A (k+1-cost i)).card:ℝ) ≤ z^(k+1+D)*(1/z^(cost i)) := by
        have ci : cost i ≤ D := cap i hi
        have rp : 0<z^(cost i) := pow_pos pos _
        rw [one_div,← div_eq_mul_inv,le_div_iff₀ rp]
        by_cases small : cost i ≤ k+1
        · have bound := ih (k+1-cost i) (by unfold cost; omega)
          apply (mul_le_mul_of_nonneg_right bound rp.le).trans_eq
          rw [← pow_add,show k+1-cost i+D+cost i=k+1+D by omega]
        · rw [show k+1-cost i=0 by omega,cut,Finset.card_singleton,Nat.cast_one,one_mul]
          exact pow_le_pow_right₀ hz.le (by omega)
      have total : (cut A (k+1)).card ≤ ∑ i ∈ A, (cut A (k+1-cost i)).card := by
        rw [cut]
        exact (Finset.card_biUnion_le ..).trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
      calc
        _ ≤ ∑ i ∈ A, ((cut A (k+1-cost i)).card:ℝ) := by exact_mod_cast total
        _ ≤ _ := (Finset.sum_le_sum child).trans (by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (pow_pos pos _).le hm)

private theorem mass_pell_lt_one (L : ℕ) : mass L (1+Real.sqrt 2) < 1 := by
  let r := 1+Real.sqrt 2
  let x : ℝ := 1/r
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hr : 1<r := by dsimp [r]; linarith [show 0 < Real.sqrt 2 by positivity]
  have pos : 0 < x := one_div_pos.mpr (by linarith)
  have lt : x < 1 := (div_lt_one (by linarith : 0<r)).mpr hr
  have eq : (1-x)^2=2*x^2 := by dsimp [x,r]; field_simp; nlinarith
  have spl (j : ℕ) : mass (2*j) r = 1-(1-x)*x^j := by
    induction j with
    | zero => simp [mass,cost,x]
    | succ j ih =>
      have e : 2*(j+1)+1=(2*j+1+1)+1 := by omega
      have h1 : cost (2*j+1)=j+2 := by unfold cost; omega
      have h2 : cost (2*j+1+1)=j+2 := by unfold cost; omega
      unfold mass at ih ⊢
      rw [e,Finset.sum_range_succ,Finset.sum_range_succ,ih,h1,h2]
      have flip : 1/r^(j+2)=x^(j+2) := by simp [x]
      rw [flip,pow_succ,pow_succ]
      linear_combination -(x^j)*eq
  have le : mass L r ≤ mass (2*L) r := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _; positivity
  apply le.trans_lt
  rw [spl]
  linarith [mul_pos (sub_pos.mpr lt) (pow_pos pos L)]

/-- An explicit base strictly below the unrestricted Pell growth base. -/
noncomputable def labelBase (L : ℕ) : ℝ :=
  let r := 1+Real.sqrt 2
  r*(1-(1-mass L r)/(2*cost L))

theorem labelBase_bounds (L : ℕ) :
    1<labelBase L ∧ labelBase L < 1+Real.sqrt 2 ∧ mass L (labelBase L) ≤ 1 := by
  let r := 1+Real.sqrt 2
  let D := cost L
  let q := mass L r
  let b := (1-q)/(2*(D:ℝ))
  have r2 : 2<r := by
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    dsimp [r]; nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have rp : 0<r := by linarith
  have D1 : (1:ℝ)≤D := by exact_mod_cast (show 1≤D by dsimp [D,cost]; omega)
  have dp : (0:ℝ)<D := by linarith
  have q0 : 0≤q := Finset.sum_nonneg (fun _ _ => by positivity)
  have q1 : q<1 := mass_pell_lt_one L
  have bpos : 0<b := div_pos (by linarith) (by positivity)
  have ble : b ≤ 1/2 := (div_le_iff₀ (by positivity : 0<2*(D:ℝ))).mpr (by linarith)
  have tpos : 0<1-b := by linarith
  change 1 < r*(1-b) ∧ r*(1-b)<r ∧ mass L (r*(1-b))≤1
  refine ⟨by nlinarith [mul_le_mul_of_nonneg_left ble rp.le],by nlinarith [mul_pos rp bpos],?_⟩
  have bern := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -b) D
  have eq : (D:ℝ)*b = (1-q)/2 := by dsimp [b]; field_simp
  have cover : q ≤ (1-b)^D := by
    rw [show (1:ℝ)+ -b=1-b by ring,mul_neg,eq] at bern
    linarith
  have term (i : ℕ) (hi : i∈Finset.range (L+1)) :
      1/(r*(1-b))^(cost i) ≤ (1/r^(cost i))/(1-b)^D := by
    have ci : cost i ≤ D := by have := Finset.mem_range.mp hi; dsimp [D,cost]; omega
    rw [mul_pow,← div_div]
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos tpos _)
    exact pow_le_pow_of_le_one tpos.le (by linarith) ci
  calc
    _ ≤ ∑ i ∈ Finset.range (L+1), (1/r^(cost i))/(1-b)^D := Finset.sum_le_sum term
    _ = q/(1-b)^D := by rw [← Finset.sum_div]; rfl
    _ ≤ _ := (div_le_one (pow_pos tpos _)).mpr cover

/-- Any base satisfying the finite Kraft inequality yields a uniform interval bound. -/
theorem interval_of_label_set (A : Finset ℕ) (D a N : ℕ) (cap : ∀ i ∈ A, cost i ≤ D) {z : ℝ} (hz : 1<z) (hm : (∑ i ∈ A, 1/z^(cost i))≤1) (hN : 1≤N) :
    (countSet A a N:ℝ) ≤ z^(D+1) * (N:ℝ)^(Real.log z/Real.log 3) := by
  let α := Real.log z / Real.log 3
  have pos : 0<z := by linarith
  have ha : 0≤α := div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^α = z := Real.rpow_logb (by norm_num) (by norm_num) pos
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ) ≤ N)
    (by norm_num : 1 < (3:ℝ))
  have hle : N≤3^(k+1) := by exact_mod_cast hi.le
  have hsub : countSet A a N ≤ countSet A a (3^(k+1)) := by
    classical
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc
      (by rfl) (Nat.add_le_add_left hle _)))
  have powle : z^k ≤ (N:ℝ)^α := by
    calc
      _ = ((3:ℝ)^k)^α := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo ha
  calc
    _ ≤ ((cut A (k+1)).card:ℝ) := by exact_mod_cast hsub.trans (count_cut A a _)
    _ ≤ _ := (cut_bound A D _ cap hz hm).trans (by
      rw [show k+1+D=D+1+k by omega,pow_add]
      exact mul_le_mul_of_nonneg_left powle (pow_pos pos _).le)

theorem interval_of_mass (L a N : ℕ) {z : ℝ} (hz : 1<z) (hm : mass L z≤1) (hN : 1≤N) :
    (count L a N:ℝ) ≤ z^(cost L+1) * (N:ℝ)^(Real.log z/Real.log 3) := by
  have cap (i : ℕ) (hi : i ∈ Finset.range (L+1)) : cost i ≤ cost L := by
    have := Finset.mem_range.mp hi
    dsimp [cost]; omega
  have h := interval_of_label_set (Finset.range (L+1)) (cost L) a N cap hz hm hN
  have eq : HasRestricted (Finset.range (L+1)) = HasChain L := by
    funext x
    simp only [HasRestricted, HasChain, Finset.mem_range, Nat.lt_succ_iff]
  have same : countSet (Finset.range (L+1)) a N = count L a N := by
    classical
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, eq]
  rw [same] at h
  exact h

/-- Every finite label cap gives an explicit exponent strictly below the unrestricted Pell exponent. -/
theorem bounded_label_interval (L a N : ℕ) (hN : 1≤N) :
    (count L a N:ℝ) ≤ (labelBase L)^(cost L+1) * (N:ℝ)^(Real.log (labelBase L)/Real.log 3) :=
  interval_of_mass L a N (labelBase_bounds L).1 (labelBase_bounds L).2.2 hN

theorem exponent_strict (L : ℕ) :
    Real.log (labelBase L)/Real.log 3 < Real.log (1+Real.sqrt 2)/Real.log 3 := by
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  exact Real.log_lt_log (zero_lt_one.trans (labelBase_bounds L).1) (labelBase_bounds L).2.1

/-- Stopped prefixes beginning with different labels are disjoint. -/
theorem pair_cut_card_succ {i : ℕ} (hi : 0 < i) (k : ℕ) :
    (cut {0,i} (k+1)).card = (cut {0,i} k).card + (cut {0,i} (k+1-cost i)).card := by
  rw [cut, Finset.biUnion_insert, Finset.singleton_biUnion]
  simp only [show cost 0 = 1 from rfl, Nat.add_sub_cancel]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ List.cons_injective,
      Finset.card_image_of_injective _ List.cons_injective]
  · rw [Finset.disjoint_left]
    intro w h0 h1
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp h0
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp h1
    have := (List.cons.inj hu).1
    omega

/-- Up to the cost of the longer label, the stopped words are the all-zero
word and the words consisting of some zeros followed by the longer label. -/
theorem pair_cut_card_short {i : ℕ} (hi : 0 < i) {k : ℕ} (hk : k ≤ cost i) :
    (cut {0,i} k).card = k+1 := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [pair_cut_card_succ hi, Nat.sub_eq_zero_of_le hk, cut, Finset.card_singleton, ih (by omega)]

/-- Every translated interval of length at most 3^k meets at most k+1 infinite
starts on labels 0 and i when k does not exceed the cost of i. -/
theorem sparse_pair_short_interval (i a N k : ℕ) (hi : 0 < i) (hlen : N ≤ 3^k)
    (hk : k ≤ cost i) : countSet {0,i} a N ≤ k+1 := by
  classical
  have sub : countSet {0,i} a N ≤ countSet {0,i} a (3^k) :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc
      (by rfl) (Nat.add_le_add_left hlen a)))
  exact (sub.trans (count_cut _ a k)).trans_eq (pair_cut_card_short hi hk)

/-- A uniform ceiling-logarithm bound up to and including the first long-label scale. -/
theorem sparse_pair_log_interval (i a N : ℕ) (hi : 0 < i) (hlen : N ≤ 3^(cost i)) :
    countSet {0,i} a N ≤ Nat.clog 3 N + 1 :=
  sparse_pair_short_interval i a N _ hi (Nat.le_pow_clog (by decide) N)
    ((Nat.clog_le_iff_le_pow (by decide)).mpr hlen)

private theorem large_pair_kraft {z : ℝ} (hz : 1<z) :
    ∃ i₀ : ℕ, 0 < i₀ ∧ ∀ i ≥ i₀, 1/z + 1/z^(cost i) ≤ 1 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/(z-1)) hz
  refine ⟨2*m+1, by omega, ?_⟩
  intro i hi
  have pos : 0<z := by linarith
  have b := hm.le.trans (pow_le_pow_right₀ hz.le (by omega : m≤(i+1)/2))
  have one := (div_le_iff₀ (by linarith : 0<z-1)).mp b
  rw [cost,pow_succ]
  field_simp [pos.ne', (pow_pos pos ((i+1)/2)).ne']
  nlinarith

private theorem linear_envelope {z : ℝ} (hz : 1<z) (k : ℕ) :
    (k:ℝ)+1 ≤ z/(Real.exp 1 * Real.log z)*z^k := by
  have zp : 0<z := zero_lt_one.trans hz
  have lp := Real.log_pos hz
  have expbound := Real.add_one_le_exp (((k:ℝ)+1)*Real.log z-1)
  rw [Real.exp_sub,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log zp,one_mul,Real.exp_log zp] at expbound
  have scaled := (le_div_iff₀ (Real.exp_pos 1)).mp expbound
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (Real.exp_pos 1) lp)]
  linarith only [scaled]

private theorem pair_cut {z : ℝ} (hz : 1<z) {i : ℕ} (hi : 0 < i)
    (kraft : 1/z + 1/z^(cost i) ≤ 1) (k : ℕ) :
    ((cut {0,i} k).card:ℝ) ≤ z/(Real.exp 1*Real.log z)*z^k := by
  let D := cost i
  let C := z/(Real.exp 1*Real.log z)
  have zp : 0<z := zero_lt_one.trans hz
  have cp : 0<C := div_pos zp (mul_pos (Real.exp_pos 1) (Real.log_pos hz))
  let A : Finset ℕ := {0,i}
  change ((cut A k).card:ℝ)≤C*z^k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases low : k≤D
    · have le : ((cut A k).card:ℝ)≤(k:ℝ)+1 := by exact_mod_cast (pair_cut_card_short hi low).le
      exact le.trans (linear_envelope hz k)
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      have h1 := ih n (by omega)
      have h2 := ih (n+1-D) (by dsimp [D,cost]; omega)
      have step' : ((cut A (n+1)).card:ℝ)≤(cut A n).card+(cut A (n+1-D)).card := by exact_mod_cast (pair_cut_card_succ hi n).le
      have f1 : C*z^n = C*z^(n+1)*(1/z) := by rw [pow_succ]; field_simp
      have f2 : C*z^(n+1-D) = C*z^(n+1)*(1/z^D) := by
        rw [show z^(n+1) = z^(n+1-D)*z^D by rw [←pow_add, Nat.sub_add_cancel (by omega)]]
        field_simp
      calc
        _ ≤ _ := step'.trans (add_le_add h1 h2)
        _ = C*z^(n+1)*(1/z+1/z^D) := by rw [mul_add,←f1,←f2]
        _ ≤ _ := mul_le_of_le_one_right (mul_nonneg cp.le (pow_nonneg zp.le _)) kraft

/-- An interval bound for two labels with a prefactor independent of the long
label. Before its first complete long word, the prefix count grows only linearly. -/
theorem sparse_pair_interval {z : ℝ} (hz : 1<z) {i : ℕ} (ipos : 0 < i)
    (kraft : 1/z + 1/z^(cost i) ≤ 1) (a N : ℕ) (hN : 1≤N) :
    (countSet {0,i} a N:ℝ) ≤ z^2/(Real.exp 1*Real.log z) * (N:ℝ)^(Real.log z/Real.log 3) := by
  let α := Real.log z / Real.log 3
  have zp := zero_lt_one.trans hz
  have ap : 0≤α := div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^α=z := Real.rpow_logb (by norm_num) (by norm_num) zp
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ)≤N) (by norm_num : (1:ℝ)<3)
  have ns : N≤3^(k+1) := by exact_mod_cast hi.le
  have sub : countSet {0,i} a N ≤ countSet {0,i} a (3^(k+1)) := by
    classical
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc
      (by rfl) (Nat.add_le_add_left ns _)))
  have bound : z^k≤(N:ℝ)^α := by
    calc
      _ = ((3:ℝ)^k)^α := by rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo ap
  calc
    _ ≤ ((cut {0,i} (k+1)).card:ℝ) := by exact_mod_cast sub.trans (count_cut {0,i} a (k+1))
    _ ≤ _ := pair_cut hz ipos kraft _
    _ = z^2/(Real.exp 1*Real.log z)*z^k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (div_nonneg (sq_nonneg z) (mul_nonneg (Real.exp_pos 1).le (Real.log_nonneg hz.le)))

/-- For every ε>0, one constant works for every sufficiently large second label and every
shifted interval. The constant is (3^ε)^2/(e log(3^ε)). -/
theorem sparse_pair_small_exponent {ε : ℝ} (positive : 0<ε) :
    ∃ i₀ : ℕ, ∀ i ≥ i₀, ∀ a N : ℕ, 1≤N →
      (countSet {0,i} a N : ℝ) ≤
        ((3:ℝ)^ε)^2 / (Real.exp 1 * Real.log ((3:ℝ)^ε)) * (N:ℝ)^ε := by
  let z : ℝ := 3^ε
  have hz : 1<z := Real.one_lt_rpow (by norm_num) positive
  obtain ⟨i₀,p,kraft⟩ := large_pair_kraft hz
  refine ⟨i₀,?_⟩
  intro i hi a N hN
  have ex : Real.log z/Real.log 3=ε := by
    rw [show z=(3:ℝ)^ε by rfl,Real.log_rpow (by norm_num),mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  simpa only [ex] using sparse_pair_interval hz (p.trans_le hi) (kraft i hi) a N hN

/-- The same constant and exponent hold for every second label at least
12499, including 12500. -/
theorem sparse_pair_thousandth_uniform {i : ℕ} (large : 12499 ≤ i) (a N : ℕ) (hN : 1≤N) :
    (countSet {0,i} a N:ℝ) ≤ 337*(N:ℝ)^((1:ℝ)/1000) := by
  let z : ℝ := 913/912
  have hz : 1<z := by norm_num [z]
  have zp := zero_lt_one.trans hz
  have initial : (913:ℝ)≤z^6251 := by
    dsimp only [z]
    rw [div_pow,le_div_iff₀ (pow_pos (by norm_num : (0:ℝ)<912) _)]
    exact_mod_cast (by decide +kernel : 913*912^6251≤(913:ℕ)^6251)
  have big := initial.trans (pow_le_pow_right₀ hz.le (show 6251 ≤ cost i by unfold cost; omega))
  have kraft : 1/z+1/z^(cost i)≤1 := by
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<913) big
    calc
      _ ≤ 1/z+1/913 := by linarith only [inv]
      _ ≤ _ := by norm_num [z]
  have power : z^1000≤3 := by
    dsimp only [z]
    rw [div_pow,div_le_iff₀ (pow_pos (by norm_num : (0:ℝ)<912) _)]
    exact_mod_cast (by decide +kernel : (913:ℕ)^1000≤3*912^1000)
  have logs := Real.log_le_log (pow_pos zp 1000) power
  rw [Real.log_pow] at logs
  have exponent : Real.log z/Real.log 3≤(1:ℝ)/1000 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr
    norm_num1 at logs
    linarith
  have lelog : (1/913:ℝ)≤Real.log z := by
    calc
      _ = 1-z⁻¹ := by norm_num [z]
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos zp
  have ee : (2718/1000:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have denom := mul_le_mul ee lelog (by norm_num) (Real.exp_pos 1).le
  have pref : z^2/(Real.exp 1*Real.log z)≤337 := by
    apply (div_le_iff₀ (mul_pos (Real.exp_pos 1) (Real.log_pos hz))).mpr
    exact (show z^2≤337*((2718/1000)*(1/913)) by norm_num [z]).trans (mul_le_mul_of_nonneg_left denom (by norm_num))
  exact (sparse_pair_interval (i:=i) hz (by omega) kraft a N hN).trans
    (mul_le_mul pref (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) exponent)
      (by positivity) (by norm_num))

end Bounded

namespace Bounded

open OMA.S_oeis_a309791

open Classical in
/-- A uniform interval estimate with exponent α implies inverse-power summability above α. -/
theorem summable_of_interval (P : ℕ → Prop) (hz0 : ¬ P 0) (B α : ℝ) (B0 : 0≤B) (a0 : 0≤α)
    (bound : ∀ a N : ℕ, 1≤N → (((Finset.Ioc a (a+N)).filter P).card:ℝ) ≤ B*(N:ℝ)^α)
    {s : ℝ} (hs : α<s) :
    Summable (fun x : ℕ => if P x then 1/(x:ℝ)^s else 0) := by
  classical
  let f (x : ℕ) : ℝ := if P x then 1/(x:ℝ)^s else 0
  let z := (3:ℝ)^α
  let g := z/(3:ℝ)^s
  have s0 : 0<s := a0.trans_lt hs
  have r : (3:ℝ)^α=z := rfl
  have g0 : 0≤g := by dsimp [g,z]; positivity
  have g1 : g<1 := by
    apply (div_lt_one (by positivity : 0<(3:ℝ)^s)).mpr
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  have swap (k : ℕ) (a : ℝ) : ((3:ℝ)^k)^a=((3:ℝ)^a)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
  have f0 (x : ℕ) : 0≤f x := by unfold f; split <;> positivity
  have shell (k a : ℕ) (ha : 3^k≤a) :
      ∑ x ∈ Finset.Ioc a (a+3^k), f x ≤ B*g^k := by
    let A := (Finset.Ioc a (a+3^k)).filter P
    have counts := bound a (3^k) (one_le_pow₀ (by decide : 1≤(3:ℕ)))
    push_cast at counts
    change (A.card:ℝ) ≤ B*((3:ℝ)^k)^α at counts
    rw [swap,r] at counts
    calc
      _ = ∑ x ∈ A, 1/(x:ℝ)^s := (Finset.sum_filter ..).symm
      _ ≤ ∑ _x ∈ A, 1/((3:ℝ)^s)^k := by
        apply Finset.sum_le_sum
        intro x hx
        apply one_div_le_one_div_of_le (by positivity)
        rw [← swap]
        apply Real.rpow_le_rpow (by positivity) _ s0.le
        exact_mod_cast ha.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1.le
      _ = (A.card:ℝ)/((3:ℝ)^s)^k := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (B*z^k)/((3:ℝ)^s)^k :=
        div_le_div_of_nonneg_right counts (by positivity)
      _ = _ := by dsimp [g]; rw [div_pow]; ring
  have part (k : ℕ) : ∑ x ∈ Finset.Ioc 0 (3^k), f x ≤
      1+2*B*∑ j ∈ Finset.range k, g^j := by
    induction k with
    | zero =>
      rw [pow_zero,show Finset.Ioc 0 1 = ({1}:Finset ℕ) by decide,Finset.sum_singleton]
      simp [f]; split <;> norm_num
    | succ k ih =>
      have hn := Nat.zero_le ((3:ℕ)^k)
      rw [pow_succ,← Finset.sum_Ioc_consecutive f (Nat.zero_le (3^k)) (by omega : (3:ℕ)^k ≤ 3^k*3),
        ← Finset.sum_Ioc_consecutive f (by omega : (3:ℕ)^k ≤ 3^k+3^k) (by omega : (3:ℕ)^k+3^k ≤ 3^k*3),
        Finset.sum_range_succ]
      have last := shell k (3^k+3^k) (Nat.le_add_right _ _)
      rw [show 3^k+3^k+3^k=3^k*3 by omega] at last
      linarith [shell k (3^k) le_rfl]
  have series := summable_geometric_of_lt_one g0 g1
  apply summable_of_sum_range_le f0 (c := 1+2*B*∑' k : ℕ,g^k)
  intro n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n (by decide : 1<(3:ℕ))
  have sub : Finset.range n ⊆ Finset.Icc 0 (3^k) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hx).le.trans hk.le⟩
  calc
    _ ≤ ∑ x ∈ Finset.Icc 0 (3^k), f x := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => f0 x)
    _ = ∑ x ∈ Finset.Ioc 0 (3^k), f x := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _)]
      simp [f,hz0]
    _ ≤ _ := (part k).trans (by
      gcongr
      exact series.sum_le_tsum _ (fun _ _ => by positivity))

private theorem restricted_zero (labels : Finset ℕ) : ¬ HasRestricted labels 0 := by
  rintro ⟨c,e,h⟩
  obtain ⟨i,_,hm⟩ := h 0
  rw [e] at hm
  exact (Nat.lt_irrefl 0) hm.1

open Classical in
/-- For every second label at least 12499, the inverse s-powers of all infinite starts
are summable for each s greater than 1/1000. -/
theorem sparse_pair_thousandth_summable {i : ℕ} (hi : 12499 ≤ i) {s : ℝ} (hs : (1:ℝ)/1000<s) :
    Summable (fun x : ℕ => if HasRestricted {0,i} x then 1/(x:ℝ)^s else 0) :=
  summable_of_interval (HasRestricted {0,i}) (restricted_zero _) 337 _ (by norm_num) (by norm_num) (sparse_pair_thousandth_uniform hi) hs

open Classical in
/-- The inverse s-powers of all possible infinite starts are summable for every s strictly
above the logarithmic exponent of any admissible finite-alphabet base. -/
theorem summable_of_mass (L : ℕ) {z s : ℝ} (hz : 1<z) (hm : mass L z≤1)
    (hs : Real.log z/Real.log 3<s) :
    Summable (fun x : ℕ => if HasChain L x then 1/(x:ℝ)^s else 0) := by
  classical
  have eq : HasRestricted (Finset.range (L+1)) = HasChain L := by
    funext x
    simp only [HasRestricted, HasChain, Finset.mem_range, Nat.lt_succ_iff]
  have cap (i : ℕ) (hi : i∈Finset.range (L+1)) : cost i≤cost L := by
    have := Finset.mem_range.mp hi
    dsimp [cost]; omega
  have h := summable_of_interval (HasRestricted (Finset.range (L+1))) (restricted_zero _) (z^(cost L+1)) _
    (pow_nonneg (zero_lt_one.trans hz).le _)
    (div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num : (1:ℝ)≤3)))
    (fun a N hN => interval_of_label_set _ _ a N cap hz hm hN) hs
  simpa only [eq] using h

/-- An injective hypothetical infinite chain with a fixed cap obeys the same
inverse-power summability constraint for each s above its reduced threshold. -/
theorem injective_chain_inverse_powers (L : ℕ) {c : ℕ → ℕ} (inj : Function.Injective c)
    (h : ∀ n, ∃ i≤L, MapsTo i (c n) (c (n+1))) {s : ℝ}
    (hs : Real.log (labelBase L)/Real.log 3<s) :
    Summable (fun n => 1/(c n:ℝ)^s) := by
  classical
  have all (n : ℕ) : HasChain L (c n) :=
    ⟨fun k => c (n+k), by simp, fun k => by simpa [Nat.add_assoc] using h (n+k)⟩
  have hf := (summable_of_mass L (labelBase_bounds L).1 (labelBase_bounds L).2.2 hs).comp_injective inj
  simpa only [Function.comp_def,if_pos (all _)] using hf

/-- For each fixed finite set of maps there is a single exponent strictly below the
unrestricted Pell exponent that works simultaneously for all its injective infinite chains. -/
theorem finite_maps_inverse_powers (maps : Finset ℕ) :
    ∃ s : ℝ, 0<s ∧ s < Real.log (1+Real.sqrt 2)/Real.log 3 ∧
      ∀ c : ℕ → ℕ, Function.Injective c →
        (∀ n, ∃ i∈maps, MapsTo i (c n) (c (n+1))) →
        Summable (fun n => 1/(c n:ℝ)^s) := by
  let L := maps.sup id
  let α := Real.log (labelBase L)/Real.log 3
  have hα : 0<α := div_pos (Real.log_pos (labelBase_bounds L).1) (Real.log_pos (by norm_num))
  obtain ⟨s,hs,hlt⟩ := exists_between (exponent_strict L)
  refine ⟨s,hα.trans hs,hlt,?_⟩
  intro c hi hc
  apply injective_chain_inverse_powers L hi _ hs
  intro n
  obtain ⟨i,im,hm⟩ := hc n
  exact ⟨i,Finset.le_sup (f := id) im,hm⟩

end Bounded

namespace Itinerary

open OMA.S_oeis_a309791

private theorem powers (w : List ℕ) :
    ∃ a b : ℕ, totalGain w = 2^a ∧ totalScale w = 3^b ∧ w.length ≤ b := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl,by simp⟩
  | cons i w ih =>
    obtain ⟨a,b,hg,hs,hl⟩ := ih
    refine ⟨(i/2+3)+a,((i+1)/2+1)+b,?_,?_,?_⟩
    · change 2^(i/2+3) * totalGain w = _
      rw [hg,← pow_add]
    · change 3^((i+1)/2+1) * totalScale w = _
      rw [hs,← pow_add]
    · simp only [List.length_cons]; omega

theorem scale_lower (w : List ℕ) : 3^w.length ≤ totalScale w := by
  obtain ⟨_,_,_,hs,hl⟩ := powers w
  rw [hs]
  exact Nat.pow_le_pow_right (by decide) hl

/-- All positive starts following a fixed word occupy a single residue class. -/
theorem shared_word_congruence {w : List ℕ} {x y z t : ℕ}
    (hx : 0 < x) (hy : 0 < y) (h : Follows w x z) (h' : Follows w y t) :
    x ≡ y [MOD totalScale w] := by
  obtain ⟨a,b,hg,hs,_⟩ := powers w
  have hprod : totalGain w*(8*x-3) ≡ totalGain w*(8*y-3) [MOD totalScale w] := by
    rw [word_identity h,word_identity h']
    simp [Nat.ModEq]
  have hcop : (totalScale w).Coprime (totalGain w) := by
    rw [hg,hs]
    exact ((by decide : Nat.Coprime 3 2).pow_left b).pow_right a
  have ht := (Nat.ModEq.cancel_left_of_coprime hcop hprod).add_right 3
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at ht
  apply Nat.ModEq.cancel_left_of_coprime _ ht
  rw [hs]
  exact (by decide : Nat.Coprime 3 8).pow_left _

private theorem word_ratio (w : List ℕ) :
    3^w.length * totalGain w ≤ 8^w.length * totalScale w := by
  induction w with
  | nil => decide
  | cons i w ih =>
    have step : 3 * gain i ≤ 8 * scale i := by
      have h : 2^(i/2) ≤ 3^((i+1)/2) :=
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
      unfold gain scale
      rw [pow_add,pow_succ 3]
      norm_num
      omega
    change 3^(w.length+1)*(gain i*totalGain w) ≤ 8^(w.length+1)*(scale i*totalScale w)
    simpa only [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul step ih

private theorem word_growth {w : List ℕ} (hw : w ≠ []) {x y : ℕ} (h : Follows w x y) :
    3^w.length * (8*y-3) < 8^w.length * (8*x-3) := by
  have hl := totalLoss_pos hw
  have id := word_identity h
  have lt : totalScale w*(8*y-3) < totalGain w*(8*x-3) := by omega
  have h1 := Nat.mul_lt_mul_of_pos_left lt (by positivity : 0 < 3^w.length)
  have h2 := Nat.mul_le_mul_right (8*x-3) (word_ratio w)
  apply Nat.lt_of_mul_lt_mul_left (a := totalScale w)
  calc
    totalScale w * (3^w.length*(8*y-3)) = 3^w.length*(totalScale w*(8*y-3)) := by ring
    _ < 3^w.length*(totalGain w*(8*x-3)) := h1
    _ = 3^w.length*totalGain w*(8*x-3) := by ring
    _ ≤ 8^w.length*totalScale w*(8*x-3) := h2
    _ = totalScale w*(8^w.length*(8*x-3)) := by ring

/-- When two distinct starts at lag `w.length` share a continuation of labels
`v`, their initial state bounds the scale of that entire continuation. -/
theorem repeat_scale_bound {w v : List ℕ} {x y z t : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) (lag : Follows w x y)
    (left : Follows v x z) (right : Follows v y t) :
    3^w.length * ((8*x-3) + 8*totalScale v) < 8^w.length * (8*x-3) := by
  have hw : w ≠ [] := by rintro rfl; exact hne lag
  have hm := shared_word_congruence hx hy left right
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have sep := Nat.le_of_dvd (by omega : 0 < y-x) hm.dvd'
    exact (Nat.mul_le_mul_left _ (by omega : (8*x-3)+8*totalScale v ≤ 8*y-3)).trans_lt
      (word_growth hw lag)
  · have sep := Nat.le_of_dvd (by omega : 0 < x-y) hm.symm.dvd'
    have small : (8*x-3) + 8*totalScale v < 2*(8*x-3) := by omega
    have twice : 2*3^w.length ≤ 8^w.length := by
      cases w with
      | nil => contradiction
      | cons i l =>
        have h := Nat.pow_le_pow_left (by decide : 3 ≤ 8) l.length
        simp only [List.length_cons,pow_succ]
        omega
    calc
      _ < 3^w.length*(2*(8*x-3)) := Nat.mul_lt_mul_of_pos_left small (by positivity)
      _ = 2*3^w.length*(8*x-3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ twice

/-- A noncyclic repeated block of L whole labels forces 8·9^L < 8^L(8x−3). -/
theorem square_bound {w : List ℕ} {x y z : ℕ} (hne : x ≠ y)
    (left : Follows w x y) (right : Follows w y z) :
    8 * 9^w.length < 8^w.length * (8*x-3) := by
  have hw : w ≠ [] := by rintro rfl; exact hne left
  have pos {j k : ℕ} (hj : Follows w j k) : 0 < j := by
    cases w with
    | nil => contradiction
    | cons i v => obtain ⟨_,hi,_⟩ := hj; exact hi.1
  have h := repeat_scale_bound (pos left) (pos right) hne left left right
  calc
    8*9^w.length = 3^w.length*(8*3^w.length) := by
      rw [show (9:ℕ) = 3*3 by decide,mul_pow]; ring
    _ ≤ 3^w.length*((8*x-3)+8*totalScale w) :=
      Nat.mul_le_mul_left _ (by have := scale_lower w; omega)
    _ < _ := h

/-- Real-valued form of the square bound at the initial state x. -/
theorem square_bound_real {w : List ℕ} {x y z : ℕ} (hne : x ≠ y)
    (left : Follows w x y) (right : Follows w y z) :
    8 * (9/8 : ℝ)^w.length < ((8*x-3 : ℕ) : ℝ) := by
  have hn := square_bound hne left right
  have hr : (8:ℝ)*9^w.length < 8^w.length*((8*x-3 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [div_pow,mul_div_assoc',div_lt_iff₀ (by positivity)]
  simpa [mul_comm] using hr

/-- The word of a given length beginning at a given time. -/
def labelWord (label : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n => label n :: labelWord label k (n+1)

@[simp] theorem labelWord_length (label : ℕ → ℕ) (k n : ℕ) :
    (labelWord label k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [labelWord,ih]

theorem follows_labelWord {chain label : ℕ → ℕ}
    (step : ∀ j, MapsTo (label j) (chain j) (chain (j+1))) (n k : ℕ) :
    Follows (labelWord label k n) (chain n) (chain (n+k)) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    exact ⟨chain (n+1),step n,by
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (n+1)⟩

private theorem labelWord_eq {L M : ℕ → ℕ} {r n m : ℕ}
    (eq : ∀ j < r, L (n+j) = M (m+j)) :
    labelWord L r n = labelWord M r m := by
  induction r generalizing n m with
  | zero => rfl
  | succ k ih =>
    refine List.cons_eq_cons.mpr ⟨by simpa using eq 0 (by omega),ih ?_⟩
    intro j hj
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq (j+1) (by omega)

/-- A periodic prefix of p+r labels, with p the lag and r the overlap, bounds
both the initial state and how many matching labels the two starts can see. -/
theorem periodic_prefix_bound {chain label : ℕ → ℕ}
    (step : ∀ j, MapsTo (label j) (chain j) (chain (j+1))) {n p r : ℕ}
    (hne : chain n ≠ chain (n+p)) (rep : ∀ j < r, label (n+j) = label (n+p+j)) :
    3^p * ((8*chain n-3) + 8*3^r) < 8^p * (8*chain n-3) := by
  have left := follows_labelWord step n r
  have right := follows_labelWord step (n+p) r
  rw [← labelWord_eq rep] at right
  have h := repeat_scale_bound (step n).1 (step (n+p)).1 hne
    (follows_labelWord step n p) left right
  simp only [labelWord_length] at h
  have lo := scale_lower (labelWord label r n)
  simp only [labelWord_length] at lo
  exact (Nat.mul_le_mul_left _ (by omega :
    (8*chain n-3) + 8*3^r ≤ (8*chain n-3) + 8*totalScale (labelWord label r n))).trans_lt h

private theorem exponent_grows (r : ℕ) : r < 3^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [pow_succ]; omega

/-- A common infinite sequence of whole-map labels determines a unique
natural starting state, even across two different trajectories. -/
theorem itinerary_determines_start {c d L M : ℕ → ℕ}
    (hc : ∀ j, MapsTo (L j) (c j) (c (j+1)))
    (hd : ∀ j, MapsTo (M j) (d j) (d (j+1))) {n m : ℕ}
    (same : ∀ j, L (n+j) = M (m+j)) : c n = d m := by
  let r := c n + d m
  have ha := follows_labelWord hc n r
  have hb := follows_labelWord hd m r
  rw [← labelWord_eq (r := r) (fun j _ => same j)] at hb
  have hmod := shared_word_congruence (hc n).1 (hd m).1 ha hb
  have hs := scale_lower (labelWord L r n)
  simp only [labelWord_length] at hs
  have hr : c n + d m < totalScale (labelWord L r n) := (exponent_grows r).trans_le hs
  rcases lt_trichotomy (c n) (d m) with lt | eq | gt
  · have := Nat.le_of_dvd (by omega : 0 < d m-c n) hmod.dvd'
    omega
  · exact eq
  · have := Nat.le_of_dvd (by omega : 0 < c n-d m) hmod.symm.dvd'
    omega

/-- Eventual periodicity of the label sequence forces eventual periodicity
of its states with the same onset and the same period. -/
theorem eventually_periodic_states {c L : ℕ → ℕ}
    (step : ∀ j, MapsTo (L j) (c j) (c (j+1))) {n p : ℕ}
    (rep : ∀ j ≥ n, L j = L (j+p)) : ∀ j ≥ n, c j = c (j+p) := by
  intro j hj
  apply itinerary_determines_start step step
  intro k
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rep (j+k) (by omega)

/-- An injective infinite trajectory cannot have eventually periodic labels. -/
theorem injective_labels_aperiodic {c L : ℕ → ℕ}
    (step : ∀ j, MapsTo (L j) (c j) (c (j+1))) (inj : Function.Injective c)
    {n p : ℕ} (hp : 0 < p) : ¬ ∀ j ≥ n, L j = L (j+p) := by
  intro rep
  have := inj (eventually_periodic_states step rep n le_rfl)
  omega

end Itinerary

namespace BinaryBack

open OMA.S_oeis_a309791

/-- Reverse the map on the coordinate 3y−1. A halving precedes one of two exits. -/
inductive BackStep : ℕ → ℕ → ℕ → Prop
  | divide {u v} : 3*u = 2*v → BackStep 0 u v
  | evenExit {u v} : 3*u+1 = 8*v → BackStep 1 u v
  | oddExit {u v} : 9*u+1 = 8*v → BackStep 2 u v

def Walk : List ℕ → ℕ → ℕ → Prop
  | [],u,v => u=v
  | i::w,u,v => ∃ z, BackStep i u z ∧ Walk w z v

private theorem attach {a b c s t} (h : Walk s a b) (h' : Walk t b c) : Walk (s++t) a c := by
  induction s generalizing a with
  | nil => change a=b at h; subst a; exact h'
  | cons i s ih =>
    obtain ⟨z,e,tail⟩ := h
    exact ⟨z,e,ih tail⟩

private theorem halvings (k z : ℕ) :
    Walk (List.replicate k 0) (2^k*z) (3^k*z) := by
  induction k generalizing z with
  | zero => simp [Walk]
  | succ k ih =>
    rw [List.replicate_succ]
    refine ⟨2^k*(3*z), BackStep.divide (by rw [pow_succ]; ring),?_⟩
    simpa [pow_succ,Nat.mul_assoc] using ih (3*z)

/-- Each actual forward edge supplies at least one reverse move, with no bound on its label. -/
theorem reverse_edge {i x y : ℕ} (h : MapsTo i x y) :
    ∃ w : List ℕ, 1 ≤ w.length ∧ Walk w (3*y-1) (3*x-1) := by
  obtain ⟨hx,hy,eq⟩ := h
  let a := i/2
  let b := (i+1)/2
  have ha : (i+2)/2=a+1 := by dsimp [a]; omega
  have hb : (i+3)/2=b+1 := by dsimp [b]; omega
  rw [ha,hb,pow_succ,pow_succ] at eq
  have factor : 24*x-9 = 3*(8*x-3) := by omega
  have dbl : 6*y-2 = 2*(3*y-1) := by omega
  rw [factor,dbl] at eq
  have rel : (3*y-1)*3^b = 2^a*(8*x-3) := by nlinarith only [eq]
  have co : (2^a).Coprime (3^b) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdiv : 2^a ∣ (3*y-1)*3^b := ⟨_,rel⟩
  obtain ⟨z,hz⟩ := co.dvd_of_dvd_mul_right hdiv
  have middle : 3^b*z=8*x-3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^a by positivity)
    rw [hz] at rel
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using rel
  have last : 3*(8*x-3)+1=8*(3*x-1) := by omega
  have casesb : b=a ∨ b=a+1 := by dsimp [b,a]; omega
  rcases casesb with he|he
  · refine ⟨List.replicate a 0 ++ [1],by simp,?_⟩
    rw [he] at middle
    rw [hz]
    exact attach (halvings a z) (show Walk [1] _ _ from
      ⟨_,BackStep.evenExit (by rw [middle,last]),rfl⟩)
  · refine ⟨List.replicate a 0 ++ [2],by simp,?_⟩
    rw [he,pow_succ] at middle
    rw [hz]
    apply attach (halvings a z)
    exact ⟨_,BackStep.oddExit (by nlinarith only [middle,last]),rfl⟩

/-- The state after n forward edges has a reverse word of at least n moves. -/
theorem reverse_path (c : ℕ → ℕ) (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1))) (n : ℕ) :
    ∃ w : List ℕ, n≤w.length ∧ Walk w (3*c n-1) (3*c 0-1) := by
  induction n with
  | zero => exact ⟨[],by simp,rfl⟩
  | succ n ih =>
    obtain ⟨i,hi⟩ := h n
    obtain ⟨w,hw,walk⟩ := reverse_edge hi
    obtain ⟨v,hv,rest⟩ := ih
    exact ⟨w++v,by rw [List.length_append]; omega,attach walk rest⟩

end BinaryBack

namespace BinaryBack

def cost (d : ℕ) : ℕ := if d=0 then 1 else 3
def factor (d : ℕ) : ℕ := if d=2 then 9 else 3
def offset (d : ℕ) : ℕ := if d=0 then 0 else 1

/-- Total number of binary places used by this sequence of reverse letters. -/
def weight (w : List ℕ) : ℕ := (w.map cost).sum

/-- A reverse word fits an input if each indicated division by 2 or 8 is exact. -/
def Fit : List ℕ → ℕ → Prop
  | [], _ => True
  | d::w, u => ∃ v : ℕ, factor d*u+offset d=2^(cost d)*v ∧ Fit w v

/-- Finite valid words stopped at their first crossing of the requested binary weight. -/
def cut : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range 3).biUnion (fun i => (cut (k+1-cost i)).image (List.cons i))
termination_by k => k
decreasing_by unfold cost; split <;> omega

def Survivor (k u : ℕ) : Prop := ∃ w∈cut k, Fit w u

/-- A longer word may be truncated immediately upon reaching binary weight k. -/
theorem prefix_survivor_of_fit {k u : ℕ} {w : List ℕ} (hw : ∀ d∈w, d≤2)
    (hweight : k≤weight w) (hf : Fit w u) : Survivor k u := by
  induction w generalizing k u with
  | nil =>
    have hk : k=0 := by simpa [weight] using hweight
    exact ⟨[],by simp [hk,cut],trivial⟩
  | cons d w ih =>
    cases k with
    | zero => exact ⟨[],by simp [cut],trivial⟩
    | succ k =>
      obtain ⟨v,e,tail⟩ := hf
      change k+1 ≤ cost d + weight w at hweight
      obtain ⟨vword,vm,vf⟩ := ih (k := k+1-cost d)
        (fun j hj => hw j (List.mem_cons_of_mem _ hj)) (by omega) tail
      have hd := hw d (List.mem_cons_self)
      exact ⟨d::vword,by rw [cut]; exact Finset.mem_biUnion.mpr ⟨d,Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨vword,vm,rfl⟩⟩,v,e,vf⟩

private theorem cut_weight {k w} (h : w∈cut k) : k≤weight w := by
  induction k using Nat.strong_induction_on generalizing w with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [cut] at h
      obtain ⟨d,_,hw⟩ := Finset.mem_biUnion.mp h
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hw
      have := ih (k+1-cost d) (by unfold cost; split <;> omega) hl
      change k+1≤cost d+weight l
      omega

theorem same_word {w : List ℕ} {u u' : ℕ} (h : Fit w u) (h' : Fit w u') :
    u ≡ u' [MOD 2^(weight w)] := by
  induction w generalizing u u' with
  | nil => simp [weight,Nat.ModEq,Nat.mod_one]
  | cons d w ih =>
    obtain ⟨v,e,f⟩ := h
    obtain ⟨v',e',f'⟩ := h'
    have next := (ih f f').mul_left' (2^(cost d))
    rw [← e,← e'] at next
    have hcancel := Nat.ModEq.add_right_cancel' (offset d) next
    have odd : (2:ℕ).Coprime (factor d) := by unfold factor; split <;> decide
    change u ≡ u' [MOD 2^(cost d+weight w)]
    rw [← pow_add] at hcancel
    exact Nat.ModEq.cancel_left_of_coprime (odd.pow_left _) hcancel

open Classical in
/-- Number of positive endpoints surviving the reverse test of a given binary depth. -/
noncomputable def survivorCount (a width k : ℕ) : ℕ :=
  ((Finset.Ioc a (a+width)).filter (fun y => Survivor k (3*y-1))).card

private theorem count_cut (a k : ℕ) : survivorCount a (2^k) k ≤ (cut k).card := by
  classical
  let A := (Finset.Ioc a (a+2^k)).filter (fun y => Survivor k (3*y-1))
  have get (x : ℕ) (h : x∈A) := (Finset.mem_filter.mp h).2
  let f (x : ℕ) := if h : x∈A then (get x h).choose else []
  have spec (x : ℕ) (hx : x∈A) : f x∈cut k ∧ Fit (f x) (3*x-1) := by
    simpa only [f,dif_pos hx] using (get x hx).choose_spec
  apply Finset.card_le_card_of_injOn f (fun x hx => (spec x hx).1)
  intro x hx y hy eq
  obtain ⟨mem,fit⟩ := spec x hx
  have fit' := (spec y hy).2
  rw [← eq] at fit'
  obtain ⟨xlo,xhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
  obtain ⟨ylo,yhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
  have mod := ((same_word fit fit').of_dvd (pow_dvd_pow 2 (cut_weight mem))).add_right 1
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at mod
  have m := Nat.ModEq.cancel_left_of_coprime ((by decide : (2:ℕ).Coprime 3).pow_left _) mod
  have delta : x-(a+1) ≡ y-(a+1) [MOD 2^k] := by
    apply Nat.ModEq.add_right_cancel' (a+1)
    simpa [Nat.sub_add_cancel (by omega : a+1≤x),Nat.sub_add_cancel (by omega : a+1≤y)] using m
  have eqx := Nat.mod_eq_of_lt (by omega : x-(a+1)<2^k)
  have eqy := Nat.mod_eq_of_lt (by omega : y-(a+1)<2^k)
  change _ % _ = _ % _ at delta
  omega

private theorem cut_bound (k : ℕ) {z : ℝ} (hz : 1<z) (hz3 : z^2+2≤z^3) :
    ((cut k).card:ℝ) ≤ z^(k+2) := by
  have pos := zero_lt_one.trans hz
  have mass : ∑ i ∈ Finset.range 3, 1/z^(cost i) ≤ 1 := by
    simp [Finset.sum_range_succ,cost]
    field_simp
    linarith
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa [cut] using one_le_pow₀ hz.le (n := 2)
    | succ k =>
      have child (i : ℕ) :
          ((cut (k+1-cost i)).card:ℝ) ≤ z^(k+1+2)*(1/z^(cost i)) := by
        have ci : cost i ≤ 3 := by unfold cost; split <;> decide
        have rp : 0<z^(cost i) := pow_pos pos _
        rw [one_div,← div_eq_mul_inv,le_div_iff₀ rp]
        by_cases small : cost i ≤ k+1
        · have bound := ih (k+1-cost i) (by unfold cost; split <;> omega)
          apply (mul_le_mul_of_nonneg_right bound rp.le).trans_eq
          rw [← pow_add,show k+1-cost i+2+cost i=k+1+2 by omega]
        · rw [show k+1-cost i=0 by omega,cut,Finset.card_singleton,Nat.cast_one,one_mul]
          exact pow_le_pow_right₀ hz.le (by omega)
      have total : (cut (k+1)).card ≤ ∑ i ∈ Finset.range 3, (cut (k+1-cost i)).card := by
        rw [cut]
        exact (Finset.card_biUnion_le ..).trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
      calc
        _ ≤ ∑ i ∈ Finset.range 3, ((cut (k+1-cost i)).card:ℝ) := by exact_mod_cast total
        _ ≤ _ := (Finset.sum_le_sum (fun i _ => child i)).trans (by
          rw [← Finset.mul_sum]
          exact mul_le_of_le_one_right (pow_pos pos _).le mass)

theorem interval_bound_of_base (a k : ℕ) {z : ℝ} (hz : 1<z) (hz3 : z^2+2≤z^3) :
    (survivorCount a (2^k) k : ℝ) ≤ z^(k+2) :=
  (Nat.cast_le.mpr (count_cut a k)).trans (cut_bound k hz hz3)

/-- A binary level-k reverse sieve leaves at most (17/10)^(k+2) positive
endpoints in every interval of exactly 2^k consecutive integers. -/
theorem interval_bound (a k : ℕ) : (survivorCount a (2^k) k : ℝ) ≤ (17/10:ℝ)^(k+2) :=
  interval_bound_of_base a k (by norm_num) (by norm_num)

/-- Count of the endpoints that pass every finite reverse sieve. -/
noncomputable def allCount (a n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc a (a+n)).filter (fun y => ∀ k, Survivor k (3*y-1))).card

/-- The condition of passing all binary tests has a uniform interval power saving. -/
theorem all_interval (a N : ℕ) (hN : 1≤N) :
    (allCount a N:ℝ) ≤ (17/10:ℝ)^3*(N:ℝ)^(Real.log (17/10)/Real.log 2) := by
  classical
  let z := (17/10:ℝ)
  let α := Real.log z / Real.log 2
  have ha : 0≤α := div_nonneg (Real.log_nonneg (by norm_num [z])) (Real.log_nonneg (by norm_num))
  have root : (2:ℝ)^α=z := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num [z])
  obtain ⟨k,hlo,hhi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ)≤N)
    (by norm_num : 1<(2:ℝ))
  have nle : N≤2^(k+1) := by exact_mod_cast hhi.le
  have sub : allCount a N ≤ survivorCount a (2^(k+1)) (k+1) := by
    apply Finset.card_le_card
    intro y hy
    obtain ⟨mem,good⟩ := Finset.mem_filter.mp hy
    obtain ⟨l,r⟩ := Finset.mem_Ioc.mp mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨l,by omega⟩,good _⟩
  have powle : z^k ≤ (N:ℝ)^α := by
    calc
      _ = ((2:ℝ)^k)^α := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hlo ha
  calc
    _ ≤ _ := (Nat.cast_le.mpr sub).trans ((interval_bound a (k+1)).trans (by
      rw [show k+1+2=3+k by omega,pow_add]
      exact mul_le_mul_of_nonneg_left powle (by norm_num [z])))

/-- Four fifths separates the binary reverse exponent from the unrestricted forward one. -/
theorem binary_pell_exponents :
    Real.log (17/10)/Real.log 2 < (4/5:ℝ) ∧
    (4/5:ℝ) < Real.log (1+Real.sqrt 2)/Real.log 3 := by
  constructor
  · have he := Real.log_lt_log (by norm_num : 0<(17/10:ℝ)^5)
      (by norm_num : (17/10:ℝ)^5 < (2:ℝ)^4)
    rw [Real.log_pow,Real.log_pow] at he
    rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
    linarith
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have hr : (40/29:ℝ)<Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
    have pow5 : (1+Real.sqrt 2)^5 = 41+29*Real.sqrt 2 := by
      linear_combination (Real.sqrt 2 ^ 3 + 5 * Real.sqrt 2 ^ 2 + 12 * Real.sqrt 2 + 20)*hs
    have he := Real.log_lt_log (by norm_num : 0<(3:ℝ)^4)
      (show (3:ℝ)^4 < (1+Real.sqrt 2)^5 by rw [pow5]; linarith)
    rw [Real.log_pow,Real.log_pow] at he
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    norm_num at he
    linarith

end BinaryBack

namespace BinaryBack

open OMA.S_oeis_a309791

private theorem fit_of_walk {w : List ℕ} {u v : ℕ} (h : Walk w u v) :
    Fit w u ∧ (∀ d ∈ w, d ≤ 2) ∧ w.length ≤ weight w := by
  induction w generalizing u with
  | nil => simp [Fit,weight]
  | cons d w ih =>
    obtain ⟨z,h,rest⟩ := h
    obtain ⟨f,valid,len⟩ := ih rest
    have edge : factor d*u+offset d = 2^(cost d)*z := by
      cases h <;> simp_all [factor,offset,cost]
    have small : d ≤ 2 := by cases h <;> decide
    have cp : 0 < cost d := by unfold cost; split <;> decide
    exact ⟨⟨z,edge,f⟩,by simpa [small] using valid,by
      change w.length+1 ≤ cost d+weight w; omega⟩

theorem orbit_survivor (c : ℕ → ℕ) (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1)))
    (n k : ℕ) (hk : k≤n) : Survivor k (3*c n-1) := by
  obtain ⟨w,len,walk⟩ := reverse_path c h n
  obtain ⟨fit,valid,weightBound⟩ := fit_of_walk walk
  exact prefix_survivor_of_fit valid (hk.trans (len.trans weightBound)) fit

open Classical in
/-- A backward binary sieve bounds the visited values in every complete binary block,
including the initial segment which has fewer than k predecessors. -/
theorem orbit_block (c : ℕ → ℕ) (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1)))
    (a k : ℕ) :
    (((Finset.Ioc a (a+2^k)).filter (fun x => x ∈ Set.range c)).card:ℝ) ≤
      k + (17/10:ℝ)^(k+2) := by
  classical
  let I := Finset.Ioc a (a+2^k)
  let B := I.filter (fun y => Survivor k (3*y-1))
  have sub : I.filter (fun x => x∈Set.range c) ⊆ (Finset.range k).image c ∪ B := by
    intro y hy
    obtain ⟨ym,⟨n,rfl⟩⟩ := Finset.mem_filter.mp hy
    by_cases early : n<k
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr early,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ym,orbit_survivor c h n k (by omega)⟩)
  have bound : (I.filter (fun x => x ∈ Set.range c)).card ≤ k+B.card :=
    (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_right (by simpa using (Finset.card_image_le (s:=Finset.range k) (f:=c))) _))
  have tests : (B.card:ℝ) ≤ (17/10:ℝ)^(k+2) := interval_bound a k
  exact (Nat.cast_le.mpr bound).trans (by push_cast; linarith)

open Classical in
/-- A uniform exponent for the range of every infinite orbit, independent of all map labels. -/
theorem orbit_interval (c : ℕ → ℕ) (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1)))
    (a N : ℕ) (hN : 1≤N) :
    (((Finset.Ioc a (a+N)).filter (fun x => x ∈ Set.range c)).card:ℝ) ≤
      7*(N:ℝ)^(Real.log (17/10)/Real.log 2) := by
  classical
  let z : ℝ := 17/10
  let β := Real.log z/Real.log 2
  have z1 : 1<z := by norm_num [z]
  have β0 : 0≤β := div_nonneg (Real.log_nonneg z1.le) (Real.log_nonneg (by norm_num))
  have root : (2:ℝ)^β = z := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ)≤N) (by norm_num : 1<(2:ℝ))
  have incl : N≤2^(k+1) := by exact_mod_cast hi.le
  have sub := Finset.card_le_card (Finset.filter_subset_filter (fun x => x∈Set.range c)
    (Finset.Ioc_subset_Ioc (show a≤a by rfl) (Nat.add_le_add_left incl a)))
  have pw : z^k ≤ (N:ℝ)^β := by
    calc
      _ = ((2:ℝ)^k)^β := by
        rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
          Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo β0
  have lin : (k:ℝ)+1≤2*z^k := by
    have b := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤7/10) k
    change (k:ℝ)+1≤2*(17/10:ℝ)^k
    rw [show (1:ℝ)+7/10=17/10 by norm_num] at b
    linarith [show (0:ℝ)≤k by positivity]
  have block := orbit_block c h a (k+1)
  apply (Nat.cast_le.mpr sub).trans (block.trans _)
  push_cast
  change (k:ℝ)+1+z^(k+1+2) ≤ 7*(N:ℝ)^β
  rw [show k+1+2=k+3 by omega,pow_add]
  have hc : z^3≤5 := by norm_num [z]
  nlinarith [mul_le_mul_of_nonneg_left hc (pow_nonneg (by linarith : 0≤z) k)]

end BinaryBack

namespace BinaryBack

open OMA.S_oeis_a309791

open Classical in
/-- The inverse powers of the distinct values on any infinite orbit are summable above
the binary exponent. The set of allowed whole maps may be unbounded. -/
theorem range_inverse_powers (c : ℕ → ℕ)
    (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1))) {s : ℝ}
    (hs : Real.log (17/10)/Real.log 2<s) :
    Summable (fun x : ℕ => if x ∈ Set.range c then 1/(x:ℝ)^s else 0) := by
  classical
  let f (x : ℕ) : ℝ := if x ∈ Set.range c then 1/(x:ℝ)^s else 0
  let z := (17/10:ℝ)
  let α := Real.log z/Real.log 2
  let g := z/(2:ℝ)^s
  have h0 : 0≤α := div_nonneg (Real.log_nonneg (by norm_num [z])) (Real.log_nonneg (by norm_num))
  have s0 := h0.trans_lt hs
  have r : (2:ℝ)^α=z := Real.rpow_logb (by norm_num) (by norm_num) (by norm_num [z])
  have g0 : 0≤g := by dsimp [g,z]; positivity
  have g1 : g<1 := by
    apply (div_lt_one (by positivity : 0<(2:ℝ)^s)).mpr
    rw [← r]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  have swap (k : ℕ) (a : ℝ) : ((2:ℝ)^k)^a=((2:ℝ)^a)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have f0 (x : ℕ) : 0≤f x := by unfold f; split <;> positivity
  have shell (k : ℕ) : ∑ x ∈ Finset.Ioc (2^k) (2^k+2^k), f x ≤ 7*g^k := by
    let A := (Finset.Ioc (2^k) (2^k+2^k)).filter (fun x => x∈Set.range c)
    have count := orbit_interval c h (2^k) (2^k) (one_le_pow₀ (by decide : 1≤(2:ℕ)))
    push_cast at count
    change (A.card:ℝ) ≤ 7*((2:ℝ)^k)^α at count
    rw [swap,r] at count
    calc
      _ = ∑ x ∈ A, 1/(x:ℝ)^s := (Finset.sum_filter ..).symm
      _ ≤ ∑ _x ∈ A, 1/((2:ℝ)^s)^k := by
        apply Finset.sum_le_sum
        intro x hx
        apply one_div_le_one_div_of_le (by positivity)
        rw [← swap]
        apply Real.rpow_le_rpow (by positivity) _ s0.le
        exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1.le
      _ = (A.card:ℝ)/((2:ℝ)^s)^k := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (7*z^k)/((2:ℝ)^s)^k := div_le_div_of_nonneg_right count (by positivity)
      _ = _ := by change _ = 7*(z/(2:ℝ)^s)^k; rw [div_pow z ((2:ℝ)^s) k, mul_div_assoc]
  have part (k : ℕ) : ∑ x ∈ Finset.Ioc 0 (2^k), f x ≤ 1+7*∑ j ∈ Finset.range k,g^j := by
    induction k with
    | zero =>
      rw [pow_zero,show Finset.Ioc 0 1 = ({1}:Finset ℕ) by decide,Finset.sum_singleton]
      simp [f]; split <;> norm_num
    | succ k ih =>
      have hle : (2:ℕ)^k≤2^k+2^k := Nat.le_add_right _ _
      rw [pow_succ,Nat.mul_two,← Finset.sum_Ioc_consecutive f (Nat.zero_le _) hle,
        Finset.sum_range_succ]
      linarith [shell k]
  have series := summable_geometric_of_lt_one g0 g1
  apply summable_of_sum_range_le f0 (c := 1+7*∑' k : ℕ,g^k)
  intro n
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt n (by decide : 1<(2:ℕ))
  have sub : Finset.range n ⊆ Finset.Icc 0 (2^k) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hx).le.trans hk.le⟩
  have fz : f 0=0 := by simp [f,Real.zero_rpow s0.ne']
  calc
    _ ≤ ∑ x ∈ Finset.Icc 0 (2^k), f x := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => f0 x)
    _ = ∑ x ∈ Finset.Ioc 0 (2^k), f x := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _),fz,add_zero]
    _ ≤ _ := (part k).trans (by
      gcongr
      exact series.sum_le_tsum _ (fun _ _ => by positivity))

/-- The same sum over times converges on every injective infinite orbit. -/
theorem injective_inverse_powers {c : ℕ → ℕ} (inj : Function.Injective c)
    (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1))) {s : ℝ}
    (hs : Real.log (17/10)/Real.log 2<s) : Summable (fun n => 1/(c n:ℝ)^s) := by
  classical
  have hf := (range_inverse_powers c h hs).comp_injective inj
  simpa only [Function.comp_def,if_pos (Set.mem_range_self _)] using hf

/-- In particular four fifths is an admissible exponent, independently of the labels. -/
theorem injective_four_fifths {c : ℕ → ℕ} (inj : Function.Injective c)
    (h : ∀ j, ∃ i, MapsTo i (c j) (c (j+1))) :
    Summable (fun n => 1/(c n:ℝ)^(4/5:ℝ)) :=
  injective_inverse_powers inj h binary_pell_exponents.1

end BinaryBack

namespace PartialBijection

open OMA.S_oeis_a309791

/-- The reduced equation has coprime residual factors at the two valuation primes. -/
theorem reduced_row {i x y : ℕ} (hx : 0<x) (hy : 0<y) : MapsTo i x y ↔
    3^((i+1)/2)*(3*y-1) = 2^(i/2)*(8*x-3) := by
  have ea : (i+2)/2 = i/2+1 := by omega
  have eb : (i+3)/2 = (i+1)/2+1 := by omega
  have ex : 24*x-9=3*(8*x-3) := by omega
  have ey : 6*y-2=2*(3*y-1) := by omega
  simp only [MapsTo,hx,hy,true_and,ea,eb,ex,ey,pow_succ]
  constructor <;> intro h <;> nlinarith only [h]

/-- The endpoint recovers the floor half of i and the input recovers its ceiling half. -/
theorem index_valuations {i x y : ℕ} (h : MapsTo i x y) :
    padicValNat 2 (3*y-1) = i/2 ∧ padicValNat 3 (8*x-3) = (i+1)/2 := by
  have hx := h.1
  have hy := h.2.1
  have e := (reduced_row hx hy).mp h
  have hx0 : 8*x-3 ≠ 0 := by omega
  have hy0 : 3*y-1 ≠ 0 := by omega
  constructor
  · have v := congrArg (padicValNat 2) e
    rw [padicValNat.mul (by positivity) hy0,padicValNat.mul (by positivity) hx0,
      padicValNat.prime_pow,padicValNat_prime_prime_pow _ (by decide : 2 ≠ 3),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬2 ∣ 8*x-3)] at v
    omega
  · have v := congrArg (padicValNat 3) e
    rw [padicValNat.mul (by positivity) hy0,padicValNat.mul (by positivity) hx0,
      padicValNat.prime_pow,padicValNat_prime_prime_pow _ (by decide : 3 ≠ 2),
      padicValNat.eq_zero_of_not_dvd (by omega : ¬3 ∣ 3*y-1)] at v
    omega

private theorem out_increasing_impossible {i j x y z : ℕ}
    (h : MapsTo i x y) (k : MapsTo j x z) (hb : (i+1)/2=(j+1)/2)
    (ha : i/2+1=j/2) : False := by
  have e := (reduced_row h.1 h.2.1).mp h
  have f := (reduced_row k.1 k.2.1).mp k
  rw [← hb,← ha,pow_succ] at f
  have factor : 3^((i+1)/2)*(3*z-1) = 3^((i+1)/2)*(2*(3*y-1)) := by
    linear_combination f - 2*e
  have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^((i+1)/2)) factor
  have := h.2.1
  have := k.2.1
  omega

/-- At most one labeled edge leaves each vertex. -/
theorem outgoing_unique {i j x y z : ℕ} (h : MapsTo i x y) (k : MapsTo j x z) :
    i = j ∧ y = z := by
  have hb := (index_valuations h).2.symm.trans (index_valuations k).2
  have ha : i/2=j/2 := by
    rcases lt_trichotomy (i/2) (j/2) with lt | eq | gt
    · exact (out_increasing_impossible h k hb (by omega)).elim
    · exact eq
    · exact (out_increasing_impossible k h hb.symm (by omega)).elim
  have ij : i=j := by omega
  subst j
  have e := ((reduced_row h.1 h.2.1).mp h).trans ((reduced_row k.1 k.2.1).mp k).symm
  have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^((i+1)/2)) e
  have := h.2.1
  have := k.2.1
  exact ⟨rfl,by omega⟩

private theorem in_increasing_impossible {i j x z y : ℕ}
    (h : MapsTo i x y) (k : MapsTo j z y) (ha : i/2=j/2)
    (hb : (i+1)/2+1=(j+1)/2) : False := by
  have e := (reduced_row h.1 h.2.1).mp h
  have f := (reduced_row k.1 k.2.1).mp k
  rw [← ha,← hb,pow_succ] at f
  have factor : 2^(i/2)*(8*z-3) = 2^(i/2)*(3*(8*x-3)) := by
    linear_combination 3*e - f
  have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(i/2)) factor
  have := h.1
  have := k.1
  omega

/-- At most one labeled edge enters each vertex. -/
theorem incoming_unique {i j x z y : ℕ} (h : MapsTo i x y) (k : MapsTo j z y) :
    i = j ∧ x = z := by
  have ha := (index_valuations h).1.symm.trans (index_valuations k).1
  have hb : (i+1)/2=(j+1)/2 := by
    rcases lt_trichotomy ((i+1)/2) ((j+1)/2) with lt | eq | gt
    · exact (in_increasing_impossible h k ha (by omega)).elim
    · exact eq
    · exact (in_increasing_impossible k h ha.symm (by omega)).elim
  have ij : i=j := by omega
  subst j
  have e := ((reduced_row h.1 h.2.1).mp h).symm.trans ((reduced_row k.1 k.2.1).mp k)
  have cancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(i/2)) e
  have := h.1
  have := k.1
  exact ⟨rfl,by omega⟩

/-- A single return at any time forces periodicity from the initial state. -/
theorem periodic_from_start {c : ℕ → ℕ}
    (step : ∀ k, ∃ i, MapsTo i (c k) (c (k+1))) {n p : ℕ}
    (ret : c n = c (n+p)) : ∀ j, c j = c (j+p) := by
  have zero : c 0 = c p := by
    induction n with
    | zero => simpa using ret
    | succ n ih =>
      obtain ⟨_,h⟩ := step n
      obtain ⟨_,h'⟩ := step (n+p)
      rw [show n+p+1 = n+1+p by omega,← ret] at h'
      exact ih (incoming_unique h h').2
  intro j
  induction j with
  | zero => simpa using zero
  | succ j ih =>
    obtain ⟨_,h⟩ := step j
    obtain ⟨_,h'⟩ := step (j+p)
    rw [← ih] at h'
    simpa only [show j+1+p = j+p+1 by omega] using (outgoing_unique h h').2

/-- Normalize the odd part of 3y−1 by the matching power of three. -/
def predecessorResidue (y : ℕ) : ℕ :=
  let a := padicValNat 2 (3*y-1)
  (3^a*((3*y-1)/2^a)) % 8

/-- Predecessor existence has a test using only the terminal vertex y. -/
theorem has_predecessor_iff {y : ℕ} (hy : 0<y) :
    (∃ i x, MapsTo i x y) ↔ predecessorResidue y = 5 ∨ predecessorResidue y = 7 := by
  let a := padicValNat 2 (3*y-1)
  let q := (3*y-1)/2^a
  let m := 3^a*q
  have fac : 2^a*q=3*y-1 := Nat.mul_div_cancel' (pow_padicValNat_dvd (p:=2) (n:=3*y-1))
  change (∃ i x, MapsTo i x y) ↔ m%8=5 ∨ m%8=7
  constructor
  · rintro ⟨i,x,h⟩
    have hi : i/2=a := (index_valuations h).1.symm
    have eq := (reduced_row h.1 hy).mp h
    rw [hi,← fac] at eq
    have hq : 3^((i+1)/2)*q=8*x-3 := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^a)
      calc
        2^a*(3^((i+1)/2)*q) = 3^((i+1)/2)*(2^a*q) := by ring
        _ = _ := eq
    have hx := h.1
    rcases show (i+1)/2=a ∨ (i+1)/2=a+1 by omega with h0 | h1
    · rw [h0] at hq
      change m=8*x-3 at hq
      exact Or.inl (by omega)
    · rw [h1,pow_succ] at hq
      have hm : 3*m=8*x-3 := by dsimp [m]; linear_combination hq
      exact Or.inr (by omega)
  · rintro (h5|h7)
    · let x := (m+3)/8
      have hx : 0<x := by dsimp [x]; omega
      refine ⟨2*a,x,(reduced_row hx hy).mpr ?_⟩
      rw [show (2*a+1)/2=a by omega,show (2*a)/2=a by omega,← fac]
      have eq : 8*x-3=m := by dsimp [x]; omega
      rw [eq]
      dsimp only [m]
      ring
    · let x := (3*m+3)/8
      have hx : 0<x := by dsimp [x]; omega
      refine ⟨2*a+1,x,(reduced_row hx hy).mpr ?_⟩
      rw [show (2*a+1+1)/2=a+1 by omega,show (2*a+1)/2=a by omega,← fac,pow_succ]
      have eq : 8*x-3=3*m := by dsimp [x]; omega
      rw [eq]
      dsimp only [m]
      ring

end PartialBijection

open Classical in
/-- Total reciprocal mass of all unrestricted infinite starts. By the finite sieve
they begin beyond 3^10. In consecutive ternary shells the mass then decays geometrically. -/
theorem reciprocal_budget :
    (∑' x : ℕ, if Exceptional x then (1:ℝ)/x else 0) ≤ 2000/2187 := by
  classical
  let f (x : ℕ) : ℝ := if Exceptional x then (1:ℝ)/x else 0
  have nonneg (x) : 0≤f x := by dsimp [f]; split_ifs <;> positivity
  have vanish {x : ℕ} (hx : x≤59049) : f x=0 := by
    apply if_neg
    intro h
    obtain ⟨c,rfl,hc⟩ := (exceptional_iff_infinite _).mp h
    have := infinite_chain_state_gt_60000 hc 0
    omega
  have growth (n : ℕ) : ((counts (10+n)).1:ℝ) ≤ 6000*(5/2:ℝ)^n ∧
      ((counts (10+n)).2:ℝ) ≤ 9000*(5/2:ℝ)^n := by
    induction n with
    | zero => norm_num [counts]
    | succ n ih =>
      rw [show 10+(n+1)=10+n+1 by omega]
      simp only [counts,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
      constructor <;> linarith only [ih.1,ih.2]
  have shell (n a d : ℕ) (hd : 1≤d) (ha : d*3^(10+n)≤a) :
      ∑ x ∈ Finset.Ioc a (a+3^(10+n)), f x ≤
        (6000/(d*59049:ℝ))*(5/6:ℝ)^n := by
    let W := 3^(10+n)
    let A := (Finset.Ioc a (a+W)).filter Exceptional
    have den : 0 < ((d:ℝ)*(W:ℝ)) := by
      have : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
      dsimp [W]; positivity
    calc
      _ = ∑ x ∈ A, (1:ℝ)/x := (Finset.sum_filter ..).symm
      _ ≤ ∑ _x ∈ A, (1:ℝ)/(d*W:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        apply one_div_le_one_div_of_le den
        exact_mod_cast ha.trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1.le
      _ = (exceptionalCount a W:ℝ)/(d*W:ℝ) := by
        simp [A,exceptionalCount,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ (6000*(5/2:ℝ)^n)/(d*W:ℝ) := by
        apply div_le_div_of_nonneg_right _ den.le
        exact (Nat.cast_le.mpr (sieve_count a (10+n))).trans (growth n).1
      _ = _ := by
        dsimp [W]
        push_cast
        rw [pow_add,show (3:ℝ)^10=59049 by norm_num,show (5/6:ℝ)^n=(5/2:ℝ)^n/3^n by rw [← div_pow]; norm_num]
        ring
  have shell_budget (n : ℕ) : ∑ x ∈ Finset.Ioc 0 (3^(10+n)), f x ≤
      (1000/6561:ℝ)*∑ j ∈ Finset.range n, (5/6:ℝ)^j := by
    induction n with
    | zero =>
      have e : ∑ x ∈ Finset.Ioc 0 (3^(10+0)), f x = 0 :=
        Finset.sum_eq_zero (fun x hx => vanish (by
          have := (Finset.mem_Ioc.mp hx).2; norm_num at this; exact this))
      rw [e]; simp
    | succ n ih =>
      let W : ℕ := 3^(10+n)
      have e : 3^(10+(n+1)) = 3*W := by dsimp [W]; rw [← pow_succ']; rfl
      have h1 := shell n W 1 (by decide) (by simp [W])
      have h2 := shell n (W+W) 2 (by decide) (by simp [W,two_mul])
      change (∑ x ∈ Finset.Ioc W (W+W), f x) ≤ _ at h1
      change (∑ x ∈ Finset.Ioc (W+W) (W+W+W), f x) ≤ _ at h2
      rw [e,show 3*W=W+W+W by omega,
        ← Finset.sum_Ioc_consecutive f (Nat.zero_le (W+W)) (by omega : W+W≤W+W+W),
        ← Finset.sum_Ioc_consecutive f (Nat.zero_le W) (by omega : W≤W+W),
        Finset.sum_range_succ]
      change (∑ x ∈ Finset.Ioc 0 W, f x) ≤ _ at ih
      norm_num at h1 h2
      linarith
  have geom := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤5/6) (by norm_num : (5/6:ℝ)<1)
  have geo : ∑' j : ℕ, (5/6:ℝ)^j = 6 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have sum : Summable f := reciprocal_summable
  apply le_of_tendsto' sum.hasSum.tendsto_sum_nat
  intro m
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt m (by decide : 1<(3:ℕ))
  have enough : m≤3^(10+k) := hk.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have incl : Finset.range m ⊆ Finset.Icc 0 (3^(10+k)) := fun x hx =>
    Finset.mem_Icc.mpr ⟨Nat.zero_le _,(Finset.mem_range.mp hx).le.trans enough⟩
  have small := geom.sum_le_tsum (Finset.range k) (fun j _ => by positivity)
  rw [geo] at small
  calc
    _ ≤ ∑ x ∈ Finset.Icc 0 (3^(10+k)), f x :=
      Finset.sum_le_sum_of_subset_of_nonneg incl (fun x _ _ => nonneg x)
    _ = ∑ x ∈ Finset.Ioc 0 (3^(10+k)), f x := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le (3^(10+k))),vanish (x:=0) (by decide),add_zero]
    _ ≤ _ := (shell_budget k).trans (by linarith)

namespace Endpoint

/-- The signed constant when a full word is written in the original states
as totalGain·x = totalScale·y + intercept. -/
def intercept : List ℕ → ℤ
  | [] => 0
  | i::w => (totalGain w : ℤ)*(3*2^(i/2)-3^((i+1)/2)) + (scale i : ℤ)*intercept w

private theorem coefficients (w : List ℕ) :
    (totalScale w).Coprime (totalGain w) ∧ 0<totalGain w ∧ 0<totalScale w := by
  have powers : ∃ a b : ℕ, totalGain w = 2^a ∧ totalScale w = 3^b := by
    induction w with
    | nil => exact ⟨0,0,rfl,rfl⟩
    | cons i w ih =>
      obtain ⟨a,b,hg,hs⟩ := ih
      exact ⟨(i/2+3)+a,((i+1)/2+1)+b,by
        change 2^(i/2+3)*totalGain w = _; rw [hg,← pow_add],by
        change 3^((i+1)/2+1)*totalScale w = _; rw [hs,← pow_add]⟩
  obtain ⟨a,b,hg,hs⟩ := powers
  rw [hg,hs]
  exact ⟨((by decide : Nat.Coprime 3 2).pow_left b).pow_right a,by positivity,by positivity⟩

private theorem intercept_identity (w : List ℕ) :
    8*intercept w = (totalLoss w : ℤ)+3*totalGain w-3*totalScale w := by
  induction w with
  | nil => simp [intercept,totalLoss,totalGain,totalScale]
  | cons i w ih =>
    change 8*((totalGain w : ℤ)*(3*2^(i/2)-3^((i+1)/2))+(scale i : ℤ)*intercept w) =
      ((totalGain w*loss i+scale i*totalLoss w:ℕ):ℤ) + 3*((gain i*totalGain w:ℕ):ℤ) -
      3*((scale i*totalScale w:ℕ):ℤ)
    unfold scale gain loss
    push_cast
    rw [pow_add,pow_succ 3]
    norm_num
    linear_combination (3^((i+1)/2)*3)*ih

/-- Positive terminal states have a positive natural predecessor along the
whole specified word exactly when this single linear divisibility holds. -/
theorem endpoint_iff_dvd {w : List ℕ} {y : ℕ} (hy : 0<y) :
    (∃ x : ℕ, 0<x ∧ Follows w x y) ↔ (totalGain w : ℤ) ∣ (totalScale w : ℤ)*y + intercept w := by
  have id := intercept_identity w
  have cy : ((8*y-3 : ℕ):ℤ) = 8*(y:ℤ)-3 := by omega
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨(x:ℤ),?_⟩
    have lin := congrArg (fun z : ℕ => (z:ℤ)) (word_identity h)
    push_cast at lin
    have cx : ((8*x-3 : ℕ):ℤ) = 8*(x:ℤ)-3 := by omega
    rw [cx,cy] at lin
    nlinarith only [lin,id]
  · rintro ⟨x,xe⟩
    have lin : (totalGain w : ℤ)*(8*x-3) =
        (totalScale w : ℤ)*(8*(y:ℤ)-3)+totalLoss w := by
      linear_combination 8*xe.symm + id
    have rhs : 0 < (totalScale w : ℤ)*(8*(y:ℤ)-3) + totalLoss w :=
      add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast (coefficients w).2.2) (by omega))
        (by positivity)
    have hx : 0<x := by
      by_contra! le
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (totalGain w : ℤ))
        (by omega : 8*x-3≤0)
      omega
    lift x to ℕ using hx.le
    refine ⟨x,by exact_mod_cast hx,(word_iff (by exact_mod_cast hx) hy).mpr ?_⟩
    have cx : ((8*x-3 : ℕ):ℤ) = 8*(x:ℤ)-3 := by omega
    rw [← cx,← cy] at lin
    exact_mod_cast lin

/-- The admissible positive endpoints of an arbitrary fixed word are
exactly one residue class modulo totalGain, uniformly down to y=1. -/
theorem endpoint_class (w : List ℕ) :
    ∃ r < totalGain w, ∀ y : ℕ, 0<y →
      ((∃ x : ℕ, 0<x ∧ Follows w x y) ↔ y ≡ r [MOD totalGain w]) := by
  obtain ⟨cop,hg,_⟩ := coefficients w
  obtain ⟨inv,inv_spec⟩ := Int.mod_coprime cop
  obtain ⟨r,hr,r_spec⟩ := Int.existsUnique_equiv_nat (-intercept w*inv) (b := (totalGain w : ℤ)) (by exact_mod_cast hg)
  have core : (totalScale w : ℤ)*r + intercept w ≡ 0 [ZMOD (totalGain w : ℤ)] := by
    have one := inv_spec.mul_left (-intercept w)
    have move := (r_spec.mul_left (totalScale w : ℤ))
    have mixed : (totalScale w : ℤ)*r ≡ -intercept w [ZMOD (totalGain w : ℤ)] := by
      apply move.trans
      simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using one
    simpa using mixed.add_right (intercept w)
  refine ⟨r,by exact_mod_cast hr,fun y hy => ?_⟩
  rw [endpoint_iff_dvd hy,← Int.modEq_zero_iff_dvd]
  constructor
  · intro zero
    have bm := Int.ModEq.add_right_cancel' (intercept w) (zero.trans core.symm)
    have nat : totalScale w*y ≡ totalScale w*r [MOD totalGain w] := by
      exact_mod_cast (Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_mul] using bm :
        ((totalScale w*y : ℕ):ℤ) ≡ ((totalScale w*r : ℕ):ℤ) [ZMOD (totalGain w:ℤ)]))
    exact Nat.ModEq.cancel_left_of_coprime cop.symm nat
  · intro same
    have st := (Int.natCast_modEq_iff.mpr same).mul_left (totalScale w : ℤ)
    exact (st.add_right (intercept w)).trans core

/-- Every interval of length t·totalGain contains precisely t admissible endpoints. -/
theorem exact_endpoint_count (w : List ℕ) (start t : ℕ) :
    haveI := Classical.propDecidable
    ((Finset.Ioc start (start+t*totalGain w)).filter
      (fun y => ∃ x : ℕ, 0<x ∧ Follows w x y)).card = t := by
  classical
  obtain ⟨r,_,spec⟩ := endpoint_class w
  have same : ((Finset.Ioc start (start+t*totalGain w)).filter
      (fun y => ∃ x : ℕ, 0<x ∧ Follows w x y)) =
      (Finset.Ioc start (start+t*totalGain w)).filter (fun y => y ≡ r [MOD totalGain w]) := by
    ext y
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    exact and_congr_right fun h => spec y (by omega)
  rw [same]
  have pos := (coefficients w).2.1
  have count := Nat.Ioc_filter_modEq_card start (start+t*totalGain w) pos r
  have e : ((start+t*totalGain w : ℕ) - (r:ℚ)) / (totalGain w : ℚ) =
      ((start:ℚ)-r) / (totalGain w:ℚ) + t := by
    push_cast
    field_simp
    ring
  rw [e,Int.floor_add_natCast] at count
  omega

end Endpoint

namespace TwoSided

open OMA.S_oeis_a309791 Endpoint

private theorem cross_coprime (v w : List ℕ) : (totalScale v).Coprime (totalGain w) := by
  have odd (v : List ℕ) : (totalScale v).Coprime 2 := by
    induction v with
    | nil => simp [totalScale]
    | cons i v ih =>
      exact Nat.coprime_mul_iff_left.mpr ⟨(by decide : Nat.Coprime 3 2).pow_left _,ih⟩
  induction w with
  | nil => simp [totalGain]
  | cons i w ih => exact Nat.coprime_mul_iff_right.mpr ⟨(odd v).pow_right _,ih⟩

private def offset (i : ℕ) : ℤ := 3*2^(i/2)-3^((i+1)/2)

private theorem row_diff (i x : ℕ) :
    (gain i : ℤ)*x-offset i = 2^(i/2)*(8*(x:ℤ)-3)+3^((i+1)/2) := by
  simp only [gain,offset,pow_add]
  push_cast
  ring

private theorem integer_row {i x y : ℕ} (hx : 0<x) (hy : 0<y) :
    MapsTo i x y ↔ (gain i : ℤ)*x=(scale i : ℤ)*y+offset i := by
  rw [PartialBijection.reduced_row hx hy]
  have cx : ((8*x-3 : ℕ):ℤ)=8*(x:ℤ)-3 := by omega
  have cy : ((3*y-1 : ℕ):ℤ)=3*(y:ℤ)-1 := by omega
  rw [← Nat.cast_inj (R:=ℤ)]
  push_cast
  rw [cx,cy]
  simp only [gain,scale,offset,pow_add,pow_one]
  push_cast
  constructor <;> intro h <;> nlinarith only [h]

/-- Integrality of the signed affine word equation suffices from every
positive input. Row-by-row exact division keeps all intermediate states positive. -/
private theorem integer_word (w : List ℕ) {x : ℕ} (hx : 0<x) (y : ℤ) :
    (∃ z : ℕ, 0<z ∧ Follows w x z ∧ (z:ℤ)=y) ↔
      (totalGain w : ℤ)*x = (totalScale w : ℤ)*y + intercept w := by
  induction w generalizing x y with
  | nil =>
    simp only [totalGain,totalScale,List.map_nil,List.prod_nil,Nat.cast_one,one_mul,
      intercept,add_zero,Follows]
    exact ⟨by rintro ⟨z,_,rfl,h⟩; exact h,fun eq => ⟨x,hx,rfl,eq⟩⟩
  | cons i w ih =>
    change (∃ z : ℕ, 0<z ∧ (∃ u, MapsTo i x u ∧ Follows w u z) ∧ (z:ℤ)=y) ↔
      ((gain i*totalGain w:ℕ):ℤ)*x =
        ((scale i*totalScale w:ℕ):ℤ)*y +
        ((totalGain w : ℤ)*offset i+(scale i : ℤ)*intercept w)
    push_cast
    constructor
    · rintro ⟨z,hz,⟨u,edge,tail⟩,rfl⟩
      have step := (integer_row hx edge.2.1).mp edge
      have more := (ih edge.2.1 (z:ℤ)).mp ⟨z,hz,tail,rfl⟩
      linear_combination (totalGain w : ℤ)*step+(scale i : ℤ)*more
    · intro equation
      have rearr : (totalGain w : ℤ)*((gain i : ℤ)*x-offset i) =
          (scale i : ℤ)*((totalScale w : ℤ)*y+intercept w) := by linear_combination equation
      have cop : (scale i).Coprime (totalGain w) := by simpa [totalScale] using cross_coprime [i] w
      have divides : (scale i : ℤ) ∣ (gain i : ℤ)*x-offset i :=
        cop.isCoprime.dvd_of_dvd_mul_left ⟨_,rearr⟩
      obtain ⟨u,ue⟩ := divides
      have scale_pos : 0<(scale i : ℤ) := by unfold scale; positivity
      have u_pos : 0<u := by
        have pos : 0<(gain i : ℤ)*x-offset i := by
          rw [row_diff]
          exact add_pos (mul_pos (by positivity) (by omega)) (by positivity)
        by_contra! h
        have := mul_nonpos_of_nonneg_of_nonpos scale_pos.le h
        omega
      lift u to ℕ using u_pos.le
      have step := (integer_row hx (by exact_mod_cast u_pos : 0<u)).mpr (by linarith only [ue])
      rw [ue] at rearr
      have more : (totalGain w : ℤ)*u = (totalScale w : ℤ)*y+intercept w := by
        apply mul_left_cancel₀ scale_pos.ne'
        linear_combination rearr
      obtain ⟨z,hz,tail,eq⟩ := (ih step.2.1 y).mpr more
      exact ⟨z,hz,⟨u,step,tail⟩,eq⟩

/-- Every fixed forward word is possible from exactly one complete
residue class of positive inputs, including its least positive representative. -/
theorem starting_class (w : List ℕ) :
    ∃ r < totalScale w, ∀ x : ℕ, 0<x →
      ((∃ y : ℕ, 0<y ∧ Follows w x y) ↔ x ≡ r [MOD totalScale w]) := by
  have hs : 0<totalScale w := List.prod_pos (fun z hz => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; unfold scale; positivity)
  have cop := (cross_coprime w w).symm
  obtain ⟨inv,one⟩ := Int.mod_coprime cop
  obtain ⟨r,hr,rs⟩ := Int.existsUnique_equiv_nat (intercept w*inv)
    (b := (totalScale w : ℤ)) (by exact_mod_cast hs)
  have base : (totalGain w : ℤ)*r ≡ intercept w [ZMOD (totalScale w:ℤ)] := by
    refine (rs.mul_left (totalGain w:ℤ)).trans ?_
    simpa only [mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using one.mul_left (intercept w)
  refine ⟨r,by exact_mod_cast hr,fun x hx => ?_⟩
  have convert : (∃ y : ℕ, 0<y ∧ Follows w x y) ↔
      (totalGain w : ℤ)*x ≡ intercept w [ZMOD (totalScale w:ℤ)] := by
    rw [Int.modEq_comm,Int.modEq_iff_dvd]
    constructor
    · rintro ⟨y,hy,f⟩
      have eq := (integer_word w hx (y:ℤ)).mp ⟨y,hy,f,rfl⟩
      exact ⟨(y:ℤ),by linarith only [eq]⟩
    · rintro ⟨y,he⟩
      obtain ⟨z,hz,f,_⟩ := (integer_word w hx y).mpr (by linarith only [he])
      exact ⟨z,hz,f⟩
  rw [convert]
  constructor
  · intro eq
    have h := eq.trans base.symm
    apply Nat.ModEq.cancel_left_of_coprime cop.symm
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul] using h
  · intro eq
    exact ((Int.natCast_modEq_iff.mpr eq).mul_left (totalGain w:ℤ)).trans base

/-- A central state admits specified past and future whole-label words
precisely on one residue class modulo the product of their moduli. -/
theorem past_future_class (past future : List ℕ) :
    ∃ r < totalGain past * totalScale future, ∀ c : ℕ, 0<c →
      (((∃ x : ℕ, 0<x ∧ Follows past x c) ∧ (∃ y : ℕ, 0<y ∧ Follows future c y)) ↔
        c ≡ r [MOD totalGain past * totalScale future]) := by
  obtain ⟨a,ha,ap⟩ := Endpoint.endpoint_class past
  obtain ⟨b,hb,bp⟩ := starting_class future
  have cp := (cross_coprime future past).symm
  let r := Nat.chineseRemainder cp a b
  refine ⟨r,Nat.chineseRemainder_lt_mul cp a b (by omega) (by omega),fun c hc => ?_⟩
  rw [ap c hc,bp c hc,← Nat.modEq_and_modEq_iff_modEq_mul cp]
  exact ⟨fun ⟨f,g⟩ => ⟨f.trans r.2.1.symm,g.trans r.2.2.symm⟩,
    fun ⟨f,g⟩ => ⟨f.trans r.2.1,g.trans r.2.2⟩⟩

end TwoSided

open OMA.S_oeis_a309791

private def coordinate (x : ℕ) : ℝ := ((8*x-3:ℕ):ℝ)

private theorem coordinate_pos {x : ℕ} (hx : 0<x) : 0<coordinate x := by
  unfold coordinate
  exact_mod_cast (show 0<8*x-3 by omega)

private theorem normalized_row {i x y : ℕ} (h : MapsTo i x y) :
    ((gain i:ℝ)/scale i)*coordinate x =
       (1+1/(3*coordinate y))*coordinate y := by
  have e := word_identity (w := [i]) (x := x) (y := y) (show Follows [i] x y from ⟨y,h,rfl⟩)
  simp only [totalGain,totalScale,totalLoss,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,one_mul,mul_zero,add_zero] at e
  have er : (gain i:ℝ)*coordinate x=(scale i:ℝ)*coordinate y+(loss i:ℝ) := by
    unfold coordinate; exact_mod_cast e
  have sr : (scale i:ℝ)=3*(loss i:ℝ) := by unfold scale loss; push_cast; ring
  have sp : 0<(scale i:ℝ) := by unfold scale; positivity
  have yp := coordinate_pos h.2.1
  calc
    _ = ((gain i:ℝ)*coordinate x)/(scale i:ℝ) := by ring
    _ = coordinate y+1/3 := by apply (div_eq_iff sp.ne').mpr; linarith only [er,sr]
    _ = _ := by field_simp

private theorem finite_budget {n : ℕ} {c labels : ℕ → ℕ}
    (start : 0<c 0) (h : ∀ j<n, MapsTo (labels j) (c j) (c (j+1)))
    (he : ∀ j<n, Exceptional (c (j+1)))
    (distinct : Set.InjOn (fun j => c (j+1)) (↑(Finset.range n) : Set ℕ)) :
    let R := ((∏ j ∈ Finset.range n, ((gain (labels j):ℝ)/scale (labels j)))*coordinate (c 0))/
      coordinate (c n)
    (0<n → 1<R) ∧ R ≤ Real.exp ((2000/2187)/23) := by
  classical
  let d (j : ℕ) := 1/(3*coordinate (c (j+1)))
  let f (x : ℕ) : ℝ := if Exceptional x then 1/(x:ℝ) else 0
  have hp (m : ℕ) (hm : m≤n) : 0<coordinate (c m) := by
    cases m with
    | zero => exact coordinate_pos start
    | succ j => exact coordinate_pos (h j (by omega)).2.1
  have dp (j : ℕ) (hj : j<n) : 0<d j := by
    dsimp [d]; exact one_div_pos.mpr (mul_pos (by norm_num) (hp (j+1) (by omega)))
  have tel (m : ℕ) (hm : m≤n) :
      (∏ j ∈ Finset.range m, ((gain (labels j):ℝ)/scale (labels j)))*coordinate (c 0) =
      (∏ j ∈ Finset.range m, (1+d j))*coordinate (c m) := by
    induction m with
    | zero => simp
    | succ j ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ]
      have step := normalized_row (h j (by omega))
      change _=(1+d j)*_ at step
      linear_combination ((gain (labels j):ℝ)/scale (labels j))*(ih (by omega)) +
        (∏ l ∈ Finset.range j, (1+d l))*step
  have tr := (div_eq_iff (hp n le_rfl).ne').mpr (tel n le_rfl)
  dsimp only
  rw [tr]
  constructor
  · intro hn
    have ne : (Finset.range n).Nonempty := ⟨0,Finset.mem_range.mpr hn⟩
    simpa only [Finset.prod_const_one] using (Finset.prod_lt_prod_of_nonempty
      (s := Finset.range n) (f := fun _ => (1:ℝ)) (g := fun j => 1+d j)
      (fun _ _ => by norm_num) (fun j hj => by linarith [dp j (Finset.mem_range.mp hj)]) ne)
  · have point (j : ℕ) (hj : j<n) : d j ≤ f (c (j+1))/23 := by
      obtain ⟨p,h0,hp'⟩ := (exceptional_iff_infinite _).mp (he j hj)
      have floor := infinite_chain_state_gt_60000 hp' 0
      rw [h0] at floor
      have den : 23*(c (j+1):ℝ)≤3*coordinate (c (j+1)) := by
        unfold coordinate; exact_mod_cast (show 23*c (j+1)≤3*(8*c (j+1)-3) by omega)
      have pr : 0<(c (j+1):ℝ) := by exact_mod_cast (show 0<c (j+1) by omega)
      dsimp [d,f]
      rw [if_pos (he j hj),div_div, mul_comm (c (j+1):ℝ)]
      exact one_div_le_one_div_of_le (mul_pos (by norm_num) pr) den
    have sb : ∑ j ∈ Finset.range n, f (c (j+1)) ≤ (2000/2187:ℝ) := by
      rw [← Finset.sum_image distinct]
      exact (reciprocal_summable.sum_le_tsum _ (fun x _ => by
        change 0 ≤ if Exceptional x then (1:ℝ)/x else 0
        split <;> positivity)).trans reciprocal_budget
    have bound : ∑ j ∈ Finset.range n,d j ≤ (2000/2187:ℝ)/23 := by
      apply (Finset.sum_le_sum (fun j hj => point j (Finset.mem_range.mp hj))).trans
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right sb (by norm_num)
    calc
      _ ≤ ∏ j ∈ Finset.range n, Real.exp (d j) := Finset.prod_le_prod
        (fun j hj => by linarith [dp j (Finset.mem_range.mp hj)])
        (fun j _ => by linarith [Real.add_one_le_exp (d j)])
      _ = _ := (Real.exp_sum ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr bound

theorem gain_budget_lt_twenty_one_twentieths :
    Real.exp ((2000/2187)/23) < (21/20:ℝ) :=
  (Real.exp_bound_div_one_sub_of_interval' (by norm_num) (by norm_num)).trans (by norm_num)

/-- Every finite prefix of an injective unrestricted orbit has the same absolute
normalized-gain budget, independently of the set of labels. -/
theorem injective_prefix_gain_budget {c labels : ℕ → ℕ} (inj : Function.Injective c)
    (h : ∀ j, MapsTo (labels j) (c j) (c (j+1))) (n : ℕ) :
    ((∏ j ∈ Finset.range n, ((gain (labels j):ℝ)/scale (labels j)))*
      ((8*c 0-3:ℕ):ℝ))/((8*c n-3:ℕ):ℝ) ≤ Real.exp ((2000/2187)/23) :=
  (finite_budget (h 0).1 (fun j _ => h j)
    (fun j _ => infinite_exceptional c (fun t => ⟨labels t,h t⟩) (j+1))
    ((inj.comp (show Function.Injective (fun j : ℕ => j+1) from fun _ _ he => Nat.add_right_cancel he)).injOn)
    (n := n)).2

private theorem word_gain (labels : ℕ → ℕ) (n : ℕ) :
    (totalGain ((List.range n).map labels):ℝ)/totalScale ((List.range n).map labels) =
    ∏ j ∈ Finset.range n, ((gain (labels j):ℝ)/scale (labels j)) := by
  induction n with
  | zero => norm_num [totalGain,totalScale]
  | succ n ih =>
    rw [Finset.prod_range_succ,← ih,List.range_succ]
    simp [totalGain,totalScale,List.map_append,div_mul_div_comm]

/-- For a primitive closed word, the ratio of total gain to total scale exceeds one
and is at most exp((2000/2187)/23). Only the n finite edges are assumed. -/
theorem primitive_cycle_gain_budget {c labels : ℕ → ℕ} {n : ℕ} (hn : 0<n)
    (h : ∀ j<n, MapsTo (labels j) (c j) (c (j+1))) (close : c n=c 0)
    (primitive : Set.InjOn c (↑(Finset.range n) : Set ℕ)) :
    let w := (List.range n).map labels
    1 < (totalGain w:ℝ)/totalScale w ∧
    (totalGain w:ℝ)/totalScale w ≤ Real.exp ((2000/2187)/23) := by
  let p (j : ℕ) := c (j%n)
  have wrap (j : ℕ) (hj : j≤n) : p j = c j := by
    rcases lt_or_eq_of_le hj with lt|rfl
    · simp [p,Nat.mod_eq_of_lt lt]
    · simp [p,close]
  have ph (j : ℕ) : ∃ i, MapsTo i (p j) (p (j+1)) := by
    have hj := Nat.mod_lt j hn
    have r : p (j+1)=p (j%n+1) := by simp [p,Nat.add_mod]
    rw [r,wrap (j%n+1) (by omega)]
    exact ⟨_,h (j%n) hj⟩
  have distinct : Set.InjOn (fun j => c (j+1)) (↑(Finset.range n) : Set ℕ) := by
    intro a ha b hb e
    have al := Finset.mem_range.mp ha
    have bl := Finset.mem_range.mp hb
    have er : p (a+1)=p (b+1) := by rwa [wrap _ (by omega),wrap _ (by omega)]
    have m := primitive (Finset.mem_range.mpr (Nat.mod_lt (a+1) hn))
      (Finset.mem_range.mpr (Nat.mod_lt (b+1) hn)) er
    have z := Nat.ModEq.add_right_cancel' 1 (show a+1 ≡ b+1 [MOD n] from m)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt al,Nat.mod_eq_of_lt bl] using z
  have e := finite_budget (h 0 hn).1 h (fun j hj => by
    rw [← wrap (j+1) (by omega)]
    exact infinite_exceptional p ph (j+1)) distinct
  dsimp only
  rw [word_gain]
  have hpos := coordinate_pos (h 0 hn).1
  rw [close,mul_div_cancel_right₀ _ hpos.ne'] at e
  exact ⟨e.1 hn,e.2⟩

namespace BackwardDensity

open OMA.S_oeis_a309791 Endpoint PartialBijection
open scoped BigOperators Topology
open Filter

/-- A length-s path ending at y, read backward from that endpoint. -/
def HasPast (s y : ℕ) : Prop :=
  ∃ w : List ℕ, w.length=s ∧ ∃ x : ℕ, 0<x ∧ Follows w x y

noncomputable def count (P : ℕ → Prop) (start width : ℕ) : ℕ := by
  classical exact ((Finset.Ioc start (start+width)).filter P).card

theorem count_approx {P : ℕ → Prop} {b r : ℕ} (hb : 0<b)
    (spec : ∀ y, 0<y → (P y ↔ y ≡ r [MOD b])) (a n : ℕ) :
    |(count P a n:ℝ) - (n:ℝ)/b| ≤ 1 := by
  classical
  have e : ((Finset.Ioc a (a+n)).filter P) =
      (Finset.Ioc a (a+n)).filter (fun y => y ≡ r [MOD b]) := by
    ext y; simp only [Finset.mem_filter,Finset.mem_Ioc]
    exact and_congr_right fun h => spec y (by omega)
  have eq := Nat.Ioc_filter_modEq_card a (a+n) hb r
  change (abs (((((Finset.Ioc a (a+n)).filter P).card : ℕ) : ℝ)-_) ≤ _)
  rw [e]
  have pos : (0:ℚ)<b := by exact_mod_cast hb
  let U : ℚ := (((a+n:ℕ):ℚ)-r)/b
  let L : ℚ := ((a:ℚ)-r)/b
  have hu : L≤U := by
    unfold L U; push_cast; exact div_le_div_of_nonneg_right (by linarith : (a:ℚ)-r≤a+n-r) pos.le
  have mon : ⌊L⌋ ≤ ⌊U⌋ := Int.floor_mono hu
  change _ = max (⌊U⌋-⌊L⌋) 0 at eq
  rw [max_eq_left (by omega)] at eq
  have diff : U-L=(n:ℚ)/b := by unfold U L; push_cast; ring
  have h₁ := Int.floor_le U
  have h₂ := Int.lt_floor_add_one U
  have h₃ := Int.floor_le L
  have h₄ := Int.lt_floor_add_one L
  have hc : (((Finset.Ioc a (a+n)).filter (fun y => y ≡ r [MOD b])).card : ℚ) =
      (⌊U⌋:ℚ)-(⌊L⌋:ℚ) := by exact_mod_cast eq
  rw [abs_le]
  constructor
  · have q : -1 ≤ (((Finset.Ioc a (a+n)).filter (fun y => y ≡ r [MOD b])).card : ℚ) -
        (n:ℚ)/b := by linarith
    simpa using (Rat.cast_le (K:=ℝ)).mpr q
  · have q : (((Finset.Ioc a (a+n)).filter (fun y => y ≡ r [MOD b])).card : ℚ) -
        (n:ℚ)/b ≤ 1 := by linarith
    simpa using (Rat.cast_le (K:=ℝ)).mpr q

private theorem append_word (u v : List ℕ) (x y : ℕ) :
    Follows (u++v) x y ↔ ∃ z, Follows u x z ∧ Follows v z y := by
  induction u generalizing x y with
  | nil => simp [Follows]
  | cons i u ih =>
    change (∃ z, MapsTo i x z ∧ Follows (u++v) z y) ↔ _
    constructor
    · rintro ⟨z,step,tail⟩
      obtain ⟨t,first,last⟩ := (ih _ _).mp tail
      exact ⟨t,⟨z,step,first⟩,last⟩
    · rintro ⟨t,⟨z,step,first⟩,last⟩
      exact ⟨z,step,(ih _ _).mpr ⟨t,first,last⟩⟩

private theorem back_cons (i : ℕ) (w : List ℕ) (x y : ℕ) :
    Follows (i::w).reverse x y ↔ ∃ z, MapsTo i z y ∧ Follows w.reverse x z := by
  rw [List.reverse_cons,append_word]
  constructor
  · rintro ⟨z,f,v,e,rfl⟩; exact ⟨z,e,f⟩
  · rintro ⟨z,e,f⟩; exact ⟨z,f,y,e,rfl⟩

private theorem unique_back_labels {w u : List ℕ} {x z y : ℕ}
    (len : w.length=u.length) (h : Follows w.reverse x y) (h' : Follows u.reverse z y) : w=u := by
  induction w generalizing u y with
  | nil => simpa using len.symm
  | cons i w ih =>
    cases u with
    | nil => simp at len
    | cons j u =>
      obtain ⟨v,he,h⟩ := (back_cons _ _ _ _).mp h
      obtain ⟨t,he',h'⟩ := (back_cons _ _ _ _).mp h'
      obtain ⟨rfl,rfl⟩ := incoming_unique he he'
      exact congrArg (List.cons i) (ih (by simpa using len) h h')

def words (D : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s+1 => ((Finset.range (2*D)) ×ˢ words D s).image (fun iw => iw.1 :: iw.2)

theorem mem_words {D s : ℕ} {w : List ℕ} :
    w ∈ words D s ↔ w.length=s ∧ ∀ i ∈ w, i<2*D := by
  induction s generalizing w with
  | zero => simp [words]; aesop
  | succ s ih =>
    cases w with
    | nil => simp [words]
    | cons i w =>
      simp [words,ih]
      aesop

noncomputable def mass (w : List ℕ) : ℝ := (totalGain w : ℝ)⁻¹
noncomputable def rowSum (D : ℕ) : ℝ := ∑ i ∈ Finset.range (2*D), (gain i : ℝ)⁻¹

theorem sum_weights (D s : ℕ) :
    ∑ w ∈ words D s, mass w = (rowSum D)^s := by
  induction s with
  | zero => simp [words,mass,totalGain]
  | succ s ih =>
    rw [words,Finset.sum_image (by
      intro a ha b hb h
      exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2)]
    rw [Finset.sum_product]
    simp only [mass,totalGain,List.map_cons,List.prod_cons,Nat.cast_mul,mul_inv_rev]
    rw [pow_succ',← ih]
    unfold rowSum mass totalGain
    simp only [Finset.mul_sum,mul_comm]
    exact Finset.sum_comm

theorem row_sum_value (D : ℕ) : rowSum D = (1-(1/2:ℝ)^D)/2 := by
  induction D with
  | zero => simp [rowSum]
  | succ D ih =>
    have h0 : gain (2*D) = 2^(D+3) := by unfold gain; congr 1; omega
    have h1 : gain (2*D+1) = 2^(D+3) := by unfold gain; congr 1; omega
    unfold rowSum at *
    rw [show 2*(D+1)=2*D+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,
      h0,h1,ih,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_succ (1/2:ℝ)]
    rw [div_pow]
    norm_num
    ring

private def ends (w : List ℕ) (y : ℕ) : Prop := ∃ x : ℕ, 0<x ∧ Follows w.reverse x y

private theorem ends_approx (w : List ℕ) (a n : ℕ) :
    |(count (ends w) a n : ℝ)-n*mass w| ≤ 1 := by
  obtain ⟨r,hr,spec⟩ := Endpoint.endpoint_class w.reverse
  have h := count_approx (P:=ends w) (by omega) spec a n
  simpa [ends,mass,totalGain,div_eq_mul_inv] using h

private theorem coeff_powers (w : List ℕ) :
    ∃ g b : ℕ, totalGain w=2^g ∧ totalScale w=3^b := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨g,b,hg,hb⟩ := ih
    exact ⟨i/2+3+g,(i+1)/2+1+b,by change 2^(i/2+3)*totalGain w=_; rw [hg,←pow_add],
      by change 3^((i+1)/2+1)*totalScale w=_; rw [hb,←pow_add]⟩

private def omitted (D : ℕ) (w : List ℕ) (y : ℕ) : Prop :=
  (totalGain w.reverse * 2^D : ℤ) ∣
    3*(totalScale w.reverse : ℤ)*y + 3*intercept w.reverse-totalGain w.reverse

private theorem omission_approx (D : ℕ) (w : List ℕ) (a n : ℕ) :
    |(count (omitted D w) a n : ℝ)-n*mass w*(1/2:ℝ)^D| ≤ 1 := by
  let M := totalGain w.reverse * 2^D
  let B := 3 * totalScale w.reverse
  let K := 3*intercept w.reverse-(totalGain w.reverse:ℤ)
  obtain ⟨g,b,hg,hb⟩ := coeff_powers w.reverse
  have mp : 0<M := by dsimp [M]; rw [hg]; positivity
  have cop : B.Coprime M := by
    dsimp [B,M]; rw [hg,hb,←pow_succ',←pow_add]
    exact ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  obtain ⟨inv,one⟩ := Int.mod_coprime cop
  obtain ⟨r,hr,rs⟩ := Int.existsUnique_equiv_nat (-K*inv)
    (b := (M:ℤ)) (by exact_mod_cast mp)
  have base : (B:ℤ)*r ≡ -K [ZMOD (M:ℤ)] := by
    refine (rs.mul_left (B:ℤ)).trans ?_
    simpa only [mul_one,one_mul,mul_assoc,mul_left_comm,mul_comm] using one.mul_left (-K)
  have spec (y : ℕ) (_ : 0<y) : omitted D w y ↔ y ≡ r [MOD M] := by
    have eq : omitted D w y ↔ (B:ℤ)*y ≡ -K [ZMOD (M:ℤ)] := by
      rw [Int.modEq_comm,Int.modEq_iff_dvd]
      unfold omitted B M K
      push_cast
      ring_nf
    rw [eq]
    constructor
    · intro h
      have v := h.trans base.symm
      apply Nat.ModEq.cancel_left_of_coprime cop.symm
      apply Int.natCast_modEq_iff.mp
      simpa only [Nat.cast_mul] using v
    · intro h
      exact ((Int.natCast_modEq_iff.mpr h).mul_left (B:ℤ)).trans base
  have approx := count_approx mp spec a n
  simpa [M,mass,totalGain,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_left_comm,mul_comm,
    inv_pow] using approx

private theorem affine {w : List ℕ} {x y : ℕ} (hx : 0<x) (hy : 0<y) (f : Follows w x y) :
    (totalGain w:ℤ)*x = (totalScale w:ℤ)*y+intercept w := by
  induction w generalizing x with
  | nil => change x=y at f; subst y; simp [totalGain,totalScale,intercept]
  | cons i w ih =>
    obtain ⟨z,step,tail⟩ := f
    have eq := (reduced_row hx step.2.1).mp step
    have ci := congrArg (fun n : ℕ => (n:ℤ)) eq
    push_cast at ci
    have cx : ((8*x-3:ℕ):ℤ)=8*(x:ℤ)-3 := by omega
    have hz := step.2.1
    have cz : ((3*z-1:ℕ):ℤ)=3*(z:ℤ)-1 := by omega
    rw [cx,cz] at ci
    have more := ih hz tail
    change ((gain i * totalGain w:ℕ):ℤ)*x =
      ((scale i * totalScale w:ℕ):ℤ)*y + ((totalGain w : ℤ)*(3*2^(i/2)-3^((i+1)/2)) +
        (scale i : ℤ)*intercept w)
    unfold scale gain
    push_cast
    rw [pow_add,pow_succ 3]
    norm_num
    linear_combination -(totalGain w:ℤ)*ci + (3^((i+1)/2)*3)*more

private theorem split_large (D : ℕ) (u : List ℕ) :
    (∀ i ∈ u, i < 2 * D) ∨ ∃ (w : List ℕ) (i : ℕ) (t : List ℕ),
      (u = w ++ (i :: t)) ∧ (2 * D ≤ i) ∧ (∀ j ∈ w, j < 2 * D) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    by_cases hi : i<2*D
    · rcases ih with all | ⟨w,j,t,rfl,hj,small⟩
      · exact Or.inl (by simpa using And.intro hi all)
      · exact Or.inr ⟨i::w,j,t,rfl,hj,by simpa using And.intro hi small⟩
    · exact Or.inr ⟨[],i,u,rfl,by omega,by simp⟩

private theorem first_omitted {D s y : ℕ} (hy : 0<y) (h : HasPast s y) :
    (∃ w ∈ words D s, ends w y) ∨ ∃ k < s, ∃ w ∈ words D k, omitted D w y := by
  obtain ⟨v,len,x,hx,f⟩ := h
  rcases split_large D v.reverse with legal | ⟨w,i,t,decomp,big,small⟩
  · exact Or.inl ⟨v.reverse,mem_words.mpr ⟨by simpa using len,legal⟩,x,hx,by simpa using f⟩
  · have e : v=t.reverse++[i]++w.reverse := by
      have := congrArg List.reverse decomp
      simpa [List.append_assoc] using this
    rw [e] at f
    obtain ⟨z,edge,tail⟩ := (append_word _ _ _ _).mp f
    obtain ⟨u,_,z',hi,rfl⟩ := (append_word _ _ _ _).mp edge
    have dvd : 2^D ∣ 3*z'-1 :=
      (pow_dvd_pow 2 (by have := (index_valuations hi).1; omega :
        D≤padicValNat 2 (3*z'-1))).trans pow_padicValNat_dvd
    obtain ⟨k,ek⟩ := dvd
    have id := affine hi.2.1 hy tail
    have eq : 3*(z':ℤ)-1 = 2^D*(k:ℤ) := by
      have zz := hi.2.1
      have cz : ((3*z'-1:ℕ):ℤ)=3*(z':ℤ)-1 := by omega
      rw [← cz]; exact_mod_cast ek
    refine Or.inr ⟨w.length,by simp [e] at len; omega,w,mem_words.mpr ⟨rfl,small⟩,?_⟩
    refine ⟨(k:ℤ),?_⟩
    linear_combination (totalGain w.reverse:ℤ)*eq - 3*id

def boundedEnds (D s y : ℕ) : Prop := ∃ w ∈ words D s, ends w y

noncomputable def truncatedCount (D s a n : ℕ) : ℕ :=
  count (boundedEnds D s) a n

private theorem trunc_sum (D s a n : ℕ) :
    truncatedCount D s a n = ∑ w ∈ words D s, count (ends w) a n := by
  classical
  let I := Finset.Ioc a (a+n)
  have e : I.filter (boundedEnds D s) =
      (words D s).biUnion (fun w => I.filter (ends w)) := by
    ext y; simp [boundedEnds]; aesop
  change (I.filter _).card = _
  rw [e,Finset.card_biUnion]
  · rfl
  · intro w hw v hv neq
    rw [Function.onFun,Finset.disjoint_left]
    intro y h g
    obtain ⟨x,_,f⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨z,_,f'⟩ := (Finset.mem_filter.mp g).2
    exact neq (unique_back_labels ((mem_words.mp hw).1.trans (mem_words.mp hv).1.symm) f f')

theorem truncated_approx (D s a n : ℕ) :
    |(truncatedCount D s a n : ℝ) - n*(rowSum D)^s| ≤ (words D s).card := by
  rw [trunc_sum,Nat.cast_sum,← sum_weights,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ w ∈ words D s, |(count (ends w) a n:ℝ)-n*mass w| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _w ∈ words D s, (1:ℝ) := Finset.sum_le_sum (fun _ _ => ends_approx ..)
    _ = _ := by simp

private theorem omission_card_bound (D s a n : ℕ) :
    count (HasPast s) a n ≤ truncatedCount D s a n +
        ∑ k ∈ Finset.range s, ∑ w ∈ words D k, count (omitted D w) a n := by
  classical
  let I := Finset.Ioc a (a+n)
  let A := I.filter (boundedEnds D s)
  let U := (Finset.range s).biUnion (fun k => (words D k).biUnion (fun w => I.filter (omitted D w)))
  have sub : I.filter (HasPast s) ⊆ A ∪ U := by
    intro y h
    obtain ⟨mem,f⟩ := Finset.mem_filter.mp h
    rcases first_omitted (D:=D) (by have := (Finset.mem_Ioc.mp mem).1; omega) f with h | ⟨k,hk,w,hw,om⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr hk,
        Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_filter.mpr ⟨mem,om⟩⟩⟩)
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  have eu : U.card ≤ ∑ k ∈ Finset.range s, ∑ w ∈ words D k, (I.filter (omitted D w)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ =>
      Finset.card_biUnion_le (s:=words D k) (t:=fun w => I.filter (omitted D w)))
  exact Nat.add_le_add_left eu _

theorem trunc_le (D s a n : ℕ) : truncatedCount D s a n ≤ count (HasPast s) a n := by
  classical
  unfold truncatedCount count
  apply Finset.card_le_card
  intro y hy
  obtain ⟨mem,w,hw,x,hx,f⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨mem,w.reverse,by simpa using (mem_words.mp hw).1,x,hx,f⟩

private theorem sum_omission_le (D k a n : ℕ) :
    ∑ w ∈ words D k, (count (omitted D w) a n : ℝ) ≤
      n*(1/2:ℝ)^D*(rowSum D)^k + (words D k).card := by
  have h (w : List ℕ) : (count (omitted D w) a n : ℝ) ≤ n*(1/2:ℝ)^D*mass w + 1 := by
    have := (abs_le.mp (omission_approx D w a n)).2
    nlinarith only [this]
  calc
    _ ≤ ∑ w ∈ words D k, (n*(1/2:ℝ)^D*mass w+1) := Finset.sum_le_sum (fun w _ => h w)
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_weights]; simp

private noncomputable def errorCount (D s : ℕ) : ℝ :=
  (words D s).card + ∑ k ∈ Finset.range s, ((words D k).card:ℝ)

/-- A uniform bound for endpoints omitted when all labels are restricted to i<2D. -/
theorem backward_truncation_bound (D s a n : ℕ) :
    (count (HasPast s) a n:ℝ) - truncatedCount D s a n ≤
      (n:ℝ)*s*(1/2:ℝ)^D + ∑ k ∈ Finset.range s, ((words D k).card:ℝ) := by
  have gross : (count (HasPast s) a n:ℝ) ≤ (truncatedCount D s a n:ℝ) +
      ∑ k ∈ Finset.range s, ∑ w ∈ words D k, (count (omitted D w) a n:ℝ) := by
    exact_mod_cast omission_card_bound D s a n
  have unit (k : ℕ) : (rowSum D)^k ≤ 1 := by
    apply pow_le_one₀
    · unfold rowSum; positivity
    · rw [row_sum_value]
      have h : 0 ≤ (1/2:ℝ)^D := by positivity
      linarith only [h]
  have each (k : ℕ) : ∑ w ∈ words D k, (count (omitted D w) a n:ℝ) ≤
      n*(1/2:ℝ)^D + (words D k).card :=
    (sum_omission_le D k a n).trans (by
      apply add_le_add_left
      simpa using mul_le_mul_of_nonneg_left (unit k) (by positivity : 0≤(n:ℝ)*(1/2:ℝ)^D))
  have rest := Finset.sum_le_sum (s:=Finset.range s) (fun k _ => each k)
  rw [Finset.sum_add_distrib] at rest
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at rest
  nlinarith only [gross,rest]

private theorem sandwich (D s a n : ℕ) :
    n*(rowSum D)^s - errorCount D s ≤ (count (HasPast s) a n:ℝ) ∧
    (count (HasPast s) a n:ℝ) ≤ n*((rowSum D)^s + s*(1/2:ℝ)^D) + errorCount D s := by
  have hcore := abs_le.mp (truncated_approx D s a n)
  have floor : (truncatedCount D s a n : ℝ) ≤ (count (HasPast s) a n : ℝ) := by
    exact_mod_cast trunc_le D s a n
  have missing := backward_truncation_bound D s a n
  unfold errorCount
  have nn : 0 ≤ ∑ k ∈ Finset.range s, ((words D k).card:ℝ) := by positivity
  constructor <;> nlinarith only [hcore.1,hcore.2,floor,missing,nn]

/-- Uniform natural density of positive endpoints having at least s predecessor steps.
The quantifiers permit the shift of the counting interval to depend on its width. -/
theorem uniform_backward_density (s : ℕ) {ε : ℝ} (he : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ,
      |(count (HasPast s) a n : ℝ)/(n:ℝ) - (1/2:ℝ)^s| < ε := by
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)
  have rows : Tendsto rowSum atTop (𝓝 (1/2:ℝ)) := by
    rw [show rowSum = (fun D => (1-(1/2:ℝ)^D)/2) by funext D; exact row_sum_value D]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ)) |>.sub geom).div_const 2
  have massClose := (Metric.tendsto_nhds.mp (rows.pow s)) (ε/3) (by linarith)
  have tailClose := ((geom.const_mul (s:ℝ)).eventually (gt_mem_nhds
    (by simpa using (show 0<ε/3 by linarith) : (s:ℝ)*0 < ε/3)))
  obtain ⟨D,hm,ht⟩ := (massClose.and tailClose).exists
  change dist ((rowSum D)^s) ((1/2:ℝ)^s) < ε/3 at hm
  rw [Real.dist_eq,abs_lt] at hm
  change (s:ℝ)*(1/2:ℝ)^D < ε/3 at ht
  have bound := (tendsto_const_div_atTop_nhds_zero_nat (errorCount D s)).eventually
    (gt_mem_nhds (show 0<ε/3 by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (bound.and (eventually_ge_atTop 1))
  refine ⟨N,fun n hn a => ?_⟩
  obtain ⟨small,pos⟩ := hN n hn
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨lo,hi⟩ := sandwich D s a n
  have low : (rowSum D)^s-errorCount D s/n ≤ (count (HasPast s) a n:ℝ)/n := by
    rw [le_div_iff₀ npos,sub_mul,div_mul_cancel₀ _ npos.ne']; simpa [mul_comm] using lo
  have high : (count (HasPast s) a n:ℝ)/n ≤ (rowSum D)^s + s*(1/2:ℝ)^D + errorCount D s/n := by
    rw [div_le_iff₀ npos,add_mul,div_mul_cancel₀ _ npos.ne']; simpa [mul_comm] using hi
  change errorCount D s/n < ε/3 at small
  rw [abs_lt]
  constructor <;> linarith only [hm.1,hm.2,ht,small,low,high]

end BackwardDensity

namespace BackwardDensity

theorem words_card (D s : ℕ) : (words D s).card = (2*D)^s := by
  induction s with
  | zero => simp [words]
  | succ s ih =>
    rw [words, Finset.card_image_of_injective _ (fun a b h =>
      Prod.ext (List.cons.inj h).1 (List.cons.inj h).2), Finset.card_product,
      Finset.card_range,ih,pow_succ']

private theorem row_bounds (D s : ℕ) :
    0 ≤ (1/2:ℝ)^s-(rowSum D)^s ∧
      (1/2:ℝ)^s-(rowSum D)^s ≤ s*(1/2:ℝ)^D := by
  have hq : 0 ≤ (1/2:ℝ)^D := by positivity
  have ha : 0 ≤ rowSum D := by unfold rowSum; positivity
  have hb : rowSum D ≤ 1/2 := by rw [row_sum_value]; linarith only [hq]
  have hp : (rowSum D)^s ≤ (1/2:ℝ)^s := pow_le_pow_left₀ ha hb _
  have e := abs_pow_sub_pow_le (1/2:ℝ) (rowSum D) s
  rw [abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hb),
    abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),abs_of_nonneg ha,max_eq_left hb] at e
  have bounded : (1/2:ℝ)^(s-1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have nonneg : 0≤((1/2:ℝ)-rowSum D)*s := mul_nonneg (sub_nonneg.mpr hb) (by positivity)
  have small : (1/2:ℝ)-rowSum D ≤ (1/2:ℝ)^D := by rw [row_sum_value]; linarith only [hq]
  refine ⟨sub_nonneg.mpr hp,e.trans ?_⟩
  calc
    _ ≤ ((1/2:ℝ)-rowSum D)*s := by simpa using mul_le_mul_of_nonneg_left bounded nonneg
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right small (by positivity : 0≤(s:ℝ))

/-- Finite cutoff estimate before optimizing the label bound. -/
theorem backward_discrepancy_cutoff (D s a n : ℕ) :
    |(count (HasPast s) a n:ℝ) - n*(1/2:ℝ)^s| ≤
      (n:ℝ)*s*(1/2:ℝ)^D + ∑ k ∈ Finset.range (s+1), (2*(D:ℝ))^k := by
  obtain ⟨sad,mass⟩ := row_bounds D s
  have down := mul_le_mul_of_nonneg_left mass (by positivity : 0≤(n:ℝ))
  have up := mul_nonneg (by positivity : 0≤(n:ℝ)) sad
  have core := abs_le.mp (truncated_approx D s a n)
  have missing := backward_truncation_bound D s a n
  have trunc : (truncatedCount D s a n:ℝ) ≤ (count (HasPast s) a n:ℝ) := by
    exact_mod_cast trunc_le D s a n
  have nn : 0≤∑ k ∈ Finset.range s, (2*(D:ℝ))^k := by positivity
  simp only [words_card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] at core missing
  rw [Finset.sum_range_succ,abs_le]
  constructor <;> nlinarith only [down,up,core.1,core.2,missing,trunc,nn]

private theorem geom (β : ℝ) (hβ : 2≤β) (s : ℕ) :
    ∑ k ∈ Finset.range (s+1), β^k ≤ 2*β^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hp : 0≤β := by linarith
    have hg := mul_le_mul_of_nonneg_left hβ (pow_nonneg hp s)
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [hg,ih]

/-- The error in the number of s-step endpoints is bounded by a polynomial
of degree s in the binary logarithm of the interval width, uniformly in its shift. -/
theorem backward_discrepancy_log (s a n : ℕ) :
    |(count (HasPast s) a n:ℝ) - n*(1/2:ℝ)^s| ≤
      s + 2*(2*(max 1 (Nat.clog 2 n):ℕ):ℝ)^s := by
  let D := max 1 (Nat.clog 2 n)
  have hn := (Nat.le_pow_clog (by decide : 1<2) n).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right 1 (Nat.clog 2 n)))
  have width : (n:ℝ) ≤ 2^D := by exact_mod_cast hn
  have ratio : (n:ℝ)*(1/2:ℝ)^D ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]
    exact width
  have high := mul_le_mul_of_nonneg_right ratio (by positivity : 0≤(s:ℝ))
  have dpos : 1≤D := le_max_left ..
  have sum := geom (2*(D:ℝ)) (by exact_mod_cast (show 2≤2*D by omega)) s
  refine (backward_discrepancy_cutoff D s a n).trans ?_
  change _ ≤ (s:ℝ)+2*(2*(D:ℝ))^s
  nlinarith only [sum,high]

end BackwardDensity

namespace Joint

open PartialBijection

def Center (v w : List ℕ) (y : ℕ) : Prop :=
  (∃ x : ℕ, 0<x ∧ Follows v x y) ∧ (∃ z : ℕ, 0<z ∧ Follows w y z)

private theorem append_walk (v w : List ℕ) (x z : ℕ) :
    Follows (v++w) x z ↔ ∃ y, Follows v x y ∧ Follows w y z := by
  induction v generalizing x with
  | nil => simp [Follows]
  | cons i v ih =>
    constructor
    · rintro ⟨b,hb,endb⟩
      obtain ⟨y,vy,wy⟩ := (ih b).mp endb
      exact ⟨y,⟨b,hb,vy⟩,wy⟩
    · rintro ⟨y,⟨b,hb,vy⟩,wy⟩
      exact ⟨b,hb,(ih b).mpr ⟨y,vy,wy⟩⟩

private theorem future_unique {v w : List ℕ} (len : v.length=w.length) {x y z : ℕ}
    (hv : Follows v x y) (hw : Follows w x z) : v=w := by
  induction v generalizing w x with
  | nil => simpa using len.symm
  | cons i v ih =>
    cases w with
    | nil => simp at len
    | cons j w =>
      obtain ⟨a,h,vr⟩ := hv
      obtain ⟨b,k,wr⟩ := hw
      obtain ⟨rfl,rfl⟩ := outgoing_unique h k
      exact congrArg (List.cons i) (ih (by simpa using len) vr wr)

private theorem reverse_unique {v w : List ℕ} (len : v.length=w.length) {x y z : ℕ}
    (hv : Follows v.reverse x y) (hw : Follows w.reverse z y) : v=w := by
  induction v generalizing w y with
  | nil => simpa using len.symm
  | cons i v ih =>
    cases w with
    | nil => simp at len
    | cons j w =>
      rw [List.reverse_cons,append_walk] at hv hw
      obtain ⟨a,va,b,h,rfl⟩ := hv
      obtain ⟨e,we,f,k,eq⟩ := hw
      change f=b at eq
      subst f
      obtain ⟨rfl,rfl⟩ := incoming_unique h k
      exact congrArg (List.cons i) (ih (by simpa using len) va we)

theorem center_unique {v v' w w' : List ℕ} {x : ℕ} (pv : v.length=v'.length)
    (fw : w.length=w'.length) (h : Center v w x) (h' : Center v' w' x) : v=v' ∧ w=w' := by
  obtain ⟨⟨a,_,p⟩,⟨b,_,f⟩⟩ := h
  obtain ⟨⟨a',_,p'⟩,⟨b',_,f'⟩⟩ := h'
  have rev : v.reverse=v'.reverse := reverse_unique (by simpa using pv)
    (by simpa using p : Follows v.reverse.reverse a x) (by simpa using p' : Follows v'.reverse.reverse a' x)
  exact ⟨by simpa using congrArg List.reverse rev,future_unique fw f f'⟩

noncomputable def centerCount (V W : Finset (List ℕ)) (a N : ℕ) := by
  classical
  exact ((Finset.Ioc a (a+N)).filter (fun x => ∃ v∈V, ∃ w∈W, Center v w x)).card

open Classical in
theorem finite_pair_count (V W : Finset (List ℕ)) (s t a N : ℕ)
    (hs : ∀ v∈V, v.length=s) (ht : ∀ w∈W, w.length=t) :
    centerCount V W a N = ∑ p ∈ V×ˢW, ((Finset.Ioc a (a+N)).filter (Center p.1 p.2)).card := by
  classical
  let I := Finset.Ioc a (a+N)
  let C := fun p : List ℕ × List ℕ => I.filter (Center p.1 p.2)
  have eq : I.filter (fun x => ∃ v∈V, ∃ w∈W, Center v w x) = (V×ˢW).biUnion C := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_biUnion,Finset.mem_product,C]
    constructor
    · rintro ⟨xm,v,vm,w,wm,h⟩; exact ⟨(v,w),⟨vm,wm⟩,xm,h⟩
    · rintro ⟨⟨v,w⟩,⟨vm,wm⟩,xm,h⟩; exact ⟨xm,v,vm,w,wm,h⟩
  change (I.filter _).card = _
  rw [eq]
  apply Finset.card_biUnion
  intro p hp q hq ne
  apply Finset.disjoint_left.mpr
  intro x xp xq
  have pV := Finset.mem_product.mp hp
  have qV := Finset.mem_product.mp hq
  have pair := center_unique ((hs p.1 pV.1).trans (hs q.1 qV.1).symm)
    ((ht p.2 pV.2).trans (ht q.2 qV.2).symm)
    (Finset.mem_filter.mp xp).2 (Finset.mem_filter.mp xq).2
  exact ne (Prod.ext pair.1 pair.2)

end Joint

namespace Joint

open Filter
open scoped Topology

/-- The shared truncated alphabet used by the backward and forward counts. -/
abbrev words := BackwardDensity.words

theorem mem_words {D n : ℕ} {w : List ℕ} :
    w∈words D n ↔ w.length=n ∧ ∀ i∈w, i<2*D :=
  BackwardDensity.mem_words

private theorem sum_words (D n : ℕ) (g : ℕ → ℝ) (f : List ℕ → ℝ) (h0 : f [] = 1)
    (hm : ∀ i v, f (i::v)=g i*f v) :
    ∑ w ∈ words D n, f w = (∑ i ∈ Finset.range (2*D),g i)^n := by
  induction n with
  | zero => simp [words,BackwardDensity.words,h0]
  | succ n ih =>
    change (∑ w ∈ BackwardDensity.words D (n+1), f w) = _
    rw [BackwardDensity.words, Finset.sum_image, Finset.sum_product]
    · simp_rw [hm,← Finset.mul_sum,ih]
      rw [← Finset.sum_mul,pow_succ']
    · rintro ⟨i,w⟩ _ ⟨j,v⟩ _ eq
      simpa using eq

private theorem scale_sum (D : ℕ) :
    (∑ i ∈ Finset.range (2*D), 1/(scale i:ℝ)) = (2/3:ℝ)*(1-(1/3:ℝ)^D) := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    have he : scale (2*D)=3^(D+1) := by unfold scale; rw [show (2*D+1)/2=D by omega]
    have ho : scale (2*D+1)=3^(D+2) := by unfold scale; rw [show (2*D+1+1)/2=D+1 by omega]
    rw [he,ho]
    push_cast
    rw [pow_add (3:ℝ) D 2,pow_succ (3:ℝ),pow_succ (1/3:ℝ)]
    simp only [div_pow,one_pow]
    field_simp
    ring

/-- Sum of the individual endpoint residue densities over bounded past words. -/
theorem past_mass (D n : ℕ) :
    (∑ w ∈ words D n, 1/(totalGain w:ℝ)) = ((1-(1/2:ℝ)^D)/2)^n := by
  simpa only [words,BackwardDensity.mass,BackwardDensity.row_sum_value,one_div] using
    BackwardDensity.sum_weights D n

/-- Sum of the individual starting residue densities over bounded future words. -/
theorem future_mass (D n : ℕ) :
    (∑ w ∈ words D n, 1/(totalScale w:ℝ)) = ((2/3:ℝ)*(1-(1/3:ℝ)^D))^n := by
  rw [← scale_sum D]
  apply sum_words
  · simp [totalScale]
  · intro i v
    simp [totalScale,one_div,mul_comm]

theorem past_mass_limit (n : ℕ) :
    Tendsto (fun D => ∑ w ∈ words D n, 1/(totalGain w:ℝ)) atTop (𝓝 ((1/2:ℝ)^n)) := by
  simp_rw [past_mass]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub h).div_const 2).pow n

theorem future_mass_limit (n : ℕ) :
    Tendsto (fun D => ∑ w ∈ words D n, 1/(totalScale w:ℝ)) atTop (𝓝 ((2/3:ℝ)^n)) := by
  simp_rw [future_mass]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)<1)
  simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub h).const_mul (2/3)).pow n

/-- The separate past and future weights factor exactly at every finite alphabet truncation. -/
theorem joint_mass (D m n : ℕ) :
    (∑ w ∈ words D m, ∑ v ∈ words D n, 1/((totalGain w:ℝ)*(totalScale v:ℝ))) =
      ((1-(1/2:ℝ)^D)/2)^m * ((2/3:ℝ)*(1-(1/3:ℝ)^D))^n := by
  rw [← past_mass D m,← future_mass D n,Finset.sum_mul]
  simp_rw [Finset.mul_sum, one_div_mul_one_div]

theorem joint_mass_limit (m n : ℕ) :
    Tendsto (fun D => ∑ w ∈ words D m, ∑ v ∈ words D n, 1/((totalGain w:ℝ)*(totalScale v:ℝ)))
      atTop (𝓝 ((1/2:ℝ)^m*(2/3:ℝ)^n)) := by
  simp_rw [joint_mass]
  simpa only [past_mass,future_mass] using (past_mass_limit m).mul (future_mass_limit n)

end Joint

namespace Joint

open BackwardDensity

/-- The absolute error in the joint count for finite, fixed-length alphabets is at
most one per pair of words, uniformly in the position and length of the interval. -/
theorem finite_pair_discrepancy (V W : Finset (List ℕ)) (s t a N : ℕ)
    (hs : ∀ v∈V, v.length=s) (ht : ∀ w∈W, w.length=t) :
    |(centerCount V W a N:ℝ) - (N:ℝ) *
      (∑ v ∈ V, 1/(totalGain v:ℝ)) * (∑ w ∈ W, 1/(totalScale w:ℝ))| ≤ V.card*W.card := by
  classical
  let C := fun p : List ℕ × List ℕ => (count (Center p.1 p.2) a N:ℝ)
  let E := fun p : List ℕ × List ℕ => (N:ℝ) / (totalGain p.1 * totalScale p.2:ℝ)
  have bound (p : List ℕ × List ℕ) : |C p - E p| ≤ 1 := by
    obtain ⟨r,hr,h⟩ := TwoSided.past_future_class p.1 p.2
    have q := count_approx (P := Center p.1 p.2) (by omega : 0<totalGain p.1*totalScale p.2) h a N
    simpa [C,E] using q
  have EQ : (∑ p ∈ V×ˢW, E p) = (N:ℝ)*(∑ v ∈ V, 1/(totalGain v:ℝ))*(∑ w ∈ W, 1/(totalScale w:ℝ)) := by
    rw [Finset.sum_product,mul_assoc,Finset.sum_mul]
    simp only [Finset.mul_sum,E]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro w _
    ring
  have COUNT : (centerCount V W a N : ℝ) = ∑ p ∈ V×ˢW, C p := by
    rw [finite_pair_count V W s t a N hs ht, Nat.cast_sum]
    rfl
  rw [COUNT,← EQ,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun p _ => bound p)).trans_eq (by simp))

end Joint

namespace Joint

open Filter BackwardDensity
open scoped Topology

def UniformDensity (P : ℕ → Prop) (p : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, |(count P a N:ℝ)/N-p|<ε

end Joint

namespace Joint

open Filter BackwardDensity
open scoped Topology

def HasFuture (t x : ℕ) : Prop :=
  ∃ w : List ℕ, w.length=t ∧ ∃ y : ℕ, 0<y ∧ Follows w x y

def earlier (V : Finset (List ℕ)) (x : ℕ) : Prop :=
  ∃ v ∈ V, ∃ y : ℕ, 0<y ∧ Follows v y x

def later (W : Finset (List ℕ)) (x : ℕ) : Prop :=
  ∃ w ∈ W, ∃ y : ℕ, 0<y ∧ Follows w x y

theorem joint_count (V W : Finset (List ℕ)) (a N : ℕ) :
    count (fun x => earlier V x ∧ later W x) a N = centerCount V W a N := by
  classical
  unfold count centerCount
  congr 1
  ext x
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨v,vm,vh⟩,⟨w,wm,wh⟩⟩; exact ⟨v,vm,w,wm,vh,wh⟩
  · rintro ⟨v,vm,w,wm,vh,wh⟩; exact ⟨⟨v,vm,vh⟩,⟨w,wm,wh⟩⟩

private theorem pos_end {v : List ℕ} {x y : ℕ} (f : Follows v x y) (hx : 0<x) : 0<y := by
  induction v generalizing x with
  | nil => change x=y at f; omega
  | cons i w ih => obtain ⟨z,m,tail⟩ := f; exact ih tail m.2.1

theorem future_count (a N t : ℕ) : count (HasFuture t) a N = mappedCount a N t := by
  classical
  unfold count mappedCount
  apply Finset.card_bij' (fun x _ => x-(a+1)) (fun q _ => a+q+1)
  · intro x hx
    obtain ⟨xm,w,hw,y,_,walk⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp xm
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),w,y,hw,by simpa [show a+(x-(a+1))+1=x by omega] using walk⟩
  · intro q hq
    obtain ⟨qm,w,y,hw,walk⟩ := Finset.mem_filter.mp hq
    have := Finset.mem_range.mp qm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,w,hw,y,pos_end walk (by omega),walk⟩
  · intro x hx
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1; omega
  · intros; omega

end Joint

namespace Joint

open OMA.S_oeis_a309791 BackwardDensity

private def dropped (D : ℕ) (w : List ℕ) (x : ℕ) : Prop :=
  ∃ z, Follows w x z ∧ 3^D ∣ (8*z-3)

private theorem first_large {x y : ℕ} (D : ℕ) {w : List ℕ} (hf : Follows w x y) :
    w∈words D w.length ∨
    ∃ v, v.length<w.length ∧ v∈words D v.length ∧ dropped D v x := by
  induction w generalizing x with
  | nil => exact Or.inl (mem_words.mpr ⟨rfl,by simp⟩)
  | cons i w ih =>
    obtain ⟨z,edge,tail⟩ := hf
    by_cases small : i<2*D
    · rcases ih tail with clean|⟨v,len,vm,u,pre,div⟩
      · exact Or.inl (mem_words.mpr ⟨rfl,by simpa using And.intro small (mem_words.mp clean).2⟩)
      · exact Or.inr ⟨i::v,by simpa using len,mem_words.mpr
          ⟨rfl,by simpa using And.intro small (mem_words.mp vm).2⟩,u,⟨z,edge,pre⟩,div⟩
    · have hv := (PartialBijection.index_valuations edge).2
      have div : 3^D ∣ 8*x-3 := (pow_dvd_pow 3 (by omega : D≤padicValNat 3 (8*x-3))).trans
        pow_padicValNat_dvd
      exact Or.inr ⟨[],by simp,mem_words.mpr ⟨rfl,by simp⟩,x,rfl,div⟩

private theorem coefficient_powers (w : List ℕ) :
    ∃ a b : ℕ, totalGain w=2^a ∧ totalScale w=3^b := by
  induction w with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons i w ih =>
    obtain ⟨a,b,g,s⟩ := ih
    exact ⟨i/2+3+a,(i+1)/2+1+b,by change 2^(i/2+3)*totalGain w=_; rw [g,←pow_add],
      by change 3^((i+1)/2+1)*totalScale w=_; rw [s,←pow_add]⟩

private theorem dropped_count (D : ℕ) (w : List ℕ) (a N : ℕ) :
    (count (dropped D w) a N:ℝ) ≤ N*(1/(totalScale w:ℝ))*(1/3:ℝ)^D+1 := by
  classical
  let M := totalScale w * 3^D
  obtain ⟨g,b,hg,hb⟩ := coefficient_powers w
  have mp : 0<M := by dsimp [M]; rw [hb]; positivity
  have mc : M.Coprime (totalGain w) := by
    dsimp [M]; rw [hg,hb,←pow_add]
    exact ((by decide : (3:ℕ).Coprime 2).pow_left _).pow_right _
  have me : M.Coprime 8 := by
    dsimp [M]; rw [hb,←pow_add]
    exact (by decide : (3:ℕ).Coprime 8).pow_left _
  have congruent (x : ℕ) (h : dropped D w x) :
      totalGain w*(8*x-3) ≡ totalLoss w [MOD M] := by
    obtain ⟨z,hf,k,hk⟩ := h
    rw [word_identity hf,hk]
    have zero : totalScale w*(3^D*k) ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr
      ⟨k,by dsimp [M]; ring⟩
    simpa using zero.add_right (totalLoss w)
  by_cases ex : ∃ r, 0<r ∧ dropped D w r
  · obtain ⟨r,hr,good⟩ := ex
    have sup : count (dropped D w) a N ≤ count (fun x => x ≡ r [MOD M]) a N := by
      unfold count
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      obtain ⟨mem,dx⟩ := hx
      have xpos := (Finset.mem_Ioc.mp mem).1
      have eq := (Nat.ModEq.cancel_left_of_coprime mc ((congruent x dx).trans (congruent r good).symm)).add_right 3
      rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at eq
      exact ⟨mem,Nat.ModEq.cancel_left_of_coprime me eq⟩
    have ap := (abs_le.mp (count_approx mp (r:=r) (fun _ _ => Iff.rfl) a N)).2
    have scal : (N:ℝ)/M = N*(1/(totalScale w:ℝ))*(1/3:ℝ)^D := by
      dsimp [M]; push_cast; rw [div_pow]; ring
    rw [scal] at ap
    linarith [show (count (dropped D w) a N:ℝ)≤count (fun x => x ≡ r [MOD M]) a N by exact_mod_cast sup]
  · have empty : (Finset.Ioc a (a+N)).filter (dropped D w)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨mem,d⟩ := Finset.mem_filter.mp hx
      have := (Finset.mem_Ioc.mp mem).1
      exact ex ⟨x,by omega,d⟩
    simp only [count,empty,Finset.card_empty,Nat.cast_zero]
    positivity

private theorem prefix_total (D k a N : ℕ) :
    ∑ w ∈ words D k, (count (dropped D w) a N:ℝ) ≤ N*(1/3:ℝ)^D + (words D k).card := by
  have each (w : List ℕ) : (count (dropped D w) a N:ℝ) ≤
      (N*(1/3:ℝ)^D)*(1/(totalScale w:ℝ)) + 1 := by linarith only [dropped_count D w a N]
  calc
    _ ≤ ∑ w ∈ words D k, ((N*(1/3:ℝ)^D)*(1/(totalScale w:ℝ))+1) :=
      Finset.sum_le_sum (fun w _ => each w)
    _ = (N*(1/3:ℝ)^D)*((2/3:ℝ)*(1-(1/3:ℝ)^D))^k + (words D k).card := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,future_mass]
      simp
    _ ≤ _ := by
      have hq : (1/3:ℝ)^D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have l : 0 ≤ (1/3:ℝ)^D := by positivity
      apply add_le_add_left
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))

/-- Extra starting values admitted by unrestricted forward words: the first skipped map
must begin on a single additional ternary divisibility class after a bounded prefix. -/
theorem forward_omissions (D t a N : ℕ) :
    (count (fun x => HasFuture t x ∧ ¬later (words D t) x) a N:ℝ) ≤
        t*N*(1/3:ℝ)^D + ∑ k ∈ Finset.range t, ((words D k).card:ℝ) := by
  classical
  let I := Finset.Ioc a (a+N)
  let U := (Finset.range t).biUnion (fun k => (words D k).biUnion (fun w => I.filter (dropped D w)))
  have sub : I.filter (fun x => HasFuture t x ∧ ¬later (words D t) x) ⊆ U := by
    intro x hx
    obtain ⟨mem,⟨w,rfl,z,hz,walk⟩,no⟩ := Finset.mem_filter.mp hx
    rcases first_large D walk with hw|⟨v,len,inV,hv⟩
    · exact (no ⟨w,hw,z,hz,walk⟩).elim
    · exact Finset.mem_biUnion.mpr ⟨v.length,Finset.mem_range.mpr len,
        Finset.mem_biUnion.mpr ⟨v,inV,Finset.mem_filter.mpr ⟨mem,hv⟩⟩⟩
  have card : U.card ≤ ∑ k ∈ Finset.range t, ∑ w ∈ words D k, count (dropped D w) a N :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun k _ =>
      Finset.card_biUnion_le (s:=words D k) (t:=fun w => I.filter (dropped D w))))
  have total := (Finset.card_le_card sub).trans card
  have bound := Finset.sum_le_sum (s:=Finset.range t) (fun k _ => prefix_total D k a N)
  rw [Finset.sum_add_distrib] at bound
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  apply le_trans _ (bound.trans_eq (by ring))
  have casted := (Nat.cast_le (α:=ℝ)).mpr total
  push_cast at casted
  convert casted using 1
  unfold count
  congr 2
  ext x
  simp [I]

/-- Exact number of words contributing unit rounding errors. -/
theorem words_card (D t : ℕ) : (words D t).card=(2*D)^t := by
  induction t with
  | zero => simp [words,BackwardDensity.words]
  | succ t ih =>
    change (BackwardDensity.words D (t+1)).card=_
    rw [BackwardDensity.words, Finset.card_image_of_injective, Finset.card_product,Finset.card_range,pow_succ']
    · change 2*D * (words D t).card = _
      rw [ih]
    · rintro ⟨i,w⟩ ⟨j,v⟩ h
      simpa using h

private theorem truncated_forward (D t a N : ℕ) :
    |(count (later (words D t)) a N:ℝ)-N*((2/3:ℝ)*(1-(1/3:ℝ)^D))^t| ≤ (words D t).card := by
  classical
  have eq : count (later (words D t)) a N = centerCount {[]} (words D t) a N := by
    unfold count centerCount
    congr 1
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro mem
    have x0 := (Finset.mem_Ioc.mp mem).1
    have xp : 0<x := by omega
    simp [later,Center,Follows,xp]
  rw [eq]
  have approx := finite_pair_discrepancy {[]} (words D t) 0 t a N (by simp)
    (fun w hw => (mem_words.mp hw).1)
  rw [future_mass] at approx
  simpa [totalGain] using approx

private theorem trunc_split (D t a N : ℕ) :
    count (HasFuture t) a N = count (later (words D t)) a N +
      count (fun x => HasFuture t x ∧ ¬later (words D t) x) a N := by
  classical
  simp only [count,Finset.card_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have sub : later (words D t) x → HasFuture t x := by
    rintro ⟨w,h,z,hz,walk⟩
    exact ⟨w,(mem_words.mp h).1,z,hz,walk⟩
  by_cases k : HasFuture t x <;> by_cases j : later (words D t) x <;> simp_all

/-- Removing a tail of relative mass h changes a t-fold weight by at most th. -/
theorem weight_gap {q h : ℝ} (hq : 0≤q) (hq' : q≤1) (hh : 0≤h) (hh' : h≤1) (t : ℕ) :
    0 ≤ q^t-(q*(1-h))^t ∧ q^t-(q*(1-h))^t ≤ t*h := by
  have le := pow_le_one₀ (by linarith : 0≤1-h) (by linarith : 1-h≤1) (n := t)
  have sub := one_add_mul_le_pow (by linarith : -2≤-h) t
  rw [show 1+ -h=1-h by ring,mul_neg] at sub
  rw [mul_pow,show q^t - q^t*(1-h)^t = q^t*(1-(1-h)^t) by ring]
  refine ⟨mul_nonneg (pow_nonneg hq _) (by linarith),?_⟩
  exact (mul_le_of_le_one_left (by linarith) (pow_le_one₀ hq hq')).trans (by linarith)

/-- Uniform absolute discrepancy at any explicit finite cutoff D. -/
theorem forward_cutoff_discrepancy (D t a N : ℕ) :
    |(count (HasFuture t) a N:ℝ)-N*(2/3:ℝ)^t| ≤
      t*N*(1/3:ℝ)^D + ∑ k ∈ Finset.range (t+1), ((2*D:ℕ):ℝ)^k := by
  have diff := forward_omissions D t a N
  have trunc := abs_le.mp (truncated_forward D t a N)
  have eq := congrArg (fun b : ℕ => (b:ℝ)) (trunc_split D t a N)
  push_cast only [Nat.cast_add] at eq
  have missing : (0:ℝ) ≤ count (fun x => HasFuture t x ∧ ¬later (words D t) x) a N := by positivity
  have gap := weight_gap (by norm_num : (0:ℝ)≤2/3) (by norm_num) (by positivity : 0≤(1/3:ℝ)^D)
    (pow_le_one₀ (by norm_num) (by norm_num)) t
  have g0 := mul_nonneg (by positivity : (0:ℝ)≤N) gap.1
  have g1 := mul_le_mul_of_nonneg_left gap.2 (by positivity : (0:ℝ)≤N)
  simp only [words_card,Nat.cast_pow] at diff trunc
  rw [Finset.sum_range_succ,abs_le]
  have nonneg : 0≤∑ k ∈ Finset.range t, ((2*D:ℕ):ℝ)^k := by positivity
  constructor <;> linarith only [eq,missing,diff,trunc.1,trunc.2,g0,g1,nonneg]

/-- A logarithmic choice of cutoff makes the fixed-duration discrepancy polylogarithmic,
uniformly over the starting point of the interval. -/
theorem forward_polylog (t a N : ℕ) :
    |(count (HasFuture t) a N:ℝ)-N*(2/3:ℝ)^t| ≤
      t + (t+1:ℝ)*(2*(Nat.log 3 N+1):ℕ)^t := by
  let D := Nat.log 3 N+1
  have nle : N≤3^D := (Nat.lt_pow_succ_log_self (by decide : 1<3) N).le
  have tiny : (N:ℝ)*(1/3:ℝ)^D ≤ 1 := by
    rw [div_pow,one_pow,← div_eq_mul_one_div,div_le_one (by positivity)]
    exact_mod_cast nle
  have room : 1≤(2*D:ℕ) := by dsimp [D]; omega
  have errs : (∑ k ∈ Finset.range (t+1), ((2*D:ℕ):ℝ)^k) ≤ (t+1:ℝ)*((2*D:ℕ):ℝ)^t := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (t+1), ((2*D:ℕ):ℝ)^t :=
        Finset.sum_le_sum (fun k hk => pow_le_pow_right₀ (by exact_mod_cast room) (by simpa using Finset.mem_range.mp hk))
      _ = _ := by simp
  apply (forward_cutoff_discrepancy D t a N).trans
  have := mul_le_mul_of_nonneg_left tiny (by positivity : (0:ℝ)≤t)
  change _ ≤ (t:ℝ) + (t+1:ℝ)*((2*D:ℕ):ℝ)^t
  linarith only [this,errs]

end Joint

namespace Joint

open BackwardDensity

private theorem reverse_mem {D s : ℕ} {w : List ℕ} (h : w ∈ Joint.words D s) :
    w.reverse ∈ Joint.words D s := by
  obtain ⟨len,small⟩ := Joint.mem_words.mp h
  exact Joint.mem_words.mpr ⟨by simpa using len,fun i hi => small i (by simpa using hi)⟩

private theorem earlier_eq (D s x : ℕ) : earlier (Joint.words D s) x ↔ boundedEnds D s x := by
  constructor
  · rintro ⟨w,mem,z,hz,f⟩
    exact ⟨w.reverse,reverse_mem mem,z,hz,by simpa using f⟩
  · rintro ⟨w,mem,z,hz,f⟩
    exact ⟨w.reverse,reverse_mem mem,z,hz,f⟩

private theorem discarded (D s t a N : ℕ) :
    count (fun x => HasPast s x ∧ HasFuture t x) a N + truncatedCount D s a N ≤
      count (fun x => earlier (Joint.words D s) x ∧ later (Joint.words D t) x) a N +
      count (HasPast s) a N + count (fun x => HasFuture t x ∧ ¬later (Joint.words D t) x) a N := by
  classical
  simp only [truncatedCount,count,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have eq := earlier_eq D s x
  have sub : earlier (Joint.words D s) x → HasPast s x := by
    rintro ⟨w,hw,h⟩; exact ⟨w,(Joint.mem_words.mp hw).1,h⟩
  by_cases A : HasPast s x <;> by_cases B : HasFuture t x <;>
    by_cases C : earlier (Joint.words D s) x <;> by_cases E : later (Joint.words D t) x <;> simp_all

private theorem kept (D s t a N : ℕ) :
    count (fun x => earlier (Joint.words D s) x ∧ later (Joint.words D t) x) a N ≤
    count (fun x => HasPast s x ∧ HasFuture t x) a N := by
  classical
  unfold count
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  obtain ⟨mem,⟨v,hv,f⟩,w,hw,g⟩ := hx
  exact ⟨mem,⟨v,(Joint.mem_words.mp hv).1,f⟩,⟨w,(Joint.mem_words.mp hw).1,g⟩⟩

private theorem product_loss (a q : ℝ) (k : ℕ) (ha : 0≤a) (ha' : a≤1)
    (hq : 0≤q) (hq' : q≤1) :
    0≤a^k-(a*(1-q))^k ∧ a^k-(a*(1-q))^k ≤ k*q := by
  have bpos : 0≤a*(1-q) := mul_nonneg ha (by linarith)
  have ble : a*(1-q)≤a := mul_le_of_le_one_right ha (by linarith)
  have order := pow_le_pow_left₀ bpos ble k
  have e := abs_pow_sub_pow_le a (a*(1-q)) k
  rw [abs_of_nonneg (sub_nonneg.mpr order),abs_of_nonneg (sub_nonneg.mpr ble),
    abs_of_nonneg ha,abs_of_nonneg bpos,max_eq_left ble] at e
  have small : (a-a*(1-q)) ≤ q := by nlinarith only [mul_le_mul_of_nonneg_right ha' hq]
  have pos : 0 ≤ (a-a*(1-q))*k := mul_nonneg (sub_nonneg.mpr ble) (by positivity)
  refine ⟨sub_nonneg.mpr order,e.trans ?_⟩
  calc
    _ ≤ (a-a*(1-q))*k := by
      simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ ha ha' (n:=k-1)) pos
    _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right small (by positivity : 0≤(k:ℝ))

/-- Error for all labels, with a freely chosen cutoff D controlling the two omitted tails. -/
theorem joint_discrepancy_cutoff (D s t a N : ℕ) :
    |(count (fun x => HasPast s x ∧ HasFuture t x) a N:ℝ)-N*(1/2:ℝ)^s*(2/3:ℝ)^t| ≤
      (2*(D:ℝ))^(s+t) + (N:ℝ)*(s*(1/2:ℝ)^D+t*(1/3:ℝ)^D) +
      ∑ k ∈ Finset.range s, (2*(D:ℝ))^k + ∑ k ∈ Finset.range t, (2*(D:ℝ))^k := by
  let p := ((1-(1/2:ℝ)^D)/2)^s
  let q := ((2/3:ℝ)*(1-(1/3:ℝ)^D))^t
  let P := (1/2:ℝ)^s
  let Q := (2/3:ℝ)^t
  have Pgap : 0≤P-p ∧ P-p ≤ s*(1/2:ℝ)^D := by
    have h := product_loss (1/2) ((1/2:ℝ)^D) s (by norm_num) (by norm_num) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
    simpa [p,P,div_eq_mul_inv,mul_comm] using h
  have Qgap : 0≤Q-q ∧ Q-q ≤ t*(1/3:ℝ)^D :=
    product_loss (2/3) ((1/3:ℝ)^D) t (by norm_num) (by norm_num) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))
  have ppos : 0≤p := by
    dsimp only [p]
    exact pow_nonneg (by have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=D); linarith) _
  have punit : p≤1 := by have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=s); dsimp only [P] at Pgap; linarith only [Pgap.1,this]
  have Qpos : 0≤Q := by unfold Q; positivity
  have Qunit : Q≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  have diffPos : 0≤P*Q-p*q := by nlinarith only [mul_nonneg Pgap.1 Qpos,mul_nonneg Qgap.1 ppos]
  have diff : P*Q-p*q ≤ s*(1/2:ℝ)^D+t*(1/3:ℝ)^D := by
    nlinarith only [mul_le_mul_of_nonneg_left Qunit Pgap.1,
      mul_le_mul_of_nonneg_right punit Qgap.1,Pgap.2,Qgap.2]
  have K := finite_pair_discrepancy (Joint.words D s) (Joint.words D t) s t a N
    (fun _ hv => (Joint.mem_words.mp hv).1) (fun _ hw => (Joint.mem_words.mp hw).1)
  rw [← joint_count,past_mass,future_mass] at K
  change |_-N*p*q| ≤ _ at K
  have bias := mul_le_mul_of_nonneg_left diff (by positivity : 0≤(N:ℝ))
  have bpos := mul_nonneg (by positivity : 0≤(N:ℝ)) diffPos
  have cover := (Nat.cast_le (α:=ℝ)).mpr (discarded D s t a N)
  push_cast at cover
  have lower := (Nat.cast_le (α:=ℝ)).mpr (kept D s t a N)
  have past := backward_truncation_bound D s a N
  have future := forward_omissions D t a N
  have card (k : ℕ) : ((Joint.words D k).card:ℝ)=(2*(D:ℝ))^k := by exact_mod_cast words_card D k
  simp only [card] at K past future
  have sp : 0≤∑ k ∈ Finset.range s, (2*(D:ℝ))^k := by positivity
  have st : 0≤∑ k ∈ Finset.range t, (2*(D:ℝ))^k := by positivity
  change |_-N*P*Q| ≤ _
  rw [abs_le,pow_add]
  obtain ⟨Kl,Ku⟩ := abs_le.mp K
  constructor <;> nlinarith only [Kl,Ku,bias,bpos,cover,lower,past,future,sp,st]

/-- The joint finite-width error is polynomial in the binary logarithm of N. -/
theorem joint_discrepancy_log (s t a N : ℕ) :
    |(count (fun x => HasPast s x ∧ HasFuture t x) a N:ℝ)-N*(1/2:ℝ)^s*(2/3:ℝ)^t| ≤
      (1+2*((s:ℝ)+t))*(2*(max 1 (Nat.clog 2 N):ℕ):ℝ)^(s+t) := by
  let D := max 1 (Nat.clog 2 N)
  let β : ℝ := 2*(D:ℝ)
  have dpos : 1≤D := le_max_left ..
  have bu : 1≤β := by dsimp [β]; exact_mod_cast (show 1≤2*D by omega)
  have hN := (Nat.le_pow_clog (by decide : 1<2) N).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right 1 (Nat.clog 2 N)))
  have width : (N:ℝ) ≤ 2^D := by exact_mod_cast hN
  have ratio : (N:ℝ)*(1/2:ℝ)^D ≤ 1 := by
    rw [one_div,inv_pow,← div_eq_mul_inv,div_le_one (by positivity)]; exact width
  have cmp : (1/3:ℝ)^D ≤ (1/2:ℝ)^D := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have ratio3 := (mul_le_mul_of_nonneg_left cmp (by positivity : 0≤(N:ℝ))).trans ratio
  have one : 1≤β^(s+t) := one_le_pow₀ bu
  have part (k : ℕ) (hk : k ≤ s + t) :
      ∑ j ∈ Finset.range k, β^j ≤ k*β^(s+t) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k, β^(s+t) := Finset.sum_le_sum (fun j hj =>
        pow_le_pow_right₀ bu (by have := Finset.mem_range.mp hj; omega))
      _ = _ := by simp
  have tail₁ := mul_le_mul_of_nonneg_right ratio (by positivity : 0≤(s:ℝ))
  have tail₂ := mul_le_mul_of_nonneg_right ratio3 (by positivity : 0≤(t:ℝ))
  have last := mul_le_mul_of_nonneg_left one (by positivity : 0≤(s:ℝ)+t)
  refine (joint_discrepancy_cutoff D s t a N).trans ?_
  change β^(s+t) + _ + ∑ k ∈ Finset.range s, β^k + ∑ k ∈ Finset.range t, β^k ≤ _ * β^(s+t)
  nlinarith only [part s (by omega),part t (by omega),tail₁,tail₂,last]

end Joint

namespace Joint

open Filter BackwardDensity
open scoped Topology

/-- The available past and future lengths are asymptotically independent,
uniformly in the interval position, with unrestricted map labels. -/
theorem independent_lifetimes (s t : ℕ) :
    UniformDensity (fun x => HasPast s x ∧ HasFuture t x) ((1/2:ℝ)^s*(2/3:ℝ)^t) := by
  intro ε he
  have half := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
  have third := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)<1)
  have vanish : Tendsto (fun D : ℕ => (s:ℝ)*(1/2:ℝ)^D+t*(1/3:ℝ)^D) atTop (𝓝 0) := by
    simpa using (half.const_mul (s:ℝ)).add (third.const_mul (t:ℝ))
  obtain ⟨D,small⟩ := (vanish.eventually (gt_mem_nhds (show 0<ε/2 by linarith))).exists
  let K := (2*(D:ℝ))^(s+t) + (∑ k ∈ Finset.range s, (2*(D:ℝ))^k) +
    ∑ k ∈ Finset.range t, (2*(D:ℝ))^k
  have divs := (tendsto_const_div_atTop_nhds_zero_nat K).eventually
    (gt_mem_nhds (show 0<ε/2 by linarith))
  filter_upwards [divs,eventually_ge_atTop 1] with N little hn
  intro a
  have pos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change K/(N:ℝ)<ε/2 at little
  change (s:ℝ)*(1/2:ℝ)^D+t*(1/3:ℝ)^D < ε/2 at small
  have first := (div_lt_iff₀ pos).mp little
  have tail := mul_lt_mul_of_pos_left small pos
  have b := joint_discrepancy_cutoff D s t a N
  rw [mul_assoc (N:ℝ) ((1/2:ℝ)^s)] at b
  have algebra (x n q : ℝ) (hn : 0<n) : x/n-q=(x-n*q)/n := by field_simp
  rw [algebra _ _ _ pos,abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  dsimp [K] at first
  linarith

end Joint

namespace Joint

open Filter BackwardDensity

private theorem diff_law {P Q : ℕ → Prop} {p q : ℝ} (sub : ∀ x,Q x → P x)
    (hp : UniformDensity P p) (hq : UniformDensity Q q) :
    UniformDensity (fun x => P x ∧ ¬ Q x) (p-q) := by
  intro ε he
  have e : 0<ε/2 := by positivity
  filter_upwards [hp (ε/2) e,hq (ε/2) e,eventually_ge_atTop 1] with N ap aq hN
  intro a
  have eq : count (fun x => P x ∧ ¬Q x) a N + count Q a N = count P a N := by
    classical
    simp only [count,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have h := sub x
    by_cases qq : Q x <;> by_cases pp : P x <;> simp_all
  have eq' : (count (fun x => P x ∧ ¬Q x) a N:ℝ)/N + (count Q a N:ℝ)/N =
      (count P a N:ℝ)/N := by rw [← add_div,← Nat.cast_add,eq]
  have l := abs_lt.mp (ap a)
  have r := abs_lt.mp (aq a)
  apply abs_lt.mpr
  constructor <;> linarith

theorem shorten_past {s x : ℕ} (h : HasPast (s+1) x) : HasPast s x := by
  obtain ⟨w,hw,y,_,walk⟩ := h
  cases w with
  | nil => simp at hw
  | cons i w =>
    obtain ⟨z,hz,rest⟩ := walk
    exact ⟨w,by simpa using hw,z,hz.2.1,rest⟩

theorem shorten_future (t : ℕ) {x : ℕ} (h : HasFuture (t+1) x) : HasFuture t x := by
  induction t generalizing x with
  | zero =>
    obtain ⟨w,hw,y,_,walk⟩ := h
    cases w with
    | nil => simp at hw
    | cons i w => obtain ⟨z,hz,_⟩ := walk; exact ⟨[],rfl,x,hz.1,rfl⟩
  | succ t ih =>
    obtain ⟨w,hw,y,hy,walk⟩ := h
    cases w with
    | nil => simp at hw
    | cons i w =>
      obtain ⟨z,hz,m⟩ := walk
      obtain ⟨u,ulen,b,bp,short⟩ := ih (x:=z) ⟨w,by simpa using hw,y,hy,m⟩
      exact ⟨i::u,by simp [ulen],b,bp,z,hz,short⟩

/-- Positive integers with exactly s predecessor maps and exactly t successor
maps have the product of the two geometric point probabilities. -/
theorem exact_lifetimes (s t : ℕ) :
    UniformDensity (fun x => (HasPast s x ∧ ¬HasPast (s+1) x) ∧
      (HasFuture t x ∧ ¬HasFuture (t+1) x))
      ((1/6:ℝ)*(1/2:ℝ)^s*(2/3:ℝ)^t) := by
  let P (t x : ℕ) := (HasPast s x ∧ HasFuture t x) ∧ ¬ (HasPast (s+1) x ∧ HasFuture t x)
  have law (k : ℕ) : UniformDensity (P k)
      ((1/2:ℝ)^s*(2/3:ℝ)^k-(1/2:ℝ)^(s+1)*(2/3:ℝ)^k) :=
    diff_law (fun _ h => ⟨shorten_past h.1,h.2⟩) (independent_lifetimes s k) (independent_lifetimes (s+1) k)
  have sub (x : ℕ) (h : P (t+1) x) : P t x :=
    ⟨⟨h.1.1,shorten_future t h.1.2⟩,fun d => h.2 ⟨d.1,h.1.2⟩⟩
  have two := diff_law sub (law t) (law (t+1))
  have mass : ((1/2:ℝ)^s*(2/3:ℝ)^t-(1/2:ℝ)^(s+1)*(2/3:ℝ)^t) -
    ((1/2:ℝ)^s*(2/3:ℝ)^(t+1)-(1/2:ℝ)^(s+1)*(2/3:ℝ)^(t+1)) =
    (1/6:ℝ)*(1/2:ℝ)^s*(2/3:ℝ)^t := by rw [pow_succ,pow_succ]; ring
  rw [← mass]
  intro ε he
  filter_upwards [two ε he] with N h
  intro a
  have eq : count (fun x => P t x ∧ ¬P (t+1) x) a N =
      count (fun x => (HasPast s x ∧ ¬HasPast (s+1) x) ∧ (HasFuture t x ∧ ¬HasFuture (t+1) x)) a N := by
    classical
    unfold count; congr 1; ext x
    simp only [Finset.mem_filter,P]
    apply and_congr_right
    intro _
    tauto
  simpa only [← eq] using h a

end Joint

namespace Joint

open Filter BackwardDensity

private def cell (s t x : ℕ) : Prop :=
  (HasPast s x ∧ ¬HasPast (s+1) x) ∧ (HasFuture t x ∧ ¬HasFuture (t+1) x)

private theorem past_le {s t x : ℕ} (le : s≤t) (h : HasPast t x) : HasPast s x := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (shorten_past h)

private theorem union_law {P Q : ℕ → Prop} {p q : ℝ} (dis : ∀ x,P x → Q x → False)
    (hp : UniformDensity P p) (hq : UniformDensity Q q) :
    UniformDensity (fun x => P x ∨ Q x) (p+q) := by
  intro ε he
  have e : 0<ε/2 := by positivity
  filter_upwards [hp (ε/2) e,hq (ε/2) e] with N h l
  intro a
  have eq : count (fun x => P x ∨ Q x) a N = count P a N + count Q a N := by
    classical
    simp only [count,Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have d := dis x
    by_cases pp : P x <;> by_cases qq : Q x <;> simp_all
  rw [eq,Nat.cast_add,add_div]
  have v := abs_lt.mp (h a)
  have w := abs_lt.mp (l a)
  apply abs_lt.mpr
  constructor <;> linarith

private theorem stripe (k l : ℕ) :
    UniformDensity (fun x => ∃ s<l, cell s (k-s) x)
      (∑ s ∈ Finset.range l, (1/6:ℝ)*(1/2:ℝ)^s*(2/3:ℝ)^(k-s)) := by
  induction l with
  | zero =>
    simp [UniformDensity,count]
    exact fun ε he => ⟨0,fun _ _ => he⟩
  | succ l ih =>
    have dis (x : ℕ) (h : ∃ s<l,cell s (k-s) x) (h' : cell l (k-l) x) : False := by
      obtain ⟨s,lt,c⟩ := h
      exact c.1.2 (past_le (by omega : s+1≤l) h'.1.1)
    have law := union_law dis ih (exact_lifetimes l (k-l))
    rw [Finset.sum_range_succ]
    convert law using 2
    rename_i x
    constructor
    · rintro ⟨s,sl,sc⟩
      by_cases he : s=l
      · exact Or.inr (he ▸ sc)
      · exact Or.inl ⟨s,by omega,sc⟩
    · rintro (⟨s,sl,sc⟩|h)
      · exact ⟨s,by omega,sc⟩
      · exact ⟨l,by omega,h⟩

private theorem diagonal_mass (k : ℕ) :
    (∑ s ∈ Finset.range (k+1), (1/6:ℝ)*(1/2:ℝ)^s*(2/3:ℝ)^(k-s)) =
    (2/3:ℝ)^(k+1)-(1/2:ℝ)^(k+1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right,pow_zero,mul_one,Nat.sub_zero]
    have move (s : ℕ) : (1/6:ℝ)*(1/2:ℝ)^(s+1)*(2/3:ℝ)^(k-s) =
      (1/2:ℝ)*((1/6:ℝ)*(1/2:ℝ)^s*(2/3:ℝ)^(k-s)) := by rw [pow_succ]; ring
    simp_rw [move,← Finset.mul_sum,ih]
    rw [pow_succ (2/3:ℝ) (k+1),pow_succ (1/2:ℝ) (k+1)]
    ring

/-- The maximal finite chain containing x has m states when its maximal past and
future lengths s and t satisfy m = s+t+1. -/
def FiniteExtent (m x : ℕ) : Prop :=
  ∃ s t : ℕ, s+t+1=m ∧ (HasPast s x ∧ ¬HasPast (s+1) x) ∧
      (HasFuture t x ∧ ¬HasFuture (t+1) x)

/-- Exact limiting fraction of starts lying in a finite chain of m states. -/
theorem component_size_density (m : ℕ) (hm : 0 < m) :
    UniformDensity (FiniteExtent m) ((2/3:ℝ)^m-(1/2:ℝ)^m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← diagonal_mass]
  convert stripe k (k+1) using 2
  rename_i x
  constructor
  · rintro ⟨s,t,e,p,f⟩
    have d : k-s=t := by omega
    exact ⟨s,by omega,p,by simpa only [d] using f⟩
  · rintro ⟨s,le,h⟩
    exact ⟨s,k-s,by omega,h⟩

end Joint

namespace Joint

open Filter BackwardDensity
open scoped Topology

private theorem last_time {P : ℕ → Prop} (start : P 0) {K : ℕ} (stop : ¬P K) :
    ∃ k, P k ∧ ¬P (k+1) := by
  by_contra! h
  apply stop
  induction K with
  | zero => exact start
  | succ k ih => exact h _ (ih fun hk => stop (h _ hk))

/-- The set of integers lying in some finite component has density one,
uniformly over the shift of the counting interval. -/
theorem finite_components_density_one : UniformDensity (fun x => ∃ m, FiniteExtent m x) 1 := by
  intro ε he
  have vanish : Tendsto (fun k : ℕ => (1/2:ℝ)^k + (2/3:ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)<1))
  obtain ⟨K,small⟩ := (vanish.eventually (gt_mem_nhds (show 0<ε/3 by linarith))).exists
  change (1/2:ℝ)^K+(2/3:ℝ)^K < ε/3 at small
  have hp := eventually_atTop.mpr (uniform_backward_density K (show 0<ε/3 by linarith))
  filter_upwards [hp,whole_map_lifetime_law (show 0<ε/3 by linarith),
    eventually_ge_atTop 1] with N hp hf hN
  intro a
  have pos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let P := fun x => ∃ m, FiniteExtent m x
  have cover (x : ℕ) (hx : 0<x) : P x ∨ HasPast K x ∨ HasFuture K x := by
    by_cases p : HasPast K x
    · exact Or.inr (Or.inl p)
    by_cases f : HasFuture K x
    · exact Or.inr (Or.inr f)
    obtain ⟨s,hs⟩ := last_time (P:=fun k => HasPast k x) ⟨[],rfl,x,hx,rfl⟩ p
    obtain ⟨t,ht⟩ := last_time (P:=fun k => HasFuture k x) ⟨[],rfl,x,hx,rfl⟩ f
    exact Or.inl ⟨s+t+1,s,t,rfl,hs,ht⟩
  have occupy : N ≤ count P a N + count (HasPast K) a N + count (HasFuture K) a N := by
    classical
    calc
      N = ∑ _x ∈ Finset.Ioc a (a+N), 1 := by simp
      _ ≤ _ := by
        simp only [count,Finset.card_filter,← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x mem
        have good := cover x (by have := (Finset.mem_Ioc.mp mem).1; omega)
        by_cases p : P x <;> by_cases f : HasPast K x <;> by_cases g : HasFuture K x <;> simp_all
  have upper : count P a N ≤ N := by
    classical
    exact (Finset.card_filter_le ..).trans_eq (by simp)
  have p := (abs_lt.mp (hp a)).2
  have f := (abs_lt.mp (hf a K)).2
  rw [← future_count] at f
  have lower := div_le_div_of_nonneg_right (Nat.cast_le.mpr occupy : (N:ℝ)≤_) pos.le
  push_cast at lower
  rw [add_div,add_div,div_self pos.ne'] at lower
  change |(count P a N:ℝ)/N-1|<ε
  have top : (count P a N:ℝ)/N ≤ 1 := (div_le_one pos).mpr (by exact_mod_cast upper)
  apply abs_lt.mpr
  constructor <;> linarith

end Joint

namespace PeriodicLifetimes

open OMA.S_oeis_a309791 Itinerary

/-- A length-k path uses only those k edges, without any further continuation. -/
private theorem finite_labels {c L : ℕ → ℕ} (a k : ℕ)
    (h : ∀ j < k, MapsTo (L (a+j)) (c (a+j)) (c (a+j+1))) :
    Follows (labelWord L k a) (c a) (c (a+k)) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    refine ⟨c (a+1),by simpa using h 0 (by omega),?_⟩
    have tail := ih (a+1) (fun j hj => by
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h (j+1) (by omega))
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tail

private theorem matching {L : ℕ → ℕ} {r n m : ℕ}
    (h : ∀ j < r, L (n+j)=L (m+j)) : labelWord L r n = labelWord L r m := by
  induction r generalizing n m with
  | zero => rfl
  | succ r ih =>
    refine List.cons_eq_cons.mpr ⟨by simpa using h 0 (by omega),ih ?_⟩
    intro j hj
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h (j+1) (by omega)

/-- If p+r consecutive maps repeat at lag 1≤p≤1000, the state at their
onset bounds the full observed length, even for a path that stops immediately. -/
theorem finite_periodic_bound {c L : ℕ → ℕ} {a p r : ℕ} (hp : 0<p) (cap : p≤1000)
    (walk : ∀ j < p+r, MapsTo (L (a+j)) (c (a+j)) (c (a+j+1)))
    (rep : ∀ j < r, L (a+j)=L (a+p+j)) :
    8*3^(p+r) < (8^p-3^p)*(8*c a-3) := by
  have lag := finite_labels a p (fun j hj => walk j (by omega))
  have diff : c a ≠ c (a+p) := by
    intro e
    rw [← e] at lag
    exact no_closed_word_within_thousand (by simpa using hp) (by simpa using cap) lag
  have left := finite_labels a r (fun j hj => walk j (by omega))
  have right := finite_labels (a+p) r (fun j hj => by
    simpa [Nat.add_assoc] using walk (p+j) (by omega))
  rw [← matching rep] at right
  have hx := (walk 0 (by omega)).1
  have hy := (walk (p-1) (by omega)).2.1
  have rate := repeat_scale_bound (by simpa using hx) (by
    simpa [show a+(p-1)+1=a+p by omega] using hy) diff lag left right
  have scale := scale_lower (labelWord L r a)
  simp only [labelWord_length] at rate scale
  have sub := Nat.mul_le_mul_left (8*3^p) scale
  have weak : 8*3^(p+r)+3^p*(8*c a-3) < 8^p*(8*c a-3) := by
    rw [pow_add]
    nlinarith only [rate,sub]
  rw [Nat.sub_mul]
  omega

/-- Integer logarithmic lifetime cap for every observed period of length at most 1000. -/
theorem finite_periodic_length {c L : ℕ → ℕ} {a p r : ℕ} (hp : 0<p) (cap : p≤1000)
    (walk : ∀ j < p+r, MapsTo (L (a+j)) (c (a+j)) (c (a+j+1)))
    (rep : ∀ j < r, L (a+j)=L (a+p+j)) :
    p+r ≤ Nat.log 3 (((8^p-3^p)*(8*c a-3)-1)/8) := by
  have h := finite_periodic_bound hp cap walk rep
  apply Nat.le_log_of_pow_le (by decide)
  omega

/-- A finite path following a single arbitrary map label has logarithmic
length in its starting state, independent of the size of that label. -/
theorem singleton_lifetime {c : ℕ → ℕ} {a len i : ℕ}
    (walk : ∀ j < len, MapsTo i (c (a+j)) (c (a+j+1))) :
    len ≤ Nat.log 3 ((5*(8*c a-3)-1)/8) := by
  cases len with
  | zero => omega
  | succ r =>
    have bound := finite_periodic_length (c:=c) (L:=fun _ => i) (a:=a) (p:=1) (r:=r)
      (by decide) (by decide) (by simpa [Nat.add_comm] using walk) (fun _ _ => rfl)
    simpa [Nat.add_comm] using bound

/-- No infinite original trajectory can have an eventually periodic sequence
of labels with positive period at most one thousand. -/
theorem no_eventually_periodic_labels {c L : ℕ → ℕ}
    (walk : ∀ j, MapsTo (L j) (c j) (c (j+1))) {a p : ℕ}
    (hp : 0<p) (cap : p≤1000) : ¬ ∀ j ≥ a, L j=L (j+p) := by
  intro rep
  have eq := eventually_periodic_states walk rep a le_rfl
  exact no_return_within_thousand (fun j => ⟨L j,walk j⟩) a p hp cap eq

/-- The original A309791 termination assertion holds for every singleton set of labels. -/
theorem singleton_termination (i : ℕ) : ¬ ∃ c : ℕ → ℕ,
    ∀ k : ℕ, ∃ j ∈ ({i}:Finset ℕ), MapsTo j (c k) (c (k+1)) := by
  rintro ⟨c,h⟩
  have walk (j : ℕ) : MapsTo i (c j) (c (j+1)) := by simpa using h j
  exact no_eventually_periodic_labels (L:=fun _ => i) walk (a:=0) (p:=1)
    (by decide) (by decide) (fun _ _ => rfl)

end PeriodicLifetimes

namespace SharpBackwardOne

open OMA.S_oeis_a309791 BackwardDensity PartialBijection

private theorem has_past_one {n : ℕ} (hn : 0<n) :
    HasPast 1 n ↔ predecessorResidue n=5 ∨ predecessorResidue n=7 := by
  rw [← has_predecessor_iff hn]
  constructor
  · rintro ⟨w,len,x,_,f⟩
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len
    obtain ⟨y,h,rfl⟩ := f
    exact ⟨i,x,h⟩
  · rintro ⟨i,x,h⟩
    exact ⟨[i],rfl,x,h.1,n,h,rfl⟩

private noncomputable def bit (n : ℕ) : ℕ :=
  if predecessorResidue n=5 ∨ predecessorResidue n=7 then 1 else 0

/-- Twice the discrepancy from density one half on the initial interval (0,n]. -/
noncomputable def excess (n : ℕ) : ℤ := 2*(count (HasPast 1) 0 n:ℤ)-n

private theorem next (n : ℕ) :
    excess (n+1)=excess n+2*(bit (n+1):ℤ)-1 := by
  classical
  have eq : Finset.Ioc 0 (n+1)=insert (n+1) (Finset.Ioc 0 n) := by
    ext x; simp; omega
  have hn : n+1 ∉ Finset.Ioc 0 n := by simp
  have cad : count (HasPast 1) 0 (n+1) = count (HasPast 1) 0 n + bit (n+1) := by
    unfold count bit
    simp only [Nat.zero_add,eq,Finset.filter_insert]
    by_cases h : HasPast 1 (n+1)
    · rw [if_pos h,if_pos ((has_past_one (by omega)).mp h),
        Finset.card_insert_of_notMem (fun mem => hn (Finset.mem_filter.mp mem).1)]
    · rw [if_neg h,if_neg (fun u => h ((has_past_one (by omega)).mpr u))]
      omega
  unfold excess
  omega

private theorem even_bit (n : ℕ) (hn : 0<n) (even : 2∣n) :
    bit n = if n%8=0 ∨ n%8=2 then 1 else 0 := by
  have val : padicValNat 2 (3*n-1)=0 := padicValNat.eq_zero_of_not_dvd (by omega)
  simp only [bit,predecessorResidue,val,pow_zero,Nat.div_one,one_mul]
  split_ifs <;> omega

private theorem first_bit (n : ℕ) : bit (4*n+1) = if n%4=1 ∨ n%4=2 then 1 else 0 := by
  have u : 3*(4*n+1)-1=2*(6*n+1) := by omega
  have a : padicValNat 2 (3*(4*n+1)-1)=1 := by
    rw [u,padicValNat.mul (by decide) (by omega),padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by omega : ¬2∣6*n+1)]
  simp only [bit,predecessorResidue,a,pow_one]
  split_ifs <;> omega

private theorem third_bit (n : ℕ) : bit (4*n+3)=bit (n+1) := by
  let u := 3*(n+1)-1
  have hs : 3*(4*n+3)-1 = 4*u := by dsimp [u]; omega
  have hu : u≠0 := by dsimp [u]; omega
  have a : padicValNat 2 (4*u)=2+padicValNat 2 u := by
    rw [padicValNat.mul (by decide) hu]
    congr 1
    exact padicValNat.prime_pow (p:=2) 2
  have ex : predecessorResidue (4*n+3)=predecessorResidue (n+1) := by
    unfold predecessorResidue
    dsimp only
    rw [hs,a,pow_add,pow_add]
    change (9*3^padicValNat 2 u*(4*u/(4*2^padicValNat 2 u)))%8=
      (3^padicValNat 2 u*(u/2^padicValNat 2 u))%8
    rw [Nat.mul_div_mul_left _ _ (by decide : 0<4),Nat.mul_assoc]
    omega
  simp only [bit,ex]

private def correction (n : ℕ) : ℤ := if n%4=1 then -1 else if n%4=3 then 1 else 0

private theorem four_block (n : ℕ) : excess (4*n)=excess n+correction n := by
  induction n with
  | zero =>
    simp [excess,correction,count]
  | succ n ih =>
    have h0 := next (4*n)
    have h1 := next (4*n+1)
    have h2 := next (4*n+2)
    have h3 := next (4*n+3)
    change excess (4*n+2)=excess (4*n+1)+2*(bit (4*n+2):ℤ)-1 at h1
    change excess (4*n+3)=excess (4*n+2)+2*(bit (4*n+3):ℤ)-1 at h2
    have hn := next n
    have b2 := even_bit (4*n+2) (by omega) (by omega)
    have b4 := even_bit (4*n+4) (by omega) (by omega)
    rw [first_bit] at h0
    rw [third_bit] at h2
    change excess (4*n+4)=excess (4*n+3)+2*(bit (4*n+4):ℤ)-1 at h3
    rw [b2] at h1
    rw [b4] at h3
    rw [show 4*(n+1)=4*n+4 by omega]
    unfold correction at ih ⊢
    split_ifs at * <;> omega

/-- Appending digit two to a base-four integer already ending in two increases
its signed discrepancy from density one half by one. -/
theorem append_two (n : ℕ) (hn : n%4=2) : excess (4*n+2)=excess n+2 := by
  have base := four_block n
  simp [correction,hn] at base
  have h0 := next (4*n)
  have h1 := next (4*n+1)
  change excess (4*n+2)=excess (4*n+1)+2*(bit (4*n+2):ℤ)-1 at h1
  rw [first_bit,if_pos (Or.inr hn)] at h0
  rw [even_bit _ (by omega) (by omega),if_pos (Or.inr (by omega))] at h1
  omega

private def endpoint : ℕ → ℕ
  | 0 => 2
  | k+1 => 4*endpoint k+2

private theorem endpoint_data (k : ℕ) :
    3*endpoint k+2 = 2*4^(k+1) ∧ endpoint k%4=2 ∧ excess (endpoint k)=2*(k:ℤ) := by
  induction k with
  | zero =>
    have n0 := next 0
    have n1 := next 1
    have e0 : excess 0=0 := by simp [excess,count]
    have v1 : bit 1=0 := by simpa using first_bit 0
    have v2 : bit 2=1 := by simpa using even_bit 2 (by decide) (by decide)
    change excess 1=excess 0+2*(bit 1:ℤ)-1 at n0
    change excess 2=excess 1+2*(bit 2:ℤ)-1 at n1
    norm_num [endpoint]
    omega
  | succ k ih =>
    obtain ⟨eq,md,ih⟩ := ih
    rw [endpoint,pow_succ 4 (k+1),append_two _ md]
    push_cast
    exact ⟨by omega,by omega,by omega⟩

/-- For the number with k+1 base-four digits all equal to two, the excess in
the initial interval equals floor(log₄ N). The logarithmic order is attained. -/
theorem exact_logarithmic_discrepancy (k : ℕ) :
    let N := 2*(4^(k+1)-1)/3
    count (HasPast 1) 0 N = N/2+k ∧ Nat.log 4 N=k := by
  obtain ⟨shape,md,he⟩ := endpoint_data k
  have p : 0<(4:ℕ)^(k+1) := by positivity
  have size : 2*(4^(k+1)-1)/3 = endpoint k := by omega
  dsimp only
  rw [size]
  unfold excess at he
  refine ⟨by omega,Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_⟩
  · rw [pow_succ] at shape; omega
  · omega

end SharpBackwardOne

open OMA.S_oeis_a309791 Filter
open scoped Topology

private def rising (i : ℕ) : Bool := decide (i=0 ∨ i=2 ∨ i=4)

/-- Number of uses of the three maps whose linear multipliers exceed one. -/
def expandingCount (w : List ℕ) : ℕ := w.countP rising

private theorem ratio_cap (i : ℕ) :
    9*gain i ≤ 8*3^(if rising i then 1 else 0)*scale i := by
  let a := i/2
  let b := (i+1)/2
  have two : (2:ℕ)^a ≤ 3^a := Nat.pow_le_pow_left (by decide) _
  by_cases act : i=0 ∨ i=2 ∨ i=4
  · rcases act with rfl|rfl|rfl <;> decide
  have off : rising i=false := by simpa [rising] using act
  rw [off]
  change 9*2^(a+3) ≤ 8*3^0*3^(b+1)
  rcases (show b=a+1 ∨ (b=a ∧ 3≤a) by dsimp [a,b]; omega) with h|⟨h,d⟩
  · rw [h,pow_add,pow_succ,pow_succ]; omega
  · obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le d
    have step : (2:ℕ)^j≤3^j := Nat.pow_le_pow_left (by decide) _
    rw [h,eq,pow_add 2 (3+j) 3,pow_succ 3 (3+j),pow_add 2 3 j,pow_add 3 3 j]
    omega

/-- On every finite legal word, the number of expanding labels controls the
change in the transformed state, including words with unrestricted labels. -/
theorem expanding_count_bound {w : List ℕ} {x y : ℕ} (path : Follows w x y) :
    9^w.length*(8*y-3) ≤ 8^w.length*3^(expandingCount w)*(8*x-3) := by
  have budget (v : List ℕ) : 9^v.length*totalGain v ≤ 8^v.length*3^(expandingCount v)*totalScale v := by
    induction v with
    | nil => simp [expandingCount,totalGain,totalScale]
    | cons i v ih =>
      have step := Nat.mul_le_mul (ratio_cap i) ih
      change 9^(v.length+1)*(gain i*totalGain v) ≤
        8^(v.length+1)*3^(expandingCount (i::v))*(scale i*totalScale v)
      have count : expandingCount (i::v) = (if rising i then 1 else 0)+expandingCount v := by
        simp [expandingCount,List.countP_cons,Nat.add_comm]
      rw [count,pow_add 3,pow_succ 9 v.length,pow_succ 8 v.length]
      nlinarith only [step]
  have hs : 0 < totalScale w := List.prod_pos fun z hz => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz; unfold scale; positivity
  have e := word_identity path
  have upper := Nat.mul_le_mul_right (8*x-3) (budget w)
  have lower := Nat.mul_le_mul_left (9^w.length) (show totalScale w*(8*y-3) ≤ totalGain w*(8*x-3) by omega)
  apply Nat.le_of_mul_le_mul_left (c:=totalScale w) _ hs
  nlinarith only [upper,lower]

/-- A path of length m needs linearly many expanding steps. The fixed starting
coordinate contributes just an additive constant to the logarithmic bound. -/
theorem expanding_frequency {w : List ℕ} {x y : ℕ} (hx : 0<x) (hy : 0<y) (h : Follows w x y) :
    (w.length:ℝ)*Real.log (9/8) - Real.log ((8*x-3:ℕ):ℝ) ≤
        (expandingCount w:ℝ)*Real.log 3 := by
  have qx : 0 < ((8*x-3:ℕ):ℝ) := by exact_mod_cast (show 0<8*x-3 by omega)
  have qe : 1≤8*y-3 := by omega
  have B : 9^w.length ≤ 8^w.length*3^(expandingCount w)*(8*x-3) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (expanding_count_bound h)
  have realB : (9:ℝ)^w.length ≤ (8:ℝ)^w.length*3^(expandingCount w)*((8*x-3:ℕ):ℝ) :=
    by exact_mod_cast B
  have logB := Real.log_le_log (by positivity : 0<(9:ℝ)^w.length) realB
  rw [Real.log_mul (by positivity) qx.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at logB
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith

/-- Every infinite label sequence has expanding-map lower frequency at least
log(9/8)/log(3), even without a common bound on the allowed labels. -/
theorem expanding_lower_frequency {c L : ℕ → ℕ} (h : ∀ n, MapsTo (L n) (c n) (c (n+1)))
    {δ : ℝ} (hd : δ < Real.log (9/8)/Real.log 3) :
    ∀ᶠ n : ℕ in atTop, δ*(n:ℝ) ≤ expandingCount (Itinerary.labelWord L n 0) := by
  have pos := Real.log_pos (by norm_num : (1:ℝ)<3)
  have gap : 0<Real.log (9/8)-δ*Real.log 3 := sub_pos.mpr ((lt_div_iff₀ pos).mp hd)
  obtain ⟨M,hM⟩ := exists_nat_gt (Real.log ((8*c 0-3:ℕ):ℝ)/(Real.log (9/8)-δ*Real.log 3))
  filter_upwards [eventually_ge_atTop M] with n hn
  have b := expanding_frequency (h 0).1 (h (0+n)).1 (Itinerary.follows_labelWord h 0 n)
  rw [Itinerary.labelWord_length] at b
  have enough := (div_lt_iff₀ gap).mp (hM.trans_le (by exact_mod_cast hn : (M:ℝ)≤n))
  by_contra! bad
  nlinarith only [b,enough,mul_lt_mul_of_pos_right bad pos]

namespace FiveAdic

open OMA.S_oeis_a309791

private theorem lte {a b m k : ℕ} (less : b<a) (gap : a-b=5) (unit : ¬5∣a) :
    a^m ≡ b^m [MOD 5^(k+1)] ↔ 5^k ∣ m := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases eq_or_ne m 0 with rfl|pos
  · simp [Nat.ModEq]
  have bound := Nat.pow_lt_pow_left less pos
  have val := padicValNat.pow_sub_pow (p:=5) (by decide) less (by rw [gap]) unit pos
  rw [gap,padicValNat.self (by decide : 1<5)] at val
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' bound.le,
    (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization (tsub_pos_of_lt bound).ne',
    (by decide : Nat.Prime 5).pow_dvd_iff_le_factorization pos, Nat.factorization_def _ (by decide : Nat.Prime 5), Nat.factorization_def _ (by decide : Nat.Prime 5), val]
  omega

private theorem even_row {s x y : ℕ} (step : MapsTo (4*s) x y) :
    9^s*(3*y-1)=4^s*(8*x-3) := by
  obtain ⟨hx,hy,h⟩ := step
  have ha : (4*s+3)/2=2*s+1 := by omega
  have hb : (4*s+2)/2=2*s+1 := by omega
  rw [ha,hb,pow_succ,pow_succ, pow_mul,pow_mul,
    show 6*y-2=2*(3*y-1) by omega, show 24*x-9=3*(8*x-3) by omega] at h
  change 2*(3*y-1)*(9^s*3) = 4^s*2*(3*(8*x-3)) at h
  nlinarith only [h]

private def w (x : ℕ) := 5*x-2

/-- A map with a label divisible by the specified modulus. -/
def CongruentLabel (k x y : ℕ) := ∃ i, 4*5^k ∣ i ∧ MapsTo i x y

private theorem affine {k x y : ℕ} (step : CongruentLabel k x y) :
    3*w y ≡ 8*w x [MOD 5*(5^(k+1))] := by
  obtain ⟨_,⟨r,rfl⟩,step⟩ := step
  rw [mul_assoc] at step
  have hx : 0<x := step.1
  have hy : 0<y := step.2.1
  have basic : 3*y-1 ≡ 8*x-3 [MOD 5^(k+1)] := by
    have row := even_row step
    have res : 9^(5^k*r) ≡ 4^(5^k*r) [MOD 5^(k+1)] :=
      (lte (a:=9) (b:=4) (by decide) (by decide) (by decide)).mpr (dvd_mul_right _ _)
    have full : 9^(5^k*r)*(3*y-1) ≡ 9^(5^k*r)*(8*x-3) [MOD 5^(k+1)] := by
      rw [row]
      exact res.symm.mul_right _
    apply Nat.ModEq.cancel_left_of_coprime _ full
    exact ((by decide : Nat.Coprime 5 9).pow_left _).pow_right _
  have shift := basic.add_right 3
  rw [show 3*y-1+3=3*y+2 by omega, Nat.sub_add_cancel (by omega)] at shift
  have boosted := shift.mul_left' 5
  have left : 5*(3*y+2)=3*w y+16 := by dsimp [w];omega
  have right : 5*(8*x)=8*w x+16 := by dsimp [w];omega
  rw [left,right] at boosted
  exact Nat.ModEq.add_right_cancel' 16 boosted

private theorem along {k m : ℕ} {c : ℕ → ℕ}
    (walk : ∀ i < m, CongruentLabel k (c i) (c (i+1))) :
    3^m*w (c m) ≡ 8^m*w (c 0) [MOD 5*5^(k+1)] := by
  induction m with
  | zero => simp [Nat.ModEq]
  | succ m ih =>
    have old := ih (fun i h=>walk i (by omega))
    have new := affine (walk m (by omega))
    calc
      3^(m+1)*w (c (m+1)) = 3^m*(3*w (c (m+1))) := by ring
      _ ≡ 3^m*(8*w (c m)) [MOD 5*5^(k+1)] := new.mul_left _
      _ = 8*(3^m*w (c m)) := by ring
      _ ≡ 8*(8^m*w (c 0)) [MOD 5*5^(k+1)] := old.mul_left _
      _ = _ := by ring

private theorem w_iff {P x y : ℕ} (hx : 0<x) (hy : 0<y) :
    w y ≡ w x [MOD 5*P] ↔ y ≡ x [MOD P] := by
  have eq (u : ℕ) (pos : 0<u) : w u+2 = 5*u := by dsimp [w];omega
  constructor
  · intro h
    have more := h.add_right 2
    rw [eq _ hy,eq _ hx] at more
    exact Nat.ModEq.mul_left_cancel' (by decide : 5≠0) more
  · intro h
    have big := h.mul_left' 5
    rw [←eq _ hy,←eq _ hx] at big
    exact Nat.ModEq.add_right_cancel' 2 big

/-- For arbitrary labels divisible by four times a fixed power of five, the
elapsed number of steps determines exactly when a finite path returns to its
initial residue. -/
theorem congruent_labels_return_iff {k m : ℕ} {c : ℕ → ℕ}
    (walk : ∀ i < m, CongruentLabel k (c i) (c (i+1))) :
    c m ≡ c 0 [MOD 5^(k+1)] ↔ 5^(k+1) ∣ m := by
  rcases eq_or_ne m 0 with rfl|pos
  · simp [Nat.ModEq]
  have initial := walk 0 (by omega)
  have final := walk (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at final
  obtain ⟨_,_,firstStep⟩ := initial
  obtain ⟨_,_,lastStep⟩ := final
  have hx : 0<c 0 := firstStep.1
  have hy : 0<c m := lastStep.2.1
  have all := along walk
  let P := 5^(k+1)
  have modPower : 5*P=5^((k+1)+1) := by dsimp [P];ring
  have unit : Nat.Coprime (5*P) (w (c 0)) := by
    rw [modPower]
    apply Nat.Coprime.pow_left
    apply (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr
    dsimp [w]
    omega
  have order : 8^m ≡ 3^m [MOD 5*P] ↔ P∣m := by
    rw [modPower];exact lte (by decide) (by decide) (by decide)
  rw [←w_iff hx hy,←order]
  constructor
  · intro same
    have scaled := (same.mul_left (3^m)).symm.trans all
    rw [mul_comm (3^m),mul_comm (8^m)] at scaled
    exact (Nat.ModEq.cancel_left_of_coprime unit scaled).symm
  · intro same
    have paired := all.trans (same.mul_right _)
    apply Nat.ModEq.cancel_left_of_coprime _ paired
    rw [show 5*5^(k+1)=5^((k+1)+1) by ring]
    exact ((by decide : Nat.Coprime 5 3).pow_left _).pow_right _

/-- The two labels zero and four times a power of five are a special case. -/
theorem residue_return_iff {k m : ℕ} {c : ℕ → ℕ}
    (walk : ∀ i < m, MapsTo 0 (c i) (c (i+1)) ∨ MapsTo (4*5^k) (c i) (c (i+1))) :
    c m ≡ c 0 [MOD 5^(k+1)] ↔ 5^(k+1) ∣ m := by
  apply congruent_labels_return_iff
  intro i hi
  exact (walk i hi).elim (fun h=>⟨0,dvd_zero _,h⟩) (fun h=>⟨_,dvd_refl _,h⟩)

/-- Every full block visits each residue class exactly once, irrespective of
which admissible multiples are used in the block. -/
theorem residue_block_bijective (k : ℕ) (c : ℕ → ℕ)
    (walk : ∀ i < 5^(k+1)-1, CongruentLabel k (c i) (c (i+1))) :
    Function.Bijective (fun i : Fin (5^(k+1)) =>
      (⟨c i.val % 5^(k+1),Nat.mod_lt _ (by positivity)⟩ : Fin (5^(k+1)))) := by
  let P := 5^(k+1)
  let visit (i : Fin P) : Fin P := ⟨c i.val % P,Nat.mod_lt _ (by dsimp [P];positivity)⟩
  change Function.Bijective visit
  have ordered (a b : Fin P) (le : a.val≤b.val) (eq : visit a=visit b) : a=b := by
    have steps (j : ℕ) (hj : j < b.val-a.val) :
        CongruentLabel k (c (a.val+j)) (c (a.val+(j+1))) := by
      apply walk (a.val+j)
      change a.val+j<P-1
      have := b.isLt
      omega
    have ret := congruent_labels_return_iff (c:=fun j=> c (a.val+j)) steps
    simp only [Nat.add_sub_of_le le,Nat.add_zero] at ret
    have eqv := congrArg Fin.val eq
    change c a.val%P=c b.val%P at eqv
    have div := ret.mp eqv.symm
    change P ∣ b.val-a.val at div
    have below : b.val-a.val<P := by have := b.isLt; omega
    have zero := Nat.eq_zero_of_dvd_of_lt div below
    exact Fin.ext (by omega)
  have inj : Function.Injective visit := by
    intro a b eq
    rcases le_total a.val b.val with h|h
    · exact ordered a b h eq
    · exact (ordered b a h eq.symm).symm
  exact ⟨inj,Finite.surjective_of_injective inj⟩

/-- In particular, every return for the expanding/contracting pair 0 and
12,500 has elapsed length divisible by 15,625. -/
theorem return_divisible_15625 {m : ℕ} {c : ℕ → ℕ}
    (walk : ∀ i < m, MapsTo 0 (c i) (c (i+1)) ∨ MapsTo 12500 (c i) (c (i+1)))
    (closed : c m=c 0) : 15625 ∣ m := by
  exact (residue_return_iff (k:=5) walk).mp (closed ▸ Nat.ModEq.refl _)

end FiveAdic

namespace ZeroRun

open OMA.S_oeis_a309791

private def weight (x : ℕ) := 5*x-2

private theorem zero_step {x y : ℕ} (h : MapsTo 0 x y) :
    3*weight y=8*weight x := by
  obtain ⟨hx,hy,e⟩ := h
  norm_num at e
  unfold weight
  omega

private theorem zero_run {m : ℕ} {c : ℕ → ℕ} (h : ∀ j < m, MapsTo 0 (c j) (c (j+1))) :
    3^m*weight (c m)=8^m*weight (c 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have earlier := ih (fun j hj=>h j (by omega))
    have last := zero_step (h m (by omega))
    calc
      _ = 3^m*(3*weight (c (m+1))) := by ring
      _ = 8*(3^m*weight (c m)) := by rw [last];ring
      _ = _ := by rw [earlier];ring

private theorem consumes {i x y : ℕ} (h : MapsTo i x y) : 3^((i+1)/2) ∣ 8*x-3 := by
  obtain ⟨hx,_,e⟩ := h
  rw [show (i+3)/2=(i+1)/2+1 by omega,pow_succ,show 24*x-9=3*(8*x-3) by omega] at e
  have eq : (6*y-2)*3^((i+1)/2)=2^((i+2)/2)*(8*x-3) := by nlinarith only [e]
  apply ((by decide : Nat.Coprime 3 2).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left
  rw [←eq]
  exact dvd_mul_left _ _

/-- After any initial run of zeros, the exact valuation bounds its length
and the weight of the last state is at most the square of the first weight. -/
private theorem prefix_bounds {m : ℕ} {c : ℕ → ℕ} (pos : 0<c 0)
    (h : ∀ j < m, MapsTo 0 (c j) (c (j+1))) :
    m≤padicValNat 3 (weight (c 0)) ∧ weight (c m) ≤ (weight (c 0))^2 := by
  have id := zero_run h
  have needs : 3^m ∣ weight (c 0) := by
    apply ((by decide : Nat.Coprime 3 8).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left
    rw [←id]
    exact dvd_mul_right _ _
  have wp : 0<weight (c 0) := by dsimp [weight];omega
  have power := Nat.le_of_dvd wp needs
  have val := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization wp.ne').mp needs
  rw [Nat.factorization_def _ (by decide : Nat.Prime 3)] at val
  refine ⟨val,?_⟩
  have scales : 8^m≤3^m*3^m := by
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have pre := Nat.mul_le_mul_right (weight (c 0)) scales
  have bounded : weight (c m) ≤ 3^m*weight (c 0) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0<3) m)
    rw [id,←mul_assoc]
    exact pre
  exact bounded.trans (by simpa [pow_two] using Nat.mul_le_mul_right (weight (c 0)) power)

/-- The first nonzero label after a run of zeros requires an exponentially
large initial value. The inequality is uniform in the length of that run. -/
theorem first_nonzero_height {m i : ℕ} {c : ℕ → ℕ} (pos : 0<c 0)
    (earlier : ∀ j < m, MapsTo 0 (c j) (c (j+1))) (next : MapsTo i (c m) (c (m+1))) :
    5*3^((i+1)/2) ≤ 8*(5*c 0-2)^2+1 := by
  have big := (prefix_bounds pos earlier).2
  have sy := next.1
  have need := Nat.le_of_dvd (show 0<8*c m-3 by omega) (consumes next)
  dsimp [weight] at big
  omega

/-- If the contracting label is four times s and 8x does not exceed 3^s,
every actual step is zero and any such path has length at most the 3-adic
valuation of 5x−2. -/
theorem finite_lifetime {s m : ℕ} {c : ℕ → ℕ} (pos : 0<c 0) (small : 8*c 0≤3^s)
    (walk : ∀ j < m, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo (4*s) (c j) (c (j+1))) :
    (∀ j < m, MapsTo 0 (c j) (c (j+1))) ∧ m≤padicValNat 3 (5*c 0-2) := by
  have pure (k : ℕ) (hk : k ≤ m) : ∀ j < k, MapsTo 0 (c j) (c (j+1)) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have past := ih (by omega)
      intro j hj
      by_cases pre : j < k
      · exact past j pre
      · have eq : j=k := by omega
        subst j
        rcases walk k (by omega) with h|h
        · exact h
        · have height := first_nonzero_height pos past h
          rw [show (4*s+1)/2=2*s by omega, mul_comm 2 s,pow_mul] at height
          have lo := Nat.pow_le_pow_left small 2
          have w : 5*c 0-2 ≤ 5*c 0 := Nat.sub_le ..
          have upper := Nat.pow_le_pow_left w 2
          nlinarith only [height,lo,upper,pos,Nat.pow_le_pow_left pos 2]
  have all := pure m le_rfl
  exact ⟨all,(prefix_bounds pos all).1⟩

/-- Every state on an infinite trajectory with these two allowed labels
exceeds the same exponential threshold. -/
theorem infinite_state_lower_bound {s : ℕ} {c : ℕ → ℕ}
    (walk : ∀ j, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo (4*s) (c j) (c (j+1))) (j : ℕ) :
    3^s < 8*c j := by
  by_contra! small
  have pos : 0<c j := (walk j).elim (fun h=>h.1) (fun h=>h.1)
  have h := finite_lifetime (c:=fun k=>c (j+k)) (s:=s)
    (m:=padicValNat 3 (5*c j-2)+1) (by simpa using pos) (by simpa using small)
    (fun k _=>by simpa [Nat.add_assoc] using walk (j+k))
  simp at h

/-- The same explicit pair that forces period divisibility by 15,625 also
forces an exponential lower bound on every state of an infinite path. -/
theorem pair_12500_minimum {c : ℕ → ℕ}
    (walk : ∀ j, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo 12500 (c j) (c (j+1))) (j : ℕ) :
    3^3125 < 8*c j := infinite_state_lower_bound (s:=3125) walk j

end ZeroRun

/-
# A finite residue certificate for the first switch

Write `P = 3^6250`. At a switch after `k` zeros the initial weight is
`3^k u`, with `8^(k+1) u ≡ -1 (mod P)`. At `k = 3` its least residue
is `(3609 P − 1)/4096`. Since `P ≡ 1 (mod 8)`, the next least residue
is obtained by adding the unique multiple `v P`, `0 ≤ v < 8`, that makes
the numerator divisible by eight, then dividing by eight. The certificate
tracks the upper threshold by dividing it by three at each step.
-/

namespace FirstSwitch

open Nat

def primePower : ℕ := 3^6250

private def lowerLift (m r : ℕ) := (r + ((7*r)%8)*m)/8

private def tests (m : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | f+1,r,t => decide (t<r) && tests m f (lowerLift m r) (t/3)

private def initial : ℕ := (3609*primePower-1)/4096

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
private theorem checked : tests primePower 6250 initial (5*primePower/27) = true := by
  decide +kernel

private theorem lift_spec {m r : ℕ} (unit : m%8=1) (sm : r < m) :
    lowerLift m r < m ∧ 8*lowerLift m r ≡ r [MOD m] := by
  let v := (7*r)%8
  have vd : 8∣r+v*m := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mul_mod, unit]
    change (r%8 + ((7*r)%8%8 * 1)%8)%8=0
    omega
  have val : 8*lowerLift m r = r+v*m := Nat.mul_div_cancel' vd
  constructor
  · have vb : v≤7 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have lim := Nat.mul_le_mul_right m vb
    omega
  · rw [val]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_left ..)

private theorem sound {m f r t : ℕ} (unit : m%8=1) (cop : m.Coprime 8) (sm : r < m)
    (checked : tests m f r t = true) :
    ∀ j < f, ∀ u : ℕ, 8^j*u ≡ r [MOD m] → t < 3^j*u := by
  induction f generalizing r t with
  | zero => omega
  | succ f ih =>
    rw [tests,Bool.and_eq_true,decide_eq_true_eq] at checked
    intro j hj u congr
    cases j with
    | zero =>
      simp only [pow_zero,one_mul] at *
      change u%m = r%m at congr
      rw [Nat.mod_eq_of_lt sm] at congr
      exact checked.1.trans_le (congr ▸ Nat.mod_le u m)
    | succ j =>
      obtain ⟨lt,e⟩ := lift_spec unit sm
      have joined : 8*(8^j*u) ≡ 8*lowerLift m r [MOD m] := by
        calc
          _ = 8^(j+1)*u := by ring
          _ ≡ r [MOD m] := congr
          _ ≡ _ [MOD m] := e.symm
      have z := ih lt checked.2 j (by omega) u (Nat.ModEq.cancel_left_of_coprime cop joined)
      rw [show 3^(j+1)*u = 3*(3^j*u) by ring]
      omega

private theorem aligned (k u r : ℕ)
    (dv : primePower ∣ 8^(k+1)*u+1)
    (root : primePower ∣ 8^(k+1)*r+1) : u ≡ r [MOD primePower] := by
  have c : primePower.Coprime 8 := by decide +kernel
  have h := (Nat.modEq_zero_iff_dvd.mpr dv).trans (Nat.modEq_zero_iff_dvd.mpr root).symm
  exact Nat.ModEq.cancel_left_of_coprime (c.pow_right (k+1)) (Nat.ModEq.add_right_cancel' 1 h)

/-- After at least three zero steps, the necessary prime-power divisibility
forces the initial scaled weight to exceed five times the prime power. -/
theorem large_weight {k u : ℕ} (hk : 3≤k) (pos : 0<u)
    (dv : primePower ∣ 8^(k+1)*u+1) : 5*primePower < 3^k*u := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases short : j<6250
  · have d : primePower ∣ 8^(3+1)*(8^j*u)+1 := by
      convert dv using 2
      rw [show 3+j+1=3+1+j by omega,pow_add]
      ring
    have c := aligned 3 (8^j*u) initial d (by decide +kernel)
    have z := sound (m:=primePower) (by decide +kernel)
      (by decide +kernel : primePower.Coprime 8) (by decide +kernel : initial<primePower)
      checked j short u c
    rw [show 3^(3+j)*u = 27*(3^j*u) by ring]
    omega
  · have exponent : 6252 ≤ 3+j := by omega
    calc
      5*primePower < 3^6252 := by decide +kernel
      _ ≤ 3^(3+j) := Nat.pow_le_pow_right (by decide : 0<3) exponent
      _ ≤ _ := Nat.le_mul_of_pos_right _ pos

/-- Specialized lower weight tests at one and two initial zero steps. -/
theorem short_weight {k u : ℕ} (hk : k=1 ∨ k=2)
    (dv : primePower ∣ 8^(k+1)*u+1) :
    225*primePower ≤ 512*(3^k*u)+9 := by
  rcases hk with rfl|rfl
  all_goals
    have imp {r a : ℕ} (eq : a ≡ r [MOD primePower]) (lt : r<primePower) : r≤a := by
      have h : a%primePower=r%primePower := eq
      rw [Nat.mod_eq_of_lt lt] at h
      exact h ▸ Nat.mod_le a primePower
  · let r := (25*primePower-1)/64
    have cmp := imp (aligned 1 u r dv (by decide +kernel)) (by decide +kernel)
    have lo : 225*primePower ≤ 512*(3^1*r)+9 := by decide +kernel
    norm_num only [pow_one] at *
    omega
  · let r := (25*primePower-1)/512
    have cmp := imp (aligned 2 u r dv (by decide +kernel)) (by decide +kernel)
    have lo : 225*primePower ≤ 512*(3^2*r)+9 := by decide +kernel
    norm_num only [Nat.reducePow] at *
    omega

end FirstSwitch

namespace FirstSwitch

open OMA.S_oeis_a309791

/-- After k zero steps, the initial and final weights have a common positive
factor with the respective forced powers of 3 and 8. -/
private theorem zero_factors {k : ℕ} {c : ℕ → ℕ} (pos : 0 < c 0)
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1))) :
    ∃ u : ℕ, 0<u ∧ 5*c 0-2=3^k*u ∧ 5*c k-2=8^k*u := by
  have r : 3^k*(5*c k-2) = 8^k*(5*c 0-2) := ZeroRun.zero_run earlier
  have d : 3^k ∣ 5*c 0-2 := by
    apply ((by decide : Nat.Coprime 3 8).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left
    rw [←r]
    exact dvd_mul_right _ _
  obtain ⟨u,hu⟩ := d
  have positive : 0 < u := by
    by_contra! hz
    have uz : u=0 := by omega
    rw [uz,mul_zero] at hu
    omega
  refine ⟨u,positive,hu,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<3) k)
  rw [r,hu]; ring

private theorem high_consumes {x y : ℕ} (h : MapsTo 12500 x y) : primePower ∣ 8*x-3 := by
  have d := ZeroRun.consumes h
  rw [show (12500+1)/2=6250 by decide] at d
  unfold primePower
  exact d

private theorem start_pos {k : ℕ} {c : ℕ → ℕ}
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1))) (next : MapsTo 12500 (c k) (c (k+1))) :
    0 < c 0 := by
  cases k with
  | zero => exact next.1
  | succ k => exact (earlier 0 (by omega)).1

private theorem switch_data {k : ℕ} {c : ℕ → ℕ}
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1))) (next : MapsTo 12500 (c k) (c (k+1))) :
    ∃ u : ℕ, 0 < u ∧ 5*c 0-2=3^k*u ∧ primePower ∣ 8^(k+1)*u+1 := by
  obtain ⟨u,pos,hu,last⟩ := zero_factors (start_pos earlier next) earlier
  refine ⟨u,pos,hu,?_⟩
  have d : primePower ∣ 8*c k-3 := high_consumes next
  have terminal := next.1
  rw [show 8^(k+1)*u+1 = 8*(8^k*u)+1 by ring,←last,
    show 8*(5*c k-2)+1=5*(8*c k-3) by omega]
  exact dvd_mul_of_dvd_right d _

/-- Three or more initial zero steps followed by label 12,500 force the
starting state above the full prime power. -/
theorem long_prefix_height {k : ℕ} {c : ℕ → ℕ} (hk : 3 ≤ k)
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1))) (next : MapsTo 12500 (c k) (c (k+1))) :
    3^6250 < c 0 := by
  obtain ⟨u,pos,hu,d⟩ := switch_data earlier next
  have bound := large_weight hk pos d
  rw [←hu] at bound
  change primePower < c 0
  omega

/-- Exact lower bound on any start that can reach its first label 12,500
after an arbitrary number of zero steps. -/
theorem first_switch_lower_bound {k : ℕ} {c : ℕ → ℕ}
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1))) (next : MapsTo 12500 (c k) (c (k+1))) :
    (45*3^6250+203)/512 ≤ c 0 := by
  rw [show (3:ℕ)^6250=primePower from rfl]
  have hp : 27 ≤ primePower := by decide +kernel
  have hx := start_pos earlier next
  by_cases hk : 3 ≤ k
  · have high : primePower < c 0 := long_prefix_height hk earlier next
    omega
  by_cases zero : k=0
  · subst k
    have dv : primePower ∣ 8*c 0-3 := high_consumes next
    have le := Nat.le_of_dvd (by omega : 0<8*c 0-3) dv
    omega
  obtain ⟨u,_,hu,d⟩ := switch_data earlier next
  have low := short_weight (by omega : k=1 ∨ k=2) d
  rw [←hu] at low
  omega

/-- Below the first-switch threshold every trajectory uses label zero
throughout, and its length is at most the 3-adic valuation of its initial
weight. -/
theorem finite_lifetime_below_first_switch {m : ℕ} {c : ℕ → ℕ}
    (small : c 0 < (45*3^6250+203)/512)
    (walk : ∀ j < m, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo 12500 (c j) (c (j+1))) :
    (∀ j < m, MapsTo 0 (c j) (c (j+1))) ∧ m ≤ padicValNat 3 (5*c 0-2) := by
  have pure (k : ℕ) (hk : k ≤ m) : ∀ j < k, MapsTo 0 (c j) (c (j+1)) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have past := ih (by omega)
      intro j hj
      by_cases pre : j < k
      · exact past j pre
      · have e : j=k := by omega
        subst j
        exact (walk k (by omega)).elim id (fun h => (small.not_ge (first_switch_lower_bound past h)).elim)
  have all := pure m le_rfl
  refine ⟨all,?_⟩
  by_cases hz : m=0
  · omega
  have pos := (all 0 (by omega)).1
  obtain ⟨u,_,hu,_⟩ := zero_factors pos all
  exact (Nat.pow_dvd_iff_le_padicValNat (by decide : 3 ≠ 1) (by omega : 5*c 0-2 ≠ 0)).mp ⟨u,hu⟩

/-- An infinite trajectory with these two labels stays above or at the
exact first-switch threshold at every time. -/
theorem infinite_first_switch_lower_bound {c : ℕ → ℕ}
    (walk : ∀ i, MapsTo 0 (c i) (c (i+1)) ∨ MapsTo 12500 (c i) (c (i+1))) (j : ℕ) :
    (45*3^6250+203)/512 ≤ c j := by
  by_contra! small
  have h := finite_lifetime_below_first_switch (c:=fun k => c (j+k))
    (m:=padicValNat 3 (5*c j-2)+1) (by simpa only [Nat.add_zero] using small)
    (fun k _ => by simpa [Nat.add_assoc] using walk (j+k))
  simp only [Nat.add_zero, Nat.not_succ_le_self, and_false] at h

end FirstSwitch

namespace ZeroRun

open OMA.S_oeis_a309791

/-- Starting at `(45 * 3^6250 + 203) / 512`, two label-zero steps reach an
input for label 12,500. The four states are given explicitly. -/
theorem first_12500_witness :
    let P := 3^6250
    let x₀ := (45*P+203)/512
    let x₁ := (15*P+25)/64
    let x₂ := (5*P+3)/8
    let x₃ := (5*4^3125+1)/3
    MapsTo 0 x₀ x₁ ∧ MapsTo 0 x₁ x₂ ∧ MapsTo 12500 x₂ x₃ := by
  unfold MapsTo
  decide +kernel

private theorem zero_output_residue {y : ℕ} (hy : 0<y) : (6*y-2)*3%9≠0 := by
  omega

private theorem impossible_high_row {i x y : ℕ} (div : 27 ∣ 3^((i+3)/2))
    (res : (2^((i+2)/2)*(24*x-9))%27=9) (step : MapsTo i x y) : False := by
  obtain ⟨_,_,row⟩ := step
  have left : 27 ∣ (6*y-2)*3^((i+3)/2) := dvd_mul_of_dvd_right div _
  rw [row] at left
  exact (by decide : (0 : ℕ) ≠ 9) ((Nat.mod_eq_zero_of_dvd left).symm.trans res)

/-- The last state of the explicit three-step path has neither permitted successor. -/
theorem first_12500_endpoint_terminal :
    let x := (5*4^3125+1)/3
    ∀ y, ¬ MapsTo 0 x y ∧ ¬ MapsTo 12500 x y := by
  let x : ℕ := (5*4^3125+1)/3
  change ∀ y, ¬ MapsTo 0 x y ∧ ¬ MapsTo 12500 x y
  have mod9 : (2*(24*x-9))%9=0 := by decide +kernel
  have mod27 : (2^((12500+2)/2)*(24*x-9))%27=9 := by decide +kernel
  intro y
  constructor
  · rintro ⟨_,hy,h⟩
    change (6*y-2)*3=2*(24*x-9) at h
    rw [←h] at mod9
    exact zero_output_residue hy mod9
  · exact impossible_high_row (i:=12500) (x:=x) (y:=y) (by decide +kernel) mod27

end ZeroRun

namespace FirstSwitch

open OMA.S_oeis_a309791

/-- The exact least start over all finite runs of zeros ending in label 12,500. -/
theorem least_first_switch : IsLeast {x : ℕ | ∃ k : ℕ, ∃ c : ℕ → ℕ,
    c 0 = x ∧ (∀ j < k, MapsTo 0 (c j) (c (j+1))) ∧ MapsTo 12500 (c k) (c (k+1))}
    ((45*3^6250+203)/512) := by
  have witness := ZeroRun.first_12500_witness
  let c : ℕ → ℕ
    | 0 => (45*3^6250+203)/512
    | 1 => (15*3^6250+25)/64
    | 2 => (5*3^6250+3)/8
    | _ => (5*4^3125+1)/3
  constructor
  · refine ⟨2,c,rfl,?_,witness.2.2⟩
    intro j hj
    interval_cases j
    · exact witness.1
    · exact witness.2.1
  · rintro x ⟨k,c,rfl,prior,last⟩
    exact first_switch_lower_bound prior last

end FirstSwitch

namespace FirstSwitch

open OMA.S_oeis_a309791

private theorem word_endpoint_unique {w : List ℕ} {x y z : ℕ}
    (first : Follows w x y) (second : Follows w x z) : y = z := by
  induction w generalizing x with
  | nil => exact first.symm.trans second
  | cons i w ih =>
    obtain ⟨a, ha, h⟩ := first
    obtain ⟨b, hb, h'⟩ := second
    obtain rfl := (PartialBijection.outgoing_unique ha hb).2
    exact ih h h'

private theorem same_bounded_word {w : List ℕ} {x y z t : ℕ}
    (first : Follows w x z) (second : Follows w y t)
    (hx : 0 < x) (hy : 0 < y) (small : x < totalScale w) (refSmall : y < totalScale w) :
    x = y ∧ z = t := by
  have congr := Itinerary.shared_word_congruence hx hy first second
  change x % totalScale w = y % totalScale w at congr
  have eq : x = y := by simpa only [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt refSmall] using congr
  exact ⟨eq, word_endpoint_unique (eq ▸ first) second⟩

/-- In the first three possible positions for label 12,500, its small starting
states are the three successive preimages of the same terminal state. -/
theorem short_switch_starts {k : ℕ} {c : ℕ → ℕ} (short : k ≤ 2) (small : c 0 ≤ 3^6250)
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1)))
    (next : MapsTo 12500 (c k) (c (k+1))) :
    (let P := 3^6250
     (k = 0 ∧ c 0 = (5*P+3)/8) ∨ (k = 1 ∧ c 0 = (15*P+25)/64) ∨
       (k = 2 ∧ c 0 = (45*P+203)/512)) ∧ c (k+1) = (5*4^3125+1)/3 := by
  let P : ℕ := 3^6250
  let x₀ := (45*P+203)/512
  let x₁ := (15*P+25)/64
  let x₂ := (5*P+3)/8
  let x₃ := (5*4^3125+1)/3
  obtain ⟨h₀,h₁,h₂⟩ := ZeroRun.first_12500_witness
  have b : x₀ ≤ P ∧ x₁ ≤ P ∧ x₂ ≤ P := by decide +kernel
  interval_cases k
  · have big : P < totalScale [12500] := by decide +kernel
    have r := same_bounded_word (w:=[12500]) (x:=c 0) (y:=x₂) (z:=c 1) (t:=x₃)
      ⟨_,next,rfl⟩ ⟨_,h₂,rfl⟩ next.1 h₂.1 (small.trans_lt big) (b.2.2.trans_lt big)
    exact ⟨Or.inl ⟨rfl,r.1⟩,r.2⟩
  · have big : P < totalScale [0,12500] := by decide +kernel
    have step := earlier 0 (by decide)
    have r := same_bounded_word (w:=[0,12500]) (x:=c 0) (y:=x₁) (z:=c 2) (t:=x₃)
      ⟨_,step,_,next,rfl⟩ ⟨_,h₁,_,h₂,rfl⟩ step.1 h₁.1 (small.trans_lt big) (b.2.1.trans_lt big)
    exact ⟨Or.inr (Or.inl ⟨rfl,r.1⟩),r.2⟩
  · have big : P < totalScale [0,0,12500] := by decide +kernel
    have step := earlier 0 (by decide)
    have r := same_bounded_word (w:=[0,0,12500]) (x:=c 0) (y:=x₀) (z:=c 3) (t:=x₃)
      ⟨_,step,_,earlier 1 (by decide),_,next,rfl⟩ ⟨_,h₀,_,h₁,_,h₂,rfl⟩
      step.1 h₀.1 (small.trans_lt big) (b.1.trans_lt big)
    exact ⟨Or.inr (Or.inr ⟨rfl,r.1⟩),r.2⟩

end FirstSwitch

namespace FirstSwitch

open OMA.S_oeis_a309791

/-- Exactly three starting values through 3^6250 can reach label 12,500.
Each arrives at the same terminal state immediately after that label. -/
theorem small_switch_starts {k : ℕ} {c : ℕ → ℕ} (small : c 0 ≤ 3^6250)
    (earlier : ∀ j < k, MapsTo 0 (c j) (c (j+1)))
    (next : MapsTo 12500 (c k) (c (k+1))) :
    (let P := 3^6250
     (k = 0 ∧ c 0 = (5*P+3)/8) ∨ (k = 1 ∧ c 0 = (15*P+25)/64) ∨
       (k = 2 ∧ c 0 = (45*P+203)/512)) ∧ c (k+1) = (5*4^3125+1)/3 := by
  apply short_switch_starts _ small earlier next
  by_contra! long
  exact (Nat.not_lt_of_ge small) (long_prefix_height long earlier next)

/-- Every path from a positive start through 3^6250 either uses only zero
for at most the initial valuation, or stops within three steps. -/
theorem finite_lifetime_through_power {m : ℕ} {c : ℕ → ℕ} (pos : 0 < c 0) (small : c 0 ≤ 3^6250)
    (walk : ∀ j < m, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo 12500 (c j) (c (j+1))) :
    m ≤ max 3 (padicValNat 3 (5*c 0-2)) := by
  classical
  by_cases switch : ∃ j, j < m ∧ MapsTo 12500 (c j) (c (j+1))
  · let k := Nat.find switch
    obtain ⟨km, next⟩ := Nat.find_spec switch
    have earlier (j : ℕ) (hj : j < k) : MapsTo 0 (c j) (c (j+1)) := by
      have jm : j < m := hj.trans km
      exact (walk j jm).resolve_right (fun h => Nat.find_min switch hj ⟨jm,h⟩)
    obtain ⟨starts,stop⟩ := small_switch_starts small earlier next
    have short : k ≤ 2 := by
      rcases starts with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
    have stopped : m ≤ k+1 := by
      by_contra! more
      have edge := walk (k+1) more
      rw [stop] at edge
      exact edge.elim (ZeroRun.first_12500_endpoint_terminal _).1 (ZeroRun.first_12500_endpoint_terminal _).2
    exact (show m ≤ 3 by omega).trans (le_max_left ..)
  · have pure (j : ℕ) (hj : j < m) : MapsTo 0 (c j) (c (j+1)) :=
      (walk j hj).resolve_right (fun h => switch ⟨j,hj,h⟩)
    have width : 8*c 0 ≤ 3^6252 := (Nat.mul_le_mul_left 8 small).trans (by decide +kernel)
    have val := (ZeroRun.finite_lifetime (s:=6252) (m:=m) pos width (fun j hj => Or.inl (pure j hj))).2
    exact val.trans (le_max_right ..)

/-- Every state of an infinite path using these two labels exceeds 3^6250. -/
theorem infinite_state_above_power {c : ℕ → ℕ}
    (walk : ∀ j, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo 12500 (c j) (c (j+1))) (j : ℕ) :
    3^6250 < c j := by
  by_contra! small
  let bound := max 3 (padicValNat 3 (5*c j-2))
  have positive := (walk j).elim (fun h => h.1) (fun h => h.1)
  have bad := finite_lifetime_through_power (c:=fun k => c (j+k)) (m:=bound+1)
    (by simpa only [Nat.add_zero] using positive) (by simpa only [Nat.add_zero] using small) (fun k _ => by simpa [Nat.add_assoc] using walk (j+k))
  exact Nat.not_succ_le_self bound (by simpa only [bound, Nat.add_zero] using bad)

end FirstSwitch

namespace SwitchFrequency

open OMA.S_oeis_a309791
open Filter BackwardDensity Joint
open scoped Topology

/-- Starts permitting the indicated finite forward word. -/
def Cylinder (w : List ℕ) (x : ℕ) := ∃ y : ℕ, 0 < y ∧ Follows w x y

noncomputable def mass (w : List ℕ) : ℝ := 1/(totalScale w:ℝ)

def zeroPrefix (w : List ℕ) (k : ℕ) := w++List.replicate k 0

def switchWord (s : ℕ) (w : List ℕ) (k : ℕ) := zeroPrefix w k ++ [4*s]

/-- After the specified prefix, each of the next t switches is preceded by
a freely chosen finite run of zero steps. -/
def AtLeast (s : ℕ) : ℕ → List ℕ → ℕ → Prop
  | 0,w,x => Cylinder w x
  | t+1,w,x => ∃ k : ℕ, AtLeast s t (switchWord s w k) x

theorem cylinder_prefix {w v : List ℕ} {x : ℕ} (h : Cylinder (w++v) x) : Cylinder w x := by
  induction w generalizing x with
  | nil =>
    refine ⟨x,?_,rfl⟩
    obtain ⟨y,hy,e⟩ := h
    cases v with
    | nil => exact e ▸ hy
    | cons a v => exact e.choose_spec.1.1
  | cons i w ih =>
    obtain ⟨y,hy,u,edge,rest⟩ := h
    obtain ⟨z,hz,more⟩ := ih ⟨y,hy,rest⟩
    exact ⟨z,hz,u,edge,more⟩

theorem has_prefix {s t x : ℕ} {w : List ℕ} (h : AtLeast s t w x) : Cylinder w x := by
  induction t generalizing w with
  | zero => exact h
  | succ t ih =>
    obtain ⟨k,more⟩ := h
    exact cylinder_prefix (v:=List.replicate k 0) (cylinder_prefix (v:=[4*s]) (ih more))

theorem shorten {s t x : ℕ} {w : List ℕ} (h : AtLeast s (t+1) w x) : AtLeast s t w x := by
  induction t generalizing w with
  | zero => exact has_prefix h
  | succ t ih => obtain ⟨k,more⟩ := h; exact ⟨k,ih more⟩

theorem cylinder_clash {w u v : List ℕ} {i j x : ℕ} (ne : i≠j)
    (one : Cylinder (w++i::u) x) (two : Cylinder (w++j::v) x) : False := by
  induction w generalizing x with
  | nil =>
    obtain ⟨_,_,_,step,_⟩ := one
    obtain ⟨_,_,_,other,_⟩ := two
    exact ne (PartialBijection.outgoing_unique step other).1
  | cons a w ih =>
    obtain ⟨y,hy,p,step,rest⟩ := one
    obtain ⟨z,hz,q,other,more⟩ := two
    obtain rfl := (PartialBijection.outgoing_unique step other).2
    exact ih ⟨y,hy,rest⟩ ⟨z,hz,more⟩

/-- Different numbers of zeros before the first switch give disjoint
arithmetic progressions of starting states. -/
theorem first_switch_disjoint {s k l x : ℕ} (pos : 0<s) (lt : k < l) (w : List ℕ)
    (first : Cylinder (switchWord s w k) x) (second : Cylinder (switchWord s w l) x) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ l by omega)
  have rewrite : switchWord s w l = zeroPrefix w k ++ (0::(List.replicate d 0++[4*s])) := by
    rw [show l=k+(d+1) by omega]
    simp [switchWord,zeroPrefix,List.replicate_add,List.replicate_succ,List.append_assoc]
  exact cylinder_clash (by omega : 4*s≠0) first (rewrite ▸ second)

theorem delayed_prefix {s x k K : ℕ} {w : List ℕ} (le : K≤k)
    (h : Cylinder (switchWord s w k) x) : Cylinder (zeroPrefix w K) x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  have eq : switchWord s w (K+d) = zeroPrefix w K ++ (List.replicate d 0 ++ [4*s]) := by
    unfold switchWord zeroPrefix
    rw [List.replicate_add]
    simp only [List.append_assoc]
  exact cylinder_prefix (eq ▸ h)

theorem switch_modulus (s k : ℕ) :
    totalScale (switchWord s [] k)=3^(2*s+k+1) := by
  have pow : (4*s+1)/2+1=2*s+1 := by omega
  simp [switchWord,zeroPrefix,totalScale,scale,pow,List.prod_replicate,←pow_add]
  omega

/-- The exact first-switch cylinder includes the least positive representative
of a single class modulo `3^(2s+k+1)`. -/
theorem first_switch_class (s k : ℕ) :
    ∃ r < 3^(2*s+k+1), ∀ x, 0<x → (Cylinder (switchWord s [] k) x ↔
      x ≡ r [MOD 3^(2*s+k+1)]) := by
  simpa only [←switch_modulus,Cylinder] using TwoSided.starting_class (switchWord s [] k)

theorem mass_nonneg (w : List ℕ) : 0 ≤ mass w := by unfold mass; positivity

theorem zero_mass (w : List ℕ) (k : ℕ) :
    mass (zeroPrefix w k)=mass w*(1/3:ℝ)^k := by
  simp [mass,zeroPrefix,totalScale,scale,List.prod_replicate,one_div,mul_comm,inv_pow]

noncomputable def switchProbability (s : ℕ) : ℝ := 1/(2*(3:ℝ)^(2*s))

theorem switch_mass (s : ℕ) (w : List ℕ) (k : ℕ) :
    mass (switchWord s w k) = (mass w*(1/3:ℝ)^k) * ((2/3)*switchProbability s) := by
  rw [←zero_mass]
  have pow : (4*s+1)/2+1 = 2*s+1 := by omega
  simp [mass,switchWord,totalScale,scale,pow,switchProbability,pow_succ]
  ring

theorem cylinder_density (w : List ℕ) : UniformDensity (Cylinder w) (mass w) := by
  have qpos : 0<totalScale w := List.prod_pos (fun i h => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; unfold scale; positivity)
  obtain ⟨r,_,eq⟩ := TwoSided.starting_class w
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with N hN hn
  intro a
  have pos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lt : 1 < (N:ℝ)*ε := (div_lt_iff₀ he).mp (hM.trans_le (by exact_mod_cast hN))
  have bound := count_approx qpos eq a N
  change |(count (Cylinder w) a N:ℝ)-(N:ℝ)/totalScale w| ≤ 1 at bound
  rw [div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos,mul_comm ε]
  simpa only [mass,mul_one_div,one_div_mul_eq_div,div_mul_eq_mul_div,mul_one,one_mul] using
    bound.trans_lt lt

end SwitchFrequency

namespace SwitchFrequency

open Filter BackwardDensity Joint
open scoped Topology

/-- A decreasing-density family of possible omissions lets one pass from
finite prefix counts to a countable union of disjoint cylinders. -/
theorem density_sandwich {E : ℕ → Prop} {F G : ℕ → ℕ → Prop} {f g : ℕ → ℝ} {d : ℝ}
    (lower : ∀ k x, F k x → E x) (upper : ∀ k x, E x → F k x ∨ G k x)
    (hf : ∀ k, UniformDensity (F k) (f k)) (hg : ∀ k, UniformDensity (G k) (g k))
    (flim : Tendsto f atTop (𝓝 d)) (glim : Tendsto g atTop (𝓝 0)) : UniformDensity E d := by
  intro ε ep
  let e := ε/5
  have epos : 0<e := by dsimp [e]; positivity
  obtain ⟨k,hk,hj⟩ := ((Metric.tendsto_nhds.mp flim e epos).and
    (Metric.tendsto_nhds.mp glim e epos)).exists
  rw [Real.dist_eq] at hk hj
  rw [sub_zero] at hj
  filter_upwards [hf k e epos,hg k e epos] with N af ag
  intro a
  have small : count (F k) a N ≤ count E a N := by
    classical
    unfold count
    apply Finset.card_le_card
    intro x hx
    obtain ⟨r,h⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨r,lower k x h⟩
  have big : count E a N ≤ count (F k) a N + count (G k) a N := by
    classical
    simp only [count,Finset.card_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    have c := upper k x
    by_cases h : E x <;> by_cases u : F k x <;> by_cases v : G k x <;> simp_all
  have lo := div_le_div_of_nonneg_right (Nat.cast_le.mpr small : (_:ℝ)≤_) (Nat.cast_nonneg N)
  have hi := div_le_div_of_nonneg_right (Nat.cast_le.mpr big : (_:ℝ)≤_) (Nat.cast_nonneg N)
  rw [Nat.cast_add,add_div] at hi
  have f1 := abs_lt.mp hk
  have g1 := abs_lt.mp hj
  have f2 := abs_lt.mp (af a)
  have g2 := abs_lt.mp (ag a)
  apply abs_lt.mpr
  dsimp [e] at *
  constructor <;> linarith

end SwitchFrequency

namespace SwitchFrequency

open OMA.S_oeis_a309791
open Filter BackwardDensity Joint
open scoped Topology

private def truncated (s t K : ℕ) (w : List ℕ) (x : ℕ) :=
  ∃ k < K, AtLeast s t (switchWord s w k) x

private theorem truncated_law {s t : ℕ} (pos : 0<s)
    (ih : ∀ w, UniformDensity (AtLeast s t w) (mass w * switchProbability s ^ t))
    (w : List ℕ) (K : ℕ) :
    UniformDensity (truncated s t K w)
      ((mass w*switchProbability s^(t+1))*(1-(1/3:ℝ)^K)) := by
  induction K with
  | zero =>
    have empty : truncated s t 0 w = (fun _ => False) := by funext x; simp [truncated]
    rw [empty]
    simp [UniformDensity,count]
    exact fun ε he => ⟨0,fun _ _ => he⟩
  | succ K hK =>
    have dis (x) (p : truncated s t K w x) (q : AtLeast s t (switchWord s w K) x) : False := by
      obtain ⟨k,lt,h⟩ := p
      exact first_switch_disjoint pos lt w (has_prefix h) (has_prefix q)
    have decomp : truncated s t (K+1) w =
        (fun x => truncated s t K w x ∨ AtLeast s t (switchWord s w K) x) := by
      funext x
      apply propext
      constructor
      · rintro ⟨j,lt,h⟩
        by_cases e : j=K
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨j,by omega,h⟩
      · rintro (⟨j,lt,h⟩|h)
        · exact ⟨j,by omega,h⟩
        · exact ⟨K,by omega,h⟩
    rw [decomp]
    convert Joint.union_law dis hK (ih (switchWord s w K)) using 1
    rw [switch_mass,pow_succ (1/3:ℝ),pow_succ (switchProbability s)]
    ring

/-- After any specified forward prefix, the frequency of starts permitting t
further uses of label 4s (and arbitrarily many intervening zeros) is the
prefix frequency times (1/(2·3^(2s)))^t, uniformly over interval starts. -/
theorem switches_after_prefix (s : ℕ) (pos : 0<s) (t : ℕ) (w : List ℕ) :
    UniformDensity (AtLeast s t w) (mass w * switchProbability s ^ t) := by
  induction t generalizing w with
  | zero => simpa only [AtLeast,pow_zero,mul_one] using cylinder_density w
  | succ t ih =>
    let f (k : ℕ) := (mass w * switchProbability s ^ (t+1))*(1-(1/3:ℝ)^k)
    let g (k : ℕ) := mass w*(1/3:ℝ)^k
    have vanish := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/3)
      (by norm_num : (1/3:ℝ)<1)
    apply density_sandwich (F:=fun k => truncated s t k w) (G:= fun k => Cylinder (zeroPrefix w k))
      (f:=f) (g:=g)
    · rintro k x ⟨j,_,walk⟩
      exact ⟨j,walk⟩
    · rintro k x ⟨j,walk⟩
      by_cases lt : j<k
      · exact Or.inl ⟨j,lt,walk⟩
      · exact Or.inr (delayed_prefix (by omega : k≤j) (has_prefix walk))
    · exact truncated_law pos ih w
    · intro k
      simpa only [g,←zero_mass] using cylinder_density (zeroPrefix w k)
    · simpa only [f,sub_zero,mul_one] using
        (tendsto_const_nhds (x:=mass w*switchProbability s^(t+1))).mul
          ((tendsto_const_nhds (x:=(1:ℝ))).sub vanish)
    · simpa only [g,mul_zero] using (tendsto_const_nhds (x:=mass w)).mul vanish

/-- At least t uses of the designated nonzero label. -/
theorem at_least_switches_density (s : ℕ) (pos : 0<s) (t : ℕ) :
    UniformDensity (AtLeast s t []) ((1/(2*(3:ℝ)^(2*s)))^t) := by
  simpa [mass,totalScale,switchProbability] using switches_after_prefix s pos t []

/-- Exactly t nonzero labels occur in the maximal two-label itinerary,
counting only steps before it stops. -/
theorem exactly_switches_density (s : ℕ) (pos : 0<s) (t : ℕ) :
    UniformDensity (fun x => AtLeast s t [] x ∧ ¬ AtLeast s (t+1) [] x)
      ((1-switchProbability s)*switchProbability s^t) := by
  have law (k : ℕ) := switches_after_prefix s pos k []
  have h := Joint.diff_law (fun _ e => shorten e) (law t) (law (t+1))
  convert h using 1
  simp [mass,totalScale,pow_succ]
  ring

/-- All starts that can reach the nonzero label after any number of zeros. -/
theorem ever_switches_density (s : ℕ) (pos : 0<s) :
    UniformDensity (fun x => ∃ k, Cylinder (switchWord s [] k) x)
      (1/(2*(3:ℝ)^(2*s))) := by
  simpa only [AtLeast,pow_one] using at_least_switches_density s pos 1

end SwitchFrequency

namespace SwitchFrequency

open OMA.S_oeis_a309791
open Filter BackwardDensity Joint
open scoped Topology

/-- Follow the given prefix and then any n further labels from the pair. -/
def Completes (s : ℕ) : ℕ → List ℕ → ℕ → Prop
  | 0,w,x => Cylinder w x
  | n+1,w,x => Completes s n (w++[0]) x ∨ Completes s n (w++[4*s]) x

private theorem complete_prefix {s n x : ℕ} {w : List ℕ} (h : Completes s n w x) :
    Cylinder w x := by
  induction n generalizing w with
  | zero => exact h
  | succ n ih => rcases h with h|h <;> exact cylinder_prefix (ih h)

private theorem appended_edge {w : List ℕ} {i x y z : ℕ} (u : Follows w x y)
    (e : MapsTo i y z) : Follows (w++[i]) x z := by
  induction w generalizing x with
  | nil => exact ⟨z,u ▸ e,rfl⟩
  | cons a w ih => obtain ⟨v,step,rest⟩ := u; exact ⟨v,step,ih rest⟩

/-- For a fixed ordered pair of allowed labels, finite lifetime has a
geometric tail with the sum of the two individual step frequencies. -/
theorem length_density (s : ℕ) (pos : 0<s) (n : ℕ) (w : List ℕ) :
    UniformDensity (Completes s n w)
      (mass w*(1/3+(2/3)*switchProbability s)^n) := by
  induction n generalizing w with
  | zero => simpa only [Completes,pow_zero,mul_one] using cylinder_density w
  | succ n ih =>
    have dis (x : ℕ) (a : Completes s n (w++[0]) x) (b : Completes s n (w++[4*s]) x) : False := by
      have f := complete_prefix a
      have h := complete_prefix b
      exact cylinder_clash (by omega : 0≠4*s) f h
    change UniformDensity (fun x => Completes s n (w++[0]) x ∨ Completes s n (w++[4*s]) x) _
    convert Joint.union_law dis (ih (w++[0])) (ih (w++[4*s])) using 1
    have lo := zero_mass w 1
    have hi := switch_mass s w 0
    simp only [zeroPrefix,List.replicate_one,pow_one] at lo
    simp only [switchWord,zeroPrefix,List.replicate_zero,List.append_nil,pow_zero,mul_one] at hi
    rw [lo,hi,pow_succ]
    ring

/-- An infinite trajectory using just the two allowed labels. -/
def InfinitePair (s x : ℕ) := ∃ c : ℕ → ℕ, c 0=x ∧
    ∀ j, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo (4*s) (c j) (c (j+1))

private theorem infinite_completes {s : ℕ} {c : ℕ → ℕ} (n : ℕ)
    (walk : ∀ j, MapsTo 0 (c j) (c (j+1)) ∨ MapsTo (4*s) (c j) (c (j+1)))
    {w : List ℕ} {x : ℕ} (prior : Follows w x (c 0)) : Completes s n w x := by
  induction n generalizing w c with
  | zero => exact ⟨c 0,(walk 0).elim (fun h=>h.1) (fun h=>h.1),prior⟩
  | succ n ih =>
    have next (j : ℕ) := walk (j+1)
    rcases walk 0 with h|h
    · exact Or.inl (ih (c:=fun k => c (k+1)) next (appended_edge prior h))
    · exact Or.inr (ih (c:=fun k => c (k+1)) next (appended_edge prior h))

/-- Infinite pair trajectories have zero upper Banach density. -/
theorem infinite_pair_density_zero (s : ℕ) (pos : 0<s) : UniformDensity (InfinitePair s) 0 := by
  let b : ℝ := 1/3+2/3*switchProbability s
  have hp : 1 ≤ (3:ℝ)^(2*s) := one_le_pow₀ (by norm_num)
  have qle : switchProbability s ≤ 1/2 := by
    unfold switchProbability
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have bpos : 0 ≤ b := by dsimp [b,switchProbability]; positivity
  have blt : b<1 := by dsimp [b]; linarith
  apply density_sandwich (F:=fun _ _ => False) (G:=fun k => Completes s k [])
    (f:=fun _ => 0) (g:=fun k => b^k)
  · simp
  · rintro k x ⟨c,rfl,walk⟩
    exact Or.inr (infinite_completes k walk (w:=[]) rfl)
  · intro k
    simp [UniformDensity,count]
    exact fun ε he => ⟨0,fun _ _ => he⟩
  · intro k
    simpa [mass,totalScale,b] using length_density s pos k []
  · exact tendsto_const_nhds
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one bpos blt

end SwitchFrequency

namespace SwitchFrequency

open OMA.S_oeis_a309791 Joint

/-- A finite word uses labels from the specified pair only. -/
def Allowed (s : ℕ) (v : List ℕ) := ∀ i∈v, i=0 ∨ i=4*s

private theorem peel {s t : ℕ} (pos : 0<s) {v : List ℕ} (all : Allowed s v)
    (many : t+1 ≤ v.count (4*s)) :
    ∃ k : ℕ, ∃ r : List ℕ, v=List.replicate k 0 ++ (4*s)::r ∧
      Allowed s r ∧ t ≤ r.count (4*s) := by
  induction v with
  | nil => simp at many
  | cons i v ih =>
    have tail : Allowed s v := fun j hj => all j (by simp [hj])
    rcases all i (by simp) with rfl|rfl
    · have rest : t+1 ≤ v.count (4*s) := by
        simpa [List.count_cons,show 0≠4*s by omega] using many
      obtain ⟨k,r,e,ok,num⟩ := ih tail rest
      exact ⟨k+1,r,by simp [e,List.replicate_succ],ok,num⟩
    · refine ⟨0,v,by simp,tail,?_⟩
      simpa using many

/-- The renewal predicate is equivalent to ordinary finite itineraries over
the allowed labels with at least the stated number of nonzero occurrences. -/
theorem atLeast_iff_word {s : ℕ} (pos : 0<s) (t : ℕ) (w : List ℕ) (x : ℕ) :
    AtLeast s t w x ↔ ∃ v : List ℕ, Allowed s v ∧ t ≤ v.count (4*s) ∧ Cylinder (w++v) x := by
  induction t generalizing w with
  | zero =>
    constructor
    · intro h
      exact ⟨[],by simp [Allowed],by simp,by simpa only [List.append_nil,AtLeast] using h⟩
    · rintro ⟨v,_,_,e⟩
      exact cylinder_prefix e
  | succ t ih =>
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨r,all,num,e⟩ := (ih _).mp h
      refine ⟨List.replicate k 0 ++ 4*s::r,?_,?_,?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hz|hr
        · exact Or.inl (List.eq_of_mem_replicate hz)
        · rcases List.mem_cons.mp hr with he|mem
          · exact Or.inr he
          · exact all _ mem
      · simp [List.count_replicate,show 0≠4*s by omega]
        omega
      · simpa only [switchWord,zeroPrefix,List.append_assoc,List.cons_append,List.nil_append] using e
    · rintro ⟨v,all,num,e⟩
      obtain ⟨k,r,rfl,tail,sz⟩ := peel pos all num
      refine ⟨k,(ih _).mpr ⟨r,tail,sz,?_⟩⟩
      simpa only [switchWord,zeroPrefix,List.append_assoc,List.cons_append,List.nil_append] using e

/-- Starts realizing a finite two-label itinerary with t or more occurrences
of the designated label have this uniform density. -/
theorem word_count_tail_density (s : ℕ) (pos : 0<s) (t : ℕ) :
    UniformDensity (fun x => ∃ v : List ℕ, Allowed s v ∧ t ≤ v.count (4*s) ∧ Cylinder v x)
      ((1/(2*(3:ℝ)^(2*s)))^t) := by
  have e : AtLeast s t [] = (fun x => ∃ v : List ℕ, Allowed s v ∧ t ≤ v.count (4*s) ∧ Cylinder v x) := by
    funext x
    exact propext (by simpa using atLeast_iff_word pos t [] x)
  rw [←e]
  exact at_least_switches_density s pos t

end SwitchFrequency

namespace Unbounded

open OMA.S_oeis_a309791 OMA.TernaryChain OMA.TernaryChain.Bounded

/-- An infinite path may use zero and may switch freely among all labels at least I. -/
def S (I x : ℕ) : Prop := ∃ c : ℕ → ℕ, c 0 = x ∧
  ∀ n, ∃ i, (i = 0 ∨ I ≤ i) ∧ MapsTo i (c n) (c (n+1))

private theorem first_step {I x : ℕ} (h : S I x) :
    ∃ i y, (i = 0 ∨ I ≤ i) ∧ MapsTo i x y ∧ S I y := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨i, hi, hm⟩ := hc 0
  exact ⟨i, c 1, hi, hm, fun n => c (n+1), rfl, fun n => hc (n+1)⟩

noncomputable def residues (I k : ℕ) : Finset ℕ := by
  classical exact (Finset.range (3^k)).filter (fun r => ∃ x, S I x ∧ x % 3^k = r)

/-- Number of ternary residues that are actually attained by infinite starts. -/
noncomputable def R (I k : ℕ) := (residues I k).card

noncomputable def intervalCount (I a N : ℕ) : ℕ := by
  classical exact ((Finset.Ioc a (a+N)).filter (S I)).card

private theorem mem_residue {I k x : ℕ} (h : S I x) : x%3^k ∈ residues I k := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), x, h, rfl⟩

theorem R_zero (I : ℕ) : R I 0 ≤ 1 := by
  classical
  have h := Finset.card_filter_le (Finset.range (3^0)) (fun r => ∃ x, S I x ∧ x % 3^0 = r)
  simpa [R, residues] using h

theorem interval_le_R (I a N k : ℕ) (hlen : N ≤ 3^k) : intervalCount I a N ≤ R I k := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => x%3^k)
  · intro x hx
    exact mem_residue (Finset.mem_filter.mp hx).2
  · intro x hx y hy eq
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    have h : x ≡ y [MOD 3^k] := eq
    have shift := Nat.ModEq.sub_right (show a+1 ≤ x by omega) (show a+1 ≤ y by omega) h
    have := shift.eq_of_lt_of_lt (by omega) (by omega)
    omega

private theorem row {i x y : ℕ} (h : MapsTo i x y) :
    gain i*(8*x-3) = scale i*(8*y-3)+loss i := by
  have w := word_identity (w := [i]) (x := x) (y := y) ⟨y,h,rfl⟩
  simpa [totalGain,totalScale,totalLoss] using w

private theorem gain_coprime (k i : ℕ) : (3^k).Coprime (gain i) :=
  ((by decide : (3:ℕ).Coprime 2).pow_left _).pow_right _

/-- With a fixed label, the surviving digits of the successor determine the
starting residue, even when the interval is translated. -/
private theorem row_mod {i k x y x' y' : ℕ} (hk : cost i ≤ k)
    (h : MapsTo i x y) (h' : MapsTo i x' y')
    (hy : y ≡ y' [MOD 3^(k-cost i)]) : x ≡ x' [MOD 3^k] := by
  have yp := h.2.1
  have yp' := h'.2.1
  have y8 := Nat.ModEq.sub_right (show 3≤8*y by omega) (show 3≤8*y' by omega) (hy.mul_left 8)
  have step := (y8.mul_left' (scale i)).add_right (loss i)
  have eq : scale i * 3^(k-cost i) = 3^k := by
    change 3^(cost i)*3^(k-cost i) = 3^k
    rw [←pow_add, Nat.add_sub_of_le hk]
  rw [eq, ←row h, ←row h'] at step
  have sx := (Nat.ModEq.cancel_left_of_coprime (gain_coprime k i) step).add_right 3
  have xp := h.1
  have xp' := h'.1
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at sx
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : (3:ℕ).Coprime 8).pow_left _) sx

/-- All labels costing more digits than the depth force the same initial residue. -/
private theorem long_row {i k x y : ℕ} (hk : k < cost i) (h : MapsTo i x y) :
    8*x ≡ 3 [MOD 3^k] := by
  have d1 : 3^k ∣ scale i := pow_dvd_pow _ (le_of_lt hk)
  have d2 : 3^k ∣ loss i := pow_dvd_pow _ (show k ≤ (i+1)/2 by unfold cost at hk; omega)
  have d : 3^k ∣ gain i*(8*x-3) := by rw [row h]; exact dvd_add (dvd_mul_of_dvd_left d1 _) d2
  have e := (Nat.modEq_zero_iff_dvd.mpr ((gain_coprime k i).dvd_of_dvd_mul_left d)).add_right 3
  have xp := h.1
  simpa only [Nat.sub_add_cancel (show 3≤8*x by omega), Nat.zero_add] using e

private noncomputable def rowSet (I k i : ℕ) : Finset ℕ := by
  classical exact (Finset.range (3^k)).filter (fun r =>
    ∃ y, S I y ∧ ∃ x, MapsTo i x y ∧ x%3^k = r)

private theorem row_card (I k i : ℕ) (hi : cost i ≤ k) :
    (rowSet I k i).card ≤ R I (k-cost i) := by
  classical
  let U := rowSet I k i
  have witness (r : ℕ) (hr : r∈U) : ∃ y, S I y ∧ ∃ x, MapsTo i x y ∧ x%3^k = r :=
    (Finset.mem_filter.mp hr).2
  let f (r : ℕ) := if hr : r∈U then (witness r hr).choose % 3^(k-cost i) else 0
  apply Finset.card_le_card_of_injOn f
  · intro r hr
    change r ∈ U at hr
    change f r ∈ residues I (k-cost i)
    simpa only [f,dif_pos hr] using mem_residue (k := k-cost i) (witness r hr).choose_spec.1
  · intro r hr r' hr' eq
    change r ∈ U at hr
    change r' ∈ U at hr'
    obtain ⟨x,hx,ex⟩ := (witness r hr).choose_spec.2
    obtain ⟨x',hx',ex'⟩ := (witness r' hr').choose_spec.2
    simp only [f, dif_pos hr, dif_pos hr'] at eq
    rw [←ex, ←ex']
    exact row_mod hi hx hx' eq

private noncomputable def longSet (k : ℕ) : Finset ℕ := by
  classical exact (Finset.range (3^k)).filter fun r => 8*r ≡ 3 [MOD 3^k]

private theorem long_card (k : ℕ) : (longSet k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro r hr t ht
  have a := Finset.mem_filter.mp hr
  have b := Finset.mem_filter.mp ht
  have e := Nat.ModEq.cancel_left_of_coprime ((by decide : (3:ℕ).Coprime 8).pow_left k)
    (a.2.trans b.2.symm)
  exact e.eq_of_lt_of_lt (Finset.mem_range.mp a.1) (Finset.mem_range.mp b.1)


/-- At depth k+1 there is one possible overflow residue, the zero row,
and at most two inverse rows for each remaining label cost. -/
theorem R_step (I D k : ℕ) (cutoff : 2*D ≤ I+3) :
    R I (k+1) ≤ 1 + R I k + ∑ d ∈ Finset.Icc D (k+1), 2 * R I (k+1-d) := by
  classical
  let piece (d : ℕ) := if d=0 then ∅ else
    rowSet I (k+1) (2*d-3) ∪ rowSet I (k+1) (2*d-2)
  have cap (d : ℕ) (hd : d ∈ Finset.Icc D (k+1)) :
      (piece d).card ≤ 2 * R I (k+1-d) := by
    by_cases hz : d=0
    · simp [piece,hz]
    · have de1 : cost (2*d-3)=d := by unfold cost; omega
      have de2 : cost (2*d-2)=d := by unfold cost; omega
      have dK := (Finset.mem_Icc.mp hd).2
      have c1 := row_card I (k+1) (2*d-3) (by omega)
      have c2 := row_card I (k+1) (2*d-2) (by omega)
      rw [de1] at c1
      rw [de2] at c2
      simp only [piece, if_neg hz]
      exact (Finset.card_union_le _ _).trans (by omega)
  let B := (Finset.Icc D (k+1)).biUnion piece
  have sub : residues I (k+1) ⊆ (longSet (k+1) ∪ rowSet I (k+1) 0) ∪ B := by
    intro r hr
    obtain ⟨hrange,x,hx,hex⟩ := Finset.mem_filter.mp hr
    obtain ⟨i,y,hi,hm,ht⟩ := first_step hx
    have rowin : r ∈ rowSet I (k+1) i := Finset.mem_filter.mpr ⟨hrange,y,ht,x,hm,hex⟩
    by_cases hl : k+1 < cost i
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hrange,?_⟩
      have e : r ≡ x [MOD 3^(k+1)] := hex ▸ Nat.mod_modEq x _
      exact (e.mul_left 8).trans (long_row hl hm)
    · rcases hi with rfl | high
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ rowin)
      · have hd : cost i ∈ Finset.Icc D (k+1) :=
          Finset.mem_Icc.mpr ⟨by unfold cost; omega, by omega⟩
        have hp : 0 < cost i := by unfold cost; omega
        have shapes : i=2*cost i-3 ∨ i=2*cost i-2 := by unfold cost; omega
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨_,hd,?_⟩
        simp only [piece,if_neg hp.ne',Finset.mem_union]
        rcases shapes with a | b
        · exact Or.inl (a ▸ rowin)
        · exact Or.inr (b ▸ rowin)
  have ctop := Finset.card_le_card sub
  have c0 : (rowSet I (k+1) 0).card ≤ R I k := by
    simpa only [show cost 0 = 1 from rfl, Nat.add_sub_cancel] using
      row_card I (k+1) 0 (show cost 0 ≤ k+1 by change 1 ≤ k+1; omega)
  have cb : B.card ≤ ∑ d ∈ Finset.Icc D (k+1), 2 * R I (k+1-d) :=
    (Finset.card_biUnion_le ..).trans (Finset.sum_le_sum cap)
  have cu := Finset.card_union_le (longSet (k+1) ∪ rowSet I (k+1) 0) B
  have cu2 := Finset.card_union_le (longSet (k+1)) (rowSet I (k+1) 0)
  have cl := long_card (k+1)
  change (residues I (k+1)).card ≤ _
  omega

/-- Before a nonzero allowed label fits in the ternary depth, each new
digit adds at most one starting residue. -/
theorem R_short (I k : ℕ) (hk : 2*k ≤ I+1) : R I k ≤ k+1 := by
  induction k with
  | zero => exact R_zero I
  | succ k ih =>
    have step := R_step I (k+2) k (by omega)
    rw [Finset.Icc_eq_empty_of_lt (show k+1 < k+2 by omega), Finset.sum_empty] at step
    have prev := ih (by omega)
    omega

/-- The same bound holds in every translated interval of length at most 3^k. -/
theorem interval_short (I a N k : ℕ) (hlen : N ≤ 3^k) (hk : 2*k ≤ I+1) :
    intervalCount I a N ≤ k+1 :=
  (interval_le_R I a N k hlen).trans (R_short I k hk)

end Unbounded

namespace Unbounded

private theorem geometric_tail {q : ℝ} (q0 : 0≤q) (q1 : q<1) (D k : ℕ) :
    ∑ d ∈ Finset.Icc D k, q^d ≤ q^D / (1-q) := by
  rw [show Finset.Icc D k = Finset.Ico D (k+1) by ext; simp]
  exact
    (geom_sum_Ico_le_of_lt_one (m:=D) (n:=k+1) q0 q1)

/-- The single unused residue at each depth can be absorbed in the slack of the geometric sum. -/
theorem residue_envelope (R : ℕ → ℕ) (D : ℕ) (positive : 0<D) (initial : R 0≤1)
    (step : ∀ k, R (k+1) ≤ 1 + R k + ∑ d ∈ Finset.Icc D (k+1), 2*R (k+1-d))
    {z : ℝ} (hz : 1<z) (tail : 2*(z⁻¹)^D/(1-z⁻¹) ≤ (1-z⁻¹)/2) (k : ℕ) :
    (R k:ℝ) ≤ (2/(1-z⁻¹))*z^k := by
  let q := z⁻¹
  let C := 2/(1-q)
  have zp := zero_lt_one.trans hz
  have qp : 0<q := inv_pos.mpr zp
  have q1 : q<1 := inv_lt_one_of_one_lt₀ hz
  have cp : 0<C := div_pos (by norm_num) (sub_pos.mpr q1)
  have slack : C*((1-q)/2)=1 := by
    dsimp [C]; field_simp [(sub_pos.mpr q1).ne']
  change (R k:ℝ)≤C*z^k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [pow_zero,mul_one]
      have t : (1:ℝ)≤C := (le_div_iff₀ (sub_pos.mpr q1)).mpr (by linarith)
      exact (by exact_mod_cast initial : (R 0:ℝ)≤1).trans t
    | succ n =>
      let b := C*z^(n+1)
      have bp : 0<b := mul_pos cp (pow_pos zp _)
      have before : (R n:ℝ)≤b*q := by
        have eq : C*z^n=b*q := by dsimp [b,q]; rw [pow_succ]; field_simp
        exact (ih n (by omega)).trans_eq eq
      have terms (d : ℕ) (hd : d∈Finset.Icc D (n+1)) :
          (2:ℝ)*(R (n+1-d):ℝ) ≤ (2*b)*q^d := by
        obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
        have sub := ih (n+1-d) (by omega)
        have e : z^(n+1-d)=z^(n+1)*q^d := by
          rw [show z^(n+1)=z^(n+1-d)*z^d by rw [←pow_add,Nat.sub_add_cancel hi]]
          dsimp [q]; rw [inv_pow]; field_simp
        rw [e] at sub
        dsimp only [b]
        linarith only [sub]
      have sums : (∑ d ∈ Finset.Icc D (n+1), (2:ℝ)*(R (n+1-d):ℝ)) ≤ (2*b)*(q^D/(1-q)) := (Finset.sum_le_sum terms).trans (by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_tail qp.le q1 D (n+1)) (by positivity))
      have sm : (2*b)*(q^D/(1-q)) ≤ b*((1-q)/2) := by
        calc
          _ = b*(2*q^D/(1-q)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left tail bp.le
      have one : 1≤b*((1-q)/2) := by
        calc
          _ = C*((1-q)/2) := slack.symm
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right cp.le (one_le_pow₀ hz.le)) (by linarith)
      have cast := (Nat.cast_le (α:=ℝ)).mpr (step n)
      push_cast at cast
      change (R (n+1):ℝ)≤b
      nlinarith only [cast,before,sums.trans sm,one]

/-- Every positive growth exponent has a finite cutoff with enough slack for unrestricted high labels. -/
theorem exists_geometric_cutoff {z : ℝ} (hz : 1<z) :
    ∃ D : ℕ, 0<D ∧ 2*(z⁻¹)^D/(1-z⁻¹) ≤ (1-z⁻¹)/2 := by
  have zp := zero_lt_one.trans hz
  have qp : 0<1-z⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4/(1-z⁻¹)^2) hz
  refine ⟨k+1,by omega,?_⟩
  have le := hk.le.trans (pow_le_pow_right₀ hz.le (Nat.le_succ k))
  rw [div_le_iff₀ (sq_pos_of_pos qp)] at le
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ qp,div_le_iff₀ (pow_pos zp _)]
  change 4 ≤ z^(k+1)*(1-z⁻¹)^2 at le
  linarith only [show 4 ≤ 2*((1-z⁻¹)/2*(1-z⁻¹)*z^(k+1)) from le.trans_eq (by ring)]

end Unbounded

namespace Unbounded

/-- Parameters for the one-thousandth power bound with unrestricted switching
between zero and every label at least 28000. -/
theorem concrete_parameters :
    let z : ℝ := 913/912
    2*(z⁻¹)^14000/(1-z⁻¹) ≤ (1-z⁻¹)/2 ∧
    z^1000 ≤ 3 ∧ (2/(1-z⁻¹))*z ≤ 1829 := by
  let z : ℝ := 913/912
  change 2*(z⁻¹)^14000/(1-z⁻¹) ≤ (1-z⁻¹)/2 ∧
    z^1000 ≤ 3 ∧ (2/(1-z⁻¹))*z ≤ 1829
  have h10 : 1.01101 ≤ z^10 ∧ z^10 ≤ 1.01102 := by norm_num [z]
  have h100 : 1.1155 ≤ z^100 ∧ z^100 ≤ 1.1159 := by
    rw [show (100 : ℕ) = 10*10 from rfl, pow_mul]
    constructor
    · calc (1.1155 : ℝ) ≤ 1.01101^10 := by norm_num
           _ ≤ (z^10)^10 := by gcongr; exact h10.1
    · calc (z^10)^10 ≤ (1.01102 : ℝ)^10 := by gcongr; exact h10.2
           _ ≤ 1.1159 := by norm_num
  have h1000 : 2.98 ≤ z^1000 ∧ z^1000 ≤ 3 := by
    rw [show (1000 : ℕ) = 100*10 from rfl, pow_mul]
    constructor
    · calc (2.98 : ℝ) ≤ 1.1155^10 := by norm_num
           _ ≤ (z^100)^10 := by gcongr; exact h100.1
    · calc (z^100)^10 ≤ (1.1159 : ℝ)^10 := by gcongr; exact h100.2
           _ ≤ 3 := by norm_num
  have lower : 4*913^2 ≤ z^14000 := by
    rw [show (14000 : ℕ) = 1000*14 from rfl, pow_mul]
    calc (4*913^2 : ℝ) ≤ 2.98^14 := by norm_num
         _ ≤ (z^1000)^14 := by gcongr; exact h1000.1
  have tail : (z⁻¹)^14000 ≤ 1/(4*913^2) := by
    rw [inv_pow, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) lower
  have gap : 1-z⁻¹ = 1/913 := by norm_num [z]
  rw [gap]
  refine ⟨?_,h1000.2,?_⟩
  · calc 2*(z⁻¹)^14000/(1/913) ≤ 2*(1/(4*913^2))/(1/913) := by gcongr
         _ ≤ (1/913)/2 := by norm_num
  · norm_num [z]

end Unbounded

namespace Unbounded

/-- A tail estimate for the allowed ternary costs controls infinite starts even when the
chain switches between arbitrarily many different labels. -/
theorem free_switch_interval (I D : ℕ) (cutoff : 2*D ≤ I+3) (positive : 0<D) {z : ℝ}
    (hz : 1<z) (tail : 2*(z⁻¹)^D/(1-z⁻¹) ≤ (1-z⁻¹)/2) (a N : ℕ) (hN : 1≤N) :
    (intervalCount I a N:ℝ) ≤ ((2/(1-z⁻¹))*z) * (N:ℝ)^(Real.log z/Real.log 3) := by
  let α := Real.log z/Real.log 3
  have zp := zero_lt_one.trans hz
  have qp : 0<1-z⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hz)
  have a0 : 0≤α := div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^α=z := Real.rpow_logb (by norm_num) (by norm_num) zp
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ)≤N) (by norm_num : (1:ℝ)<3)
  have cover : N≤3^(k+1) := by exact_mod_cast hi.le
  have power : z^k≤(N:ℝ)^α := by
    calc
      _ = ((3:ℝ)^k)^α := by rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo a0
  calc
    _ ≤ (R I (k+1):ℝ) := by exact_mod_cast interval_le_R I a N (k+1) cover
    _ ≤ _ := residue_envelope _ D positive (R_zero I) (fun t => R_step I D t cutoff) hz tail _
    _ = ((2/(1-z⁻¹))*z)*z^k := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left power (mul_nonneg (div_nonneg (by norm_num) qp.le) zp.le)

/-- For every positive exponent there is one threshold and one constant for all intervals.
Nonzero labels along a single path may be arbitrarily large and may change on every step. -/
theorem free_switch_small_exponent {ε : ℝ} (ep : 0<ε) :
    ∃ I : ℕ, ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N → (intervalCount I a N:ℝ) ≤ C*(N:ℝ)^ε := by
  let z := (3:ℝ)^ε
  have hz : 1<z := Real.one_lt_rpow (by norm_num) ep
  obtain ⟨D,pos,tail⟩ := exists_geometric_cutoff hz
  have ex : Real.log z/Real.log 3=ε := by
    rw [show z=(3:ℝ)^ε by rfl,Real.log_rpow (by norm_num),mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  refine ⟨2*D,(2/(1-z⁻¹))*z,mul_pos (div_pos (by norm_num) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hz))) (zero_lt_one.trans hz),?_⟩
  intro a N hN
  simpa only [ex] using free_switch_interval (2*D) D (by omega) pos hz tail a N hN

end Unbounded

namespace Unbounded

/-- In an arbitrary interval of N positive starts, at most 1829 times the thousandth root
of N sustain a chain using zero and freely chosen labels at least 28000. -/
theorem free_switch_thousandth (a N : ℕ) (hN : 1 ≤ N) :
    (intervalCount 28000 a N:ℝ) ≤ 1829*(N:ℝ)^((1:ℝ)/1000) := by
  let z : ℝ := 913/912
  have hz : 1<z := by norm_num [z]
  obtain ⟨tail,power,pref⟩ := concrete_parameters
  have logs := Real.log_le_log (pow_pos (zero_lt_one.trans hz) 1000) power
  rw [Real.log_pow] at logs
  have exp : Real.log z/Real.log 3 ≤ (1:ℝ)/1000 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr
    norm_num1 at logs
    linarith
  exact (free_switch_interval 28000 14000 (by decide) (by decide) hz tail a N hN).trans
    (mul_le_mul pref (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) exp)
      (by positivity) (by norm_num))

open Classical in
/-- For the same infinite alphabet, the inverse s-powers of its infinite starts are summable for s>1/1000. -/
theorem free_switch_thousandth_summable {s : ℝ} (hs : (1:ℝ)/1000 < s) :
    Summable (fun x : ℕ => if S 28000 x then 1/(x:ℝ)^s else 0) := by
  have none : ¬ S 28000 0 := by
    rintro ⟨c,e,h⟩
    obtain ⟨i,_,hm⟩ := h 0
    rw [e] at hm
    exact (Nat.lt_irrefl 0) hm.1
  exact Bounded.summable_of_interval (S 28000) none 1829 _ (by norm_num) (by norm_num)
    free_switch_thousandth hs

/-- If an injective trajectory eventually avoids each bounded set of nonzero labels,
the inverse s-powers of its states are summable for every s>0. -/
theorem escaping_labels_summable {c labels : ℕ → ℕ} (inj : Function.Injective c)
    (walk : ∀ n, OMA.S_oeis_a309791.MapsTo (labels n) (c n) (c (n+1)))
    (escapes : ∀ I : ℕ, ∃ K : ℕ, ∀ n ≥ K, labels n=0 ∨ I≤labels n)
    {s : ℝ} (pos : 0<s) : Summable (fun n : ℕ => 1/(c n:ℝ)^s) := by
  classical
  obtain ⟨I,C,cp,bound⟩ := free_switch_small_exponent (half_pos pos)
  have none : ¬ S I 0 := by
    rintro ⟨v,e,h⟩
    obtain ⟨i,_,hm⟩ := h 0
    rw [e] at hm
    exact (Nat.lt_irrefl 0) hm.1
  have series := Bounded.summable_of_interval (S I) none C (s/2) cp.le (half_pos pos).le
    bound (half_lt_self pos)
  obtain ⟨K,late⟩ := escapes I
  have mem (n : ℕ) : S I (c (n+K)) := by
    refine ⟨fun j => c (n+K+j),by simp,?_⟩
    intro j
    exact ⟨labels (n+K+j),late _ (by omega),by simpa only [Nat.add_assoc] using walk (n+K+j)⟩
  have mono : Function.Injective (fun n : ℕ => c (n+K)) := by
    intro n m e
    exact Nat.add_right_cancel (inj e)
  have tail := series.comp_injective mono
  apply (summable_nat_add_iff K).mp
  simpa only [Function.comp_def, if_pos (mem _)] using tail

end Unbounded

namespace Bounded

open scoped Classical

/-- Starts may choose different second labels, each fixed along its own path. -/
noncomputable def shiftedPairUnion (I a N : ℕ) : ℕ :=
  ((Finset.Ioc a (a+N)).filter (fun x => ∃ i ≥ I, HasRestricted {0,i} x)).card

theorem shifted_pair_union_small_exponent {ε : ℝ} (ep : 0<ε) :
    ∃ I : ℕ, ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N → (shiftedPairUnion I a N:ℝ) ≤ C*(N:ℝ)^ε := by
  obtain ⟨I,C,cp,bound⟩ := Unbounded.free_switch_small_exponent ep
  refine ⟨I,C,cp,?_⟩
  intro a N pos
  apply le_trans _ (bound a N pos)
  exact_mod_cast (show shiftedPairUnion I a N ≤ Unbounded.intervalCount I a N by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨mem,i,hi,c,eq,walk⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨mem,c,eq,?_⟩
    intro j
    obtain ⟨b,h,map⟩ := walk j
    refine ⟨b,?_,map⟩
    rcases Finset.mem_insert.mp h with z|t
    · exact Or.inl z
    · exact Or.inr ((Finset.mem_singleton.mp t).symm ▸ hi))

private theorem lower_labels_and_tail (i₀ top a N : ℕ) :
    shiftedPairUnion i₀ a N ≤ shiftedPairUnion top a N+
      ∑ i∈Finset.Ico i₀ top, countSet {0,i} a N := by
  classical
  let A := Finset.Ico i₀ top
  let starts := fun i : ℕ => (Finset.Ioc a (a+N)).filter (HasRestricted {0,i})
  let tail := (Finset.Ioc a (a+N)).filter (fun x => ∃ i ≥ top, HasRestricted {0,i} x)
  have sub : ((Finset.Ioc a (a+N)).filter (fun x => ∃ i ≥ i₀, HasRestricted {0,i} x)) ⊆
      tail ∪ A.biUnion starts := by
    intro x h
    obtain ⟨mem,i,lo,run⟩ := Finset.mem_filter.mp h
    by_cases hi : i<top
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_Ico.mpr ⟨lo,hi⟩,Finset.mem_filter.mpr ⟨mem,run⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,i,by omega,run⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_biUnion_le) _))

/-- An exponent bound uniform for every one of the retained labels is also
an exponent bound for their translated union. -/
theorem pair_union_of_label_bounds {i₀ : ℕ} {ε A : ℝ} (ep : 0<ε) (ap : 0<A)
    (each : ∀ i ≥ i₀, ∀ a N : ℕ, 1≤N → (countSet {0,i} a N:ℝ)≤A*(N:ℝ)^ε) :
    ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N → (shiftedPairUnion i₀ a N:ℝ)≤C*(N:ℝ)^ε := by
  obtain ⟨top,K,kp,bound⟩ := shifted_pair_union_small_exponent ep
  let T := Finset.Ico i₀ top
  refine ⟨K+T.card*A,by positivity,?_⟩
  intro a N pos
  let r := (N:ℝ)^ε
  calc
    _ ≤ (shiftedPairUnion top a N:ℝ)+∑ i∈T,(countSet {0,i} a N:ℝ) := by
      exact_mod_cast lower_labels_and_tail i₀ top a N
    _ ≤ K*r+∑ _i∈T,A*r := add_le_add (bound a N pos) (Finset.sum_le_sum
      (fun i hi => each i (Finset.mem_Ico.mp hi).1 a N pos))
    _ = _ := by simp; ring

/-- The union over every second label at or above the prescribed threshold
achieves the same Kraft exponent as the pair at that threshold. -/
theorem pair_union_kraft {i₀ : ℕ} (positive : 0 < i₀) {z : ℝ} (hz : 1<z)
    (kraft : 1/z + 1/z^(cost i₀) ≤ 1) :
    ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N →
      (shiftedPairUnion i₀ a N:ℝ)≤C*(N:ℝ)^(Real.log z/Real.log 3) := by
  have zp := zero_lt_one.trans hz
  have ep := div_pos (Real.log_pos hz) (Real.log_pos (by norm_num : (1:ℝ)<3))
  have cp := div_pos (sq_pos_of_pos zp) (mul_pos (Real.exp_pos 1) (Real.log_pos hz))
  apply pair_union_of_label_bounds ep cp
  intro i hi a N hn
  have monot : cost i₀ ≤ cost i := by unfold cost; omega
  have iv := one_div_le_one_div_of_le (pow_pos zp (cost i₀)) (pow_le_pow_right₀ hz.le monot)
  exact sparse_pair_interval hz (positive.trans_le hi) (by linarith only [kraft,iv]) a N hn

/-- One uniform thousandth-power bound for the whole union, with an explicit
lower cutoff on its second label. -/
theorem pair_union_thousandth :
    ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N →
      (shiftedPairUnion 12499 a N:ℝ)≤C*(N:ℝ)^((1:ℝ)/1000) :=
  pair_union_of_label_bounds (by norm_num) (by norm_num : (0:ℝ)<337)
    (fun _ h => sparse_pair_thousandth_uniform h)

/-- Across all positive possible second labels, the exponent for translated
intervals is at most the logarithm base three of the golden ratio. -/
theorem pair_union_golden_ratio :
    ∃ C : ℝ, 0<C ∧ ∀ a N : ℕ, 1≤N →
      (shiftedPairUnion 1 a N:ℝ)≤C*(N:ℝ)^(Real.log ((1+Real.sqrt 5)/2)/Real.log 3) := by
  let z := (1+Real.sqrt 5)/2
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have pos := Real.sqrt_nonneg (5:ℝ)
  have hz : 1<z := by dsimp [z]; nlinarith
  have sq : z^2=z+1 := by dsimp [z]; nlinarith
  apply pair_union_kraft (i₀:=1) (by decide) hz
  change 1/z+1/z^2≤1
  have zp := zero_lt_one.trans hz
  field_simp [zp.ne']
  nlinarith only [sq]

end Bounded

namespace MixedBlocks

open OMA.S_oeis_a309791

private theorem zero_stretch {k x y : ℕ} (h : Follows (List.replicate k 0) x y) :
    3^k*(5*y) + 2*8^k = 8^k*(5*x) + 2*3^k := by
  induction k generalizing x with
  | zero => change x=y at h; subst y; simp
  | succ k ih =>
    rw [List.replicate_succ] at h
    obtain ⟨v,hv,ht⟩ := h
    obtain ⟨hx,hy,e⟩ := hv
    norm_num at e
    have he : 3*v+2=8*x := by omega
    have hs := ih ht
    linear_combination 3*hs + 5*8^k*he

private theorem one_stretch {m x y : ℕ} (h : Follows (List.replicate m 1) x y) :
    9^m*y = 8^m*x := by
  induction m generalizing x with
  | zero => change x=y at h; subst y; simp
  | succ m ih =>
    rw [List.replicate_succ] at h
    obtain ⟨v,hv,ht⟩ := h
    obtain ⟨hx,hy,e⟩ := hv
    norm_num at e
    have he : 9*v=8*x := by omega
    have hs := ih ht
    linear_combination 9*hs + 8^m*he

private theorem follows_join {u v : List ℕ} {x y : ℕ} (h : Follows (u++v) x y) :
    ∃ z, Follows u x z ∧ Follows v z y := by
  induction u generalizing x with
  | nil => exact ⟨x,rfl,h⟩
  | cons i u ih =>
    obtain ⟨a,ha,h⟩ := h
    obtain ⟨z,hz,hy⟩ := ih h
    exact ⟨z,⟨a,ha,hz⟩,hy⟩

/-- A closed positive walk with one nonempty run of each label produces two
strictly ordered powers whose difference is smaller than the square root of
both powers. -/
theorem single_block_power_gap {k m x : ℕ} (hk : 0 < k) (hm : 0 < m)
    (closed : Follows (List.replicate k 0 ++ List.replicate m 1) x x) :
    3^(k+2*m) < 8^(k+m) ∧ (8^(k+m)-3^(k+2*m))^2 < 3^(k+2*m) := by
  obtain ⟨y,up,dn⟩ := follows_join closed
  have xpos : 0 < x := by
    cases k with
    | zero => omega
    | succ k => rw [List.replicate_succ] at up; exact up.choose_spec.1.1
  have zu := zero_stretch up
  have od := one_stretch dn
  have dd : 8^m ∣ x := ((by decide : Nat.Coprime 8 9).pow_left _ |>.pow_right _).dvd_of_dvd_mul_left (by rw [od]; exact dvd_mul_right _ _)
  obtain ⟨z,ex⟩ := dd
  have ey : y = 9^m*z := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 8) m)
    rw [←od,ex]; ring
  have zp : 0 < z := by
    cases z with
    | zero => simp at ex; omega
    | succ z => omega
  rw [ex,ey] at zu
  let A := 8^(k+m)
  let B := 3^(k+2*m)
  have eq : 5*z*B+2*8^k=5*z*A+2*3^k := by
    dsimp only [A,B]; rw [pow_add 8,pow_add 3,pow_mul]; norm_num; linear_combination zu
  have sk : 3^k < 8^k := Nat.pow_lt_pow_left (by decide) hk.ne'
  have ba : B < A := by
    by_contra! rev
    have := Nat.mul_le_mul_left (5*z) rev
    omega
  let g := A-B
  have add : g+B=A := Nat.sub_add_cancel ba.le
  have small : 2*g < 8^k := by
    have eq' : 5*z*g+2*3^k=2*8^k := by rw [←add] at eq; nlinarith only [eq]
    have := Nat.mul_le_mul_right g (by omega : 1 ≤ z)
    nlinarith only [eq',this,show 0 < 3^k by positivity]
  have aa : A=8^k*8^m := pow_add ..
  have bb : B=3^k*9^m := by dsimp only [B]; rw [pow_add,pow_mul]; norm_num
  have half : A < 2*B := by
    have e := Nat.mul_le_mul_left (8^k) (show 0 < 8^m by positivity)
    omega
  have km : k ≤ m := by
    by_contra! bad
    obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le bad.le
    have u := Nat.pow_le_pow_left (by decide : 3 ≤ 8) d
    have v : 2*27^m ≤ 64^m := by
      have := Nat.mul_le_mul_right (27^m) (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m by omega))
      have w := Nat.pow_le_pow_left (by decide : 2*27 ≤ 64) m
      rw [mul_pow] at w
      simp only [pow_one] at this
      omega
    have lim := Nat.mul_le_mul v u
    rw [ed,pow_add] at bb aa
    rw [bb,aa] at half
    rw [show 27^m=3^m*9^m by rw [←mul_pow]; norm_num,
        show 64^m=8^m*8^m by rw [←mul_pow]; norm_num] at lim
    nlinarith only [lim,half]
  change B < A ∧ g^2 < B
  have side := Nat.pow_le_pow_right (by decide : 0 < 8) km
  have sq := Nat.mul_le_mul_left (8^k) side
  have sqg := Nat.mul_self_lt_mul_self small
  constructor
  · exact ba
  · nlinarith only [sqg,sq,aa,half]

/-- De Weger, J. Number Theory 26 (1987), Theorem 4.3(a) and Table II,
classifies close powers of 2 and 3. Its square-root gap consequence is the
explicit hypothesis for this exclusion at arbitrary periods. -/
theorem no_single_block_of_power_gap
    (classified : ∀ u v : ℕ, 2 ≤ u → 2 ≤ v → 3^v < 2^u →
      (2^u-3^v)^2 < 3^v → u=5 ∨ u=8) {k m x : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ¬ Follows (List.replicate k 0 ++ List.replicate m 1) x x := by
  intro h
  obtain ⟨lo,hi⟩ := single_block_power_gap hk hm h
  have p : 2^(3*(k+m))=8^(k+m) := by rw [pow_mul]; norm_num
  rw [← p] at lo hi
  have := classified _ _ (by omega) (by omega) lo hi
  omega

private theorem follows_pos {w : List ℕ} {x y : ℕ} (hx : 0 < x) (p : Follows w x y) : 0 < y := by
  induction w generalizing x with
  | nil => change x=y at p; omega
  | cons i w ih => obtain ⟨v,step,tail⟩ := p; exact ih step.2.1 tail

private theorem growth_bound {k x y : ℕ} (hx : 0 < x) (up : Follows (List.replicate k 0) x y) :
    5*y-2 ≤ (5*x-2)^2 := by
  have hy := follows_pos hx up
  have id := zero_stretch up
  have exact_weight : 3^k*(5*y-2)=8^k*(5*x-2) := by
    have px : 5*x-2+2=5*x := by omega
    have py : 5*y-2+2=5*y := by omega
    nth_rw 1 [←py] at id; nth_rw 1 [←px] at id
    nlinarith only [id]
  have need : 3^k ∣ 5*x-2 := by
    apply ((by decide : Nat.Coprime 3 8).pow_left k |>.pow_right k).dvd_of_dvd_mul_left
    rw [←exact_weight]; exact dvd_mul_right _ _
  have bound := Nat.le_of_dvd (by omega : 0 < 5*x-2) need
  have base := Nat.pow_le_pow_left (by decide : 8 ≤ 3*3) k
  rw [mul_pow] at base
  have rough : 5*y-2 ≤ 3^k*(5*x-2) := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 3) k)
    rw [exact_weight,←mul_assoc]
    exact Nat.mul_le_mul_right _ base
  exact rough.trans (by simpa [pow_two] using Nat.mul_le_mul_right (5*x-2) bound)

/-- Concatenate alternating runs specified by their numbers of zero and one labels. -/
def blockWord (runs : List (ℕ × ℕ)) : List ℕ :=
  runs.flatMap (fun r => List.replicate r.1 0 ++ List.replicate r.2 1)

private theorem multiple_runs {runs : List (ℕ × ℕ)} {x y : ℕ} (hx : 0 < x)
    (p : Follows (blockWord runs) x y) :
    8^(runs.map Prod.snd).sum*x ≤ y*(5*x-2)^(2^runs.length-1) := by
  induction runs generalizing x with
  | nil => change x=y at p; subst y; simp
  | cons r rs ih =>
    change Follows ((List.replicate r.1 0 ++ List.replicate r.2 1) ++ blockWord rs) x y at p
    obtain ⟨v,first,tail⟩ := follows_join p
    obtain ⟨z,up,dn⟩ := follows_join first
    have hz := follows_pos hx up
    have hv := follows_pos hz dn
    have od := one_stretch dn
    have dd : 8^r.2 ∣ v := by
      apply ((by decide : Nat.Coprime 8 9).pow_left r.2 |>.pow_right r.2).dvd_of_dvd_mul_left
      rw [od]; exact dvd_mul_right _ _
    have dv := Nat.le_of_dvd hv dd
    have vz : v ≤ z := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 8) r.2)
      rw [←od]
      exact Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 8 ≤ 9) r.2)
    have upb := growth_bound hx up
    have top : 5*v-2 ≤ (5*x-2)^2 := by omega
    let e := 2^rs.length-1
    have power := Nat.pow_le_pow_left top e
    have last := ih hv tail
    have trade : 8^r.2*8^(rs.map Prod.snd).sum ≤ y*((5*x-2)^2)^e :=
      (Nat.mul_le_mul_right _ dv).trans (by rw [mul_comm v]; exact last.trans (Nat.mul_le_mul_left y power))
    have ei : 2^(rs.length+1)-1 = 2*e+1 := by
      dsimp only [e]; rw [pow_succ]; have := pow_pos (by decide : 0 < 2) rs.length; omega
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    rw [pow_add 8,ei,pow_succ,pow_mul]
    have lim := Nat.mul_le_mul trade (by omega : x ≤ 5*x-2)
    simpa only [mul_assoc] using lim

/-- If a word made of alternating zero and one runs closes at x, the total
number of contracting labels forces x to grow exponentially at every fixed
number of runs. The inequality also applies to nonminimal lists of runs. -/
theorem contracting_count_forces_height {runs : List (ℕ × ℕ)} {x : ℕ} (hx : 0 < x)
    (p : Follows (blockWord runs) x x) :
    8^(runs.map Prod.snd).sum ≤ (5*x-2)^(2^runs.length-1) := by
  have h := multiple_runs hx p
  rw [mul_comm _ x] at h
  exact Nat.le_of_mul_le_mul_left h hx

end MixedBlocks

end OMA.TernaryChain
open OMA.TernaryChain in
theorem OMA.solution : OMA.R_oeis_a309791_R1_H2_R1.H1 := by
  classical
  intro start width hw
  apply le_trans _ (interval_bound start width hw)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  obtain ⟨mem,chain,eq,steps⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨mem,eq ▸ infinite_exceptional chain steps 0⟩
