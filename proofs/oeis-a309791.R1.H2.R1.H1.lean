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

private def cut (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (Finset.range (L+1)).biUnion (fun i =>
      (cut L (k+1-cost i)).image (List.cons i))
termination_by k => k
decreasing_by unfold cost; omega

private def length₃ (w : List ℕ) := (w.map cost).sum

private theorem cut_length (L k : ℕ) {w : List ℕ} (h : w∈cut L k) : k≤length₃ w := by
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

private theorem chain_cut (L k : ℕ) {c : ℕ → ℕ}
    (h : ∀ n, ∃ i ≤ L, MapsTo i (c n) (c (n+1))) (n : ℕ) :
    ∃ w ∈ cut L k, ∃ y, Follows w (c n) y := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    cases k with
    | zero => exact ⟨[],by simp [cut],c n,rfl⟩
    | succ k =>
      obtain ⟨i,hi,hm⟩ := h n
      obtain ⟨w,hw,y,hy⟩ := ih (k+1-cost i) (by unfold cost; omega) (n+1)
      exact ⟨i::w,by rw [cut]; exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr
        (by omega),Finset.mem_image.mpr ⟨w,hw,rfl⟩⟩,y,c (n+1),hm,hy⟩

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

private theorem count_cut (L a k : ℕ) : count L a (3^k) ≤ (cut L k).card := by
  classical
  let A := ((Finset.Ioc a (a+3^k)).filter (HasChain L))
  have chooseWord (x : ℕ) (hx : x∈A) : ∃ w∈cut L k, ∃ y, Follows w x y := by
    obtain ⟨c,rfl,hc⟩ := (Finset.mem_filter.mp hx).2
    exact chain_cut L k hc 0
  let f (x : ℕ) := if h : x∈A then (chooseWord x h).choose else []
  have hf (x : ℕ) (hx : x∈A) : f x∈cut L k ∧ ∃ y, Follows (f x) x y := by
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

private theorem cut_bound (L k : ℕ) {z : ℝ} (hz : 1<z) (hm : mass L z ≤ 1) :
    ((cut L k).card:ℝ) ≤ z^(k+cost L) := by
  have pos := hz.trans' zero_lt_one
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa [cut] using one_le_pow₀ hz.le (n := cost L)
    | succ k =>
      have child (i : ℕ) (hi : i∈Finset.range (L+1)) :
          ((cut L (k+1-cost i)).card:ℝ) ≤ z^(k+1+cost L)*(1/z^(cost i)) := by
        have ci : cost i ≤ cost L := by have := Finset.mem_range.mp hi; unfold cost; omega
        have rp : 0<z^(cost i) := pow_pos pos _
        rw [one_div,← div_eq_mul_inv,le_div_iff₀ rp]
        by_cases small : cost i ≤ k+1
        · have bound := ih (k+1-cost i) (by unfold cost; omega)
          apply (mul_le_mul_of_nonneg_right bound rp.le).trans_eq
          rw [← pow_add,show k+1-cost i+cost L+cost i=k+1+cost L by omega]
        · rw [show k+1-cost i=0 by omega,cut,Finset.card_singleton,Nat.cast_one,one_mul]
          exact pow_le_pow_right₀ hz.le (by omega)
      have total : (cut L (k+1)).card ≤ ∑ i ∈ Finset.range (L+1), (cut L (k+1-cost i)).card := by
        rw [cut]
        exact (Finset.card_biUnion_le ..).trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
      calc
        _ ≤ ∑ i ∈ Finset.range (L+1), ((cut L (k+1-cost i)).card:ℝ) := by exact_mod_cast total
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
theorem interval_of_mass (L a N : ℕ) {z : ℝ} (hz : 1<z) (hm : mass L z≤1) (hN : 1≤N) :
    (count L a N:ℝ) ≤ z^(cost L+1) * (N:ℝ)^(Real.log z/Real.log 3) := by
  let α := Real.log z / Real.log 3
  have pos : 0<z := by linarith
  have ha : 0≤α := div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num))
  have root : (3:ℝ)^α = z := Real.rpow_logb (by norm_num) (by norm_num) pos
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (by exact_mod_cast hN : (1:ℝ) ≤ N)
    (by norm_num : 1 < (3:ℝ))
  have hle : N≤3^(k+1) := by exact_mod_cast hi.le
  have hsub : count L a N ≤ count L a (3^(k+1)) := by
    classical
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc
      (by rfl) (Nat.add_le_add_left hle _)))
  have powle : z^k ≤ (N:ℝ)^α := by
    calc
      _ = ((3:ℝ)^k)^α := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),root]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) lo ha
  calc
    _ ≤ ((cut L (k+1)).card:ℝ) := by exact_mod_cast hsub.trans (count_cut L a _)
    _ ≤ _ := (cut_bound _ _ hz hm).trans (by
      rw [show k+1+cost L=cost L+1+k by omega,pow_add]
      exact mul_le_mul_of_nonneg_left powle (pow_pos pos _).le)

/-- Every finite label cap gives an explicit exponent strictly below the unrestricted Pell exponent. -/
theorem bounded_label_interval (L a N : ℕ) (hN : 1≤N) :
    (count L a N:ℝ) ≤ (labelBase L)^(cost L+1) * (N:ℝ)^(Real.log (labelBase L)/Real.log 3) :=
  interval_of_mass L a N (labelBase_bounds L).1 (labelBase_bounds L).2.2 hN

theorem exponent_strict (L : ℕ) :
    Real.log (labelBase L)/Real.log 3 < Real.log (1+Real.sqrt 2)/Real.log 3 := by
  apply div_lt_div_of_pos_right _ (Real.log_pos (by norm_num))
  exact Real.log_lt_log (zero_lt_one.trans (labelBase_bounds L).1) (labelBase_bounds L).2.1

end Bounded

namespace Bounded

open OMA.S_oeis_a309791

open Classical in
/-- The inverse s-powers of all possible infinite starts are summable for every s strictly
above the logarithmic exponent of any admissible finite-alphabet base. -/
theorem summable_of_mass (L : ℕ) {z s : ℝ} (hz : 1<z) (hm : mass L z≤1)
    (hs : Real.log z/Real.log 3<s) :
    Summable (fun x : ℕ => if HasChain L x then 1/(x:ℝ)^s else 0) := by
  classical
  let f (x : ℕ) : ℝ := if HasChain L x then 1/(x:ℝ)^s else 0
  let B := z^(cost L+1)
  let g := z/(3:ℝ)^s
  let α := Real.log z/Real.log 3
  have pos := zero_lt_one.trans hz
  have a0 : 0≤α := div_nonneg (Real.log_nonneg hz.le) (Real.log_nonneg (by norm_num))
  have s0 : 0<s := a0.trans_lt hs
  have r : (3:ℝ)^α=z := Real.rpow_logb (by norm_num) (by norm_num) pos
  have g0 : 0≤g := by dsimp [g]; positivity
  have g1 : g<1 := by
    apply (div_lt_one (by positivity : 0<(3:ℝ)^s)).mpr
    rw [← r]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
  have B0 : 0≤B := (pow_pos pos _).le
  have swap (k : ℕ) (a : ℝ) : ((3:ℝ)^k)^a=((3:ℝ)^a)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤3),mul_comm,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3)]
  have f0 (x : ℕ) : 0≤f x := by unfold f; split <;> positivity
  have shell (k a : ℕ) (ha : 3^k≤a) :
      ∑ x ∈ Finset.Ioc a (a+3^k), f x ≤ B*g^k := by
    let A := (Finset.Ioc a (a+3^k)).filter (HasChain L)
    have counts := interval_of_mass L a (3^k) hz hm (one_le_pow₀ (by decide : 1≤(3:ℕ)))
    push_cast at counts
    change (count L a (3^k):ℝ) ≤ B*((3:ℝ)^k)^α at counts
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
      _ = (count L a (3^k):ℝ)/((3:ℝ)^s)^k := by simp [A,count,nsmul_eq_mul,div_eq_mul_inv]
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
  have hz0 : ¬HasChain L 0 := by
    rintro ⟨c,e,h⟩
    obtain ⟨i,_,hm⟩ := h 0
    rw [e] at hm
    exact (Nat.lt_irrefl 0) hm.1
  calc
    _ ≤ ∑ x ∈ Finset.Icc 0 (3^k), f x := Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => f0 x)
    _ = ∑ x ∈ Finset.Ioc 0 (3^k), f x := by
      rw [← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le _)]
      simp [f,hz0]
    _ ≤ _ := (part k).trans (by
      gcongr
      exact series.sum_le_tsum _ (fun _ _ => by positivity))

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
