import OMAReductions.R_oeis_a309791_R1_H2_R1

/-! Ternary residue counts for the A309791 partial maps. Starting at 8x−3,
each division consumes one ternary digit. The two states distinguish the start
of a map from its interior. The resulting counts give an exact finite sieve,
a uniform power saving for infinite chains, and a decidable arithmetic
test for whether an individual finite map word closes. The A309791 table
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem low_states : ∀ i : Fin 5000, accepts 45 false (8*(i.val+1)-3)=false := by
  decide +kernel

theorem infinite_chain_state_gt_5000 {c : ℕ → ℕ}
    (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1))) (n : ℕ) : 5000 < c n := by
  have pos := (h n).choose_spec.1
  by_contra! le
  have no := low_states ⟨c n-1, by omega⟩
  have yes := accepts_of_survives (infinite_survives c h 45 n)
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

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem powers_gap (a : Fin 600) :
    1001 * 3^(Nat.log 3 (2^(a.val+1))) ≤ 1000*2^(a.val+1) := by
  have all : ∀ i : Fin 600, 1001*3^(Nat.log 3 (2^(i.val+1))) ≤ 1000*2^(i.val+1) := by
    decide +kernel
  exact all a

private theorem word_gap {w : List ℕ} (hw : 0 < w.length) (len : w.length ≤ 100)
    (hg : totalScale w < totalGain w) : 1001*totalScale w ≤ 1000*totalGain w := by
  obtain ⟨g,s,_⟩ := total_powers w
  have cap := sum_bound hg
  rw [g,s] at hg ⊢
  let a := halfSum w+3*w.length
  have low : 0 < a := by dsimp [a]; omega
  have high : a ≤ 600 := by dsimp [a]; omega
  have cert := powers_gap ⟨a-1,by omega⟩
  have bound : 1001 * 3^(Nat.log 3 (2^a)) ≤ 1000*2^a := by
    simpa [Nat.sub_add_cancel low] using cert
  apply le_trans _ bound
  exact Nat.mul_le_mul_left 1001 (Nat.pow_le_pow_right (by decide)
    (Nat.le_log_of_pow_le (by decide) hg.le))

private theorem edge_bound {i x y} (h : MapsTo i x y) (hy : 5000 < y) :
    120000 * (gain i * (8*x-3)) ≤ 120001 * (scale i * (8*y-3)) := by
  have row := word_identity (w := [i]) (x := x) (y := y) ⟨y,h,rfl⟩
  simp only [totalGain,totalScale,totalLoss,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,one_mul,mul_zero,add_zero] at row
  have shape : scale i = 3 * loss i := by simp [scale, loss, pow_succ, Nat.mul_comm]
  have small : 120000 ≤ 3*(8*y-3) := by omega
  rw [row,shape]
  nlinarith only [Nat.mul_le_mul_left (loss i) small]

private theorem segment_bounds {c : ℕ → ℕ}
    (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1))) (n k : ℕ) :
    ∃ w, w.length = k ∧ Follows w (c n) (c (n+k)) ∧
      120000^k*totalGain w*(8*c n-3) ≤ 120001^k*totalScale w*(8*c (n+k)-3) := by
  induction k generalizing n with
  | zero => exact ⟨[],rfl,rfl,by simp [totalGain,totalScale]⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := h n
    obtain ⟨w,hlen,walk,bound⟩ := ih (n+1)
    have edge := edge_bound hi (infinite_chain_state_gt_5000 h (n+1))
    have off : n+1+k = n+(k+1) := by omega
    rw [off] at walk bound
    refine ⟨i::w,by simp [hlen],⟨c (n+1),hi,walk⟩,?_⟩
    change 120000^(k+1)*(gain i*totalGain w)*(8*c n-3) ≤
      120001^(k+1)*(scale i*totalScale w)*(8*c (n+(k+1))-3)
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_left (120000^k*totalGain w) edge,
      Nat.mul_le_mul_left (120001*scale i) bound]

set_option maxRecDepth 5000 in
/-- No infinite trajectory can revisit a state within the next hundred maps,
with no bound on the map indices. -/
theorem no_return_within_hundred {c : ℕ → ℕ} (h : ∀ n, ∃ i, MapsTo i (c n) (c (n+1)))
    (n L : ℕ) (positive : 0 < L) (len : L ≤ 100) : c n ≠ c (n+L) := by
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
  have gap := word_gap (hw ▸ positive) (hw ▸ len) hg
  have pos := infinite_chain_state_gt_5000 h n
  have upper := Nat.le_of_mul_le_mul_right rate (by omega : 0 < 8*c n-3)
  have all : ∀ j : Fin 101, 1000*120001^j.val < 1001*120000^j.val := by decide +kernel
  have cut := all ⟨L,by omega⟩
  have ps : 0 < totalScale w := by rw [(total_powers w).2.1]; positivity
  nlinarith only [Nat.mul_le_mul_left (120000^L) gap,
    Nat.mul_le_mul_left 1000 upper,Nat.mul_lt_mul_of_pos_right cut ps]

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
hundred, regardless of the magnitude of any map index. -/
theorem no_closed_word_within_hundred {w : List ℕ} {x : ℕ} (hw : 0 < w.length)
    (len : w.length ≤ 100) : ¬ Follows w x x := by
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
  exact no_return_within_hundred h 0 w.length hw len (by simp [c])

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
