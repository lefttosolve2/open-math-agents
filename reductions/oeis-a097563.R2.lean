import OMAStatements.S_oeis_a097563

/-!
A Fourier route to growth for partitions into distinct squares.

The finite prefix computation, initial growth and the inverse-sequence
argument are reused from R1 (Apache-2.0).
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/027ae4164e65d4067a70ec76bc2b2a81e0e4191f/reductions/oeis-a097563.R1.lean (via LTS Wiki)

/-!
Below we prove a weighted Fourier extraction formula and reduce the
infinite tail to two estimates on disjoint arcs. For proofs on paper
and the finite computation see desk notes 2403985 and 2404007.
-/

namespace OMA.R_oeis_a097563_R2

open Finset OMA.S_oeis_a097563

private theorem rootBound {set : Finset ℕ} {root total : ℕ} (member : root ∈ set)
    (weight : ∑ entry ∈ set, entry^2 = total) : root^2 ≤ total := by
  rw [←weight]
  exact single_le_sum (f:=fun entry : ℕ => entry^2) (fun _ _ => Nat.zero_le _) member

private theorem truncateRoots {bound total : ℕ} (beyond : total < (bound+1)^2) :
    (((Icc 1 bound).powerset.filter (fun set => ∑ entry ∈ set, entry^2 = total)).card) = r total := by
  unfold r
  congr 1
  ext set
  simp only [mem_filter,mem_powerset]
  constructor <;> rintro ⟨allowed,weight⟩ <;> refine ⟨?_,weight⟩ <;> intro root member
  · have valid := mem_Icc.mp (allowed member)
    have lower := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) root
    exact mem_Icc.mpr ⟨valid.1, lower.trans (rootBound member weight)⟩
  · have valid := mem_Icc.mp (allowed member)
    refine mem_Icc.mpr ⟨valid.1, ?_⟩
    by_contra! large
    have squared := Nat.pow_le_pow_left (show bound+1 ≤ root by omega) 2
    have within := rootBound member weight
    omega

private theorem countDigit {ι : Type*} (family : Finset ι) (weight : ι → ℕ) (base degree : ℕ)
    (room : family.card < base) :
    (∑ member ∈ family, base^(weight member)) / base^degree % base = (family.filter (fun member => weight member = degree)).card := by
  classical
  let low := ∑ member ∈ family, if weight member < degree then base^(weight member) else 0
  let high := ∑ member ∈ family, if degree < weight member then base^(weight member-(degree+1)) else 0
  let copies := (family.filter (fun member => weight member = degree)).card
  have positive : 0 < base := by omega
  have lowSmall : low < base^degree := by
    cases degree with
    | zero => simp [low]
    | succ degree =>
      calc
        low ≤ ∑ _member ∈ family, base^degree := by
          apply sum_le_sum
          intro member _
          split_ifs with smaller
          · exact Nat.pow_le_pow_right positive (by omega)
          · exact Nat.zero_le _
        _ = family.card * base^degree := by simp
        _ < base^(degree+1) := by
          rw [Nat.pow_succ, Nat.mul_comm (base^degree) base]
          exact Nat.mul_lt_mul_of_pos_right room (Nat.pow_pos positive)
  have copySmall : copies < base := (card_filter_le _ _).trans_lt room
  have numerator : (∑ member ∈ family, base^(weight member)) = low + base^degree*(copies + base*high) := by
    have copySum : copies = ∑ member ∈ family, if weight member = degree then 1 else 0 := by simp [copies]
    rw [copySum]
    simp only [low,high,Finset.mul_sum,←Finset.sum_add_distrib]
    apply sum_congr rfl
    intro member _
    rcases lt_trichotomy (weight member) degree with below | same | above
    · simp [below,ne_of_lt below,not_lt_of_ge below.le]
    · simp [same]
    · simp only [not_lt_of_ge above.le, ne_of_gt above, above, if_true, if_false, zero_add]
      rw [← Nat.mul_assoc, ← Nat.pow_succ base degree, ← Nat.pow_add]; congr 1; omega
  rw [numerator, Nat.add_mul_div_left _ _ (Nat.pow_pos positive),Nat.div_eq_of_lt lowSmall,Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt copySmall]

theorem squareDigit {base bound total : ℕ} (space : 2^bound < base) (beyond : total < (bound+1)^2) :
    (∏ root ∈ Icc 1 bound, (1+base^(root^2))) / base^total % base = r total := by
  rw [prod_one_add]
  simp only [prod_pow_eq_pow_sum]
  apply (countDigit (Icc 1 bound).powerset (fun set => ∑ entry ∈ set, entry^2) base total ?_).trans
  · exact truncateRoots beyond
  · simpa using space

private theorem cutDigit (value base : ℕ) {degree length : ℕ} (inside : degree < length) :
    (value % base^length) / base^degree % base = value / base^degree % base := by
  have factor : base^length = base^degree * (base * base^(length-(degree+1))) := by
    rw [← Nat.mul_assoc,←Nat.pow_succ,←Nat.pow_add]; congr 1; omega
  rw [factor,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]

private theorem packedLaw (bits modulus : ℕ) (packed : ℕ → ℕ) (zero : packed 0 = 1 % modulus)
    (next : ∀ depth, packed (depth+1) = (packed depth + (packed depth <<< (bits*(depth+1)^2))) % modulus) :
    ∀ depth, packed depth = (∏ root ∈ Icc 1 depth, (1+(2^bits)^(root^2))) % modulus := by
  intro depth
  induction depth with
  | zero => simpa using zero
  | succ depth previous =>
    rw [next, Nat.shiftLeft_eq, Nat.pow_mul, prod_Icc_succ_top (by omega)]
    rw [show packed depth + packed depth * (2^bits)^((depth+1)^2) = packed depth*(1+(2^bits)^((depth+1)^2)) by ring]
    rw [previous]
    exact (Nat.mod_modEq _ modulus).mul_right _

private theorem maximumSound (base : ℕ) (maximum : ℕ → ℕ → ℕ) (zero : ∀ value, maximum 0 value = value%base)
    (branch : ∀ depth value, maximum (depth+1) value =
      max (maximum depth (value % base^(2^depth))) (maximum depth (value / base^(2^depth)))) :
    ∀ depth value degree, degree < 2^depth → value / base^degree % base ≤ maximum depth value := by
  intro depth
  induction depth with
  | zero =>
    intro value degree small
    have eqn : degree=0 := by simpa using small
    simp [eqn,zero]
  | succ depth previous =>
    intro value degree inside
    rw [branch]
    by_cases low : degree < 2^depth
    · have bound := previous (value % base^(2^depth)) degree low
      rw [cutDigit value base low] at bound
      exact bound.trans (le_max_left _ _)
    · have short : degree-2^depth < 2^depth := by rw [Nat.pow_succ] at inside; omega
      have bound := previous (value/base^(2^depth)) (degree-2^depth) short
      rw [Nat.div_div_eq_div_mul,←Nat.pow_add,show 2^depth+(degree-2^depth)=degree by omega] at bound
      exact bound.trans (le_max_right _ _)

set_option maxRecDepth 8192 in
theorem finitePrefix : (∀ total < 37163, r total ≤ N₀) ∧ N₀ < r 37163 ∧ r 37161 = N₀ := by
  let base : ℕ := 2^200
  let modulus := base^37164
  let packed : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (1%modulus)
    (fun depth previous => (previous + (previous <<< (200*(depth+1)^2))) % modulus)
  let maximum : ℕ → ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ → ℕ) (fun value => value%base)
    (fun depth previous value => max (previous (value % base^(2^depth))) (previous (value / base^(2^depth))))
  have number := packedLaw 200 modulus packed rfl (fun _ => rfl) 192
  have each (total : ℕ) (bound : total < 37164) : packed 192 / base^total % base = r total := by
    rw [number]; change (_ % base^37164) / base^total % base = r total
    rw [cutDigit _ base bound]
    exact squareDigit (bound:=192) (by decide +kernel) (by omega)
  have verified : maximum 16 (packed 192 % base^37163) = N₀ ∧
      N₀ < packed 192 / base^37163 % base ∧ packed 192 / base^37161 % base = N₀ := by decide +kernel
  refine ⟨?_,by simpa only [each 37163 (by decide)] using verified.2.1,by simpa only [each 37161 (by decide)] using verified.2.2⟩
  intro total bound
  have comparison := maximumSound base maximum (fun _ => rfl) (fun _ _ => rfl) 16 (packed 192 % base^37163) total
    (by omega : total < 2^16)
  rwa [cutDigit _ base bound,each total (by omega),verified.1] at comparison

private theorem lessSound (base : ℕ) (check : ℕ → ℕ → ℕ → Bool)
    (leaf : ∀ left right, check 0 left right = decide (left%base < right%base))
    (branch : ∀ depth left right, check (depth+1) left right =
      (check depth (left%base^(2^depth)) (right%base^(2^depth)) && check depth (left/base^(2^depth)) (right/base^(2^depth)))) :
    ∀ depth left right, check depth left right = true → ∀ degree < 2^depth,
      left/base^degree%base < right/base^degree%base := by
  intro depth
  induction depth with
  | zero =>
    intro left right yes degree small
    have eqn : degree=0 := by simpa using small
    simpa [eqn,leaf] using yes
  | succ depth previous =>
    intro left right yes degree inside
    rw [branch,Bool.and_eq_true] at yes
    by_cases low : degree < 2^depth
    · have both := previous _ _ yes.1 degree low
      rwa [cutDigit left base low,cutDigit right base low] at both
    · have short : degree-2^depth < 2^depth := by rw [Nat.pow_succ] at inside; omega
      have both := previous _ _ yes.2 (degree-2^depth) short
      simpa only [Nat.div_div_eq_div_mul,←Nat.pow_add,show 2^depth+(degree-2^depth)=degree by omega] using both

set_option maxRecDepth 8192 in
theorem initialGrowth {total : ℕ} (lo : 37163 ≤ total) (hi : total < 69931) : r total < r (total+1) := by
  let base : ℕ := 2^270
  let modulus := base^69932
  let packed : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (1%modulus)
    (fun depth previous => (previous + (previous <<< (270*(depth+1)^2))) % modulus)
  let check : ℕ → ℕ → ℕ → Bool := Nat.rec (motive:=fun _ => ℕ → ℕ → Bool)
    (fun left right => decide (left%base < right%base))
    (fun depth previous left right =>
      previous (left%base^(2^depth)) (right%base^(2^depth)) && previous (left/base^(2^depth)) (right/base^(2^depth)))
  have number := packedLaw 270 modulus packed rfl (fun _ => rfl) 264
  have each (degree : ℕ) (bound : degree < 69932) : packed 264/base^degree%base = r degree := by
    rw [number]; change (_ % base^69932)/base^degree%base = r degree
    rw [cutDigit _ base bound]
    exact squareDigit (bound:=264) (by decide +kernel) (by omega)
  have confirmed : check 15 (packed 264/base^37163) (packed 264/base^37164) = true := by decide +kernel
  have result := lessSound base check (fun _ _ => rfl) (fun _ _ _ => rfl) 15 _ _ confirmed (total-37163)
    (by omega : total-37163 < 2^15)
  simpa only [Nat.div_div_eq_div_mul,← Nat.pow_add,show 37163+(total-37163)=total by omega,
    show 37164+(total-37163)=total+1 by omega,each total (by omega),each (total+1) (by omega)] using result

theorem fromGrowth (grows : ∀ total ≥ 37163, r total < r (total+1)) : type_of% @OMA.S_oeis_a097563.main := by
  classical
  have bounds := finitePrefix
  have iter (first gap : ℕ) (start : 37163 ≤ first) : r first < r (first+gap+1) := by
    induction gap with
    | zero => simpa using grows first start
    | succ gap ih => exact ih.trans (grows (first+gap+1) (by omega))
  have compare {first last : ℕ} (start : 37163 ≤ first) (order : first < last) : r first < r last := by
    have result := iter first (last-first-1) start
    rwa [show first+(last-first-1)+1=last by omega] at result
  have greater {total : ℕ} (start : 37163 ≤ total) : N₀ < r total := by
    rcases start.eq_or_lt with eqn | later
    · simpa only [←eqn] using bounds.2.1
    · exact bounds.2.1.trans (compare (le_refl _) later)
  have firstLarge {count : ℕ} (more : N₀ < count) (hit : ∃ m, r m=count) : 37163 ≤ Nat.find hit := by
    by_contra! small
    have le := bounds.1 _ small
    rw [Nat.find_spec hit] at le; omega
  constructor
  · intro count more
    by_cases hit : ∃ m, r m=count
    · right; rw [a,dif_pos hit]; exact_mod_cast firstLarge more hit
    · left; simp [a,hit]
  constructor
  · intro total start
    have hit : ∃ m, r m=r total := ⟨total,rfl⟩
    have atMost := Nat.find_min' hit (show r total=r total from rfl)
    have equals : Nat.find hit=total := by
      by_contra apart
      exact (compare (firstLarge (greater start) hit) (lt_of_le_of_ne atMost apart)).ne (Nat.find_spec hit)
    exact ⟨r total, greater start, by rw [a,dif_pos hit,equals]⟩
  · intro first last more later hasFirst hasLast
    by_cases left : ∃ m, r m=first
    · by_cases right : ∃ m, r m=last
      · rw [a,dif_pos left,a,dif_pos right]
        have p := Nat.find_spec left
        have q := Nat.find_spec right
        have indices : Nat.find left < Nat.find right := by
          by_contra! reverse
          rcases reverse.eq_or_lt with equal | less
          · rw [equal] at q; omega
          · have opposite := compare (firstLarge (more.trans later) right) less
            omega
        exact_mod_cast indices
      · simp [a,right] at hasLast
    · simp [a,left] at hasFirst

open Finset Real
open scoped BigOperators

theorem fourierCount (m : ℕ) (t : ℝ) (S : Finset (Finset ℕ)) (v : Finset ℕ → ℕ) :
    (∫ θ in (-Real.pi)..Real.pi, ∑ s ∈ S,
      (Real.exp (-t * (v s : ℝ)) * Real.cos (((v s : ℝ) - (m : ℝ)) * θ) -
       Real.exp (-t * ((v s : ℝ) + 1)) * Real.cos (((v s : ℝ) + 1 - (m : ℝ)) * θ))) =
    (2 * Real.pi * Real.exp (-t * (m : ℝ))) *
      (((S.filter (fun s => v s = m)).card : ℝ) -
       ((S.filter (fun s => v s + 1 = m)).card : ℝ)) := by
  have coeff (k : ℕ) :
      (∫ θ in (-Real.pi)..Real.pi, Real.exp (-t * (k : ℝ)) *
        Real.cos (((k : ℝ) - (m : ℝ)) * θ)) =
      if k = m then 2 * Real.pi * Real.exp (-t * (m : ℝ)) else 0 := by
    rw [intervalIntegral.integral_const_mul]
    by_cases hk : k = m
    · subst k
      simp only [if_true, sub_self, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    · have hn : (k : ℝ) - (m : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hk)
      have hs : Real.sin (((k : ℝ) - (m : ℝ)) * Real.pi) = 0 := by
        simpa only [Int.cast_sub, Int.cast_natCast] using
          Real.sin_int_mul_pi ((k : ℤ) - (m : ℤ))
      rw [if_neg hk, intervalIntegral.integral_comp_mul_left Real.cos hn, integral_cos,
        mul_neg, Real.sin_neg, hs]
      simp
  have step (s : Finset ℕ) :
      (∫ θ in (-Real.pi)..Real.pi,
        (Real.exp (-t * (v s : ℝ)) * Real.cos (((v s : ℝ) - (m : ℝ)) * θ) -
         Real.exp (-t * ((v s : ℝ) + 1)) * Real.cos (((v s : ℝ) + 1 - (m : ℝ)) * θ))) =
      (if v s = m then 2 * Real.pi * Real.exp (-t * (m : ℝ)) else 0) -
      (if v s + 1 = m then 2 * Real.pi * Real.exp (-t * (m : ℝ)) else 0) := by
    rw [intervalIntegral.integral_sub, coeff (v s)]
    · simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (fun x : ℝ =>
          (if v s = m then 2 * Real.pi * Real.exp (-t * (m : ℝ)) else 0) - x)
          (coeff (v s + 1))
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [step]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  · intro s _
    exact Continuous.intervalIntegrable (by fun_prop) _ _


/-- The remaining finite DP check, below the analytic cutoff. -/
def H1 : Prop :=
  ∀ n : ℕ, 69931 ≤ n → n < 8000000 → r n < r (n + 1)

/-- Select a scale giving a positive lower bound on the central arc. -/
def H2 : Prop :=
  ∀ m : ℕ, 8000000 < m → ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 275 ^ 2 ∧ 1 ≤ (m : ℝ) * t ∧
    let S := (Icc 1 m).powerset
    let v : Finset ℕ → ℕ := fun s => ∑ a ∈ s, a ^ 2
    let f : ℝ → ℝ := fun θ => ∑ s ∈ S,
      (Real.exp (-t * (v s : ℝ)) * Real.cos (((v s : ℝ) - (m : ℝ)) * θ) -
       Real.exp (-t * ((v s : ℝ) + 1)) * Real.cos (((v s : ℝ) + 1 - (m : ℝ)) * θ))
    let B := (∑ s ∈ S, Real.exp (-t * (v s : ℝ))) * t ^ 2 /
      (100 * Real.sqrt (Real.sqrt (1 / t)))
    B < ∫ θ in (-t)..t, f θ

/-- A uniform bound on the contribution of the complementary arcs. -/
def H3 : Prop :=
  ∀ m : ℕ, 8000000 < m → ∀ t : ℝ, 0 < t → t ≤ 1 / 275 ^ 2 → 1 ≤ (m : ℝ) * t →
    let S := (Icc 1 m).powerset
    let v : Finset ℕ → ℕ := fun s => ∑ a ∈ s, a ^ 2
    let f : ℝ → ℝ := fun θ => ∑ s ∈ S,
      (Real.exp (-t * (v s : ℝ)) * Real.cos (((v s : ℝ) - (m : ℝ)) * θ) -
       Real.exp (-t * ((v s : ℝ) + 1)) * Real.cos (((v s : ℝ) + 1 - (m : ℝ)) * θ))
    let B := (∑ s ∈ S, Real.exp (-t * (v s : ℝ))) * t ^ 2 /
      (100 * Real.sqrt (Real.sqrt (1 / t)))
    (-B) ≤ (∫ θ in (-Real.pi)..(-t), f θ) + (∫ θ in t..Real.pi, f θ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a097563.main := by
  intro mid center outer
  apply fromGrowth
  intro n hn
  by_cases short : n < 69931
  · exact initialGrowth hn short
  by_cases middle : n < 8000000
  · exact mid n (by omega) middle
  let m := n + 1
  have hm : 8000000 < m := by unfold m; omega
  obtain ⟨t, ht, small, reach, hc⟩ := center m hm
  have ho := outer m hm t ht small reach
  let S := (Icc 1 m).powerset
  let v : Finset ℕ → ℕ := fun s => ∑ a ∈ s, a ^ 2
  let f : ℝ → ℝ := fun θ => ∑ s ∈ S,
    (Real.exp (-t * (v s : ℝ)) * Real.cos (((v s : ℝ) - (m : ℝ)) * θ) -
     Real.exp (-t * ((v s : ℝ) + 1)) * Real.cos (((v s : ℝ) + 1 - (m : ℝ)) * θ))
  let B := (∑ s ∈ S, Real.exp (-t * (v s : ℝ))) * t ^ 2 /
    (100 * Real.sqrt (Real.sqrt (1 / t)))
  change B < ∫ θ in (-t)..t, f θ at hc
  change -B ≤ (∫ θ in (-Real.pi)..(-t), f θ) + (∫ θ in t..Real.pi, f θ) at ho
  have cont : Continuous f := by unfold f; fun_prop
  have add (a b c : ℝ) : (∫ θ in a..b, f θ) + (∫ θ in b..c, f θ) = (∫ θ in a..c, f θ) :=
    intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable a b) (cont.intervalIntegrable b c)
  have pos : 0 < ∫ θ in (-Real.pi)..Real.pi, f θ := by
    rw [← add (-Real.pi) t Real.pi, ← add (-Real.pi) (-t) t]
    linarith
  have first : (S.filter (fun s => v s = m)).card = r m :=
    truncateRoots (bound := m) (total := m) (by nlinarith only)
  have prev : (S.filter (fun s => v s + 1 = m)).card = r n := by
    simp only [m, Nat.add_right_cancel_iff]
    exact truncateRoots (bound := n + 1) (total := n) (by nlinarith only)
  unfold f at pos
  rw [fourierCount m t S v, first, prev] at pos
  have coeffPos : 0 < 2 * Real.pi * Real.exp (-t * (m : ℝ)) := by positivity
  have diff : 0 < (r m : ℝ) - (r n : ℝ) :=
    pos_of_mul_pos_right pos coeffPos.le
  have final : r n < r m := by exact_mod_cast sub_pos.mp diff
  exact final

end OMA.R_oeis_a097563_R2
