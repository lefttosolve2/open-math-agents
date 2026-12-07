import OMAStatements.S_oeis_a334625


namespace BarkerCycles
open OMA.S_oeis_a334625

def triple (x y z : ℕ) : Bool :=
  2*y == x+z || 2*x == y+z || 2*z == x+y

def trace : List ℕ → Bool
  | x::y::z::l => triple x y z && trace (y::z::l)
  | _ => true

lemma splitTrace (p : List ℕ) (x y : ℕ) (q : List ℕ) :
    trace (p ++ x::y::q) = (trace (p++[x,y]) && trace (x::y::q)) := by
  induction p with
  | nil => simp [trace]
  | cons a p ih =>
    cases p with
    | nil => simp [trace]
    | cons b s =>
      cases s <;> simp_all [trace, Bool.and_assoc]

private lemma shift (l : List ℕ) : trace (l.map (·+6)) = trace l := by
  induction l using trace.induct with
  | case1 x y z l ih =>
    have he : triple (x+6) (y+6) (z+6) = triple x y z := by
      unfold triple
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, beq_iff_eq]
      omega
    simpa only [List.map_cons, trace,he] using congrArg (fun t => triple x y z && t) ih
  | case2 l h =>
    rcases l with _|⟨a,_|⟨b,_|⟨d,l⟩⟩⟩ <;> first | rfl | exact False.elim (h a b d l rfl)

def extend (l : List ℕ) := [1,5,9] ++ l.map (·+6) ++ [6,4,2]
def Pattern (n m : ℕ) (l : List ℕ) : Prop :=
  (∃ p, l = 1::5::(p++[4,2])) ∧ trace l = true ∧ l.Nodup ∧
  (∀ x ∈ l, 1 ≤ x ∧ x ≤ n ∧ x ≠ 3) ∧ l.length + 1 = m

def Cert (n : ℕ) (l : List ℕ) := Pattern n n l

theorem extend_pattern {l : List ℕ} {n m : ℕ} (h : Pattern n m l) : Pattern (n+6) (m+6) (extend l) := by
  obtain ⟨⟨p,rfl⟩, ht,hn,hr,hl⟩ := h
  let c := 1::5::(p++[4,2])
  have h5 : 5 ≤ n := (hr 5 (by simp)).2.1
  have ht' := (shift c).trans ht
  have he : extend c = 1::5::9::7::11::(p.map (·+6) ++ [10,8,6,4,2]) := by
    simp [extend,c,List.map_append,List.append_assoc]
  have hu : trace (([7,11] ++ p.map (·+6)) ++ [10,8,6,4,2]) = true := by
    rw [show [10,8,6,4,2] = 10::8::[6,4,2] by rfl, splitTrace]
    have h0 : trace (([7,11] ++ p.map (·+6)) ++ [10,8]) = true := by
      simpa [c,List.map_append,List.append_assoc] using ht'
    rw [h0]; rfl
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact ⟨[9,7,11] ++ p.map (·+6) ++ [10,8,6], by simpa [c,List.append_assoc] using he⟩
  · change trace (extend c) = true
    rw [he]
    have hu' : trace (7::11::(p.map (·+6) ++ [10,8,6,4,2])) = true := by
      simpa [List.append_assoc] using hu
    change (triple 1 5 9 && (triple 5 9 7 && (triple 9 7 11 && _))) = true
    rw [hu']; decide
  · change (extend c).Nodup
    have hm : (c.map (·+6)).Nodup := hn.map (by intro a b h; dsimp at h; omega : Function.Injective (fun x : ℕ => x+6))
    have hh : ∀ x ∈ c.map (·+6), 7 ≤ x ∧ x ≠ 9 := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
      have := hr z hz
      omega
    unfold extend
    simp only [List.nodup_append]
    refine ⟨⟨by decide, hm, ?_⟩,by decide,?_⟩
    · intro a ha b hb
      have := hh b hb
      simp at ha; rcases ha with rfl|rfl|rfl <;> omega
    · intro a ha b hb
      simp only [List.mem_append] at ha
      rcases ha with ha|ha
      · simp at ha hb; omega
      · have := hh a ha; simp at hb; omega
  · intro x hx
    change x ∈ extend c at hx
    simp only [extend,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((h|h|h)|hm)|(h|h|h) <;> try omega
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    have := hr z hz
    omega
  · simp [extend] at *; omega

theorem extend_cert {l : List ℕ} {n : ℕ} (h : Cert n l) : Cert (n+6) (extend l) := extend_pattern h

end BarkerCycles


/-!
Cariboni's divisibility observation for A334625. For consecutive signed differences
of a cyclic AP arrangement, twice the next difference equals twice, minus four
times, or minus once the current difference. After clearing the dyadic denominators
with powers of -2, the normalized differences are all 1 modulo 3.
-/

namespace BarkerDivisibility

open OMA.S_oeis_a334625

private theorem scaled_steps (x : ℕ → ℤ)
    (hap : ∀ i, 2 * x (i + 1) = x i + x (i + 2) ∨
      2 * x i = x (i + 1) + x (i + 2) ∨ 2 * x (i + 2) = x i + x (i + 1))
    (n : ℕ) :
    ∃ u v : ℤ, (-2 : ℤ)^n * (x n - x 0) = u * (x 1 - x 0) ∧
      (-2 : ℤ)^n * (x (n+1) - x n) = v * (x 1 - x 0) ∧
      u % 3 = (n : ℤ) % 3 ∧ v % 3 = 1 := by
  induction n with
  | zero => exact ⟨0, 1, by simp, by simp, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, hu3, hv3⟩ := ih
    have hnext : (-2 : ℤ)^(n+1) * (x (n+1) - x 0) = (-2 * (u+v)) * (x 1 - x 0) := by
      rw [pow_succ]
      linear_combination -2 * hu - 2 * hv
    have hunext : (-2 * (u+v)) % 3 = ((n+1 : ℕ) : ℤ) % 3 := by omega
    rcases hap n with h | h | h
    · refine ⟨_, -2*v, hnext, ?_, hunext, by omega⟩
      rw [pow_succ]
      linear_combination 2 * (-2 : ℤ)^n * h - 2 * hv
    · refine ⟨_, 4*v, hnext, ?_, hunext, by omega⟩
      rw [pow_succ]
      linear_combination 2 * (-2 : ℤ)^n * h + 4 * hv
    · refine ⟨_, v, hnext, ?_, hunext, hv3⟩
      rw [pow_succ]
      linear_combination -(-2 : ℤ)^n * h + hv

theorem three_dvd_length {l : List ℕ} (hlen : 3 ≤ l.length)
    (hnd : l.Nodup) (hg : Good l) : 3 ∣ l.length := by
  let x (i : ℕ) : ℤ := l.getD (i % l.length) 0
  have hperiod : x l.length = x 0 := by simp [x]
  have hap (i : ℕ) : 2 * x (i + 1) = x i + x (i + 2) ∨
      2 * x i = x (i + 1) + x (i + 2) ∨ 2 * x (i + 2) = x i + x (i + 1) := by
    have h := hg (i % l.length) (Nat.mod_lt _ (by omega))
    simp only [AP3, Nat.mod_add_mod] at h
    dsimp [x]
    exact_mod_cast h
  have hdiff : x 1 - x 0 ≠ 0 := by
    have hne : l[1]'(by omega) ≠ l[0]'(by omega) := fun h => by
      have := hnd.getElem_inj_iff.mp h
      omega
    dsimp [x]
    rw [Nat.mod_eq_of_lt (by omega : 1 < l.length),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    omega
  obtain ⟨u, v, hu, -, hu3, -⟩ := scaled_steps x hap l.length
  rw [hperiod, sub_self, mul_zero, eq_comm] at hu
  have := (mul_eq_zero.mp hu).resolve_right hdiff
  omega

theorem upper_bound (n : ℕ) : a n ≤ 3 * (n / 3) := by
  unfold a
  apply csSup_le'
  rintro k ⟨l, hnd, hmem, rfl, hlen, hg⟩
  have hsub : l.toFinset ⊆ Finset.Icc 1 n := by
    intro x hx
    exact Finset.mem_Icc.mpr (hmem x (List.mem_toFinset.mp hx))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Nat.card_Icc] at hcard
  have := three_dvd_length hlen hnd hg
  omega

end BarkerDivisibility

namespace BarkerCycles
open OMA.S_oeis_a334625

private theorem trace_index (l : List ℕ) (h : trace l = true) (i : ℕ) (hi : i+2<l.length) :
    AP3 (l.getD i 0) (l.getD (i+1) 0) (l.getD (i+2) 0) := by
  induction i generalizing l with
  | zero =>
    rcases l with _|⟨a,_|⟨b,_|⟨c,s⟩⟩⟩ <;> simp_all [trace,triple,AP3,Bool.or_eq_true,or_assoc]
  | succ i ih =>
    cases l with
    | nil => simp at hi
    | cons a s =>
      apply ih s
      all_goals try {simp at hi; omega}
      rcases s with _|⟨b,_|⟨c,s⟩⟩ <;> simp_all [trace]

private lemma wrapped (s : List ℕ) (j : ℕ) (hj : j < (1::5::s).length+2) :
    ((1::5::s) ++ [1,5]).getD j 0 = (1::5::s).getD (j % (1::5::s).length) 0 := by
  let l := 1::5::s
  change (l++[1,5]).getD j 0 = l.getD (j%l.length) 0
  by_cases hj' : j < l.length
  · rw [List.getD_append _ _ _ _ hj',Nat.mod_eq_of_lt hj']
  have hl : 2 ≤ l.length := by simp [l]
  change j < l.length+2 at hj
  have hj' : l.length ≤ j := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj',Nat.mod_eq_sub_mod hj']
  rcases (show j-l.length=0 ∨ j-l.length=1 by omega) with h|h <;>
    rw [h,Nat.mod_eq_of_lt (by omega)] <;> rfl

private theorem finishGood {l : List ℕ} {n m : ℕ} (h : Pattern n m l) : Good (l++[3]) := by
  obtain ⟨⟨p,rfl⟩,ht,_⟩ := h
  let c := 1::5::(p++[4,2])
  let l := c++[3]
  have ht' : trace (l++[1,5]) = true := by
    have hz := splitTrace ([1,5]++p) 4 2 [3,1,5]
    have hh : trace (([1,5]++p)++[4,2]) = true := by simpa [List.append_assoc] using ht
    rw [hh] at hz
    simpa [l,c,List.append_assoc,show trace [4,2,3,1,5] = true by decide] using hz
  intro i hi
  change i < l.length at hi
  have go := trace_index _ ht' i (by simp;omega)
  have w (j : ℕ) (hj : j < l.length+2) :
      (l++[1,5]).getD j 0 = l.getD (j%l.length) 0 :=
    by
      have he : l = 1::5::(p++[4,2,3]) := by simp [l,c,List.append_assoc]
      rw [he] at hj ⊢
      exact wrapped _ j hj
  rw [w i (by omega),w (i+1) (by omega),w (i+2) (by omega),Nat.mod_eq_of_lt hi] at go
  exact go

theorem lower {l : List ℕ} {n m : ℕ} (h : Pattern n m l) : m ≤ a n := by
  have hg := finishGood h
  obtain ⟨sh,_,hn,hr,hl⟩ := h
  have hb (c : List ℕ) (hd : c.Nodup) (hc : ∀ x ∈ c, 1 ≤ x ∧ x ≤ n) : c.length ≤ n := by
    rw [←List.toFinset_card_of_nodup hd]
    have hs : c.toFinset ⊆ Finset.Icc 1 n := by
      intro x hx
      exact Finset.mem_Icc.mpr (hc x (List.mem_toFinset.mp hx))
    simpa using Finset.card_le_card hs
  have h5 : 5 ≤ n := by obtain ⟨p,rfl⟩ := sh; exact (hr 5 (by simp)).2.1
  let S := {k | ∃ c : List ℕ, c.Nodup ∧ (∀ x ∈ c, 1 ≤ x ∧ x ≤ n) ∧ c.length=k ∧ 3≤k ∧ Good c}
  have ub : ∀ k ∈ S, k ≤ n := by
    rintro k ⟨c,hd,hc,rfl,_⟩
    exact hb c hd hc
  have h3 : 3 ≤ m := by
    obtain ⟨p,rfl⟩ := sh
    simp at hl; omega
  have elem : m ∈ S := by
    refine ⟨l++[3],?_,?_,by simpa using hl,by omega,hg⟩
    · rw [List.nodup_append]
      exact ⟨hn,by decide,by simpa using fun x hx => (hr x hx).2.2⟩
    · intro x hx
      simp at hx
      rcases hx with hx|rfl
      · exact ⟨(hr x hx).1,(hr x hx).2.1⟩
      · omega
  exact le_csSup ⟨n,ub⟩ elem

theorem attain {l : List ℕ} {n : ℕ} (h : Cert n l) : a n = n := by
  apply le_antisymm _ (lower h)
  exact (BarkerDivisibility.upper_bound n).trans (by omega)
end BarkerCycles

namespace BarkerCycles
open OMA.S_oeis_a334625

/-! The 240-label starting cycle is DavidAGRG's witness from
https://github.com/lefttosolve2/open-math-agents/pull/77690 .
The nine-label example is Fausto A. C. Cariboni's on OEIS A334625, rotated to start at 1.
The repeatable six-label extension is proved in extend_cert above. -/
private def middle9 : List ℕ := [9, 7, 8, 6]
private def seed9 : List ℕ := 1::5::(middle9++[4,2])
private theorem seed9_valid : Cert 9 seed9 := by
  refine ⟨⟨middle9,rfl⟩,?_,?_,?_,?_⟩ <;> decide +kernel
private def middle240 : List ℕ := [9, 13, 11, 15, 7, 23, 39, 31, 35, 27, 43, 59, 75, 67, 71, 69, 73, 65, 57, 49, 53, 51, 55, 47, 63, 79, 95, 87, 91, 83, 99, 115, 107, 111, 103, 119, 135, 151, 143, 159, 175, 167, 183, 199, 191, 195, 187, 179, 171, 163, 155, 147, 139, 131, 123, 127, 125, 126, 124, 128, 120, 112, 104, 96, 88, 80, 84, 76, 92, 108, 100, 116, 132, 148, 164, 156, 160, 158, 162, 154, 170, 186, 178, 194, 210, 202, 218, 234, 226, 230, 222, 238, 206, 174, 190, 182, 198, 166, 134, 150, 118, 86, 102, 94, 110, 78, 46, 62, 54, 58, 50, 42, 34, 38, 30, 22, 26, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 70, 74, 66, 82, 98, 90, 106, 122, 114, 130, 146, 138, 142, 140, 144, 136, 152, 168, 184, 176, 180, 172, 188, 204, 196, 200, 192, 208, 224, 240, 232, 236, 228, 220, 212, 216, 214, 215, 213, 217, 221, 225, 229, 233, 237, 235, 239, 231, 223, 227, 219, 211, 203, 207, 205, 209, 201, 193, 197, 189, 181, 185, 177, 169, 173, 165, 157, 161, 153, 145, 149, 141, 133, 137, 129, 121, 113, 117, 109, 101, 105, 97, 89, 81, 85, 77, 93, 61, 29, 45, 37, 41, 33, 25, 17, 21, 19, 20, 18, 16, 14, 12, 10, 8, 6]
private def seed240 : List ℕ := 1::5::(middle240++[4,2])
private theorem seed240_valid : Cert 240 seed240 := by
  refine ⟨⟨middle240,rfl⟩,?_,?_,?_,?_⟩ <;> decide +kernel

theorem infinite_family {n : ℕ} {l : List ℕ} (h : Cert n l) (k : ℕ) :
    ∃ c, Cert (n+6*k) c := by
  induction k with
  | zero => exact ⟨l,by simpa using h⟩
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨extend c,by simpa [Nat.mul_succ,Nat.add_assoc] using extend_cert hc⟩

theorem full_odd (k : ℕ) : a (9+6*k) = 9+6*k := by
  obtain ⟨c,hc⟩ := infinite_family seed9_valid k
  exact attain hc

theorem full_even (k : ℕ) : a (240+6*k) = 240+6*k := by
  obtain ⟨c,hc⟩ := infinite_family seed240_valid k
  exact attain hc

end BarkerCycles


/-!
The rational generating function in Barker's A334625 conjecture forces coefficient 240
to equal 237. A full 240-cycle was previously supplied by DavidAGRG for A336351.
-/

namespace BarkerFormula

open PowerSeries OMA.S_oeis_a334625

private def blockSeries : PowerSeries ℤ := PowerSeries.mk fun n => ((n / 6 : ℕ) : ℤ) + 1

private theorem block_inverse :
    (((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) *
      (1 + X + X ^ 2) : PowerSeries ℤ)) * blockSeries = 1 := by
  let ones : PowerSeries ℤ := PowerSeries.mk fun _ => 1
  have h6 : blockSeries * (1 - X ^ 6) = ones := by
    ext n
    simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', blockSeries, ones, coeff_mk]
    split_ifs <;> omega
  have h1 : ones * (1 - X) = 1 := by
    ext n
    rw [mul_sub, mul_one, map_sub, ← pow_one (X : PowerSeries ℤ), coeff_mul_X_pow']
    simp only [ones, coeff_mk, coeff_one]
    split_ifs <;> omega
  calc
    _ = blockSeries * (1 - X ^ 6) * (1 - X) := by ring
    _ = 1 := by rw [h6, h1]

theorem disproof_of_full_cycle (hst : 240 ≤ a 240) :
    ¬ (type_of% @OMA.S_oeis_a334625.main) := by
  intro h
  let seq : PowerSeries ℤ := PowerSeries.mk (fun n => if n < 3 then 0 else (a n : ℤ))
  let g := blockSeries * X ^ 3 + blockSeries * X ^ 9 +
    blockSeries * X ^ 13 - blockSeries * X ^ 15
  have hseries : seq = g + g + g := by
    calc
      seq = seq * ((((1 - X) ^ 2 * (1 + X) * (1 - X + X ^ 2) *
        (1 + X + X ^ 2)) : PowerSeries ℤ) * blockSeries) := by rw [block_inverse, mul_one]
      _ = _ := by rw [← mul_assoc, show seq * _ = _ from h.1]; dsimp [g]; ring
  have hc := congrArg (PowerSeries.coeff 240) hseries
  norm_num [g, seq, blockSeries, coeff_mul_X_pow'] at hc
  omega

end BarkerFormula

namespace BarkerCycles
open OMA.S_oeis_a334625

theorem mono : Monotone a := by
  intro m n hmn
  unfold a
  apply csSup_le_csSup'
  · refine ⟨n,?_⟩
    rintro k ⟨l,hd,hr,rfl,_⟩
    rw [←List.toFinset_card_of_nodup hd]
    have hs : l.toFinset ⊆ Finset.Icc 1 n := by
      intro x hx
      exact Finset.mem_Icc.mpr (hr x (List.mem_toFinset.mp hx))
    simpa using Finset.card_le_card hs
  · rintro k ⟨l,hd,hr,hl,hk,hg⟩
    exact ⟨l,hd,fun x hx => ⟨(hr x hx).1, (hr x hx).2.trans hmn⟩,hl,hk,hg⟩

/-- The corrected eventual maximum, attained in all three residue classes. -/
theorem eventual_exact (n : ℕ) (hn : 237 ≤ n) : a n = 3*(n/3) := by
  apply le_antisymm (BarkerDivisibility.upper_bound n)
  let k := 3*(n/3)
  have hk : k ≤ n := by dsimp [k]; omega
  have he : a k = k := by
    by_cases h : k % 6 = 3
    · have eq : k = 9+6*((k-9)/6) := by dsimp [k] at *; omega
      simpa only [←eq] using full_odd ((k-9)/6)
    · have eq : k = 240+6*((k-240)/6) := by dsimp [k] at *; omega
      simpa only [←eq] using full_even ((k-240)/6)
  exact he.ge.trans (mono hk)
end BarkerCycles



namespace BarkerCycles
open OMA.S_oeis_a334625

-- Rotated version of Cariboni's twelve-element example in the interval [1,13].
private def sparse := [1,5,9,13,11,12,10,8,6,4,2]
private theorem sparse_valid : Pattern 13 12 sparse := by
  refine ⟨⟨[9,13,11,12,10,8,6],rfl⟩,?_,?_,?_,?_⟩ <;> decide +kernel

theorem full_minus_one (k : ℕ) : 12+6*k ≤ a (13+6*k) := by
  have all (j : ℕ) : ∃ l, Pattern (13+6*j) (12+6*j) l := by
    induction j with
    | zero => exact ⟨sparse, by simpa using sparse_valid⟩
    | succ j ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨extend c,by simpa [Nat.mul_succ,Nat.add_assoc] using extend_pattern hc⟩
  obtain ⟨c,hc⟩ := all k
  exact lower hc

/-- Outside multiples of six the corrected maximum already holds from nine onward. -/
theorem exact_off_six {n : ℕ} (hn : 9 ≤ n) (h : n % 6 ≠ 0) : a n = 3*(n/3) := by
  apply le_antisymm (BarkerDivisibility.upper_bound n)
  by_cases h' : 3 ≤ n%6
  · let k := (n-9)/6
    have e : 3*(n/3) = 9+6*k := by dsimp [k]; omega
    rw [e,←full_odd k]
    exact mono (by dsimp [k]; omega)
  · let k := (n-13)/6
    have e : 3*(n/3) = 12+6*k := by dsimp [k]; omega
    rw [e]
    exact (full_minus_one k).trans (mono (by dsimp [k]; omega))

theorem corrected_formula {n : ℕ} (hn : 235 ≤ n) : a n = 3*(n/3) := by
  by_cases h : n%6 = 0
  · exact eventual_exact n (by omega)
  · exact exact_off_six (by omega) h

end BarkerCycles


/-!
Barker's recurrence alone is incompatible with the full cycles at 9, 15 and 240.
The bounded search enumerates simple AP paths over 1 through 12 before checking
both wraparound triples. The 240-cycle comes from DavidAGRG's A336351 witness.
-/

namespace BarkerRecurrence

open OMA.S_oeis_a334625 BarkerCycles

private def paths : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (paths k).flatMap fun l =>
      ((List.range' 1 12).filter fun x => !(l.contains x) && trace (x::l)).map (·::l)

private lemma trace_tail {x : ℕ} {l : List ℕ} (ht : trace (x::l) = true) : trace l = true := by
  rcases l with _|⟨a,_|⟨b,s⟩⟩
  · rfl
  · rfl
  · exact (Bool.and_eq_true_iff.mp ht).2

private lemma mem_paths {l : List ℕ} (hd : l.Nodup)
    (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 12) (ht : trace l = true) : l ∈ paths l.length := by
  induction l with
  | nil => simp [paths]
  | cons x l ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have hbt (y) (hy : y ∈ l) := hb y (List.mem_cons_of_mem _ hy)
    have hx := hb x List.mem_cons_self
    have hm : x ∈ List.range' 1 12 := List.mem_range'.mpr ⟨x-1, by omega, by omega⟩
    exact List.mem_flatMap.mpr ⟨l, ih hd hbt (trace_tail ht), List.mem_map.mpr ⟨x,
      List.mem_filter.mpr ⟨hm, by simp [hn, ht]⟩, rfl⟩⟩

private lemma trace_of_linear (l : List ℕ)
    (h : ∀ i, i+2 < l.length → AP3 (l.getD i 0) (l.getD (i+1) 0) (l.getD (i+2) 0)) :
    trace l = true := by
  induction l using trace.induct with
  | case1 x y z l ih =>
    have hz := h 0 (by simp)
    change AP3 x y z at hz
    change (_ && _) = true
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa [AP3, triple, or_assoc] using hz, ih ?_⟩
    intro i hi
    exact h (i+1) (by simp_all)
  | case2 l hl =>
    rcases l with _|⟨x,_|⟨y,_|⟨z,s⟩⟩⟩ <;> first | rfl | exact False.elim (hl x y z s rfl)

private def closes (l : List ℕ) : Bool :=
  triple (l.getD 10 0) (l.getD 11 0) (l.getD 0 0) &&
  triple (l.getD 11 0) (l.getD 0 0) (l.getD 1 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma search : (paths 12).any closes = false := by decide +kernel

theorem no_full_twelve {l : List ℕ} (hl : l.length = 12) (hd : l.Nodup)
    (hb : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 12) (hg : Good l) : False := by
  have ht := trace_of_linear l fun i hi => by
    simpa only [Nat.mod_eq_of_lt (by omega : i+1 < l.length), Nat.mod_eq_of_lt hi] using
      hg i (by omega)
  have hm := mem_paths hd hb ht
  rw [hl] at hm
  have h10 := hg 10 (by omega)
  have h11 := hg 11 (by omega)
  have hc : closes l = true := by
    simpa [closes, triple, AP3, hl, or_assoc] using And.intro h10 h11
  have := List.any_eq_true.mpr ⟨l, hm, hc⟩
  simp [search] at this

theorem twelve_lt : a 12 < 12 := by
  suffices a 12 ≤ 11 by omega
  unfold a
  apply csSup_le'
  rintro k ⟨l,hd,hr,rfl,_,hg⟩
  have hs : l.toFinset ⊆ Finset.Icc 1 12 := by
    intro x hx
    exact Finset.mem_Icc.mpr (hr x (List.mem_toFinset.mp hx))
  have hc : l.length ≤ 12 := by
    simpa [List.toFinset_card_of_nodup hd] using Finset.card_le_card hs
  by_contra! h
  exact no_full_twelve (by omega) hd hr hg

theorem recurrence_false :
    ¬ (∀ n, 15 < n → a n + a (n-7) = a (n-1) + a (n-6)) := by
  intro hr
  have hshift (n : ℕ) (hn : 15 ≤ n) : a n = a (n-6) + 6 := by
    induction n, hn using Nat.le_induction with
    | base =>
      have h9 := full_odd 0
      have h15 := full_odd 1
      norm_num at h9 h15 ⊢
      omega
    | succ n hn ih =>
      have h := hr (n+1) (by omega)
      rw [show n+1-7 = n-6 by omega, show n+1-1 = n by omega] at h
      omega
  have prog (j : ℕ) : a (12+6*j) = a 12 + 6*j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := hshift (12+6*(j+1)) (by omega)
      rw [show 12+6*(j+1)-6 = 12+6*j by omega, ih] at h
      omega
  have h := prog 38
  have top := full_even 0
  have small := twelve_lt
  norm_num at h top
  omega

end BarkerRecurrence

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334625.main) :=
  BarkerFormula.disproof_of_full_cycle (Nat.le_of_eq (BarkerCycles.full_even 0).symm)
