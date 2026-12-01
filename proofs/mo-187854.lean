import OMAStatements.S_mo_187854

/-!
# A computable shortest representation for binomial-shift sums

Source: Phylliida, MathOverflow 187854. The finite-search argument and earlier
checked depth and row-test results were recorded by flash631 in Left to Solve
notes 456483, 463112 and 464683. This file supplies a self-contained proof,
including computability of the row test and the optimizing search.
-/

namespace BinomialMinimum
open OMA.S_mo_187854 Polynomial

abbrev Shifts := List (ℕ × ℕ)

def height : Shifts → ℕ
  | [] => 0
  | p :: xs => max (max p.1 p.2) (height xs)

theorem height_le_iff {xs : Shifts} {n : ℕ} :
    height xs ≤ n ↔ ∀ p ∈ xs, p.1 ≤ n ∧ p.2 ≤ n := by
  induction xs with
  | nil => simp [height]
  | cons p xs ih => simp [height, ih, and_assoc]

noncomputable def row (s : ℕ) : Shifts → ℤ[X]
  | [] => 0
  | p :: xs => (X + 1) ^ (s - p.1) * X ^ p.2 + row s xs

theorem row_coeff (s r : ℕ) (xs : Shifts) (hr : ∀ p ∈ xs, p.2 ≤ r) :
    (row s xs).coeff r = (binomialSum xs s r : ℤ) := by
  induction xs with
  | nil => simp [row, binomialSum]
  | cons p xs ih =>
    have hp := hr p (by simp)
    have ht : ∀ q ∈ xs, q.2 ≤ r := fun q hq => hr q (by simp [hq])
    simp [row, coeff_mul_X_pow', hp, coeff_X_add_one_pow, ih ht, binomialSum]

theorem row_scale {d s : ℕ} (hds : d ≤ s) (xs : Shifts) (hd : ∀ p ∈ xs, p.1 ≤ d) :
    row s xs = (X + 1) ^ (s - d) * row d xs := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih =>
    have hp := hd p (by simp)
    have ht : ∀ q ∈ xs, q.1 ≤ d := fun q hq => hd q (by simp [hq])
    have hpow : s - p.1 = (s - d) + (d - p.1) := by omega
    simp only [row, hpow, pow_add, ih ht, mul_add, mul_assoc]

theorem row_natDegree_le (s bound : ℕ) (xs : Shifts) (hb : ∀ p ∈ xs, p.2 ≤ bound) :
    (row s xs).natDegree ≤ s + bound := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih =>
    have hp := hb p (by simp)
    have ht : ∀ q ∈ xs, q.2 ≤ bound := fun q hq => hb q (by simp [hq])
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_mul_le).trans
      simp only [natDegree_pow, natDegree_X, ← C_1, natDegree_X_add_C, mul_one]
      omega
    · exact ih ht

theorem xOne_deg : ((X + 1 : ℤ[X])).natDegree = 1 := by
  simpa using natDegree_X_add_C (1 : ℤ)

theorem xOne_ne : (X + 1 : ℤ[X]) ≠ 0 := by
  intro hz
  simpa [hz] using xOne_deg

theorem row_eq_from_band {xs ys : Shifts} {m : ℕ} (hx : height xs ≤ m) (hy : height ys ≤ m)
    (band : ∀ r, m ≤ r → r ≤ 3*m → binomialSum xs (2*m) r = binomialSum ys (2*m) r) :
    row m xs = row m ys := by
  let f := row m xs - row m ys
  by_contra h
  have hf : f ≠ 0 := sub_ne_zero.mpr h
  have hxB := height_le_iff.mp hx
  have hyB := height_le_iff.mp hy
  have hfdeg : f.natDegree ≤ m+m :=
    (natDegree_sub_le _ _).trans (max_le (row_natDegree_le _ _ _ (fun p hp => (hxB p hp).2))
      (row_natDegree_le _ _ _ (fun p hp => (hyB p hp).2)))
  let g := (X + 1 : ℤ[X]) ^ m * f
  have hg : g ≠ 0 := mul_ne_zero (pow_ne_zero _ xOne_ne) hf
  have hdeg : g.natDegree = m + f.natDegree := by
    rw [show g = _ from rfl, natDegree_mul (pow_ne_zero _ xOne_ne) hf, natDegree_pow, xOne_deg, mul_one]
  have hlo : m ≤ g.natDegree := by omega
  have hhi : g.natDegree ≤ 3*m := by omega
  have hrx := row_coeff (2*m) g.natDegree xs (fun p hp => (hxB p hp).2.trans hlo)
  have hry := row_coeff (2*m) g.natDegree ys (fun p hp => (hyB p hp).2.trans hlo)
  have hl := band _ hlo hhi
  have he : g = row (2*m) xs - row (2*m) ys := by
    have hm : m ≤ 2*m := by omega
    have hsub : 2*m-m=m := by omega
    rw [row_scale hm xs (fun p hp => (hxB p hp).1), row_scale hm ys (fun p hp => (hyB p hp).1), hsub]
    exact mul_sub _ _ _
  have hz : g.coeff g.natDegree = 0 := by
    conv_lhs => lhs; rw [he]
    rw [coeff_sub, hrx, hry, hl, sub_self]
  exact (leadingCoeff_ne_zero.mpr hg) hz

theorem equiv_iff_band (xs ys : Shifts) :
    let m := max (height xs) (height ys)
    equivalent xs ys ↔ ∀ r, m ≤ r → r ≤ 3*m → binomialSum xs (2*m) r = binomialSum ys (2*m) r := by
  dsimp only
  let m := max (height xs) (height ys)
  have hx : height xs ≤ m := le_max_left _ _
  have hy : height ys ≤ m := le_max_right _ _
  have hxB := height_le_iff.mp hx
  have hyB := height_le_iff.mp hy
  constructor
  · intro h r hr _
    apply h
    · intro p hp; have := hxB p hp; dsimp [m] at *; omega
    · intro p hp; have := hyB p hp; dsimp [m] at *; omega
  · intro h s r hs ht
    have hm : m ≤ s := max_le (height_le_iff.mpr (fun p hp => ⟨(hs p hp).1, (hs p hp).2.1⟩))
      (height_le_iff.mpr (fun p hp => ⟨(ht p hp).1, (ht p hp).2.1⟩))
    have he := row_eq_from_band hx hy h
    have he' : row s xs = row s ys := by
      rw [row_scale hm xs (fun p hp => (hxB p hp).1), row_scale hm ys (fun p hp => (hyB p hp).1), he]
    have hh := congrArg (fun z : ℤ[X] => z.coeff r) he'
    change (row s xs).coeff r = (row s ys).coeff r at hh
    rw [row_coeff _ _ _ (fun p hp => (hs p hp).2.2.2), row_coeff _ _ _ (fun p hp => (ht p hp).2.2.2)] at hh
    exact_mod_cast hh

end BinomialMinimum

namespace DyadicDepth

-- The scaled dyadic equality is the coordinate bound suggested by flash631.
private def mass (D : ℕ) (l : List ℕ) : ℕ :=
  (l.map (fun a => 2 ^ (D - a))).sum

private def keep (d : ℕ) (l : List ℕ) := l.filter (fun a => decide (a ≤ d))

private theorem split (d : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a ≤ d + 1) :
    mass (d + 1) l = 2 * mass d (keep d l) + l.count (d + 1) ∧
    (keep d l).length + l.count (d + 1) = l.length := by
  induction l with
  | nil => simp [mass,keep]
  | cons a l ih =>
    obtain ⟨h₁,h₂⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ha := h a (List.mem_cons_self ..)
    by_cases le : a ≤ d
    · have ne : a ≠ d + 1 := by omega
      have ex : d + 1 - a = (d-a) + 1 := by omega
      have kept : keep d (a :: l) = a :: keep d l := by simp [keep,le]
      simp only [kept, List.count_cons_of_ne ne, List.length_cons]
      simp only [mass, List.map_cons, List.sum_cons] at h₁ ⊢
      rw [ex,pow_succ]
      omega
    · have eq : a = d+1 := by omega
      subst a
      have kept : keep d ((d+1) :: l) = keep d l := by simp [keep]
      simp only [kept, List.count_cons_self, List.length_cons]
      simp only [mass, List.map_cons, List.sum_cons, Nat.sub_self, pow_zero] at h₁ ⊢
      omega

theorem bound {xs ys : List ℕ} {A D : ℕ} (hAD : A ≤ D)
    (hx : ∀ a ∈ xs, a ≤ A) (hy : ∀ a ∈ ys, a ≤ D)
    (hs : (xs.map (fun a => 2 ^ (D - a))).sum = (ys.map (fun a => 2 ^ (D-a))).sum) :
    ∀ u ∈ ys, u ≤ A + ys.length := by
  change mass D xs = mass D ys at hs
  induction D generalizing ys with
  | zero =>
    intro u hu
    have := hy u hu
    omega
  | succ d ih =>
    by_cases hA : A ≤ d
    · obtain ⟨sx,_⟩ := split d xs (fun a ha => by have := hx a ha; omega)
      have kx : keep d xs = xs := List.filter_eq_self.mpr (fun a ha => by
        simpa using (hx a ha).trans hA)
      have cx : xs.count (d+1) = 0 := List.count_eq_zero.mpr (fun h => by
        have := hx (d+1) h; omega)
      rw [kx,cx,add_zero] at sx
      obtain ⟨sy,len⟩ := split d ys hy
      let n := ys.count (d+1) / 2
      have ev : ys.count (d+1) = 2*n := by dsimp [n]; omega
      let zs := keep d ys ++ List.replicate n d
      have hz : ∀ a ∈ zs, a ≤ d := by
        intro a ha
        rcases List.mem_append.mp ha with hk|hr
        · exact of_decide_eq_true (List.mem_filter.mp hk).2
        · exact (List.eq_of_mem_replicate hr).le
      have mz : mass d zs = mass d (keep d ys) + n := by
        simp [mass,zs]
      have equal : mass d xs = mass d zs := by omega
      have induct := ih hA hz equal
      have count : zs.length = (keep d ys).length + n := by simp [zs]
      intro u hu
      by_cases small : u ≤ d
      · have mem : u ∈ zs := List.mem_append_left _ (List.mem_filter.mpr ⟨hu,by simpa using small⟩)
        have := induct u mem
        omega
      · have eq : u = d+1 := by have := hy u hu; omega
        subst u
        have positive := List.count_pos_iff.mpr hu
        have nn : n ≠ 0 := by omega
        have mem : d ∈ zs := List.mem_append_right _ (by simp [nn])
        have := induct d mem
        omega
    · intro u hu
      have := hy u hu
      omega

end DyadicDepth

namespace BinomialMinimum
open OMA.S_mo_187854 Polynomial

theorem row_eq_at {xs ys : Shifts} (h : equivalent xs ys) (d : ℕ)
    (hx : ∀ p ∈ xs, p.1 ≤ d) (hy : ∀ p ∈ ys, p.1 ≤ d) : row d xs = row d ys := by
  let m := max (height xs) (height ys)
  have hxm : height xs ≤ m := le_max_left _ _
  have hym : height ys ≤ m := le_max_right _ _
  have er := row_eq_from_band hxm hym ((equiv_iff_band xs ys).mp h)
  let k := max d m
  have hmk : m ≤ k := le_max_right _ _
  have hdk : d ≤ k := le_max_left _ _
  have ex : row k xs = row k ys := by
    rw [row_scale hmk xs (fun p hp => (height_le_iff.mp hxm p hp).1),
      row_scale hmk ys (fun p hp => (height_le_iff.mp hym p hp).1), er]
  rw [row_scale hdk xs hx, row_scale hdk ys hy] at ex
  exact mul_left_cancel₀ (pow_ne_zero _ xOne_ne) ex

theorem row_eval_one (d : ℕ) (xs : Shifts) :
    (row d xs).eval 1 = ((xs.map (fun p => 2^(d-p.1))).sum : ℕ) := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih => simp [row, ih]

theorem term_coeff_nonneg (s r : ℕ) (p : ℕ × ℕ) :
    0 ≤ (((X+1 : ℤ[X])^(s-p.1) * X^p.2).coeff r) := by
  rw [coeff_mul_X_pow']
  split <;> simp [coeff_X_add_one_pow]

theorem row_coeff_nonneg (s r : ℕ) (xs : Shifts) : 0 ≤ (row s xs).coeff r := by
  induction xs with
  | nil => simp [row]
  | cons p xs ih => simpa only [row, coeff_add] using add_nonneg (term_coeff_nonneg s r p) ih

theorem row_coeff_pos {p : ℕ × ℕ} {xs : Shifts} (hp : p ∈ xs) (s : ℕ) :
    0 < (row s xs).coeff p.2 := by
  induction xs with
  | nil => simp at hp
  | cons q xs ih =>
    rw [row, coeff_add]
    rcases List.mem_cons.mp hp with he | ht
    · subst q
      have h := row_coeff_nonneg s p.2 xs
      simp only [coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_X_add_one_pow,
        Nat.choose_zero_right, Nat.cast_one]
      omega
    · exact add_pos_of_nonneg_of_pos (term_coeff_nonneg s p.2 q) (ih ht)

def coordBound (xs : Shifts) := 2 * height xs + xs.length

theorem coordinates_le {xs ys : Shifts} (h : equivalent xs ys) (hl : ys.length ≤ xs.length) :
    ∀ p ∈ ys, p.1 ≤ coordBound xs ∧ p.2 ≤ coordBound xs := by
  let a := height xs
  let d := max a (height ys)
  have hxa := height_le_iff.mp (le_refl (height xs))
  have had : a ≤ d := le_max_left _ _
  have hyd : height ys ≤ d := le_max_right _ _
  have hyB := height_le_iff.mp hyd
  have he := row_eq_at h d (fun p hp => (hxa p hp).1.trans had) (fun p hp => (hyB p hp).1)
  have he1 := congrArg (fun z : ℤ[X] => z.eval 1) he
  change (row d xs).eval 1 = (row d ys).eval 1 at he1
  rw [row_eval_one, row_eval_one] at he1
  have hsum : ((xs.map Prod.fst).map (fun t => 2^(d-t))).sum =
      ((ys.map Prod.fst).map (fun t => 2^(d-t))).sum := by
    simp only [List.map_map, Function.comp_def]
    exact_mod_cast he1
  have hx' : ∀ t ∈ xs.map Prod.fst, t ≤ a := by
    intro t ht; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht; exact (hxa p hp).1
  have hy' : ∀ t ∈ ys.map Prod.fst, t ≤ d := by
    intro t ht; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht; exact (hyB p hp).1
  have dep := DyadicDepth.bound had hx' hy' hsum
  let k := a + xs.length
  have hyK (p) (hp : p ∈ ys) : p.1 ≤ k := by
    have hh := dep p.1 (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simp only [List.length_map] at hh
    dsimp [k]; omega
  have ex := row_eq_at h k (fun p hp => (hxa p hp).1.trans (Nat.le_add_right _ _)) hyK
  intro p hp
  have hb := le_natDegree_of_ne_zero (ne_of_gt (row_coeff_pos hp k))
  rw [← ex] at hb
  have hd := row_natDegree_le k a xs (fun q hq => (hxa q hq).2)
  have ha := hyK p hp
  dsimp [coordBound, k, a] at *
  omega

end BinomialMinimum

namespace BinomialMinimum
open OMA.S_mo_187854

theorem primrec_height : Primrec height := by
  let State := Shifts × ((ℕ × ℕ) × ℕ)
  have pairMax : Primrec (fun q : State => max q.2.1.1 q.2.1.2) :=
    Primrec.comp Primrec.nat_max (Primrec.fst.comp Primrec.snd)
  have step : Primrec (fun q : State => max (max q.2.1.1 q.2.1.2) q.2.2) :=
    Primrec.nat_max.comp pairMax (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0) step.to₂).of_eq ?_
  intro xs
  induction xs with
  | nil => rfl
  | cons p xs ih => simp [height, ← ih]

theorem computable_height : Computable height := primrec_height.to_comp

private theorem primrec_factorial : Primrec Nat.factorial := by
  have step : Primrec₂ (fun k f : ℕ => (k+1)*f) :=
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine (Primrec.nat_rec₁ 1 step).of_eq ?_
  intro k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ((k+1)*·) ih

private theorem primrec_choose : Primrec₂ Nat.choose := by
  have denominator : Primrec (fun q : ℕ × ℕ => q.2.factorial * (q.1-q.2).factorial) :=
    Primrec.nat_mul.comp (primrec_factorial.comp Primrec.snd)
      (primrec_factorial.comp Primrec.nat_sub)
  refine (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.nat_div.comp (primrec_factorial.comp Primrec.fst) denominator)
    (Primrec.const 0)).of_eq ?_
  rintro ⟨n,k⟩
  by_cases h : k ≤ n
  · simp [h, Nat.choose_eq_factorial_div_factorial h]
  · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

private theorem primrec_binomialSum : Primrec
    (fun q : Shifts × ℕ × ℕ => binomialSum q.1 q.2.1 q.2.2) := by
  let Input := Shifts × ℕ × ℕ
  let State := Input × (ℕ × ℕ)
  have top : Primrec (fun q : State => q.1.2.1 - q.2.1) :=
    Primrec.nat_sub.comp ((Primrec.fst.comp Primrec.snd).comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
  have bottom : Primrec (fun q : State => q.1.2.2 - q.2.2) :=
    Primrec.nat_sub.comp ((Primrec.snd.comp Primrec.snd).comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd)
  have terms : Primrec (fun q : Input => q.1.map fun p =>
      Nat.choose (q.2.1-p.1) (q.2.2-p.2)) :=
    Primrec.list_map Primrec.fst (primrec_choose.comp top bottom).to₂
  have sums : Primrec (fun l : List ℕ => l.sum) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.comp Primrec.nat_add Primrec.snd).to₂
  exact sums.comp terms

def rowTest (xs ys : Shifts) : Bool :=
  let h := max (height xs) (height ys)
  (List.range (2*h+1)).foldr (fun i acc =>
    decide (binomialSum xs (2*h) (h+i) = binomialSum ys (2*h) (h+i)) && acc) true

theorem computable_rowTest : Computable₂ rowTest := by
  let Input := Shifts × Shifts
  let State := Input × (ℕ × Bool)
  let H (q : Input) := max (height q.1) (height q.2)
  have hH : Primrec H :=
    Primrec.nat_max.comp (primrec_height.comp Primrec.fst) (primrec_height.comp Primrec.snd)
  have twice : Primrec (fun q : Input => 2 * H q) :=
    Primrec.nat_mul.comp (Primrec.const 2) hH
  have indices : Primrec (fun q : Input => List.range (2 * H q + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp twice)
  have index : Primrec (fun q : State => H q.1 + q.2.1) :=
    Primrec.nat_add.comp (hH.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have coordinates : Primrec (fun q : State => (2 * H q.1, H q.1 + q.2.1)) :=
    (twice.comp Primrec.fst).pair index
  have sumX : Primrec (fun q : State => binomialSum q.1.1 (2 * H q.1) (H q.1 + q.2.1)) :=
    primrec_binomialSum.comp ((Primrec.fst.comp Primrec.fst).pair coordinates)
  have sumY : Primrec (fun q : State => binomialSum q.1.2 (2 * H q.1) (H q.1 + q.2.1)) :=
    primrec_binomialSum.comp ((Primrec.snd.comp Primrec.fst).pair coordinates)
  have test : Primrec (fun q : State => decide
      (binomialSum q.1.1 (2 * H q.1) (H q.1 + q.2.1) =
        binomialSum q.1.2 (2 * H q.1) (H q.1 + q.2.1))) :=
    (Primrec.eq.comp sumX sumY).decide
  exact (Primrec.list_foldr indices (Primrec.const true)
    (Primrec.and.comp test (Primrec.snd.comp Primrec.snd)).to₂).to_comp

private theorem foldr_eq_all {α : Type*} (p : α → Bool) (xs : List α) :
    xs.foldr (fun a acc => p a && acc) true = xs.all p := by
  induction xs <;> simp [*]

theorem rowTest_iff (xs ys : Shifts) :
    let h := max (height xs) (height ys)
    rowTest xs ys = true ↔ ∀ r, h ≤ r → r ≤ 3*h →
      binomialSum xs (2*h) r = binomialSum ys (2*h) r := by
  let h := max (height xs) (height ys)
  change (List.range (2*h+1)).foldr (fun i acc => decide
    (binomialSum xs (2*h) (h+i) = binomialSum ys (2*h) (h+i)) && acc) true = true ↔ _
  rw [foldr_eq_all, List.all_eq_true]
  simp only [List.mem_range, decide_eq_true_eq]
  constructor
  · intro cert r hlo hhi
    have value := cert (r-h) (by omega)
    have hr : h + (r-h) = r := Nat.add_sub_of_le hlo
    rwa [hr] at value
  · intro cert i hi
    exact cert (h+i) (by omega) (by omega)

end BinomialMinimum

/-! Finite minimization of a computable predicate on bounded lists of shifts. -/
namespace MO187854Optimizer

abbrev Shifts := List (ℕ × ℕ)

/-- All pairs with both coordinates at most the given bound. -/
def alphabet (bound : ℕ) : List (ℕ × ℕ) :=
  (List.range (bound + 1)).flatMap fun a =>
    (List.range (bound + 1)).map fun b => (a, b)

theorem mem_alphabet {bound : ℕ} {p : ℕ × ℕ} :
    p ∈ alphabet bound ↔ p.1 ≤ bound ∧ p.2 ≤ bound := by
  rcases p with ⟨a,b⟩
  simp [alphabet, List.mem_flatMap]

/-- All lists of length at most `length` with entries in `letters`. -/
def words {α : Type*} (letters : List α) (length : ℕ) : List (List α) :=
  Nat.rec [[]] (fun _ shorter => [] :: letters.flatMap (fun a => shorter.map (List.cons a))) length

theorem mem_words {α : Type*} {letters : List α} {xs : List α} {n : ℕ} :
    xs ∈ words letters n ↔ xs.length ≤ n ∧ ∀ a ∈ xs, a ∈ letters := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      change x :: xs ∈ [] :: letters.flatMap (fun a => (words letters n).map (List.cons a)) ↔ _
      simp [List.mem_flatMap, ih, and_assoc, and_left_comm, and_comm]

def candidates (bound length : ℕ) : List Shifts := words (alphabet bound) length

theorem mem_candidates {bound length : ℕ} {xs : Shifts} :
    xs ∈ candidates bound length ↔ xs.length ≤ length ∧ ∀ p ∈ xs, p.1 ≤ bound ∧ p.2 ≤ bound := by
  simp only [candidates, mem_words, mem_alphabet]

theorem primrec_alphabet : Primrec alphabet := by
  unfold alphabet
  have range : Primrec (fun n : ℕ => List.range (n + 1)) :=
    Primrec.list_range.comp Primrec.succ
  exact Primrec.list_flatMap range
    ((Primrec.list_map (range.comp Primrec.fst) (Primrec.pair (Primrec.snd.comp Primrec.fst)
      Primrec.snd).to₂).to₂)

theorem primrec_words {α : Type*} [Primcodable α] : Primrec₂ (@words α) := by
  let State := List α × (ℕ × List (List α))
  have extension : Primrec (fun q : State =>
      q.1.flatMap fun a => q.2.2.map (List.cons a)) :=
    Primrec.list_flatMap Primrec.fst
      ((Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
  exact Primrec.nat_rec (Primrec.const [[]])
    (Primrec.list_cons.comp (Primrec.const []) extension).to₂

theorem primrec_candidates : Primrec₂ candidates :=
  primrec_words.comp₂ (primrec_alphabet.comp₂ Primrec₂.left) Primrec₂.right

private def improve (test : Shifts → Shifts → Bool) (xs best candidate : Shifts) : Shifts :=
  cond (test xs candidate && decide (candidate.length < best.length)) candidate best

private theorem improve_accepts {test : Shifts → Shifts → Bool} {xs best candidate : Shifts}
    (accepted : test xs best = true) : test xs (improve test xs best candidate) = true := by
  cases h : test xs candidate <;>
    by_cases short : candidate.length < best.length <;>
    simp [improve, h, short, accepted]

private theorem improve_le_best (test : Shifts → Shifts → Bool) (xs best candidate : Shifts) :
    (improve test xs best candidate).length ≤ best.length := by
  by_cases short : candidate.length < best.length
  · cases h : test xs candidate <;> simp [improve, h, short, Nat.le_of_lt short]
  · simp [improve, short]

private theorem improve_le_candidate {test : Shifts → Shifts → Bool} {xs best candidate : Shifts}
    (accepted : test xs candidate = true) :
    (improve test xs best candidate).length ≤ candidate.length := by
  by_cases short : candidate.length < best.length
  · simp [improve, accepted, short]
  · simpa [improve, accepted, short] using Nat.le_of_not_gt short

private def scan (test : Shifts → Shifts → Bool) (xs : Shifts) (cs : List Shifts) (count : ℕ) :
    Shifts := Nat.rec xs (fun i best => improve test xs best (List.getD cs i [])) count

private theorem scan_accepts {test : Shifts → Shifts → Bool} {xs : Shifts}
    (accepted : test xs xs = true) (cs : List Shifts) (count : ℕ) :
    test xs (scan test xs cs count) = true := by
  induction count with
  | zero => exact accepted
  | succ n ih => exact improve_accepts ih

private theorem scan_le_self (test : Shifts → Shifts → Bool) (xs : Shifts)
    (cs : List Shifts) (count : ℕ) : (scan test xs cs count).length ≤ xs.length := by
  induction count with
  | zero => exact le_rfl
  | succ n ih => exact (improve_le_best test xs _ _).trans ih

private theorem scan_le_index {test : Shifts → Shifts → Bool} {xs : Shifts}
    {cs : List Shifts} {i : ℕ} (accepted : test xs (List.getD cs i []) = true) :
    ∀ count, i < count → (scan test xs cs count).length ≤ (List.getD cs i []).length := by
  intro count
  induction count with
  | zero => omega
  | succ n ih =>
    intro hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with small | rfl
    · exact (improve_le_best test xs _ _).trans (ih small)
    · exact improve_le_candidate accepted

private theorem scan_le_member {test : Shifts → Shifts → Bool} {xs ys : Shifts}
    {cs : List Shifts} (mem : ys ∈ cs) (accepted : test xs ys = true) :
    (scan test xs cs cs.length).length ≤ ys.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have value : List.getD cs i [] = cs[i] := by simp [List.getD, hi]
  have result := scan_le_index (test := test) (xs := xs) (cs := cs) (i := i)
    (by rwa [value]) cs.length hi
  simpa only [value] using result

private theorem computable_improve {test : Shifts → Shifts → Bool} (htest : Computable₂ test) :
    Computable (fun q : Shifts × Shifts × Shifts => improve test q.1 q.2.1 q.2.2) := by
  let Input := Shifts × Shifts × Shifts
  have predicate : Computable (fun q : Input => test q.1 q.2.2) :=
    htest.comp Computable.fst (Computable.snd.comp Computable.snd)
  have smaller : Computable (fun q : Input => decide (q.2.2.length < q.2.1.length)) :=
    Primrec.nat_lt.decide.to_comp.comp (Computable.list_length.comp (Computable.snd.comp Computable.snd))
      (Computable.list_length.comp (Computable.fst.comp Computable.snd))
  exact Computable.cond (Primrec.and.to_comp.comp predicate smaller)
    (Computable.snd.comp Computable.snd) (Computable.fst.comp Computable.snd)

set_option maxHeartbeats 1000000 in
private theorem computable_scan {test : Shifts → Shifts → Bool} (htest : Computable₂ test) :
    Computable (fun q : Shifts × List Shifts => scan test q.1 q.2 q.2.length) := by
  let Input := (Shifts × List Shifts) × (ℕ × Shifts)
  have candidate : Computable (fun q : Input => List.getD q.1.2 q.2.1 []) :=
    (Primrec.list_getD []).to_comp.comp (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.snd)
  have original : Computable (fun q : Input => q.1.1) := Computable.fst.comp Computable.fst
  have best : Computable (fun q : Input => q.2.2) := Computable.snd.comp Computable.snd
  have step : Computable (fun q : Input => improve test q.1.1 q.2.2 (List.getD q.1.2 q.2.1 [])) :=
    (computable_improve htest).comp (original.pair (best.pair candidate))
  have count : Computable (fun q : Shifts × List Shifts => q.2.length) :=
    Computable.list_length.comp Computable.snd
  exact Computable.nat_rec count Computable.fst step.to₂

/-- Return the shortest accepted candidate found, starting with the original list.
Candidates are bounded by the original length and the supplied coordinate bound. -/
def optimize (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool) (xs : Shifts) : Shifts :=
  let cs := candidates (bound xs) xs.length
  scan test xs cs cs.length

theorem computable_optimize {bound : Shifts → ℕ} {test : Shifts → Shifts → Bool}
    (hbound : Computable bound) (htest : Computable₂ test) : Computable (optimize bound test) :=
  (computable_scan htest).comp (Computable.id.pair
    (primrec_candidates.to_comp.comp hbound Computable.list_length))

theorem optimize_accepts (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool) (xs : Shifts)
    (self : test xs xs = true) : test xs (optimize bound test xs) = true :=
  scan_accepts self _ _

theorem optimize_length_le_self (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool)
    (xs : Shifts) : (optimize bound test xs).length ≤ xs.length :=
  scan_le_self test xs _ _

theorem optimize_length_le_of_bounds (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool)
    {xs ys : Shifts} (accepted : test xs ys = true) (length : ys.length ≤ xs.length)
    (coordinates : ∀ p ∈ ys, p.1 ≤ bound xs ∧ p.2 ≤ bound xs) :
    (optimize bound test xs).length ≤ ys.length :=
  scan_le_member (mem_candidates.mpr ⟨length, coordinates⟩) accepted

/-- It suffices that each accepted competitor has an accepted representative
within the search bounds whose length is at most that of the competitor. -/
theorem optimize_spec (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool)
    (xs : Shifts) (self : test xs xs = true)
    (coverage : ∀ ys, test xs ys = true → ∃ zs, test xs zs = true ∧
      zs.length ≤ xs.length ∧ (∀ p ∈ zs, p.1 ≤ bound xs ∧ p.2 ≤ bound xs) ∧
      zs.length ≤ ys.length) :
    test xs (optimize bound test xs) = true ∧
      ∀ ys, test xs ys = true → (optimize bound test xs).length ≤ ys.length := by
  refine ⟨optimize_accepts bound test xs self, ?_⟩
  intro ys hy
  obtain ⟨zs, hz, length, coords, optimal⟩ := coverage ys hy
  exact (optimize_length_le_of_bounds bound test hz length coords).trans optimal

/-- Bounding the coordinates of shortest accepted lists suffices for global
minimality. The proof chooses a shortest witness, while the implementation
searches only its finite candidate list. -/
theorem optimize_spec_of_shortest (bound : Shifts → ℕ) (test : Shifts → Shifts → Bool)
    (xs : Shifts) (self : test xs xs = true)
    (bounds : ∀ ys, test xs ys = true →
      (∀ zs, test xs zs = true → ys.length ≤ zs.length) →
      ∀ p ∈ ys, p.1 ≤ bound xs ∧ p.2 ≤ bound xs) :
    test xs (optimize bound test xs) = true ∧
      ∀ ys, test xs ys = true → (optimize bound test xs).length ≤ ys.length := by
  classical
  have ex : ∃ n : ℕ, ∃ ys : Shifts, test xs ys = true ∧ ys.length = n :=
    ⟨xs.length, xs, self, rfl⟩
  obtain ⟨w, hw, len⟩ := Nat.find_spec ex
  have shortest (ys : Shifts) (hy : test xs ys = true) : w.length ≤ ys.length := by
    rw [len]
    exact Nat.find_min' ex ⟨ys, hy, rfl⟩
  exact optimize_spec bound test xs self fun ys hy =>
    ⟨w, hw, shortest xs self, bounds w hw shortest, shortest ys hy⟩


end MO187854Optimizer

namespace BinomialMinimum
open OMA.S_mo_187854 MO187854Optimizer

theorem rowTest_iff_equivalent (xs ys : BinomialMinimum.Shifts) :
    rowTest xs ys = true ↔ equivalent xs ys :=
  (rowTest_iff xs ys).trans (equiv_iff_band xs ys).symm

theorem computable_coordBound : Computable coordBound :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_height) Primrec.list_length).to_comp

theorem shortest_binomial_expansion : ∃ f : BinomialMinimum.Shifts → BinomialMinimum.Shifts,
    Computable f ∧ ∀ xs, equivalent xs (f xs) ∧ ∀ ys, equivalent xs ys → (f xs).length ≤ ys.length := by
  refine ⟨optimize coordBound rowTest, computable_optimize computable_coordBound computable_rowTest, ?_⟩
  intro xs
  have self : rowTest xs xs = true := (rowTest_iff_equivalent _ _).mpr (fun _ _ _ _ => rfl)
  obtain ⟨accepted, minimal⟩ := optimize_spec_of_shortest coordBound rowTest xs self
    (fun ys hy hmin => coordinates_le ((rowTest_iff_equivalent _ _).mp hy) (hmin xs self))
  exact ⟨(rowTest_iff_equivalent _ _).mp accepted, fun ys hy => minimal ys ((rowTest_iff_equivalent _ _).mpr hy)⟩

end BinomialMinimum

theorem OMA.solution : type_of% @OMA.S_mo_187854.main := BinomialMinimum.shortest_binomial_expansion
