import OMAStatements.S_oeis_a052281

/-!
# Jovovic's symmetric lexicographically minimal semimagic matrices

The source counts canonical representatives for independent row and column
permutations, subject to symmetry of the representative. Subtraction of the
least entry gives six nonnegative coordinates. Exact comparisons with all 576
permuted readings identify 23 integer cells. Each cell is partitioned into
affine copies of free nonnegative lattices, 148 in total. The forward and
inverse coordinate formulas, their image and degree, and the polynomial
identity for their generating functions are all verified below.
-/

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8000 in
section

namespace Jovovic
open OMA.S_oeis_a052281
abbrev Mat := Fin 4 → Fin 4 → ℕ
def Z (n : ℕ) : Set Mat := {M | M ∈ S n ∧ M 0 0 = 0}
def up (M : Mat) : Mat := fun i j => M i j + 1

private lemma flat_cons (M : Mat) : ∃ tail, flat M = M 0 0 :: tail := by
  refine ⟨_,rfl⟩

theorem least_entry {n : ℕ} {M : Mat} (h : M ∈ S n) (i j : Fin 4) :
    M 0 0 ≤ M i j := by
  by_contra! hl
  let s := Equiv.swap (0 : Fin 4) i
  let t := Equiv.swap (0 : Fin 4) j
  obtain ⟨l,hl'⟩ := flat_cons (fun u v => M (s u) (t v))
  obtain ⟨r,hr'⟩ := flat_cons M
  apply h.2.2.2 s t
  rw [hl', hr', List.cons_lt_cons_iff]
  exact Or.inl (by simpa [s,t] using hl)

private lemma flat_up (M : Mat) : flat (up M) = (flat M).map (·+1) := by
  simp [flat, up, List.map_flatMap, List.map_map, Function.comp_def]

private lemma lex_up {l r : List ℕ} :
    l.map (·+1) < r.map (·+1) ↔ l < r := by
  induction l generalizing r with
  | nil => cases r <;> simp
  | cons x xs ih => cases r with
    | nil => simp
    | cons y ys => simp [List.cons_lt_cons_iff, ih]

theorem shift (n : ℕ) (M : Mat) : up M ∈ S (n+4) ↔ M ∈ S n := by
  have rc (i : Fin 4) : (∑ j, up M i j) = (∑ j, M i j)+4 := by simp [up,Finset.sum_add_distrib]
  have cc (j : Fin 4) : (∑ i, up M i j) = (∑ i, M i j)+4 := by simp [up,Finset.sum_add_distrib]
  have lexeq (s t : Equiv.Perm (Fin 4)) :
      (flat (fun i j => up M (s i) (t j)) < flat (up M)) ↔
      flat (fun i j => M (s i) (t j)) < flat M := by
    change flat (up _) < _ ↔ _
    rw [flat_up, flat_up, lex_up]
  constructor
  · rintro ⟨hr,hc,hy,hl⟩
    exact ⟨fun i => Nat.add_right_cancel ((rc i).symm.trans (hr i)),
      fun j => Nat.add_right_cancel ((cc j).symm.trans (hc j)),
      fun i j => Nat.add_right_cancel (hy i j),
      fun s t cmp => hl s t ((lexeq s t).mpr cmp)⟩
  · rintro ⟨hr,hc,hy,hl⟩
    exact ⟨fun i => (rc i).trans (congrArg (·+4) (hr i)),
      fun j => (cc j).trans (congrArg (·+4) (hc j)),
      fun i j => congrArg (·+1) (hy i j),
      fun s t cmp => hl s t ((lexeq s t).mp cmp)⟩

theorem finite_S (n : ℕ) : (S n).Finite := by
  apply (Set.finite_range (fun m : Fin 4 → Fin 4 → Fin (n+1) => fun i j => (m i j).val)).subset
  intro M h
  have hb (i j) : M i j ≤ n :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=M i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (h.1 i)
  exact ⟨fun i j => ⟨M i j, Nat.lt_succ_of_le (hb i j)⟩,rfl⟩

theorem shift_count (n : ℕ) : a (n+4) = (Z (n+4)).ncard + a n := by
  have hinj : Function.Injective up := by
    intro M N h
    funext i j
    have := congrFun (congrFun h i) j
    simpa [up] using this
  have ds : Disjoint (Z (n+4)) (up '' S n) := by
    rw [Set.disjoint_left]
    rintro M h ⟨N,_,rfl⟩
    simpa [up] using h.2
  have decom : S (n+4) = Z (n+4) ∪ (up '' S n) := by
    ext M
    constructor
    · intro h
      by_cases h0 : M 0 0=0
      · exact Or.inl ⟨h,h0⟩
      · let N : Mat := fun i j => M i j - 1
        have he : up N = M := by
          funext i j
          have := least_entry h i j
          dsimp [up,N]; omega
        exact Or.inr ⟨N,(shift n N).mp (he ▸ h),he⟩
    · rintro (h | ⟨N,h,rfl⟩)
      · exact h.1
      · exact (shift n N).mpr h
  change (S (n+4)).ncard = _ + (S n).ncard
  rw [decom, Set.ncard_union_eq ds ((finite_S _).subset (fun _ h => h.1)) ((finite_S _).image _),
    hinj.injOn.ncard_image]

theorem below_four {n : ℕ} (hn : n < 4) : Z n = S n := by
  ext M
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    have hr := h.1 0
    simp only [Fin.sum_univ_four] at hr
    have h1 := least_entry h 0 1
    have h2 := least_entry h 0 2
    have h3 := least_entry h 0 3
    omega

theorem gf_shift : (PowerSeries.mk fun n : ℕ => (a n : ℤ)) * (1-PowerSeries.X^4) =
    PowerSeries.mk (fun n : ℕ => ((Z n).ncard : ℤ)) := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp only [PowerSeries.coeff_mk]
  split_ifs with h
  · have hc := shift_count (n-4)
    rw [Nat.sub_add_cancel h] at hc
    omega
  · rw [below_four (by omega : n<4),sub_zero]
    rfl
end Jovovic

namespace Jovovic
open OMA.S_oeis_a052281
abbrev Six := Fin 6 → ℕ

def entries (M : Mat) : Six := ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]

def matrix (x : Six) : Mat :=
  ![![0, x 0, x 1, x 2],
    ![x 0, x 1 + x 2 - (x 3 + x 4), x 3, x 4],
    ![x 1, x 3, x 0 + x 2 - (x 3 + x 5), x 5],
    ![x 2, x 4, x 5, x 0 + x 1 - (x 4 + x 5)]]

def admissible (x : Six) : Prop :=
  x 3+x 4 ≤ x 1+x 2 ∧ x 3+x 5 ≤ x 0+x 2 ∧ x 4+x 5 ≤ x 0+x 1 ∧
  ∀ s t : Equiv.Perm (Fin 4), ¬flat (fun i j => matrix x (s i) (t j)) < flat (matrix x)

def fiber (n : ℕ) : Set Six := {x | admissible x ∧ x 0+x 1+x 2=n}

theorem entries_matrix (x : Six) : entries (matrix x) = x := by
  funext i; fin_cases i <;> rfl

private theorem symmetric_matrix (x : Six) (i j : Fin 4) : matrix x i j = matrix x j i := by
  fin_cases i <;> fin_cases j <;> rfl

theorem fiber_matrix (n : ℕ) (x : Six) (h : x∈fiber n) : matrix x ∈ Z n := by
  obtain ⟨⟨h1,h2,h3,hlex⟩,hn⟩ := h
  have row (i : Fin 4) : ∑ j, matrix x i j = n := by
    rw [Fin.sum_univ_four]
    fin_cases i <;> simp [matrix] <;> omega
  exact ⟨⟨row,fun j => by rw [← row j]; exact Finset.sum_congr rfl (fun i _ => symmetric_matrix x i j),
    symmetric_matrix x,hlex⟩,rfl⟩

private theorem invert {n : ℕ} {M : Mat} (h : M ∈ Z n) :
    matrix (entries M) = M ∧ (entries M) ∈ fiber n := by
  obtain ⟨⟨rows,_,symmM,lexM⟩,h0⟩ := h
  have r0 := rows 0
  have r1 := rows 1
  have r2 := rows 2
  have r3 := rows 3
  simp only [Fin.sum_univ_four] at r0 r1 r2 r3
  simp only [h0,zero_add] at r0
  rw [symmM 1 0] at r1
  rw [symmM 2 0, symmM 2 1] at r2
  rw [symmM 3 0, symmM 3 1, symmM 3 2] at r3
  have inv : matrix (entries M) = M := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [matrix,entries] <;>
      first | exact (symmM _ _).symm | omega
  refine ⟨inv, ⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
  · change M 1 2+M 1 3 ≤ M 0 2+M 0 3; omega
  · change M 1 2+M 2 3 ≤ M 0 1+M 0 3; omega
  · change M 1 3+M 2 3 ≤ M 0 1+M 0 2; omega
  · simpa only [inv] using lexM
  · exact r0

def coordinateEquiv (n : ℕ) : Z n ≃ fiber n where
  toFun M := ⟨entries M.1,(invert M.2).2⟩
  invFun x := ⟨matrix x.1,fiber_matrix n x.1 x.2⟩
  left_inv M := Subtype.ext (invert M.2).1
  right_inv x := Subtype.ext (entries_matrix x.1)

theorem coord_count (n : ℕ) : (Z n).ncard = (fiber n).ncard := by
  exact (Set.ncard_congr' (coordinateEquiv n))
end Jovovic

namespace JovovicOpen

open PowerSeries
abbrev Series := PowerSeries ℤ
def rise (i n : ℕ) : ℤ := (i+n).choose i
noncomputable def seriesOf (d : ℕ) (hd : d ≠ 0) (i : ℕ) : Series :=
  expand d hd (mk (rise i))

theorem seriesOf_rule (d : ℕ) (hd : d ≠ 0) (i : ℕ) :
    seriesOf d hd i * (1-X^d)^(i+1) = 1 := by
  unfold seriesOf rise
  simpa [expand_X] using
    congrArg (expand d hd) (mk_add_choose_mul_one_sub_pow_eq_one ℤ i)

theorem coeff_stride (d : ℕ) (hd : d ≠ 0) (f g : Series) (n : ℕ) :
    coeff n (expand d hd f * g) =
    ∑ j : Fin (n/d+1), coeff j.val f * coeff (n-d*j.val) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun j => coeff j f * coeff (n-d*j) g)]
  simp_rw [coeff_expand, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => a/d) (fun b _ => d*b)
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact fun a h => Nat.div_le_div_right h.1
  · simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    intro b hb
    exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp hb,
      dvd_mul_right _ _⟩
  · intro a ha
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
  · intro b hb
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)
  · intro a ha
    rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

noncomputable def term (i j k : ℕ) : Series :=
  seriesOf 3 (by decide) i * (seriesOf 2 (by decide) j * mk (rise k))

theorem term_coeff (i j k n : ℕ) : coeff n (term i j k) =
    ∑ u : Fin (n/3+1), ∑ v : Fin ((n-3*u.val)/2+1),
      rise i u.val * rise j v.val * rise k (n-3*u.val-2*v.val) := by
  unfold term seriesOf
  rw [coeff_stride]
  simp_rw [coeff_mk, coeff_stride, coeff_mk, Finset.mul_sum, mul_assoc]
end JovovicOpen

namespace JovovicBoundary
open Jovovic OMA.S_oeis_a052281
private def perm0123 : Equiv.Perm (Fin 4) := ⟨![0,1,2,3],![0,1,2,3],by decide,by decide⟩
private def perm0132 : Equiv.Perm (Fin 4) := ⟨![0,1,3,2],![0,1,3,2],by decide,by decide⟩
private def perm0213 : Equiv.Perm (Fin 4) := ⟨![0,2,1,3],![0,2,1,3],by decide,by decide⟩
private def perm0312 : Equiv.Perm (Fin 4) := ⟨![0,3,1,2],![0,2,3,1],by decide,by decide⟩
private def perm1023 : Equiv.Perm (Fin 4) := ⟨![1,0,2,3],![1,0,2,3],by decide,by decide⟩
private def perm1032 : Equiv.Perm (Fin 4) := ⟨![1,0,3,2],![1,0,3,2],by decide,by decide⟩
private def perm1230 : Equiv.Perm (Fin 4) := ⟨![1,2,3,0],![3,0,1,2],by decide,by decide⟩
private def perm1302 : Equiv.Perm (Fin 4) := ⟨![1,3,0,2],![2,0,3,1],by decide,by decide⟩
private def perm2013 : Equiv.Perm (Fin 4) := ⟨![2,0,1,3],![1,2,0,3],by decide,by decide⟩
private def perm2031 : Equiv.Perm (Fin 4) := ⟨![2,0,3,1],![1,3,0,2],by decide,by decide⟩
private def perm2103 : Equiv.Perm (Fin 4) := ⟨![2,1,0,3],![2,1,0,3],by decide,by decide⟩
private def perm2130 : Equiv.Perm (Fin 4) := ⟨![2,1,3,0],![3,1,0,2],by decide,by decide⟩
private def perm2301 : Equiv.Perm (Fin 4) := ⟨![2,3,0,1],![2,3,0,1],by decide,by decide⟩
private def perm3012 : Equiv.Perm (Fin 4) := ⟨![3,0,1,2],![1,2,3,0],by decide,by decide⟩
private def perm3021 : Equiv.Perm (Fin 4) := ⟨![3,0,2,1],![1,3,2,0],by decide,by decide⟩
private def perm3102 : Equiv.Perm (Fin 4) := ⟨![3,1,0,2],![2,1,3,0],by decide,by decide⟩
private def perm3201 : Equiv.Perm (Fin 4) := ⟨![3,2,0,1],![2,3,1,0],by decide,by decide⟩

def cell0 (a b c d e f : ℕ) : Prop := (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (b + 1 ≤ c) ∧ (1 ≤ d) ∧ (1 ≤ e) ∧ (d + e + 1 ≤ b + c) ∧ (1 ≤ f) ∧ (d + f + 1 ≤ a + c) ∧ (e + f + 1 ≤ a + b)
def cell1 (a b c d e f : ℕ) : Prop := (a = b) ∧ (a + 1 ≤ c) ∧ (a + c ≤ 2*d + e) ∧ (d + e + 1 ≤ a + c) ∧ (1 ≤ f) ∧ (f ≤ e) ∧ (e + f + 1 ≤ 2*a)
def cell2 (a b c d e f : ℕ) : Prop := (b + c = d + e) ∧ (a ≤ b) ∧ (b + 1 ≤ c) ∧ (b ≤ d) ∧ (d ≤ c) ∧ (1 ≤ f) ∧ (c + f + 1 ≤ a + d)
def cell3 (a b c d e f : ℕ) : Prop := (0 = e) ∧ (0 ≤ a) ∧ (b + 1 ≤ d) ∧ (a + 1 ≤ f) ∧ (f ≤ b) ∧ (d + f + 1 ≤ a + c) ∧ (f + 1 ≤ a + b)
def cell4 (a b c d e f : ℕ) : Prop := (a + c = d + f) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (b + 1 ≤ c) ∧ (a ≤ d) ∧ (d ≤ c) ∧ (1 ≤ e) ∧ (c + e + 1 ≤ b + d)
def cell5 (a b c d e f : ℕ) : Prop := (b = c) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (1 ≤ d) ∧ (d + 1 ≤ e) ∧ (d + e + 1 ≤ 2*b) ∧ (1 ≤ f) ∧ (e + f + 1 ≤ a + b)
def cell6 (a b c d e f : ℕ) : Prop := (a + b = e + f) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (b ≤ c) ∧ (1 ≤ d) ∧ (a ≤ e) ∧ (b + d ≤ c + e) ∧ (1 ≤ e) ∧ (e ≤ b) ∧ (d + e + 1 ≤ b + c)
def cell7 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (b + 1 ≤ c) ∧ (a ≤ d) ∧ (1 ≤ d) ∧ (d ≤ c) ∧ (d + 1 ≤ a + c) ∧ (a ≤ e) ∧ (1 ≤ e) ∧ (a + e + 1 ≤ b + d) ∧ (e ≤ b) ∧ (d + e + 1 ≤ b + c) ∧ (e + 1 ≤ a + b)
def cell8 (a b c d e f : ℕ) : Prop := (a = c) ∧ (a = b) ∧ (d + 1 ≤ e) ∧ (d + e + 1 ≤ 2*a) ∧ (2*a ≤ d + e + f) ∧ (f ≤ d)
def cell9 (a b c d e f : ℕ) : Prop := (0 = e) ∧ (b = d) ∧ (1 ≤ a) ∧ (a + 1 ≤ f) ∧ (f ≤ b) ∧ (b + f ≤ a + c)
def cell10 (a b c d e f : ℕ) : Prop := (a + c = d + f) ∧ (0 = e) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (a + c ≤ b + d) ∧ (b + 1 ≤ d) ∧ (c + 1 ≤ b + d) ∧ (d ≤ c)
def cell11 (a b c d e f : ℕ) : Prop := (d = e) ∧ (b = c) ∧ (0 ≤ a) ∧ (a + 1 ≤ b) ∧ (1 ≤ d) ∧ (d + 1 ≤ b) ∧ (d + f + 1 ≤ a + b) ∧ (a + b ≤ d + 2*f)
def cell12 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (b = c) ∧ (0 ≤ a) ∧ (a ≤ d) ∧ (1 ≤ d) ∧ (d + 1 ≤ e) ∧ (e ≤ b) ∧ (e + 1 ≤ a + b)
def cell13 (a b c d e f : ℕ) : Prop := (a = f) ∧ (b = e) ∧ (c = d) ∧ (0 ≤ a) ∧ (a ≤ b) ∧ (b + 1 ≤ c)
def cell14 (a b c d e f : ℕ) : Prop := (a = f) ∧ (b = e) ∧ (0 = d) ∧ (1 ≤ a) ∧ (a + 1 ≤ b) ∧ (b ≤ c)
def cell15 (a b c d e f : ℕ) : Prop := (b = f) ∧ (0 = e) ∧ (0 = a) ∧ (1 ≤ b) ∧ (b ≤ d) ∧ (b + d ≤ c)
def cell16 (a b c d e f : ℕ) : Prop := (b = e) ∧ (b = d) ∧ (b = c) ∧ (a ≤ b) ∧ (f ≤ a) ∧ (a ≤ 2*f)
def cell17 (a b c d e f : ℕ) : Prop := (d = e) ∧ (a = c) ∧ (a = b) ∧ (d + 1 ≤ a) ∧ (f ≤ d) ∧ (2*a ≤ d + 2*f)
def cell18 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (a = e) ∧ (a = b) ∧ (a ≤ d) ∧ (c ≤ a + d) ∧ (d + 1 ≤ c)
def cell19 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (b = e) ∧ (a = d) ∧ (a + 1 ≤ b) ∧ (b + 1 ≤ c) ∧ (c ≤ a + b)
def cell20 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (b = e) ∧ (c = d) ∧ (1 ≤ a) ∧ (a ≤ b) ∧ (b + 1 ≤ c)
def cell21 (a b c d e f : ℕ) : Prop := (a = f) ∧ (a = e) ∧ (a = b) ∧ (1 ≤ a) ∧ (a + 1 ≤ c) ∧ (d + 1 ≤ c) ∧ (c ≤ 2*d)
def cell22 (a b c d e f : ℕ) : Prop := (0 = f) ∧ (b = e) ∧ (0 = d) ∧ (b = c) ∧ (0 = a) ∧ (1 ≤ b)
def cells (a b c d e f : ℕ) : Prop :=
  cell0 a b c d e f ∨ cell1 a b c d e f ∨ cell2 a b c d e f ∨ cell3 a b c d e f ∨ cell4 a b c d e f ∨ cell5 a b c d e f ∨ cell6 a b c d e f ∨ cell7 a b c d e f ∨ cell8 a b c d e f ∨ cell9 a b c d e f ∨ cell10 a b c d e f ∨ cell11 a b c d e f ∨ cell12 a b c d e f ∨ cell13 a b c d e f ∨ cell14 a b c d e f ∨ cell15 a b c d e f ∨ cell16 a b c d e f ∨ cell17 a b c d e f ∨ cell18 a b c d e f ∨ cell19 a b c d e f ∨ cell20 a b c d e f ∨ cell21 a b c d e f ∨ cell22 a b c d e f
private lemma next {a b : ℕ} {s t : List ℕ} (h : a=b) (ht : s<t) : a::s < b::t :=
  List.cons_lt_cons_iff.mpr (Or.inr ⟨h,ht⟩)
private lemma stop {a b : ℕ} {s t : List ℕ} (h : a<b) : a::s < b::t :=
  List.cons_lt_cons_iff.mpr (Or.inl h)
theorem bad01230132_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c = b) (h1 : b = c) (h2 : e < d) : False := by
  apply H.2.2.2 perm0123 perm0132
  change [0,a,c,b,a,(b+c-(d+e)),e,d,b,d,f,(a+c-(d+f)),c,e,(a+b-(e+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  exact stop (by omega)
theorem bad01230132_10 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c = b) (h1 : b = c) (h2 : e = d) (h3 : d = e) (h4 : f < (a+c-(d+f))) : False := by
  apply H.2.2.2 perm0123 perm0132
  change [0,a,c,b,a,(b+c-(d+e)),e,d,b,d,f,(a+c-(d+f)),c,e,(a+b-(e+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  exact stop (by omega)
theorem bad01230213_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : b = a) (h1 : a = b) (h2 : d < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm0123 perm0213
  change [0,b,a,c,a,d,(b+c-(d+e)),e,b,(a+c-(d+f)),d,f,c,f,e,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  exact stop (by omega)
theorem bad01230213_9 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : b = a) (h1 : a = b) (h2 : d = (b+c-(d+e))) (h3 : (b+c-(d+e)) = d) (h4 : (a+c-(d+f)) < d) : False := by
  apply H.2.2.2 perm0123 perm0213
  change [0,b,a,c,a,d,(b+c-(d+e)),e,b,(a+c-(d+f)),d,f,c,f,e,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  exact stop (by omega)
theorem bad02130213_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (_h0 : b = a) (h1 : a = b) (h2 : b = a) (h3 : (a+c-(d+f)) < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm0213 perm0213
  change [0,b,a,c,b,(a+c-(d+f)),d,f,a,d,(b+c-(d+e)),e,c,f,e,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  exact stop (by omega)
theorem bad02130312_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c = a) (h1 : a = b) (h2 : b = c) (h3 : b = a) (h4 : f < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm0213 perm0312
  change [0,c,a,b,b,f,d,(a+c-(d+f)),a,e,(b+c-(d+e)),d,c,(a+b-(e+f)),e,f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad02130312_9 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c = a) (_h1 : a = b) (h2 : b = c) (h3 : b = a) (h4 : f = (b+c-(d+e))) (h5 : (a+c-(d+f)) = e) (h6 : a = b) (h7 : e < d) : False := by
  apply H.2.2.2 perm0213 perm0312
  change [0,c,a,b,b,f,d,(a+c-(d+f)),a,e,(b+c-(d+e)),d,c,(a+b-(e+f)),e,f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad02130312_10 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c = a) (_h1 : a = b) (h2 : b = c) (h3 : b = a) (h4 : f = (b+c-(d+e))) (h5 : (a+c-(d+f)) = e) (h6 : a = b) (h7 : e = d) (h8 : (b+c-(d+e)) < (a+c-(d+f))) : False := by
  apply H.2.2.2 perm0213 perm0312
  change [0,c,a,b,b,f,d,(a+c-(d+f)),a,e,(b+c-(d+e)),d,c,(a+b-(e+f)),e,f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad03120312_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (_h0 : c = a) (h1 : a = b) (h2 : b = c) (h3 : c = a) (h4 : (a+b-(e+f)) < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm0312 perm0312
  change [0,c,a,b,c,(a+b-(e+f)),e,f,a,e,(b+c-(d+e)),d,b,f,d,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad03120312_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (_h0 : c = a) (h1 : a = b) (h2 : b = c) (h3 : c = a) (h4 : (a+b-(e+f)) = (b+c-(d+e))) (h5 : e < d) : False := by
  apply H.2.2.2 perm0312 perm0312
  change [0,c,a,b,c,(a+b-(e+f)),e,f,a,e,(b+c-(d+e)),d,b,f,d,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad03121023_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : a = 0) (h1 : 0 = a) (h2 : e = a) (h3 : c < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm0312 perm1023
  change [a,0,b,c,e,c,f,(a+b-(e+f)),(b+c-(d+e)),a,d,e,d,b,(a+c-(d+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  apply next (by omega)
  exact stop (by omega)
theorem bad03121023_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : a = 0) (h1 : 0 = a) (h2 : e = a) (h3 : c = (b+c-(d+e))) (h4 : f < d) : False := by
  apply H.2.2.2 perm0312 perm1023
  change [a,0,b,c,e,c,f,(a+b-(e+f)),(b+c-(d+e)),a,d,e,d,b,(a+c-(d+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad10231023_2 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (b+c-(d+e)) = 0) (h1 : d < b) : False := by
  apply H.2.2.2 perm1023 perm1023
  change [(b+c-(d+e)),a,d,e,a,0,b,c,d,b,(a+c-(d+f)),f,e,c,f,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad10231032_2 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (b+c-(d+e)) = 0) (h1 : e < b) : False := by
  apply H.2.2.2 perm1023 perm1032
  change [(b+c-(d+e)),a,e,d,a,0,c,b,d,b,f,(a+c-(d+f)),e,c,(a+b-(e+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad10231032_10 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (b+c-(d+e)) = 0) (h1 : e = b) (h2 : d = c) (h3 : 0 = (b+c-(d+e))) (h4 : c = d) (h5 : b = e) (h6 : d = b) (h7 : b = d) (h8 : f < (a+c-(d+f))) : False := by
  apply H.2.2.2 perm1023 perm1032
  change [(b+c-(d+e)),a,e,d,a,0,c,b,d,b,f,(a+c-(d+f)),e,c,(a+b-(e+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad10232031_2 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : d = 0) (h1 : e < b) : False := by
  apply H.2.2.2 perm1023 perm2031
  change [d,a,e,(b+c-(d+e)),b,0,c,a,(a+c-(d+f)),b,f,d,f,c,(a+b-(e+f)),e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad10232031_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : d = 0) (h1 : e = b) (h2 : (b+c-(d+e)) = c) (h3 : b = a) (h4 : 0 < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm1023 perm2031
  change [d,a,e,(b+c-(d+e)),b,0,c,a,(a+c-(d+f)),b,f,d,f,c,(a+b-(e+f)),e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad10233021_2 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : d < b) : False := by
  apply H.2.2.2 perm1023 perm3021
  change [e,a,d,(b+c-(d+e)),c,0,b,a,f,b,(a+c-(d+f)),d,(a+b-(e+f)),c,f,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad10233021_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : d = b) (h2 : (b+c-(d+e)) = c) (h3 : c = a) (h4 : 0 < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm1023 perm3021
  change [e,a,d,(b+c-(d+e)),c,0,b,a,f,b,(a+c-(d+f)),d,(a+b-(e+f)),c,f,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad20131302_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : d = 0) (h1 : f < a) : False := by
  apply H.2.2.2 perm2013 perm1302
  change [d,f,b,(a+c-(d+f)),a,c,0,b,(b+c-(d+e)),e,a,d,e,(a+b-(e+f)),c,f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad20131302_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : d = 0) (h1 : f = a) (h2 : (a+c-(d+f)) = c) (h3 : c < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm2013 perm1302
  change [d,f,b,(a+c-(d+f)),a,c,0,b,(b+c-(d+e)),e,a,d,e,(a+b-(e+f)),c,f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad20132103_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+c-(d+f)) = 0) (h1 : d < a) : False := by
  apply H.2.2.2 perm2013 perm2103
  change [(a+c-(d+f)),d,b,f,b,a,0,c,d,(b+c-(d+e)),a,e,f,e,c,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad20132103_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+c-(d+f)) = 0) (h1 : d = a) (h2 : f = c) (h3 : b = a) (h4 : a < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm2013 perm2103
  change [(a+c-(d+f)),d,b,f,b,a,0,c,d,(b+c-(d+e)),a,e,f,e,c,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad20132103_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+c-(d+f)) = 0) (h1 : d = a) (h2 : f = c) (h3 : b = a) (h4 : a = (b+c-(d+e))) (h5 : 0 < d) : False := by
  apply H.2.2.2 perm2013 perm2103
  change [(a+c-(d+f)),d,b,f,b,a,0,c,d,(b+c-(d+e)),a,e,f,e,c,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad20132301_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+c-(d+f)) = 0) (h1 : f < a) : False := by
  apply H.2.2.2 perm2013 perm2301
  change [(a+c-(d+f)),f,b,d,b,c,0,a,d,e,a,(b+c-(d+e)),f,(a+b-(e+f)),c,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad20132301_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+c-(d+f)) = 0) (h1 : f = a) (h2 : d = c) (h3 : b = a) (h4 : c = (b+c-(d+e))) (h5 : 0 < d) : False := by
  apply H.2.2.2 perm2013 perm2301
  change [(a+c-(d+f)),f,b,d,b,c,0,a,d,e,a,(b+c-(d+e)),f,(a+b-(e+f)),c,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad20133201_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : (a+c-(d+f)) < a) : False := by
  apply H.2.2.2 perm2013 perm3201
  change [f,(a+c-(d+f)),b,d,c,b,0,a,e,d,a,(b+c-(d+e)),(a+b-(e+f)),f,c,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad20133201_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : (a+c-(d+f)) = a) (h2 : d = c) (h3 : c = a) (h4 : b = (b+c-(d+e))) (h5 : 0 < d) : False := by
  apply H.2.2.2 perm2013 perm3201
  change [f,(a+c-(d+f)),b,d,c,b,0,a,e,d,a,(b+c-(d+e)),(a+b-(e+f)),f,c,e] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad23013102_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : d < a) : False := by
  apply H.2.2.2 perm2301 perm3102
  change [f,d,b,(a+c-(d+f)),(a+b-(e+f)),e,c,f,c,a,0,b,e,(b+c-(d+e)),a,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad23013102_4 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : d = a) (h2 : (a+c-(d+f)) = c) (h3 : (a+b-(e+f)) < a) : False := by
  apply H.2.2.2 perm2301 perm3102
  change [f,d,b,(a+c-(d+f)),(a+b-(e+f)),e,c,f,c,a,0,b,e,(b+c-(d+e)),a,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  exact stop (by omega)
theorem bad23013102_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : d = a) (h2 : (a+c-(d+f)) = c) (h3 : (a+b-(e+f)) = a) (h4 : e < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm2301 perm3102
  change [f,d,b,(a+c-(d+f)),(a+b-(e+f)),e,c,f,c,a,0,b,e,(b+c-(d+e)),a,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad30121230_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : f < a) : False := by
  apply H.2.2.2 perm3012 perm1230
  change [e,f,(a+b-(e+f)),c,a,b,c,0,(b+c-(d+e)),d,e,a,d,(a+c-(d+f)),f,b] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad30121230_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : f = a) (h2 : (a+b-(e+f)) = b) (h3 : b < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm3012 perm1230
  change [e,f,(a+b-(e+f)),c,a,b,c,0,(b+c-(d+e)),d,e,a,d,(a+c-(d+f)),f,b] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next rfl
  exact stop (by omega)
theorem bad30121302_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : (a+b-(e+f)) < a) : False := by
  apply H.2.2.2 perm3012 perm1302
  change [e,(a+b-(e+f)),c,f,a,c,0,b,(b+c-(d+e)),e,a,d,d,f,b,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad30121302_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : (a+b-(e+f)) = a) (h2 : c = b) (h3 : f = c) (h4 : c < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm3012 perm1302
  change [e,(a+b-(e+f)),c,f,a,c,0,b,(b+c-(d+e)),e,a,d,d,f,b,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  exact stop (by omega)
theorem bad30121302_6 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : e = 0) (h1 : (a+b-(e+f)) = a) (h2 : c = b) (h3 : f = c) (h4 : c = (b+c-(d+e))) (h5 : 0 < d) : False := by
  apply H.2.2.2 perm3012 perm1302
  change [e,(a+b-(e+f)),c,f,a,c,0,b,(b+c-(d+e)),e,a,d,d,f,b,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  exact stop (by omega)
theorem bad30122130_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : e < a) : False := by
  apply H.2.2.2 perm3012 perm2130
  change [f,e,(a+b-(e+f)),c,b,a,c,0,d,(b+c-(d+e)),e,a,(a+c-(d+f)),d,f,b] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad30122130_5 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : e = a) (h2 : (a+b-(e+f)) = b) (h3 : b = a) (h4 : a < (b+c-(d+e))) : False := by
  apply H.2.2.2 perm3012 perm2130
  change [f,e,(a+b-(e+f)),c,b,a,c,0,d,(b+c-(d+e)),e,a,(a+c-(d+f)),d,f,b] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next rfl
  apply next (by omega)
  exact stop (by omega)
theorem bad30122301_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : (a+b-(e+f)) < a) : False := by
  apply H.2.2.2 perm3012 perm2301
  change [f,(a+b-(e+f)),c,e,b,c,0,a,d,e,a,(b+c-(d+e)),(a+c-(d+f)),f,b,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad30122301_8 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : f = 0) (h1 : (a+b-(e+f)) = a) (h2 : c = b) (h3 : e = c) (h4 : b = a) (h5 : c = (b+c-(d+e))) (h6 : 0 = d) (h7 : a = e) (h8 : d < b) : False := by
  apply H.2.2.2 perm3012 perm2301
  change [f,(a+b-(e+f)),c,e,b,c,0,a,d,e,a,(b+c-(d+e)),(a+c-(d+f)),f,b,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  apply next (by omega)
  exact stop (by omega)
theorem bad30123102_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+b-(e+f)) = 0) (h1 : e < a) : False := by
  apply H.2.2.2 perm3012 perm3102
  change [(a+b-(e+f)),e,c,f,c,a,0,b,e,(b+c-(d+e)),a,d,f,d,b,(a+c-(d+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad30123201_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : (a+b-(e+f)) = 0) (h1 : f < a) : False := by
  apply H.2.2.2 perm3012 perm3201
  change [(a+b-(e+f)),f,c,e,c,b,0,a,e,d,a,(b+c-(d+e)),f,(a+c-(d+f)),b,d] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next (by omega)
  exact stop (by omega)
theorem bad01230213_1 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : b < a) : False := by
  apply H.2.2.2 perm0123 perm0213
  change [0,b,a,c,a,d,(b+c-(d+e)),e,b,(a+c-(d+f)),d,f,c,f,e,(a+b-(e+f))] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  exact stop (by omega)
theorem bad01230132_2 (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) (h0 : c < b) : False := by
  apply H.2.2.2 perm0123 perm0132
  change [0,a,c,b,a,(b+c-(d+e)),e,d,b,d,f,(a+c-(d+f)),c,e,(a+b-(e+f)),f] < [0,a,b,c,a,(b+c-(d+e)),d,e,b,d,(a+c-(d+f)),f,c,e,f,(a+b-(e+f))]
  apply next rfl
  apply next rfl
  exact stop (by omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem inside (a b c d e f : ℕ) (H : admissible ![a,b,c,d,e,f]) : cells a b c d e f := by
  have h1 : d+e ≤ b+c := H.1
  have h2 : d+f ≤ a+c := H.2.1
  have h3 : e+f ≤ a+b := H.2.2.1
  have hab : a ≤ b := by by_contra! h; exact bad01230213_1 _ _ _ _ _ _ H h
  have hbc : b ≤ c := by by_contra! h; exact bad01230132_2 _ _ _ _ _ _ H h
  by_cases hcut0 : (a ≤ f)
  · by_cases hcut1 : (b ≤ a)
    · by_cases hcut2 : (a + c ≤ 2*d + e)
      · by_cases hcut3 : (d + 1 ≤ c)
        · by_cases hcut4 : (c ≤ f)
          · by_cases hcut5 : (a ≤ d)
            · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
            · by_cases hcut6 : (a + b ≤ e + f)
              · by_cases hcut7 : (e + 1 ≤ f)
                · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
                · exact False.elim (bad03120312_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
              · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
          · by_cases hcut5 : (a ≤ e)
            · by_cases hcut6 : (e ≤ 0)
              · exact False.elim (bad30121230_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
              · unfold cells
                right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell21
                repeat' constructor <;> omega
            · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
        · by_cases hcut4 : (b ≤ e)
          · by_cases hcut5 : (d ≤ b)
            · unfold cells
              right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell16
              repeat' constructor <;> omega
            · unfold cells
              right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell13
              repeat' constructor <;> omega
          · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
      · exact False.elim (bad01230213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
    · by_cases hcut2 : (e ≤ 0)
      · by_cases hcut3 : (b ≤ d)
        · by_cases hcut4 : (b ≤ f)
          · by_cases hcut5 : (f ≤ b)
            · by_cases hcut6 : (a ≤ 0)
              · unfold cells
                right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell15
                repeat' constructor <;> omega
              · by_cases hcut7 : (b + 1 ≤ d)
                · by_cases hcut8 : (a + c ≤ b + d)
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; right; left; unfold cell10
                    repeat' constructor <;> omega
                  · unfold cells
                    right; right; right; left; unfold cell3
                    repeat' constructor <;> omega
                · unfold cells
                  right; right; right; right; right; right; right; right; right; left; unfold cell9
                  repeat' constructor <;> omega
            · exact False.elim (bad30121302_1 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (d ≤ b)
            · by_cases hcut6 : (c ≤ b)
              · exact False.elim (bad01230132_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
              · by_cases hcut7 : (a ≤ 0)
                · exact False.elim (bad03121023_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                · by_cases hcut8 : (f ≤ a)
                  · exact False.elim (bad30121230_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; left; unfold cell9
                    repeat' constructor <;> omega
            · by_cases hcut6 : (a + c ≤ d + f)
              · unfold cells
                right; right; right; right; right; right; right; right; right; right; left; unfold cell10
                repeat' constructor <;> omega
              · by_cases hcut7 : (f ≤ a)
                · exact False.elim (bad30121230_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
                · unfold cells
                  right; right; right; left; unfold cell3
                  repeat' constructor <;> omega
        · exact False.elim (bad10233021_2 _ _ _ _ _ _ H (by omega) (by omega))
      · by_cases hcut3 : (a + b ≤ e + f)
        · by_cases hcut4 : (d ≤ 0)
          · by_cases hcut5 : (b ≤ e)
            · by_cases hcut6 : (f ≤ 0)
              · by_cases hcut7 : (c ≤ b)
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; unfold cell22
                  repeat' constructor <;> omega
                · exact False.elim (bad23013102_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
              · unfold cells
                right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell14
                repeat' constructor <;> omega
            · exact False.elim (bad10232031_2 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (a ≤ e)
            · by_cases hcut6 : (c ≤ d)
              · by_cases hcut7 : (d ≤ b)
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell16
                  repeat' constructor <;> omega
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell13
                  repeat' constructor <;> omega
              · unfold cells
                right; right; right; right; right; right; left; unfold cell6
                repeat' constructor <;> omega
            · exact False.elim (bad30123102_1 _ _ _ _ _ _ H (by omega) (by omega))
        · by_cases hcut4 : (e ≤ d)
          · by_cases hcut5 : (c ≤ b)
            · by_cases hcut6 : (d ≤ e)
              · by_cases hcut7 : (a + b ≤ d + 2*f)
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; left; unfold cell11
                  repeat' constructor <;> omega
                · exact False.elim (bad01230132_10 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
              · exact False.elim (bad01230132_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
            · by_cases hcut6 : (a + c ≤ d + f)
              · by_cases hcut7 : (a ≤ d)
                · unfold cells
                  right; right; right; right; left; unfold cell4
                  repeat' constructor <;> omega
                · exact False.elim (bad20132103_1 _ _ _ _ _ _ H (by omega) (by omega))
              · by_cases hcut7 : (f ≤ 0)
                · unfold cells
                  right; right; right; right; right; right; right; left; unfold cell7
                  repeat' constructor <;> omega
                · unfold cells
                  left; unfold cell0
                  repeat' constructor <;> omega
          · by_cases hcut5 : (1 ≤ d)
            · by_cases hcut6 : (f ≤ 0)
              · by_cases hcut7 : (c ≤ b)
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell12
                  repeat' constructor <;> omega
                · unfold cells
                  right; right; right; right; right; right; right; left; unfold cell7
                  repeat' constructor <;> omega
              · by_cases hcut7 : (c ≤ b)
                · unfold cells
                  right; right; right; right; right; left; unfold cell5
                  repeat' constructor <;> omega
                · unfold cells
                  left; unfold cell0
                  repeat' constructor <;> omega
            · exact False.elim (bad10232031_2 _ _ _ _ _ _ H (by omega) (by omega))
  · by_cases hcut1 : (b ≤ e)
    · by_cases hcut2 : (c ≤ b)
      · by_cases hcut3 : (a ≤ d)
        · by_cases hcut4 : (b ≤ d)
          · by_cases hcut5 : (a ≤ 2*f)
            · unfold cells
              right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell16
              repeat' constructor <;> omega
            · exact False.elim (bad01230132_10 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
          · by_cases hcut5 : (b + 1 ≤ e)
            · by_cases hcut6 : (f ≤ 0)
              · exact False.elim (bad30122301_1 _ _ _ _ _ _ H (by omega) (by omega))
              · by_cases hcut7 : (b + c ≤ d + e)
                · exact False.elim (bad10231023_2 _ _ _ _ _ _ H (by omega) (by omega))
                · by_cases hcut8 : (a + b ≤ e + f)
                  · exact False.elim (bad30123201_1 _ _ _ _ _ _ H (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; left; unfold cell5
                    repeat' constructor <;> omega
            · by_cases hcut6 : (f ≤ 0)
              · unfold cells
                right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell12
                repeat' constructor <;> omega
              · unfold cells
                right; right; right; right; right; left; unfold cell5
                repeat' constructor <;> omega
        · by_cases hcut4 : (f ≤ 0)
          · exact False.elim (bad23013102_1 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (d ≤ 0)
            · exact False.elim (bad20131302_1 _ _ _ _ _ _ H (by omega) (by omega))
            · by_cases hcut6 : (b + c ≤ d + e)
              · exact False.elim (bad10231023_2 _ _ _ _ _ _ H (by omega) (by omega))
              · by_cases hcut7 : (b ≤ a)
                · by_cases hcut8 : (f ≤ d)
                  · by_cases hcut9 : (2*a ≤ d + e + f)
                    · unfold cells
                      right; right; right; right; right; right; right; right; left; unfold cell8
                      repeat' constructor <;> omega
                    · exact False.elim (bad02130312_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · exact False.elim (bad03120312_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                · by_cases hcut8 : (a + b ≤ e + f)
                  · exact False.elim (bad30123201_1 _ _ _ _ _ _ H (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; left; unfold cell5
                    repeat' constructor <;> omega
      · by_cases hcut3 : (e ≤ b)
        · by_cases hcut4 : (a + c ≤ 2*d + e)
          · by_cases hcut5 : (f ≤ 0)
            · by_cases hcut6 : (d ≤ a)
              · by_cases hcut7 : (a ≤ d)
                · by_cases hcut8 : (e ≤ a)
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell18
                    repeat' constructor <;> omega
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell19
                    repeat' constructor <;> omega
                · exact False.elim (bad23013102_1 _ _ _ _ _ _ H (by omega) (by omega))
              · by_cases hcut7 : (c ≤ d)
                · unfold cells
                  right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell20
                  repeat' constructor <;> omega
                · by_cases hcut8 : (e ≤ a)
                  · by_cases hcut9 : (c ≤ a + d)
                    · unfold cells
                      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell18
                      repeat' constructor <;> omega
                    · exact False.elim (bad30122130_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; right; right; left; unfold cell7
                    repeat' constructor <;> omega
            · by_cases hcut6 : (b + c ≤ d + e)
              · unfold cells
                right; right; left; unfold cell2
                repeat' constructor <;> omega
              · by_cases hcut7 : (b ≤ a)
                · unfold cells
                  right; left; unfold cell1
                  repeat' constructor <;> omega
                · unfold cells
                  left; unfold cell0
                  repeat' constructor <;> omega
          · by_cases hcut5 : (b ≤ a)
            · exact False.elim (bad01230213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
            · by_cases hcut6 : (a ≤ d)
              · by_cases hcut7 : (f ≤ 0)
                · by_cases hcut8 : (d ≤ a)
                  · exact False.elim (bad23013102_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; right; right; left; unfold cell7
                    repeat' constructor <;> omega
                · unfold cells
                  left; unfold cell0
                  repeat' constructor <;> omega
              · by_cases hcut7 : (d ≤ 0)
                · exact False.elim (bad20131302_1 _ _ _ _ _ _ H (by omega) (by omega))
                · by_cases hcut8 : (f ≤ 0)
                  · exact False.elim (bad23013102_1 _ _ _ _ _ _ H (by omega) (by omega))
                  · unfold cells
                    left; unfold cell0
                    repeat' constructor <;> omega
        · by_cases hcut4 : (f ≤ 0)
          · exact False.elim (bad30122301_1 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (b + c ≤ d + e)
            · by_cases hcut6 : (b ≤ d)
              · by_cases hcut7 : (a + b ≤ e + f)
                · exact False.elim (bad30123201_1 _ _ _ _ _ _ H (by omega) (by omega))
                · unfold cells
                  right; right; left; unfold cell2
                  repeat' constructor <;> omega
              · exact False.elim (bad10231023_2 _ _ _ _ _ _ H (by omega) (by omega))
            · by_cases hcut6 : (b ≤ a)
              · by_cases hcut7 : (a + c ≤ 2*d + e)
                · by_cases hcut8 : (a + b ≤ e + f)
                  · exact False.elim (bad30123201_1 _ _ _ _ _ _ H (by omega) (by omega))
                  · unfold cells
                    right; left; unfold cell1
                    repeat' constructor <;> omega
                · exact False.elim (bad01230213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
              · by_cases hcut7 : (d ≤ 0)
                · exact False.elim (bad20131302_1 _ _ _ _ _ _ H (by omega) (by omega))
                · by_cases hcut8 : (a + b ≤ e + f)
                  · exact False.elim (bad30123201_1 _ _ _ _ _ _ H (by omega) (by omega))
                  · unfold cells
                    left; unfold cell0
                    repeat' constructor <;> omega
    · by_cases hcut2 : (d ≤ e)
      · by_cases hcut3 : (b ≤ a)
        · by_cases hcut4 : (a + c ≤ 2*d + e)
          · by_cases hcut5 : (f ≤ d)
            · by_cases hcut6 : (2*a ≤ d + e + f)
              · by_cases hcut7 : (c ≤ a)
                · by_cases hcut8 : (e ≤ d)
                  · by_cases hcut9 : (2*a ≤ d + 2*f)
                    · unfold cells
                      right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell17
                      repeat' constructor <;> omega
                    · exact False.elim (bad01230132_10 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; right; right; right; left; unfold cell8
                    repeat' constructor <;> omega
                · unfold cells
                  right; left; unfold cell1
                  repeat' constructor <;> omega
              · by_cases hcut7 : (f ≤ 0)
                · exact False.elim (bad23013102_1 _ _ _ _ _ _ H (by omega) (by omega))
                · by_cases hcut8 : (c ≤ b)
                  · exact False.elim (bad02130312_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; left; unfold cell1
                    repeat' constructor <;> omega
            · by_cases hcut6 : (f ≤ e)
              · by_cases hcut7 : (c ≤ a)
                · exact False.elim (bad03120312_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                · unfold cells
                  right; left; unfold cell1
                  repeat' constructor <;> omega
              · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
          · exact False.elim (bad01230213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
        · by_cases hcut4 : (1 ≤ d)
          · by_cases hcut5 : (f ≤ 0)
            · by_cases hcut6 : (a ≤ d)
              · by_cases hcut7 : (c ≤ b)
                · by_cases hcut8 : (e ≤ d)
                  · exact False.elim (bad01230132_10 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; right; right; right; left; unfold cell12
                    repeat' constructor <;> omega
                · unfold cells
                  right; right; right; right; right; right; right; left; unfold cell7
                  repeat' constructor <;> omega
              · exact False.elim (bad23013102_1 _ _ _ _ _ _ H (by omega) (by omega))
            · by_cases hcut6 : (c ≤ b)
              · by_cases hcut7 : (e ≤ d)
                · by_cases hcut8 : (a + b ≤ d + 2*f)
                  · unfold cells
                    right; right; right; right; right; right; right; right; right; right; right; left; unfold cell11
                    repeat' constructor <;> omega
                  · exact False.elim (bad01230132_10 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega) (by omega))
                · unfold cells
                  right; right; right; right; right; left; unfold cell5
                  repeat' constructor <;> omega
              · unfold cells
                left; unfold cell0
                repeat' constructor <;> omega
          · exact False.elim (bad10232031_2 _ _ _ _ _ _ H (by omega) (by omega))
      · by_cases hcut3 : (f ≤ 0)
        · by_cases hcut4 : (c + 1 ≤ d)
          · exact False.elim (bad20133201_1 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (d + 1 ≤ b)
            · by_cases hcut6 : (a ≤ e)
              · by_cases hcut7 : (c ≤ b)
                · exact False.elim (bad01230132_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
                · unfold cells
                  right; right; right; right; right; right; right; left; unfold cell7
                  repeat' constructor <;> omega
              · exact False.elim (bad30122130_1 _ _ _ _ _ _ H (by omega) (by omega))
            · by_cases hcut6 : (c ≤ b)
              · exact False.elim (bad01230132_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
              · by_cases hcut7 : (a ≤ e)
                · unfold cells
                  right; right; right; right; right; right; right; left; unfold cell7
                  repeat' constructor <;> omega
                · exact False.elim (bad30122130_1 _ _ _ _ _ _ H (by omega) (by omega))
        · by_cases hcut4 : (e ≤ 0)
          · exact False.elim (bad30121230_1 _ _ _ _ _ _ H (by omega) (by omega))
          · by_cases hcut5 : (c ≤ b)
            · exact False.elim (bad01230132_6 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
            · by_cases hcut6 : (c + 1 ≤ d)
              · by_cases hcut7 : (b + c ≤ d + e)
                · exact False.elim (bad10231032_2 _ _ _ _ _ _ H (by omega) (by omega))
                · by_cases hcut8 : (b ≤ a)
                  · by_cases hcut9 : (f ≤ e)
                    · unfold cells
                      right; left; unfold cell1
                      repeat' constructor <;> omega
                    · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
                  · by_cases hcut9 : (a + c ≤ d + f)
                    · exact False.elim (bad20132301_1 _ _ _ _ _ _ H (by omega) (by omega))
                    · unfold cells
                      left; unfold cell0
                      repeat' constructor <;> omega
              · by_cases hcut7 : (b ≤ a)
                · by_cases hcut8 : (a + c ≤ 2*d + e)
                  · by_cases hcut9 : (f ≤ e)
                    · unfold cells
                      right; left; unfold cell1
                      repeat' constructor <;> omega
                    · exact False.elim (bad02130213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega) (by omega))
                  · exact False.elim (bad01230213_5 _ _ _ _ _ _ H (by omega) (by omega) (by omega))
                · unfold cells
                  left; unfold cell0
                  repeat' constructor <;> omega

open Jovovic OMA.S_oeis_a052281
abbrev Id := Fin 10
def values (a b c d e f : ℕ) : Id → ℕ :=
  ![0,a,b,c,b+c-(d+e),d,e,a+c-(d+f),f,a+b-(e+f)]
def labels : Fin 4 → Fin 4 → Id :=
  ![![0,1,2,3],![1,4,5,6],![2,5,7,8],![3,6,8,9]]
def cols (s t : Fin 4 → Fin 4) : List Id :=
  (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => labels (s i) (t j)

private lemma actual (a b c d e f : ℕ) (i j : Fin 4) :
    values a b c d e f (labels i j) = matrix ![a,b,c,d,e,f] i j := by
  fin_cases i <;> fin_cases j <;> rfl
private lemma flat_eq (a b c d e f : ℕ) (s t : Fin 4 → Fin 4) :
    (cols s t).map (values a b c d e f) =
    flat (fun i j => matrix ![a,b,c,d,e,f] (s i) (t j)) := by
  simp [cols,flat,List.map_flatMap,List.map_map,Function.comp_def,actual]

def bit (mask : ℕ) (i j : Id) : Bool := mask.testBit (10*i.val+j.val)
def cmp (weak strong : ℕ) : List Id → List Id → Bool
  | [], _ => true
  | _::_, [] => true
  | i::xs, j::ys => bit strong i j || ((i == j || bit weak i j) && cmp weak strong xs ys)

private theorem cmp_ok {F : Id → ℕ} {w s : ℕ}
    (hw : ∀ i j, bit w i j → F j ≤ F i)
    (hs : ∀ i j, bit s i j → F j < F i)
    (xs ys : List Id) (hl : xs.length = ys.length) (hc : cmp w s xs ys) :
    ¬xs.map F < ys.map F := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at hl
    | cons j ys =>
      simp only [cmp,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hc
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.map_cons,List.cons_lt_cons_iff]
      rcases hc with hh | ⟨he,hh⟩
      · have := hs i j hh; omega
      · have hji : F j ≤ F i := he.elim (fun eq => by simp [eq]) (hw i j)
        have ht := ih ys hl hh
        exact fun hl => hl.elim (Nat.not_lt_of_ge hji) (fun h => ht h.2)

theorem fixed_chart (a b c d e f w s : ℕ)
    (hw : ∀ i j, bit w i j → values a b c d e f j ≤ values a b c d e f i)
    (hs : ∀ i j, bit s i j → values a b c d e f j < values a b c d e f i)
    (ht : ∀ r c : Equiv.Perm (Fin 4), cmp w s (cols r c) (cols id id)) :
    ∀ r t : Equiv.Perm (Fin 4), ¬flat (fun i j => matrix ![a,b,c,d,e,f] (r i) (t j)) <
      flat (matrix ![a,b,c,d,e,f]) := by
  intro r t
  have len (r c : Fin 4 → Fin 4) : (cols r c).length=16 := by rfl
  have h := cmp_ok hw hs (cols r t) (cols id id) ((len _ _).trans (len _ _).symm) (ht _ _)
  simpa only [flat_eq, id_eq] using h

def pack : List Id → List Id → ℕ
  | i::xs, j::ys => if i=j then pack xs ys else
      (10*i.val+j.val+1) + 128*pack xs ys
  | _, _ => 0

def accepts (w s : ℕ) : ℕ → ℕ → Bool
  | 0, p => p==0
  | k+1,p => if p=0 then true else
    let a := p%128-1
    s.testBit a || (w.testBit a && accepts w s k (p/128))

private lemma unpack (w s : ℕ) (xs ys : List Id) (h : xs.length=ys.length)
    {k : ℕ} (hl : xs.length ≤ k) (ha : accepts w s k (pack xs ys)) : cmp w s xs ys := by
  induction xs generalizing k ys with
  | nil => cases ys <;> simp [cmp]
  | cons i xs ih =>
    cases ys with
    | nil => simp at h
    | cons j ys =>
      cases k with
      | zero => simp at hl
      | succ k =>
        simp only [List.length_cons,Nat.succ.injEq] at h
        simp only [List.length_cons,Nat.succ_le_succ_iff] at hl
        by_cases hij : i=j
        · subst j
          simp only [pack,if_pos rfl] at ha
          simp [cmp, ih ys h (k := k+1) (by omega) ha]
        · let q := 10*i.val+j.val+1+128*pack xs ys
          have hpos : q ≠ 0 := by dsimp [q]; omega
          have hd : q/128=pack xs ys := by dsimp [q]; omega
          have hm : q%128-1=10*i.val+j.val := by dsimp [q]; omega
          simp only [pack,hij,if_false] at ha
          change accepts w s (k+1) q at ha
          simp only [accepts,hpos,if_false,hd,hm,Bool.or_eq_true,Bool.and_eq_true] at ha
          simp only [cmp,bit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,hij,false_or]
          exact ha.imp_right fun hh => ⟨hh.1,ih ys h hl hh.2⟩
def table : List ℕ := [
  0,51103640574790689,39228190195828374,10695786226719763776901270,13682776685162883793159840,39835157660714784,21111530865721611,3682300938558173947940148735394059,5996817198064581310728971,1654183764641610217066700126833419,3663434732289182657411668351438859,6159738919410714686853131,10471446041693611719082261,2871004938246056294149405540892949,22325465793233301,6162284571306747731447957,2852138731977065003620925156937749,1644701530761622407005421059657749,3672794139305440055469270557212959,10622654074967417797443871,13647331249523550088200607,22932433258119711,2852114166604318921211326045932319,1644676965388876324595821948652319,
  51014906638901537,741990989892705881121,13670782361350076655060630,1172233675565607254361346198,1556443814812421229717620384,9161014587129739950966560,13693935186976654211318027,198600938523608993536867320075,223401849230531658524519353099,9699072789678925050705466641163,25426503557585823140421207904267,75817695779458434190045941771,223974601451540172748735332629,19083049676736497207801077580053,13635183748034903885545877,588985720470383314946035861,2443296462697600320713841946185749,1235859261482157724098337848905749,25499623959494447625127810253087,150085066887350279554768011551,1551875476464214614250750367,4627270368979903826592287,2443271897324854238304242835180319,1235834696109411641688738737900319,
  39100217705044886,13717843145937712308390945,642720736347485996694,1369060543309836340116557974,1751395230501381005451331232,10693074470621704874198816,5667480380653896442118411,3682300935512154623540224925909259,767592975325861238915779339,12923310649269803939393908001547,3663434729254877015454913239502859,100921150392405744708885745675,1340345196347086880037355797,2871004936711193518062330970652949,5993320802600606153965973,100962858423980647738322784405,2852138730453915909977019284246549,12849230697175572761629637693461,28693704189618952550954735714591,174041552848679204799383830815,223597851485465223700995768735,6155784160003459994911263,22282141914697140168674936671007,100383115470324049537126320927,
  10648190390663731517528982,1171051396056549135726513185,1361469018635475483747518102,16017572966612850937265897312406,9124926717840782136837792,976073654701980402151950112,174455453306542887288859066635,19185930321794370138291493683467,22232036532161646789808435022603,833305339258268430839674799934219,148927013007924756371753455627,50665523498822364875838263307,174262036979879689861598494997,2050151078235369077186869330460949,173686286056143383394843230613,6510006045979928400666457870485,15893729208992991473479859621909,50473606340502361061974036501,149503247711889975029979627807,15992048008993159737098312581407,148927496515759074628254171551,50666005908275525173768389151,2034404674293416570103396743301919,6460683383421671668528711944991,
  13694209709389829067088032,1556067528875199251041750049,1749860140079504138701375126,9158074131997044710281366,25500775450821016294646427813536,1172609865694433716304611104,224361433824551269540834541835,25420914274853017300270699790603,223401848952365288918991555339,75773982277720261362656496395,3254592458452356193199886801358859,9704665035879973102748637925387,28668748950193468235247626961173,149086301709512483059748323605,223398850249650164112892920213,75390148330217537475237187733,19088253591026523988512219385877,1235859258435952491106488748822549,3263951865468705104401576262582559,150085066700709721401532317983,25425927830736011399339981537695,75813197538726185489957061151,149125481828534645613924502303,9654958539556789962601805335327,
  39667600354287776,9148839021094358512831521,10636476685044275309184662,977635068036744141900845206,1167990718632403640250664608,465428143653291296544,10647915809982248054128907,2455799078379528327120889074696459,173687784755373209950712023819,833305337735212291491731572542219,19062663780689406432296336150539,395824309932395004038287371,174262036598715907403038277909,16016805286814944952326489129237,10600969568104445103079829,50859422141267635026054418581,124169747546381522914905214997,6460620088528162740911011483669,2449461212199233869769106920784159,976077148231126534039240991,148927496891173554393092325791,3092407581522531848749599,15893786506018440730622881221407,826967471554917834139949418629919,
  20944013553915147,13718029043933283263436043,10530237118034252560783883,175239761538559588246762805771,224178613209691666590521286411,10693168694426557507002123,345891322455609318057,224749813144419795588340359081,767592601352357078687242793,12923310661262579775814226663977,28620583846009239378735638208297,788446581684526157564567337,1340345093336742739387094451,22429726080047314665067296530355,5992946602239034470389043,100962870416283992124596147507,2852138731977064986687407307054899,1644701530761622401242941306363699,28693704213323750300378741970365,1359699721595697899372223165,223597875192176910553357440317,6155878173045479372051773,2852114166604318904277808196049469,1644676965388876318833342195358269,
  3676011432468761694112224159552779,199176689719722873515154593035,3669722697045764597298488610052619,19205876540466892233982308506123,25500775461886692406216882839307,2459141128118823457839817352371979,224361434103425503349860997801,12121639314184080368443305,28595436701508052381809391131177,75774006169366556939268381225,198644559043639110991519899433,9704665059770679531003527913257,28668748985797142072277467141555,149086325599503751461011660723,3660166767047538540052730903483699,9649942044186754469368404366643,2443296462697600303780324096302899,1235859261482157718335858095611699,199215812183550239096376759741,19210888561580835651431604886205,25425927806389675305792572708157,1242123431532408732739994534106429,2443271897324854221370724985297469,1235834696109411635926258984606269,
  5926717775439569842165003,224748572936049565032973849867,1347847384112335851491088907,22430683372814782871142105340427,224178553807559628749179379467,175190762959672099231169863435,725401793536451677627882153,28767976022993520749341043433385,12576238762299075315023667747369,1654183761559802041806802734012969,3663434724709320412803953003290409,12917905703374049294001808170793,10471444667802467731248563,175232234627820557644948250547,767109550607680894241297715,100962846339187173362674685235,22282333796159076094467486474035,100384614727271713151988195123,224169563702529416436623709629,174041517153491957732420033213,28620520444582945982767222183229,100854820823610659821058872637,2852114160535613224916459937028669,12849038768116198007866919672381,
  1631825417541336705464242159834379,9604268373370968171733706593547,12724070701704097457709895047691,823722914175144712864812667755019,74649512444693610751043755787,820578546463646164436126459059979,12748444157565684349727381920425,75031847313457538398788886441,1625512116710269452316405169084969,418074910996772764011006715222569,9530380267876761937900290137897,414930543285274215582320506527529,99403803654318711554985432499,6434951433042015692275837509555,1625487551337431856762036976571699,418050345623935168456638522709299,814240680259741315733921275797299,3216887579603315540593006534451,4555972548547012014740925,50079683236933811516065127101,74453102120482965529206936893,3241261848692953429760895964477,6361068650449976692184111602237,25130441036023587404931324477,
  3676011423330519253472402830349579,25494605823924270615640329409803,3669722687919235839101835978398219,150045850885074242486525745675,3264099253135923091801315056738059,19212040003840984867986157166347,28718263493847375254159858080425,198600857077101950591401041833,3660215888690112337849447486806569,9699068184814610442864846428713,3254592453906799590548926565146409,1242197123045782671123090087173929,223974600894518144602228135347,9099503540915897501425587,28595052796443101439256340682035,75390136245429692599102330163,149126980902456020372491034419,9655150444446090862005444075315,25499623913279071381070350751165,150085066421841071033822157501,3254518757788652856464557400610109,1242123426927635937038720922637629,19088061638539784261138412427837,1235834691516352522668154070686269,
  6079023395615573074072843,75033346493332369342970451211,99406801979487806134464207371,50276056680425649632046995979,9555137605560626467547682365195,391282341456432307391782667,778103275821782607909100201,9604076434168259832385366761385,12699313328325104180104746195497,418074909473716624663063487830569,1219888680403900565667941020032809,3241644857588729004877962633001,99403803273154929096425215411,50273057977680779133437288371,99211886025989895025343026483,3266018313289322386236017464627,6361255302630352806199666368307,411761608666168249720880444923699,74645067419992048575154329021,3056620536044385261525693,74453150173536375428490679613,197830830771774907025806653,49695836932764219597845125693,3216694929554879756102772906557,
  10495884740984217896376853,224753142103015109681028061717,1347883077644196070780920853,175239749543636311911186097173,28694859456534597942792629872917,175195332126643273035139934485,725437488723477118978247475,28767976058688707774782373153587,5996820119731567469077555,100963364447420253584118572083,223598311111747862989364177203,100921150392405655016489249075,21960215696950643253152433654599,2871004936711193495323729976412999,767145062732656987346377287,12923245878269511430216153881159,22282333831671217870072881981767,1644701529238473301924862892009799,3672794136271225898332482658192209,22277318764630915475720136444753,223597851485465003100633995857,100856367677485208267463481937,174079233708571230945191765073,12849038780201466820317391184977,
  2858351843092636884200684698884629,19186506072990472670963542841877,2855207475369424653285192924750869,2050249339726444897230411122664469,149502799345074924007969351957,15991990758637224169233817168149,22330298023237489351348347620147,149890080639018295079768214323,173687785407512863821918446643,6510197962955222026242563040307,9089783508782746533275955,50665523498822275183441766707,2855109213878348810503050138307399,2050151078235369054448268336220999,22231844615186352853939572251207,833280773885430823805017444899399,124169759445257569263980226887,6460621611584290652201943918919,19136415707121888614113879083857,2046982145151124423609983016520529,148927496515758854027892398673,830111840801186192966732125198929,15893786517917316777310205879377,826967473077973962051240351065169,
  22078744224225813,13717564266115613936900629,10530057688376209851638805,175239713850115446507836859413,224178553807559539459804195093,10692795590799952410994965,5667201512001045827570483,3682300930943170644568347321355059,767592697894228239257510963,1654183761559802036088652411757619,28620583786791565636720965888307,100921138307609715739366418739,1340344917478535200768871239,22429726032361025660743966837575,365786338123238939207,788772237024855123331177031,174080732782492737658554263879,12849230685090773482200783219015,3672794131702241947728702876765009,174041517153491911665884744529,1746857937291438884278934097,6155689747534482890709585,22282141879184478275330370282577,1644676962318873339249007967167569,
  6079023396750303744383509,586198020835629689052912149,99406802357063259974370419733,6435335266993318024583388128277,74649512444693521461668571413,50084139798806528244457826581,99597219980981906499341273907,9604076456122553567738739346227,99213386029679529569908237363,418074910996772758292856392967219,74456095842787114329929066803,3241644869416204764866856249651,12723686867752794898369304415047,823673783429378002893497791990599,775092864674297245458569799,3266018325186993458898923739719,6361255314529228984841786992967,411761610189224383394651130652999,74645054235383075909533518673,50079683236933765449529838417,4544256721220194261965393,197830923382137923438795345,49695848831640398578215396433,3216696452611013429873458635857,
  2858351833954394443560863369681429,2455872766882580244689028656716309,2855207466242895895088540293096469,16017572907025527406521146991637,19136352330596054078568782457109,124937368214529917434744432917,2858278137836339222620922373622579,2455799070764525023749087660657459,22232036461045096826844935955507,833305334653404110513683857466419,148927001568962113444622018867,6485182402984942378116355090739,22305540662125780518862855162695,125131290930692836336579431239,173686285500551245695578085959,6510006010005148984283881593415,7578717049232531961784647,50473570457235958226901363015,2449461204596035762028539240336209,15992047949407981000350644718417,19062719542851308450906966760017,830111836196413397265458513730129,124170206707864667453045711953,826967468484914848793135437145169,
  1631825412972261230369068884843029,1229346345900447031497234171877909,12724070666096657127870057767957,50276056586715311535696438293,1223057610477449934596224886597909,6410769870356529225565186713877,1631800847599332121669931610819379,1229321780527517922798096897854259,99213385751513159964380439603,3266210218270640833567003042867,9530380291949960253183722957107,414930540227263781285065131190579,1628631914515087490787668510198599,6434951409152024246229337951047,12699121459220012322641386216007,418050342566016247303811315849799,49697306958833988029509380423,411761607143019150402802030569799,9554565595544842101623440100177,50079659346942321835361061713,74453126466790822230203996753,3241258790774032276933689104977,3033192445901568629122129,25130417238035054329462613073,
  3676011427899686213343224624635679,25494610393091230486462123695903,28669708535062561809514332416287,150045886578594891738977364255,3264099257705090051715773718588959,2459141125060813017868735717109279,28718263529542562235274461761597,198600892772288931705984077885,223401848952365023989370218813,4624876848004340022470973,25426503581659032494444472987197,75817695592812288818199981629,3669599865624763900113749992788049,19083046618817553360356025782353,3660166762490268254914965102157649,75390148330217403458711412561,2443296459651395059440476194631249,9655150456530878703093830118993,3263951865468705070403629960122459,2458993732824428036556591958642779,3254518762334209425204845069492059,9704089284956951608697977888603,19088061674052423592790404393307,75429363590287287907213371739,
  10648190355486394868358943,149894578521575927268322533151,174268034007731407696683854111,16017572954713971332109175318815,149502811984913666983043526175,976073562279640237060976159,1362933223677461798568906813,19185930299840064789679565131837,173687784755372945021090687293,50860921492627702291094792509,148927060786635722822672477757,3092377421345788945296957,22305540684635602149642641330257,2050151076712312909426498848903249,173686285403789317896357306193,50859422141267501009528643409,15893727685936823844019980758609,50473594441626137737754046033,2449461212199233835771160618324059,15992047996618738247585385205851,19062719602070181051643250368347,395828170434750060114009947,2034404672770360402473936864438619,6460683371522795445542741600603,
  13694209692368355586268959,1556067249995376806388522783,223982097651320545064900356383,150045850885074026335628126495,25500775415124399022061239922207,150094062530007692933126745631,224361433545682616343938256957,25420909705869032654566835310653,28595436630391502283848400005437,75773970193864055085065529661,3254592453906799573571430934670909,75817695498399820542597459517,223974600894517918554097963089,149086266014338614155128819793,1745303515407901361795784529,4601448745447894361268049,19088253555514376452100804079185,75430862847234996203177373265,3263951860899721119799850178695259,19210888501995656920110216826971,25425927795223850308499942170459,592290605033700907552137051,2443271889733092391313434697296219,9654958527471503994688713517403,
  22646126873468703,4579672027179891941662495,6067309691129092262324511,50276056680425433481149376799,74649512543442261641182309919,3056893292627029386391071,6078931842354847438655549,1229321783573537241524194447413309,99213385377539520806659844413,3266210230263411041180367415613,1219888680403900548690445389557309,197854300389936380108926525,99403803273154703048295043153,823673781906321857871728304672849,6055412965450706019966801,199341938066974548025630545,814240678736685165037979246816849,3216887567704439362288138317393,9554568629758965240465036660827,391247428613509094455955547,581665235730620303622561627,94333091144757731163,6361067127393825996242082621787,25130429137147409438312753499,
  2858351833954394437887037109755679,2455872766882580239015202396790559,22306308330022624136691211823391,2050249332099267486085525517330719,149502752582781629141701619231,15991983131459813024348211834399,2858278137836339216947096113696829,2455799070764525018075261400731709,2845700667013772388162325541579069,6510197926979719569061388446013,19062656200827144847085357526589,50665487523319818002267172413,174262036422857614924358602833,16016805239128661318380643897425,22231844544070553775207734599505,50859421953165182112951131985,124169700134637322253564931665,3080662259352442107850321,19136415660906529345471347937371,2046982137524221551897359177535579,2440028101484967476042265484877659,6485248720284479621809627783003,2034404666701654723112588605417819,50474088652643728222845921627,
  1631825412972261224695242624917279,1229346345900447025823407911952159,99406802078880090123475609887,6435335243099537927387846502687,9555137581855077570685889932831,820578543405635724465044823797279,1631800847599332115996105350893629,1229321780527517917124270637928509,12699313376193678801614435543357,25517267330239337185475520829,1219888677369594906733690277621309,3241644845525498246962804485693,12723686832149120976399402782801,823673780371459081784653734432849,1625487546780161571624271175245649,3266018301297001887734259212113,814240677213536071394073374125649,25131934029725289603031625297,74645043715194033542318248027,6410196396408601047402869477467,9530000187749219571639851179867,25322334302922082836777590619,49695825033662862307197741403,1533838942750821795752283]
private def rows : List (Fin 4 → Fin 4) := [![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
private theorem in_rows (r : Equiv.Perm (Fin 4)) : (r : Fin 4 → Fin 4) ∈ rows := by
  have raw : ∀ a b c d : Fin 4, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      (![a,b,c,d] : Fin 4 → Fin 4) ∈ rows := by decide
  have hv : (r : Fin 4 → Fin 4) = ![r 0,r 1,r 2,r 3] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact raw _ _ _ _ (r.injective.ne (by decide)) (r.injective.ne (by decide))
    (r.injective.ne (by decide)) (r.injective.ne (by decide)) (r.injective.ne (by decide)) (r.injective.ne (by decide))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
private theorem ref_table : table = rows.flatMap (fun r => rows.map fun t => pack (cols r t) (cols id id)) := by decide

theorem certificate (w s : ℕ) (h : table.all (accepts w s 16)) :
    ∀ r t : Equiv.Perm (Fin 4), cmp w s (cols r t) (cols id id) := by
  intro r t
  apply unpack w s _ _ (by rfl) (k:=16) (by rfl)
  apply List.all_eq_true.mp h
  rw [ref_table]
  exact List.mem_flatMap.mpr ⟨r,in_rows r,List.mem_map.mpr ⟨t,in_rows t,rfl⟩⟩

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_0_1239150146850664133029790720 : ∀ r c : Equiv.Perm (Fin 4), cmp 0 1239150146850664133029790720 (cols r c) (cols id id) := certificate 0 1239150146850664133029790720 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1026_1239150149158761141080424448 : ∀ r c : Equiv.Perm (Fin 4), cmp 1026 1239150149158761141080424448 (cols r c) (cols id id) := certificate 1026 1239150149158761141080424448 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside0 (a b c d e f : ℕ) (h : cell0 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · apply fixed_chart a b c d e f 0 1239150146850664133029790720 _ _ mask_0_1239150146850664133029790720
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 1026 1239150149158761141080424448 _ _ mask_1026_1239150149158761141080424448
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2101248_1239169036334610010118030336 : ∀ r c : Equiv.Perm (Fin 4), cmp 2101248 1239169036334610010118030336 (cols r c) (cols id id) := certificate 2101248 1239169036334610010118030336 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_77390437069313662605332480_1239150146868678531537175552 : ∀ r c : Equiv.Perm (Fin 4), cmp 77390437069313662605332480 1239150146868678531537175552 (cols r c) (cols id id) := certificate 77390437069313662605332480 1239150146868678531537175552 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_18049582883672064_1239206815248458568770257920 : ∀ r c : Equiv.Perm (Fin 4), cmp 18049582883672064 1239206815248458568770257920 (cols r c) (cols id id) := certificate 18049582883672064 1239206815248458568770257920 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_77428216163341390724468736_1239150146850664133027693568 : ∀ r c : Equiv.Perm (Fin 4), cmp 77428216163341390724468736 1239150146850664133027693568 (cols r c) (cols id id) := certificate 77428216163341390724468736 1239150146850664133027693568 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside1 (a b c d e f : ℕ) (h : cell1 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : (b+c-(d+e)) < d
  · by_cases hs1 : (b+c-(d+e)) < (a+c-(d+f))
    · apply fixed_chart a b c d e f 2101248 1239169036334610010118030336 _ _ mask_2101248_1239169036334610010118030336
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 77390437069313662605332480 1239150146868678531537175552 _ _ mask_77390437069313662605332480_1239150146868678531537175552
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : d < (a+c-(d+f))
    · apply fixed_chart a b c d e f 18049582883672064 1239206815248458568770257920 _ _ mask_18049582883672064_1239206815248458568770257920
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 77428216163341390724468736 1239150146850664133027693568 _ _ mask_77428216163341390724468736_1239150146850664133027693568
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1099511627776_1239150153774947460600300544 : ∀ r c : Equiv.Perm (Fin 4), cmp 1099511627776 1239150153774947460600300544 (cols r c) (cols id id) := certificate 1099511627776 1239150153774947460600300544 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929496059176853295857680_1239150149163261442172912640 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929496059176853295857680 1239150149163261442172912640 (cols r c) (cols id id) := certificate 158456929496059176853295857680 1239150149163261442172912640 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1099513729024_1239169043258893337688540160 : ∀ r c : Equiv.Perm (Fin 4), cmp 1099513729024 1239169043258893337688540160 (cols r c) (cols id id) := certificate 1099513729024 1239169043258893337688540160 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929498365019862511652880_21046209664907448725613315072 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929498365019862511652880 21046209664907448725613315072 (cols r c) (cols id id) := certificate 158456929498365019862511652880 21046209664907448725613315072 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_9227876804746805264_1239150153770443860972930048 : ∀ r c : Equiv.Perm (Fin 4), cmp 9227876804746805264 1239150153770443860972930048 (cols r c) (cols id id) := certificate 9227876804746805264 1239150153770443860972930048 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_9230128604562591760_1239169043252137938264261632 : ∀ r c : Equiv.Perm (Fin 4), cmp 9230128604562591760 1239169043252137938264261632 (cols r c) (cols id id) := certificate 9230128604562591760 1239169043252137938264261632 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside2 (a b c d e f : ℕ) (h : cell2 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : b < d
  · by_cases hs1 : a < b
    · by_cases hs2 : b < e
      · apply fixed_chart a b c d e f 1099511627776 1239150153774947460600300544 _ _ mask_1099511627776_1239150153774947460600300544
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 158456929496059176853295857680 1239150149163261442172912640 _ _ mask_158456929496059176853295857680_1239150149163261442172912640
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · by_cases hs2 : b < e
      · apply fixed_chart a b c d e f 1099513729024 1239169043258893337688540160 _ _ mask_1099513729024_1239169043258893337688540160
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 158456929498365019862511652880 21046209664907448725613315072 _ _ mask_158456929498365019862511652880_21046209664907448725613315072
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : a < b
    · apply fixed_chart a b c d e f 9227876804746805264 1239150153770443860972930048 _ _ mask_9227876804746805264_1239150153770443860972930048
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 9230128604562591760 1239169043252137938264261632 _ _ mask_9230128604562591760_1239169043252137938264261632
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1152921504606846976_3717448075914494433081426944 : ∀ r c : Equiv.Perm (Fin 4), cmp 1152921504606846976 3717448075914494433081426944 (cols r c) (cols id id) := certificate 1152921504606846976 3717448075914494433081426944 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2480715783002140571103920128_1241567997343733900463047680 : ∀ r c : Equiv.Perm (Fin 4), cmp 2480715783002140571103920128 1241567997343733900463047680 (cols r c) (cols id id) := certificate 2480715783002140571103920128 1241567997343733900463047680 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_3458764513820541954_3717448075914494450261295104 : ∀ r c : Equiv.Perm (Fin 4), cmp 3458764513820541954 3717448075914494450261295104 (cols r c) (cols id id) := certificate 3458764513820541954 3717448075914494450261295104 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside3 (a b c d e f : ℕ) (h : cell3 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : a < (a+b-(e+f))
    · apply fixed_chart a b c d e f 1152921504606846976 3717448075914494433081426944 _ _ mask_1152921504606846976_3717448075914494433081426944
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 2480715783002140571103920128 1241567997343733900463047680 _ _ mask_2480715783002140571103920128_1241567997343733900463047680
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 3458764513820541954 3717448075914494450261295104 _ _ mask_3458764513820541954_3717448075914494450261295104
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1180591620717411303424_1241566817900524473781584896 : ∀ r c : Equiv.Perm (Fin 4), cmp 1180591620717411303424 1241566817900524473781584896 (cols r c) (cols id id) := certificate 1180591620717411303424 1241566817900524473781584896 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_19809459660806504557714866304_1239148966265798815059543040 : ∀ r c : Equiv.Perm (Fin 4), cmp 19809459660806504557714866304 1239148966265798815059543040 (cols r c) (cols id id) := certificate 19809459660806504557714866304 1239148966265798815059543040 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_9672587150789825500577920_1246402521176731190666724352 : ∀ r c : Equiv.Perm (Fin 4), cmp 9672587150789825500577920 1246402521176731190666724352 (cols r c) (cols id id) := certificate 9672587150789825500577920 1246402521176731190666724352 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1180591620717411304450_1241566820206369682018533376 : ∀ r c : Equiv.Perm (Fin 4), cmp 1180591620717411304450 1241566820206369682018533376 (cols r c) (cols id id) := certificate 1180591620717411304450 1241566820206369682018533376 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_19810670947809360621712180354_3713820121322789943920033792 : ∀ r c : Equiv.Perm (Fin 4), cmp 19810670947809360621712180354 3713820121322789943920033792 (cols r c) (cols id id) := certificate 19810670947809360621712180354 3713820121322789943920033792 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside4 (a b c d e f : ℕ) (h : cell4 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : a < d
    · by_cases hs2 : a < f
      · apply fixed_chart a b c d e f 1180591620717411303424 1241566817900524473781584896 _ _ mask_1180591620717411303424_1241566817900524473781584896
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 19809459660806504557714866304 1239148966265798815059543040 _ _ mask_19809459660806504557714866304_1239148966265798815059543040
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 9672587150789825500577920 1246402521176731190666724352 _ _ mask_9672587150789825500577920_1246402521176731190666724352
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : a < f
    · apply fixed_chart a b c d e f 1180591620717411304450 1241566820206369682018533376 _ _ mask_1180591620717411304450_1241566820206369682018533376
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 19810670947809360621712180354 3713820121322789943920033792 _ _ mask_19810670947809360621712180354_3713820121322789943920033792
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_4303355904_1239150183744152276153926656 : ∀ r c : Equiv.Perm (Fin 4), cmp 4303355904 1239150183744152276153926656 (cols r c) (cols id id) := certificate 4303355904 1239150183744152276153926656 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_4303356930_1239150186052249284204560384 : ∀ r c : Equiv.Perm (Fin 4), cmp 4303356930 1239150186052249284204560384 (cols r c) (cols id id) := certificate 4303356930 1239150186052249284204560384 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside5 (a b c d e f : ℕ) (h : cell5 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · apply fixed_chart a b c d e f 4303355904 1239150183744152276153926656 _ _ mask_4303355904_1239150183744152276153926656
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 4303356930 1239150186052249284204560384 _ _ mask_4303356930_1239150186052249284204560384
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1237940039285380274899124224_3627961510356125693772800 : ∀ r c : Equiv.Perm (Fin 4), cmp 1237940039285380274899124224 3627961510356125693772800 (cols r c) (cols id id) := certificate 1237940039285380274899124224 3627961510356125693772800 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1240376785002367767812506112_1210109871126867344360448 : ∀ r c : Equiv.Perm (Fin 4), cmp 1240376785002367767812506112 1210109871126867344360448 (cols r c) (cols id id) := certificate 1240376785002367767812506112 1210109871126867344360448 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1242775744869681801080144384_3627959204513116480078848 : ∀ r c : Equiv.Perm (Fin 4), cmp 1242775744869681801080144384 3627959204513116480078848 (cols r c) (cols id id) := certificate 1242775744869681801080144384 3627959204513116480078848 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1237940039285380279202480128_3627998403844268817908736 : ∀ r c : Equiv.Perm (Fin 4), cmp 1237940039285380279202480128 3627998403844268817908736 (cols r c) (cols id id) := certificate 1237940039285380279202480128 3627998403844268817908736 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1240376794225739808970637824_1210146764615010502050816 : ∀ r c : Equiv.Perm (Fin 4), cmp 1240376794225739808970637824 1210146764615010502050816 (cols r c) (cols id id) := certificate 1240376794225739808970637824 1210146764615010502050816 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1252447151426598838781149696_3627996098001259604247552 : ∀ r c : Equiv.Perm (Fin 4), cmp 1252447151426598838781149696 3627996098001259604247552 (cols r c) (cols id id) := certificate 1252447151426598838781149696 3627996098001259604247552 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1237941219877000992310427648_3626780920987208096154624 : ∀ r c : Equiv.Perm (Fin 4), cmp 1237941219877000992310427648 3626780920987208096154624 (cols r c) (cols id id) := certificate 1237941219877000992310427648 3626780920987208096154624 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1242776925461302518491447808_3626778615144198882460672 : ∀ r c : Equiv.Perm (Fin 4), cmp 1242776925461302518491447808 3626778615144198882460672 (cols r c) (cols id id) := certificate 1242776925461302518491447808 3626778615144198882460672 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_159694870748281029239746068480_158369285831659738163577856 : ∀ r c : Equiv.Perm (Fin 4), cmp 159694870748281029239746068480 158369285831659738163577856 (cols r c) (cols id id) := certificate 159694870748281029239746068480 158369285831659738163577856 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_159709377860424499874016363136_158369283523565066709369856 : ∀ r c : Equiv.Perm (Fin 4), cmp 159709377860424499874016363136 158369283523565066709369856 (cols r c) (cols id id) := certificate 159709377860424499874016363136 158369283523565066709369856 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1237941219877000992310428674_3626780920989407119409152 : ∀ r c : Equiv.Perm (Fin 4), cmp 1237941219877000992310428674 3626780920989407119409152 (cols r c) (cols id id) := certificate 1237941219877000992310428674 3626780920989407119409152 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_3717465789392742946785461762_3545237007671829200896 : ∀ r c : Equiv.Perm (Fin 4), cmp 3717465789392742946785461762 3545237007671829200896 (cols r c) (cols id id) := certificate 3717465789392742946785461762 3545237007671829200896 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1237940039285380279202481154_3627998406098267654848512 : ∀ r c : Equiv.Perm (Fin 4), cmp 1237940039285380279202481154 3627998406098267654848512 (cols r c) (cols id id) := certificate 1237940039285380279202481154 3627998406098267654848512 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_159694870748281029239746069506_158369285831661937186832384 : ∀ r c : Equiv.Perm (Fin 4), cmp 159694870748281029239746069506 158369285831661937186832384 (cols r c) (cols id id) := certificate 159694870748281029239746069506 158369285831661937186832384 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_3717465798616114987943593474_3582130495814986891264 : ∀ r c : Equiv.Perm (Fin 4), cmp 3717465798616114987943593474 3582130495814986891264 (cols r c) (cols id id) := certificate 3717465798616114987943593474 3582130495814986891264 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside6 (a b c d e f : ℕ) (h : cell6 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : 0 < (a+c-(d+f))
    · by_cases hs2 : b < c
      · by_cases hs3 : a < e
        · by_cases hs4 : a < f
          · apply fixed_chart a b c d e f 1237940039285380274899124224 3627961510356125693772800 _ _ mask_1237940039285380274899124224_3627961510356125693772800
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · apply fixed_chart a b c d e f 1240376785002367767812506112 1210109871126867344360448 _ _ mask_1240376785002367767812506112_1210109871126867344360448
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 1242775744869681801080144384 3627959204513116480078848 _ _ mask_1242775744869681801080144384_3627959204513116480078848
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · by_cases hs3 : a < e
        · by_cases hs4 : a < f
          · apply fixed_chart a b c d e f 1237940039285380279202480128 3627998403844268817908736 _ _ mask_1237940039285380279202480128_3627998403844268817908736
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · apply fixed_chart a b c d e f 1240376794225739808970637824 1210146764615010502050816 _ _ mask_1240376794225739808970637824_1210146764615010502050816
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 1252447151426598838781149696 3627996098001259604247552 _ _ mask_1252447151426598838781149696_3627996098001259604247552
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · by_cases hs2 : b < c
      · by_cases hs3 : a < e
        · apply fixed_chart a b c d e f 1237941219877000992310427648 3626780920987208096154624 _ _ mask_1237941219877000992310427648_3626780920987208096154624
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 1242776925461302518491447808 3626778615144198882460672 _ _ mask_1242776925461302518491447808_3626778615144198882460672
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · by_cases hs3 : a < d
        · apply fixed_chart a b c d e f 159694870748281029239746068480 158369285831659738163577856 _ _ mask_159694870748281029239746068480_158369285831659738163577856
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 159709377860424499874016363136 158369283523565066709369856 _ _ mask_159709377860424499874016363136_158369283523565066709369856
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : b < c
    · by_cases hs2 : a < f
      · apply fixed_chart a b c d e f 1237941219877000992310428674 3626780920989407119409152 _ _ mask_1237941219877000992310428674_3626780920989407119409152
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 3717465789392742946785461762 3545237007671829200896 _ _ mask_3717465789392742946785461762_3545237007671829200896
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · by_cases hs2 : a < f
      · by_cases hs3 : d < e
        · apply fixed_chart a b c d e f 1237940039285380279202481154 3627998406098267654848512 _ _ mask_1237940039285380279202481154_3627998406098267654848512
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 159694870748281029239746069506 158369285831661937186832384 _ _ mask_159694870748281029239746069506_158369285831661937186832384
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 3717465798616114987943593474 3582130495814986891264 _ _ mask_3717465798616114987943593474_3582130495814986891264
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1208925819614629174706176_3713823663093146297503319040 : ∀ r c : Equiv.Perm (Fin 4), cmp 1208925819614629174706176 3713823663093146297503319040 (cols r c) (cols id id) := certificate 1208925819614629174706176 3713823663093146297503319040 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2477089009002061197400342528_1237943584522385747705070592 : ∀ r c : Equiv.Perm (Fin 4), cmp 2477089009002061197400342528 1237943584522385747705070592 (cols r c) (cols id id) := certificate 2477089009002061197400342528 1237943584522385747705070592 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_4952969085266978737984897024_3713823660787303288289625088 : ∀ r c : Equiv.Perm (Fin 4), cmp 4952969085266978737984897024 3713823660787303288289625088 (cols r c) (cols id id) := certificate 4952969085266978737984897024 3713823660787303288289625088 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1211287011863263252054016_3713821301914408462308082688 : ∀ r c : Equiv.Perm (Fin 4), cmp 1211287011863263252054016 3713821301914408462308082688 (cols r c) (cols id id) := certificate 1211287011863263252054016 3713821301914408462308082688 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_4952971446459227372062244864_3713821299626579851603870720 : ∀ r c : Equiv.Perm (Fin 4), cmp 4952971446459227372062244864 3713821299626579851603870720 (cols r c) (cols id id) := certificate 4952971446459227372062244864 3713821299626579851603870720 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1218370554832168278818816_3713828385457377367334847488 : ∀ r c : Equiv.Perm (Fin 4), cmp 1218370554832168278818816 3713828385457377367334847488 (cols r c) (cols id id) := certificate 1218370554832168278818816 3713828385457377367334847488 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_4952978566967742156521963776_3713828383151534358121153536 : ∀ r c : Equiv.Perm (Fin 4), cmp 4952978566967742156521963776 3713828383151534358121153536 (cols r c) (cols id id) := certificate 4952978566967742156521963776 3713828383151534358121153536 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1208925819614629174707202_3713823663093148496526573568 : ∀ r c : Equiv.Perm (Fin 4), cmp 1208925819614629174707202 3713823663093148496526573568 (cols r c) (cols id id) := certificate 1208925819614629174707202 3713823663093148496526573568 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside7 (a b c d e f : ℕ) (h : cell7 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : a < d
    · by_cases hs2 : a < (a+c-(d+f))
      · by_cases hs3 : a < e
        · by_cases hs4 : a < (a+b-(e+f))
          · apply fixed_chart a b c d e f 1208925819614629174706176 3713823663093146297503319040 _ _ mask_1208925819614629174706176_3713823663093146297503319040
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · apply fixed_chart a b c d e f 2477089009002061197400342528 1237943584522385747705070592 _ _ mask_2477089009002061197400342528_1237943584522385747705070592
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
            · intro i j hp
              fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 4952969085266978737984897024 3713823660787303288289625088 _ _ mask_4952969085266978737984897024_3713823660787303288289625088
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · by_cases hs3 : a < e
        · apply fixed_chart a b c d e f 1211287011863263252054016 3713821301914408462308082688 _ _ mask_1211287011863263252054016_3713821301914408462308082688
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 4952971446459227372062244864 3713821299626579851603870720 _ _ mask_4952971446459227372062244864_3713821299626579851603870720
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · by_cases hs2 : a < e
      · apply fixed_chart a b c d e f 1218370554832168278818816 3713828385457377367334847488 _ _ mask_1218370554832168278818816_3713828385457377367334847488
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 4952978566967742156521963776 3713828383151534358121153536 _ _ mask_4952978566967742156521963776_3713828383151534358121153536
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 1208925819614629174707202 3713823663093148496526573568 _ _ mask_1208925819614629174707202_3713823663093148496526573568
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_6452948992_21065552533354760689985520640 : ∀ r c : Equiv.Perm (Fin 4), cmp 6452948992 21065552533354760689985520640 (cols r c) (cols id id) := certificate 6452948992 21065552533354760689985520640 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_19845726255082545864534667264_1258511904788676291599533056 : ∀ r c : Equiv.Perm (Fin 4), cmp 19845726255082545864534667264 1258511904788676291599533056 (cols r c) (cols id id) := certificate 19845726255082545864534667264 1258511904788676291599533056 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_39633499776260423601300189184_21046247499172789580351931392 : ∀ r c : Equiv.Perm (Fin 4), cmp 39633499776260423601300189184 21046247499172789580351931392 (cols r c) (cols id id) := certificate 39633499776260423601300189184 21046247499172789580351931392 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_377010846108061059553888841728_1239206870588690783456461824 : ∀ r c : Equiv.Perm (Fin 4), cmp 377010846108061059553888841728 1239206870588690783456461824 (cols r c) (cols id id) := certificate 377010846108061059553888841728 1239206870588690783456461824 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside8 (a b c d e f : ℕ) (h : cell8 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : (b+c-(d+e)) < d
  · by_cases hs1 : (b+c-(d+e)) < f
    · by_cases hs2 : (b+c-(d+e)) < (a+b-(e+f))
      · apply fixed_chart a b c d e f 6452948992 21065552533354760689985520640 _ _ mask_6452948992_21065552533354760689985520640
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 19845726255082545864534667264 1258511904788676291599533056 _ _ mask_19845726255082545864534667264_1258511904788676291599533056
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 39633499776260423601300189184 21046247499172789580351931392 _ _ mask_39633499776260423601300189184_21046247499172789580351931392
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 377010846108061059553888841728 1239206870588690783456461824 _ _ mask_377010846108061059553888841728_1239206870588690783456461824
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1181749054617738543104_3717446895318370116042753024 : ∀ r c : Equiv.Perm (Fin 4), cmp 1181749054617738543104 3717446895318370116042753024 (cols r c) (cols id id) := certificate 1181749054617738543104 3717446895318370116042753024 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2519402590114172211460309056_1241566816747609566244504576 : ∀ r c : Equiv.Perm (Fin 4), cmp 2519402590114172211460309056 1241566816747609566244504576 (cols r c) (cols id id) := certificate 2519402590114172211460309056 1241566816747609566244504576 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside9 (a b c d e f : ℕ) (h : cell9 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : a < (a+b-(e+f))
  · apply fixed_chart a b c d e f 1181749054617738543104 3717446895318370116042753024 _ _ mask_1181749054617738543104_3717446895318370116042753024
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 2519402590114172211460309056 1241566816747609566244504576 _ _ mask_2519402590114172211460309056_1241566816747609566244504576
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1181744542222018150400_3717446895322873715670123520 : ∀ r c : Equiv.Perm (Fin 4), cmp 1181744542222018150400 3717446895322873715670123520 (cols r c) (cols id id) := certificate 1181744542222018150400 3717446895322873715670123520 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2480716963593761288515223552_1241566816752113183051744256 : ∀ r c : Equiv.Perm (Fin 4), cmp 2480716963593761288515223552 1241566816752113183051744256 (cols r c) (cols id id) := certificate 2480716963593761288515223552 1241566816752113183051744256 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_24761295524538630064518201536_3715029043683640059274200064 : ∀ r c : Equiv.Perm (Fin 4), cmp 24761295524538630064518201536 3715029043683640059274200064 (cols r c) (cols id id) := certificate 24761295524538630064518201536 3715029043683640059274200064 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1184050385231231845378_3717446895322873732849991680 : ∀ r c : Equiv.Perm (Fin 4), cmp 1184050385231231845378 3717446895322873732849991680 (cols r c) (cols id id) := certificate 1184050385231231845378 3717446895322873732849991680 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_24762506813847329137729209538_3713820117882039845788844032 : ∀ r c : Equiv.Perm (Fin 4), cmp 24762506813847329137729209538 3713820117882039845788844032 (cols r c) (cols id id) := certificate 24762506813847329137729209538 3713820117882039845788844032 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside10 (a b c d e f : ℕ) (h : cell10 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < f
  · by_cases hs1 : 0 < a
    · by_cases hs2 : a < f
      · by_cases hs3 : a < (a+b-(e+f))
        · apply fixed_chart a b c d e f 1181744542222018150400 3717446895322873715670123520 _ _ mask_1181744542222018150400_3717446895322873715670123520
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 2480716963593761288515223552 1241566816752113183051744256 _ _ mask_2480716963593761288515223552_1241566816752113183051744256
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 24761295524538630064518201536 3715029043683640059274200064 _ _ mask_24761295524538630064518201536_3715029043683640059274200064
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 1184050385231231845378 3717446895322873732849991680 _ _ mask_1184050385231231845378_3717446895322873732849991680
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 24762506813847329137729209538 3713820117882039845788844032 _ _ mask_24762506813847329137729209538_3713820117882039845788844032
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929528404028247435640832_1393892651761336663097213952 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929528404028247435640832 1393892651761336663097213952 (cols r c) (cols id id) := certificate 158456929528404028247435640832 1393892651761336663097213952 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_476143594341469644950717071360_1239150146850664128734823424 : ∀ r c : Equiv.Perm (Fin 4), cmp 476143594341469644950717071360 1239150146850664128734823424 (cols r c) (cols id id) := certificate 476143594341469644950717071360 1239150146850664128734823424 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929528404028247435641858_1393892654069433671147847680 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929528404028247435641858 1393892654069433671147847680 (cols r c) (cols id id) := certificate 158456929528404028247435641858 1393892654069433671147847680 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_476143594341469644950717072386_1239150149158761136785457152 : ∀ r c : Equiv.Perm (Fin 4), cmp 476143594341469644950717072386 1239150149158761136785457152 (cols r c) (cols id id) := certificate 476143594341469644950717072386 1239150149158761136785457152 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside11 (a b c d e f : ℕ) (h : cell11 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : (a+c-(d+f)) < f
    · apply fixed_chart a b c d e f 158456929528404028247435640832 1393892651761336663097213952 _ _ mask_158456929528404028247435640832_1393892651761336663097213952
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 476143594341469644950717071360 1239150146850664128734823424 _ _ mask_476143594341469644950717071360_1239150146850664128734823424
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : (a+c-(d+f)) < f
    · apply fixed_chart a b c d e f 158456929528404028247435641858 1393892654069433671147847680 _ _ mask_158456929528404028247435641858_1393892654069433671147847680
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 476143594341469644950717072386 1239150149158761136785457152 _ _ mask_476143594341469644950717072386_1239150149158761136785457152
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1208925819614633478062080_3713823699986634440627454976 : ∀ r c : Equiv.Perm (Fin 4), cmp 1208925819614633478062080 3713823699986634440627454976 (cols r c) (cols id id) := certificate 1208925819614633478062080 3713823699986634440627454976 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2477089018225433238558474240_1237943621415873890829206528 : ∀ r c : Equiv.Perm (Fin 4), cmp 2477089018225433238558474240 1237943621415873890829206528 (cols r c) (cols id id) := certificate 2477089018225433238558474240 1237943621415873890829206528 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1223092921315042227388416_3713823699984382640813769728 : ∀ r c : Equiv.Perm (Fin 4), cmp 1223092921315042227388416 3713823699984382640813769728 (cols r c) (cols id id) := certificate 1223092921315042227388416 3713823699984382640813769728 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2477103185327133647307800576_1237943639860366164725072896 : ∀ r c : Equiv.Perm (Fin 4), cmp 2477103185327133647307800576 1237943639860366164725072896 (cols r c) (cols id id) := certificate 2477103185327133647307800576 1237943639860366164725072896 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1208925819614633478063106_3713823699986636639650709504 : ∀ r c : Equiv.Perm (Fin 4), cmp 1208925819614633478063106 3713823699986636639650709504 (cols r c) (cols id id) := certificate 1208925819614633478063106 3713823699986636639650709504 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside12 (a b c d e f : ℕ) (h : cell12 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : a < d
    · by_cases hs2 : a < (a+b-(e+f))
      · apply fixed_chart a b c d e f 1208925819614633478062080 3713823699986634440627454976 _ _ mask_1208925819614633478062080_3713823699986634440627454976
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 2477089018225433238558474240 1237943621415873890829206528 _ _ mask_2477089018225433238558474240_1237943621415873890829206528
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · by_cases hs2 : a < (a+b-(e+f))
      · apply fixed_chart a b c d e f 1223092921315042227388416 3713823699984382640813769728 _ _ mask_1223092921315042227388416_3713823699984382640813769728
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 2477103185327133647307800576 1237943639860366164725072896 _ _ mask_2477103185327133647307800576_1237943639860366164725072896
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 1208925819614633478063106 3713823699986636639650709504 _ _ mask_1208925819614633478063106_3713823699986636639650709504
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_179504348085608126668364579472_1208929286260449862484992 : ∀ r c : Equiv.Perm (Fin 4), cmp 179504348085608126668364579472 1208929286260449862484992 (cols r c) (cols id id) := certificate 179504348085608126668364579472 1208929286260449862484992 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_179586555338795669641081721488_1208926998431856336045056 : ∀ r c : Equiv.Perm (Fin 4), cmp 179586555338795669641081721488 1208926998431856336045056 (cols r c) (cols id id) := certificate 179586555338795669641081721488 1208926998431856336045056 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_499687447077361477726237509522_3466645820687777792 : ∀ r c : Equiv.Perm (Fin 4), cmp 499687447077361477726237509522 3466645820687777792 (cols r c) (cols id id) := certificate 499687447077361477726237509522 3466645820687777792 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_583949658039654591470241798102_25895722553442304 : ∀ r c : Equiv.Perm (Fin 4), cmp 583949658039654591470241798102 25895722553442304 (cols r c) (cols id id) := certificate 583949658039654591470241798102 25895722553442304 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside13 (a b c d e f : ℕ) (h : cell13 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : 0 < a
  · by_cases hs1 : a < b
    · apply fixed_chart a b c d e f 179504348085608126668364579472 1208929286260449862484992 _ _ mask_179504348085608126668364579472_1208929286260449862484992
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 179586555338795669641081721488 1208926998431856336045056 _ _ mask_179586555338795669641081721488_1208926998431856336045056
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : a < b
    · apply fixed_chart a b c d e f 499687447077361477726237509522 3466645820687777792 _ _ mask_499687447077361477726237509522_3466645820687777792
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 583949658039654591470241798102 25895722553442304 _ _ mask_583949658039654591470241798102_25895722553442304
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_40854467487445097906797019680_1217193419731868975105024 : ∀ r c : Equiv.Perm (Fin 4), cmp 40854467487445097906797019680 1217193419731868975105024 (cols r c) (cols id id) := certificate 40854467487445097906797019680 1217193419731868975105024 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_40854472219034957215646876192_1212507946732744441070592 : ∀ r c : Equiv.Perm (Fin 4), cmp 40854472219034957215646876192 1212507946732744441070592 (cols r c) (cols id id) := certificate 40854472219034957215646876192 1212507946732744441070592 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside14 (a b c d e f : ℕ) (h : cell14 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : b < c
  · apply fixed_chart a b c d e f 40854467487445097906797019680 1217193419731868975105024 _ _ mask_40854467487445097906797019680_1217193419731868975105024
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 40854472219034957215646876192 1212507946732744441070592 _ _ mask_40854472219034957215646876192_1212507946732744441070592
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_3718657005184984572896544258_3626777466732908152619008 : ∀ r c : Equiv.Perm (Fin 4), cmp 3718657005184984572896544258 3626777466732908152619008 (cols r c) (cols id id) := certificate 3718657005184984572896544258 3626777466732908152619008 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_82985505736265543447822796354_3626777462229291345379328 : ∀ r c : Equiv.Perm (Fin 4), cmp 82985505736265543447822796354 3626777462229291345379328 (cols r c) (cols id id) := certificate 82985505736265543447822796354 3626777462229291345379328 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside15 (a b c d e f : ℕ) (h : cell15 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : b < d
  · apply fixed_chart a b c d e f 3718657005184984572896544258 3626777466732908152619008 _ _ mask_3718657005184984572896544258_3626777466732908152619008
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 82985505736265543447822796354 3626777462229291345379328 _ _ mask_82985505736265543447822796354_3626777462229291345379328
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929542252598304291422224_1393892654069430372612965376 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929542252598304291422224 1393892654069430372612965376 (cols r c) (cols id id) := certificate 158456929542252598304291422224 1393892654069430372612965376 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_476143594355318215007572852752_1239150149158757838250574848 : ∀ r c : Equiv.Perm (Fin 4), cmp 476143594355318215007572852752 1239150149158757838250574848 (cols r c) (cols id id) := certificate 476143594355318215007572852752 1239150149158757838250574848 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_179504348131801548119360144016_155951434192429380302668800 : ∀ r c : Equiv.Perm (Fin 4), cmp 179504348131801548119360144016 155951434192429380302668800 (cols r c) (cols id id) := certificate 179504348131801548119360144016 155951434192429380302668800 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_499687447123554899177233074066_3462142216765440000 : ∀ r c : Equiv.Perm (Fin 4), cmp 499687447123554899177233074066 3462142216765440000 (cols r c) (cols id id) := certificate 499687447123554899177233074066 3462142216765440000 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929544560693115468394512_21220295001371943994613826560 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929544560693115468394512 21220295001371943994613826560 (cols r c) (cols id id) := certificate 158456929544560693115468394512 21220295001371943994613826560 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_476143594357626309818749825040_21065552496461271460251436032 : ∀ r c : Equiv.Perm (Fin 4), cmp 476143594357626309818749825040 21065552496461271460251436032 (cols r c) (cols id id) := certificate 476143594357626309818749825040 21065552496461271460251436032 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_179634912418064158712056361616_175294411180995040662144000 : ∀ r c : Equiv.Perm (Fin 4), cmp 179634912418064158712056361616 175294411180995040662144000 (cols r c) (cols id id) := certificate 179634912418064158712056361616 175294411180995040662144000 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_633515663914742881158342637566_0 : ∀ r c : Equiv.Perm (Fin 4), cmp 633515663914742881158342637566 0 (cols r c) (cols id id) := certificate 633515663914742881158342637566 0 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside16 (a b c d e f : ℕ) (h : cell16 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : a < b
  · by_cases hs1 : 0 < a
    · by_cases hs2 : 0 < (a+c-(d+f))
      · by_cases hs3 : (a+c-(d+f)) < f
        · apply fixed_chart a b c d e f 158456929542252598304291422224 1393892654069430372612965376 _ _ mask_158456929542252598304291422224_1393892654069430372612965376
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 476143594355318215007572852752 1239150149158757838250574848 _ _ mask_476143594355318215007572852752_1239150149158757838250574848
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 179504348131801548119360144016 155951434192429380302668800 _ _ mask_179504348131801548119360144016_155951434192429380302668800
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 499687447123554899177233074066 3462142216765440000 _ _ mask_499687447123554899177233074066_3462142216765440000
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : 0 < a
    · by_cases hs2 : 0 < (a+c-(d+f))
      · by_cases hs3 : (a+c-(d+f)) < f
        · apply fixed_chart a b c d e f 158456929544560693115468394512 21220295001371943994613826560 _ _ mask_158456929544560693115468394512_21220295001371943994613826560
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · apply fixed_chart a b c d e f 476143594357626309818749825040 21065552496461271460251436032 _ _ mask_476143594357626309818749825040_21065552496461271460251436032
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
          · intro i j hp
            fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 179634912418064158712056361616 175294411180995040662144000 _ _ mask_179634912418064158712056361616_175294411180995040662144000
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 633515663914742881158342637566 0 _ _ mask_633515663914742881158342637566_0
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_158456929528404028249585233920_21220295001371945076928807936 : ∀ r c : Equiv.Perm (Fin 4), cmp 158456929528404028249585233920 21220295001371945076928807936 (cols r c) (cols id id) := certificate 158456929528404028249585233920 21220295001371945076928807936 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_476143594341469644952866664448_21065552496461272542566417408 : ∀ r c : Equiv.Perm (Fin 4), cmp 476143594341469644952866664448 21065552496461272542566417408 (cols r c) (cols id id) := certificate 476143594341469644952866664448 21065552496461272542566417408 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_178380046220555887770270183424_1413235631057996977714234368 : ∀ r c : Equiv.Perm (Fin 4), cmp 178380046220555887770270183424 1413235631057996977714234368 (cols r c) (cols id id) := certificate 178380046220555887770270183424 1413235631057996977714234368 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_614928411711982918191221321728_1239150146850664126585242624 : ∀ r c : Equiv.Perm (Fin 4), cmp 614928411711982918191221321728 1239150146850664126585242624 (cols r c) (cols id id) := certificate 614928411711982918191221321728 1239150146850664126585242624 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside17 (a b c d e f : ℕ) (h : cell17 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : (b+c-(d+e)) < d
  · by_cases hs1 : (b+c-(d+e)) < (a+c-(d+f))
    · by_cases hs2 : (a+c-(d+f)) < f
      · apply fixed_chart a b c d e f 158456929528404028249585233920 21220295001371945076928807936 _ _ mask_158456929528404028249585233920_21220295001371945076928807936
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · apply fixed_chart a b c d e f 476143594341469644952866664448 21065552496461272542566417408 _ _ mask_476143594341469644952866664448_21065552496461272542566417408
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
        · intro i j hp
          fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 178380046220555887770270183424 1413235631057996977714234368 _ _ mask_178380046220555887770270183424_1413235631057996977714234368
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 614928411711982918191221321728 1239150146850664126585242624 _ _ mask_614928411711982918191221321728_1239150146850664126585242624
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_7428849168449425306212651008_1237967194071475136391808000 : ∀ r c : Equiv.Perm (Fin 4), cmp 7428849168449425306212651008 1237967194071475136391808000 (cols r c) (cols id id) := certificate 7428849168449425306212651008 1237967194071475136391808000 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_7428858650154692324377071872_1237967212511463776300581888 : ∀ r c : Equiv.Perm (Fin 4), cmp 7428858650154692324377071872 1237967212511463776300581888 (cols r c) (cols id id) := certificate 7428858650154692324377071872 1237967212511463776300581888 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_7428858668619485980968210688_1238004972978568295602979840 : ∀ r c : Equiv.Perm (Fin 4), cmp 7428858668619485980968210688 1238004972978568295602979840 (cols r c) (cols id id) := certificate 7428858668619485980968210688 1238004972978568295602979840 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside18 (a b c d e f : ℕ) (h : cell18 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : a < d
  · apply fixed_chart a b c d e f 7428849168449425306212651008 1237967194071475136391808000 _ _ mask_7428849168449425306212651008_1237967194071475136391808000
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · by_cases hs1 : (b+c-(d+e)) < d
    · apply fixed_chart a b c d e f 7428858650154692324377071872 1237967212511463776300581888 _ _ mask_7428858650154692324377071872_1237967212511463776300581888
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · apply fixed_chart a b c d e f 7428858668619485980968210688 1238004972978568295602979840 _ _ mask_7428858668619485980968210688_1238004972978568295602979840
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
      · intro i j hp
        fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2477098453737278736504455168_1237948325333360891246150656 : ∀ r c : Equiv.Perm (Fin 4), cmp 2477098453737278736504455168 1237948325333360891246150656 (cols r c) (cols id id) := certificate 2477098453737278736504455168 1237948325333360891246150656 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_2477098472184022810214006784_1237948306886652036268426240 : ∀ r c : Equiv.Perm (Fin 4), cmp 2477098472184022810214006784 1237948306886652036268426240 (cols r c) (cols id id) := certificate 2477098472184022810214006784 1237948306886652036268426240 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside19 (a b c d e f : ℕ) (h : cell19 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : (b+c-(d+e)) < e
  · apply fixed_chart a b c d e f 2477098453737278736504455168 1237948325333360891246150656 _ _ mask_2477098453737278736504455168_1237948325333360891246150656
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 2477098472184022810214006784 1237948306886652036268426240 _ _ mask_2477098472184022810214006784_1237948306886652036268426240
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_160953363674746909008864084240_1237941223343646812998206464 : ∀ r c : Equiv.Perm (Fin 4), cmp 160953363674746909008864084240 1237941223343646812998206464 (cols r c) (cols id id) := certificate 160953363674746909008864084240 1237941223343646812998206464 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_165905128556560755987321590032_21045000739087834096438625280 : ∀ r c : Equiv.Perm (Fin 4), cmp 165905128556560755987321590032 21045000739087834096438625280 (cols r c) (cols id id) := certificate 165905128556560755987321590032 21045000739087834096438625280 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside20 (a b c d e f : ℕ) (h : cell20 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : a < b
  · apply fixed_chart a b c d e f 160953363674746909008864084240 1237941223343646812998206464 _ _ mask_160953363674746909008864084240_1237941223343646812998206464
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 165905128556560755987321590032 21045000739087834096438625280 _ _ mask_165905128556560755987321590032_21045000739087834096438625280
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1322584038189910740529648128_1210107583298256638051328 : ∀ r c : Equiv.Perm (Fin 4), cmp 1322584038189910740529648128 1210107583298256638051328 (cols r c) (cols id id) := certificate 1322584038189910740529648128 1210107583298256638051328 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_1322621817283938468648784384_1210107565283858128569344 : ∀ r c : Equiv.Perm (Fin 4), cmp 1322621817283938468648784384 1210107565283858128569344 (cols r c) (cols id id) := certificate 1322621817283938468648784384 1210107565283858128569344 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside21 (a b c d e f : ℕ) (h : cell21 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  by_cases hs0 : (b+c-(d+e)) < d
  · apply fixed_chart a b c d e f 1322584038189910740529648128 1210107583298256638051328 _ _ mask_1322584038189910740529648128_1210107583298256638051328
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · apply fixed_chart a b c d e f 1322621817283938468648784384 1210107565283858128569344 _ _ mask_1322621817283938468648784384_1210107565283858128569344
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
    · intro i j hp
      fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mask_360901942650528016231125780258_41361059016291159900160 : ∀ r c : Equiv.Perm (Fin 4), cmp 360901942650528016231125780258 41361059016291159900160 (cols r c) (cols id id) := certificate 360901942650528016231125780258 41361059016291159900160 (by decide)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem outside22 (a b c d e f : ℕ) (h : cell22 a b c d e f) : admissible ![a,b,c,d,e,f] := by
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,?_⟩
  apply fixed_chart a b c d e f 360901942650528016231125780258 41361059016291159900160 _ _ mask_360901942650528016231125780258_41361059016291159900160
  · intro i j hp
    fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)
  · intro i j hp
    fin_cases i <;> fin_cases j <;> first | exact Bool.noConfusion hp | (simp [values] <;> omega)

open Jovovic
theorem classification (a b c d e f : ℕ) : admissible ![a,b,c,d,e,f] ↔ cells a b c d e f := by
  refine ⟨inside a b c d e f,?_⟩
  intro H
  rcases H with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact outside0 a b c d e f h
  · exact outside1 a b c d e f h
  · exact outside2 a b c d e f h
  · exact outside3 a b c d e f h
  · exact outside4 a b c d e f h
  · exact outside5 a b c d e f h
  · exact outside6 a b c d e f h
  · exact outside7 a b c d e f h
  · exact outside8 a b c d e f h
  · exact outside9 a b c d e f h
  · exact outside10 a b c d e f h
  · exact outside11 a b c d e f h
  · exact outside12 a b c d e f h
  · exact outside13 a b c d e f h
  · exact outside14 a b c d e f h
  · exact outside15 a b c d e f h
  · exact outside16 a b c d e f h
  · exact outside17 a b c d e f h
  · exact outside18 a b c d e f h
  · exact outside19 a b c d e f h
  · exact outside20 a b c d e f h
  · exact outside21 a b c d e f h
  · exact outside22 a b c d e f h

open Jovovic
abbrev Six := Jovovic.Six
def Args : List ℕ → Type
  | [] => PUnit
  | _::ds => ℕ × Args ds
def degree : (ds : List ℕ) → Args ds → ℕ
  | [], _ => 0
  | d::ds, p => d*p.1 + degree ds p.2
def grade (x : Six) : ℕ := x 0 + x 1 + x 2
structure Chart where
  ds : List ℕ
  shift : ℕ
  enc : Args ds → Six
  positive : ∀ d∈ds, 0<d
  inj : Function.Injective enc
  graded : ∀ p, grade (enc p) = shift + degree ds p
abbrev Roots (ds : List ℕ) (n : ℕ) := {p : Args ds // degree ds p = n}

private def slice (d : ℕ) (ds : List ℕ) (n : ℕ) (hd : d≠0) :
    Roots (d::ds) n ≃ ((i:Fin (n/d+1)) × Roots ds (n-d*i.val)) where
  toFun p := by
    have h := p.property
    change d * p.val.1 + degree ds p.val.2 = n at h
    have le : p.val.1 ≤ n/d := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mpr (by rw [Nat.mul_comm]; omega)
    exact ⟨⟨p.val.1,by omega⟩,⟨p.val.2,by change degree ds p.val.2=n-d*p.val.1; omega⟩⟩
  invFun p := by
    obtain ⟨i,x⟩ := p
    have h := x.property
    have le : d*i.val ≤ n := by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp (by omega)
    exact ⟨(i.val,x.val),by change d*i.val+degree ds x.val=n; omega⟩
  left_inv p := rfl
  right_inv p := by obtain ⟨i,x⟩ := p; rfl

theorem roots_finite (ds : List ℕ) (h : ∀ d∈ds, 0<d) (n : ℕ) : Finite (Roots ds n) := by
  induction ds generalizing n with
  | nil => have : Finite (Args []) := (inferInstance : Finite PUnit.{1}); exact Finite.of_injective Subtype.val Subtype.val_injective
  | cons d ds ih =>
    have : ∀ i : Fin (n/d+1), Finite (Roots ds (n-d*i.val)) :=
      fun _ => ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _
    exact Finite.of_equiv _ (slice d ds n (h _ (List.mem_cons_self ..)).ne').symm

open PowerSeries
noncomputable def coneSeries : List ℕ → JovovicOpen.Series
  | [] => 1
  | d :: ds => if hd : d = 0 then 0 else
      JovovicOpen.seriesOf d hd 0 * coneSeries ds

theorem coeff_cone (ds : List ℕ) (h : ∀ d∈ds, 0<d) (n : ℕ) :
    coeff n (coneSeries ds) = (Nat.card (Roots ds n) : ℤ) := by
  induction ds generalizing n with
  | nil =>
    have : Subsingleton (Args []) := (inferInstance : Subsingleton PUnit)
    have uniq : Unique (Roots [] 0) := ⟨⟨⟨PUnit.unit,rfl⟩⟩,fun p => Subtype.ext (Subsingleton.elim _ _)⟩
    cases n with
    | zero => simp [coneSeries]
    | succ n =>
      have : IsEmpty (Roots [] (n+1)) := ⟨fun p => Nat.noConfusion (show 0=n+1 from p.property)⟩
      simp [coneSeries]
  | cons d ds ih =>
    have hd := (h d (List.mem_cons_self ..)).ne'
    have ht := fun k hk => h k (List.mem_cons_of_mem d hk)
    have : ∀ i : Fin (n/d+1), Finite (Roots ds (n-d*i.val)) := fun _ => roots_finite _ ht _
    rw [Nat.card_congr (slice d ds n hd),Nat.card_sigma]
    simp only [coneSeries,dif_neg hd,JovovicOpen.seriesOf,JovovicOpen.coeff_stride,coeff_mk,
      JovovicOpen.rise,Nat.choose_zero_right,Nat.cast_one,one_mul,ih ht,Nat.cast_sum]

open Jovovic PowerSeries

abbrev Graded (c : Chart) (n : ℕ) := {p : Args c.ds // c.shift + degree c.ds p = n}
private def unshift (c : Chart) (n : ℕ) (h : c.shift≤n) :
    Graded c n ≃ Roots c.ds (n-c.shift) :=
 {toFun := fun z => ⟨z.val,by have := z.property; omega⟩
  invFun := fun z => ⟨z.val,by have := z.property; omega⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl}
theorem graded_finite (c : Chart) (n : ℕ) : Finite (Graded c n) := by
  by_cases h : c.shift≤n
  · have := roots_finite c.ds c.positive (n-c.shift)
    exact Finite.of_equiv _ (unshift c n h).symm
  · have : IsEmpty (Graded c n) := ⟨fun z => by have := z.property; omega⟩
    infer_instance
noncomputable def atom (c : Chart) : JovovicOpen.Series := X^c.shift * coneSeries c.ds
theorem atom_coeff (c : Chart) (n : ℕ) : coeff n (atom c) = (Nat.card (Graded c n) : ℤ) := by
  rw [atom,coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_cone _ c.positive, Nat.card_congr (unshift c n h)]
  · have : IsEmpty (Graded c n) := ⟨fun z => by have := z.property; omega⟩
    simp

theorem series_by_charts {k:ℕ} (cs : Fin k → Chart) (tag : Six → Fin k)
    (image : ∀ i p, admissible ((cs i).enc p) ∧ tag ((cs i).enc p) = i)
    (cover : ∀ x, admissible x → ∃ p : Args (cs (tag x)).ds, (cs (tag x)).enc p = x) :
    (mk (fun n:ℕ => ((Z n).ncard:ℤ))) = ∑ i, atom (cs i) := by
  ext n
  rw [coeff_mk, coord_count, map_sum]
  simp_rw [atom_coeff]
  let F : ((i:Fin k) × Graded (cs i) n) → fiber n := fun ⟨i,p⟩ =>
    ⟨(cs i).enc p.val,(image i p.val).1,((cs i).graded p.val).trans p.property⟩
  have hf : Function.Bijective F := by
    constructor
    · rintro ⟨i,p⟩ ⟨j,q⟩ h
      have e : (cs i).enc p.val = (cs j).enc q.val := congrArg Subtype.val h
      have hidx := (image i p.val).2.symm.trans ((congrArg tag e).trans (image j q.val).2)
      subst j
      have he : p = q := Subtype.ext ((cs i).inj e)
      subst q
      rfl
    · intro x
      obtain ⟨p,hp⟩ := cover x.val x.property.1
      have hgr := (cs (tag x.val)).graded p
      rw [hp] at hgr
      have he := x.property.2
      exact ⟨⟨tag x.val,⟨p,hgr.symm.trans he⟩⟩,Subtype.ext hp⟩
  have (i : Fin k) := graded_finite (cs i) n
  change (Nat.card (fiber n):ℤ) = _
  rw [←Nat.card_congr (Equiv.ofBijective F hf),Nat.card_sigma,Nat.cast_sum]

open PowerSeries
abbrev G := JovovicOpen.Series
noncomputable def evalP : List ℤ → G
  | [] => 0
  | z::zs => (z: G) + X*evalP zs
def addP : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::addP as bs
def totalP : List (List ℤ) → List ℤ
  | [] => []
  | a::as => addP a (totalP as)
theorem eval_addP (a b : List ℤ) : evalP (addP a b) = evalP a + evalP b := by
  induction a generalizing b with
  | nil => simp [addP,evalP]
  | cons x xs ih =>
    cases b <;> simp [addP,evalP,ih] <;> ring
theorem eval_total (a : List (List ℤ)) : evalP (totalP a) = (a.map evalP).sum := by
  induction a <;> simp_all [totalP,evalP,eval_addP]
theorem eval_fin_total {k:ℕ} (f : Fin k→List ℤ) : evalP (totalP (List.ofFn f)) = ∑ i,evalP (f i) := by
  rw [eval_total,List.map_ofFn,List.sum_ofFn];rfl
theorem eval_shift (s:ℕ) (q:List ℤ) : evalP (List.replicate s 0 ++ q) = X^s*evalP q := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.replicate_succ,List.cons_append,evalP,ih,pow_succ];simp;ring

noncomputable def denList : List ℕ → G
  | [] => 1
  | d::ds => (1-X^d)*denList ds
theorem cone_rule (ds : List ℕ) (h : ∀ d∈ds,0<d) : coneSeries ds * denList ds = 1 := by
  induction ds with
  | nil => simp [coneSeries,denList]
  | cons d ds ih =>
    have hd := (h d (List.mem_cons_self ..)).ne'
    have ht := ih (fun k hk => h k (List.mem_cons_of_mem d hk))
    have h1 := JovovicOpen.seriesOf_rule d hd 0
    simp only [zero_add,pow_one] at h1
    rw [coneSeries,dif_neg hd,denList]
    calc
      _ = (JovovicOpen.seriesOf d hd 0 * (1-X^d))*(coneSeries ds*denList ds) := by ac_rfl
      _ = _ := by rw [h1,ht,one_mul]
noncomputable def common : G :=
  (1-X)^6*(1+X)^4*(1+X^2)*(1-X+X^2)*(1+X+X^2)^4*(1+X^3+X^6)
theorem clear_chart (c : Chart) (q : List ℤ) (h : common = denList c.ds * evalP q) :
    atom c * common = evalP (List.replicate c.shift 0 ++ q) := by
  rw [atom,h,eval_shift]
  calc
    _ = X^c.shift * ((coneSeries c.ds * denList c.ds)*evalP q) := by ac_rfl
    _ = _ := by rw [cone_rule _ c.positive,one_mul]

def em000 (p : Args [1,1,2,2,2]) : Six := ![0,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.2.2.1 + 1,p.2.2.2.1 + 1]
def de000 (_a b c d e f : ℕ) : Args [1,1,2,2,2] := ⟨((c) - (b + d)),((d) - (1)),((b) - (e + f + 1)),((f) - (1)),((e) - (1)),PUnit.unit⟩
def c000 : Chart where
  ds := [1,1,2,2,2]
  shift := 7
  enc := em000
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de000 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em000,de000,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em000,grade,degree] <;> omega
def em001 (p : Args [1,1,2,2,2,3]) : Six := ![p.2.2.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + 1,p.2.2.2.2.1 + 1,p.2.2.2.1 + 1]
def de001 (a b c d e f : ℕ) : Args [1,1,2,2,2,3] := ⟨((c) - (b + d)),((d) - (1)),((b + 1) - (a + e + f)),((f) - (1)),((e) - (1)),((a) - (1)),PUnit.unit⟩
def c001 : Chart where
  ds := [1,1,2,2,2,3]
  shift := 6
  enc := em001
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de001 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em001,de001,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em001,grade,degree] <;> omega
def em002 (p : Args [1,1,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 3]
def de002 (a b c d e f : ℕ) : Args [1,1,2,2,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + e)),((e) - (1)),((a + b) - (e + f + 1))/2,((a + e + f) - (b + 3))/2,PUnit.unit⟩
def c002 : Chart where
  ds := [1,1,2,2,3,3]
  shift := 9
  enc := em002
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de002 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em002,de002,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em002,grade,degree] <;> omega
def em003 (p : Args [1,1,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 2]
def de003 (a b c d e f : ℕ) : Args [1,1,2,2,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + e)),((e) - (1)),((a + b) - (e + f + 2))/2,((a + e + f) - (b + 2))/2,PUnit.unit⟩
def c003 : Chart where
  ds := [1,1,2,2,3,3]
  shift := 9
  enc := em003
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de003 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em003,de003,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em003,grade,degree] <;> omega
def em004 (p : Args [1,1,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 3,2*p.2.2.2.2.1 + 1]
def de004 (a b c d e f : ℕ) : Args [1,1,2,3,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (1))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c004 : Chart where
  ds := [1,1,2,3,3,3]
  shift := 9
  enc := em004
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de004 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em004,de004,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em004,grade,degree] <;> omega
def em005 (p : Args [1,1,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 2,2*p.2.2.2.2.1 + 2]
def de005 (a b c d e f : ℕ) : Args [1,1,2,3,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (2))/2,((a + e) - (b + 1))/2,PUnit.unit⟩
def c005 : Chart where
  ds := [1,1,2,3,3,3]
  shift := 9
  enc := em005
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de005 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em005,de005,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em005,grade,degree] <;> omega
def em006 (p : Args [1,1,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 2,2*p.2.2.2.2.1 + 1]
def de006 (a b c d e f : ℕ) : Args [1,1,2,3,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (1))/2,((a + e) - (b + 1))/2,PUnit.unit⟩
def c006 : Chart where
  ds := [1,1,2,3,3,3]
  shift := 9
  enc := em006
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de006 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em006,de006,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em006,grade,degree] <;> omega
def em007 (p : Args [1,1,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.2.1 + 1,p.2.2.1 + 2*p.2.2.2.2.2.1 + 3,2*p.2.2.2.2.1 + 2]
def de007 (a b c d e f : ℕ) : Args [1,1,2,3,3,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (2))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c007 : Chart where
  ds := [1,1,2,3,3,3]
  shift := 12
  enc := em007
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de007 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em007,de007,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em007,grade,degree] <;> omega
def em008 (p : Args [1,2,2,2,2]) : Six := ![0,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.2.1 + 1]
def de008 (_a b c d e f : ℕ) : Args [1,2,2,2,2] := ⟨((c) - (b + 1)),((c) - (d + e + f + 1)),((f) - (1)),((e) - (1)),((b + d) - (c + 1)),PUnit.unit⟩
def c008 : Chart where
  ds := [1,2,2,2,2]
  shift := 9
  enc := em008
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de008 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em008,de008,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em008,grade,degree] <;> omega
def em009 (p : Args [1,2,2,2,2,3]) : Six := ![p.2.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.2.1 + 1]
def de009 (a b c d e f : ℕ) : Args [1,2,2,2,2,3] := ⟨((c) - (b + 1)),((c + 1) - (a + d + e + f)),((f) - (1)),((e) - (1)),((b + d) - (c + 1)),((a) - (1)),PUnit.unit⟩
def c009 : Chart where
  ds := [1,2,2,2,2,3]
  shift := 8
  enc := em009
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de009 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em009,de009,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em009,grade,degree] <;> omega
def em010 (p : Args [1,2,2,2,2]) : Six := ![0,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + 1]
def de010 (_a b c d e f : ℕ) : Args [1,2,2,2,2] := ⟨((c) - (b + 1)),((f) - (1)),((c) - (d + f + 2)),((b) - (e + f + 1)),((d + e + f) - (c)),PUnit.unit⟩
def c010 : Chart where
  ds := [1,2,2,2,2]
  shift := 9
  enc := em010
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de010 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em010,de010,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em010,grade,degree] <;> omega
def em011 (p : Args [1,2,2,2,2,3]) : Six := ![p.2.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + 1]
def de011 (a b c d e f : ℕ) : Args [1,2,2,2,2,3] := ⟨((c) - (b + 1)),((f) - (1)),((c) - (a + d + f)),((b + 1) - (a + e + f)),((a + d + e + f) - (c + 2)),((a) - (1)),PUnit.unit⟩
def c011 : Chart where
  ds := [1,2,2,2,2,3]
  shift := 8
  enc := em011
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de011 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em011,de011,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em011,grade,degree] <;> omega
def em012 (p : Args [1,2,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.2.1 + 3]
def de012 (a b c d e f : ℕ) : Args [1,2,2,2,3,3] := ⟨((c) - (b + 1)),((b) - (a + e)),((c + e) - (b + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 1))/2,((a + e + f) - (b + 3))/2,PUnit.unit⟩
def c012 : Chart where
  ds := [1,2,2,2,3,3]
  shift := 11
  enc := em012
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de012 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em012,de012,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em012,grade,degree] <;> omega
def em013 (p : Args [1,2,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.2.1 + 2]
def de013 (a b c d e f : ℕ) : Args [1,2,2,2,3,3] := ⟨((c) - (b + 1)),((b) - (a + e)),((c + e) - (b + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 2))/2,((a + e + f) - (b + 2))/2,PUnit.unit⟩
def c013 : Chart where
  ds := [1,2,2,2,3,3]
  shift := 11
  enc := em013
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de013 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em013,de013,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em013,grade,degree] <;> omega
def em014 (p : Args [1,2,2,2]) : Six := ![0,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.1 + 1]
def de014 (_a b c d e _f : ℕ) : Args [1,2,2,2] := ⟨((c) - (b + 1)),((c) - (d + 2)),((b + d) - (c + e)),((e) - (1)),PUnit.unit⟩
def c014 : Chart where
  ds := [1,2,2,2]
  shift := 7
  enc := em014
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de014 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em014,de014,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em014,grade,degree] <;> omega
def em015 (p : Args [1,2,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.1 + 2*p.2.2.2.2.2.1 + 3]
def de015 (a b c d e f : ℕ) : Args [1,2,2,2,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + e)),((e) - (1)),((a + c) - (d + f + 2))/2,((a + d + f) - (c + 2))/2,PUnit.unit⟩
def c015 : Chart where
  ds := [1,2,2,2,3,3]
  shift := 11
  enc := em015
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de015 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em015,de015,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em015,grade,degree] <;> omega
def em016 (p : Args [1,2,2,2,3,3]) : Six := ![p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.1 + 2*p.2.2.2.2.2.1 + 2]
def de016 (a b c d e f : ℕ) : Args [1,2,2,2,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + e)),((e) - (1)),((a + c) - (d + f + 3))/2,((a + d + f) - (c + 1))/2,PUnit.unit⟩
def c016 : Chart where
  ds := [1,2,2,2,3,3]
  shift := 11
  enc := em016
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de016 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em016,de016,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em016,grade,degree] <;> omega
def em017 (p : Args [1,2,2,2,3]) : Six := ![p.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,p.2.1 + 2*p.2.2.2.2.1 + 1]
def de017 (a b c d e _f : ℕ) : Args [1,2,2,2,3] := ⟨((c) - (b + 1)),((c) - (a + d)),((b + d) - (c + e)),((e) - (1)),((a) - (1)),PUnit.unit⟩
def c017 : Chart where
  ds := [1,2,2,2,3]
  shift := 6
  enc := em017
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de017 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em017,de017,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em017,grade,degree] <;> omega
def em018 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 2*p.2.2.2.2.2.1 + 4,2*p.2.2.2.2.1 + 1]
def de018 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 1))/2,((f) - (1))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c018 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 11
  enc := em018
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de018 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em018,de018,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em018,grade,degree] <;> omega
def em019 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 2*p.2.2.2.2.2.1 + 3,2*p.2.2.2.2.1 + 2]
def de019 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 1))/2,((f) - (2))/2,((a + e) - (b + 1))/2,PUnit.unit⟩
def c019 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 11
  enc := em019
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de019 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em019,de019,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em019,grade,degree] <;> omega
def em020 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 2*p.2.2.2.2.2.1 + 3,2*p.2.2.2.2.1 + 1]
def de020 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 2))/2,((f) - (1))/2,((a + e) - (b + 1))/2,PUnit.unit⟩
def c020 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 11
  enc := em020
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de020 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em020,de020,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em020,grade,degree] <;> omega
def em021 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 6,p.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 2*p.2.2.2.2.2.1 + 4,2*p.2.2.2.2.1 + 2]
def de021 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + 1)),((a + b) - (e + f + 2))/2,((f) - (2))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c021 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 14
  enc := em021
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de021 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em021,de021,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em021,grade,degree] <;> omega
def em022 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.2.2.1 + 2,2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2]
def de022 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((b + d) - (c + e)),((c + e) - (a + d + 2)),((a + c) - (d + f + 2))/2,((c + f) - (a + d + 2))/2,((a + d) - (c)),PUnit.unit⟩
def c022 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 11
  enc := em022
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de022 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em022,de022,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em022,grade,degree] <;> omega
def em023 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 6,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.2.2.1 + 2,2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3]
def de023 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((b + d) - (c + e)),((c + e) - (a + d + 2)),((a + c) - (d + f + 3))/2,((c + f) - (a + d + 3))/2,((a + d) - (c)),PUnit.unit⟩
def c023 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 14
  enc := em023
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de023 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em023,de023,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em023,grade,degree] <;> omega
def em024 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.2.1 + 1,p.2.2.2.2.1 + 1]
def de024 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((b + f) - (a + e + 1)),((e) - (f)),((a + c) - (d + f + 2))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c024 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 9
  enc := em024
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de024 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em024,de024,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em024,grade,degree] <;> omega
def em025 (p : Args [1,2,2,3,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.2.1 + 1,p.2.2.2.2.1 + 1]
def de025 (a b c d e f : ℕ) : Args [1,2,2,3,3,3] := ⟨((c) - (b + 1)),((b + f) - (a + e + 1)),((e) - (f)),((a + c) - (d + f + 3))/2,((f) - (1)),((a + d + 1) - (c + f))/2,PUnit.unit⟩
def c025 : Chart where
  ds := [1,2,2,3,3,3]
  shift := 9
  enc := em025
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de025 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em025,de025,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em025,grade,degree] <;> omega
def em026 (p : Args [1,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.2.1 + 2,2*p.2.2.2.1 + p.2.2.2.2.1 + 2]
def de026 (a b c d e _f : ℕ) : Args [1,2,2,3,3] := ⟨((c) - (b + 1)),((b + d) - (c + e)),((c + e) - (a + d + 1)),((c) - (d + 1)),((a + d) - (c + 1)),PUnit.unit⟩
def c026 : Chart where
  ds := [1,2,2,3,3]
  shift := 9
  enc := em026
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de026 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em026,de026,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em026,grade,degree] <;> omega
def em027 (p : Args [1,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.2.1 + p.2.2.2.1 + 1,p.2.2.2.1 + 1]
def de027 (a b c d e _f : ℕ) : Args [1,2,2,3,3] := ⟨((c) - (b + 1)),((b + c) - (d + e + 2)),((d + e + 1) - (a + c)),((a + c) - (d + 2)),((d) - (c)),PUnit.unit⟩
def c027 : Chart where
  ds := [1,2,2,3,3]
  shift := 9
  enc := em027
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de027 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em027,de027,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em027,grade,degree] <;> omega
def em028 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 2,p.2.2.2.2.1 + 1,2*p.2.2.2.1 + p.2.2.2.2.1 + 2]
def de028 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 2))/2,((f) - (e + 1))/2,((e) - (1)),((a + d + 1) - (c + e))/2,PUnit.unit⟩
def c028 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 9
  enc := em028
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de028 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em028,de028,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em028,grade,degree] <;> omega
def em029 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 3,p.2.2.2.2.1 + 1,2*p.2.2.2.1 + p.2.2.2.2.1 + 3]
def de029 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 2))/2,((f) - (e + 2))/2,((e) - (1)),((a + d) - (c + e))/2,PUnit.unit⟩
def c029 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em029
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de029 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em029,de029,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em029,grade,degree] <;> omega
def em030 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 3,p.2.2.2.2.1 + 1,2*p.2.2.2.1 + p.2.2.2.2.1 + 2]
def de030 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 3))/2,((f) - (e + 1))/2,((e) - (1)),((a + d) - (c + e))/2,PUnit.unit⟩
def c030 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em030
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de030 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em030,de030,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em030,grade,degree] <;> omega
def em031 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 2,p.2.2.2.2.1 + 1,2*p.2.2.2.1 + p.2.2.2.2.1 + 3]
def de031 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 3))/2,((f) - (e + 2))/2,((e) - (1)),((a + d + 1) - (c + e))/2,PUnit.unit⟩
def c031 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em031
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de031 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em031,de031,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em031,grade,degree] <;> omega
def em032 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.2.2.1 + 1,2*p.2.2.1 + p.2.2.2.1 + 2]
def de032 (a b c d e _f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + e + 2))/2,((e) - (1)),((a + d) - (c + e))/2,PUnit.unit⟩
def c032 : Chart where
  ds := [1,2,3,3,3]
  shift := 9
  enc := em032
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de032 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em032,de032,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em032,grade,degree] <;> omega
def em033 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.2.2.1 + 1,2*p.2.2.1 + p.2.2.2.1 + 3]
def de033 (a b c d e _f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + e + 3))/2,((e) - (1)),((a + d) - (c + e + 1))/2,PUnit.unit⟩
def c033 : Chart where
  ds := [1,2,3,3,3]
  shift := 12
  enc := em033
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de033 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em033,de033,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em033,grade,degree] <;> omega
def em034 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,2*p.2.2.2.1 + p.2.2.2.2.2.1 + 2]
def de034 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + b) - (e + f + 1))/2,((c + f) - (a + d + 2))/2,((c + e) - (b + d + 1))/2,((a + d) - (c)),PUnit.unit⟩
def c034 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 9
  enc := em034
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de034 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em034,de034,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em034,grade,degree] <;> omega
def em035 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,2*p.2.2.2.1 + p.2.2.2.2.2.1 + 3]
def de035 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + b) - (e + f + 1))/2,((c + f) - (a + d + 3))/2,((c + e) - (b + d + 2))/2,((a + d) - (c)),PUnit.unit⟩
def c035 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em035
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de035 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em035,de035,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em035,grade,degree] <;> omega
def em036 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,2*p.2.2.2.1 + p.2.2.2.2.2.1 + 2]
def de036 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + b) - (e + f + 2))/2,((c + f) - (a + d + 2))/2,((c + e) - (b + d + 2))/2,((a + d) - (c)),PUnit.unit⟩
def c036 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em036
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de036 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em036,de036,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em036,grade,degree] <;> omega
def em037 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,2*p.2.2.2.1 + p.2.2.2.2.2.1 + 3]
def de037 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + b) - (e + f + 2))/2,((c + f) - (a + d + 3))/2,((c + e) - (b + d + 1))/2,((a + d) - (c)),PUnit.unit⟩
def c037 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em037
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de037 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em037,de037,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em037,grade,degree] <;> omega
def em038 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.2.2.1 + 1]
def de038 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((b + c) - (d + e + 3))/2,((a + e) - (b + f))/2,((f) - (1)),((a + d + 1) - (c + f))/2,PUnit.unit⟩
def c038 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 9
  enc := em038
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de038 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em038,de038,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em038,grade,degree] <;> omega
def em039 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 3,p.2.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.2.2.2.1 + 1]
def de039 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((b + c) - (d + e + 3))/2,((a + e) - (b + f + 1))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c039 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em039
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de039 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em039,de039,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em039,grade,degree] <;> omega
def em040 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 3,p.2.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.2.2.1 + 1]
def de040 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((b + c) - (d + e + 4))/2,((a + e) - (b + f))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c040 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em040
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de040 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em040,de040,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em040,grade,degree] <;> omega
def em041 (p : Args [1,2,3,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + p.2.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.2.2.1 + 2*p.2.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.2.2.2.1 + 1]
def de041 (a b c d e f : ℕ) : Args [1,2,3,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((b + c) - (d + e + 4))/2,((a + e) - (b + f + 1))/2,((f) - (1)),((a + d + 1) - (c + f))/2,PUnit.unit⟩
def c041 : Chart where
  ds := [1,2,3,3,3,3]
  shift := 12
  enc := em041
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de041 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em041,de041,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
    simp [em041,grade,degree] <;> omega
def em042 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1]
def de042 (a b c d _e f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 2))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c042 : Chart where
  ds := [1,2,3,3,3]
  shift := 9
  enc := em042
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de042 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em042,de042,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em042,grade,degree] <;> omega
def em043 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 3,p.2.2.2.1 + 1]
def de043 (a b c d _e f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 3))/2,((f) - (1)),((a + d + 1) - (c + f))/2,PUnit.unit⟩
def c043 : Chart where
  ds := [1,2,3,3,3]
  shift := 9
  enc := em043
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de043 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em043,de043,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em043,grade,degree] <;> omega
def em044 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1]
def de044 (a b c d _e f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 1))/2,((f) - (1)),((a + d) - (c + f + 1))/2,PUnit.unit⟩
def c044 : Chart where
  ds := [1,2,3,3,3]
  shift := 9
  enc := em044
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de044 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em044,de044,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em044,grade,degree] <;> omega
def em045 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 3,p.2.2.2.1 + 1]
def de045 (a b c d _e f : ℕ) : Args [1,2,3,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a + c) - (d + f + 2))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c045 : Chart where
  ds := [1,2,3,3,3]
  shift := 9
  enc := em045
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de045 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em045,de045,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em045,grade,degree] <;> omega

def em046 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + 2*p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,2*p.2.2.1 + p.2.2.2.2.1 + 1,p.2.2.2.2.1 + 1]
def de046 (a _b c d e f : ℕ) : Args [1,2,3,3,3] := ⟨((2*d + e + 1) - (a + c + f)),((2*c + f) - (2*d + e + 2))/2,((e) - (f))/2,((2*a) - (e + f + 2))/2,((f) - (1)),PUnit.unit⟩
def c046 : Chart where
  ds := [1,2,3,3,3]
  shift := 7
  enc := em046
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de046 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em046,de046,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em046,grade,degree] <;> omega
def em047 (p : Args [1,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + 2*p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,2*p.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.2.2.1 + 1]
def de047 (a _b c d e f : ℕ) : Args [1,2,3,3,3] := ⟨((2*d + e + 1) - (a + c + f)),((2*c + f) - (2*d + e + 3))/2,((e) - (f + 1))/2,((2*a) - (e + f + 1))/2,((f) - (1)),PUnit.unit⟩
def c047 : Chart where
  ds := [1,2,3,3,3]
  shift := 8
  enc := em047
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de047 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em047,de047,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em047,grade,degree] <;> omega
def em048 (p : Args [1,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,2*p.2.1 + p.2.2.2.1 + 1,p.2.2.2.1 + 1]
def de048 (a _b c d e f : ℕ) : Args [1,3,3,3,3] := ⟨((c) - (a + 1)),((e) - (f))/2,((a + c) - (d + e + 2)),((f) - (1)),((2*d + e) - (2*c + f))/2,PUnit.unit⟩
def c048 : Chart where
  ds := [1,3,3,3,3]
  shift := 10
  enc := em048
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de048 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em048,de048,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em048,grade,degree] <;> omega
def em049 (p : Args [1,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,2*p.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1]
def de049 (a _b c d e f : ℕ) : Args [1,3,3,3,3] := ⟨((c) - (a + 1)),((e) - (f + 1))/2,((a + c) - (d + e + 2)),((f) - (1)),((2*d + e + 1) - (2*c + f))/2,PUnit.unit⟩
def c049 : Chart where
  ds := [1,3,3,3,3]
  shift := 10
  enc := em049
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de049 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em049,de049,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em049,grade,degree] <;> omega
def em050 (p : Args [1,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.2.1 + 2*p.2.2.2.1 + 3,2*p.2.1 + p.2.2.1 + 1,p.2.2.1 + 1]
def de050 (a _b c d _e f : ℕ) : Args [1,3,3,3] := ⟨((c) - (a + 1)),((a + c) - (d + f + 1))/2,((f) - (1)),((a + d) - (c + f + 1))/2,PUnit.unit⟩
def c050 : Chart where
  ds := [1,3,3,3]
  shift := 7
  enc := em050
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de050 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em050,de050,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em050,grade,degree] <;> omega
def em051 (p : Args [1,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.2.1 + 2*p.2.2.2.1 + 2,2*p.2.1 + p.2.2.1 + 2,p.2.2.1 + 1]
def de051 (a _b c d _e f : ℕ) : Args [1,3,3,3] := ⟨((c) - (a + 1)),((a + c) - (d + f + 2))/2,((f) - (1)),((a + d) - (c + f))/2,PUnit.unit⟩
def c051 : Chart where
  ds := [1,3,3,3]
  shift := 7
  enc := em051
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de051 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em051,de051,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em051,grade,degree] <;> omega
def em052 (p : Args [2,3,3,3,6]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,2*p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 5,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,2*p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.2.2.1 + 2*p.2.2.2.2.1 + 3]
def de052 (a _b c d e f : ℕ) : Args [2,3,3,3,6] := ⟨((c) - (a + 1))/2,((e) - (f))/2,((2*a) - (e + f + 2))/2,((2*d + e) - (a + c)),((a + c + f) - (2*d + e + 3))/2,PUnit.unit⟩
def c052 : Chart where
  ds := [2,3,3,3,6]
  shift := 13
  enc := em052
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de052 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em052,de052,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em052,grade,degree] <;> omega
def em053 (p : Args [2,3,3,3,6]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,2*p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,2*p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.2.2.1 + 2*p.2.2.2.2.1 + 2]
def de053 (a _b c d e f : ℕ) : Args [2,3,3,3,6] := ⟨((c) - (a + 1))/2,((e) - (f + 1))/2,((2*a) - (e + f + 1))/2,((2*d + e) - (a + c)),((a + c + f) - (2*d + e + 2))/2,PUnit.unit⟩
def c053 : Chart where
  ds := [2,3,3,3,6]
  shift := 10
  enc := em053
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de053 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em053,de053,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em053,grade,degree] <;> omega
def em054 (p : Args [2,3,3,3,6]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,2*p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 5,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,2*p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 2,p.2.2.2.1 + 2*p.2.2.2.2.1 + 2]
def de054 (a _b c d e f : ℕ) : Args [2,3,3,3,6] := ⟨((c) - (a + 2))/2,((e) - (f))/2,((2*a) - (e + f + 2))/2,((2*d + e) - (a + c)),((a + c + f) - (2*d + e + 2))/2,PUnit.unit⟩
def c054 : Chart where
  ds := [2,3,3,3,6]
  shift := 11
  enc := em054
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de054 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em054,de054,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em054,grade,degree] <;> omega
def em055 (p : Args [2,3,3,3,6]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,2*p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 6,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,2*p.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 4,p.2.2.2.1 + 2*p.2.2.2.2.1 + 3]
def de055 (a _b c d e f : ℕ) : Args [2,3,3,3,6] := ⟨((c) - (a + 2))/2,((e) - (f + 1))/2,((2*a) - (e + f + 1))/2,((2*d + e) - (a + c)),((a + c + f) - (2*d + e + 3))/2,PUnit.unit⟩
def c055 : Chart where
  ds := [2,3,3,3,6]
  shift := 14
  enc := em055
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de055 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em055,de055,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em055,grade,degree] <;> omega

def em056 (p : Args [1,2,3,3,4]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 2,p.2.2.2.1 + 1]
def de056 (a b c d _e f : ℕ) : Args [1,2,3,3,4] := ⟨((d) - (b + 1)),((b) - (a)),((a + d) - (c + f + 1)),((f) - (1)),((c) - (d)),PUnit.unit⟩
def c056 : Chart where
  ds := [1,2,3,3,4]
  shift := 7
  enc := em056
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de056 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em056,de056,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em056,grade,degree] <;> omega
def em057 (p : Args [2,3,3,4]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.2.2.1 + 1]
def de057 (a b c _d _e f : ℕ) : Args [2,3,3,4] := ⟨((b) - (a)),((a + b) - (c + f + 1)),((f) - (1)),((c) - (b + 1)),PUnit.unit⟩
def c057 : Chart where
  ds := [2,3,3,4]
  shift := 10
  enc := em057
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de057 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em057,de057,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em057,grade,degree] <;> omega

def em058 (p : Args [1,1,2,3,3]) : Six := ![p.2.2.2.2.1,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,0,p.2.2.2.1 + p.2.2.2.2.1 + 1]
def de058 (a b c d _e f : ℕ) : Args [1,1,2,3,3] := ⟨((a + c) - (d + f + 1)),((d) - (b + 1)),((b) - (f + 1)),((f) - (a + 1)),((a) - (0)),PUnit.unit⟩
def c058 : Chart where
  ds := [1,1,2,3,3]
  shift := 7
  enc := em058
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de058 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em058,de058,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em058,grade,degree] <;> omega
def em059 (p : Args [1,1,3,3]) : Six := ![p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 5,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,0,p.2.2.1 + p.2.2.2.1 + 2]
def de059 (a b c d _e _f : ℕ) : Args [1,1,3,3] := ⟨((a + c) - (b + d + 1)),((d) - (b + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c059 : Chart where
  ds := [1,1,3,3]
  shift := 8
  enc := em059
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de059 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em059,de059,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em059,grade,degree] <;> omega

def em060 (p : Args [1,2,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.2.2.1 + 1,p.2.1 + p.2.2.2.2.1]
def de060 (a b c d e _f : ℕ) : Args [1,2,2,2,3] := ⟨((c) - (b + 1)),((c) - (d)),((b + d) - (a + c + e + 1)),((e) - (1)),((a) - (0)),PUnit.unit⟩
def c060 : Chart where
  ds := [1,2,2,2,3]
  shift := 5
  enc := em060
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de060 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em060,de060,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em060,grade,degree] <;> omega
def em061 (p : Args [1,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 1]
def de061 (a b c d e _f : ℕ) : Args [1,2,2,3,3] := ⟨((c) - (b + 1)),((c) - (d)),((b + d) - (a + c + 2)),((b + d) - (c + e + 1)),((a + c + e) - (b + d)),PUnit.unit⟩
def c061 : Chart where
  ds := [1,2,2,3,3]
  shift := 8
  enc := em061
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de061 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em061,de061,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em061,grade,degree] <;> omega
def em062 (p : Args [1,2,3,3,4]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 5,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2*p.2.2.2.2.1 + 2]
def de062 (a b c d e _f : ℕ) : Args [1,2,3,3,4] := ⟨((d) - (a + 3)),((b) - (a + 2)),((b + d) - (c + e + 1)),((e) - (1)),((a + c + 1) - (b + d)),PUnit.unit⟩
def c062 : Chart where
  ds := [1,2,3,3,4]
  shift := 9
  enc := em062
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de062 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em062,de062,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em062,grade,degree] <;> omega
def em063 (p : Args [1,3,3,4]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 1]
def de063 (a _b c d e _f : ℕ) : Args [1,3,3,4] := ⟨((d) - (a + 3)),((a + d) - (c + e)),((e) - (1)),((c) - (d)),PUnit.unit⟩
def c063 : Chart where
  ds := [1,3,3,4]
  shift := 7
  enc := em063
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de063 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em063,de063,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em063,grade,degree] <;> omega
def em064 (p : Args [2,3,3,4]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 1]
def de064 (a b c _d e _f : ℕ) : Args [2,3,3,4] := ⟨((b) - (a + 1)),((a + b + 1) - (c + e)),((e) - (1)),((c) - (b + 1)),PUnit.unit⟩
def c064 : Chart where
  ds := [2,3,3,4]
  shift := 6
  enc := em064
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de064 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em064,de064,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em064,grade,degree] <;> omega
def em065 (p : Args [2,3,3,4]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 5,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 5]
def de065 (a b c _d e _f : ℕ) : Args [2,3,3,4] := ⟨((b) - (a + 1)),((a + b) - (c + e + 1)),((e) - (1)),((c) - (b + 1)),PUnit.unit⟩
def c065 : Chart where
  ds := [2,3,3,4]
  shift := 12
  enc := em065
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de065 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em065,de065,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em065,grade,degree] <;> omega
def em066 (p : Args [2,3,3,4]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 3]
def de066 (a b c _d e _f : ℕ) : Args [2,3,3,4] := ⟨((b) - (a + 1)),((a + b) - (c + e)),((e) - (1)),((c) - (b + 1)),PUnit.unit⟩
def c066 : Chart where
  ds := [2,3,3,4]
  shift := 9
  enc := em066
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de066 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em066,de066,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em066,grade,degree] <;> omega

def em067 (p : Args [2,2,2,2]) : Six := ![0,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + 1]
def de067 (_a b _c d e f : ℕ) : Args [2,2,2,2] := ⟨((b) - (e + f + 1)),((f) - (1)),((e) - (d + 1)),((d) - (1)),PUnit.unit⟩
def c067 : Chart where
  ds := [2,2,2,2]
  shift := 8
  enc := em067
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de067 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em067,de067,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em067,grade,degree] <;> omega
def em068 (p : Args [2,2,2,2]) : Six := ![0 + 1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + 1]
def de068 (_a b _c d e f : ℕ) : Args [2,2,2,2] := ⟨((b) - (e + f)),((f) - (1)),((e) - (d + 1)),((d) - (1)),PUnit.unit⟩
def c068 : Chart where
  ds := [2,2,2,2]
  shift := 7
  enc := em068
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de068 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em068,de068,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em068,grade,degree] <;> omega
def em069 (p : Args [2,2,2,2,3]) : Six := ![p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.1 + 4,p.2.1 + 1]
def de069 (a b _c d e f : ℕ) : Args [2,2,2,2,3] := ⟨((b + 3) - (a + e + f)),((f) - (1)),((e) - (d + 1)),((d) - (3)),((a) - (3)),PUnit.unit⟩
def c069 : Chart where
  ds := [2,2,2,2,3]
  shift := 13
  enc := em069
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de069 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em069,de069,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em069,grade,degree] <;> omega
def em070 (p : Args [2,2,2,2]) : Six := ![0 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + 1]
def de070 (_a b _c d e f : ℕ) : Args [2,2,2,2] := ⟨((b + 1) - (e + f)),((f) - (1)),((e) - (d + 1)),((d) - (2)),PUnit.unit⟩
def c070 : Chart where
  ds := [2,2,2,2]
  shift := 8
  enc := em070
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de070 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em070,de070,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em070,grade,degree] <;> omega
def em071 (p : Args [2,2,2,3]) : Six := ![p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,0 + 1,p.2.2.1 + 2,p.2.1 + 1]
def de071 (a b _c _d e f : ℕ) : Args [2,2,2,3] := ⟨((b + 2) - (a + e + f)),((f) - (1)),((e) - (2)),((a) - (2)),PUnit.unit⟩
def c071 : Chart where
  ds := [2,2,2,3]
  shift := 8
  enc := em071
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de071 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em071,de071,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em071,grade,degree] <;> omega
def em072 (p : Args [2,2,2,3]) : Six := ![p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.2.2.1 + 3,p.2.1 + 1]
def de072 (a b _c _d e f : ℕ) : Args [2,2,2,3] := ⟨((b + 3) - (a + e + f)),((f) - (1)),((e) - (3)),((a) - (3)),PUnit.unit⟩
def c072 : Chart where
  ds := [2,2,2,3]
  shift := 11
  enc := em072
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de072 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em072,de072,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em072,grade,degree] <;> omega
def em073 (p : Args [2,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.2.1 + 3,p.2.1 + p.2.2.1 + 4,p.1 + 2*p.2.2.2.2.1 + 3]
def de073 (a b _c d e f : ℕ) : Args [2,2,2,3,3] := ⟨((b + 2) - (a + e)),((e) - (d + 1)),((d) - (3)),((a + b) - (e + f + 1))/2,((a + e + f) - (b + 5))/2,PUnit.unit⟩
def c073 : Chart where
  ds := [2,2,2,3,3]
  shift := 13
  enc := em073
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de073 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em073,de073,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em073,grade,degree] <;> omega
def em074 (p : Args [2,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.2.1 + 3,p.2.1 + p.2.2.1 + 4,p.1 + 2*p.2.2.2.2.1 + 2]
def de074 (a b _c d e f : ℕ) : Args [2,2,2,3,3] := ⟨((b + 2) - (a + e)),((e) - (d + 1)),((d) - (3)),((a + b) - (e + f + 2))/2,((a + e + f) - (b + 4))/2,PUnit.unit⟩
def c074 : Chart where
  ds := [2,2,2,3,3]
  shift := 13
  enc := em074
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de074 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em074,de074,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em074,grade,degree] <;> omega
def em075 (p : Args [2,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,0 + 1,p.2.1 + 2,p.1 + 2*p.2.2.2.1 + 2]
def de075 (a b _c _d e f : ℕ) : Args [2,2,3,3] := ⟨((b + 1) - (a + e)),((e) - (2)),((a + b) - (e + f + 1))/2,((a + e + f) - (b + 3))/2,PUnit.unit⟩
def c075 : Chart where
  ds := [2,2,3,3]
  shift := 8
  enc := em075
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de075 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em075,de075,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em075,grade,degree] <;> omega
def em076 (p : Args [2,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.2.1 + 3,p.1 + 2*p.2.2.2.1 + 3]
def de076 (a b _c _d e f : ℕ) : Args [2,2,3,3] := ⟨((b + 2) - (a + e)),((e) - (3)),((a + b) - (e + f + 1))/2,((a + e + f) - (b + 5))/2,PUnit.unit⟩
def c076 : Chart where
  ds := [2,2,3,3]
  shift := 11
  enc := em076
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de076 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em076,de076,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em076,grade,degree] <;> omega
def em077 (p : Args [2,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.2.1 + 3,p.1 + 2*p.2.2.2.1 + 2]
def de077 (a b _c _d e f : ℕ) : Args [2,2,3,3] := ⟨((b + 2) - (a + e)),((e) - (3)),((a + b) - (e + f + 2))/2,((a + e + f) - (b + 4))/2,PUnit.unit⟩
def c077 : Chart where
  ds := [2,2,3,3]
  shift := 11
  enc := em077
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de077 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em077,de077,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em077,grade,degree] <;> omega
def em078 (p : Args [2,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 1,p.2.1 + 2,p.1 + 2*p.2.2.2.1 + 3]
def de078 (a b _c _d e f : ℕ) : Args [2,2,3,3] := ⟨((b + 1) - (a + e)),((e) - (2)),((a + b) - (e + f + 2))/2,((a + e + f) - (b + 4))/2,PUnit.unit⟩
def c078 : Chart where
  ds := [2,2,3,3]
  shift := 11
  enc := em078
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de078 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em078,de078,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em078,grade,degree] <;> omega
def em079 (p : Args [2,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.1 + 3,p.1 + p.2.1 + 2*p.2.2.2.2.1 + 6,2*p.2.2.2.1 + 1]
def de079 (a b _c d e f : ℕ) : Args [2,2,3,3,3] := ⟨((b + 1) - (a + d)),((d) - (3)),((a + b) - (e + f + 1))/2,((f) - (1))/2,((a + e) - (b + 4))/2,PUnit.unit⟩
def c079 : Chart where
  ds := [2,2,3,3,3]
  shift := 13
  enc := em079
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de079 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em079,de079,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em079,grade,degree] <;> omega
def em080 (p : Args [2,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.1 + 3,p.1 + p.2.1 + 2*p.2.2.2.2.1 + 5,2*p.2.2.2.1 + 2]
def de080 (a b _c d e f : ℕ) : Args [2,2,3,3,3] := ⟨((b + 1) - (a + d)),((d) - (3)),((a + b) - (e + f + 1))/2,((f) - (2))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c080 : Chart where
  ds := [2,2,3,3,3]
  shift := 13
  enc := em080
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de080 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em080,de080,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em080,grade,degree] <;> omega
def em081 (p : Args [2,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.2.1 + 3,p.1 + p.2.1 + 2*p.2.2.2.2.1 + 5,2*p.2.2.2.1 + 1]
def de081 (a b _c d e f : ℕ) : Args [2,2,3,3,3] := ⟨((b + 1) - (a + d)),((d) - (3)),((a + b) - (e + f + 2))/2,((f) - (1))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c081 : Chart where
  ds := [2,2,3,3,3]
  shift := 13
  enc := em081
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de081 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em081,de081,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em081,grade,degree] <;> omega
def em082 (p : Args [2,2,3,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 6,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 6,p.2.1 + 3,p.1 + p.2.1 + 2*p.2.2.2.2.1 + 6,2*p.2.2.2.1 + 2]
def de082 (a b _c d e f : ℕ) : Args [2,2,3,3,3] := ⟨((b + 1) - (a + d)),((d) - (3)),((a + b) - (e + f + 2))/2,((f) - (2))/2,((a + e) - (b + 4))/2,PUnit.unit⟩
def c082 : Chart where
  ds := [2,2,3,3,3]
  shift := 16
  enc := em082
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de082 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em082,de082,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em082,grade,degree] <;> omega
def em083 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,0 + 1,p.1 + 2*p.2.2.2.1 + 3,2*p.2.2.1 + 1]
def de083 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (1))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c083 : Chart where
  ds := [2,3,3,3]
  shift := 8
  enc := em083
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de083 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em083,de083,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em083,grade,degree] <;> omega
def em084 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.1 + 2*p.2.2.2.1 + 5,2*p.2.2.1 + 1]
def de084 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (1))/2,((a + e) - (b + 4))/2,PUnit.unit⟩
def c084 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em084
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de084 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em084,de084,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em084,grade,degree] <;> omega
def em085 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.1 + 2*p.2.2.2.1 + 4,2*p.2.2.1 + 2]
def de085 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (2))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c085 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em085
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de085 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em085,de085,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em085,grade,degree] <;> omega
def em086 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 1,p.1 + 2*p.2.2.2.1 + 4,2*p.2.2.1 + 2]
def de086 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 1))/2,((f) - (2))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c086 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em086
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de086 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em086,de086,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em086,grade,degree] <;> omega
def em087 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 2,p.1 + 2*p.2.2.2.1 + 4,2*p.2.2.1 + 1]
def de087 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (1))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c087 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em087
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de087 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em087,de087,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em087,grade,degree] <;> omega
def em088 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 1,p.1 + 2*p.2.2.2.1 + 4,2*p.2.2.1 + 1]
def de088 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (1))/2,((a + e) - (b + 3))/2,PUnit.unit⟩
def c088 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em088
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de088 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em088,de088,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em088,grade,degree] <;> omega
def em089 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,0 + 1,p.1 + 2*p.2.2.2.1 + 3,2*p.2.2.1 + 2]
def de089 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (2))/2,((a + e) - (b + 2))/2,PUnit.unit⟩
def c089 : Chart where
  ds := [2,3,3,3]
  shift := 11
  enc := em089
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de089 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em089,de089,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em089,grade,degree] <;> omega
def em090 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 5,0 + 2,p.1 + 2*p.2.2.2.1 + 5,2*p.2.2.1 + 2]
def de090 (a b _c _d e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 1)),((a + b) - (e + f + 2))/2,((f) - (2))/2,((a + e) - (b + 4))/2,PUnit.unit⟩
def c090 : Chart where
  ds := [2,3,3,3]
  shift := 14
  enc := em090
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de090 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em090,de090,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em090,grade,degree] <;> omega
def em091 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 4,2*p.2.2.1 + 1]
def de091 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + f))/2,((f) - (1))/2,((e) - (d + 1))/2,((a + d) - (b + 2)),PUnit.unit⟩
def c091 : Chart where
  ds := [2,3,3,3,3]
  shift := 11
  enc := em091
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de091 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em091,de091,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em091,grade,degree] <;> omega
def em092 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 5,2*p.2.2.1 + 2]
def de092 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + f))/2,((f) - (2))/2,((e) - (d + 2))/2,((a + d) - (b + 2)),PUnit.unit⟩
def c092 : Chart where
  ds := [2,3,3,3,3]
  shift := 14
  enc := em092
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de092 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em092,de092,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em092,grade,degree] <;> omega
def em093 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 5,2*p.2.2.1 + 1]
def de093 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + f + 1))/2,((f) - (1))/2,((e) - (d + 2))/2,((a + d) - (b + 2)),PUnit.unit⟩
def c093 : Chart where
  ds := [2,3,3,3,3]
  shift := 14
  enc := em093
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de093 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em093,de093,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em093,grade,degree] <;> omega
def em094 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.2.1 + p.2.2.2.2.1 + 4,2*p.2.2.1 + 2]
def de094 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + f + 1))/2,((f) - (2))/2,((e) - (d + 1))/2,((a + d) - (b + 2)),PUnit.unit⟩
def c094 : Chart where
  ds := [2,3,3,3,3]
  shift := 14
  enc := em094
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de094 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em094,de094,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em094,grade,degree] <;> omega
def em095 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,2*p.2.1 + p.2.2.2.2.1 + 2]
def de095 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + 1))/2,((e) - (d + 1))/2,((a + b) - (e + f + 1)),((d + e + f) - (2*b + 1)),PUnit.unit⟩
def c095 : Chart where
  ds := [2,3,3,3,3]
  shift := 11
  enc := em095
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de095 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em095,de095,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em095,grade,degree] <;> omega
def em096 (p : Args [2,3,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,p.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + 2*p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 5,2*p.2.1 + p.2.2.2.2.1 + 3]
def de096 (a b _c d e f : ℕ) : Args [2,3,3,3,3] := ⟨((b) - (a + 1)),((2*b) - (d + e + 2))/2,((e) - (d + 2))/2,((a + b) - (e + f + 1)),((d + e + f) - (2*b + 1)),PUnit.unit⟩
def c096 : Chart where
  ds := [2,3,3,3,3]
  shift := 14
  enc := em096
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de096 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em096,de096,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em096,grade,degree] <;> omega

def em097 (p : Args [1,1,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + 1,p.2.2.2.1 + p.2.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.2.1]
def de097 (a b c d e _f : ℕ) : Args [1,1,2,2,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (e)),((e) - (a + 1)),((a) - (0)),PUnit.unit⟩
def c097 : Chart where
  ds := [1,1,2,2,3]
  shift := 3
  enc := em097
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de097 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em097,de097,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em097,grade,degree] <;> omega
def em098 (p : Args [1,1,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + 1,p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2]
def de098 (a b c d _e _f : ℕ) : Args [1,1,2,3] := ⟨((c) - (b + d)),((d) - (1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c098 : Chart where
  ds := [1,1,2,3]
  shift := 6
  enc := em098
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de098 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em098,de098,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em098,grade,degree] <;> omega
def em099 (p : Args [1,2,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.2.2.1]
def de099 (a b c d e _f : ℕ) : Args [1,2,2,2,3] := ⟨((c) - (b + 1)),((b) - (e)),((c + e) - (a + b + d + 1)),((b + d) - (c + 1)),((a) - (0)),PUnit.unit⟩
def c099 : Chart where
  ds := [1,2,2,2,3]
  shift := 5
  enc := em099
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de099 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em099,de099,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em099,grade,degree] <;> omega
def em100 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 1,p.2.1 + p.2.2.2.1 + 1]
def de100 (a b c d _e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((c) - (a + d + 1)),((b + d) - (c + 1)),((a) - (0)),PUnit.unit⟩
def c100 : Chart where
  ds := [1,2,2,3]
  shift := 5
  enc := em100
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de100 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em100,de100,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em100,grade,degree] <;> omega
def em101 (p : Args [1,2,2,3,3]) : Six := ![p.2.2.2.1 + p.2.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2]
def de101 (a b c d e _f : ℕ) : Args [1,2,2,3,3] := ⟨((c) - (b)),((b) - (e + 1)),((e) - (a + 1)),((c + e) - (b + d)),((a + b + d) - (c + e + 1)),PUnit.unit⟩
def c101 : Chart where
  ds := [1,2,2,3,3]
  shift := 7
  enc := em101
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de101 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em101,de101,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em101,grade,degree] <;> omega
def em102 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + 1,p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2]
def de102 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c102 : Chart where
  ds := [1,2,3]
  shift := 5
  enc := em102
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de102 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em102,de102,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em102,grade,degree] <;> omega
def em103 (p : Args [1,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3]
def de103 (a b c d _e _f : ℕ) : Args [1,2,3,3] := ⟨((c) - (b)),((b) - (a + 1)),((a + c) - (b + d)),((b + d) - (c + 2)),PUnit.unit⟩
def c103 : Chart where
  ds := [1,2,3,3]
  shift := 8
  enc := em103
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de103 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em103,de103,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em103,grade,degree] <;> omega
def em104 (p : Args [1,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 1]
def de104 (a b c d _e _f : ℕ) : Args [1,2,3,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((c) - (d + 1)),((a + d) - (c)),PUnit.unit⟩
def c104 : Chart where
  ds := [1,2,3,3]
  shift := 6
  enc := em104
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de104 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em104,de104,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em104,grade,degree] <;> omega
def em105 (p : Args [2,2,2,3]) : Six := ![p.2.2.2.1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.2.2.1]
def de105 (a b _c d e _f : ℕ) : Args [2,2,2,3] := ⟨((b) - (e)),((e) - (a + d + 1)),((d) - (1)),((a) - (0)),PUnit.unit⟩
def c105 : Chart where
  ds := [2,2,2,3]
  shift := 4
  enc := em105
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de105 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em105,de105,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em105,grade,degree] <;> omega
def em106 (p : Args [2,2,3]) : Six := ![p.2.2.1,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,p.2.1 + 1,p.2.1 + p.2.2.1 + 1,p.1 + p.2.2.1 + 1]
def de106 (a b _c d _e _f : ℕ) : Args [2,2,3] := ⟨((b) - (a + d + 1)),((d) - (1)),((a) - (0)),PUnit.unit⟩
def c106 : Chart where
  ds := [2,2,3]
  shift := 4
  enc := em106
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de106 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em106,de106,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em106,grade,degree] <;> omega
def em107 (p : Args [2,3,3]) : Six := ![p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3,p.2.1 + p.2.2.1 + 1]
def de107 (a b _c d _e _f : ℕ) : Args [2,3,3] := ⟨((b) - (a + 2)),((b) - (d + 1)),((a + d) - (b)),PUnit.unit⟩
def c107 : Chart where
  ds := [2,3,3]
  shift := 7
  enc := em107
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de107 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em107,de107,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em107,grade,degree] <;> omega
def em108 (p : Args [3,3]) : Six := ![p.1 + p.2.1 + 1,p.1 + p.2.1 + 2,p.1 + p.2.1 + 2,p.2.1 + 1,p.1 + p.2.1 + 2,p.1 + p.2.1 + 1]
def de108 (a _b _c d _e _f : ℕ) : Args [3,3] := ⟨((a) - (d)),((d) - (1)),PUnit.unit⟩
def c108 : Chart where
  ds := [3,3]
  shift := 5
  enc := em108
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de108 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,⟨⟩⟩
    simp [em108,de108,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,⟨⟩⟩
    simp [em108,grade,degree] <;> omega

def em109 (p : Args [1,1,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.2.1 + p.2.2.2.2.1 + 1,p.2.2.2.1 + p.2.2.2.2.1 + 1,0]
def de109 (a b c d e _f : ℕ) : Args [1,1,2,2,3] := ⟨((a + c) - (b + d)),((d) - (a + 1)),((b) - (e + 1)),((e) - (a + 1)),((a) - (0)),PUnit.unit⟩
def c109 : Chart where
  ds := [1,1,2,2,3]
  shift := 5
  enc := em109
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de109 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em109,de109,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em109,grade,degree] <;> omega
def em110 (p : Args [1,1,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,0]
def de110 (a b c d _e _f : ℕ) : Args [1,1,2,3] := ⟨((a + c) - (b + d + 1)),((d) - (a + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c110 : Chart where
  ds := [1,1,2,3]
  shift := 7
  enc := em110
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de110 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em110,de110,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em110,grade,degree] <;> omega
def em111 (p : Args [1,1,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 2,0]
def de111 (a b c d _e _f : ℕ) : Args [1,1,2,3] := ⟨((a + c) - (b + d)),((d) - (a + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c111 : Chart where
  ds := [1,1,2,3]
  shift := 6
  enc := em111
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de111 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em111,de111,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em111,grade,degree] <;> omega
def em112 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.2.1 + 1,p.2.2.1 + p.2.2.2.1 + 1,0]
def de112 (a b c _d e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((b) - (e + 1)),((e) - (a)),((a) - (1)),PUnit.unit⟩
def c112 : Chart where
  ds := [1,2,2,3]
  shift := 6
  enc := em112
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de112 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em112,de112,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em112,grade,degree] <;> omega
def em113 (p : Args [1,2,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.2.1 + 1,0]
def de113 (a b c d e _f : ℕ) : Args [1,2,2,2,3] := ⟨((c) - (b + 1)),((a + c) - (d + e + 1)),((e) - (a + 1)),((b + d) - (a + c + 1)),((a) - (0)),PUnit.unit⟩
def c113 : Chart where
  ds := [1,2,2,2,3]
  shift := 7
  enc := em113
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de113 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em113,de113,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em113,grade,degree] <;> omega
def em114 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.2.1 + 1,0]
def de114 (a b c d _e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((c) - (d + 2)),((b + d) - (a + c)),((a) - (1)),PUnit.unit⟩
def c114 : Chart where
  ds := [1,2,2,3]
  shift := 8
  enc := em114
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de114 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em114,de114,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em114,grade,degree] <;> omega
def em115 (p : Args [1,2,2,2,3]) : Six := ![p.2.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,p.2.1 + p.2.2.2.1 + p.2.2.2.2.1 + 2,0]
def de115 (a b c d e _f : ℕ) : Args [1,2,2,2,3] := ⟨((c) - (b + 1)),((c) - (d + 2)),((b) - (e + 1)),((d + e) - (a + c)),((a) - (0)),PUnit.unit⟩
def c115 : Chart where
  ds := [1,2,2,2,3]
  shift := 7
  enc := em115
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de115 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em115,de115,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,z4,⟨⟩⟩
    simp [em115,grade,degree] <;> omega
def em116 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,0]
def de116 (a b c d _e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((c) - (d + 1)),((b + d) - (a + c + 1)),((a) - (1)),PUnit.unit⟩
def c116 : Chart where
  ds := [1,2,2,3]
  shift := 8
  enc := em116
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de116 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em116,de116,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em116,grade,degree] <;> omega
def em117 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.2.2.1 + p.2.2.2.1 + 1,0]
def de117 (a b c _d e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((b) - (e + 1)),((e) - (a + 1)),((a) - (0)),PUnit.unit⟩
def c117 : Chart where
  ds := [1,2,2,3]
  shift := 5
  enc := em117
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de117 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em117,de117,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em117,grade,degree] <;> omega
def em118 (p : Args [1,2,2,3]) : Six := ![p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.2.2.1 + p.2.2.2.1 + 2,0]
def de118 (a b c _d e _f : ℕ) : Args [1,2,2,3] := ⟨((c) - (b + 1)),((b) - (e + 1)),((e) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c118 : Chart where
  ds := [1,2,2,3]
  shift := 8
  enc := em118
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de118 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em118,de118,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em118,grade,degree] <;> omega
def em119 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 3,p.2.2.1 + 1,0]
def de119 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c119 : Chart where
  ds := [1,2,3]
  shift := 6
  enc := em119
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de119 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em119,de119,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em119,grade,degree] <;> omega
def em120 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 2,p.2.2.1 + 1,0]
def de120 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c120 : Chart where
  ds := [1,2,3]
  shift := 6
  enc := em120
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de120 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em120,de120,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em120,grade,degree] <;> omega

def em121 (p : Args [3,3,3,9]) : Six := ![p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 2,p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 1,2*p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 2,p.2.2.1 + 2*p.2.2.2.1 + 1]
def de121 (a _b _c d e f : ℕ) : Args [3,3,3,9] := ⟨((e) - (d + 1))/2,((d) - (f)),((d + e + f) - (2*a)),((2*a) - (d + e + 1))/2,PUnit.unit⟩
def c121 : Chart where
  ds := [3,3,3,9]
  shift := 6
  enc := em121
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de121 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em121,de121,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em121,grade,degree] <;> omega
def em122 (p : Args [3,3,3,9]) : Six := ![p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 3*p.2.2.2.1 + 4,p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 2,2*p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.2.2.1 + 2*p.2.2.2.1 + 2]
def de122 (a _b _c d e f : ℕ) : Args [3,3,3,9] := ⟨((e) - (d + 2))/2,((d) - (f)),((d + e + f) - (2*a)),((2*a) - (d + e + 2))/2,PUnit.unit⟩
def c122 : Chart where
  ds := [3,3,3,9]
  shift := 12
  enc := em122
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de122 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em122,de122,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em122,grade,degree] <;> omega

def em123 (p : Args [1,2,3,3]) : Six := ![p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,0,p.2.2.1 + p.2.2.2.1 + 2]
def de123 (a b c _d _e f : ℕ) : Args [1,2,3,3] := ⟨((a + c) - (b + f)),((b) - (f)),((f) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c123 : Chart where
  ds := [1,2,3,3]
  shift := 6
  enc := em123
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de123 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em123,de123,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em123,grade,degree] <;> omega

def em124 (p : Args [1,2,3,3]) : Six := ![p.2.2.2.1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 1,p.1 + p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,0,p.2.2.1 + p.2.2.2.1]
def de124 (a b c d _e _f : ℕ) : Args [1,2,3,3] := ⟨((d) - (b + 1)),((b + d) - (a + c + 1)),((c) - (d)),((a) - (0)),PUnit.unit⟩
def c124 : Chart where
  ds := [1,2,3,3]
  shift := 3
  enc := em124
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de124 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em124,de124,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em124,grade,degree] <;> omega
def em125 (p : Args [1,3,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,p.1 + 2*p.2.1 + p.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 3,0,p.2.1 + p.2.2.1 + 2]
def de125 (a b c _d _e _f : ℕ) : Args [1,3,3] := ⟨((a + c) - (2*b + 1)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c125 : Chart where
  ds := [1,3,3]
  shift := 7
  enc := em125
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de125 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em125,de125,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em125,grade,degree] <;> omega

def em126 (p : Args [2,2,4,3]) : Six := ![p.2.2.2.1,p.1 + p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 3,p.2.1 + 1,p.2.1 + 1,p.1 + p.2.2.1 + p.2.2.2.1 + 1]
def de126 (a b _c d _e f : ℕ) : Args [2,2,4,3] := ⟨((d + 2*f) - (a + b)),((d) - (1)),((b) - (d + f + 1)),((a) - (0)),PUnit.unit⟩
def c126 : Chart where
  ds := [2,2,4,3]
  shift := 6
  enc := em126
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de126 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em126,de126,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em126,grade,degree] <;> omega
def em127 (p : Args [2,2,3,3]) : Six := ![p.2.2.1 + p.2.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.2.1 + 1,p.2.1 + 1,p.1 + p.2.2.1 + 2*p.2.2.2.1 + 3]
def de127 (a b _c d _e f : ℕ) : Args [2,2,3,3] := ⟨((b) - (a + d + 2)),((d) - (1)),((a + b) - (d + f + 1)),((d + f) - (b)),PUnit.unit⟩
def c127 : Chart where
  ds := [2,2,3,3]
  shift := 9
  enc := em127
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de127 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em127,de127,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em127,grade,degree] <;> omega
def em128 (p : Args [2,3,3,3]) : Six := ![p.2.1 + p.2.2.1 + p.2.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 4,p.1 + p.2.2.2.1 + 2,p.1 + p.2.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + p.2.2.2.1 + 2]
def de128 (a b _c d _e f : ℕ) : Args [2,3,3,3] := ⟨((b) - (a + 3)),((a + b) - (d + f + 1)),((f) - (a + 1)),((a + d + 1) - (b)),PUnit.unit⟩
def c128 : Chart where
  ds := [2,3,3,3]
  shift := 9
  enc := em128
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de128 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em128,de128,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em128,grade,degree] <;> omega
def em129 (p : Args [2,3,3]) : Six := ![p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.2.1 + 1,p.1 + p.2.2.1 + 1,p.2.1 + p.2.2.1 + 1]
def de129 (a b _c d _e _f : ℕ) : Args [2,3,3] := ⟨((b) - (a + 1)),((b) - (d + 1)),((a + d) - (b)),PUnit.unit⟩
def c129 : Chart where
  ds := [2,3,3]
  shift := 5
  enc := em129
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de129 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em129,de129,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em129,grade,degree] <;> omega
def em130 (p : Args [2,3,3,6]) : Six := ![p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 2*p.2.2.2.1 + 4,p.1 + p.2.2.1 + 2*p.2.2.2.1 + 3,p.1 + p.2.2.1 + 2*p.2.2.2.1 + 3,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2]
def de130 (a b _c d _e f : ℕ) : Args [2,3,3,6] := ⟨((b) - (a + 1)),((b) - (d + 1)),((d + 2*f) - (a + b)),((a) - (f + 1)),PUnit.unit⟩
def c130 : Chart where
  ds := [2,3,3,6]
  shift := 11
  enc := em130
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de130 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em130,de130,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em130,grade,degree] <;> omega
def em131 (p : Args [3,3,3]) : Six := ![p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 3,p.2.2.1 + 1,p.2.2.1 + 1,p.1 + 2*p.2.1 + p.2.2.1 + 3]
def de131 (a _b _c d _e f : ℕ) : Args [3,3,3] := ⟨((2*a) - (d + f)),((f) - (a + 1)),((d) - (1)),PUnit.unit⟩
def c131 : Chart where
  ds := [3,3,3]
  shift := 8
  enc := em131
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de131 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em131,de131,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em131,grade,degree] <;> omega
def em132 (p : Args [3,3,3]) : Six := ![p.1 + p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 3,p.2.2.1 + 1,p.2.2.1 + 1,p.1 + 2*p.2.1 + p.2.2.1 + 2]
def de132 (a _b _c d _e f : ℕ) : Args [3,3,3] := ⟨((2*a + 1) - (d + f)),((f) - (a + 1)),((d) - (1)),PUnit.unit⟩
def c132 : Chart where
  ds := [3,3,3]
  shift := 7
  enc := em132
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de132 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em132,de132,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em132,grade,degree] <;> omega

def em133 (p : Args [2,2,2,3]) : Six := ![p.2.2.2.1,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + 3,p.2.2.1 + p.2.2.2.1 + 1,p.2.1 + p.2.2.1 + p.2.2.2.1 + 2,0]
def de133 (a b _c d e _f : ℕ) : Args [2,2,2,3] := ⟨((b) - (e + 1)),((e) - (d + 1)),((d) - (a + 1)),((a) - (0)),PUnit.unit⟩
def c133 : Chart where
  ds := [2,2,2,3]
  shift := 6
  enc := em133
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de133 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em133,de133,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,z3,⟨⟩⟩
    simp [em133,grade,degree] <;> omega
def em134 (p : Args [2,2,3]) : Six := ![p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 3,p.1 + p.2.1 + p.2.2.1 + 3,p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,0]
def de134 (a b _c _d e _f : ℕ) : Args [2,2,3] := ⟨((b) - (e + 1)),((e) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c134 : Chart where
  ds := [2,2,3]
  shift := 7
  enc := em134
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de134 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em134,de134,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em134,grade,degree] <;> omega
def em135 (p : Args [2,2,3]) : Six := ![p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,0]
def de135 (a b _c d _e _f : ℕ) : Args [2,2,3] := ⟨((b) - (d + 1)),((d) - (a)),((a) - (1)),PUnit.unit⟩
def c135 : Chart where
  ds := [2,2,3]
  shift := 5
  enc := em135
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de135 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em135,de135,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em135,grade,degree] <;> omega

def em136 (p : Args [1,2,3]) : Six := ![p.2.2.1,p.2.1 + p.2.2.1,p.1 + p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 1,p.2.1 + p.2.2.1,p.2.2.1]
def de136 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b + 1)),((b) - (a)),((a) - (0)),PUnit.unit⟩
def c136 : Chart where
  ds := [1,2,3]
  shift := 1
  enc := em136
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de136 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em136,de136,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em136,grade,degree] <;> omega

def em137 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,0,p.2.1 + p.2.2.1 + 2,p.2.2.1 + 1]
def de137 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b)),((b) - (a + 1)),((a) - (1)),PUnit.unit⟩
def c137 : Chart where
  ds := [1,2,3]
  shift := 5
  enc := em137
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de137 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em137,de137,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em137,grade,degree] <;> omega

def em138 (p : Args [1,1,3]) : Six := ![0,p.2.2.1 + 1,p.1 + p.2.1 + 2*p.2.2.1 + 2,p.2.1 + p.2.2.1 + 1,0,p.2.2.1 + 1]
def de138 (_a b c d _e _f : ℕ) : Args [1,1,3] := ⟨((c) - (b + d)),((d) - (b)),((b) - (1)),PUnit.unit⟩
def c138 : Chart where
  ds := [1,1,3]
  shift := 3
  enc := em138
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de138 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em138,de138,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em138,grade,degree] <;> omega

def em139 (p : Args [2,3,6]) : Six := ![p.2.1 + 2*p.2.2.1,p.1 + p.2.1 + 2*p.2.2.1,p.1 + p.2.1 + 2*p.2.2.1,p.1 + p.2.1 + 2*p.2.2.1,p.1 + p.2.1 + 2*p.2.2.1,p.2.1 + p.2.2.1]
def de139 (a b _c _d _e f : ℕ) : Args [2,3,6] := ⟨((b) - (a)),((2*f) - (a)),((a) - (f)),PUnit.unit⟩
def c139 : Chart where
  ds := [2,3,6]
  shift := 0
  enc := em139
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de139 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em139,de139,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em139,grade,degree] <;> omega

def em140 (p : Args [3,6,9]) : Six := ![p.1 + 2*p.2.1 + 3*p.2.2.1 + 3,p.1 + 2*p.2.1 + 3*p.2.2.1 + 3,p.1 + 2*p.2.1 + 3*p.2.2.1 + 3,p.1 + 2*p.2.1 + 2*p.2.2.1 + 2,p.1 + 2*p.2.1 + 2*p.2.2.1 + 2,p.1 + p.2.1 + 2*p.2.2.1 + 2]
def de140 (a _b _c d _e f : ℕ) : Args [3,6,9] := ⟨((d + 2*f) - (2*a)),((d) - (f)),((a) - (d + 1)),PUnit.unit⟩
def c140 : Chart where
  ds := [3,6,9]
  shift := 9
  enc := em140
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de140 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em140,de140,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em140,grade,degree] <;> omega

def em141 (p : Args [1,3,4]) : Six := ![p.2.1 + p.2.2.1 + 1,p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + 2*p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 1,p.2.1 + p.2.2.1 + 1,0]
def de141 (a _b c d _e _f : ℕ) : Args [1,3,4] := ⟨((d) - (a)),((a + d) - (c)),((c) - (d + 1)),PUnit.unit⟩
def c141 : Chart where
  ds := [1,3,4]
  shift := 4
  enc := em141
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de141 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em141,de141,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em141,grade,degree] <;> omega

def em142 (p : Args [2,3,4]) : Six := ![p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + 2*p.2.2.1 + 3,p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,0]
def de142 (a b c _d _e _f : ℕ) : Args [2,3,4] := ⟨((b) - (a + 1)),((a + b) - (c)),((c) - (b + 1)),PUnit.unit⟩
def c142 : Chart where
  ds := [2,3,4]
  shift := 6
  enc := em142
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de142 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em142,de142,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em142,grade,degree] <;> omega

def em143 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.1 + p.2.2.1 + 1,p.1 + p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 2,p.2.1 + p.2.2.1 + 1,0]
def de143 (a b c _d _e _f : ℕ) : Args [1,2,3] := ⟨((c) - (b + 1)),((b) - (a)),((a) - (1)),PUnit.unit⟩
def c143 : Chart where
  ds := [1,2,3]
  shift := 4
  enc := em143
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de143 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em143,de143,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em143,grade,degree] <;> omega

def em144 (p : Args [1,2,3]) : Six := ![p.2.2.1 + 1,p.2.2.1 + 1,p.1 + 2*p.2.1 + p.2.2.1 + 2,p.1 + p.2.1 + p.2.2.1 + 1,p.2.2.1 + 1,p.2.2.1 + 1]
def de144 (a _b c d _e _f : ℕ) : Args [1,2,3] := ⟨((2*d + 1) - (a + c)),((c) - (d + 1)),((a) - (1)),PUnit.unit⟩
def c144 : Chart where
  ds := [1,2,3]
  shift := 4
  enc := em144
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de144 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em144,de144,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em144,grade,degree] <;> omega
def em145 (p : Args [2,3,6]) : Six := ![p.2.1 + 2*p.2.2.1 + 3,p.2.1 + 2*p.2.2.1 + 3,2*p.1 + p.2.1 + 2*p.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + 3,p.2.1 + 2*p.2.2.1 + 3]
def de145 (a _b c d _e _f : ℕ) : Args [2,3,6] := ⟨((c) - (a + 1))/2,((2*d) - (c)),((a + c) - (2*d + 3))/2,PUnit.unit⟩
def c145 : Chart where
  ds := [2,3,6]
  shift := 10
  enc := em145
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de145 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em145,de145,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em145,grade,degree] <;> omega
def em146 (p : Args [2,3,6]) : Six := ![p.2.1 + 2*p.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + 2,2*p.1 + p.2.1 + 2*p.2.2.1 + 4,p.1 + p.2.1 + p.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + 2,p.2.1 + 2*p.2.2.1 + 2]
def de146 (a _b c d _e _f : ℕ) : Args [2,3,6] := ⟨((c) - (a + 2))/2,((2*d) - (c)),((a + c) - (2*d + 2))/2,PUnit.unit⟩
def c146 : Chart where
  ds := [2,3,6]
  shift := 8
  enc := em146
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de146 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em146,de146,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,z1,z2,⟨⟩⟩
    simp [em146,grade,degree] <;> omega

def em147 (p : Args [2]) : Six := ![0,p.1 + 1,p.1 + 1,0,p.1 + 1,0]
def de147 (_a b _c _d _e _f : ℕ) : Args [2] := ⟨((b) - (1)),PUnit.unit⟩
def c147 : Chart where
  ds := [2]
  shift := 2
  enc := em147
  positive := by decide
  inj := by
    apply Function.LeftInverse.injective (g:=fun x : Six => de147 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))
    rintro ⟨z0,⟨⟩⟩
    simp [em147,de147,Args,Prod.mk.injEq] <;> omega
  graded := by
    rintro ⟨z0,⟨⟩⟩
    simp [em147,grade,degree] <;> omega

set_option maxRecDepth 8000 in
def charts (i : Fin 148) : Chart := #[
c000,c001,c002,c003,c004,c005,c006,c007,c008,c009,c010,c011,
c012,c013,c014,c015,c016,c017,c018,c019,c020,c021,c022,c023,
c024,c025,c026,c027,c028,c029,c030,c031,c032,c033,c034,c035,
c036,c037,c038,c039,c040,c041,c042,c043,c044,c045,c046,c047,
c048,c049,c050,c051,c052,c053,c054,c055,c056,c057,c058,c059,
c060,c061,c062,c063,c064,c065,c066,c067,c068,c069,c070,c071,
c072,c073,c074,c075,c076,c077,c078,c079,c080,c081,c082,c083,
c084,c085,c086,c087,c088,c089,c090,c091,c092,c093,c094,c095,
c096,c097,c098,c099,c100,c101,c102,c103,c104,c105,c106,c107,
c108,c109,c110,c111,c112,c113,c114,c115,c116,c117,c118,c119,
c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,
c132,c133,c134,c135,c136,c137,c138,c139,c140,c141,c142,c143,
c144,c145,c146,c147][i.val]
def own0 (a b c d e f : ℕ) : Fin 148 := (if c ≤ a + d then (if (a + c + d + f + (0)) % 2 = 0 then (if b + f ≤ a + e then (if (b + c + d + e + (0)) % 2 = 0 then (if c + f ≤ a + d then (if d + e + 2 = b + c then 42 else 40) else 36) else (if c + f ≤ a + d then (if d + e + 1 = b + c then 45 else 39) else 34)) else (if c + e ≤ b + d then (if f ≤ e then (if c + f ≤ a + d then 24 else 22) else (if c + e ≤ a + d + 1 then (if (e + f + (0)) % 2 = 0 then 29 else 28) else 22)) else (if (b + c + d + e + (0)) % 2 = 0 then 36 else 34))) else (if d + f + 1 = a + c then (if c ≤ d then (if f ≤ e then (if b + f ≤ a + e then 44 else 27) else (if (e + f + (0)) % 2 = 0 then 33 else 32)) else (if c + e ≤ a + d then (if (e + f + (0)) % 2 = 0 then 33 else 32) else (if a + d ≤ c then 17 else 26))) else (if b + f ≤ a + e then (if (b + c + d + e + (0)) % 2 = 0 then (if c + f ≤ a + d + 1 then (if d + e + 2 = b + c then 43 else 41) else 35) else (if d + e + 1 = b + c then 44 else (if c + f ≤ a + d + 1 then 38 else 37))) else (if c + e ≤ b + d then (if f ≤ e then (if c + f ≤ a + d + 1 then 25 else 23) else (if c + e ≤ a + d + 1 then (if (e + f + (0)) % 2 = 0 then 31 else 30) else 23)) else (if (b + c + d + e + (0)) % 2 = 0 then 35 else 37))))) else (if a + e ≤ b then (if a = 0 then (if c ≤ d + e + f then (if d + f + 1 = c then 14 else 10) else (if b + d ≤ c then 0 else 8)) else (if b + d ≤ c then (if a + e + f ≤ b + 1 then 1 else (if (a + b + e + f + (0)) % 2 = 0 then 3 else 2)) else (if a + d + f ≤ c then (if a + e + f ≤ b + 1 then (if a + d + e + f ≤ c + 1 then 9 else 11) else (if (a + b + e + f + (0)) % 2 = 0 then 13 else 12)) else (if c + e ≤ b + d then (if (a + c + d + f + (0)) % 2 = 0 then 15 else (if d + f + 1 = a + c then 17 else 16)) else (if (a + b + e + f + (0)) % 2 = 0 then 13 else 12))))) else (if (f + (0)) % 2 = 0 then (if (a + b + e + (0)) % 2 = 0 then (if b + d ≤ c then 7 else 21) else (if b + d ≤ c then 5 else 19)) else (if (a + b + e + (0)) % 2 = 0 then (if b + d ≤ c then 4 else 18) else (if b + d ≤ c then 6 else 20)))))
def own1 (a _b c d e f : ℕ) : Fin 148 := (if (e + f + (0)) % 2 = 0 then (if 2*c + f ≤ 2*d + e then (if d + e + 1 = a + c then 50 else 48) else (if a + c + f ≤ 2*d + e + 1 then 46 else (if (a + c + (0)) % 2 = 0 then 54 else 52))) else (if a + c + f ≤ 2*d + e + 1 then (if d + e + 1 = a + c then 51 else (if 2*c + f ≤ 2*d + e + 1 then 49 else 47)) else (if (a + c + (0)) % 2 = 0 then 55 else 53)))
def own2 (_a b _c d _e _f : ℕ) : Fin 148 := (if d = b then 57 else 56)
def own3 (_a b _c _d _e f : ℕ) : Fin 148 := (if f = b then 59 else 58)
def own4 (a b c d e _f : ℕ) : Fin 148 := (if a + 3 ≤ d then (if b + d ≤ a + c + 1 then (if b = a + 1 then 63 else 62) else (if b + d ≤ a + c + e then 61 else 60)) else (if d = a then 65 else (if d = a + 1 then 66 else 64)))
def own5 (a b _c d e f : ℕ) : Fin 148 := (if 3 ≤ d then (if a + d ≤ b + 1 then (if a + e ≤ b + 2 then (if 3 ≤ a then (if a + e + f ≤ b + 3 then 69 else (if (a + b + e + f + (0)) % 2 = 0 then 74 else 73)) else (if a = 0 then 67 else (if a = 1 then 68 else 70))) else (if (f + (0)) % 2 = 0 then (if (a + b + e + (0)) % 2 = 0 then 82 else 80) else (if (a + b + e + (0)) % 2 = 0 then 79 else 81))) else (if (d + e + (0)) % 2 = 0 then (if d + e + f ≤ 2*b then (if (f + (0)) % 2 = 0 then 92 else 93) else 96) else (if d + e + f ≤ 2*b then (if (f + (0)) % 2 = 0 then 94 else 91) else 95))) else (if d = 1 then (if a + e ≤ b + 1 then (if 2 ≤ a then (if a + e + f ≤ b + 2 then 71 else (if (a + b + e + f + (0)) % 2 = 0 then 78 else 75)) else (if a = 0 then 67 else 68)) else (if (f + (0)) % 2 = 0 then (if (a + b + e + (0)) % 2 = 0 then 89 else 86) else (if (a + b + e + (0)) % 2 = 0 then 83 else 88))) else (if a + e ≤ b + 2 then (if 3 ≤ a then (if a + e + f ≤ b + 3 then 72 else (if (a + b + e + f + (0)) % 2 = 0 then 77 else 76)) else (if a = 0 then 67 else (if a = 1 then 68 else 70))) else (if (f + (0)) % 2 = 0 then (if (a + b + e + (0)) % 2 = 0 then 90 else 85) else (if (a + b + e + (0)) % 2 = 0 then 84 else 87)))))
def own6 (a b c d e f : ℕ) : Fin 148 := (if c = b then (if e = a then (if b + d = c + 1 then 102 else 103) else (if f = a then (if e = a + 1 then 108 else (if b ≤ a + d then 107 else 105)) else (if e = a + d then 106 else (if a + d + 1 ≤ e then 105 else 101)))) else (if e = a then (if b + d ≤ c then 98 else (if b + d = c + 1 then 102 else 103)) else (if a + b + d + 1 ≤ c + e then (if b + d ≤ c then 97 else 99) else (if f = a then 104 else (if d + f = c then 100 else 101)))))
def own7 (a b c d e _f : ℕ) : Fin 148 := (if a + c ≤ d + e then (if e = b then (if b + d ≤ a + c then 111 else 116) else (if d = c then (if e = a then 119 else 118) else (if d + 1 = c then 117 else 115))) else (if e = a then (if a + c ≤ b + d then (if d + 1 = c then 120 else 114) else (if d = a then 112 else 110)) else (if d = a then 112 else (if e = b then 111 else (if b + d ≤ a + c then 109 else 113)))))
def own8 (_a _b _c d e _f : ℕ) : Fin 148 := (if (d + e + (0)) % 2 = 0 then 122 else 121)
def own9 (_a _b _c _d _e _f : ℕ) : Fin 148 := 123
def own10 (_a b _c _d _e f : ℕ) : Fin 148 := (if f = b then 125 else 124)
def own11 (a b c d _e f : ℕ) : Fin 148 := (if a + 1 ≤ f then (if b ≤ a + d + 1 then (if c = a + 1 then 131 else (if c = a + 2 then 132 else 128)) else (if b ≤ d + f then 127 else 126)) else (if f = a then 129 else 130))
def own12 (a b _c d e _f : ℕ) : Fin 148 := (if e = b then 135 else (if d = a then 134 else 133))
def own13 (_a _b _c _d _e _f : ℕ) : Fin 148 := 136
def own14 (_a _b _c _d _e _f : ℕ) : Fin 148 := 137
def own15 (_a _b _c _d _e _f : ℕ) : Fin 148 := 138
def own16 (_a _b _c _d _e _f : ℕ) : Fin 148 := 139
def own17 (_a _b _c _d _e _f : ℕ) : Fin 148 := 140
def own18 (_a _b _c _d _e _f : ℕ) : Fin 148 := 141
def own19 (_a _b _c _d _e _f : ℕ) : Fin 148 := 142
def own20 (_a _b _c _d _e _f : ℕ) : Fin 148 := 143
def own21 (a _b c d _e _f : ℕ) : Fin 148 := (if a + c ≤ 2*d + 1 then 144 else (if (a + c + (0)) % 2 = 0 then 146 else 145))
def own22 (_a _b _c _d _e _f : ℕ) : Fin 148 := 147
noncomputable def which (a b c d e f : ℕ) : Fin 148 := by
  classical
  exact if cell0 a b c d e f then own0 a b c d e f
    else if cell1 a b c d e f then own1 a b c d e f
    else if cell2 a b c d e f then own2 a b c d e f
    else if cell3 a b c d e f then own3 a b c d e f
    else if cell4 a b c d e f then own4 a b c d e f
    else if cell5 a b c d e f then own5 a b c d e f
    else if cell6 a b c d e f then own6 a b c d e f
    else if cell7 a b c d e f then own7 a b c d e f
    else if cell8 a b c d e f then own8 a b c d e f
    else if cell9 a b c d e f then own9 a b c d e f
    else if cell10 a b c d e f then own10 a b c d e f
    else if cell11 a b c d e f then own11 a b c d e f
    else if cell12 a b c d e f then own12 a b c d e f
    else if cell13 a b c d e f then own13 a b c d e f
    else if cell14 a b c d e f then own14 a b c d e f
    else if cell15 a b c d e f then own15 a b c d e f
    else if cell16 a b c d e f then own16 a b c d e f
    else if cell17 a b c d e f then own17 a b c d e f
    else if cell18 a b c d e f then own18 a b c d e f
    else if cell19 a b c d e f then own19 a b c d e f
    else if cell20 a b c d e f then own20 a b c d e f
    else if cell21 a b c d e f then own21 a b c d e f
    else own22 a b c d e f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first0 (a b c d e f : ℕ) (H : cell0 a b c d e f) : which a b c d e f = own0 a b c d e f := by
  classical
  unfold which
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first1 (a b c d e f : ℕ) (H : cell1 a b c d e f) : which a b c d e f = own1 a b c d e f := by
  classical
  have hh := H
  unfold cell1 at hh
  unfold which
  iterate 1 rw [if_neg (by (first | unfold cell0); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first2 (a b c d e f : ℕ) (H : cell2 a b c d e f) : which a b c d e f = own2 a b c d e f := by
  classical
  have hh := H
  unfold cell2 at hh
  unfold which
  iterate 2 rw [if_neg (by (first | unfold cell0 | unfold cell1); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first3 (a b c d e f : ℕ) (H : cell3 a b c d e f) : which a b c d e f = own3 a b c d e f := by
  classical
  have hh := H
  unfold cell3 at hh
  unfold which
  iterate 3 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first4 (a b c d e f : ℕ) (H : cell4 a b c d e f) : which a b c d e f = own4 a b c d e f := by
  classical
  have hh := H
  unfold cell4 at hh
  unfold which
  iterate 4 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first5 (a b c d e f : ℕ) (H : cell5 a b c d e f) : which a b c d e f = own5 a b c d e f := by
  classical
  have hh := H
  unfold cell5 at hh
  unfold which
  iterate 5 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first6 (a b c d e f : ℕ) (H : cell6 a b c d e f) : which a b c d e f = own6 a b c d e f := by
  classical
  have hh := H
  unfold cell6 at hh
  unfold which
  iterate 6 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first7 (a b c d e f : ℕ) (H : cell7 a b c d e f) : which a b c d e f = own7 a b c d e f := by
  classical
  have hh := H
  unfold cell7 at hh
  unfold which
  iterate 7 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first8 (a b c d e f : ℕ) (H : cell8 a b c d e f) : which a b c d e f = own8 a b c d e f := by
  classical
  have hh := H
  unfold cell8 at hh
  unfold which
  iterate 8 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first9 (a b c d e f : ℕ) (H : cell9 a b c d e f) : which a b c d e f = own9 a b c d e f := by
  classical
  have hh := H
  unfold cell9 at hh
  unfold which
  iterate 9 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first10 (a b c d e f : ℕ) (H : cell10 a b c d e f) : which a b c d e f = own10 a b c d e f := by
  classical
  have hh := H
  unfold cell10 at hh
  unfold which
  iterate 10 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first11 (a b c d e f : ℕ) (H : cell11 a b c d e f) : which a b c d e f = own11 a b c d e f := by
  classical
  have hh := H
  unfold cell11 at hh
  unfold which
  iterate 11 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first12 (a b c d e f : ℕ) (H : cell12 a b c d e f) : which a b c d e f = own12 a b c d e f := by
  classical
  have hh := H
  unfold cell12 at hh
  unfold which
  iterate 12 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first13 (a b c d e f : ℕ) (H : cell13 a b c d e f) : which a b c d e f = own13 a b c d e f := by
  classical
  have hh := H
  unfold cell13 at hh
  unfold which
  iterate 13 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first14 (a b c d e f : ℕ) (H : cell14 a b c d e f) : which a b c d e f = own14 a b c d e f := by
  classical
  have hh := H
  unfold cell14 at hh
  unfold which
  iterate 14 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first15 (a b c d e f : ℕ) (H : cell15 a b c d e f) : which a b c d e f = own15 a b c d e f := by
  classical
  have hh := H
  unfold cell15 at hh
  unfold which
  iterate 15 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first16 (a b c d e f : ℕ) (H : cell16 a b c d e f) : which a b c d e f = own16 a b c d e f := by
  classical
  have hh := H
  unfold cell16 at hh
  unfold which
  iterate 16 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first17 (a b c d e f : ℕ) (H : cell17 a b c d e f) : which a b c d e f = own17 a b c d e f := by
  classical
  have hh := H
  unfold cell17 at hh
  unfold which
  iterate 17 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first18 (a b c d e f : ℕ) (H : cell18 a b c d e f) : which a b c d e f = own18 a b c d e f := by
  classical
  have hh := H
  unfold cell18 at hh
  unfold which
  iterate 18 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16 | unfold cell17); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first19 (a b c d e f : ℕ) (H : cell19 a b c d e f) : which a b c d e f = own19 a b c d e f := by
  classical
  have hh := H
  unfold cell19 at hh
  unfold which
  iterate 19 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16 | unfold cell17 | unfold cell18); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first20 (a b c d e f : ℕ) (H : cell20 a b c d e f) : which a b c d e f = own20 a b c d e f := by
  classical
  have hh := H
  unfold cell20 at hh
  unfold which
  iterate 20 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16 | unfold cell17 | unfold cell18 | unfold cell19); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first21 (a b c d e f : ℕ) (H : cell21 a b c d e f) : which a b c d e f = own21 a b c d e f := by
  classical
  have hh := H
  unfold cell21 at hh
  unfold which
  iterate 21 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16 | unfold cell17 | unfold cell18 | unfold cell19 | unfold cell20); omega)]
  rw [if_pos H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem first22 (a b c d e f : ℕ) (H : cell22 a b c d e f) : which a b c d e f = own22 a b c d e f := by
  classical
  have hh := H
  unfold cell22 at hh
  unfold which
  iterate 22 rw [if_neg (by (first | unfold cell0 | unfold cell1 | unfold cell2 | unfold cell3 | unfold cell4 | unfold cell5 | unfold cell6 | unfold cell7 | unfold cell8 | unfold cell9 | unfold cell10 | unfold cell11 | unfold cell12 | unfold cell13 | unfold cell14 | unfold cell15 | unfold cell16 | unfold cell17 | unfold cell18 | unfold cell19 | unfold cell20 | unfold cell21); omega)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover0 (a b c d e f : ℕ) (h : cell0 a b c d e f) : ∃ p : Args (charts (own0 a b c d e f)).ds, (charts (own0 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own0
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  by_cases b2 : c ≤ a + d
  · rw [if_pos b2]
    by_cases b4 : (a + c + d + f + (0)) % 2 = 0
    · rw [if_pos b4]
      by_cases b6 : b + f ≤ a + e
      · rw [if_pos b6]
        by_cases b8 : (b + c + d + e + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : c + f ≤ a + d
          · rw [if_pos b10]
            by_cases b12 : d + e + 2 = b + c
            · rw [if_pos b12]
              refine ⟨de042 a b c d e f,?_⟩
              change em042 (de042 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + f + 2 ≤ a + c := by omega
              have : 1 ≤ f := by omega
              have : c + f ≤ a + d := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              have : d + e + 2 = b + c := by omega
              funext i; fin_cases i <;> simp [em042,de042] <;> omega
            · rw [if_neg b12]
              refine ⟨de040 a b c d e f,?_⟩
              change em040 (de040 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 4 ≤ b + c := by omega
              have : b + f ≤ a + e := by omega
              have : 1 ≤ f := by omega
              have : c + f ≤ a + d := by omega
              have : (b + c + d + e + (0)) % 2 = 0 := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em040,de040] <;> omega
          · rw [if_neg b10]
            refine ⟨de036 a b c d e f,?_⟩
            change em036 (de036 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : a + d + 2 ≤ c + f := by omega
            have : b + d + 2 ≤ c + e := by omega
            have : c ≤ a + d := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (a + c + d + f + (0)) % 2 = 0 := by omega
            have : (b + c + d + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em036,de036] <;> omega
        · rw [if_neg b8]
          by_cases b10 : c + f ≤ a + d
          · rw [if_pos b10]
            by_cases b12 : d + e + 1 = b + c
            · rw [if_pos b12]
              refine ⟨de045 a b c d e f,?_⟩
              change em045 (de045 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + f + 2 ≤ a + c := by omega
              have : 1 ≤ f := by omega
              have : c + f ≤ a + d := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              have : d + e + 1 = b + c := by omega
              funext i; fin_cases i <;> simp [em045,de045] <;> omega
            · rw [if_neg b12]
              refine ⟨de039 a b c d e f,?_⟩
              change em039 (de039 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 3 ≤ b + c := by omega
              have : b + f + 1 ≤ a + e := by omega
              have : 1 ≤ f := by omega
              have : c + f ≤ a + d := by omega
              have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em039,de039] <;> omega
          · rw [if_neg b10]
            refine ⟨de034 a b c d e f,?_⟩
            change em034 (de034 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : a + d + 2 ≤ c + f := by omega
            have : b + d + 1 ≤ c + e := by omega
            have : c ≤ a + d := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (a + c + d + f + (0)) % 2 = 0 := by omega
            have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em034,de034] <;> omega
      · rw [if_neg b6]
        by_cases b8 : c + e ≤ b + d
        · rw [if_pos b8]
          by_cases b10 : f ≤ e
          · rw [if_pos b10]
            by_cases b12 : c + f ≤ a + d
            · rw [if_pos b12]
              refine ⟨de024 a b c d e f,?_⟩
              change em024 (de024 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + e + 1 ≤ b + f := by omega
              have : f ≤ e := by omega
              have : d + f + 2 ≤ a + c := by omega
              have : 1 ≤ f := by omega
              have : c + f ≤ a + d := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em024,de024] <;> omega
            · rw [if_neg b12]
              refine ⟨de022 a b c d e f,?_⟩
              change em022 (de022 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : c + e ≤ b + d := by omega
              have : a + d + 2 ≤ c + e := by omega
              have : d + f + 2 ≤ a + c := by omega
              have : a + d + 2 ≤ c + f := by omega
              have : c ≤ a + d := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em022,de022] <;> omega
          · rw [if_neg b10]
            by_cases b12 : c + e ≤ a + d + 1
            · rw [if_pos b12]
              by_cases b14 : (e + f + (0)) % 2 = 0
              · rw [if_pos b14]
                refine ⟨de029 a b c d e f,?_⟩
                change em029 (de029 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : d + f + 2 ≤ a + c := by omega
                have : e + 2 ≤ f := by omega
                have : 1 ≤ e := by omega
                have : c + e ≤ a + d := by omega
                have : (a + c + d + f + (0)) % 2 = 0 := by omega
                have : (e + f + (0)) % 2 = 0 := by omega
                have : (a + c + d + e + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em029,de029] <;> omega
              · rw [if_neg b14]
                refine ⟨de028 a b c d e f,?_⟩
                change em028 (de028 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : d + f + 2 ≤ a + c := by omega
                have : e + 1 ≤ f := by omega
                have : 1 ≤ e := by omega
                have : c + e ≤ a + d + 1 := by omega
                have : (a + c + d + f + (0)) % 2 = 0 := by omega
                have : (e + f + 1 + (0)) % 2 = 0 := by omega
                have : (a + c + d + e + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em028,de028] <;> omega
            · rw [if_neg b12]
              refine ⟨de022 a b c d e f,?_⟩
              change em022 (de022 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : c + e ≤ b + d := by omega
              have : a + d + 2 ≤ c + e := by omega
              have : d + f + 2 ≤ a + c := by omega
              have : a + d + 2 ≤ c + f := by omega
              have : c ≤ a + d := by omega
              have : (a + c + d + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em022,de022] <;> omega
        · rw [if_neg b8]
          by_cases b10 : (b + c + d + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de036 a b c d e f,?_⟩
            change em036 (de036 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : a + d + 2 ≤ c + f := by omega
            have : b + d + 2 ≤ c + e := by omega
            have : c ≤ a + d := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (a + c + d + f + (0)) % 2 = 0 := by omega
            have : (b + c + d + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em036,de036] <;> omega
          · rw [if_neg b10]
            refine ⟨de034 a b c d e f,?_⟩
            change em034 (de034 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : a + d + 2 ≤ c + f := by omega
            have : b + d + 1 ≤ c + e := by omega
            have : c ≤ a + d := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (a + c + d + f + (0)) % 2 = 0 := by omega
            have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em034,de034] <;> omega
    · rw [if_neg b4]
      by_cases b6 : d + f + 1 = a + c
      · rw [if_pos b6]
        by_cases b8 : c ≤ d
        · rw [if_pos b8]
          by_cases b10 : f ≤ e
          · rw [if_pos b10]
            by_cases b12 : b + f ≤ a + e
            · rw [if_pos b12]
              refine ⟨de044 a b c d e f,?_⟩
              change em044 (de044 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + f + 1 ≤ a + c := by omega
              have : 1 ≤ f := by omega
              have : c + f + 1 ≤ a + d := by omega
              have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
              have : d + e + 1 = b + c := by omega
              funext i; fin_cases i <;> simp [em044,de044] <;> omega
            · rw [if_neg b12]
              refine ⟨de027 a b c d e f,?_⟩
              change em027 (de027 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : d + e + 2 ≤ b + c := by omega
              have : a + c ≤ d + e + 1 := by omega
              have : d + 2 ≤ a + c := by omega
              have : c ≤ d := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em027,de027] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de033 a b c d e f,?_⟩
              change em033 (de033 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 3 ≤ a + c := by omega
              have : 1 ≤ e := by omega
              have : c + e + 1 ≤ a + d := by omega
              have : (a + c + d + e + 1 + (0)) % 2 = 0 := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em033,de033] <;> omega
            · rw [if_neg b12]
              refine ⟨de032 a b c d e f,?_⟩
              change em032 (de032 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 2 ≤ a + c := by omega
              have : 1 ≤ e := by omega
              have : c + e ≤ a + d := by omega
              have : (a + c + d + e + (0)) % 2 = 0 := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em032,de032] <;> omega
        · rw [if_neg b8]
          by_cases b10 : c + e ≤ a + d
          · rw [if_pos b10]
            by_cases b12 : (e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de033 a b c d e f,?_⟩
              change em033 (de033 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 3 ≤ a + c := by omega
              have : 1 ≤ e := by omega
              have : c + e + 1 ≤ a + d := by omega
              have : (a + c + d + e + 1 + (0)) % 2 = 0 := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em033,de033] <;> omega
            · rw [if_neg b12]
              refine ⟨de032 a b c d e f,?_⟩
              change em032 (de032 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + e + 2 ≤ a + c := by omega
              have : 1 ≤ e := by omega
              have : c + e ≤ a + d := by omega
              have : (a + c + d + e + (0)) % 2 = 0 := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em032,de032] <;> omega
          · rw [if_neg b10]
            by_cases b12 : a + d ≤ c
            · rw [if_pos b12]
              refine ⟨de017 a b c d e f,?_⟩
              change em017 (de017 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + d ≤ c := by omega
              have : c + e ≤ b + d := by omega
              have : 1 ≤ e := by omega
              have : 1 ≤ a := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em017,de017] <;> omega
            · rw [if_neg b12]
              refine ⟨de026 a b c d e f,?_⟩
              change em026 (de026 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : c + e ≤ b + d := by omega
              have : a + d + 1 ≤ c + e := by omega
              have : d + 1 ≤ c := by omega
              have : c + 1 ≤ a + d := by omega
              have : d + f + 1 = a + c := by omega
              funext i; fin_cases i <;> simp [em026,de026] <;> omega
      · rw [if_neg b6]
        by_cases b8 : b + f ≤ a + e
        · rw [if_pos b8]
          by_cases b10 : (b + c + d + e + (0)) % 2 = 0
          · rw [if_pos b10]
            by_cases b12 : c + f ≤ a + d + 1
            · rw [if_pos b12]
              by_cases b14 : d + e + 2 = b + c
              · rw [if_pos b14]
                refine ⟨de043 a b c d e f,?_⟩
                change em043 (de043 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : d + f + 3 ≤ a + c := by omega
                have : 1 ≤ f := by omega
                have : c + f ≤ a + d + 1 := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                have : d + e + 2 = b + c := by omega
                funext i; fin_cases i <;> simp [em043,de043] <;> omega
              · rw [if_neg b14]
                refine ⟨de041 a b c d e f,?_⟩
                change em041 (de041 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : d + e + 4 ≤ b + c := by omega
                have : b + f + 1 ≤ a + e := by omega
                have : 1 ≤ f := by omega
                have : c + f ≤ a + d + 1 := by omega
                have : (b + c + d + e + (0)) % 2 = 0 := by omega
                have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em041,de041] <;> omega
            · rw [if_neg b12]
              refine ⟨de035 a b c d e f,?_⟩
              change em035 (de035 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : a + d + 3 ≤ c + f := by omega
              have : b + d + 2 ≤ c + e := by omega
              have : c ≤ a + d := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
              have : (b + c + d + e + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em035,de035] <;> omega
          · rw [if_neg b10]
            by_cases b12 : d + e + 1 = b + c
            · rw [if_pos b12]
              refine ⟨de044 a b c d e f,?_⟩
              change em044 (de044 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : d + f + 1 ≤ a + c := by omega
              have : 1 ≤ f := by omega
              have : c + f + 1 ≤ a + d := by omega
              have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
              have : d + e + 1 = b + c := by omega
              funext i; fin_cases i <;> simp [em044,de044] <;> omega
            · rw [if_neg b12]
              by_cases b14 : c + f ≤ a + d + 1
              · rw [if_pos b14]
                refine ⟨de038 a b c d e f,?_⟩
                change em038 (de038 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : d + e + 3 ≤ b + c := by omega
                have : b + f ≤ a + e := by omega
                have : 1 ≤ f := by omega
                have : c + f ≤ a + d + 1 := by omega
                have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
                have : (a + b + e + f + (0)) % 2 = 0 := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em038,de038] <;> omega
              · rw [if_neg b14]
                refine ⟨de037 a b c d e f,?_⟩
                change em037 (de037 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + 1 ≤ b := by omega
                have : e + f + 2 ≤ a + b := by omega
                have : a + d + 3 ≤ c + f := by omega
                have : b + d + 1 ≤ c + e := by omega
                have : c ≤ a + d := by omega
                have : (a + b + e + f + (0)) % 2 = 0 := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em037,de037] <;> omega
        · rw [if_neg b8]
          by_cases b10 : c + e ≤ b + d
          · rw [if_pos b10]
            by_cases b12 : f ≤ e
            · rw [if_pos b12]
              by_cases b14 : c + f ≤ a + d + 1
              · rw [if_pos b14]
                refine ⟨de025 a b c d e f,?_⟩
                change em025 (de025 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + e + 1 ≤ b + f := by omega
                have : f ≤ e := by omega
                have : d + f + 3 ≤ a + c := by omega
                have : 1 ≤ f := by omega
                have : c + f ≤ a + d + 1 := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em025,de025] <;> omega
              · rw [if_neg b14]
                refine ⟨de023 a b c d e f,?_⟩
                change em023 (de023 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : c + e ≤ b + d := by omega
                have : a + d + 2 ≤ c + e := by omega
                have : d + f + 3 ≤ a + c := by omega
                have : a + d + 3 ≤ c + f := by omega
                have : c ≤ a + d := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em023,de023] <;> omega
            · rw [if_neg b12]
              by_cases b14 : c + e ≤ a + d + 1
              · rw [if_pos b14]
                by_cases b16 : (e + f + (0)) % 2 = 0
                · rw [if_pos b16]
                  refine ⟨de031 a b c d e f,?_⟩
                  change em031 (de031 a b c d e f) = _
                  have : b + 1 ≤ c := by omega
                  have : a + 1 ≤ b := by omega
                  have : d + f + 3 ≤ a + c := by omega
                  have : e + 2 ≤ f := by omega
                  have : 1 ≤ e := by omega
                  have : c + e ≤ a + d + 1 := by omega
                  have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                  have : (e + f + (0)) % 2 = 0 := by omega
                  have : (a + c + d + e + 1 + (0)) % 2 = 0 := by omega
                  funext i; fin_cases i <;> simp [em031,de031] <;> omega
                · rw [if_neg b16]
                  refine ⟨de030 a b c d e f,?_⟩
                  change em030 (de030 a b c d e f) = _
                  have : b + 1 ≤ c := by omega
                  have : a + 1 ≤ b := by omega
                  have : d + f + 3 ≤ a + c := by omega
                  have : e + 1 ≤ f := by omega
                  have : 1 ≤ e := by omega
                  have : c + e ≤ a + d := by omega
                  have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                  have : (e + f + 1 + (0)) % 2 = 0 := by omega
                  have : (a + c + d + e + (0)) % 2 = 0 := by omega
                  funext i; fin_cases i <;> simp [em030,de030] <;> omega
              · rw [if_neg b14]
                refine ⟨de023 a b c d e f,?_⟩
                change em023 (de023 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : c + e ≤ b + d := by omega
                have : a + d + 2 ≤ c + e := by omega
                have : d + f + 3 ≤ a + c := by omega
                have : a + d + 3 ≤ c + f := by omega
                have : c ≤ a + d := by omega
                have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em023,de023] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (b + c + d + e + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de035 a b c d e f,?_⟩
              change em035 (de035 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : a + d + 3 ≤ c + f := by omega
              have : b + d + 2 ≤ c + e := by omega
              have : c ≤ a + d := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
              have : (b + c + d + e + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em035,de035] <;> omega
            · rw [if_neg b12]
              refine ⟨de037 a b c d e f,?_⟩
              change em037 (de037 a b c d e f) = _
              have : b + 1 ≤ c := by omega
              have : a + 1 ≤ b := by omega
              have : e + f + 2 ≤ a + b := by omega
              have : a + d + 3 ≤ c + f := by omega
              have : b + d + 1 ≤ c + e := by omega
              have : c ≤ a + d := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
              have : (b + c + d + e + 1 + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em037,de037] <;> omega
  · rw [if_neg b2]
    by_cases b4 : a + e ≤ b
    · rw [if_pos b4]
      by_cases b6 : a = 0
      · rw [if_pos b6]
        by_cases b8 : c ≤ d + e + f
        · rw [if_pos b8]
          by_cases b10 : d + f + 1 = c
          · rw [if_pos b10]
            refine ⟨de014 a b c d e f,?_⟩
            change em014 (de014 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : d + 2 ≤ c := by omega
            have : c + e ≤ b + d := by omega
            have : 1 ≤ e := by omega
            have : a = 0 := by omega
            have : d + f + 1 = c := by omega
            funext i; fin_cases i <;> simp [em014,de014] <;> omega
          · rw [if_neg b10]
            refine ⟨de010 a b c d e f,?_⟩
            change em010 (de010 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : 1 ≤ f := by omega
            have : d + f + 2 ≤ c := by omega
            have : e + f + 1 ≤ b := by omega
            have : c ≤ d + e + f := by omega
            have : a = 0 := by omega
            funext i; fin_cases i <;> simp [em010,de010] <;> omega
        · rw [if_neg b8]
          by_cases b10 : b + d ≤ c
          · rw [if_pos b10]
            refine ⟨de000 a b c d e f,?_⟩
            change em000 (de000 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : e + f + 1 ≤ b := by omega
            have : 1 ≤ f := by omega
            have : 1 ≤ e := by omega
            have : a = 0 := by omega
            funext i; fin_cases i <;> simp [em000,de000] <;> omega
          · rw [if_neg b10]
            refine ⟨de008 a b c d e f,?_⟩
            change em008 (de008 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : d + e + f + 1 ≤ c := by omega
            have : 1 ≤ f := by omega
            have : 1 ≤ e := by omega
            have : c + 1 ≤ b + d := by omega
            have : a = 0 := by omega
            funext i; fin_cases i <;> simp [em008,de008] <;> omega
      · rw [if_neg b6]
        by_cases b8 : b + d ≤ c
        · rw [if_pos b8]
          by_cases b10 : a + e + f ≤ b + 1
          · rw [if_pos b10]
            refine ⟨de001 a b c d e f,?_⟩
            change em001 (de001 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : a + e + f ≤ b + 1 := by omega
            have : 1 ≤ f := by omega
            have : 1 ≤ e := by omega
            have : 1 ≤ a := by omega
            funext i; fin_cases i <;> simp [em001,de001] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (a + b + e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de003 a b c d e f,?_⟩
              change em003 (de003 a b c d e f) = _
              have : b + d ≤ c := by omega
              have : 1 ≤ d := by omega
              have : a + e ≤ b := by omega
              have : 1 ≤ e := by omega
              have : e + f + 2 ≤ a + b := by omega
              have : b + 2 ≤ a + e + f := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em003,de003] <;> omega
            · rw [if_neg b12]
              refine ⟨de002 a b c d e f,?_⟩
              change em002 (de002 a b c d e f) = _
              have : b + d ≤ c := by omega
              have : 1 ≤ d := by omega
              have : a + e ≤ b := by omega
              have : 1 ≤ e := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : b + 3 ≤ a + e + f := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              funext i; fin_cases i <;> simp [em002,de002] <;> omega
        · rw [if_neg b8]
          by_cases b10 : a + d + f ≤ c
          · rw [if_pos b10]
            by_cases b12 : a + e + f ≤ b + 1
            · rw [if_pos b12]
              by_cases b14 : a + d + e + f ≤ c + 1
              · rw [if_pos b14]
                refine ⟨de009 a b c d e f,?_⟩
                change em009 (de009 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + d + e + f ≤ c + 1 := by omega
                have : 1 ≤ f := by omega
                have : 1 ≤ e := by omega
                have : c + 1 ≤ b + d := by omega
                have : 1 ≤ a := by omega
                funext i; fin_cases i <;> simp [em009,de009] <;> omega
              · rw [if_neg b14]
                refine ⟨de011 a b c d e f,?_⟩
                change em011 (de011 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : 1 ≤ f := by omega
                have : a + d + f ≤ c := by omega
                have : a + e + f ≤ b + 1 := by omega
                have : c + 2 ≤ a + d + e + f := by omega
                have : 1 ≤ a := by omega
                funext i; fin_cases i <;> simp [em011,de011] <;> omega
            · rw [if_neg b12]
              by_cases b14 : (a + b + e + f + (0)) % 2 = 0
              · rw [if_pos b14]
                refine ⟨de013 a b c d e f,?_⟩
                change em013 (de013 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + e ≤ b := by omega
                have : b + d + 1 ≤ c + e := by omega
                have : c + 1 ≤ b + d := by omega
                have : e + f + 2 ≤ a + b := by omega
                have : b + 2 ≤ a + e + f := by omega
                have : (a + b + e + f + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em013,de013] <;> omega
              · rw [if_neg b14]
                refine ⟨de012 a b c d e f,?_⟩
                change em012 (de012 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + e ≤ b := by omega
                have : b + d + 1 ≤ c + e := by omega
                have : c + 1 ≤ b + d := by omega
                have : e + f + 1 ≤ a + b := by omega
                have : b + 3 ≤ a + e + f := by omega
                have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em012,de012] <;> omega
          · rw [if_neg b10]
            by_cases b12 : c + e ≤ b + d
            · rw [if_pos b12]
              by_cases b14 : (a + c + d + f + (0)) % 2 = 0
              · rw [if_pos b14]
                refine ⟨de015 a b c d e f,?_⟩
                change em015 (de015 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + d + 1 ≤ c := by omega
                have : c + e ≤ b + d := by omega
                have : 1 ≤ e := by omega
                have : d + f + 2 ≤ a + c := by omega
                have : c + 2 ≤ a + d + f := by omega
                have : (a + c + d + f + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em015,de015] <;> omega
              · rw [if_neg b14]
                by_cases b16 : d + f + 1 = a + c
                · rw [if_pos b16]
                  refine ⟨de017 a b c d e f,?_⟩
                  change em017 (de017 a b c d e f) = _
                  have : b + 1 ≤ c := by omega
                  have : a + d ≤ c := by omega
                  have : c + e ≤ b + d := by omega
                  have : 1 ≤ e := by omega
                  have : 1 ≤ a := by omega
                  have : d + f + 1 = a + c := by omega
                  funext i; fin_cases i <;> simp [em017,de017] <;> omega
                · rw [if_neg b16]
                  refine ⟨de016 a b c d e f,?_⟩
                  change em016 (de016 a b c d e f) = _
                  have : b + 1 ≤ c := by omega
                  have : a + d + 1 ≤ c := by omega
                  have : c + e ≤ b + d := by omega
                  have : 1 ≤ e := by omega
                  have : d + f + 3 ≤ a + c := by omega
                  have : c + 1 ≤ a + d + f := by omega
                  have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
                  funext i; fin_cases i <;> simp [em016,de016] <;> omega
            · rw [if_neg b12]
              by_cases b14 : (a + b + e + f + (0)) % 2 = 0
              · rw [if_pos b14]
                refine ⟨de013 a b c d e f,?_⟩
                change em013 (de013 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + e ≤ b := by omega
                have : b + d + 1 ≤ c + e := by omega
                have : c + 1 ≤ b + d := by omega
                have : e + f + 2 ≤ a + b := by omega
                have : b + 2 ≤ a + e + f := by omega
                have : (a + b + e + f + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em013,de013] <;> omega
              · rw [if_neg b14]
                refine ⟨de012 a b c d e f,?_⟩
                change em012 (de012 a b c d e f) = _
                have : b + 1 ≤ c := by omega
                have : a + e ≤ b := by omega
                have : b + d + 1 ≤ c + e := by omega
                have : c + 1 ≤ b + d := by omega
                have : e + f + 1 ≤ a + b := by omega
                have : b + 3 ≤ a + e + f := by omega
                have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
                funext i; fin_cases i <;> simp [em012,de012] <;> omega
    · rw [if_neg b4]
      by_cases b6 : (f + (0)) % 2 = 0
      · rw [if_pos b6]
        by_cases b8 : (a + b + e + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : b + d ≤ c
          · rw [if_pos b10]
            refine ⟨de007 a b c d e f,?_⟩
            change em007 (de007 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em007,de007] <;> omega
          · rw [if_neg b10]
            refine ⟨de021 a b c d e f,?_⟩
            change em021 (de021 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + d + 1 ≤ c := by omega
            have : c + 1 ≤ b + d := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em021,de021] <;> omega
        · rw [if_neg b8]
          by_cases b10 : b + d ≤ c
          · rw [if_pos b10]
            refine ⟨de005 a b c d e f,?_⟩
            change em005 (de005 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 1 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em005,de005] <;> omega
          · rw [if_neg b10]
            refine ⟨de019 a b c d e f,?_⟩
            change em019 (de019 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + d + 1 ≤ c := by omega
            have : c + 1 ≤ b + d := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 1 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em019,de019] <;> omega
      · rw [if_neg b6]
        by_cases b8 : (a + b + e + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : b + d ≤ c
          · rw [if_pos b10]
            refine ⟨de004 a b c d e f,?_⟩
            change em004 (de004 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em004,de004] <;> omega
          · rw [if_neg b10]
            refine ⟨de018 a b c d e f,?_⟩
            change em018 (de018 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + d + 1 ≤ c := by omega
            have : c + 1 ≤ b + d := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em018,de018] <;> omega
        · rw [if_neg b8]
          by_cases b10 : b + d ≤ c
          · rw [if_pos b10]
            refine ⟨de006 a b c d e f,?_⟩
            change em006 (de006 a b c d e f) = _
            have : b + d ≤ c := by omega
            have : 1 ≤ d := by omega
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 1 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em006,de006] <;> omega
          · rw [if_neg b10]
            refine ⟨de020 a b c d e f,?_⟩
            change em020 (de020 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + d + 1 ≤ c := by omega
            have : c + 1 ≤ b + d := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 1 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            funext i; fin_cases i <;> simp [em020,de020] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover1 (a b c d e f : ℕ) (h : cell1 a b c d e f) : ∃ p : Args (charts (own1 a b c d e f)).ds, (charts (own1 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own1
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  by_cases b2 : (e + f + (0)) % 2 = 0
  · rw [if_pos b2]
    by_cases b4 : 2*c + f ≤ 2*d + e
    · rw [if_pos b4]
      by_cases b6 : d + e + 1 = a + c
      · rw [if_pos b6]
        refine ⟨de050 a b c d e f,?_⟩
        change em050 (de050 a b c d e f) = _
        have : a + 1 ≤ c := by omega
        have : d + f + 1 ≤ a + c := by omega
        have : 1 ≤ f := by omega
        have : c + f + 1 ≤ a + d := by omega
        have : (a + c + d + f + 1 + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        have : d + e + 1 = a + c := by omega
        funext i; fin_cases i <;> simp [em050,de050] <;> omega
      · rw [if_neg b6]
        refine ⟨de048 a b c d e f,?_⟩
        change em048 (de048 a b c d e f) = _
        have : a + 1 ≤ c := by omega
        have : f ≤ e := by omega
        have : d + e + 2 ≤ a + c := by omega
        have : 1 ≤ f := by omega
        have : 2*c + f ≤ 2*d + e := by omega
        have : (e + f + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        funext i; fin_cases i <;> simp [em048,de048] <;> omega
    · rw [if_neg b4]
      by_cases b6 : a + c + f ≤ 2*d + e + 1
      · rw [if_pos b6]
        refine ⟨de046 a b c d e f,?_⟩
        change em046 (de046 a b c d e f) = _
        have : a + c + f ≤ 2*d + e + 1 := by omega
        have : 2*d + e + 2 ≤ 2*c + f := by omega
        have : f ≤ e := by omega
        have : e + f + 2 ≤ 2*a := by omega
        have : 1 ≤ f := by omega
        have : (e + f + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        funext i; fin_cases i <;> simp [em046,de046] <;> omega
      · rw [if_neg b6]
        by_cases b8 : (a + c + (0)) % 2 = 0
        · rw [if_pos b8]
          refine ⟨de054 a b c d e f,?_⟩
          change em054 (de054 a b c d e f) = _
          have : a + 2 ≤ c := by omega
          have : f ≤ e := by omega
          have : e + f + 2 ≤ 2*a := by omega
          have : a + c ≤ 2*d + e := by omega
          have : 2*d + e + 2 ≤ a + c + f := by omega
          have : (a + c + (0)) % 2 = 0 := by omega
          have : (e + f + (0)) % 2 = 0 := by omega
          have : (a + c + e + f + (0)) % 2 = 0 := by omega
          have : b = a := by omega
          funext i; fin_cases i <;> simp [em054,de054] <;> omega
        · rw [if_neg b8]
          refine ⟨de052 a b c d e f,?_⟩
          change em052 (de052 a b c d e f) = _
          have : a + 1 ≤ c := by omega
          have : f ≤ e := by omega
          have : e + f + 2 ≤ 2*a := by omega
          have : a + c ≤ 2*d + e := by omega
          have : 2*d + e + 3 ≤ a + c + f := by omega
          have : (a + c + 1 + (0)) % 2 = 0 := by omega
          have : (e + f + (0)) % 2 = 0 := by omega
          have : (a + c + e + f + 1 + (0)) % 2 = 0 := by omega
          have : b = a := by omega
          funext i; fin_cases i <;> simp [em052,de052] <;> omega
  · rw [if_neg b2]
    by_cases b4 : a + c + f ≤ 2*d + e + 1
    · rw [if_pos b4]
      by_cases b6 : d + e + 1 = a + c
      · rw [if_pos b6]
        refine ⟨de051 a b c d e f,?_⟩
        change em051 (de051 a b c d e f) = _
        have : a + 1 ≤ c := by omega
        have : d + f + 2 ≤ a + c := by omega
        have : 1 ≤ f := by omega
        have : c + f ≤ a + d := by omega
        have : (a + c + d + f + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        have : d + e + 1 = a + c := by omega
        funext i; fin_cases i <;> simp [em051,de051] <;> omega
      · rw [if_neg b6]
        by_cases b8 : 2*c + f ≤ 2*d + e + 1
        · rw [if_pos b8]
          refine ⟨de049 a b c d e f,?_⟩
          change em049 (de049 a b c d e f) = _
          have : a + 1 ≤ c := by omega
          have : f + 1 ≤ e := by omega
          have : d + e + 2 ≤ a + c := by omega
          have : 1 ≤ f := by omega
          have : 2*c + f ≤ 2*d + e + 1 := by omega
          have : (e + f + 1 + (0)) % 2 = 0 := by omega
          have : b = a := by omega
          funext i; fin_cases i <;> simp [em049,de049] <;> omega
        · rw [if_neg b8]
          refine ⟨de047 a b c d e f,?_⟩
          change em047 (de047 a b c d e f) = _
          have : a + c + f ≤ 2*d + e + 1 := by omega
          have : 2*d + e + 3 ≤ 2*c + f := by omega
          have : f + 1 ≤ e := by omega
          have : e + f + 1 ≤ 2*a := by omega
          have : 1 ≤ f := by omega
          have : (e + f + 1 + (0)) % 2 = 0 := by omega
          have : b = a := by omega
          funext i; fin_cases i <;> simp [em047,de047] <;> omega
    · rw [if_neg b4]
      by_cases b6 : (a + c + (0)) % 2 = 0
      · rw [if_pos b6]
        refine ⟨de055 a b c d e f,?_⟩
        change em055 (de055 a b c d e f) = _
        have : a + 2 ≤ c := by omega
        have : f + 1 ≤ e := by omega
        have : e + f + 1 ≤ 2*a := by omega
        have : a + c ≤ 2*d + e := by omega
        have : 2*d + e + 3 ≤ a + c + f := by omega
        have : (a + c + (0)) % 2 = 0 := by omega
        have : (e + f + 1 + (0)) % 2 = 0 := by omega
        have : (a + c + e + f + 1 + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        funext i; fin_cases i <;> simp [em055,de055] <;> omega
      · rw [if_neg b6]
        refine ⟨de053 a b c d e f,?_⟩
        change em053 (de053 a b c d e f) = _
        have : a + 1 ≤ c := by omega
        have : f + 1 ≤ e := by omega
        have : e + f + 1 ≤ 2*a := by omega
        have : a + c ≤ 2*d + e := by omega
        have : 2*d + e + 2 ≤ a + c + f := by omega
        have : (a + c + 1 + (0)) % 2 = 0 := by omega
        have : (e + f + 1 + (0)) % 2 = 0 := by omega
        have : (a + c + e + f + (0)) % 2 = 0 := by omega
        have : b = a := by omega
        funext i; fin_cases i <;> simp [em053,de053] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover2 (a b c d e f : ℕ) (h : cell2 a b c d e f) : ∃ p : Args (charts (own2 a b c d e f)).ds, (charts (own2 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own2
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  by_cases b2 : d = b
  · rw [if_pos b2]
    refine ⟨de057 a b c d e f,?_⟩
    change em057 (de057 a b c d e f) = _
    have : a ≤ b := by omega
    have : c + f + 1 ≤ a + b := by omega
    have : 1 ≤ f := by omega
    have : b + 1 ≤ c := by omega
    have : d = b := by omega
    have : e = c := by omega
    funext i; fin_cases i <;> simp [em057,de057] <;> omega
  · rw [if_neg b2]
    refine ⟨de056 a b c d e f,?_⟩
    change em056 (de056 a b c d e f) = _
    have : b + 1 ≤ d := by omega
    have : a ≤ b := by omega
    have : c + f + 1 ≤ a + d := by omega
    have : 1 ≤ f := by omega
    have : d ≤ c := by omega
    have : d + e = b + c := by omega
    funext i; fin_cases i <;> simp [em056,de056] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover3 (a b c d e f : ℕ) (h : cell3 a b c d e f) : ∃ p : Args (charts (own3 a b c d e f)).ds, (charts (own3 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own3
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  by_cases b2 : f = b
  · rw [if_pos b2]
    refine ⟨de059 a b c d e f,?_⟩
    change em059 (de059 a b c d e f) = _
    have : b + d + 1 ≤ a + c := by omega
    have : b + 1 ≤ d := by omega
    have : a + 1 ≤ b := by omega
    have : 1 ≤ a := by omega
    have : e = 0 := by omega
    have : f = b := by omega
    funext i; fin_cases i <;> simp [em059,de059] <;> omega
  · rw [if_neg b2]
    refine ⟨de058 a b c d e f,?_⟩
    change em058 (de058 a b c d e f) = _
    have : d + f + 1 ≤ a + c := by omega
    have : b + 1 ≤ d := by omega
    have : f + 1 ≤ b := by omega
    have : a + 1 ≤ f := by omega
    have : 0 ≤ a := by omega
    have : e = 0 := by omega
    funext i; fin_cases i <;> simp [em058,de058] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover4 (a b c d e f : ℕ) (h : cell4 a b c d e f) : ∃ p : Args (charts (own4 a b c d e f)).ds, (charts (own4 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own4
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  by_cases b2 : a + 3 ≤ d
  · rw [if_pos b2]
    by_cases b4 : b + d ≤ a + c + 1
    · rw [if_pos b4]
      by_cases b6 : b = a + 1
      · rw [if_pos b6]
        refine ⟨de063 a b c d e f,?_⟩
        change em063 (de063 a b c d e f) = _
        have : a + 3 ≤ d := by omega
        have : c + e ≤ a + d := by omega
        have : 1 ≤ e := by omega
        have : d ≤ c := by omega
        have : b = a + 1 := by omega
        have : d + f = a + c := by omega
        funext i; fin_cases i <;> simp [em063,de063] <;> omega
      · rw [if_neg b6]
        refine ⟨de062 a b c d e f,?_⟩
        change em062 (de062 a b c d e f) = _
        have : a + 3 ≤ d := by omega
        have : a + 2 ≤ b := by omega
        have : c + e + 1 ≤ b + d := by omega
        have : 1 ≤ e := by omega
        have : b + d ≤ a + c + 1 := by omega
        have : d + f = a + c := by omega
        funext i; fin_cases i <;> simp [em062,de062] <;> omega
    · rw [if_neg b4]
      by_cases b6 : b + d ≤ a + c + e
      · rw [if_pos b6]
        refine ⟨de061 a b c d e f,?_⟩
        change em061 (de061 a b c d e f) = _
        have : b + 1 ≤ c := by omega
        have : d ≤ c := by omega
        have : a + c + 2 ≤ b + d := by omega
        have : c + e + 1 ≤ b + d := by omega
        have : b + d ≤ a + c + e := by omega
        have : d + f = a + c := by omega
        funext i; fin_cases i <;> simp [em061,de061] <;> omega
      · rw [if_neg b6]
        refine ⟨de060 a b c d e f,?_⟩
        change em060 (de060 a b c d e f) = _
        have : b + 1 ≤ c := by omega
        have : d ≤ c := by omega
        have : a + c + e + 1 ≤ b + d := by omega
        have : 1 ≤ e := by omega
        have : 0 ≤ a := by omega
        have : d + f = a + c := by omega
        funext i; fin_cases i <;> simp [em060,de060] <;> omega
  · rw [if_neg b2]
    by_cases b4 : d = a
    · rw [if_pos b4]
      refine ⟨de065 a b c d e f,?_⟩
      change em065 (de065 a b c d e f) = _
      have : a + 1 ≤ b := by omega
      have : c + e + 1 ≤ a + b := by omega
      have : 1 ≤ e := by omega
      have : b + 1 ≤ c := by omega
      have : d = a := by omega
      have : f = c := by omega
      funext i; fin_cases i <;> simp [em065,de065] <;> omega
    · rw [if_neg b4]
      by_cases b6 : d = a + 1
      · rw [if_pos b6]
        refine ⟨de066 a b c d e f,?_⟩
        change em066 (de066 a b c d e f) = _
        have : a + 1 ≤ b := by omega
        have : c + e ≤ a + b := by omega
        have : 1 ≤ e := by omega
        have : b + 1 ≤ c := by omega
        have : d = a + 1 := by omega
        have : f + 1 = c := by omega
        funext i; fin_cases i <;> simp [em066,de066] <;> omega
      · rw [if_neg b6]
        refine ⟨de064 a b c d e f,?_⟩
        change em064 (de064 a b c d e f) = _
        have : a + 1 ≤ b := by omega
        have : c + e ≤ a + b + 1 := by omega
        have : 1 ≤ e := by omega
        have : b + 1 ≤ c := by omega
        have : d = a + 2 := by omega
        have : f + 2 = c := by omega
        funext i; fin_cases i <;> simp [em064,de064] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover5 (a b c d e f : ℕ) (h : cell5 a b c d e f) : ∃ p : Args (charts (own5 a b c d e f)).ds, (charts (own5 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own5
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  by_cases b2 : 3 ≤ d
  · rw [if_pos b2]
    by_cases b4 : a + d ≤ b + 1
    · rw [if_pos b4]
      by_cases b6 : a + e ≤ b + 2
      · rw [if_pos b6]
        by_cases b8 : 3 ≤ a
        · rw [if_pos b8]
          by_cases b10 : a + e + f ≤ b + 3
          · rw [if_pos b10]
            refine ⟨de069 a b c d e f,?_⟩
            change em069 (de069 a b c d e f) = _
            have : a + e + f ≤ b + 3 := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : 3 ≤ d := by omega
            have : 3 ≤ a := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em069,de069] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (a + b + e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de074 a b c d e f,?_⟩
              change em074 (de074 a b c d e f) = _
              have : a + e ≤ b + 2 := by omega
              have : d + 1 ≤ e := by omega
              have : 3 ≤ d := by omega
              have : e + f + 2 ≤ a + b := by omega
              have : b + 4 ≤ a + e + f := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em074,de074] <;> omega
            · rw [if_neg b12]
              refine ⟨de073 a b c d e f,?_⟩
              change em073 (de073 a b c d e f) = _
              have : a + e ≤ b + 2 := by omega
              have : d + 1 ≤ e := by omega
              have : 3 ≤ d := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : b + 5 ≤ a + e + f := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em073,de073] <;> omega
        · rw [if_neg b8]
          by_cases b10 : a = 0
          · rw [if_pos b10]
            refine ⟨de067 a b c d e f,?_⟩
            change em067 (de067 a b c d e f) = _
            have : e + f + 1 ≤ b := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : a = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em067,de067] <;> omega
          · rw [if_neg b10]
            by_cases b12 : a = 1
            · rw [if_pos b12]
              refine ⟨de068 a b c d e f,?_⟩
              change em068 (de068 a b c d e f) = _
              have : e + f ≤ b := by omega
              have : 1 ≤ f := by omega
              have : d + 1 ≤ e := by omega
              have : 1 ≤ d := by omega
              have : a = 1 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em068,de068] <;> omega
            · rw [if_neg b12]
              refine ⟨de070 a b c d e f,?_⟩
              change em070 (de070 a b c d e f) = _
              have : e + f ≤ b + 1 := by omega
              have : 1 ≤ f := by omega
              have : d + 1 ≤ e := by omega
              have : 2 ≤ d := by omega
              have : a = 2 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em070,de070] <;> omega
      · rw [if_neg b6]
        by_cases b8 : (f + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de082 a b c d e f,?_⟩
            change em082 (de082 a b c d e f) = _
            have : a + d ≤ b + 1 := by omega
            have : 3 ≤ d := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 4 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em082,de082] <;> omega
          · rw [if_neg b10]
            refine ⟨de080 a b c d e f,?_⟩
            change em080 (de080 a b c d e f) = _
            have : a + d ≤ b + 1 := by omega
            have : 3 ≤ d := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em080,de080] <;> omega
        · rw [if_neg b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de079 a b c d e f,?_⟩
            change em079 (de079 a b c d e f) = _
            have : a + d ≤ b + 1 := by omega
            have : 3 ≤ d := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 4 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em079,de079] <;> omega
          · rw [if_neg b10]
            refine ⟨de081 a b c d e f,?_⟩
            change em081 (de081 a b c d e f) = _
            have : a + d ≤ b + 1 := by omega
            have : 3 ≤ d := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em081,de081] <;> omega
    · rw [if_neg b4]
      by_cases b6 : (d + e + (0)) % 2 = 0
      · rw [if_pos b6]
        by_cases b8 : d + e + f ≤ 2*b
        · rw [if_pos b8]
          by_cases b10 : (f + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de092 a b c d e f,?_⟩
            change em092 (de092 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : d + e + f ≤ 2*b := by omega
            have : 2 ≤ f := by omega
            have : d + 2 ≤ e := by omega
            have : b + 2 ≤ a + d := by omega
            have : (d + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (d + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em092,de092] <;> omega
          · rw [if_neg b10]
            refine ⟨de093 a b c d e f,?_⟩
            change em093 (de093 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : d + e + f + 1 ≤ 2*b := by omega
            have : 1 ≤ f := by omega
            have : d + 2 ≤ e := by omega
            have : b + 2 ≤ a + d := by omega
            have : (d + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (d + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em093,de093] <;> omega
        · rw [if_neg b8]
          refine ⟨de096 a b c d e f,?_⟩
          change em096 (de096 a b c d e f) = _
          have : a + 1 ≤ b := by omega
          have : d + e + 2 ≤ 2*b := by omega
          have : d + 2 ≤ e := by omega
          have : e + f + 1 ≤ a + b := by omega
          have : 2*b + 1 ≤ d + e + f := by omega
          have : (d + e + (0)) % 2 = 0 := by omega
          have : c = b := by omega
          funext i; fin_cases i <;> simp [em096,de096] <;> omega
      · rw [if_neg b6]
        by_cases b8 : d + e + f ≤ 2*b
        · rw [if_pos b8]
          by_cases b10 : (f + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de094 a b c d e f,?_⟩
            change em094 (de094 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : d + e + f + 1 ≤ 2*b := by omega
            have : 2 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : b + 2 ≤ a + d := by omega
            have : (d + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (d + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em094,de094] <;> omega
          · rw [if_neg b10]
            refine ⟨de091 a b c d e f,?_⟩
            change em091 (de091 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : d + e + f ≤ 2*b := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : b + 2 ≤ a + d := by omega
            have : (d + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (d + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em091,de091] <;> omega
        · rw [if_neg b8]
          refine ⟨de095 a b c d e f,?_⟩
          change em095 (de095 a b c d e f) = _
          have : a + 1 ≤ b := by omega
          have : d + e + 1 ≤ 2*b := by omega
          have : d + 1 ≤ e := by omega
          have : e + f + 1 ≤ a + b := by omega
          have : 2*b + 1 ≤ d + e + f := by omega
          have : (d + e + 1 + (0)) % 2 = 0 := by omega
          have : c = b := by omega
          funext i; fin_cases i <;> simp [em095,de095] <;> omega
  · rw [if_neg b2]
    by_cases b4 : d = 1
    · rw [if_pos b4]
      by_cases b6 : a + e ≤ b + 1
      · rw [if_pos b6]
        by_cases b8 : 2 ≤ a
        · rw [if_pos b8]
          by_cases b10 : a + e + f ≤ b + 2
          · rw [if_pos b10]
            refine ⟨de071 a b c d e f,?_⟩
            change em071 (de071 a b c d e f) = _
            have : a + e + f ≤ b + 2 := by omega
            have : 1 ≤ f := by omega
            have : 2 ≤ e := by omega
            have : 2 ≤ a := by omega
            have : c = b := by omega
            have : d = 1 := by omega
            funext i; fin_cases i <;> simp [em071,de071] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (a + b + e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de078 a b c d e f,?_⟩
              change em078 (de078 a b c d e f) = _
              have : a + e ≤ b + 1 := by omega
              have : 2 ≤ e := by omega
              have : e + f + 2 ≤ a + b := by omega
              have : b + 4 ≤ a + e + f := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              have : d = 1 := by omega
              funext i; fin_cases i <;> simp [em078,de078] <;> omega
            · rw [if_neg b12]
              refine ⟨de075 a b c d e f,?_⟩
              change em075 (de075 a b c d e f) = _
              have : a + e ≤ b + 1 := by omega
              have : 2 ≤ e := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : b + 3 ≤ a + e + f := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              have : d = 1 := by omega
              funext i; fin_cases i <;> simp [em075,de075] <;> omega
        · rw [if_neg b8]
          by_cases b10 : a = 0
          · rw [if_pos b10]
            refine ⟨de067 a b c d e f,?_⟩
            change em067 (de067 a b c d e f) = _
            have : e + f + 1 ≤ b := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : a = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em067,de067] <;> omega
          · rw [if_neg b10]
            refine ⟨de068 a b c d e f,?_⟩
            change em068 (de068 a b c d e f) = _
            have : e + f ≤ b := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : a = 1 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em068,de068] <;> omega
      · rw [if_neg b6]
        by_cases b8 : (f + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de089 a b c d e f,?_⟩
            change em089 (de089 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 1 := by omega
            funext i; fin_cases i <;> simp [em089,de089] <;> omega
          · rw [if_neg b10]
            refine ⟨de086 a b c d e f,?_⟩
            change em086 (de086 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 1 := by omega
            funext i; fin_cases i <;> simp [em086,de086] <;> omega
        · rw [if_neg b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de083 a b c d e f,?_⟩
            change em083 (de083 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 2 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 1 := by omega
            funext i; fin_cases i <;> simp [em083,de083] <;> omega
          · rw [if_neg b10]
            refine ⟨de088 a b c d e f,?_⟩
            change em088 (de088 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 1 := by omega
            funext i; fin_cases i <;> simp [em088,de088] <;> omega
    · rw [if_neg b4]
      by_cases b6 : a + e ≤ b + 2
      · rw [if_pos b6]
        by_cases b8 : 3 ≤ a
        · rw [if_pos b8]
          by_cases b10 : a + e + f ≤ b + 3
          · rw [if_pos b10]
            refine ⟨de072 a b c d e f,?_⟩
            change em072 (de072 a b c d e f) = _
            have : a + e + f ≤ b + 3 := by omega
            have : 1 ≤ f := by omega
            have : 3 ≤ e := by omega
            have : 3 ≤ a := by omega
            have : c = b := by omega
            have : d = 2 := by omega
            funext i; fin_cases i <;> simp [em072,de072] <;> omega
          · rw [if_neg b10]
            by_cases b12 : (a + b + e + f + (0)) % 2 = 0
            · rw [if_pos b12]
              refine ⟨de077 a b c d e f,?_⟩
              change em077 (de077 a b c d e f) = _
              have : a + e ≤ b + 2 := by omega
              have : 3 ≤ e := by omega
              have : e + f + 2 ≤ a + b := by omega
              have : b + 4 ≤ a + e + f := by omega
              have : (a + b + e + f + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              have : d = 2 := by omega
              funext i; fin_cases i <;> simp [em077,de077] <;> omega
            · rw [if_neg b12]
              refine ⟨de076 a b c d e f,?_⟩
              change em076 (de076 a b c d e f) = _
              have : a + e ≤ b + 2 := by omega
              have : 3 ≤ e := by omega
              have : e + f + 1 ≤ a + b := by omega
              have : b + 5 ≤ a + e + f := by omega
              have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
              have : c = b := by omega
              have : d = 2 := by omega
              funext i; fin_cases i <;> simp [em076,de076] <;> omega
        · rw [if_neg b8]
          by_cases b10 : a = 0
          · rw [if_pos b10]
            refine ⟨de067 a b c d e f,?_⟩
            change em067 (de067 a b c d e f) = _
            have : e + f + 1 ≤ b := by omega
            have : 1 ≤ f := by omega
            have : d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : a = 0 := by omega
            have : c = b := by omega
            funext i; fin_cases i <;> simp [em067,de067] <;> omega
          · rw [if_neg b10]
            by_cases b12 : a = 1
            · rw [if_pos b12]
              refine ⟨de068 a b c d e f,?_⟩
              change em068 (de068 a b c d e f) = _
              have : e + f ≤ b := by omega
              have : 1 ≤ f := by omega
              have : d + 1 ≤ e := by omega
              have : 1 ≤ d := by omega
              have : a = 1 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em068,de068] <;> omega
            · rw [if_neg b12]
              refine ⟨de070 a b c d e f,?_⟩
              change em070 (de070 a b c d e f) = _
              have : e + f ≤ b + 1 := by omega
              have : 1 ≤ f := by omega
              have : d + 1 ≤ e := by omega
              have : 2 ≤ d := by omega
              have : a = 2 := by omega
              have : c = b := by omega
              funext i; fin_cases i <;> simp [em070,de070] <;> omega
      · rw [if_neg b6]
        by_cases b8 : (f + (0)) % 2 = 0
        · rw [if_pos b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de090 a b c d e f,?_⟩
            change em090 (de090 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 4 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 2 := by omega
            funext i; fin_cases i <;> simp [em090,de090] <;> omega
          · rw [if_neg b10]
            refine ⟨de085 a b c d e f,?_⟩
            change em085 (de085 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 2 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 2 := by omega
            funext i; fin_cases i <;> simp [em085,de085] <;> omega
        · rw [if_neg b8]
          by_cases b10 : (a + b + e + (0)) % 2 = 0
          · rw [if_pos b10]
            refine ⟨de084 a b c d e f,?_⟩
            change em084 (de084 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 1 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 4 ≤ a + e := by omega
            have : (a + b + e + f + 1 + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 2 := by omega
            funext i; fin_cases i <;> simp [em084,de084] <;> omega
          · rw [if_neg b10]
            refine ⟨de087 a b c d e f,?_⟩
            change em087 (de087 a b c d e f) = _
            have : a + 1 ≤ b := by omega
            have : e + f + 2 ≤ a + b := by omega
            have : 1 ≤ f := by omega
            have : b + 3 ≤ a + e := by omega
            have : (a + b + e + f + (0)) % 2 = 0 := by omega
            have : (f + 1 + (0)) % 2 = 0 := by omega
            have : (a + b + e + 1 + (0)) % 2 = 0 := by omega
            have : c = b := by omega
            have : d = 2 := by omega
            funext i; fin_cases i <;> simp [em087,de087] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover6 (a b c d e f : ℕ) (h : cell6 a b c d e f) : ∃ p : Args (charts (own6 a b c d e f)).ds, (charts (own6 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own6
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  by_cases b2 : c = b
  · rw [if_pos b2]
    by_cases b4 : e = a
    · rw [if_pos b4]
      by_cases b6 : b + d = c + 1
      · rw [if_pos b6]
        refine ⟨de102 a b c d e f,?_⟩
        change em102 (de102 a b c d e f) = _
        have : b ≤ c := by omega
        have : a + 1 ≤ b := by omega
        have : 1 ≤ a := by omega
        have : b + d = c + 1 := by omega
        have : e = a := by omega
        have : f = b := by omega
        funext i; fin_cases i <;> simp [em102,de102] <;> omega
      · rw [if_neg b6]
        refine ⟨de103 a b c d e f,?_⟩
        change em103 (de103 a b c d e f) = _
        have : b ≤ c := by omega
        have : a + 1 ≤ b := by omega
        have : b + d ≤ a + c := by omega
        have : c + 2 ≤ b + d := by omega
        have : e = a := by omega
        have : f = b := by omega
        funext i; fin_cases i <;> simp [em103,de103] <;> omega
    · rw [if_neg b4]
      by_cases b6 : f = a
      · rw [if_pos b6]
        by_cases b8 : e = a + 1
        · rw [if_pos b8]
          refine ⟨de108 a b c d e f,?_⟩
          change em108 (de108 a b c d e f) = _
          have : d ≤ a := by omega
          have : 1 ≤ d := by omega
          have : b = a + 1 := by omega
          have : c = a + 1 := by omega
          have : e = a + 1 := by omega
          have : f = a := by omega
          funext i; fin_cases i <;> simp [em108,de108] <;> omega
        · rw [if_neg b8]
          by_cases b10 : b ≤ a + d
          · rw [if_pos b10]
            refine ⟨de107 a b c d e f,?_⟩
            change em107 (de107 a b c d e f) = _
            have : a + 2 ≤ b := by omega
            have : d + 1 ≤ b := by omega
            have : b ≤ a + d := by omega
            have : c = b := by omega
            have : e = b := by omega
            have : f = a := by omega
            funext i; fin_cases i <;> simp [em107,de107] <;> omega
          · rw [if_neg b10]
            refine ⟨de105 a b c d e f,?_⟩
            change em105 (de105 a b c d e f) = _
            have : e ≤ b := by omega
            have : a + d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : 0 ≤ a := by omega
            have : c = b := by omega
            have : e + f = a + b := by omega
            funext i; fin_cases i <;> simp [em105,de105] <;> omega
      · rw [if_neg b6]
        by_cases b8 : e = a + d
        · rw [if_pos b8]
          refine ⟨de106 a b c d e f,?_⟩
          change em106 (de106 a b c d e f) = _
          have : a + d + 1 ≤ b := by omega
          have : 1 ≤ d := by omega
          have : 0 ≤ a := by omega
          have : c = b := by omega
          have : e = a + d := by omega
          have : d + f = b := by omega
          funext i; fin_cases i <;> simp [em106,de106] <;> omega
        · rw [if_neg b8]
          by_cases b10 : a + d + 1 ≤ e
          · rw [if_pos b10]
            refine ⟨de105 a b c d e f,?_⟩
            change em105 (de105 a b c d e f) = _
            have : e ≤ b := by omega
            have : a + d + 1 ≤ e := by omega
            have : 1 ≤ d := by omega
            have : 0 ≤ a := by omega
            have : c = b := by omega
            have : e + f = a + b := by omega
            funext i; fin_cases i <;> simp [em105,de105] <;> omega
          · rw [if_neg b10]
            refine ⟨de101 a b c d e f,?_⟩
            change em101 (de101 a b c d e f) = _
            have : b ≤ c := by omega
            have : e + 1 ≤ b := by omega
            have : a + 1 ≤ e := by omega
            have : b + d ≤ c + e := by omega
            have : c + e + 1 ≤ a + b + d := by omega
            have : e + f = a + b := by omega
            funext i; fin_cases i <;> simp [em101,de101] <;> omega
  · rw [if_neg b2]
    by_cases b4 : e = a
    · rw [if_pos b4]
      by_cases b6 : b + d ≤ c
      · rw [if_pos b6]
        refine ⟨de098 a b c d e f,?_⟩
        change em098 (de098 a b c d e f) = _
        have : b + d ≤ c := by omega
        have : 1 ≤ d := by omega
        have : a + 1 ≤ b := by omega
        have : 1 ≤ a := by omega
        have : e = a := by omega
        have : f = b := by omega
        funext i; fin_cases i <;> simp [em098,de098] <;> omega
      · rw [if_neg b6]
        by_cases b8 : b + d = c + 1
        · rw [if_pos b8]
          refine ⟨de102 a b c d e f,?_⟩
          change em102 (de102 a b c d e f) = _
          have : b ≤ c := by omega
          have : a + 1 ≤ b := by omega
          have : 1 ≤ a := by omega
          have : b + d = c + 1 := by omega
          have : e = a := by omega
          have : f = b := by omega
          funext i; fin_cases i <;> simp [em102,de102] <;> omega
        · rw [if_neg b8]
          refine ⟨de103 a b c d e f,?_⟩
          change em103 (de103 a b c d e f) = _
          have : b ≤ c := by omega
          have : a + 1 ≤ b := by omega
          have : b + d ≤ a + c := by omega
          have : c + 2 ≤ b + d := by omega
          have : e = a := by omega
          have : f = b := by omega
          funext i; fin_cases i <;> simp [em103,de103] <;> omega
    · rw [if_neg b4]
      by_cases b6 : a + b + d + 1 ≤ c + e
      · rw [if_pos b6]
        by_cases b8 : b + d ≤ c
        · rw [if_pos b8]
          refine ⟨de097 a b c d e f,?_⟩
          change em097 (de097 a b c d e f) = _
          have : b + d ≤ c := by omega
          have : 1 ≤ d := by omega
          have : e ≤ b := by omega
          have : a + 1 ≤ e := by omega
          have : 0 ≤ a := by omega
          have : e + f = a + b := by omega
          funext i; fin_cases i <;> simp [em097,de097] <;> omega
        · rw [if_neg b8]
          refine ⟨de099 a b c d e f,?_⟩
          change em099 (de099 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : e ≤ b := by omega
          have : a + b + d + 1 ≤ c + e := by omega
          have : c + 1 ≤ b + d := by omega
          have : 0 ≤ a := by omega
          have : e + f = a + b := by omega
          funext i; fin_cases i <;> simp [em099,de099] <;> omega
      · rw [if_neg b6]
        by_cases b8 : f = a
        · rw [if_pos b8]
          refine ⟨de104 a b c d e f,?_⟩
          change em104 (de104 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : a + 1 ≤ b := by omega
          have : d + 1 ≤ c := by omega
          have : c ≤ a + d := by omega
          have : e = b := by omega
          have : f = a := by omega
          funext i; fin_cases i <;> simp [em104,de104] <;> omega
        · rw [if_neg b8]
          by_cases b10 : d + f = c
          · rw [if_pos b10]
            refine ⟨de100 a b c d e f,?_⟩
            change em100 (de100 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : a + d + 1 ≤ c := by omega
            have : c + 1 ≤ b + d := by omega
            have : 0 ≤ a := by omega
            have : c + e = a + b + d := by omega
            have : d + f = c := by omega
            funext i; fin_cases i <;> simp [em100,de100] <;> omega
          · rw [if_neg b10]
            refine ⟨de101 a b c d e f,?_⟩
            change em101 (de101 a b c d e f) = _
            have : b ≤ c := by omega
            have : e + 1 ≤ b := by omega
            have : a + 1 ≤ e := by omega
            have : b + d ≤ c + e := by omega
            have : c + e + 1 ≤ a + b + d := by omega
            have : e + f = a + b := by omega
            funext i; fin_cases i <;> simp [em101,de101] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover7 (a b c d e f : ℕ) (h : cell7 a b c d e f) : ∃ p : Args (charts (own7 a b c d e f)).ds, (charts (own7 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own7
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  by_cases b2 : a + c ≤ d + e
  · rw [if_pos b2]
    by_cases b4 : e = b
    · rw [if_pos b4]
      by_cases b6 : b + d ≤ a + c
      · rw [if_pos b6]
        refine ⟨de111 a b c d e f,?_⟩
        change em111 (de111 a b c d e f) = _
        have : b + d ≤ a + c := by omega
        have : a + 1 ≤ d := by omega
        have : a + 1 ≤ b := by omega
        have : 1 ≤ a := by omega
        have : e = b := by omega
        have : f = 0 := by omega
        funext i; fin_cases i <;> simp [em111,de111] <;> omega
      · rw [if_neg b6]
        refine ⟨de116 a b c d e f,?_⟩
        change em116 (de116 a b c d e f) = _
        have : b + 1 ≤ c := by omega
        have : d + 1 ≤ c := by omega
        have : a + c + 1 ≤ b + d := by omega
        have : 1 ≤ a := by omega
        have : e = b := by omega
        have : f = 0 := by omega
        funext i; fin_cases i <;> simp [em116,de116] <;> omega
    · rw [if_neg b4]
      by_cases b6 : d = c
      · rw [if_pos b6]
        by_cases b8 : e = a
        · rw [if_pos b8]
          refine ⟨de119 a b c d e f,?_⟩
          change em119 (de119 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : a + 1 ≤ b := by omega
          have : 1 ≤ a := by omega
          have : d = c := by omega
          have : e = a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em119,de119] <;> omega
        · rw [if_neg b8]
          refine ⟨de118 a b c d e f,?_⟩
          change em118 (de118 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : e + 1 ≤ b := by omega
          have : a + 1 ≤ e := by omega
          have : 1 ≤ a := by omega
          have : d = c := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em118,de118] <;> omega
      · rw [if_neg b6]
        by_cases b8 : d + 1 = c
        · rw [if_pos b8]
          refine ⟨de117 a b c d e f,?_⟩
          change em117 (de117 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : e + 1 ≤ b := by omega
          have : a + 1 ≤ e := by omega
          have : 0 ≤ a := by omega
          have : d + 1 = c := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em117,de117] <;> omega
        · rw [if_neg b8]
          refine ⟨de115 a b c d e f,?_⟩
          change em115 (de115 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : d + 2 ≤ c := by omega
          have : e + 1 ≤ b := by omega
          have : a + c ≤ d + e := by omega
          have : 0 ≤ a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em115,de115] <;> omega
  · rw [if_neg b2]
    by_cases b4 : e = a
    · rw [if_pos b4]
      by_cases b6 : a + c ≤ b + d
      · rw [if_pos b6]
        by_cases b8 : d + 1 = c
        · rw [if_pos b8]
          refine ⟨de120 a b c d e f,?_⟩
          change em120 (de120 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : a + 1 ≤ b := by omega
          have : 1 ≤ a := by omega
          have : d + 1 = c := by omega
          have : e = a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em120,de120] <;> omega
        · rw [if_neg b8]
          refine ⟨de114 a b c d e f,?_⟩
          change em114 (de114 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : d + 2 ≤ c := by omega
          have : a + c ≤ b + d := by omega
          have : 1 ≤ a := by omega
          have : e = a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em114,de114] <;> omega
      · rw [if_neg b6]
        by_cases b8 : d = a
        · rw [if_pos b8]
          refine ⟨de112 a b c d e f,?_⟩
          change em112 (de112 a b c d e f) = _
          have : b + 1 ≤ c := by omega
          have : e + 1 ≤ b := by omega
          have : a ≤ e := by omega
          have : 1 ≤ a := by omega
          have : d = a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em112,de112] <;> omega
        · rw [if_neg b8]
          refine ⟨de110 a b c d e f,?_⟩
          change em110 (de110 a b c d e f) = _
          have : b + d + 1 ≤ a + c := by omega
          have : a + 1 ≤ d := by omega
          have : a + 1 ≤ b := by omega
          have : 1 ≤ a := by omega
          have : e = a := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em110,de110] <;> omega
    · rw [if_neg b4]
      by_cases b6 : d = a
      · rw [if_pos b6]
        refine ⟨de112 a b c d e f,?_⟩
        change em112 (de112 a b c d e f) = _
        have : b + 1 ≤ c := by omega
        have : e + 1 ≤ b := by omega
        have : a ≤ e := by omega
        have : 1 ≤ a := by omega
        have : d = a := by omega
        have : f = 0 := by omega
        funext i; fin_cases i <;> simp [em112,de112] <;> omega
      · rw [if_neg b6]
        by_cases b8 : e = b
        · rw [if_pos b8]
          refine ⟨de111 a b c d e f,?_⟩
          change em111 (de111 a b c d e f) = _
          have : b + d ≤ a + c := by omega
          have : a + 1 ≤ d := by omega
          have : a + 1 ≤ b := by omega
          have : 1 ≤ a := by omega
          have : e = b := by omega
          have : f = 0 := by omega
          funext i; fin_cases i <;> simp [em111,de111] <;> omega
        · rw [if_neg b8]
          by_cases b10 : b + d ≤ a + c
          · rw [if_pos b10]
            refine ⟨de109 a b c d e f,?_⟩
            change em109 (de109 a b c d e f) = _
            have : b + d ≤ a + c := by omega
            have : a + 1 ≤ d := by omega
            have : e + 1 ≤ b := by omega
            have : a + 1 ≤ e := by omega
            have : 0 ≤ a := by omega
            have : f = 0 := by omega
            funext i; fin_cases i <;> simp [em109,de109] <;> omega
          · rw [if_neg b10]
            refine ⟨de113 a b c d e f,?_⟩
            change em113 (de113 a b c d e f) = _
            have : b + 1 ≤ c := by omega
            have : d + e + 1 ≤ a + c := by omega
            have : a + 1 ≤ e := by omega
            have : a + c + 1 ≤ b + d := by omega
            have : 0 ≤ a := by omega
            have : f = 0 := by omega
            funext i; fin_cases i <;> simp [em113,de113] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover8 (a b c d e f : ℕ) (h : cell8 a b c d e f) : ∃ p : Args (charts (own8 a b c d e f)).ds, (charts (own8 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own8
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  by_cases b2 : (d + e + (0)) % 2 = 0
  · rw [if_pos b2]
    refine ⟨de122 a b c d e f,?_⟩
    change em122 (de122 a b c d e f) = _
    have : d + 2 ≤ e := by omega
    have : f ≤ d := by omega
    have : 2*a ≤ d + e + f := by omega
    have : d + e + 2 ≤ 2*a := by omega
    have : (d + e + (0)) % 2 = 0 := by omega
    have : b = a := by omega
    have : c = a := by omega
    funext i; fin_cases i <;> simp [em122,de122] <;> omega
  · rw [if_neg b2]
    refine ⟨de121 a b c d e f,?_⟩
    change em121 (de121 a b c d e f) = _
    have : d + 1 ≤ e := by omega
    have : f ≤ d := by omega
    have : 2*a ≤ d + e + f := by omega
    have : d + e + 1 ≤ 2*a := by omega
    have : (d + e + 1 + (0)) % 2 = 0 := by omega
    have : b = a := by omega
    have : c = a := by omega
    funext i; fin_cases i <;> simp [em121,de121] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover9 (a b c d e f : ℕ) (h : cell9 a b c d e f) : ∃ p : Args (charts (own9 a b c d e f)).ds, (charts (own9 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own9
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de123 a b c d e f,?_⟩
  change em123 (de123 a b c d e f) = _
  have : b + f ≤ a + c := by omega
  have : f ≤ b := by omega
  have : a + 1 ≤ f := by omega
  have : 1 ≤ a := by omega
  have : d = b := by omega
  have : e = 0 := by omega
  funext i; fin_cases i <;> simp [em123,de123] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover10 (a b c d e f : ℕ) (h : cell10 a b c d e f) : ∃ p : Args (charts (own10 a b c d e f)).ds, (charts (own10 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own10
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  by_cases b2 : f = b
  · rw [if_pos b2]
    refine ⟨de125 a b c d e f,?_⟩
    change em125 (de125 a b c d e f) = _
    have : 2*b + 1 ≤ a + c := by omega
    have : a + 1 ≤ b := by omega
    have : 1 ≤ a := by omega
    have : b + d = a + c := by omega
    have : e = 0 := by omega
    have : f = b := by omega
    funext i; fin_cases i <;> simp [em125,de125] <;> omega
  · rw [if_neg b2]
    refine ⟨de124 a b c d e f,?_⟩
    change em124 (de124 a b c d e f) = _
    have : b + 1 ≤ d := by omega
    have : a + c + 1 ≤ b + d := by omega
    have : d ≤ c := by omega
    have : 0 ≤ a := by omega
    have : e = 0 := by omega
    have : d + f = a + c := by omega
    funext i; fin_cases i <;> simp [em124,de124] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover11 (a b c d e f : ℕ) (h : cell11 a b c d e f) : ∃ p : Args (charts (own11 a b c d e f)).ds, (charts (own11 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own11
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  by_cases b2 : a + 1 ≤ f
  · rw [if_pos b2]
    by_cases b4 : b ≤ a + d + 1
    · rw [if_pos b4]
      by_cases b6 : c = a + 1
      · rw [if_pos b6]
        refine ⟨de131 a b c d e f,?_⟩
        change em131 (de131 a b c d e f) = _
        have : d + f ≤ 2*a := by omega
        have : a + 1 ≤ f := by omega
        have : 1 ≤ d := by omega
        have : b = a + 1 := by omega
        have : c = a + 1 := by omega
        have : e = d := by omega
        funext i; fin_cases i <;> simp [em131,de131] <;> omega
      · rw [if_neg b6]
        by_cases b8 : c = a + 2
        · rw [if_pos b8]
          refine ⟨de132 a b c d e f,?_⟩
          change em132 (de132 a b c d e f) = _
          have : d + f ≤ 2*a + 1 := by omega
          have : a + 1 ≤ f := by omega
          have : 1 ≤ d := by omega
          have : b = a + 2 := by omega
          have : c = a + 2 := by omega
          have : e = d := by omega
          funext i; fin_cases i <;> simp [em132,de132] <;> omega
        · rw [if_neg b8]
          refine ⟨de128 a b c d e f,?_⟩
          change em128 (de128 a b c d e f) = _
          have : a + 3 ≤ b := by omega
          have : d + f + 1 ≤ a + b := by omega
          have : a + 1 ≤ f := by omega
          have : b ≤ a + d + 1 := by omega
          have : c = b := by omega
          have : e = d := by omega
          funext i; fin_cases i <;> simp [em128,de128] <;> omega
    · rw [if_neg b4]
      by_cases b6 : b ≤ d + f
      · rw [if_pos b6]
        refine ⟨de127 a b c d e f,?_⟩
        change em127 (de127 a b c d e f) = _
        have : a + d + 2 ≤ b := by omega
        have : 1 ≤ d := by omega
        have : d + f + 1 ≤ a + b := by omega
        have : b ≤ d + f := by omega
        have : c = b := by omega
        have : e = d := by omega
        funext i; fin_cases i <;> simp [em127,de127] <;> omega
      · rw [if_neg b6]
        refine ⟨de126 a b c d e f,?_⟩
        change em126 (de126 a b c d e f) = _
        have : a + b ≤ d + 2*f := by omega
        have : 1 ≤ d := by omega
        have : d + f + 1 ≤ b := by omega
        have : 0 ≤ a := by omega
        have : c = b := by omega
        have : e = d := by omega
        funext i; fin_cases i <;> simp [em126,de126] <;> omega
  · rw [if_neg b2]
    by_cases b4 : f = a
    · rw [if_pos b4]
      refine ⟨de129 a b c d e f,?_⟩
      change em129 (de129 a b c d e f) = _
      have : a + 1 ≤ b := by omega
      have : d + 1 ≤ b := by omega
      have : b ≤ a + d := by omega
      have : c = b := by omega
      have : e = d := by omega
      have : f = a := by omega
      funext i; fin_cases i <;> simp [em129,de129] <;> omega
    · rw [if_neg b4]
      refine ⟨de130 a b c d e f,?_⟩
      change em130 (de130 a b c d e f) = _
      have : a + 1 ≤ b := by omega
      have : d + 1 ≤ b := by omega
      have : a + b ≤ d + 2*f := by omega
      have : f + 1 ≤ a := by omega
      have : c = b := by omega
      have : e = d := by omega
      funext i; fin_cases i <;> simp [em130,de130] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover12 (a b c d e f : ℕ) (h : cell12 a b c d e f) : ∃ p : Args (charts (own12 a b c d e f)).ds, (charts (own12 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own12
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  by_cases b2 : e = b
  · rw [if_pos b2]
    refine ⟨de135 a b c d e f,?_⟩
    change em135 (de135 a b c d e f) = _
    have : d + 1 ≤ b := by omega
    have : a ≤ d := by omega
    have : 1 ≤ a := by omega
    have : c = b := by omega
    have : e = b := by omega
    have : f = 0 := by omega
    funext i; fin_cases i <;> simp [em135,de135] <;> omega
  · rw [if_neg b2]
    by_cases b4 : d = a
    · rw [if_pos b4]
      refine ⟨de134 a b c d e f,?_⟩
      change em134 (de134 a b c d e f) = _
      have : e + 1 ≤ b := by omega
      have : a + 1 ≤ e := by omega
      have : 1 ≤ a := by omega
      have : c = b := by omega
      have : d = a := by omega
      have : f = 0 := by omega
      funext i; fin_cases i <;> simp [em134,de134] <;> omega
    · rw [if_neg b4]
      refine ⟨de133 a b c d e f,?_⟩
      change em133 (de133 a b c d e f) = _
      have : e + 1 ≤ b := by omega
      have : d + 1 ≤ e := by omega
      have : a + 1 ≤ d := by omega
      have : 0 ≤ a := by omega
      have : c = b := by omega
      have : f = 0 := by omega
      funext i; fin_cases i <;> simp [em133,de133] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover13 (a b c d e f : ℕ) (h : cell13 a b c d e f) : ∃ p : Args (charts (own13 a b c d e f)).ds, (charts (own13 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own13
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de136 a b c d e f,?_⟩
  change em136 (de136 a b c d e f) = _
  have : b + 1 ≤ c := by omega
  have : a ≤ b := by omega
  have : 0 ≤ a := by omega
  have : d = c := by omega
  have : e = b := by omega
  have : f = a := by omega
  funext i; fin_cases i <;> simp [em136,de136] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover14 (a b c d e f : ℕ) (h : cell14 a b c d e f) : ∃ p : Args (charts (own14 a b c d e f)).ds, (charts (own14 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own14
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de137 a b c d e f,?_⟩
  change em137 (de137 a b c d e f) = _
  have : b ≤ c := by omega
  have : a + 1 ≤ b := by omega
  have : 1 ≤ a := by omega
  have : d = 0 := by omega
  have : e = b := by omega
  have : f = a := by omega
  funext i; fin_cases i <;> simp [em137,de137] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover15 (a b c d e f : ℕ) (h : cell15 a b c d e f) : ∃ p : Args (charts (own15 a b c d e f)).ds, (charts (own15 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own15
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de138 a b c d e f,?_⟩
  change em138 (de138 a b c d e f) = _
  have : b + d ≤ c := by omega
  have : b ≤ d := by omega
  have : 1 ≤ b := by omega
  have : a = 0 := by omega
  have : e = 0 := by omega
  have : f = b := by omega
  funext i; fin_cases i <;> simp [em138,de138] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover16 (a b c d e f : ℕ) (h : cell16 a b c d e f) : ∃ p : Args (charts (own16 a b c d e f)).ds, (charts (own16 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own16
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de139 a b c d e f,?_⟩
  change em139 (de139 a b c d e f) = _
  have : a ≤ b := by omega
  have : a ≤ 2*f := by omega
  have : f ≤ a := by omega
  have : c = b := by omega
  have : d = b := by omega
  have : e = b := by omega
  funext i; fin_cases i <;> simp [em139,de139] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover17 (a b c d e f : ℕ) (h : cell17 a b c d e f) : ∃ p : Args (charts (own17 a b c d e f)).ds, (charts (own17 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own17
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de140 a b c d e f,?_⟩
  change em140 (de140 a b c d e f) = _
  have : 2*a ≤ d + 2*f := by omega
  have : f ≤ d := by omega
  have : d + 1 ≤ a := by omega
  have : b = a := by omega
  have : c = a := by omega
  have : e = d := by omega
  funext i; fin_cases i <;> simp [em140,de140] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover18 (a b c d e f : ℕ) (h : cell18 a b c d e f) : ∃ p : Args (charts (own18 a b c d e f)).ds, (charts (own18 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own18
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de141 a b c d e f,?_⟩
  change em141 (de141 a b c d e f) = _
  have : a ≤ d := by omega
  have : c ≤ a + d := by omega
  have : d + 1 ≤ c := by omega
  have : b = a := by omega
  have : e = a := by omega
  have : f = 0 := by omega
  funext i; fin_cases i <;> simp [em141,de141] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover19 (a b c d e f : ℕ) (h : cell19 a b c d e f) : ∃ p : Args (charts (own19 a b c d e f)).ds, (charts (own19 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own19
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de142 a b c d e f,?_⟩
  change em142 (de142 a b c d e f) = _
  have : a + 1 ≤ b := by omega
  have : c ≤ a + b := by omega
  have : b + 1 ≤ c := by omega
  have : d = a := by omega
  have : e = b := by omega
  have : f = 0 := by omega
  funext i; fin_cases i <;> simp [em142,de142] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover20 (a b c d e f : ℕ) (h : cell20 a b c d e f) : ∃ p : Args (charts (own20 a b c d e f)).ds, (charts (own20 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own20
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de143 a b c d e f,?_⟩
  change em143 (de143 a b c d e f) = _
  have : b + 1 ≤ c := by omega
  have : a ≤ b := by omega
  have : 1 ≤ a := by omega
  have : d = c := by omega
  have : e = b := by omega
  have : f = 0 := by omega
  funext i; fin_cases i <;> simp [em143,de143] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover21 (a b c d e f : ℕ) (h : cell21 a b c d e f) : ∃ p : Args (charts (own21 a b c d e f)).ds, (charts (own21 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own21
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := h
  by_cases b2 : a + c ≤ 2*d + 1
  · rw [if_pos b2]
    refine ⟨de144 a b c d e f,?_⟩
    change em144 (de144 a b c d e f) = _
    have : a + c ≤ 2*d + 1 := by omega
    have : d + 1 ≤ c := by omega
    have : 1 ≤ a := by omega
    have : b = a := by omega
    have : e = a := by omega
    have : f = a := by omega
    funext i; fin_cases i <;> simp [em144,de144] <;> omega
  · rw [if_neg b2]
    by_cases b4 : (a + c + (0)) % 2 = 0
    · rw [if_pos b4]
      refine ⟨de146 a b c d e f,?_⟩
      change em146 (de146 a b c d e f) = _
      have : a + 2 ≤ c := by omega
      have : c ≤ 2*d := by omega
      have : 2*d + 2 ≤ a + c := by omega
      have : (a + c + (0)) % 2 = 0 := by omega
      have : b = a := by omega
      have : e = a := by omega
      have : f = a := by omega
      funext i; fin_cases i <;> simp [em146,de146] <;> omega
    · rw [if_neg b4]
      refine ⟨de145 a b c d e f,?_⟩
      change em145 (de145 a b c d e f) = _
      have : a + 1 ≤ c := by omega
      have : c ≤ 2*d := by omega
      have : 2*d + 3 ≤ a + c := by omega
      have : (a + c + 1 + (0)) % 2 = 0 := by omega
      have : b = a := by omega
      have : e = a := by omega
      have : f = a := by omega
      funext i; fin_cases i <;> simp [em145,de145] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cover22 (a b c d e f : ℕ) (h : cell22 a b c d e f) : ∃ p : Args (charts (own22 a b c d e f)).ds, (charts (own22 a b c d e f)).enc p = ![a,b,c,d,e,f] := by
  unfold own22
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := h
  refine ⟨de147 a b c d e f,?_⟩
  change em147 (de147 a b c d e f) = _
  have : 1 ≤ b := by omega
  have : a = 0 := by omega
  have : c = b := by omega
  have : d = 0 := by omega
  have : e = b := by omega
  have : f = 0 := by omega
  funext i; fin_cases i <;> simp [em147,de147] <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image0 (p : Args c000.ds) : let x := em000 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em000]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image1 (p : Args c001.ds) : let x := em001 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 1 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em001]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image2 (p : Args c002.ds) : let x := em002 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 2 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em002]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image3 (p : Args c003.ds) : let x := em003 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 3 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em003]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image4 (p : Args c004.ds) : let x := em004 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 4 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em004]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image5 (p : Args c005.ds) : let x := em005 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 5 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em005]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image6 (p : Args c006.ds) : let x := em006 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 6 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em006]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image7 (p : Args c007.ds) : let x := em007 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 7 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em007]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image8 (p : Args c008.ds) : let x := em008 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 8 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em008]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image9 (p : Args c009.ds) : let x := em009 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 9 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em009]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image10 (p : Args c010.ds) : let x := em010 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 10 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em010]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image11 (p : Args c011.ds) : let x := em011 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 11 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em011]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image12 (p : Args c012.ds) : let x := em012 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 12 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em012]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image13 (p : Args c013.ds) : let x := em013 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 13 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em013]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image14 (p : Args c014.ds) : let x := em014 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 14 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em014]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image15 (p : Args c015.ds) : let x := em015 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 15 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em015]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image16 (p : Args c016.ds) : let x := em016 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 16 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em016]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image17 (p : Args c017.ds) : let x := em017 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 17 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em017]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image18 (p : Args c018.ds) : let x := em018 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 18 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em018]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image19 (p : Args c019.ds) : let x := em019 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 19 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em019]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image20 (p : Args c020.ds) : let x := em020 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 20 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em020]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image21 (p : Args c021.ds) : let x := em021 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 21 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em021]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image22 (p : Args c022.ds) : let x := em022 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 22 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em022]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image23 (p : Args c023.ds) : let x := em023 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 23 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em023]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image24 (p : Args c024.ds) : let x := em024 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 24 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em024]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image25 (p : Args c025.ds) : let x := em025 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 25 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em025]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image26 (p : Args c026.ds) : let x := em026 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 26 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em026]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image27 (p : Args c027.ds) : let x := em027 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 27 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em027]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image28 (p : Args c028.ds) : let x := em028 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 28 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em028]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image29 (p : Args c029.ds) : let x := em029 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 29 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em029]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image30 (p : Args c030.ds) : let x := em030 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 30 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em030]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image31 (p : Args c031.ds) : let x := em031 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 31 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em031]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image32 (p : Args c032.ds) : let x := em032 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 32 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em032]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image33 (p : Args c033.ds) : let x := em033 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 33 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em033]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image34 (p : Args c034.ds) : let x := em034 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 34 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em034]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image35 (p : Args c035.ds) : let x := em035 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 35 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em035]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image36 (p : Args c036.ds) : let x := em036 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 36 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em036]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image37 (p : Args c037.ds) : let x := em037 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 37 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em037]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image38 (p : Args c038.ds) : let x := em038 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 38 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em038]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image39 (p : Args c039.ds) : let x := em039 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 39 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em039]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image40 (p : Args c040.ds) : let x := em040 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 40 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em040]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image41 (p : Args c041.ds) : let x := em041 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 41 := by
  rcases p with ⟨z0,z1,z2,z3,z4,z5,⟨⟩⟩
  simp [em041]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image42 (p : Args c042.ds) : let x := em042 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 42 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em042]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image43 (p : Args c043.ds) : let x := em043 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 43 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em043]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image44 (p : Args c044.ds) : let x := em044 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 44 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em044]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image45 (p : Args c045.ds) : let x := em045 p; cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 45 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em045]
  constructor
  · unfold cell0; repeat' constructor <;> omega
  · unfold own0
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image46 (p : Args c046.ds) : let x := em046 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 46 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em046]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image47 (p : Args c047.ds) : let x := em047 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 47 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em047]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image48 (p : Args c048.ds) : let x := em048 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 48 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em048]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image49 (p : Args c049.ds) : let x := em049 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 49 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em049]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image50 (p : Args c050.ds) : let x := em050 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 50 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em050]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image51 (p : Args c051.ds) : let x := em051 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 51 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em051]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image52 (p : Args c052.ds) : let x := em052 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 52 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em052]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image53 (p : Args c053.ds) : let x := em053 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 53 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em053]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image54 (p : Args c054.ds) : let x := em054 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 54 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em054]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image55 (p : Args c055.ds) : let x := em055 p; cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 55 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em055]
  constructor
  · unfold cell1; repeat' constructor <;> omega
  · unfold own1
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image56 (p : Args c056.ds) : let x := em056 p; cell2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 56 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em056]
  constructor
  · unfold cell2; repeat' constructor <;> omega
  · unfold own2
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image57 (p : Args c057.ds) : let x := em057 p; cell2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 57 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em057]
  constructor
  · unfold cell2; repeat' constructor <;> omega
  · unfold own2
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image58 (p : Args c058.ds) : let x := em058 p; cell3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 58 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em058]
  constructor
  · unfold cell3; repeat' constructor <;> omega
  · unfold own3
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image59 (p : Args c059.ds) : let x := em059 p; cell3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 59 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em059]
  constructor
  · unfold cell3; repeat' constructor <;> omega
  · unfold own3
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image60 (p : Args c060.ds) : let x := em060 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 60 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em060]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image61 (p : Args c061.ds) : let x := em061 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 61 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em061]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image62 (p : Args c062.ds) : let x := em062 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 62 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em062]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image63 (p : Args c063.ds) : let x := em063 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 63 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em063]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image64 (p : Args c064.ds) : let x := em064 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 64 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em064]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image65 (p : Args c065.ds) : let x := em065 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 65 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em065]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image66 (p : Args c066.ds) : let x := em066 p; cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 66 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em066]
  constructor
  · unfold cell4; repeat' constructor <;> omega
  · unfold own4
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image67 (p : Args c067.ds) : let x := em067 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 67 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em067]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image68 (p : Args c068.ds) : let x := em068 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 68 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em068]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image69 (p : Args c069.ds) : let x := em069 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 69 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em069]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image70 (p : Args c070.ds) : let x := em070 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 70 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em070]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image71 (p : Args c071.ds) : let x := em071 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 71 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em071]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image72 (p : Args c072.ds) : let x := em072 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 72 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em072]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image73 (p : Args c073.ds) : let x := em073 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 73 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em073]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image74 (p : Args c074.ds) : let x := em074 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 74 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em074]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image75 (p : Args c075.ds) : let x := em075 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 75 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em075]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image76 (p : Args c076.ds) : let x := em076 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 76 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em076]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image77 (p : Args c077.ds) : let x := em077 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 77 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em077]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image78 (p : Args c078.ds) : let x := em078 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 78 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em078]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image79 (p : Args c079.ds) : let x := em079 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 79 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em079]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image80 (p : Args c080.ds) : let x := em080 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 80 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em080]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image81 (p : Args c081.ds) : let x := em081 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 81 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em081]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image82 (p : Args c082.ds) : let x := em082 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 82 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em082]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image83 (p : Args c083.ds) : let x := em083 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 83 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em083]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image84 (p : Args c084.ds) : let x := em084 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 84 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em084]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image85 (p : Args c085.ds) : let x := em085 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 85 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em085]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image86 (p : Args c086.ds) : let x := em086 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 86 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em086]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image87 (p : Args c087.ds) : let x := em087 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 87 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em087]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image88 (p : Args c088.ds) : let x := em088 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 88 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em088]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image89 (p : Args c089.ds) : let x := em089 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 89 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em089]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image90 (p : Args c090.ds) : let x := em090 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 90 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em090]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image91 (p : Args c091.ds) : let x := em091 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 91 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em091]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image92 (p : Args c092.ds) : let x := em092 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 92 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em092]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image93 (p : Args c093.ds) : let x := em093 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 93 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em093]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image94 (p : Args c094.ds) : let x := em094 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 94 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em094]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image95 (p : Args c095.ds) : let x := em095 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 95 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em095]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image96 (p : Args c096.ds) : let x := em096 p; cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 96 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em096]
  constructor
  · unfold cell5; repeat' constructor <;> omega
  · unfold own5
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image97 (p : Args c097.ds) : let x := em097 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 97 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em097]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image98 (p : Args c098.ds) : let x := em098 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 98 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em098]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image99 (p : Args c099.ds) : let x := em099 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 99 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em099]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image100 (p : Args c100.ds) : let x := em100 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 100 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em100]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image101 (p : Args c101.ds) : let x := em101 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 101 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em101]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image102 (p : Args c102.ds) : let x := em102 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 102 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em102]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image103 (p : Args c103.ds) : let x := em103 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 103 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em103]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image104 (p : Args c104.ds) : let x := em104 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 104 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em104]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image105 (p : Args c105.ds) : let x := em105 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 105 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em105]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image106 (p : Args c106.ds) : let x := em106 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 106 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em106]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image107 (p : Args c107.ds) : let x := em107 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 107 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em107]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image108 (p : Args c108.ds) : let x := em108 p; cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 108 := by
  rcases p with ⟨z0,z1,⟨⟩⟩
  simp [em108]
  constructor
  · unfold cell6; repeat' constructor <;> omega
  · unfold own6
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image109 (p : Args c109.ds) : let x := em109 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 109 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em109]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image110 (p : Args c110.ds) : let x := em110 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 110 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em110]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image111 (p : Args c111.ds) : let x := em111 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 111 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em111]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image112 (p : Args c112.ds) : let x := em112 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 112 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em112]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image113 (p : Args c113.ds) : let x := em113 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 113 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em113]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image114 (p : Args c114.ds) : let x := em114 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 114 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em114]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image115 (p : Args c115.ds) : let x := em115 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 115 := by
  rcases p with ⟨z0,z1,z2,z3,z4,⟨⟩⟩
  simp [em115]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image116 (p : Args c116.ds) : let x := em116 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 116 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em116]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image117 (p : Args c117.ds) : let x := em117 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 117 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em117]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image118 (p : Args c118.ds) : let x := em118 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 118 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em118]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image119 (p : Args c119.ds) : let x := em119 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 119 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em119]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image120 (p : Args c120.ds) : let x := em120 p; cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 120 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em120]
  constructor
  · unfold cell7; repeat' constructor <;> omega
  · unfold own7
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image121 (p : Args c121.ds) : let x := em121 p; cell8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 121 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em121]
  constructor
  · unfold cell8; repeat' constructor <;> omega
  · unfold own8
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image122 (p : Args c122.ds) : let x := em122 p; cell8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 122 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em122]
  constructor
  · unfold cell8; repeat' constructor <;> omega
  · unfold own8
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image123 (p : Args c123.ds) : let x := em123 p; cell9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 123 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em123]
  constructor
  · unfold cell9; repeat' constructor <;> omega
  · unfold own9
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image124 (p : Args c124.ds) : let x := em124 p; cell10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 124 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em124]
  constructor
  · unfold cell10; repeat' constructor <;> omega
  · unfold own10
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image125 (p : Args c125.ds) : let x := em125 p; cell10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 125 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em125]
  constructor
  · unfold cell10; repeat' constructor <;> omega
  · unfold own10
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image126 (p : Args c126.ds) : let x := em126 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 126 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em126]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image127 (p : Args c127.ds) : let x := em127 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 127 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em127]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image128 (p : Args c128.ds) : let x := em128 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 128 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em128]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image129 (p : Args c129.ds) : let x := em129 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 129 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em129]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image130 (p : Args c130.ds) : let x := em130 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 130 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em130]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image131 (p : Args c131.ds) : let x := em131 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 131 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em131]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image132 (p : Args c132.ds) : let x := em132 p; cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 132 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em132]
  constructor
  · unfold cell11; repeat' constructor <;> omega
  · unfold own11
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image133 (p : Args c133.ds) : let x := em133 p; cell12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 133 := by
  rcases p with ⟨z0,z1,z2,z3,⟨⟩⟩
  simp [em133]
  constructor
  · unfold cell12; repeat' constructor <;> omega
  · unfold own12
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image134 (p : Args c134.ds) : let x := em134 p; cell12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 134 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em134]
  constructor
  · unfold cell12; repeat' constructor <;> omega
  · unfold own12
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image135 (p : Args c135.ds) : let x := em135 p; cell12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 135 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em135]
  constructor
  · unfold cell12; repeat' constructor <;> omega
  · unfold own12
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image136 (p : Args c136.ds) : let x := em136 p; cell13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 136 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em136]
  constructor
  · unfold cell13; repeat' constructor <;> omega
  · unfold own13
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image137 (p : Args c137.ds) : let x := em137 p; cell14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 137 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em137]
  constructor
  · unfold cell14; repeat' constructor <;> omega
  · unfold own14
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image138 (p : Args c138.ds) : let x := em138 p; cell15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 138 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em138]
  constructor
  · unfold cell15; repeat' constructor <;> omega
  · unfold own15
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image139 (p : Args c139.ds) : let x := em139 p; cell16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 139 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em139]
  constructor
  · unfold cell16; repeat' constructor <;> omega
  · unfold own16
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image140 (p : Args c140.ds) : let x := em140 p; cell17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 140 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em140]
  constructor
  · unfold cell17; repeat' constructor <;> omega
  · unfold own17
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image141 (p : Args c141.ds) : let x := em141 p; cell18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 141 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em141]
  constructor
  · unfold cell18; repeat' constructor <;> omega
  · unfold own18
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image142 (p : Args c142.ds) : let x := em142 p; cell19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 142 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em142]
  constructor
  · unfold cell19; repeat' constructor <;> omega
  · unfold own19
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image143 (p : Args c143.ds) : let x := em143 p; cell20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 143 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em143]
  constructor
  · unfold cell20; repeat' constructor <;> omega
  · unfold own20
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image144 (p : Args c144.ds) : let x := em144 p; cell21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 144 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em144]
  constructor
  · unfold cell21; repeat' constructor <;> omega
  · unfold own21
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image145 (p : Args c145.ds) : let x := em145 p; cell21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 145 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em145]
  constructor
  · unfold cell21; repeat' constructor <;> omega
  · unfold own21
    repeat' first | rfl | (exfalso; omega) | split
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image146 (p : Args c146.ds) : let x := em146 p; cell21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 146 := by
  rcases p with ⟨z0,z1,z2,⟨⟩⟩
  simp [em146]
  constructor
  · unfold cell21; repeat' constructor <;> omega
  · unfold own21
    repeat' first | rfl | (exfalso; omega) | split

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem image147 (p : Args c147.ds) : let x := em147 p; cell22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 147 := by
  rcases p with ⟨z0,⟨⟩⟩
  simp [em147]
  constructor
  · unfold cell22; repeat' constructor <;> omega
  · unfold own22
    repeat' first | rfl | (exfalso; omega) | split

theorem fromCell0 (x : Six) (k : Fin 148) (h : cell0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell1 (x : Six) (k : Fin 148) (h : cell1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell2 (x : Six) (k : Fin 148) (h : cell2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell3 (x : Six) (k : Fin 148) (h : cell3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell4 (x : Six) (k : Fin 148) (h : cell4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell5 (x : Six) (k : Fin 148) (h : cell5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell6 (x : Six) (k : Fin 148) (h : cell6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell7 (x : Six) (k : Fin 148) (h : cell7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell8 (x : Six) (k : Fin 148) (h : cell8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell9 (x : Six) (k : Fin 148) (h : cell9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell10 (x : Six) (k : Fin 148) (h : cell10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell11 (x : Six) (k : Fin 148) (h : cell11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell12 (x : Six) (k : Fin 148) (h : cell12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell13 (x : Six) (k : Fin 148) (h : cell13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell14 (x : Six) (k : Fin 148) (h : cell14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell15 (x : Six) (k : Fin 148) (h : cell15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell16 (x : Six) (k : Fin 148) (h : cell16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell17 (x : Six) (k : Fin 148) (h : cell17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell18 (x : Six) (k : Fin 148) (h : cell18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell19 (x : Six) (k : Fin 148) (h : cell19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell20 (x : Six) (k : Fin 148) (h : cell20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell21 (x : Six) (k : Fin 148) (h : cell21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

theorem fromCell22 (x : Six) (k : Fin 148) (h : cell22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) ∧ own22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k) : Jovovic.admissible x ∧ which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = k := by
  have e : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have a := outside22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1
  rw [e] at a
  exact ⟨a,(first22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) h.1).trans h.2⟩

noncomputable def tag (x : Six) : Fin 148 := which (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem all_image (i : Fin 148) (p : Args (charts i).ds) : Jovovic.admissible ((charts i).enc p) ∧ tag ((charts i).enc p)=i := by
  fin_cases i
  · exact fromCell0 _ _ (image0 p)
  · exact fromCell0 _ _ (image1 p)
  · exact fromCell0 _ _ (image2 p)
  · exact fromCell0 _ _ (image3 p)
  · exact fromCell0 _ _ (image4 p)
  · exact fromCell0 _ _ (image5 p)
  · exact fromCell0 _ _ (image6 p)
  · exact fromCell0 _ _ (image7 p)
  · exact fromCell0 _ _ (image8 p)
  · exact fromCell0 _ _ (image9 p)
  · exact fromCell0 _ _ (image10 p)
  · exact fromCell0 _ _ (image11 p)
  · exact fromCell0 _ _ (image12 p)
  · exact fromCell0 _ _ (image13 p)
  · exact fromCell0 _ _ (image14 p)
  · exact fromCell0 _ _ (image15 p)
  · exact fromCell0 _ _ (image16 p)
  · exact fromCell0 _ _ (image17 p)
  · exact fromCell0 _ _ (image18 p)
  · exact fromCell0 _ _ (image19 p)
  · exact fromCell0 _ _ (image20 p)
  · exact fromCell0 _ _ (image21 p)
  · exact fromCell0 _ _ (image22 p)
  · exact fromCell0 _ _ (image23 p)
  · exact fromCell0 _ _ (image24 p)
  · exact fromCell0 _ _ (image25 p)
  · exact fromCell0 _ _ (image26 p)
  · exact fromCell0 _ _ (image27 p)
  · exact fromCell0 _ _ (image28 p)
  · exact fromCell0 _ _ (image29 p)
  · exact fromCell0 _ _ (image30 p)
  · exact fromCell0 _ _ (image31 p)
  · exact fromCell0 _ _ (image32 p)
  · exact fromCell0 _ _ (image33 p)
  · exact fromCell0 _ _ (image34 p)
  · exact fromCell0 _ _ (image35 p)
  · exact fromCell0 _ _ (image36 p)
  · exact fromCell0 _ _ (image37 p)
  · exact fromCell0 _ _ (image38 p)
  · exact fromCell0 _ _ (image39 p)
  · exact fromCell0 _ _ (image40 p)
  · exact fromCell0 _ _ (image41 p)
  · exact fromCell0 _ _ (image42 p)
  · exact fromCell0 _ _ (image43 p)
  · exact fromCell0 _ _ (image44 p)
  · exact fromCell0 _ _ (image45 p)
  · exact fromCell1 _ _ (image46 p)
  · exact fromCell1 _ _ (image47 p)
  · exact fromCell1 _ _ (image48 p)
  · exact fromCell1 _ _ (image49 p)
  · exact fromCell1 _ _ (image50 p)
  · exact fromCell1 _ _ (image51 p)
  · exact fromCell1 _ _ (image52 p)
  · exact fromCell1 _ _ (image53 p)
  · exact fromCell1 _ _ (image54 p)
  · exact fromCell1 _ _ (image55 p)
  · exact fromCell2 _ _ (image56 p)
  · exact fromCell2 _ _ (image57 p)
  · exact fromCell3 _ _ (image58 p)
  · exact fromCell3 _ _ (image59 p)
  · exact fromCell4 _ _ (image60 p)
  · exact fromCell4 _ _ (image61 p)
  · exact fromCell4 _ _ (image62 p)
  · exact fromCell4 _ _ (image63 p)
  · exact fromCell4 _ _ (image64 p)
  · exact fromCell4 _ _ (image65 p)
  · exact fromCell4 _ _ (image66 p)
  · exact fromCell5 _ _ (image67 p)
  · exact fromCell5 _ _ (image68 p)
  · exact fromCell5 _ _ (image69 p)
  · exact fromCell5 _ _ (image70 p)
  · exact fromCell5 _ _ (image71 p)
  · exact fromCell5 _ _ (image72 p)
  · exact fromCell5 _ _ (image73 p)
  · exact fromCell5 _ _ (image74 p)
  · exact fromCell5 _ _ (image75 p)
  · exact fromCell5 _ _ (image76 p)
  · exact fromCell5 _ _ (image77 p)
  · exact fromCell5 _ _ (image78 p)
  · exact fromCell5 _ _ (image79 p)
  · exact fromCell5 _ _ (image80 p)
  · exact fromCell5 _ _ (image81 p)
  · exact fromCell5 _ _ (image82 p)
  · exact fromCell5 _ _ (image83 p)
  · exact fromCell5 _ _ (image84 p)
  · exact fromCell5 _ _ (image85 p)
  · exact fromCell5 _ _ (image86 p)
  · exact fromCell5 _ _ (image87 p)
  · exact fromCell5 _ _ (image88 p)
  · exact fromCell5 _ _ (image89 p)
  · exact fromCell5 _ _ (image90 p)
  · exact fromCell5 _ _ (image91 p)
  · exact fromCell5 _ _ (image92 p)
  · exact fromCell5 _ _ (image93 p)
  · exact fromCell5 _ _ (image94 p)
  · exact fromCell5 _ _ (image95 p)
  · exact fromCell5 _ _ (image96 p)
  · exact fromCell6 _ _ (image97 p)
  · exact fromCell6 _ _ (image98 p)
  · exact fromCell6 _ _ (image99 p)
  · exact fromCell6 _ _ (image100 p)
  · exact fromCell6 _ _ (image101 p)
  · exact fromCell6 _ _ (image102 p)
  · exact fromCell6 _ _ (image103 p)
  · exact fromCell6 _ _ (image104 p)
  · exact fromCell6 _ _ (image105 p)
  · exact fromCell6 _ _ (image106 p)
  · exact fromCell6 _ _ (image107 p)
  · exact fromCell6 _ _ (image108 p)
  · exact fromCell7 _ _ (image109 p)
  · exact fromCell7 _ _ (image110 p)
  · exact fromCell7 _ _ (image111 p)
  · exact fromCell7 _ _ (image112 p)
  · exact fromCell7 _ _ (image113 p)
  · exact fromCell7 _ _ (image114 p)
  · exact fromCell7 _ _ (image115 p)
  · exact fromCell7 _ _ (image116 p)
  · exact fromCell7 _ _ (image117 p)
  · exact fromCell7 _ _ (image118 p)
  · exact fromCell7 _ _ (image119 p)
  · exact fromCell7 _ _ (image120 p)
  · exact fromCell8 _ _ (image121 p)
  · exact fromCell8 _ _ (image122 p)
  · exact fromCell9 _ _ (image123 p)
  · exact fromCell10 _ _ (image124 p)
  · exact fromCell10 _ _ (image125 p)
  · exact fromCell11 _ _ (image126 p)
  · exact fromCell11 _ _ (image127 p)
  · exact fromCell11 _ _ (image128 p)
  · exact fromCell11 _ _ (image129 p)
  · exact fromCell11 _ _ (image130 p)
  · exact fromCell11 _ _ (image131 p)
  · exact fromCell11 _ _ (image132 p)
  · exact fromCell12 _ _ (image133 p)
  · exact fromCell12 _ _ (image134 p)
  · exact fromCell12 _ _ (image135 p)
  · exact fromCell13 _ _ (image136 p)
  · exact fromCell14 _ _ (image137 p)
  · exact fromCell15 _ _ (image138 p)
  · exact fromCell16 _ _ (image139 p)
  · exact fromCell17 _ _ (image140 p)
  · exact fromCell18 _ _ (image141 p)
  · exact fromCell19 _ _ (image142 p)
  · exact fromCell20 _ _ (image143 p)
  · exact fromCell21 _ _ (image144 p)
  · exact fromCell21 _ _ (image145 p)
  · exact fromCell21 _ _ (image146 p)
  · exact fromCell22 _ _ (image147 p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem all_cover (x : Six) (h : Jovovic.admissible x) : ∃ p : Args (charts (tag x)).ds, (charts (tag x)).enc p = x := by
  have hx : ![x 0,x 1,x 2,x 3,x 4,x 5] = x := by funext j; fin_cases j <;> rfl
  have hh : Jovovic.admissible ![x 0,x 1,x 2,x 3,x 4,x 5] := by rw [hx]; exact h
  have hc := inside (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) hh
  rcases hc with H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H|H
  · unfold tag; rw [first0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover0 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover4 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover7 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover10 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover11 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover12 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover13 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover14 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover15 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover16 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover17 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover18 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover19 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover20 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover21 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
  · unfold tag; rw [first22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H]
    obtain ⟨p,hp⟩ := cover22 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) H
    exact ⟨p,hp.trans hx⟩
theorem canonical_series : (PowerSeries.mk (fun n:ℕ => ((Jovovic.Z n).ncard:ℤ))) = ∑ i, atom (charts i) := series_by_charts charts tag all_image all_cover

open PowerSeries
def q0 : List ℤ := [1,3,7,11,15,17,17,15,11,6,0,-6,-11,-15,-17,-17,-15,-11,-7,-3,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear0 : common = denList [1,1,2,2,2] * evalP q0 := by
  simp only [common,denList,q0,evalP]; norm_num1; ring
def q1 : List ℤ := [1,3,7,12,18,24,29,33,35,35,33,29,24,18,12,7,3,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear1 : common = denList [1,1,2,2,2,3] * evalP q1 := by
  simp only [common,denList,q1,evalP]; norm_num1; ring
def q2 : List ℤ := [1,3,6,9,11,12,11,9,6,2,-2,-6,-9,-11,-12,-11,-9,-6,-3,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear2 : common = denList [1,1,2,2,3] * evalP q2 := by
  simp only [common,denList,q2,evalP]; norm_num1; ring
def q3 : List ℤ := [1,3,6,10,14,18,21,23,24,23,21,18,14,10,6,3,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear3 : common = denList [1,1,2,2,3,3] * evalP q3 := by
  simp only [common,denList,q3,evalP]; norm_num1; ring
def q4 : List ℤ := [1,3,5,6,5,3,0,-3,-5,-7,-8,-8,-7,-5,-3,0,3,5,6,5,3,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear4 : common = denList [1,1,2,3] * evalP q4 := by
  simp only [common,denList,q4,evalP]; norm_num1; ring
def q5 : List ℤ := [1,3,5,7,8,8,7,5,3,0,-3,-5,-7,-8,-8,-7,-5,-3,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear5 : common = denList [1,1,2,3,3] * evalP q5 := by
  simp only [common,denList,q5,evalP]; norm_num1; ring
def q6 : List ℤ := [1,3,5,8,11,13,15,16,16,15,13,11,8,5,3,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear6 : common = denList [1,1,2,3,3,3] * evalP q6 := by
  simp only [common,denList,q6,evalP]; norm_num1; ring
def q7 : List ℤ := [1,3,4,3,0,-3,-5,-6,-5,-4,-3,-1,1,3,4,5,6,5,3,0,-3,-4,-3,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear7 : common = denList [1,1,3] * evalP q7 := by
  simp only [common,denList,q7,evalP]; norm_num1; ring

open PowerSeries
def q8 : List ℤ := [1,3,4,4,3,1,-1,-3,-4,-5,-6,-5,-4,-3,-1,1,3,4,4,3,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear8 : common = denList [1,1,3,3] * evalP q8 := by
  simp only [common,denList,q8,evalP]; norm_num1; ring
def q9 : List ℤ := [1,2,4,4,4,2,0,-2,-4,-5,-6,-6,-5,-4,-2,0,2,4,4,4,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear9 : common = denList [1,2,2,2] * evalP q9 := by
  simp only [common,denList,q9,evalP]; norm_num1; ring
def q10 : List ℤ := [1,2,5,6,9,8,9,6,5,1,-1,-5,-6,-9,-8,-9,-6,-5,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear10 : common = denList [1,2,2,2,2] * evalP q10 := by
  simp only [common,denList,q10,evalP]; norm_num1; ring
def q11 : List ℤ := [1,2,5,7,11,13,16,17,18,17,16,13,11,7,5,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear11 : common = denList [1,2,2,2,2,3] * evalP q11 := by
  simp only [common,denList,q11,evalP]; norm_num1; ring
def q12 : List ℤ := [1,2,4,5,6,6,5,4,2,0,-2,-4,-5,-6,-6,-5,-4,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear12 : common = denList [1,2,2,2,3] * evalP q12 := by
  simp only [common,denList,q12,evalP]; norm_num1; ring
def q13 : List ℤ := [1,2,4,6,8,10,11,12,12,11,10,8,6,4,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear13 : common = denList [1,2,2,2,3,3] * evalP q13 := by
  simp only [common,denList,q13,evalP]; norm_num1; ring
def q14 : List ℤ := [1,2,3,3,2,1,-1,-2,-3,-4,-4,-4,-3,-2,-1,1,2,3,3,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear14 : common = denList [1,2,2,3] * evalP q14 := by
  simp only [common,denList,q14,evalP]; norm_num1; ring
def q15 : List ℤ := [1,2,3,4,4,4,3,2,1,-1,-2,-3,-4,-4,-4,-3,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear15 : common = denList [1,2,2,3,3] * evalP q15 := by
  simp only [common,denList,q15,evalP]; norm_num1; ring

open PowerSeries
def q16 : List ℤ := [1,2,3,5,6,7,8,8,8,7,6,5,3,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear16 : common = denList [1,2,2,3,3,3] * evalP q16 := by
  simp only [common,denList,q16,evalP]; norm_num1; ring
def q17 : List ℤ := [1,2,2,1,-1,-2,-3,-3,-2,-2,-1,0,1,2,2,3,3,2,1,-1,-2,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear17 : common = denList [1,2,3] * evalP q17 := by
  simp only [common,denList,q17,evalP]; norm_num1; ring
def q18 : List ℤ := [1,2,2,2,1,0,-1,-2,-2,-3,-3,-2,-2,-1,0,1,2,2,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear18 : common = denList [1,2,3,3] * evalP q18 := by
  simp only [common,denList,q18,evalP]; norm_num1; ring
def q19 : List ℤ := [1,2,2,3,3,2,2,1,0,-1,-2,-2,-3,-3,-2,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear19 : common = denList [1,2,3,3,3] * evalP q19 := by
  simp only [common,denList,q19,evalP]; norm_num1; ring
def q20 : List ℤ := [1,2,2,4,5,4,6,6,4,5,4,2,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear20 : common = denList [1,2,3,3,3,3] * evalP q20 := by
  simp only [common,denList,q20,evalP]; norm_num1; ring
def q21 : List ℤ := [1,2,2,2,2,2,1,0,0,-1,-2,-2,-2,-2,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear21 : common = denList [1,2,3,3,4] * evalP q21 := by
  simp only [common,denList,q21,evalP]; norm_num1; ring
def q22 : List ℤ := [1,2,1,0,-1,-2,-2,-2,-1,-1,-1,1,1,1,2,2,2,1,0,-1,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear22 : common = denList [1,3,3] * evalP q22 := by
  simp only [common,denList,q22,evalP]; norm_num1; ring
def q23 : List ℤ := [1,2,1,1,1,-1,-1,-1,-2,-2,-2,-1,-1,-1,1,1,1,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear23 : common = denList [1,3,3,3] * evalP q23 := by
  simp only [common,denList,q23,evalP]; norm_num1; ring

open PowerSeries
def q24 : List ℤ := [1,2,1,2,3,0,1,2,-2,-1,0,-3,-2,-1,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear24 : common = denList [1,3,3,3,3] * evalP q24 := by
  simp only [common,denList,q24,evalP]; norm_num1; ring
def q25 : List ℤ := [1,2,1,0,0,0,-1,-2,-1,-1,-2,-1,0,0,0,1,2,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear25 : common = denList [1,3,3,4] * evalP q25 := by
  simp only [common,denList,q25,evalP]; norm_num1; ring
def q26 : List ℤ := [1,2,1,-1,-2,-1,-1,-2,-1,0,0,0,1,2,1,1,2,1,-1,-2,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear26 : common = denList [1,3,4] * evalP q26 := by
  simp only [common,denList,q26,evalP]; norm_num1; ring
def q27 : List ℤ := [1,1,0,-2,-3,-1,0,2,2,1,1,0,1,0,-1,0,-1,-1,-2,-2,0,1,3,2,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear27 : common = denList [2] * evalP q27 := by
  simp only [common,denList,q27,evalP]; norm_num1; ring
def q28 : List ℤ := [1,1,3,1,3,-1,1,-3,-1,-4,-2,-4,-1,-3,1,-1,3,1,3,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear28 : common = denList [2,2,2,2] * evalP q28 := by
  simp only [common,denList,q28,evalP]; norm_num1; ring
def q29 : List ℤ := [1,1,3,2,4,2,3,1,1,-1,-1,-3,-2,-4,-2,-3,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear29 : common = denList [2,2,2,2,3] * evalP q29 := by
  simp only [common,denList,q29,evalP]; norm_num1; ring
def q30 : List ℤ := [1,1,2,1,1,0,-1,-1,-2,-2,-2,-2,-1,-1,0,1,1,2,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear30 : common = denList [2,2,2,3] * evalP q30 := by
  simp only [common,denList,q30,evalP]; norm_num1; ring
def q31 : List ℤ := [1,1,2,2,2,2,1,1,0,-1,-1,-2,-2,-2,-2,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear31 : common = denList [2,2,2,3,3] * evalP q31 := by
  simp only [common,denList,q31,evalP]; norm_num1; ring

open PowerSeries
def q32 : List ℤ := [1,1,1,0,-1,-1,-2,-1,-1,-1,0,0,1,1,1,2,1,1,0,-1,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear32 : common = denList [2,2,3] * evalP q32 := by
  simp only [common,denList,q32,evalP]; norm_num1; ring
def q33 : List ℤ := [1,1,1,1,0,0,-1,-1,-1,-2,-1,-1,-1,0,0,1,1,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear33 : common = denList [2,2,3,3] * evalP q33 := by
  simp only [common,denList,q33,evalP]; norm_num1; ring
def q34 : List ℤ := [1,1,1,2,1,1,1,0,0,-1,-1,-1,-2,-1,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear34 : common = denList [2,2,3,3,3] * evalP q34 := by
  simp only [common,denList,q34,evalP]; norm_num1; ring
def q35 : List ℤ := [1,1,1,0,0,0,-1,-1,-1,-1,-1,-1,0,0,0,1,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear35 : common = denList [2,2,4,3] * evalP q35 := by
  simp only [common,denList,q35,evalP]; norm_num1; ring
def q36 : List ℤ := [1,1,0,0,-1,-1,-1,-1,0,-1,0,1,0,1,1,1,1,0,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear36 : common = denList [2,3,3] * evalP q36 := by
  simp only [common,denList,q36,evalP]; norm_num1; ring
def q37 : List ℤ := [1,1,0,1,0,-1,0,-1,-1,-1,-1,0,-1,0,1,0,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear37 : common = denList [2,3,3,3] * evalP q37 := by
  simp only [common,denList,q37,evalP]; norm_num1; ring
def q38 : List ℤ := [1,1,0,2,1,-1,2,0,-2,1,-1,-2,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear38 : common = denList [2,3,3,3,3] * evalP q38 := by
  simp only [common,denList,q38,evalP]; norm_num1; ring
def q39 : List ℤ := [1,1,0,1,0,-1,1,0,-1,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear39 : common = denList [2,3,3,3,6] * evalP q39 := by
  simp only [common,denList,q39,evalP]; norm_num1; ring

open PowerSeries
def q40 : List ℤ := [1,1,0,0,0,0,-1,-1,0,-1,-1,0,0,0,0,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear40 : common = denList [2,3,3,4] * evalP q40 := by
  simp only [common,denList,q40,evalP]; norm_num1; ring
def q41 : List ℤ := [1,1,0,0,-1,-1,0,0,0,-1,-1,0,0,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear41 : common = denList [2,3,3,6] * evalP q41 := by
  simp only [common,denList,q41,evalP]; norm_num1; ring
def q42 : List ℤ := [1,1,0,-1,-1,0,-1,-1,0,0,0,0,1,1,0,1,1,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear42 : common = denList [2,3,4] * evalP q42 := by
  simp only [common,denList,q42,evalP]; norm_num1; ring
def q43 : List ℤ := [1,1,0,-1,-2,-1,0,1,1,-1,-1,0,1,2,1,0,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear43 : common = denList [2,3,6] * evalP q43 := by
  simp only [common,denList,q43,evalP]; norm_num1; ring
def q44 : List ℤ := [1,1,-1,-1,-1,-1,0,0,1,0,0,2,0,0,1,0,0,-1,-1,-1,-1,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear44 : common = denList [3,3] * evalP q44 := by
  simp only [common,denList,q44,evalP]; norm_num1; ring
def q45 : List ℤ := [1,1,-1,0,0,-2,0,0,-1,0,0,1,0,0,2,0,0,1,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear45 : common = denList [3,3,3] * evalP q45 := by
  simp only [common,denList,q45,evalP]; norm_num1; ring
def q46 : List ℤ := [1,1,-1,0,0,-2,0,0,-1,1,1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear46 : common = denList [3,3,3,9] * evalP q46 := by
  simp only [common,denList,q46,evalP]; norm_num1; ring
def q47 : List ℤ := [1,1,-1,-2,-2,0,2,2,1,-1,-1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem clear47 : common = denList [3,6,9] * evalP q47 := by
  simp only [common,denList,q47,evalP]; norm_num1; ring

open PowerSeries
set_option maxRecDepth 8000 in
def coefficientData (i : Fin 148) : ℕ × List ℤ := #[
(7,q0),(6,q1),(9,q3),(9,q3),(9,q6),(9,q6),(9,q6),(12,q6),
(9,q10),(8,q11),(9,q10),(8,q11),(11,q13),(11,q13),(7,q9),(11,q13),
(11,q13),(6,q12),(11,q16),(11,q16),(11,q16),(14,q16),(11,q16),(14,q16),
(9,q16),(9,q16),(9,q15),(9,q15),(9,q20),(12,q20),(12,q20),(12,q20),
(9,q19),(12,q19),(9,q20),(12,q20),(12,q20),(12,q20),(9,q20),(12,q20),
(12,q20),(12,q20),(9,q19),(9,q19),(9,q19),(9,q19),(7,q19),(8,q19),
(10,q24),(10,q24),(7,q23),(7,q23),(13,q39),(10,q39),(11,q39),(14,q39),
(7,q21),(10,q40),(7,q5),(8,q8),(5,q12),(8,q15),(9,q21),(7,q25),
(6,q40),(12,q40),(9,q40),(8,q28),(7,q28),(13,q29),(8,q28),(8,q30),
(11,q30),(13,q31),(13,q31),(8,q33),(11,q33),(11,q33),(11,q33),(13,q34),
(13,q34),(13,q34),(16,q34),(8,q37),(11,q37),(11,q37),(11,q37),(11,q37),
(11,q37),(11,q37),(14,q37),(11,q38),(14,q38),(14,q38),(14,q38),(11,q38),
(14,q38),(3,q2),(6,q4),(5,q12),(5,q14),(7,q15),(5,q17),(8,q18),
(6,q18),(4,q30),(4,q32),(7,q36),(5,q44),(5,q2),(7,q4),(6,q4),
(6,q14),(7,q12),(8,q14),(7,q12),(8,q14),(5,q14),(8,q14),(6,q17),
(6,q17),(6,q46),(12,q46),(6,q18),(3,q18),(7,q22),(6,q35),(9,q33),
(9,q37),(5,q36),(11,q41),(8,q45),(7,q45),(6,q30),(7,q32),(5,q32),
(1,q17),(5,q17),(3,q7),(0,q43),(9,q47),(4,q26),(6,q42),(4,q17),
(4,q17),(10,q43),(8,q43),(2,q27)][i.val]
def coeffRow (i : Fin 148) : List ℤ := List.replicate (coefficientData i).1 0 ++ (coefficientData i).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem individual (i : Fin 148) : atom (charts i)*common = evalP (coeffRow i) := by
  fin_cases i
  · exact clear_chart _ q0 clear0
  · exact clear_chart _ q1 clear1
  · exact clear_chart _ q3 clear3
  · exact clear_chart _ q3 clear3
  · exact clear_chart _ q6 clear6
  · exact clear_chart _ q6 clear6
  · exact clear_chart _ q6 clear6
  · exact clear_chart _ q6 clear6
  · exact clear_chart _ q10 clear10
  · exact clear_chart _ q11 clear11
  · exact clear_chart _ q10 clear10
  · exact clear_chart _ q11 clear11
  · exact clear_chart _ q13 clear13
  · exact clear_chart _ q13 clear13
  · exact clear_chart _ q9 clear9
  · exact clear_chart _ q13 clear13
  · exact clear_chart _ q13 clear13
  · exact clear_chart _ q12 clear12
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q16 clear16
  · exact clear_chart _ q15 clear15
  · exact clear_chart _ q15 clear15
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q20 clear20
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q19 clear19
  · exact clear_chart _ q24 clear24
  · exact clear_chart _ q24 clear24
  · exact clear_chart _ q23 clear23
  · exact clear_chart _ q23 clear23
  · exact clear_chart _ q39 clear39
  · exact clear_chart _ q39 clear39
  · exact clear_chart _ q39 clear39
  · exact clear_chart _ q39 clear39
  · exact clear_chart _ q21 clear21
  · exact clear_chart _ q40 clear40
  · exact clear_chart _ q5 clear5
  · exact clear_chart _ q8 clear8
  · exact clear_chart _ q12 clear12
  · exact clear_chart _ q15 clear15
  · exact clear_chart _ q21 clear21
  · exact clear_chart _ q25 clear25
  · exact clear_chart _ q40 clear40
  · exact clear_chart _ q40 clear40
  · exact clear_chart _ q40 clear40
  · exact clear_chart _ q28 clear28
  · exact clear_chart _ q28 clear28
  · exact clear_chart _ q29 clear29
  · exact clear_chart _ q28 clear28
  · exact clear_chart _ q30 clear30
  · exact clear_chart _ q30 clear30
  · exact clear_chart _ q31 clear31
  · exact clear_chart _ q31 clear31
  · exact clear_chart _ q33 clear33
  · exact clear_chart _ q33 clear33
  · exact clear_chart _ q33 clear33
  · exact clear_chart _ q33 clear33
  · exact clear_chart _ q34 clear34
  · exact clear_chart _ q34 clear34
  · exact clear_chart _ q34 clear34
  · exact clear_chart _ q34 clear34
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q38 clear38
  · exact clear_chart _ q2 clear2
  · exact clear_chart _ q4 clear4
  · exact clear_chart _ q12 clear12
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q15 clear15
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q18 clear18
  · exact clear_chart _ q18 clear18
  · exact clear_chart _ q30 clear30
  · exact clear_chart _ q32 clear32
  · exact clear_chart _ q36 clear36
  · exact clear_chart _ q44 clear44
  · exact clear_chart _ q2 clear2
  · exact clear_chart _ q4 clear4
  · exact clear_chart _ q4 clear4
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q12 clear12
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q12 clear12
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q14 clear14
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q46 clear46
  · exact clear_chart _ q46 clear46
  · exact clear_chart _ q18 clear18
  · exact clear_chart _ q18 clear18
  · exact clear_chart _ q22 clear22
  · exact clear_chart _ q35 clear35
  · exact clear_chart _ q33 clear33
  · exact clear_chart _ q37 clear37
  · exact clear_chart _ q36 clear36
  · exact clear_chart _ q41 clear41
  · exact clear_chart _ q45 clear45
  · exact clear_chart _ q45 clear45
  · exact clear_chart _ q30 clear30
  · exact clear_chart _ q32 clear32
  · exact clear_chart _ q32 clear32
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q7 clear7
  · exact clear_chart _ q43 clear43
  · exact clear_chart _ q47 clear47
  · exact clear_chart _ q26 clear26
  · exact clear_chart _ q42 clear42
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q17 clear17
  · exact clear_chart _ q43 clear43
  · exact clear_chart _ q43 clear43
  · exact clear_chart _ q27 clear27
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem combined : totalP (List.ofFn coeffRow) = [1,2,3,5,12,26,49,78,112,151,187,221,248,264,276,276,258,235,205,166,134,109,80,58,41,24,13,5,1,0,0,0] := by decide
set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem cleared_sum : (∑ i, atom (charts i))*common = evalP [1,0,2,1,8,9,23,23,43,42,60,59,70,65,76,59,64,48,45,28,33,15,17,9,6,3,1]*(1+X)^2 := by
  rw [Finset.sum_mul]
  simp_rw [individual]
  rw [←eval_fin_total,combined]
  simp only [evalP]; norm_num1; ring
end JovovicBoundary

open PowerSeries OMA.S_oeis_a052281 JovovicBoundary

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a052281.main := by
  let f : G := mk (fun n:ℕ => (a n:ℤ))
  let num : G := evalP [1,0,2,1,8,9,23,23,43,42,60,59,70,65,76,59,64,48,45,28,33,15,17,9,6,3,1]
  let den : G := (1-X)*(1-X^3)^2*(1-X^4)^2*(1-X^6)*(1-X^9)
  have base : f*den = num := by
    have hn : (1+(X : G))^2 ≠ 0 := by
      apply pow_ne_zero; intro h
      have z := congrArg (coeff 0) h
      simp at z
    apply mul_right_cancel₀ hn
    calc
      (f*den)*(1+X)^2 = (f*(1-X^4))*common := by unfold den common; ring
      _ = (∑ i, atom (charts i))*common := by rw [show f*(1-X^4)=_ from Jovovic.gf_shift,canonical_series]
      _ = _ := cleared_sum
  convert base using 1
  simp only [num,evalP]; norm_num1; ring

end
