import OMAReductions.R_oeis_a178253_R1_H1_R3_H1_R1
import Mathlib

namespace A178253Certificate

open scoped BigOperators

private abbrev Mono := ℕ × ℕ × ℕ
private abbrev Vec := Fin 4 → ℤ
private abbrev Group := Vec × List (Vec × ℕ)

private def degree (x : Mono) : ℕ := x.1 + x.2.1 + x.2.2

private def terms (n : ℕ) : List Mono :=
  (List.range (n+1)).flatMap fun k =>
    (List.range (n-k+1)).flatMap fun j =>
      (List.range (n-k-j+1)).map fun i => (i,j,k)

private def lift (n : ℕ) (x : Mono) : Vec :=
  ![(x.1 : ℤ), (x.2.1 : ℤ), (x.2.2 : ℤ), (n : ℤ) - degree x]

private def dropCoords (x : Vec) : Mono := ((x 0).toNat, (x 1).toNat, (x 2).toNat)

private def Valid (n : ℕ) (x : Vec) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = n

private def points (n : ℕ) : List Vec := (terms n).map (lift n)

private theorem mem_terms {n : ℕ} {x : Mono} : x ∈ terms n ↔ degree x ≤ n := by
  rcases x with ⟨a,b,c⟩
  simp only [terms, degree, List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,j,hj,i,hi,rfl,rfl,rfl⟩
    omega
  · intro h
    exact ⟨c, by omega, b, by omega, a, by omega, rfl, rfl, rfl⟩

private theorem drop_lift (n : ℕ) (x : Mono) : dropCoords (lift n x) = x := by
  rcases x with ⟨a,b,c⟩
  simp [dropCoords, lift]

private theorem valid_lift {n : ℕ} {x : Mono} (h : degree x ≤ n) :
    Valid n (lift n x) := by
  constructor
  · intro i
    fin_cases i <;> simp [lift] <;> omega
  · simp [Fin.sum_univ_four, lift, degree]

private theorem degree_drop {n : ℕ} {x : Vec} (h : Valid n x) :
    degree (dropCoords x) ≤ n := by
  have h0 := h.1 0
  have h1 := h.1 1
  have h2 := h.1 2
  have h3 := h.1 3
  have hs := h.2
  rw [Fin.sum_univ_four] at hs
  simp only [degree, dropCoords]
  omega

private theorem lift_drop {n : ℕ} {x : Vec} (h : Valid n x) :
    lift n (dropCoords x) = x := by
  have h0 := h.1 0
  have h1 := h.1 1
  have h2 := h.1 2
  have hs := h.2
  rw [Fin.sum_univ_four] at hs
  funext i
  fin_cases i <;> simp [lift, dropCoords, degree] <;> omega

private theorem mem_points {n : ℕ} {x : Vec} : x ∈ points n ↔ Valid n x := by
  rw [points, List.mem_map]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact valid_lift (mem_terms.mp hy)
  · intro h
    exact ⟨dropCoords x, mem_terms.mpr (degree_drop h), lift_drop h⟩

private theorem nodupFlat {α β : Type} {xs : List α} {f : α → List β}
    (hd : xs.Nodup) (hn : ∀ x ∈ xs, (f x).Nodup)
    (h : ∀ a b, a ∈ xs → b ∈ xs → a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) :
    (xs.flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨hn, hd.pairwise_of_forall_ne ?_⟩
  intro a ha b hb hab
  exact fun x hxa hxb => h a b ha hb hab x hxa hxb

private theorem nodup_terms (n : ℕ) : (terms n).Nodup := by
  unfold terms
  apply nodupFlat
  · exact List.nodup_range
  · intro k hk
    apply nodupFlat
    · exact List.nodup_range
    · intro j hj
      exact List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)
    · intro a b ha hb hab x hxa hxb
      simp only [List.mem_map] at hxa hxb
      obtain ⟨i,hi,rfl⟩ := hxa
      obtain ⟨j,hj,he⟩ := hxb
      exact hab (congrArg (fun y : Mono => y.2.1) he).symm
  · intro a b ha hb hab x hxa hxb
    simp only [List.mem_flatMap, List.mem_map] at hxa hxb
    obtain ⟨j,hj,i,hi,rfl⟩ := hxa
    obtain ⟨j',hj',i',hi',he⟩ := hxb
    exact hab (congrArg (fun y : Mono => y.2.2) he).symm

private theorem nodup_points (n : ℕ) : (points n).Nodup := by
  apply (nodup_terms n).map
  intro a b h
  simpa only [drop_lift] using congrArg dropCoords h

private theorem coord_le {n : ℕ} {x : Vec} (hx : Valid n x) (i : Fin 4) :
    x i ≤ n := by
  rw [← hx.2]
  exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

private def Balanced (p : Vec) : Prop := ∑ i, p i = 0

private def Primitive (p : Vec) : Prop := ∃ w : Vec, ∑ i, p i * w i = 1

private def shift (p x : Vec) (j : ℤ) : Vec := fun i => x i + j * p i

private theorem shift_zero (p x : Vec) : shift p x 0 = x := by
  funext i
  simp [shift]

private theorem shift_shift (p x : Vec) (j k : ℤ) :
    shift p (shift p x j) k = shift p x (j+k) := by
  funext i
  simp only [shift]
  ring

private theorem shift_neg (p x : Vec) (j : ℤ) : shift (-p) x j = shift p x (-j) := by
  funext i
  simp [shift]

private theorem shift_sum {p : Vec} (hp : Balanced p) (x : Vec) (j : ℤ) :
    (∑ i, shift p x j i) = ∑ i, x i := by
  simp only [shift, Finset.sum_add_distrib, ← Finset.mul_sum, Balanced] at *
  rw [hp, mul_zero, add_zero]

private theorem balanced_neg {p : Vec} (hp : Balanced p) : Balanced (-p) := by
  simpa [Balanced, Pi.neg_apply, Finset.sum_neg_distrib] using congrArg Neg.neg hp

private theorem primitive_neg {p : Vec} (hp : Primitive p) : Primitive (-p) := by
  rcases hp with ⟨w,hw⟩
  exact ⟨-w, by simpa using hw⟩

private theorem primitive_nonzero {p : Vec} (hp : Primitive p) : p ≠ 0 := by
  rintro rfl
  rcases hp with ⟨w,hw⟩
  simp at hw

private theorem exists_neg {p : Vec} (hp : Balanced p) (hprim : Primitive p) :
    ∃ i, p i < 0 := by
  by_contra! h
  apply primitive_nonzero hprim
  funext i
  have hi := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => h j)
    (Finset.mem_univ i)
  unfold Balanced at hp
  rw [hp] at hi
  exact le_antisymm hi (h i)

private def cap (n : ℕ) (p x : Vec) (i : Fin 4) : ℕ :=
  if p i < 0 then (x i).toNat / (-p i).toNat else n

private def steps (n : ℕ) (p x : Vec) : ℕ :=
  min (min (cap n p x 0) (cap n p x 1)) (min (cap n p x 2) (cap n p x 3))

private theorem le_steps {j n : ℕ} {p x : Vec} :
    j ≤ steps n p x ↔ ∀ i, j ≤ cap n p x i := by
  simp only [steps, le_min_iff]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2,h3⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0,h 1⟩,h 2,h 3⟩

private theorem steps_iff {j n : ℕ} {p x : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hx : Valid n x) : Valid n (shift p x j) ↔ j ≤ steps n p x := by
  have cap_neg (i : Fin 4) (hi : p i < 0) :
      j ≤ cap n p x i ↔ 0 ≤ shift p x j i := by
    rw [cap, if_pos hi, Nat.le_div_iff_mul_le (by omega)]
    have he : ((-(p i)).toNat : ℤ) = -(p i) := Int.toNat_of_nonneg (by omega)
    have he' : ((x i).toNat : ℤ) = x i := Int.toNat_of_nonneg (hx.1 i)
    rw [← Int.ofNat_le, Int.natCast_mul, he, he']
    simp only [shift, mul_neg]
    omega
  rw [le_steps]
  constructor
  · intro hy i
    by_cases hi : p i < 0
    · exact (cap_neg i hi).mpr (hy.1 i)
    · rw [cap, if_neg hi]
      obtain ⟨k,hk⟩ := exists_neg hp hprim
      have hb := coord_le hx k
      have hc := hy.1 k
      have hd : (j : ℤ) * 1 ≤ (j : ℤ) * -(p k) :=
        mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg j)
      simp only [shift] at hc
      simp only [mul_one, mul_neg] at hd
      omega
  · intro hs
    refine ⟨fun i => ?_, (shift_sum hp x j).trans hx.2⟩
    by_cases hi : p i < 0
    · exact (cap_neg i hi).mp (hs i)
    · exact add_nonneg (hx.1 i) (mul_nonneg (Int.natCast_nonneg j) (by omega))

private theorem steps_le {n : ℕ} {p x : Vec} (hp : Balanced p) (hprim : Primitive p)
    (_hx : Valid n x) : steps n p x ≤ n := by
  obtain ⟨i,hi⟩ := exists_neg (balanced_neg hp) (primitive_neg hprim)
  have h := le_steps.mp (le_refl (steps n p x)) i
  rwa [cap, if_neg (by simpa using not_lt_of_ge (le_of_lt (neg_neg_iff_pos.mp hi)))] at h

private def First (n : ℕ) (p x : Vec) : Prop := ¬ Valid n (shift p x (-1))

private theorem first_iff {n : ℕ} {p x : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hx : Valid n x) : First n p x ↔ steps n (-p) x = 0 := by
  unfold First
  rw [← shift_neg, ← Nat.cast_one (R := ℤ), steps_iff (balanced_neg hp) (primitive_neg hprim) hx]
  omega

private theorem first_root {n : ℕ} {p x : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hx : Valid n x) :
    let k := steps n (-p) x
    let r := shift (-p) x k
    Valid n r ∧ First n p r ∧ shift p r k = x := by
  dsimp only
  have hr := (steps_iff (balanced_neg hp) (primitive_neg hprim) hx).mpr
    (le_refl (steps n (-p) x))
  refine ⟨hr, ?_, ?_⟩
  · intro hb
    rw [← show shift (-p) (shift (-p) x (steps n (-p) x)) 1 =
      shift p (shift (-p) x (steps n (-p) x)) (-1) by
        exact shift_neg p _ 1, shift_shift] at hb
    have hh : Valid n (shift (-p) x ((steps n (-p) x + 1 : ℕ) : ℤ)) := by
      push_cast
      exact hb
    have hh' := (steps_iff (balanced_neg hp) (primitive_neg hprim) hx).mp hh
    omega
  · rw [shift_neg, shift_shift, neg_add_cancel, shift_zero]

private theorem first_unique {n : ℕ} {p x y : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hx : Valid n x) (hy : Valid n y) (hsx : First n p x) (hsy : First n p y)
    {j : ℤ} (he : shift p x j = y) : x = y := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · apply False.elim
    apply hsx
    have hback : shift p y (-j) = x := by rw [← he, shift_shift, add_neg_cancel, shift_zero]
    have hle := (steps_iff hp hprim hy).mp
      (show Valid n (shift p y ((-j).toNat : ℤ)) by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -j), hback] using hx)
    have hv := (steps_iff hp hprim hy).mpr
      (show (-j-1).toNat ≤ steps n p y by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ -j-1), show -j-1 = -j + -1 by ring,
      ← shift_shift, hback] at hv
  · rwa [hj, shift_zero] at he
  · apply False.elim
    apply hsy
    have hle := (steps_iff hp hprim hx).mp
      (show Valid n (shift p x (j.toNat : ℤ)) by simpa [Int.toNat_of_nonneg hj.le, he] using hy)
    have hv := (steps_iff hp hprim hx).mpr
      (show (j-1).toNat ≤ steps n p x by omega)
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ j-1), show j-1 = j + -1 by ring,
      ← shift_shift, he] at hv

private theorem proportional_shift {p x y : Vec} (hp : Primitive p) {l k : ℤ}
    (hl : l ≠ 0) (h : ∀ i, l * (y i - x i) = k * p i) :
    ∃ j : ℤ, shift p x j = y := by
  obtain ⟨w,hw⟩ := hp
  let j : ℤ := ∑ i, (y i - x i) * w i
  have hk : l * j = k := by
    calc
      l * j = ∑ i, (l * (y i - x i)) * w i := by
        simp only [j, Finset.mul_sum, mul_assoc]
      _ = k * ∑ i, p i * w i := by
        simp only [h, Finset.mul_sum, mul_assoc]
      _ = k := by rw [hw, mul_one]
  refine ⟨j, ?_⟩
  funext i
  have hi : l * ((y i - x i) - j * p i) = 0 := by
    rw [mul_sub, h, ← mul_assoc, hk, sub_self]
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hl)
  simp only [shift]
  omega



private def positivePart (p : Vec) : Vec := fun i => (p i).toNat

private def mass (p : Vec) : ℕ :=
  (p 0).toNat + (p 1).toNat + (p 2).toNat + (p 3).toNat

private theorem sum_positivePart (p : Vec) : ∑ i, positivePart p i = mass p := by
  simp [positivePart, mass, Fin.sum_univ_four]

private theorem mass_neg {p : Vec} (hp : Balanced p) : mass (-p) = mass p := by
  have h : ∑ i, (positivePart p i - positivePart (-p) i) = (0 : ℤ) := by
    calc
      _ = ∑ i, p i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [positivePart, Pi.neg_apply]
        omega
      _ = 0 := hp
  rw [Finset.sum_sub_distrib, sum_positivePart, sum_positivePart] at h
  omega

private def isFirst (p x : Vec) : Bool :=
  decide (x 0 < p 0) || decide (x 1 < p 1) || decide (x 2 < p 2) || decide (x 3 < p 3)

private theorem isFirst_iff {n : ℕ} {p x : Vec} (hp : Balanced p) (hx : Valid n x) :
    isFirst p x = true ↔ First n p x := by
  unfold First Valid
  rw [shift_sum hp, hx.2]
  simp only [and_true, not_forall, not_le, shift, neg_mul, one_mul, isFirst,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((h | h) | h) | h)
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> dsimp at hi <;> omega

private def roots (n : ℕ) (p : Vec) : List Vec := (points n).filter (isFirst p)

private theorem mem_roots {n : ℕ} {p x : Vec} (hp : Balanced p) :
    x ∈ roots n p ↔ Valid n x ∧ First n p x := by
  simp only [roots, List.mem_filter, mem_points]
  constructor
  · exact fun ⟨hx,h⟩ => ⟨hx,(isFirst_iff hp hx).mp h⟩
  · exact fun ⟨hx,h⟩ => ⟨hx,(isFirst_iff hp hx).mpr h⟩

private theorem nodup_roots (n : ℕ) (p : Vec) : (roots n p).Nodup :=
  (nodup_points n).filter _

private def largeRoots (n : ℕ) (p : Vec) : List Vec :=
  if mass p ≤ n then
    ((points (n - mass p)).map (fun x => x + positivePart (-p))).filter (isFirst p)
  else []

private theorem nodup_largeRoots (n : ℕ) (p : Vec) : (largeRoots n p).Nodup := by
  unfold largeRoots
  split
  · apply List.Nodup.filter
    exact (nodup_points _).map (add_left_injective _)
  · exact List.nodup_nil

private theorem mem_largeRoots {n : ℕ} {p r : Vec} (hp : Balanced p) (hprim : Primitive p) :
    r ∈ largeRoots n p ↔ r ∈ roots n p ∧ 0 < steps n p r := by
  have hpart (x : Vec) :
      (∀ i, 0 ≤ (x - positivePart (-p)) i) ↔
        ((∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ shift p x 1 i)) := by
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hi := h i
        simp only [Pi.sub_apply, positivePart, Pi.neg_apply] at hi
        omega
      · have hi := h i
        simp only [Pi.sub_apply, positivePart, Pi.neg_apply] at hi
        simp only [shift, one_mul]
        omega
    · rintro ⟨h1,h2⟩ i
      have hi := h1 i
      have hj := h2 i
      simp only [shift, one_mul] at hj
      simp only [Pi.sub_apply, positivePart, Pi.neg_apply]
      omega
  constructor
  · intro hm
    unfold largeRoots at hm
    split at hm
    next hn =>
      simp only [List.mem_filter, List.mem_map, mem_points] at hm
      obtain ⟨⟨x,hx,he⟩,hf⟩ := hm
      have hsum : ∑ i, r i = n := by
        rw [← he, show (∑ i, (x + positivePart (-p)) i) =
          (∑ i, x i) + ∑ i, positivePart (-p) i by simp [Finset.sum_add_distrib],
          hx.2, sum_positivePart, mass_neg hp]
        omega
      have he' : r - positivePart (-p) = x := by rw [← he, add_sub_cancel_right]
      obtain ⟨hr,hstep⟩ := (hpart r).mp (he'.symm ▸ hx.1)
      have hv : Valid n r := ⟨hr,hsum⟩
      have hy : Valid n (shift p r 1) := ⟨hstep, by rwa [shift_sum hp]⟩
      exact ⟨(mem_roots hp).mpr ⟨hv,(isFirst_iff hp hv).mp hf⟩,
        (steps_iff (j := 1) hp hprim hv).mp hy⟩
    next => simp at hm
  · rintro ⟨hr,hj⟩
    obtain ⟨hr,hf⟩ := (mem_roots hp).mp hr
    let x := r - positivePart (-p)
    have hy := (steps_iff (j := 1) hp hprim hr).mpr hj
    have hx : ∀ i, 0 ≤ x i := (hpart r).mpr ⟨hr.1,hy.1⟩
    have hs : ∑ i, x i = (n : ℤ) - mass p := by
      simp only [x, Pi.sub_apply, Finset.sum_sub_distrib, hr.2, sum_positivePart, mass_neg hp]
    have hs' : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    have hn : mass p ≤ n := by omega
    have hxn : Valid (n - mass p) x := ⟨hx,by omega⟩
    rw [largeRoots, if_pos hn, List.mem_filter, List.mem_map]
    exact ⟨⟨x,mem_points.mpr hxn,sub_add_cancel _ _⟩,(isFirst_iff hp hr).mpr hf⟩

private def chain (n : ℕ) (p r : Vec) : List (Vec × ℕ) :=
  (List.range (steps n p r + 1)).map fun (j : ℕ) => (shift p r j, j)

private theorem mem_chain {n : ℕ} {p r x : Vec} {j : ℕ} :
    (x,j) ∈ chain n p r ↔ j ≤ steps n p r ∧ x = shift p r j := by
  simp only [chain, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,h,rfl⟩
    exact ⟨by omega,h.symm⟩
  · rintro ⟨hj,rfl⟩
    exact ⟨j,by omega,rfl,rfl⟩

private theorem shift_injective {p : Vec} (hprim : Primitive p) (x : Vec) :
    Function.Injective (shift p x) := by
  intro j k h
  obtain ⟨w,hw⟩ := hprim
  have hcoord : ∀ i, j * p i = k * p i := by
    intro i
    have := congrFun h i
    simpa [shift] using this
  calc
    j = ∑ i, (j * p i) * w i := by
      simp only [mul_assoc, ← Finset.mul_sum, hw, mul_one]
    _ = ∑ i, (k * p i) * w i := by simp only [hcoord]
    _ = k := by simp only [mul_assoc, ← Finset.mul_sum, hw, mul_one]

private theorem shared_point {n : ℕ} {p r s x : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hr : r ∈ roots n p) (hs : s ∈ roots n p) {j k : ℕ}
    (hxr : (x,j) ∈ chain n p r) (hxs : (x,k) ∈ chain n p s) : r = s := by
  obtain ⟨hr,hfr⟩ := (mem_roots hp).mp hr
  obtain ⟨hs,hfs⟩ := (mem_roots hp).mp hs
  apply first_unique hp hprim hr hs hfr hfs (j := (j : ℤ)-k)
  rw [sub_eq_add_neg, ← shift_shift, ← (mem_chain.mp hxr).2, (mem_chain.mp hxs).2,
    shift_shift, add_neg_cancel, shift_zero]

private theorem chains_perm {n : ℕ} {p : Vec} (hp : Balanced p) (hprim : Primitive p) :
    ((roots n p).flatMap fun r => (chain n p r).map Prod.fst).Perm (points n) := by
  apply (List.perm_ext_iff_of_nodup ?_ (nodup_points n)).mpr
  · intro x
    simp only [List.mem_flatMap, List.mem_map, mem_points]
    constructor
    · rintro ⟨r,hr,⟨x,j⟩,hj,rfl⟩
      obtain ⟨hle,he⟩ := mem_chain.mp hj
      exact he.symm ▸ (steps_iff hp hprim ((mem_roots hp).mp hr).1).mpr hle
    · intro hx
      let j := steps n (-p) x
      let r := shift (-p) x j
      obtain ⟨hr,hfr,he⟩ := first_root hp hprim hx
      exact ⟨r,(mem_roots hp).mpr ⟨hr,hfr⟩,(x,j),
        mem_chain.mpr ⟨(steps_iff hp hprim hr).mp (he.symm ▸ hx),he.symm⟩,rfl⟩
  · apply nodupFlat
    · exact nodup_roots n p
    · intro r hr
      rw [chain, List.map_map]
      apply List.nodup_range.map
      intro j k h
      exact Int.ofNat_inj.mp (shift_injective hprim r h)
    · intro r s hr hs hrs x hxr hxs
      simp only [List.mem_map] at hxr hxs
      obtain ⟨⟨x',j⟩,hj,rfl⟩ := hxr
      obtain ⟨⟨y,k⟩,hk,hxy⟩ := hxs
      change y = x' at hxy
      subst y
      exact hrs (shared_point hp hprim hr hs hj hk)

private def group (n : ℕ) (p : Vec) (δ : ℕ) (r : Vec) : Group :=
  (r, (chain n p r).map fun (x,j) => (x,j*δ))



private def fastFact (n : ℕ) : ℕ :=
  if n ≤ 36 then (57771453670082629390008931767049586465961174492643283647177694226612938196754064066229826250368353753085298927707821053034591878641080255909786709066424795033084937050329760970317231958079274598720684189341920693669843001354151299350935766600137897183789297732399369689588163299462705853353821441736605564020840324066836413124926526271880317451807660057363940088543584614815885147395129070319808773710762029998603049306338578620176196828003739660681118036760584328163759509332916094478750482659549267929793272549684908192655708107975856883685160551786957980180139895161733412944454182102756434200624141824880350657375881461444165627477547349876032328497547285783687261590518866422045649027097026366670571953084525083543129548904571273482924154299713885825027761836866133022512330501287229162399891956499758293873369871392184173243100803309366514645014510137300594437160142178482173863351447192195599711781989108079449305649186827447534320298643321553388511305226110050385572212718063794921801560634089067571097333938494813227289321291465872801615261679638160104064804202351425436142679905837200973919304485357684591103966678585410079389548742647038842850618320798771560592109235263468703393426443171450770125841325458569032493364141931552266469754139375951832943313149649307365042461635130633522184467638080879550252419680669837348190092146655540437663731547697084997576105043857315492177390645902831872059029183168141930587911956183306298855102323450812893180100419723462396671275869739712441665417076449535841343120194035625298942076475588401792633471500289 >>> (140*n)) % (1 <<< 140) else n.factorial

private theorem fastFact_eq (n : ℕ) : fastFact n = n.factorial := by
  by_cases h : n ≤ 36
  · interval_cases n <;> decide +kernel
  · exact if_neg h

private def coefficient (n : ℕ) (x : Vec) : ℕ :=
  fastFact n / (fastFact (x 0).toNat * fastFact (x 1).toNat *
    fastFact (x 2).toNat * fastFact (x 3).toNat)

private def chooseCoefficient (n : ℕ) (x : Mono) : ℕ :=
  n.choose x.2.2 * (n-x.2.2).choose x.2.1 * (n-x.2.2-x.2.1).choose x.1

private theorem coefficient_eq_choose {n : ℕ} {x : Vec} (hx : Valid n x) :
    coefficient n x = chooseCoefficient n (dropCoords x) := by
  let a := (x 0).toNat
  let b := (x 1).toNat
  let c := (x 2).toNat
  let d := (x 3).toNat
  have hs := hx.2
  rw [Fin.sum_univ_four] at hs
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  have hd : n-c-b-a = d := by dsimp [a,b,c,d]; omega
  have hc : c ≤ n := by dsimp [c]; omega
  have hb : b ≤ n-c := by dsimp [b,c]; omega
  have ha : a ≤ n-c-b := by dsimp [a,b,c]; omega
  have e1 := Nat.choose_mul_factorial_mul_factorial hc
  have e2 := Nat.choose_mul_factorial_mul_factorial hb
  have e3 := Nat.choose_mul_factorial_mul_factorial ha
  rw [hd] at e3
  unfold coefficient
  simp only [fastFact_eq]
  change n.factorial / (a.factorial*b.factorial*c.factorial*d.factorial) =
    n.choose c * (n-c).choose b * (n-c-b).choose a
  rw [← e1, ← e2, ← e3]
  have hden : 0 < a.factorial*b.factorial*c.factorial*d.factorial := by positivity
  rw [show n.choose c * c.factorial *
      ((n-c).choose b * b.factorial * ((n-c-b).choose a * a.factorial * d.factorial)) =
      (n.choose c * (n-c).choose b * (n-c-b).choose a) *
      (a.factorial*b.factorial*c.factorial*d.factorial) by ring]
  exact Nat.mul_div_cancel _ hden

private theorem pow_bound : (1 <<< 1024 : ℕ) = 2^1024 := by
  rw [Nat.shiftLeft_eq, one_mul]

private theorem coefficient_bound {n : ℕ} {x : Vec} (hn : n ≤ 36) (hx : Valid n x) :
    coefficient n x ≤ 2^108 := by
  rw [coefficient_eq_choose hx]
  rcases dropCoords x with ⟨a,b,c⟩
  simp only [chooseCoefficient]
  have H (m k : ℕ) (hm : m ≤ n) : m.choose k ≤ 2^n :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hm)
  have h1 := H n c le_rfl
  have h2 := H (n-c) b (by omega)
  have h3 := H (n-c-b) a (by omega)
  calc
    _ ≤ (2^n * 2^n) * 2^n := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ = 2^(n+n+n) := by rw [pow_add, pow_add]
    _ ≤ 2^108 := Nat.pow_le_pow_right (by decide) (by omega)

private theorem coefficient_small {n : ℕ} {x : Vec} (hn : n ≤ 36) (hx : Valid n x) :
    coefficient n x < (1 <<< 1024 : ℕ) :=
  (coefficient_bound hn hx).trans_lt
    (pow_bound.symm ▸ Nat.pow_lt_pow_right (by decide) (show 108 < 1024 by decide))

private def weight (x : ℕ) : ℕ := (Nat.digits 2 x).sum

private theorem weight_split (x k : ℕ) :
    weight x = weight (x % 2^k) + weight (x / 2^k) := by
  let a := x % 2^k
  let b := x / 2^k
  have hm : a < 2^k := Nat.mod_lt _ (by positivity)
  have hx : a + 2^k * b = x := Nat.mod_add_div _ _
  have hl : (Nat.digits 2 a).length ≤ k := (Nat.digits_length_le_iff (by decide) a).mpr hm
  change weight x = weight a + weight b
  by_cases hb : b = 0
  · have ha : a = x := by simpa [hb] using hx
    simp [ha, hb, weight]
  · have he := Nat.digits_append_zeroes_append_digits (b := 2)
      (n := a) (m := b) (k := k - (Nat.digits 2 a).length) (by decide) (Nat.pos_of_ne_zero hb)
    rw [Nat.add_sub_of_le hl, hx] at he
    unfold weight
    rw [← he]
    simp

/-- The popcount of each byte is stored in a four-bit field. -/
private def byteWeight (x : ℕ) : ℕ :=
  (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4*x)) % 16

private theorem byteWeight_eq (x : ℕ) (hx : x < 256) : byteWeight x = weight x := by
  interval_cases x <;> decide +kernel

private def fastWeight : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => if x = 0 then 0 else byteWeight (x % 256) + fastWeight k (x / 256)

private theorem fastWeight_eq (k x : ℕ) (hx : x < 256^k) :
    fastWeight k x = weight x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, fastWeight, weight]
  | succ k ih =>
    by_cases h : x = 0
    · simp [h, fastWeight, weight]
    · rw [fastWeight, if_neg h, byteWeight_eq _ (Nat.mod_lt _ (by decide)), ih]
      · simpa only [show (2:ℕ)^8 = 256 by decide] using (weight_split x 8).symm
      · exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hx)

private theorem fastWeight128_eq {x : ℕ} (hx : x < (1 <<< 1024 : ℕ)) :
    fastWeight 128 x = weight x := by
  apply fastWeight_eq
  rw [show (256 : ℕ)^128 = (1 <<< 1024 : ℕ) by rw [pow_bound, show (256:ℕ) = 2^8 by decide, ← pow_mul]]
  exact hx

private def block (n : ℕ) (g : Group) : ℕ :=
  (g.2.map fun (x,t) => coefficient n x <<< t).sum

private theorem weight_xor (a b : ℕ) :
    weight (a ^^^ b) % 2 = (weight a + weight b) % 2 := by
  generalize hm : a+b = m
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    by_cases h : a+b = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha,hb,weight]
    · have hd : a/2+b/2 < m := by omega
      have hh := ih _ hd (a := a/2) (b := b/2) rfl
      have he (x : ℕ) : weight x = x % 2 + weight (x / 2) := by
        have he' : weight (x % 2) = x % 2 := by
          rcases Nat.mod_two_eq_zero_or_one x with h' | h' <;> rw [h'] <;> decide +kernel
        simpa only [pow_one, he'] using weight_split x 1
      rw [he (a ^^^ b), Nat.xor_div_two, Nat.xor_mod_two_eq, he a, he b]
      omega

private def xorSum (xs : List ℕ) : ℕ := xs.foldl (· ^^^ ·) 0

private theorem xorSum_correct (xs : List ℕ) :
    weight (xorSum xs) % 2 = (xs.map weight).sum % 2 := by
  have helper (z : ℕ) (ys : List ℕ) :
      weight (ys.foldl (· ^^^ ·) z) % 2 = (weight z + (ys.map weight).sum) % 2 := by
    induction ys generalizing z with
    | nil => simp
    | cons h t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have he := weight_xor z h
      omega
  simpa [xorSum,weight] using helper 0 xs

private theorem xorSum_small {xs : List ℕ} (h : ∀ x ∈ xs, x < (1 <<< 1024 : ℕ)) :
    xorSum xs < (1 <<< 1024 : ℕ) := by
  simp only [pow_bound] at *
  have helper (z : ℕ) (ys : List ℕ) (hz : z < 2^1024) (hy : ∀ y ∈ ys, y < 2^1024) :
      ys.foldl (· ^^^ ·) z < 2^1024 := by
    induction ys generalizing z with
    | nil => exact hz
    | cons y ys ih =>
      exact ih _ (Nat.xor_lt_two_pow hz (hy y (by simp))) (fun a ha => hy a (by simp [ha]))
  exact helper 0 xs (Nat.two_pow_pos _) h

private def parity (x : ℕ) : ℕ := fastWeight 128 x % 2

private theorem parity_xorSum {xs : List ℕ} (h : ∀ x ∈ xs, x < (1 <<< 1024 : ℕ)) :
    parity (xorSum xs) = (xs.map weight).sum % 2 := by
  rw [parity, fastWeight128_eq (xorSum_small h)]
  exact xorSum_correct xs


private def plainVals (n : ℕ) (p : Vec) : List ℕ :=
  (largeRoots n p).flatMap fun r => (chain n p r).map fun t => coefficient n t.1

private def baseline (n : ℕ) : ℕ :=
  parity (xorSum ((points n).map (coefficient n)))

private theorem baseline_correct {n : ℕ} (hn : n ≤ 36) :
    baseline n = ((points n).map fun x => weight (coefficient n x)).sum % 2 := by
  unfold baseline
  rw [parity_xorSum]
  · simp [List.map_map, Function.comp_def]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact coefficient_small hn (mem_points.mp hy)

/-- The baseline parity for degrees 0 through 36. -/
private def baseParity (n : ℕ) : ℕ :=
  if n = 0 ∨ n = 24 ∨ n = 32 ∨ n = 36 then 1 else 0

private def check (n : ℕ) (p : Vec) (δ : ℕ) : Bool :=
  let bs := (largeRoots n p).map fun r => block n (group n p δ r)
  bs.all (fun b => decide (b < (1 <<< 1024 : ℕ))) &&
    decide ((baseParity n + parity (xorSum bs)) % 2 ≠ parity (xorSum (plainVals n p)))


private def reindex (σ : Equiv.Perm (Fin 4)) (x : Vec) : Vec := x ∘ σ

private theorem reindex_injective (σ : Equiv.Perm (Fin 4)) :
    Function.Injective (reindex σ) := by
  intro x y h
  funext i
  simpa [reindex] using congrFun h (σ.symm i)

private theorem valid_reindex (σ : Equiv.Perm (Fin 4)) {n : ℕ} {x : Vec} (hx : Valid n x) :
    Valid n (reindex σ x) :=
  ⟨fun i => hx.1 (σ i), (Equiv.sum_comp σ x).trans hx.2⟩

private theorem balanced_reindex (σ : Equiv.Perm (Fin 4)) {p : Vec} (hp : Balanced p) :
    Balanced (reindex σ p) := (Equiv.sum_comp σ p).trans hp

private theorem primitive_reindex (σ : Equiv.Perm (Fin 4)) {p : Vec} (hp : Primitive p) :
    Primitive (reindex σ p) := by
  obtain ⟨w,hw⟩ := hp
  exact ⟨reindex σ w, (Equiv.sum_comp σ (fun i => p i * w i)).trans hw⟩

private theorem mass_reindex (σ : Equiv.Perm (Fin 4)) (p : Vec) :
    mass (reindex σ p) = mass p := by
  rw [← Int.ofNat_inj, ← sum_positivePart, ← sum_positivePart]
  exact Equiv.sum_comp σ (positivePart p)

private theorem coefficient_reindex (σ : Equiv.Perm (Fin 4)) (n : ℕ) (x : Vec) :
    coefficient n (reindex σ x) = coefficient n x := by
  have h := Equiv.prod_comp σ (fun i => (x i).toNat.factorial)
  rw [Fin.prod_univ_four, Fin.prod_univ_four] at h
  simpa [coefficient, fastFact_eq, reindex, mul_assoc] using congrArg (fun d => n.factorial / d) h

private theorem points_perm_reindex (σ : Equiv.Perm (Fin 4)) (n : ℕ) :
    ((points n).map (reindex σ)).Perm (points n) := by
  refine (List.perm_ext_iff_of_nodup ((nodup_points n).map (reindex_injective σ))
    (nodup_points n)).mpr ?_
  intro x
  rw [List.mem_map, mem_points]
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact valid_reindex σ (mem_points.mp hy)
  · intro hx
    exact ⟨reindex σ.symm x, mem_points.mpr (valid_reindex σ.symm hx), by
      funext i
      simp [reindex]⟩

private def reindexGroup (σ : Equiv.Perm (Fin 4)) (g : Group) : Group :=
  (reindex σ g.1, g.2.map fun t => (reindex σ t.1,t.2))

private theorem block_reindex (σ : Equiv.Perm (Fin 4)) (n : ℕ) (g : Group) :
    block n (reindexGroup σ g) = block n g := by
  simp [block, reindexGroup, List.map_map, Function.comp_def, coefficient_reindex]



private theorem sum_fix_mod_two {α : Type*} [DecidableEq α] (s : Finset α) (e : α → α)
    (f : α → ZMod 2) (hm : ∀ x ∈ s, e x ∈ s) (hi : ∀ x ∈ s, e (e x) = x)
    (hf : ∀ x ∈ s, f (e x) = f x) :
    ∑ x ∈ s, f x = ∑ x ∈ s.filter (fun y => e y = y), f x := by
  have hz : ∑ x ∈ s.filter (fun y => e y ≠ y), f x = 0 := by
    refine Finset.sum_involution (fun x _ => e x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hf x (Finset.mem_filter.mp hx).1, ← two_mul]
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
    · intro x hx _
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      obtain ⟨hs,hne⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm x hs, by simpa only [hi x hs] using Ne.symm hne⟩
    · intro x hx
      exact hi x (Finset.mem_filter.mp hx).1
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun y => e y = y), hz, add_zero]

private def pairSwapA : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
private def pairSwapB : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

private theorem pairSwapAA (i : Fin 4) : pairSwapA (pairSwapA i) = i := by
  fin_cases i <;> decide
private theorem pairSwapBB (i : Fin 4) : pairSwapB (pairSwapB i) = i := by
  fin_cases i <;> decide
private theorem pairSwapAB (i : Fin 4) : pairSwapA (pairSwapB i) = pairSwapB (pairSwapA i) := by
  fin_cases i <;> decide

private theorem orbit_sum (n : ℕ) :
    ((points n).map fun x => weight (coefficient n x)).sum % 2 =
      if n % 4 = 0 then weight (coefficient n (fun _ => (n / 4 : ℕ))) % 2 else 0 := by
  classical
  let s := (points n).toFinset
  let e := reindex pairSwapA
  let g := reindex pairSwapB
  let s₁ := s.filter (fun x => e x = x)
  let s₂ := s₁.filter (fun x => g x = x)
  let f : Vec → ZMod 2 := fun x => (weight (coefficient n x) : ℕ)
  have hS {x : Vec} : x ∈ s ↔ Valid n x := by simp [s,mem_points]
  have hem (x : Vec) (hx : x ∈ s) : e x ∈ s :=
    hS.mpr (valid_reindex pairSwapA (hS.mp hx))
  have hei (x : Vec) (_ : x ∈ s) : e (e x) = x := by
    funext i
    simp [e, reindex, pairSwapAA]
  have hgm (x : Vec) (hx : x ∈ s₁) : g x ∈ s₁ := by
    obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hS.mpr (valid_reindex pairSwapB (hS.mp hs)),?_⟩
    funext i
    have hxi := congrFun hx (pairSwapB i)
    simpa only [e,g,reindex,Function.comp_apply,pairSwapAB] using hxi
  have hgi (x : Vec) (_ : x ∈ s₁) : g (g x) = x := by
    funext i
    simp [g, reindex, pairSwapBB]
  have heq : ∑ x ∈ s, f x = ∑ x ∈ s₂, f x :=
    (sum_fix_mod_two _ _ _ hem hei
      (fun x _ => by simp only [f,e,coefficient_reindex])).trans
      (sum_fix_mod_two _ _ _ hgm hgi (fun x _ => by simp only [f,g,coefficient_reindex]))
  have hs₂ (x : Vec) : x ∈ s₂ ↔ Valid n x ∧ ∀ i, x i = x 0 := by
    simp only [s₂,s₁,Finset.mem_filter,hS]
    constructor
    · rintro ⟨⟨hv,ha⟩,hb⟩
      have h1 : x 1 = x 0 := congrFun ha 0
      have h2 : x 2 = x 0 := congrFun hb 0
      have h3 : x 3 = x 2 := congrFun ha 2
      exact ⟨hv,fun i => by fin_cases i <;> first | rfl | assumption | exact h3.trans h2⟩
    · rintro ⟨hv,hx⟩
      exact ⟨⟨hv,by funext i; exact (hx _).trans (hx i).symm⟩,
        by funext i; exact (hx _).trans (hx i).symm⟩
  have hc {x : Vec} (hx : x ∈ s₂) : n % 4 = 0 ∧ x = (fun _ => ((n/4 : ℕ) : ℤ)) := by
    obtain ⟨hv,hx⟩ := (hs₂ x).mp hx
    have he := hv.2
    rw [Fin.sum_univ_four, hx 1, hx 2, hx 3] at he
    have h0 := hv.1 0
    exact ⟨by omega,by funext i; rw [hx i]; omega⟩
  have hs' : ∑ x ∈ s₂, f x =
      if n % 4 = 0 then f (fun _ => ((n/4 : ℕ) : ℤ)) else 0 := by
    by_cases h : n % 4 = 0
    · rw [if_pos h]
      have hSet : s₂ = {fun _ => ((n/4 : ℕ) : ℤ)} := by
        ext x
        rw [Finset.mem_singleton]
        constructor
        · exact fun hx => (hc hx).2
        · rintro rfl
          apply (hs₂ _).mpr
          refine ⟨⟨fun _ => Int.natCast_nonneg _,?_⟩,fun _ => rfl⟩
          rw [Fin.sum_univ_four]
          omega
      rw [hSet, Finset.sum_singleton]
    · rw [if_neg h]
      have hSet : s₂ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun x hx => h (hc hx).1)
      rw [hSet, Finset.sum_empty]
  have hlist : s.toList.Perm (points n) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (nodup_points n)).mpr ?_
    intro x
    simp [s]
  have hleft : ∑ x ∈ s, f x = (↑(((points n).map fun x => weight (coefficient n x)).sum) : ZMod 2) := by
    have he := (hlist.map f).sum_eq
    rw [Finset.sum_map_toList] at he
    simpa only [f, Nat.cast_list_sum, List.map_map, Function.comp_def] using he
  rw [hleft] at heq
  split
  next hn =>
    rw [hs',if_pos hn] at heq
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp heq
  next hn =>
    rw [hs',if_neg hn] at heq
    have hzero : (↑(((points n).map fun x => weight (coefficient n x)).sum) : ZMod 2) =
        ((0 : ℕ) : ZMod 2) := by simpa using heq
    simpa using (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hzero

private theorem baseParity_correct (n : ℕ) (hn : n ≤ 36) : baseParity n = baseline n := by
  rw [baseline_correct hn, orbit_sum]
  interval_cases n <;> decide +kernel


private def Cert (n : ℕ) (p : Vec) (δ : ℕ) : Prop :=
  ∃ gs : List Group,
    (gs.flatMap fun g => g.2.map Prod.fst).Perm (points n) ∧
    gs.Pairwise (fun g h =>
      ¬ ∃ l k : ℤ, l ≠ 0 ∧ ∀ i, l * (h.1 i - g.1 i) = k * p i) ∧
    (∀ g ∈ gs, Valid n g.1 ∧ block n g < (1 <<< 1024 : ℕ) ∧
      ∀ t ∈ g.2, Valid n t.1 ∧ ∃ j : ℕ, j ≤ n ∧ t.1 = shift p g.1 j ∧ t.2 = j*δ) ∧
    Odd (gs.map fun g => weight (block n g)).sum

private theorem sum_flatMap' {α : Type} (f : α → List ℕ) (xs : List α) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem chain_no_step {n : ℕ} {p r : Vec} (h : steps n p r = 0) :
    chain n p r = [(r,0)] := by
  simp [chain, h, List.range_succ, shift_zero]

private theorem check_sound {n δ : ℕ} {p : Vec} (hn : n ≤ 36)
    (hp : Balanced p) (hprim : Primitive p) (hcheck : check n p δ = true) :
    Cert n p δ := by
  let f := group n p δ
  let rs := roots n p
  let lr := largeRoots n p
  let sr := rs.filter (fun r => decide (steps n p r = 0))
  let w₀ := fun r => ((chain n p r).map fun t => weight (coefficient n t.1)).sum
  let w₁ := fun r => weight (block n (f r))
  let b := fun r => block n (f r)
  have hpart : (sr ++ lr).Perm rs := by
    have he := List.filter_append_perm (fun r => decide (steps n p r = 0)) rs
    apply List.Perm.trans _ he
    apply List.Perm.append_left
    apply (List.perm_ext_iff_of_nodup (nodup_largeRoots n p) ((nodup_roots _ _).filter _)).mpr
    intro r
    simp [mem_largeRoots hp hprim, Nat.pos_iff_ne_zero]
  change ((lr.map b).all (fun b => decide (b < (1 <<< 1024 : ℕ))) &&
    decide ((baseParity n + parity (xorSum (lr.map b))) % 2 ≠
      parity (xorSum (plainVals n p)))) = true at hcheck
  obtain ⟨hbound,hmod⟩ := Bool.and_eq_true_iff.mp hcheck
  have hlb (r : Vec) (hr : r ∈ lr) : b r < (1 <<< 1024 : ℕ) := by
    exact of_decide_eq_true (List.all_eq_true.mp hbound _ (List.mem_map.mpr ⟨r,hr,rfl⟩))
  have eqlr₀ : parity (xorSum (plainVals n p)) = (lr.map w₀).sum % 2 := by
    rw [parity_xorSum]
    · simp only [plainVals, List.map_flatMap, sum_flatMap', lr, w₀, List.map_map,
        Function.comp_def]
    · intro c hc
      obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp hc
      obtain ⟨t,htc,rfl⟩ := List.mem_map.mp ht
      have hr' := ((mem_roots hp).mp ((mem_largeRoots hp hprim).mp hr).1).1
      obtain ⟨hj,he⟩ := show t.2 ≤ steps n p r ∧ t.1 = shift p r t.2 from mem_chain.mp htc
      exact coefficient_small hn (he.symm ▸ (steps_iff hp hprim hr').mpr hj)
  have eqlr₁ : parity (xorSum (lr.map b)) = (lr.map w₁).sum % 2 := by
    rw [parity_xorSum]
    · simp [List.map_map, Function.comp_def, w₁, b]
    · intro x hx
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
      exact hlb r hr
  have hbase :
      ((points n).map fun x => weight (coefficient n x)).sum = (rs.map w₀).sum := by
    have he := ((chains_perm (n := n) hp hprim).map (fun x => weight (coefficient n x))).sum_eq
    rw [List.map_flatMap, sum_flatMap'] at he
    simpa only [rs, w₀, List.map_map, Function.comp_def] using he.symm
  have hsingle : (sr.map w₀).sum = (sr.map w₁).sum := by
    congr 1
    apply List.map_congr_left
    intro r hr
    obtain ⟨_, hs⟩ := List.mem_filter.mp hr
    have he := chain_no_step (of_decide_eq_true hs)
    simp [w₀, w₁, f, block, group, he, Nat.shiftLeft_eq]
  have hs₀ := (hpart.map w₀).sum_eq
  have hs₁ := (hpart.map w₁).sum_eq
  simp only [List.map_append, List.sum_append] at hs₀ hs₁
  have hd : ((rs.map w₀).sum % 2 + (lr.map w₁).sum) % 2 ≠ (lr.map w₀).sum % 2 := by
    have hc := of_decide_eq_true hmod
    rw [eqlr₀, eqlr₁, baseParity_correct n hn, baseline_correct hn, hbase] at hc
    omega
  have hodd : Odd (rs.map w₁).sum := by
    rw [Nat.odd_iff]
    omega
  have hgs (r : Vec) (hr : r ∈ rs) : block n (f r) < (1 <<< 1024 : ℕ) := by
    by_cases hz : steps n p r = 0
    · simpa only [f, block, group, chain_no_step hz, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, zero_mul, Nat.shiftLeft_zero]
        using coefficient_small hn ((mem_roots hp).mp hr).1
    · exact hlb r ((mem_largeRoots hp hprim).mpr ⟨hr, Nat.pos_of_ne_zero hz⟩)
  refine ⟨rs.map f, ?_, ?_, ?_, by simpa only [List.map_map, Function.comp_def, w₁] using hodd⟩
  · simpa only [List.flatMap_map, List.map_map, f, rs, group, Function.comp_def] using chains_perm (n := n) hp hprim
  · rw [List.pairwise_map]
    apply (nodup_roots n p).pairwise_of_forall_ne
    rintro r hr s hs hrs ⟨l,k,hl,he⟩
    obtain ⟨j,hj⟩ := proportional_shift hprim hl he
    obtain ⟨hr,hfr⟩ := (mem_roots hp).mp hr
    obtain ⟨hs,hfs⟩ := (mem_roots hp).mp hs
    exact hrs (first_unique hp hprim hr hs hfr hfs hj)
  · intro g hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have hv := ((mem_roots hp).mp hr).1
    refine ⟨hv,hgs r hr,?_⟩
    intro t ht
    obtain ⟨⟨x,j⟩,hx,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hj,he⟩ := mem_chain.mp hx
    exact ⟨he.symm ▸ (steps_iff hp hprim hv).mpr hj,
      j,hj.trans (steps_le hp hprim hv),he,rfl⟩


private theorem cert_reindex (σ : Equiv.Perm (Fin 4)) {n δ : ℕ} {p : Vec}
    (h : Cert n p δ) : Cert n (reindex σ p) δ := by
  obtain ⟨gs,hperm,hpair,hgs,hodd⟩ := h
  refine ⟨gs.map (reindexGroup σ),?_,?_,?_,?_⟩
  · have he := ((hperm.map (reindex σ)).trans (points_perm_reindex σ n))
    simpa only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, reindexGroup] using he
  · rw [List.pairwise_map]
    apply hpair.imp
    rintro g h hgh ⟨l,k,hl,he⟩
    exact hgh ⟨l,k,hl,fun i => by simpa [reindexGroup,reindex] using he (σ.symm i)⟩
  · intro g hg
    obtain ⟨g,hmem,rfl⟩ := List.mem_map.mp hg
    obtain ⟨hv,hb,ht⟩ := hgs g hmem
    refine ⟨valid_reindex σ hv,by rwa [block_reindex],?_⟩
    intro t ht'
    obtain ⟨t,hmem',rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hv',j,hj,he,he'⟩ := ht t hmem'
    exact ⟨valid_reindex σ hv',j,hj,congrArg (reindex σ) he,he'⟩
  · simpa [List.map_map, Function.comp_def, block_reindex] using hodd

private def content (p : Vec) : ℕ := Int.gcd (Int.gcd (p 0) (p 1) : ℤ) (p 2)

private theorem content_dvd {p : Vec} (hp : Balanced p) (i : Fin 4) :
    (content p : ℤ) ∣ p i := by
  let a := Int.gcd (p 0) (p 1)
  have ha : (content p : ℤ) ∣ (a : ℤ) := Int.gcd_dvd_left _ _
  have h0 := ha.trans (Int.gcd_dvd_left (p 0) (p 1))
  have h1 := ha.trans (Int.gcd_dvd_right (p 0) (p 1))
  have h2 : (content p : ℤ) ∣ p 2 := Int.gcd_dvd_right _ _
  have h3 : (content p : ℤ) ∣ p 3 := by
    rw [show p 3 = -(p 0 + p 1 + p 2) by
      unfold Balanced at hp; rw [Fin.sum_univ_four] at hp; omega]
    exact dvd_neg.mpr (dvd_add (dvd_add h0 h1) h2)
  fin_cases i <;> assumption

private theorem content_bezout (p : Vec) : ∃ w : Vec, ∑ i, p i * w i = content p := by
  let a : ℤ := Int.gcd (p 0) (p 1)
  let b := Int.gcdA a (p 2)
  let c := Int.gcdB a (p 2)
  have e1 : a = p 0 * Int.gcdA (p 0) (p 1) + p 1 * Int.gcdB (p 0) (p 1) :=
    Int.gcd_eq_gcd_ab _ _
  have e2 : (content p : ℤ) = a*b + p 2*c := Int.gcd_eq_gcd_ab _ _
  refine ⟨![Int.gcdA (p 0) (p 1) * b, Int.gcdB (p 0) (p 1) * b, c, 0],?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three]
  change p 0 * (Int.gcdA (p 0) (p 1) * b) + p 1 * (Int.gcdB (p 0) (p 1) * b) +
    p 2 * c + p 3 * 0 = (content p : ℤ)
  rw [e2, e1]
  ring

private theorem content_one {p : Vec} (hp : Balanced p) (hprim : Primitive p) :
    content p = 1 := by
  obtain ⟨w,hw⟩ := hprim
  have hd : (content p : ℤ) ∣ 1 := hw ▸ Finset.dvd_sum (fun i _ =>
    dvd_mul_of_dvd_left (content_dvd hp i) _)
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd)

private theorem point_diff_mass {n : ℕ} {x y : Vec} (hx : Valid n x) (hy : Valid n y) :
    mass (x-y) ≤ n := by
  have hi (i : Fin 4) : positivePart (x-y) i ≤ x i := by
    have h := hx.1 i
    have h' := hy.1 i
    simp only [positivePart, Pi.sub_apply]
    omega
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hi i)
  rw [sum_positivePart, hx.2] at h
  exact Int.ofNat_le.mp h

private theorem normalize {q : Vec} {d : ℤ} (hq : Balanced q) (hnz : q ≠ 0)
    (hm : mass q ≤ 24) (hd : 0 ≤ d) (hd' : d < 42)
    (hlin : ∃ X Y Z : ℤ, q 0*X + q 1*Y + q 2*Z = d) :
    ∃ (g δ : ℕ) (p : Vec), 0 < g ∧ g ≤ 24 ∧ δ ≤ 41 ∧ (g : ℤ)*δ = d ∧
      Balanced p ∧ Primitive p ∧ mass p ≤ 24 ∧ (∀ i, (g : ℤ) * p i = q i) ∧ g = content q := by
  let g := content q
  have hg : 0 < g := by
    by_contra! h
    have he : g = 0 := by omega
    apply hnz
    funext i
    have hi := content_dvd hq i
    change (g : ℤ) ∣ q i at hi
    simpa [he] using hi
  let p : Vec := fun i => q i / (g : ℤ)
  have hmul (i : Fin 4) : (g : ℤ) * p i = q i := by
    exact Int.mul_ediv_cancel' (content_dvd hq i)
  have hbal : Balanced p := by
    unfold Balanced at *
    have hz : (g : ℤ) * (∑ i, p i) = 0 := by simp only [Finset.mul_sum, hmul, hq]
    exact (mul_eq_zero.mp hz).resolve_left (by omega)
  have hprim : Primitive p := by
    obtain ⟨w,hw⟩ := content_bezout q
    refine ⟨w, ?_⟩
    have he : (g : ℤ) * (∑ i, p i * w i) = (g : ℤ) * 1 := by
      simpa only [Finset.mul_sum, ← mul_assoc, hmul, mul_one] using hw
    exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) he
  have hpart (i : Fin 4) : positivePart p i ≤ positivePart q i := by
    have hi := hmul i
    simp only [positivePart]
    by_cases he : 0 ≤ p i
    · have hh := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ g by omega) he
      simp only [one_mul, hi] at hh
      omega
    · omega
  have hm' : mass p ≤ mass q := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hpart i)
    rw [sum_positivePart, sum_positivePart] at h
    exact Int.ofNat_le.mp h
  have hg' : g ≤ 24 := by
    obtain ⟨i,hi⟩ := exists_neg (balanced_neg hbal) (primitive_neg hprim)
    have he := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ p i by
      simp only [Pi.neg_apply] at hi; omega) (show (0 : ℤ) ≤ g by omega)
    rw [mul_one, hmul] at he
    have hpq : q i ≤ mass q := by
      have hh := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
        (show (0 : ℤ) ≤ positivePart q j by exact Int.natCast_nonneg _)) (Finset.mem_univ i)
      rw [sum_positivePart] at hh
      unfold positivePart at hh
      omega
    omega
  have hdiv : (g : ℤ) ∣ d := by
    obtain ⟨X,Y,Z,h⟩ := hlin
    rw [← h, ← hmul 0, ← hmul 1, ← hmul 2]
    exact ⟨p 0*X + p 1*Y + p 2*Z, by ring⟩
  let δ := (d / (g : ℤ)).toNat
  have hδ : (g : ℤ) * δ = d := by
    rw [show (δ : ℤ) = d / (g : ℤ) from Int.toNat_of_nonneg
      (Int.ediv_nonneg hd (Int.natCast_nonneg _))]
    exact Int.mul_ediv_cancel' hdiv
  have hδ' : δ ≤ 41 := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ g by omega) (Int.natCast_nonneg δ)
    rw [one_mul, hδ] at hh
    omega
  exact ⟨g,δ,p,hg,hg',hδ',hδ,hbal,hprim,hm'.trans hm,hmul,rfl⟩



private def coefficientRows (n : ℕ) (p : Vec) : List (List (ℕ × ℕ)) :=
  (largeRoots n p).map fun r => (chain n p r).map fun t => (coefficient n t.1,t.2)

private def rawParity (rows : List (List (ℕ × ℕ))) : ℕ :=
  parity (rows.foldl (fun z r => r.foldl (fun a t => a ^^^ t.1) z) 0)

private theorem rawParity_eq (rows : List (List (ℕ × ℕ))) :
    rawParity rows = parity (xorSum (rows.flatMap fun r => r.map Prod.fst)) := by
  simp only [rawParity, xorSum, List.foldl_flatMap, List.foldl_map]

private def checkRows (n : ℕ) (rows : List (List (ℕ × ℕ))) (δ : ℕ) : Bool :=
  let bs := rows.map fun r => (r.map fun t => t.1 <<< (t.2 * δ)).sum
  bs.all (fun b => decide (b < (1 <<< 1024 : ℕ))) &&
    decide ((baseParity n + parity (xorSum bs)) % 2 ≠ rawParity rows)

private theorem checkRows_eq (n : ℕ) (p : Vec) (δ : ℕ) :
    checkRows n (coefficientRows n p) δ = check n p δ := by
  simp only [checkRows, check, rawParity_eq, coefficientRows, plainVals, block, group,
    List.map_map, List.flatMap_map, Function.comp_def]



private abbrev Quad := ℤ × ℤ × ℤ × ℤ

private def coordinates (x : Vec) : Quad := (x 0,x 1,x 2,x 3)

private def coordinateCoefficient (n : ℕ) (a b c d : ℤ) : ℕ :=
  fastFact n / (fastFact a.toNat * fastFact b.toNat * fastFact c.toNat * fastFact d.toNat)

private def coordinateCap (n : ℕ) (p r : ℤ) : ℕ :=
  if p < 0 then r.toNat / (-p).toNat else n

private def coordinateRow (n : ℕ) (p r : Quad) : List (ℕ × ℕ) :=
  let cap := min (min (coordinateCap n p.1 r.1) (coordinateCap n p.2.1 r.2.1))
    (min (coordinateCap n p.2.2.1 r.2.2.1) (coordinateCap n p.2.2.2 r.2.2.2))
  (List.range (cap+1)).map fun j : ℕ =>
    (coordinateCoefficient n (r.1+j*p.1) (r.2.1+j*p.2.1)
      (r.2.2.1+j*p.2.2.1) (r.2.2.2+j*p.2.2.2),j)

private def coordinateFirst (p r : Quad) : Bool :=
  decide (r.1 < p.1) || decide (r.2.1 < p.2.1) ||
    decide (r.2.2.1 < p.2.2.1) || decide (r.2.2.2 < p.2.2.2)

private def coordinateRoot (p : Quad) (m : ℕ) (u : Mono) : Quad :=
  ((u.1 : ℤ) + (-p.1).toNat,
   (u.2.1 : ℤ) + (-p.2.1).toNat,
   (u.2.2 : ℤ) + (-p.2.2.1).toNat,
   (m : ℤ) - degree u + (-p.2.2.2).toNat)

private def directRows (n : ℕ) (p : Vec) : List (List (ℕ × ℕ)) :=
  let q := coordinates p
  let m := mass p
  if m ≤ n then
    (terms (n-m)).filterMap fun u =>
      let r := coordinateRoot q (n-m) u
      if coordinateFirst q r then some (coordinateRow n q r) else none
  else []

private theorem map_filter_map {α β γ : Type*} (f : α → β) (g : β → γ) (h : β → Bool) (xs : List α) :
    ((xs.map f).filter h).map g =
      xs.filterMap fun x => if h (f x) then some (g (f x)) else none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : h (f a) <;> simp [ha, ih]

private theorem coordinateRoot_eq (p : Vec) (m : ℕ) (u : Mono) :
    coordinateRoot (coordinates p) m u = coordinates (lift m u + positivePart (-p)) := by
  simp [coordinateRoot, coordinates, lift, positivePart]

private theorem coordinateFirst_eq (p r : Vec) :
    coordinateFirst (coordinates p) (coordinates r) = isFirst p r := rfl

private theorem coordinateRow_eq (n : ℕ) (p r : Vec) :
    coordinateRow n (coordinates p) (coordinates r) =
      (chain n p r).map fun t => (coefficient n t.1,t.2) := by
  simp [coordinateRow,coordinateCap,coordinateCoefficient,coordinates,chain,steps,cap,
    shift,coefficient,List.map_map,Function.comp_def] <;> rfl

private theorem directRows_eq (n : ℕ) (p : Vec) : directRows n p = coefficientRows n p := by
  unfold directRows coefficientRows largeRoots points
  dsimp only
  by_cases h : mass p ≤ n
  · simp only [h, if_true, List.map_map]
    rw [map_filter_map]
    simp only [coordinateRoot_eq, coordinateFirst_eq, coordinateRow_eq, Function.comp_apply]
  · simp [h]


/-- Pack one fixed-width lane for each possible displacement. -/
private def lanes (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | k+1, f => f 0 + (lanes w k (fun j => f (j+1)) <<< w)

private def getLane (w x δ : ℕ) : ℕ := (x >>> (w*δ)) % (1 <<< w)

private theorem extract_lanes {w k δ : ℕ} {f : ℕ → ℕ}
    (hδ : δ < k) (h : ∀ d < k, f d < 2^w) :
    getLane w (lanes w k f) δ = f δ := by
  induction k generalizing δ f with
  | zero => omega
  | succ k ih =>
    cases δ with
    | zero =>
      simp only [lanes, getLane, Nat.mul_zero, Nat.shiftRight_zero, Nat.shiftLeft_eq,
        one_mul, Nat.add_mul_mod_self_right]
      exact Nat.mod_eq_of_lt (h 0 (by omega))
    | succ δ =>
      have hb := h 0 (by omega)
      have hq :
          (f 0 + (lanes w k (fun j => f (j+1)) <<< w)) / 2^w =
            lanes w k (fun j => f (j+1)) := by
        rw [Nat.shiftLeft_eq, mul_comm (lanes w k _), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hb, zero_add]
      simp only [lanes, getLane, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
      rw [Nat.mul_succ, pow_add, mul_comm (2^(w*δ)), ← Nat.div_div_eq_div_mul]
      rw [show f 0 + lanes w k (fun j => f (j+1)) * 2^w =
        f 0 + (lanes w k (fun j => f (j+1)) <<< w) by rw [Nat.shiftLeft_eq], hq]
      simpa only [getLane, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul] using
        ih (δ := δ) (f := fun j => f (j+1)) (by omega) (fun d hd => h (d+1) (by omega))

private theorem lanes_zero (w k : ℕ) : lanes w k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lanes, ih, Nat.shiftLeft_eq]

private theorem lanes_add (w k : ℕ) (f g : ℕ → ℕ) :
    lanes w k (fun j => f j + g j) = lanes w k f + lanes w k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [lanes, ih, Nat.shiftLeft_eq]
    ring

private def repeatBit (gap : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + (repeatBit gap k <<< gap)

private theorem lanes_shift (w k j c : ℕ) :
    lanes w k (fun δ => c <<< (j*δ)) = c * repeatBit (w+j) k := by
  induction k generalizing c with
  | zero => simp [lanes, repeatBit]
  | succ k ih =>
    simp only [lanes, repeatBit, Nat.mul_zero, Nat.shiftLeft_zero]
    have h (d : ℕ) : c <<< (j*(d+1)) = (c <<< j) <<< (j*d) := by
      rw [Nat.mul_succ]
      simp only [Nat.shiftLeft_eq, pow_add]
      ring
    simp only [h, ih]
    simp only [Nat.shiftLeft_eq, mul_add, mul_one, pow_add]
    ring

private def repeatBitFast (gap k : ℕ) : ℕ :=
  ((1 <<< (gap*k)) - 1) / ((1 <<< gap) - 1)

private theorem repeatBitFast_eq (gap k : ℕ) (hg : 0 < gap) :
    repeatBitFast gap k = repeatBit gap k := by
  let b : ℕ := 2^gap
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  have hpred : b - 1 + 1 = b := Nat.sub_add_cancel (by omega)
  have hinv : repeatBit gap k * (b-1) + 1 = b^k := by
    induction k with
    | zero => simp [repeatBit]
    | succ k ih =>
      rw [repeatBit, Nat.shiftLeft_eq, pow_succ, ← ih]
      change ((1 + repeatBit gap k * b) * (b-1) + 1) =
        (repeatBit gap k * (b-1) + 1) * b
      calc
        _ = repeatBit gap k * (b-1) * b + (b-1+1) := by ring
        _ = _ := by rw [hpred]; ring
  unfold repeatBitFast
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul]
  change (b^k-1) / (b-1) = repeatBit gap k
  rw [← hinv, Nat.add_sub_cancel, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hb)]

private def packRow (w : ℕ) (r : List (ℕ × ℕ)) : ℕ :=
  (r.map fun t => t.1 * repeatBitFast (w+t.2) 42).sum

private def evalRow (r : List (ℕ × ℕ)) (δ : ℕ) : ℕ :=
  (r.map fun t => t.1 <<< (t.2 * δ)).sum

private theorem packRow_eq (w : ℕ) (hw : 0 < w) (r : List (ℕ × ℕ)) :
    packRow w r = lanes w 42 (evalRow r) := by
  have hf (j : ℕ) : repeatBitFast (w+j) 42 = repeatBit (w+j) 42 :=
    repeatBitFast_eq _ _ (by omega)
  induction r with
  | nil =>
    rw [show evalRow [] = (fun _ => 0) from rfl, lanes_zero]
    rfl
  | cons t r ih =>
    simp only [packRow, hf, List.map_cons, List.sum_cons] at ih ⊢
    rw [show evalRow (t::r) = (fun δ => (t.1 <<< (t.2*δ)) + evalRow r δ) from rfl,
      lanes_add, lanes_shift, ← ih]

private def orSum (xs : List ℕ) : ℕ := xs.foldl (· ||| ·) 0

private theorem orSum_bound {xs : List ℕ} {k : ℕ} :
    orSum xs < 2^k ↔ ∀ x ∈ xs, x < 2^k := by
  have helper (z : ℕ) (ys : List ℕ) :
      ys.foldl (· ||| ·) z < 2^k ↔ z < 2^k ∧ ∀ y ∈ ys, y < 2^k := by
    induction ys generalizing z with
    | nil => simp
    | cons h t ih =>
      simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hz,ht⟩
        exact ⟨Nat.left_le_or.trans_lt hz, Nat.right_le_or.trans_lt hz, ht⟩
      · rintro ⟨hz,hh,ht⟩
        exact ⟨Nat.or_lt_two_pow hz hh, ht⟩
  simpa [orSum, Nat.two_pow_pos] using helper 0 xs

private theorem extract_map_fold (w δ : ℕ) (xs : List ℕ) (op : ℕ → ℕ → ℕ)
    (h : ∀ a b, getLane w (op a b) δ = op (getLane w a δ) (getLane w b δ)) :
    getLane w (xs.foldl op 0) δ = (xs.map fun x => getLane w x δ).foldl op 0 := by
  have he (xs : List ℕ) (z : ℕ) :
      getLane w (xs.foldl op z) δ =
        (xs.map fun x => getLane w x δ).foldl op (getLane w z δ) := by
    induction xs generalizing z with
    | nil => rfl
    | cons x xs ih => simp only [List.foldl_cons, List.map_cons, ih, h]
  simpa [getLane, Nat.shiftRight_eq_div_pow] using he xs 0

private theorem extract_orSum (w δ : ℕ) (xs : List ℕ) :
    getLane w (orSum xs) δ = orSum (xs.map fun x => getLane w x δ) := by
  apply extract_map_fold
  intro a b
  simp only [getLane, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow,
    Nat.or_div_two_pow, Nat.or_mod_two_pow]

private theorem extract_xorSum (w δ : ℕ) (xs : List ℕ) :
    getLane w (xorSum xs) δ = xorSum (xs.map fun x => getLane w x δ) := by
  apply extract_map_fold
  intro a b
  simp only [getLane, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow,
    Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

private def checkPacked (w n : ℕ) (rows : List (List (ℕ × ℕ))) : ℕ → Bool :=
  let packed := rows.map (packRow w)
  let allOr := orSum packed
  let allXor := rows.foldl (fun z r => z ^^^ packRow w r) 0
  let raw := rawParity rows
  fun δ => (decide (w ≤ 1024) || decide (getLane w allOr δ < (1 <<< 1024 : ℕ))) &&
    decide ((baseParity n + parity (getLane w allXor δ)) % 2 ≠ raw)

private theorem checkPacked_eq (w n : ℕ) (hw : 0 < w) (rows : List (List (ℕ × ℕ))) (δ : ℕ)
    (hδ : δ < 42) (hb : ∀ r ∈ rows, ∀ d < 42, evalRow r d < 2^w) :
    checkPacked w n rows δ = checkRows n rows δ := by
  unfold checkPacked checkRows
  dsimp only
  have hx : rows.foldl (fun z r => z ^^^ packRow w r) 0 = xorSum (rows.map (packRow w)) := by
    simp only [xorSum, List.foldl_map]
  rw [hx, extract_orSum, extract_xorSum]
  have hmap : ((rows.map (packRow w)).map fun x => getLane w x δ) =
      rows.map fun r => evalRow r δ := by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply, packRow_eq w hw]
    exact extract_lanes hδ (hb r hr)
  rw [hmap]
  have he : decide (orSum (rows.map fun r => evalRow r δ) < (1 <<< 1024 : ℕ)) =
      ((rows.map fun r => evalRow r δ).all fun b => decide (b < (1 <<< 1024 : ℕ))) := by
    apply Bool.eq_iff_iff.mpr
    simpa only [pow_bound, List.all_eq_true, decide_eq_true_eq] using
      (orSum_bound (xs := rows.map fun r => evalRow r δ) (k := 1024))
  by_cases h : w ≤ 1024
  · have hAll : ((rows.map fun r => evalRow r δ).all fun b =>
        decide (b < (1 <<< 1024 : ℕ))) = true := by
      apply List.all_eq_true.mpr
      intro b hb'
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb'
      apply decide_eq_true
      rw [pow_bound]
      exact (hb r hr δ hδ).trans_le (Nat.pow_le_pow_right (by decide) h)
    simp only [evalRow] at hAll
    simp only [h, decide_true, Bool.true_or, hAll, evalRow] <;> rfl
  · simp only [evalRow] at he
    simp only [h, decide_false, Bool.false_or, he, evalRow] <;> rfl



private theorem shift_mass_bound {n j : ℕ} {p r : Vec} (hr : Valid n r)
    (hs : Valid n (shift p r j)) : j * mass p ≤ n := by
  have he (i : Fin 4) : (j : ℤ) * positivePart p i ≤ shift p r j i := by
    by_cases h : 0 ≤ p i
    · rw [positivePart, Int.toNat_of_nonneg h]
      exact le_add_of_nonneg_left (hr.1 i)
    · have hzero : (p i).toNat = 0 := by omega
      simpa [positivePart,hzero] using hs.1 i
  have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => he i)
  rw [← Finset.mul_sum, sum_positivePart, hs.2] at h
  exact_mod_cast h

private theorem mass_pos {p : Vec} (hp : Balanced p) (hprim : Primitive p) :
    0 < mass p := by
  obtain ⟨i,hi⟩ := exists_neg (balanced_neg hp) (primitive_neg hprim)
  have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
    (show (0 : ℤ) ≤ positivePart p j from Int.natCast_nonneg _)) (Finset.mem_univ i)
  rw [sum_positivePart] at h
  unfold positivePart at h
  change -p i < 0 at hi
  omega

private def rowWidth (n : ℕ) (p : Vec) : ℕ := 128 + 41 * (n / mass p)


private theorem evalRow_bound {n : ℕ} {p : Vec} (hn : n ≤ 36)
    (hp : Balanced p) (hprim : Primitive p) {r : List (ℕ × ℕ)}
    (hr : r ∈ coefficientRows n p) (δ : ℕ) (hδ : δ < 42) : evalRow r δ < 2^(rowWidth n p) := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  have hv := ((mem_roots hp).mp ((mem_largeRoots hp hprim).mp hx).1).1
  let rs := (chain n p x).map fun t => (coefficient n t.1,t.2)
  have hl : rs.length ≤ 37 := by
    simp only [rs, chain, List.length_map, List.length_range]
    exact Nat.succ_le_succ ((steps_le hp hprim hv).trans hn)
  let k := 41 * (n / mass p)
  have hc : ∀ c ∈ (rs.map fun t => t.1 <<< (t.2*δ)), c ≤ 2^(108+k) := by
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hj,he⟩ := show u.2 ≤ steps n p x ∧ u.1 = shift p x u.2 from mem_chain.mp hu
    have hy : Valid n (shift p x u.2) := (steps_iff hp hprim hv).mpr hj
    have hj' : u.2 ≤ n / mass p :=
      (Nat.le_div_iff_mul_le (mass_pos hp hprim)).mpr (shift_mass_bound hv hy)
    have hd : u.2*δ ≤ k := by
      change u.2*δ ≤ 41 * (n / mass p)
      rw [mul_comm 41]
      exact Nat.mul_le_mul hj' (show δ ≤ 41 by omega)
    rw [Nat.shiftLeft_eq, pow_add]
    exact Nat.mul_le_mul (coefficient_bound hn (he.symm ▸ hy)) (Nat.pow_le_pow_right (by decide) hd)
  change (rs.map fun t => t.1 <<< (t.2*δ)).sum < 2^(128+k)
  calc
    _ ≤ (rs.map fun t => t.1 <<< (t.2*δ)).length • (2^(108+k) : ℕ) :=
      List.sum_le_card_nsmul _ _ hc
    _ ≤ 37 * (2^(108+k) : ℕ) := by
      rw [nsmul_eq_mul, List.length_map]
      exact Nat.mul_le_mul_right _ hl
    _ < 2^(128+k) := by
      have he : (37 : ℕ) ≤ 2^6 := by decide
      calc
        _ ≤ 2^6 * 2^(108+k) := Nat.mul_le_mul_right _ he
        _ = 2^(6+(108+k)) := (pow_add _ _ _).symm
        _ < 2^(128+k) := Nat.pow_lt_pow_right (by decide) (by omega)


private abbrev DirectionKey := ℤ × ℤ

private def direction (a : ℕ) (bc : DirectionKey) : Vec :=
  ![-(a : ℤ), bc.1, bc.2, (a : ℤ) - bc.1 - bc.2]

private def coordInts : List ℤ := (List.range 49).map fun k : ℕ => (k : ℤ) - 24

private theorem mem_coordInts {x : ℤ} (hlo : -24 ≤ x) (hhi : x ≤ 24) : x ∈ coordInts := by
  apply List.mem_map.mpr
  exact ⟨(x+24).toNat, List.mem_range.mpr (by omega), by omega⟩

private def candidates (a : ℕ) : List DirectionKey :=
  coordInts.flatMap fun b => coordInts.filterMap fun c =>
    if -(a : ℤ) ≤ b ∧ b ≤ c ∧ c ≤ (a : ℤ)-b-c ∧
      mass (direction a (b,c)) ≤ 24 ∧ content (direction a (b,c)) = 1
    then some (b,c) else none

private theorem direction_complete {p : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hm : mass p ≤ 24) (hmono : Monotone p) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 24 ∧ ∃ bc ∈ candidates a, direction a bc = p := by
  have hbound (q : Vec) (h : mass q ≤ 24) (i : Fin 4) : q i ≤ 24 := by
    have h' := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) =>
      (show (0 : ℤ) ≤ positivePart q j by exact Int.natCast_nonneg _)) (Finset.mem_univ i)
    rw [sum_positivePart] at h'
    unfold positivePart at h'
    omega
  have hlo (i : Fin 4) : -24 ≤ p i := by
    have he := hbound (-p) (by rwa [mass_neg hp]) i
    simp only [Pi.neg_apply] at he
    omega
  have hhi := hbound p hm
  obtain ⟨i,hi⟩ := exists_neg hp hprim
  have hp0 : p 0 < 0 := (hmono (Fin.zero_le i)).trans_lt hi
  let a := (-p 0).toNat
  have he : (a : ℤ) = -p 0 := by omega
  have hd : direction a (p 1,p 2) = p := by
    have hs := hp
    unfold Balanced at hs
    rw [Fin.sum_univ_four] at hs
    have h0 : -(a : ℤ) = p 0 := by omega
    have h3 : (a : ℤ) - p 1 - p 2 = p 3 := by omega
    funext j
    fin_cases j
    · exact h0
    · rfl
    · rfl
    · exact h3
  refine ⟨a,by omega,by have := hlo 0; omega,(p 1,p 2),?_,hd⟩
  apply List.mem_flatMap.mpr
  refine ⟨p 1,mem_coordInts (hlo 1) (hhi 1),List.mem_filterMap.mpr ⟨p 2,
    mem_coordInts (hlo 2) (hhi 2),?_⟩⟩
  have h01 : p 0 ≤ p 1 := hmono (by decide)
  have h12 : p 1 ≤ p 2 := hmono (by decide)
  have h23 : p 2 ≤ p 3 := hmono (by decide)
  have h3 : (a : ℤ) - p 1 - p 2 = p 3 := congrFun hd 3
  apply if_pos
  exact ⟨by rwa [he, neg_neg],h12,h3.symm ▸ h23,hd.symm ▸ hm,hd.symm ▸ content_one hp hprim⟩

private def decode (w δ : ℕ) : ℕ := (w >>> (6*δ)) % 64

private def verifies (a : ℕ) (bc : DirectionKey) (w : ℕ) : Bool :=
  let ds := List.range 42
  ds.all (fun δ => decide (0 < decode w δ ∧ decode w δ ≤ 36)) &&
    (List.range 36).all (fun k =>
      let n := k+1
      let selected := ds.filter fun δ => decide (decode w δ = n)
      let p := direction a bc
      let rows := directRows n p
      selected.all (checkPacked (rowWidth n p) n rows))

private theorem verifies_sound {a w : ℕ} {bc : DirectionKey}
    (h : verifies a bc w = true) (hp : Balanced (direction a bc))
    (hprim : Primitive (direction a bc)) (δ : ℕ) (hδ : δ ≤ 41) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ check n (direction a bc) δ = true := by
  obtain ⟨hsize,hcheck⟩ := Bool.and_eq_true_iff.mp h
  have hδm : δ ∈ List.range 42 := List.mem_range.mpr (by omega)
  have hd := of_decide_eq_true (List.all_eq_true.mp hsize δ hδm)
  let n := decode w δ
  change 0 < n ∧ n ≤ 36 at hd
  have hk : n-1 ∈ List.range 36 := List.mem_range.mpr (by omega)
  have h' := List.all_eq_true.mp hcheck (n-1) hk
  have hsel : n-1+1 = n := by omega
  change ((List.range 42).filter fun t => decide (decode w t = n-1+1)).all
    (checkPacked (rowWidth (n-1+1) (direction a bc)) (n-1+1) (directRows (n-1+1) (direction a bc))) = true at h'
  rw [hsel, directRows_eq] at h'
  have h'' := List.all_eq_true.mp h' δ (List.mem_filter.mpr ⟨hδm,by simp [n]⟩)
  rw [checkPacked_eq _ n (by unfold rowWidth; omega) _ δ (by omega) (fun r hr d hd' => evalRow_bound hd.2 hp hprim hr d hd'),
    checkRows_eq] at h''
  exact ⟨n,hd.1,hd.2,h''⟩


private abbrev MonoGroup := Mono × List (Mono × ℕ)

private def projectGroup (g : Group) : MonoGroup :=
  (dropCoords g.1, g.2.map fun t => (dropCoords t.1,t.2))

private def monoValue (n : ℕ) (g : MonoGroup) : ℕ :=
  (g.2.map fun t => 2^t.2 * chooseCoefficient n t.1).sum

private theorem projectValue {n : ℕ} {g : Group} (h : ∀ t ∈ g.2, Valid n t.1) :
    monoValue n (projectGroup g) = block n g := by
  simp only [monoValue, block, projectGroup, List.map_map, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [Nat.shiftLeft_eq, coefficient_eq_choose (h t ht), mul_comm]

private def diff (u v : Mono) : ℤ × ℤ × ℤ :=
  ((u.1 : ℤ)-v.1,(u.2.1 : ℤ)-v.2.1,(u.2.2 : ℤ)-v.2.2)

private theorem drop_diff {n : ℕ} {x y : Vec} (hx : Valid n x) (hy : Valid n y) :
    diff (dropCoords x) (dropCoords y) = (x 0-y 0,x 1-y 1,x 2-y 2) := by
  simp [diff, dropCoords, Int.toNat_of_nonneg (hx.1 _), Int.toNat_of_nonneg (hy.1 _)]

private theorem lift_diff (n : ℕ) (u v : Mono) :
    let q := lift n u - lift n v
    diff u v = (q 0,q 1,q 2) := by
  simp [diff,lift]

private def Collinear (p q : ℤ × ℤ × ℤ) : Prop :=
  ∃ l k : ℤ, l ≠ 0 ∧ l*q.1 = k*p.1 ∧ l*q.2.1 = k*p.2.1 ∧ l*q.2.2 = k*p.2.2


private def maxFour (r : Vec) : ℤ := max (max (r 0) (r 1)) (max (r 2) (r 3))

private theorem coord_le_maxFour (r : Vec) (i : Fin 4) : r i ≤ maxFour r := by
  fin_cases i <;> simp [maxFour]

private theorem maxFour_le {p : Vec} {t : ℤ} (h : ∀ i, p i ≤ t) : maxFour p ≤ t := by
  exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

private theorem oriented_max_eq {q p : Vec} {g : ℕ} (h : ∀ i, (g : ℤ)*p i = q i) :
    maxFour (-q) = (g : ℤ)*(-(reindex (Tuple.sort p) p 0)) := by
  let σ := Tuple.sort p
  apply le_antisymm
  · apply maxFour_le
    intro i
    have hp : reindex σ p 0 ≤ p i := by
      have h' := Tuple.monotone_sort p (Fin.zero_le (σ.symm i))
      change p (σ 0) ≤ p (σ (σ.symm i)) at h'
      change p (σ 0) ≤ p i
      rwa [Equiv.apply_symm_apply] at h'
    simp only [Pi.neg_apply]
    rw [← h i, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg hp) (Int.natCast_nonneg _)
  · have hi := coord_le_maxFour (-q) (σ 0)
    simp only [Pi.neg_apply] at hi
    rwa [← h (σ 0), ← mul_neg] at hi

private theorem cert_to_target (finite :
    ∀ (p : Vec) (δ : ℕ), Balanced p → Primitive p → mass p ≤ 24 → δ ≤ 41 →
      Monotone p → 1 ≤ (-p 0).toNat → (-p 0).toNat ≤ 8 → ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n p δ) :
    OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H1 := by
  unfold OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H1
  dsimp only
  intro u v hu hv huv d hlo hhi hbandHi hlin
  change degree u ≤ 24 at hu
  change degree v ≤ 24 at hv
  change (∃ X Y Z : ℤ, (diff u v).1*X + (diff u v).2.1*Y + (diff u v).2.2*Z = d) at hlin
  let q : Vec := lift 24 u - lift 24 v
  have hdiff : diff u v = (q 0,q 1,q 2) := lift_diff 24 u v
  have hq : Balanced q := by
    simp only [Balanced, q, Pi.sub_apply, Finset.sum_sub_distrib,
      (valid_lift hu).2,(valid_lift hv).2,sub_self]
  have hq' : q ≠ 0 := by
    intro h
    have h' : lift 24 u = lift 24 v := sub_eq_zero.mp h
    exact huv (by simpa only [drop_lift] using congrArg dropCoords h')
  let ε : ℤ := if d < 0 then -1 else 1
  have hε : ε = -1 ∨ ε = 1 := by dsimp [ε]; split <;> simp
  have hε' : ε*ε = 1 := by rcases hε with h | h <;> rw [h] <;> decide
  let q' : Vec := fun i => ε * q i
  have hq'' : q' = -q ∨ q' = q := by
    rcases hε with h | h
    · left
      funext i
      simp [q', h]
    · right
      funext i
      simp [q', h]
  have hbal : Balanced q' := hq''.elim (fun h => h ▸ balanced_neg hq) (fun h => h ▸ hq)
  have hnon : q' ≠ 0 := hq''.elim (fun h => by simpa [h] using hq') (fun h => h ▸ hq')
  have hm : mass q' ≤ 24 := by
    have hm := point_diff_mass (valid_lift hu) (valid_lift hv)
    rcases hq'' with h | h
    · rwa [h, mass_neg hq]
    · rwa [h]
  have hd0 : 0 ≤ ε*d := by dsimp [ε]; split <;> omega
  have hd1 : ε*d < 42 := by dsimp [ε]; split <;> omega
  have hh : ∃ X Y Z : ℤ, q' 0*X + q' 1*Y + q' 2*Z = ε*d := by
    rw [hdiff] at hlin
    obtain ⟨X,Y,Z,he⟩ := hlin
    refine ⟨X,Y,Z,?_⟩
    simp only [q']
    linear_combination ε * he
  obtain ⟨g,δ,p,hg,hg',hδ,hδ',hp,hprim,hmp,hmul,hgcd⟩ :=
    normalize hbal hnon hm hd0 hd1 hh
  let σ := Tuple.sort p
  let b := (-reindex σ p 0).toNat
  have hprimS := primitive_reindex σ hprim
  have hbalS := balanced_reindex σ hp
  have hmassS : mass (reindex σ p) ≤ 24 := by simpa only [mass_reindex] using hmp
  have hmonoS := Tuple.monotone_sort p
  obtain ⟨ba, ba0, ba1, key, hkey, hdirection⟩ :=
    direction_complete hbalS hprimS hmassS hmonoS
  have hb : b = ba := by
    change (-reindex σ p 0).toNat = ba
    rw [← hdirection]
    simp [direction]
  have bne : (-reindex σ p 0) = (b : ℤ) := by
    rw [hb, ← hdirection]
    simp [direction]
  have hgq : g = content q := by
    rw [hgcd]
    rcases hq'' with he | he
    · rw [he]
      simp [content, Pi.neg_apply]
    · rw [he]
  let e : ℤ := if d < 0 then 1 else -1
  have heq : e = -ε := by
    dsimp [e, ε]
    split <;> decide
  let a := max (max (e*q 0) (e*q 1)) (max (e*q 2) (-e*(q 0+q 1+q 2)))
  have haeq : a = (g : ℤ)*b := by
    have hsum := hq
    rw [Balanced,Fin.sum_univ_four] at hsum
    have hz : q 3 = -(q 0+q 1+q 2) := by omega
    calc
      a = maxFour (-q') := by
        simp only [a,heq,maxFour,Pi.neg_apply,q',hz,neg_mul,neg_neg,mul_neg]
      _ = (g : ℤ)*(-(reindex σ p 0)) := oriented_max_eq hmul
      _ = _ := by rw [bne]
  have hlb : 1 ≤ b := hb.symm ▸ ba0
  have hhb : b ≤ 8 := by
    change a ≤ (8 : ℤ) * (content q : ℤ) at hbandHi
    rw [← hgq, haeq, mul_comm (8 : ℤ)] at hbandHi
    have hpos : (0 : ℤ) < g := by exact_mod_cast hg
    have hh := le_of_mul_le_mul_left hbandHi hpos
    omega
  obtain ⟨n,hn,hn',hc⟩ :=
    finite (reindex σ p) δ hbalS hprimS hmassS hδ hmonoS hlb hhb
  have hCert := cert_reindex σ.symm hc
  have he : reindex σ.symm (reindex σ p) = p := by funext i; simp [reindex]
  rw [he] at hCert
  obtain ⟨gs,hperm,hpair,hgs,hodd⟩ := hCert
  refine ⟨n,gs.map projectGroup,hn,hn',?_,?_,?_,?_⟩
  · have hp := hperm.map dropCoords
    rw [List.flatMap_map]
    simpa only [List.map_flatMap,List.map_map,Function.comp_def,points,drop_lift,
      List.map_id',projectGroup,terms] using hp
  · change (gs.map projectGroup).Pairwise (fun a b => ¬ Collinear (diff u v) (diff a.1 b.1))
    rw [List.pairwise_map]
    apply List.pairwise_of_forall_sublist
    intro a b hab hc
    have ha := (hgs a (hab.mem (by simp))).1
    have hb := (hgs b (hab.mem (by simp))).1
    change Collinear (diff u v) (diff (dropCoords a.1) (dropCoords b.1)) at hc
    rw [hdiff, drop_diff ha hb] at hc
    obtain ⟨l,k,hl,h0,h1,h2⟩ := hc
    change l*(a.1 0-b.1 0) = k*q 0 at h0
    change l*(a.1 1-b.1 1) = k*q 1 at h1
    change l*(a.1 2-b.1 2) = k*q 2 at h2
    have hk (i : Fin 4) : (k*ε*g) * p i = k*q i := by
      calc
        _ = k*ε*((g:ℤ) * p i) := by ring
        _ = _ := by rw [hmul i]; dsimp [q']; rw [← mul_assoc, mul_assoc k, hε', mul_one]
    have h3 : l*(a.1 3-b.1 3) = k*q 3 := by
      have ha' := ha.2
      have hb' := hb.2
      unfold Balanced at hq
      rw [Fin.sum_univ_four] at ha' hb' hq
      linear_combination l*(ha'-hb') - k*hq - h0 - h1 - h2
    have hc' (i : Fin 4) : l * (a.1 i - b.1 i) = k * q i := by
      fin_cases i <;> assumption
    apply hpair.forall_sublist hab
    exact ⟨l,-k*ε*g,hl,fun i => by
      rw [neg_mul,neg_mul,neg_mul,hk i,← hc' i]
      ring⟩
  · intro a ha
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hv',hb,ht⟩ := hgs a ham
    refine ⟨degree_drop hv',?_,?_⟩
    · change monoValue n (projectGroup a) < 2^1024
      rw [projectValue (fun t ht' => (ht t ht').1), ← pow_bound]
      exact hb
    · intro t hm'
      obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hm'
      obtain ⟨hvalid,j,hj,he,he'⟩ := ht t ht'
      have hjn := hj.trans hn'
      have hshift : t.2 ≤ 1476 := by
        rw [he']
        exact (Nat.mul_le_mul hjn hδ).trans (by decide)
      have hji : (j : ℤ) ≤ 36 := by exact_mod_cast hjn
      have hklo : -36 ≤ ε*j := by rcases hε with h | h <;> rw [h] <;> omega
      have hkhi : ε*j ≤ 36 := by rcases hε with h | h <;> rw [h] <;> omega
      have hr (i : Fin 4) : (g : ℤ)*(t.1 i - a.1 i) = (ε*j)*q i := by
        have hti := congrFun he i
        simp only [shift] at hti
        rw [hti,add_sub_cancel_left]
        have hmm := hmul i
        change (g : ℤ) * p i = ε*q i at hmm
        linear_combination (j:ℤ) * hmm
      refine ⟨hshift,g,ε*j,by omega,by omega,hklo,hkhi,?_,?_,?_,?_⟩
      · change (g : ℤ)*(diff (dropCoords t.1) (dropCoords a.1)).1 = (ε*j)*(diff u v).1
        rw [drop_diff hvalid hv',hdiff]
        exact hr 0
      · change (g : ℤ)*(diff (dropCoords t.1) (dropCoords a.1)).2.1 = (ε*j)*(diff u v).2.1
        rw [drop_diff hvalid hv',hdiff]
        exact hr 1
      · change (g : ℤ)*(diff (dropCoords t.1) (dropCoords a.1)).2.2 = (ε*j)*(diff u v).2.2
        rw [drop_diff hvalid hv',hdiff]
        exact hr 2
      · change (g : ℤ) * t.2 = (ε*j)*d
        rw [he',Nat.cast_mul]
        linear_combination (j:ℤ) * hδ'
  · change Odd (((gs.map projectGroup).map fun g => weight (monoValue n g)).sum)
    rw [List.map_map]
    convert hodd using 2
    apply List.map_congr_left
    intro g hg
    simp only [Function.comp_apply]
    rw [projectValue (fun t ht => ((hgs g hg).2.2 t ht).1)]




/- The auxiliary power separates chains into different banks of bits. Within
   each bank, moving one step of the chain advances exactly δ bits. -/

private def foldParity : ℕ → ℕ → ℕ
  | 0, x => x % 2
  | k+1, x =>
    let h := (1 : ℕ) <<< k
    foldParity k ((x ^^^ (x >>> h)) % ((1 : ℕ) <<< h))

private theorem foldParity_correct (k x : ℕ) (hx : x < 2^(2^k : ℕ)) :
    foldParity k x = weight x % 2 := by
  induction k generalizing x with
  | zero =>
    have h : x < 2 := by simpa using hx
    interval_cases x <;> decide +kernel
  | succ k ih =>
    let h : ℕ := 2^k
    have hq : x / 2^h < 2^h := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← pow_add, ← mul_two, ← pow_succ]
      exact hx
    change foldParity k ((x ^^^ (x >>> (1 <<< k))) % (1 <<< (1 <<< k))) = _
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul]
    change foldParity k ((x ^^^ (x / 2^h)) % 2^h) = _
    rw [ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.xor_mod_two_pow,
      Nat.mod_eq_of_lt hq, weight_xor, weight_split x h]

private theorem weight_shift (x k : ℕ) : weight (2^k*x) = weight x := by
  rw [weight_split _ k, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  simp [weight]

private theorem weight_join (x y w : ℕ) (hx : x < 2^w) :
    weight (x + 2^w*y) = weight x + weight y := by
  rw [weight_split _ w, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, zero_add]

private theorem weight_banks_sorted (w : ℕ) (xs : List (ℕ × ℕ))
    (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1) :
    weight ((xs.map fun p => 2^p.1 * p.2).sum) = (xs.map fun p => weight p.2).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    let z := (xs.map fun q => 2^(q.1-(p.1+w))*q.2).sum
    have hz : (xs.map fun q => 2^q.1*q.2).sum = 2^(p.1+w)*z := by
      unfold z
      rw [← List.sum_map_mul_left]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hhead q hq)]
    have htw := congrArg weight hz
    rw [weight_shift] at htw
    simp only [List.map_cons, List.sum_cons]
    rw [hz, pow_add, mul_assoc, ← mul_add, weight_shift, weight_join _ _ _ (hsmall p (by simp)),
      ← htw, ih (fun q hq => hsmall q (by simp [hq])) htail]

private theorem weight_banks (w : ℕ) (xs : List (ℕ × ℕ))
    (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1 ∨ q.1 + w ≤ p.1) :
    weight ((xs.map fun p => 2^p.1*p.2).sum) = (xs.map fun p => weight p.2).sum := by
  let le : (ℕ × ℕ) → (ℕ × ℕ) → Bool := fun p q => decide (p.1 ≤ q.1)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hsorted : ys.Pairwise fun p q => p.1 ≤ q.1 := by
    simpa [le, ys] using List.pairwise_mergeSort (le := le)
      (fun p q r hpq hqr => decide_eq_true (Nat.le_trans (of_decide_eq_true hpq) (of_decide_eq_true hqr)))
      (fun p q => by simpa [le] using le_total p.1 q.1) xs
  have hd := (hp.pairwise_iff (fun {x y} h => h.symm)).mpr hsep
  have hy : ys.Pairwise fun p q => p.1+w ≤ q.1 := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h₁ := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
    have h₂ := List.pairwise_iff_getElem.mp hd i j hi hj hij
    omega
  have hwt := weight_banks_sorted w ys (fun p h => hsmall p (hp.mem_iff.mp h)) hy
  rwa [(hp.map (fun p => 2^p.1*p.2)).sum_eq, (hp.map (fun p => weight p.2)).sum_eq] at hwt

private abbrev NVec := Fin 4 → ℕ

private def ndot (a : NVec) (r : Vec) : ℕ := ∑ i, a i * (r i).toNat

private def idot (a : NVec) (r : Vec) : ℤ := ∑ i, (a i : ℤ) * r i

private def peak (a : NVec) : ℕ := max (max (a 0) (a 1)) (max (a 2) (a 3))

private theorem apply_le_peak (a : NVec) (i : Fin 4) : a i ≤ peak a := by
  fin_cases i <;> simp [peak]

private theorem ndot_cast {a : NVec} {r : Vec} (h : ∀ i, 0 ≤ r i) :
    (ndot a r : ℤ) = idot a r := by
  simp [ndot, idot, Int.toNat_of_nonneg (h _)]

private theorem ndot_bound {a : NVec} {n : ℕ} {r : Vec} (hr : Valid n r) :
    ndot a r ≤ n * peak a := by
  have hsum : ∑ i, (r i).toNat = n := by
    exact_mod_cast (show (↑(∑ i, (r i).toNat) : ℤ) = n by simpa [Int.toNat_of_nonneg (hr.1 _)] using hr.2)
  calc
    _ ≤ ∑ i, (r i).toNat * peak a := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_comm (a i)]
      exact Nat.mul_le_mul_left _ (apply_le_peak a i)
    _ = _ := by rw [← Finset.sum_mul, hsum]

private theorem idot_shift (a : NVec) (p r : Vec) (j : ℤ) :
    idot a (shift p r j) = idot a r + j * idot a p := by
  simp only [idot, shift, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem ndot_shift {a : NVec} {p r : Vec} {n j z : ℕ}
    (hr : Valid n r) (hs : Valid n (shift p r j)) (ha : idot a p = z) :
    ndot a (shift p r j) = ndot a r + j*z := by
  exact_mod_cast (show (ndot a (shift p r j) : ℤ) = (ndot a r : ℤ) + (j : ℤ)*z by
    rw [ndot_cast hs.1, ndot_cast hr.1, idot_shift, ha])

/-- Determinant of three linear forms, restricted to the sum-zero subspace. -/
private def signedMinor (w x y : NVec) : ℤ :=
  let a (i : Fin 4) := (w i : ℤ) - w 3
  let b (i : Fin 4) := (x i : ℤ) - x 3
  let c (i : Fin 4) := (y i : ℤ) - y 3
  a 0*(b 1*c 2-b 2*c 1) - a 1*(b 0*c 2-b 2*c 0) + a 2*(b 0*c 1-b 1*c 0)

private theorem signedMinor_independent {w x y : NVec} {r : Vec}
    (hdet : signedMinor w x y ≠ 0) (hr : Balanced r)
    (hw : idot w r = 0) (hx : idot x r = 0) (hy : idot y r = 0) : r = 0 := by
  have sum : r 0 + r 1 + r 2 + r 3 = 0 := by simpa [Balanced, Fin.sum_univ_four] using hr
  have last : r 3 = -(r 0+r 1+r 2) := by omega
  let a (i : Fin 4) := (w i : ℤ) - w 3
  let b (i : Fin 4) := (x i : ℤ) - x 3
  let c (i : Fin 4) := (y i : ℤ) - y 3
  have h₀ : a 0*r 0+a 1*r 1+a 2*r 2 = 0 := by
    simp only [idot, Fin.sum_univ_four, last] at hw
    dsimp [a]; linear_combination hw
  have h₁ : b 0*r 0+b 1*r 1+b 2*r 2 = 0 := by
    simp only [idot, Fin.sum_univ_four, last] at hx
    dsimp [b]; linear_combination hx
  have h₂ : c 0*r 0+c 1*r 1+c 2*r 2 = 0 := by
    simp only [idot, Fin.sum_univ_four, last] at hy
    dsimp [c]; linear_combination hy
  have helper (i : Fin 4) (h : signedMinor w x y * r i = 0) : r i = 0 :=
    (mul_eq_zero.mp h).resolve_left hdet
  have e₀ : r 0 = 0 := helper 0 (by
    change (a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0))*r 0 = 0
    linear_combination (b 1*c 2-b 2*c 1)*h₀+(a 2*c 1-a 1*c 2)*h₁+(a 1*b 2-a 2*b 1)*h₂)
  have e₁ : r 1 = 0 := helper 1 (by
    change (a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0))*r 1 = 0
    linear_combination (b 2*c 0-b 0*c 2)*h₀+(a 0*c 2-a 2*c 0)*h₁+(a 2*b 0-a 0*b 2)*h₂)
  have e₂ : r 2 = 0 := helper 2 (by
    change (a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0))*r 2 = 0
    linear_combination (b 0*c 1-b 1*c 0)*h₀+(a 1*c 0-a 0*c 1)*h₁+(a 0*b 1-a 1*b 0)*h₂)
  have e₃ : r 3 = 0 := by omega
  funext i
  fin_cases i <;> assumption

private def laneKey (n : ℕ) (x y : NVec) (r : Vec) : ℕ :=
  (n * peak y + 1) * ndot x r + ndot y r

private theorem key_inj_roots {w x y : NVec} {p r s : Vec} {n : ℕ}
    (hp : Balanced p) (hprim : Primitive p)
    (hw : idot w p = 1) (hx : idot x p = 0) (hy : idot y p = 0)
    (hdet : signedMinor w x y ≠ 0)
    (hr : r ∈ roots n p) (hs : s ∈ roots n p)
    (hk : laneKey n x y r = laneKey n x y s) : r = s := by
  obtain ⟨hr, hfr⟩ := (mem_roots hp).mp hr
  obtain ⟨hs, hfs⟩ := (mem_roots hp).mp hs
  let b := n * peak y + 1
  have lt (q : Vec) (hq : Valid n q) : ndot y q < b := by have := ndot_bound (a := y) hq; dsimp [b]; omega
  change b * ndot x r + ndot y r = b * ndot x s + ndot y s at hk
  have hY : ndot y r = ndot y s := by
    have hh := congrArg (· % b) hk
    rwa [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (lt _ hr), Nat.mod_eq_of_lt (lt _ hs)] at hh
  have hb : b ≠ 0 := by dsimp [b]; omega
  have hX : ndot x r = ndot x s := by
    rw [hY, Nat.add_right_cancel_iff, Nat.mul_right_inj hb] at hk
    exact hk
  let j := idot w s - idot w r
  let t := s - shift p r j
  have htd (a : NVec) : idot a t = idot a s - idot a r - j*idot a p := by
    change (∑ i, (a i : ℤ) * (s i - shift p r j i)) = _
    rw [show (∑ i, (a i : ℤ)*(s i-shift p r j i)) = idot a s - idot a (shift p r j) by
      simp only [idot, mul_sub, Finset.sum_sub_distrib]]
    rw [idot_shift, sub_add_eq_sub_sub]
  have ht : t = 0 := by
    apply signedMinor_independent hdet
    · simpa only [Balanced, t, Pi.sub_apply, Finset.sum_sub_distrib, shift_sum hp, hr.2, hs.2, sub_self]
    · simp [htd,hw,j]
    · rw [htd,hx,mul_zero,sub_zero, ← ndot_cast hs.1, ← ndot_cast hr.1,hX,sub_self]
    · rw [htd,hy,mul_zero,sub_zero, ← ndot_cast hs.1, ← ndot_cast hr.1,hY,sub_self]
  exact first_unique hp hprim hr hs hfr hfs (sub_eq_zero.mp ht).symm

private def powerOfFour (n : ℕ) (z : NVec) : ℕ :=
  (z 0 + z 1 + z 2 + z 3)^n

private theorem expansionFour (n : ℕ) (z : NVec) :
    powerOfFour n z = ((points n).map fun r =>
      (z 0)^(r 0).toNat * (z 1)^(r 1).toNat * (z 2)^(r 2).toNat * (z 3)^(r 3).toNat * coefficient n r).sum := by
  have range_sum (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
    rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
  have hx (m : ℕ) : (z 0+z 3)^m =
      ∑ i ∈ Finset.range (m+1), (z 0)^i * (z 3)^(m-i) * m.choose i := by
    rw [add_pow]
    rfl
  have hy (m : ℕ) : (z 1+(z 0+z 3))^m =
      ∑ j ∈ Finset.range (m+1), (z 1)^j * (z 0+z 3)^(m-j) * m.choose j := by
    rw [add_pow]
    rfl
  have hEq : z 0+z 1+z 2+z 3 = z 2+(z 1+(z 0+z 3)) := by ac_rfl
  unfold powerOfFour
  rw [hEq, add_pow]
  simp only [Nat.cast_id]
  simp_rw [hy, hx, Finset.mul_sum, Finset.sum_mul]
  simp only [points, terms, List.map_map, Function.comp_def, List.map_flatMap, sum_flatMap']
  rw [range_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [range_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [range_sum]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi hj hk
  have hv := valid_lift (n := n) (x := (i,j,k)) (by dsimp [degree]; omega)
  rw [coefficient_eq_choose hv,drop_lift]
  have hlast : (↑n-(↑i+↑j+↑k) : ℤ).toNat = n-k-j-i := by omega
  have hcoord (a : Fin 4) :
      (lift n (i,j,k) a).toNat =
        (![i,j,k,n-k-j-i] : Fin 4 → ℕ) a := by
    fin_cases a
    · rfl
    · rfl
    · rfl
    · exact hlast
  rw [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  change _ = z 0^i*z 1^j*z 2^k*z 3^(n-k-j-i) *
    (n.choose k * (n-k).choose j * (n-k-j).choose i)
  ring

private def powerWithExps (n : ℕ) (a : NVec) : ℕ :=
  powerOfFour n (fun i => (1 : ℕ) <<< a i)

private theorem eval_expansion (n : ℕ) (a : NVec) :
    powerWithExps n a = ((points n).map fun r => 2^(ndot a r)*coefficient n r).sum := by
  rw [powerWithExps, expansionFour]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  simp [ndot, Fin.sum_univ_four, Nat.shiftLeft_eq, pow_add, pow_mul, mul_assoc]

private def laneWidth (n δ : ℕ) (w : NVec) : ℕ := δ * (n * peak w) + 2*n + 1

private def bankExps (n δ : ℕ) (w x y : NVec) : NVec := fun i =>
  laneWidth n δ w * ((n*peak y+1)*x i+y i)+δ*w i

private theorem ndot_bankExps (n δ : ℕ) (w x y : NVec) (r : Vec) :
    ndot (bankExps n δ w x y) r = laneWidth n δ w * laneKey n x y r + δ * ndot w r := by
  simp only [ndot, Fin.sum_univ_four, bankExps, laneKey]
  ring

private theorem ndot_scale (a : NVec) (t : ℕ) (r : Vec) :
    ndot (fun i => t*a i) r = t * ndot a r := by
  simp [ndot, mul_assoc, Finset.mul_sum]

private theorem eval_by_roots {n δ : ℕ} {p : Vec} (a : NVec)
    (hp : Balanced p) (hprim : Primitive p)
    (hs : ∀ r ∈ roots n p, ∀ j : ℕ, j ≤ steps n p r →
      ndot a (shift p r j) = ndot a r + j*δ) :
    powerWithExps n a = ((roots n p).map fun r => 2^(ndot a r)*block n (group n p δ r)).sum := by
  rw [eval_expansion]
  have h := ((chains_perm (n := n) hp hprim).map (fun r => 2^(ndot a r)*coefficient n r)).sum_eq
  rw [← h, List.map_flatMap, sum_flatMap']
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  simp only [List.map_map, Function.comp_def, block, group, Nat.shiftLeft_eq]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨hj, he⟩ := mem_chain.mp ht
  change 2^(ndot a t.1)*coefficient n t.1 =
    2^(ndot a r)*(coefficient n t.1*2^(t.2*δ))
  rw [he, hs r hr _ hj, pow_add]
  ac_rfl

private theorem eval_scale {n δ : ℕ} {p : Vec} {w : NVec}
    (hp : Balanced p) (hprim : Primitive p) (hw : idot w p = 1) :
    powerWithExps n (fun i => δ*w i) =
      ((roots n p).map fun r => 2^(δ*ndot w r)*block n (group n p δ r)).sum := by
  have h := eval_by_roots (n := n) (δ := δ) (fun i => δ*w i) hp hprim ?_
  · simpa only [ndot_scale] using h
  · intro r hr j hj
    have hv := ((mem_roots hp).mp hr).1
    have hs := (steps_iff hp hprim hv).mpr hj
    simp only [ndot_scale, ndot_shift hv hs (z := 1) (by simpa using hw), mul_one]
    ring

private theorem eval_upper (n : ℕ) (a : NVec) :
    powerWithExps n a ≤ 2^((peak a+2)*n) := by
  have hi (i : Fin 4) : (2 : ℕ)^(a i) ≤ 2^(peak a) :=
    Nat.pow_le_pow_right (by decide) (apply_le_peak a i)
  rw [pow_mul]
  apply Nat.pow_le_pow_left _ n
  simp only [Nat.shiftLeft_eq, one_mul]
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hi 0) (hi 1)) (hi 2)) (hi 3)
  refine h.trans_eq ?_
  rw [pow_add]
  ring

private theorem peak_scale (a : NVec) (t : ℕ) : peak (fun i => t*a i) = t * peak a := by
  simp only [peak, Nat.mul_max_mul_left]

private theorem payload_bound {n δ : ℕ} {p : Vec} {w : NVec}
    (hp : Balanced p) (hprim : Primitive p) (hw : idot w p = 1)
    {r : Vec} (hr : r ∈ roots n p) :
    2^(δ*ndot w r)*block n (group n p δ r) ≤ powerWithExps n (fun i => δ*w i) := by
  rw [eval_scale hp hprim hw]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨r,hr,rfl⟩)

private theorem bank_weight {n δ : ℕ} {p : Vec} {w x y : NVec}
    (hp : Balanced p) (hprim : Primitive p)
    (hw : idot w p = 1) (hx : idot x p = 0) (hy : idot y p = 0) (hd : signedMinor w x y ≠ 0) :
    weight (powerWithExps n (bankExps n δ w x y)) =
      ((roots n p).map (fun r => weight (block n (group n p δ r)))).sum := by
  let bs := (roots n p).map fun r =>
    (laneWidth n δ w * laneKey n x y r, 2^(δ*ndot w r)*block n (group n p δ r))
  have he := eval_by_roots (n := n) (δ := δ) (bankExps n δ w x y) hp hprim ?_
  · have hum : weight ((bs.map fun b => 2^b.1*b.2).sum) =
        (bs.map fun b => weight b.2).sum := by
      apply weight_banks (laneWidth n δ w)
      · rintro b hb
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
        refine (payload_bound hp hprim hw hr).trans_lt ((eval_upper n _).trans_lt ?_)
        apply Nat.pow_lt_pow_right (by decide)
        rw [peak_scale]
        change (δ*peak w+2)*n < δ*(n*peak w)+2*n+1
        rw [add_mul, mul_assoc, mul_comm (peak w) n]
        omega
      · rw [List.pairwise_map]
        apply (nodup_roots n p).pairwise_of_forall_ne
        intro r hr s hs hne
        have hne' : laneKey n x y r ≠ laneKey n x y s :=
          fun h => hne (key_inj_roots hp hprim hw hx hy hd hr hs h)
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · left
          change laneWidth n δ w * laneKey n x y r + laneWidth n δ w ≤ laneWidth n δ w * laneKey n x y s
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ hlt
        · right
          change laneWidth n δ w * laneKey n x y s + laneWidth n δ w ≤ laneWidth n δ w * laneKey n x y r
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ hlt
    rw [he]
    simpa only [bs, List.map_map, Function.comp_def, ndot_bankExps, pow_add, mul_assoc, weight_shift] using hum
  · intro r hr j hj
    have hv := ((mem_roots hp).mp hr).1
    have hs := (steps_iff hp hprim hv).mpr hj
    simp only [ndot_bankExps, laneKey, ndot_shift hv hs (z := 1) (by simpa using hw),
      ndot_shift hv hs (z := 0) (by simpa using hx), ndot_shift hv hs (z := 0) (by simpa using hy),
      mul_zero, add_zero, mul_one]
    ring

private theorem canon_cert {n δ : ℕ} {p : Vec} (hp : Balanced p) (hprim : Primitive p)
    (hb : ∀ r ∈ roots n p, block n (group n p δ r) < (1 <<< 1024 : ℕ))
    (ho : Odd (((roots n p).map fun r => weight (block n (group n p δ r))).sum)) : Cert n p δ := by
  refine ⟨(roots n p).map (group n p δ), ?_, ?_, ?_, ?_⟩
  · simpa only [List.flatMap_map, List.map_map, group, Function.comp_def] using chains_perm (n := n) hp hprim
  · rw [List.pairwise_map]
    apply (nodup_roots n p).pairwise_of_forall_ne
    rintro r hr s hs hrs ⟨l,k,hl,he⟩
    obtain ⟨j,hj⟩ := proportional_shift hprim hl he
    obtain ⟨hr,hfr⟩ := (mem_roots hp).mp hr
    obtain ⟨hs,hfs⟩ := (mem_roots hp).mp hs
    exact hrs (first_unique hp hprim hr hs hfr hfs hj)
  · intro g hg
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    have hv := ((mem_roots hp).mp hr).1
    refine ⟨hv,hb r hr,?_⟩
    intro t ht
    obtain ⟨⟨u,j⟩,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hj,he⟩ := mem_chain.mp hu
    exact ⟨he.symm ▸ (steps_iff hp hprim hv).mpr hj,
      j,hj.trans (steps_le hp hprim hv),he,rfl⟩
  · simpa only [List.map_map, Function.comp_def] using ho

private def bankParity (n : ℕ) (a : NVec) : ℕ :=
  foldParity (((peak a+2)*n).log2+1) (powerWithExps n a)

private theorem bankParity_eq (n : ℕ) (a : NVec) :
    bankParity n a = weight (powerWithExps n a) % 2 := by
  apply foldParity_correct
  exact (eval_upper n a).trans_lt
    (Nat.pow_lt_pow_right (by decide) Nat.lt_log2_self)

private def bankOK (n δ : ℕ) (p : Vec) (w x y : NVec) : Bool :=
  (decide (rowWidth n p ≤ 1024) || decide (powerWithExps n (fun i => δ*w i) < (1 <<< 1024 : ℕ))) &&
  decide (bankParity n (bankExps n δ w x y) = 1)

private theorem bankOK_sound {n δ : ℕ} {p : Vec} {w x y : NVec}
    (hn : n ≤ 36) (hδ : δ ≤ 41) (hp : Balanced p) (hprim : Primitive p)
    (hw : idot w p = 1) (hx : idot x p = 0) (hy : idot y p = 0)
    (hd : signedMinor w x y ≠ 0) (h : bankOK n δ p w x y = true) : Cert n p δ := by
  obtain ⟨hbound, hpar⟩ := Bool.and_eq_true_iff.mp h
  apply canon_cert hp hprim
  · intro r hr
    rcases Bool.or_eq_true_iff.mp hbound with hwidth | hscaled
    · by_cases hs : steps n p r = 0
      · simpa only [block, group, chain_no_step hs, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, zero_mul, Nat.shiftLeft_zero]
          using coefficient_small hn ((mem_roots hp).mp hr).1
      · have hlarge := (mem_largeRoots hp hprim).mpr ⟨hr,Nat.pos_of_ne_zero hs⟩
        have heval := evalRow_bound hn hp hprim (List.mem_map.mpr ⟨r,hlarge,rfl⟩) δ (by omega)
        rw [pow_bound]
        refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) (of_decide_eq_true hwidth))
        simpa only [evalRow, List.map_map, Function.comp_def, group, block] using heval
    · refine lt_of_le_of_lt ?_ (of_decide_eq_true hscaled)
      apply le_trans _ (payload_bound hp hprim hw hr)
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  · rw [Nat.odd_iff, ← bank_weight hp hprim hw hx hy hd, ← bankParity_eq]
    exact of_decide_eq_true hpar

private def fromBytes (e : ℕ) : NVec := fun i => (e >>> (8*i.val)) % 256

private def tripleExps (e : ℕ) : NVec × NVec × NVec :=
  (fromBytes e, fromBytes (e >>> 32), fromBytes (e >>> 64))

private def verifiesBanks (a : ℕ) (bc : DirectionKey) (word e : ℕ) : Bool :=
  let p := direction a bc
  let (w, x, y) := tripleExps e
  decide (idot w p = 1 ∧ idot x p = 0 ∧ idot y p = 0 ∧ signedMinor w x y ≠ 0) &&
    (List.range 42).all fun δ =>
      let n := decode word δ
      decide (0 < n ∧ n ≤ 36) && bankOK n δ p w x y

private theorem verifiesBanks_sound {a word e : ℕ} {bc : DirectionKey}
    (hp : Balanced (direction a bc)) (hprim : Primitive (direction a bc))
    (h : verifiesBanks a bc word e = true) {δ : ℕ} (hδ : δ ≤ 41) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n (direction a bc) δ := by
  obtain ⟨haxes, hcases⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hw, hx, hy, hd⟩ := of_decide_eq_true haxes
  have hmem : δ ∈ List.range 42 := List.mem_range.mpr (by omega)
  obtain ⟨hdegree, hcase⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hcases δ hmem)
  obtain ⟨hpos, hle⟩ := of_decide_eq_true hdegree
  exact ⟨decode word δ,hpos,hle,bankOK_sound hle hδ hp hprim hw hx hy hd hcase⟩

private theorem verifiesBanks_intro {a word e : ℕ} {bc : DirectionKey}
    (ha : let p := direction a bc; let (w,x,y) := tripleExps e
      decide (idot w p = 1 ∧ idot x p = 0 ∧ idot y p = 0 ∧ signedMinor w x y ≠ 0) = true)
    (hc : ∀ δ : ℕ, δ < 42 → let n := decode word δ; let (w,x,y) := tripleExps e
      (decide (0 < n ∧ n ≤ 36) && bankOK n δ (direction a bc) w x y) = true) :
    verifiesBanks a bc word e = true := by
  exact Bool.and_eq_true_iff.mpr ⟨ha, List.all_eq_true.mpr fun δ hδ => hc δ (List.mem_range.mp hδ)⟩

private abbrev WitnessRow := DirectionKey × ℕ × ℕ

private def verifyRow (a : ℕ) (r : WitnessRow) : Bool :=
  if a ≤ 8 then verifiesBanks a r.1 r.2.1 r.2.2 else verifies a r.1 r.2.1

private def verifiedRows (a : ℕ) (rows : List WitnessRow) : Bool :=
  rows.all (verifyRow a)

private theorem verify_singleton_bank {a : ℕ} {bc : DirectionKey} {word e : ℕ}
    (ha : a ≤ 8) (hv : verifiesBanks a bc word e = true) :
    verifiedRows a [(bc,word,e)] = true := by
  simpa [verifiedRows, verifyRow, ha] using hv

private def w_1_0 : List WitnessRow := [
  ((-1,-1),2756954566940441619707034508147524191149101350908191193914678970909128405253,310703380446547080709734656)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_1_0 : verifiedRows 1 w_1_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_1_1 : List WitnessRow := [
  ((-1,0),2756954937006240046191459181301276773567929397174670595873774037523066007686,309494454554592283008696576)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_1_1 : verifiedRows 1 w_1_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_1_2 : List WitnessRow := [
  ((-1,1),2756955381848653078839040905784973544173888886673238069124153149760713810434,1213648258156192386252800)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_1_2 : verifiedRows 1 w_1_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_1_3 : List WitnessRow := [
  ((0,0),2756954512388674529212349872077032608565571214770154180816556910368343212161,4722366764344638701568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_1_3 : verifiedRows 1 w_1_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_0 : List WitnessRow := [
  ((-2,-1),2756954499117732104544074487622060276984668330300001554439449957875169382920,313116509719013093948784897)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_0 : verifiedRows 2 w_2_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_1 : List WitnessRow := [
  ((-2,1),2756956655597476771857861916292841209552430429547450816169261679234812248388,2417870086537381524078592)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_1 : verifiedRows 2 w_2_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_2 : List WitnessRow := [
  ((-1,-1),2756954505541781086385145571845951920128124706098216326432087757108867523269,311902879979376003428450305)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_2 : verifiedRows 2 w_2_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_3 : List WitnessRow := [
  ((-1,0),2756955792884145251767044426383930715945424390900579308633328005794564698309,309499176921075152653910017)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_3 : verifiedRows 2 w_2_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_4 : List WitnessRow := [
  ((-1,1),2756955819839131295000607876411992359673497119053210931829558918714253152520,309494454554593382503612416)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_4 : verifiedRows 2 w_2_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_2_5 : List WitnessRow := [
  ((0,1),2756954930160915791206809631928221157226737989137986529759896468809559068998,618970038089435310687518720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_2_5 : verifiedRows 2 w_2_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_0 : List WitnessRow := [
  ((-3,-2),2756954930160891686943027726041771260177936863250859994614346308094827999819,314320713172144853478408448)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_0 : verifiedRows 3 w_3_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_1 : List WitnessRow := [
  ((-3,-1),2756954525764981069400863414783712910659792959649431214668097009230962000521,314325435538627723123491073)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_1 : verifiedRows 3 w_3_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_2 : List WitnessRow := [
  ((-3,1),2756954512599326022584238863966487669853125492566807757198293363785700499846,3631499897668025207291904)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_2 : verifiedRows 3 w_3_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_3 : List WitnessRow := [
  ((-3,2),2756954937006214335176596349974056194847743693038785602660578233364059296134,3636222264150894869217536)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_3 : verifiedRows 3 w_3_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_4 : List WitnessRow := [
  ((-2,-2),2756954505857666935126700428473250957142832111667950405445289949227116954060,620179019321901609765568514)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_4 : verifiedRows 3 w_3_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_5 : List WitnessRow := [
  ((-2,-1),2756954512387029420112461554802158479214192932440841918084912598484858204620,309499176992851280305062145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_5 : verifiedRows 3 w_3_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_6 : List WitnessRow := [
  ((-2,0),2756954525975606054570544628695317450431403430241706770146551659079400714570,618993631475385960669118976)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_6 : verifiedRows 3 w_3_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_7 : List WitnessRow := [
  ((-2,1),2756954943640863802757545973129194719483740009479541156664236253148446224838,309494454554874857480323072)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_7 : verifiedRows 3 w_3_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_8 : List WitnessRow := [
  ((-2,2),2756954067338929529876580739043174331863663782236797289965355676695237513671,618984186742421320890319104)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_8 : verifiedRows 3 w_3_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_9 : List WitnessRow := [
  ((-1,-1),2756954505543402085331917651053911841316010897155953411485614540611639071111,313121232085775243842486273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_9 : verifiedRows 3 w_3_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_10 : List WitnessRow := [
  ((-1,0),2756954498801743405786308320935842365623539727319112132177303638514307711429,309503899287558022299123713)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_10 : verifiedRows 3 w_3_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_11 : List WitnessRow := [
  ((-1,1),2756954930476826546994444366338182019381487217572245868717476892584489283908,309499176921076252148826112)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_11 : verifiedRows 3 w_3_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_12 : List WitnessRow := [
  ((-1,2),2756954067338929536058595523393976845580044747429006669933622579936653762884,1218370624640161543094528)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_12 : verifiedRows 3 w_3_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_13 : List WitnessRow := [
  ((0,1),2756954499224663373541716427522142159224063850603104651069416214741464928581,3626795905589060745363456)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_13 : verifiedRows 3 w_3_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_3_14 : List WitnessRow := [
  ((1,1),2756955361733953137875349701343252189737464183888620914240595203875063746885,311902880051715068148056064)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_3_14 : verifiedRows 3 w_3_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_0 : List WitnessRow := [
  ((-4,-3),2756954498703013514954445484072526365980537227387927306607090838728278062478,626228296999202050197815552)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_0 : verifiedRows 4 w_4_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_1 : List WitnessRow := [
  ((-4,-1),2756954498696456806195541113384398550362555452767676446036061276564303155850,315534361358242352298197249)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_1 : verifiedRows 4 w_4_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_2 : List WitnessRow := [
  ((-4,1),2756954930694033148560843569660177090788848388566828406518175134232598319753,4840425717282654381998080)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_2 : verifiedRows 4 w_4_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_3 : List WitnessRow := [
  ((-4,3),2756954498801769505779211771810354982101442261073538275806550054165341573648,4849870450248393689137408)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_3 : verifiedRows 4 w_4_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_4 : List WitnessRow := [
  ((-3,-3),2757037751011738854534549933865359505215889274148181311597395922802837074637,618970111949031054300545280)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_4 : verifiedRows 4 w_4_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_5 : List WitnessRow := [
  ((-3,-2),2757009288153358105477623938781594669933651828290358055399742044912532902603,313116509718732718483701762)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_5 : verifiedRows 4 w_4_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_6 : List WitnessRow := [
  ((-3,-1),2756954074184202783506176345162063205857289092612520334809704491027748659913,314320731618605261777797377)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_6 : verifiedRows 4 w_4_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_7 : List WitnessRow := [
  ((-3,0),2756954950380901502576988708935381707261057915685734619478603406573029065160,928488086029696768684327424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_7 : verifiedRows 4 w_4_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_8 : List WitnessRow := [
  ((-3,1),2756955361625402068759070440343564407788873891874440111516725135706689409479,3631499897386550230581248)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_8 : verifiedRows 4 w_4_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_9 : List WitnessRow := [
  ((-3,2),2756955799619169687596979142415995109880264625939075217071606262161395733127,3636222192372581079711745)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_9 : verifiedRows 4 w_4_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_10 : List WitnessRow := [
  ((-3,3),2756954532509904262313547237292065714883696396276045428984882214028057809415,928473918930249259260313856)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_10 : verifiedRows 4 w_4_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_11 : List WitnessRow := [
  ((-2,-1),2756954950380875383458635923465984532067813602993351279822667021018302554631,313111805799275397524750593)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_11 : verifiedRows 4 w_4_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_12 : List WitnessRow := [
  ((-2,1),2756954930266202377946068128790288395007546067984162079135124709526933897734,310708102740972356300242944)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_12 : verifiedRows 4 w_4_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_13 : List WitnessRow := [
  ((-2,3),2756955806255515667460884856125610142185753561884496251996807716158994149766,618984186886255038284431616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_13 : verifiedRows 4 w_4_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_14 : List WitnessRow := [
  ((-1,-1),2756954512281793458001006290150454147867759926026390911528367527124522525511,618970075055542906881376257)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_14 : verifiedRows 4 w_4_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_15 : List WitnessRow := [
  ((-1,0),2756954505857668548340194189220465113753869401752558714596604135676753760645,309508621654040891944337409)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_15 : verifiedRows 4 w_4_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_16 : List WitnessRow := [
  ((-1,1),2756954930266253404506099032543798601175750799010577773594839471954417701255,309503899287559121794039808)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_16 : verifiedRows 4 w_4_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_17 : List WitnessRow := [
  ((-1,2),2756954512176430139870473998393059918817083940249150059030724453845422072134,2417870086257006058995968)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_17 : verifiedRows 4 w_4_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_18 : List WitnessRow := [
  ((0,1),2756955361523328554441615899000056424432290907935068486749970315049669775685,4835721725203689920069632)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_18 : verifiedRows 4 w_4_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_4_19 : List WitnessRow := [
  ((1,1),2757009712772519324680520808764587594659105827585392828230848002716906058181,311902880051433593154633728)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_4_19 : verifiedRows 4 w_4_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_0 : List WitnessRow := [
  ((-5,-4),2756982098940185282431796418092780160625747353423144420199534710154906624975,627432500452333809727308032)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_0 : verifiedRows 5 w_5_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_1 : List WitnessRow := [
  ((-5,-3),2757009288053032946037087000352083967647810011569373708560912376302247678862,627437222818816679389168386)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_1 : verifiedRows 5 w_5_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_2 : List WitnessRow := [
  ((-5,-2),2757009281306463859081785678799558985506823729844354684141813001460208690061,316738564811374111827886336)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_2 : verifiedRows 5 w_5_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_3 : List WitnessRow := [
  ((-5,-1),2756954067348827866301514443405961396248424361339986695471995566827978666764,316743287177856981472903425)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_3 : verifiedRows 5 w_5_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_4 : List WitnessRow := [
  ((-5,1),2756954067338903812498797924470264942755530994352221043820001423448731329290,6049351536897283556704256)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_4 : verifiedRows 5 w_5_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_5 : List WitnessRow := [
  ((-5,2),2756981674536561464477861877324043360438285944562999438582949418837380215435,6054073903380153235407361)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_5 : verifiedRows 5 w_5_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_6 : List WitnessRow := [
  ((-5,3),2756954505541730455671824258748445915576817947347499344615258952053218411274,6058796269863022847197440)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_6 : verifiedRows 5 w_5_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_7 : List WitnessRow := [
  ((-5,4),2756954937009453916001317477315223130121665974385361000879657452209463141003,6063518636345892509057280)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_7 : verifiedRows 5 w_5_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_8 : List WitnessRow := [
  ((-4,-4),2756955368260023804001851224521648598791109378415838192191070803279266243406,929664084483478899619135744)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_8 : verifiedRows 5 w_5_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_9 : List WitnessRow := [
  ((-4,-3),2756954080930874701637020426168087850533501955592978867189547415605099950925,314320713171864478013260288)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_9 : verifiedRows 5 w_5_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_10 : List WitnessRow := [
  ((-4,-2),2757009281832973895407155698744750594759629079402267874007006316321414890190,620179019322183084742279170)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_10 : verifiedRows 5 w_5_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_11 : List WitnessRow := [
  ((-4,-1),2756981674320999576356318947833271816483435915910391411279375022973772149452,618993631547162088320270593)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_11 : verifiedRows 5 w_5_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_12 : List WitnessRow := [
  ((-4,0),2756956224133017391093272516621872955412325883010356212314771979869512045194,1237982540584007576699535872)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_12 : verifiedRows 5 w_5_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_13 : List WitnessRow := [
  ((-4,1),2756954943542107818504215591640499069062616173799845809780150468933866787466,4840425717001179405287424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_13 : verifiedRows 5 w_5_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_14 : List WitnessRow := [
  ((-4,2),2756954498699695991656336671016900585077574967467643996359190662266762343049,620197834928800294687015424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_14 : verifiedRows 5 w_5_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_15 : List WitnessRow := [
  ((-4,3),2756955381634660340207744469153154445734177233380210504363272424352943215177,3631518416189317506400257)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_15 : verifiedRows 5 w_5_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_16 : List WitnessRow := [
  ((-4,4),2756954519021702991664413453802730086107902827288502705756265895064200852241,1237963651118077197630308608)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_16 : verifiedRows 5 w_5_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_17 : List WitnessRow := [
  ((-3,-3),2756982105788802568346396181254857727931189961606062769965426400663277196177,929664066036734825909452802)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_17 : verifiedRows 5 w_5_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_18 : List WitnessRow := [
  ((-3,-2),2756927323070241646367246024603696144288259564945663163376381814577407505101,315529638991475817243082753)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_18 : verifiedRows 5 w_5_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_19 : List WitnessRow := [
  ((-3,-1),2756982105892416727937798159210049741349118917964495041370640878266382590604,313121232085215588128915713)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_19 : verifiedRows 5 w_5_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_20 : List WitnessRow := [
  ((-3,0),2756954498803362784850047430075265176614240176239916807061140771666361623244,928492808396179638346317827)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_20 : verifiedRows 5 w_5_20 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_21 : List WitnessRow := [
  ((-3,1),2756954943642534214857617436490514725011962951441759869198630152682282451656,311917028560868460451659776)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_21 : verifiedRows 5 w_5_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_22 : List WitnessRow := [
  ((-3,2),2756954067338929529876558266993998024103766334827768003076054176627337232904,3636222263869419892506625)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_22 : verifiedRows 5 w_5_22 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_23 : List WitnessRow := [
  ((-3,3),2756955361531632036443983572847301852433815346970732771420577988138257121800,928478641296732128888881153)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_23 : verifiedRows 5 w_5_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_24 : List WitnessRow := [
  ((-3,4),2756954499117705589868484661117614290262193652496152012359041482161092330000,928473919074082976654426368)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_24 : verifiedRows 5 w_5_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_25 : List WitnessRow := [
  ((-2,-2),2756982106210025226522668683796031233483851054582650060040947230393600873290,929664047589990752200032768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_25 : verifiedRows 5 w_5_25 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_26 : List WitnessRow := [
  ((-2,-1),2756982112532105565877827172578994296882785424793683954417158806327923892809,311917028632924959289639169)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_26 : verifiedRows 5 w_5_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_27 : List WitnessRow := [
  ((-2,0),2756954498907056488274718093195629915536616307470582545362913341492902785543,619003076208351699959546624)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_27 : verifiedRows 5 w_5_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_28 : List WitnessRow := [
  ((-2,1),2756955368261668549526416451868031219738905603617729135018450971765707403719,309499176921357727125536768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_28 : verifiedRows 5 w_5_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_29 : List WitnessRow := [
  ((-2,2),2756954074078916209316475585087418291291054149399787692142682230019680404167,618993631475387060180746752)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_29 : verifiedRows 5 w_5_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_30 : List WitnessRow := [
  ((-2,3),2756954930057248583330532954296169810890876737452245080516305230544383013319,2432018810737660346302720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_30 : verifiedRows 5 w_5_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_31 : List WitnessRow := [
  ((-1,-1),2756954936902573259368307283047221713486246856563533513126760897358992277960,314334880271872742662406145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_31 : verifiedRows 5 w_5_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_32 : List WitnessRow := [
  ((-1,0),2756955799619170484894593464121356851166097797240030992655780668942892687879,309513344020523761589551105)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_32 : verifiedRows 5 w_5_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_33 : List WitnessRow := [
  ((-1,1),2756954930266201963661951050572006667389199917092227694788266267438642917836,309508621654041991439253504)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_33 : verifiedRows 5 w_5_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_34 : List WitnessRow := [
  ((-1,2),2756954067337284420880807471608331736828877687113563690360296184918084186566,3631518272354504878915840)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_34 : verifiedRows 5 w_5_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_35 : List WitnessRow := [
  ((-1,3),2756955361521656127589674322544641909434445279032302468518077624437134365126,309499177064909969559715841)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_35 : verifiedRows 5 w_5_35 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_36 : List WitnessRow := [
  ((0,1),2756954957338094758182243254971911275797795653612968015743516875642370027973,6044647544818319094775808)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_36 : verifiedRows 5 w_5_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_37 : List WitnessRow := [
  ((0,2),2757092533624987101748771910963547429122184908371208187733176382761319035338,6044665991562392837816321)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_37 : verifiedRows 5 w_5_37 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_38 : List WitnessRow := [
  ((1,1),2756982112742678338017314181797221879697078578935024194715846593236277424647,3636240711174248810479616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_38 : verifiedRows 5 w_5_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_5_39 : List WitnessRow := [
  ((1,2),2756981674322696917317827874923954977812129658691138384525441809561423737224,309499195511654043252424960)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_5_39 : verifiedRows 5 w_5_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_0 : List WitnessRow := [
  ((-6,-5),2758720907663748157456249418449646605132019828978454464642401979289413428434,939340084279391006446715136)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_0 : verifiedRows 6 w_6_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_1 : List WitnessRow := [
  ((-6,-1),2756982119163436693742104879996607949240240400162858882251740113474984141710,317952212997471610647609601)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_1 : verifiedRows 6 w_6_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_2 : List WitnessRow := [
  ((-6,1),2756927316540930966196293753101227172242571475704547019731001650181343859532,7258277356511912731410432)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_2 : verifiedRows 6 w_6_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_3 : List WitnessRow := [
  ((-6,5),2756954930162535980015211922844436954141089089876487031493794471586412155725,7277166822443391328977152)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_3 : verifiedRows 6 w_6_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_4 : List WitnessRow := [
  ((-5,-5),2762255895867400930004721917284200765681732578907319728175056229305829368914,928455177110608344153981184)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_4 : verifiedRows 6 w_6_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_5 : List WitnessRow := [
  ((-5,-4),2756954061227499503603438714926398255983807327917625787292564062379535037520,618970111948471398586974720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_5 : verifiedRows 6 w_6_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_6 : List WitnessRow := [
  ((-5,-3),2756926884971057692892047424952627781707796146943512186547012100486447297746,620202557367622233346867712)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_6 : verifiedRows 6 w_6_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_7 : List WitnessRow := [
  ((-5,-2),2756981688014914621503305225468154932298271329669017956757071615135080567822,618988927628550283213144066)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_7 : verifiedRows 6 w_6_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_8 : List WitnessRow := [
  ((-5,-1),2756982106312019994500749150974615111454535559015533978782511501140160467853,316738583257834520127209729)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_8 : verifiedRows 6 w_6_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_9 : List WitnessRow := [
  ((-5,0),2756982530299306252306609736419957807792587834763516097109252053871717302989,1547476995138318384714744320)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_9 : verifiedRows 6 w_6_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_10 : List WitnessRow := [
  ((-5,1),2756927747794689822947972823059482274218519477683935695843048182480515154699,6049351536615808579993600)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_10 : verifiedRows 6 w_6_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_11 : List WitnessRow := [
  ((-5,2),2756954937111475223757121801734347214382063226372626429927607151258317935373,618970074983766787820159488)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_11 : verifiedRows 6 w_6_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_12 : List WitnessRow := [
  ((-5,3),2756981694542605470754208151926213633766892795401415208181352517294896497804,928455103251574455261069568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_12 : verifiedRows 6 w_6_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_13 : List WitnessRow := [
  ((-5,4),2756954498801717274112171321974465150381833829163826162410202313804776260493,311917028560867369546678273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_13 : verifiedRows 6 w_6_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_14 : List WitnessRow := [
  ((-5,5),2756955395221615178910259708351778154212045924023202469206439047252344619859,1547453383305905136000303360)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_14 : verifiedRows 6 w_6_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_15 : List WitnessRow := [
  ((-4,-3),2756981701284263352910207402273057257847223767275216153556861668060466566286,618993649994751677881647106)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_15 : verifiedRows 6 w_6_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_16 : List WitnessRow := [
  ((-4,-1),2757009726145506740319899612386889615333344626280125168480651185664858043148,618988927628269907748061441)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_16 : verifiedRows 6 w_6_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_17 : List WitnessRow := [
  ((-4,1),2757009712668928860653077332509615178654899896689889388482734158746340602506,618984205332998021055578112)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_17 : verifiedRows 6 w_6_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_18 : List WitnessRow := [
  ((-4,3),2756954505436391649231298029094849962977202541786812883358952498473238045515,4849870378470079899631617)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_18 : verifiedRows 6 w_6_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_19 : List WitnessRow := [
  ((-4,5),2756956682560714039617899773847058968165408591807812633625782847124519039627,1237963651261910915024421120)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_19 : verifiedRows 6 w_6_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_20 : List WitnessRow := [
  ((-3,-2),2756928185790129065170379867563949728942196616293203279424531814370685797197,314325435538628822635249665)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_20 : verifiedRows 6 w_6_20 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_21 : List WitnessRow := [
  ((-3,-1),2756926467197195815145072877783335807398590641959888864733679224440249438923,314320731618890026699456769)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_21 : verifiedRows 6 w_6_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_22 : List WitnessRow := [
  ((-3,1),2756954074393207975128729866841543804710957142097703489323558732903531975246,310708102741253831276953600)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_22 : verifiedRows 6 w_6_22 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_23 : List WitnessRow := [
  ((-3,2),2756954074090435142757608906634767050369365517495121666696328704444257047113,3636222192654056056422401)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_23 : verifiedRows 6 w_6_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_24 : List WitnessRow := [
  ((-3,4),2756954930582164568503038486013658686172304188986272405570837715637188727433,3626814424674402492809472)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_24 : verifiedRows 6 w_6_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_25 : List WitnessRow := [
  ((-2,-1),2757009288153332011763450119998172533068044409666174230528692499514940252874,618970075055824381858021633)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_25 : verifiedRows 6 w_6_25 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_26 : List WitnessRow := [
  ((-2,1),2756955375001758053777566985755555479376283674775389616483776029101939790346,310712825107455225945456640)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_26 : verifiedRows 6 w_6_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_27 : List WitnessRow := [
  ((-2,3),2756954080818902888756394773807420266778049671690792489585214299589539308040,2432018739240821533507840)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_27 : verifiedRows 6 w_6_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_28 : List WitnessRow := [
  ((-1,-1),2757009726357803355444009131282686136951045576188910480631144118762959053449,928455103323632049315708929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_28 : verifiedRows 6 w_6_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_29 : List WitnessRow := [
  ((-1,0),2756954498908701597469595674648497280990624617257469792304209057573505102343,309518066387006631234764801)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_29 : verifiedRows 6 w_6_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_30 : List WitnessRow := [
  ((-1,1),2756954930376451177205671297523682838583801409426211007071042160935569486279,309513344020524861084467200)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_30 : verifiedRows 6 w_6_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_31 : List WitnessRow := [
  ((-1,2),2756954930057248595886388658796301242344857986904818699781802610099455291847,3626795905871635233702144)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_31 : verifiedRows 6 w_6_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_32 : List WitnessRow := [
  ((-1,3),2756954067337335842795593682902044626976936248249174148247859110728973455943,1223092919626192375578625)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_32 : verifiedRows 6 w_6_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_33 : List WitnessRow := [
  ((0,1),2756954498805034019248914850143859305547189314385525960352612994468708123079,7253573364432948269481984)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_33 : verifiedRows 6 w_6_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_34 : List WitnessRow := [
  ((1,1),2757064940335160501651059496442513641279431246266876166270871818708923232711,928455066430143901879828480)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_34 : verifiedRows 6 w_6_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_6_35 : List WitnessRow := [
  ((1,2),2757064502018845905725443533546931420104574156858641902650067284133771506124,3626796049703153604493568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_6_35 : verifiedRows 6 w_6_35 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_0 : List WitnessRow := [
  ((-7,-6),2760488624293739056801819066126012351653382202266829244129230367785903027671,940544287732522765976207616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_0 : verifiedRows 7 w_7_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_1 : List WitnessRow := [
  ((-7,-5),2760487761572180001862242116020163333405461396620524499571217083010681226581,940549010099005635654845444)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_1 : verifiedRows 7 w_7_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_2 : List WitnessRow := [
  ((-7,-4),2758721345766145597732551696153260268469529858405771077273106250205305332948,629850352091563068093367042)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_2 : verifiedRows 7 w_7_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_3 : List WitnessRow := [
  ((-7,-3),2757230568658931735713953776786898414520117440926279821931241172576427656339,629855074458045937721999616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_3 : verifiedRows 7 w_7_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_4 : List WitnessRow := [
  ((-7,-2),2757009281311400780963149814679450335175709263591084304096746599659464365268,319156416450603370177364224)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_4 : verifiedRows 7 w_7_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_5 : List WitnessRow := [
  ((-7,-1),2757064495489509501996225024442082014505923052409915237749428163487371170899,319161138817086239822315777)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_5 : verifiedRows 7 w_7_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_6 : List WitnessRow := [
  ((-7,1),2756954067547960432319392186383762504818996709887672882003573492852036273102,8467203176126541906116608)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_6 : verifiedRows 7 w_7_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_7 : List WitnessRow := [
  ((-7,2),2757009288049690527453175127436710533566200727833974253338135084824268436431,8471925542609411601597186)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_7 : verifiedRows 7 w_7_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_8 : List WitnessRow := [
  ((-7,3),2756954067442622429735586261027542062069881158834541066713944685669156983695,8476647909092281230033409)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_8 : verifiedRows 7 w_7_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_9 : List WitnessRow := [
  ((-7,4),2757037326497891546795965833305843554040729650240577284538798425148239701010,8481370275575150841823488)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_9 : verifiedRows 7 w_7_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_10 : List WitnessRow := [
  ((-7,5),2756955361732307237860619534516957672240237974166464377113498945726203093912,8486092642058020487102976)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_10 : verifiedRows 7 w_7_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_11 : List WitnessRow := [
  ((-7,6),2756955799620815587921224775848479275507671320410163953629723675328113079182,8490815008540890148897024)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_11 : verifiedRows 7 w_7_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_12 : List WitnessRow := [
  ((-6,-6),2764021455598120212778259306186071133738072531192031841217923107272147428631,1239149149645056189472571648)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_12 : verifiedRows 7 w_7_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_13 : List WitnessRow := [
  ((-6,-5),2758721352502815556857558018229079175342453659232152410381971239300869469396,626228296998921674732667392)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_13 : verifiedRows 7 w_7_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_14 : List WitnessRow := [
  ((-6,-4),2762254615376944243233337551791837352040031745233484134731507372276724606099,620202557438835419634532864)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_14 : verifiedRows 7 w_7_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_15 : List WitnessRow := [
  ((-6,-3),2756954943640991548255718989823176314564315341734141984803669944350932542545,928459862583884541356737024)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_15 : verifiedRows 7 w_7_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_16 : List WitnessRow := [
  ((-6,-2),2756982537042585936883000659079488439134512107116606705838270581220743115797,620179019322464559718989826)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_16 : verifiedRows 7 w_7_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_17 : List WitnessRow := [
  ((-6,-1),2756982543782571806478740587876402708177890495601269032150430605515415155663,317947509077449149301915905)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_17 : verifiedRows 7 w_7_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_18 : List WitnessRow := [
  ((-6,0),2757037319655883189335478899448711020479621720454291082235347585861626155919,1856971449692629192729952768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_18 : verifiedRows 7 w_7_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_19 : List WitnessRow := [
  ((-6,1),2757009732887169035673778743966577093195473500950206962289114855642892653518,7258277356230437754699776)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_19 : verifiedRows 7 w_7_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_20 : List WitnessRow := [
  ((-6,2),2756954067338903825049959232907320554783645279064110889963083646719785493327,620197834929081769663726080)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_20 : verifiedRows 7 w_7_20 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_21 : List WitnessRow := [
  ((-6,3),2756954067337284427545702022972916133848708429102691862589032612497612133390,928478641297013603882304000)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_21 : verifiedRows 7 w_7_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_22 : List WitnessRow := [
  ((-6,4),2756982105787131766773310107405406050428201017524793972846131607058976920397,618984186742985370338721793)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_22 : verifiedRows 7 w_7_22 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_23 : List WitnessRow := [
  ((-6,5),2756954512281743247367654521825780344467180817335381716789187546633096450895,928473919002590527298207745)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_23 : verifiedRows 7 w_7_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_24 : List WitnessRow := [
  ((-6,6),2756955361523327361901164814667343719308388039832318794157920978948695860049,1856943115493733074370298112)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_24 : verifiedRows 7 w_7_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_25 : List WitnessRow := [
  ((-5,-5),2758721352504461042873192127342128903197022497947330360484956447747957929299,1239149131198312115779731460)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_25 : verifiedRows 7 w_7_25 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_26 : List WitnessRow := [
  ((-5,-4),2757009281316313184481927598670372810672635896454583029128141381780999054423,620179019322464555424153601)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_26 : verifiedRows 7 w_7_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_27 : List WitnessRow := [
  ((-5,-3),2757120140610373862168264768801034272672122892055732163938712677300234433552,315529638991479107187900418)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_27 : verifiedRows 7 w_7_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_28 : List WitnessRow := [
  ((-5,-2),2756981687802696746539572079454709611168265796231581255704447225263656858703,317947490630705075592560641)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_28 : verifiedRows 7 w_7_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_29 : List WitnessRow := [
  ((-5,-1),2756981674533270053527561461617659540541872738934264920714305927331116803023,620202557367623332858429697)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_29 : verifiedRows 7 w_7_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_30 : List WitnessRow := [
  ((-5,0),2756954080822194669856494869536099805218779935860399480804491966038312543053,1547481717504801254393511941)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_30 : verifiedRows 7 w_7_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_31 : List WitnessRow := [
  ((-5,1),2756954087557218710328560268000030895727430463857330380012411867250573759309,314334880343370685265018880)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_31 : verifiedRows 7 w_7_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_32 : List WitnessRow := [
  ((-5,2),2756954067337259123960104072184437846106509124606020525949977227824893318093,6054073903098678258696450)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_32 : verifiedRows 7 w_7_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_33 : List WitnessRow := [
  ((-5,3),2756954067656614772210648280923618578425011399686706633034732138405300060941,4840444164309302579953920)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_33 : verifiedRows 7 w_7_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_34 : List WitnessRow := [
  ((-5,4),2756954512283390352585893189635698868624144976779682214274600222474846667596,620197834929081773958627329)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_34 : verifiedRows 7 w_7_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_35 : List WitnessRow := [
  ((-5,5),2756954943645799512958978157416216059097458073994372758226351109579263234894,1547458105672388005628936194)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_35 : verifiedRows 7 w_7_35 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_36 : List WitnessRow := [
  ((-5,6),2756957531904372465748163087327567784312425001561665767125585691638555267917,1547453383449738853394415872)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_36 : verifiedRows 7 w_7_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_37 : List WitnessRow := [
  ((-4,-4),2756982112421804924229714510770768037250149683266697440747461462372976509908,1239149112751568042053337090)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_37 : verifiedRows 7 w_7_37 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_38 : List WitnessRow := [
  ((-4,-3),2756982126428442962211331277780834960567585974476526916600398444154609796047,619003076280127827610828801)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_38 : verifiedRows 7 w_7_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_39 : List WitnessRow := [
  ((-4,-2),2756982112421804924327722377601699933536366180779395416204351537173025321877,928459844137140467647250944)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_39 : verifiedRows 7 w_7_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_40 : List WitnessRow := [
  ((-4,-1),2756954074077271489298791219644958266748060122374605199284642543989352092621,314330157904830217303621889)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_40 : verifiedRows 7 w_7_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_41 : List WitnessRow := [
  ((-4,0),2756956244354623699482640957942132587389077222091789720984830058335776326350,1237991985316973316006739971)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_41 : verifiedRows 7 w_7_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_42 : List WitnessRow := [
  ((-4,1),2756982112423450428791561730069555742892442518046723045257008288737052636044,4840425717565228870336512)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_42 : verifiedRows 7 w_7_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_43 : List WitnessRow := [
  ((-4,2),2756981681064303365099896672479512950860649527550474849148179337443567252493,620202557295283164332163584)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_43 : verifiedRows 7 w_7_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_44 : List WitnessRow := [
  ((-4,3),2756954498907055690984670088324234312914768779718417041501752105145442812684,4849870449966918712426497)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_44 : verifiedRows 7 w_7_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_45 : List WitnessRow := [
  ((-4,4),2756954930274456007200300153639765580980653432970832329585548070254594016077,1237973095851042936904089601)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_45 : verifiedRows 7 w_7_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_46 : List WitnessRow := [
  ((-4,5),2756954930371566480820035964921429868350650122679368736445610316568573293325,3636240782672187134902528)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_46 : verifiedRows 7 w_7_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_47 : List WitnessRow := [
  ((-3,-3),2756955368261669315033990035875049508870255311622293088566360572522412434318,1239149094304823968343917056)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_47 : verifiedRows 7 w_7_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_48 : List WitnessRow := [
  ((-3,-2),2756981687909602713127183439414552880728144355783375969262585144449878512462,309503899360180765313859585)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_48 : verifiedRows 7 w_7_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_49 : List WitnessRow := [
  ((-3,-1),2756982106002665533278318975359621170928064454344240501936681587455248089869,314320731619171501676167425)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_49 : verifiedRows 7 w_7_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_50 : List WitnessRow := [
  ((-3,0),2756981701282643559462713972256078930960627003259786685092531325982085268171,928502253129145377619968768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_50 : verifiedRows 7 w_7_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_51 : List WitnessRow := [
  ((-3,1),2756954067444268335926272727076548560778615475642666610229726390655721714315,309499176921639202102247424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_51 : verifiedRows 7 w_7_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_52 : List WitnessRow := [
  ((-3,2),2756954499012369181578149084439519713925499596865771190009688418334335091407,618984205189729444064919553)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_52 : verifiedRows 7 w_7_52 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_53 : List WitnessRow := [
  ((-3,3),2756955793089859026163800841826496204153071635612612714419569325708426924750,928488086029697868195955200)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_53 : verifiedRows 7 w_7_53 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_54 : List WitnessRow := [
  ((-3,4),2756954930164207641256949090057793358452895988416457107667233658001792221899,3645666996835159166222592)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_54 : verifiedRows 7 w_7_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_55 : List WitnessRow := [
  ((-3,5),2756954505543376367949587502838419531293167918608085313199439991815195898570,928478641440565846316482562)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_55 : verifiedRows 7 w_7_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_56 : List WitnessRow := [
  ((-2,-2),2756982112737741817970096898033896222105439136671178141981297910960559543120,1239149075858079894651011075)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_56 : verifiedRows 7 w_7_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_57 : List WitnessRow := [
  ((-2,-1),2757009281520303134826441094489931191512895944091918714371061996377562731596,311921750999407828934852865)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_57 : verifiedRows 7 w_7_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_58 : List WitnessRow := [
  ((-2,0),2756981674428009202807363035004579957383343088002256230057500788398666322571,619012520941317439249974272)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_58 : verifiedRows 7 w_7_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_59 : List WitnessRow := [
  ((-2,1),2756954512281768148731384260708784715293113282469407067272895980285937103566,309503899287840596770750464)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_59 : verifiedRows 7 w_7_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_60 : List WitnessRow := [
  ((-2,2),2756955368366980803434307105930215813886322251596166066721871066792359929233,619003076208352799471174400)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_60 : verifiedRows 7 w_7_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_61 : List WitnessRow := [
  ((-2,3),2756954930164309242522160987789997658138456355547669961257143167574780191305,2432018810738759857930496)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_61 : verifiedRows 7 w_7_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_62 : List WitnessRow := [
  ((-2,4),2756954930266203564324402147856240597897506555340782696156883416158700876489,4840462538713207779885568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_62 : verifiedRows 7 w_7_62 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_63 : List WitnessRow := [
  ((-1,-1),2757009719522557803125607292034292459972897826503963224540018545246471500426,315548528457970241482326017)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_63 : verifiedRows 7 w_7_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_64 : List WitnessRow := [
  ((-1,0),2756954930271139287470920683409768948685466322658560930691934866211348730505,309522788753489500879978497)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_64 : verifiedRows 7 w_7_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_65 : List WitnessRow := [
  ((-1,1),2756955792880854638312101146740123925576759619424159101566841978824352633480,309518066387007730729680896)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_65 : verifiedRows 7 w_7_65 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_66 : List WitnessRow := [
  ((-1,2),2756955806469431266388919912666806495606131517371629487007660138658041471498,4840444091969134053622016)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_66 : verifiedRows 7 w_7_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_67 : List WitnessRow := [
  ((-1,3),2756954930476826559548647474566500912279638137359379143849784523941873750600,3636240638838474052534273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_67 : verifiedRows 7 w_7_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_68 : List WitnessRow := [
  ((-1,4),2756955806464520061793509345107224058205664801629753544110140088401493533193,309503899431392839204929537)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_68 : verifiedRows 7 w_7_68 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_69 : List WitnessRow := [
  ((0,1),2756956689508034738960717076658053836460334111373301294491379624533505118727,8462499184047577444188160)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_69 : verifiedRows 7 w_7_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_70 : List WitnessRow := [
  ((0,2),2756954498805034012974949193185757358093860922216089786237107173625971646983,8462517630791651204005890)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_70 : verifiedRows 7 w_7_70 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_71 : List WitnessRow := [
  ((0,3),2756954950591474261965992344090253371061304519503058304123804560757082329608,8462536077535724896780289)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_71 : verifiedRows 7 w_7_71 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_72 : List WitnessRow := [
  ((1,1),2756955799726179709615746059194938757301776797642253777214627067307116761736,4849888897271747630399488)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_72 : verifiedRows 7 w_7_72 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_73 : List WitnessRow := [
  ((1,2),2757009712772543033099195578612091015618858705169863455706222657268204999175,309499195368383280106701056)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_73 : verifiedRows 7 w_7_73 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_74 : List WitnessRow := [
  ((1,3),2756982105892519578252822545909129458118667195705456440185190495722770043657,309503917878136912897638656)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_74 : verifiedRows 7 w_7_74 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_7_75 : List WitnessRow := [
  ((2,2),2756982112948444727376517166545301720286272244521565935994915830743563538956,1239149002071103599812870145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_7_75 : verifiedRows 7 w_7_75 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_0 : List WitnessRow := [
  ((-8,-7),2756954505755697922001979153223459359410150086169147052475078328895590725400,1252451871559579962695614720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_0 : verifiedRows 8 w_8_0 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_1 : List WitnessRow := [
  ((-8,-5),2756956662655071930755527280321572662286948278093819922691367101922335372630,941757935918620264796258304)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_1 : verifiedRows 8 w_8_1 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_2 : List WitnessRow := [
  ((-8,-3),2756955799736001716469977704118187377250416164847120301792287676738305602836,631064000277660566930064387)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_2 : verifiedRows 8 w_8_2 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_3 : List WitnessRow := [
  ((-8,-1),2756954519024994823182181263487911975592435323326066098591129180272396407954,320370064636700868997021953)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_3 : verifiedRows 8 w_8_3 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_4 : List WitnessRow := [
  ((-8,1),2756954512388751699904174394973214590657369415944277601551573999979487364177,9676128995741171080822784)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_4 : verifiedRows 8 w_8_4 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_5 : List WitnessRow := [
  ((-8,3),2756954505545021878784033629903282736708494148952227663823999777075981001744,9685573728706910371381504)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_5 : verifiedRows 8 w_8_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_6 : List WitnessRow := [
  ((-8,5),2756954505650359078776913062801150089971921189725479953510721987005972284561,9695018461672649711944449)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_6 : verifiedRows 8 w_8_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_7 : List WitnessRow := [
  ((-8,7),2756954505755697482502131835772103977310109793680887936534984432256157025488,9704463194638388968816896)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_7 : verifiedRows 8 w_8_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_8 : List WitnessRow := [
  ((-7,-7),2756954937009506562346378751752280060132088524807762470013470024265593878039,1237940242272185634007417088)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_8 : verifiedRows 8 w_8_8 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_9 : List WitnessRow := [
  ((-7,-6),2757009732995925410057732348104984190459855748846355269077592740306636596758,627432500452053434262159872)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_9 : verifiedRows 8 w_8_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_10 : List WitnessRow := [
  ((-7,-5),2757009712774163630509103614947640961381832407008898397239308227330757715413,618970111949593999958934016)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_10 : verifiedRows 8 w_8_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_11 : List WitnessRow := [
  ((-7,-4),2757037326497943370538793613572089959038690591984362435395427954154936288532,928488104549062485896921600)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_11 : verifiedRows 8 w_8_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_12 : List WitnessRow := [
  ((-7,-3),2757009712772517736575267483425703503003297948245348207805717146806504207639,625028815984331482692911616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_12 : verifiedRows 8 w_8_12 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_13 : List WitnessRow := [
  ((-7,-2),2756954519021703399971822967123162656822282814430949132529153326354725942548,315534361430297764492738562)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_13 : verifiedRows 8 w_8_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_14 : List WitnessRow := [
  ((-7,-1),2756955389006570578654372643925167933344340059714357201465058246559309829521,319156434897063778476622081)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_14 : verifiedRows 8 w_8_14 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_15 : List WitnessRow := [
  ((-7,0),2756954943644180121344125297468282053380596132557346097076942908063771329489,2166465904246940000745161216)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_15 : verifiedRows 8 w_8_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_16 : List WitnessRow := [
  ((-7,1),2756954937113172539513725575273782157894748411562917319581328167066135491536,8467203175845066929405952)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_16 : verifiedRows 8 w_8_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_17 : List WitnessRow := [
  ((-7,2),2756954936900903663099924200194992067747662383459885479317276861833674834896,620197834929362149423776256)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_17 : verifiedRows 8 w_8_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_18 : List WitnessRow := [
  ((-7,3),2756954499117706782816747193745381515526249342425470237576478227350578590675,928473937520825959442350592)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_18 : verifiedRows 8 w_8_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_19 : List WitnessRow := [
  ((-7,4),2756954498805086238556403088131058875080549134552713176735715026174784898256,1239149075786022300579660032)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_19 : verifiedRows 8 w_8_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_20 : List WitnessRow := [
  ((-7,5),2756955799620816397560145794719651687692250783777000942141426743610556871631,929687567116909712328688128)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_20 : verifiedRows 8 w_8_20 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_21 : List WitnessRow := [
  ((-7,6),2756954505754078096965226623836298672722309625904499253161068403015798813647,4835758691314580370489345)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_21 : verifiedRows 8 w_8_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_22 : List WitnessRow := [
  ((-7,7),2756954512285084875130353092784872679949398555706325920422583145697594115089,2166432847681561012740292864)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_22 : verifiedRows 8 w_8_22 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_23 : List WitnessRow := [
  ((-6,-5),2762254649287503371994008030561484661531414850659004252402077672993627649364,618993650065964864169443329)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_23 : verifiedRows 8 w_8_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_24 : List WitnessRow := [
  ((-6,-3),2756982105788776066127098130895440562623995784977960629630311340028532696277,929664066037016300886163458)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_24 : verifiedRows 8 w_8_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_25 : List WitnessRow := [
  ((-6,-1),2756981674638609688351010677456166426263782632102579161819791006191553934479,618993631548008703683723521)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_25 : verifiedRows 8 w_8_25 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_26 : List WitnessRow := [
  ((-6,1),2756954081133297893863389861059672874514647469452706387117106806815604138894,315543806162985314439725056)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_26 : verifiedRows 8 w_8_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_27 : List WitnessRow := [
  ((-6,3),2757036888504250474223374023406045639998293652166256531839696354458415719310,929692289483111102702288898)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_27 : verifiedRows 8 w_8_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_28 : List WitnessRow := [
  ((-6,5),2756955792880829730766475952376114701872119373003090503663055422732797281230,4845166602286816326320129)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_28 : verifiedRows 8 w_8_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_29 : List WitnessRow := [
  ((-6,7),2756956662661705377182686753189806916188115447537908991240500138845780116622,1856943115637566791764410624)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_29 : verifiedRows 8 w_8_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_30 : List WitnessRow := [
  ((-5,-5),2762254608533341815991091201307970829512540809036454694171110285286935446867,1237940205378697486605222656)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_30 : verifiedRows 8 w_8_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_31 : List WitnessRow := [
  ((-5,-4),2757065789357892899037311887734323246900532711137261202843917125728334320787,620207279734105102992015362)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_31 : verifiedRows 8 w_8_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_32 : List WitnessRow := [
  ((-5,-3),2756954074078890887296489533111310859746604198386330211292517374054163100756,628641444718408847201403648)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_32 : verifiedRows 8 w_8_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_33 : List WitnessRow := [
  ((-5,-2),2756981681064304576778247834578641667007193432793092598905942539838442238991,315534361357961976833245696)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_33 : verifiedRows 8 w_8_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_34 : List WitnessRow := [
  ((-5,-1),2757036888400455132261715712670435986894314610123812573757883558146229728145,618988927628551382724772097)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_34 : verifiedRows 8 w_8_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_35 : List WitnessRow := [
  ((-5,0),2756954074184204785901558483257211303643938257033853014373126465264245330829,1547486439871284124021949696)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_35 : verifiedRows 8 w_8_35 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_36 : List WitnessRow := [
  ((-5,1),2756954930057197594437757466010778928653904641043131429048947919826102047631,314320750137406933803532288)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_36 : verifiedRows 8 w_8_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_37 : List WitnessRow := [
  ((-5,2),2756981674327633431087895521389763821820840292713741581870462440297012450125,4835721797826432951386624)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_37 : verifiedRows 8 w_8_37 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_38 : List WitnessRow := [
  ((-5,3),2756981674538233496264879091584317794460515585805295236460885545655610168205,6058796269581547870486784)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_38 : verifiedRows 8 w_8_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_39 : List WitnessRow := [
  ((-5,4),2756954498801768708783620311901238531257743953531772591347605834228965893134,6063518564567578719551489)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_39 : verifiedRows 8 w_8_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_40 : List WitnessRow := [
  ((-5,5),2756954498803388508609165996292392078268345281969641587959757582453396792141,1547462828038870875307508480)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_40 : verifiedRows 8 w_8_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_41 : List WitnessRow := [
  ((-5,6),2756954937007834932293939164587504060397871172014770570215481662045553746767,620197834929082873453543680)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_41 : verifiedRows 8 w_8_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_42 : List WitnessRow := [
  ((-4,-3),2756954067337258314213931936740884383919309918807109550154298143185053746191,315529638991760582164742145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_42 : verifiedRows 8 w_8_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_43 : List WitnessRow := [
  ((-4,-1),2756954498801717280292725838109616556225569457476205795388538642086515237710,315529657438504655874162945)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_43 : verifiedRows 8 w_8_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_44 : List WitnessRow := [
  ((-4,1),2756956244352953299844893595795354521188982474857654479639420088193404691277,4840425717283753893625856)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_44 : verifiedRows 8 w_8_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_45 : List WitnessRow := [
  ((-4,3),2756954498808325009726950451158039846075801799250953072311063872474806010700,4840444164027827619889153)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_45 : verifiedRows 8 w_8_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_46 : List WitnessRow := [
  ((-4,5),2756954512497303145546871131446460681331873894125533205846580539847523488652,4840462610771901312729344)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_46 : verifiedRows 8 w_8_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_47 : List WitnessRow := [
  ((-3,-3),2756954498801794815053363579249812099277038384852808939270364447756173501392,1237940168485209339185922051)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_47 : verifiedRows 8 w_8_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_48 : List WitnessRow := [
  ((-3,-2),2756955368366981606604469004626615725007444858469278220142167050025812153230,315534361358524926786666497)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_48 : verifiedRows 8 w_8_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_49 : List WitnessRow := [
  ((-3,-1),2756954067445861614997131535517404050652245078922526137066697962284274213839,309503899431391748283171073)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_49 : verifiedRows 8 w_8_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_50 : List WitnessRow := [
  ((-3,0),2756954498801717682028770532517657156262151526558765501929665372907692405515,928506975495628247298736132)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_50 : verifiedRows 8 w_8_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_51 : List WitnessRow := [
  ((-3,1),2756954067442597132920600757828784549718277313990609145123053702205551719117,311921750927351330096873472)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_51 : verifiedRows 8 w_8_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_52 : List WitnessRow := [
  ((-3,2),2756954930160890475555898613225791585143916741192350173111951425426330280652,3636222263870519404134401)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_52 : verifiedRows 8 w_8_52 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_53 : List WitnessRow := [
  ((-3,3),2756954505541781086579819291040722543128332007552582301715167354361700205523,928492808396180737824587777)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_53 : verifiedRows 8 w_8_53 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_54 : List WitnessRow := [
  ((-3,4),2756954498801742991399561604591731170156037813554137344556167813551119971084,3645666925338320353427712)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_54 : verifiedRows 8 w_8_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_55 : List WitnessRow := [
  ((-3,5),2756954512285033453109820912741076561687768084059466683593696188491384009420,1237940094697672289122517249)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_55 : verifiedRows 8 w_8_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_56 : List WitnessRow := [
  ((-2,-1),2757009733097841431895639210243851126180448446901561989944434513624599151308,313130676819022458109559041)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_56 : verifiedRows 8 w_8_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_57 : List WitnessRow := [
  ((-2,1),2756956224557686950803503543948885804011981550811517398188662455978587112138,310717547473938095590670336)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_57 : verifiedRows 8 w_8_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_58 : List WitnessRow := [
  ((-2,3),2756955792984496128796943965099584630087595446364235348135923843225044697743,618984205189449068583125248)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_58 : verifiedRows 8 w_8_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_59 : List WitnessRow := [
  ((-2,5),2756954519233999198775354854209516541354632496181746606962499565923794199371,618993631619220777574859264)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_59 : verifiedRows 8 w_8_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_60 : List WitnessRow := [
  ((-1,-1),2757009726464763154161864766655625282493662492464733381820543204962479157899,1237940131591721191750041601)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_60 : verifiedRows 8 w_8_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_61 : List WitnessRow := [
  ((-1,0),2756954930162561283211507759070966006419431781877953616715523261775359550153,309527511119972370525192193)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_61 : verifiedRows 8 w_8_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_62 : List WitnessRow := [
  ((-1,1),2756954505862603455173775525750896875460611568131193222242991150402413834891,309522788753490600374894592)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_62 : verifiedRows 8 w_8_62 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_63 : List WitnessRow := [
  ((-1,2),2756954930585455985828518486754730090455928777065929449396798516163148300878,4835721725486264408408320)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_63 : verifiedRows 8 w_8_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_64 : List WitnessRow := [
  ((-1,3),2756954936900878341273078571329466502278885396843593932163733935700578968142,3631518272355604407320577)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_64 : verifiedRows 8 w_8_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_65 : List WitnessRow := [
  ((-1,4),2756954512281845281752910077335889966058699910169764331679728961209395884618,1227815286109062020792321)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_65 : verifiedRows 8 w_8_65 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_66 : List WitnessRow := [
  ((0,1),2756954505548312090706753771028347689410787380885284596117934303525082546761,9671425003662206618894336)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_66 : verifiedRows 8 w_8_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_67 : List WitnessRow := [
  ((0,3),2756954498801743418340535742799599647914633889631810672510166886697394549452,9671461897150354038128641)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_67 : verifiedRows 8 w_8_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_68 : List WitnessRow := [
  ((1,1),2756954539454010627534044571179238357078369058711717153903425224219711545993,1237940094698233044314161152)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_68 : verifiedRows 8 w_8_68 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_69 : List WitnessRow := [
  ((1,2),2756954937123019849570332511184120425563698058488590944688576238113856725577,3636240710614597391876352)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_69 : verifiedRows 8 w_8_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_70 : List WitnessRow := [
  ((1,3),2756954930161018271560528666089483013620426072653812802238493701530104672841,309503917878135813386010880)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_70 : verifiedRows 8 w_8_70 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_8_71 : List WitnessRow := [
  ((2,3),2757037373993864045986034486966366227380199849824668877730111204315902812875,18908056791844206477313)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_8_71 : verifiedRows 8 w_8_71 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def witnessChunks (a : ℕ) : List (List WitnessRow) :=
  match a with
  | 1 => [w_1_0, w_1_1, w_1_2, w_1_3]
  | 2 => [w_2_0, w_2_1, w_2_2, w_2_3, w_2_4, w_2_5]
  | 3 => [w_3_0, w_3_1, w_3_2, w_3_3, w_3_4, w_3_5, w_3_6, w_3_7, w_3_8, w_3_9, w_3_10, w_3_11, w_3_12, w_3_13, w_3_14]
  | 4 => [w_4_0, w_4_1, w_4_2, w_4_3, w_4_4, w_4_5, w_4_6, w_4_7, w_4_8, w_4_9, w_4_10, w_4_11, w_4_12, w_4_13, w_4_14, w_4_15, w_4_16, w_4_17, w_4_18, w_4_19]
  | 5 => [w_5_0, w_5_1, w_5_2, w_5_3, w_5_4, w_5_5, w_5_6, w_5_7, w_5_8, w_5_9, w_5_10, w_5_11, w_5_12, w_5_13, w_5_14, w_5_15, w_5_16, w_5_17, w_5_18, w_5_19, w_5_20, w_5_21, w_5_22, w_5_23, w_5_24, w_5_25, w_5_26, w_5_27, w_5_28, w_5_29, w_5_30, w_5_31, w_5_32, w_5_33, w_5_34, w_5_35, w_5_36, w_5_37, w_5_38, w_5_39]
  | 6 => [w_6_0, w_6_1, w_6_2, w_6_3, w_6_4, w_6_5, w_6_6, w_6_7, w_6_8, w_6_9, w_6_10, w_6_11, w_6_12, w_6_13, w_6_14, w_6_15, w_6_16, w_6_17, w_6_18, w_6_19, w_6_20, w_6_21, w_6_22, w_6_23, w_6_24, w_6_25, w_6_26, w_6_27, w_6_28, w_6_29, w_6_30, w_6_31, w_6_32, w_6_33, w_6_34, w_6_35]
  | 7 => [w_7_0, w_7_1, w_7_2, w_7_3, w_7_4, w_7_5, w_7_6, w_7_7, w_7_8, w_7_9, w_7_10, w_7_11, w_7_12, w_7_13, w_7_14, w_7_15, w_7_16, w_7_17, w_7_18, w_7_19, w_7_20, w_7_21, w_7_22, w_7_23, w_7_24, w_7_25, w_7_26, w_7_27, w_7_28, w_7_29, w_7_30, w_7_31, w_7_32, w_7_33, w_7_34, w_7_35, w_7_36, w_7_37, w_7_38, w_7_39, w_7_40, w_7_41, w_7_42, w_7_43, w_7_44, w_7_45, w_7_46, w_7_47, w_7_48, w_7_49, w_7_50, w_7_51, w_7_52, w_7_53, w_7_54, w_7_55, w_7_56, w_7_57, w_7_58, w_7_59, w_7_60, w_7_61, w_7_62, w_7_63, w_7_64, w_7_65, w_7_66, w_7_67, w_7_68, w_7_69, w_7_70, w_7_71, w_7_72, w_7_73, w_7_74, w_7_75]
  | 8 => [w_8_0, w_8_1, w_8_2, w_8_3, w_8_4, w_8_5, w_8_6, w_8_7, w_8_8, w_8_9, w_8_10, w_8_11, w_8_12, w_8_13, w_8_14, w_8_15, w_8_16, w_8_17, w_8_18, w_8_19, w_8_20, w_8_21, w_8_22, w_8_23, w_8_24, w_8_25, w_8_26, w_8_27, w_8_28, w_8_29, w_8_30, w_8_31, w_8_32, w_8_33, w_8_34, w_8_35, w_8_36, w_8_37, w_8_38, w_8_39, w_8_40, w_8_41, w_8_42, w_8_43, w_8_44, w_8_45, w_8_46, w_8_47, w_8_48, w_8_49, w_8_50, w_8_51, w_8_52, w_8_53, w_8_54, w_8_55, w_8_56, w_8_57, w_8_58, w_8_59, w_8_60, w_8_61, w_8_62, w_8_63, w_8_64, w_8_65, w_8_66, w_8_67, w_8_68, w_8_69, w_8_70, w_8_71]
  | _ => []

private def witnessRows (a : ℕ) : List WitnessRow := (witnessChunks a).flatten

private theorem verifiedFlatten (a : ℕ) (xs : List (List WitnessRow)) :
    verifiedRows a xs.flatten = xs.all (verifiedRows a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change verifiedRows a (x ++ xs.flatten) = (verifiedRows a x && xs.all (verifiedRows a))
    rw [← ih]
    unfold verifiedRows
    rw [List.all_append]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem rows_cover (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) :
    (witnessRows a).map Prod.fst = candidates a := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_verified (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 8) :
    verifiedRows a (witnessRows a) = true := by
  rw [witnessRows, verifiedFlatten]
  interval_cases a
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_1_0, c_w_1_1, c_w_1_2, c_w_1_3]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_2_0, c_w_2_1, c_w_2_2, c_w_2_3, c_w_2_4, c_w_2_5]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_3_0, c_w_3_1, c_w_3_2, c_w_3_3, c_w_3_4, c_w_3_5, c_w_3_6, c_w_3_7, c_w_3_8, c_w_3_9, c_w_3_10, c_w_3_11, c_w_3_12, c_w_3_13, c_w_3_14]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_4_0, c_w_4_1, c_w_4_2, c_w_4_3, c_w_4_4, c_w_4_5, c_w_4_6, c_w_4_7, c_w_4_8, c_w_4_9, c_w_4_10, c_w_4_11, c_w_4_12, c_w_4_13, c_w_4_14, c_w_4_15, c_w_4_16, c_w_4_17, c_w_4_18, c_w_4_19]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_5_0, c_w_5_1, c_w_5_2, c_w_5_3, c_w_5_4, c_w_5_5, c_w_5_6, c_w_5_7, c_w_5_8, c_w_5_9, c_w_5_10, c_w_5_11, c_w_5_12, c_w_5_13, c_w_5_14, c_w_5_15, c_w_5_16, c_w_5_17, c_w_5_18, c_w_5_19, c_w_5_20, c_w_5_21, c_w_5_22, c_w_5_23, c_w_5_24, c_w_5_25, c_w_5_26, c_w_5_27, c_w_5_28, c_w_5_29, c_w_5_30, c_w_5_31, c_w_5_32, c_w_5_33, c_w_5_34, c_w_5_35, c_w_5_36, c_w_5_37, c_w_5_38, c_w_5_39]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_6_0, c_w_6_1, c_w_6_2, c_w_6_3, c_w_6_4, c_w_6_5, c_w_6_6, c_w_6_7, c_w_6_8, c_w_6_9, c_w_6_10, c_w_6_11, c_w_6_12, c_w_6_13, c_w_6_14, c_w_6_15, c_w_6_16, c_w_6_17, c_w_6_18, c_w_6_19, c_w_6_20, c_w_6_21, c_w_6_22, c_w_6_23, c_w_6_24, c_w_6_25, c_w_6_26, c_w_6_27, c_w_6_28, c_w_6_29, c_w_6_30, c_w_6_31, c_w_6_32, c_w_6_33, c_w_6_34, c_w_6_35]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_7_0, c_w_7_1, c_w_7_2, c_w_7_3, c_w_7_4, c_w_7_5, c_w_7_6, c_w_7_7, c_w_7_8, c_w_7_9, c_w_7_10, c_w_7_11, c_w_7_12, c_w_7_13, c_w_7_14, c_w_7_15, c_w_7_16, c_w_7_17, c_w_7_18, c_w_7_19, c_w_7_20, c_w_7_21, c_w_7_22, c_w_7_23, c_w_7_24, c_w_7_25, c_w_7_26, c_w_7_27, c_w_7_28, c_w_7_29, c_w_7_30, c_w_7_31, c_w_7_32, c_w_7_33, c_w_7_34, c_w_7_35, c_w_7_36, c_w_7_37, c_w_7_38, c_w_7_39, c_w_7_40, c_w_7_41, c_w_7_42, c_w_7_43, c_w_7_44, c_w_7_45, c_w_7_46, c_w_7_47, c_w_7_48, c_w_7_49, c_w_7_50, c_w_7_51, c_w_7_52, c_w_7_53, c_w_7_54, c_w_7_55, c_w_7_56, c_w_7_57, c_w_7_58, c_w_7_59, c_w_7_60, c_w_7_61, c_w_7_62, c_w_7_63, c_w_7_64, c_w_7_65, c_w_7_66, c_w_7_67, c_w_7_68, c_w_7_69, c_w_7_70, c_w_7_71, c_w_7_72, c_w_7_73, c_w_7_74, c_w_7_75]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_8_0, c_w_8_1, c_w_8_2, c_w_8_3, c_w_8_4, c_w_8_5, c_w_8_6, c_w_8_7, c_w_8_8, c_w_8_9, c_w_8_10, c_w_8_11, c_w_8_12, c_w_8_13, c_w_8_14, c_w_8_15, c_w_8_16, c_w_8_17, c_w_8_18, c_w_8_19, c_w_8_20, c_w_8_21, c_w_8_22, c_w_8_23, c_w_8_24, c_w_8_25, c_w_8_26, c_w_8_27, c_w_8_28, c_w_8_29, c_w_8_30, c_w_8_31, c_w_8_32, c_w_8_33, c_w_8_34, c_w_8_35, c_w_8_36, c_w_8_37, c_w_8_38, c_w_8_39, c_w_8_40, c_w_8_41, c_w_8_42, c_w_8_43, c_w_8_44, c_w_8_45, c_w_8_46, c_w_8_47, c_w_8_48, c_w_8_49, c_w_8_50, c_w_8_51, c_w_8_52, c_w_8_53, c_w_8_54, c_w_8_55, c_w_8_56, c_w_8_57, c_w_8_58, c_w_8_59, c_w_8_60, c_w_8_61, c_w_8_62, c_w_8_63, c_w_8_64, c_w_8_65, c_w_8_66, c_w_8_67, c_w_8_68, c_w_8_69, c_w_8_70, c_w_8_71]

private theorem finite_verification (p : Vec) (δ : ℕ) (hp : Balanced p)
    (hprim : Primitive p) (hm : mass p ≤ 24) (hδ : δ ≤ 41) (hs : Monotone p)
    (hlo : 1 ≤ (-p 0).toNat) (hhi : (-p 0).toNat ≤ 8) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n p δ := by
  obtain ⟨a,_,_,bc,hbc,he⟩ := direction_complete hp hprim hm hs
  have hb : (-p 0).toNat = a := by rw [← he]; simp [direction]
  rw [hb] at hlo hhi
  have hc : bc ∈ (witnessRows a).map Prod.fst := by rwa [rows_cover a hlo hhi]
  obtain ⟨⟨bc',word,e⟩,hw,he'⟩ := List.mem_map.mp hc
  change bc' = bc at he'
  subst bc'
  have hv : verifyRow a (bc,word,e) = true := List.all_eq_true.mp (all_verified a hlo hhi) _ hw
  have hp' : Balanced (direction a bc) := he.symm ▸ hp
  have hprim' : Primitive (direction a bc) := he.symm ▸ hprim
  by_cases hd : a ≤ 8
  · have hv' : verifiesBanks a bc word e = true := by simpa [verifyRow, hd] using hv
    obtain ⟨n,hn,hn',hs⟩ := verifiesBanks_sound hp' hprim' hv' hδ
    exact ⟨n,hn,hn',he ▸ hs⟩
  · have hv' : verifies a bc word = true := by simpa [verifyRow, hd] using hv
    obtain ⟨n,hn,hn',hc⟩ := verifies_sound hv' hp' hprim' δ hδ
    exact ⟨n,hn,hn',he ▸ check_sound hn' hp' hprim' hc⟩

end A178253Certificate

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H1 :=
  A178253Certificate.cert_to_target A178253Certificate.finite_verification

