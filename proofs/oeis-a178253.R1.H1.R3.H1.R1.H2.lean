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
      Monotone p → 9 ≤ (-p 0).toNat → (-p 0).toNat ≤ 10 → ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n p δ) :
    OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H2 := by
  unfold OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H2
  dsimp only
  intro u v hu hv huv d hlo hhi hbandLo hbandHi hlin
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
  have hlb : 9 ≤ b := by
    change (8 : ℤ) * (content q : ℤ) < a at hbandLo
    rw [← hgq, haeq, mul_comm (8 : ℤ)] at hbandLo
    have hpos : (0 : ℤ) < g := by exact_mod_cast hg
    have hl := lt_of_mul_lt_mul_left hbandLo hpos.le
    omega
  have hhb : b ≤ 10 := by
    change a ≤ (10 : ℤ) * (content q : ℤ) at hbandHi
    rw [← hgq, haeq, mul_comm (10 : ℤ)] at hbandHi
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
  if r.2.2 = 0 then verifies a r.1 r.2.1 else verifiesBanks a r.1 r.2.1 r.2.2

private def verifiedRows (a : ℕ) (rows : List WitnessRow) : Bool :=
  rows.all (verifyRow a)

private theorem verify_singleton_bank {a : ℕ} {bc : DirectionKey} {word e : ℕ}
    (ha : e ≠ 0) (hv : verifiesBanks a bc word e = true) :
    verifiedRows a [(bc,word,e)] = true := by
  simpa [verifiedRows, verifyRow, ha] using hv

private def w_9_0 : List WitnessRow := [
  ((-9,-5),2756954505653676626990456023333998610581505954724512013860746468909159126552,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_0 : verifiedRows 9 w_9_0 = true := by
  decide +kernel

private def w_9_1 : List WitnessRow := [
  ((-9,-4),2756954505755723601727855072902312727554292538156732091000622661988194805209,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_1 : verifiedRows 9 w_9_1 = true := by
  simp only [verifiedRows, w_9_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_2 : List WitnessRow := [
  ((-9,-2),2756954505755697909642450495206218356736747921235297711259210090002129179989,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_2 : verifiedRows 9 w_9_2 = true := by
  simp only [verifiedRows, w_9_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_3 : List WitnessRow := [
  ((-9,-1),2756954505652031122335006826075961153959472249625424648076359476633933002069,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_3 : verifiedRows 9 w_9_3 = true := by
  simp only [verifiedRows, w_9_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_4 : List WitnessRow := [
  ((-9,1),2756954505653676206324954952312559631232351591629061099153888813913400489235,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_4 : verifiedRows 9 w_9_4 = true := by
  simp only [verifiedRows, w_9_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_5 : List WitnessRow := [
  ((-9,2),2756954505652056820890679770009517128937737053734743854826219229824288892116,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_5 : verifiedRows 9 w_9_5 = true := by
  simp only [verifiedRows, w_9_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_6 : List WitnessRow := [
  ((-9,4),2756954505653779069191093096118616906192655102355149244819800952561528816853,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_6 : verifiedRows 9 w_9_6 = true := by
  simp only [verifiedRows, w_9_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_7 : List WitnessRow := [
  ((-9,5),2756954505650385203585494358344689943160183083356526339879223365543813522578,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_7 : verifiedRows 9 w_9_7 = true := by
  simp only [verifiedRows, w_9_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_8 : List WitnessRow := [
  ((-9,7),2756954505650437021258011526481182414709762599887991468503086470422426367122,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_8 : verifiedRows 9 w_9_8 = true := by
  simp only [verifiedRows, w_9_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_9 : List WitnessRow := [
  ((-9,8),2756954505650411718064807280025328401534594105034713955955590483757952480531,10918111380735887788736768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_9 : verifiedRows 9 w_9_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_10 : List WitnessRow := [
  ((-8,-7),2756954505650385611601754044135215700983825691428988363377237254336730465816,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_10 : verifiedRows 9 w_9_10 = true := by
  decide +kernel

private def w_9_11 : List WitnessRow := [
  ((-8,-6),2756954505652031128613832630823786335476869132873153838428213992108510250456,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_11 : verifiedRows 9 w_9_11 = true := by
  simp only [verifiedRows, w_9_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_12 : List WitnessRow := [
  ((-8,-5),2756954512393662891945454473221082368672140778503262063597385638868940580317,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_12 : verifiedRows 9 w_9_12 = true := by
  simp only [verifiedRows, w_9_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_13 : List WitnessRow := [
  ((-8,-4),2756954937007937788985629976019646860935580269681486153027435451472297153945,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_13 : verifiedRows 9 w_9_13 = true := by
  simp only [verifiedRows, w_9_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_14 : List WitnessRow := [
  ((-8,-3),2756955368371969548868302689155645050654218527022937248910335408622301185493,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_14 : verifiedRows 9 w_9_14 = true := by
  decide +kernel

private def w_9_15 : List WitnessRow := [
  ((-8,-2),2756954519655274478197448572634968975270495338934008912726202416986683163861,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_15 : verifiedRows 9 w_9_15 = true := by
  simp only [verifiedRows, w_9_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_16 : List WitnessRow := [
  ((-8,-1),2756954505650360685045328974459900944374093866019116830799831930381403763923,320365360716678407651328257)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_16 : verifiedRows 9 w_9_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_17 : List WitnessRow := [
  ((-8,0),2756954512390346152990821160158605979739155040574217160309385918043557532818,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_17 : verifiedRows 9 w_9_17 = true := by
  simp only [verifiedRows, w_9_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_18 : List WitnessRow := [
  ((-8,1),2756954512390346561102021844850444352302963397835240797818200239546306991186,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_18 : verifiedRows 9 w_9_18 = true := by
  simp only [verifiedRows, w_9_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_19 : List WitnessRow := [
  ((-8,2),2756954505653650501594904598438098602036094617765022156954014098167857222737,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_19 : verifiedRows 9 w_9_19 = true := by
  simp only [verifiedRows, w_9_19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_20 : List WitnessRow := [
  ((-8,3),2756954505650359480024138430375700594295913441168608237517883642429154071633,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_20 : verifiedRows 9 w_9_20 = true := by
  simp only [verifiedRows, w_9_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_21 : List WitnessRow := [
  ((-8,4),2756954519128764448541475593067632413647160909817454619181287453971639243921,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_21 : verifiedRows 9 w_9_21 = true := by
  simp only [verifiedRows, w_9_21, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_22 : List WitnessRow := [
  ((-8,5),2756954532608661051021365486581312433313968790188542278612126539778852983894,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_22 : verifiedRows 9 w_9_22 = true := by
  simp only [verifiedRows, w_9_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_23 : List WitnessRow := [
  ((-8,6),2756954505869238514718144593601064528508164862676463737340282878362775278673,4849870378751559171375616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_23 : verifiedRows 9 w_9_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_24 : List WitnessRow := [
  ((-8,7),2756954505650411316331778178209167469382366625236580869345382658851241280594,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_24 : verifiedRows 9 w_9_24 = true := by
  simp only [verifiedRows, w_9_24, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_25 : List WitnessRow := [
  ((-8,8),2756954505755672581535342761727343665421409428897970797193409649940568020177,2475922579869388951110287616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_25 : verifiedRows 9 w_9_25 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_26 : List WitnessRow := [
  ((-7,-7),2756954505655325734507578237434027781758677021925989975939757992603252004376,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_26 : verifiedRows 9 w_9_26 = true := by
  simp only [verifiedRows, w_9_26, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_27 : List WitnessRow := [
  ((-7,-6),2756954512390346561002410015326894053795190584838320139978424729495375025687,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_27 : verifiedRows 9 w_9_27 = true := by
  simp only [verifiedRows, w_9_27, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_28 : List WitnessRow := [
  ((-7,-5),2756955368367007725928297790060749420586921285329346756410549668341723284887,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_28 : verifiedRows 9 w_9_28 = true := by
  simp only [verifiedRows, w_9_28, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_29 : List WitnessRow := [
  ((-7,-4),2757092540472059737000895461137895382213277581164034383418305691499015787930,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_29 : verifiedRows 9 w_9_29 = true := by
  simp only [verifiedRows, w_9_29, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_30 : List WitnessRow := [
  ((-7,-3),2756955368577631505592542679448240240770377351580920159696725957983210403092,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_30 : verifiedRows 9 w_9_30 = true := by
  simp only [verifiedRows, w_9_30, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_31 : List WitnessRow := [
  ((-7,-2),2756954505966323685529256939636424391523544124261569532180405490705071162645,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_31 : verifiedRows 9 w_9_31 = true := by
  simp only [verifiedRows, w_9_31, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_32 : List WitnessRow := [
  ((-7,-1),2756954512283439414512717821321491305151057576524123124925558070421454660754,928483382182580715763269889)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_32 : verifiedRows 9 w_9_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_33 : List WitnessRow := [
  ((-7,0),2756955368368730376161031207136088299374301184061572755505887513383302665299,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_33 : verifiedRows 9 w_9_33 = true := by
  simp only [verifiedRows, w_9_33, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_34 : List WitnessRow := [
  ((-7,1),2756954512391991657350426478191362520708873716336822756010775281324852847633,928455121841874065627873280)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_34 : verifiedRows 9 w_9_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_35 : List WitnessRow := [
  ((-7,2),2756954512502265765789234112258804688316414979936141567179757930703390577745,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_35 : verifiedRows 9 w_9_35 = true := by
  simp only [verifiedRows, w_9_35, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_36 : List WitnessRow := [
  ((-7,3),2756954505545072497332474930199532065260911940934103139410928504169344607252,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_36 : verifiedRows 9 w_9_36 = true := by
  simp only [verifiedRows, w_9_36, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_37 : List WitnessRow := [
  ((-7,4),2756955368261721961283985697111575534041448343530766956370404513030353523988,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_37 : verifiedRows 9 w_9_37 = true := by
  simp only [verifiedRows, w_9_37, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_38 : List WitnessRow := [
  ((-7,5),2756954505860984070321800051402784263782489689484428969330220237842289337426,6049388430668005464211457)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_38 : verifiedRows 9 w_9_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_39 : List WitnessRow := [
  ((-7,6),2756954505754026266937658535079586148768402985485787837702476621595866637329,313130676746964868366598145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_39 : verifiedRows 9 w_9_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_40 : List WitnessRow := [
  ((-7,7),2756954506078192679874196178708995649081915752867884782011719193435071394972,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_40 : verifiedRows 9 w_9_40 = true := by
  simp only [verifiedRows, w_9_40, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_41 : List WitnessRow := [
  ((-7,8),2756954512392019785542943826019526286359530340896685063598087548088191616016,2166432847825394730134405376)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_41 : verifiedRows 9 w_9_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_42 : List WitnessRow := [
  ((-6,-5),2757064940224911696606334679718219123476553357102886352712494385872967656792,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_42 : verifiedRows 9 w_9_42 = true := by
  simp only [verifiedRows, w_9_42, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_43 : List WitnessRow := [
  ((-6,-4),2757175354795089910807571287281045985971308223560796917573338209841554208020,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_43 : verifiedRows 9 w_9_43 = true := by
  simp only [verifiedRows, w_9_43, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_44 : List WitnessRow := [
  ((-6,-2),2756954498908726913025517049368138971820150227216800725423336602211816129682,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_44 : verifiedRows 9 w_9_44 = true := by
  simp only [verifiedRows, w_9_44, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_45 : List WitnessRow := [
  ((-6,-1),2756954937007836144068766101713762198791711479492718663068282260978733757716,621411483187519437009846529)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_45 : verifiedRows 9 w_9_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_46 : List WitnessRow := [
  ((-6,1),2756954498910348301063714214535736177579797935667855762048800633120741983186,314334880272435696894017536)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_46 : verifiedRows 9 w_9_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_47 : List WitnessRow := [
  ((-6,2),2756954519024996009747408656764609622270538662279358967793039750372760810448,621411483115179268483580416)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_47 : verifiedRows 9 w_9_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_48 : List WitnessRow := [
  ((-6,4),2756958387881007932512299606176025273443236485356747079458399980614712357903,928473937377557382451692033)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_48 : verifiedRows 9 w_9_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_49 : List WitnessRow := [
  ((-6,5),2756954505860983692716430535138666415865661969547010463517862255483051897935,928478641297295083153915905)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_49 : verifiedRows 9 w_9_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_50 : List WitnessRow := [
  ((-6,7),2756954512283390359059226944390613545379025538844521419632621981312835720143,928473918930813313003618560)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_50 : verifiedRows 9 w_9_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_51 : List WitnessRow := [
  ((-5,-5),2756982105787157873930631346047419036558943226960546042647730504567377446165,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_51 : verifiedRows 9 w_9_51 = true := by
  simp only [verifiedRows, w_9_51, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_52 : List WitnessRow := [
  ((-5,-4),2871827610047471742134616516224944568084763891963750841993559492722881545428,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_52 : verifiedRows 9 w_9_52 = true := by
  simp only [verifiedRows, w_9_52, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_53 : List WitnessRow := [
  ((-5,-3),2756955799729471113979404217750804566642533417676209609449634024498421134483,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_53 : verifiedRows 9 w_9_53 = true := by
  simp only [verifiedRows, w_9_53, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_54 : List WitnessRow := [
  ((-5,-2),2756955368260023421394465650401332589940764002977077964968392965188248765523,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_54 : verifiedRows 9 w_9_54 = true := by
  simp only [verifiedRows, w_9_54, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_55 : List WitnessRow := [
  ((-5,-1),2756954930160890080299246942253914776117618956582563474087955586914906342353,315539083724444846478328065)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_55 : verifiedRows 9 w_9_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_56 : List WitnessRow := [
  ((-5,0),2756954937011177784382529037153048375932847098551724808383817254831904330639,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_56 : verifiedRows 9 w_9_56 = true := by
  simp only [verifiedRows, w_9_56, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_57 : List WitnessRow := [
  ((-5,1),2756954499012368779940210283520986679128150857263492733110420988103791010703,6049351537179858045042688)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_57 : verifiedRows 9 w_9_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_58 : List WitnessRow := [
  ((-5,2),2756955361625374750908937864078950557929796924132374362744870866265724216206,928455103395129991951810818)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_58 : verifiedRows 9 w_9_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_59 : List WitnessRow := [
  ((-5,3),2756954498801743794870116609980682506134290434536902384301375098642127447054,313130676746964864054984960)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_59 : verifiedRows 9 w_9_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_60 : List WitnessRow := [
  ((-5,4),2756955799726437227899872632546626747856655410432697688964616678858622034830,6063518636064417532346369)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_60 : verifiedRows 9 w_9_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_61 : List WitnessRow := [
  ((-5,5),2756954505543375570760730217493255976245857319573750336539078702073645163406,1547467550405353744919298049)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_61 : verifiedRows 9 w_9_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_62 : List WitnessRow := [
  ((-5,6),2756954512283439772600199078789736820492237741606254532508835251981953856398,311921750927350239175180544)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_62 : verifiedRows 9 w_9_62 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_63 : List WitnessRow := [
  ((-5,7),2756954519344249215598066298790405173473001852958215841179886825501215224792,1547458105816221723073249283)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_63 : verifiedRows 9 w_9_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_64 : List WitnessRow := [
  ((-4,-4),2756982113053678285062330791227624340998512114866041063163074010564443313298,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_64 : verifiedRows 9 w_9_64 = true := by
  simp only [verifiedRows, w_9_64, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_65 : List WitnessRow := [
  ((-4,-3),2756954505647041956134412959278998633070773983793183031958777819659430859857,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_65 : verifiedRows 9 w_9_65 = true := by
  simp only [verifiedRows, w_9_65, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_9_66 : List WitnessRow := [
  ((-4,-2),2756955361520088163971938435462150916449806490420941108379204618229815509970,928455121770657598001971968)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_66 : verifiedRows 9 w_9_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_67 : List WitnessRow := [
  ((-4,-1),2756954930267924996894367977744470776320785074300620761213064622715510522767,315529657438786130850873601)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_67 : verifiedRows 9 w_9_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_68 : List WitnessRow := [
  ((-4,0),2756954936904167348087258173260789959686928369453028741557081890976699835214,1238001430049939055280390912)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_68 : verifiedRows 9 w_9_68 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_69 : List WitnessRow := [
  ((-4,1),2756954930371514261995451094185198535257158133922552177508536367499976172366,4840425717002278916915200)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_69 : verifiedRows 9 w_9_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_70 : List WitnessRow := [
  ((-4,2),2756954930160890073821411861931015192832723208698447944893615068939333981005,620207279661766033977443072)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_70 : verifiedRows 9 w_9_70 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_71 : List WitnessRow := [
  ((-4,3),2756954930164206793947803089738290739507564738083607428070299364441590387662,4849870378751554876342273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_71 : verifiedRows 9 w_9_71 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_72 : List WitnessRow := [
  ((-4,4),2756955368579251292962110143651995928475722538074639519993246901806334276625,1237982540584008676211163648)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_72 : verifiedRows 9 w_9_72 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_73 : List WitnessRow := [
  ((-4,5),2756954506069963135669245103682074084971752337265582193401334081899036222350,4859315182932657986142464)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_73 : verifiedRows 9 w_9_73 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_74 : List WitnessRow := [
  ((-4,6),2756954512388700240418749180713718526258633982900308896516978544431855096653,3626814352898283465081089)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_74 : verifiedRows 9 w_9_74 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_75 : List WitnessRow := [
  ((-3,-2),2756954512393611444620356296360008487947364145889677401873609518502888137679,314330157905112791792091137)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_75 : verifiedRows 9 w_9_75 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_76 : List WitnessRow := [
  ((-3,-1),2756954512286654445682969087808534667672649108588698404868487390696465298447,314320731618891126211084545)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_76 : verifiedRows 9 w_9_76 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_77 : List WitnessRow := [
  ((-3,1),2756954498801769505877292614800707855291591469189074731269781019894082491276,310712825107736700922167296)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_77 : verifiedRows 9 w_9_77 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_78 : List WitnessRow := [
  ((-3,2),2756954519024994402614736347499968370287073073309074248475635766147024999309,310712825107737800450506753)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_78 : verifiedRows 9 w_9_78 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_79 : List WitnessRow := [
  ((-3,4),2756954505543375966415830740963492499572510589071420484858518965886536172300,310712825107736705217134848)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_79 : verifiedRows 9 w_9_79 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_80 : List WitnessRow := [
  ((-3,5),2756954505860958772625582809157655341771151637737466436196127703783083398157,310712825107737804745474560)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_80 : verifiedRows 9 w_9_80 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_81 : List WitnessRow := [
  ((-2,-2),2756954512288298751217288045097231596518285630810739852920575199680101159759,1548634104126169037068763904)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_81 : verifiedRows 9 w_9_81 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_82 : List WitnessRow := [
  ((-2,-1),2756956662339108936628293161297071083143906440897981206221025936438996550479,928455103323913524292354305)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_82 : verifiedRows 9 w_9_82 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_83 : List WitnessRow := [
  ((-2,0),2756954936910749768051054436229987842642647357096353377023244815775810237195,619021965674283178540401920)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_83 : verifiedRows 9 w_9_83 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_84 : List WitnessRow := [
  ((-2,1),2756954498803388897988674807786329255599249852888970522371337155688566407948,309508621654323466415964160)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_84 : verifiedRows 9 w_9_84 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_85 : List WitnessRow := [
  ((-2,2),2756954519233999211233035056998632184893900611590607335953750878670449857291,619012520941318538761602048)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_85 : verifiedRows 9 w_9_85 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_86 : List WitnessRow := [
  ((-2,3),2756954512393612254954958478345555005494744766551447991401786288260650939148,2432018739522296510218496)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_86 : verifiedRows 9 w_9_86 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_87 : List WitnessRow := [
  ((-2,4),2756954525763336776324177512516771207943017437352907146846697425267730461389,6049388358327836971368961)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_87 : verifiedRows 9 w_9_87 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_88 : List WitnessRow := [
  ((-2,5),2756954505543401288141578028992544049016805823179446022840461040457414923085,928455066429584246166323712)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_88 : verifiedRows 9 w_9_88 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_89 : List WitnessRow := [
  ((-1,-1),2756955368367033035194782250068047413138304749515287179583930008624788460239,316762176644067740302245889)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_89 : verifiedRows 9 w_9_89 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_90 : List WitnessRow := [
  ((-1,0),2756954936902547956274762389405486857866634386543857035838926480690909852301,309532233486455240170405889)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_90 : verifiedRows 9 w_9_90 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_91 : List WitnessRow := [
  ((-1,1),2756954512285059164120158081661997302601530562128510148755913166500947337934,309527511119973470020108288)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_91 : verifiedRows 9 w_9_91 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_92 : List WitnessRow := [
  ((-1,2),2756954552828621854261799869391491679822540592132084044670541484755853554314,6049369911583763228328192)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_92 : verifiedRows 9 w_9_92 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_93 : List WitnessRow := [
  ((-1,3),2756954512283543419811395014058081568518977445652638692139747535106572612299,3626795905872734762106881)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_93 : verifiedRows 9 w_9_93 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_94 : List WitnessRow := [
  ((-1,4),2756954512388674529221544114664224983480339261512186185424453072662788088522,618984205405055610815315969)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_94 : verifiedRows 9 w_9_94 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_95 : List WitnessRow := [
  ((-1,5),2756954505757316880495231528667477121490240080677068270306673923042998792970,309508621797875708850143233)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_95 : verifiedRows 9 w_9_95 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_96 : List WitnessRow := [
  ((0,1),2756954505861035485179397523012150691287182949714192158323041230466828518025,10880350823276835793600512)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_96 : verifiedRows 9 w_9_96 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_97 : List WitnessRow := [
  ((0,2),2756954512283414469603152368009510848589087211902810331852266791213694763659,10880369270020909570195459)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_97 : verifiedRows 9 w_9_97 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_98 : List WitnessRow := [
  ((0,4),2756954505543375570858809552115393369288723174298496808862031205630340801226,10880406163509056955744257)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_98 : verifiedRows 9 w_9_98 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_99 : List WitnessRow := [
  ((1,1),2756954505650359887839543904670503491040485095831331142639581601789381485258,6063537083369246450319360)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_99 : verifiedRows 9 w_9_99 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_100 : List WitnessRow := [
  ((1,2),2756954505543505331202454273930549814676070682777147264834364481663388406474,928455066429584250461225216)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_100 : verifiedRows 9 w_9_100 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_101 : List WitnessRow := [
  ((1,3),2756954512388803084260488072168460500150982617808506011792436638502754239180,2432037186266370219704576)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_101 : verifiedRows 9 w_9_101 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_102 : List WitnessRow := [
  ((1,4),2756955368368626709624994279434551592626823298941229633832979657409646338762,309508640244619782542852352)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_102 : verifiedRows 9 w_9_102 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_103 : List WitnessRow := [
  ((2,2),2756954519135269327174826830245302474777877734938477373746723345109112898314,1548634030339192742247137281)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_103 : verifiedRows 9 w_9_103 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_9_104 : List WitnessRow := [
  ((2,3),2756955368472293904652829839204478617979574101356349665210349388879994069707,1223111366651741061906433)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_9_104 : verifiedRows 9 w_9_104 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_0 : List WitnessRow := [
  ((-10,-3),2756954505650385649264362960058883771718499181038236350436593267261210199576,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_0 : verifiedRows 10 w_10_0 = true := by
  simp only [verifiedRows, w_10_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_1 : List WitnessRow := [
  ((-10,-1),2756954505650385611600220800039975828468048437211728960464094740309726025174,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_1 : verifiedRows 10 w_10_1 = true := by
  simp only [verifiedRows, w_10_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_2 : List WitnessRow := [
  ((-10,1),2756954505650385605421174477409495668575491547553378888448295490925089604884,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_2 : verifiedRows 10 w_10_2 = true := by
  simp only [verifiedRows, w_10_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_3 : List WitnessRow := [
  ((-10,3),2756954505650385605715485065665733774877238187369717120601920371916271871318,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_3 : verifiedRows 10 w_10_3 = true := by
  simp only [verifiedRows, w_10_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_4 : List WitnessRow := [
  ((-10,7),2756954505650385605323143764110936424067984926306958978102237482291717039382,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_4 : verifiedRows 10 w_10_4 = true := by
  simp only [verifiedRows, w_10_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_5 : List WitnessRow := [
  ((-10,9),2756954505650385605324675154850718928360589887245143697552416104112398091604,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_5 : verifiedRows 10 w_10_5 = true := by
  simp only [verifiedRows, w_10_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_6 : List WitnessRow := [
  ((-9,-5),2756954505650385605715509396566631407697800008109842933263678502769103308312,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_6 : verifiedRows 10 w_10_6 = true := by
  decide +kernel

private def w_10_7 : List WitnessRow := [
  ((-9,-4),2756954505650411316626043529984013816296329198257776269959982966345499506204,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_7 : verifiedRows 10 w_10_7 = true := by
  simp only [verifiedRows, w_10_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_8 : List WitnessRow := [
  ((-9,-3),2756954505655322137729815964722971881817792560535437257559714865759487891031,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_8 : verifiedRows 10 w_10_8 = true := by
  decide +kernel

private def w_10_9 : List WitnessRow := [
  ((-9,-2),2756954505660258626290331238947257830780502100590875051716632873606191863190,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_9 : verifiedRows 10 w_10_9 = true := by
  simp only [verifiedRows, w_10_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_10 : List WitnessRow := [
  ((-9,-1),2756954505650411711787678963119450579670623980573750759873752473960258299287,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_10 : verifiedRows 10 w_10_10 = true := by
  decide +kernel

private def w_10_11 : List WitnessRow := [
  ((-9,0),2756954505650385598946380420267856549046468977969964735066672008205687944405,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_11 : verifiedRows 10 w_10_11 = true := by
  simp only [verifiedRows, w_10_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_12 : List WitnessRow := [
  ((-9,1),2756954505650488449258314350586498182879460880717638278379371651954272715989,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_12 : verifiedRows 10 w_10_12 = true := by
  simp only [verifiedRows, w_10_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_13 : List WitnessRow := [
  ((-9,2),2756954505650514153989921513271865061906287794898124580581169046121368859863,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_13 : verifiedRows 10 w_10_13 = true := by
  simp only [verifiedRows, w_10_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_14 : List WitnessRow := [
  ((-9,3),2756954505650385598946404371082656884704554333165739517952420132405766337748,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_14 : verifiedRows 10 w_10_14 = true := by
  simp only [verifiedRows, w_10_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_15 : List WitnessRow := [
  ((-9,4),2756954505650385605223505720450217677626575074018551416374506213685341799699,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_15 : verifiedRows 10 w_10_15 = true := by
  decide +kernel

private def w_10_16 : List WitnessRow := [
  ((-9,5),2756954505650411310054700393825751347180551682580171840718190541062407009555,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_16 : verifiedRows 10 w_10_16 = true := by
  simp only [verifiedRows, w_10_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_17 : List WitnessRow := [
  ((-9,6),2756954505650437027437225868809125931875321003962592706273512945480937342227,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_17 : verifiedRows 10 w_10_17 = true := by
  simp only [verifiedRows, w_10_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_18 : List WitnessRow := [
  ((-9,7),2756954505650386013431278323961147516122270139509539683797120622145273935252,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_18 : verifiedRows 10 w_10_18 = true := by
  simp only [verifiedRows, w_10_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_19 : List WitnessRow := [
  ((-9,8),2756954505650385605223482166984028800860646393294902267313890245557995517140,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_19 : verifiedRows 10 w_10_19 = true := by
  simp only [verifiedRows, w_10_19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_20 : List WitnessRow := [
  ((-9,9),2756954505650387212166315474448210994401815960500017323026483111369504797907,2785412312057216889480282368)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_20 : verifiedRows 10 w_10_20 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_21 : List WitnessRow := [
  ((-8,-5),2756954505655322118993573395970552752080543464297589223830805689697585432027,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_21 : verifiedRows 10 w_10_21 = true := by
  decide +kernel

private def w_10_22 : List WitnessRow := [
  ((-8,-3),2756954505966322072216032358921954524600808815841971753354226055925813040598,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_22 : verifiedRows 10 w_10_22 = true := by
  decide +kernel

private def w_10_23 : List WitnessRow := [
  ((-8,-1),2756954505655322118896978274714142651199910945925647902586220770951915455701,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_23 : verifiedRows 10 w_10_23 = true := by
  simp only [verifiedRows, w_10_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_24 : List WitnessRow := [
  ((-8,1),2756954505653676626988852066211882589093968409658212832520058134955626669202,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_24 : verifiedRows 10 w_10_24 = true := by
  simp only [verifiedRows, w_10_24, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_25 : List WitnessRow := [
  ((-8,3),2756954505650488053799348580350551663094178466389385278372647039219385836818,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_25 : verifiedRows 10 w_10_25 = true := by
  simp only [verifiedRows, w_10_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_26 : List WitnessRow := [
  ((-8,5),2756954505650410921067463292844837093448410768087663449312856881037698479316,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_26 : verifiedRows 10 w_10_26 = true := by
  simp only [verifiedRows, w_10_26, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_27 : List WitnessRow := [
  ((-8,7),2756954505650437021555315678580404487846818256534059073832453717338834417106,313130676747247442854936577)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_27 : verifiedRows 10 w_10_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_28 : List WitnessRow := [
  ((-8,9),2756954505650592096863314147266905417097506473690040265593226746904221131923,2475922580013222668504400128)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_28 : verifiedRows 10 w_10_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_29 : List WitnessRow := [
  ((-7,-7),2756954505650385611600220800214167646540132985329223294843287167434280240664,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_29 : verifiedRows 10 w_10_29 = true := by
  decide +kernel

private def w_10_30 : List WitnessRow := [
  ((-7,-6),2756954505652031511907729071276556866821556491654406980189574828615372998169,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_30 : verifiedRows 10 w_10_30 = true := by
  simp only [verifiedRows, w_10_30, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_31 : List WitnessRow := [
  ((-7,-5),2756954546090305204219527906532540612498193277343143441905758614668498007639,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_31 : verifiedRows 10 w_10_31 = true := by
  simp only [verifiedRows, w_10_31, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_32 : List WitnessRow := [
  ((-7,-4),2756954532610306203480221228834584855974138899744316201299900954659612091862,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_32 : verifiedRows 10 w_10_32 = true := by
  simp only [verifiedRows, w_10_32, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_33 : List WitnessRow := [
  ((-7,-3),2756954519128688514343750042127250894743799759689152227414310377953655346581,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_33 : verifiedRows 10 w_10_33 = true := by
  simp only [verifiedRows, w_10_33, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_34 : List WitnessRow := [
  ((-7,-2),2756954512388752064074153645430336713974963856365134530748131592041785021716,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_34 : verifiedRows 10 w_10_34 = true := by
  simp only [verifiedRows, w_10_34, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_35 : List WitnessRow := [
  ((-7,-1),2756954505754026266939167097068234508348649840809600045298566972066105210069,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_35 : verifiedRows 10 w_10_35 = true := by
  simp only [verifiedRows, w_10_35, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_36 : List WitnessRow := [
  ((-7,0),2756954506078190671204754503097749840198585010289918276965419033264033965202,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_36 : verifiedRows 10 w_10_36 = true := by
  simp only [verifiedRows, w_10_36, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_37 : List WitnessRow := [
  ((-7,1),2756954505754026681424089694749932426195789702835982197090543442595741508691,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_37 : verifiedRows 10 w_10_37 = true := by
  simp only [verifiedRows, w_10_37, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_38 : List WitnessRow := [
  ((-7,2),2756954505754026688190008874925586406687739370241594053455355955596940088593,6044647688932420560617984)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_38 : verifiedRows 10 w_10_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_39 : List WitnessRow := [
  ((-7,3),2756954505864327323170304894164383666092763985701196599570262970888196801681,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_39 : verifiedRows 10 w_10_39 = true := by
  simp only [verifiedRows, w_10_39, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_40 : List WitnessRow := [
  ((-7,4),2756954505648739686378954589794084325381713119116517267784835637597654299734,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_40 : verifiedRows 10 w_10_40 = true := by
  simp only [verifiedRows, w_10_40, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_41 : List WitnessRow := [
  ((-7,5),2756954505657044354750486371289397235421687253221744070398997496000204313681,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_41 : verifiedRows 10 w_10_41 = true := by
  simp only [verifiedRows, w_10_41, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_42 : List WitnessRow := [
  ((-7,6),2756954505755697896793958867116757099369067024271359560661387227945307542609,4845166602569390814658561)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_42 : verifiedRows 10 w_10_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_43 : List WitnessRow := [
  ((-7,7),2756954505652004991545095428778261645482300604315853562816152185921692308561,2166442292414526752014139394)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_43 : verifiedRows 10 w_10_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_44 : List WitnessRow := [
  ((-7,8),2756954505653650897050758609811095860027957732128714903448141434248332907602,929687567116910811823538432)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_44 : verifiedRows 10 w_10_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_45 : List WitnessRow := [
  ((-6,-5),2756954937007886768701215828082147764217945653783990292973012363813835863831,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_45 : verifiedRows 10 w_10_45 = true := by
  simp only [verifiedRows, w_10_45, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_46 : List WitnessRow := [
  ((-6,-3),2756954937119780676959513227257271426648967150777336697406914345449410098517,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_46 : verifiedRows 10 w_10_46 = true := by
  simp only [verifiedRows, w_10_46, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_47 : List WitnessRow := [
  ((-6,-1),2756954512495709477395294052157719840776914368469507413437293225722849350802,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_47 : verifiedRows 10 w_10_47 = true := by
  simp only [verifiedRows, w_10_47, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_48 : List WitnessRow := [
  ((-6,1),2756954512494038644732494506101486158168221126344045094508626914945821639761,618993631619219686636453888)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_48 : verifiedRows 10 w_10_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_49 : List WitnessRow := [
  ((-6,3),2756954526186281677512340588024144436681508261669616416643651852186612470865,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_49 : verifiedRows 10 w_10_49 = true := by
  simp only [verifiedRows, w_10_49, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_50 : List WitnessRow := [
  ((-6,5),2756954512388752064074153645249053961697923705982282680467948212320144266256,7277166750665077539471361)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_50 : verifiedRows 10 w_10_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_51 : List WitnessRow := [
  ((-6,7),2756954505968018998692619044567749723367513228259778851337693122154647864465,4849888968769685954822400)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_51 : verifiedRows 10 w_10_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_52 : List WitnessRow := [
  ((-5,-4),2756955368366983627932445475059848727995884966411262012026643134651655087380,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_52 : verifiedRows 10 w_10_52 = true := by
  simp only [verifiedRows, w_10_52, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_53 : List WitnessRow := [
  ((-5,-3),2756954937009480041491883251510449456055595069861064714195230901271314388243,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_53 : verifiedRows 10 w_10_53 = true := by
  simp only [verifiedRows, w_10_53, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_54 : List WitnessRow := [
  ((-5,-2),2756954505754052392331604119794078383739840615855826731541040231152171427028,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_54 : verifiedRows 10 w_10_54 = true := by
  simp only [verifiedRows, w_10_54, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_55 : List WitnessRow := [
  ((-5,-1),2756954532927862840544787465720270707087621287238757811686826405879005910290,316738583258119285048869121)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_55 : verifiedRows 10 w_10_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_56 : List WitnessRow := [
  ((-5,1),2756954532608737781724523388115716287392337787658757681142622254765646345170,6049351536898383068332032)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_56 : verifiedRows 10 w_10_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_57 : List WitnessRow := [
  ((-5,2),2756954519130307108768239346731234774298753399936494503743293482055493288911,6044647617159587166159106)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_57 : verifiedRows 10 w_10_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_58 : List WitnessRow := [
  ((-5,3),2756954505543376374232840909715191267137613326741140235794052216410414838928,6049369983642456777949440)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_58 : verifiedRows 10 w_10_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_59 : List WitnessRow := [
  ((-5,4),2756954505543401689974169182502780470792471741294412660032478741699908924432,6044666063903660858933249)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_59 : verifiedRows 10 w_10_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_60 : List WitnessRow := [
  ((-5,6),2756954505652082123686993872717155622350557384861896933806563901790741394895,6044684510647734551773440)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_60 : verifiedRows 10 w_10_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_61 : List WitnessRow := [
  ((-5,7),2756954505859389980720180356817259746002822458621906122451127692035219346383,6049406877130604230476033)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_61 : verifiedRows 10 w_10_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_62 : List WitnessRow := [
  ((-4,-3),2756954526186283685600992690978631552728312303381170276682825177774730597717,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_62 : verifiedRows 10 w_10_62 = true := by
  simp only [verifiedRows, w_10_62, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_63 : List WitnessRow := [
  ((-4,-1),2756954532503322250562143904899544034471450080702364101846764480688214308239,315529657510277489285398785)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_63 : verifiedRows 10 w_10_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_64 : List WitnessRow := [
  ((-4,1),2756954505653625185844309533663936980475806967645588043907220492622740644750,618988927556492689158504448)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_64 : verifiedRows 10 w_10_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_65 : List WitnessRow := [
  ((-4,3),2756954505543375577034790533089290986741562256696531299063606395723637650319,4849870522025616556949505)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_65 : verifiedRows 10 w_10_65 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_66 : List WitnessRow := [
  ((-4,5),2756954505652004582647699831784954625210488039953017352528867625268044952462,4859315111435819173347584)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_66 : verifiedRows 10 w_10_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_67 : List WitnessRow := [
  ((-4,7),2756954505760685424574355277702696412450396082255337603794985523602557563922,1237973095994876654331691010)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_67 : verifiedRows 10 w_10_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_68 : List WitnessRow := [
  ((-3,-3),2756954505757369903173590696659059851083298173966906876042950612551972766805,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_68 : verifiedRows 10 w_10_68 = true := by
  simp only [verifiedRows, w_10_68, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_69 : List WitnessRow := [
  ((-3,-2),2756954519130306706935601039155147104492226827115207425061395575512489599957,309508621797874617928515585)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_69 : verifiedRows 10 w_10_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_70 : List WitnessRow := [
  ((-3,-1),2756954512283439389500858478657033897798114749458577296367158049148592251920,311921750999689303911563521)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_70 : verifiedRows 10 w_10_70 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_71 : List WitnessRow := [
  ((-3,0),2756954505864352632147317944631928649947591644019700002678075399430935729166,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_71 : verifiedRows 10 w_10_71 = true := by
  simp only [verifiedRows, w_10_71, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_10_72 : List WitnessRow := [
  ((-3,1),2756954505656917814451200055500860129650164119071087564632558253242516566989,309503899288122071747461120)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_72 : verifiedRows 10 w_10_72 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_73 : List WitnessRow := [
  ((-3,2),2756954532608634529875722041225133463669414093062505027107485924653517837134,618988927556212313710133249)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_73 : verifiedRows 10 w_10_73 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_74 : List WitnessRow := [
  ((-3,3),2756954512600970736324822265601002097985617964910905438395713033580643160973,928502253129146477131596544)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_74 : verifiedRows 10 w_10_74 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_75 : List WitnessRow := [
  ((-3,4),2756954505648816857063067247365913607272598506045098977422005227129176388430,3645666996836258677850368)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_75 : verifiedRows 10 w_10_75 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_76 : List WitnessRow := [
  ((-3,5),2756954505653675798409864671416998268997842697538517645209569652285428257677,3650389291821190032195586)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_76 : verifiedRows 10 w_10_76 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_77 : List WitnessRow := [
  ((-3,6),2756954506385900017047057436148965610804986660227061313722895742326537507662,6044684438589041018929664)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_77 : verifiedRows 10 w_10_77 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_78 : List WitnessRow := [
  ((-2,-1),2756954525973986267299105903075506719576170759149246458551497740887619597136,313135399185505327754772737)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_78 : verifiedRows 10 w_10_78 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_79 : List WitnessRow := [
  ((-2,1),2756954519028311141863679161454392899535542787209447776192169084509389640525,310722269840420965235884032)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_79 : verifiedRows 10 w_10_79 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_80 : List WitnessRow := [
  ((-2,3),2756954505648765008403490606014298421698430778516965711711402265100722422605,4840444092251708541960448)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_80 : verifiedRows 10 w_10_80 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_81 : List WitnessRow := [
  ((-2,5),2756954505758962397706416306130659401674559838600791172999198353752212161357,2441463472206560823935488)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_81 : verifiedRows 10 w_10_81 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_82 : List WitnessRow := [
  ((-1,-1),2756954512390423687653375812996522336126552077811686163636925534825109308301,1547425159859810334184374273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_82 : verifiedRows 10 w_10_82 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_83 : List WitnessRow := [
  ((-1,0),2756954519031602156961160576628225611939654479867288904288421550938074694349,309536955852938109815619585)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_83 : verifiedRows 10 w_10_83 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_84 : List WitnessRow := [
  ((-1,1),2756954525975684399077496673776966898599972720090024787708445764761386267403,309532233486456339665321984)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_84 : verifiedRows 10 w_10_84 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_85 : List WitnessRow := [
  ((-1,2),2756954505648714778837783584270504337888201328212598141063250827254130590412,6044647545100893583114496)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_85 : verifiedRows 10 w_10_85 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_86 : List WitnessRow := [
  ((-1,3),2756954505757316874610520481899078521667306129741272176614740876093310161677,4845166458453103227240449)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_86 : verifiedRows 10 w_10_86 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_87 : List WitnessRow := [
  ((-1,4),2756954505755697488877338336277617880386913928107842392646993759995954246476,1227815286392736020758529)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_87 : verifiedRows 10 w_10_87 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_88 : List WitnessRow := [
  ((-1,5),2756954505754025865204656792117357486352492390488207131103838851663951606539,1232537652591931666006017)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_88 : verifiedRows 10 w_10_88 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_89 : List WitnessRow := [
  ((0,1),2756954505861061598124929357401966593202107989868864686589793399238457873101,12089276642891464968306688)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_89 : verifiedRows 10 w_10_89 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_90 : List WitnessRow := [
  ((0,3),2756954505862629165986323147161224748557569871879758228976614466289941656843,12089313536379612437676034)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_90 : verifiedRows 10 w_10_90 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_91 : List WitnessRow := [
  ((1,1),2756954505652107834891837506212913178228437439966493321361692517331830354699,1547425122966322186748493824)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_91 : verifiedRows 10 w_10_91 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_92 : List WitnessRow := [
  ((1,2),2756954505861062401394727060827044596086161827936374652604627575609765180172,4845166530229226566582528)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_92 : verifiedRows 10 w_10_92 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_93 : List WitnessRow := [
  ((1,3),2756954505648739291015003899689636244479344901149053757726329146237888029387,309503917734866149751914752)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_93 : verifiedRows 10 w_10_93 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_94 : List WitnessRow := [
  ((1,4),2756954505754026279490329141927989717227711520572001968878562830300619256588,309508640244618683031224576)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_94 : verifiedRows 10 w_10_94 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_95 : List WitnessRow := [
  ((2,3),2756954512392016960542124061967075942565219283204090067006826081698760405773,23630423273614323351553)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_95 : verifiedRows 10 w_10_95 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_10_96 : List WitnessRow := [
  ((3,3),2756954512390346147006497148278234576256759486459884861524789760974396646157,1547425086072834039362945025)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_10_96 : verifiedRows 10 w_10_96 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def witnessChunks (a : ℕ) : List (List WitnessRow) :=
  match a with
  | 9 => [w_9_0, w_9_1, w_9_2, w_9_3, w_9_4, w_9_5, w_9_6, w_9_7, w_9_8, w_9_9, w_9_10, w_9_11, w_9_12, w_9_13, w_9_14, w_9_15, w_9_16, w_9_17, w_9_18, w_9_19, w_9_20, w_9_21, w_9_22, w_9_23, w_9_24, w_9_25, w_9_26, w_9_27, w_9_28, w_9_29, w_9_30, w_9_31, w_9_32, w_9_33, w_9_34, w_9_35, w_9_36, w_9_37, w_9_38, w_9_39, w_9_40, w_9_41, w_9_42, w_9_43, w_9_44, w_9_45, w_9_46, w_9_47, w_9_48, w_9_49, w_9_50, w_9_51, w_9_52, w_9_53, w_9_54, w_9_55, w_9_56, w_9_57, w_9_58, w_9_59, w_9_60, w_9_61, w_9_62, w_9_63, w_9_64, w_9_65, w_9_66, w_9_67, w_9_68, w_9_69, w_9_70, w_9_71, w_9_72, w_9_73, w_9_74, w_9_75, w_9_76, w_9_77, w_9_78, w_9_79, w_9_80, w_9_81, w_9_82, w_9_83, w_9_84, w_9_85, w_9_86, w_9_87, w_9_88, w_9_89, w_9_90, w_9_91, w_9_92, w_9_93, w_9_94, w_9_95, w_9_96, w_9_97, w_9_98, w_9_99, w_9_100, w_9_101, w_9_102, w_9_103, w_9_104]
  | 10 => [w_10_0, w_10_1, w_10_2, w_10_3, w_10_4, w_10_5, w_10_6, w_10_7, w_10_8, w_10_9, w_10_10, w_10_11, w_10_12, w_10_13, w_10_14, w_10_15, w_10_16, w_10_17, w_10_18, w_10_19, w_10_20, w_10_21, w_10_22, w_10_23, w_10_24, w_10_25, w_10_26, w_10_27, w_10_28, w_10_29, w_10_30, w_10_31, w_10_32, w_10_33, w_10_34, w_10_35, w_10_36, w_10_37, w_10_38, w_10_39, w_10_40, w_10_41, w_10_42, w_10_43, w_10_44, w_10_45, w_10_46, w_10_47, w_10_48, w_10_49, w_10_50, w_10_51, w_10_52, w_10_53, w_10_54, w_10_55, w_10_56, w_10_57, w_10_58, w_10_59, w_10_60, w_10_61, w_10_62, w_10_63, w_10_64, w_10_65, w_10_66, w_10_67, w_10_68, w_10_69, w_10_70, w_10_71, w_10_72, w_10_73, w_10_74, w_10_75, w_10_76, w_10_77, w_10_78, w_10_79, w_10_80, w_10_81, w_10_82, w_10_83, w_10_84, w_10_85, w_10_86, w_10_87, w_10_88, w_10_89, w_10_90, w_10_91, w_10_92, w_10_93, w_10_94, w_10_95, w_10_96]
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
private theorem rows_cover (a : ℕ) (ha : 9 ≤ a) (ha' : a ≤ 10) :
    (witnessRows a).map Prod.fst = candidates a := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_verified (a : ℕ) (ha : 9 ≤ a) (ha' : a ≤ 10) :
    verifiedRows a (witnessRows a) = true := by
  rw [witnessRows, verifiedFlatten]
  interval_cases a
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_9_0, c_w_9_1, c_w_9_2, c_w_9_3, c_w_9_4, c_w_9_5, c_w_9_6, c_w_9_7, c_w_9_8, c_w_9_9, c_w_9_10, c_w_9_11, c_w_9_12, c_w_9_13, c_w_9_14, c_w_9_15, c_w_9_16, c_w_9_17, c_w_9_18, c_w_9_19, c_w_9_20, c_w_9_21, c_w_9_22, c_w_9_23, c_w_9_24, c_w_9_25, c_w_9_26, c_w_9_27, c_w_9_28, c_w_9_29, c_w_9_30, c_w_9_31, c_w_9_32, c_w_9_33, c_w_9_34, c_w_9_35, c_w_9_36, c_w_9_37, c_w_9_38, c_w_9_39, c_w_9_40, c_w_9_41, c_w_9_42, c_w_9_43, c_w_9_44, c_w_9_45, c_w_9_46, c_w_9_47, c_w_9_48, c_w_9_49, c_w_9_50, c_w_9_51, c_w_9_52, c_w_9_53, c_w_9_54, c_w_9_55, c_w_9_56, c_w_9_57, c_w_9_58, c_w_9_59, c_w_9_60, c_w_9_61, c_w_9_62, c_w_9_63, c_w_9_64, c_w_9_65, c_w_9_66, c_w_9_67, c_w_9_68, c_w_9_69, c_w_9_70, c_w_9_71, c_w_9_72, c_w_9_73, c_w_9_74, c_w_9_75, c_w_9_76, c_w_9_77, c_w_9_78, c_w_9_79, c_w_9_80, c_w_9_81, c_w_9_82, c_w_9_83, c_w_9_84, c_w_9_85, c_w_9_86, c_w_9_87, c_w_9_88, c_w_9_89, c_w_9_90, c_w_9_91, c_w_9_92, c_w_9_93, c_w_9_94, c_w_9_95, c_w_9_96, c_w_9_97, c_w_9_98, c_w_9_99, c_w_9_100, c_w_9_101, c_w_9_102, c_w_9_103, c_w_9_104]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_10_0, c_w_10_1, c_w_10_2, c_w_10_3, c_w_10_4, c_w_10_5, c_w_10_6, c_w_10_7, c_w_10_8, c_w_10_9, c_w_10_10, c_w_10_11, c_w_10_12, c_w_10_13, c_w_10_14, c_w_10_15, c_w_10_16, c_w_10_17, c_w_10_18, c_w_10_19, c_w_10_20, c_w_10_21, c_w_10_22, c_w_10_23, c_w_10_24, c_w_10_25, c_w_10_26, c_w_10_27, c_w_10_28, c_w_10_29, c_w_10_30, c_w_10_31, c_w_10_32, c_w_10_33, c_w_10_34, c_w_10_35, c_w_10_36, c_w_10_37, c_w_10_38, c_w_10_39, c_w_10_40, c_w_10_41, c_w_10_42, c_w_10_43, c_w_10_44, c_w_10_45, c_w_10_46, c_w_10_47, c_w_10_48, c_w_10_49, c_w_10_50, c_w_10_51, c_w_10_52, c_w_10_53, c_w_10_54, c_w_10_55, c_w_10_56, c_w_10_57, c_w_10_58, c_w_10_59, c_w_10_60, c_w_10_61, c_w_10_62, c_w_10_63, c_w_10_64, c_w_10_65, c_w_10_66, c_w_10_67, c_w_10_68, c_w_10_69, c_w_10_70, c_w_10_71, c_w_10_72, c_w_10_73, c_w_10_74, c_w_10_75, c_w_10_76, c_w_10_77, c_w_10_78, c_w_10_79, c_w_10_80, c_w_10_81, c_w_10_82, c_w_10_83, c_w_10_84, c_w_10_85, c_w_10_86, c_w_10_87, c_w_10_88, c_w_10_89, c_w_10_90, c_w_10_91, c_w_10_92, c_w_10_93, c_w_10_94, c_w_10_95, c_w_10_96]

private theorem finite_verification (p : Vec) (δ : ℕ) (hp : Balanced p)
    (hprim : Primitive p) (hm : mass p ≤ 24) (hδ : δ ≤ 41) (hs : Monotone p)
    (hlo : 9 ≤ (-p 0).toNat) (hhi : (-p 0).toNat ≤ 10) :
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
  by_cases hd : e = 0
  · have hv' : verifies a bc word = true := by simpa [verifyRow, hd] using hv
    obtain ⟨n,hn,hn',hc⟩ := verifies_sound hv' hp' hprim' δ hδ
    exact ⟨n,hn,hn',he ▸ check_sound hn' hp' hprim' hc⟩
  · have hv' : verifiesBanks a bc word e = true := by simpa [verifyRow, hd] using hv
    obtain ⟨n,hn,hn',hs⟩ := verifiesBanks_sound hp' hprim' hv' hδ
    exact ⟨n,hn,hn',he ▸ hs⟩

end A178253Certificate

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H2 :=
  A178253Certificate.cert_to_target A178253Certificate.finite_verification

