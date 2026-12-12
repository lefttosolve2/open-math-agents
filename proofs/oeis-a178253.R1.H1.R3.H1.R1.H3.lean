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

private def checkSmall (n : ℕ) (rows : List (List (ℕ × ℕ))) (δ : ℕ) : Bool :=
  let x := rows.foldl (fun z r => z ^^^ evalRow r δ) 0
  decide ((baseParity n + parity x) % 2 ≠ rawParity rows)

private theorem checkSmall_eq {n δ : ℕ} {rows : List (List (ℕ × ℕ))}
    (h : ∀ r ∈ rows, evalRow r δ < (1 <<< 1024 : ℕ)) :
    checkSmall n rows δ = checkRows n rows δ := by
  have hbound : (rows.map fun r => evalRow r δ).all
      (fun x => decide (x < (1 <<< 1024 : ℕ))) = true := by
    apply List.all_eq_true.mpr
    rintro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact decide_eq_true (h r hr)
  change _ = ((rows.map fun r => evalRow r δ).all
    (fun x => decide (x < (1 <<< 1024 : ℕ))) && _)
  rw [hbound,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp only [checkSmall, evalRow, xorSum, List.foldl_map, decide_eq_true_eq]
  exact ⟨of_decide_eq_true, decide_eq_true⟩

private def checkSelected (n : ℕ) (p : Vec) (ds : List ℕ) : Bool :=
  let rows := directRows n p
  if ds.length ≤ 8 ∧ rowWidth n p ≤ 1024 then ds.all (checkSmall n rows)
  else ds.all (checkPacked (rowWidth n p) n rows)

private theorem checkSelected_sound {n δ : ℕ} {p : Vec} {ds : List ℕ}
    (hn : n ≤ 36) (hδ : δ < 42) (hp : Balanced p) (hprim : Primitive p)
    (hm : δ ∈ ds) (h : checkSelected n p ds = true) : check n p δ = true := by
  simp only [checkSelected, directRows_eq] at h
  split at h
  · rename_i hsmall
    have hc := List.all_eq_true.mp h δ hm
    have hb (r : List (ℕ × ℕ)) (hr : r ∈ coefficientRows n p) :
        evalRow r δ < (1 <<< 1024 : ℕ) := by
      rw [pow_bound]
      exact (evalRow_bound hn hp hprim hr δ hδ).trans_le (Nat.pow_le_pow_right (by decide) hsmall.2)
    rwa [checkSmall_eq hb, checkRows_eq] at hc
  · have hc := List.all_eq_true.mp h δ hm
    rw [checkPacked_eq _ n (by unfold rowWidth; omega) _ δ hδ
      (fun r hr d hd => evalRow_bound hn hp hprim hr d hd), checkRows_eq] at hc
    exact hc

private def verifies (a : ℕ) (bc : DirectionKey) (w : ℕ) : Bool :=
  let ds := List.range 42
  ds.all (fun δ => decide (0 < decode w δ ∧ decode w δ ≤ 36)) &&
    (ds.map (decode w)).eraseDups.all (fun n =>
      let selected := ds.filter fun δ => decide (decode w δ = n)
      checkSelected n (direction a bc) selected)

private theorem verifies_intro_distinct {a w : ℕ} {bc : DirectionKey}
    (ns : List ℕ)
    (hn : ((List.range 42).map (decode w)).eraseDups = ns)
    (hb : (List.range 42).all (fun δ => decide (0 < decode w δ ∧ decode w δ ≤ 36)) = true)
    (hc : ns.all (fun n => checkSelected n (direction a bc)
      ((List.range 42).filter fun t => decide (decode w t = n))) = true) :
    verifies a bc w = true := by
  unfold verifies
  dsimp only
  rw [hn,hb,Bool.true_and]
  exact hc

private theorem verifies_sound {a w : ℕ} {bc : DirectionKey}
    (h : verifies a bc w = true) (hp : Balanced (direction a bc))
    (hprim : Primitive (direction a bc)) (δ : ℕ) (hδ : δ ≤ 41) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ check n (direction a bc) δ = true := by
  obtain ⟨hsize,hcheck⟩ := Bool.and_eq_true_iff.mp h
  have hδm : δ ∈ List.range 42 := List.mem_range.mpr (by omega)
  have hd := of_decide_eq_true (List.all_eq_true.mp hsize δ hδm)
  let n := decode w δ
  change 0 < n ∧ n ≤ 36 at hd
  have hk : n ∈ ((List.range 42).map (decode w)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨δ,hδm,rfl⟩)
  have h' := List.all_eq_true.mp hcheck n hk
  change checkSelected n (direction a bc)
    ((List.range 42).filter fun t => decide (decode w t = n)) = true at h'
  exact ⟨n,hd.1,hd.2,checkSelected_sound hd.2 (by omega) hp hprim
    (List.mem_filter.mpr ⟨hδm,by simp [n]⟩) h'⟩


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
      Monotone p → 11 ≤ (-p 0).toNat → (-p 0).toNat ≤ 13 → ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n p δ) :
    OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H3 := by
  unfold OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H3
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
  have hlb : 11 ≤ b := by
    change (10 : ℤ) * (content q : ℤ) < a at hbandLo
    rw [← hgq, haeq, mul_comm (10 : ℤ)] at hbandLo
    have hpos : (0 : ℤ) < g := by exact_mod_cast hg
    have hl := lt_of_mul_lt_mul_left hbandLo hpos.le
    omega
  have hhb : b ≤ 13 := by
    change a ≤ (13 : ℤ) * (content q : ℤ) at hbandHi
    rw [← hgq, haeq, mul_comm (13 : ℤ)] at hbandHi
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

private def w_11_0 : List WitnessRow := [
  ((-11,-2),2756954505650385605323118702376486119868259048444335923154507576175621146136,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_0 : verifiedRows 11 w_11_0 = true := by
  decide +kernel

private def w_11_1 : List WitnessRow := [
  ((-11,-1),2756954505650385605323119439154615712458949787264206117838788611682378548760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_1 : verifiedRows 11 w_11_1 = true := by
  decide +kernel

private def w_11_2 : List WitnessRow := [
  ((-11,1),2756954505650385605323118690865779816398561040823424972543804813201647445398,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_2 : verifiedRows 11 w_11_2 = true := by
  simp only [verifiedRows, w_11_2, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 26, 23, 24, 30] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_3 : List WitnessRow := [
  ((-11,2),2756954505650385605323118691139875847890441821957309918474022235534167729558,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_3 : verifiedRows 11 w_11_3 = true := by
  decide +kernel

private def w_11_4 : List WitnessRow := [
  ((-11,3),2756954505650385605323118702377912665130409846232557527062501099790282614424,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_4 : verifiedRows 11 w_11_4 = true := by
  decide +kernel

private def w_11_5 : List WitnessRow := [
  ((-11,4),2756954505650385605323118690774411572796768033237691141248684646792865867286,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_5 : verifiedRows 11 w_11_5 = true := by
  decide +kernel

private def w_11_6 : List WitnessRow := [
  ((-11,5),2756954505650385605323118690774388939850909120799642004087556724845571307161,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_6 : verifiedRows 11 w_11_6 = true := by
  simp only [verifiedRows, w_11_6, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [25, 26, 23, 29, 22, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_7 : List WitnessRow := [
  ((-11,6),2756954505650385605323118690867182324287091774112895850074427438869658559895,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_7 : verifiedRows 11 w_11_7 = true := by
  decide +kernel

private def w_11_8 : List WitnessRow := [
  ((-11,7),2756954505650385605323118696529051626121136364930070376805657331730514273814,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_8 : verifiedRows 11 w_11_8 = true := by
  decide +kernel

private def w_11_9 : List WitnessRow := [
  ((-11,8),2756954505650385605323118690865733124214609756607462827758848825232060933721,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_9 : verifiedRows 11 w_11_9 = true := by
  decide +kernel

private def w_11_10 : List WitnessRow := [
  ((-11,9),2756954505650385605323118690684472667411094684210616208974729307889640244697,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_10 : verifiedRows 11 w_11_10 = true := by
  decide +kernel

private def w_11_11 : List WitnessRow := [
  ((-11,10),2756954505650385605323118690687328218864203753602145195901712507428299175447,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_11 : verifiedRows 11 w_11_11 = true := by
  decide +kernel

private def w_11_12 : List WitnessRow := [
  ((-10,-3),2756954505650385605323142641773305600056771525195755397869021478528420513304,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_12 : verifiedRows 11 w_11_12 = true := by
  decide +kernel

private def w_11_13 : List WitnessRow := [
  ((-10,-2),2756954505650385605324652308568657469465076266322127085408370070476370310809,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_13 : verifiedRows 11 w_11_13 = true := by
  decide +kernel

private def w_11_14 : List WitnessRow := [
  ((-10,-1),2756954505650385605326184798259234363492520021285598070355284281543406224855,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_14 : verifiedRows 11 w_11_14 = true := by
  decide +kernel

private def w_11_15 : List WitnessRow := [
  ((-10,0),2756954505650385605323190894708508513886991483360423200651050653457937950103,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_15 : verifiedRows 11 w_11_15 = true := by
  decide +kernel

private def w_11_16 : List WitnessRow := [
  ((-10,1),2756954505650385605323118684748593760785851023681645979346624931335899538773,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_16 : verifiedRows 11 w_11_16 = true := by
  decide +kernel

private def w_11_17 : List WitnessRow := [
  ((-10,2),2756954505650385605323142653375423686852499036684906321080789047746576602581,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_17 : verifiedRows 11 w_11_17 = true := by
  simp only [verifiedRows, w_11_17, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 23, 25, 22, 26, 27, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_18 : List WitnessRow := [
  ((-10,3),2756954505650385605323214465721258578278041615902325690005271853770813040213,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_18 : verifiedRows 11 w_11_18 = true := by
  simp only [verifiedRows, w_11_18, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 25, 22, 23, 24, 27, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_19 : List WitnessRow := [
  ((-10,4),2756954505650385605323118684747121928276646288846450932284993301732390164053,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_19 : verifiedRows 11 w_11_19 = true := by
  decide +kernel

private def w_11_20 : List WitnessRow := [
  ((-10,5),2756954505650385605323118690590275010888378941482377329770040402364782179797,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_20 : verifiedRows 11 w_11_20 = true := by
  decide +kernel

private def w_11_21 : List WitnessRow := [
  ((-10,6),2756954505650385605323118684837016215498025593155572929449694490179084313942,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_21 : verifiedRows 11 w_11_21 = true := by
  decide +kernel

private def w_11_22 : List WitnessRow := [
  ((-10,7),2756954505650385605323118690683022770267505154170956329842586707075943196053,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_22 : verifiedRows 11 w_11_22 = true := by
  decide +kernel

private def w_11_23 : List WitnessRow := [
  ((-10,8),2756954505650385605323119830926905613253265731559701422540524570417984792085,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_23 : verifiedRows 11 w_11_23 = true := by
  decide +kernel

private def w_11_24 : List WitnessRow := [
  ((-10,9),2756954505650385605323118690590318921011450039050470095243426959955233953174,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_24 : verifiedRows 11 w_11_24 = true := by
  simp only [verifiedRows, w_11_24, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 24, 25, 23, 28, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_25 : List WitnessRow := [
  ((-10,10),2756954505650385605323119070589240867963550368994060459690111356750786024789,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_25 : verifiedRows 11 w_11_25 = true := by
  simp only [verifiedRows, w_11_25, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 22, 23, 24, 29, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_26 : List WitnessRow := [
  ((-9,-4),2756954505650385605324651192074199611782462548211111163759267147017485387288,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_26 : verifiedRows 11 w_11_26 = true := by
  decide +kernel

private def w_11_27 : List WitnessRow := [
  ((-9,-3),2756954505650385624154471419030304867395553338971084180039082224742687413977,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_27 : verifiedRows 11 w_11_27 = true := by
  decide +kernel

private def w_11_28 : List WitnessRow := [
  ((-9,-2),2756954505650386408793649031404966039333044142791371254487796499376940611095,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_28 : verifiedRows 11 w_11_28 = true := by
  simp only [verifiedRows, w_11_28, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 24, 22, 25, 30, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_29 : List WitnessRow := [
  ((-9,-1),2756954505650385617885033669433527966916485549973310231538308159505120195990,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_29 : verifiedRows 11 w_11_29 = true := by
  simp only [verifiedRows, w_11_29, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 23, 24, 21, 27, 26, 29] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_30 : List WitnessRow := [
  ((-9,0),2756954505650385605424288458394340688404423308072837470197993440929926960537,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_30 : verifiedRows 11 w_11_30 = true := by
  simp only [verifiedRows, w_11_30, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [25, 22, 21, 20, 23, 24, 26, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_31 : List WitnessRow := [
  ((-9,1),2756954505650385605421174454026897072867412738628588833729658039124211877140,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_31 : verifiedRows 11 w_11_31 = true := by
  simp only [verifiedRows, w_11_31, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 22, 21, 23, 28, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_32 : List WitnessRow := [
  ((-9,2),2756954505650385617877297836128956166967024522677437653922330474538389816660,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_32 : verifiedRows 11 w_11_32 = true := by
  decide +kernel

private def w_11_33 : List WitnessRow := [
  ((-9,3),2756954505650385605617357466228030044531454906640505441952240726358506951956,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_33 : verifiedRows 11 w_11_33 = true := by
  simp only [verifiedRows, w_11_33, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 24, 22, 27, 23, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_34 : List WitnessRow := [
  ((-9,4),2756954505650385605617357834526507784771327714509827101708144790617512568533,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_34 : verifiedRows 11 w_11_34 = true := by
  simp only [verifiedRows, w_11_34, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 27, 22, 20, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_35 : List WitnessRow := [
  ((-9,5),2756954505650385605323095493547752290925242858547177787271914014107455542740,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_35 : verifiedRows 11 w_11_35 = true := by
  simp only [verifiedRows, w_11_35, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 23, 21, 22, 25, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_36 : List WitnessRow := [
  ((-9,6),2756954505650385617877298958562169030341029646133547137003312782828113057045,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_36 : verifiedRows 11 w_11_36 = true := by
  decide +kernel

private def w_11_37 : List WitnessRow := [
  ((-9,7),2756954505650385605329248672846486674487767823490281261317273040826160727380,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_37 : verifiedRows 11 w_11_37 = true := by
  simp only [verifiedRows, w_11_37, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 28, 24, 23, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_38 : List WitnessRow := [
  ((-9,8),2756954505650385605326183319312326537624201117205780586589607829577535944086,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_38 : verifiedRows 11 w_11_38 = true := by
  decide +kernel

private def w_11_39 : List WitnessRow := [
  ((-9,9),2756954505650385605324699456608600973534241227581434944197839045475580331348,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_39 : verifiedRows 11 w_11_39 = true := by
  simp only [verifiedRows, w_11_39, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 26, 22, 23, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_40 : List WitnessRow := [
  ((-9,10),2756954505650385605421222356478640474623398775876476009913801361196951098708,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_40 : verifiedRows 11 w_11_40 = true := by
  simp only [verifiedRows, w_11_40, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 22, 23, 25, 29, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_41 : List WitnessRow := [
  ((-8,-5),2756954505650385605421270246874374203015191276575686314246812002851949217304,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_41 : verifiedRows 11 w_11_41 = true := by
  decide +kernel

private def w_11_42 : List WitnessRow := [
  ((-8,-4),2756954505650386007449924668558090715705658469826903349953837195885942506969,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_42 : verifiedRows 11 w_11_42 = true := by
  simp only [verifiedRows, w_11_42, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [25, 23, 24, 26, 30, 27, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_43 : List WitnessRow := [
  ((-8,-3),2756954505650411322513890275099332186695665964918422802585168085049652381143,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_43 : verifiedRows 11 w_11_43 = true := by
  decide +kernel

private def w_11_44 : List WitnessRow := [
  ((-8,-2),2756954505650411335555426199588781987000378371128763994897306172533507970454,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_44 : verifiedRows 11 w_11_44 = true := by
  simp only [verifiedRows, w_11_44, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 23, 24, 25, 28, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_45 : List WitnessRow := [
  ((-8,-1),2756954505650386038343501528490460852233940383890668163005677151045990307221,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_45 : verifiedRows 11 w_11_45 = true := by
  simp only [verifiedRows, w_11_45, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 22, 23, 20, 24, 29, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_46 : List WitnessRow := [
  ((-8,0),2756954505650385605419641221887778367730091480897442548133012659740104017108,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_46 : verifiedRows 11 w_11_46 = true := by
  simp only [verifiedRows, w_11_46, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 19, 23, 22, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_47 : List WitnessRow := [
  ((-8,1),2756954505650387614294485945783199039814560317948483042550199974303447725267,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_47 : verifiedRows 11 w_11_47 = true := by
  simp only [verifiedRows, w_11_47, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 22, 27, 23, 24, 29] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_48 : List WitnessRow := [
  ((-8,2),2756954505650386007351892458502109078874505354713299396582395137327102772435,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_48 : verifiedRows 11 w_11_48 = true := by
  simp only [verifiedRows, w_11_48, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 21, 22, 29, 25, 23, 24, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_49 : List WitnessRow := [
  ((-8,3),2756954505650385605419641578497009717131821121663347067230481340983956817173,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_49 : verifiedRows 11 w_11_49 = true := by
  simp only [verifiedRows, w_11_49, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 20, 19, 23, 25, 22, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_50 : List WitnessRow := [
  ((-8,4),2756954505650385611606325732053935582136619210858571121827495892262642369753,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_50 : verifiedRows 11 w_11_50 = true := by
  simp only [verifiedRows, w_11_50, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [25, 19, 28, 21, 22, 20, 23, 27, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_51 : List WitnessRow := [
  ((-8,5),2756954505650385605323165833059646716787904460540694757959401905599401514324,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_51 : verifiedRows 11 w_11_51 = true := by
  simp only [verifiedRows, w_11_51, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 19, 26, 22, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_52 : List WitnessRow := [
  ((-8,6),2756954505650385605223482529437931099202156171348438599815367206344036529493,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_52 : verifiedRows 11 w_11_52 = true := by
  simp only [verifiedRows, w_11_52, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 19, 27, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_53 : List WitnessRow := [
  ((-8,7),2756954505650385605422706575606075403722994094204764620367994896686272038163,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_53 : verifiedRows 11 w_11_53 = true := by
  simp only [verifiedRows, w_11_53, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 21, 23, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_54 : List WitnessRow := [
  ((-8,8),2756954505650385605323096241838106369013093802329489773473700441469280400661,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_54 : verifiedRows 11 w_11_54 = true := by
  simp only [verifiedRows, w_11_54, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 20, 19, 23, 22, 24, 26, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_55 : List WitnessRow := [
  ((-8,9),2756954505650385649653592881740635270290086343341783140697526481987901928660,1237963651118641251373613312)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_55 : verifiedRows 11 w_11_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_56 : List WitnessRow := [
  ((-7,-6),2756954505650385605519349961489791100837894317491040196276788381893913576984,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_56 : verifiedRows 11 w_11_56 = true := by
  decide +kernel

private def w_11_57 : List WitnessRow := [
  ((-7,-5),2756954505650437033620678127894434291318403938364226191757859055893014218266,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_57 : verifiedRows 11 w_11_57 = true := by
  decide +kernel

private def w_11_58 : List WitnessRow := [
  ((-7,-4),2756954505655322514749771816253413408369345732213915970697856895767407330775,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_58 : verifiedRows 11 w_11_58 = true := by
  simp only [verifiedRows, w_11_58, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 24, 22, 25, 28, 26, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_59 : List WitnessRow := [
  ((-7,-3),2756954506071634363886074916501943652059360816607003476334878505908032861592,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_59 : verifiedRows 11 w_11_59 = true := by
  simp only [verifiedRows, w_11_59, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [24, 22, 23, 21, 25, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_60 : List WitnessRow := [
  ((-7,-2),2756954505655322112619876533295780373505610865807970535685870575991953659221,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_60 : verifiedRows 11 w_11_60 = true := by
  simp only [verifiedRows, w_11_60, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 25, 23, 20, 24, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_61 : List WitnessRow := [
  ((-7,-1),2756954505650386000778972321607379484336774823241666852653628185692706260247,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_61 : verifiedRows 11 w_11_61 = true := by
  simp only [verifiedRows, w_11_61, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 20, 19, 21, 26, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_62 : List WitnessRow := [
  ((-7,0),2756954505650411316528010209001113878071120641146937493828679503532525696531,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_62 : verifiedRows 11 w_11_62 = true := by
  simp only [verifiedRows, w_11_62, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 24, 18, 25, 20, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_63 : List WitnessRow := [
  ((-7,1),2756954505653676206337216039074194441487851204925877215166162893181221938386,620202557367905907330056192)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_63 : verifiedRows 11 w_11_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_64 : List WitnessRow := [
  ((-7,2),2756954505650411335065003692960884953654778233346068480049308453038675534994,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_64 : verifiedRows 11 w_11_64 = true := by
  simp only [verifiedRows, w_11_64, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 20, 22, 23, 24, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_65 : List WitnessRow := [
  ((-7,3),2756954505650410908220553553666599562938876969642464985083270756773472052498,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_65 : verifiedRows 11 w_11_65 = true := by
  simp only [verifiedRows, w_11_65, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 20, 24, 22, 19, 23, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_66 : List WitnessRow := [
  ((-7,4),2756954505650385203781677732728366228947127612288516821305223132633423754386,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_66 : verifiedRows 11 w_11_66 = true := by
  simp only [verifiedRows, w_11_66, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 23, 20, 21, 24, 22, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_67 : List WitnessRow := [
  ((-7,5),2756954505655321711473819805334568289347652430669505259351639862533180433554,928473937449617175512875521)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_67 : verifiedRows 11 w_11_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_68 : List WitnessRow := [
  ((-7,6),2756954505650385624253987848302301016305718421041587447839183610825488803091,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_68 : verifiedRows 11 w_11_68 = true := by
  simp only [verifiedRows, w_11_68, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 18, 21, 22, 23, 24, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_69 : List WitnessRow := [
  ((-7,7),2756954505650385598946403984973687902924724516808332033625883677964074841234,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_69 : verifiedRows 11 w_11_69 = true := by
  simp only [verifiedRows, w_11_69, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 23, 20, 22, 19, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_70 : List WitnessRow := [
  ((-7,8),2756954505650386013336263986627932032236058500146656372878767640825983747218,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_70 : verifiedRows 11 w_11_70 = true := by
  simp only [verifiedRows, w_11_70, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 20, 21, 19, 24, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_71 : List WitnessRow := [
  ((-7,9),2756954505650437039897851342219034418152922772038286187623877525819123119314,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_71 : verifiedRows 11 w_11_71 = true := by
  simp only [verifiedRows, w_11_71, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 20, 24, 22, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_72 : List WitnessRow := [
  ((-6,-6),2756954505650411316428445883483117328549310499660066117358818808005304092187,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_72 : verifiedRows 11 w_11_72 = true := by
  simp only [verifiedRows, w_11_72, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [27, 24, 23, 30, 29, 25, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_73 : List WitnessRow := [
  ((-6,-5),2756954505755723601819804811287357704555030470151195806099616528146597254616,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_73 : verifiedRows 11 w_11_73 = true := by
  decide +kernel

private def w_11_74 : List WitnessRow := [
  ((-6,-4),2756954519130334031355735122033878022789919734233892433333366701086098679318,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_74 : verifiedRows 11 w_11_74 = true := by
  simp only [verifiedRows, w_11_74, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 24, 23, 21, 26, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_75 : List WitnessRow := [
  ((-6,-3),2756954512390423693932058326184976278083091382085490749529028551858703390101,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_75 : verifiedRows 11 w_11_75 = true := by
  simp only [verifiedRows, w_11_75, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 22, 29, 20, 25, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_76 : List WitnessRow := [
  ((-6,-2),2756954506074899668169497581600252040372587445973683260893200395642788988308,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_76 : verifiedRows 11 w_11_76 = true := by
  simp only [verifiedRows, w_11_76, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 22, 19, 21, 24, 23, 26, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_77 : List WitnessRow := [
  ((-6,-1),2756954505650386000782060895295416618957921794591401624189799402308647073043,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_77 : verifiedRows 11 w_11_77 = true := by
  simp only [verifiedRows, w_11_77, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 23, 18, 26, 21, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_78 : List WitnessRow := [
  ((-6,0),2756954505861010182183857895182367037134289658514767957107345985297171424658,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_78 : verifiedRows 11 w_11_78 = true := by
  simp only [verifiedRows, w_11_78, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 22, 21, 17, 19, 24, 23, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_79 : List WitnessRow := [
  ((-6,1),2756954505861010201407529838689014717376523067108688434855764885768396936337,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_79 : verifiedRows 11 w_11_79 = true := by
  simp only [verifiedRows, w_11_79, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 18, 19, 21, 20, 22, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_80 : List WitnessRow := [
  ((-6,2),2756954505650411718066337881462903801923940652263302785325056191471089456213,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_80 : verifiedRows 11 w_11_80 = true := by
  simp only [verifiedRows, w_11_80, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 17, 25, 18, 19, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_81 : List WitnessRow := [
  ((-6,3),2756954505650385203389382457145629961644224858163105111127694357327524476305,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_81 : verifiedRows 11 w_11_81 = true := by
  simp only [verifiedRows, w_11_81, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 22, 19, 20, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_82 : List WitnessRow := [
  ((-6,4),2756954506071609462523948766535365991800983825877562595578282323179041268881,620202557295565738820502016)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_82 : verifiedRows 11 w_11_82 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_83 : List WitnessRow := [
  ((-6,5),2756954505860984075820417979821461640723393133596863231636944532347715679315,7277166822161916352266241)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_83 : verifiedRows 11 w_11_83 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_84 : List WitnessRow := [
  ((-6,6),2756954505652056820789511891016417236372296847861834360106128812905316816145,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_84 : verifiedRows 11 w_11_84 = true := by
  simp only [verifiedRows, w_11_84, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 20, 19, 18, 23, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_85 : List WitnessRow := [
  ((-6,7),2756954505650386007155661567591390065441474082944939224212669321558861644881,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_85 : verifiedRows 11 w_11_85 = true := by
  simp only [verifiedRows, w_11_85, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 24, 18, 21, 20, 22, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_86 : List WitnessRow := [
  ((-6,8),2756954505652030701770723044958856853229616240356571136642141473508453323985,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_86 : verifiedRows 11 w_11_86 = true := by
  simp only [verifiedRows, w_11_86, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 19, 20, 21, 24, 23, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_87 : List WitnessRow := [
  ((-5,-5),2756954519140206248855554162232409227886822113415512376541749695190574659031,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_87 : verifiedRows 11 w_11_87 = true := by
  simp only [verifiedRows, w_11_87, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 22, 21, 24, 30, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_88 : List WitnessRow := [
  ((-5,-4),2756954525868699686746531542330847039413259869580984857344636902609040004502,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_88 : verifiedRows 11 w_11_88 = true := by
  simp only [verifiedRows, w_11_88, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 20, 25, 27, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_89 : List WitnessRow := [
  ((-5,-3),2756954512390372661292546144482090356319642556514450578729845858862682690836,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_89 : verifiedRows 11 w_11_89 = true := by
  simp only [verifiedRows, w_11_89, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 19, 22, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_90 : List WitnessRow := [
  ((-5,-2),2756954505755671777968313127212822152666560245875121193669642339496773375187,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_90 : verifiedRows 11 w_11_90 = true := by
  simp only [verifiedRows, w_11_90, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 21, 18, 20, 22, 25, 24, 23] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_91 : List WitnessRow := [
  ((-5,-1),2756954505859492824661506010580516564553394039036305397458780579243389183126,316738583258400760025579777)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_91 : verifiedRows 11 w_11_91 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_92 : List WitnessRow := [
  ((-5,0),2756954505754026279692643633048645470253414798250094616416049110897746318419,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_92 : verifiedRows 11 w_11_92 = true := by
  simp only [verifiedRows, w_11_92, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 17, 16, 18, 23, 24, 20, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_93 : List WitnessRow := [
  ((-5,1),2756954506073254967283463579430923125603593692782462528230281890853099746448,6049351536616908091621376)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_93 : verifiedRows 11 w_11_93 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_94 : List WitnessRow := [
  ((-5,2),2756954505648739686279343116137552317323392741912737133377423907377874535440,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_94 : verifiedRows 11 w_11_94 = true := by
  simp only [verifiedRows, w_11_94, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [16, 17, 18, 21, 23, 24, 22] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_95 : List WitnessRow := [
  ((-5,3),2756954506280639147297836828463249736843404281203136173865362679625014383890,6058796341640245715009792)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_95 : verifiedRows 11 w_11_95 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_96 : List WitnessRow := [
  ((-5,4),2756954505648713975269173195806421543642840475503251823711181848448289555537,311921750927632809385263105)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_96 : verifiedRows 11 w_11_96 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_97 : List WitnessRow := [
  ((-5,5),2756954505755698298526985350558536056611679714893270295631128216377066067024,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_97 : verifiedRows 11 w_11_97 = true := by
  simp only [verifiedRows, w_11_97, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [16, 17, 19, 21, 24, 25, 22] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_98 : List WitnessRow := [
  ((-5,6),2756954505653651342626973592434007403410054405367549440858809226334371652624,6072963369030156806062336)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_98 : verifiedRows 11 w_11_98 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_99 : List WitnessRow := [
  ((-5,7),2756954505652057618474942593672317254051103608964154088350930004963311567954,620202557295565743115599874)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_99 : verifiedRows 11 w_11_99 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_100 : List WitnessRow := [
  ((-5,8),2756954505652056820890680541678077938834457423987379508750925289064998446161,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_100 : verifiedRows 11 w_11_100 = true := by
  simp only [verifiedRows, w_11_100, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 18, 16, 19, 20, 21, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_101 : List WitnessRow := [
  ((-4,-4),2756954519130358926437670185131474789331478553489726233888487533293727724886,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_101 : verifiedRows 11 w_11_101 = true := by
  simp only [verifiedRows, w_11_101, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 19, 20, 26, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_102 : List WitnessRow := [
  ((-4,-3),2756954525870345197573269171553749364088995040132103350053071189534538810643,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_102 : verifiedRows 11 w_11_102 = true := by
  simp only [verifiedRows, w_11_102, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 23, 18, 25, 21, 22, 24, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_103 : List WitnessRow := [
  ((-4,-2),2756954505755697915628305487506865832085432022766860013852024106063893963922,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_103 : verifiedRows 11 w_11_103 = true := by
  simp only [verifiedRows, w_11_103, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 17, 20, 19, 22, 25, 27, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_104 : List WitnessRow := [
  ((-4,-1),2756954505754026266936150364866125741601339941371248328676535745037313053789,314334880271314186460463361)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_104 : verifiedRows 11 w_11_104 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_105 : List WitnessRow := [
  ((-4,0),2756954505859364270005710240417370708466376175204329392269587836657113560143,1238010874782904794604371972)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_105 : verifiedRows 11 w_11_105 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_106 : List WitnessRow := [
  ((-4,1),2756954505964650850285500377539752124647775701470879567938367954363994665935,311921750927632805073584128)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_106 : verifiedRows 11 w_11_106 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_107 : List WitnessRow := [
  ((-4,2),2756954505860984464899556543050765842923810124997042618677232684370569266257,620212002028248903622591232)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_107 : verifiedRows 11 w_11_107 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_108 : List WitnessRow := [
  ((-4,3),2756954505648713975267568864442877122386210363823023472713424433616340723024,4849870449968018224054273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_108 : verifiedRows 11 w_11_108 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_109 : List WitnessRow := [
  ((-4,4),2756954505648713975269077409076193206634083109024921731522626700071701378065,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_109 : verifiedRows 11 w_11_109 = true := by
  simp only [verifiedRows, w_11_109, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 16, 15, 18, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_110 : List WitnessRow := [
  ((-4,5),2756954505755671796604943135054274924615900762807514665133941227893196403664,618993631475950014412423424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_110 : verifiedRows 11 w_11_110 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_111 : List WitnessRow := [
  ((-4,6),2756954505652006202147610419247584340735791937079265698142491235314561258511,928473937377277006969831936)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_111 : verifiedRows 11 w_11_111 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_112 : List WitnessRow := [
  ((-4,7),2756954505653701917433251349102930474758708663840967248408374007443110036496,1856914855153589369926844673)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_112 : verifiedRows 11 w_11_112 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_113 : List WitnessRow := [
  ((-3,-3),2756954505755698285971201095862025194338561031181826312401032235973872264402,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_113 : verifiedRows 11 w_11_113 = true := by
  simp only [verifiedRows, w_11_113, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 20, 17, 21, 23, 22, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_114 : List WitnessRow := [
  ((-3,-2),2756954506070066030213646457641957711502922065961588719203791743149555397714,315539083725008895943507969)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_114 : verifiedRows 11 w_11_114 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_115 : List WitnessRow := [
  ((-3,-1),2756954505859338558606216095920473795528054781329141587117395088312084001810,313130676819303933086269697)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_115 : verifiedRows 11 w_11_115 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_116 : List WitnessRow := [
  ((-3,0),2756954505861010188465582161937500252572243206386533488585427874771300320336,928521142595076856251154437)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_116 : verifiedRows 11 w_11_116 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_117 : List WitnessRow := [
  ((-3,1),2756954505650360283490095194641809567591651872230534482167624686525992465295,311926473293834199742087168)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_117 : verifiedRows 11 w_11_117 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_118 : List WitnessRow := [
  ((-3,2),2756954506071713097473504190888597916977791817889053618127671175814302983055,309503899288123171275800577)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_118 : verifiedRows 11 w_11_118 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_119 : List WitnessRow := [
  ((-3,3),2756954505859338960340703595325725742096731902077126691968637394965902455694,928506975495629346760294401)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_119 : verifiedRows 11 w_11_119 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_120 : List WitnessRow := [
  ((-3,4),2756954505966296367387831583168470263694959809505703394009430971986516435855,3645667068893857010745600)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_120 : verifiedRows 11 w_11_120 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_121 : List WitnessRow := [
  ((-3,5),2756954505653702331623886164165247372439482408085077686453456803742244725646,4849888896712091950383617)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_121 : verifiedRows 11 w_11_121 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_122 : List WitnessRow := [
  ((-3,6),2756954505655321717062831410895396098134538741098960330701610222585709913038,7258332624686539822202881)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_122 : verifiedRows 11 w_11_122 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_123 : List WitnessRow := [
  ((-3,7),2756954505653676608260246503649446242604761671783764892619618988952722666447,928488086173531585590067712)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_123 : verifiedRows 11 w_11_123 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_124 : List WitnessRow := [
  ((-2,-2),2756954505650359486402384871550827857963698749890310731585607433544202777617,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_124 : verifiedRows 11 w_11_124 = true := by
  simp only [verifiedRows, w_11_124, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 16, 15, 21, 18, 19, 23, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_11_125 : List WitnessRow := [
  ((-2,-1),2756954505650386000777414010191463769051646095883942922367180929442885985360,314344325005119956929478913)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_125 : verifiedRows 11 w_11_125 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_126 : List WitnessRow := [
  ((-2,0),2756954505754080105738879476181126427948047994375040920493795420000308486991,619031410407248917830829568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_126 : verifiedRows 11 w_11_126 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_127 : List WitnessRow := [
  ((-2,1),2756954505755697482503735775545955605402093056468248388986353732610303251342,309513344020806336061177856)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_127 : verifiedRows 11 w_11_127 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_128 : List WitnessRow := [
  ((-2,2),2756954505648714778836204320680165601017409782086295724230893290101677552465,619021965674284278052029696)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_128 : verifiedRows 11 w_11_128 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_129 : List WitnessRow := [
  ((-2,3),2756954505650359887841124694348404001824660330574543644351319019475500852046,314320749993857981331079424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_129 : verifiedRows 11 w_11_129 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_130 : List WitnessRow := [
  ((-2,4),2756954505652031511611837313710295807002342822020450605066758366594795369485,7258314177942466112716801)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_130 : verifiedRows 11 w_11_130 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_131 : List WitnessRow := [
  ((-2,5),2756954505652005398672482252828954548364262824987163651016640525248912479053,309503899288123175554056704)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_131 : verifiedRows 11 w_11_131 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_132 : List WitnessRow := [
  ((-2,6),2756954505650462330138358379306667368385775261024084722746958267918746969039,4840462538714307274866689)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_132 : verifiedRows 11 w_11_132 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_133 : List WitnessRow := [
  ((-1,-1),2756954505861036696661612090379241435065482110864238901742642948486358160398,317975824830165239122165761)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_133 : verifiedRows 11 w_11_133 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_134 : List WitnessRow := [
  ((-1,0),2756954505966296782261957919174841914873133402378859969621995965305064588239,309541678219420979460833281)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_134 : verifiedRows 11 w_11_134 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_135 : List WitnessRow := [
  ((-1,1),2756954505859364683903614461653230380643776671907043017607045388407441515350,309536955852939209310535680)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_135 : verifiedRows 11 w_11_135 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_136 : List WitnessRow := [
  ((-1,2),2756954505650360289868414219744427263562265874969877293965984696031464440781,7258295731198392403034368)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_136 : verifiedRows 11 w_11_136 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_137 : List WitnessRow := [
  ((-1,3),2756954505652004990660893398028941334926186124002791552281631241338963153676,4840444091970233582026753)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_137 : verifiedRows 11 w_11_137 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_138 : List WitnessRow := [
  ((-1,4),2756954505653650514253270249737618984101757648898396639350843899634779476749,1227815286391636509130753)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_138 : verifiedRows 11 w_11_138 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_139 : List WitnessRow := [
  ((-1,5),2756954505655322112618367597071390270996304581208967771822648536212067373965,3645685515637930737074177)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_139 : verifiedRows 11 w_11_139 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_140 : List WitnessRow := [
  ((-1,6),2756954505650411310149690792030491145353946411980289902329486711807431467788,309513344164358578495356929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_140 : verifiedRows 11 w_11_140 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_141 : List WitnessRow := [
  ((0,1),2756954505755672185881797948192972147785449322239907397517908034584420074253,13298202462506094143012864)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_141 : verifiedRows 11 w_11_141 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_142 : List WitnessRow := [
  ((0,2),2756954505655347823728292656758449145352500750251587599080061864898759279435,13298220909250167936385028)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_142 : verifiedRows 11 w_11_142 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_143 : List WitnessRow := [
  ((0,3),2756954505655298008939974680377411609380685576558966755107221829407832597387,13298239355994241562312705)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_143 : verifiedRows 11 w_11_143 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_144 : List WitnessRow := [
  ((0,4),2756954505656967215439620941431244176159863740581381069580009522652968706830,13298257802738315271798785)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_144 : verifiedRows 11 w_11_144 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_145 : List WitnessRow := [
  ((0,5),2756954505653676206328043502433815259063001691491111259674316353709616976653,13298276249482389014708225)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_145 : verifiedRows 11 w_11_145 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_146 : List WitnessRow := [
  ((1,1),2756954505652031913444499928890204434306489583146277540861434004364137386767,7277185269466745270239232)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_146 : verifiedRows 11 w_11_146 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_147 : List WitnessRow := [
  ((1,2),2756954505652030708240894904859202274787746239438801142165931598092451496716,4849888896712096211796224)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_147 : verifiedRows 11 w_11_147 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_148 : List WitnessRow := [
  ((1,3),2756954505652057222425918541775178686247701537310193455523612716066242351949,309503917734867249263542528)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_148 : verifiedRows 11 w_11_148 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_149 : List WitnessRow := [
  ((1,4),2756954505652005009590207231273373678056060868181956706968873557952640111372,314320749993857985625981184)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_149 : verifiedRows 11 w_11_149 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_150 : List WitnessRow := [
  ((1,5),2756954505652082525422989916757284699796096738295160879143730655307033269196,309513362611102652188066048)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_150 : verifiedRows 11 w_11_150 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_151 : List WitnessRow := [
  ((2,2),2756954505650385599142563420231832582151765086881884461228560639202883322768,1858119058607281884698312706)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_151 : verifiedRows 11 w_11_151 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_152 : List WitnessRow := [
  ((2,3),2756954505652057222625166521392803806841064193082643510609616830733211194125,1227833733135710235394049)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_152 : verifiedRows 11 w_11_152 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_153 : List WitnessRow := [
  ((2,4),2756954505966297164677806267604085251367718583345931872754994426461327516430,1237944798617412188864774401)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_153 : verifiedRows 11 w_11_153 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_154 : List WitnessRow := [
  ((3,3),2756954505966348586902157718031235317844639726372520559414335965133683360657,1858119040160537810938495489)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_154 : verifiedRows 11 w_11_154 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_11_155 : List WitnessRow := [
  ((3,4),2756954505755697488780766429334744060709383070222116425448360715947080991630,309513381057846725931237377)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_11_155 : verifiedRows 11 w_11_155 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_0 : List WitnessRow := [
  ((-12,1),2756954505650385605323118690683045425077856787975017681469111231428868277784,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_0 : verifiedRows 12 w_12_0 = true := by
  decide +kernel

private def w_12_1 : List WitnessRow := [
  ((-12,5),2756954505650385605323118690683045425077857426869682846677180603718499403480,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_1 : verifiedRows 12 w_12_1 = true := by
  decide +kernel

private def w_12_2 : List WitnessRow := [
  ((-12,7),2756954505650385605323118690683045425077856782826425058002816027801468372824,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_2 : verifiedRows 12 w_12_2 = true := by
  decide +kernel

private def w_12_3 : List WitnessRow := [
  ((-12,11),2756954505650385605323118690683045425077856782825245132384517567758001878616,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_3 : verifiedRows 12 w_12_3 = true := by
  decide +kernel

private def w_12_4 : List WitnessRow := [
  ((-11,-1),2756954505650385605323118690683090037457351898173168187098746891383146120728,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_4 : verifiedRows 12 w_12_4 = true := by
  decide +kernel

private def w_12_5 : List WitnessRow := [
  ((-11,0),2756954505650385605323118690683090037455960038253803013424456129264557606360,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_5 : verifiedRows 12 w_12_5 = true := by
  decide +kernel

private def w_12_6 : List WitnessRow := [
  ((-11,1),2756954505650385605323118690683045441495255275111440125773391316813818459611,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_6 : verifiedRows 12 w_12_6 = true := by
  decide +kernel

private def w_12_7 : List WitnessRow := [
  ((-11,2),2756954505650385605323118690683045430521045090903459595960137351452900042263,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_7 : verifiedRows 12 w_12_7 = true := by
  decide +kernel

private def w_12_8 : List WitnessRow := [
  ((-11,3),2756954505650385605323118690683045773526980060204661381128410634323037877847,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_8 : verifiedRows 12 w_12_8 = true := by
  decide +kernel

private def w_12_9 : List WitnessRow := [
  ((-11,4),2756954505650385605323118690683045773525712490734072180391136772769384859160,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_9 : verifiedRows 12 w_12_9 = true := by
  decide +kernel

private def w_12_10 : List WitnessRow := [
  ((-11,5),2756954505650385605323118690683045430606115687623774280891526247249832936919,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_10 : verifiedRows 12 w_12_10 = true := by
  decide +kernel

private def w_12_11 : List WitnessRow := [
  ((-11,6),2756954505650385605323118690683045446861224073820710086800359110476202866136,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_11 : verifiedRows 12 w_12_11 = true := by
  decide +kernel

private def w_12_12 : List WitnessRow := [
  ((-11,7),2756954505650385605323118690683045425076527554748935778563712480877240743383,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_12 : verifiedRows 12 w_12_12 = true := by
  decide +kernel

private def w_12_13 : List WitnessRow := [
  ((-11,8),2756954505650385605323118690683045425077836982199564723187084345731836638679,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_13 : verifiedRows 12 w_12_13 = true := by
  decide +kernel

private def w_12_14 : List WitnessRow := [
  ((-11,9),2756954505650385605323118690683045425162927039813979159295595018143995364887,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_14 : verifiedRows 12 w_12_14 = true := by
  decide +kernel

private def w_12_15 : List WitnessRow := [
  ((-11,10),2756954505650385605323118690683045425162906595307229841015496615132485494231,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_15 : verifiedRows 12 w_12_15 = true := by
  simp only [verifiedRows, w_12_15, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 26, 25, 24, 31] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_16 : List WitnessRow := [
  ((-11,11),2756954505650385605323118690683045441496460207350125591360348120666930509271,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_16 : verifiedRows 12 w_12_16 = true := by
  decide +kernel

private def w_12_17 : List WitnessRow := [
  ((-10,-1),2756954505650385605323119065284250397157621495857482468732255423456080147928,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_17 : verifiedRows 12 w_12_17 = true := by
  decide +kernel

private def w_12_18 : List WitnessRow := [
  ((-10,1),2756954505650385605323118690774412269526243856447830006440970407030789072278,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_18 : verifiedRows 12 w_12_18 = true := by
  decide +kernel

private def w_12_19 : List WitnessRow := [
  ((-10,3),2756954505650385605323118719914505065408580118653250748690643323125686166936,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_19 : verifiedRows 12 w_12_19 = true := by
  decide +kernel

private def w_12_20 : List WitnessRow := [
  ((-10,5),2756954505650385605323118690957076650133302130581803881118738592573340870043,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_20 : verifiedRows 12 w_12_20 = true := by
  simp only [verifiedRows, w_12_20, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [27, 22, 28, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_21 : List WitnessRow := [
  ((-10,7),2756954505650385605323118696530478873643742684403703732111076454309620966809,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_21 : verifiedRows 12 w_12_21 = true := by
  decide +kernel

private def w_12_22 : List WitnessRow := [
  ((-10,9),2756954505650385605323118690684472667327373770221859335832667703322013689303,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_22 : verifiedRows 12 w_12_22 = true := by
  decide +kernel

private def w_12_23 : List WitnessRow := [
  ((-10,11),2756954505650385605323118690774411932136298163334444016748931475696254805399,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_23 : verifiedRows 12 w_12_23 = true := by
  decide +kernel

private def w_12_24 : List WitnessRow := [
  ((-9,-2),2756954505650385605324651191978574005568507513574124577194487043537435211224,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_24 : verifiedRows 12 w_12_24 = true := by
  decide +kernel

private def w_12_25 : List WitnessRow := [
  ((-9,-1),2756954505650385605335378649072599474118152619764277898324867173218938349080,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_25 : verifiedRows 12 w_12_25 = true := by
  simp only [verifiedRows, w_12_25, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [24, 22, 23, 32, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_26 : List WitnessRow := [
  ((-9,1),2756954505650385605323118684744268113119611220464175596525863855818330957147,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_26 : verifiedRows 12 w_12_26 = true := by
  decide +kernel

private def w_12_27 : List WitnessRow := [
  ((-9,2),2756954505650385605323166581078780519953205111228916426284154818509579572565,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_27 : verifiedRows 12 w_12_27 = true := by
  simp only [verifiedRows, w_12_27, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 25, 23, 22, 27, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_28 : List WitnessRow := [
  ((-9,4),2756954505650385605323118684744245474899375296162444687630835547305374471573,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_28 : verifiedRows 12 w_12_28 = true := by
  decide +kernel

private def w_12_29 : List WitnessRow := [
  ((-9,5),2756954505650385605323118690591678912488496722842372035874708551429527000597,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_29 : verifiedRows 12 w_12_29 = true := by
  decide +kernel

private def w_12_30 : List WitnessRow := [
  ((-9,7),2756954505650385605323119439245893343036136565213317724720139726456452638038,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_30 : verifiedRows 12 w_12_30 = true := by
  simp only [verifiedRows, w_12_30, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 23, 26, 24, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_31 : List WitnessRow := [
  ((-9,8),2756954505650385605323119819052225695110231985435085288842257645035287303897,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_31 : verifiedRows 12 w_12_31 = true := by
  decide +kernel

private def w_12_32 : List WitnessRow := [
  ((-9,10),2756954505650385605323119830567237779204425734033977753158625471715459028310,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_32 : verifiedRows 12 w_12_32 = true := by
  decide +kernel

private def w_12_33 : List WitnessRow := [
  ((-8,-3),2756954505650385611600268310800693244846702308138278241680116423061026207384,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_33 : verifiedRows 12 w_12_33 = true := by
  decide +kernel

private def w_12_34 : List WitnessRow := [
  ((-8,-1),2756954505650385617878880847103759653307510169197191071390126117668480443734,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_34 : verifiedRows 12 w_12_34 = true := by
  simp only [verifiedRows, w_12_34, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 25, 24, 30, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_35 : List WitnessRow := [
  ((-8,1),2756954505650385605618866004835460342046577736943376478079767921245788915220,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_35 : verifiedRows 12 w_12_35 = true := by
  simp only [verifiedRows, w_12_35, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 24, 21, 23, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_36 : List WitnessRow := [
  ((-8,3),2756954505650385605522391773154172844537428186342723716414268361499182449940,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_36 : verifiedRows 12 w_12_36 = true := by
  simp only [verifiedRows, w_12_36, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 24, 21, 26, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_37 : List WitnessRow := [
  ((-8,5),2756954505650385605716945731050096572965296230450971554198493890075222693206,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_37 : verifiedRows 12 w_12_37 = true := by
  simp only [verifiedRows, w_12_37, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 21, 20, 25, 24, 23, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_38 : List WitnessRow := [
  ((-8,7),2756954505650385605421221982150059678554550657478162915441652056833282635220,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_38 : verifiedRows 12 w_12_38 = true := by
  decide +kernel

private def w_12_39 : List WitnessRow := [
  ((-8,9),2756954505650385605326231583849671249719808354132264829405898937728526538134,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_39 : verifiedRows 12 w_12_39 = true := by
  decide +kernel

private def w_12_40 : List WitnessRow := [
  ((-7,-5),2756954505650385605324651560459696623810813064262702526690847401681000433176,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_40 : verifiedRows 12 w_12_40 = true := by
  decide +kernel

private def w_12_41 : List WitnessRow := [
  ((-7,-4),2756954505650386408795205437114068221006364938521214856300272618884239824536,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_41 : verifiedRows 12 w_12_41 = true := by
  decide +kernel

private def w_12_42 : List WitnessRow := [
  ((-7,-3),2756954505650411316722612823119698653916024903422566222173287723116943214231,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_42 : verifiedRows 12 w_12_42 = true := by
  decide +kernel

private def w_12_43 : List WitnessRow := [
  ((-7,-2),2756954505650411316232262128927663569316646058758284572226589589034293880215,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_43 : verifiedRows 12 w_12_43 = true := by
  decide +kernel

private def w_12_44 : List WitnessRow := [
  ((-7,-1),2756954505650386816705721410164907340969213719805657122784712017195316893079,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_44 : verifiedRows 12 w_12_44 = true := by
  simp only [verifiedRows, w_12_44, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [23, 22, 21, 20, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_45 : List WitnessRow := [
  ((-7,0),2756954505650385605223530051532330458142947938715169214772878407675313993044,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_45 : verifiedRows 12 w_12_45 = true := by
  simp only [verifiedRows, w_12_45, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 19, 24, 23, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_46 : List WitnessRow := [
  ((-7,1),2756954505650387613994165826391097526155948020796096884220510916706904913107,316738601776636192152944640)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_46 : verifiedRows 12 w_12_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_47 : List WitnessRow := [
  ((-7,2),2756954505650388015630596819915421026116541623377676191001663121294363542739,7253573437055691317576449)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_47 : verifiedRows 12 w_12_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_48 : List WitnessRow := [
  ((-7,3),2756954505650385605223530454908209619801341740013554780359098561433856455891,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_48 : verifiedRows 12 w_12_48 = true := by
  simp only [verifiedRows, w_12_48, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 21, 25, 23, 24, 29] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_49 : List WitnessRow := [
  ((-7,4),2756954505650385605323120175385953290132725841786201012000464076698553500883,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_49 : verifiedRows 12 w_12_49 = true := by
  simp only [verifiedRows, w_12_49, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 22, 21, 25, 24, 28] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_50 : List WitnessRow := [
  ((-7,5),2756954505650386810437791076922182848285655938973902309388426598135001593043,8486092641776545510392320)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_50 : verifiedRows 12 w_12_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_51 : List WitnessRow := [
  ((-7,6),2756954505650386007057630129666332004635195480717916964180462716794965144787,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_51 : verifiedRows 12 w_12_51 = true := by
  simp only [verifiedRows, w_12_51, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 27, 21, 22, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_52 : List WitnessRow := [
  ((-7,7),2756954505650385611704406171575613790721800072331104811360962973440780625171,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_52 : verifiedRows 12 w_12_52 = true := by
  simp only [verifiedRows, w_12_52, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 20, 22, 23, 24, 28, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_53 : List WitnessRow := [
  ((-7,8),2756954505650385605321562992247941962084799182987021725157452042866262894035,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_53 : verifiedRows 12 w_12_53 = true := by
  simp only [verifiedRows, w_12_53, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 23, 22, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_54 : List WitnessRow := [
  ((-7,9),2756954505650385624152962892024946639605858989674438673419715115087333242196,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_54 : verifiedRows 12 w_12_54 = true := by
  simp only [verifiedRows, w_12_54, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 21, 19, 22, 23, 24, 29, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_55 : List WitnessRow := [
  ((-6,-5),2756954505650386810528160815125705989152401732312062284269164993727365740125,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_55 : verifiedRows 12 w_12_55 = true := by
  decide +kernel

private def w_12_56 : List WitnessRow := [
  ((-6,-1),2756954505650385605229612505661166057609812690290314294748095043896204936469,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_56 : verifiedRows 12 w_12_56 = true := by
  simp only [verifiedRows, w_12_56, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 20, 19, 23, 24, 22, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_57 : List WitnessRow := [
  ((-6,1),2756954505650411309955088937985596534596137658845599993631301092531677770899,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_57 : verifiedRows 12 w_12_57 = true := by
  simp only [verifiedRows, w_12_57, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 18, 20, 24, 23, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_58 : List WitnessRow := [
  ((-6,5),2756954505650437020963796707776907595682483842769047139194849147977383904467,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_58 : verifiedRows 12 w_12_58 = true := by
  simp only [verifiedRows, w_12_58, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 24, 23, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_59 : List WitnessRow := [
  ((-6,7),2756954505650385617777685245982203072674449059095262411811836832120509637843,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_59 : verifiedRows 12 w_12_59 = true := by
  simp only [verifiedRows, w_12_59, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 18, 26, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_60 : List WitnessRow := [
  ((-5,-5),2756954505655323324102068272285608290711409990865793227649437441099266889239,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_60 : verifiedRows 12 w_12_60 = true := by
  decide +kernel

private def w_12_61 : List WitnessRow := [
  ((-5,-4),2756954505755697501537283268804112312894621156408420078476956203762029262230,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_61 : verifiedRows 12 w_12_61 = true := by
  decide +kernel

private def w_12_62 : List WitnessRow := [
  ((-5,-3),2756954505755698298723122307466162651914771121233242929058833966498674480469,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_62 : verifiedRows 12 w_12_62 = true := by
  decide +kernel

private def w_12_63 : List WitnessRow := [
  ((-5,-2),2756954505652056412776343760562833290875921396825934162423765961443086775573,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_63 : verifiedRows 12 w_12_63 = true := by
  simp only [verifiedRows, w_12_63, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [21, 20, 19, 25, 24, 22, 23, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_64 : List WitnessRow := [
  ((-5,-1),2756954505650385611894435624671634015211087944438162796160000351041255191828,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_64 : verifiedRows 12 w_12_64 = true := by
  simp only [verifiedRows, w_12_64, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 19, 23, 24, 27, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_65 : List WitnessRow := [
  ((-5,0),2756954505653676614336568489224872640674469536016538537336580324632799036563,1547505329337215602653134855)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_65 : verifiedRows 12 w_12_65 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_66 : List WitnessRow := [
  ((-5,1),2756954505653676614436180325329507365224357955568785926900604414617262072914,928455103395131091429949440)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_66 : verifiedRows 12 w_12_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_67 : List WitnessRow := [
  ((-5,2),2756954505650386810531201480877066269302109384372759385299249542756221654225,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_67 : verifiedRows 12 w_12_67 = true := by
  simp only [verifiedRows, w_12_67, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 19, 18, 20, 22, 21, 24, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_68 : List WitnessRow := [
  ((-5,3),2756954505650385605320005797420704072297495687164044530493296793441469273235,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_68 : verifiedRows 12 w_12_68 = true := by
  simp only [verifiedRows, w_12_68, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 18, 17, 20, 22, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_69 : List WitnessRow := [
  ((-5,4),2756954505661903766872251097585562723586880951276792431686533558908033242258,6063518564849053696262145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_69 : verifiedRows 12 w_12_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_70 : List WitnessRow := [
  ((-5,5),2756954505653676206424591855725026679064687816940344139954397352786045506769,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_70 : verifiedRows 12 w_12_70 = true := by
  simp only [verifiedRows, w_12_70, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 19, 18, 20, 23, 21, 24, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_71 : List WitnessRow := [
  ((-5,6),2756954505650412923369435407246659903199423443724899884845251149625908077651,6072963297533317993267456)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_71 : verifiedRows 12 w_12_71 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_72 : List WitnessRow := [
  ((-5,7),2756954505650385611696742957638384289946322221366939792530646359853790991505,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_72 : verifiedRows 12 w_12_72 = true := by
  simp only [verifiedRows, w_12_72, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 18, 20, 19, 21, 24, 22, 26, 25, 23] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_73 : List WitnessRow := [
  ((-5,8),2756954505650411309955112508808521942961749053080737533689555266159386104918,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_73 : verifiedRows 12 w_12_73 = true := by
  simp only [verifiedRows, w_12_73, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [22, 17, 18, 19, 23, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_74 : List WitnessRow := [
  ((-4,-3),2756954505755723607807240558185538988160403289564071820453513156754781586708,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_74 : verifiedRows 12 w_12_74 = true := by
  simp only [verifiedRows, w_12_74, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [20, 19, 22, 21, 26, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_75 : List WitnessRow := [
  ((-4,-1),2756954505658664543652346208173148896906854170861967452938863938539511944660,315529657438505755385790721)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_75 : verifiedRows 12 w_12_75 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_76 : List WitnessRow := [
  ((-4,1),2756954505658638443755989228265609432949893269966755011618484495216670225552,310712825108018175898877952)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_76 : verifiedRows 12 w_12_76 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_77 : List WitnessRow := [
  ((-4,3),2756954505653703524178224752824442349709934358731875384471199255404759557137,310712825108017080698929153)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_77 : verifiedRows 12 w_12_77 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_78 : List WitnessRow := [
  ((-4,5),2756954505652030714321837205258938070204990167236375445800903413926608831633,4845166530511796760019200)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_78 : verifiedRows 12 w_12_78 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_79 : List WitnessRow := [
  ((-4,7),2756954505650514982568858374448136371531886854310907215479033210097136378900,4840462610773000841069056)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_79 : verifiedRows 12 w_12_79 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_80 : List WitnessRow := [
  ((-3,-2),2756954505650411322409655153850975909257715002593681232514616773260775609490,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_80 : verifiedRows 12 w_12_80 = true := by
  simp only [verifiedRows, w_12_80, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 21, 17, 20, 25, 19, 22, 27, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_81 : List WitnessRow := [
  ((-3,-1),2756954505652030714225313557100106594155298925730332759010091459307216114833,928455103324194999269064961)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_81 : verifiedRows 12 w_12_81 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_82 : List WitnessRow := [
  ((-3,1),2756954505650436619230841323281193299925255963082921170321708616182157603920,310717547474219570567380992)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_82 : verifiedRows 12 w_12_82 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_83 : List WitnessRow := [
  ((-3,2),2756954505650462336415458606329482348952373001620859501972753144360470639567,310717547474220670095720449)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_83 : verifiedRows 12 w_12_83 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_84 : List WitnessRow := [
  ((-3,4),2756954505652030701867246336325724679076193145402218236653577346756537811984,3645666925619795330138368)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_84 : verifiedRows 12 w_12_84 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_85 : List WitnessRow := [
  ((-3,5),2756954505650514166640695388377514698470046840208235430871368777626124354512,310717547474219574895902722)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_85 : verifiedRows 12 w_12_85 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_86 : List WitnessRow := [
  ((-3,7),2756954505650411718164417613983210941274611965294681248229300434931375998035,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_86 : verifiedRows 12 w_12_86 = true := by
  simp only [verifiedRows, w_12_86, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [19, 17, 16, 15, 18, 24, 25] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_12_87 : List WitnessRow := [
  ((-2,-1),2756954505650385209767580995960450734019405796741606627801464238021714179087,1237940131592002666726686977)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_87 : verifiedRows 12 w_12_87 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_88 : List WitnessRow := [
  ((-2,1),2756954505650411310443929935695503654861706086767332179308477560601095762961,310726992206903834881097728)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_88 : verifiedRows 12 w_12_88 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_89 : List WitnessRow := [
  ((-2,3),2756954505650386804148356793188359474573272777248204315462532523691056096207,4835721725768838896746752)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_89 : verifiedRows 12 w_12_89 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_90 : List WitnessRow := [
  ((-2,5),2756954505650385630428435929798566141085701637081257003707659997880742634574,1237940094769730986933551616)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_90 : verifiedRows 12 w_12_90 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_91 : List WitnessRow := [
  ((-2,7),2756954505650387218929026377557616517343654437746643792144937085428450259855,619003076352186516865286912)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_91 : verifiedRows 12 w_12_91 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_92 : List WitnessRow := [
  ((-1,-1),2756954505650488443077783779422996801248545771592369950183428664641711825872,1856910188127899476618706945)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_92 : verifiedRows 12 w_12_92 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_93 : List WitnessRow := [
  ((-1,0),2756954505652082927646390636169467409244271745729272709240048037110431953805,309546400585903849106046977)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_93 : verifiedRows 12 w_12_93 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_94 : List WitnessRow := [
  ((-1,1),2756954505653703524271706969125224765994336066206218879766109961655409763213,309541678219422078955749376)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_94 : verifiedRows 12 w_12_94 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_95 : List WitnessRow := [
  ((-1,2),2756954505650385197409584844999157780855574104310440266798140138335254401870,7253573364715522757820672)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_95 : verifiedRows 12 w_12_95 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_96 : List WitnessRow := [
  ((-1,3),2756954505650386408692504658747479667435806681059320021276759874362240725901,4835721725487363936813057)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_96 : verifiedRows 12 w_12_96 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_97 : List WitnessRow := [
  ((-1,4),2756954505650437824431310274823755640180474466064555226091711568495161181006,1227815286390536997502977)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_97 : verifiedRows 12 w_12_97 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_98 : List WitnessRow := [
  ((-1,5),2756954505650540674743196695103869264578464623038330576477207726754861732815,618988927771538480460529665)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_98 : verifiedRows 12 w_12_98 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_99 : List WitnessRow := [
  ((-1,6),2756954505650386000683980040711555162197333383764629797745991961405002699598,1237260019074801311219713)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_99 : verifiedRows 12 w_12_99 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_100 : List WitnessRow := [
  ((0,1),2756954505653676206429166882083231893392832893393733282935695873473854624719,14507128282120723317719040)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_100 : verifiedRows 12 w_12_100 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_101 : List WitnessRow := [
  ((0,5),2756954505650412113422553872467998801156826703843296275850868729461779780429,14507202069097018156187650)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_101 : verifiedRows 12 w_12_101 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_102 : List WitnessRow := [
  ((1,1),2756954505650411328985594613093845052106007846258236883784261302014848066381,1856910151234411329182826496)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_102 : verifiedRows 12 w_12_102 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_103 : List WitnessRow := [
  ((1,2),2756954505650385624054787729656271942533794044104178776245636129850692543375,1237940094697673392895557888)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_103 : verifiedRows 12 w_12_103 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_104 : List WitnessRow := [
  ((1,3),2756954505650462757277046908489381192068238382030358452479604668545705239439,4835721941375381112094976)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_104 : verifiedRows 12 w_12_104 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_105 : List WitnessRow := [
  ((1,4),2756954505650569593449018870035369544259119834018404821778011993545819878285,2436759552749239864918272)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_105 : verifiedRows 12 w_12_105 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_106 : List WitnessRow := [
  ((1,5),2756954505650385598944849783207606329167766029423338660707673236347633066829,309513362611101552676438272)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_106 : verifiedRows 12 w_12_106 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_107 : List WitnessRow := [
  ((2,3),2756954505650385599142515897770450423511769038442466936194432265787801658254,4835721725768843208556545)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_107 : verifiedRows 12 w_12_107 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_108 : List WitnessRow := [
  ((2,5),2756954505650411316426817220856087811842692232005793216914770856443158266893,28352789757583513747458)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_108 : verifiedRows 12 w_12_108 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_12_109 : List WitnessRow := [
  ((3,4),2756954505653677417805589869975857783424536263954693426615733195253598442381,18907913519981532413953)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_12_109 : verifiedRows 12 w_12_109 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_0 : List WitnessRow := [
  ((-11,0),2756954505650385605323118690683045425247998610250923316152888469464838931992,0),
  ((-11,1),2756954505650385605323118690683045425077856782823949163757146645474388051481,0),
  ((-11,2),2756954505650385605323118690683045425077877552093106990705063754574003013146,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_0 : verifiedRows 13 w_13_0 = true := by
  decide +kernel

private def w_13_1 : List WitnessRow := [
  ((-11,3),2756954505650385605323118690683045425077857102271900421348200714629311465112,0),
  ((-11,4),2756954505650385605323118690683045425079186036172746386503357154530605237849,0),
  ((-11,5),2756954505650385605323118690683045425077858075830037276777353519196496303640,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_1 : verifiedRows 13 w_13_1 = true := by
  simp only [verifiedRows, w_13_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 26, 25, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 24, 27, 28, 30] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 29, 27, 28, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_2 : List WitnessRow := [
  ((-11,6),2756954505650385605323118690683045425077877547022485549284310786219448575640,0),
  ((-11,7),2756954505650385605323118690683045425077856803106359371950124971701526717976,0),
  ((-11,8),2756954505650385605323118690683045425079186005749151031271279633011034932760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_2 : verifiedRows 13 w_13_2 = true := by
  simp only [verifiedRows, w_13_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 26, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 30, 28, 26, 25, 29] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 28, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_3 : List WitnessRow := [
  ((-11,9),2756954505650385605323118690683045425077856798036994613562792357983454860824,0),
  ((-11,10),2756954505650385605323118690683045425077857426870978210690572999036774745624,0),
  ((-11,11),2756954505650385605323118690683045425077856787894551564670081997583169193496,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_3 : verifiedRows 13 w_13_3 = true := by
  simp only [verifiedRows, w_13_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 27, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 29, 27, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 29, 28, 26, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_4 : List WitnessRow := [
  ((-11,12),2756954505650385605323118690683045425077919090387489526453799076139891013144,0),
  ((-10,-1),2756954505650385605323118690683067725908125905179802102409345473574038767128,0),
  ((-10,0),2756954505650385605323118690683067725906796677102293796111825143273999926744,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_4 : verifiedRows 13 w_13_4 = true := by
  simp only [verifiedRows, w_13_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 27, 25, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 26, 28, 27, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 27, 26, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_5 : List WitnessRow := [
  ((-10,1),2756954505650385605323118690683045430691227828190706643361345680965420287448,0),
  ((-10,2),2756954505650385605323118690683045441410101925998954381520701081151839499864,0),
  ((-10,3),2756954505650385605323118690683045773613379550342802083803617745305245677149,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_5 : verifiedRows 13 w_13_5 = true := by
  simp only [verifiedRows, w_13_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 25, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 23, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [29, 25, 23, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_6 : List WitnessRow := [
  ((-10,4),2756954505650385605323118690683047864305603911881330012346279938183602738712,0),
  ((-10,5),2756954505650385605323118690683045441665313706340765725093286140780406998487,0),
  ((-10,6),2756954505650385605323118690683045435966871765167284856705726018337212560923,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_6 : verifiedRows 13 w_13_6 = true := by
  simp only [verifiedRows, w_13_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 23, 27, 31] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 24, 27, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [27, 24, 23, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_7 : List WitnessRow := [
  ((-10,7),2756954505650385605323118690683045435965604505003441195366312612401411630551,0),
  ((-10,8),2756954505650385605323118690683045430522353874466752857112509450357240591895,0),
  ((-10,9),2756954505650385605323118690683045425162927050034372536258812131389961250327,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_7 : verifiedRows 13 w_13_7 = true := by
  decide +kernel

private def w_13_8 : List WitnessRow := [
  ((-10,10),2756954505650385605323118690683045425162906925051166481114126948547998619096,0),
  ((-10,11),2756954505650385605323118690683045441667930619202538978135318601549795411415,0),
  ((-9,-2),2756954505650385605323118708221065073644206717639083952398531191045064066584,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_8 : verifiedRows 13 w_13_8 = true := by
  simp only [verifiedRows, w_13_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 25, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 28, 27, 25, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 26, 25, 31, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_9 : List WitnessRow := [
  ((-9,-1),2756954505650385605323119064827464249588322681827452945309093815865125729820,0),
  ((-9,0),2756954505650385605323118702377958666117131586711446412590280545190100432344,0),
  ((-9,1),2756954505650385605323118690865733826726248135826714955365101043178675205590,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_9 : verifiedRows 13 w_13_9 = true := by
  simp only [verifiedRows, w_13_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [28, 24, 23, 25, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 22, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 27, 26, 24, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_10 : List WitnessRow := [
  ((-9,2),2756954505650385605323118691048420480434549652826425598294923679770414511511,0),
  ((-9,3),2756954505650385605323118696529051620422735931314198108870833163617016047063,0),
  ((-9,4),2756954505650385605323118690957076982331262847692545586153018255923048179158,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_10 : verifiedRows 13 w_13_10 = true := by
  simp only [verifiedRows, w_13_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 22, 25, 24, 28, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 22, 30, 25, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 25, 27, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_11 : List WitnessRow := [
  ((-9,5),2756954505650385605323118690957098929012658272642308229789626313946416375190,0),
  ((-9,6),2756954505650385605323118690775816171123661323993396059299376026041697805718,0),
  ((-9,7),2756954505650385605323118708222491966849106615287338291896542067707529225688,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_11 : verifiedRows 13 w_13_11 = true := by
  simp only [verifiedRows, w_13_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 27, 24, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 26, 23, 24, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 22, 25, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_12 : List WitnessRow := [
  ((-9,8),2756954505650385605323118691231130834291205108314175852374121225125491213718,0),
  ((-9,9),2756954505650385605323118690685900611831947888349305835230990486764716123546,0),
  ((-9,10),2756954505650385605323118690684475122888674840595615164117251731695620945367,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_12 : verifiedRows 13 w_13_12 = true := by
  simp only [verifiedRows, w_13_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 24, 28, 23, 25, 30] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [26, 22, 23, 27, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 25, 22, 24, 26, 31] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_13 : List WitnessRow := [
  ((-9,11),2756954505650385605323118690774411578165625057371706365589037260813004019097,0),
  ((-8,-3),2756954505650385605323119064827464930238168334126322604353244663348216301080,0),
  ((-8,-2),2756954505650385605324651197915991674158542763856844062882324312312302900768,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_13 : verifiedRows 13 w_13_13 = true := by
  simp only [verifiedRows, w_13_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 22, 24, 23, 26, 28, 31] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 28, 26, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [32, 24, 25, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_14 : List WitnessRow := [
  ((-8,-1),2756954505650385605327716183058855880869935902209638768696007911223349310999,0),
  ((-8,0),2756954505650385605323118690590274314075184136334005988340650603806367520087,0),
  ((-8,1),2756954505650385605323119438879090326754959275531628400083202694344986687000,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_14 : verifiedRows 13 w_13_14 = true := by
  simp only [verifiedRows, w_13_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 24, 22, 25, 27, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 21, 25, 22, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 21, 26, 27, 22] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_15 : List WitnessRow := [
  ((-8,2),2756954505650385605323190543953825944484867167518387132853138238625809790293,0),
  ((-8,3),2756954505650385605323142659218575746231249750587304490146264475268940649941,0),
  ((-8,4),2756954505650385605323119438879089989107100499656724932438719539951834854806,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_15 : verifiedRows 13 w_13_15 = true := by
  simp only [verifiedRows, w_13_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 23, 24, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 23, 22, 24, 25, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 26, 21, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_16 : List WitnessRow := [
  ((-8,5),2756954505650385605323119064828869169830309463595855325424607478270729475608,0),
  ((-8,6),2756954505650385605323166581075970626228393424445121712360585906357705991510,0),
  ((-8,7),2756954505650385605323166581168698180831476110559802538571224422663257965909,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_16 : verifiedRows 13 w_13_16 = true := by
  simp only [verifiedRows, w_13_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 21, 22, 23, 29, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 21, 23, 24, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 28, 23, 22, 24, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_17 : List WitnessRow := [
  ((-8,8),2756954505650385605323118714068587718980629344361551694855091181431331313237,0),
  ((-8,9),2756954505650385605323118696527602072325113807647974801183604969544574129497,0),
  ((-8,10),2756954505650385605323119064826014679371037610362006177280398143225662363093,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_17 : verifiedRows 13 w_13_17 = true := by
  simp only [verifiedRows, w_13_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 25, 22, 28, 23, 29, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 21, 24, 23, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 23, 25, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_18 : List WitnessRow := [
  ((-7,-4),2756954505650385605323142635925893755337796385703028772490813814267181106712,0),
  ((-7,-3),2756954505650385605421198399726487319607620254355876064110505637085716776537,0),
  ((-7,-2),2756954505650385630431621033575977351830429294910204598242769846666330211799,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_18 : verifiedRows 13 w_13_18 = true := by
  simp only [verifiedRows, w_13_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 24, 23, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 24, 26, 22, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_19 : List WitnessRow := [
  ((-7,-1),2756954505650385605519326010305355199937947597081657999997022618182837962135,0),
  ((-7,0),2756954505650385605324772052317951718825525483109120590042468174773196789077,0),
  ((-7,1),2756954505650385605324650835551984713734697481033384406692590061566758569300,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_19 : verifiedRows 13 w_13_19 = true := by
  simp only [verifiedRows, w_13_19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 22, 24, 21, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 25, 22, 20, 23, 24, 27, 29] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 21, 22, 29, 23, 25, 24, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_20 : List WitnessRow := [
  ((-7,2),2756954505650385605617357454451763309683135485967537917314639396159111382741,0),
  ((-7,3),2756954505650385605326183675825954962669521252598418203519110471359012095253,0),
  ((-7,4),2756954505650385605329248304549501320154940285095752853690027591183823361365,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_20 : verifiedRows 13 w_13_20 = true := by
  simp only [verifiedRows, w_13_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 27, 20, 23, 22, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 20, 24, 22, 26, 23] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 24, 23, 25, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_21 : List WitnessRow := [
  ((-7,5),2756954505650385605323118316535748764274583917796197066282387117292030874965,0),
  ((-7,6),2756954505650385605421198036914369534125419876961174469467379398867572057429,0),
  ((-7,7),2756954505650385605323142636199858056118962569810665520945766225269513086422,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_21 : verifiedRows 13 w_13_21 = true := by
  simp only [verifiedRows, w_13_21, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 20, 22, 23, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 22, 23, 20, 24, 28, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 25, 21, 24, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_22 : List WitnessRow := [
  ((-7,8),2756954505650385605323142630082741009941796837931061845056033129860764882196,0),
  ((-7,9),2756954505650385605323143015919151302031314565572608963326888852353029866964,0),
  ((-7,10),2756954505650385605324652308661450537866709621901206914333321256530026268054,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_22 : verifiedRows 13 w_13_22 = true := by
  simp only [verifiedRows, w_13_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 21, 22, 23, 24, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 23, 24, 21, 26, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 24, 20, 26, 27, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_23 : List WitnessRow := [
  ((-6,-5),2756954505650385605324651186589287420252340438519732589956879087839853250072,0),
  ((-6,-4),2756954505650385617881920016376012274403803984206240669381080869498201142937,0),
  ((-6,-3),2756954505650386810624707648449571086351003303189871331055766884621261571801,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_23 : verifiedRows 13 w_13_23 = true := by
  simp only [verifiedRows, w_13_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 26, 25, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 26, 23, 24, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 27, 24, 23, 22, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_24 : List WitnessRow := [
  ((-6,-2),2756954505650386007154152654935187102942695036715919174063544129139988850070,0),
  ((-6,-1),2756954505650385611696768013257101930895317302163261535325959079902287058325,0),
  ((-6,0),2756954505650385605321561869908904437989848678623448013395519446734975350228,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_24 : verifiedRows 13 w_13_24 = true := by
  simp only [verifiedRows, w_13_24, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 21, 23, 24, 27, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 22, 23, 20, 24, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 23, 19, 21, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_25 : List WitnessRow := [
  ((-6,1),2756954505650385611601728970336171989346264437621298623852732190182654424275,0),
  ((-6,2),2756954505650385611598665476106171050113828099323439203144153798488519689428,0),
  ((-6,3),2756954505650385605321561887444047289911156154346059915816606767471293187411,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_25 : verifiedRows 13 w_13_25 = true := by
  simp only [verifiedRows, w_13_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 21, 20, 22, 24, 25, 23] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 19, 21, 22, 23, 25, 28, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 21, 20, 26, 22, 23, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_26 : List WitnessRow := [
  ((-6,4),2756954505650385605323094745254631532254805078294172314336475226012848305429,0),
  ((-6,5),2756954505650385611598711495595717710076132955223990754509647946118608274645,0),
  ((-6,6),2756954505650385617880386772456368469496164841417886093311600603817883813079,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_26 : verifiedRows 13 w_13_26 = true := by
  simp only [verifiedRows, w_13_26, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 20, 19, 22, 24, 26, 23] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 19, 20, 27, 22, 24, 23, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 19, 20, 24, 22, 21, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_27 : List WitnessRow := [
  ((-6,7),2756954505650385605430392998459010577173348625073985437385136796584972731603,7286611555127655625982208)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_27 : verifiedRows 13 w_13_27 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_28 : List WitnessRow := [
  ((-6,8),2756954505650385605323094365449771372194329428676988687080203525740223608021,0),
  ((-6,9),2756954505650385605421174828443942496624703560269186322672443308051195049171,0),
  ((-5,-5),2756954505650385617877321787585997400658015920011290596125840775344839296536,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_28 : verifiedRows 13 w_13_28 = true := by
  simp only [verifiedRows, w_13_28, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 19, 20, 23, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 20, 21, 22, 24, 23, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 23, 26, 25, 29, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_29 : List WitnessRow := [
  ((-5,-4),2756954505650437027339002476982112831039242848408730710096581663886275085783,0),
  ((-5,-3),2756954505650411328786418083358320345492064110574256530633536872686221616537,0),
  ((-5,-2),2756954505650437033617612014193857528264829217749168957048401094549050324374,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_29 : verifiedRows 13 w_13_29 = true := by
  simp only [verifiedRows, w_13_29, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [23, 24, 22, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [25, 22, 23, 21, 28, 24, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 23, 20, 21, 24, 25, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_30 : List WitnessRow := [
  ((-5,-1),2756954505650385605321657650878782016049075475343362127892616629128467924245,0),
  ((-5,0),2756954505650386025790902383139009864284146810132163298986293786781012014611,0),
  ((-5,1),2756954505650386006957993214199354284933486977422155881014811397718708675858,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_30 : verifiedRows 13 w_13_30 = true := by
  simp only [verifiedRows, w_13_30, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [21, 20, 19, 24, 23, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 24, 21, 18, 25, 22, 23, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [18, 20, 22, 19, 21, 24, 27, 23, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_31 : List WitnessRow := [
  ((-5,2),2756954505650386829652268058781472628251602930921775063970009743224461935827,0),
  ((-5,3),2756954505650385617777757461793901672619739443491434320835969272677571044562,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_31 : verifiedRows 13 w_13_31 = true := by
  simp only [verifiedRows, w_13_31, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 20, 18, 24, 27, 21, 22] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [18, 19, 21, 20, 24, 23, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_32 : List WitnessRow := [
  ((-5,4),2756954505650386829261385178383908127094900923493490913508281362793192301780,6063518708123115376869377)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_32 : verifiedRows 13 w_13_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_33 : List WitnessRow := [
  ((-5,5),2756954505650388015630548537930106721611045254457167276033193318454934725914,1547486439871285223533577472)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_33 : verifiedRows 13 w_13_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_34 : List WitnessRow := [
  ((-5,6),2756954505650387613997206872504010793812356653811430071445284627644658300051,620207279662047513232343296)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_34 : verifiedRows 13 w_13_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_35 : List WitnessRow := [
  ((-5,7),2756954505650385605421198405112874813313089700902309949105629430303150388370,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_35 : verifiedRows 13 w_13_35 = true := by
  simp only [verifiedRows, w_13_35, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 25, 21, 22, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_36 : List WitnessRow := [
  ((-5,8),2756954505650385636806707830339376720362798538428750198040866894481808246036,2166399883421678512327754496)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_36 : verifiedRows 13 w_13_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_37 : List WitnessRow := [
  ((-5,9),2756954505650385617881968280916121935218692384523797906414870668770695795858,0),
  ((-4,-4),2756954505650437027242454527156742813613579690566921363577621583022525875734,0),
  ((-4,-3),2756954505650411310152756543184441549475522916155524847729295464041964459350,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_37 : verifiedRows 13 w_13_37 = true := by
  simp only [verifiedRows, w_13_37, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [18, 21, 20, 19, 23, 24, 26, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 24, 21, 23, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 21, 20, 27, 23, 24, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_38 : List WitnessRow := [
  ((-4,-2),2756954505650437020968369868799406251769533730794473908800957883155255211284,0),
  ((-4,-1),2756954505650386402711174194360991493247146630319739771968319115572032910611,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_38 : verifiedRows 13 w_13_38 = true := by
  simp only [verifiedRows, w_13_38, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [20, 19, 22, 27, 23, 26, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [19, 20, 18, 23, 21, 24, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_39 : List WitnessRow := [
  ((-4,0),2756954505650388022106850748387865052141511176919344742283456613092931478739,1238020319515870533861245952)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_39 : verifiedRows 13 w_13_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_40 : List WitnessRow := [
  ((-4,1),2756954505650386000877051656233820916276880014194211226303824338296433349842,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_40 : verifiedRows 13 w_13_40 = true := by
  simp only [verifiedRows, w_13_40, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 19, 17, 20, 23, 22, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_41 : List WitnessRow := [
  ((-4,2),2756954505650388813127483809026803761132170542436439086386374886424102380625,620216724394731773267870720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_41 : verifiedRows 13 w_13_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_42 : List WitnessRow := [
  ((-4,3),2756954505650386013238136001173849890900483237234389889090100422848321492113,0),
  ((-4,4),2756954505650385599050566545400266656080618881250470473145851308697657611409,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_42 : verifiedRows 13 w_13_42 = true := by
  simp only [verifiedRows, w_13_42, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [17, 18, 20, 19, 22, 23, 25, 24] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [17, 18, 22, 19, 23, 21, 24, 27] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_43 : List WitnessRow := [
  ((-4,5),2756954505650385618366187864669733461691806088594051876343241529641390646354,4859315182933757497770240)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_43 : verifiedRows 13 w_13_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_44 : List WitnessRow := [
  ((-4,6),2756954505650386007057629755334966049290210427830433074690811171122396603665,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_44 : verifiedRows 13 w_13_44 = true := by
  simp only [verifiedRows, w_13_44, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 20, 18, 19, 21, 23, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_45 : List WitnessRow := [
  ((-4,7),2756954505650385611511312481803839459236240476479538863600313595495501341780,618993631475951113924116481)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_45 : verifiedRows 13 w_13_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_46 : List WitnessRow := [
  ((-4,8),2756954505650385611500607841767529044544644528314068269384385568624320525457,0),
  ((-3,-3),2756954505650437021259592291951534803644885394588006535080368014638395249944,0),
  ((-3,-2),2756954505650386434095150375749269654562435022806210185828091172832532051158,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_46 : verifiedRows 13 w_13_46 = true := by
  simp only [verifiedRows, w_13_46, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  · simp [verifyRow]
    refine verifies_intro_distinct [17, 18, 19, 24, 21, 23, 25] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [24, 20, 21, 23, 19, 26] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel
  · simp [verifyRow]
    refine verifies_intro_distinct [22, 19, 18, 23, 20, 21, 24, 26, 28] (by decide +kernel) (by decide +kernel) ?_
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
    and_intros
    all_goals decide +kernel

private def w_13_47 : List WitnessRow := [
  ((-3,-1),2756954505650388034757601449652309217203141144059309352212091482772459037844,311926473366172173556777217)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_47 : verifiedRows 13 w_13_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_48 : List WitnessRow := [
  ((-3,0),2756954505650386000680867165081566328602395143117006630769284979433132070034,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_48 : verifiedRows 13 w_13_48 = true := by
  simp only [verifiedRows, w_13_48, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 17, 23, 16, 19, 26, 22, 20, 25, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_49 : List WitnessRow := [
  ((-3,1),2756954505650386402415426868510853789786632261899189036295494827327042696209,309508621654604941392674816)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_49 : verifiedRows 13 w_13_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_50 : List WitnessRow := [
  ((-3,2),2756954505650385598946404364871274577512715890808839119486872962008885560400,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_50 : verifiedRows 13 w_13_50 = true := by
  simp only [verifiedRows, w_13_50, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [16, 17, 21, 19, 18, 20, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_51 : List WitnessRow := [
  ((-3,3),2756954505650386804247969383243746051005934003156419692196495830902769009744,928516420228595086067237888)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_51 : verifiedRows 13 w_13_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_52 : List WitnessRow := [
  ((-3,4),2756954505650385598946356106178732855404973045871661053167808595357249635345,4840444163747452138094848)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_52 : verifiedRows 13 w_13_52 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_53 : List WitnessRow := [
  ((-3,5),2756954505650386408988299489241150446770527722748926520177131239978354676818,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_53 : verifiedRows 13 w_13_53 = true := by
  simp only [verifiedRows, w_13_53, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [18, 17, 19, 24, 22, 21, 26] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_54 : List WitnessRow := [
  ((-3,6),2756954505650385630331888716662772936459841598891207402950538407486628627473,8467258444301169030332929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_54 : verifiedRows 13 w_13_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_55 : List WitnessRow := [
  ((-3,7),2756954505650385611514377092803780417741423310774240875406471003487003542612,4859333629677831207322112)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_55 : verifiedRows 13 w_13_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_56 : List WitnessRow := [
  ((-3,8),2756954505650385624546719190049433537436449705524983334020415849998034474192,928492808540014455268966403)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_56 : verifiedRows 13 w_13_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_57 : List WitnessRow := [
  ((-2,-2),2756954505650385611502116409332412197859529508336880110215093300928098686104,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_57 : verifiedRows 13 w_13_57 = true := by
  simp only [verifiedRows, w_13_57, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [24, 18, 21, 17, 19, 23, 25, 27] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_58 : List WitnessRow := [
  ((-2,-1),2756954505650387607618911418133041931443875447510195084020873791110226728017,314349047371602826574692609)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_58 : verifiedRows 13 w_13_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_59 : List WitnessRow := [
  ((-2,0),2756954505650387205885956794169164958969642194214134408902428132393524986895,619040855140214657121257216)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_59 : verifiedRows 13 w_13_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_60 : List WitnessRow := [
  ((-2,1),2756954505650385624545186308403900630644343552335997444043193894207850873872,309518066387289205706391552)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_60 : verifiedRows 13 w_13_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_61 : List WitnessRow := [
  ((-2,2),2756954505650385611600220799935763749167928535180789438085645011811599451217,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_61 : verifiedRows 13 w_13_61 = true := by
  simp only [verifiedRows, w_13_61, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [17, 16, 19, 15, 20, 18, 25, 24, 21] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_62 : List WitnessRow := [
  ((-2,3),2756954505650386013239668116540153517515444509241834539964020454831539422159,6049369911866337716666624)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_62 : verifiedRows 13 w_13_62 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_63 : List WitnessRow := [
  ((-2,4),2756954505650388423642161712210135872930115222551714092531308521415346549841,8467239997557095337558786)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_63 : verifiedRows 13 w_13_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_64 : List WitnessRow := [
  ((-2,5),2756954505650385611500607830346715999791583792170362099664104645614675231759,309508621654604945687642624)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_64 : verifiedRows 13 w_13_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_65 : List WitnessRow := [
  ((-2,6),2756954505650385605323093985363696724735415785816802745873201973067165541584,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_65 : verifiedRows 13 w_13_65 = true := by
  simp only [verifiedRows, w_13_65, List.all_cons, List.all_nil, Bool.and_true]
  simp [verifyRow]
  refine verifies_intro_distinct [16, 19, 18, 15, 21, 22, 23, 24] (by decide +kernel) (by decide +kernel) ?_
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals decide +kernel

private def w_13_66 : List WitnessRow := [
  ((-2,7),2756954505650385617785350716749092370050442345019581295703704180916293530576,4840462610491525847711745)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_66 : verifiedRows 13 w_13_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_67 : List WitnessRow := [
  ((-1,-1),2756954505650385605225062161145420233607387099480378016612197981372972864465,319189473016262737942085633)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_67 : verifiedRows 13 w_13_67 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_68 : List WitnessRow := [
  ((-1,0),2756954505650386804543836797756160534435731348441117898702565487165115532176,309551122952386718751260673)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_68 : verifiedRows 13 w_13_68 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_69 : List WitnessRow := [
  ((-1,1),2756954505650387212458830168943028472271016126426028643069026387620232749966,309546400585904948600963072)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_69 : verifiedRows 13 w_13_69 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_70 : List WitnessRow := [
  ((-1,2),2756954505650386000680891116079032754447419050781505557455768174413083374481,8467221550813021577740544)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_70 : verifiedRows 13 w_13_70 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_71 : List WitnessRow := [
  ((-1,3),2756954505650385617777686374178687422766442900040046450015194497866682139663,6054092278067732401946625)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_71 : verifiedRows 13 w_13_71 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_72 : List WitnessRow := [
  ((-1,4),2756954505650385611500655346505282833784857759835453641474246971584948016206,314320749993577605882773505)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_72 : verifiedRows 13 w_13_72 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_73 : List WitnessRow := [
  ((-1,5),2756954505650385617875764972196840000402416526518431683255342822538826802127,1232537652875605665972225)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_73 : verifiedRows 13 w_13_73 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_74 : List WitnessRow := [
  ((-1,6),2756954505650385617783863130230560691196529773645779088294263661043021317198,3650407882120800382287873)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_74 : verifiedRows 13 w_13_74 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_75 : List WitnessRow := [
  ((-1,7),2756954505650385605520788540749832981464850141970416560496807565395480347726,309518066530841448140570625)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_75 : verifiedRows 13 w_13_75 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_76 : List WitnessRow := [
  ((0,1),2756954505650386816708714197306810532098315365911702829968804131301924856781,15716054101735352492425216)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_76 : verifiedRows 13 w_13_76 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_77 : List WitnessRow := [
  ((0,2),2756954505650386816704117458880280078918274988405704805676522468752635524047,15716072548479426302574597)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_77 : verifiedRows 13 w_13_77 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_78 : List WitnessRow := [
  ((0,3),2756954505650385636903229970044403872794182557332389354427312925623086281614,15716090995223499978571779)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_78 : verifiedRows 13 w_13_78 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_79 : List WitnessRow := [
  ((0,4),2756954505650385630725787961153833148587702417931314448184657429855693501454,15716109441967573671346178)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_79 : verifiedRows 13 w_13_79 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_80 : List WitnessRow := [
  ((0,5),2756954505650385617779218495572301263379120274346007099338776501303292011533,15716127888711647414452227)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_80 : verifiedRows 13 w_13_80 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_81 : List WitnessRow := [
  ((0,6),2756954505650385611607858198367623579014132175431373627862642832797478220751,15716146335455721073672193)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_81 : verifiedRows 13 w_13_81 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_82 : List WitnessRow := [
  ((1,1),2756954505650386408891729073670759989565263479309379517947632369955903177678,8490833455564244090159104)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_82 : verifiedRows 13 w_13_82 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_83 : List WitnessRow := [
  ((1,2),2756954505650385611699832250478020419203235189183575947036347707512852378640,6058814716326725386502400)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_83 : verifiedRows 13 w_13_83 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_84 : List WitnessRow := [
  ((1,3),2756954505650385630430018198611705022037262773276681741289636370718694106063,309503917735147624728625408)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_84 : verifiedRows 13 w_13_84 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_85 : List WitnessRow := [
  ((1,4),2756954505650385611500631401356610539779356113070909623772906101742335746958,309508640101349019397128448)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_85 : verifiedRows 13 w_13_85 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_86 : List WitnessRow := [
  ((1,5),2756954505650385624154423136678075683196363491370120750929276754694333064143,6049388358610415721120000)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_86 : verifiedRows 13 w_13_86 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_87 : List WitnessRow := [
  ((1,6),2756954505650385605323094377046180125295733323191468600467592770477233607566,309518084977585521833279744)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_87 : verifiedRows 13 w_13_87 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_88 : List WitnessRow := [
  ((2,2),2756954505650385605422731275715879760511096578402098209541882743734444827727,2167604086875371027132579842)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_88 : verifiedRows 13 w_13_88 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_89 : List WitnessRow := [
  ((2,3),2756954505650385617973845049268989649393080995583735464489257524972995797902,1232556099619679375589377)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_89 : verifiedRows 13 w_13_89 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_90 : List WitnessRow := [
  ((2,4),2756954505650385611505228893458434731345875522221036981666234219550951924629,1548634030338633090828599297)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_90 : verifiedRows 13 w_13_90 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_91 : List WitnessRow := [
  ((2,5),2756954505650385611598663605108638049291450832876706695624589365207116092302,314320749993577610194452737)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_91 : verifiedRows 13 w_13_91 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_92 : List WitnessRow := [
  ((3,3),2756954505650385605522319159736912908242847829923360375517015803007995282318,2167604068428626953406251009)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_92 : verifiedRows 13 w_13_92 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_93 : List WitnessRow := [
  ((3,4),2756954505650386810427014969358754452171755500618115937973854218810067575886,315529675813191139840884737)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_93 : verifiedRows 13 w_13_93 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_94 : List WitnessRow := [
  ((3,5),2756954505650386810623174398589588569126024869222389817312441887410603492238,309518103424329595559609089)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_94 : verifiedRows 13 w_13_94 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_13_95 : List WitnessRow := [
  ((4,4),2756954505650386810528256204408839314017976229183662983118456939060762829774,2167604049981882879696764929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_13_95 : verifiedRows 13 w_13_95 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def witnessChunks (a : ℕ) : List (List WitnessRow) :=
  match a with
  | 11 => [w_11_0, w_11_1, w_11_2, w_11_3, w_11_4, w_11_5, w_11_6, w_11_7, w_11_8, w_11_9, w_11_10, w_11_11, w_11_12, w_11_13, w_11_14, w_11_15, w_11_16, w_11_17, w_11_18, w_11_19, w_11_20, w_11_21, w_11_22, w_11_23, w_11_24, w_11_25, w_11_26, w_11_27, w_11_28, w_11_29, w_11_30, w_11_31, w_11_32, w_11_33, w_11_34, w_11_35, w_11_36, w_11_37, w_11_38, w_11_39, w_11_40, w_11_41, w_11_42, w_11_43, w_11_44, w_11_45, w_11_46, w_11_47, w_11_48, w_11_49, w_11_50, w_11_51, w_11_52, w_11_53, w_11_54, w_11_55, w_11_56, w_11_57, w_11_58, w_11_59, w_11_60, w_11_61, w_11_62, w_11_63, w_11_64, w_11_65, w_11_66, w_11_67, w_11_68, w_11_69, w_11_70, w_11_71, w_11_72, w_11_73, w_11_74, w_11_75, w_11_76, w_11_77, w_11_78, w_11_79, w_11_80, w_11_81, w_11_82, w_11_83, w_11_84, w_11_85, w_11_86, w_11_87, w_11_88, w_11_89, w_11_90, w_11_91, w_11_92, w_11_93, w_11_94, w_11_95, w_11_96, w_11_97, w_11_98, w_11_99, w_11_100, w_11_101, w_11_102, w_11_103, w_11_104, w_11_105, w_11_106, w_11_107, w_11_108, w_11_109, w_11_110, w_11_111, w_11_112, w_11_113, w_11_114, w_11_115, w_11_116, w_11_117, w_11_118, w_11_119, w_11_120, w_11_121, w_11_122, w_11_123, w_11_124, w_11_125, w_11_126, w_11_127, w_11_128, w_11_129, w_11_130, w_11_131, w_11_132, w_11_133, w_11_134, w_11_135, w_11_136, w_11_137, w_11_138, w_11_139, w_11_140, w_11_141, w_11_142, w_11_143, w_11_144, w_11_145, w_11_146, w_11_147, w_11_148, w_11_149, w_11_150, w_11_151, w_11_152, w_11_153, w_11_154, w_11_155]
  | 12 => [w_12_0, w_12_1, w_12_2, w_12_3, w_12_4, w_12_5, w_12_6, w_12_7, w_12_8, w_12_9, w_12_10, w_12_11, w_12_12, w_12_13, w_12_14, w_12_15, w_12_16, w_12_17, w_12_18, w_12_19, w_12_20, w_12_21, w_12_22, w_12_23, w_12_24, w_12_25, w_12_26, w_12_27, w_12_28, w_12_29, w_12_30, w_12_31, w_12_32, w_12_33, w_12_34, w_12_35, w_12_36, w_12_37, w_12_38, w_12_39, w_12_40, w_12_41, w_12_42, w_12_43, w_12_44, w_12_45, w_12_46, w_12_47, w_12_48, w_12_49, w_12_50, w_12_51, w_12_52, w_12_53, w_12_54, w_12_55, w_12_56, w_12_57, w_12_58, w_12_59, w_12_60, w_12_61, w_12_62, w_12_63, w_12_64, w_12_65, w_12_66, w_12_67, w_12_68, w_12_69, w_12_70, w_12_71, w_12_72, w_12_73, w_12_74, w_12_75, w_12_76, w_12_77, w_12_78, w_12_79, w_12_80, w_12_81, w_12_82, w_12_83, w_12_84, w_12_85, w_12_86, w_12_87, w_12_88, w_12_89, w_12_90, w_12_91, w_12_92, w_12_93, w_12_94, w_12_95, w_12_96, w_12_97, w_12_98, w_12_99, w_12_100, w_12_101, w_12_102, w_12_103, w_12_104, w_12_105, w_12_106, w_12_107, w_12_108, w_12_109]
  | 13 => [w_13_0, w_13_1, w_13_2, w_13_3, w_13_4, w_13_5, w_13_6, w_13_7, w_13_8, w_13_9, w_13_10, w_13_11, w_13_12, w_13_13, w_13_14, w_13_15, w_13_16, w_13_17, w_13_18, w_13_19, w_13_20, w_13_21, w_13_22, w_13_23, w_13_24, w_13_25, w_13_26, w_13_27, w_13_28, w_13_29, w_13_30, w_13_31, w_13_32, w_13_33, w_13_34, w_13_35, w_13_36, w_13_37, w_13_38, w_13_39, w_13_40, w_13_41, w_13_42, w_13_43, w_13_44, w_13_45, w_13_46, w_13_47, w_13_48, w_13_49, w_13_50, w_13_51, w_13_52, w_13_53, w_13_54, w_13_55, w_13_56, w_13_57, w_13_58, w_13_59, w_13_60, w_13_61, w_13_62, w_13_63, w_13_64, w_13_65, w_13_66, w_13_67, w_13_68, w_13_69, w_13_70, w_13_71, w_13_72, w_13_73, w_13_74, w_13_75, w_13_76, w_13_77, w_13_78, w_13_79, w_13_80, w_13_81, w_13_82, w_13_83, w_13_84, w_13_85, w_13_86, w_13_87, w_13_88, w_13_89, w_13_90, w_13_91, w_13_92, w_13_93, w_13_94, w_13_95]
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
private theorem rows_cover (a : ℕ) (ha : 11 ≤ a) (ha' : a ≤ 13) :
    (witnessRows a).map Prod.fst = candidates a := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_verified (a : ℕ) (ha : 11 ≤ a) (ha' : a ≤ 13) :
    verifiedRows a (witnessRows a) = true := by
  rw [witnessRows, verifiedFlatten]
  interval_cases a
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_11_0, c_w_11_1, c_w_11_2, c_w_11_3, c_w_11_4, c_w_11_5, c_w_11_6, c_w_11_7, c_w_11_8, c_w_11_9, c_w_11_10, c_w_11_11, c_w_11_12, c_w_11_13, c_w_11_14, c_w_11_15, c_w_11_16, c_w_11_17, c_w_11_18, c_w_11_19, c_w_11_20, c_w_11_21, c_w_11_22, c_w_11_23, c_w_11_24, c_w_11_25, c_w_11_26, c_w_11_27, c_w_11_28, c_w_11_29, c_w_11_30, c_w_11_31, c_w_11_32, c_w_11_33, c_w_11_34, c_w_11_35, c_w_11_36, c_w_11_37, c_w_11_38, c_w_11_39, c_w_11_40, c_w_11_41, c_w_11_42, c_w_11_43, c_w_11_44, c_w_11_45, c_w_11_46, c_w_11_47, c_w_11_48, c_w_11_49, c_w_11_50, c_w_11_51, c_w_11_52, c_w_11_53, c_w_11_54, c_w_11_55, c_w_11_56, c_w_11_57, c_w_11_58, c_w_11_59, c_w_11_60, c_w_11_61, c_w_11_62, c_w_11_63, c_w_11_64, c_w_11_65, c_w_11_66, c_w_11_67, c_w_11_68, c_w_11_69, c_w_11_70, c_w_11_71, c_w_11_72, c_w_11_73, c_w_11_74, c_w_11_75, c_w_11_76, c_w_11_77, c_w_11_78, c_w_11_79, c_w_11_80, c_w_11_81, c_w_11_82, c_w_11_83, c_w_11_84, c_w_11_85, c_w_11_86, c_w_11_87, c_w_11_88, c_w_11_89, c_w_11_90, c_w_11_91, c_w_11_92, c_w_11_93, c_w_11_94, c_w_11_95, c_w_11_96, c_w_11_97, c_w_11_98, c_w_11_99, c_w_11_100, c_w_11_101, c_w_11_102, c_w_11_103, c_w_11_104, c_w_11_105, c_w_11_106, c_w_11_107, c_w_11_108, c_w_11_109, c_w_11_110, c_w_11_111, c_w_11_112, c_w_11_113, c_w_11_114, c_w_11_115, c_w_11_116, c_w_11_117, c_w_11_118, c_w_11_119, c_w_11_120, c_w_11_121, c_w_11_122, c_w_11_123, c_w_11_124, c_w_11_125, c_w_11_126, c_w_11_127, c_w_11_128, c_w_11_129, c_w_11_130, c_w_11_131, c_w_11_132, c_w_11_133, c_w_11_134, c_w_11_135, c_w_11_136, c_w_11_137, c_w_11_138, c_w_11_139, c_w_11_140, c_w_11_141, c_w_11_142, c_w_11_143, c_w_11_144, c_w_11_145, c_w_11_146, c_w_11_147, c_w_11_148, c_w_11_149, c_w_11_150, c_w_11_151, c_w_11_152, c_w_11_153, c_w_11_154, c_w_11_155]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_12_0, c_w_12_1, c_w_12_2, c_w_12_3, c_w_12_4, c_w_12_5, c_w_12_6, c_w_12_7, c_w_12_8, c_w_12_9, c_w_12_10, c_w_12_11, c_w_12_12, c_w_12_13, c_w_12_14, c_w_12_15, c_w_12_16, c_w_12_17, c_w_12_18, c_w_12_19, c_w_12_20, c_w_12_21, c_w_12_22, c_w_12_23, c_w_12_24, c_w_12_25, c_w_12_26, c_w_12_27, c_w_12_28, c_w_12_29, c_w_12_30, c_w_12_31, c_w_12_32, c_w_12_33, c_w_12_34, c_w_12_35, c_w_12_36, c_w_12_37, c_w_12_38, c_w_12_39, c_w_12_40, c_w_12_41, c_w_12_42, c_w_12_43, c_w_12_44, c_w_12_45, c_w_12_46, c_w_12_47, c_w_12_48, c_w_12_49, c_w_12_50, c_w_12_51, c_w_12_52, c_w_12_53, c_w_12_54, c_w_12_55, c_w_12_56, c_w_12_57, c_w_12_58, c_w_12_59, c_w_12_60, c_w_12_61, c_w_12_62, c_w_12_63, c_w_12_64, c_w_12_65, c_w_12_66, c_w_12_67, c_w_12_68, c_w_12_69, c_w_12_70, c_w_12_71, c_w_12_72, c_w_12_73, c_w_12_74, c_w_12_75, c_w_12_76, c_w_12_77, c_w_12_78, c_w_12_79, c_w_12_80, c_w_12_81, c_w_12_82, c_w_12_83, c_w_12_84, c_w_12_85, c_w_12_86, c_w_12_87, c_w_12_88, c_w_12_89, c_w_12_90, c_w_12_91, c_w_12_92, c_w_12_93, c_w_12_94, c_w_12_95, c_w_12_96, c_w_12_97, c_w_12_98, c_w_12_99, c_w_12_100, c_w_12_101, c_w_12_102, c_w_12_103, c_w_12_104, c_w_12_105, c_w_12_106, c_w_12_107, c_w_12_108, c_w_12_109]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_13_0, c_w_13_1, c_w_13_2, c_w_13_3, c_w_13_4, c_w_13_5, c_w_13_6, c_w_13_7, c_w_13_8, c_w_13_9, c_w_13_10, c_w_13_11, c_w_13_12, c_w_13_13, c_w_13_14, c_w_13_15, c_w_13_16, c_w_13_17, c_w_13_18, c_w_13_19, c_w_13_20, c_w_13_21, c_w_13_22, c_w_13_23, c_w_13_24, c_w_13_25, c_w_13_26, c_w_13_27, c_w_13_28, c_w_13_29, c_w_13_30, c_w_13_31, c_w_13_32, c_w_13_33, c_w_13_34, c_w_13_35, c_w_13_36, c_w_13_37, c_w_13_38, c_w_13_39, c_w_13_40, c_w_13_41, c_w_13_42, c_w_13_43, c_w_13_44, c_w_13_45, c_w_13_46, c_w_13_47, c_w_13_48, c_w_13_49, c_w_13_50, c_w_13_51, c_w_13_52, c_w_13_53, c_w_13_54, c_w_13_55, c_w_13_56, c_w_13_57, c_w_13_58, c_w_13_59, c_w_13_60, c_w_13_61, c_w_13_62, c_w_13_63, c_w_13_64, c_w_13_65, c_w_13_66, c_w_13_67, c_w_13_68, c_w_13_69, c_w_13_70, c_w_13_71, c_w_13_72, c_w_13_73, c_w_13_74, c_w_13_75, c_w_13_76, c_w_13_77, c_w_13_78, c_w_13_79, c_w_13_80, c_w_13_81, c_w_13_82, c_w_13_83, c_w_13_84, c_w_13_85, c_w_13_86, c_w_13_87, c_w_13_88, c_w_13_89, c_w_13_90, c_w_13_91, c_w_13_92, c_w_13_93, c_w_13_94, c_w_13_95]

private theorem finite_verification (p : Vec) (δ : ℕ) (hp : Balanced p)
    (hprim : Primitive p) (hm : mass p ≤ 24) (hδ : δ ≤ 41) (hs : Monotone p)
    (hlo : 11 ≤ (-p 0).toNat) (hhi : (-p 0).toNat ≤ 13) :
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

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H3 :=
  A178253Certificate.cert_to_target A178253Certificate.finite_verification

