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
    (List.range 36).all (fun k =>
      let n := k+1
      let selected := ds.filter fun δ => decide (decode w δ = n)
      checkSelected n (direction a bc) selected)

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
  change checkSelected (n-1+1) (direction a bc)
    ((List.range 42).filter fun t => decide (decode w t = n-1+1)) = true at h'
  rw [hsel] at h'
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
      Monotone p → 14 ≤ (-p 0).toNat → (-p 0).toNat ≤ 24 → ∃ n : ℕ, 0 < n ∧ n ≤ 36 ∧ Cert n p δ) :
    OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H4 := by
  unfold OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H4
  dsimp only
  intro u v hu hv huv d hlo hhi hbandLo hlin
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
  have hlb : 14 ≤ b := by
    change (13 : ℤ) * (content q : ℤ) < a at hbandLo
    rw [← hgq, haeq, mul_comm (13 : ℤ)] at hbandLo
    have hpos : (0 : ℤ) < g := by exact_mod_cast hg
    have hl := lt_of_mul_lt_mul_left hbandLo hpos.le
    omega
  have hhb : b ≤ 24 := hb.symm ▸ ba1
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

private def w_14_0 : List WitnessRow := [
  ((-10,1),2756954505650385605323118690683045425077856777754643033849457881976580179545,0),
  ((-10,3),2756954505650385605323118690683045425077856787894551866901536606567084164632,0),
  ((-10,5),2756954505650385605323118690683045425077856782826425346140995314847425865305,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_0 : verifiedRows 14 w_14_0 = true := by
  simp only [verifiedRows, w_14_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_1 : List WitnessRow := [
  ((-10,7),2756954505650385605323118690683045425077856777753385448470455858798188926617,0),
  ((-10,9),2756954505650385605323118690683045425077856777833832510442346928144424470041,0),
  ((-10,11),2756954505650385605323118690683045425077856777911803697060338999257734153880,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_1 : verifiedRows 14 w_14_1 = true := by
  simp only [verifiedRows, w_14_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_2 : List WitnessRow := [
  ((-9,-1),2756954505650385605323118690683112327483655865716164763388325264271148680728,0),
  ((-9,0),2756954505650385605323118690683179229720497603760997544754417435045097993754,0),
  ((-9,1),2756954505650385605323118690683045446855907177048139676195678098470328956441,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_2 : verifiedRows 14 w_14_2 = true := by
  simp only [verifiedRows, w_14_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_3 : List WitnessRow := [
  ((-9,2),2756954505650385605323118690683045436139671389645181574110943919024996714008,0),
  ((-9,3),2756954505650385605323118690683047167409976525607425712256818471008177321625,0),
  ((-9,4),2756954505650385605323118690683046122235322597226904995159923300047115883995,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_3 : verifiedRows 14 w_14_3 = true := by
  simp only [verifiedRows, w_14_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_4 : List WitnessRow := [
  ((-9,5),2756954505650385605323118690683045430862636266582266323814194075967705675224,0),
  ((-9,6),2756954505650385605323118690683045430523745739772452253869042500408555964056,0),
  ((-9,7),2756954505650385605323118690683046470425266860416628666784155682897932678615,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_4 : verifiedRows 14 w_14_4 = true := by
  simp only [verifiedRows, w_14_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_5 : List WitnessRow := [
  ((-9,8),2756954505650385605323118690683046470425349936770321729909544489436988683735,0),
  ((-9,9),2756954505650385605323118690683045425250697955659462929291346451000368940631,0),
  ((-9,10),2756954505650385605323118690683045425507238634327436413081211378244297520663,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_5 : verifiedRows 14 w_14_5 = true := by
  simp only [verifiedRows, w_14_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_6 : List WitnessRow := [
  ((-9,11),2756954505650385605323118690683045435966892189713449389820398154343631648343,0),
  ((-8,-1),2756954505650385605323118696534761308260661158083471863211823691172870977049,0),
  ((-8,1),2756954505650385605323118690685900622719674202446699138375309645036208354712,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_6 : verifiedRows 14 w_14_6 = true := by
  simp only [verifiedRows, w_14_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_7 : List WitnessRow := [
  ((-8,3),2756954505650385605323118690865755424958480686899445917067125473309860914647,0),
  ((-8,5),2756954505650385605323118690684472667328723762330780615623751345556581611030,0),
  ((-8,7),2756954505650385605323118690865777725791407286697356691590480053927153591702,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_7 : verifiedRows 14 w_14_7 = true := by
  simp only [verifiedRows, w_14_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_8 : List WitnessRow := [
  ((-8,9),2756954505650385605323118690683134627974930310767023558767862010206697907606,0),
  ((-8,11),2756954505650385605323118690684473734708110292025773227091230199105432680025,0),
  ((-7,-3),2756954505650385605323118696530479222094174735046926502925060792719056668184,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_8 : verifiedRows 14 w_14_8 = true := by
  simp only [verifiedRows, w_14_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_9 : List WitnessRow := [
  ((-7,-2),2756954505650385605323214512577800329988916795372527873824460984834829944344,0),
  ((-7,-1),2756954505650385605323286313227384643274990810828997369012735834924968146455,0),
  ((-7,1),2756954505650385605323118702373608632196128857828587444380963250440041223513,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_9 : verifiedRows 14 w_14_9 = true := by
  simp only [verifiedRows, w_14_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_10 : List WitnessRow := [
  ((-7,2),2756954505650385605323119064831790572297683226564749334976301814590090077527,0),
  ((-7,3),2756954505650385605323119438970456142440672122855347528717197327326865093973,0),
  ((-7,4),2756954505650385605323118708219616564596071527582235932479361068583309632856,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_10 : verifiedRows 14 w_14_10 = true := by
  simp only [verifiedRows, w_14_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_11 : List WitnessRow := [
  ((-7,5),2756954505650385605323118708221109674368947014563609219427609687564041409879,0),
  ((-7,6),2756954505650385605323120561860412663935800781247197792434042453539054769493,0),
  ((-7,8),2756954505650385605323118690778693686354675221383516544607007689174727087445,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_11 : verifiedRows 14 w_14_11 = true := by
  simp only [verifiedRows, w_14_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_12 : List WitnessRow := [
  ((-7,9),2756954505650385605323118690774366628130253935035519918968679411262059537878,0),
  ((-7,10),2756954505650385605323118702375035885673615589641153646295122127079521744213,0),
  ((-6,-3),2756954505650385605332313663839751412167943541240157919959923210433041892889,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_12 : verifiedRows 14 w_14_12 = true := by
  simp only [verifiedRows, w_14_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_13 : List WitnessRow := [
  ((-6,-1),2756954505650385605326184430052143329300793984197122494692958668815049516438,0),
  ((-6,1),2756954505650385605323166575508189567715708402445873796427449682058370696469,0),
  ((-6,3),2756954505650385605323166581075903408380819111821326348298926250494412023060,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_13 : verifiedRows 14 w_14_13 = true := by
  simp only [verifiedRows, w_14_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_14 : List WitnessRow := [
  ((-6,5),2756954505650385605323118684836994263201949366357522228144179286887135003992,0),
  ((-6,7),2756954505650385605323119064828891132583379826453160441349300227640241784149,0),
  ((-6,9),2756954505650385605323119450937972984661858282686524127407900393519887766869,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_14 : verifiedRows 14 w_14_14 = true := by
  simp only [verifiedRows, w_14_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_15 : List WitnessRow := [
  ((-5,-5),2756954505650385605323119439245937601690743096266237010479860157842366498328,0),
  ((-5,-4),2756954505650385606205837244567992768289560029302183643840490215306734696025,0),
  ((-5,-3),2756954505650385611600244003012667413404596359708532366518737752788696659416,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_15 : verifiedRows 14 w_14_15 = true := by
  simp only [verifiedRows, w_14_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_16 : List WitnessRow := [
  ((-5,-2),2756954505650385611600196106679626147707583154948638446533845631633832113623,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_16 : verifiedRows 14 w_14_16 = true := by
  decide +kernel

private def w_14_17 : List WitnessRow := [
  ((-5,-1),2756954505650385605431903425325131514002471204850718813698966294963464787414,315543806090928815635169537)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_17 : verifiedRows 14 w_14_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_18 : List WitnessRow := [
  ((-5,0),2756954505650385605323094382985002730115753499341783664694384129568383255829,0),
  ((-5,1),2756954505650385605519277763214685940983132524964988662768569965986402350356,0),
  ((-5,2),2756954505650385605519253800525161461023128420092420867248569166631600469267,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_18 : verifiedRows 14 w_14_18 = true := by
  simp only [verifiedRows, w_14_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_19 : List WitnessRow := [
  ((-5,3),2756954505650385605323094406279023468236724000781022446464265032501743666451,6058796270705257344008448)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_19 : verifiedRows 14 w_14_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_20 : List WitnessRow := [
  ((-5,4),2756954505650385605323118310872407613342569519760469543255944294137921881364,0),
  ((-5,5),2756954505650385605519254192114830553947497561259178123621326105378416837911,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_20 : verifiedRows 14 w_14_20 = true := by
  simp only [verifiedRows, w_14_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_21 : List WitnessRow := [
  ((-5,6),2756954505650385606107756775903343568443733452063897004917238368682526987477,311926473294116778525393152)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_21 : verifiedRows 14 w_14_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_22 : List WitnessRow := [
  ((-5,7),2756954505650385605324748083872338344801534899647416696191273335940498404627,0),
  ((-5,8),2756954505650385605323118310873879484303722610514219894533898004642105476308,0),
  ((-5,9),2756954505650385605326183307527587642866705879972237656604729732951270835411,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_22 : verifiedRows 14 w_14_22 = true := by
  simp only [verifiedRows, w_14_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_23 : List WitnessRow := [
  ((-4,-3),2756954505650385611601728976192169620969249900533933079704317051442872812951,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_23 : verifiedRows 14 w_14_23 = true := by
  simp only [verifiedRows, w_14_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_24 : List WitnessRow := [
  ((-4,-1),2756954505650385605715437210256143655540600448883170133371926895567997056276,315529657439068705339212033)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_24 : verifiedRows 14 w_14_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_25 : List WitnessRow := [
  ((-4,1),2756954505650385605519253794497917457815110482972728090256376788488056550739,0),
  ((-4,3),2756954505650385605324651186044077391162851898840772396340064185574520075413,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_25 : verifiedRows 14 w_14_25 = true := by
  simp only [verifiedRows, w_14_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_26 : List WitnessRow := [
  ((-4,5),2756954505650385605323095885225931658725574088732256233642719682695812162900,4859315254991355830665472)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_26 : verifiedRows 14 w_14_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_27 : List WitnessRow := [
  ((-4,7),2756954505650385605326183687702127604192083051992891335896673599931200124114,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_27 : verifiedRows 14 w_14_27 = true := by
  simp only [verifiedRows, w_14_27, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_28 : List WitnessRow := [
  ((-4,9),2756954505650385605327791380245403531128806658489050780433705847703097390293,1237982540727842393605276160)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_28 : verifiedRows 14 w_14_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_29 : List WitnessRow := [
  ((-3,-3),2756954505650385611598711863985451525961934022102143498405264110403831814102,2166395253289476766505697284)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_29 : verifiedRows 14 w_14_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_30 : List WitnessRow := [
  ((-3,-2),2756954505650385624154449700930386620592109610956720567830929667139004351764,0),
  ((-3,-1),2756954505650385605519278108218943989103299146869871590868563929160322200788,0),
  ((-3,0),2756954505650385605520810229525497125399160347884078762787092829924789413010,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_30 : verifiedRows 14 w_14_30 = true := by
  simp only [verifiedRows, w_14_30, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_31 : List WitnessRow := [
  ((-3,1),2756954505650385605517817080018249626035311421401128566079461960294897108050,311931195660317069387300864)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_31 : verifiedRows 14 w_14_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_32 : List WitnessRow := [
  ((-3,2),2756954505650385605517721299594985972703935588640061897630279967826340824274,309508621654606040921014273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_32 : verifiedRows 14 w_14_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_33 : List WitnessRow := [
  ((-3,3),2756954505650385605519278856327949795764318057132068935315031616434825926168,0),
  ((-3,4),2756954505650385605321633699972614487581145530115483851009519585055470326865,0),
  ((-3,5),2756954505650385605323142255842629682084706698405760554026270394419790566483,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_33 : verifiedRows 14 w_14_33 = true := by
  simp only [verifiedRows, w_14_33, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_34 : List WitnessRow := [
  ((-3,6),2756954505650385605519277739739292882651512278893678212450794960842088060113,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_34 : verifiedRows 14 w_14_34 = true := by
  simp only [verifiedRows, w_14_34, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_35 : List WitnessRow := [
  ((-3,7),2756954505650385605324626861079192480414223121212332315665220779748243346577,3659834024786929289069056)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_35 : verifiedRows 14 w_14_35 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_36 : List WitnessRow := [
  ((-3,8),2756954505650385605326159356437281804550296338073753642348280798876902167697,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_36 : verifiedRows 14 w_14_36 = true := by
  simp only [verifiedRows, w_14_36, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_37 : List WitnessRow := [
  ((-2,-1),2756954505650385605419761304889545853424643445359166845581134387169144161427,315557973191217455749398785)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_37 : verifiedRows 14 w_14_37 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_38 : List WitnessRow := [
  ((-2,1),2756954505650385605419641584338734528736761524517717658794686181600578045008,310731714573386704526311424)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_38 : verifiedRows 14 w_14_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_39 : List WitnessRow := [
  ((-2,3),2756954505650385605519279978759779326574434063571229709807508866050577212496,315529675813472610505785600)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_39 : verifiedRows 14 w_14_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_40 : List WitnessRow := [
  ((-2,5),2756954505650385605715414346160558097056339093091696795068280601990513624208,4849888968770789761417728)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_40 : verifiedRows 14 w_14_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_41 : List WitnessRow := [
  ((-2,7),2756954505650385605324651560368329425294530025899299919610838072963438548049,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_41 : verifiedRows 14 w_14_41 = true := by
  simp only [verifiedRows, w_14_41, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_42 : List WitnessRow := [
  ((-1,-1),2756954505650385605323094365455457370932318198573486285537693238459235914897,2166395216395988619053039617)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_42 : verifiedRows 14 w_14_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_43 : List WitnessRow := [
  ((-1,0),2756954505650385605323095119401950139561293814594247531110533981271834297297,309555845318869588396474369)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_43 : verifiedRows 14 w_14_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_44 : List WitnessRow := [
  ((-1,1),2756954505650385605713928618769117344809637724028253872118315110095512482837,309551122952387818246176768)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_44 : verifiedRows 14 w_14_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_45 : List WitnessRow := [
  ((-1,2),2756954505650385605615825718798955774864605192408268076868810102619730936848,8462499184330151932526848)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_45 : verifiedRows 14 w_14_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_46 : List WitnessRow := [
  ((-1,3),2756954505650385605326159362648663763201337268053295017288925320323071275984,6049369911584862756732929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_46 : verifiedRows 14 w_14_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_47 : List WitnessRow := [
  ((-1,4),2756954505650385605323118684742795213229587871084097539750472072431392322511,4845166458454202738868225)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_47 : verifiedRows 14 w_14_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_48 : List WitnessRow := [
  ((-1,5),2756954505650385605324627234956627115523512063230804565214195020819658253330,1232537652874506154344449)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_48 : verifiedRows 14 w_14_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_49 : List WitnessRow := [
  ((-1,6),2756954505650385605327691851886892695601786935476704371071837066387923993682,3645685515639030248701953)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_49 : verifiedRows 14 w_14_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_50 : List WitnessRow := [
  ((-1,7),2756954505650385605323214465898214648250872559315819277475258157932315214800,1241982385557670956433409)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_50 : verifiedRows 14 w_14_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_51 : List WitnessRow := [
  ((0,1),2756954505650385605519254548631312755787065875783647486920319205885913920720,16924979921349981667131392)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_51 : verifiedRows 14 w_14_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_52 : List WitnessRow := [
  ((0,3),2756954505650385605323094365358404881809745450507254226035402658552412701712,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_52 : verifiedRows 14 w_14_52 = true := by
  simp only [verifiedRows, w_14_52, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_14_53 : List WitnessRow := [
  ((0,5),2756954505650385605324651180192451756398620105747007705274325636640881308623,16925053708326276505468929)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_53 : verifiedRows 14 w_14_53 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_54 : List WitnessRow := [
  ((1,1),2756954505650385605813517275363630952083426463502855579555626645285855360016,2166395179502500471617159168)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_54 : verifiedRows 14 w_14_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_55 : List WitnessRow := [
  ((1,2),2756954505650385605519277751704000538936457396812127522707351575086082356240,6063537082809595031716096)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_55 : verifiedRows 14 w_14_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_56 : List WitnessRow := [
  ((1,3),2756954505650385605324674751383495930364985558151179817502907194300549632976,4845166530230326078210304)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_56 : verifiedRows 14 w_14_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_57 : List WitnessRow := [
  ((1,4),2756954505650385605329248304458156759691536362474638890215493290874021675983,309508640101350118908756224)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_57 : verifiedRows 14 w_14_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_58 : List WitnessRow := [
  ((1,5),2756954505650385605324626860805161963233829692198570978879664283837272224721,314320749993859085137608960)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_58 : verifiedRows 14 w_14_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_59 : List WitnessRow := [
  ((1,6),2756954505650385605326183693271225435601513075673318225770990233123530011663,309518084977584422321651968)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_59 : verifiedRows 14 w_14_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_60 : List WitnessRow := [
  ((2,3),2756954505650385605324651203858983096969890216524278952912475596549058261967,2436759553031814370164737)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_60 : verifiedRows 14 w_14_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_61 : List WitnessRow := [
  ((2,5),2756954505650385605324627240795542403545702665287671423667780290896801363087,33075156239353597067265)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_61 : verifiedRows 14 w_14_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_62 : List WitnessRow := [
  ((3,3),2756954505650385605323119433217221035976081209436793407305538568118167999440,2166395142609012324198187521)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_62 : verifiedRows 14 w_14_62 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_63 : List WitnessRow := [
  ((3,4),2756954505650385605326207258706380365983454854837544012791218126052772344847,8462517774905744029777921)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_63 : verifiedRows 14 w_14_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_64 : List WitnessRow := [
  ((3,5),2756954505650385605421174126647697413759481890738564890292666282303813657554,6049388358328940777963777)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_64 : verifiedRows 14 w_14_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_14_65 : List WitnessRow := [
  ((4,5),2756954505650385605421198025126730834022874136687514613145690037206068044751,33093602984526851670017)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_14_65 : verifiedRows 14 w_14_65 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_0 : List WitnessRow := [
  ((-9,1),2756954505650385605323118690683045425077856777911803102041009235965228713563,0),
  ((-9,2),2756954505650385605323118690683045425077857426873435357368485773384518063770,0),
  ((-9,4),2756954505650385605323118690683045425077898316286690709528277887309578622490,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_0 : verifiedRows 15 w_15_0 = true := by
  simp only [verifiedRows, w_15_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_1 : List WitnessRow := [
  ((-9,5),2756954505650385605323118690683045425077856782823987854105775980849762764378,0),
  ((-9,7),2756954505650385605323118690683045425077856777911803087872775161725172422168,0),
  ((-9,8),2756954505650385605323118690683045425077898316133166806492338391331589428769,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_1 : verifiedRows 15 w_15_1 = true := by
  simp only [verifiedRows, w_15_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_2 : List WitnessRow := [
  ((-9,10),2756954505650385605323118690683045425077856787897047089793383062489392055833,0),
  ((-9,11),2756954505650385605323118690683045425077856777832574925359663464162349127320,0),
  ((-8,-1),2756954505650385605323118690683047167408646024972161854952822692492548867608,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_2 : verifiedRows 15 w_15_2 = true := by
  simp only [verifiedRows, w_15_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_3 : List WitnessRow := [
  ((-8,0),2756954505650385605323118690683045773612133084559671615575946778401902003672,0),
  ((-8,1),2756954505650385605323118690683045425248018400734085118814056247456843003356,0),
  ((-8,2),2756954505650385605323118690683045425250656092846507397249920668477646013975,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_3 : verifiedRows 15 w_15_3 = true := by
  simp only [verifiedRows, w_15_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_4 : List WitnessRow := [
  ((-8,3),2756954505650385605323118690683045441411411378724622968373582589240478365143,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_4 : verifiedRows 15 w_15_4 = true := by
  decide +kernel

private def w_15_5 : List WitnessRow := [
  ((-8,4),2756954505650385605323118690683045479523035155435097347667392090666390357719,1239196188770387650007990274)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_5 : verifiedRows 15 w_15_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_6 : List WitnessRow := [
  ((-8,5),2756954505650385605323118690683045425165606275136643567843587681579477071319,0),
  ((-8,6),2756954505650385605323118690683045425333068552864802817271404739819871516119,0),
  ((-8,7),2756954505650385605323118690683045435966892189556212568783869413773386282519,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_6 : verifiedRows 15 w_15_6 = true := by
  simp only [verifiedRows, w_15_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_7 : List WitnessRow := [
  ((-8,8),2756954505650385605323118690683045430522374967855847040357955856432189257176,0),
  ((-8,9),2756954505650385605323118690683045425087202932379900161494299379756208866775,0),
  ((-8,10),2756954505650385605323118690683045425079206769864744531749244440570727613911,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_7 : verifiedRows 15 w_15_7 = true := by
  simp only [verifiedRows, w_15_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_8 : List WitnessRow := [
  ((-8,11),2756954505650385605323118690683045425247997956062727845991075845084610659799,0),
  ((-7,-2),2756954505650385605323118690687327516605139163766148961847076451597003359768,0),
  ((-7,-1),2756954505650385605323118690774478480306742589236902701276230043630746310232,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_8 : verifiedRows 15 w_15_8 = true := by
  simp only [verifiedRows, w_15_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_9 : List WitnessRow := [
  ((-7,0),2756954505650385605323118690684472684168692466986260989098094157111483533144,0),
  ((-7,1),2756954505650385605323118690683134633586889684894229782213329701330801747351,0),
  ((-7,2),2756954505650385605323118690683090037372260841568356167216743828073981765142,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_9 : verifiedRows 15 w_15_9 = true := by
  simp only [verifiedRows, w_15_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_10 : List WitnessRow := [
  ((-7,3),2756954505650385605323118690688754764211403426130373580806490533447438288407,0),
  ((-7,4),2756954505650385605323118690683067731266264390553025392173040142126688069079,0),
  ((-7,5),2756954505650385605323118690683112327237686388993114368592614869359010866582,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_10 : verifiedRows 15 w_15_10 = true := by
  simp only [verifiedRows, w_15_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_11 : List WitnessRow := [
  ((-7,6),2756954505650385605323118690683090734269178178397327540985139409437190878682,0),
  ((-7,7),2756954505650385605323118690685899931267233517585695104465404172797564782038,0),
  ((-7,8),2756954505650385605323118690683067725906776876320669209886578375288814659030,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_11 : verifiedRows 15 w_15_11 = true := by
  simp only [verifiedRows, w_15_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_12 : List WitnessRow := [
  ((-7,9),2756954505650385605323118690683045773525671276724232731574739895342325663192,0),
  ((-7,10),2756954505650385605323118690683045773614709107765552971094636932980371449241,0),
  ((-7,11),2756954505650385605323118690683067747601128089389526039828556312071508944342,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_12 : verifiedRows 15 w_15_12 = true := by
  simp only [verifiedRows, w_15_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_13 : List WitnessRow := [
  ((-6,-2),2756954505650385605323119064828891481031257616920978296488358240129879475928,0),
  ((-6,-1),2756954505650385605323119064828869174840211648074358851582143913539447916119,0),
  ((-6,1),2756954505650385605323118690865710475017672648666231653542744641630996100439,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_13 : verifiedRows 15 w_15_13 = true := by
  simp only [verifiedRows, w_15_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_14 : List WitnessRow := [
  ((-6,2),2756954505650385605323118702376487170656220416309947142537803684704813405526,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_14 : verifiedRows 15 w_15_14 = true := by
  simp only [verifiedRows, w_15_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_15 : List WitnessRow := [
  ((-6,4),2756954505650385605323118690774366622858535714052224641232824292849545996309,928483382110523121742119681)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_15 : verifiedRows 15 w_15_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_16 : List WitnessRow := [
  ((-6,5),2756954505650385605323118690774389968947219919081722039986803339611103122775,0),
  ((-6,7),2756954505650385605323118696529074280676213900208511743891037018326260344213,0),
  ((-6,8),2756954505650385605323118690684473386003691483956912747984905053395610064214,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_16 : verifiedRows 15 w_15_16 = true := by
  simp only [verifiedRows, w_15_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_17 : List WitnessRow := [
  ((-6,10),2756954505650385605323118690774388923430976138449622116388671094189823972694,0),
  ((-5,-4),2756954505650385605323118702375147732155709028910478643945731526147243607576,0),
  ((-5,-3),2756954505650385605323142636108537936441900769888189557696039314801375176280,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_17 : verifiedRows 15 w_15_17 = true := by
  simp only [verifiedRows, w_15_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_18 : List WitnessRow := [
  ((-5,-2),2756954505650385605323190561397623561000629124039799863068211789209834190296,0),
  ((-5,-1),2756954505650385605323142647891894146969161848918169235796499548817726211606,0),
  ((-5,1),2756954505650385605323119450571104127743740172139337646448550174326181152084,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_18 : verifiedRows 15 w_15_18 = true := by
  simp only [verifiedRows, w_15_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_19 : List WitnessRow := [
  ((-5,2),2756954505650385605323119064734671529296899045349549117077213386478705530132,0),
  ((-5,3),2756954505650385605323119071038869189724732331618783975219125110240175015255,0),
  ((-5,4),2756954505650385605323118696436347444322745347123231412142291268040951948564,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_19 : verifiedRows 15 w_15_19 = true := by
  simp only [verifiedRows, w_15_19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_20 : List WitnessRow := [
  ((-5,6),2756954505650385605323118690590252024144563820289025664365615669048612308504,0),
  ((-5,7),2756954505650385605323119065282756274534300329591767408997634283842934490389,0),
  ((-5,8),2756954505650385605323118690681596219556827996894494668813359934186054571286,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_20 : verifiedRows 15 w_15_20 = true := by
  simp only [verifiedRows, w_15_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_21 : List WitnessRow := [
  ((-5,9),2756954505650385605323118696711739684513636211289573997178506490311173301524,0),
  ((-4,-4),2756954505650385605323190526410230070397886002864545500027342070613542807192,0),
  ((-4,-3),2756954505650385605329248666999052523494027753254953452614743225565322507799,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_21 : verifiedRows 15 w_15_21 = true := by
  simp only [verifiedRows, w_15_21, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_22 : List WitnessRow := [
  ((-4,-2),2756954505650385605324651191978529055541194521666720016710315386650366412183,0),
  ((-4,-1),2756954505650385605323262730436942709318277184811365097598737782620647150933,0),
  ((-4,0),2756954505650385605323118696529007361847864252942144625878613547936482670102,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_22 : verifiedRows 15 w_15_22 = true := by
  simp only [verifiedRows, w_15_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_23 : List WitnessRow := [
  ((-4,1),2756954505650385605323166581077308681664454094354210511457383361982955079061,0),
  ((-4,2),2756954505650385605323142635833078048290572493908194286210421104254729143507,0),
  ((-4,3),2756954505650385605323118702375057837711777430138004731767758216290880279828,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_23 : verifiedRows 15 w_15_23 = true := by
  simp only [verifiedRows, w_15_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_24 : List WitnessRow := [
  ((-4,4),2756954505650385605323119099906313428617095946666283691885243629859257795863,1238010874782905894065930241)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_24 : verifiedRows 15 w_15_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_25 : List WitnessRow := [
  ((-4,5),2756954505650385605323119058888642319889867500207625495772290592119249778132,0),
  ((-4,6),2756954505650385605323119058888686224564431425531162849715777069440056505878,0),
  ((-4,7),2756954505650385605323118690681684725640621706046173070510941780043719587027,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_25 : verifiedRows 15 w_15_25 = true := by
  simp only [verifiedRows, w_15_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_26 : List WitnessRow := [
  ((-4,8),2756954505650385605323118690684497053235127703543137670778167484996198941977,9676202710659871881166849)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_26 : verifiedRows 15 w_15_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_27 : List WitnessRow := [
  ((-4,9),2756954505650385605323119070674943334189379140843486333562060683164060042451,0),
  ((-3,-2),2756954505650385605332314038069828057599786080427876764233559132223326213465,0),
  ((-3,-1),2756954505650385605323119433038859692214445034383655125473344036890107528535,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_27 : verifiedRows 15 w_15_27 = true := by
  simp only [verifiedRows, w_15_27, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_28 : List WitnessRow := [
  ((-3,1),2756954505650385605324650806140669563294104378936060884889884502038964421779,0),
  ((-3,2),2756954505650385605323214466172290801552900331853136766494483179560688755924,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_28 : verifiedRows 15 w_15_28 = true := by
  simp only [verifiedRows, w_15_28, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_29 : List WitnessRow := [
  ((-3,4),2756954505650385605323118334073769805958294653027259801538430536257136317781,314320749994140555819417856)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_29 : verifiedRows 15 w_15_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_30 : List WitnessRow := [
  ((-3,5),2756954505650385605324650806140669209312692320206383804711999531322543793362,0),
  ((-3,7),2756954505650385605323118684841297610133645226479126141981589791844048921746,0),
  ((-3,8),2756954505650385605323119444910682980803496060298673325725520129638735361170,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_30 : verifiedRows 15 w_15_30 = true := by
  simp only [verifiedRows, w_15_30, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_31 : List WitnessRow := [
  ((-2,-2),2756954505650385605323167721321279296314314959869180160205468613502480504084,0),
  ((-2,-1),2756954505650385605323118696620396175183792311995548206706134209340747101459,0),
  ((-2,0),2756954505650385605323166201084095023221432480468004012788516842381043385492,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_31 : verifiedRows 15 w_15_31 = true := by
  simp only [verifiedRows, w_15_31, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_32 : List WitnessRow := [
  ((-2,1),2756954505650385605323190520475667604722693569054606061535362547834461955411,309522788753772075351605248)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_32 : verifiedRows 15 w_15_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_33 : List WitnessRow := [
  ((-2,2),2756954505650385605323119439153121529859448502310205654133519693222521677079,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_33 : verifiedRows 15 w_15_33 = true := by
  simp only [verifiedRows, w_15_33, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_34 : List WitnessRow := [
  ((-2,3),2756954505650385605323119830651423429883669255873322519168018848210429220114,6044647545383468071452928)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_34 : verifiedRows 15 w_15_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_35 : List WitnessRow := [
  ((-2,4),2756954505650385605323118328410449567504429398289472478025841060835959317585,0),
  ((-2,5),2756954505650385605323119813298967945149680105970139182507203777346736297105,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_35 : verifiedRows 15 w_15_35 = true := by
  simp only [verifiedRows, w_15_35, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_36 : List WitnessRow := [
  ((-2,6),2756954505650385605323118702287951121267918989369354475852717155012309230677,6044665991846066804424961)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_36 : verifiedRows 15 w_15_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_37 : List WitnessRow := [
  ((-2,7),2756954505650385605323118690772940077167003997825573771468287073101736907985,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_37 : verifiedRows 15 w_15_37 = true := by
  simp only [verifiedRows, w_15_37, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_38 : List WitnessRow := [
  ((-2,8),2756954505650385605323121695711671526426419263998286419455193216604496270417,4840462538715406786494465)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_38 : verifiedRows 15 w_15_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_39 : List WitnessRow := [
  ((-1,-1),2756954505650385605323119813116257612986086880764525581884552479805591598226,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_39 : verifiedRows 15 w_15_39 = true := by
  simp only [verifiedRows, w_15_39, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_40 : List WitnessRow := [
  ((-1,0),2756954505650385605323118684837128786348170253892266657213305683900375839953,309560567685352458041688065)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_40 : verifiedRows 15 w_15_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_41 : List WitnessRow := [
  ((-1,1),2756954505650385605323190526411500504912707338471554617054289306135310967952,309555845318870687891390464)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_41 : verifiedRows 15 w_15_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_42 : List WitnessRow := [
  ((-1,2),2756954505650385605323119433127260167406645569802686064418560377126730159184,9676147370427650752446720)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_42 : verifiedRows 15 w_15_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_43 : List WitnessRow := [
  ((-1,3),2756954505650385605323142255842673946014974690599246252195883118242713388113,6044647545101993111519233)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_43 : verifiedRows 15 w_15_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_44 : List WitnessRow := [
  ((-1,4),2756954505650385605323119064825992373093550277867269635014884581597921215568,4840444091971333093654529)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_44 : verifiedRows 15 w_15_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_45 : List WitnessRow := [
  ((-1,5),2756954505650385605323118684837016575009046229509472288748789461423592379472,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_45 : verifiedRows 15 w_15_45 = true := by
  simp only [verifiedRows, w_15_45, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_46 : List WitnessRow := [
  ((-1,6),2756954505650385605323118690590229363970838542605775226431871206889267467281,6044666207734084013195265)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_46 : verifiedRows 15 w_15_46 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_47 : List WitnessRow := [
  ((-1,7),2756954505650385605323119439337258788416209730283250706186960553512401187985,1547425104591076055675109377)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_47 : verifiedRows 15 w_15_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_48 : List WitnessRow := [
  ((-1,8),2756954505650385605323118696527624367281503338053199089144775616706845934673,309522788897324317785784321)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_48 : verifiedRows 15 w_15_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_49 : List WitnessRow := [
  ((0,1),2756954505650385605323142273480557398206016479550834091708430003830144705617,18133905740964610841837568)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_49 : verifiedRows 15 w_15_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_50 : List WitnessRow := [
  ((0,2),2756954505650385605323142261690086144547795754934688132880161366081004442831,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_50 : verifiedRows 15 w_15_50 = true := by
  simp only [verifiedRows, w_15_50, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_51 : List WitnessRow := [
  ((0,4),2756954505650385605323118696711738982084493698983400872791225907432400159887,18133961081196831970689025)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_51 : verifiedRows 15 w_15_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_52 : List WitnessRow := [
  ((0,7),2756954505650385605323118708219637466013755721826178866459163910732436276305,18134016421429053132636161)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_52 : verifiedRows 15 w_15_52 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_53 : List WitnessRow := [
  ((1,1),2756954505650385605326183687610760743414275414178511157342112154833113125969,9704481641661742910078976)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_53 : verifiedRows 15 w_15_53 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_54 : List WitnessRow := [
  ((1,2),2756954505650385605323166575229920520680628468390026598333866539530989417487,1547425122965762535329890560)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_54 : verifiedRows 15 w_15_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_55 : List WitnessRow := [
  ((1,3),2756954505650385605323119070582104978032863792319772578189512186355110974546,4849888896713195723424000)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_55 : verifiedRows 15 w_15_55 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_56 : List WitnessRow := [
  ((1,4),2756954505650385605323120187169355191649514573833593830548733783224097780751,309508640316676281364119808)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_56 : verifiedRows 15 w_15_56 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_57 : List WitnessRow := [
  ((1,5),2756954505650385605323142630079842245266627799134301277222747853020119508049,2441481919232109510131968)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_57 : verifiedRows 15 w_15_57 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_58 : List WitnessRow := [
  ((1,6),2756954505650385605323119433038769770469626208261479930622076212719684510735,6044665992127546075906304)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_58 : verifiedRows 15 w_15_58 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_59 : List WitnessRow := [
  ((1,7),2756954505650385605323120561403713263957464771294510637895789457438205613331,309522807344068391478493440)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_59 : verifiedRows 15 w_15_59 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_60 : List WitnessRow := [
  ((2,2),2756954505650385605323119438971860735324355347348878058507648727286030873617,2477089115143460169583755267)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_60 : verifiedRows 15 w_15_60 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_61 : List WitnessRow := [
  ((2,3),2756954505650385605323118690864283581221181273864426639987625312510674805781,6044647760990010303709185)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_61 : verifiedRows 15 w_15_61 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_62 : List WitnessRow := [
  ((2,4),2756954505650385605323119064827486882619271971239934435963927803851321713810,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_62 : verifiedRows 15 w_15_62 = true := by
  simp only [verifiedRows, w_15_62, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_63 : List WitnessRow := [
  ((2,5),2756954505650385605323119438879067677559223869778678710420812929262980240399,1232556099617480368979969)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_63 : verifiedRows 15 w_15_63 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_64 : List WitnessRow := [
  ((2,6),2756954505650385605323118684744223517495097943432104953682622979448567571477,1237944798617413288376402177)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_64 : verifiedRows 15 w_15_64 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_65 : List WitnessRow := [
  ((3,4),2756954505650385605323118690774388580595162232458484145629682270731185230927,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_65 : verifiedRows 15 w_15_65 = true := by
  simp only [verifiedRows, w_15_65, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_66 : List WitnessRow := [
  ((3,5),2756954505650385605323118696711761277296032352058787817034488713205055558800,23630280002851160850945)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_66 : verifiedRows 15 w_15_66 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_15_67 : List WitnessRow := [
  ((4,4),2756954505650385605323119064827487230984695124016238015300695622718061085844,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_67 : verifiedRows 15 w_15_67 = true := by
  simp only [verifiedRows, w_15_67, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_15_68 : List WitnessRow := [
  ((4,5),2756954505650385605323166575503906082558047129732155193817228880757832356944,1547425086001057920285016065)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_15_68 : verifiedRows 15 w_15_68 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_0 : List WitnessRow := [
  ((-8,1),2756954505650385605323118690683045425077856777763269625971625352803609847385,0),
  ((-8,3),2756954505650385605323118690683045425077856777911880459125212765141852067352,0),
  ((-8,5),2756954505650385605323118690683045425077856777991050593201342002280913802776,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_0 : verifiedRows 16 w_16_0 = true := by
  simp only [verifiedRows, w_16_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_1 : List WitnessRow := [
  ((-8,7),2756954505650385605323118690683045425077856777755822647645165733219924019096,0),
  ((-8,9),2756954505650385605323118690683045425077856777757061489656467342938868647457,0),
  ((-8,11),2756954505650385605323118690683045425077856777755822949877791282509265077784,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_1 : verifiedRows 16 w_16_1 = true := by
  simp only [verifiedRows, w_16_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_2 : List WitnessRow := [
  ((-7,-1),2756954505650385605323118690683045446861245173072727586191675182636792383000,0),
  ((-7,0),2756954505650385605323118690683045430523704196010126985777404102520281855575,0),
  ((-7,1),2756954505650385605323118690683045425079186325116616536242108022532272387543,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_2 : verifiedRows 16 w_16_2 = true := by
  simp only [verifiedRows, w_16_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_3 : List WitnessRow := [
  ((-7,2),2756954505650385605323118690683045425079206769868458347219672870152570767001,0),
  ((-7,3),2756954505650385605323118690683045425162927374712621059493967503222949909975,0),
  ((-7,4),2756954505650385605323118690683045425162927364332531915751458172448137901656,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_3 : verifiedRows 16 w_16_3 = true := by
  simp only [verifiedRows, w_16_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_4 : List WitnessRow := [
  ((-7,5),2756954505650385605323118690683045425080536322695976696709764314160047166935,0),
  ((-7,6),2756954505650385605323118690683045425079186005747932117498979773081104254487,0),
  ((-7,7),2756954505650385605323118690683045425333068547793001161651399258386558981592,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_4 : verifiedRows 16 w_16_4 = true := by
  simp only [verifiedRows, w_16_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_5 : List WitnessRow := [
  ((-7,8),2756954505650385605323118690683045425247997981415740148211207671238744700439,0),
  ((-7,9),2756954505650385605323118690683045425077877871696999700662586782281180739095,0),
  ((-7,10),2756954505650385605323118690683045425077899614123182165121247695282551223895,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_5 : verifiedRows 16 w_16_5 = true := by
  simp only [verifiedRows, w_16_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_6 : List WitnessRow := [
  ((-7,11),2756954505650385605323118690683045425084502917651785590034683041444316157463,0),
  ((-6,-1),2756954505650385605323118690687327173599163295148110747244243081522686842328,0),
  ((-6,1),2756954505650385605323118690683045773526980060126651811045298727586718639513,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_6 : verifiedRows 16 w_16_6 = true := by
  simp only [verifiedRows, w_16_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_7 : List WitnessRow := [
  ((-6,3),2756954505650385605323118690683067726076916756793540103591274922792843830998,0),
  ((-6,5),2756954505650385605323118690683046122059885595806177190678071413253511419350,0),
  ((-6,7),2756954505650385605323118690683067725821767618676362855628999696750550546073,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_7 : verifiedRows 16 w_16_7 = true := by
  simp only [verifiedRows, w_16_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_8 : List WitnessRow := [
  ((-6,9),2756954505650385605323118690683045435968201951586247515149640211566700357014,0),
  ((-6,11),2756954505650385605323118690683046470510379649383112891356212369929761809815,0),
  ((-5,-3),2756954505650385605323118690684472689106775130349632818392207067950401291800,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_8 : verifiedRows 16 w_16_8 = true := by
  simp only [verifiedRows, w_16_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_9 : List WitnessRow := [
  ((-5,-2),2756954505650385605323118690774456174287168345053331984601484594524091942423,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_9 : verifiedRows 16 w_16_9 = true := by
  simp only [verifiedRows, w_16_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_10 : List WitnessRow := [
  ((-5,-1),2756954505650385605323118691779193599926220248197548786839156342536114107799,316738583258401859537207553)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_10 : verifiedRows 16 w_16_10 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_11 : List WitnessRow := [
  ((-5,0),2756954505650385605323118690684517622710102881955111752697490030569248085589,0),
  ((-5,1),2756954505650385605323118690683045071099123929067501439058299141670091183510,0),
  ((-5,2),2756954505650385605323118690684473021219705805339937586604221754762317096342,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_11 : verifiedRows 16 w_16_11 = true := by
  simp only [verifiedRows, w_16_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_12 : List WitnessRow := [
  ((-5,3),2756954505650385605323118690685899566826148756872688011809195752467923039637,0),
  ((-5,4),2756954505650385605323118690683045071097774591141822669790800815914204358104,0),
  ((-5,5),2756954505650385605323118690683045419632071327249259698526115618171815286293,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_12 : verifiedRows 16 w_16_12 = true := by
  simp only [verifiedRows, w_16_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_13 : List WitnessRow := [
  ((-5,6),2756954505650385605323118690683045076542374879213073561347908725430497412631,0),
  ((-5,7),2756954505650385605323118690683046470594100553235616113425158545164916319575,0),
  ((-5,8),2756954505650385605323118690683068771085395442879860399765517849060999783768,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_13 : verifiedRows 16 w_16_13 = true := by
  simp only [verifiedRows, w_16_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_14 : List WitnessRow := [
  ((-5,9),2756954505650385605323118690683045419546918312953788918459876016659423921941,0),
  ((-5,10),2756954505650385605323118690683068765809730422175208366337095092924373620053,0),
  ((-4,-3),2756954505650385605323118731605090927423645525529703623388188931023678858718,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_14 : verifiedRows 16 w_16_14 = true := by
  simp only [verifiedRows, w_16_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_15 : List WitnessRow := [
  ((-4,-1),2756954505650385605323118696530478878924744392437242180641849048662971880917,0),
  ((-4,1),2756954505650385605323118690865710474933847558987719685019164993420577039893,0),
  ((-4,3),2756954505650385605323118690865733129741602714529502387697935692655183873365,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_15 : verifiedRows 16 w_16_15 = true := by
  simp only [verifiedRows, w_16_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_16 : List WitnessRow := [
  ((-4,5),2756954505650385605323118690683023467167100722181070116525976651870455809364,0),
  ((-4,7),2756954505650385605323118690685899920376910426301879513539557671394326181205,0),
  ((-4,9),2756954505650385605323118690684495664883131026724881477299758620902714066197,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_16 : verifiedRows 16 w_16_16 = true := by
  simp only [verifiedRows, w_16_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_17 : List WitnessRow := [
  ((-3,-3),2756954505650385605323119438970456850142965301797223891442920319939856393687,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_17 : verifiedRows 16 w_16_17 = true := by
  decide +kernel

private def w_16_18 : List WitnessRow := [
  ((-3,-2),2756954505650385605323120187273544621161169810622572187393898071098128164182,625014685707158947285303297)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_18 : verifiedRows 16 w_16_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_19 : List WitnessRow := [
  ((-3,-1),2756954505650385605323118696803150771196715336401635016878355603944612644373,0),
  ((-3,0),2756954505650385605323118690683136010886414634069433431826813388417663849747,0),
  ((-3,1),2756954505650385605323118702379317606975010675074380458626992128465329534228,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_19 : verifiedRows 16 w_16_19 = true := by
  simp only [verifiedRows, w_16_19, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_20 : List WitnessRow := [
  ((-3,2),2756954505650385605323118696530456567283822441987780812280728333657788208405,0),
  ((-3,3),2756954505650385605323118690685944167889841219328897157221465669474207221016,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_20 : verifiedRows 16 w_16_20 = true := by
  simp only [verifiedRows, w_16_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_21 : List WitnessRow := [
  ((-3,4),2756954505650385605323118690774522722541348947143356536915862784091821782484,3645666925901270306849024)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_21 : verifiedRows 16 w_16_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_22 : List WitnessRow := [
  ((-3,5),2756954505650385605323118690864283570499670117766523740329904989852344608275,0),
  ((-3,6),2756954505650385605323118690955627085017552563731097379619286916044297942227,0),
  ((-3,7),2756954505650385605323118690683067371759210648794587658234287840641703822611,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_22 : verifiedRows 16 w_16_22 = true := by
  simp only [verifiedRows, w_16_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_23 : List WitnessRow := [
  ((-3,8),2756954505650385605323118690683045425075156119214687768026653600912764130517,0),
  ((-3,9),2756954505650385605323118690775794219081572154416731695832750081197185250516,0),
  ((-2,-1),2756954505650385605323118690684450023578836433929826811390233906180947002580,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_23 : verifiedRows 16 w_16_23 = true := by
  simp only [verifiedRows, w_16_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_24 : List WitnessRow := [
  ((-2,1),2756954505650385605323118696527602066452542659616935256020035567384799294866,0),
  ((-2,3),2756954505650385605323118690775861115702466814063316690876218079776230155540,0),
  ((-2,5),2756954505650385605323118690864283918693582608644792063662057326588342384019,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_24 : verifiedRows 16 w_16_24 = true := by
  simp only [verifiedRows, w_16_24, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_25 : List WitnessRow := [
  ((-2,7),2756954505650385605323118690685944870402830564055438210731104974418488145042,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_25 : verifiedRows 16 w_16_25 = true := by
  simp only [verifiedRows, w_16_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_26 : List WitnessRow := [
  ((-2,9),2756954505650385605323118690782952758036376393805896645163364674550421599380,619012521085152256155714560)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_26 : verifiedRows 16 w_16_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_27 : List WitnessRow := [
  ((-1,-1),2756954505650385605323118690683045081985459346340539178533132913113075365011,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_27 : verifiedRows 16 w_16_27 = true := by
  simp only [verifiedRows, w_16_27, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_28 : List WitnessRow := [
  ((-1,0),2756954505650385605323118691139786628234523701050676794567716217092466885969,309565290051835327686901761)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_28 : verifiedRows 16 w_16_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_29 : List WitnessRow := [
  ((-1,1),2756954505650385605323118690681595528019295951039031535241127309737595577495,0),
  ((-1,2),2756954505650385605323118690865710823551885345083607274766063736057167164627,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_29 : verifiedRows 16 w_16_29 = true := by
  simp only [verifiedRows, w_16_29, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_30 : List WitnessRow := [
  ((-1,3),2756954505650385605323118690874275001076757778043012554138804362038056137810,7263018097682361576652801)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_30 : verifiedRows 16 w_16_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_31 : List WitnessRow := [
  ((-1,4),2756954505650385605323118690774388917905333497078246555415479537906483815506,4835721725488463448440833)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_31 : verifiedRows 16 w_16_31 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_32 : List WitnessRow := [
  ((-1,5),2756954505650385605323118690685900622892474151361522205195250037723490239634,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_32 : verifiedRows 16 w_16_32 = true := by
  simp only [verifiedRows, w_16_32, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_33 : List WitnessRow := [
  ((-1,6),2756954505650385605323118690684540625795407696060638092144369910386105337169,1237260019358475311185921)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_33 : verifiedRows 16 w_16_33 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_34 : List WitnessRow := [
  ((-1,7),2756954505650385605323118690687371415579889372335958128734862502517216453715,3650407882121899893915649)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_34 : verifiedRows 16 w_16_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_35 : List WitnessRow := [
  ((-1,8),2756954505650385605323118690683022781241632251570996106600377787966349452434,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_35 : verifiedRows 16 w_16_35 = true := by
  simp only [verifiedRows, w_16_35, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_36 : List WitnessRow := [
  ((0,1),2756954505650385605323118690683090042900436674451360836385261231108751172689,19342831560579240016543744)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_36 : verifiedRows 16 w_16_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_37 : List WitnessRow := [
  ((0,3),2756954505650385605323118690681597281407932545554888490706078636892492473554,19342868454067387519467524)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_37 : verifiedRows 16 w_16_37 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_38 : List WitnessRow := [
  ((0,5),2756954505650385605323118690683022775712022674955158576939040934278220829782,0),
  ((0,7),2756954505650385605323118690683090020953573351126339285063226159578139403411,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_38 : verifiedRows 16 w_16_38 = true := by
  simp only [verifiedRows, w_16_38, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_39 : List WitnessRow := [
  ((1,1),2756954505650385605323118696529140823572320910492342872202475603039096480913,2475880207770589614051491840)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_39 : verifiedRows 16 w_16_39 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_40 : List WitnessRow := [
  ((1,2),2756954505650385605323118702373675528903465210157963570850366179289538045009,7272462902424224206422272)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_40 : verifiedRows 16 w_16_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_41 : List WitnessRow := [
  ((1,3),2756954505650385605323118690774366628132933505253171941796869720976235762769,1237940094697674492407185664)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_41 : verifiedRows 16 w_16_41 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_42 : List WitnessRow := [
  ((1,4),2756954505650385605323118690684494984402158663899871197585866780327260263517,3645685372645344016335104)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_42 : verifiedRows 16 w_16_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_43 : List WitnessRow := [
  ((1,5),2756954505650385605323118690865755778767070709245813905402537697702309340242,309513362467831889042342144)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_43 : verifiedRows 16 w_16_43 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_44 : List WitnessRow := [
  ((1,6),2756954505650385605323118690774433525091472839709645545457453966923101971604,6054110725094384877961472)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_44 : verifiedRows 16 w_16_44 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_45 : List WitnessRow := [
  ((1,7),2756954505650385605323118690683023124165154740170457138718378288623169115281,309522807344067291966865664)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_45 : verifiedRows 16 w_16_45 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_46 : List WitnessRow := [
  ((2,3),2756954505650385605323118690684473380555227806623062460914428479010554061970,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_46 : verifiedRows 16 w_16_46 = true := by
  simp only [verifiedRows, w_16_46, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_47 : List WitnessRow := [
  ((2,5),2756954505650385605323118690865733821034474072222908051836509915544138892371,7258314178225044896022785)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_47 : verifiedRows 16 w_16_47 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_48 : List WitnessRow := [
  ((2,7),2756954505650385605323118690684584867863903720693225387385168752574333531540,37797522723322821017603)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_48 : verifiedRows 16 w_16_48 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_49 : List WitnessRow := [
  ((3,3),2756954505650385605323118690683045419633400555240093170638107831364821526101,2475880170877101466682720258)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_49 : verifiedRows 16 w_16_49 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_50 : List WitnessRow := [
  ((3,4),2756954505650385605323118690684494968323754534141329951391067853597155333201,1227833733416085683830785)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_50 : verifiedRows 16 w_16_50 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_51 : List WitnessRow := [
  ((3,5),2756954505650385605323118690683022770266196350482394479359808735022921880660,309522825790811365693195009)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_51 : verifiedRows 16 w_16_51 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_52 : List WitnessRow := [
  ((3,6),2756954505650385605323118690683023815699985483367330089296226149259908031569,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_52 : verifiedRows 16 w_16_52 = true := by
  simp only [verifiedRows, w_16_52, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_16_53 : List WitnessRow := [
  ((4,5),2756954505650385605323118691325306532733044061908884072184610077763343291671,1237944798545355694321827841)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_53 : verifiedRows 16 w_16_53 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_16_54 : List WitnessRow := [
  ((5,5),2756954505650385605323118696529051631396801045911905840979847419340292170962,2475880133983613319246839809)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_16_54 : verifiedRows 16 w_16_54 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_0 : List WitnessRow := [
  ((-7,0),2756954505650385605323118690683045425077857102430453460370818271358383916568,0),
  ((-7,1),2756954505650385605323118690683045425077856777753385755499217143125646870232,0),
  ((-7,2),2756954505650385605323118690683045425077856777832574925358492545850345887259,0),
  ((-7,3),2756954505650385605323118690683045425077856777757061504054133636419634169368,0),
  ((-7,4),2756954505650385605323118690683045425077856792966392207857180343016014054941,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_0 : verifiedRows 17 w_17_0 = true := by
  simp only [verifiedRows, w_17_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_1 : List WitnessRow := [
  ((-7,5),2756954505650385605323118690683045425077856777754585307641571565046994667032,0),
  ((-7,6),2756954505650385605323118690683045425077856777911822430691653339500930770520,0),
  ((-7,7),2756954505650385605323118690683045425077856777753366110380861714979793241630,0),
  ((-7,8),2756954505650385605323118690683045425077856787895789504710520563379733378584,0),
  ((-7,9),2756954505650385605323118690683045425077856777753404800878200473000862123736,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_1 : verifiedRows 17 w_17_1 = true := by
  simp only [verifiedRows, w_17_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_2 : List WitnessRow := [
  ((-7,10),2756954505650385605323118690683045425077856777754584702885837709890934388313,0),
  ((-7,11),2756954505650385605323118690683045425077856777753404796080912674216726333208,0),
  ((-7,12),2756954505650385605323118690683045425077856777991089586006174721475080193560,0),
  ((-6,-1),2756954505650385605323118690683045425162927694004611521680585599570834195992,0),
  ((-6,0),2756954505650385605323118690683045425162927714206554729920485219910048384472,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_2 : verifiedRows 17 w_17_2 = true := by
  simp only [verifiedRows, w_17_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_3 : List WitnessRow := [
  ((-6,1),2756954505650385605323118690683045425077877546860333835386680051833048761945,0),
  ((-6,2),2756954505650385605323118690683045425077898645640619115803337755323997193689,0),
  ((-6,3),2756954505650385605323118690683045425081845450509387978686255462200714819031,0),
  ((-6,4),2756954505650385605323118690683045425080515897913364704602254758602596005399,0),
  ((-6,5),2756954505650385605323118690683045425077880143010040030774708286757724325339,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_3 : verifiedRows 17 w_17_3 = true := by
  simp only [verifiedRows, w_17_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_4 : List WitnessRow := [
  ((-6,6),2756954505650385605323118690683045425077877562390273796565936011709547644568,0),
  ((-6,7),2756954505650385605323118690683045425079186005668646540306649714125422040535,0),
  ((-6,8),2756954505650385605323118690683045425080515233822887176816599487875672798807,0),
  ((-6,9),2756954505650385605323118690683045425077857756617314876013792427303690663384,0),
  ((-6,10),2756954505650385605323118690683045425077857112491096059552046247965192193499,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_4 : verifiedRows 17 w_17_4 = true := by
  simp only [verifiedRows, w_17_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_5 : List WitnessRow := [
  ((-6,11),2756954505650385605323118690683045425077877546939524526069395621325192394200,0),
  ((-5,-2),2756954505650385605323118690683045430522478499499849398074174936241429120536,0),
  ((-5,-1),2756954505650385605323118690683046470427925975190485870893303740029842589144,0),
  ((-5,0),2756954505650385605323118690683045430525033099328824816260467750603126040023,0),
  ((-5,1),2756954505650385605323118690683045425334398749346903575825630890300083631639,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_5 : verifiedRows 17 w_17_5 = true := by
  simp only [verifiedRows, w_17_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_6 : List WitnessRow := [
  ((-5,2),2756954505650385605323118690683045425503188643015405399829368350768398951830,0),
  ((-5,3),2756954505650385605323118690683045430522353549790981092020977360341372593750,0),
  ((-5,4),2756954505650385605323118690683045425162927364334988750523698243981306062297,0),
  ((-5,5),2756954505650385605323118690683045425162906290910152980728659531333147395544,0),
  ((-5,6),2756954505650385605323118690683045425077835678897489101999567341118774142422,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_6 : verifiedRows 17 w_17_6 = true := by
  simp only [verifiedRows, w_17_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_7 : List WitnessRow := [
  ((-5,7),2756954505650385605323118690683045425162906270864209258095316939505942766998,0),
  ((-5,8),2756954505650385605323118690683045425079185676079508912359838847290937275798,0),
  ((-5,9),2756954505650385605323118690683045425083214898600169534652325929027915834774,0),
  ((-5,10),2756954505650385605323118690683045425081907742779417091243546654344293738139,0),
  ((-5,11),2756954505650385605323118690683045425164256628062694005636148990272255649177,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_7 : verifiedRows 17 w_17_7 = true := by
  simp only [verifiedRows, w_17_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_8 : List WitnessRow := [
  ((-4,-3),2756954505650385605323118690683047167748949140798124863448274820414512137752,0),
  ((-4,-2),2756954505650385605323118690685899920632080338526086099203533969964339918551,0),
  ((-4,-1),2756954505650385605323118690684472672684183352355595716856732166455314703831,0),
  ((-4,0),2756954505650385605323118690683045424992807269506171138702762453309069030805,0),
  ((-4,1),2756954505650385605323118690683045773440580230178981015248197081698085197205,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_8 : verifiedRows 17 w_17_8 = true := by
  simp only [verifiedRows, w_17_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_9 : List WitnessRow := [
  ((-4,2),2756954505650385605323118690683067736795811309657042978297862719234094495189,0),
  ((-4,3),2756954505650385605323118690683067731181152914555651562914214740234797671829,0),
  ((-4,4),2756954505650385605323118690683046818788010767253750856780990873877602194837,0),
  ((-4,5),2756954505650385605323118690683046127504382362535562712634989804589072078424,0),
  ((-4,6),2756954505650385605323118690683112338117459696630842541660575018673453237653,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_9 : verifiedRows 17 w_17_9 = true := by
  simp only [verifiedRows, w_17_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_10 : List WitnessRow := [
  ((-4,7),2756954505650385605323118690683067731526772313611313771714405884232792900952,0),
  ((-4,8),2756954505650385605323118690683045425254623002257654769395927571304447300950,0),
  ((-4,9),2756954505650385605323118690683045430521024321713471883899014740200090326357,0),
  ((-4,10),2756954505650385605323118690683046470423979499987489336333840594288082244949,0),
  ((-3,-3),2756954505650385605323118690687328213757288061273894904377786826454261134937,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_10 : verifiedRows 17 w_17_10 = true := by
  simp only [verifiedRows, w_17_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_11 : List WitnessRow := [
  ((-3,-2),2756954505650385605323118690774389272135310876565719370754652781585028970009,0),
  ((-3,-1),2756954505650385605323118690684472672684121379372526386126436255044651013720,0),
  ((-3,0),2756954505650385605323118690683090734359543614611310228886713316601884919192,0),
  ((-3,1),2756954505650385605323118690683090021122365840630110534327797290010248562133,0),
  ((-3,2),2756954505650385605323118690684472667239623628789095392421519758547368895768,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_11 : verifiedRows 17 w_17_11 = true := by
  simp only [verifiedRows, w_17_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_12 : List WitnessRow := [
  ((-3,3),2756954505650385605323118690683090026483224146669073869970700692831367152916,0),
  ((-3,4),2756954505650385605323118690683067725824384546592706485503298061785682232661,0),
  ((-3,5),2756954505650385605323118690683068068741239796358604479469019154656823166295,0),
  ((-3,6),2756954505650385605323118690684474763465445209734667201677958485981243983444,0),
  ((-3,7),2756954505650385605323118690683134627974991964222814913676956381165049169173,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_12 : verifiedRows 17 w_17_12 = true := by
  simp only [verifiedRows, w_17_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_13 : List WitnessRow := [
  ((-3,8),2756954505650385605323118690683045778885159759436696011337182722831934899476,0),
  ((-3,9),2756954505650385605323118690683046818874431675773630853375985535140542899476,0),
  ((-3,10),2756954505650385605323118690683067742157937823977081395255334701457328391574,0),
  ((-2,-2),2756954505650385605323118690774388928964511096397686051333639870629581772374,0),
  ((-2,-1),2756954505650385605323118690686011070209157735334511825168041402291708315030,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_13 : verifiedRows 17 w_17_13 = true := by
  simp only [verifiedRows, w_17_13, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_14 : List WitnessRow := [
  ((-2,0),2756954505650385605323118690683045076542271033191703292283191755181753455828,0),
  ((-2,1),2756954505650385605323118690687328213503405838519422430712537528617898423573,0),
  ((-2,2),2756954505650385605323118690684472672856961898023597503937708090425049429267,0),
  ((-2,3),2756954505650385605323118690683045430522374004280458033496892760603832956117,0),
  ((-2,4),2756954505650385605323118690683045419546917993344906060227999894497479439571,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_14 : verifiedRows 17 w_17_14 = true := by
  simp only [verifiedRows, w_17_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_15 : List WitnessRow := [
  ((-2,5),2756954505650385605323118690684472367962590370567615321619020557307161162963,2441463544827109110252032)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_15 : verifiedRows 17 w_17_15 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_16 : List WitnessRow := [
  ((-2,6),2756954505650385605323118690684473032193812797714665927447572548805347591380,0),
  ((-2,7),2756954505650385605323118690683136370219360597092202995059202124808726074707,0),
  ((-2,8),2756954505650385605323118690683045419632009679098002428893328316235350357203,0),
  ((-2,9),2756954505650385605323118690683112321782534349490817371463085112098053514454,0),
  ((-1,-1),2756954505650385605323118690683045419552213801487022862985917322709812983124,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_16 : verifiedRows 17 w_17_16 = true := by
  simp only [verifiedRows, w_17_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_17 : List WitnessRow := [
  ((-1,0),2756954505650385605323118690683090037459905838910486679949034582323912336534,0),
  ((-1,1),2756954505650385605323118690683068074358557630984984746839447580084452013398,0),
  ((-1,2),2756954505650385605323118690683045071097815799611898571817807306672033318034,0),
  ((-1,3),2756954505650385605323118690683045425077814590107341564661186050077211059539,0),
  ((-1,4),2756954505650385605323118690683045419546897219086849563284964463180732245203,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_17 : verifiedRows 17 w_17_17 = true := by
  simp only [verifiedRows, w_17_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_18 : List WitnessRow := [
  ((-1,5),2756954505650385605323118690683068068831626661177315992285399429175556527570,1232537653158180154310657)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_18 : verifiedRows 17 w_17_18 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_19 : List WitnessRow := [
  ((-1,6),2756954505650385605323118690683068776783815661508438050813514474727381214483,1237260019357375799558145)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_19 : verifiedRows 17 w_17_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_20 : List WitnessRow := [
  ((-1,7),2756954505650385605323118690683045424992786201151937765094817774571028821203,0),
  ((-1,8),2756954505650385605323118690683045419546939406657262745512711105573959578770,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_20 : verifiedRows 17 w_17_20 = true := by
  simp only [verifiedRows, w_17_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_21 : List WitnessRow := [
  ((-1,9),2756954505650385605323118690683046122059989436276585023900978470787757192339,309527511263807187430998017)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_21 : verifiedRows 17 w_17_21 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_22 : List WitnessRow := [
  ((0,1),2756954505650385605323118690683090718020672770895945206228726303124372939921,0),
  ((0,2),2756954505650385605323118690683045076627362399181270119636018313228970701971,0),
  ((0,3),2756954505650385605323118690683045071184174086029938996026398363080698438930,0),
  ((0,4),2756954505650385605323118690683090021037335813719102555167724168560249767251,0),
  ((0,5),2756954505650385605323118690683045435881801158305747519325932063263346750675,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_22 : verifiedRows 17 w_17_22 = true := by
  simp only [verifiedRows, w_17_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_23 : List WitnessRow := [
  ((0,6),2756954505650385605323118690683045419548246886918577703930042434807626278098,20551849613914237739139073)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_23 : verifiedRows 17 w_17_23 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_24 : List WitnessRow := [
  ((0,7),2756954505650385605323118690683045419973599870922782735173497489061550068882,20551868060658311448821762)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_24 : verifiedRows 17 w_17_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_25 : List WitnessRow := [
  ((0,8),2756954505650385605323118690683046470340218340621247129349933783263704859794,0),
  ((1,1),2756954505650385605323118690683067725736634389793354129927103517483105601042,0),
  ((1,2),2756954505650385605323118690684472678215081247262788149649885539382402041108,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_25 : verifiedRows 17 w_17_25 = true := by
  simp only [verifiedRows, w_17_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_26 : List WitnessRow := [
  ((1,3),2756954505650385605323118690683112321961979804327713018204366350750443189460,6054092349844955252916480)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_26 : verifiedRows 17 w_17_26 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_27 : List WitnessRow := [
  ((1,4),2756954505650385605323118690683045773527000509706439832753687769923765490964,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_27 : verifiedRows 17 w_17_27 = true := by
  simp only [verifiedRows, w_17_27, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_28 : List WitnessRow := [
  ((1,5),2756954505650385605323118690683046121889743768141537586523851663456465409430,309513362467832988553969920)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_28 : verifiedRows 17 w_17_28 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_29 : List WitnessRow := [
  ((1,6),2756954505650385605323118690683134628058671015167238411817372973005444322450,2441481991571182819737856)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_29 : verifiedRows 17 w_17_29 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_30 : List WitnessRow := [
  ((1,7),2756954505650385605323118690683046829763467422234958551565750606361028551826,316738620079831317684945152)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_30 : verifiedRows 17 w_17_30 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_31 : List WitnessRow := [
  ((1,8),2756954505650385605323118690683046121974814993617901880126482871123040085330,0),
  ((2,2),2756954505650385605323118690687327179128730663743926200676629185120952226968,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_31 : verifiedRows 17 w_17_31 = true := by
  simp only [verifiedRows, w_17_31, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_32 : List WitnessRow := [
  ((2,3),2756954505650385605323118690683067725743405139985994440521433580900904158354,6049369912148916516814849)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_32 : verifiedRows 17 w_17_32 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_33 : List WitnessRow := [
  ((2,4),2756954505650385605323118690683045789864542130736783307963476346444345861266,0),
  ((2,5),2756954505650385605323118690683090026568295377213603677056957974026579428500,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_33 : verifiedRows 17 w_17_33 = true := by
  simp only [verifiedRows, w_17_33, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_34 : List WitnessRow := [
  ((2,6),2756954505650385605323118690683090021044043967165370961351164452440753648786,6054110796589028996022273)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_34 : verifiedRows 17 w_17_34 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_35 : List WitnessRow := [
  ((2,7),2756954505650385605323118690683045424995423877897850240248178656884788373140,0),
  ((3,3),2756954505650385605323118690683045436223433512113879448419401206004628411666,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_35 : verifiedRows 17 w_17_35 = true := by
  simp only [verifiedRows, w_17_35, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_36 : List WitnessRow := [
  ((3,4),2756954505650385605323118690683047194459785391417760475791330201109772707349,316738601633087243992301569)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_36 : verifiedRows 17 w_17_36 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_37 : List WitnessRow := [
  ((3,5),2756954505650385605323118690683045773525650177942749712624628598433607926995,0),
  ((3,6),2756954505650385605323118690683045419633317483641483745047033761757811520853,0),
  ((3,7),2756954505650385605323118690683045425161576712959879143337008615254334989523,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_37 : verifiedRows 17 w_17_37 = true := by
  simp only [verifiedRows, w_17_37, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_38 : List WitnessRow := [
  ((4,4),2756954505650385605323118690683045430521066184527684996523288796736033203410,2786574106518061164565364737)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_38 : verifiedRows 17 w_17_38 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_39 : List WitnessRow := [
  ((4,5),2756954505650385605323118690683046470510358215865039345187318205234728232212,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_39 : verifiedRows 17 w_17_39 = true := by
  simp only [verifiedRows, w_17_39, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_40 : List WitnessRow := [
  ((4,6),2756954505650385605323118690683068068827659741858969846521226721082123052179,6049388646556022689759489)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_40 : verifiedRows 17 w_17_40 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_17_41 : List WitnessRow := [
  ((5,5),2756954505650385605323118690683067731271561187617431448667873968354061800981,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_41 : verifiedRows 17 w_17_41 = true := by
  simp only [verifiedRows, w_17_41, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_17_42 : List WitnessRow := [
  ((5,6),2756954505650385605323118690684472683574506459244843208746759378012275029394,309527566604039408576430081)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_17_42 : verifiedRows 17 w_17_42 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_18_0 : List WitnessRow := [
  ((-6,1),2756954505650385605323118690683045425077856777753347065075683094321892271640,0),
  ((-6,5),2756954505650385605323118690683045425077856777753366105657342596479621371416,0),
  ((-6,7),2756954505650385605323118690683045425077856777753347972065267768067164051032,0),
  ((-6,11),2756954505650385605323118690683045425077856777753347367309443840991620601432,0),
  ((-5,-1),2756954505650385605323118690683045425077877546940800259134973614122218915352,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_0 : verifiedRows 18 w_18_0 = true := by
  decide +kernel

private def w_18_1 : List WitnessRow := [
  ((-5,0),2756954505650385605323118690683045425077898316127016094153576900366463772183,0),
  ((-5,1),2756954505650385605323118690683045425077856787972560841822301318542478898712,0),
  ((-5,2),2756954505650385605323118690683045425077856782822730561807437390153734801047,0),
  ((-5,3),2756954505650385605323118690683045425077858075906770815991711972752774755864,0),
  ((-5,4),2756954505650385605323118690683045425077857102429137846768053624825005831639,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_1 : verifiedRows 18 w_18_1 = true := by
  simp only [verifiedRows, w_18_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_2 : List WitnessRow := [
  ((-5,5),2756954505650385605323118690683045425077856788051769949587827552318176470551,0),
  ((-5,6),2756954505650385605323118690683045425077856782823930123105140640404889237019,0),
  ((-5,7),2756954505650385605323118690683045425077856782822865668933872379560911279575,0),
  ((-5,8),2756954505650385605323118690683045425077856787894532217357078635887034467863,0),
  ((-5,9),2756954505650385605323118690683045425077856777832574623642447866296289834584,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_2 : verifiedRows 18 w_18_2 = true := by
  simp only [verifiedRows, w_18_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_3 : List WitnessRow := [
  ((-5,10),2756954505650385605323118690683045425077856777911783745059678775052517606935,0),
  ((-5,11),2756954505650385605323118690683045425077856782905634161045955200042760246743,0),
  ((-4,-1),2756954505650385605323118690683045425418180678056541321768343647849742956055,0),
  ((-4,1),2756954505650385605323118690683045425077898640646768997400008221579254785622,0),
  ((-4,3),2756954505650385605323118690683045425079186325116635874625678862879301920150,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_3 : verifiedRows 18 w_18_3 = true := by
  simp only [verifiedRows, w_18_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_4 : List WitnessRow := [
  ((-4,5),2756954505650385605323118690683045425077919080165837964809128460294742697369,0),
  ((-4,7),2756954505650385605323118690683045425077856772609744278212074153429224486359,0),
  ((-4,9),2756954505650385605323118690683045425077857107262094743273510333160124671382,0),
  ((-4,11),2756954505650385605323118690683045425077877881600539357686092145059851756950,0),
  ((-3,-2),2756954505650385605323118690683045430534337375852644317052718999003557889496,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_4 : verifiedRows 18 w_18_4 = true := by
  simp only [verifiedRows, w_18_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_5 : List WitnessRow := [
  ((-3,-1),2756954505650385605323118690683045430523682782698892136873469747311754708504,0),
  ((-3,1),2756954505650385605323118690683045425077835678896251162250746403746118718998,0),
  ((-3,2),2756954505650385605323118690683045425163031215420712785023571124804048475542,0),
  ((-3,4),2756954505650385605323118690683045425077835678897547432739448683645703914837,0),
  ((-3,5),2756954505650385605323118690683045425077856448162913464075506567382757627285,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_5 : verifiedRows 18 w_18_5 = true := by
  simp only [verifiedRows, w_18_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_6 : List WitnessRow := [
  ((-3,7),2756954505650385605323118690683045425077857751229759930490617257944684000597,0),
  ((-3,8),2756954505650385605323118690683045425081866853601427468434708599875554338389,0),
  ((-3,10),2756954505650385605323118690683045425080535678491767648180695931032680879445,0),
  ((-2,-1),2756954505650385605323118690683045441411389940060414502504536816536585852502,0),
  ((-2,1),2756954505650385605323118690683045425333069521269377135864409924355803665688,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_6 : verifiedRows 18 w_18_6 = true := by
  simp only [verifiedRows, w_18_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_7 : List WitnessRow := [
  ((-2,3),2756954505650385605323118690683045425162906275933534730886410589617054369045,0),
  ((-2,5),2756954505650385605323118690683045425080494139882967689768710027655414641940,0),
  ((-2,7),2756954505650385605323118690683045425077856772680248529703281226445896115477,0),
  ((-2,9),2756954505650385605323118690683045425080556772441611202258431398270775412244,0),
  ((-1,-1),2756954505650385605323118690683045425250635318348329208863556561543354205525,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_7 : verifiedRows 18 w_18_7 = true := by
  simp only [verifiedRows, w_18_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_8 : List WitnessRow := [
  ((-1,0),2756954505650385605323118690683045425079269087488984874882013320349136798932,0),
  ((-1,1),2756954505650385605323118690683045425249306105486322294621269278773516010771,0),
  ((-1,2),2756954505650385605323118690683045425333047778683498895250952616049155859669,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_8 : verifiedRows 18 w_18_8 = true := by
  simp only [verifiedRows, w_18_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_9 : List WitnessRow := [
  ((-1,3),2756954505650385605323118690683045425079188596824444267574107765271723857428,7253573364716622286225409)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_9 : verifiedRows 18 w_18_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_18_10 : List WitnessRow := [
  ((-1,4),2756954505650385605323118690683045425081823362803140104456024777410599011669,0),
  ((-1,5),2756954505650385605323118690683045425080494459327146489615021202745092293844,0),
  ((-1,6),2756954505650385605323118690683045425077835684044844097096910376202872632595,0),
  ((-1,7),2756954505650385605323118690683045425077918770856576343605448774203746104723,0),
  ((-1,8),2756954505650385605323118690683045425077919080164580063176785860889930450131,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_10 : verifiedRows 18 w_18_10 = true := by
  simp only [verifiedRows, w_18_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_11 : List WitnessRow := [
  ((-1,9),2756954505650385605323118690683045425079206774856060722890551700371192763733,0),
  ((0,1),2756954505650385605323118690683045425077877541790930693608033705881384072408,0),
  ((0,5),2756954505650385605323118690683045425077898645718569741306820111793784968468,0),
  ((0,7),2756954505650385605323118690683045425077877552008868137477013446446973531347,0),
  ((1,1),2756954505650385605323118690683045425079227214453139543727169009874297238803,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_11 : verifiedRows 18 w_18_11 = true := by
  simp only [verifiedRows, w_18_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_12 : List WitnessRow := [
  ((1,2),2756954505650385605323118690683045425248039499744702789714399206948786226515,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_12 : verifiedRows 18 w_18_12 = true := by
  simp only [verifiedRows, w_18_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_13 : List WitnessRow := [
  ((1,3),2756954505650385605323118690683045425247998311162114285288783896899492590804,6058814716327824898130176)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_13 : verifiedRows 18 w_18_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_18_14 : List WitnessRow := [
  ((1,4),2756954505650385605323118690683045425077836327933416507250699414487493067987,0),
  ((1,5),2756954505650385605323118690683045425077877546940780297763277600888219317780,0),
  ((1,6),2756954505650385605323118690683045425081844456588394476510306954145445533013,0),
  ((1,7),2756954505650385605323118690683045425079185681308548607091706522515100759573,0),
  ((1,8),2756954505650385605323118690683045425077919085315648576165340268026146665683,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_14 : verifiedRows 18 w_18_14 = true := by
  simp only [verifiedRows, w_18_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_15 : List WitnessRow := [
  ((2,3),2756954505650385605323118690683045425247997961372233624388178553026444342486,0),
  ((2,5),2756954505650385605323118690683045425079186000600519721959665606854593557715,0),
  ((2,7),2756954505650385605323118690683045425079206774934089928649574465133511271638,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_15 : verifiedRows 18 w_18_15 = true := by
  simp only [verifiedRows, w_18_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_18_16 : List WitnessRow := [
  ((3,4),2756954505650385605323118690683045425077879499203170742200121718399963575507,28352646487919846096897)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_16 : verifiedRows 18 w_18_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_18_17 : List WitnessRow := [
  ((3,5),2756954505650385605323118690683045425079185676159997068218460267963899540755,28352646486820334338817)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_17 : verifiedRows 18 w_18_17 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_18_18 : List WitnessRow := [
  ((3,7),2756954505650385605323118690683045425077856458305395198299297543824019113303,0),
  ((4,5),2756954505650385605323118690683045425077856448087439020735646291148783301844,0),
  ((4,7),2756954505650385605323118690683045425081844456667603579479641430292730041814,0),
  ((5,5),2756954505650385605323118690683045425080515568324247340331229122318001329749,0),
  ((5,6),2756954505650385605323118690683045425162927688929036804073096566776079136020,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_18_18 : verifiedRows 18 w_18_18 = true := by
  simp only [verifiedRows, w_18_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_0 : List WitnessRow := [
  ((-5,0),2756954505650385605323118690683045425077856777755823247386861680033591035416,0),
  ((-5,1),2756954505650385605323118690683045425077856777753346762992973079157391066648,0),
  ((-5,2),2756954505650385605323118690683045425077856777753347065075701390402610378456,0),
  ((-5,3),2756954505650385605323118690683045425077856777753346767573530216960427943513,0),
  ((-5,4),2756954505650385605323118690683045425077856777753366110379816602857998751257,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_0 : verifiedRows 19 w_19_0 = true := by
  simp only [verifiedRows, w_19_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_1 : List WitnessRow := [
  ((-5,5),2756954505650385605323118690683045425077856777753346767567747599437987685914,0),
  ((-5,6),2756954505650385605323118690683045425077856777753347065223383715118927943192,0),
  ((-5,7),2756954505650385605323118690683045425077856777753346762991856186450893973016,0),
  ((-5,8),2756954505650385605323118690683045425077856777753385457917494685482476472088,0),
  ((-5,9),2756954505650385605323118690683045425077856777753346762991821287950754879002,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_1 : verifiedRows 19 w_19_1 = true := by
  simp only [verifiedRows, w_19_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_2 : List WitnessRow := [
  ((-5,10),2756954505650385605323118690683045425077856777753346767566595518440260601433,0),
  ((-5,11),2756954505650385605323118690683045425077856777753346762918033462833996731992,0),
  ((-5,12),2756954505650385605323118690683045425077856777753347669837217590333491217944,0),
  ((-4,-1),2756954505650385605323118690683045425077856782823949466062495762997821670936,0),
  ((-4,0),2756954505650385605323118690683045425077856782823948861529131638848804451991,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_2 : verifiedRows 19 w_19_2 = true := by
  simp only [verifiedRows, w_19_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_3 : List WitnessRow := [
  ((-4,1),2756954505650385605323118690683045425077856777754623090926865837730027107800,0),
  ((-4,2),2756954505650385605323118690683045425077856777758298225638684021720324339160,0),
  ((-4,3),2756954505650385605323118690683045425077856777832594263448086979875419813401,0),
  ((-4,4),2756954505650385605323118690683045425077856778070297796223424809209083827671,0),
  ((-4,5),2756954505650385605323118690683045425077856777758356249431806475434096166359,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_3 : verifiedRows 19 w_19_3 = true := by
  simp only [verifiedRows, w_19_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_4 : List WitnessRow := [
  ((-4,6),2756954505650385605323118690683045425077856777755822638202720024206761625047,0),
  ((-4,7),2756954505650385605323118690683045425077856777754584419467719326661213267416,0),
  ((-4,8),2756954505650385605323118690683045425077856777754585000612827727632539948567,0),
  ((-4,9),2756954505650385605323118690683045425077856777753424134024049186198715729627,0),
  ((-4,10),2756954505650385605323118690683045425077856777753366100938434029228862309848,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_4 : verifiedRows 19 w_19_4 = true := by
  simp only [verifiedRows, w_19_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_5 : List WitnessRow := [
  ((-4,11),2756954505650385605323118690683045425077856777754623988249149383664312878808,0),
  ((-3,-2),2756954505650385605323118690683045425077857102271977797248082636035445589528,0),
  ((-3,-1),2756954505650385605323118690683045425077877546939543566505714951907103045144,0),
  ((-3,0),2756954505650385605323118690683045425077858400505848005669579972771068077783,0),
  ((-3,1),2756954505650385605323118690683045425077856783061633353715928505246663407063,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_5 : verifiedRows 19 w_19_5 = true := by
  simp only [verifiedRows, w_19_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_6 : List WitnessRow := [
  ((-3,2),2756954505650385605323118690683045425077856787893293979510080713544194418262,0),
  ((-3,3),2756954505650385605323118690683045425077857426789196489817673893870335260120,0),
  ((-3,4),2756954505650385605323118690683045425077856782824046491655399555023897208214,0),
  ((-3,5),2756954505650385605323118690683045425077856787893294579251813269905342297559,0),
  ((-3,6),2756954505650385605323118690683045425077856777752089173035665146104149534166,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_6 : verifiedRows 19 w_19_6 = true := by
  simp only [verifiedRows, w_19_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_7 : List WitnessRow := [
  ((-3,7),2756954505650385605323118690683045425077856787893293974790055821012315764119,0),
  ((-3,8),2756954505650385605323118690683045425077856777991011600547415622119686497687,0),
  ((-3,9),2756954505650385605323118690683045425077856777992249550031488020192052471191,0),
  ((-3,10),2756954505650385605323118690683045425077856777833832208284678709958994920856,0),
  ((-3,11),2756954505650385605323118690683045425077856803185587539254777593518675035608,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_7 : verifiedRows 19 w_19_7 = true := by
  simp only [verifiedRows, w_19_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_8 : List WitnessRow := [
  ((-2,-2),2756954505650385605323118690683045425079186010819753427165530202124199233048,0),
  ((-2,-1),2756954505650385605323118690683045425079186010741724202590793011866419951192,0),
  ((-2,0),2756954505650385605323118690683045425077856777675336885877605081792611452247,0),
  ((-2,1),2756954505650385605323118690683045425077857751309027675955663173574213326165,0),
  ((-2,2),2756954505650385605323118690683045425077919090464280489862528561167602644504,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_8 : verifiedRows 19 w_19_8 = true := by
  simp only [verifiedRows, w_19_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_9 : List WitnessRow := [
  ((-2,3),2756954505650385605323118690683045425077919100447029273391161202850469078422,0),
  ((-2,4),2756954505650385605323118690683045425077857426711226521496447136290039227733,0),
  ((-2,5),2756954505650385605323118690683045425077857102510803803474049746520535553367,0),
  ((-2,6),2756954505650385605323118690683045425077877546860295145035761480196150355286,0),
  ((-2,7),2756954505650385605323118690683045425077939854824947730152981646148269073816,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_9 : verifiedRows 19 w_19_9 = true := by
  simp only [verifiedRows, w_19_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_10 : List WitnessRow := [
  ((-2,8),2756954505650385605323118690683045425077856782823948870896618590755897038165,0),
  ((-2,9),2756954505650385605323118690683045425077856787894628936067750819479418393941,0),
  ((-2,10),2756954505650385605323118690683045425077857102270662174275524345073390941719,0),
  ((-1,-1),2756954505650385605323118690683045425077877551932135490711537632551643207130,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_10 : verifiedRows 19 w_19_10 = true := by
  simp only [verifiedRows, w_19_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_11 : List WitnessRow := [
  ((-1,0),2756954505650385605323118690683045425077857112491095176689703403292297086357,309579457151283936622542849)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_11 : verifiedRows 19 w_19_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_19_12 : List WitnessRow := [
  ((-1,1),2756954505650385605323118690683045425077857751466206487520714728656774448474,0),
  ((-1,2),2756954505650385605323118690683045425077877546860295447267216388251523835160,0),
  ((-1,3),2756954505650385605323118690683045425077857102191415268910031559334486168917,0),
  ((-1,4),2756954505650385605323118690683045425077857766441567435534612245922149385493,0),
  ((-1,5),2756954505650385605323118690683045425077856777672861312754026362128098481492,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_12 : verifiedRows 19 w_19_12 = true := by
  simp only [verifiedRows, w_19_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_13 : List WitnessRow := [
  ((-1,6),2756954505650385605323118690683045425078002161987376163135085172699189302549,4859333630800441185992705)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_13 : verifiedRows 19 w_19_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_19_14 : List WitnessRow := [
  ((-1,7),2756954505650385605323118690683045425077856787894532212337258114624308204884,0),
  ((-1,8),2756954505650385605323118690683045425077856793202896481415235164917623522580,0),
  ((-1,9),2756954505650385605323118690683045425077856798116222468899531931730911266197,0),
  ((-1,10),2756954505650385605323118690683045425077857751546730911293393192249829443092,0),
  ((0,1),2756954505650385605323118690683045425077856792884668812926910256164759495956,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_14 : verifiedRows 19 w_19_14 = true := by
  simp only [verifiedRows, w_19_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_15 : List WitnessRow := [
  ((0,2),2756954505650385605323118690683045425077857102352385871363407194584341636372,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_15 : verifiedRows 19 w_19_15 = true := by
  simp only [verifiedRows, w_19_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_16 : List WitnessRow := [
  ((0,3),2756954505650385605323118690683045425077857102273254413391580372745360065811,22969645912911275060363269)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_16 : verifiedRows 19 w_19_16 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_19_17 : List WitnessRow := [
  ((0,4),2756954505650385605323118690683045425077857107262036412531251375762189141270,0),
  ((0,5),2756954505650385605323118690683045425077857427109843204701606337523497919893,0),
  ((0,6),2756954505650385605323118690683045425077856787893293974713926405419294881044,0),
  ((0,7),2756954505650385605323118690683045425077856787972522458572796373235970172180,0),
  ((0,8),2756954505650385605323118690683045425077856782823948861524520238565960025364,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_17 : verifiedRows 19 w_19_17 = true := by
  simp only [verifiedRows, w_19_17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_18 : List WitnessRow := [
  ((0,9),2756954505650385605323118690683045425077856782823968506567917187301219075478,0),
  ((1,1),2756954505650385605323118690683045425077856777832594560958291699559214437717,0),
  ((1,2),2756954505650385605323118690683045425077857102191453958965820252966993626388,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_18 : verifiedRows 19 w_19_18 = true := by
  simp only [verifiedRows, w_19_18, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_19 : List WitnessRow := [
  ((1,3),2756954505650385605323118690683045425077858075842416365199950128483491202455,6063537082810694543343872)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_19 : verifiedRows 19 w_19_19 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_19_20 : List WitnessRow := [
  ((1,4),2756954505650385605323118690683045425077857102191414669170731509649107146069,0),
  ((1,5),2756954505650385605323118690683045425077856787972599522722703726029709858197,0),
  ((1,6),2756954505650385605323118690683045425077856792963896687378008093274360075605,0),
  ((1,7),2756954505650385605323118690683045425077856782823948852007171219032469239127,0),
  ((1,8),2756954505650385605323118690683045425077856803105120520266964283690508174614,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_20 : verifiedRows 19 w_19_20 = true := by
  simp only [verifiedRows, w_19_20, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_21 : List WitnessRow := [
  ((1,9),2756954505650385605323118690683045425077856778070278756007258893120129565974,0),
  ((2,2),2756954505650385605323118690683045425077898316130671271628128785688456946964,0),
  ((2,3),2756954505650385605323118690683045425077919100531150553721292505984689079636,0),
  ((2,4),2756954505650385605323118690683045425077856788051769642926827939566645507543,0),
  ((2,5),2756954505650385605323118690683045425077856777753366110381978594352531596822,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_21 : verifiedRows 19 w_19_21 = true := by
  simp only [verifiedRows, w_19_21, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_22 : List WitnessRow := [
  ((2,6),2756954505650385605323118690683045425077857102431595290656410718217383011732,0),
  ((2,7),2756954505650385605323118690683045425077857102349872207551073402455030842708,0),
  ((2,8),2756954505650385605323118690683045425077856788055483769629588322833281930645,0),
  ((3,3),2756954505650385605323118690683045425077857102271939111473091501852259354006,0),
  ((3,4),2756954505650385605323118690683045425077856777757157297027616901346795808020,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_22 : verifiedRows 19 w_19_22 = true := by
  simp only [verifiedRows, w_19_22, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_23 : List WitnessRow := [
  ((3,5),2756954505650385605323118690683045425077856782823929513915252659391882425815,0),
  ((3,6),2756954505650385605323118690683045425077857751386978612991273407198518400533,0),
  ((3,7),2756954505650385605323118690683045425077856792965153653904450976945041397077,0),
  ((3,8),2756954505650385605323118690683045425077856782823969106164345890673599272212,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_23 : verifiedRows 19 w_19_23 = true := by
  simp only [verifiedRows, w_19_23, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_24 : List WitnessRow := [
  ((4,4),2756954505650385605323118690683045425077856778387191703204434026620891260182,3096059134786150306966340097)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_24 : verifiedRows 19 w_19_24 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_19_25 : List WitnessRow := [
  ((4,5),2756954505650385605323118690683045425077856777755802993305707207081703859476,0),
  ((4,6),2756954505650385605323118690683045425077856787893293979436293169974353429780,0),
  ((4,7),2756954505650385605323118690683045425077856782823949763425108828025582093588,0),
  ((5,5),2756954505650385605323118690683045425077856777759574846359334469796732691797,0),
  ((5,6),2756954505650385605323118690683045425077856777831317335552289937182722196949,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_25 : verifiedRows 19 w_19_25 = true := by
  simp only [verifiedRows, w_19_25, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_19_26 : List WitnessRow := [
  ((5,7),2756954505650385605323118690683045425077858400352304443864693853216319296853,0),
  ((6,6),2756954505650385605323118690683045425077898316128253727017661088741251966359,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_19_26 : verifiedRows 19 w_19_26 = true := by
  simp only [verifiedRows, w_19_26, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_0 : List WitnessRow := [
  ((-4,1),2756954505650385605323118690683045425077856777753346762844247058284130960920,0),
  ((-4,3),2756954505650385605323118690683045425077856777753346762847687249847535113882,0),
  ((-4,5),2756954505650385605323118690683045425077856777753346762847687799605496755801,0),
  ((-4,7),2756954505650385605323118690683045425077856777753346762844246209461154584157,0),
  ((-4,9),2756954505650385605323118690683045425077856777753346762844246209602888242970,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_0 : verifiedRows 20 w_20_0 = true := by
  simp only [verifiedRows, w_20_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_1 : List WitnessRow := [
  ((-4,11),2756954505650385605323118690683045425077856777753346762844264223928383538905,0),
  ((-3,-1),2756954505650385605323118690683045425077856777758298825237436301439916934680,0),
  ((-3,0),2756954505650385605323118690683045425077856777754585005187602806462878680536,0),
  ((-3,1),2756954505650385605323118690683045425077856777753347065148299411720750593561,0),
  ((-3,2),2756954505650385605323118690683045425077856777753347693150425316053424899608,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_1 : verifiedRows 20 w_20_1 = true := by
  simp only [verifiedRows, w_20_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_2 : List WitnessRow := [
  ((-3,3),2756954505650385605323118690683045425077856777753366105657341743189845177816,0),
  ((-3,4),2756954505650385605323118690683045425077856777753366105656171084360421311961,0),
  ((-3,5),2756954505650385605323118690683045425077856777753347376972078966636986336792,0),
  ((-3,6),2756954505650385605323118690683045425077856777753347367308290915017043047895,0),
  ((-3,7),2756954505650385605323118690683045425077856777753366115174690745264277648855,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_2 : verifiedRows 20 w_20_2 = true := by
  simp only [verifiedRows, w_20_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_3 : List WitnessRow := [
  ((-3,8),2756954505650385605323118690683045425077856777753366115179302430939091150295,0),
  ((-3,9),2756954505650385605323118690683045425077856777753346767935529554938624832985,0),
  ((-3,10),2756954505650385605323118690683045425077856777753346791252196344382399559134,0),
  ((-3,11),2756954505650385605323118690683045425077856777753347367309425558307961927191,0),
  ((-2,-1),2756954505650385605323118690683045425077856777911841768849252101509963941399,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_3 : verifiedRows 20 w_20_3 = true := by
  simp only [verifiedRows, w_20_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_4 : List WitnessRow := [
  ((-2,1),2756954505650385605323118690683045425077856777753366407888797495743129691672,0),
  ((-2,3),2756954505650385605323118690683045425077856777755823242588438120919163586070,0),
  ((-2,5),2756954505650385605323118690683045425077856777753424129300548077838726161814,0),
  ((-2,7),2756954505650385605323118690683045425077856777753346758048074445627091944854,0),
  ((-2,9),2756954505650385605323118690683045425077856777753347083965167044665747793560,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_4 : verifiedRows 20 w_20_4 = true := by
  simp only [verifiedRows, w_20_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_5 : List WitnessRow := [
  ((-2,11),2756954505650385605323118690683045425077856777753367017075280178805198648919,0),
  ((-1,-1),2756954505650385605323118690683045425077856777911841471196048492574502135256,0),
  ((-1,0),2756954505650385605323118690683045425077856777754661767329720914584314926933,0),
  ((-1,1),2756954505650385605323118690683045425077856777753346465261334207436431910293,0),
  ((-1,2),2756954505650385605323118690683045425077856777755822642925140251203681477973,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_5 : verifiedRows 20 w_20_5 = true := by
  simp only [verifiedRows, w_20_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_6 : List WitnessRow := [
  ((-1,3),2756954505650385605323118690683045425077856777754584405374406849811579237718,0),
  ((-1,4),2756954505650385605323118690683045425077856777753346460537833666283665708565,0),
  ((-1,5),2756954505650385605323118690683045425077856777753346758049209066859041486230,0),
  ((-1,6),2756954505650385605323118690683045425077856777753346469984853611672187270615,0),
  ((-1,7),2756954505650385605323118690683045425077856777753346767566576654810684945881,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_6 : verifiedRows 20 w_20_6 = true := by
  simp only [verifiedRows, w_20_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_7 : List WitnessRow := [
  ((-1,8),2756954505650385605323118690683045425077856777753368556490588431541628925272,6044665992410120581087233)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_7 : verifiedRows 20 w_20_7 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_20_8 : List WitnessRow := [
  ((-1,9),2756954505650385605323118690683045425077856777753346758342087443630536357467,0),
  ((-1,10),2756954505650385605323118690683045425077856777753386048136041834132552119637,0),
  ((0,1),2756954505650385605323118690683045425077856777753385146385421713477236774229,0),
  ((0,3),2756954505650385605323118690683045425077856777753346455889253601018438313304,0),
  ((0,7),2756954505650385605323118690683045425077856777753385755349337061720305006104,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_8 : verifiedRows 20 w_20_8 = true := by
  simp only [verifiedRows, w_20_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_9 : List WitnessRow := [
  ((0,9),2756954505650385605323118690683045425077856777753346758046993867454220428698,0),
  ((1,1),2756954505650385605323118690683045425077856777753346758419297160041296909781,0),
  ((1,2),2756954505650385605323118690683045425077856777753366100939605233551294682454,0),
  ((1,3),2756954505650385605323118690683045425077856777753346465265982221320113714517,0),
  ((1,4),2756954505650385605323118690683045425077856777753346456110650831516311840278,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_9 : verifiedRows 20 w_20_9 = true := by
  simp only [verifiedRows, w_20_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_10 : List WitnessRow := [
  ((1,5),2756954505650385605323118690683045425077856777753366100862341201058873566614,0),
  ((1,6),2756954505650385605323118690683045425077856777753346762769288288535809193429,0),
  ((1,7),2756954505650385605323118690683045425077856777753346762845435990857239074201,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_10 : verifiedRows 20 w_20_10 = true := by
  simp only [verifiedRows, w_20_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_11 : List WitnessRow := [
  ((1,8),2756954505650385605323118690683045425077856777753346758860867213407385113941,6044665992128645587534080)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_11 : verifiedRows 20 w_20_11 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_20_12 : List WitnessRow := [
  ((1,9),2756954505650385605323118690683045425077856777753347074445458143394280347031,0),
  ((2,3),2756954505650385605323118690683045425077856777758298518204045035151824881111,0),
  ((2,5),2756954505650385605323118690683045425077856777753347083964014118694358447448,0),
  ((2,7),2756954505650385605323118690683045425077856777753366105730030113784661103957,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_12 : verifiedRows 20 w_20_12 = true := by
  simp only [verifiedRows, w_20_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_13 : List WitnessRow := [
  ((2,9),2756954505650385605323118690683045425077856777753349180694714212611855582677,47242255689062128287748)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_13 : verifiedRows 20 w_20_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_20_14 : List WitnessRow := [
  ((3,3),2756954505650385605323118690683045425077856777755822642921718104759614403990,0),
  ((3,4),2756954505650385605323118690683045425077856777753366119750654219906334422551,0),
  ((3,5),2756954505650385605323118690683045425077856777753347371955735233008611456470,0),
  ((3,6),2756954505650385605323118690683045425077856777753404791209764702170545485141,0),
  ((3,7),2756954505650385605323118690683045425077856777753385443673132017748067055126,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_14 : verifiedRows 20 w_20_14 = true := by
  simp only [verifiedRows, w_20_14, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_15 : List WitnessRow := [
  ((3,8),2756954505650385605323118690683045425077856777753346762769324312795178165654,0),
  ((4,5),2756954505650385605323118690683045425077856777753347079170148492468832531799,0),
  ((4,7),2756954505650385605323118690683045425077856777753346758343204332213865371099,0),
  ((5,6),2756954505650385605323118690683045425077856777753347669537421697658667234776,0),
  ((5,7),2756954505650385605323118690683045425077856777753367612097996644405747213845,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_15 : verifiedRows 20 w_20_15 = true := by
  simp only [verifiedRows, w_20_15, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_20_16 : List WitnessRow := [
  ((6,7),2756954505650385605323118690683045425077856777757060582888279054921851045335,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_20_16 : verifiedRows 20 w_20_16 = true := by
  simp only [verifiedRows, w_20_16, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_0 : List WitnessRow := [
  ((-3,1),2756954505650385605323118690683045425077856777753346762844228190669967296024,0),
  ((-3,2),2756954505650385605323118690683045425077856777753346762844228758150054516314,0),
  ((-3,4),2756954505650385605323118690683045425077856777753346762844264223862885033562,0),
  ((-3,5),2756954505650385605323118690683045425077856777753346762844228195063718839833,0),
  ((-3,7),2756954505650385605323118690683045425077856777753346762844228190664598324952,0),
  ((-3,8),2756954505650385605323118690683045425077856777753346762844228190664682210840,0),
  ((-3,10),2756954505650385605323118690683045425077856777753346762844228195201157531224,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_0 : verifiedRows 21 w_21_0 = true := by
  simp only [verifiedRows, w_21_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_1 : List WitnessRow := [
  ((-3,11),2756954505650385605323118690683045425077856777753346762844228191008195716696,0),
  ((-2,-1),2756954505650385605323118690683045425077856777753346767567748157990951552536,0),
  ((-2,0),2756954505650385605323118690683045425077856777753346781738305803762553161239,0),
  ((-2,1),2756954505650385605323118690683045425077856777753346762845381389176325113625,0),
  ((-2,2),2756954505650385605323118690683045425077856777753346762845417140966224135704,0),
  ((-2,3),2756954505650385605323118690683045425077856777753346762991802152050367759896,0),
  ((-2,4),2756954505650385605323118690683045425077856777753346762991802138786417968600,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_1 : verifiedRows 21 w_21_1 = true := by
  simp only [verifiedRows, w_21_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_2 : List WitnessRow := [
  ((-2,5),2756954505650385605323118690683045425077856777753346762848859012582304740823,0),
  ((-2,6),2756954505650385605323118690683045425077856777753346762849992802584588285465,0),
  ((-2,7),2756954505650385605323118690683045425077856777753346763065589678031226897881,0),
  ((-2,8),2756954505650385605323118690683045425077856777753346763065589968302279857687,0),
  ((-2,9),2756954505650385605323118690683045425077856777753346762844246486539141215768,0),
  ((-2,10),2756954505650385605323118690683045425077856777753346762844246486469348259352,0),
  ((-2,11),2756954505650385605323118690683045425077856777753346762845381112099395434135,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_2 : verifiedRows 21 w_21_2 = true := by
  simp only [verifiedRows, w_21_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_3 : List WitnessRow := [
  ((-1,-1),2756954505650385605323118690683045425077856777753347065297061756064424363483,0),
  ((-1,0),2756954505650385605323118690683045425077856777753346791178427087887804753624,0),
  ((-1,1),2756954505650385605323118690683045425077856777753346762991821279222273238550,0),
  ((-1,2),2756954505650385605323118690683045425077856777753346762918050909882324706775,0),
  ((-1,3),2756954505650385605323118690683045425077856777753346781734846757706110174679,0),
  ((-1,4),2756954505650385605323118690683045425077856777753346762991802156378603742870,0),
  ((-1,5),2756954505650385605323118690683045425077856777753346762918033185825785734744,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_3 : verifiedRows 21 w_21_3 = true := by
  simp only [verifiedRows, w_21_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_4 : List WitnessRow := [
  ((-1,6),2756954505650385605323118690683045425077856777753346762919167802661853308313,0),
  ((-1,7),2756954505650385605323118690683045425077856777753346772288960874996607850263,0),
  ((-1,8),2756954505650385605323118690683045425077856777753346762918016569868610532760,0),
  ((-1,9),2756954505650385605323118690683045425077856777753346762845381389313831171478,0),
  ((-1,10),2756954505650385605323118690683045425077856777753346762846534038072932001302,0),
  ((-1,11),2756954505650385605323118690683045425077856777753346762991838180847369680534,0),
  ((0,1),2756954505650385605323118690683045425077856777753346762844228186266517730710,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_4 : verifiedRows 21 w_21_4 = true := by
  simp only [verifiedRows, w_21_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_5 : List WitnessRow := [
  ((0,2),2756954505650385605323118690683045425077856777753346762919185830251283711383,25387479105396459767335433)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_5 : verifiedRows 21 w_21_5 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_21_6 : List WitnessRow := [
  ((0,4),2756954505650385605323118690683045425077856777753346762844246209598592739157,0),
  ((0,5),2756954505650385605323118690683045425077856777753346762845381683915217528405,0),
  ((0,8),2756954505650385605323118690683045425077856777753346762844264505472078939544,0),
  ((0,10),2756954505650385605323118690683045425077856777753346762849993101585195824599,0),
  ((1,1),2756954505650385605323118690683045425077856777753346762846588072676378113434,0),
  ((1,2),2756954505650385605323118690683045425077856777753346762845381393644198143382,0),
  ((1,3),2756954505650385605323118690683045425077856777753346762918051472904235611672,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_6 : verifiedRows 21 w_21_6 = true := by
  simp only [verifiedRows, w_21_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_7 : List WitnessRow := [
  ((1,4),2756954505650385605323118690683045425077856777753346762844265622574803551637,0),
  ((1,5),2756954505650385605323118690683045425077856777753346762918032908679128905110,0),
  ((1,6),2756954505650385605323118690683045425077856777753346762845417140965133350358,0),
  ((1,7),2756954505650385605323118690683045425077856777753346762847687518265811248536,0),
  ((1,8),2756954505650385605323118690683045425077856777753346762844228476606408132184,0),
  ((1,9),2756954505650385605323118690683045425077856777753346762845381398043318912536,0),
  ((1,10),2756954505650385605323118690683045425077856777753346762844228190663507543446,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_7 : verifiedRows 21 w_21_7 = true := by
  simp only [verifiedRows, w_21_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_8 : List WitnessRow := [
  ((2,2),2756954505650385605323118690683045425077856777753346762844282233998638941590,0),
  ((2,3),2756954505650385605323118690683045425077856777753346762918086943008687224214,0),
  ((2,4),2756954505650385605323118690683045425077856777753346762991801857311458035223,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_8 : verifiedRows 21 w_21_8 = true := by
  simp only [verifiedRows, w_21_8, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_9 : List WitnessRow := [
  ((2,5),2756954505650385605323118690683045425077856777753346762847831065967374464535,619003113317731163122630658)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_9 : verifiedRows 21 w_21_9 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_21_10 : List WitnessRow := [
  ((2,6),2756954505650385605323118690683045425077856777753346762844246767943268005398,0),
  ((2,7),2756954505650385605323118690683045425077856777753346762846534029205955253783,0),
  ((2,8),2756954505650385605323118690683045425077856777753346762845381107771141358998,0),
  ((2,9),2756954505650385605323118690683045425077856777753346762844228203857648125334,0),
  ((3,4),2756954505650385605323118690683045425077856777753346763139376100172204177175,0),
  ((3,5),2756954505650385605323118690683045425077856777753346762844246205133974767129,0),
  ((3,7),2756954505650385605323118690683045425077856777753346762918051195756556158488,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_10 : verifiedRows 21 w_21_10 = true := by
  simp only [verifiedRows, w_21_10, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_11 : List WitnessRow := [
  ((3,8),2756954505650385605323118690683045425077856777753346762848876463963298702870,0),
  ((4,4),2756954505650385605323118690683045425077856777753346762844246213927953851862,0),
  ((4,5),2756954505650385605323118690683045425077856777753346762844228476537604502934,0),
  ((4,6),2756954505650385605323118690683045425077856777753346762846534033673846121878,0),
  ((4,7),2756954505650385605323118690683045425077856777753346762847686955108625642967,0),
  ((4,8),2756954505650385605323118690683045425077856777753346762844282510867246978521,0),
  ((5,5),2756954505650385605323118690683045425077856777753346762844300257053655266775,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_11 : verifiedRows 21 w_21_11 = true := by
  simp only [verifiedRows, w_21_11, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_12 : List WitnessRow := [
  ((5,6),2756954505650385605323118690683045425077856777753346762844246204995445040535,0),
  ((5,7),2756954505650385605323118690683045425077856777753346762845381116497491748375,0),
  ((5,8),2756954505650385605323118690683045425077856777753346762844300529803405657494,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_12 : verifiedRows 21 w_21_12 = true := by
  simp only [verifiedRows, w_21_12, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_21_13 : List WitnessRow := [
  ((6,7),2756954505650385605323118690683045425077856777753346763434542010953956443542,33093459712664177606657)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_21_13 : verifiedRows 21 w_21_13 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_22_0 : List WitnessRow := [
  ((-2,1),2756954505650385605323118690683045425077856777753346762844228190664615101977,0),
  ((-2,3),2756954505650385605323118690683045425077856777753346762844228190665672074906,0),
  ((-2,5),2756954505650385605323118690683045425077856777753346762844228190665672066904,0),
  ((-2,7),2756954505650385605323118690683045425077856777753346762844228190664615106074,0),
  ((-2,9),2756954505650385605323118690683045425077856777753346762844228190664615118362,0),
  ((-2,11),2756954505650385605323118690683045425077856777753346762844228190664648656538,0),
  ((-1,-1),2756954505650385605323118690683045425077856777753346762844246205064181810712,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_0 : verifiedRows 22 w_22_0 = true := by
  simp only [verifiedRows, w_22_0, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_1 : List WitnessRow := [
  ((-1,0),2756954505650385605323118690683045425077856777753346762844246205063091287703,0),
  ((-1,1),2756954505650385605323118690683045425077856777753346762844228195068013544984,0),
  ((-1,2),2756954505650385605323118690683045425077856777753346762844228195200067794457,0),
  ((-1,3),2756954505650385605323118690683045425077856777753346762844228472278154577369,0),
  ((-1,4),2756954505650385605323118690683045425077856777753346762844228472552949380568,0),
  ((-1,5),2756954505650385605323118690683045425077856777753346762844228221519626597976,0),
  ((-1,6),2756954505650385605323118690683045425077856777753346762844228195062644569689,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_1 : verifiedRows 22 w_22_1 = true := by
  simp only [verifiedRows, w_22_1, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_2 : List WitnessRow := [
  ((-1,7),2756954505650385605323118690683045425077856777753346762844229598109258585623,0),
  ((-1,8),2756954505650385605323118690683045425077856777753346762844228753822857660060,0),
  ((-1,9),2756954505650385605323118690683045425077856777753346762844228190735465805273,0),
  ((-1,10),2756954505650385605323118690683045425077856777753346762844228190735481800152,0),
  ((-1,11),2756954505650385605323118690683045425077856777753346762844228195062661350875,0),
  ((0,1),2756954505650385605323118690683045425077856777753346762844228199462872401432,0),
  ((0,3),2756954505650385605323118690683045425077856777753346762844228753614534739543,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_2 : verifiedRows 22 w_22_2 = true := by
  simp only [verifiedRows, w_22_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_3 : List WitnessRow := [
  ((0,5),2756954505650385605323118690683045425077856777753346762844228199598131086872,0),
  ((0,7),2756954505650385605323118690683045425077856777753346762844228472278070695448,0),
  ((0,9),2756954505650385605323118690683045425077856777753346762844228190806331987480,0),
  ((1,1),2756954505650385605323118690683045425077856777753346762844228190734391305688,0),
  ((1,2),2756954505650385605323118690683045425077856777753346762844228190665655035480,0),
  ((1,3),2756954505650385605323118690683045425077856777753346762844228195201140487896,0),
  ((1,4),2756954505650385605323118690683045425077856777753346762844228195062644839960,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_3 : verifiedRows 22 w_22_3 = true := by
  simp only [verifiedRows, w_22_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_4 : List WitnessRow := [
  ((1,5),2756954505650385605323118690683045425077856777753346762844228204064879785559,0),
  ((1,6),2756954505650385605323118690683045425077856777753346762844228195062661346967,0),
  ((1,7),2756954505650385605323118690683045425077856777753346762844228190733334578712,0),
  ((1,8),2756954505650385605323118690683045425077856777753346762844228190873977984536,0),
  ((1,9),2756954505650385605323118690683045425077856777753346762844228190733317797464,0),
  ((1,10),2756954505650385605323118690683045425077856777753346762844228190736539027160,0),
  ((2,3),2756954505650385605323118690683045425077856777753346762844228199530467522009,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_4 : verifiedRows 22 w_22_4 = true := by
  simp only [verifiedRows, w_22_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_5 : List WitnessRow := [
  ((2,5),2756954505650385605323118690683045425077856777753346762844228203996160554456,0),
  ((2,7),2756954505650385605323118690683045425077856777753346762844228190804184511959,0),
  ((2,9),2756954505650385605323118690683045425077856777753346762844228190807405721239,0),
  ((3,3),2756954505650385605323118690683045425077856777753346762844228753615625745943,0),
  ((3,4),2756954505650385605323118690683045425077856777753346762844228472414452680151,0),
  ((3,5),2756954505650385605323118690683045425077856777753346762844228190664665433624,0),
  ((3,6),2756954505650385605323118690683045425077856777753346762844228190672114513433,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_5 : verifiedRows 22 w_22_5 = true := by
  simp only [verifiedRows, w_22_5, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_6 : List WitnessRow := [
  ((3,7),2756954505650385605323118690683045425077856777753346762844228212655938172631,0),
  ((3,8),2756954505650385605323118690683045425077856777753346762844228203860885075415,0),
  ((3,9),2756954505650385605323118690683045425077856777753346762844228191008195708824,0),
  ((4,5),2756954505650385605323118690683045425077856777753346762844228190668893292055,0),
  ((4,7),2756954505650385605323118690683045425077856777753346762844228208261079336472,0),
  ((4,9),2756954505650385605323118690683045425077856777753346762844228190733317809689,0),
  ((5,5),2756954505650385605323118690683045425077856777753346762844228190666745816600,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_6 : verifiedRows 22 w_22_6 = true := by
  simp only [verifiedRows, w_22_6, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_22_7 : List WitnessRow := [
  ((5,6),2756954505650385605323118690683045425077856777753346762844228190665672324568,0),
  ((5,7),2756954505650385605323118690683045425077856777753346762844228190804184499735,0),
  ((5,8),2756954505650385605323118690683045425077856777753346762844228191146725193245,0),
  ((6,7),2756954505650385605323118690683045425077856777753346762844228191011416675863,0),
  ((7,7),2756954505650385605323118690683045425077856777753346762844228472143937373783,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_22_7 : verifiedRows 22 w_22_7 = true := by
  simp only [verifiedRows, w_22_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_0 : List WitnessRow := [
  ((-1,0),2756954505650385605323118690683045425077856777753346762844228190664648656408,0),
  ((-1,1),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((-1,2),2756954505650385605323118690683045425077856777753346762844228190664598328985,0),
  ((-1,3),2756954505650385605323118690683045425077856777753346762844228190664598324888,0),
  ((-1,4),2756954505650385605323118690683045425077856777753346762844228190664598586904,0),
  ((-1,5),2756954505650385605323118690683045425077856777753346762844228190664598324824,0),
  ((-1,6),2756954505650385605323118690683045425077856777753346762844228190664598328856,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_0 : verifiedRows 23 w_23_0 = true := by
  decide +kernel

private def w_23_1 : List WitnessRow := [
  ((-1,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((-1,8),2756954505650385605323118690683045425077856777753346762844228190664598328857,0),
  ((-1,9),2756954505650385605323118690683045425077856777753346762844228190664598324763,0),
  ((-1,10),2756954505650385605323118690683045425077856777753346762844228190664598324953,0),
  ((-1,11),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((-1,12),2756954505650385605323118690683045425077856777753346762844228190664598337368,0),
  ((0,1),2756954505650385605323118690683045425077856777753346762844228190664598332952,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_1 : verifiedRows 23 w_23_1 = true := by
  decide +kernel

private def w_23_2 : List WitnessRow := [
  ((0,2),2756954505650385605323118690683045425077856777753346762844228190664598337368,0),
  ((0,3),2756954505650385605323118690683045425077856777753346762844228190664598586904,0),
  ((0,4),2756954505650385605323118690683045425077856777753346762844228190664598586903,0),
  ((0,5),2756954505650385605323118690683045425077856777753346762844228190664598328984,0),
  ((0,6),2756954505650385605323118690683045425077856777753346762844228190664598333080,0),
  ((0,7),2756954505650385605323118690683045425077856777753346762844228190664598328855,0),
  ((0,8),2756954505650385605323118690683045425077856777753346762844228190664598328856,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_2 : verifiedRows 23 w_23_2 = true := by
  simp only [verifiedRows, w_23_2, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_3 : List WitnessRow := [
  ((0,9),2756954505650385605323118690683045425077856777753346762844228190664598324890,0),
  ((0,10),2756954505650385605323118690683045425077856777753346762844228190664598324888,0),
  ((0,11),2756954505650385605323118690683045425077856777753346762844228190664598329048,0),
  ((1,1),2756954505650385605323118690683045425077856777753346762844228190664598324827,0),
  ((1,2),2756954505650385605323118690683045425077856777753346762844228190664598324759,0),
  ((1,3),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,4),2756954505650385605323118690683045425077856777753346762844228190664598332951,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_3 : verifiedRows 23 w_23_3 = true := by
  simp only [verifiedRows, w_23_3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_4 : List WitnessRow := [
  ((1,5),2756954505650385605323118690683045425077856777753346762844228190664598324824,0),
  ((1,6),2756954505650385605323118690683045425077856777753346762844228190664598333016,0),
  ((1,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,8),2756954505650385605323118690683045425077856777753346762844228190664598324953,0),
  ((1,9),2756954505650385605323118690683045425077856777753346762844228190664598324764,0),
  ((1,10),2756954505650385605323118690683045425077856777753346762844228190664598324888,0),
  ((1,11),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_4 : verifiedRows 23 w_23_4 = true := by
  simp only [verifiedRows, w_23_4, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_5 : List WitnessRow := [
  ((2,2),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,3),2756954505650385605323118690683045425077856777753346762844228190664598329176,0),
  ((2,4),2756954505650385605323118690683045425077856777753346762844228190664598328855,0),
  ((2,5),2756954505650385605323118690683045425077856777753346762844228190664598333080,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_5 : verifiedRows 23 w_23_5 = true := by
  decide +kernel

private def w_23_6 : List WitnessRow := [
  ((2,6),2756954505650385605323118690683045425077856777753346762844228190664598365720,1856914855153591573261844738)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_6 : verifiedRows 23 w_23_6 = true := by
  refine verify_singleton_bank (by decide) (verifiesBanks_intro (by decide +kernel) ?_)
  intro δ hδ
  interval_cases δ <;> decide +kernel

private def w_23_7 : List WitnessRow := [
  ((2,7),2756954505650385605323118690683045425077856777753346762844228190664598324824,0),
  ((2,8),2756954505650385605323118690683045425077856777753346762844228190664598324832,0),
  ((2,9),2756954505650385605323118690683045425077856777753346762844228190664598324888,0),
  ((2,10),2756954505650385605323118690683045425077856777753346762844228190664598324953,0),
  ((3,3),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((3,4),2756954505650385605323118690683045425077856777753346762844228190664598849053,0),
  ((3,5),2756954505650385605323118690683045425077856777753346762844228190664598324952,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_7 : verifiedRows 23 w_23_7 = true := by
  simp only [verifiedRows, w_23_7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_8 : List WitnessRow := [
  ((3,6),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((3,7),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((3,8),2756954505650385605323118690683045425077856777753346762844228190664598332952,0),
  ((3,9),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((3,10),2756954505650385605323118690683045425077856777753346762844228190664598324824,0),
  ((4,4),2756954505650385605323118690683045425077856777753346762844228190664598849048,0),
  ((4,5),2756954505650385605323118690683045425077856777753346762844228190664598324761,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_8 : verifiedRows 23 w_23_8 = true := by
  decide +kernel

private def w_23_9 : List WitnessRow := [
  ((4,6),2756954505650385605323118690683045425077856777753346762844228190664598324761,0),
  ((4,7),2756954505650385605323118690683045425077856777753346762844228190664598328856,0),
  ((4,8),2756954505650385605323118690683045425077856777753346762844228190664598332954,0),
  ((4,9),2756954505650385605323118690683045425077856777753346762844228190664598324828,0),
  ((5,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((5,6),2756954505650385605323118690683045425077856777753346762844228190664598324765,0),
  ((5,7),2756954505650385605323118690683045425077856777753346762844228190664598324762,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_9 : verifiedRows 23 w_23_9 = true := by
  simp only [verifiedRows, w_23_9, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true_iff]
  and_intros
  all_goals
    simp [verifyRow]
    unfold verifies
    dsimp only
    refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
    apply List.all_eq_true.mpr
    intro k hk
    rw [List.mem_range] at hk
    interval_cases k <;> decide +kernel

private def w_23_10 : List WitnessRow := [
  ((5,8),2756954505650385605323118690683045425077856777753346762844228190664598325020,0),
  ((5,9),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((6,6),2756954505650385605323118690683045425077856777753346762844228190664598324763,0),
  ((6,7),2756954505650385605323118690683045425077856777753346762844228190664598324825,0),
  ((6,8),2756954505650385605323118690683045425077856777753346762844228190664598324824,0),
  ((7,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((7,8),2756954505650385605323118690683045425077856777753346762844228190664598586904,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_23_10 : verifiedRows 23 w_23_10 = true := by
  decide +kernel

private def w_24_0 : List WitnessRow := [
  ((0,1),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((0,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((0,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((0,11),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,1),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,2),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,3),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_0 : verifiedRows 24 w_24_0 = true := by
  decide +kernel

private def w_24_1 : List WitnessRow := [
  ((1,4),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,6),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,8),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,9),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((1,10),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_1 : verifiedRows 24 w_24_1 = true := by
  decide +kernel

private def w_24_2 : List WitnessRow := [
  ((1,11),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,3),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,9),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((2,11),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((3,4),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_2 : verifiedRows 24 w_24_2 = true := by
  decide +kernel

private def w_24_3 : List WitnessRow := [
  ((3,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((3,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((3,8),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((3,10),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((4,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((4,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((4,9),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_3 : verifiedRows 24 w_24_3 = true := by
  decide +kernel

private def w_24_4 : List WitnessRow := [
  ((5,5),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((5,6),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((5,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((5,8),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((5,9),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((6,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0),
  ((7,7),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_4 : verifiedRows 24 w_24_4 = true := by
  decide +kernel

private def w_24_5 : List WitnessRow := [
  ((7,8),2756954505650385605323118690683045425077856777753346762844228190664598324760,0)
]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem c_w_24_5 : verifiedRows 24 w_24_5 = true := by
  decide +kernel

private def witnessChunks (a : ℕ) : List (List WitnessRow) :=
  match a with
  | 14 => [w_14_0, w_14_1, w_14_2, w_14_3, w_14_4, w_14_5, w_14_6, w_14_7, w_14_8, w_14_9, w_14_10, w_14_11, w_14_12, w_14_13, w_14_14, w_14_15, w_14_16, w_14_17, w_14_18, w_14_19, w_14_20, w_14_21, w_14_22, w_14_23, w_14_24, w_14_25, w_14_26, w_14_27, w_14_28, w_14_29, w_14_30, w_14_31, w_14_32, w_14_33, w_14_34, w_14_35, w_14_36, w_14_37, w_14_38, w_14_39, w_14_40, w_14_41, w_14_42, w_14_43, w_14_44, w_14_45, w_14_46, w_14_47, w_14_48, w_14_49, w_14_50, w_14_51, w_14_52, w_14_53, w_14_54, w_14_55, w_14_56, w_14_57, w_14_58, w_14_59, w_14_60, w_14_61, w_14_62, w_14_63, w_14_64, w_14_65]
  | 15 => [w_15_0, w_15_1, w_15_2, w_15_3, w_15_4, w_15_5, w_15_6, w_15_7, w_15_8, w_15_9, w_15_10, w_15_11, w_15_12, w_15_13, w_15_14, w_15_15, w_15_16, w_15_17, w_15_18, w_15_19, w_15_20, w_15_21, w_15_22, w_15_23, w_15_24, w_15_25, w_15_26, w_15_27, w_15_28, w_15_29, w_15_30, w_15_31, w_15_32, w_15_33, w_15_34, w_15_35, w_15_36, w_15_37, w_15_38, w_15_39, w_15_40, w_15_41, w_15_42, w_15_43, w_15_44, w_15_45, w_15_46, w_15_47, w_15_48, w_15_49, w_15_50, w_15_51, w_15_52, w_15_53, w_15_54, w_15_55, w_15_56, w_15_57, w_15_58, w_15_59, w_15_60, w_15_61, w_15_62, w_15_63, w_15_64, w_15_65, w_15_66, w_15_67, w_15_68]
  | 16 => [w_16_0, w_16_1, w_16_2, w_16_3, w_16_4, w_16_5, w_16_6, w_16_7, w_16_8, w_16_9, w_16_10, w_16_11, w_16_12, w_16_13, w_16_14, w_16_15, w_16_16, w_16_17, w_16_18, w_16_19, w_16_20, w_16_21, w_16_22, w_16_23, w_16_24, w_16_25, w_16_26, w_16_27, w_16_28, w_16_29, w_16_30, w_16_31, w_16_32, w_16_33, w_16_34, w_16_35, w_16_36, w_16_37, w_16_38, w_16_39, w_16_40, w_16_41, w_16_42, w_16_43, w_16_44, w_16_45, w_16_46, w_16_47, w_16_48, w_16_49, w_16_50, w_16_51, w_16_52, w_16_53, w_16_54]
  | 17 => [w_17_0, w_17_1, w_17_2, w_17_3, w_17_4, w_17_5, w_17_6, w_17_7, w_17_8, w_17_9, w_17_10, w_17_11, w_17_12, w_17_13, w_17_14, w_17_15, w_17_16, w_17_17, w_17_18, w_17_19, w_17_20, w_17_21, w_17_22, w_17_23, w_17_24, w_17_25, w_17_26, w_17_27, w_17_28, w_17_29, w_17_30, w_17_31, w_17_32, w_17_33, w_17_34, w_17_35, w_17_36, w_17_37, w_17_38, w_17_39, w_17_40, w_17_41, w_17_42]
  | 18 => [w_18_0, w_18_1, w_18_2, w_18_3, w_18_4, w_18_5, w_18_6, w_18_7, w_18_8, w_18_9, w_18_10, w_18_11, w_18_12, w_18_13, w_18_14, w_18_15, w_18_16, w_18_17, w_18_18]
  | 19 => [w_19_0, w_19_1, w_19_2, w_19_3, w_19_4, w_19_5, w_19_6, w_19_7, w_19_8, w_19_9, w_19_10, w_19_11, w_19_12, w_19_13, w_19_14, w_19_15, w_19_16, w_19_17, w_19_18, w_19_19, w_19_20, w_19_21, w_19_22, w_19_23, w_19_24, w_19_25, w_19_26]
  | 20 => [w_20_0, w_20_1, w_20_2, w_20_3, w_20_4, w_20_5, w_20_6, w_20_7, w_20_8, w_20_9, w_20_10, w_20_11, w_20_12, w_20_13, w_20_14, w_20_15, w_20_16]
  | 21 => [w_21_0, w_21_1, w_21_2, w_21_3, w_21_4, w_21_5, w_21_6, w_21_7, w_21_8, w_21_9, w_21_10, w_21_11, w_21_12, w_21_13]
  | 22 => [w_22_0, w_22_1, w_22_2, w_22_3, w_22_4, w_22_5, w_22_6, w_22_7]
  | 23 => [w_23_0, w_23_1, w_23_2, w_23_3, w_23_4, w_23_5, w_23_6, w_23_7, w_23_8, w_23_9, w_23_10]
  | 24 => [w_24_0, w_24_1, w_24_2, w_24_3, w_24_4, w_24_5]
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
private theorem rows_cover (a : ℕ) (ha : 14 ≤ a) (ha' : a ≤ 24) :
    (witnessRows a).map Prod.fst = candidates a := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem all_verified (a : ℕ) (ha : 14 ≤ a) (ha' : a ≤ 24) :
    verifiedRows a (witnessRows a) = true := by
  rw [witnessRows, verifiedFlatten]
  interval_cases a
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_14_0, c_w_14_1, c_w_14_2, c_w_14_3, c_w_14_4, c_w_14_5, c_w_14_6, c_w_14_7, c_w_14_8, c_w_14_9, c_w_14_10, c_w_14_11, c_w_14_12, c_w_14_13, c_w_14_14, c_w_14_15, c_w_14_16, c_w_14_17, c_w_14_18, c_w_14_19, c_w_14_20, c_w_14_21, c_w_14_22, c_w_14_23, c_w_14_24, c_w_14_25, c_w_14_26, c_w_14_27, c_w_14_28, c_w_14_29, c_w_14_30, c_w_14_31, c_w_14_32, c_w_14_33, c_w_14_34, c_w_14_35, c_w_14_36, c_w_14_37, c_w_14_38, c_w_14_39, c_w_14_40, c_w_14_41, c_w_14_42, c_w_14_43, c_w_14_44, c_w_14_45, c_w_14_46, c_w_14_47, c_w_14_48, c_w_14_49, c_w_14_50, c_w_14_51, c_w_14_52, c_w_14_53, c_w_14_54, c_w_14_55, c_w_14_56, c_w_14_57, c_w_14_58, c_w_14_59, c_w_14_60, c_w_14_61, c_w_14_62, c_w_14_63, c_w_14_64, c_w_14_65]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_15_0, c_w_15_1, c_w_15_2, c_w_15_3, c_w_15_4, c_w_15_5, c_w_15_6, c_w_15_7, c_w_15_8, c_w_15_9, c_w_15_10, c_w_15_11, c_w_15_12, c_w_15_13, c_w_15_14, c_w_15_15, c_w_15_16, c_w_15_17, c_w_15_18, c_w_15_19, c_w_15_20, c_w_15_21, c_w_15_22, c_w_15_23, c_w_15_24, c_w_15_25, c_w_15_26, c_w_15_27, c_w_15_28, c_w_15_29, c_w_15_30, c_w_15_31, c_w_15_32, c_w_15_33, c_w_15_34, c_w_15_35, c_w_15_36, c_w_15_37, c_w_15_38, c_w_15_39, c_w_15_40, c_w_15_41, c_w_15_42, c_w_15_43, c_w_15_44, c_w_15_45, c_w_15_46, c_w_15_47, c_w_15_48, c_w_15_49, c_w_15_50, c_w_15_51, c_w_15_52, c_w_15_53, c_w_15_54, c_w_15_55, c_w_15_56, c_w_15_57, c_w_15_58, c_w_15_59, c_w_15_60, c_w_15_61, c_w_15_62, c_w_15_63, c_w_15_64, c_w_15_65, c_w_15_66, c_w_15_67, c_w_15_68]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_16_0, c_w_16_1, c_w_16_2, c_w_16_3, c_w_16_4, c_w_16_5, c_w_16_6, c_w_16_7, c_w_16_8, c_w_16_9, c_w_16_10, c_w_16_11, c_w_16_12, c_w_16_13, c_w_16_14, c_w_16_15, c_w_16_16, c_w_16_17, c_w_16_18, c_w_16_19, c_w_16_20, c_w_16_21, c_w_16_22, c_w_16_23, c_w_16_24, c_w_16_25, c_w_16_26, c_w_16_27, c_w_16_28, c_w_16_29, c_w_16_30, c_w_16_31, c_w_16_32, c_w_16_33, c_w_16_34, c_w_16_35, c_w_16_36, c_w_16_37, c_w_16_38, c_w_16_39, c_w_16_40, c_w_16_41, c_w_16_42, c_w_16_43, c_w_16_44, c_w_16_45, c_w_16_46, c_w_16_47, c_w_16_48, c_w_16_49, c_w_16_50, c_w_16_51, c_w_16_52, c_w_16_53, c_w_16_54]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_17_0, c_w_17_1, c_w_17_2, c_w_17_3, c_w_17_4, c_w_17_5, c_w_17_6, c_w_17_7, c_w_17_8, c_w_17_9, c_w_17_10, c_w_17_11, c_w_17_12, c_w_17_13, c_w_17_14, c_w_17_15, c_w_17_16, c_w_17_17, c_w_17_18, c_w_17_19, c_w_17_20, c_w_17_21, c_w_17_22, c_w_17_23, c_w_17_24, c_w_17_25, c_w_17_26, c_w_17_27, c_w_17_28, c_w_17_29, c_w_17_30, c_w_17_31, c_w_17_32, c_w_17_33, c_w_17_34, c_w_17_35, c_w_17_36, c_w_17_37, c_w_17_38, c_w_17_39, c_w_17_40, c_w_17_41, c_w_17_42]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_18_0, c_w_18_1, c_w_18_2, c_w_18_3, c_w_18_4, c_w_18_5, c_w_18_6, c_w_18_7, c_w_18_8, c_w_18_9, c_w_18_10, c_w_18_11, c_w_18_12, c_w_18_13, c_w_18_14, c_w_18_15, c_w_18_16, c_w_18_17, c_w_18_18]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_19_0, c_w_19_1, c_w_19_2, c_w_19_3, c_w_19_4, c_w_19_5, c_w_19_6, c_w_19_7, c_w_19_8, c_w_19_9, c_w_19_10, c_w_19_11, c_w_19_12, c_w_19_13, c_w_19_14, c_w_19_15, c_w_19_16, c_w_19_17, c_w_19_18, c_w_19_19, c_w_19_20, c_w_19_21, c_w_19_22, c_w_19_23, c_w_19_24, c_w_19_25, c_w_19_26]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_20_0, c_w_20_1, c_w_20_2, c_w_20_3, c_w_20_4, c_w_20_5, c_w_20_6, c_w_20_7, c_w_20_8, c_w_20_9, c_w_20_10, c_w_20_11, c_w_20_12, c_w_20_13, c_w_20_14, c_w_20_15, c_w_20_16]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_21_0, c_w_21_1, c_w_21_2, c_w_21_3, c_w_21_4, c_w_21_5, c_w_21_6, c_w_21_7, c_w_21_8, c_w_21_9, c_w_21_10, c_w_21_11, c_w_21_12, c_w_21_13]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_22_0, c_w_22_1, c_w_22_2, c_w_22_3, c_w_22_4, c_w_22_5, c_w_22_6, c_w_22_7]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_23_0, c_w_23_1, c_w_23_2, c_w_23_3, c_w_23_4, c_w_23_5, c_w_23_6, c_w_23_7, c_w_23_8, c_w_23_9, c_w_23_10]
  · simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and, c_w_24_0, c_w_24_1, c_w_24_2, c_w_24_3, c_w_24_4, c_w_24_5]

private theorem finite_verification (p : Vec) (δ : ℕ) (hp : Balanced p)
    (hprim : Primitive p) (hm : mass p ≤ 24) (hδ : δ ≤ 41) (hs : Monotone p)
    (hlo : 14 ≤ (-p 0).toNat) (hhi : (-p 0).toNat ≤ 24) :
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

theorem OMA.solution : OMA.R_oeis_a178253_R1_H1_R3_H1_R1.H4 :=
  A178253Certificate.cert_to_target A178253Certificate.finite_verification

