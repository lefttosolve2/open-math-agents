import OMAStatements.S_mo_455918
import Mathlib

/-
Crux: For every commutative ring R with 3 = 0 and 1 ≠ 0, and every i : R
with i ^ 2 = -1, let A = (1, -1, i, -i), B = (1 + i) * A entrywise.
For every n : Nat with 3 ≤ n, consider the following predicates on Fin n → R,
with coordinates after the first three unrestricted:
* For every k : Fin 3 and a, b : Fin 4, the cyclic coordinates starting
  at k are (A a, t, B b * t) for some t : R.
* For every a, b, s : Fin 4, the first three coordinates are
  (A a * (t + B s), A b * (t - B s), t) for some t : R.
Every predicate in this disjointly indexed family is an affine codimension-two
plane and lies on fermatPoly n 4. For every two indices in
(Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4), equality of their
predicates implies equality of the indices.
-/

open OMA.S_mo_455918
open scoped BigOperators

private theorem sumFin_eq_sum {R : Type} [AddCommMonoid R] {n : Nat}
    (f : Fin n → R) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih => rw [sumFin, Fin.sum_univ_succ, ih]; rfl

private def head3 {n : Nat} (hn : 3 ≤ n) (j : Fin 3) : Fin n :=
  Fin.castLE hn j

private def line {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (p d : Fin 3 → R) (x : Fin n → R) : Prop :=
  ∃ t : R, ∀ j, x (head3 hn j) = p j + d j * t

private def linePoint {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (p d : Fin 3 → R) (t : R) (i : Fin n) : R :=
  if h : i.val < 3 then p ⟨i.val, h⟩ + d ⟨i.val, h⟩ * t else 0

private theorem linePoint_head {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (p d : Fin 3 → R) (t : R) (j : Fin 3) :
    linePoint hn p d t (head3 hn j) = p j + d j * t := by
  simp [linePoint, head3, j.isLt]

private theorem linePoint_mem {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (p d : Fin 3 → R) (t : R) : line hn p d (linePoint hn p d t) :=
  ⟨t, linePoint_head hn p d t⟩

private def paramZero {n : Nat} (hn : 3 ≤ n) : Fin (n - 2) := ⟨0, by omega⟩

private def paramTail {n : Nat} (i : Fin n) (hi : ¬ i.val < 3) : Fin (n - 2) :=
  ⟨i.val - 2, by have := i.isLt; omega⟩

private def tailIndex {n : Nat} (j : Fin (n - 2)) (hj : j.val ≠ 0) : Fin n :=
  ⟨j.val + 2, by have := j.isLt; omega⟩

private def lineMatrix {R : Type} [CommRing R] {n : Nat} (d : Fin 3 → R)
    (i : Fin n) (j : Fin (n - 2)) : R :=
  if h : i.val < 3 then
    if j.val = 0 then d ⟨i.val, h⟩ else 0
  else if i.val = j.val + 2 then 1 else 0

private theorem lineMatrix_head {R : Type} [CommRing R] {n : Nat}
    (hn : 3 ≤ n) (d : Fin 3 → R) (u : Fin (n - 2) → R) (i : Fin n)
    (hi : i.val < 3) :
    sumFin (fun j => lineMatrix d i j * u j) = d ⟨i.val, hi⟩ * u (paramZero hn) := by
  rw [sumFin_eq_sum, Finset.sum_eq_single (paramZero hn)]
  · simp [lineMatrix, hi, paramZero]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [lineMatrix, hi, hj0]
  · simp

private theorem lineMatrix_tail {R : Type} [CommRing R] {n : Nat}
    (d : Fin 3 → R) (u : Fin (n - 2) → R) (i : Fin n) (hi : ¬ i.val < 3) :
    sumFin (fun j => lineMatrix d i j * u j) = u (paramTail i hi) := by
  rw [sumFin_eq_sum, Finset.sum_eq_single (paramTail i hi)]
  · have h : i.val = (paramTail i hi).val + 2 := by
      change i.val = i.val - 2 + 2
      omega
    rw [lineMatrix, dif_neg hi, if_pos h, one_mul]
  · intro j _ hj
    have h : i.val ≠ j.val + 2 := fun h => hj (Fin.ext (by
      change j.val = i.val - 2
      omega))
    simp [lineMatrix, hi, h]
  · simp

private theorem line_plane {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (p d : Fin 3 → R)
    (hd : ∀ t : R, (∀ j, d j * t = 0) → t = 0) :
    IsAffineCodim2Plane R n (line hn p d) := by
  refine ⟨linePoint hn p d 0, lineMatrix d, ?_, ?_⟩
  · intro u v huv
    have hz : u (paramZero hn) = v (paramZero hn) := by
      apply sub_eq_zero.mp
      apply hd
      intro j
      have h := huv (head3 hn j)
      rw [lineMatrix_head hn d u _ j.isLt, lineMatrix_head hn d v _ j.isLt] at h
      change d j * u (paramZero hn) = d j * v (paramZero hn) at h
      rw [mul_sub, sub_eq_zero.mpr h]
    funext j
    by_cases hj : j.val = 0
    · have h : j = paramZero hn := Fin.ext hj
      simpa only [h] using hz
    · have hi : ¬ (tailIndex j hj).val < 3 := by
        change ¬ j.val + 2 < 3
        omega
      have he : paramTail (tailIndex j hj) hi = j := Fin.ext (by
        change j.val + 2 - 2 = j.val
        omega)
      simpa only [lineMatrix_tail d u _ hi, lineMatrix_tail d v _ hi, he] using
        huv (tailIndex j hj)
  · intro x
    constructor
    · rintro ⟨t, ht⟩
      let u (j : Fin (n - 2)) : R := if h : j.val = 0 then t else x (tailIndex j h)
      refine ⟨u, funext fun i => ?_⟩
      unfold affineEval
      by_cases hi : i.val < 3
      · rw [lineMatrix_head hn d u i hi]
        simpa [linePoint, hi, u, paramZero, head3] using (ht ⟨i.val, hi⟩).symm
      · rw [lineMatrix_tail d u i hi]
        have hj : (paramTail i hi).val ≠ 0 := by
          change i.val - 2 ≠ 0
          omega
        have he : tailIndex (paramTail i hi) hj = i := Fin.ext (by
          change i.val - 2 + 2 = i.val
          omega)
        simp [linePoint, hi, u, hj, he]
    · rintro ⟨u, rfl⟩
      refine ⟨u (paramZero hn), fun j => ?_⟩
      unfold affineEval
      rw [lineMatrix_head hn d u _ j.isLt, linePoint_head]
      change p j + d j * 0 + d j * u (paramZero hn) = p j + d j * u (paramZero hn)
      rw [mul_zero, add_zero]

private theorem line_plane_of_one {R : Type} [CommRing R] {n : Nat}
    (hn : 3 ≤ n) (p d : Fin 3 → R) (j : Fin 3) (hj : d j = 1) :
    IsAffineCodim2Plane R n (line hn p d) :=
  line_plane hn p d (fun t ht => by simpa [hj] using ht j)

private theorem line_constant {R : Type} [CommRing R] {n : Nat} {hn : 3 ≤ n}
    {p d : Fin 3 → R} (j : Fin 3) :
    (∀ x y, line hn p d x → line hn p d y → x (head3 hn j) = y (head3 hn j)) ↔
      d j = 0 := by
  constructor
  · intro h
    have he := h _ _ (linePoint_mem hn p d 1) (linePoint_mem hn p d 0)
    simpa [linePoint_head] using he
  · rintro h x y ⟨t, ht⟩ ⟨s, hs⟩
    rw [ht, hs, h, zero_mul, zero_mul]

private theorem line_eq_of_normalized {R : Type} [CommRing R] {n : Nat} {hn : 3 ≤ n}
    {p d p' d' : Fin 3 → R} (j : Fin 3)
    (hp : p j = 0) (hd : d j = 1) (hp' : p' j = 0) (hd' : d' j = 1)
    (he : line hn p d = line hn p' d') : p = p' ∧ d = d' := by
  have ht (t : R) : ∀ k, p k + d k * t = p' k + d' k * t := by
    have hm := linePoint_mem hn p d t
    rw [he] at hm
    obtain ⟨s, hs⟩ := hm
    simp only [linePoint_head] at hs
    have : t = s := by simpa [hp, hd, hp', hd'] using hs j
    exact this ▸ hs
  have hpp : p = p' := funext (fun k => by simpa using ht 0 k)
  refine ⟨hpp, funext (fun k => ?_)⟩
  have h := ht 1 k
  simpa [hpp] using h

private theorem fermat_line {R : Type} [CommRing R] {n d : Nat} (hn : 3 ≤ n)
    (p v : Fin 3 → R)
    (h : ∀ t : R, (p 0 + v 0 * t) ^ d + (p 1 + v 1 * t) ^ d +
      (p 2 + v 2 * t) ^ d = 1) :
    LiesOnHypersurface (fermatPoly n d hn) (line hn p v) := by
  rintro x ⟨t, ht⟩
  change x (head3 hn 0) ^ d + x (head3 hn 1) ^ d + x (head3 hn 2) ^ d - 1 = 0
  rw [ht, ht, ht, h t, sub_self]

private def stdPivot (k : Fin 3) : Fin 3 := ![1, 2, 0] k

private def stdOther (k : Fin 3) : Fin 3 := ![2, 0, 1] k

private theorem stdPivot_ne (k : Fin 3) : stdPivot k ≠ k := by
  fin_cases k <;> decide

private theorem stdOther_ne (k : Fin 3) : stdOther k ≠ k := by
  fin_cases k <;> decide

private theorem stdOther_ne_pivot (k : Fin 3) : stdOther k ≠ stdPivot k := by
  fin_cases k <;> decide

private def stdBase {R : Type} [CommRing R] (k : Fin 3) (a : R) (j : Fin 3) : R :=
  if j = k then a else 0

private def stdDir {R : Type} [CommRing R] (k : Fin 3) (b : R) (j : Fin 3) : R :=
  if j = k then 0 else if j = stdPivot k then 1 else b

private theorem stdDir_zero_iff {R : Type} [CommRing R] {b : R}
    (h01 : (1 : R) ≠ 0) (hb : b ≠ 0) (k j : Fin 3) :
    stdDir k b j = 0 ↔ j = k := by
  by_cases hj : j = k <;> by_cases hp : j = stdPivot k <;>
    simp [stdDir, hj, hp, h01, hb]

private theorem power_nonzero_base {R : Type} [CommRing R] {d : Nat} {x : R}
    (hd : d ≠ 0) (hx : x ^ d ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hx (zero_pow hd)

private theorem standard_family {R : Type} [CommRing R] (h01 : (1 : R) ≠ 0)
    {n d : Nat} (hn : 3 ≤ n) (hd : d ≠ 0) {α β : Fin d → R}
    (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαp : ∀ i, α i ^ d = 1) (hβp : ∀ j, β j ^ d = -1) :
    let P : Fin 3 × Fin d × Fin d → (Fin n → R) → Prop := fun (k, a, b) =>
      line hn (stdBase k (α a)) (stdDir k (β b))
    (∀ idx, IsAffineCodim2Plane R n (P idx)) ∧
    (∀ idx, LiesOnHypersurface (fermatPoly n d hn) (P idx)) ∧ Function.Injective P := by
  dsimp only
  have hnz (j : Fin d) : β j ≠ 0 := power_nonzero_base hd (by
    rw [hβp]
    exact neg_ne_zero.mpr h01)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨k, a, b⟩
    exact line_plane_of_one hn _ _ (stdPivot k) (by simp [stdDir, stdPivot_ne])
  · rintro ⟨k, a, b⟩
    apply fermat_line
    intro t
    have hprod : (β b * t) ^ d = -(t ^ d) := by rw [mul_pow, hβp, neg_one_mul]
    have ha := hαp a
    fin_cases k <;> simp [stdBase, stdDir, stdPivot, ha, hprod] <;> ring
  · rintro ⟨k, a, b⟩ ⟨l, a', b'⟩ he
    change line hn (stdBase k (α a)) (stdDir k (β b)) =
      line hn (stdBase l (α a')) (stdDir l (β b')) at he
    have hk := (line_constant (hn := hn) (p := stdBase k (α a)) k).mpr
      ((stdDir_zero_iff h01 (hnz b) k k).mpr rfl)
    rw [he] at hk
    have hkl := (stdDir_zero_iff h01 (hnz b') l k).mp ((line_constant k).mp hk)
    subst l
    have hp (a : Fin d) : stdBase k (α a) (stdPivot k) = 0 := by
      simp [stdBase, stdPivot_ne]
    have hv (b : Fin d) : stdDir k (β b) (stdPivot k) = 1 := by
      simp [stdDir, stdPivot_ne]
    obtain ⟨hb, hdir⟩ := line_eq_of_normalized (stdPivot k) (hp a) (hv b) (hp a') (hv b') he
    have ha : a = a' := hα (by simpa [stdBase] using congrFun hb k)
    have hbb : b = b' := hβ (by
      simpa [stdDir, stdOther_ne, stdOther_ne_pivot] using congrFun hdir (stdOther k))
    subst a'
    subst b'
    rfl

private def posRoot {R : Type} [CommRing R] (i : R) : Fin 4 → R := ![1, -1, i, -i]

private def negRoot {R : Type} [CommRing R] (i : R) (j : Fin 4) : R :=
  (1 + i) * posRoot i j

private theorem quartic_roots {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) :
    Function.Injective (posRoot i) ∧ Function.Injective (negRoot i) ∧
      (∀ j, posRoot i j ^ 4 = 1) ∧ (∀ j, negRoot i j ^ 4 = -1) := by
  have hminus : (1 : R) ≠ -1 := fun h => h01 (by linear_combination h3 - h)
  have hi1 : i ≠ 1 := by
    intro h
    apply hminus
    simpa [h] using hi
  have hiN : i ≠ -1 := by
    intro h
    apply hminus
    simpa [h] using hi
  have hii : i ≠ -i := by
    intro h
    have hm := congrArg (fun x => x * i) h
    change i * i = (-i) * i at hm
    rw [neg_mul, ← pow_two, hi] at hm
    exact h01 (by linear_combination h3 + hm)
  have hin : (-i) ≠ 1 := by simpa [neg_eq_iff_eq_neg] using hiN
  have hin' : (-i) ≠ -1 := by simpa using hi1
  have hpos : Function.Injective (posRoot i) := by
    intro j k
    fin_cases j <;> fin_cases k <;>
      simp [posRoot, hminus, Ne.symm hminus, hi1, Ne.symm hi1, hiN, Ne.symm hiN,
        hii, Ne.symm hii, hin, Ne.symm hin, hin', Ne.symm hin']
  have hcancel : (i - 1) * (1 + i) = 1 := by linear_combination hi - h3
  have hpospow (j : Fin 4) : posRoot i j ^ 4 = 1 := by
    have hi4 : i ^ 4 = 1 := by
      calc
        i ^ 4 = (i ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hi]; ring
    fin_cases j
    · simp [posRoot]
    · change (-(1 : R)) ^ 4 = 1
      ring
    · exact hi4
    · change (-i) ^ 4 = 1
      calc
        (-i) ^ 4 = i ^ 4 := by ring
        _ = 1 := hi4
  have hnegpow : (1 + i) ^ 4 = -1 := by
    have hsq : (1 + i) ^ 2 = 2 * i := by linear_combination hi
    calc
      (1 + i) ^ 4 = ((1 + i) ^ 2) ^ 2 := by ring
      _ = -1 := by rw [hsq, mul_pow, hi]; linear_combination -h3
  refine ⟨hpos, ?_, hpospow, fun j => by rw [negRoot, mul_pow, hnegpow, hpospow, mul_one]⟩
  intro j k h
  apply hpos
  have hm := congrArg (fun x => (i - 1) * x) h
  simpa only [negRoot, ← mul_assoc, hcancel, one_mul] using hm

private def extraBase {R : Type} [CommRing R] (u v s : R) : Fin 3 → R :=
  ![u * s, -(v * s), 0]

private def extraDir {R : Type} [CommRing R] (u v : R) : Fin 3 → R := ![u, v, 1]

private theorem extra_quartic {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    {n : Nat} (hn : 3 ≤ n) {u v s : R} (hu : u ^ 4 = 1) (hv : v ^ 4 = 1)
    (hs : s ^ 4 = -1) :
    LiesOnHypersurface (fermatPoly n 4 hn) (line hn (extraBase u v s) (extraDir u v)) := by
  apply fermat_line
  intro t
  change (u * s + u * t) ^ 4 + (-(v * s) + v * t) ^ 4 + (0 + 1 * t) ^ 4 = 1
  rw [show u * s + u * t = u * (t + s) by ring,
    show -(v * s) + v * t = v * (t - s) by ring, mul_pow, mul_pow, hu, hv]
  simp only [one_mul, zero_add]
  linear_combination (t ^ 4 + 4 * t ^ 2 * s ^ 2 - 1) * h3 + 2 * hs

private abbrev QuarticIndex := (Fin 3 × Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4 × Fin 4)

private def quarticPlane {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n) (i : R) :
    QuarticIndex → (Fin n → R) → Prop
  | .inl (k, a, b) => line hn (stdBase k (posRoot i a)) (stdDir k (negRoot i b))
  | .inr (a, b, s) => line hn (extraBase (posRoot i a) (posRoot i b) (negRoot i s))
      (extraDir (posRoot i a) (posRoot i b))

private theorem quartic_family {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) {n : Nat} (hn : 3 ≤ n) :
    (∀ idx, IsAffineCodim2Plane R n (quarticPlane hn i idx)) ∧
    (∀ idx, LiesOnHypersurface (fermatPoly n 4 hn) (quarticPlane hn i idx)) ∧
    Function.Injective (quarticPlane hn i) := by
  obtain ⟨hα, hβ, hαp, hβp⟩ := quartic_roots h3 h01 i hi
  obtain ⟨hstd, hfermat, hinj⟩ := standard_family h01 hn (by decide) hα hβ hαp hβp
  have hcross (k : Fin 3) (a b u v s : Fin 4) :
      quarticPlane hn i (.inl (k, a, b)) ≠ quarticPlane hn i (.inr (u, v, s)) := by
    intro he
    have hk := (line_constant (hn := hn) (p := stdBase k (posRoot i a)) k).mpr
      (show stdDir k (negRoot i b) k = 0 by simp [stdDir])
    change line hn (stdBase k (posRoot i a)) (stdDir k (negRoot i b)) =
      line hn (extraBase (posRoot i u) (posRoot i v) (negRoot i s))
        (extraDir (posRoot i u) (posRoot i v)) at he
    rw [he] at hk
    have hz := (line_constant k).mp hk
    have hnz (j : Fin 4) : posRoot i j ≠ 0 :=
      power_nonzero_base (d := 4) (x := posRoot i j) (by decide) (by rw [hαp]; exact h01)
    fin_cases k
    · exact hnz u hz
    · exact hnz v hz
    · exact h01 hz
  refine ⟨?_, ?_, ?_⟩
  · rintro (idx | ⟨a,b,s⟩)
    · exact hstd idx
    · exact line_plane_of_one hn _ _ 2 rfl
  · rintro (idx | ⟨a,b,s⟩)
    · exact hfermat idx
    · exact extra_quartic h3 hn (hαp a) (hαp b) (hβp s)
  · rintro (⟨k,a,b⟩ | ⟨u,v,s⟩) (⟨l,a',b'⟩ | ⟨u',v',s'⟩) he
    · exact congrArg Sum.inl (hinj he)
    · exact (hcross k a b u' v' s' he).elim
    · exact (hcross l a' b' u v s he.symm).elim
    · obtain ⟨hp, hd⟩ := line_eq_of_normalized 2 rfl rfl rfl rfl he
      have hu : u = u' := hα (congrFun hd (0 : Fin 3))
      have hv : v = v' := hα (congrFun hd (1 : Fin 3))
      subst u'
      subst v'
      have hp0 : posRoot i u * negRoot i s = posRoot i u * negRoot i s' :=
        congrFun hp (0 : Fin 3)
      have hmul : posRoot i u ^ 3 * posRoot i u = 1 := by rw [← pow_succ]; exact hαp u
      have hm := congrArg (fun x => posRoot i u ^ 3 * x) hp0
      change posRoot i u ^ 3 * (posRoot i u * negRoot i s) =
        posRoot i u ^ 3 * (posRoot i u * negRoot i s') at hm
      have hs : s = s' := hβ (by simpa only [← mul_assoc, hmul, one_mul] using hm)
      subst s'
      rfl

private theorem quartic_planes {R : Type} [CommRing R] (h3 : (3 : R) = 0)
    (h01 : (1 : R) ≠ 0) (i : R) (hi : i ^ 2 = -1) {n : Nat} (hn : 3 ≤ n) :
    ∃ P : Fin 112 → (Fin n → R) → Prop,
      (∀ k, IsAffineCodim2Plane R n (P k)) ∧
      (∀ k, LiesOnHypersurface (fermatPoly n 4 hn) (P k)) ∧ Function.Injective P := by
  let e : QuarticIndex ≃ Fin 112 := Fintype.equivFinOfCardEq (by simp [QuarticIndex])
  obtain ⟨hplane, hfermat, hinj⟩ := quartic_family h3 h01 i hi hn
  exact ⟨quarticPlane hn i ∘ e.symm, fun k => hplane _, fun k => hfermat _,
    hinj.comp e.symm.injective⟩

private theorem factor_planes {R : Type} [CommRing R] {n : Nat} (hn : 3 ≤ n)
    (c0 : R) (f g : (Fin n → R) → R)
    (h : ∀ x, f x = (x (head3 hn 0) - c0) * g x) :
    ∃ P : R → (Fin n → R) → Prop,
      (∀ t, IsAffineCodim2Plane R n (P t)) ∧
      (∀ t, LiesOnHypersurface f (P t)) ∧ Function.Injective P := by
  let p (t : R) : Fin 3 → R := ![c0, t, 0]
  let d : Fin 3 → R := ![0, 0, 1]
  refine ⟨fun t => line hn (p t) d, fun t => line_plane_of_one hn (p t) d 2 rfl, ?_, ?_⟩
  · rintro t x ⟨s, hs⟩
    have hx : x (head3 hn 0) = c0 := by
      simpa [p, d] using hs (0 : Fin 3)
    rw [h, hx, sub_self, zero_mul]
  · intro t t' he
    obtain ⟨hp, _⟩ := line_eq_of_normalized 2 rfl rfl rfl rfl he
    exact congrFun hp (1 : Fin 3)

private theorem frobenius_plane {R : Type} [CommRing R] {n q : Nat} (hn : 3 ≤ n)
    (hfrob : ∀ x y : R, (x + y) ^ q = x ^ q + y ^ q)
    (a b c u v w : R)
    (ha : a ^ (q + 1) + b ^ (q + 1) + c ^ (q + 1) = 1)
    (hu : u ^ (q + 1) + v ^ (q + 1) + w ^ (q + 1) = 0)
    (hc : a ^ q * u + b ^ q * v + c ^ q * w = 0)
    (hd : a * u ^ q + b * v ^ q + c * w ^ q = 0)
    (hdir : ∀ t : R, t * u = 0 → t * v = 0 → t * w = 0 → t = 0) :
    ∃ P : (Fin n → R) → Prop,
      IsAffineCodim2Plane R n P ∧ LiesOnHypersurface (fermatPoly n (q + 1) hn) P ∧
      P (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else 0) := by
  let p : Fin 3 → R := ![a, b, c]
  let d : Fin 3 → R := ![u, v, w]
  refine ⟨line hn p d, line_plane hn p d ?_, fermat_line hn p d ?_, ?_⟩
  · intro t ht
    exact hdir t ((mul_comm t u).trans (ht 0)) ((mul_comm t v).trans (ht 1))
      ((mul_comm t w).trans (ht 2))
  · intro t
    have hex (x y : R) : (x + y * t) ^ (q + 1) =
        x ^ (q + 1) + x ^ q * y * t + x * y ^ q * t ^ q + y ^ (q + 1) * t ^ (q + 1) := by
      rw [pow_succ (x + y * t), hfrob, mul_pow, pow_succ x, pow_succ y, pow_succ t]
      ring
    change (a + u * t) ^ (q + 1) + (b + v * t) ^ (q + 1) +
      (c + w * t) ^ (q + 1) = 1
    rw [hex a u, hex b v, hex c w]
    linear_combination ha + t ^ (q + 1) * hu + t * hc + t ^ q * hd
  · refine ⟨0, fun j => ?_⟩
    fin_cases j
    · change a = a + u * 0
      simp
    · change b = b + v * 0
      simp
    · change c = c + w * 0
      simp

private theorem hermitian_bound (q : Nat) (hq : 3 ≤ q) :
    3 * (q + 1) ^ 2 < (q ^ 3 + 1) * (q + 1) := by
  have hq2 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have hq3 : 9 * q ≤ (q * q) * q := Nat.mul_le_mul_right q hq2
  have hlt : 3 * (q + 1) < q ^ 3 + 1 := by nlinarith
  calc
    3 * (q + 1) ^ 2 = (3 * (q + 1)) * (q + 1) := by ring
    _ < (q ^ 3 + 1) * (q + 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)

private theorem graph_planes (R : Type) [CommRing R] :
    ∃ P : R → (Fin 3 → R) → Prop,
      (∀ t, IsAffineCodim2Plane R 3 (P t)) ∧
      (∀ t, LiesOnHypersurface (fun x => x ⟨0, by decide⟩ * x ⟨1, by decide⟩ -
        x ⟨2, by decide⟩) (P t)) ∧ Function.Injective P := by
  let p (t : R) : Fin 3 → R := ![t, 0, 0]
  let d (t : R) : Fin 3 → R := ![0, 1, t]
  refine ⟨fun t => line (by decide) (p t) (d t),
    fun t => line_plane_of_one (by decide) (p t) (d t) 1 rfl, ?_, ?_⟩
  · rintro t x ⟨s, h⟩
    have h0 : x ⟨0, by decide⟩ = t := by simpa [p, d, head3] using h (0 : Fin 3)
    have h1 : x ⟨1, by decide⟩ = s := by simpa [p, d, head3] using h (1 : Fin 3)
    have h2 : x ⟨2, by decide⟩ = t * s := by simpa [p, d, head3] using h (2 : Fin 3)
    change x ⟨0, by decide⟩ * x ⟨1, by decide⟩ - x ⟨2, by decide⟩ = 0
    rw [h0, h1, h2, sub_self]
  · intro t t' he
    obtain ⟨hp, _⟩ := line_eq_of_normalized 1 rfl rfl rfl rfl he
    exact congrFun hp (0 : Fin 3)

private def diagonalBilin {k : Type} [Field k] {n : Nat} (a : Fin n → k) :
    LinearMap.BilinForm k (Fin n → k) :=
  ∑ i : Fin n, a i • (LinearMap.proj (R := k) i).smulRight (LinearMap.proj (R := k) i)

private theorem diagonalBilin_apply {k : Type} [Field k] {n : Nat} (a x y : Fin n → k) :
    diagonalBilin a x y = ∑ i, a i * (x i * y i) := by
  simp only [diagonalBilin, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]

private theorem diagonalBilin_nondegenerate {k : Type} [Field k] {n : Nat}
    (a : Fin n → k) (ha : ∀ i, a i ≠ 0) : (diagonalBilin a).Nondegenerate := by
  have hsep (x : Fin n → k) (hx : ∀ y, diagonalBilin a x y = 0) : x = 0 := by
    funext i
    have he := hx (Pi.single i 1)
    rw [diagonalBilin_apply, Finset.sum_eq_single i] at he
    · simpa [ha i] using he
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  constructor
  · intro x hx
    exact hsep x hx
  · intro y hy
    apply hsep y
    intro x
    calc
      diagonalBilin a y x = diagonalBilin a x y := by
        simp only [diagonalBilin_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm (y i) (x i)]
      _ = 0 := hy x

private theorem quadric_no_plane (k : Type) [Field k] (h2 : (2 : k) ≠ 0)
    (n : Nat) (hn : 5 ≤ n) (a : Fin n → k) (ha : ∀ i, a i ≠ 0)
    (c : k) (P : (Fin n → k) → Prop) :
    IsAffineCodim2Plane k n P → ¬ LiesOnHypersurface (diagQuadric a c) P := by
  rintro ⟨p, A, hA, hP⟩ hlie
  let L : (Fin (n - 2) → k) →ₗ[k] (Fin n → k) := Matrix.mulVecLin A
  have hL (u : Fin (n - 2) → k) (i : Fin n) :
      L u i = sumFin (fun j => A i j * u j) := by
    rw [sumFin_eq_sum]
    rfl
  have hinj : Function.Injective L := fun u v he => hA u v (fun i => by
    rw [← hL, ← hL, he])
  have hQ (u : Fin (n - 2) → k) : ∑ i, a i * (p i + L u i) ^ 2 = c := by
    have hx := hlie (affineEval p A u) ((hP _).mpr ⟨u, rfl⟩)
    have he : affineEval p A u = fun i => p i + L u i := by
      funext i
      exact congrArg (fun z => p i + z) (hL u i).symm
    rw [he] at hx
    apply sub_eq_zero.mp
    simpa only [diagQuadric, sumFin_eq_sum] using hx
  have hzero (u v : Fin (n - 2) → k) : diagonalBilin a (L u) (L v) = 0 := by
    have hpolar : 2 * diagonalBilin a (L u) (L v) =
        (∑ i, a i * (p i + L (u + v) i) ^ 2) -
        (∑ i, a i * (p i + L u i) ^ 2) -
        (∑ i, a i * (p i + L v i) ^ 2) +
        (∑ i, a i * (p i + L 0 i) ^ 2) := by
      rw [diagonalBilin_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_add, map_zero, Pi.add_apply, Pi.zero_apply]
      ring
    rw [hQ, hQ, hQ, hQ, sub_self, zero_sub, neg_add_cancel] at hpolar
    exact (mul_eq_zero.mp hpolar).resolve_left h2
  have hW : L.range ≤ (diagonalBilin a).orthogonal L.range := by
    rintro _ ⟨u, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨v, rfl⟩
    first | exact hzero v u | exact hzero u v
  have hdim := Submodule.finrank_mono hW
  rw [LinearMap.BilinForm.finrank_orthogonal (diagonalBilin_nondegenerate a ha),
    LinearMap.finrank_range_of_inj hinj] at hdim
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  omega

theorem OMA.solution : type_of% @OMA.S_mo_455918.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, hermitian_bound⟩, ⟨graph_planes, quadric_no_plane⟩⟩
  · intro R _ n hn c0 f g h
    exact factor_planes hn c0 f g h
  · intro R _ h01 n d hn hd α β hα hβ hαp hβp
    obtain ⟨hp, hl, hi⟩ := standard_family h01 hn (by omega) hα hβ hαp hβp
    exact ⟨fun (k, a, b) => line hn (stdBase k (α a)) (stdDir k (β b)), hp, hl, hi⟩
  · intro R _
    intro n q hn hfrob a b c u v w ha hu hc hd hdir
    exact frobenius_plane hn hfrob a b c u v w ha hu hc hd hdir
  · intro R _ h3 h01 i hi n hn
    exact quartic_planes h3 h01 i hi hn
