import OMAStatements.S_mo_272841
import Mathlib

namespace OMA.Sol272841
open OMA.S_mo_272841

variable {k : Type} [Field k] {n : ℕ}

def bb (x : Fin (n + n) → k) : Fin n → k :=
  fun i => x ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n n)⟩
def ff (x : Fin (n + n) → k) : Fin n → k :=
  fun i => x ⟨n + i.1, Nat.add_lt_add_left i.2 n⟩

theorem sumNatR (m : ℕ) (f : ℕ → k) : sumNat m f = ∑ r ∈ Finset.range m, f r := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sumNatEq (F : (r : ℕ) → r < n → k) :
    sumNat n (fun r => if hr : r < n then F r hr else 0) = ∑ i : Fin n, F i i.2 := by
  rw [sumNatR, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.2

theorem extBF {x y : Fin (n + n) → k} (h1 : ∀ i, bb x i = bb y i) (h2 : ∀ i, ff x i = ff y i) :
    x = y := by
  funext idx
  by_cases h : idx.1 < n
  · exact h1 ⟨idx.1, h⟩
  · have := h2 ⟨idx.1 - n, by omega⟩
    simp only [ff] at this
    convert this using 2 <;> ext <;> simp <;> omega

theorem TB (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (x y : Fin (n + n) → k) (i : Fin n) :
    bb (trivExtMul mulB (stdBasis n) x y) i = mulB (bb x) (bb y) i := by
  simp only [bb, trivExtMul]
  rw [dif_pos i.2]
  rfl

theorem TF (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (x y : Fin (n + n) → k) (j : Fin n) :
    ff (trivExtMul mulB (stdBasis n) x y) j = ∑ r : Fin n,
      (ff y r * mulB (stdBasis n j) (bb x) r + ff x r * mulB (bb y) (stdBasis n j) r) := by
  simp only [ff, trivExtMul]
  rw [dif_neg (by simp)]
  simp only [sumNatEq, Nat.add_sub_cancel_left]
  rfl

theorem mulSum (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (h : isAssocUnitalAlg mulB oneB)
    (c : Fin n → k) (E : Fin n → Fin n → k) (v : Fin n → k) (s : Finset (Fin n)) :
    mulB (fun i => ∑ r ∈ s, c r * E r i) v = fun i => ∑ r ∈ s, c r * mulB (E r) v i := by
  induction s using Finset.induction_on with
  | empty =>
    have := h.1 v v 0
    simp only [zero_mul] at this
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [h.2.2.1 (fun i => c a * E a i) (fun i => ∑ r ∈ s, c r * E r i) v, h.1, ih]

theorem sumMul (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (h : isAssocUnitalAlg mulB oneB)
    (c : Fin n → k) (E : Fin n → Fin n → k) (u : Fin n → k) (s : Finset (Fin n)) :
    mulB u (fun i => ∑ r ∈ s, c r * E r i) = fun i => ∑ r ∈ s, c r * mulB u (E r) i := by
  induction s using Finset.induction_on with
  | empty =>
    have := h.2.1 u u 0
    simp only [zero_mul] at this
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [h.2.2.2.1 u (fun i => c a * E a i) (fun i => ∑ r ∈ s, c r * E r i), h.2.1, ih]

theorem basisExp (u : Fin n → k) : u = fun i => ∑ r, u r * stdBasis n r i := by
  funext i; simp [stdBasis]

theorem LexpL (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (h : isAssocUnitalAlg mulB oneB)
    (u v : Fin n → k) (i : Fin n) : mulB u v i = ∑ r, u r * mulB (stdBasis n r) v i := by
  conv_lhs => rw [basisExp u]
  rw [mulSum mulB h]

theorem LexpR (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (h : isAssocUnitalAlg mulB oneB)
    (u v : Fin n → k) (i : Fin n) : mulB u v i = ∑ r, v r * mulB u (stdBasis n r) i := by
  conv_lhs => rw [basisExp v]
  rw [sumMul mulB h]

theorem swapL (g C : Fin n → k) (M : Fin n → Fin n → k) :
    ∑ r, (∑ s, g s * M r s) * C r = ∑ s, g s * ∑ r, C r * M r s := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem formEq (oneB : Fin n → k) (z : Fin (n + n) → k) :
    trivExtForm oneB z = ∑ r, oneB r * ff z r := by
  unfold trivExtForm; rw [sumNatEq]; rfl

theorem oneB' (oneB : Fin n → k) (i : Fin n) : bb (trivExtOne oneB) i = oneB i := by
  simp only [bb, trivExtOne]; rw [dif_pos i.2]
theorem oneF' (oneB : Fin n → k) (i : Fin n) : ff (trivExtOne oneB) i = 0 := by
  simp only [ff, trivExtOne]; rw [dif_neg (by simp)]

theorem stdSum (f : Fin n → k) (j : Fin n) : ∑ r, f r * stdBasis n j r = f j := by
  simp [stdBasis]

theorem formMul (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (oneB : Fin n → k)
    (h : isAssocUnitalAlg mulB oneB) (x y : Fin (n + n) → k) :
    trivExtForm oneB (trivExtMul mulB (stdBasis n) x y) =
      ∑ s, (ff y s * bb x s + ff x s * bb y s) := by
  rw [formEq]
  simp only [TF]
  have e1 : ∀ s, ∑ r, oneB r * mulB (stdBasis n r) (bb x) s = bb x s := fun s => by
    rw [← LexpL mulB h, (h.2.2.2.2.2 _).1]
  have e2 : ∀ s, ∑ r, oneB r * mulB (bb y) (stdBasis n r) s = bb y s := fun s => by
    rw [← LexpR mulB h, (h.2.2.2.2.2 _).2]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← e1 s, ← e2 s, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

def mkBF (b f : Fin n → k) : Fin (n + n) → k :=
  fun idx => if h : idx.1 < n then b ⟨idx.1, h⟩ else f ⟨idx.1 - n, by omega⟩

theorem bbMk (b f : Fin n → k) : bb (mkBF b f) = b := by
  funext i; simp only [bb, mkBF]; rw [dif_pos i.2]
theorem ffMk (b f : Fin n → k) : ff (mkBF b f) = f := by
  funext i; simp only [ff, mkBF]; rw [dif_neg (by simp)]; simp

theorem part1 (mulB : (Fin n → k) → (Fin n → k) → (Fin n → k)) (oneB : Fin n → k)
    (h : isAssocUnitalAlg mulB oneB) :
    isSymmetricAlg (trivExtMul mulB (stdBasis n)) (trivExtOne oneB) (trivExtForm oneB) := by
  obtain ⟨hsl, hsr, hal, har, hass, hone⟩ := h
  have h : isAssocUnitalAlg mulB oneB := ⟨hsl, hsr, hal, har, hass, hone⟩
  have b1 : bb (trivExtOne oneB) = oneB := funext (oneB' oneB)
  have f1 : ff (trivExtOne oneB) = fun _ => 0 := funext (oneF' oneB)
  refine ⟨⟨fun x y a => ?_, fun x y a => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_,
    fun x => ⟨?_, ?_⟩⟩, ⟨fun x a => ?_, fun x y => ?_⟩, fun x y => ?_, fun x hx => ?_⟩
  · apply extBF
    · intro i
      rw [TB]
      show mulB (fun i => a * bb x i) (bb y) i = a * bb (trivExtMul mulB (stdBasis n) x y) i
      rw [TB]; exact congrFun (hsl _ _ a) i
    · intro j
      show ff (trivExtMul mulB (stdBasis n) (fun i => a * x i) y) j =
        a * ff (trivExtMul mulB (stdBasis n) x y) j
      rw [TF, TF]
      show ∑ r, (ff y r * mulB (stdBasis n j) (fun i => a * bb x i) r +
        a * ff x r * mulB (bb y) (stdBasis n j) r) = _
      rw [hsr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · apply extBF
    · intro i
      rw [TB]
      show mulB (bb x) (fun i => a * bb y i) i = a * bb (trivExtMul mulB (stdBasis n) x y) i
      rw [TB]; exact congrFun (hsr _ _ a) i
    · intro j
      show ff (trivExtMul mulB (stdBasis n) x (fun i => a * y i)) j =
        a * ff (trivExtMul mulB (stdBasis n) x y) j
      rw [TF, TF]
      show ∑ r, (a * ff y r * mulB (stdBasis n j) (bb x) r +
        ff x r * mulB (fun i => a * bb y i) (stdBasis n j) r) = _
      rw [hsl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · apply extBF
    · intro i
      rw [TB]
      show mulB (fun i => bb x i + bb y i) (bb z) i =
        bb (trivExtMul mulB (stdBasis n) x z) i + bb (trivExtMul mulB (stdBasis n) y z) i
      rw [TB, TB]; exact congrFun (hal _ _ _) i
    · intro j
      show ff (trivExtMul mulB (stdBasis n) (fun i => x i + y i) z) j =
        ff (trivExtMul mulB (stdBasis n) x z) j + ff (trivExtMul mulB (stdBasis n) y z) j
      rw [TF, TF, TF]
      show ∑ r, (ff z r * mulB (stdBasis n j) (fun i => bb x i + bb y i) r +
        (ff x r + ff y r) * mulB (bb z) (stdBasis n j) r) = _
      rw [har, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · apply extBF
    · intro i
      rw [TB]
      show mulB (bb x) (fun i => bb y i + bb z i) i =
        bb (trivExtMul mulB (stdBasis n) x y) i + bb (trivExtMul mulB (stdBasis n) x z) i
      rw [TB, TB]; exact congrFun (har _ _ _) i
    · intro j
      show ff (trivExtMul mulB (stdBasis n) x (fun i => y i + z i)) j =
        ff (trivExtMul mulB (stdBasis n) x y) j + ff (trivExtMul mulB (stdBasis n) x z) j
      rw [TF, TF, TF]
      show ∑ r, ((ff y r + ff z r) * mulB (stdBasis n j) (bb x) r +
        ff x r * mulB (fun i => bb y i + bb z i) (stdBasis n j) r) = _
      rw [hal, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · have bxy : bb (trivExtMul mulB (stdBasis n) x y) = mulB (bb x) (bb y) := funext (TB mulB x y)
    have byz : bb (trivExtMul mulB (stdBasis n) y z) = mulB (bb y) (bb z) := funext (TB mulB y z)
    apply extBF
    · intro i
      rw [TB, TB, bxy, byz]
      exact congrFun (hass _ _ _) i
    · intro j
      rw [TF, TF, bxy, byz]
      have A1 : ∀ s, mulB (stdBasis n j) (mulB (bb x) (bb y)) s =
          ∑ r, mulB (stdBasis n j) (bb x) r * mulB (stdBasis n r) (bb y) s := fun s => by
        rw [← hass, LexpL mulB h]
      have A2 : ∀ s, ∑ r, mulB (bb z) (stdBasis n j) r * mulB (stdBasis n r) (bb x) s =
          ∑ r, mulB (stdBasis n j) (bb x) r * mulB (bb z) (stdBasis n r) s := fun s => by
        rw [← LexpL mulB h, ← LexpR mulB h, hass]
      have A3 : ∀ s, ∑ r, mulB (bb z) (stdBasis n j) r * mulB (bb y) (stdBasis n r) s =
          mulB (mulB (bb y) (bb z)) (stdBasis n j) s := fun s => by
        rw [← LexpR mulB h, hass]
      simp only [TF, add_mul, Finset.sum_add_distrib, swapL]
      simp only [A1, A2, A3]
      ring
  · apply extBF
    · intro i; rw [TB, b1]; exact congrFun (hone (bb x)).1 i
    · intro j; rw [TF]
      simp only [f1, zero_mul, add_zero, b1, (hone _).2]
      rw [stdSum]
  · apply extBF
    · intro i; rw [TB, b1]; exact congrFun (hone (bb x)).2 i
    · intro j; rw [TF]
      simp only [f1, zero_mul, zero_add, b1, (hone _).1]
      rw [stdSum]
  · rw [formEq, formEq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [ff]; ring
  · rw [formEq, formEq, formEq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp only [ff]; ring
  · rw [formMul mulB oneB h, formMul mulB oneB h]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨i, hi⟩ := hx
    by_cases hin : i.1 < n
    · refine ⟨mkBF (fun _ => 0) (stdBasis n ⟨i.1, hin⟩), ?_⟩
      rw [formMul mulB oneB h, bbMk, ffMk]
      simp only [mul_zero, add_zero]
      rw [Finset.sum_congr rfl (fun s _ => mul_comm _ _), stdSum]
      exact hi
    · refine ⟨mkBF (stdBasis n ⟨i.1 - n, by omega⟩) (fun _ => 0), ?_⟩
      rw [formMul mulB oneB h, bbMk, ffMk]
      simp only [zero_mul, zero_add]
      rw [stdSum]
      simp only [ff]
      convert hi using 2
      ext; simp; omega


theorem ext3 {α : Type} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) :
    f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem ext4 {α : Type} {f g : Fin 4 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) : f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem ext7 {α : Type} {f g : Fin 7 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2)
    (h3 : f 3 = g 3) (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) : f = g := by
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

section
variable (x y : Fin 3 → k)
theorem N0 : nakayama3Mul x y 0 = x 0 * y 0 := rfl
theorem N1 : nakayama3Mul x y 1 = x 0 * y 1 + x 1 * y 0 := rfl
theorem N2 : nakayama3Mul x y 2 = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 := rfl
theorem NO0 : (nakayama3One : Fin 3 → k) 0 = 1 := rfl
theorem NO1 : (nakayama3One : Fin 3 → k) 1 = 0 := rfl
theorem NO2 : (nakayama3One : Fin 3 → k) 2 = 0 := rfl
end

section
variable (x y : Fin 7 → k)
theorem P0 : pennyMul x y 0 = x 0 * y 0 := rfl
theorem P1 : pennyMul x y 1 = x 0 * y 1 + x 1 * y 0 := rfl
theorem P2 : pennyMul x y 2 = x 0 * y 2 + x 1 * y 1 + x 2 * y 0 + x 5 * y 6 := rfl
theorem P3 : pennyMul x y 3 = x 3 * y 3 := rfl
theorem P4 : pennyMul x y 4 = x 3 * y 4 + x 4 * y 3 + x 6 * y 5 := rfl
theorem P5 : pennyMul x y 5 = x 0 * y 5 + x 5 * y 3 := rfl
theorem P6 : pennyMul x y 6 = x 3 * y 6 + x 6 * y 0 := rfl
theorem PO0 : (pennyOne : Fin 7 → k) 0 = 1 := rfl
theorem PO1 : (pennyOne : Fin 7 → k) 1 = 0 := rfl
theorem PO2 : (pennyOne : Fin 7 → k) 2 = 0 := rfl
theorem PO3 : (pennyOne : Fin 7 → k) 3 = 1 := rfl
theorem PO4 : (pennyOne : Fin 7 → k) 4 = 0 := rfl
theorem PO5 : (pennyOne : Fin 7 → k) 5 = 0 := rfl
theorem PO6 : (pennyOne : Fin 7 → k) 6 = 0 := rfl
end

section
variable (x y : Fin 4 → ℚ)
theorem Q0 : quatMul x y 0 = x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3 := rfl
theorem Q1 : quatMul x y 1 = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2 := rfl
theorem Q2 : quatMul x y 2 = x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1 := rfl
theorem Q3 : quatMul x y 3 = x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := rfl
theorem QO0 : quatOne 0 = 1 := rfl
theorem QO1 : quatOne 1 = 0 := rfl
theorem QO2 : quatOne 2 = 0 := rfl
theorem QO3 : quatOne 3 = 0 := rfl
end

theorem nakSym : isSymmetricAlg (@nakayama3Mul k _) (@nakayama3One k _) (@nakayama3Form k _) := by
  refine ⟨⟨fun x y a => ?_, fun x y a => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_,
    fun x => ⟨?_, ?_⟩⟩, ⟨fun x a => rfl, fun x y => rfl⟩, fun x y => ?_, fun x hx => ?_⟩ <;>
    try (apply ext3 <;> simp only [N0, N1, N2, NO0, NO1, NO2] <;> ring)
  · simp only [nakayama3Form, N2]; ring
  · obtain ⟨i, hi⟩ := hx
    fin_cases i
    · refine ⟨fun j => if j = 2 then 1 else 0, ?_⟩
      simp only [nakayama3Form, N2]; simpa using hi
    · refine ⟨fun j => if j = 1 then 1 else 0, ?_⟩
      simp only [nakayama3Form, N2]; simpa using hi
    · refine ⟨fun j => if j = 0 then 1 else 0, ?_⟩
      simp only [nakayama3Form, N2]; simpa using hi

theorem pennySym : isSymmetricAlg (@pennyMul k _) (@pennyOne k _) (@pennyForm k _) := by
  refine ⟨⟨fun x y a => ?_, fun x y a => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_,
    fun x => ⟨?_, ?_⟩⟩, ⟨fun x a => by simp only [pennyForm]; ring, fun x y => by
      simp only [pennyForm]; ring⟩, fun x y => ?_, fun x hx => ?_⟩ <;>
    try (apply ext7 <;> simp only [P0, P1, P2, P3, P4, P5, P6, PO0, PO1, PO2, PO3, PO4, PO5, PO6] <;>
      ring)
  · simp only [pennyForm, P2, P4]; ring
  · obtain ⟨i, hi⟩ := hx
    fin_cases i
    · refine ⟨fun j => if j = 2 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 1 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 0 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 4 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 3 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 6 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi
    · refine ⟨fun j => if j = 5 then 1 else 0, ?_⟩
      simp only [pennyForm, P2, P4]; simpa using hi

theorem quatSym : isSymmetricAlg quatMul quatOne quatForm := by
  refine ⟨⟨fun x y a => ?_, fun x y a => ?_, fun x y z => ?_, fun x y z => ?_, fun x y z => ?_,
    fun x => ⟨?_, ?_⟩⟩, ⟨fun x a => rfl, fun x y => rfl⟩, fun x y => ?_, fun x hx => ?_⟩ <;>
    try (apply ext4 <;> simp only [Q0, Q1, Q2, Q3, QO0, QO1, QO2, QO3] <;> ring)
  · simp only [quatForm, Q0]; ring
  · obtain ⟨i, hi⟩ := hx
    fin_cases i
    · refine ⟨fun j => if j = 0 then 1 else 0, ?_⟩
      simp only [quatForm, Q0]; simpa using hi
    · refine ⟨fun j => if j = 1 then 1 else 0, ?_⟩
      simp only [quatForm, Q0]; simpa using hi
    · refine ⟨fun j => if j = 2 then 1 else 0, ?_⟩
      simp only [quatForm, Q0]; simpa using hi
    · refine ⟨fun j => if j = 3 then 1 else 0, ?_⟩
      simp only [quatForm, Q0]; simpa using hi

theorem quatDomain (x y : Fin 4 → ℚ) (h : quatMul x y = fun _ => 0) :
    x = (fun _ => 0) ∨ y = (fun _ => 0) := by
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  have c3 := congrFun h 3
  simp only [Q0, Q1, Q2, Q3] at c0 c1 c2 c3
  have key : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) = 0 := by
    linear_combination (x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3) * c0 +
      (x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2) * c1 +
      (x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1) * c2 +
      (x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0) * c3
  have zero4 : ∀ v : Fin 4 → ℚ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 → v = fun _ => 0 := by
    intro v hv
    have a0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a2 : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    have a3 : v 3 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    exact ext4 (pow_eq_zero_iff two_ne_zero |>.mp a0) (pow_eq_zero_iff two_ne_zero |>.mp a1)
      (pow_eq_zero_iff two_ne_zero |>.mp a2) (pow_eq_zero_iff two_ne_zero |>.mp a3)
  rcases mul_eq_zero.mp key with h | h
  · exact Or.inl (zero4 x h)
  · exact Or.inr (zero4 y h)

theorem quatIdem (e : Fin 4 → ℚ) (h : quatMul e e = e) : e = (fun _ => 0) ∨ e = quatOne := by
  have c0 := congrFun h 0
  have c1 := congrFun h 1
  have c2 := congrFun h 2
  have c3 := congrFun h 3
  simp only [Q0, Q1, Q2, Q3] at c0 c1 c2 c3
  have hm : quatMul e (fun i => e i - quatOne i) = fun _ => 0 := by
    apply ext4 <;> simp only [Q0, Q1, Q2, Q3, QO0, QO1, QO2, QO3]
    · linear_combination c0
    · linear_combination c1
    · linear_combination c2
    · linear_combination c3
  rcases quatDomain _ _ hm with h1 | h1
  · exact Or.inl h1
  · right; funext i; have := congrFun h1 i; linarith

end OMA.Sol272841

/-- The trivial extension `B ⋉ B*` with the form `(b, f) ↦ f(1)` is symmetric: coordinates in
the standard basis turn every axiom into a basis expansion of the bilinear multiplication, the
form evaluates to `f₂(b₁) + f₁(b₂)`, and it is nondegenerate by testing against basis vectors;
the Nakayama, Penny and quaternion algebras are checked coordinatewise, with the quaternion norm
being multiplicative, so it is a domain and its only idempotents are `0` and `1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_272841.main := by
  open OMA.S_mo_272841 OMA.Sol272841 in
  refine ⟨fun k _ n mulB oneB h => part1 mulB oneB h, fun k _ => nakSym, fun k _ => ⟨pennySym, ?_⟩,
    ⟨quatSym, quatDomain, quatIdem, part1 quatMul quatOne quatSym.1⟩⟩
  dsimp only
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [stdBasis, PO0, PO1, PO2, PO3, PO4, PO5, PO6]
  all_goals apply ext7 <;> simp [stdBasis, P0, P1, P2, P3, P4, P5, P6]
