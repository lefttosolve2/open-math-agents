import OMAReductions.R_oeis_a393831_R2
import Mathlib

-- Credit: @Qwert-ly (adapting @manolosake, @minimumnz)
/-!
# Order-Three Bivariate Poisson Transform and Certified Arrangement Jets

Splits `oeis-a393831.R2.H3` into three independent components:
1. `H1`: Analytic Bonferroni truncation and bivariate Newton-Poisson transform reducing the
   order-three asymptotic expansion of the sqrt-truncated signed count to finite triangular tables
   of codimension-`g` characteristic-polynomial jets for circular rod-arrangement patterns.
2. `H2`: Exact evaluation of the 28 zero-excess cubic arrangement jet samples (`d = 0, g = 3`,
   `r + c ≤ 6`), yielding `contribution 0 3 = 80 / 3`.
3. `H3`: Exact evaluation of the quadratic and positive-excess cubic arrangement jet samples
   (`2 ≤ d + g ≤ 3`, `(d, g) ≠ (0, 3)`), yielding `3 / 2` at order two and `-50 / 3` for the
   remaining order-three defect layers.
-/

open Filter Finset Polynomial OMA.S_oeis_a393831
open scoped Topology Classical

namespace OMA.R_oeis_a393831_R2_H3_R1

/-- Analytic reduction of the order-three expansion to finite triangular tables of integer
arrangement jets. -/
def H1 : Prop :=
 let isS (d g r c : ℕ) (z : ℤ) : Prop :=
  ∃ P : (Fin c → Fin (d+1)) → (Fin c → Bool) → ℤ[X],
   (∀ a s, ∀ᶠ n : ℕ in atTop, (P a s).eval ((n:ℤ)+1) =
    ((univ.filter fun f : Fin r ⊕ Fin c × Bool → ZMod (n+1) =>
     let u : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,false)) + (t.val:ZMod (n+1))
     let w : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,true)) +
       if s i then (t.val:ZMod (n+1)) else (((a i).val+1:ℕ):ZMod (n+1))-(t.val:ZMod (n+1))
     Function.Injective u ∧ Function.Injective w ∧ ∀ i t, u (.inr ⟨i,t⟩) ≠ w (.inr ⟨i,t⟩)).card:ℤ)) ∧
   (∑ a : Fin c → Fin (d+1), if (∑ i, (a i).val)=d then ∑ s : Fin c → Bool,
    let v : ℤ := ((r+(∑ i, ((a i).val+1))+c:ℕ):ℤ)
    let k (h : ℕ) : ℤ := if h ≤ r+2*c then (P a s).coeff (r+2*c-h) else 0
    if g=0 then 48*k 0 else if g=1 then 48*k 1+24*v*(v-1)*k 0
    else if g=2 then 48*k 2+24*v*(v-1)*k 1+2*v*(v-1)*(v+1)*(3*v-2)*k 0
    else 48*k 3+24*v*(v-1)*k 2+2*v*(v-1)*(v+1)*(3*v-2)*k 1+v^2*(v-1)^2*(v+1)*(v+2)*k 0 else 0)=z
 let qT (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m+1), (∑ i ∈ range (m-j+1), (∑ r ∈ range (i+1), ∑ c ∈ range (j+1),
   (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*((w r c:ℚ)/(48*(2:ℚ)^c))))*
   ((-1:ℚ)^i/(i.factorial:ℚ)))*((-2:ℚ)^j/(j.factorial:ℚ))
 let B (n : ℕ) : ℝ := Real.exp 3/(n.factorial:ℝ) * ∑ p ∈ univ.filter fun p : Equiv.Perm (Fin n) => ∀ x, p x ≠ x,
  ∑ j ∈ range (n.sqrt+1), (-1:ℝ)^j * ((univ.filter fun e : Fin n×Fin n => e.1<e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2)).card.choose j : ℝ)
 ∀ W : ℕ → ℕ → ℕ → ℕ → ℤ,
  (∀ d g r c, 2 ≤ d+g → d+g ≤ 3 → r+c ≤ d+2*g → isS d g r c (W d g r c)) →
  Tendsto (fun n : ℕ => (n:ℝ)^3 * (B n - ∑ i ∈ range 4,
   (if i=0 then (1:ℝ) else if i=1 then -5
    else ((∑ d ∈ range (i+1), (-1:ℚ)^d * qT (W d (i-d)) (d+2*(i-d)) : ℚ) : ℝ)) / (n:ℝ)^i)) atTop (𝓝 0)

/-- Zero-excess cubic arrangement jet samples (`d = 0, g = 3`, `r + c ≤ 6`). -/
def H2 : Prop :=
 let isS (d g r c : ℕ) (z : ℤ) : Prop :=
  ∃ P : (Fin c → Fin (d+1)) → (Fin c → Bool) → ℤ[X],
   (∀ a s, ∀ᶠ n : ℕ in atTop, (P a s).eval ((n:ℤ)+1) =
    ((univ.filter fun f : Fin r ⊕ Fin c × Bool → ZMod (n+1) =>
     let u : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,false)) + (t.val:ZMod (n+1))
     let w : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,true)) +
       if s i then (t.val:ZMod (n+1)) else (((a i).val+1:ℕ):ZMod (n+1))-(t.val:ZMod (n+1))
     Function.Injective u ∧ Function.Injective w ∧ ∀ i t, u (.inr ⟨i,t⟩) ≠ w (.inr ⟨i,t⟩)).card:ℤ)) ∧
   (∑ a : Fin c → Fin (d+1), if (∑ i, (a i).val)=d then ∑ s : Fin c → Bool,
    let v : ℤ := ((r+(∑ i, ((a i).val+1))+c:ℕ):ℤ)
    let k (h : ℕ) : ℤ := if h ≤ r+2*c then (P a s).coeff (r+2*c-h) else 0
    if g=0 then 48*k 0 else if g=1 then 48*k 1+24*v*(v-1)*k 0
    else if g=2 then 48*k 2+24*v*(v-1)*k 1+2*v*(v-1)*(v+1)*(3*v-2)*k 0
    else 48*k 3+24*v*(v-1)*k 2+2*v*(v-1)*(v+1)*(3*v-2)*k 1+v^2*(v-1)^2*(v+1)*(v+2)*k 0 else 0)=z
 let qT (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m+1), (∑ i ∈ range (m-j+1), (∑ r ∈ range (i+1), ∑ c ∈ range (j+1),
   (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*((w r c:ℚ)/(48*(2:ℚ)^c))))*
   ((-1:ℚ)^i/(i.factorial:ℚ)))*((-2:ℚ)^j/(j.factorial:ℚ))
 ∃ W0 : ℕ → ℕ → ℤ, (∀ r c, r+c ≤ 6 → isS 0 3 r c (W0 r c)) ∧ qT W0 6 = 80 / 3

/-- Quadratic and positive-excess cubic arrangement jet samples (`2 ≤ d + g ≤ 3`, `(d, g) ≠ (0, 3)`). -/
def H3 : Prop :=
 let isS (d g r c : ℕ) (z : ℤ) : Prop :=
  ∃ P : (Fin c → Fin (d+1)) → (Fin c → Bool) → ℤ[X],
   (∀ a s, ∀ᶠ n : ℕ in atTop, (P a s).eval ((n:ℤ)+1) =
    ((univ.filter fun f : Fin r ⊕ Fin c × Bool → ZMod (n+1) =>
     let u : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,false)) + (t.val:ZMod (n+1))
     let w : (Fin r ⊕ (i : Fin c) × Fin ((a i).val+2)) → ZMod (n+1)
      | .inl x => f (.inl x) | .inr ⟨i,t⟩ => f (.inr (i,true)) +
       if s i then (t.val:ZMod (n+1)) else (((a i).val+1:ℕ):ZMod (n+1))-(t.val:ZMod (n+1))
     Function.Injective u ∧ Function.Injective w ∧ ∀ i t, u (.inr ⟨i,t⟩) ≠ w (.inr ⟨i,t⟩)).card:ℤ)) ∧
   (∑ a : Fin c → Fin (d+1), if (∑ i, (a i).val)=d then ∑ s : Fin c → Bool,
    let v : ℤ := ((r+(∑ i, ((a i).val+1))+c:ℕ):ℤ)
    let k (h : ℕ) : ℤ := if h ≤ r+2*c then (P a s).coeff (r+2*c-h) else 0
    if g=0 then 48*k 0 else if g=1 then 48*k 1+24*v*(v-1)*k 0
    else if g=2 then 48*k 2+24*v*(v-1)*k 1+2*v*(v-1)*(v+1)*(3*v-2)*k 0
    else 48*k 3+24*v*(v-1)*k 2+2*v*(v-1)*(v+1)*(3*v-2)*k 1+v^2*(v-1)^2*(v+1)*(v+2)*k 0 else 0)=z
 let qT (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
  ∑ j ∈ range (m+1), (∑ i ∈ range (m-j+1), (∑ r ∈ range (i+1), ∑ c ∈ range (j+1),
   (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*((w r c:ℚ)/(48*(2:ℚ)^c))))*
   ((-1:ℚ)^i/(i.factorial:ℚ)))*((-2:ℚ)^j/(j.factorial:ℚ))
 ∃ W : ℕ → ℕ → ℕ → ℕ → ℤ,
  (∀ r c, r+c ≤ 4 → isS 0 2 r c (W 0 2 r c)) ∧ qT (W 0 2) 4 = -(1 / 2) ∧
  (∀ r c, r+c ≤ 3 → isS 1 1 r c (W 1 1 r c)) ∧ qT (W 1 1) 3 = -2 ∧
  (∀ r c, r+c ≤ 2 → isS 2 0 r c (W 2 0 r c)) ∧ qT (W 2 0) 2 = 0 ∧
  (∀ r c, r+c ≤ 5 → isS 1 2 r c (W 1 2 r c)) ∧ qT (W 1 2) 5 = 23 ∧
  (∀ r c, r+c ≤ 4 → isS 2 1 r c (W 2 1 r c)) ∧ qT (W 2 1) 4 = 7 ∧
  (∀ r c, r+c ≤ 3 → isS 3 0 r c (W 3 0 r c)) ∧ qT (W 3 0) 3 = 2 / 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a393831_R2.H3 := by
  classical
  intro h1 h2 h3
  obtain ⟨W0, hW0, hq03⟩ := h2
  obtain ⟨W, h02, hq02, h11, hq11, h20, hq20, h12, hq12, h21, hq21, h30, hq30⟩ := h3
  let qT (w : ℕ → ℕ → ℤ) (m : ℕ) : ℚ :=
    ∑ j ∈ range (m+1), (∑ i ∈ range (m-j+1), (∑ r ∈ range (i+1), ∑ c ∈ range (j+1),
      (i.choose r:ℚ)*(j.choose c:ℚ)*((-1:ℚ)^(i+j-(r+c))*((w r c:ℚ)/(48*(2:ℚ)^c))))*
      ((-1:ℚ)^i/(i.factorial:ℚ)))*((-2:ℚ)^j/(j.factorial:ℚ))
  change qT W0 6 = 80 / 3 at hq03
  change qT (W 0 2) 4 = -(1 / 2) at hq02
  change qT (W 1 1) 3 = -2 at hq11
  change qT (W 2 0) 2 = 0 at hq20
  change qT (W 1 2) 5 = 23 at hq12
  change qT (W 2 1) 4 = 7 at hq21
  change qT (W 3 0) 3 = 2 / 3 at hq30
  let T (d g r c : ℕ) : ℤ := if d = 0 ∧ g = 3 then W0 r c else W d g r c
  have hlim := h1 T (by
    intro d g r c hlo hhi hrc
    have hd : d ≤ 3 := by omega
    have hg : g ≤ 3 := by omega
    interval_cases d <;> interval_cases g <;> try omega
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h02 r c hrc
    · simpa only [T, and_self, if_true] using hW0 r c hrc
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h11 r c hrc
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h12 r c hrc
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h20 r c hrc
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h21 r c hrc
    · simpa only [T, Nat.reduceEqDiff, false_and, and_false, if_false] using h30 r c hrc)
  dsimp only [OMA.R_oeis_a393831_R2.H3]
  refine hlim.congr fun n => ?_
  dsimp only
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  have hi4 : i < 4 := Finset.mem_range.mp hi
  interval_cases i
  · rfl
  · rfl
  · change (((∑ d ∈ range 3, (-1 : ℚ) ^ d * qT (T d (2 - d)) (d + 2 * (2 - d)) : ℚ) : ℝ)) =
      (if 2 = 0 then (1 : ℝ) else if 2 = 1 then -5 else if 2 = 2 then 3 / 2 else 10)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change ((((-1 : ℚ) ^ 0 * qT (W 0 2) 4 + (-1 : ℚ) ^ 1 * qT (W 1 1) 3 + (-1 : ℚ) ^ 2 * qT (W 2 0) 2 : ℚ) : ℝ)) =
      (if 2 = 0 then (1 : ℝ) else if 2 = 1 then -5 else if 2 = 2 then 3 / 2 else 10)
    rw [hq02, hq11, hq20]
    norm_num
  · change (((∑ d ∈ range 4, (-1 : ℚ) ^ d * qT (T d (3 - d)) (d + 2 * (3 - d)) : ℚ) : ℝ)) =
      (if 3 = 0 then (1 : ℝ) else if 3 = 1 then -5 else if 3 = 2 then 3 / 2 else 10)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    change ((((-1 : ℚ) ^ 0 * qT W0 6 + (-1 : ℚ) ^ 1 * qT (W 1 2) 5 + (-1 : ℚ) ^ 2 * qT (W 2 1) 4 + (-1 : ℚ) ^ 3 * qT (W 3 0) 3 : ℚ) : ℝ)) =
      (if 3 = 0 then (1 : ℝ) else if 3 = 1 then -5 else if 3 = 2 then 3 / 2 else 10)
    rw [hq03, hq12, hq21, hq30]
    norm_num

end OMA.R_oeis_a393831_R2_H3_R1
