import OMAReductions.R_oeis_a343419_R3
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://lefttosolve.com/api/desk/board?problem=oeis-a343419&since=2396972
-- The boundary localization is based on #2397225. H1 gives simultaneous
-- witnesses by a maximum-index sink ordering, for arbitrary boundary width.
namespace OMA.R_oeis_a343419_R3_H2_R1
open OMA.S_oeis_a343419
open scoped Classical

def H1 : Prop :=
  ∀ (q : ℕ) (A B : ℕ → Prop),
    (∀ i k l h, A (i+k) → B (l+k) → A (l+h) → i ≤ l → h ≤ k → A (i+h)) →
    (∀ i k l h, B (i+k) → A (l+k) → B (l+h) → i ≤ l → h ≤ k → B (i+h)) →
    (∀ a b, A a → B b → a ≠ b) → (∀ b, B b → b ≤ q) → (A 0 ∨ B 0) →
    ∃ r : Bool × ℕ → ℕ,
      (∀ u v, u.2 ≤ q → v.2 ≤ q → r u = r v → u = v) ∧
      (∀ i j, i ≤ q → j ≤ q → A (i+j) → r (true,i) < r (false,j)) ∧
      (∀ i j, i ≤ q → j ≤ q → B (i+j) → r (false,j) < r (true,i)) ∧
      ∀ t ≤ q, ¬ A t → ¬ B t →
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (false,j) < r (true,i)) ∧
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (true,i) < r (false,j))

def H2 : Prop :=
  (∀ (q : ℕ) (A B : ℕ → Prop),
    (∀ i k l h, A (i+k) → B (l+k) → A (l+h) → i ≤ l → h ≤ k → A (i+h)) →
    (∀ i k l h, B (i+k) → A (l+k) → B (l+h) → i ≤ l → h ≤ k → B (i+h)) →
    (∀ a b, A a → B b → a ≠ b) → (∀ b, B b → b ≤ q) → (A 0 ∨ B 0) →
    ∃ r : Bool × ℕ → ℕ,
      (∀ u v, u.2 ≤ q → v.2 ≤ q → r u = r v → u = v) ∧
      (∀ i j, i ≤ q → j ≤ q → A (i+j) → r (true,i) < r (false,j)) ∧
      (∀ i j, i ≤ q → j ≤ q → B (i+j) → r (false,j) < r (true,i)) ∧
      ∀ t ≤ q, ¬ A t → ¬ B t →
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (false,j) < r (true,i)) ∧
       (∃ i ≤ q, ∃ j ≤ q, i+j=t ∧ r (true,i) < r (false,j))) →
  let T (j : ℕ) := (Finset.univ : Finset (Equiv.Perm (Fin j))).image (diffSet j)
  let F (j m b : ℕ) := ((T j).filter fun D =>
    m ≠ b ∧ (m : ℤ) ∉ D ∧ -(b : ℤ) ∉ D ∧
    (∀ d : ℕ, 0 < d → d < m → (d : ℤ) ∈ D) ∧
    (∀ d : ℕ, 0 < d → d < b → -(d : ℤ) ∈ D)).card
  let C (n m b : ℕ) :=
    let M := n-1-min m b
    let q := n-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)).card
  ∀ n m b : ℕ, 1 ≤ m → m < n → 1 ≤ b → b < n → n < m+b → m ≠ b →
    F n m b = C n m b

def H3 : Prop :=
  let C (n m b : ℕ) :=
    let M := n-1-min m b
    let q := n-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)).card
  let V (j : ℕ) (x : ℕ × ℕ) := if x.1 = x.2 then 0 else C j x.1 x.2
  ∀ n : ℕ, 1 ≤ n →
    let L := (Finset.Icc 1 (n-2) ×ˢ Finset.Icc 1 (n-2)).filter
      fun x => n+1 < x.1+x.2
    (∑ x ∈ L, V n x) ≤ ∑ x ∈ L, (V (n-1) x + V (n-1) (x.1-1,x.2-1))

-- The high layers fit entirely in the shifted copy. This leaves their
-- first copy available for profiles spilled from the even central layer.
theorem high_transfer (n m b : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m)
    (hmb : m < b) (high : n < 2*m) :
  let C (n m b : ℕ) :=
    let M := n-1-min m b
    let q := n-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, n-1 ≤ x+y → x+y-(n-1) ∈ z.1)).card
  C n m b = C (n-1) (m-1) (b-1) := by
  intro C
  have h1 : m-1 ≤ b-1 := by omega
  have h2 : n-1-1-(m-1) = n-1-m := by omega
  have h3 : n-1-1-(b-1) = n-1-b := by omega
  dsimp only [C]
  simp only [min_eq_left hmb.le,max_eq_right hmb.le,min_eq_left h1,max_eq_right h1,h2,h3]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro z hz
  have sub := Finset.mem_powerset.mp (Finset.mem_product.mp hz).1
  have bound (x : ℕ) (hx : x ∈ z.1) : x ≤ n-1-m :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (sub hx))
  constructor
  · rintro ⟨a,b',c,d,e,f,_⟩
    refine ⟨a,b',c,d,e,f,?_⟩
    intro x hx y hy ge
    have := bound x hx
    have := bound y hy
    omega
  · rintro ⟨a,b',c,d,e,f,_⟩
    refine ⟨a,b',c,d,e,f,?_⟩
    intro x hx y hy ge
    have := bound x hx
    have := bound y hy
    omega

-- The sum must be taken before comparing. The conjectured comparison at
-- one fixed pair (m,b) would be false, e.g. n=171, m=57, b=117.
theorem main : H1 → H2 → H3 → OMA.R_oeis_a343419_R3.H2 := by
  intro real enc count
  unfold OMA.R_oeis_a343419_R3.H2
  intro U P F n hn L
  let C (j m b : ℕ) :=
    let M := j-1-min m b
    let q := j-1-max m b
    let I := (Finset.range (M+1)).powerset ×ˢ (Finset.range (q+1)).powerset
    let T (A B : Finset ℕ) := ∀ i k l h : ℕ,
      i+k ∈ A → l+k ∈ B → l+h ∈ A → i ≤ l → h ≤ k → i+h ∈ A
    (I.filter fun z => M ∈ z.1 ∧ q ∈ z.2 ∧ (0 ∈ z.1 ∨ 0 ∈ z.2) ∧
      Disjoint z.1 z.2 ∧ T z.1 z.2 ∧ T z.2 z.1 ∧
      (∀ x ∈ z.1, ∀ y ∈ z.1, j-1 ≤ x+y → x+y-(j-1) ∈ z.1)).card
  let V (j : ℕ) (x : ℕ × ℕ) := if x.1 = x.2 then 0 else C j x.1 x.2
  have eq (j m b : ℕ) (hm : 1 ≤ m) (em : m < j)
      (hb : 1 ≤ b) (eb : b < j) (h : j < m+b) : F j (m,b) = V j (m,b) := by
    dsimp only [V]
    split
    · rename_i he
      simp [F,P,he]
    · rename_i he
      exact enc real j m b hm em hb eb h he
  have lim (x) (hx : x ∈ L) :
      1 ≤ x.1 ∧ x.1 ≤ n-2 ∧ 1 ≤ x.2 ∧ x.2 ≤ n-2 ∧ n+1 < x.1+x.2 := by
    simp only [L, Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hx
    omega
  calc
    _ = ∑ x ∈ L, V n x := by
      apply Finset.sum_congr rfl
      intro x hx
      have := lim x hx
      exact eq n x.1 x.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    _ ≤ ∑ x ∈ L, (V (n-1) x + V (n-1) (x.1-1,x.2-1)) := count n hn
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x hx
      have := lim x hx
      exact congrArg₂ (· + ·)
        (eq (n-1) x.1 x.2 (by omega) (by omega) (by omega) (by omega) (by omega)).symm
        (eq (n-1) (x.1-1) (x.2-1) (by omega) (by omega) (by omega) (by omega) (by omega)).symm

end OMA.R_oeis_a343419_R3_H2_R1
